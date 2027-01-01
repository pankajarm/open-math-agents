import OMAStatements.S_oeis_a088614_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a088614_c2

private theorem checkLeast (xs : List Nat) (m : Nat)
    (h : allowed xs m) (hl : ∀ d : Fin m, ¬allowed xs d.val) :
    least xs m := by
  refine ⟨h,?_⟩
  intro d hd
  exact Nat.le_of_not_gt (fun he => hl ⟨d,he⟩ hd)

private theorem noFive (xs : List Nat) (h : 2 ∈ xs) : ¬allowed xs 5 := by
  have hp : 0 < cat xs := by
    have aux (ys : List Nat) (c : Nat) (hc : 0 < c ∨ 2 ∈ ys) :
        0 < ys.foldl (fun a m => a*10^digits m + m) c := by
      induction ys generalizing c with
      | nil => simpa using hc
      | cons m ys ih =>
        rw [List.foldl_cons]
        apply ih
        rcases hc with hc|hc
        · have hpos : 0 < c*10^digits m := Nat.mul_pos hc (Nat.pow_pos (by decide))
          omega
        · rcases List.mem_cons.mp hc with he|ht
          · exact Or.inl (by omega)
          · exact Or.inr ht
    exact aux xs 0 (Or.inr h)
  intro h5
  have he : cat (xs ++ [5]) = cat xs * 10 + 5 := by
    simp [cat,show digits 5 = 1 by decide +kernel]
  have hf := h5.2.2
  rw [he] at hf
  have := hf.eq_one_or_self_of_dvd 5 (by omega)
  omega

private theorem appendSeven (xs : List Nat) : cat (xs ++ [7]) = cat xs * 10 + 7 := by
  simp [cat,show digits 7 = 1 by decide +kernel]

private def trial (p : Nat) : Bool :=
  (List.range 172).all (fun d => decide (d ∣ p → d = 1))

private theorem trialSpec (p : Nat) (hl : 2930 ≤ p) (hu : p ≤ 29327) :
    p.Prime ↔ trial p = true := by
  rw [Nat.prime_def_lt]
  simp only [trial,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h d hd hf
    exact h.2 d (by omega) hf
  · intro h
    refine ⟨by omega,?_⟩
    rintro d hd ⟨e,he⟩
    by_cases hh : d < 172
    · exact h d hh ⟨e,he⟩
    have hse : e < 172 := by
      by_cases hes : 172 ≤ e
      · have := Nat.mul_le_mul (Nat.le_of_not_gt hh) hes
        omega
      · omega
    have he1 := h e hse ⟨d,by rw [he,Nat.mul_comm]⟩
    rw [he1,Nat.mul_one] at he
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a088614_c2.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply checkLeast <;> unfold allowed <;> decide +kernel
  · apply checkLeast <;> unfold allowed <;> decide +kernel
  · apply checkLeast <;> unfold allowed <;> decide +kernel
  · apply checkLeast
    · refine ⟨by decide, by decide, ?_⟩
      rw [show cat ([2,9,3] ++ [27]) = 29327 by decide +kernel]
      exact (trialSpec 29327 (by decide) (by decide)).mpr (by decide +kernel)
    · intro i hi
      have h₁ : ∀ i : Fin 27, 2930 ≤ cat ([2,9,3] ++ [i.val]) ∧
          cat ([2,9,3] ++ [i.val]) ≤ 29327 := by decide +kernel
      have h₂ : ∀ i : Fin 27, i.val ∉ [2,9,3] → 1 < i.val → ¬ i.val.Prime →
          trial (cat ([2,9,3] ++ [i.val])) ≠ true := by decide +kernel
      have h₃ : 1 < i.val ∧ ¬ i.val.Prime := hi.2.1
      exact h₂ i hi.1 h₃.1 h₃.2 ((trialSpec _ (h₁ i).1 (h₁ i).2).mp hi.2.2)
  · intro xs h2 h3 h7 hlen
    rw [← appendSeven]
    constructor
    · exact fun h => h.1.2.2
    · intro h
      refine ⟨⟨h7,by rw [if_pos hlen]; decide,h⟩,?_⟩
      intro d hd
      have hp := hd.2.1
      rw [if_pos hlen] at hp
      have finite : ∀ i : Fin 7, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨ i.val = 5 :=
        by decide
      by_cases hl : d < 7
      · rcases finite ⟨d,hl⟩ hp with he|he|he
        · change d = 2 at he
          subst d
          exact False.elim (hd.1 h2)
        · change d = 3 at he
          subst d
          exact False.elim (hd.1 h3)
        · exact False.elim (noFive xs h2 (he ▸ hd))
      · omega
