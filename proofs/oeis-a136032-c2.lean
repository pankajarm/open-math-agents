import OMAStatements.S_oeis_a136032_c2
import Mathlib.Init

open OMA.S_oeis_a136032_c2

private theorem cop (p q : Nat) (hp : prime p) (hq : prime q) (hne : p ≠ q) :
    Nat.Coprime p q := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rcases hp.2 _ (Nat.gcd_dvd_left p q) with h | h
  · exact h
  have hd := Nat.gcd_dvd_right p q
  rw [h] at hd
  rcases hq.2 p hd with h | h
  · have := hp.1
    omega
  · contradiction

private theorem divides (p : Nat) (hp : prime p) (ps : List Nat)
    (h : ∀ x ∈ ps, prime x) : p ∣ product ps ↔ p ∈ ps := by
  induction ps with
  | nil =>
    have hh := hp.1
    simp [product,Nat.dvd_one,show p ≠ 1 by omega]
  | cons q ps ih =>
    have hq := h q (by simp)
    have ht := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    rw [product,List.mem_cons]
    by_cases he : p = q
    · subst p
      exact ⟨fun _ => Or.inl rfl,fun _ => Nat.dvd_mul_right _ _⟩
    · exact ⟨fun hd => Or.inr (ht.mp ((cop p q hp hq he).dvd_of_dvd_mul_left hd)),
        fun hm => Nat.dvd_mul_left_of_dvd (ht.mpr (hm.resolve_left he)) q⟩

private theorem counts (ps : List Nat) (h : ∀ x ∈ ps, prime x) :
    distinct ps ≤ ps.length ∧ (ps.length = distinct ps ↔ squarefree (product ps)) := by
  induction ps with
  | nil =>
    refine ⟨Nat.le_refl _,⟨?_,fun _ => rfl⟩⟩
    intro _ p hp hd
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    have := Nat.mul_le_mul hp.1 hp.1
    omega
  | cons q ps ih =>
    have hq := h q (by simp)
    have ht : ∀ x ∈ ps, prime x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨hle,heq⟩ := ih ht
    rw [distinct,List.length_cons,product]
    have eq : squarefree (q*product ps) ↔ q ∉ ps ∧ squarefree (product ps) := by
      constructor
      · intro hs
        exact ⟨fun hmem => hs q hq (Nat.mul_dvd_mul_left q ((divides q hq ps ht).mpr hmem)),
          fun p hp hd => hs p hp (Nat.dvd_mul_left_of_dvd hd _)⟩
      · rintro ⟨hne,hs⟩ p hp hd
        by_cases e : p = q
        · subst p
          exact hne ((divides q hq ps ht).mp (Nat.dvd_of_mul_dvd_mul_left
            (Nat.lt_of_lt_of_le (by decide) hq.1) hd))
        · have hc := cop p q hp hq e
          exact hs p hp ((hc.mul_left hc).dvd_of_dvd_mul_left hd)
    rw [eq,←heq]
    by_cases hm : q ∈ ps
    · rw [if_pos hm]
      exact ⟨by omega,⟨fun _ => by omega,fun h => False.elim (h.1 hm)⟩⟩
    · rw [if_neg hm]
      exact ⟨by omega,⟨fun h => ⟨hm,by omega⟩,fun h => by omega⟩⟩

private theorem notSquare (q a : Nat) (hq : 2 ≤ q) : a*a ≠ 2^q-1 := by
  have hd : 4 ∣ 2^q := by
    refine ⟨2^(q-2),?_⟩
    change 2^q = 2^2 * 2^(q-2)
    rw [← Nat.pow_add,show 2+(q-2) = q by omega]
  have hl : 4 ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
  intro h
  have hm : a*a%4 = 3 := by omega
  rw [Nat.mul_mod] at hm
  rcases (show a%4 = 0 ∨ a%4 = 1 ∨ a%4 = 2 ∨ a%4 = 3 by omega) with e|e|e|e <;>
    rw [e] at hm <;> contradiction

theorem OMA.solution : type_of% @OMA.S_oeis_a136032_c2.main := by
  intro q hq hcomp ps hp he
  have hl : 4 ≤ 2^q := Nat.pow_le_pow_right (by decide : 0 < 2) hq.1
  have hc : ps.length = distinct ps ↔ squarefree (2^q-1) := by
    rw [←he]
    exact (counts ps hp).2
  refine ⟨?_,?_,hc⟩
  case refine_2 =>
    intro h2
    apply hc.mp
    match ps with
    | [] => contradiction
    | [_] => simp at h2
    | [p,r] =>
      have hne : p ≠ r := by
        intro e
        subst r
        simp only [product,Nat.mul_one] at he
        exact notSquare q p hq.1 he
      simp [distinct,hne]
    | _::_::_::_ => simp at h2
  cases ps with
  | nil =>
    rw [product] at he
    omega
  | cons p ps =>
    cases ps with
    | nil =>
      simp only [product,Nat.mul_one] at he
      exact False.elim (hcomp (he ▸ hp p (by simp)))
    | cons => simp
