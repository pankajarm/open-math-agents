import OMAStatements.S_mo_260814
import Mathlib
-- Credit: @pankajarm

namespace OMA.P260814
open OMA.S_mo_260814

theorem no_eq {k : Type} [Field k] (ζ : k) (hζ : IsPrimitiveRoot ζ 5) (a : ℕ)
    (ha0 : 0 < a) (ha5 : a < 5) (i j : ℕ) (hij : i < j) (hj : j < 5)
    (h : ζ ^ (a * i) = ζ ^ (a * j)) : False := by
  have hsplit : ζ ^ (a * j) = ζ ^ (a * i) * ζ ^ (a * (j - i)) := by
    rw [← pow_add, ← mul_add, Nat.add_sub_cancel' hij.le]
  have hne : ζ ^ (a * i) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by norm_num))
  have h1 : ζ ^ (a * (j - i)) = 1 := by
    rw [hsplit] at h
    have := mul_left_cancel₀ hne (h.symm.trans (mul_one _).symm)
    exact this
  rw [hζ.pow_eq_one_iff_dvd] at h1
  obtain ⟨t, ht⟩ := h1
  interval_cases a <;> omega

theorem two_nonzero {k : Type} [Field k] (x : Fin 5 → k) (hx : onY x) :
    ∃ i j : Fin 5, i ≠ j ∧ x i ≠ 0 ∧ x j ≠ 0 := by
  obtain ⟨hx0, hs⟩ := hx
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
  by_contra hc
  push Not at hc
  have : ∑ i, x i ^ 5 = x j ^ 5 := by
    apply Finset.sum_eq_single j
    · intro b _ hb
      have : x b = 0 := by
        by_contra hb0
        exact hj (hc b j hb hb0)
      simp [this]
    · simp
  rw [this] at hs
  exact hj (pow_eq_zero_iff (by norm_num) |>.mp hs)

theorem part1 {k : Type} [Field k] [NeZero (5 : k)] (ζ : k) (hζ : IsPrimitiveRoot ζ 5)
    (x : Fin 5 → k) (hx : onY x) :
    (∃ i, (5:k) * x i ^ 4 ≠ 0) ∧
      ∀ a : ℕ, 0 < a → a < 5 →
        (∑ i : Fin 5, ((ζ^a)^i.val * x i)^5) = 0 ∧
        ¬ ∃ c : k, ∀ i : Fin 5, (ζ^a)^i.val * x i = c * x i := by
  refine ⟨?_, ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hx.1
    exact ⟨j, mul_ne_zero (NeZero.ne _) (pow_ne_zero _ hj)⟩
  · intro a ha0 ha5
    refine ⟨?_, ?_⟩
    · have : ∀ i : Fin 5, ((ζ^a)^i.val * x i)^5 = x i ^ 5 := by
        intro i
        rw [mul_pow, ← pow_mul, ← pow_mul, show a * (i.val * 5) = 5 * (a * i.val) by ring,
          pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      simp only [this]
      exact hx.2
    · rintro ⟨c, hc⟩
      obtain ⟨i, j, hij, hi, hj⟩ := two_nonzero x hx
      have ei : (ζ^a)^i.val = c := mul_right_cancel₀ hi (hc i)
      have ej : (ζ^a)^j.val = c := mul_right_cancel₀ hj (hc j)
      have e : ζ ^ (a * i.val) = ζ ^ (a * j.val) := by
        rw [pow_mul, pow_mul, ei, ej]
      have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hv with h | h
      · exact no_eq ζ hζ a ha0 ha5 _ _ h j.isLt e
      · exact no_eq ζ hζ a ha0 ha5 _ _ h i.isLt e.symm

theorem pow_smul_inj (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [CharP k p]
    (C : Type) [AddCommGroup C] [Module (WittVector p k) C]
    (hp : ∀ x : C, (p : WittVector p k) • x = 0 → x = 0) :
    ∀ (m : ℕ) (x : C), ((p : WittVector p k) ^ m) • x = 0 → x = 0 := by
  intro m
  induction m with
  | zero => intro x h; simpa using h
  | succ m ih =>
    intro x h
    rw [pow_succ', mul_smul] at h
    exact ih x (hp _ h)

theorem padic_hom_zero (f : ZMod 5 →+ (@PadicInt 5 ⟨by decide⟩)) : f = 0 := by
  have h1 : f 1 = 0 := by
    have : (5 : ℕ) • f 1 = 0 := by
      rw [← map_nsmul]
      have : (5 : ℕ) • (1 : ZMod 5) = 0 := by decide
      rw [this, map_zero]
    rcases smul_eq_zero.mp this with h | h
    · norm_num at h
    · exact h
  ext y
  rw [← ZMod.natCast_zmod_val y, show ((y.val : ZMod 5)) = y.val • (1 : ZMod 5) by simp,
    map_nsmul, h1, smul_zero]
  rfl

end OMA.P260814

theorem OMA.solution : type_of% @OMA.S_mo_260814.main := by
  intro p _ k _ _ _ _ _
  refine ⟨?_, ?_⟩
  · obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k 5
    exact ⟨ζ, hζ, fun x hx => OMA.P260814.part1 ζ hζ x hx⟩
  · intro U V _ _ _ _ _ pull tr C _ _ δ E _ red β htr hδ hrb hβ5
    have hU : ∀ u : U, u = 0 := by
      intro u
      have h := htr u
      rw [Subsingleton.elim (pull u) 0, map_zero] at h
      rcases smul_eq_zero.mp h.symm with h5 | h5
      · exact absurd h5 (NeZero.ne _)
      · exact h5
    have hp : ∀ x : C, (p : WittVector p k) • x = 0 → x = 0 := by
      intro x hx
      obtain ⟨u, rfl⟩ := (hδ x).mp hx
      rw [hU u, map_zero]
    refine ⟨?_, ?_⟩
    · intro r hr x hx
      obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' r hr
      rw [mul_smul] at hx
      have hbx := OMA.P260814.pow_smul_inj p k C hp m _ hx
      have : x = (↑b⁻¹ : WittVector p k) • ((b : WittVector p k) • x) := by
        rw [← mul_smul, Units.inv_mul, one_smul]
      rw [this, hbx, smul_zero]
    · refine ⟨β (AddMonoidHom.id _), ?_, ?_⟩
      · intro h0
        obtain ⟨f, hf⟩ := (hrb _).mp h0
        rw [OMA.P260814.padic_hom_zero f, map_zero] at hf
        have := congrArg (fun g : ZMod 5 →+ ZMod 5 => g 1) hf
        simp at this
        exact absurd this (by decide)
      · exact (hβ5 _).mpr ⟨_, rfl⟩
