import OMAStatements.S_mo_278709
import Mathlib
-- Credit: @pankajarm

open TrivSqZeroExt

namespace OMA.X266w1

theorem iterLe {A : Type} [CommRing A] (I J : Ideal A) (hJ : J ≤ I)
    (h : I ≤ J ⊔ I * I) : ∀ k : ℕ, I ≤ J ⊔ I ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    refine h.trans (sup_le le_sup_left ?_)
    calc I * I ≤ I * (J ⊔ I ^ (k + 1)) := Ideal.mul_mono_right ih
      _ = I * J ⊔ I * I ^ (k + 1) := Ideal.mul_sup _ _ _
      _ ≤ J ⊔ I ^ (k + 1 + 1) := by
        refine sup_le_sup Ideal.mul_le_right ?_
        exact le_of_eq (pow_succ' I (k + 1)).symm

theorem mulEps {B : Type} [CommRing B] (p : DualNumber B) :
    p * DualNumber.eps = TrivSqZeroExt.inr (fst p) := by
  ext <;> simp [mul_comm]

end OMA.X266w1

theorem OMA.solution : type_of% @OMA.S_mo_278709.main := by
  intro A B _ _ φ I e ⟨n, hn⟩ hI hsurj hee hφe hle
  have heI : e ∈ I := by rw [hI, hφe]; simp
  have hJ : Ideal.span {e} ≤ I := (Ideal.span_singleton_le_iff_mem I).2 heI
  have hIeq : I = Ideal.span {e} := by
    refine le_antisymm ?_ hJ
    have h1 := OMA.X266w1.iterLe I _ hJ hle n
    have h2 : I ^ (n + 1) ≤ I ^ n := Ideal.pow_le_pow_right (by omega)
    rw [hn] at h2
    rw [le_bot_iff.mp h2, sup_bot_eq] at h1
    exact h1
  have hmul : ∀ a, φ (a * e) = TrivSqZeroExt.inr (fst (φ a)) := by
    intro a
    rw [map_mul, hφe, OMA.X266w1.mulEps]
  refine ⟨hIeq, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hxI : x ∈ I := by rw [hI, hx]; simp
    rw [hIeq, Ideal.mem_span_singleton'] at hxI
    obtain ⟨a, rfl⟩ := hxI
    have haI : a ∈ I := by
      rw [hI]
      have := congrArg snd ((hmul a).symm.trans hx)
      simpa using this
    rw [hIeq, Ideal.mem_span_singleton'] at haI
    obtain ⟨a', rfl⟩ := haI
    rw [mul_assoc, hee, mul_zero]
  · intro w
    obtain ⟨x, hx⟩ := hsurj (fst w)
    obtain ⟨c, hc⟩ := hsurj (snd w - snd (φ x))
    refine ⟨x + c * e, ?_⟩
    rw [map_add, hmul]
    ext
    · simp [hx]
    · simp [hc]
