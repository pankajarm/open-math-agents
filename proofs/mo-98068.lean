import OMAStatements.S_mo_98068
import Mathlib
-- Credit: @pankajarm

theorem x197w4_red (R : Type) [CommRing R] (h : OMA.S_mo_98068.IsSemisimpleRing R) :
    IsReduced R := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hx
  obtain ⟨J, h1, h2⟩ := h (Ideal.span {x})
  have h1' : (1 : R) ∈ Ideal.span {x} ⊔ J := by rw [h2]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1'
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  have hxb : x * b = 0 := by
    have : x * b ∈ Ideal.span {x} ⊓ J :=
      ⟨Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self x), J.mul_mem_left _ hb⟩
    rw [h1] at this; simpa using this
  have hx1 : x = x * (r * x) := by
    have := congrArg (x * ·) hab
    simp only [mul_add, hxb, add_zero, mul_one] at this
    exact this.symm
  have key : ∀ m : ℕ, x = x * (r * x) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ← ih]; exact hx1
  rw [key n, mul_pow, hn, mul_zero, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_98068.main := by
  refine ⟨x197w4_red, fun k R _ _ _ _ => ⟨fun h => x197w4_red R h, fun h => ?_⟩⟩
  have : IsArtinianRing R := IsArtinianRing.of_finite k R
  have : IsSemisimpleRing R := IsArtinianRing.isSemisimpleRing_of_isReduced R
  intro I
  obtain ⟨J, hJ⟩ := exists_isCompl I
  exact ⟨J, hJ.inf_eq_bot, hJ.sup_eq_top⟩
