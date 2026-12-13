import OMAStatements.S_mo_452062
import Mathlib
-- Credit: @pankajarm
namespace OMA.X217w8E

open DualNumber TrivSqZeroExt

theorem eps_ne {k : Type} [CommRing k] [Nontrivial k] : (DualNumber.eps : DualNumber k) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  rw [DualNumber.snd_eps] at this
  exact one_ne_zero (this.trans (TrivSqZeroExt.snd_zero))

theorem f_eps {k : Type} [CommRing k] (R : Type) [CommRing R] [IsReduced R]
    (f : DualNumber k →+* R) : f DualNumber.eps = 0 := by
  apply IsReduced.eq_zero
  refine ⟨2, ?_⟩
  rw [← map_pow, DualNumber.eps_pow_two, map_zero]

theorem factor {k : Type} [CommRing k] (R : Type) [CommRing R] [IsReduced R]
    (f : DualNumber k →+* R) :
    (f.comp (TrivSqZeroExt.inlHom k k)).comp (TrivSqZeroExt.fstHom k k k).toRingHom = f := by
  refine RingHom.ext fun x => ?_
  have hx := TrivSqZeroExt.inl_fst_add_inr_snd_eq x
  conv_rhs => rw [← hx]
  rw [map_add, DualNumber.inr_eq_smul_eps, Algebra.smul_def, map_mul, f_eps R f, mul_zero,
    add_zero]
  rfl

end OMA.X217w8E

theorem OMA.solution : type_of% @OMA.S_mo_452062.main := by
  intro k _ _
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact OMA.X217w8E.eps_ne (IsReduced.eq_zero _ ⟨2, DualNumber.eps_pow_two (R := k)⟩)
  · rintro ⟨g, hg⟩
    have := congrArg (fun φ => φ DualNumber.eps) hg
    simp only [RingHom.comp_apply, RingHom.id_apply] at this
    apply OMA.X217w8E.eps_ne (k := k)
    rw [← this]
    change g (TrivSqZeroExt.fst (DualNumber.eps : DualNumber k)) = 0
    rw [DualNumber.fst_eps, map_zero]
  · intro R _ _ f
    refine ⟨OMA.X217w8E.f_eps R f, ⟨f.comp (TrivSqZeroExt.inlHom k k), OMA.X217w8E.factor R f, ?_⟩⟩
    intro g hg
    refine RingHom.ext fun a => ?_
    rw [← hg]
    rfl
