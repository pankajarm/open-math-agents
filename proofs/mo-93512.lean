import OMAStatements.S_mo_93512
import Mathlib

namespace OMA_H_O
open OMA.S_mo_93512

theorem fwd (M : Type) [AddCommGroup M] (B : M →+ M →+ ℤ) (hs : ∀ x y, B x y = B y x)
    (v : M) (hv : Odd (B v v)) :
    IsoForm (osum (fun x y => B x y) hyp) (osum (fun x y => B x y) pm) := by
  obtain ⟨k, hk⟩ := hv
  refine ⟨{ toFun := fun x => (x.1 + x.2.2 • v, (x.2.1 - B x.1 v - x.2.2 * (k+1) + x.2.2, x.2.1 - B x.1 v - x.2.2 * (k+1)))
            invFun := fun x => (x.1 - (x.2.1 - x.2.2) • v, (x.2.2 + B (x.1 - (x.2.1 - x.2.2) • v) v + (x.2.1 - x.2.2) * (k+1), x.2.1 - x.2.2))
            left_inv := ?_
            right_inv := ?_
            map_add' := ?_ }, ?_⟩
  · rintro ⟨m, a, b⟩
    simp
    ring
  · rintro ⟨m, a, b⟩
    simp
    constructor <;> ring
  · rintro ⟨m, a, b⟩ ⟨m', a', b'⟩
    simp only [Prod.mk_add_mk, Prod.mk.injEq, map_add, AddMonoidHom.add_apply, add_smul]
    refine ⟨by abel, by ring, by ring⟩
  · rintro ⟨m, a, b⟩ ⟨m', a', b'⟩
    simp only [osum, hyp, pm, AddEquiv.coe_mk, Equiv.coe_fn_mk, map_add, AddMonoidHom.add_apply, map_zsmul, AddMonoidHom.smul_apply, AddMonoidHom.coe_smul, Pi.smul_apply, smul_eq_mul, hk, hs v m']
    ring

end OMA_H_O

open OMA.S_mo_93512 in
theorem OMA.solution : type_of% @OMA.S_mo_93512.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M _ B hs
    constructor
    · rintro ⟨e, he⟩
      obtain ⟨⟨m, a, b⟩, hy⟩ := e.surjective (0, (1, 0))
      have h := he (m, a, b) (m, a, b)
      rw [hy] at h
      simp [osum, hyp, pm] at h
      exact ⟨m, -(a*b), by linarith [mul_comm a b]⟩
    · rintro ⟨v, hv⟩
      exact OMA_H_O.fwd M B hs v hv
  · exact OMA_H_O.fwd ℤ (AddMonoidHom.mul) (fun x y => mul_comm x y) 1 ⟨0, by simp⟩
  · rintro ⟨e, he⟩
    obtain ⟨⟨a, b⟩, hy⟩ := e.surjective (1, 0)
    have h := he (a, b) (a, b)
    rw [hy] at h
    simp [hyp, pm] at h
    have := mul_comm a b
    omega
  · intro S _ a b c h hab
    refine ⟨fun ι => ⟨fun e => hab ?_⟩, fun G _ f => ?_⟩
    · apply e.injective
      have := congrArg e h
      rw [map_add, map_add] at this
      exact add_right_cancel this
    · have := congrArg f h
      rw [map_add, map_add] at this
      exact add_right_cancel this
