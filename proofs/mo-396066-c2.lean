import OMAStatements.S_mo_396066_c2
import Mathlib

namespace PfMO396066
open OMA.S_mo_396066_c2

lemma comm_mk {n : ℕ} (a b : F n) :
    (QuotientGroup.mk (a * b * a⁻¹) : Q n 1) = QuotientGroup.mk b := by
  rw [QuotientGroup.eq]
  have : (a * b * a⁻¹)⁻¹ * b = a * b⁻¹ * a⁻¹ * b⁻¹⁻¹ := by group
  rw [this]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b⁻¹)

lemma gen_mk {n : ℕ} (p : Adj n) (t : Fin n) :
    artin n 1 (FreeGroup.of p) (QuotientGroup.mk (FreeGroup.of t)) =
      QuotientGroup.mk (FreeGroup.of (perm n (FreeGroup.of p) t)) := by
  rcases p with ⟨⟨i, j⟩, h⟩
  have hij : i ≠ j := by intro e; subst j; simp at h
  simp only [artin, perm, FreeGroup.lift_apply_of]
  change QuotientGroup.mk (twist i j (FreeGroup.of t)) = _
  simp only [twist, FreeGroup.lift_apply_of]
  by_cases a : t = i
  · subst t; simp [Equiv.swap_apply_left]; rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]; exact comm_mk _ _
  · by_cases b : t = j
    · subst t; simp [Equiv.swap_apply_right, a]
    · simp [a, b, Equiv.swap_apply_of_ne_of_ne a b]

lemma act {n : ℕ} (w : W n) : ∀ t : Fin n, artin n 1 w (QuotientGroup.mk (FreeGroup.of t)) =
    QuotientGroup.mk (FreeGroup.of (perm n w t)) := by
  induction w using FreeGroup.induction_on with
  | C1 => intro t; rfl
  | of p => exact gen_mk p
  | inv_of p ih =>
    intro t
    have h := gen_mk p ((perm n (FreeGroup.of p))⁻¹ t)
    rw [show (perm n (FreeGroup.of p)) ((perm n (FreeGroup.of p))⁻¹ t) = t from Equiv.apply_symm_apply _ t] at h
    rw [map_inv, map_inv, MulAut.inv_apply, ← h, MulEquiv.symm_apply_apply]
  | mul a b iha ihb =>
    intro t
    rw [map_mul, map_mul, MulAut.mul_apply, ihb, iha]
    rfl

end PfMO396066

open OMA.S_mo_396066_c2 PfMO396066 in
theorem OMA.solution : type_of% @OMA.S_mo_396066_c2.main := by
  intro n
  refine ⟨act, fun w hw => ?_⟩
  rw [MonoidHom.mem_ker] at hw
  have hsurj : Function.Surjective (QuotientGroup.mk : F n → Q n 1) := QuotientGroup.mk_surjective
  have hom : ((artin n 1 w : Q n 1 →* Q n 1).comp (QuotientGroup.mk' _)) = QuotientGroup.mk' _ := by
    apply FreeGroup.ext_hom
    intro t
    change artin n 1 w (QuotientGroup.mk (FreeGroup.of t)) = QuotientGroup.mk (FreeGroup.of t)
    rw [act, hw]; rfl
  ext x
  obtain ⟨y, rfl⟩ := hsurj x
  exact DFunLike.congr_fun hom y
