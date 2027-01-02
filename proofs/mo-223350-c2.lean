import OMAStatements.S_mo_223350_c2
import Mathlib

namespace P223350
open OMA.S_mo_223350_c2

section
variable {K L V ι : Type} [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V] [LieRingModule L V]
  [LieModule K L V] [Fintype ι] [DecidableEq ι]

/-- the Casimir tensor is invariant -/
lemma invariant (B : L →ₗ[K] L →ₗ[K] K) (e e' : Module.Basis ι K L)
    (hB : ∀ x y z : L, B ⁅x, y⁆ z = - B y ⁅x, z⁆) (hd : ∀ i j, B (e i) (e' j) = if i = j then 1 else 0)
    (F : L →ₗ[K] L →ₗ[K] V) (x : L) : ∑ i, (F ⁅x, e i⁆ (e' i) + F (e i) ⁅x, e' i⁆) = 0 := by
  have h1 : ∀ u : L, u = ∑ j, B u (e' j) • e j := by
    intro u
    have : ∀ j, B u (e' j) = e.repr u j := by
      intro j
      have : B.flip (e' j) = e.coord j := e.ext fun i => by simp [hd, Finsupp.single_apply]
      exact congrArg (fun g : L →ₗ[K] K => g u) this
    simp_rw [this]; exact (e.sum_repr u).symm
  have h2 : ∀ u : L, u = ∑ j, B (e j) u • e' j := by
    intro u
    have : ∀ j, B (e j) u = e'.repr u j := by
      intro j
      have : B (e j) = e'.coord j := e'.ext fun i => by simp [hd, Finsupp.single_apply, eq_comm]
      exact congrArg (fun g : L →ₗ[K] K => g u) this
    simp_rw [this]; exact (e'.sum_repr u).symm
  have a1 : ∀ i, F ⁅x, e i⁆ (e' i) = ∑ j, B ⁅x, e i⁆ (e' j) • F (e j) (e' i) := by
    intro i
    conv_lhs => rw [h1 ⁅x, e i⁆]
    simp
  have a2 : ∀ i, F (e i) ⁅x, e' i⁆ = ∑ j, B (e j) ⁅x, e' i⁆ • F (e i) (e' j) := by
    intro i
    conv_lhs => rw [h2 ⁅x, e' i⁆]
    simp
  rw [Finset.sum_add_distrib]
  simp_rw [a1, a2]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hB, neg_smul, neg_add_cancel]

lemma key (B : L →ₗ[K] L →ₗ[K] K) (e e' : Module.Basis ι K L)
    (hB : ∀ x y z : L, B ⁅x, y⁆ z = - B y ⁅x, z⁆) (hd : ∀ i j, B (e i) (e' j) = if i = j then 1 else 0)
    (c : L →ₗ[K] V) (hc : IsCocycle c) (x : L) : casimir e e' (c x) = ⁅x, ∑ i, ⁅e i, c (e' i)⁆⁆ := by
  let F : L →ₗ[K] L →ₗ[K] V := LinearMap.mk₂ K (fun u w => ⁅u, c w⁆) (by simp) (by simp) (by simp) (by simp)
  have h := invariant B e e' hB hd F x
  rw [lie_sum, casimir, ← sub_eq_zero, ← neg_eq_zero, neg_sub, ← Finset.sum_sub_distrib, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⁅x, ⁅e i, c (e' i)⁆⁆ - ⁅e i, ⁅e' i, c x⁆⁆ = ⁅⁅x, e i⁆, c (e' i)⁆ + ⁅e i, c ⁅x, e' i⁆⁆
  rw [hc x (e' i), lie_sub, leibniz_lie x (e i)]
  abel

lemma casimir_lie (B : L →ₗ[K] L →ₗ[K] K) (e e' : Module.Basis ι K L)
    (hB : ∀ x y z : L, B ⁅x, y⁆ z = - B y ⁅x, z⁆) (hd : ∀ i j, B (e i) (e' j) = if i = j then 1 else 0)
    (x : L) (v : V) : casimir e e' ⁅x, v⁆ = ⁅x, casimir e e' v⁆ := by
  let c : L →ₗ[K] V := { toFun := fun x => ⁅x, v⁆, map_add' := by simp, map_smul' := by simp }
  exact key B e e' hB hd c (fun x y => by simp [c]) x

lemma vanish (B : L →ₗ[K] L →ₗ[K] K) (e e' : Module.Basis ι K L)
    (hB : ∀ x y z : L, B ⁅x, y⁆ z = - B y ⁅x, z⁆) (hd : ∀ i j, B (e i) (e' j) = if i = j then 1 else 0)
    (hb : Function.Bijective (casimir (V := V) e e')) (c : L →ₗ[K] V) (hc : IsCocycle c) :
    ∃ v : V, ∀ x, c x = ⁅x, v⁆ := by
  obtain ⟨v, hv⟩ := hb.2 (∑ i, ⁅e i, c (e' i)⁆)
  refine ⟨v, fun x => hb.1 ?_⟩
  rw [key B e e' hB hd c hc, casimir_lie B e e' hB hd, hv]
end

end P223350

open P223350 OMA.S_mo_223350_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_223350_c2.main := by
  refine ⟨?_, ?_⟩
  · intro K L V ι _ _ _ _ _ _ _ _ _ B e e' hB hd
    exact ⟨fun c hc x => key B e e' hB hd c hc x, fun hb c hc => vanish B e e' hB hd hb c hc⟩
  · intro L V ι _ _ _ _ _ _ _ _ _ B e hB hd hs
    have h1 : ∀ v : V, - inner ℝ (casimir e e v) v = ∑ i, ‖⁅e i, v⁆‖ ^ 2 := by
      intro v
      rw [casimir, sum_inner, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs, neg_neg, real_inner_self_eq_norm_sq]
    refine ⟨h1, fun h0 => vanish B e e hB hd ?_⟩
    let Ω : V →ₗ[ℝ] V :=
      { toFun := casimir e e
        map_add' := fun v w => by simp [casimir, Finset.sum_add_distrib]
        map_smul' := fun r v => by simp [casimir, Finset.smul_sum] }
    have hinj : Function.Injective Ω := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h2 := h1 v
      rw [show casimir e e v = 0 from hv, inner_zero_left, neg_zero, eq_comm,
        Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at h2
      refine h0 v fun x => ?_
      rw [← e.sum_repr x, _root_.sum_lie]
      refine Finset.sum_eq_zero fun i hi => ?_
      have := h2 i hi
      rw [smul_lie, norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this), smul_zero]
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
