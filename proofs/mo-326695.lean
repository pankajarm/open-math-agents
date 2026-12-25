import OMAStatements.S_mo_326695
import Mathlib

open CategoryTheory

namespace OMA_H_S

theorem lin (H : Type) [AddCommGroup H] [Module ℚ H] (h2 : Module.finrank ℚ H = 2)
    (A B : Module.End ℚ H) (hA : A * A = -1) (hB : B * B = -1) (hAB : A * B = -(B * A)) : False := by
  have : Module.Finite ℚ H := Module.finite_of_finrank_eq_succ h2
  have : Nontrivial H := Module.nontrivial_of_finrank_eq_succ h2
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hAv : ∀ x, A (A x) = -x := fun x => by
    have := LinearMap.congr_fun hA x
    simpa using this
  have hBv : ∀ x, B (B x) = -x := fun x => by
    have := LinearMap.congr_fun hB x
    simpa using this
  have hABv : ∀ x, A (B x) = -(B (A x)) := fun x => by
    have := LinearMap.congr_fun hAB x
    simpa using this
  have sq : ∀ c d : ℚ, c ^ 2 + d ^ 2 = 0 → c = 0 ∧ d = 0 := by
    intro c d h
    have hc : c ^ 2 = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    have hd : d ^ 2 = 0 := by nlinarith [sq_nonneg c, sq_nonneg d]
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 hc, pow_eq_zero_iff two_ne_zero |>.1 hd⟩
  have li : LinearIndependent ℚ ![v, A v] := by
    rw [LinearIndependent.pair_iff]
    intro c d h
    have h' := congrArg A h
    rw [map_add, map_smul, map_smul, hAv, map_zero] at h'
    have : (c ^ 2 + d ^ 2) • v = 0 := by
      have e : (c ^ 2 + d ^ 2) • v = c • (c • v + d • A v) - d • (c • A v + d • -v) := by module
      rw [e, h, h']
      simp
    exact sq c d ((smul_eq_zero.1 this).resolve_right hv)
  have sp := li.span_eq_top_of_card_eq_finrank (by simp [h2])
  have mem : B v ∈ Submodule.span ℚ ({v, A v} : Set H) := by
    have : Set.range ![v, A v] = {v, A v} := by simp [Set.pair_comm]
    rw [← this, sp]
    trivial
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 mem
  have hBA : B (A v) = -(A (B v)) := by rw [hABv, neg_neg]
  have h1 := hBv v
  rw [← hab] at h1
  rw [map_add, map_smul, map_smul, hBA, ← hab, map_add, map_smul, map_smul, hAv] at h1
  have : (a ^ 2 + b ^ 2 + 1) • v = 0 := by
    have e : (a ^ 2 + b ^ 2 + 1) • v =
        (a • (a • v + b • A v) + b • -(a • A v + b • -v)) - (-v) := by module
    rw [e, h1, sub_self]
  have := (smul_eq_zero.1 this).resolve_right hv
  nlinarith [sq_nonneg a, sq_nonneg b]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_326695.main := by
  intro k _ _ w hw
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have h3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hΔ : (OMA.S_mo_326695.curve k).Δ = 1 := by
    simp [OMA.S_mo_326695.curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination (-14 : k) * h2
  have hell : (OMA.S_mo_326695.curve k).IsElliptic := ⟨by rw [hΔ]; exact isUnit_one⟩
  refine ⟨⟨hell, ?_⟩, ?_⟩
  · have : (OMA.S_mo_326695.curve k).c₄ = 0 := by
      simp [OMA.S_mo_326695.curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    simp [WeierstrassCurve.j, this]
  have mem : ∀ r s t : k, 3 * r - s ^ 2 = 0 → 1 + 2 * t = 1 → -s + 3 * r ^ 2 - 2 * s * t = 0 →
      r ^ 3 - t - t ^ 2 = 0 →
      (⟨1, r, s, t⟩ : WeierstrassCurve.VariableChange k) ∈
        MulAction.stabilizer (WeierstrassCurve.VariableChange k) (OMA.S_mo_326695.curve k) := by
    intro r s t e2 e3 e4 e6
    rw [MulAction.mem_stabilizer_iff]
    rw [WeierstrassCurve.variableChange_def]
    ext
    · simp [OMA.S_mo_326695.curve]
      exact Or.inl h2
    · simp [OMA.S_mo_326695.curve]
      linear_combination e2
    · simp [OMA.S_mo_326695.curve]
      exact Or.inl h2
    · simp [OMA.S_mo_326695.curve]
      linear_combination e4
    · simp [OMA.S_mo_326695.curve]
      linear_combination e6
  let neg : OMA.S_mo_326695.AutE k := ⟨⟨1, 0, 0, 1⟩, mem 0 0 1 (by ring) (by linear_combination h2)
    (by ring) (by linear_combination (-1 : k) * h2)⟩
  let i : OMA.S_mo_326695.AutE k := ⟨⟨1, 1, 1, w⟩, mem 1 1 w (by linear_combination h2)
    (by linear_combination w * h2) (by linear_combination (1 - w) * h2)
    (by linear_combination h2 - hw)⟩
  let j : OMA.S_mo_326695.AutE k := ⟨⟨1, w ^ 2, w, w⟩, mem (w^2) w w (by linear_combination w^2 * h2)
    (by linear_combination w * h2)
    (by linear_combination (3 * w) * h3 + (w - w^2) * h2)
    (by linear_combination (w^3 + 1) * h3 - hw + h2)⟩
  have ii : i * i = neg := by
    apply Subtype.ext
    change (_ : WeierstrassCurve.VariableChange k) * _ = _
    ext <;> simp [i, neg, WeierstrassCurve.VariableChange.mul_def]
    · linear_combination h2
    · linear_combination h2
    · linear_combination w * h2
  have jj : j * j = neg := by
    apply Subtype.ext
    change (_ : WeierstrassCurve.VariableChange k) * _ = _
    ext <;> simp [j, neg, WeierstrassCurve.VariableChange.mul_def]
    · linear_combination w^2 * h2
    · linear_combination w * h2
    · linear_combination h3 + w * h2
  have ij : i * j = neg * (j * i) := by
    apply Subtype.ext
    change (_ : WeierstrassCurve.VariableChange k) * _ = _ * ((_ : WeierstrassCurve.VariableChange k) * _)
    ext <;> simp [i, j, neg, WeierstrassCurve.VariableChange.mul_def]
    · ring
    · ring
    linear_combination w * h2 - hw
  refine ⟨neg, ?_, ?_⟩
  · intro x y
    constructor
    · simp [neg, OMA.S_mo_326695.curve, WeierstrassCurve.Affine.negY]
      linear_combination (-y - 1) * h2
    · simp [neg]
  intro K _ _ n Y ⟨hd, hn⟩
  rw [Module.finrank_baseChange] at hd
  let φ : OMA.S_mo_326695.AutE k → Module.End ℚ
      ((OMA.S_mo_326695.HQ n).obj (Y.obj (SingleObj.star _))) := fun g =>
    ((OMA.S_mo_326695.HQ n).map (Y.map
      (show SingleObj.star (OMA.S_mo_326695.AutE k) ⟶ SingleObj.star (OMA.S_mo_326695.AutE k)
        from g))).hom
  have φm : ∀ a b, φ (a * b) = φ a * φ b := by
    intro a b
    have : (show SingleObj.star (OMA.S_mo_326695.AutE k) ⟶ SingleObj.star _ from a * b) =
        (show SingleObj.star (OMA.S_mo_326695.AutE k) ⟶ SingleObj.star _ from b) ≫
        (show SingleObj.star (OMA.S_mo_326695.AutE k) ⟶ SingleObj.star _ from a) := rfl
    have e := congrArg (fun m => ((OMA.S_mo_326695.HQ n).map (Y.map m)).hom) this
    simp only [Functor.map_comp, ModuleCat.hom_comp] at e
    exact e
  have φn : φ neg = -1 := by
    apply LinearMap.ext
    intro v
    have h := LinearMap.congr_fun hn ((1 : K) ⊗ₜ[ℚ] v)
    rw [LinearMap.baseChange_tmul, LinearMap.neg_apply, LinearMap.id_apply,
      ← TensorProduct.tmul_neg] at h
    exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := ℚ) (B := K) _ h
  refine OMA_H_S.lin _ hd (φ i) (φ j) ?_ ?_ ?_
  · rw [← φm, ii, φn]
  · rw [← φm, jj, φn]
  · rw [← φm, ij, φm, φn, φm, neg_one_mul]
