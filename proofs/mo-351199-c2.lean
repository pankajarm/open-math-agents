import OMAStatements.S_mo_351199_c2
import Mathlib

namespace OMA.S_mo_351199_c2

open Polynomial

theorem cube {K : Type} [Field K] (Z : RatFunc K) (c : K) (h : Z ^ 3 = RatFunc.C c) :
    ∃ z : K, Z = RatFunc.C z := by
  have hi : IsIntegral K[X] Z := by
    refine ⟨X ^ 3 - C (C c), monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp [eval₂_sub, h, RatFunc.algebraMap_C]
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hp : p ^ 3 = C c := by
    apply RatFunc.algebraMap_injective K
    rw [map_pow, h, RatFunc.algebraMap_C]
  have hd : p.natDegree = 0 := by
    have := congrArg natDegree hp
    rw [natDegree_pow, natDegree_C] at this
    omega
  refine ⟨p.coeff 0, ?_⟩
  conv_lhs => rw [eq_C_of_natDegree_eq_zero hd]
  rw [RatFunc.algebraMap_C]

theorem const {K : Type} [Field K] [CharP K 2] (w : K) (hw : w ^ 2 + w + 1 = 0)
    (Y Z : RatFunc K) (h : Y ^ 2 + Y = Z ^ 3) : ∃ y z : K, Y = RatFunc.C y ∧ Z = RatFunc.C z := by
  have h2K : (2 : K) = 0 := CharTwo.two_eq_zero
  have h2 : (2 : RatFunc K) = 0 := by
    have := congrArg (RatFunc.C (K := K)) h2K
    rwa [map_zero, map_ofNat] at this
  have hW : (RatFunc.C w) ^ 2 + RatFunc.C w + 1 = (0 : RatFunc K) := by
    simpa using congrArg (RatFunc.C (K := K)) hw
  suffices H : ∃ y : K, Y = RatFunc.C y by
    obtain ⟨y, hy⟩ := H
    obtain ⟨z, hz⟩ := cube Z (y ^ 2 + y) (by rw [← h, hy]; simp)
    exact ⟨y, z, hy, hz⟩
  have key : (Y + RatFunc.C w) ^ 3 + (Y + RatFunc.C w ^ 2) ^ 3 = Z ^ 3 := by
    rw [← h]
    set ω : RatFunc K := RatFunc.C w with hω
    linear_combination (3*Y^2 + 3*Y*(ω^2-ω+1) + (ω-1)*(ω^3+1) + (ω - 1)) * hW + (1 - 2 * Y^2 - 2*Y + Y^3) * h2
  by_cases hA : Y + RatFunc.C w = 0
  · exact ⟨-w, by rw [map_neg]; linear_combination hA⟩
  by_cases hB : Y + RatFunc.C w ^ 2 = 0
  · exact ⟨-w ^ 2, by rw [map_neg, map_pow]; linear_combination hB⟩
  by_cases hZ : Z = 0
  · rw [hZ] at h
    have : Y * (Y + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact ⟨0, by simpa using h0⟩
    · exact ⟨-1, by rw [map_neg, map_one]; linear_combination h0⟩
  obtain ⟨⟨q, hq⟩, hi⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors K[X])
    (Finset.univ : Finset (Fin 3)) ![Y + RatFunc.C w, Y + RatFunc.C w ^ 2, Z]
  obtain ⟨a, ha⟩ := hi 0 (Finset.mem_univ _)
  obtain ⟨b, hb⟩ := hi 1 (Finset.mem_univ _)
  obtain ⟨c, hc⟩ := hi 2 (Finset.mem_univ _)
  simp only [Algebra.smul_def, Matrix.cons_val] at ha hb hc
  have hq0 : algebraMap K[X] (RatFunc K) q ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hq
  have inj := RatFunc.algebraMap_injective K
  have hQ : (algebraMap K[X] (RatFunc K) a) ^ 3 + (algebraMap K[X] (RatFunc K) b) ^ 3
      = (algebraMap K[X] (RatFunc K) c) ^ 3 := by
    rw [ha, hb, hc]; linear_combination (algebraMap K[X] (RatFunc K) q) ^ 3 * key
  have hchar : ((3 : ℕ) : K) ≠ 0 := by
    have : ((3 : ℕ) : K) = 1 := by push_cast; linear_combination h2K
    rw [this]; exact one_ne_zero
  obtain ⟨g, a', b', c', ⟨e1, e2, e3⟩, u1, u2, u3⟩ :=
    fermatLastTheoremWith'_polynomial (k := K) (n := 3) le_rfl hchar a b c
      (fun h0 => by rw [h0, map_zero] at ha; exact mul_ne_zero hq0 hA ha.symm)
      (fun h0 => by rw [h0, map_zero] at hb; exact mul_ne_zero hq0 hB hb.symm)
      (fun h0 => by rw [h0, map_zero] at hc; exact mul_ne_zero hq0 hZ hc.symm)
      (inj (by simpa only [map_add, map_pow] using hQ))
  obtain ⟨α, hα, rfl⟩ := isUnit_iff.mp u1
  obtain ⟨β, hβ, rfl⟩ := isUnit_iff.mp u2
  have hr : RatFunc.C β * (Y + RatFunc.C w) = RatFunc.C α * (Y + RatFunc.C w ^ 2) := by
    apply mul_left_cancel₀ hq0
    have l1 : algebraMap K[X] (RatFunc K) (C β * a) = algebraMap K[X] (RatFunc K) (C α * b) := by
      rw [e1, e2]; congr 1; ring
    rw [map_mul, map_mul, ha, hb, RatFunc.algebraMap_C, RatFunc.algebraMap_C] at l1
    linear_combination l1
  have hne : β - α ≠ 0 := by
    intro h0
    have h1 : α = β := by linear_combination -h0
    rw [h1] at hr
    have hβ' : RatFunc.C β ≠ 0 := by simpa using hβ.ne_zero
    have h3 := mul_left_cancel₀ hβ' hr
    have h4 : RatFunc.C w = RatFunc.C (w ^ 2) := by rw [map_pow]; linear_combination h3
    have h5 : w = w ^ 2 := RatFunc.C_injective h4
    have : (1 : K) = 0 := by linear_combination hw + h5 - w * h2K
    exact one_ne_zero this
  have hne' : RatFunc.C (β - α) ≠ 0 := (_root_.map_ne_zero _).mpr hne
  refine ⟨(α * w ^ 2 - β * w) / (β - α), ?_⟩
  rw [map_div₀, eq_div_iff hne']
  simp only [map_sub, map_mul, map_pow]
  linear_combination hr

end OMA.S_mo_351199_c2

open Polynomial
open OMA.S_mo_351199_c2

theorem OMA.solution : type_of% @OMA.S_mo_351199_c2.main := by
  intro k _ _ _ W
  refine ⟨by simp [LangDegrees, W], ?_, ?_⟩
  · intro t ht
    rw [WeierstrassCurve.isElliptic_iff]
    have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
    have : (W.map (evalRingHom t)).Δ = t ^ 12 := by
      simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination (-14 * t^12) * h2
    rw [this]
    exact (pow_ne_zero _ ht).isUnit
  · rintro ⟨e, he⟩
    obtain ⟨w, hw⟩ : ∃ w : k, w ^ 2 + w + 1 = 0 := by
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ 2 + X + 1 : k[X]) (by
        have : (X ^ 2 + X + 1 : k[X]).degree = 2 := by compute_degree!
        rw [this]; decide)
      exact ⟨w, by simpa using hw⟩
    let V := (W.map (algebraMap k[X] (RatFunc k))).toAffine
    let Q := algebraMap V.CoordinateRing V.FunctionField
    let x : SurfaceField W := Q (WeierstrassCurve.Affine.CoordinateRing.mk V (C X))
    let y : SurfaceField W := Q (WeierstrassCurve.Affine.CoordinateRing.mk V X)
    let t : SurfaceField W := baseMap W RatFunc.X
    have ht : t ≠ 0 := by
      intro h0
      exact RatFunc.X_ne_zero ((map_eq_zero (baseMap W)).mp h0)
    have hQt : Q (algebraMap (RatFunc k) V.CoordinateRing RatFunc.X) = t :=
      (IsScalarTower.algebraMap_apply (RatFunc k) V.CoordinateRing V.FunctionField _).symm
    have hQ0 : Q (WeierstrassCurve.Affine.CoordinateRing.mk V
        (X ^ 2 + C (C (RatFunc.X ^ 3)) * X - C X ^ 3)) = 0 := by
      have hV : V.polynomial = X ^ 2 + C (C (RatFunc.X ^ 3)) * X - C X ^ 3 := by
        simp [V, W, WeierstrassCurve.Affine.polynomial, RatFunc.algebraMap_X]
      have h0 : WeierstrassCurve.Affine.CoordinateRing.mk V V.polynomial = 0 := AdjoinRoot.mk_self
      have h1 := congrArg Q (((congrArg (WeierstrassCurve.Affine.CoordinateRing.mk V) hV).symm).trans h0)
      rwa [map_zero] at h1
    have heq : y ^ 2 + t ^ 3 * y = x ^ 3 := by
      have h1 := hQ0
      simp only [map_sub, map_add, map_mul, map_pow] at h1
      have h3 : Q (WeierstrassCurve.Affine.CoordinateRing.mk V (C (C RatFunc.X))) = t := by
        rw [← hQt]; rfl
      rw [h3] at h1
      exact sub_eq_zero.mp h1
    have h6 : (y / t ^ 3) ^ 2 + y / t ^ 3 = (x / t ^ 2) ^ 3 := by
      field_simp
      linear_combination heq
    have h7 : (e (y / t ^ 3)) ^ 2 + e (y / t ^ 3) = (e (x / t ^ 2)) ^ 3 := by
      rw [← map_pow e, ← map_pow e, ← map_add e, h6]
    have hw' : (RatFunc.C w) ^ 2 + RatFunc.C w + 1 = (0 : RatFunc k) := by
      simpa using congrArg (RatFunc.C (K := k)) hw
    have : CharP (RatFunc k) 2 := charP_of_injective_ringHom (RatFunc.C_injective (K := k)) 2
    obtain ⟨y₁, x₁, hy₁, hx₁⟩ := const (K := RatFunc k) (RatFunc.C w) hw' _ _ h7
    have h8 : y₁ ^ 2 + y₁ = x₁ ^ 3 := by
      apply RatFunc.C_injective (K := RatFunc k)
      rw [map_add, map_pow, map_pow, ← hy₁, ← hx₁, h7]
    obtain ⟨c, -, hc, -⟩ := const w hw _ _ h8
    have h9 : y / t ^ 3 = baseMap W (RatFunc.C c) := by
      apply e.injective
      rw [he, hy₁, hc]
    have h10 : y = Q (algebraMap (RatFunc k) V.CoordinateRing (RatFunc.C c * RatFunc.X ^ 3)) := by
      have : y = baseMap W (RatFunc.C c) * t ^ 3 := by
        rw [← h9]; field_simp
      rw [this, ← map_pow, ← map_mul]
      exact (IsScalarTower.algebraMap_apply (RatFunc k) V.CoordinateRing V.FunctionField _)
    have h11 := IsFractionRing.injective V.CoordinateRing V.FunctionField h10
    have h12 := (WeierstrassCurve.Affine.CoordinateRing.smul_basis_eq_zero (W' := V)
      (p := -C (RatFunc.C c * RatFunc.X ^ 3)) (q := 1) (by
        rw [one_smul, h11, neg_smul, Algebra.smul_def, mul_one]
        exact neg_add_cancel _)).2
    exact one_ne_zero h12

