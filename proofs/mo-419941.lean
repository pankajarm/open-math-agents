import OMAStatements.S_mo_419941
import Mathlib

-- Credit: @pankajarm
-- Proof: the Haar functional q -> int q(U) conj(det U)^m is computed on generating polynomials
-- (sum_v y_v U_v)^K, which are det^m-equivariant in y; a polynomial vanishing on U(n) is zero
-- (Cayley transform + real points), so the generating polynomial is a multiple of det^m.

open Matrix MvPolynomial MeasureTheory
open scoped ComplexConjugate ComplexOrder

noncomputable section
namespace OMA.X335W1
open OMA.S_mo_419941

theorem skew_unit {n : ℕ} (A : Mat n) (hA : Aᴴ = -A) : IsUnit (1 + A).det := by
  have h : (1 + A)ᴴ * (1 + A) = 1 + Aᴴ * A := by
    rw [conjTranspose_add, conjTranspose_one, hA]; noncomm_ring
  have hpd : (1 + Aᴴ * A).PosDef :=
    Matrix.PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self A)
  have h2 : IsUnit ((1 + A)ᴴ * (1 + A)).det := by
    rw [h]; exact (isUnit_iff_isUnit_det _).mp hpd.isUnit
  rw [det_mul] at h2
  exact (IsUnit.mul_iff.mp h2).2

theorem cayley_mem {n : ℕ} (A : Mat n) (hA : Aᴴ = -A) :
    (1 - A) * (1 + A)⁻¹ ∈ unitaryGroup (Fin n) ℂ := by
  have hu := skew_unit A hA
  have hs : (1 + A)ᴴ = 1 - A := by
    rw [conjTranspose_add, conjTranspose_one, hA, sub_eq_add_neg]
  have hs2 : (1 - A)ᴴ = 1 + A := by
    rw [conjTranspose_sub, conjTranspose_one, hA, sub_neg_eq_add]
  have hu' : IsUnit (1 - A).det := by
    rw [← hs, det_conjTranspose]; exact hu.star
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_nonsing_inv,
    hs, hs2]
  have hc : (1 + A)⁻¹ * (1 - A)⁻¹ = (1 - A)⁻¹ * (1 + A)⁻¹ := by
    rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev]; congr 1; noncomm_ring
  calc (1 - A) * (1 + A)⁻¹ * ((1 - A)⁻¹ * (1 + A))
      = (1 - A) * ((1 + A)⁻¹ * (1 - A)⁻¹) * (1 + A) := by simp only [Matrix.mul_assoc]
    _ = ((1 - A) * (1 - A)⁻¹) * ((1 + A)⁻¹ * (1 + A)) := by
        rw [hc]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mul_nonsing_inv _ hu', nonsing_inv_mul _ hu, Matrix.mul_one]

theorem cayley_inv {n : ℕ} (Z : Mat n) (hZ : IsUnit (1 + Z).det) :
    IsUnit (1 + (1 - Z) * (1 + Z)⁻¹).det ∧
      (1 - (1 - Z) * (1 + Z)⁻¹) * (1 + (1 - Z) * (1 + Z)⁻¹)⁻¹ = Z := by
  have e1 : 1 + (1 - Z) * (1 + Z)⁻¹ = (2 : ℂ) • (1 + Z)⁻¹ := by
    have : (1 : Mat n) = (1 + Z) * (1 + Z)⁻¹ := (mul_nonsing_inv _ hZ).symm
    calc 1 + (1 - Z) * (1 + Z)⁻¹ = (1 + Z) * (1 + Z)⁻¹ + (1 - Z) * (1 + Z)⁻¹ := by
          rw [← this]
      _ = ((1 + Z) + (1 - Z)) * (1 + Z)⁻¹ := by rw [← Matrix.add_mul]
      _ = (2 : ℂ) • (1 + Z)⁻¹ := by
          rw [show (1 + Z) + (1 - Z) = (2 : ℂ) • (1 : Mat n) by
            rw [two_smul]; abel, Matrix.smul_mul, Matrix.one_mul]
  have e2 : 1 - (1 - Z) * (1 + Z)⁻¹ = (2 : ℂ) • (Z * (1 + Z)⁻¹) := by
    have : (1 : Mat n) = (1 + Z) * (1 + Z)⁻¹ := (mul_nonsing_inv _ hZ).symm
    calc 1 - (1 - Z) * (1 + Z)⁻¹ = (1 + Z) * (1 + Z)⁻¹ - (1 - Z) * (1 + Z)⁻¹ := by
          rw [← this]
      _ = ((1 + Z) - (1 - Z)) * (1 + Z)⁻¹ := by rw [← Matrix.sub_mul]
      _ = (2 : ℂ) • (Z * (1 + Z)⁻¹) := by
          rw [show (1 + Z) - (1 - Z) = (2 : ℂ) • Z by rw [two_smul]; abel, Matrix.smul_mul]
  have e3 : (1 + (1 - Z) * (1 + Z)⁻¹) * ((1 / 2 : ℂ) • (1 + Z)) = 1 := by
    rw [e1, Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ hZ, smul_smul]
    norm_num
  refine ⟨isUnit_det_of_right_inverse e3, ?_⟩
  rw [inv_eq_right_inv e3, e2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
    nonsing_inv_mul _ hZ, Matrix.mul_one]
  norm_num


def ev {n : ℕ} (U : G n) : (Fin n × Fin n) → ℂ := fun p => (U : Mat n) p.1 p.2

abbrev Sg (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n)

def Aof {n : ℕ} (x : Sg n → ℂ) : Mat n :=
  Matrix.of fun i j => x (Sum.inl (i, j)) - x (Sum.inl (j, i)) +
    Complex.I * (x (Sum.inr (i, j)) + x (Sum.inr (j, i)))

def Apoly (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Sg n) ℂ) :=
  Matrix.of fun i j => X (Sum.inl (i, j)) - X (Sum.inl (j, i)) +
    C Complex.I * (X (Sum.inr (i, j)) + X (Sum.inr (j, i)))

theorem map_Apoly {n : ℕ} (x : Sg n → ℂ) : (eval x).mapMatrix (Apoly n) = Aof x := by
  ext i j; simp [Apoly, Aof]

def Mpoly (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Sg n) ℂ) :=
  (1 - Apoly n) * adjugate (1 + Apoly n)

def dpoly (n : ℕ) : MvPolynomial (Sg n) ℂ := det (1 + Apoly n)

def Qp {n : ℕ} (p : P n) : MvPolynomial (Sg n) ℂ :=
  ∑ a ∈ p.support, C (coeff a p) * (∏ v : Fin n × Fin n, Mpoly n v.1 v.2 ^ a v) *
    dpoly n ^ (p.totalDegree - ∑ v, a v)

theorem eval_eq' {σ : Type*} [Fintype σ] (x : σ → ℂ) (p : MvPolynomial σ ℂ) :
    eval x p = ∑ a ∈ p.support, coeff a p * ∏ v, x v ^ a v := by
  rw [eval_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  exact Finset.prod_subset (Finset.subset_univ _) fun v _ hv => by
    simp [Finsupp.notMem_support_iff.mp hv]

theorem deg_le {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) {a : σ →₀ ℕ}
    (ha : a ∈ p.support) : ∑ v, a v ≤ p.totalDegree := by
  have := le_totalDegree ha
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

theorem eval_Qp {n : ℕ} (p : P n) (x : Sg n → ℂ) (hd : IsUnit (det (1 + Aof x))) :
    eval x (Qp p) = det (1 + Aof x) ^ p.totalDegree *
      eval (fun v => ((1 - Aof x) * (1 + Aof x)⁻¹) v.1 v.2) p := by
  set A := Aof x
  set c := (1 - A) * (1 + A)⁻¹
  have hadj : adjugate (1 + A) = det (1 + A) • (1 + A)⁻¹ := by
    calc adjugate (1 + A) = adjugate (1 + A) * ((1 + A) * (1 + A)⁻¹) := by
          rw [mul_nonsing_inv _ hd, Matrix.mul_one]
      _ = (adjugate (1 + A) * (1 + A)) * (1 + A)⁻¹ := by rw [Matrix.mul_assoc]
      _ = _ := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hM : ∀ i j, eval x (Mpoly n i j) = det (1 + A) * c i j := by
    intro i j
    have : (eval x).mapMatrix (Mpoly n) = det (1 + A) • c := by
      simp only [Mpoly, map_mul, map_sub, map_one, map_add, RingHom.map_adjugate, map_Apoly]
      rw [hadj, Matrix.mul_smul]
    have h2 := congrFun (congrFun this i) j
    simpa using h2
  have hdp : eval x (dpoly n) = det (1 + A) := by
    simp only [dpoly, RingHom.map_det, map_add, map_one, map_Apoly]; rfl
  rw [Qp, map_sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [map_mul, map_pow, map_prod, eval_C, hM, hdp, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  have hle := deg_le p ha
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  ring

theorem zariski {n : ℕ} (p : P n) (hp : ∀ W : G n, eval (ev W) p = 0) : p = 0 := by
  have hQ : Qp p = 0 := by
    refine MvPolynomial.funext_set (s := fun _ => Set.range Complex.ofReal)
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) ?_
    intro x hx
    have hreal : ∀ v, conj (x v) = x v := fun v => by
      obtain ⟨r, hr⟩ := hx v (Set.mem_univ _)
      rw [← hr]; exact Complex.conj_ofReal r
    have hsk : (Aof x)ᴴ = -(Aof x) := by
      ext i j
      rw [conjTranspose_apply, Matrix.neg_apply]
      simp only [Aof, of_apply, Complex.star_def, map_add,
        map_sub, map_mul, Complex.conj_I, hreal]
      ring
    rw [eval_Qp p x (skew_unit _ hsk), map_zero]
    rw [show (fun v : Fin n × Fin n => ((1 - Aof x) * (1 + Aof x)⁻¹) v.1 v.2) =
      ev ⟨_, cayley_mem _ hsk⟩ from rfl, hp, mul_zero]
  have hZ : ∀ Z : Mat n, IsUnit (1 + Z).det → eval (fun v => Z v.1 v.2) p = 0 := by
    intro Z hZu
    obtain ⟨hBu, hcB⟩ := cayley_inv Z hZu
    set B := (1 - Z) * (1 + Z)⁻¹
    let x : Sg n → ℂ := fun s => match s with
      | Sum.inl v => (B v.1 v.2 - B v.2 v.1) / 4
      | Sum.inr v => -Complex.I * (B v.1 v.2 + B v.2 v.1) / 4
    have hAx : Aof x = B := by
      ext i j
      simp only [Aof, of_apply, x]
      ring_nf
      rw [Complex.I_sq]
      ring
    have := congrArg (eval x) hQ
    rw [eval_Qp p x (hAx ▸ hBu), map_zero, hAx, hcB] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hBu.ne_zero)
  have hprod : p * det (1 + generic n) = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul, map_zero]
    let Z : Mat n := Matrix.of fun i j => z (i, j)
    have hdet : eval z (det (1 + generic n)) = det (1 + Z) := by
      rw [RingHom.map_det, map_add, map_one]
      congr 2
      ext i j; simp [generic, Z]
    by_cases h : det (1 + Z) = 0
    · rw [hdet, h, mul_zero]
    · have h' : eval z p = 0 := hZ Z (Ne.isUnit h)
      rw [h', zero_mul]
  have hne : det (1 + generic n) ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    rw [RingHom.map_det, map_add, map_one, map_zero] at this
    have h0 : (eval 0).mapMatrix (generic n) = 0 := by ext i j; simp [generic]
    rw [h0, add_zero, det_one] at this
    exact one_ne_zero this
  exact (mul_eq_zero.mp hprod).resolve_right hne

instance probHaar (n : ℕ) : IsProbabilityMeasure (normalizedHaar n) := by
  constructor
  have h := @Measure.haarMeasure_self (G n) _ _ _ _ _ (⊤ : TopologicalSpace.PositiveCompacts (G n))
  simpa [normalizedHaar] using h

theorem cont_tr {n : ℕ} (A B C D : Mat n) : Continuous (sharedTrace A B C D) := by
  unfold sharedTrace
  fun_prop


theorem mapM_constM {n : ℕ} (U : G n) (A : Mat n) :
    (MvPolynomial.eval (ev U)).mapMatrix (constM A) = A := by
  ext i j; simp [constM]

theorem mapM_generic {n : ℕ} (U : G n) :
    (MvPolynomial.eval (ev U)).mapMatrix (generic n) = (U : Mat n) := by
  ext i j; simp [generic, ev]

theorem adj_unitary {n : ℕ} (U : G n) :
    adjugate (U : Mat n) = (U : Mat n).det • star (U : Mat n) := by
  have hU := U.2
  have h1 : star (U : Mat n) * (U : Mat n) = 1 := Unitary.star_mul_self_of_mem hU
  have h2 : (U : Mat n) * star (U : Mat n) = 1 := Unitary.mul_star_self_of_mem hU
  calc adjugate (U : Mat n) = adjugate (U : Mat n) * ((U : Mat n) * star (U : Mat n)) := by
        rw [h2, Matrix.mul_one]
    _ = (adjugate (U : Mat n) * (U : Mat n)) * star (U : Mat n) := by rw [Matrix.mul_assoc]
    _ = (U : Mat n).det • star (U : Mat n) := by
        rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

theorem eval_trPoly {n : ℕ} (U : G n) (A B : Mat n) :
    MvPolynomial.eval (ev U) (trPoly A B) =
      (U : Mat n).det * (A * (U : Mat n) * B * star (U : Mat n)).trace := by
  unfold trPoly
  have hev : ∀ M : Matrix (Fin n) (Fin n) (P n), MvPolynomial.eval (ev U) M.trace =
      ((MvPolynomial.eval (ev U)).mapMatrix M).trace := by
    intro M; simp [Matrix.trace, RingHom.mapMatrix_apply]
  rw [hev, map_mul, map_mul, map_mul, RingHom.map_adjugate, mapM_constM, mapM_constM,
    mapM_generic, adj_unitary, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem eval_num1 {n : ℕ} (U : G n) (A B C D : Mat n) :
    MvPolynomial.eval (ev U) (numerator A B C D 1) =
      (U : Mat n).det * sharedTrace A B C D U := by
  simp only [numerator, pow_one, map_add, eval_trPoly, sharedTrace, mul_add]

theorem eval_bound {n : ℕ} (U : G n) (p : P n) :
    ‖MvPolynomial.eval (ev U) p‖ ≤ ∑ a ∈ p.support, ‖coeff a p‖ := by
  rw [MvPolynomial.eval_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_mul]
  have : ‖∏ i ∈ a.support, ev U i ^ a i‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ?_
    exact entry_norm_bound_of_unitary U.2 i.1 i.2
  calc ‖coeff a p‖ * ‖∏ i ∈ a.support, ev U i ^ a i‖ ≤ ‖coeff a p‖ * 1 :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = ‖coeff a p‖ := mul_one _

theorem norm_det_unitary {n : ℕ} (U : G n) : ‖(U : Mat n).det‖ = 1 := by
  have h := Matrix.det_of_mem_unitary U.2
  exact CStarRing.norm_of_mem_unitary h

theorem tr_bound {n : ℕ} (A B C D : Mat n) (U : G n) :
    ‖sharedTrace A B C D U‖ ≤ sizeBound A B C D := by
  have h := eval_bound U (numerator A B C D 1)
  rw [eval_num1, norm_mul, norm_det_unitary, one_mul] at h
  exact h


theorem tail_mono (L : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp x - ∑ m ∈ Finset.range L, x ^ m / (m.factorial : ℝ) ≤
      Real.exp y - ∑ m ∈ Finset.range L, y ^ m / (m.factorial : ℝ) := by
  have hs : ∀ z : ℝ, HasSum (fun m => z ^ (m + L) / ((m + L).factorial : ℝ))
      (Real.exp z - ∑ m ∈ Finset.range L, z ^ m / (m.factorial : ℝ)) := by
    intro z
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) z
    rw [← Real.exp_eq_exp_ℝ] at h
    exact (hasSum_nat_add_iff' L).mpr h
  refine hasSum_le (fun m => ?_) (hs x) (hs y)
  gcongr

theorem integ {n : ℕ} {f : G n → ℂ} (hf : Continuous f) : Integrable f (normalizedHaar n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem assemble {n : ℕ} (A B C D : Mat n)
    (hcore : ∀ m, moment A B C D m = ∫ U, sharedTrace A B C D U ^ m ∂normalizedHaar n) :
    HasSum (fun m => moment A B C D m / (m.factorial : ℂ))
      (∫ U, Complex.exp (sharedTrace A B C D U) ∂normalizedHaar n) ∧
    ∀ L, ‖(∫ U, Complex.exp (sharedTrace A B C D U) ∂normalizedHaar n) -
      ∑ m ∈ Finset.range L, moment A B C D m / (m.factorial : ℂ)‖ ≤
      Real.exp (sizeBound A B C D) -
        ∑ m ∈ Finset.range L, (sizeBound A B C D)^m / (m.factorial : ℝ) := by
  set s := sharedTrace A B C D with hs_def
  set Bd := sizeBound A B C D with hBd
  have hc : Continuous s := cont_tr A B C D
  have hb : ∀ U, ‖s U‖ ≤ Bd := tr_bound A B C D
  have hB0 : 0 ≤ Bd := le_trans (norm_nonneg _) (hb 1)
  have htail : ∀ L, ‖(∫ U, Complex.exp (s U) ∂normalizedHaar n) -
      ∑ m ∈ Finset.range L, moment A B C D m / (m.factorial : ℂ)‖ ≤
      Real.exp Bd - ∑ m ∈ Finset.range L, Bd^m / (m.factorial : ℝ) := by
    intro L
    have h1 : ∑ m ∈ Finset.range L, moment A B C D m / (m.factorial : ℂ) =
        ∫ U, ∑ m ∈ Finset.range L, s U ^ m / (m.factorial : ℂ) ∂normalizedHaar n := by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [hcore m, integral_div]
      · intro m _
        exact integ ((hc.pow m).div_const _)
    rw [h1, ← integral_sub (integ (f := fun U => Complex.exp (s U)) (Complex.continuous_exp.comp hc))
      (integ (f := fun U => ∑ m ∈ Finset.range L, s U ^ m / (m.factorial : ℂ))
        (continuous_finsetSum _ fun m _ => (hc.pow m).div_const _))]
    have h2 := norm_integral_le_of_norm_le_const (μ := normalizedHaar n)
      (f := fun U => Complex.exp (s U) - ∑ m ∈ Finset.range L, s U ^ m / (m.factorial : ℂ))
      (C := Real.exp Bd - ∑ m ∈ Finset.range L, Bd^m / (m.factorial : ℝ))
      (Filter.Eventually.of_forall fun U =>
        (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (s U) L).trans
          (tail_mono L (norm_nonneg _) (hb U)))
    simpa using h2
  refine ⟨?_, htail⟩
  have hmb : ∀ m, ‖moment A B C D m / (m.factorial : ℂ)‖ ≤ Bd ^ m / (m.factorial : ℝ) := by
    intro m
    rw [hcore m, norm_div, Complex.norm_natCast]
    gcongr
    have h2 := norm_integral_le_of_norm_le_const (μ := normalizedHaar n)
      (f := fun U => s U ^ m) (C := Bd ^ m)
      (Filter.Eventually.of_forall fun U => by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb U) m)
    simpa using h2
  have hsum : Summable fun m => ‖moment A B C D m / (m.factorial : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmb (Real.summable_pow_div_factorial Bd)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum, tendsto_iff_norm_sub_tendsto_zero]
  have hR : Filter.Tendsto (fun L => Real.exp Bd - ∑ m ∈ Finset.range L, Bd^m / (m.factorial : ℝ))
      Filter.atTop (nhds 0) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) Bd
    rw [← Real.exp_eq_exp_ℝ] at h
    have := (tendsto_const_nhds (x := Real.exp Bd)).sub h.tendsto_sum_nat
    simpa using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_) hR
  rw [norm_sub_rev]
  exact htail L


theorem pow_reduce {n : ℕ} (A B C D : Mat n) (m : ℕ) (U : G n) :
    sharedTrace A B C D U ^ m =
      MvPolynomial.eval (ev U) (numerator A B C D m) * (conj (U : Mat n).det) ^ m := by
  have h1 : numerator A B C D m = numerator A B C D 1 ^ m := by
    simp [numerator]
  rw [h1, map_pow, eval_num1]
  have hd : (U : Mat n).det * conj (U : Mat n).det = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_det_unitary]; simp
  calc sharedTrace A B C D U ^ m
      = ((U : Mat n).det * conj (U : Mat n).det) ^ m * sharedTrace A B C D U ^ m := by
        rw [hd, one_pow, one_mul]
    _ = _ := by ring


def Lmon {n : ℕ} (m : ℕ) (k : Fin n × Fin n → ℕ) : ℂ :=
  ∫ U, (∏ v, ev U v ^ k v) * conj (U : Mat n).det ^ m ∂normalizedHaar n

theorem cont_ev {n : ℕ} (v : Fin n × Fin n) : Continuous fun U : G n => ev U v :=
  continuous_subtype_val.matrix_elem v.1 v.2

theorem cont_cd {n : ℕ} (m : ℕ) : Continuous fun U : G n => conj (U : Mat n).det ^ m :=
  (Complex.continuous_conj.comp continuous_subtype_val.matrix_det).pow m

theorem cont_mono {n : ℕ} (m : ℕ) (k : Fin n × Fin n → ℕ) :
    Continuous fun U : G n => (∏ v, ev U v ^ k v) * conj (U : Mat n).det ^ m :=
  (continuous_finsetProd _ fun v _ => (cont_ev v).pow _).mul (cont_cd m)

theorem lin {n m : ℕ} (q : P n) :
    ∫ U, eval (ev U) q * conj (U : Mat n).det ^ m ∂normalizedHaar n =
      ∑ a ∈ q.support, coeff a q * Lmon m a := by
  simp_rw [eval_eq', Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul]
    rfl
  · exact fun a _ => integ (continuous_const.mul (cont_mono m a))

def Gk {n : ℕ} (m K : ℕ) : P n :=
  ∑ k ∈ Finset.piAntidiag Finset.univ K,
    monomial (Finsupp.equivFunOnFinite.symm k) ((Nat.multinomial Finset.univ k : ℂ) * Lmon m k)

theorem eval_Gk {n m K : ℕ} (y : Fin n × Fin n → ℂ) :
    eval y (Gk m K : P n) =
      ∫ U, (∑ v, y v * ev U v) ^ K * conj (U : Mat n).det ^ m ∂normalizedHaar n := by
  have hpt : ∀ U : G n, (∑ v, y v * ev U v) ^ K * conj (U : Mat n).det ^ m =
      ∑ k ∈ Finset.piAntidiag Finset.univ K, ((Nat.multinomial Finset.univ k : ℂ) *
        ∏ v, y v ^ k v) * ((∏ v, ev U v ^ k v) * conj (U : Mat n).det ^ m) := by
    intro U
    rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.prod_congr rfl (fun v _ => mul_pow (y v) (ev U v) (k v)), Finset.prod_mul_distrib]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum]
  · rw [Gk, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), integral_const_mul]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Lmon]
    ring
  · exact fun k _ => integ (continuous_const.mul (cont_mono m k))

instance haarLeft (n : ℕ) : (normalizedHaar n).IsMulLeftInvariant := by
  unfold normalizedHaar; infer_instance

theorem frob {n : ℕ} (A B : Mat n) :
    ∑ v : Fin n × Fin n, A v.1 v.2 * B v.1 v.2 = trace (Aᵀ * B) := by
  simp only [trace, mul_apply, diag_apply, transpose_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem tw_mem {n : ℕ} (W : G n) : (star (W : Mat n))ᵀ ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff]
  have h1 : star ((star (W : Mat n))ᵀ) = (W : Mat n)ᵀ := by ext i j; simp
  rw [h1, ← transpose_mul, Unitary.mul_star_self_of_mem W.2, transpose_one]

theorem inv_T {n m K : ℕ} (W : G n) :
    ∫ U, (∑ v, ev W v * ev U v) ^ K * conj (U : Mat n).det ^ m ∂normalizedHaar n =
      (W : Mat n).det ^ m *
        ∫ U, (∑ v, ev 1 v * ev U v) ^ K * conj (U : Mat n).det ^ m ∂normalizedHaar n := by
  let g : G n := ⟨_, tw_mem W⟩
  rw [← integral_mul_left_eq_self _ g, ← integral_const_mul]
  congr 1
  funext U
  have hs : ∑ v, ev W v * ev (g * U) v = ∑ v, ev 1 v * ev U v := by
    show ∑ v : Fin n × Fin n, (W : Mat n) v.1 v.2 * ((star (W : Mat n))ᵀ * (U : Mat n)) v.1 v.2 =
      ∑ v : Fin n × Fin n, (1 : Mat n) v.1 v.2 * (U : Mat n) v.1 v.2
    rw [frob, frob, ← Matrix.mul_assoc, ← transpose_mul, Unitary.star_mul_self_of_mem W.2]
  have hd : conj ((g * U : G n) : Mat n).det ^ m = (W : Mat n).det ^ m * conj (U : Mat n).det ^ m := by
    show conj ((star (W : Mat n))ᵀ * (U : Mat n)).det ^ m = _
    rw [det_mul, det_transpose, star_eq_conjTranspose, det_conjTranspose, map_mul,
      Complex.star_def, Complex.conj_conj, mul_pow]
  rw [hs, hd]
  ring

theorem eval_detP {n m : ℕ} (W : G n) : eval (ev W) (detP n m) = (W : Mat n).det ^ m := by
  rw [detP, map_pow, RingHom.map_det, mapM_generic]

theorem Gk_eq {n m K : ℕ} : (Gk m K : P n) = C (eval (ev 1) (Gk m K : P n)) * detP n m := by
  rw [← sub_eq_zero]
  apply zariski
  intro W
  rw [map_sub, map_mul, eval_C, eval_Gk, eval_Gk, inv_T, eval_detP]
  ring

theorem coeff_Gk {n m K : ℕ} (a : Fin n × Fin n →₀ ℕ) (ha : ∑ v, a v = K) :
    coeff a (Gk m K : P n) = (Nat.multinomial Finset.univ ⇑a : ℂ) * Lmon m ⇑a := by
  rw [Gk, coeff_sum, Finset.sum_eq_single (⇑a)]
  · rw [coeff_monomial, if_pos]
    ext v; simp
  · intro k _ hk
    rw [coeff_monomial, if_neg]
    intro h; apply hk; rw [← h]; ext v; simp
  · intro h; exfalso; apply h
    rw [Finset.mem_piAntidiag]
    exact ⟨ha, fun i _ => Finset.mem_univ i⟩

theorem detP_hom (n m : ℕ) : (detP n m).IsHomogeneous (n * m) := by
  have h : (generic n).det.IsHomogeneous n := by
    rw [det_apply]
    have : n = ∑ _i : Fin n, 1 := by simp
    conv => arg 2; rw [this]
    apply IsHomogeneous.sum
    intro σ _
    rw [Units.smul_def, zsmul_eq_mul]
    have h1 := (isHomogeneous_C (σ := Fin n × Fin n) ((Equiv.Perm.sign σ : ℤ) : ℂ)).mul
      (IsHomogeneous.prod Finset.univ (fun i => generic n (σ i) i) (fun _ => 1)
        (fun i _ => isHomogeneous_X ℂ _))
    simpa using h1
  simpa [detP] using h.pow m

theorem Lmon_eq {n m : ℕ} (a : Fin n × Fin n →₀ ℕ) :
    Lmon m ⇑a = eval (ev 1) (Gk m (n * m) : P n) * coeff a (detP n m) / (a.multinomial : ℂ) := by
  have hmul : (a.multinomial : ℂ) = Nat.multinomial Finset.univ ⇑a := by
    rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
  have hpos : (a.multinomial : ℂ) ≠ 0 := by
    rw [hmul]; exact Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
  by_cases hK : ∑ v, a v = n * m
  · have key := coeff_Gk (m := m) a hK
    rw [Gk_eq, coeff_C_mul] at key
    rw [eq_div_iff hpos, key, hmul]
    ring
  · have hz : coeff a (detP n m) = 0 :=
      (detP_hom n m).coeff_eq_zero (by rw [Finsupp.degree_eq_sum]; exact hK)
    have key := coeff_Gk (m := m) a rfl
    rw [Gk_eq, coeff_C_mul, hz, mul_zero, ← hmul] at key
    rw [hz, mul_zero, zero_div]
    exact (mul_eq_zero.mp key.symm).resolve_left hpos

theorem core_id (n m : ℕ) (q : P n) :
    contraction (detP n m) (detP n m) ≠ 0 ∧
    ∫ U, MvPolynomial.eval (ev U) q * (conj (U : Mat n).det) ^ m ∂normalizedHaar n =
      contraction (detP n m) q / contraction (detP n m) (detP n m) := by
  set c := eval (ev 1) (Gk m (n * m) : P n)
  have hL : ∀ q : P n, ∫ U, MvPolynomial.eval (ev U) q * (conj (U : Mat n).det) ^ m
      ∂normalizedHaar n = c * contraction (detP n m) q := by
    intro q
    rw [lin, contraction, Finset.mul_sum]
    simp_rw [Lmon_eq]
    have e1 : ∑ a ∈ q.support, coeff a q * (c * coeff a (detP n m) / (a.multinomial : ℂ)) =
        ∑ a ∈ q.support ∪ (detP n m).support,
          coeff a q * (c * coeff a (detP n m) / (a.multinomial : ℂ)) :=
      Finset.sum_subset Finset.subset_union_left (fun a _ ha => by
        rw [notMem_support_iff.mp ha]; simp)
    have e2 : ∑ a ∈ (detP n m).support,
          c * (coeff a (detP n m) * coeff a q / (a.multinomial : ℂ)) =
        ∑ a ∈ q.support ∪ (detP n m).support,
          c * (coeff a (detP n m) * coeff a q / (a.multinomial : ℂ)) :=
      Finset.sum_subset Finset.subset_union_right (fun a _ ha => by
        rw [notMem_support_iff.mp ha]; simp)
    rw [e1, e2]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have h1 : c * contraction (detP n m) (detP n m) = 1 := by
    rw [← hL]
    have : ∀ U : G n, MvPolynomial.eval (ev U) (detP n m) * (conj (U : Mat n).det) ^ m = 1 := by
      intro U
      rw [eval_detP, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_det_unitary]
      simp
    simp_rw [this]
    simp
  have hne : contraction (detP n m) (detP n m) ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact zero_ne_one h1
  refine ⟨hne, ?_⟩
  rw [hL, eq_div_iff hne]
  linear_combination (contraction (detP n m) q) * h1

theorem full (n : ℕ) (A B C D : Mat n) :
    (∀ m, contraction (detP n m) (detP n m) ≠ 0 ∧
      moment A B C D m = ∫ U, sharedTrace A B C D U ^ m ∂normalizedHaar n) ∧
    HasSum (fun m => moment A B C D m / (m.factorial : ℂ))
      (∫ U, Complex.exp (sharedTrace A B C D U) ∂normalizedHaar n) ∧
    ∀ L, ‖(∫ U, Complex.exp (sharedTrace A B C D U) ∂normalizedHaar n) -
      ∑ m ∈ Finset.range L, moment A B C D m / (m.factorial : ℂ)‖ ≤
      Real.exp (sizeBound A B C D) -
        ∑ m ∈ Finset.range L, (sizeBound A B C D)^m / (m.factorial : ℝ) := by
  have hm : ∀ m, contraction (detP n m) (detP n m) ≠ 0 ∧
      moment A B C D m = ∫ U, sharedTrace A B C D U ^ m ∂normalizedHaar n := by
    intro m
    refine ⟨(core_id n m (numerator A B C D m)).1, ?_⟩
    simp_rw [pow_reduce A B C D m]
    rw [(core_id n m (numerator A B C D m)).2]
    rfl
  exact ⟨hm, assemble A B C D fun m => (hm m).2⟩

end OMA.X335W1

theorem OMA.solution : type_of% @OMA.S_mo_419941.main := OMA.X335W1.full
