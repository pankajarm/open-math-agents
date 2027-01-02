import OMAStatements.S_mo_161503_c2
import Mathlib

namespace P161503

open Filter Topology OMA.S_mo_161503_c2

lemma inv_gamma (z : ℂ) : Tendsto (fun N : ℕ => ((N : ℂ) ^ z * N.factorial)⁻¹ * ∏ k ∈ Finset.range (N + 1), (z + k))
    atTop (𝓝 (Complex.Gamma z)⁻¹) := by
  by_cases h : Complex.Gamma z = 0
  · rw [h, inv_zero]
    obtain ⟨m, rfl⟩ := (Complex.Gamma_eq_zero_iff z).1 h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with N hN
    rw [Finset.prod_eq_zero (i := m) (Finset.mem_range.2 (by omega)) (by simp), mul_zero]
  · have := (Complex.GammaSeq_tendsto_Gamma z).inv₀ h
    refine this.congr fun N => ?_
    rw [Complex.GammaSeq, inv_div, div_eq_mul_inv, mul_comm]

/-- one series of eigenvalues -/
def Good (e : ℕ → ℤ) (L : ℂ → ℂ) : Prop :=
  (∃ a b : ℕ → ℝ, (∀ N, 0 < a N) ∧ ∀ s : ℂ,
    Tendsto (fun N => (a N : ℂ) * Complex.exp (b N * s) * ∏ k ∈ Finset.range (N + 1), (s - e k)) atTop (𝓝 (1 / L s))) ∧
  ∀ s : ℂ, 1 / L s = 0 ↔ ∃ k, s = e k

lemma cpow_real {x : ℝ} (hx : 0 < x) (z : ℂ) : (x : ℂ) ^ z = Complex.exp (Real.log x * z) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]

lemma goodC (w : ℤ) : Good (fun k => w - k) (fun s => Complex.Gammaℂ (s - w)) := by
  constructor
  · refine ⟨fun N => if N = 0 then 1 else Real.exp (-(w * Real.log (2 * Real.pi / N))) * (2 * (N.factorial : ℝ))⁻¹,
      fun N => Real.log (2 * Real.pi / N), fun N => ?_, fun s => ?_⟩
    · dsimp only; split_ifs <;> positivity
    have h1 := (inv_gamma (s - w)).const_mul (2 * (2 * Real.pi : ℂ) ^ (-(s - w)))⁻¹
    dsimp only
    rw [Complex.Gammaℂ_def, one_div, mul_inv]
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have e1 : (2 * Real.pi : ℂ) ^ (-(s - w)) = Complex.exp (Real.log (2 * Real.pi) * (-(s - w))) := by
      rw [← cpow_real (by positivity)]; push_cast; rfl
    have e2 : (N : ℂ) ^ (s - w) = Complex.exp (Real.log N * (s - w)) := by
      rw [← cpow_real hN']; push_cast; rfl
    rw [e1, e2, if_neg hN.ne', Real.log_div (by positivity) hN'.ne', mul_inv, mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    have e3 : ∏ k ∈ Finset.range (N + 1), (s - w + k) = ∏ k ∈ Finset.range (N + 1), (s - ((w - k : ℤ) : ℂ)) :=
      Finset.prod_congr rfl fun k _ => by push_cast; ring
    rw [e3]
    push_cast
    have e4 : Complex.exp (-(Real.log (2 * Real.pi) * -(s - w))) * Complex.exp (-(Real.log N * (s - w))) =
      Complex.exp (-(w * (Real.log (2 * Real.pi) - Real.log N))) * Complex.exp ((Real.log (2 * Real.pi) - Real.log N) * s) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    push_cast at e4
    rw [mul_inv]
    linear_combination (2⁻¹ * (N.factorial : ℂ)⁻¹ * ∏ k ∈ Finset.range (N + 1), (s - (w - k : ℂ))) * e4
  · intro s
    have : (2 * (2 * Real.pi : ℂ) ^ (-(s - w))) ≠ 0 := by
      refine mul_ne_zero two_ne_zero ?_
      rw [Ne, Complex.cpow_eq_zero_iff]
      simp [Real.pi_ne_zero]
    dsimp only
    rw [one_div, inv_eq_zero, Complex.Gammaℂ_def, mul_eq_zero, or_iff_right this, Complex.Gamma_eq_zero_iff]
    refine exists_congr fun k => ?_
    push_cast
    constructor <;> intro h <;> linear_combination h

lemma goodR (w : ℤ) : Good (fun k => w - 2 * k) (fun s => Complex.Gammaℝ (s - w)) := by
  constructor
  · refine ⟨fun N => if N = 0 then 1 else Real.exp (-(w * (Real.log (Real.pi / N) / 2))) * ((2 : ℝ) ^ (N + 1) * (N.factorial : ℝ))⁻¹,
      fun N => Real.log (Real.pi / N) / 2, fun N => ?_, fun s => ?_⟩
    · dsimp only; split_ifs <;> positivity
    have h1 := (inv_gamma ((s - w) / 2)).const_mul ((Real.pi : ℂ) ^ (-(s - w) / 2))⁻¹
    dsimp only
    rw [Complex.Gammaℝ_def, one_div, mul_inv]
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have e1 : (Real.pi : ℂ) ^ (-(s - w) / 2) = Complex.exp (Real.log (Real.pi) * (-(s - w) / 2)) := 
      cpow_real (by positivity) _
    have e2 : (N : ℂ) ^ ((s - w) / 2) = Complex.exp (Real.log N * ((s - w) / 2)) := by
      rw [← cpow_real hN']; push_cast; rfl
    rw [e1, e2, if_neg hN.ne', Real.log_div (by positivity) hN'.ne', mul_inv, ← Complex.exp_neg, ← Complex.exp_neg]
    have e3 : ∏ k ∈ Finset.range (N + 1), ((s - w) / 2 + k) =
        ((2 : ℂ) ^ (N + 1))⁻¹ * ∏ k ∈ Finset.range (N + 1), (s - ((w - 2 * k : ℤ) : ℂ)) := by
      have : ((2 : ℂ) ^ (N + 1))⁻¹ = ∏ k ∈ Finset.range (N + 1), (2 : ℂ)⁻¹ := by simp
      rw [this, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by push_cast; ring
    rw [e3]
    push_cast
    have e4 : Complex.exp (-(Real.log (Real.pi) * (-(s - w) / 2))) * Complex.exp (-(Real.log N * ((s - w) / 2))) =
      Complex.exp (-(w * ((Real.log Real.pi - Real.log N) / 2))) * Complex.exp ((Real.log Real.pi - Real.log N) / 2 * s) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    push_cast at e4
    rw [mul_inv]
    linear_combination (((2 : ℂ) ^ (N + 1))⁻¹ * (N.factorial : ℂ)⁻¹ * ∏ k ∈ Finset.range (N + 1), (s - (w - 2 * k : ℂ))) * e4
  · intro s
    dsimp only
    rw [one_div, inv_eq_zero, Complex.Gammaℝ_eq_zero_iff]
    refine exists_congr fun k => ?_
    push_cast
    constructor <;> intro h <;> linear_combination h

lemma good_prod {I : Type} [Fintype I] [DecidableEq I] (eig : I → ℕ → ℤ) (L : I → ℂ → ℂ) (hg : ∀ i, Good (eig i) (L i)) :
    IsInverseCharpoly eig (fun s => ∏ i, L i s) := by
  choose h1 h2 using hg
  choose a b ha hab using h1
  constructor
  · refine ⟨fun N => ∏ i, a i N, fun N => ∑ i, b i N, fun N => Finset.prod_pos fun i _ => ha i N, fun s => ?_⟩
    have := tendsto_finsetProd Finset.univ fun i _ => hab i s
    rw [Finset.prod_div_distrib, Finset.prod_const_one] at this
    refine this.congr fun N => ?_
    rw [theta, Matrix.charpoly_diagonal, Polynomial.eval_prod, Fintype.prod_prod_type, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib]
    congr 1
    · congr 1
      · push_cast; rfl
      · push_cast; rw [Finset.sum_mul, Complex.exp_sum]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_range]
      simp
  · intro s
    have : (1 / ∏ i, L i s = 0) ↔ ∃ i, 1 / L i s = 0 := by
      simp [Finset.prod_eq_zero_iff]
    rw [this]
    exact exists_congr fun i => h2 i s

lemma good_congr {e e' : ℕ → ℤ} {L L' : ℂ → ℂ} (h : Good e L) (he : ∀ k, e k = e' k) (hL : ∀ s, L s = L' s) : Good e' L' := by
  obtain rfl : e = e' := funext he
  obtain rfl : L = L' := funext hL
  exact h

end P161503

open P161503 OMA.S_mo_161503_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_161503_c2.main := by
  constructor
  · intro m h
    have := good_prod (eigC m h) (fun i s => Complex.Gammaℂ (s - (min (i.1 : ℕ) (m - i.1) : ℕ))) fun i =>
      good_congr (goodC ((min (i.1 : ℕ) (m - i.1) : ℕ) : ℤ)) (fun k => rfl) (fun s => by rw [Int.cast_natCast])
    convert this using 1
    ext s
    rw [Lcomplex, Fintype.prod_sigma]
    simp
  · intro m h a b
    let L : IxR m h a b → ℂ → ℂ := fun i s => match i with
      | .inl i => Complex.Gammaℂ (s - (i.1.1 : ℕ))
      | .inr (.inl _) => Complex.Gammaℝ (s - (m / 2 : ℕ))
      | .inr (.inr _) => Complex.Gammaℝ (s - (m / 2 : ℕ) + 1)
    have := good_prod (eigR m h a b) L (by
      rintro (i | i | i)
      · exact good_congr (goodC ((i.1.1 : ℕ) : ℤ)) (fun k => rfl) (fun s => by rw [Int.cast_natCast])
      · exact good_congr (goodR ((m / 2 : ℕ) : ℤ)) (fun k => rfl) (fun s => by rw [Int.cast_natCast])
      · exact good_congr (goodR (((m / 2 : ℕ) : ℤ) - 1)) (fun k => rfl) (fun s => by 
          change _ = Complex.Gammaℝ (s - (m / 2 : ℕ) + 1)
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, sub_sub_eq_add_sub, add_sub_right_comm]))
    convert this using 1
    ext s
    rw [Lreal, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sigma, mul_assoc]
    congr 1
    · rw [← Finset.prod_filter, ← Finset.prod_subtype_eq_prod_filter]
      simp [L]
    · simp [L]
