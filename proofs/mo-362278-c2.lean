import OMAStatements.S_mo_362278_c2
import Mathlib

namespace W12g
open OMA.S_mo_362278_c2 Matrix ComplexOrder

variable {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℂ)

/-- the matrix `u u*` -/
def outer (u : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun i j => u i * star (u j)

lemma bisec_eq (u w : Fin n → ℂ) : bisec R u w = contract R (outer u) w := rfl

lemma contract_add (G H : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    contract R (G + H) w = contract R G w + contract R H w := by
  simp only [contract, ← Complex.add_re, ← Finset.sum_add_distrib, Matrix.add_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by ring

lemma contract_smul (c : ℝ) (G : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    contract R ((c : ℂ) • G) w = c * contract R G w := by
  simp only [contract, ← Complex.re_ofReal_mul, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by ring

lemma contract_sum (s : Finset (Fin n)) (c : Fin n → ℝ) (G : Fin n → Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    contract R (∑ a ∈ s, (c a : ℂ) • G a) w = ∑ a ∈ s, c a * contract R (G a) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contract]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, contract_add, contract_smul, ih]

lemma sq_nonneg' (w : Fin n → ℂ) : 0 ≤ len2 w := Finset.sum_nonneg fun i _ => by positivity

lemma mul_le_sq (u : Fin n → ℂ) (i j : Fin n) : ‖u i‖ * ‖u j‖ ≤ len2 u := by
  have h : ∀ i, ‖u i‖ ^ 2 ≤ len2 u := fun i =>
    Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  nlinarith [h i, h j, sq_nonneg (‖u i‖ - ‖u j‖)]

lemma exists_bound : ∃ C, 0 ≤ C ∧ BisecBound R C := by
  refine ⟨∑ i, ∑ j, ∑ k, ∑ l, ‖R i j k l‖, by positivity, fun u w => ?_⟩
  have h : |bisec R u w| ≤ (∑ i, ∑ j, ∑ k, ∑ l, ‖R i j k l‖) * len2 u * len2 w := by
    refine (Complex.abs_re_le_norm _).trans ?_
    simp only [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    simp only [norm_mul, norm_star]
    calc ‖R i j k l‖ * (‖u i‖ * ‖u j‖) * ‖w k‖ * ‖w l‖
        = ‖R i j k l‖ * (‖u i‖ * ‖u j‖) * (‖w k‖ * ‖w l‖) := by ring
      _ ≤ ‖R i j k l‖ * len2 u * len2 w := by
          have := sq_nonneg' u
          gcongr
          · exact mul_le_sq u i j
          · exact mul_le_sq w k l
  have := (abs_le.1 h).1
  linarith

lemma inv_formula {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ) {lam : Fin n → ℝ}
    (hl : ∀ i, 0 < lam i) :
    (U * diagonal (fun i => (lam i : ℂ)) * star U)⁻¹ =
      ∑ a, ((1 / lam a : ℝ) : ℂ) • outer (fun k => U k a) := by
  have h1 : star U * U = 1 := (mem_unitaryGroup_iff').1 hU
  have h2 : U * star U = 1 := (mem_unitaryGroup_iff).1 hU
  have h3 : diagonal (fun i => (lam i : ℂ)) * diagonal (fun i => ((1 / lam i : ℝ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    have : (lam i : ℂ) ≠ 0 := by exact_mod_cast (hl i).ne'
    push_cast; field_simp
  have h4 : (U * diagonal (fun i => (lam i : ℂ)) * star U)⁻¹ =
      U * diagonal (fun i => ((1 / lam i : ℝ) : ℂ)) * star U := by
    apply inv_eq_right_inv
    calc _ = U * (diagonal (fun i => (lam i : ℂ)) * ((star U * U) * diagonal (fun i => ((1 / lam i : ℝ) : ℂ)))) * star U := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.one_mul, h3, Matrix.mul_one, h2]
  rw [h4]
  ext i j
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_diagonal, Matrix.smul_apply, star_apply, smul_eq_mul]
  unfold outer; ring

lemma col_sq {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ) (a : Fin n) :
    len2 (fun k => U k a) = 1 := by
  have h1 : star U * U = 1 := (mem_unitaryGroup_iff').1 hU
  have h2 := congrFun (congrFun h1 a) a
  rw [Matrix.mul_apply, one_apply_eq] at h2
  have h3 : ((len2 (fun k => U k a) : ℝ) : ℂ) = 1 := by
    rw [← h2]; unfold len2; push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_apply]; exact (Complex.conj_mul' _).symm
  exact_mod_cast h3

lemma trace_outer (u : Fin n → ℂ) : ((outer u).trace) = (len2 u : ℂ) := by
  unfold len2 trace outer; push_cast
  exact Finset.sum_congr rfl fun k _ => Complex.mul_conj' _

lemma frame {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ) {lam : Fin n → ℝ}
    (hl : ∀ i, 0 < lam i) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A = U * diagonal (fun i => (lam i : ℂ)) * star U) :
    (A⁻¹).trace.re = ∑ i, 1 / lam i ∧
      ∀ w, contract R A⁻¹ w = ∑ i, bisec R (fun k => U k i) w / lam i := by
  rw [hA, inv_formula hU hl]
  constructor
  · rw [trace_sum]
    simp only [trace_smul, trace_outer, col_sq hU]
    simp
  · intro w
    rw [contract_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [bisec_eq]; ring

lemma forward {C : ℝ} (hC : BisecBound R C) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) (w : Fin n → ℂ) :
    -C * len2 w * (A⁻¹).trace.re ≤ contract R A⁻¹ w := by
  have hsp := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hsp
  obtain ⟨h1, h2⟩ := frame R (hA.isHermitian.eigenvectorUnitary).2 (fun i => hA.eigenvalues_pos i) hsp
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h3 := hC (fun k => (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) k i) w
  rw [col_sq (hA.isHermitian.eigenvectorUnitary).2] at h3
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (by linarith) (hA.eigenvalues_pos i).le

lemma backward {C : ℝ} (h : ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosDef → ∀ w,
      -C * len2 w * (A⁻¹).trace.re ≤ contract R A⁻¹ w) : BisecBound R C := by
  intro u w
  have key : ∀ e : ℝ, 0 < e → -C * len2 w * (len2 u + e * n) ≤ bisec R u w + e * contract R 1 w := by
    intro e he
    have hP : (outer u + (e : ℂ) • 1).PosDef := by
      have h1 : (outer u).PosSemidef :=
        posSemidef_vecMulVec_self_star u
      have h2 : ((e : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := PosDef.one.smul (by exact_mod_cast he)
      exact PosDef.posSemidef_add h1 h2
    have h3 := h _ hP.inv w
    rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hP.isUnit), contract_add, contract_smul, trace_add, trace_outer, trace_smul, trace_one] at h3
    rw [← bisec_eq] at h3
    simpa using h3
  have hl : Filter.Tendsto (fun e : ℝ => bisec R u w + e * contract R 1 w - -C * len2 w * (len2 u + e * n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (bisec R u w + 0 * contract R 1 w - -C * len2 w * (len2 u + 0 * n))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hl (Filter.eventually_of_mem self_mem_nhdsWithin fun e he => sub_nonneg.2 (key e he))
  linarith

end W12g

open OMA.S_mo_362278_c2 W12g in
theorem OMA.solution : type_of% @OMA.S_mo_362278_c2.main := by
  intro n R
  exact ⟨exists_bound R, fun C => ⟨fun h A hA w => forward R h hA w, backward R⟩,
    fun U hU lam hl A hA => frame R hU hl hA⟩
