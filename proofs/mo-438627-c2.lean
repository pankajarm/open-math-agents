import OMAStatements.S_mo_438627_c2
import Mathlib

namespace Pmo_438627_c2
open OMA.S_mo_438627_c2 Matrix
open scoped ComplexOrder

/-- The sesquilinear form. -/
noncomputable def q (H : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → ℂ) : ℂ := star x ⬝ᵥ (H *ᵥ y)

lemma q_inv {H M : Matrix (Fin 2) (Fin 2) ℂ} (h : Mᴴ * H * M = H) (x y : Fin 2 → ℂ) :
    q H (M *ᵥ x) (M *ᵥ y) = q H x y := by
  conv_rhs => rw [q, ← h]
  rw [q, star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← dotProduct_mulVec]

lemma q_smul (H : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ) (x y : Fin 2 → ℂ) :
    q H (a • x) (b • y) = star a * b * q H x y := by
  rw [q, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, q]; ring

lemma unit_of {a t : ℂ} (ht : t ≠ 0) (h : star a * a * t = t) : ‖a‖ = 1 := by
  have h1 : star a * a = 1 := mul_right_cancel₀ ht (by rw [h, one_mul])
  have h2 := congrArg norm h1
  rw [norm_mul, norm_star, norm_one] at h2
  nlinarith [norm_nonneg a]

section
open scoped MatrixOrder

/-- Bounded entries for a definite form. -/
lemma bdd_def {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.PosDef) :
    ∃ B : ℝ, ∀ M : Matrix (Fin 2) (Fin 2) ℂ, Mᴴ * H * M = H → ∀ i j, ‖M i j‖ ≤ B := by
  obtain ⟨B, hB, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hH.isStrictlyPositive
  have hBd : IsUnit B.det := (isUnit_iff_isUnit_det B).1 hB
  refine ⟨∑ i, ∑ j, ∑ k, ∑ l, ‖B⁻¹ i k‖ * ‖B l j‖, fun M hM i j => ?_⟩
  rw [star_eq_conjTranspose] at hM
  have hW : B * M * B⁻¹ ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul]
    calc (B⁻¹)ᴴ * (Mᴴ * Bᴴ) * (B * M * B⁻¹) = (B⁻¹)ᴴ * (Mᴴ * (Bᴴ * B) * M) * B⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (B * B⁻¹)ᴴ * (B * B⁻¹) := by rw [hM, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ hBd]; simp
  have hMe : M = B⁻¹ * (B * M * B⁻¹) * B := by
    rw [Matrix.mul_assoc B M, ← Matrix.mul_assoc B⁻¹, nonsing_inv_mul _ hBd, Matrix.one_mul,
      Matrix.mul_assoc, nonsing_inv_mul _ hBd, Matrix.mul_one]
  set W := B * M * B⁻¹
  calc ‖M i j‖ ≤ ∑ k, ∑ l, ‖B⁻¹ i k‖ * ‖B l j‖ := by
        rw [hMe, Matrix.mul_apply, Finset.sum_comm]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [Matrix.mul_apply, norm_mul, ← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ => ?_)) (norm_nonneg _)
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (entry_norm_bound_of_unitary hW k l)
    _ ≤ ∑ j, ∑ k, ∑ l, ‖B⁻¹ i k‖ * ‖B l j‖ :=
        Finset.single_le_sum (f := fun j => ∑ k, ∑ l, ‖B⁻¹ i k‖ * ‖B l j‖)
          (fun b _ => by positivity) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ∑ l, ‖B⁻¹ i k‖ * ‖B l j‖)
        (fun a _ => by positivity) (Finset.mem_univ i)
end

lemma bdd_line {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian) (hd : H.det ≠ 0) {x : Fin 2 → ℂ}
    (hx : q H x x ≠ 0) : ∃ B : ℝ, ∀ M : Matrix (Fin 2) (Fin 2) ℂ, Mᴴ * H * M = H →
      (∃ l : ℂ, M *ᵥ x = l • x) → ∀ i j, ‖M i j‖ ≤ B := by
  -- the orthogonal vector
  let r : Fin 2 → ℂ := star x ᵥ* H
  let y : Fin 2 → ℂ := ![-r 1, r 0]
  have hq : ∀ z, q H x z = r 0 * z 0 + r 1 * z 1 := by
    intro z
    rw [q, dotProduct_mulVec]; simp [dotProduct, Fin.sum_univ_two, r]
  have hsym : ∀ a b, q H a b = star (q H b a) := by
    intro a b
    have h01 : H 1 0 = star (H 0 1) := (hH.apply 1 0).symm
    have h00 : star (H 0 0) = H 0 0 := hH.apply 0 0
    have h11 : star (H 1 1) = H 1 1 := hH.apply 1 1
    simp only [q, dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, star_add, star_mul', star_star,
      h00, h11, h01]
    ring
  have hxy : q H x y = 0 := by rw [hq]; simp [y]; ring
  have hyx : q H y x = 0 := by rw [hsym, hxy, star_zero]
  have hdet : x 0 * y 1 - x 1 * y 0 = q H x x := by rw [hq]; simp [y]; ring
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![x 0, y 0; x 1, y 1]
  have hP : IsUnit P.det := by
    rw [isUnit_iff_ne_zero, det_fin_two]; simp only [P]; simpa [mul_comm (y 0), hdet] using hx
  have perp : ∀ z, q H x z = 0 → ∃ m : ℂ, z = m • y := by
    intro z hz
    rw [hq] at hz
    have hr : r 0 ≠ 0 ∨ r 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx; rw [hq, h.1, h.2]; simp
    rcases hr with h | h
    · refine ⟨z 1 / r 0, ?_⟩
      funext i; fin_cases i
      · simp [y]; field_simp; linear_combination hz
      · simp [y]; field_simp
    · refine ⟨-z 0 / r 1, ?_⟩
      funext i; fin_cases i
      · simp [y]; field_simp
      · simp [y]; field_simp; linear_combination hz
  have hyy : q H y y ≠ 0 := by
    intro h0
    -- then H y is orthogonal to x and y, so H y = 0
    have h1 : Pᴴ *ᵥ (H *ᵥ y) = 0 := by
      have e1 : star x ⬝ᵥ (H *ᵥ y) = 0 := hxy
      have e2 : star y ⬝ᵥ (H *ᵥ y) = 0 := h0
      funext i; fin_cases i
      · simpa [P, mulVec, dotProduct, Fin.sum_univ_two] using e1
      · simpa [P, mulVec, dotProduct, Fin.sum_univ_two] using e2
    have hPH : IsUnit Pᴴ.det := by rw [det_conjTranspose]; exact hP.star
    have h2 : H *ᵥ y = 0 := eq_zero_of_mulVec_eq_zero hPH.ne_zero h1
    have h3 : y = 0 := eq_zero_of_mulVec_eq_zero hd h2
    rw [h3] at hdet
    exact hx (by rw [← hdet]; simp)
  let N := P⁻¹
  refine ⟨∑ i, ∑ j, ∑ k, ‖P i k‖ * ‖N k j‖, ?_⟩
  rintro M hM ⟨l, hl⟩ i j
  have hl1 : ‖l‖ = 1 := by
    refine unit_of hx ?_
    have := q_inv hM x x
    rwa [hl, q_smul] at this
  obtain ⟨m, hm⟩ := perp (M *ᵥ y) (by
    have h1 := q_inv hM x y
    rw [hl, hxy] at h1
    have h2 : q H (l • x) (M *ᵥ y) = star l * 1 * q H x (M *ᵥ y) := by
      rw [← q_smul, one_smul]
    rw [h2, mul_one] at h1
    have h3 : star l ≠ 0 := by
      intro h; rw [star_eq_zero] at h; rw [h, norm_zero] at hl1; exact zero_ne_one hl1
    exact (mul_eq_zero.1 h1).resolve_left h3)
  have hm1 : ‖m‖ = 1 := by
    refine unit_of hyy ?_
    have := q_inv hM y y
    rwa [hm, q_smul] at this
  have hMP : M * P = P * diagonal ![l, m] := by
    ext a b
    fin_cases b
    · have := congrFun hl a
      fin_cases a <;> simpa [P, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using this
    · have := congrFun hm a
      fin_cases a <;> simpa [P, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using this
  have hMe : M = P * diagonal ![l, m] * N := by
    rw [← hMP, Matrix.mul_assoc, mul_nonsing_inv _ hP, Matrix.mul_one]
  have hnn : ∀ a b, 0 ≤ ∑ k, ‖P a k‖ * ‖N k b‖ := fun a b =>
    Finset.sum_nonneg fun k _ => by positivity
  calc ‖M i j‖ ≤ ∑ k, ‖P i k‖ * ‖N k j‖ := by
        rw [hMe, Matrix.mul_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [mul_diagonal, norm_mul, norm_mul]
        fin_cases k <;> simp [hl1, hm1]
    _ ≤ ∑ j, ∑ k, ‖P i k‖ * ‖N k j‖ :=
        Finset.single_le_sum (f := fun j => ∑ k, ‖P i k‖ * ‖N k j‖) (fun b _ => hnn i b) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ‖P i k‖ * ‖N k j‖)
        (fun a _ => Finset.sum_nonneg fun b _ => hnn a b) (Finset.mem_univ i)

/-- A parallel line is constant. -/
lemma const_line {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {v : ℂ → Fin 2 → ℂ}
    (hv : DifferentiableOn ℂ v U) (h0 : ∀ z ∈ U, v z ≠ 0)
    (hp : ∀ z ∈ U, ∃ c : ℂ, deriv v z = c • v z) {z0 : ℂ} (hz0 : z0 ∈ U) :
    ∀ z ∈ U, ∃ l : ℂ, v z = l • v z0 := by
  have hvi : ∀ i, DifferentiableOn ℂ (fun z => v z i) U := fun i => differentiableOn_pi.1 hv i
  have hdi : ∀ z ∈ U, ∀ i, deriv (fun z => v z i) z = deriv v z i := by
    intro z hz i
    have := (hv.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    exact (hasDerivAt_pi.1 this i).deriv
  let f : ℂ → ℂ := fun z => v z 0 * v z0 1 - v z 1 * v z0 0
  have hf : DifferentiableOn ℂ f U := ((hvi 0).mul_const _).sub ((hvi 1).mul_const _)
  have hloc : ∀ i j : Fin 2, v z0 i ≠ 0 →
      (fun z => v z j * v z0 i - v z i * v z0 j) =ᶠ[nhds z0] 0 := by
    intro i j hi
    have hcont : ContinuousAt (fun z => v z i) z0 :=
      ((hvi i).differentiableAt (hU.mem_nhds hz0)).continuousAt
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1
      (Filter.inter_mem (hU.mem_nhds hz0) (hcont.eventually_ne hi))
    have hbU : ∀ z ∈ Metric.ball z0 r, z ∈ U := fun z hz => (hb hz).1
    have hbn : ∀ z ∈ Metric.ball z0 r, v z i ≠ 0 := fun z hz => (hb hz).2
    have hd : DifferentiableOn ℂ (fun z => v z j / v z i) (Metric.ball z0 r) :=
      ((hvi j).mono hbU).div ((hvi i).mono hbU) hbn
    have hz : ∀ z ∈ Metric.ball z0 r, deriv (fun z => v z j / v z i) z = 0 := by
      intro z hz
      have hzU := hbU z hz
      obtain ⟨c, hc⟩ := hp z hzU
      rw [deriv_fun_div ((hvi j).differentiableAt (hU.mem_nhds hzU))
        ((hvi i).differentiableAt (hU.mem_nhds hzU)) (hbn z hz), hdi z hzU, hdi z hzU, hc]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show c * v z j * v z i - v z j * (c * v z i) = 0 by ring, zero_div]
    filter_upwards [Metric.ball_mem_nhds z0 hr] with z hzb
    have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z0 r).isPreconnected hd hz hzb
      (Metric.mem_ball_self hr)
    rw [div_eq_div_iff (hbn z hzb) hi] at this
    simp only [Pi.zero_apply]
    linear_combination this
  have hne : v z0 0 ≠ 0 ∨ v z0 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply h0 z0 hz0
    funext i; fin_cases i
    · exact h.1
    · exact h.2
  have hev : f =ᶠ[nhds z0] 0 := by
    rcases hne with h | h
    · filter_upwards [hloc 0 1 h] with z hz
      simp only [Pi.zero_apply, f] at hz ⊢
      linear_combination -hz
    · exact hloc 1 0 h
  have hall := (hf.analyticOnNhd hU).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz0 hev
  intro z hz
  have h1 : v z 0 * v z0 1 - v z 1 * v z0 0 = 0 := hall hz
  rcases hne with h | h
  · refine ⟨v z 0 / v z0 0, ?_⟩
    funext i; fin_cases i
    · simp; field_simp
    · simp; field_simp; linear_combination -h1
  · refine ⟨v z 1 / v z0 1, ?_⟩
    funext i; fin_cases i
    · simp; field_simp; linear_combination h1
    · simp; field_simp

theorem sol : ∀ (K : Type) [Field K] [NumberField K] (G : Type) [Group G] (U : Set ℂ)
    [MulAction G U] (rho : G →* Matrix (Fin 2) (Fin 2) K),
    IsOpen U → IsConnected U → (∀ g i j, IsIntegral ℤ (rho g i j)) →
    (∀ s : K →+* ℂ,
      (∃ H : Matrix (Fin 2) (Fin 2) ℂ, H.PosDef ∧ ∀ g, ((rho g).map s)ᴴ * H * (rho g).map s = H) ∨
      ∃ v H, IsVariation (U := U) (fun g => (rho g).map s) v H) →
    (Set.range rho).Infinite →
    ∃ (s : K →+* ℂ) (v : ℂ → Fin 2 → ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ),
      IsVariation (U := U) (fun g => (rho g).map s) v H ∧
      ¬ ∀ z ∈ U, ∃ c : ℂ, deriv v z = c • v z := by
  intro K _ _ G _ U _ rho hU hc hint hs hinf
  by_contra hcon
  push Not at hcon
  apply hinf
  have hB : ∀ s : K →+* ℂ, ∃ B : ℝ, ∀ g i j, ‖s (rho g i j)‖ ≤ B := by
    intro s
    rcases hs s with ⟨H, hH, h⟩ | ⟨v, H, hv⟩
    · obtain ⟨B, hB⟩ := bdd_def hH
      exact ⟨B, fun g i j => hB _ (h g) i j⟩
    · obtain ⟨z0, hz0⟩ := hc.nonempty
      have h0 : ∀ z ∈ U, v z ≠ 0 := fun z hz h => hv.definite_on_line z hz (by rw [h]; simp)
      have hl := const_line hU hc.isPreconnected hv.holomorphic h0 (hcon s v H hv) hz0
      obtain ⟨B, hB⟩ := bdd_line hv.hermitian hv.nondegenerate (hv.definite_on_line z0 hz0)
      refine ⟨B, fun g i j => hB _ (hv.invariant g) ?_ i j⟩
      obtain ⟨l, h1⟩ := hv.equivariant g ⟨z0, hz0⟩
      obtain ⟨l', h2⟩ := hl _ (g • (⟨z0, hz0⟩ : U)).2
      have hl0 : l ≠ 0 := by
        intro h
        rw [h, zero_smul] at h1
        exact h0 _ (g • (⟨z0, hz0⟩ : U)).2 h1
      refine ⟨l⁻¹ * l', ?_⟩
      rw [mul_smul, ← h2, h1, smul_smul, inv_mul_cancel₀ hl0, one_smul]
  choose B hB using hB
  let C : ℝ := ∑ s : K →+* ℂ, |B s|
  have hC : ∀ (s : K →+* ℂ) g i j, ‖s (rho g i j)‖ ≤ C := fun s g i j =>
    ((hB s g i j).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun s : K →+* ℂ => |B s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s))
  have hfin := NumberField.Embeddings.finite_of_norm_le K ℂ C
  have : (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 =>
      {x : K | IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ C}).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => hfin
  refine this.subset ?_
  rintro _ ⟨g, rfl⟩ i _ j _
  exact ⟨hint g i j, fun s => hC s g i j⟩
end Pmo_438627_c2


theorem OMA.solution : type_of% @OMA.S_mo_438627_c2.main := Pmo_438627_c2.sol
