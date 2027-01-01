import OMAStatements.S_mo_353730_c2
import Mathlib

namespace W4fMo353730

open MeasureTheory ProbabilityTheory Matrix OMA.S_mo_353730_c2
open scoped NNReal

theorem sq_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {v : ℝ≥0}
    (h : HasLaw f (gaussianReal 0 v) μ) :
    Integrable (fun ω => f ω ^ 2) μ ∧ ∫ ω, f ω ^ 2 ∂μ = v := by
  have hm : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) := hm.integrable_sq
  have hae : AEStronglyMeasurable (fun x : ℝ => x ^ 2) (μ.map f) := by
    rw [h.map_eq]; exact hi.1
  constructor
  · have hi' := hi
    rw [← h.map_eq] at hi'
    exact (integrable_map_measure hae h.aemeasurable).mp hi'
  · have h1 : ∫ x, x ^ 2 ∂(μ.map f) = ∫ ω, f ω ^ 2 ∂μ := integral_map h.aemeasurable hae
    rw [← h1, h.map_eq]
    have h2 := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id.aemeasurable] at h2
    simpa using h2

/-- The `j`-th diagonal entry of `U Λ Uᴴ`. -/
def F {n : ℕ} (j : Fin n) (p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℝ)) : ℝ :=
  ∑ k, Complex.normSq (p.1 j k) * p.2 k

theorem F_meas {n : ℕ} (j : Fin n) : Measurable (F j) := by
  unfold F
  refine Finset.measurable_sum _ fun k _ => ?_
  refine (Complex.continuous_normSq.measurable.comp ?_).mul ?_
  · exact (measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_fst)
  · exact (measurable_pi_apply k).comp measurable_snd

theorem F_eq {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℂ} {U : Matrix (Fin n) (Fin n) ℂ}
    {L : Fin n → ℝ} (h : Xᴴ * X = U * diagonal (fun k => (L k : ℂ)) * Uᴴ) (j : Fin n) :
    F j (U, L) = ∑ i, ((X i j).re ^ 2 + (X i j).im ^ 2) := by
  have h1 := congrFun (congrFun h j) j
  rw [Matrix.mul_apply, Matrix.mul_apply] at h1
  apply Complex.ofReal_injective
  calc ((F j (U, L) : ℝ) : ℂ) = ∑ k, (U * diagonal (fun k => (L k : ℂ))) j k * Uᴴ k j := by
        unfold F
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_diagonal, conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
        simp only [Complex.star_def]; ring
    _ = ∑ i, Xᴴ j i * X i j := h1.symm
    _ = _ := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_apply]
        push_cast; ring

end W4fMo353730

open W4fMo353730 MeasureTheory ProbabilityTheory Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_353730_c2.main := by
  intro Ω _ μ _ m n v X U L hre him hU hL hdec hind hhaar j k
  have val : ∀ j, ∫ ω, F j (U ω, L ω) ∂μ = 2 * ∑ i, (v i j : ℝ) := by
    intro j
    have : (fun ω => F j (U ω, L ω)) =ᵐ[μ] fun ω => ∑ i, ((X ω i j).re ^ 2 + (X ω i j).im ^ 2) :=
      hdec.mono fun ω h => F_eq h.2 j
    rw [integral_congr_ae this, integral_finsetSum _ fun i _ => show
      Integrable (fun ω => (X ω i j).re ^ 2 + (X ω i j).im ^ 2) μ from
      (sq_int (hre i j)).1.add (sq_int (him i j)).1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add (sq_int (hre i j)).1 (sq_int (him i j)).1, (sq_int (hre i j)).2,
      (sq_int (him i j)).2]
    ring
  let V : Matrix (Fin n) (Fin n) ℂ := (Equiv.swap j k).permMatrix ℂ
  have hV : V ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    simp only [V, conjTranspose_permMatrix, ← permMatrix_mul]
    simp
  have hVa : ∀ (u : Matrix (Fin n) (Fin n) ℂ) a, (V * u) j a = u k a := by
    intro u a
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [V, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · intro b _ hb
      simp [V, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hb.symm]
    · simp
  have hVm : Measurable fun u : Matrix (Fin n) (Fin n) ℂ => V * u := by
    refine measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => ?_
    simp only [Matrix.mul_apply]
    refine Finset.measurable_sum _ fun c _ => Measurable.const_mul ?_ _
    exact (measurable_pi_apply b).comp (measurable_pi_apply c)
  have hind' : IndepFun (fun ω => V * U ω) L μ := hind.comp hVm measurable_id
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hL.aemeasurable).mp hind
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (hVm.comp hU).aemeasurable
    hL.aemeasurable).mp hind'
  have h3 : μ.map (fun ω => (V * U ω, L ω)) = μ.map (fun ω => (U ω, L ω)) := by
    rw [h1, ← hhaar V hV]; exact h2
  have h4 : ∫ ω, F j (V * U ω, L ω) ∂μ = ∫ ω, F j (U ω, L ω) ∂μ := by
    rw [← integral_map (φ := fun ω => (V * U ω, L ω)) ((hVm.comp hU).prodMk hL).aemeasurable
      (F_meas j).aestronglyMeasurable, h3,
      integral_map (hU.prodMk hL).aemeasurable (F_meas j).aestronglyMeasurable]
  have h5 : ∀ ω, F j (V * U ω, L ω) = F k (U ω, L ω) := fun ω => by simp only [F, hVa]
  simp_rw [h5] at h4
  rw [val, val] at h4
  have h6 : ∑ i, (v i j : ℝ) = ∑ i, (v i k : ℝ) := by linarith
  exact_mod_cast h6
