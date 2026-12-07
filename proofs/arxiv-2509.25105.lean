import OMAStatements.S_arxiv_2509_25105
import Mathlib

namespace OMA.W268f

open scoped ContDiff
open MeasureTheory OMA.S_arxiv_2509_25105

theorem cd_mul (i : Fin 3) (f g : Space → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : Space) : coordDeriv i (fun y => f y * g y) x =
      f x * coordDeriv i g x + g x * coordDeriv i f x := by
  unfold coordDeriv
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp

theorem cd_sum (i : Fin 3) (f : Fin 3 → Space → ℝ) (hf : ∀ j, Differentiable ℝ (f j))
    (x : Space) : coordDeriv i (fun y => ∑ j, f j y) x = ∑ j, coordDeriv i (f j) x := by
  unfold coordDeriv
  rw [fderiv_fun_sum (fun j _ => hf j x)]
  simp

theorem per_mul (f g : Space → ℝ) (hf : UnitPeriodic f) (hg : UnitPeriodic g) :
    UnitPeriodic (fun y => f y * g y) := by
  intro i x; simp only [hf i x, hg i x]

theorem face_eq (i : Fin 3) (y : Fin 2 → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) i 1 y =
      Function.update (Fin.insertNth (α := fun _ => ℝ) i 0 y) i
        (Fin.insertNth (α := fun _ => ℝ) i 0 y i + 1) := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with h | ⟨k, rfl⟩
  · subst h; simp
  · rw [Function.update_of_ne (Fin.succAbove_ne i k)]
    simp

theorem div_zero_int (G : Fin 3 → Space → ℝ) (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (hP : ∀ i, UnitPeriodic (G i)) :
    ∫ x in Set.Icc (0 : Space) 1, ∑ i, coordDeriv i (G i) x = 0 := by
  have hd : ∀ i, Differentiable ℝ (G i) := fun i => (hG i).differentiable (by simp)
  have hc : ∀ i, Continuous (fun x => coordDeriv i (G i) x) := fun i =>
    ((hG i).continuous_fderiv (by simp)).clm_apply continuous_const
  have := integral_divergence_of_hasFDerivAt_off_countable' (0 : Space) 1 zero_le_one G
    (fun i x => fderiv ℝ (G i) x) ∅ Set.countable_empty (fun i => (hG i).continuous.continuousOn)
    (fun x _ i => (hd i x).hasFDerivAt)
    ((continuous_finsetSum _ (fun i _ => hc i)).integrableOn_Icc)
  simp only [coordDeriv]
  rw [this]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [sub_eq_zero]
  refine setIntegral_congr_fun measurableSet_Icc (fun y _ => ?_)
  show G i (Fin.insertNth i ((1 : Space) i) y) = G i (Fin.insertNth i ((0 : Space) i) y)
  simp only [Pi.one_apply, Pi.zero_apply]
  rw [face_eq, hP i]

end OMA.W268f

open scoped ContDiff in
open MeasureTheory OMA.S_arxiv_2509_25105 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25105.main := by
  intro u v w hu hv hw pu pv pw hdiv
  have du : ∀ i, Differentiable ℝ (u i) := fun i => (hu i).differentiable (by simp)
  have dv : ∀ i, Differentiable ℝ (v i) := fun i => (hv i).differentiable (by simp)
  have dw : ∀ i, Differentiable ℝ (w i) := fun i => (hw i).differentiable (by simp)
  let φ : Space → ℝ := fun y => ∑ j, v j y * w j y
  have hφ : ContDiff ℝ ∞ φ := ContDiff.sum (fun j _ => (hv j).mul (hw j))
  have pφ : UnitPeriodic φ := by
    intro i x; simp only [φ, pv _ i x, pw _ i x]
  let G : Fin 3 → Space → ℝ := fun i y => u i y * φ y
  have key := OMA.W268f.div_zero_int G (fun i => (hu i).mul hφ)
    (fun i => OMA.W268f.per_mul _ _ (pu i) pφ)
  have pt : ∀ x, ∑ i, coordDeriv i (G i) x =
      (∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x) +
        ∑ i, u i x * ∑ j, w j x * coordDeriv i (v j) x := by
    intro x
    have dφ : Differentiable ℝ φ := hφ.differentiable (by simp)
    rw [Finset.sum_congr rfl (fun i _ => OMA.W268f.cd_mul i (u i) φ (du i) dφ x)]
    have hcφ : ∀ i, coordDeriv i φ x =
        ∑ j, (v j x * coordDeriv i (w j) x + w j x * coordDeriv i (v j) x) := by
      intro i
      rw [OMA.W268f.cd_sum i (fun j y => v j y * w j y) (fun j => (dv j).mul (dw j)) x]
      exact Finset.sum_congr rfl (fun j _ => OMA.W268f.cd_mul i (v j) (w j) (dv j) (dw j) x)
    simp only [hcφ]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hdiv x, mul_zero, add_zero,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← mul_add, Finset.sum_add_distrib]
  have cc : ∀ (a b : Fin 3 → Space → ℝ), (∀ i, ContDiff ℝ ∞ (a i)) → (∀ i, ContDiff ℝ ∞ (b i)) →
      Continuous (fun x => ∑ i, u i x * ∑ j, a j x * coordDeriv i (b j) x) := by
    intro a b ha hb
    refine continuous_finsetSum _ (fun i _ => (hu i).continuous.mul ?_)
    refine continuous_finsetSum _ (fun j _ => (ha j).continuous.mul ?_)
    exact ((hb j).continuous_fderiv (by simp)).clm_apply continuous_const
  have iA := (cc v w hv hw).integrableOn_Icc (μ := volume) (a := (0 : Space)) (b := 1)
  have iB := (cc w v hw hv).integrableOn_Icc (μ := volume) (a := (0 : Space)) (b := 1)
  unfold convection
  rw [neg_neg, neg_eq_iff_add_eq_zero, ← integral_add iA iB]
  rw [← key]
  exact setIntegral_congr_fun measurableSet_Icc (fun x _ => (pt x).symm)
