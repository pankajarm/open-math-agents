import OMAStatements.S_mo_263843
import Mathlib

namespace OMA.W247b

open MeasureTheory OMA.S_mo_263843

def tab : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,1,2], ![0,2,1], ![1,0,2], ![1,2,0], ![2,0,1], ![2,1,0]]

def xi (i : ℕ) (ω : Fin 6) : Fin 3 := tab ω ⟨i % 3, Nat.mod_lt _ (by norm_num)⟩

noncomputable def mu : Measure (Fin 6) := (PMF.uniformOfFintype (Fin 6)).toMeasure

instance : IsProbabilityMeasure mu := by unfold mu; infer_instance

lemma int_mu (g : Fin 6 → ℝ) : ∫ ω, g ω ∂mu = (∑ ω, g ω) / 6 := by
  rw [integral_fintype Integrable.of_finite]
  simp [mu, measureReal_def, PMF.toMeasure_apply_singleton, PMF.uniformOfFintype_apply,
    Finset.mul_sum, div_eq_inv_mul]

lemma setint_mu (g : Fin 6 → ℝ) (s : Set (Fin 6)) :
    ∫ ω in s, g ω ∂mu = (∑ ω, s.indicator g ω) / 6 := by
  rw [integral_indicator (MeasurableSet.of_discrete)|>.symm, int_mu]

lemma integrable_emp (f : Fin 3 → ℝ) (n : ℕ) (hn : n ≠ 0) (ω : Fin 6) :
    Integrable f (empirical xi n ω) := by
  unfold empirical
  apply Integrable.smul_measure _ (by simp [hn])
  exact (integrable_finsetSum_measure).2 (fun i _ => Integrable.of_finite)

lemma int_emp (f : Fin 3 → ℝ) (n : ℕ) (ω : Fin 6) :
    ∫ x, f x ∂(empirical xi n ω) = (∑ i ∈ Finset.range n, f (xi i ω)) / n := by
  unfold empirical
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ => Integrable.of_finite)]
  simp only [integral_dirac]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]

lemma char (k : ℕ) (F G : Fin 6 → ℝ) (hG : StronglyMeasurable[revFiltration xi 3 k] G)
    (hset : ∀ s, MeasurableSet[revFiltration xi 3 k] s →
      ∫ ω in s, G ω ∂mu = ∫ ω in s, F ω ∂mu) :
    mu[F|revFiltration xi 3 k] =ᵐ[mu] G := by
  have hm : revFiltration xi 3 k ≤ (inferInstance : MeasurableSpace (Fin 6)) :=
    fun s _ => MeasurableSet.of_discrete
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm Integrable.of_finite
    (fun s _ _ => Integrable.of_finite.integrableOn) (fun s hs _ => hset s hs)
    hG.aestronglyMeasurable).symm

lemma emp3_const (ω : Fin 6) : empirical xi 3 ω = empirical xi 3 0 := by
  fin_cases ω <;> simp [empirical, xi, tab, Finset.sum_range_succ] <;> abel

lemma xi0 (ω : Fin 6) : xi 0 ω = tab ω 0 := rfl
lemma xi1 (ω : Fin 6) : xi 1 ω = tab ω 1 := rfl
lemma xi2 (ω : Fin 6) : xi 2 ω = tab ω 2 := rfl

lemma emp1 (g : Fin 3 → ℝ) (ω : Fin 6) :
    ∫ x, g x ∂(empirical xi 1 ω) = g (tab ω 0) := by
  rw [int_emp]; simp [Finset.sum_range_succ, xi0]

lemma emp2 (g : Fin 3 → ℝ) (ω : Fin 6) :
    ∫ x, g x ∂(empirical xi 2 ω) = (g (tab ω 0) + g (tab ω 1)) / 2 := by
  rw [int_emp]; simp [Finset.sum_range_succ, xi0, xi1]

lemma emp3 (g : Fin 3 → ℝ) (ω : Fin 6) :
    ∫ x, g x ∂(empirical xi 3 ω) = (g (tab ω 0) + g (tab ω 1) + g (tab ω 2)) / 3 := by
  rw [int_emp]; simp [Finset.sum_range_succ, xi0, xi1, xi2]

def rep : Fin 3 → Fin 6 := ![3, 1, 0]

lemma emp2_fac (ω : Fin 6) : empirical xi 2 ω = empirical xi 2 (rep (xi 2 ω)) := by
  fin_cases ω <;> simp [empirical, xi, tab, rep, Finset.sum_range_succ] <;> abel

lemma rev3_le : revFiltration xi 3 3 ≤ ⊥ := by
  apply iSup₂_le
  intro k hk
  have : k = 3 := by
    obtain ⟨h1, h2⟩ := hk
    have : (k:ℕ∞) ≤ ((3:ℕ):ℕ∞) := by simpa using h2
    have := Nat.cast_le.mp this
    omega
  subst this
  have e : empirical xi 3 = fun _ => empirical xi 3 0 := funext emp3_const
  rw [e, MeasurableSpace.comap_const]

lemma rev2_le : revFiltration xi 3 2 ≤ MeasurableSpace.comap (xi 2) ⊤ := by
  apply iSup₂_le
  intro k hk
  have : k = 2 ∨ k = 3 := by
    obtain ⟨h1, h2⟩ := hk
    have : (k:ℕ∞) ≤ ((3:ℕ):ℕ∞) := by simpa using h2
    have := Nat.cast_le.mp this
    omega
  rcases this with rfl | rfl
  · have e : empirical xi 2 = (fun j => empirical xi 2 (rep j)) ∘ xi 2 := funext emp2_fac
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  · have e : empirical xi 3 = fun _ => empirical xi 3 0 := funext emp3_const
    rw [e, MeasurableSpace.comap_const]
    exact bot_le

lemma meas_int (f : Fin 3 → ℝ) :
    Measurable (fun ν : Measure (Fin 3) => ∑ x, ν.real {x} • f x) := by
  apply Finset.measurable_sum
  intro x _
  simp only [measureReal_def, smul_eq_mul]
  exact ((Measure.measurable_coe (measurableSet_singleton x)).ennreal_toReal).mul_const _

lemma hyp : IsEmpiricalReverseMartingale mu 3 xi := by
  intro f hf hf0
  constructor
  · intro n _ _
    exact Integrable.of_finite
  · intro n hn1 hn3
    have hn : n ≤ 2 := by
      have : ((n + 1 : ℕ) : ℕ∞) ≤ ((3:ℕ):ℕ∞) := by simpa using hn3
      have := Nat.cast_le.mp this
      omega
    interval_cases n
    · -- n = 1
      show mu[fun ω => ∫ x, f x ∂(empirical xi 1 ω) | revFiltration xi 3 2]
        =ᵐ[mu] fun ω => ∫ x, f x ∂(empirical xi 2 ω)
      apply char
      · have hG : (fun ω => ∫ x, f x ∂(empirical xi 2 ω)) =
            (fun ν : Measure (Fin 3) => ∑ x, ν.real {x} • f x) ∘ empirical xi 2 := by
          funext ω
          exact integral_fintype (integrable_emp f 2 (by norm_num) ω)
        rw [hG]
        apply Measurable.stronglyMeasurable
        apply ((meas_int f).comp (comap_measurable (empirical xi 2))).mono _ le_rfl
        exact le_iSup₂ (f := fun (m : ℕ) (_ : 2 ≤ m ∧ (m : ℕ∞) ≤ 3) =>
          MeasurableSpace.comap (empirical xi m) inferInstance) 2 ⟨le_rfl, by norm_num⟩
      · intro s hs
        obtain ⟨B, _, rfl⟩ := rev2_le s hs
        rw [setint_mu, setint_mu]
        simp only [int_emp, Finset.sum_range_succ, Finset.sum_range_zero, xi0, xi1, xi2]
        classical
        simp only [Fin.sum_univ_six, Set.indicator_apply, Set.mem_preimage, xi2]
        simp only [tab, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
        by_cases h0 : (0 : Fin 3) ∈ B <;> by_cases h1 : (1 : Fin 3) ∈ B <;>
          by_cases h2 : (2 : Fin 3) ∈ B <;> simp [h0, h1, h2] <;> ring
    · -- n = 2
      show mu[fun ω => ∫ x, f x ∂(empirical xi 2 ω) | revFiltration xi 3 3]
        =ᵐ[mu] fun ω => ∫ x, f x ∂(empirical xi 3 ω)
      apply char
      · have hc : (fun ω => ∫ x, f x ∂(empirical xi 3 ω)) =
            fun _ => ∫ x, f x ∂(empirical xi 3 0) := by
          funext ω
          rw [emp3_const]
        rw [hc]
        exact stronglyMeasurable_const
      · intro s hs
        rcases MeasurableSpace.measurableSet_bot_iff.mp (rev3_le s hs) with rfl | rfl
        · simp
        · rw [setint_mu, setint_mu]
          simp only [int_emp, Finset.sum_range_succ, Finset.sum_range_zero, xi0, xi1, xi2]
          simp [Fin.sum_univ_six, Set.indicator, tab]
          ring

end OMA.W247b

open MeasureTheory OMA.S_mo_263843 OMA.W247b in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263843.main) := by
  intro h
  have := h (Fin 6) mu (Fin 3) 3 xi (fun _ => measurable_of_finite _) hyp 3 le_rfl
    (fun k x => if x = ![0, 0, 1] k then 1 else 0) (fun _ => measurable_of_finite _)
    (fun _ => ⟨1, fun x => by split_ifs <;> norm_num⟩) (Equiv.swap 1 2)
  rw [int_mu, int_mu] at this
  simp only [Fin.prod_univ_three] at this
  have e0 : (Equiv.swap (1:Fin 3) 2) 0 = 0 := by decide
  have e1 : (Equiv.swap (1:Fin 3) 2) 1 = 2 := Equiv.swap_apply_left _ _
  have e2 : (Equiv.swap (1:Fin 3) 2) 2 = 1 := Equiv.swap_apply_right _ _
  simp only [e0, e1, e2, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, zero_add,
    emp1, emp2, emp3] at this
  simp [Fin.sum_univ_six, tab] at this
  norm_num at this
