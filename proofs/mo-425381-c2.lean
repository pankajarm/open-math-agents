import OMAStatements.S_mo_425381_c2
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_425381_c2 MeasureTheory Finset
variable {G Γ : Type} [Group G] [Group Γ] [Fintype Γ]

private lemma invariant (σ : Γ →* G) (a : G → ℂ) (δ : Γ) (g : G) :
    avg σ a (σ δ * g) = avg σ a g := by
  unfold avg
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight δ) _ _ fun γ => ?_
  change a (σ γ * (σ δ * g)) = a (σ (γ*δ) * g)
  rw [map_mul, mul_assoc]

private lemma integrate [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] (σ : Γ →* G) (a K : G → ℂ)
    (hi : ∀ γ g, K (σ γ * g) = K g) (h : Integrable (fun g => K g * a g) μ) :
    (∫ g, K g * avg σ a g ∂μ) = ∫ g, K g * a g ∂μ := by
  let F := fun g => K g * a g
  have e (g : G) : K g * avg σ a g =
      (Fintype.card Γ : ℂ)⁻¹ * ∑ γ, F (σ γ * g) := by
    simp only [avg, F, hi, ← mul_sum]
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_finsetSum]
  · simp only [integral_mul_left_eq_self F, sum_const, card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (NeZero.ne (Fintype.card Γ : ℂ)) _
  · intro γ _
    exact (measurePreserving_mul_left μ (σ γ)).integrable_comp_of_integrable h

private lemma gaussianIdentity (x s r : ℝ) :
    Complex.exp (-(Real.pi:ℂ) * ((s^2*r:ℝ):ℂ)) * phase x r =
      phase ((x:ℂ) + Complex.I * (s:ℂ)^2) r := by
  unfold phase
  rw [← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_pow]
  congr 1
  linear_combination -(Real.pi:ℂ) * (s:ℂ)^2 * r * Complex.I_sq

theorem OMA.solution : type_of% @OMA.S_mo_425381_c2.main := by
  intro V L G Γ J sm gr act grp ft fj dj m mm μ ml pr σ ι Q P t R d x s hs
    hL hG hQ hP hR hint horth z hsum K f
  have hk (γ : Γ) (g : G) : K (σ γ * g) = K g := by
    obtain ⟨e,he⟩ := hL γ
    unfold K kernel
    rw [← e.tsum_eq]
    simp only [he, mul_inv_rev, mul_smul, inv_smul_smul, hG]
  refine ⟨fun γ g => ⟨hk γ g, invariant σ _ γ g⟩, ?_⟩
  let C := fun i => (s:ℂ)^d * ∑' l, P i (ι l) * phase z (Q (ι l))
  have expansion (g : G) : K g = ∑ i, C i * R i g := by
    have term (l : L) :
        gaussian Q (P t) (s • (g⁻¹ • ι l)) * phase x (Q (ι l)) =
        ∑ i, ((s:ℂ)^d * R i g) * (P i (ι l) * phase z (Q (ι l))) := by
      unfold gaussian
      rw [hP,hQ,hG,hR,mul_assoc _ (Complex.exp _),gaussianIdentity]
      rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intro i _
      unfold z
      ring
    unfold K kernel
    simp_rw [term]
    rw [Summable.tsum_finsetSum (fun i _ => (hsum i).mul_left ((s:ℂ)^d * R i g))]
    apply sum_congr rfl
    intro i _
    rw [tsum_mul_left]
    unfold C
    ring
  have kd (g : G) : K g * dual R t g = ∑ i, C i * (R i g * dual R t g) := by
    rw [expansion, sum_mul]
    simp only [mul_assoc]
  have integr (i : J) : Integrable (fun g => C i * (R i g * dual R t g)) μ :=
    (hint i).const_mul (C i)
  have hkd : Integrable (fun g => K g * dual R t g) μ := by
    simp_rw [kd]
    exact integrable_finsetSum _ fun i _ => integr i
  unfold f
  rw [integrate μ σ _ K hk hkd]
  simp_rw [kd]
  rw [integral_finsetSum _ fun i _ => integr i]
  simp only [integral_const_mul, horth, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
  unfold C
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))
