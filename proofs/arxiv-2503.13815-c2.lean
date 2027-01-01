import OMAStatements.S_arxiv_2503_13815_c2
import Mathlib

namespace ConfTorus
open OMA.S_arxiv_2503_13815_c2 Matrix

variable {n : ℕ} {u : (Fin n → ℝ) → ℝ}

abbrev D (a b : Fin n) : ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) a b

noncomputable abbrev cg (u : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
  fun x => Real.exp (2 * u x) • (1 : Matrix (Fin n) (Fin n) ℝ)

lemma exists_min (hc : Continuous u) (hp : ∀ (x : Fin n → ℝ) (k : Fin n → ℤ), u (x + fun i => (k i : ℝ)) = u x) :
    ∃ x₀, ∀ x, u x₀ ≤ u x := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨x₀, _, h⟩ := hK.exists_isMinOn ⟨0, fun _ _ => by simp⟩ hc.continuousOn
  refine ⟨x₀, fun x => ?_⟩
  have h1 := hp (fun i => Int.fract (x i)) (fun i => ⌊x i⌋)
  have h2 : ((fun i => Int.fract (x i)) + fun i => ((⌊x i⌋ : ℤ) : ℝ)) = x := by
    funext i; simp [Int.fract_add_floor]
  rw [h2] at h1
  rw [h1]
  exact h (fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

lemma pd_cg (hu : ContDiff ℝ 2 u) (i a b : Fin n) (x : Fin n → ℝ) :
    pd i (fun y => cg u y a b) x = 2 * Real.exp (2 * u x) * pd i u x * D a b := by
  have hd : DifferentiableAt ℝ u x := (hu.differentiable (by norm_num)).differentiableAt
  have h := ((hd.hasFDerivAt.const_mul 2).exp.mul_const (D a b))
  unfold pd
  have e : (fun y => cg u y a b) = fun y => Real.exp (2 * u y) * D a b := by
    funext y; simp [cg, D, Matrix.smul_apply]
  rw [e, h.fderiv]
  simp; ring

lemma inv_cg (x : Fin n → ℝ) : (cg u x)⁻¹ = (Real.exp (2 * u x))⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  apply Matrix.inv_eq_right_inv
  have := (Real.exp_pos (2 * u x)).ne'
  simp [cg, smul_smul, this]

lemma chr (hu : ContDiff ℝ 2 u) (k i j : Fin n) :
    christoffel (cg u) k i j = fun x => D j k * pd i u x + D i k * pd j u x - D i j * pd k u x := by
  funext x
  unfold christoffel
  simp only [pd_cg hu, inv_cg]
  have h0 := (Real.exp_pos (2 * u x)).ne'
  rw [Finset.sum_eq_single k]
  · simp [D]; field_simp
  · intro l _ hl
    simp [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hl)]
  · simp

lemma pd_diff (hu : ContDiff ℝ 2 u) (i : Fin n) : Differentiable ℝ (pd i u) := by
  have h : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  exact (h.differentiable (by norm_num)).clm_apply (differentiable_const _)

lemma pd_chr (hu : ContDiff ℝ 2 u) (a k i j : Fin n) (x : Fin n → ℝ) :
    pd a (christoffel (cg u) k i j) x =
      D j k * pd a (pd i u) x + D i k * pd a (pd j u) x - D i j * pd a (pd k u) x := by
  rw [chr hu]
  have h : ∀ i, HasFDerivAt (pd i u) (fderiv ℝ (pd i u) x) x := fun i => (pd_diff hu i x).hasFDerivAt
  have := (((h i).const_mul (D j k)).add ((h j).const_mul (D i k))).sub ((h k).const_mul (D i j))
  have e : (fun x => D j k * pd i u x + D i k * pd j u x - D i j * pd k u x) =
      ((fun y => D j k * pd i u y) + fun y => D i k * pd j u y) - fun y => D i j * pd k u y := rfl
  rw [e]
  show fderiv ℝ _ x (Pi.single a 1) = _
  rw [this.fderiv]
  simp [pd]

/-- At a critical point the curvature is given by second derivatives only. -/
lemma riem (hu : ContDiff ℝ 2 u) {x : Fin n → ℝ} (h0 : ∀ i, pd i u x = 0) {p q : Fin n} (hpq : p ≠ q) :
    riemann (cg u) p q p q x = -pd p (pd p u) x - pd q (pd q u) x := by
  unfold riemann
  rw [pd_chr hu, pd_chr hu]
  simp only [chr hu, h0]
  simp [D, Matrix.one_apply, hpq, hpq.symm]

lemma curv_single (c : ℝ) (x : Fin n → ℝ) (p q : Fin n) :
    curv (cg u) x (Pi.single p c) (Pi.single q c) = c ^ 4 * Real.exp (2 * u x) * riemann (cg u) p q p q x := by
  unfold curv
  rw [Finset.sum_eq_single p (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp),
    Finset.sum_eq_single q (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp),
    Finset.sum_eq_single q (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp),
    Finset.sum_eq_single p (fun l _ hl => Finset.sum_eq_zero fun s _ => by
      by_cases hs : s = p
      · subst hs; simp [cg, Matrix.one_apply_ne hl]
      · simp [Pi.single_eq_of_ne hs]) (by simp),
    Finset.sum_eq_single p (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
  simp [cg]; ring

lemma second_nonneg (hu : ContDiff ℝ 2 u) {x₀ : Fin n → ℝ} (hmin : ∀ x, u x₀ ≤ u x) (p : Fin n) :
    0 ≤ pd p (pd p u) x₀ := by
  by_contra hneg
  push Not at hneg
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x₀ + t • (Pi.single p (1 : ℝ) : Fin n → ℝ)) (Pi.single p 1) t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const (Pi.single p (1 : ℝ) : Fin n → ℝ)).const_add x₀
  have hF : ∀ (f : (Fin n → ℝ) → ℝ), Differentiable ℝ f → ∀ t : ℝ,
      HasDerivAt (fun t : ℝ => f (x₀ + t • (Pi.single p (1 : ℝ) : Fin n → ℝ))) (pd p f (x₀ + t • Pi.single p 1)) t :=
    fun f hf t => (hf _).hasFDerivAt.comp_hasDerivAt t (hline t)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun t => u (x₀ + t • (Pi.single p (1 : ℝ) : Fin n → ℝ)) := ⟨_, rfl⟩
  have h1 : deriv φ = fun t => pd p u (x₀ + t • Pi.single p 1) := by
    funext t; rw [hφ]; exact (hF u (hu.differentiable (by norm_num)) t).deriv
  have h2 : deriv (deriv φ) 0 = pd p (pd p u) x₀ := by
    rw [h1, (hF _ (pd_diff hu p) 0).deriv]; simp
  have hm : IsLocalMin φ 0 := Filter.Eventually.of_forall fun t => by rw [hφ]; simpa using hmin _
  have hcont : ContinuousAt φ 0 := by rw [hφ]; exact (hF u (hu.differentiable (by norm_num)) 0).continuousAt
  have hM : IsLocalMax φ 0 := isLocalMax_of_deriv_deriv_neg (by rw [h2]; exact hneg) hm.deriv_eq_zero hcont
  have hconst : φ =ᶠ[nhds 0] fun _ => φ 0 := by
    filter_upwards [hm, hM] with t a b using le_antisymm b a
  have h3 : deriv (deriv φ) 0 = 0 := by
    have := hconst.deriv.deriv_eq
    rw [this]; simp
  rw [h2] at h3; linarith

end ConfTorus

open ConfTorus OMA.S_arxiv_2503_13815_c2 Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13815_c2.main := by
  intro n m _ _ u hu hp hpos
  obtain ⟨x₀, hmin⟩ := exists_min hu.continuous hp
  have h0 : ∀ i, pd i u x₀ = 0 := fun i => by
    have : IsLocalMin u x₀ := Filter.Eventually.of_forall hmin
    unfold pd; rw [this.fderiv_eq_zero]; rfl
  have hc : Real.exp (-u x₀) * Real.exp (-u x₀) * Real.exp (2 * u x₀) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  have hfr : IsOrthonormalFrame (cg u) x₀ (fun p => Pi.single p (Real.exp (-u x₀))) := by
    intro p q
    rw [Finset.sum_eq_single p (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp),
      Finset.sum_eq_single q (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
    by_cases h : p = q
    · subst h; simp [cg]; linarith
    · simp [cg, Matrix.one_apply_ne h, h]
  have hlt := hpos x₀ _ hfr
  refine absurd hlt (not_lt.2 (Finset.sum_nonpos fun p _ => Finset.sum_nonpos fun q hq => ?_))
  have hpq : p ≠ q := (Finset.mem_Ioi.1 hq).ne
  have := curv_single (u := u) (Real.exp (-u x₀)) x₀ p q
  refine (le_of_eq this).trans ?_
  rw [riem hu h0 hpq]
  have a := second_nonneg hu hmin p
  have b := second_nonneg hu hmin q
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
