import OMAStatements.S_mo_62494_c2
open OMA.S_mo_62494_c2 Set MeasureTheory Complex
open scoped ComplexConjugate
noncomputable section
variable {G : Type} [Group G] {σ : G → ℂ → ℂ} {F : Set ℂ} {m : ℕ} {z w : ℂ}
private lemma dOpen : IsOpen D := Metric.isOpen_ball
private lemma dMeas : MeasurableSet D := dOpen.measurableSet

private lemma dlt (hz : z ∈ D) : ‖z‖ < 1 := by simpa [D, Metric.mem_ball] using hz
private lemma dc (hz : z ∈ D) : conj z ∈ D := by simpa [D, Metric.mem_ball] using dlt hz

private lemma low (_hz : z ∈ D) (hw : w ∈ D) :
    1-‖z‖ ≤ ‖1-z*w‖ := by
  have h := norm_sub_norm_le (1:ℂ) (z*w)
  rw [norm_one, norm_mul] at h
  exact le_trans (sub_le_sub_left (mul_le_of_le_one_right (norm_nonneg z) (dlt hw).le) 1) h

private lemma nz (hz : z ∈ D) (hw : w ∈ D) :
    1-z*w ≠ 0 := norm_pos_iff.mp ((sub_pos.mpr (dlt hz)).trans_le (low hz hw))

private lemma nzP (hz : z ∈ D) (hw : w ∈ D) :
    1+z*w ≠ 0 := by
  have hn : -z ∈ D := by simpa [D, Metric.mem_ball] using dlt hz
  simpa using nz hn hw

private lemma center (S : Surface σ F m) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h D) (hi : IntegrableOn h D (μ m)) :
    scale m * (∫ w in D, h w ∂μ m) = h 0 := by
  have ha (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : angle h r = h 0 := by
    have hc : closure (Metric.ball (0:ℂ) r) ⊆ D :=
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hr.2)
    exact (hh.mono hc).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
      (Metric.mem_ball_self hr.1)
  rw [S.polar h hh.continuousOn hi]
  calc
    _ = ∫ _r in Ioo (0:ℝ) 1, h 0 * (1:ℂ) ∂ν m :=
      setIntegral_congr_fun measurableSet_Ioo fun r hr => by simpa only [mul_one] using ha r hr
    _ = _ := by rw [integral_const_mul, S.mass, mul_one]

private lemma transform (hz : z ∈ D) (hw : w ∈ D) :
    conj (J z w) / (1-z*conj (shift z w))^2 = 1 / (1-z*conj z) := by
  have hp := nzP hz (dc hw)
  have hn := nz hz (dc hz)
  have eq : 1-z*conj (shift z w) = (1-z*conj z)/(1+z*conj w) := by
    simp only [shift, map_div₀, map_add, map_mul, map_one, Complex.conj_conj]
    field_simp
    ring
  rw [eq]
  simp only [J, map_div₀, map_pow, map_sub, map_one, map_mul, map_add, Complex.conj_conj]
  field_simp

private def pull (m : ℕ) (z : ℂ) (f : ℂ → ℂ) (u : ℂ) :=
  f (shift z u) * (J z u / (1-z*conj z))^m

private lemma recenter (hz : z ∈ D) (hw : w ∈ D) (f : ℂ → ℂ) :
    1/(1-z*conj (shift z w))^(2*m)*f (shift z w)*jac m (J z w) =
    pull m z f w := by
  calc
    _ = f (shift z w) * (J z w *
        (conj (J z w) / (1-z*conj (shift z w))^2))^m := by
      rw [pow_mul, mul_pow, div_pow, jac, map_pow]
      ring
    _ = _ := by rw [transform hz hw, ← div_eq_mul_one_div, pull]

private lemma pullHol (S : Surface σ F m) (hz : z ∈ D) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D) : DifferentiableOn ℂ (pull m z f) D := by
  have hin : DifferentiableOn ℂ (fun w => 1 + conj z * w) D :=
    (differentiableOn_const (1:ℂ)).add (differentiableOn_id.const_mul (conj z))
  have hs : DifferentiableOn ℂ (shift z) D :=
    ((differentiableOn_const z).add differentiableOn_id).div hin fun _ hw => nzP (dc hz) hw
  have hj : DifferentiableOn ℂ (J z) D :=
    (differentiableOn_const (1-z*conj z)).div (hin.pow 2) fun _ hw => pow_ne_zero _ (nzP (dc hz) hw)
  exact (hf.comp hs (S.aut z hz)).mul
    ((hj.div (differentiableOn_const (1-z*conj z)) fun _ _ => nz hz (dc hz)).pow m)

private def test (m : ℕ) (z : ℂ) (f : ℂ → ℂ) (w : ℂ) :=
  1/(1-z*conj w)^(2*m) * f w

private lemma testInt (S : Surface σ F m) (hz : z ∈ D) {f : ℂ → ℂ} (hf : SectionM σ m f) :
    IntegrableOn (test m z f) D (μ m) := by
  have hcont : ContinuousOn (fun w : ℂ => (1:ℂ)/(1-z*conj w)^(2*m)) D :=
    continuousOn_const.div
      ((continuousOn_const.sub (continuousOn_const.mul Complex.continuous_conj.continuousOn)).pow _)
      (fun _ hw => pow_ne_zero _ (nz hz (dc hw)))
  refine Integrable.bdd_mul (S.growth f hf) (hcont.aestronglyMeasurable dMeas)
    (c := 1/(1-‖z‖)^(2*m)) ?_
  filter_upwards [ae_restrict_mem dMeas] with w hw
  rw [norm_div, norm_one, norm_pow]
  have hp := sub_pos.mpr (dlt hz)
  exact one_div_le_one_div_of_le (pow_pos hp _) (pow_le_pow_left₀ hp.le (low hz (dc hw)) _)

private lemma disk (S : Surface σ F m) (hz : z ∈ D) {f : ℂ → ℂ} (hf : SectionM σ m f) :
    scale m * (∫ w in D, test m z f w ∂μ m) = f z := by
  obtain ⟨h1,h2⟩ := S.change z hz _ (testInt S hz hf)
  have heq : EqOn (fun u => test m z f (shift z u) * jac m (J z u)) (pull m z f) D :=
    fun _ hw => recenter hz hw f
  rw [h2, setIntegral_congr_fun dMeas heq, center S (pullHol S hz hf.1) (h1.congr_fun heq dMeas)]
  simp [pull, shift, J, div_self (nz hz (dc hz))]

private lemma foldTerm (_S : Surface σ F m) (hw : w ∈ D) {f : ℂ → ℂ}
    (hf : SectionM σ m f) (g : G) :
    conj (term σ m z g w) * f w =
    scale m * (test m z f (σ g w) * jac m (deriv (σ g) w)) := by
  have hs : conj (scale m) = scale m := by
    unfold scale
    rw [map_sub, map_mul, map_natCast, map_one, map_ofNat]
  simp only [term, map_mul, map_div₀, map_pow, map_sub, map_one, hs, Complex.conj_conj]
  rw [← hf.2 g w hw]
  simp only [test, jac, map_pow]
  ring

private lemma reproduce (S : Surface σ F m) (hz : z ∈ D) {f : ℂ → ℂ}
    (hf : SectionM σ m f) :
    (∫ w in F, kernel σ m z w * f w ∂μ m) = f z := by
  rw [← disk S hz hf, S.unfoldDisk _ (testInt S hz hf), ← integral_const_mul]
  refine setIntegral_congr_fun S.compact.measurableSet ?_
  intro w hw
  dsimp only [kernel]
  rw [Complex.conj_tsum, ← tsum_mul_right, ← tsum_mul_left]
  exact tsum_congr fun g => foldTerm S (S.inside hw) hf g

private lemma chain (S : Surface σ F m) (g h : G) (hw : w ∈ D) :
    deriv (σ (g*h)) w = deriv (σ g) (σ h w) * deriv (σ h) w := by
  have he : σ (g*h) =ᶠ[nhds w] (σ g ∘ σ h) := by
    filter_upwards [dOpen.mem_nhds hw] with u hu
    exact S.law g h u hu
  rw [he.deriv_eq]
  exact deriv_comp w ((S.hol g).differentiableAt (dOpen.mem_nhds (S.maps h hw)))
    ((S.hol h).differentiableAt (dOpen.mem_nhds hw))

private lemma automorphic (S : Surface σ F m) (z : ℂ) (h : G) (hw : w ∈ D) :
    (∑' g, term σ m z g (σ h w)) * deriv (σ h) w ^ m = ∑' g, term σ m z g w := by
  rw [← tsum_mul_right]
  refine Eq.trans (b := ∑' g, term σ m z (g*h) w) ?_
    ((Equiv.mulRight h).tsum_eq (fun g => term σ m z g w))
  refine tsum_congr fun g => ?_
  dsimp only [term]
  rw [S.law g h w hw, chain S g h hw, mul_pow, mul_assoc]

private lemma holoTerm (S : Surface σ F m) (hz : z ∈ D) (g : G) :
    DifferentiableOn ℂ (term σ m z g) D := by
  have hd := ((differentiableOn_const (1:ℂ)).sub ((S.hol g).const_mul (conj z))).pow (2*m)
  have hne : ∀ u ∈ D, (1-conj z*σ g u)^(2*m) ≠ 0 :=
    fun _ hu => pow_ne_zero _ (nz (dc hz) (S.maps g hu))
  exact ((differentiableOn_const (scale m)).div hd hne).mul (((S.hol g).deriv dOpen).pow m)

private lemma holo (S : Surface σ F m) (hz : z ∈ D) :
    DifferentiableOn ℂ (fun u => ∑' g, term σ m z g u) D := by
  intro w hw
  obtain ⟨U,hu,ho,hsub,b,hb,hbound⟩ := S.normal w hw
  let A := ‖scale m‖ / (1-‖conj z‖)^(2*m)
  have hpos := sub_pos.mpr (dlt (dc hz))
  have hA : 0 ≤ A := div_nonneg (norm_nonneg _) (pow_nonneg hpos.le _)
  have hd : DifferentiableOn ℂ (fun u => ∑' g, term σ m z g u) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := term σ m z) (hb.mul_left A) (fun g => (holoTerm S hz g).mono hsub) ho ?_
    intro g u h
    dsimp only [term]
    rw [norm_mul, norm_div, norm_pow, norm_pow]
    have hdle := low (dc hz) (S.maps g (hsub h))
    exact mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hpos _)
        (pow_le_pow_left₀ hpos.le hdle _))
      (hbound g u h) (pow_nonneg (norm_nonneg _) _) hA
  exact (hd.differentiableAt (ho.mem_nhds hu)).differentiableWithinAt

private lemma kernelSection (S : Surface σ F m) (hz : z ∈ D) :
    SectionM σ m (fun w => conj (kernel σ m z w)) := by
  simp only [kernel, Complex.conj_conj]
  exact ⟨holo S hz, fun h _ hw => automorphic S z h hw⟩

private lemma basisKernel (S : Surface σ F m) (hz : z ∈ D)
    {N : ℕ} (s : Fin N → ℂ → ℂ) (B : CompleteON σ F m s) :
    ∀ w ∈ D, kernel σ m z w = ∑ i, s i z * conj (s i w) := by
  obtain ⟨a,ha⟩ := B.2.2 _ (kernelSection S hz)
  have he (u : ℂ) (hu : u ∈ D) :
      kernel σ m z u = ∑ i, conj (a i) * conj (s i u) := by
    have e := congrArg (conj : ℂ → ℂ) (ha u hu)
    simpa only [Complex.conj_conj, map_sum, map_mul] using e
  have hc (j : Fin N) : s j z = conj (a j) := by
    let v := fun (i : Fin N) (w : ℂ) => conj (a i) * (conj (s i w) * s j w)
    have hi (i : Fin N) (_ : i ∈ Finset.univ) : IntegrableOn (v i) F (μ m) :=
      Integrable.const_mul (B.2.1 i j).1 _
    calc
      _ = ∫ w in F, kernel σ m z w * s j w ∂μ m := (reproduce S hz (B.1 j)).symm
      _ = ∫ w in F, ∑ i, v i w ∂μ m := by
        refine setIntegral_congr_fun S.compact.measurableSet ?_
        intro u hu
        simp only [v, he u (S.inside hu), Finset.sum_mul, mul_assoc]
      _ = ∑ i, ∫ w in F, v i w ∂μ m := integral_finsetSum Finset.univ hi
      _ = ∑ i : Fin N, conj (a i) * (if i = j then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [v]
        rw [integral_const_mul, (B.2.1 i j).2]
      _ = _ := by simp
  intro u hu
  simp only [he u hu, hc]

theorem OMA.solution : type_of% @OMA.S_mo_62494_c2.main := by
  intro Γ _ _ γ P k _ S z hz
  exact ⟨kernelSection S hz, fun _ hf => reproduce S hz hf, fun s B => basisKernel S hz s B⟩

end
