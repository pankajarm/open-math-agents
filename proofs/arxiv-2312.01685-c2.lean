import OMAStatements.S_arxiv_2312_01685_c2
import Mathlib

namespace FastU

open MeasureTheory OMA.S_arxiv_2312_01685_c2

/-- A function whose derivative is at most `A exp(-m s)`. -/
lemma grow {G g : ℝ → ℝ} {A m : ℝ} (hm : 0 < m)
    (hG : ∀ s, 0 ≤ s → HasDerivWithinAt G (g s) (Set.Ici 0) s)
    (hg : ∀ s, 0 ≤ s → g s ≤ A * Real.exp (-(m * s))) {s : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A) :
    G s - G 0 ≤ A / m := by
  have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => G s + A / m * Real.exp (-(m * s)))
      (g s - A * Real.exp (-(m * s))) (Set.Ici 0) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-(m * s))) (Real.exp (-(m * s)) * (-m)) s := by
      have := ((hasDerivAt_id s).const_mul m).neg.exp
      simpa using this
    refine ((hG s hs).add (h1.hasDerivWithinAt.const_mul (A / m))).congr_deriv ?_
    field_simp
    ring
  have anti : AntitoneOn (fun s => G s + A / m * Real.exp (-(m * s))) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs => (hd s hs).continuousWithinAt) ?_ ?_
    · intro s hs; rw [interior_Ici] at hs
      exact ((hd s (le_of_lt hs)).hasDerivAt (Ici_mem_nhds hs)).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Ici] at hs
      rw [((hd s (le_of_lt hs)).hasDerivAt (Ici_mem_nhds hs)).deriv]
      linarith [hg s (le_of_lt hs)]
  have h := anti (Set.mem_Ici.2 le_rfl) hs hs
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  have : 0 ≤ A / m * Real.exp (-(m * s)) := by positivity
  linarith

/-- The quadratic remainder for `q = 3`. -/
lemma rem_le {x p : ℝ} (hp : 0 < p) : |(|x| * x - p ^ 2 - 2 * p * (x - p))| ≤ (x - p) ^ 2 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_le]; constructor <;> nlinarith [sq_nonneg (x - p)]
  · rw [abs_of_nonpos h, abs_le]; constructor <;> nlinarith [mul_nonneg (neg_nonneg.2 h) hp.le, sq_nonneg p, sq_nonneg x]

variable {N : ℕ} {Om : Set (EuclideanSpace ℝ (Fin N))} {phi e : EuclideanSpace ℝ (Fin N) → ℝ}

lemma bdd_mul' (hO : IsOpen Om) {f g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : Integrable f (volume.restrict Om)) (hg : IsTest Om g) :
    Integrable (fun x => f x * g x) (volume.restrict Om) := by
  obtain ⟨B, hB⟩ := hg.bounded
  have hm : AEStronglyMeasurable g (volume.restrict Om) :=
    hg.smooth.continuousOn.aestronglyMeasurable hO.measurableSet
  have hb : ∀ᵐ x ∂(volume.restrict Om), ‖g x‖ ≤ B := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx using (hB x hx).1
  exact Integrable.mul_bdd hf hm hb

/-- The four facts at a fixed time. -/
lemma fixed (hO : IsOpen Om) (hb : Bornology.IsBounded Om) {nu c : ℝ} (hc : 0 < c) (hnu : 0 < nu)
    (hphi : IsProfile Om phi) (he : IsEigen Om phi e nu c) {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw : MemLp w 2 (volume.restrict Om)) :
    |((∫ x in Om, w x * lap e x) + 2 * ∫ x in Om, |w x| * w x * e x) +
        nu / 2 * ∫ x in Om, (|w x| * w x - phi x ^ 2) * e x| ≤
      (4 + nu) / 2 * c * ∫ x in Om, (w x - phi x) ^ 2 * phi x ∧
    (∫ x in Om, (|w x| * w x - phi x ^ 2) * e x) =
      (∫ x in Om, |w x| * w x * e x) - ∫ x in Om, phi x ^ 2 * e x ∧
    ∀ eta : ℝ, 0 < eta → |∫ x in Om, (|w x| * w x - phi x ^ 2) * e x| ≤
      c * ((∫ x in Om, (w x - phi x) ^ 2 * phi x) + (eta * (∫ x in Om, phi x ^ 2 * phi x) +
        1 / eta * ∫ x in Om, (w x - phi x) ^ 2 * phi x)) := by
  obtain ⟨tp, pos, stat⟩ := hphi
  obtain ⟨te, heq⟩ := he
  have : IsFiniteMeasure (volume.restrict Om) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hmem := ae_restrict_mem (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) hO.measurableSet
  have i1 : Integrable w (volume.restrict Om) := hw.integrable one_le_two
  have i2 : Integrable (fun x => w x ^ 2) (volume.restrict Om) := hw.integrable_sq
  have i3 : Integrable (fun x => |w x| * w x) (volume.restrict Om) := by
    refine i2.mono (hw.1.norm.mul hw.1) (Filter.Eventually.of_forall fun x => ?_)
    simp [sq]
  have p1 : Integrable phi (volume.restrict Om) := by
    simpa using bdd_mul' hO (integrable_const (1 : ℝ)) tp
  have p2 : Integrable (fun x => phi x ^ 2) (volume.restrict Om) := by
    simpa [sq] using bdd_mul' hO p1 tp
  have d2 : Integrable (fun x => (w x - phi x) ^ 2) (volume.restrict Om) := by
    have := (i2.sub ((bdd_mul' hO i1 tp).const_mul 2)).add p2
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have iE := bdd_mul' hO d2 tp
  have j1 := bdd_mul' hO i3 te
  have j2 := bdd_mul' hO p2 te
  have j3 : Integrable (fun x => (|w x| * w x - phi x ^ 2) * e x) (volume.restrict Om) := by
    refine (j1.sub j2).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have split : (∫ x in Om, (|w x| * w x - phi x ^ 2) * e x) =
      (∫ x in Om, |w x| * w x * e x) - ∫ x in Om, phi x ^ 2 * e x := by
    rw [← integral_sub j1 j2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only []; ring)
  have lape : ∀ x ∈ Om, lap e x = -(4 + nu) * (phi x * e x) := fun x hx => by
    linarith [(heq x hx).1]
  have k1 : Integrable (fun x => w x * lap e x) (volume.restrict Om) := by
    refine ((bdd_mul' hO (bdd_mul' hO i1 tp) te).const_mul (-(4 + nu))).congr ?_
    filter_upwards [hmem] with x hx
    rw [lape x hx]; ring
  have k2 : Integrable (fun x => phi x * lap e x) (volume.restrict Om) := by
    refine ((bdd_mul' hO (bdd_mul' hO p1 tp) te).const_mul (-(4 + nu))).congr ?_
    filter_upwards [hmem] with x hx
    rw [lape x hx]; ring
  have st := stat e te
  refine ⟨?_, split, ?_⟩
  · have r1 : Integrable (fun x => w x * lap e x - phi x * lap e x) (volume.restrict Om) := k1.sub k2
    have r2 : Integrable (fun x => (2 + nu / 2) * ((|w x| * w x - phi x ^ 2) * e x))
        (volume.restrict Om) := j3.const_mul _
    have id1 : ((∫ x in Om, w x * lap e x) + 2 * ∫ x in Om, |w x| * w x * e x) +
        nu / 2 * (∫ x in Om, (|w x| * w x - phi x ^ 2) * e x) =
        ∫ x in Om, ((w x * lap e x - phi x * lap e x) +
          (2 + nu / 2) * ((|w x| * w x - phi x ^ 2) * e x)) := by
      rw [integral_add r1 r2, integral_sub k1 k2, integral_const_mul, split]
      linarith
    rw [id1, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae (r1.add r2).abs (iE.const_mul _) ?_)
    filter_upwards [hmem] with x hx
    have hp := pos x hx
    have hr := rem_le (x := w x) hp
    have ha := (heq x hx).2
    have e1 : (w x * lap e x - phi x * lap e x) + (2 + nu / 2) * ((|w x| * w x - phi x ^ 2) * e x) =
        (4 + nu) / 2 * ((|w x| * w x - phi x ^ 2 - 2 * phi x * (w x - phi x)) * e x) := by
      rw [lape x hx]; ring
    rw [e1, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (4 + nu) / 2)]
    have := mul_le_mul hr ha (abs_nonneg _) (sq_nonneg _)
    calc _ ≤ (4 + nu) / 2 * ((w x - phi x) ^ 2 * (c * phi x)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  · intro eta heta
    have q := bdd_mul' hO p2 tp
    have q1 : Integrable (fun x => eta * (phi x ^ 2 * phi x) + 1 / eta * ((w x - phi x) ^ 2 * phi x))
        (volume.restrict Om) := (q.const_mul _).add (iE.const_mul _)
    rw [← integral_const_mul eta, ← integral_const_mul (1 / eta),
      ← integral_add (q.const_mul _) (iE.const_mul _), ← integral_add iE q1, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae j3.abs ((iE.add q1).const_mul _) ?_)
    filter_upwards [hmem] with x hx
    have hp := pos x hx
    have hr := rem_le (x := w x) hp
    have ha := (heq x hx).2
    have y : 2 * (phi x * |w x - phi x|) ≤ eta * phi x ^ 2 + 1 / eta * (w x - phi x) ^ 2 := by
      have h0 := sq_nonneg (eta * phi x - |w x - phi x|)
      have h1 : eta * (eta * phi x ^ 2 + 1 / eta * (w x - phi x) ^ 2) =
          (eta * phi x) ^ 2 + |w x - phi x| ^ 2 := by rw [sq_abs]; field_simp
      have h2 : eta * (2 * (phi x * |w x - phi x|)) ≤
          eta * (eta * phi x ^ 2 + 1 / eta * (w x - phi x) ^ 2) := by rw [h1]; nlinarith
      exact le_of_mul_le_mul_left h2 heta
    have h3 : |(|w x| * w x - phi x ^ 2)| ≤ (w x - phi x) ^ 2 + (eta * phi x ^ 2 +
        1 / eta * (w x - phi x) ^ 2) := by
      have h4 := abs_add_le (|w x| * w x - phi x ^ 2 - 2 * phi x * (w x - phi x))
        (2 * phi x * (w x - phi x))
      rw [sub_add_cancel, abs_mul (2 * phi x), abs_of_pos (by positivity : 0 < 2 * phi x)] at h4
      linarith
    rw [abs_mul]
    calc _ ≤ ((w x - phi x) ^ 2 + (eta * phi x ^ 2 + 1 / eta * (w x - phi x) ^ 2)) * (c * phi x) :=
          mul_le_mul h3 ha (abs_nonneg _) (by positivity)
      _ = _ := by ring

end FastU

open FastU MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_01685_c2.main := by
  intro N Om phi e v nu c K hO hb hnu hc hphi he hv hup hY
  have te := he.1
  set E := OMA.S_arxiv_2312_01685_c2.relEnergy Om phi v with hE
  set Y : ℝ → ℝ := fun s => ∫ x in Om, (|v s x| * v s x - phi x ^ 2) * e x with hYd
  have fx := fun s (hs : 0 ≤ s) => fixed hO hb hc hnu hphi he (hv.1 s hs)
  have E0 : ∀ s, 0 ≤ E s := by
    intro s
    refine setIntegral_nonneg hO.measurableSet fun x hx => ?_
    exact mul_nonneg (sq_nonneg _) (hphi.2.1 x hx).le
  have hK : 0 ≤ K := by
    have := (E0 0).trans (hup 0 le_rfl)
    simpa using this
  set D : ℝ → ℝ := fun s => (∫ x in Om, v s x * OMA.S_arxiv_2312_01685_c2.lap e x) +
    2 * ∫ x in Om, |v s x| * v s x * e x with hD
  have dY : ∀ s, 0 ≤ s → HasDerivWithinAt Y (D s) (Set.Ici 0) s := by
    intro s hs
    refine ((hv.2 e te s hs).sub_const (∫ x in Om, phi x ^ 2 * e x)).congr
      (fun r hr => (fx r hr).2.1) (fx s hs).2.1
  set m := nu / 2 with hm
  have hm0 : 0 < m := by positivity
  set A := (4 + nu) / 2 * c * K with hA
  have hA0 : 0 ≤ A := by positivity
  have exm : ∀ s, Real.exp (m * s) * Real.exp (-(nu * s)) = Real.exp (-(m * s)) := by
    intro s; rw [← Real.exp_add]; congr 1; rw [hm]; ring
  have dG : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => Real.exp (m * s) * Y s)
      (Real.exp (m * s) * (D s + m * Y s)) (Set.Ici 0) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (m * s)) (Real.exp (m * s) * m) s := by
      have := ((hasDerivAt_id s).const_mul m).exp
      simpa using this
    refine (h1.hasDerivWithinAt.mul (dY s hs)).congr_deriv ?_
    ring
  have bG : ∀ s, 0 ≤ s → |Real.exp (m * s) * (D s + m * Y s)| ≤ A * Real.exp (-(m * s)) := by
    intro s hs
    rw [abs_mul, abs_of_pos (Real.exp_pos _), ← exm s]
    have h1 := (fx s hs).1
    have h2 : (4 + nu) / 2 * c * E s ≤ A * Real.exp (-(nu * s)) := by
      rw [hA, mul_assoc _ K]
      exact mul_le_mul_of_nonneg_left (hup s hs) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos (m * s)).le
    refine h3.trans (le_of_eq ?_)
    ring
  set d := |Y 0| - A / m with hd
  have hd0 : 0 < d := by
    have : A / m = (4 + nu) * c * K / nu := by rw [hA, hm]; field_simp
    rw [hd, this]; exact sub_pos.2 hY
  have low : ∀ s, 0 ≤ s → d ≤ Real.exp (m * s) * |Y s| := by
    intro s hs
    have g1 := grow hm0 dG (fun r hr => (le_abs_self _).trans (bG r hr)) hs hA0
    have g2 := grow (G := fun s => -(Real.exp (m * s) * Y s)) hm0 (fun r hr => (dG r hr).neg)
      (fun r hr => (neg_le_abs _).trans (bG r hr)) hs hA0
    simp only [mul_zero, Real.exp_zero, one_mul] at g1 g2
    have h1 : |Real.exp (m * s) * Y s - Y 0| ≤ A / m := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 := abs_sub_abs_le_abs_sub (Y 0) (Real.exp (m * s) * Y s)
    rw [abs_sub_comm, abs_mul, abs_of_pos (Real.exp_pos _)] at h2
    linarith
  set M := ∫ x in Om, phi x ^ 2 * phi x with hM
  have hM0 : 0 ≤ M := setIntegral_nonneg hO.measurableSet fun x hx =>
    mul_nonneg (sq_nonneg _) (hphi.2.1 x hx).le
  set t := d / (2 * c * (M + 1)) with ht
  have ht0 : 0 < t := by positivity
  have htM : c * (t * M) ≤ d / 2 := by
    have : c * (t * (M + 1)) = d / 2 := by rw [ht]; field_simp
    nlinarith [mul_pos hc ht0]
  refine ⟨d / 2 / (c * (1 + 1 / t)), by positivity, fun s hs => ?_⟩
  have h1 := low s hs
  have h2 := (fx s hs).2.2 (t * Real.exp (-(m * s))) (mul_pos ht0 (Real.exp_pos _))
  have P := Real.exp_pos (m * s)
  have e1 : Real.exp (m * s) * Real.exp (-(m * s)) = 1 := by rw [← Real.exp_add]; simp
  have P1 : 1 ≤ Real.exp (m * s) := Real.one_le_exp (by positivity)
  have e2 : 1 / (t * Real.exp (-(m * s))) = 1 / t * Real.exp (m * s) := by
    rw [Real.exp_neg]; field_simp
  have h3 : d ≤ Real.exp (m * s) * (c * (E s + (t * Real.exp (-(m * s)) * M +
      1 / (t * Real.exp (-(m * s))) * E s))) := h1.trans (mul_le_mul_of_nonneg_left h2 P.le)
  rw [e2] at h3
  have h4 : Real.exp (m * s) * (c * (E s + (t * Real.exp (-(m * s)) * M + 1 / t * Real.exp (m * s) * E s)))
      = c * (t * M) * (Real.exp (m * s) * Real.exp (-(m * s))) + c * Real.exp (m * s) * E s +
        c * (1 / t) * Real.exp (m * s) ^ 2 * E s := by ring
  rw [h4, e1, mul_one] at h3
  have h5 : c * Real.exp (m * s) * E s ≤ c * Real.exp (m * s) ^ 2 * E s := by
    have : Real.exp (m * s) ≤ Real.exp (m * s) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hc.le) (E0 s)
  have h6 : d / 2 ≤ c * (1 + 1 / t) * (Real.exp (m * s) ^ 2 * E s) := by linarith
  have h7 : Real.exp (m * s) ^ 2 * Real.exp (-(nu * s)) = 1 := by
    rw [sq, mul_assoc, exm, e1]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc d / 2 * Real.exp (-(nu * s)) ≤
        c * (1 + 1 / t) * (Real.exp (m * s) ^ 2 * E s) * Real.exp (-(nu * s)) :=
        mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
    _ = c * (1 + 1 / t) * E s * (Real.exp (m * s) ^ 2 * Real.exp (-(nu * s))) := by ring
    _ = E s * (c * (1 + 1 / t)) := by rw [h7]; ring
