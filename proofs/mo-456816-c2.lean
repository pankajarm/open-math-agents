import OMAStatements.S_mo_456816_c2
import Mathlib

namespace P456816
open MeasureTheory ProbabilityTheory OMA.S_mo_456816_c2

/-- `(x, y) ↦ (x - y, y)`. -/
def e : ℤ × ℤ ≃ ℤ × ℤ where
  toFun q := (q.1 - q.2, q.2)
  invFun q := (q.1 + q.2, q.2)
  left_inv q := by simp
  right_inv q := by simp

lemma conv (a b : ℤ → ℝ) {A B : ℝ} (hA : HasSum a A) (hB : HasSum b B) :
    HasSum (fun q : ℤ × ℤ => a (q.1 - q.2) * b q.2) (A * B) := by
  have h := hA.mul hB (summable_mul_of_summable_norm hA.summable.norm hB.summable.norm)
  exact (e.hasSum_iff (f := fun q : ℤ × ℤ => a q.1 * b q.2)).2 h

lemma fiber (a b : ℤ → ℝ) (hA : Summable a) (hB : Summable b) (x : ℤ) : Summable (fun y => a (x - y) * b y) :=
  (conv a b hA.hasSum hB.hasSum).summable.prod_factor x

section det
variable (c : ℤ → ℂ)

/-- Deterministic bound for the wave function. -/
noncomputable def g : ℕ → ℤ → ℝ
  | 0 => Pi.single 0 1
  | t + 1 => fun x => ∑' y, ‖c (x - y)‖ * g t y

lemma g_nonneg : ∀ t x, 0 ≤ g c t x
  | 0, x => by
    by_cases h : x = 0
    · subst h; simp [g]
    · simp [g, h]
  | t + 1, x => tsum_nonneg fun y => mul_nonneg (norm_nonneg _) (g_nonneg t y)

lemma g_summable (hc : Summable (fun n => ‖c n‖)) : ∀ t, Summable (g c t)
  | 0 => summable_of_ne_finset_zero (s := {0}) fun x hx => by
      have : x ≠ 0 := by simpa using hx
      simp [g, this]
  | t + 1 => (conv _ _ hc.hasSum (g_summable hc t).hasSum).summable.prod

lemma evol_le (hc : Summable (fun n => ‖c n‖)) (D : ℕ → ℤ → ℂ) (hD : ∀ t y, ‖D t y‖ = 1) :
    ∀ t x, ‖evol c D t x‖ ≤ g c t x
  | 0, x => by
    by_cases h : x = 0
    · subst h; simp [g, evol]
    · simp [g, evol, h]
  | t + 1, x => by
    refine tsum_of_norm_bounded (fiber _ _ hc (g_summable c hc t) x).hasSum fun y => ?_
    rw [norm_mul, norm_mul, hD, one_mul]
    gcongr
    exact evol_le hc D hD t y

lemma evol_congr (D D' : ℕ → ℤ → ℂ) : ∀ t, (∀ s < t, D s = D' s) → evol c D t = evol c D' t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := evol_congr D D' t fun s hs => h s (by omega)
    funext x
    simp only [evol, ih, h t (by omega)]

lemma evol_meas : ∀ t x, Measurable (fun D : ℕ → ℤ → ℂ => evol c D t x)
  | 0, x => measurable_const
  | t + 1, x => by
    have ih := evol_meas t
    have : ∀ y, Measurable (fun D : ℕ → ℤ → ℂ => c (x - y) * (D t y * evol c D t y)) := fun y =>
      have h1 : Measurable (fun D : ℕ → ℤ → ℂ => D t y) := (measurable_pi_apply y).comp (measurable_pi_apply t)
      measurable_const.mul (h1.mul (ih y))
    exact Measurable.tsum this
end det

/-- Extend a history by zero. -/
noncomputable def ext (t : ℕ) (h : Fin t → ℤ → ℂ) : ℕ → ℤ → ℂ := fun s y => if hs : s < t then h ⟨s, hs⟩ y else 0

lemma ext_meas (t : ℕ) : Measurable (ext t) := by
  refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun y => ?_
  by_cases hs : s < t
  · simp only [ext, hs, dif_pos]
    exact (measurable_pi_apply y).comp (measurable_pi_apply _)
  · simp only [ext, hs, dif_neg, not_false_eq_true]; exact measurable_const

section prob
variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (D : ℕ → ℤ → Ω → ℂ) (c : ℤ → ℂ)

lemma psi_meas (hm : ∀ t y, Measurable (D t y)) (t x) : Measurable (fun ω => evol c (fun s y => D s y ω) t x) :=
  (evol_meas c t x).comp (measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun y => hm s y)

lemma corr (hm : ∀ t y, Measurable (D t y)) (t : ℕ)
    (hi : IndepFun (fun ω (y : ℤ) => D t y ω) (fun ω (s : Fin t) (y : ℤ) => D s y ω) P) (y y' : ℤ) :
    ∫ ω, (D t y ω * (starRingEnd ℂ) (D t y' ω)) *
      (evol c (fun s y => D s y ω) t y * (starRingEnd ℂ) (evol c (fun s y => D s y ω) t y')) ∂P =
    (∫ ω, D t y ω * (starRingEnd ℂ) (D t y' ω) ∂P) *
      ∫ ω, evol c (fun s y => D s y ω) t y * (starRingEnd ℂ) (evol c (fun s y => D s y ω) t y') ∂P := by
  have hcm : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hf : Measurable (fun d : ℤ → ℂ => d y * (starRingEnd ℂ) (d y')) :=
    (measurable_pi_apply y).mul (hcm.comp (measurable_pi_apply y'))
  have hg : Measurable (fun h : Fin t → ℤ → ℂ => evol c (ext t h) t y * (starRingEnd ℂ) (evol c (ext t h) t y')) :=
    ((evol_meas c t y).comp (ext_meas t)).mul (hcm.comp ((evol_meas c t y').comp (ext_meas t)))
  have hE (ω : Ω) : evol c (ext t (fun (s : Fin t) (y : ℤ) => D s y ω)) t = evol c (fun s y => D s y ω) t :=
    evol_congr c _ _ t fun s hs => by funext y; simp [ext, hs]
  have h := hi.comp hf hg
  have h2 := h.integral_fun_mul_eq_mul_integral
    (hf.comp (measurable_pi_iff.2 fun y => hm t y)).aestronglyMeasurable
    (hg.comp (measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun y => hm s y)).aestronglyMeasurable
  simp only [Function.comp_apply, hE] at h2
  exact h2

lemma step (hm : ∀ t y, Measurable (D t y)) (hD : ∀ t y ω, ‖D t y ω‖ = 1)
    (hi : ∀ t, IndepFun (fun ω (y : ℤ) => D t y ω) (fun ω (s : Fin t) (y : ℤ) => D s y ω) P)
    (ho : ∀ t y y', y ≠ y' → ∫ ω, D t y ω * (starRingEnd ℂ) (D t y' ω) ∂P = 0)
    (hc : Summable (fun n => ‖c n‖)) (t : ℕ) (x : ℤ) :
    profile P c D (t + 1) x = ∑' y, ‖c (x - y)‖ ^ 2 * profile P c D t y := by
  let ψ : ℤ → Ω → ℂ := fun y ω => evol c (fun s y => D s y ω) t y
  let X : ℤ → Ω → ℂ := fun y ω => c (x - y) * (D t y ω * ψ y ω)
  let G : ℤ → ℝ := fun y => ‖c (x - y)‖ * g c t y
  have hG : Summable G := fiber _ _ hc (g_summable c hc t) x
  have hG0 : ∀ y, 0 ≤ G y := fun y => mul_nonneg (norm_nonneg _) (g_nonneg c t y)
  have hX : ∀ y ω, ‖X y ω‖ ≤ G y := fun y ω => by
    simp only [X, G, norm_mul, hD, one_mul]
    gcongr
    exact evol_le c hc _ (fun t y => hD t y ω) t y
  have hXm : ∀ y, Measurable (X y) := fun y => measurable_const.mul ((hm t y).mul (psi_meas D c hm t y))
  have hcm : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  let F : ℤ × ℤ → Ω → ℂ := fun q ω => X q.1 ω * (starRingEnd ℂ) (X q.2 ω)
  have hF : ∀ q ω, ‖F q ω‖ ≤ G q.1 * G q.2 := fun q ω => by
    simp only [F, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hX _ _) (hX _ _) (norm_nonneg _) (hG0 _)
  have hFi : ∀ q, Integrable (F q) P := fun q =>
    Integrable.of_bound ((hXm q.1).mul (hcm.comp (hXm q.2))).aestronglyMeasurable _ (Filter.Eventually.of_forall (hF q))
  have hGG : Summable (fun q : ℤ × ℤ => G q.1 * G q.2) := hG.mul_of_nonneg hG hG0 hG0
  have hFs : Summable (fun q => ∫ ω, ‖F q ω‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun q => integral_nonneg fun _ => norm_nonneg _) (fun q => ?_) hGG
    refine (integral_mono (hFi q).norm (integrable_const _) (hF q)).trans ?_
    simp
  have h1 : ∀ ω, ((‖evol c (fun s y => D s y ω) (t + 1) x‖ ^ 2 : ℝ) : ℂ) = ∑' q, F q ω := fun ω => by
    have hs : Summable (fun y => ‖X y ω‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => hX y ω) hG
    have hs' : Summable (fun y => ‖(starRingEnd ℂ) (X y ω)‖) := by simpa only [RCLike.norm_conj] using hs
    have h2 := tsum_mul_tsum_of_summable_norm hs hs'
    have h3 : ∑' y, (starRingEnd ℂ) (X y ω) = (starRingEnd ℂ) (∑' y, X y ω) := (Complex.conj_tsum _).symm
    rw [h3, Complex.mul_conj'] at h2
    rw [Complex.ofReal_pow]
    exact h2
  have h4 : ((profile P c D (t + 1) x : ℝ) : ℂ) = ∑' q, ∫ ω, F q ω ∂P := by
    rw [integral_tsum_of_summable_integral_norm hFi hFs, profile, ← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall h1)
  have h5 : ∀ y y', ∫ ω, F (y, y') ω ∂P = c (x - y) * (starRingEnd ℂ) (c (x - y')) *
      ((∫ ω, D t y ω * (starRingEnd ℂ) (D t y' ω) ∂P) * ∫ ω, ψ y ω * (starRingEnd ℂ) (ψ y' ω) ∂P) := fun y y' => by
    rw [← corr P D c hm t (hi t) y y', ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [F, X, map_mul, ψ]; ring
  have h6 : ∀ y, ∫ ω, F (y, y) ω ∂P = ((‖c (x - y)‖ ^ 2 * profile P c D t y : ℝ) : ℂ) := fun y => by
    rw [h5]
    have h7 : ∫ ω, D t y ω * (starRingEnd ℂ) (D t y ω) ∂P = 1 := by
      simp [Complex.mul_conj', hD]
    have h8 : ∫ ω, ψ y ω * (starRingEnd ℂ) (ψ y ω) ∂P = ((profile P c D t y : ℝ) : ℂ) := by
      rw [profile, ← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Complex.mul_conj', ψ, Complex.ofReal_pow]
    rw [h7, h8, one_mul, Complex.mul_conj']; push_cast; rfl
  have hinj : Function.Injective (fun y : ℤ => (y, y)) := fun a b h => congrArg Prod.fst h
  have h9 : ∑' q, ∫ ω, F q ω ∂P = ∑' y, ∫ ω, F (y, y) ω ∂P := by
    refine (hinj.tsum_eq (f := fun q => ∫ ω, F q ω ∂P) ?_).symm
    rintro ⟨y, y'⟩ hq
    by_cases hy : y = y'
    · subst hy; exact ⟨y, rfl⟩
    · refine absurd ?_ hq
      change ∫ ω, F (y, y') ω ∂P = 0
      rw [h5, ho t y y' hy]; ring
  have h10 : ((profile P c D (t + 1) x : ℝ) : ℂ) = ((∑' y, ‖c (x - y)‖ ^ 2 * profile P c D t y : ℝ) : ℂ) := by
    rw [h4, h9, Complex.ofReal_tsum]; exact tsum_congr h6
  exact_mod_cast h10

lemma prof_zero (x : ℤ) : profile P c D 0 x = if x = 0 then 1 else 0 := by
  by_cases h : x = 0
  · subst h; simp [profile, evol]
  · simp [profile, evol, h]
end prob

/-- Moments of a random walk with a symmetric step law `q`. -/
lemma moments (q : ℤ → ℝ) (p : ℕ → ℤ → ℝ) (hq1 : HasSum q 1) (hsymm : ∀ n, q (-n) = q n) (hq0 : ∀ n, 0 ≤ q n)
    (hq2 : Summable (fun n : ℤ => (n : ℝ) ^ 2 * q n)) (h0 : ∀ x, p 0 x = if x = 0 then 1 else 0)
    (hp : ∀ t x, p (t + 1) x = ∑' y, q (x - y) * p t y) (t : ℕ) :
    HasSum (p t) 1 ∧ HasSum (fun x : ℤ => (x : ℝ) * p t x) 0 ∧
      HasSum (fun x : ℤ => (x : ℝ) ^ 2 * p t x) (t * ∑' n : ℤ, (n : ℝ) ^ 2 * q n) := by
  have hs1 : Summable (fun n : ℤ => (n : ℝ) * q n) := by
    refine Summable.of_norm_bounded hq2 fun n => ?_
    rw [norm_mul, Real.norm_of_nonneg (hq0 n), Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (hq0 n)
    have : |n| ≤ n ^ 2 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [← sq_abs]; nlinarith [Int.one_le_abs hn]
    exact_mod_cast this
  have hq1' : HasSum (fun n : ℤ => (n : ℝ) * q n) 0 := by
    have h1 := (Equiv.neg ℤ).tsum_eq (fun n : ℤ => (n : ℝ) * q n)
    have h2 : ∑' n : ℤ, ((Equiv.neg ℤ n : ℤ) : ℝ) * q (Equiv.neg ℤ n) = -∑' n : ℤ, (n : ℝ) * q n := by
      rw [← tsum_neg]; refine tsum_congr fun n => ?_
      simp [hsymm]
    rw [h2] at h1
    have : ∑' n : ℤ, (n : ℝ) * q n = 0 := by linarith
    rw [← this]; exact hs1.hasSum
  induction t with
  | zero =>
    have h (f : ℤ → ℝ) : HasSum (fun x => f x * p 0 x) (f 0) := by
      have := hasSum_single (f := fun x => f x * p 0 x) 0 fun x hx => by simp [h0, hx]
      simpa [h0] using this
    have a0 := h fun _ => 1
    have a1 := h fun x => (x : ℝ)
    have a2 := h fun x => (x : ℝ) ^ 2
    simp only [one_mul] at a0
    rw [Int.cast_zero] at a1 a2
    refine ⟨a0, a1, ?_⟩
    convert a2 using 1
    simp
  | succ t ih =>
    obtain ⟨i0, i1, i2⟩ := ih
    have hf (x : ℤ) : HasSum (fun y => q (x - y) * p t y) (p (t + 1) x) := by
      rw [hp]; exact (fiber q (p t) hq1.summable i0.summable x).hasSum
    have c00 := conv _ _ hq1 i0
    have c10 := conv _ _ hq1' i0
    have c01 := conv _ _ hq1 i1
    have c20 := conv _ _ hq2.hasSum i0
    have c11 := conv _ _ hq1' i1
    have c02 := conv _ _ hq1 i2
    refine ⟨?_, ?_, ?_⟩
    · have := c00.prod_fiberwise hf
      simpa using this
    · have h := c10.add c01
      have h' : HasSum (fun q' : ℤ × ℤ => (q'.1 : ℝ) * (q (q'.1 - q'.2) * p t q'.2)) 0 := by
        convert h using 1
        · funext q'; push_cast; ring
        · simp
      exact h'.prod_fiberwise fun x => (hf x).mul_left (x : ℝ)
    · have h := (c20.add (c11.mul_left 2)).add c02
      have h' : HasSum (fun q' : ℤ × ℤ => (q'.1 : ℝ) ^ 2 * (q (q'.1 - q'.2) * p t q'.2))
          (((t + 1 : ℕ) : ℝ) * ∑' n : ℤ, (n : ℝ) ^ 2 * q n) := by
        convert h using 1
        · funext q'; push_cast; ring
        · push_cast; ring
      exact h'.prod_fiberwise fun x => (hf x).mul_left ((x : ℝ) ^ 2)

end P456816

open P456816 in
theorem OMA.solution : type_of% @OMA.S_mo_456816_c2.main := by
  intro Ω _ P _ D c hm hD hi ho hc hc1 hsymm hc2
  have hst := step P D c hm hD hi ho hc
  have hs : Summable (fun n => ‖c n‖ ^ 2) := by
    by_contra h
    rw [tsum_eq_zero_of_not_summable h] at hc1
    exact zero_ne_one hc1
  have hq1 : HasSum (fun n => ‖c n‖ ^ 2) 1 := hc1 ▸ hs.hasSum
  have h := moments (fun n => ‖c n‖ ^ 2) _ hq1 (fun n => by simp only [hsymm]) (fun n => by positivity) hc2
    (prof_zero P D c) hst
  exact ⟨hst, fun t => (h t).1, fun t => (h t).2.2⟩
