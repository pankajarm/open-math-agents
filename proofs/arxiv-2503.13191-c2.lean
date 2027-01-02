import OMAStatements.S_arxiv_2503_13191_c2
import Mathlib

namespace W30B
open Filter Topology Real

/-- The logistic function. -/
noncomputable def sg (t : ℝ) : ℝ := 1 / (1 + exp (-t))

lemma sg_eq (t : ℝ) : sg t = exp t / (1 + exp t) := by
  unfold sg
  have := exp_pos t
  rw [exp_neg]; field_simp; ring

lemma sg_strictMono : StrictMono sg := by
  intro a b h
  unfold sg
  apply one_div_lt_one_div_of_lt (by positivity)
  have := exp_lt_exp.2 (neg_lt_neg h)
  linarith

lemma sg_cont : Continuous sg := by
  unfold sg
  exact continuous_const.div (by fun_prop) (fun t => by positivity)

lemma sg_mul_nonneg (a b : ℝ) : 0 ≤ (sg a - sg b) * (a - b) := by
  rcases le_total a b with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (sg_strictMono.monotone h)) (sub_nonpos.2 h)
  · exact mul_nonneg (sub_nonneg.2 (sg_strictMono.monotone h)) (sub_nonneg.2 h)

lemma sg_mul_pos {a b : ℝ} (hab : a ≠ b) : 0 < (sg a - sg b) * (a - b) :=
  lt_of_le_of_ne (sg_mul_nonneg a b) (Ne.symm (mul_ne_zero
    (sub_ne_zero.2 fun h => hab (sg_strictMono.injective h)) (sub_ne_zero.2 hab)))

lemma hasDeriv_log (t : ℝ) : HasDerivAt (fun u => log (1 + exp u)) (sg t) t := by
  rw [sg_eq]
  exact ((hasDerivAt_exp t).const_add 1).log (by positivity)

/-- The tangent inequality for the convex function `log (1 + e^u)`. -/
lemma log_tangent (u v : ℝ) : sg u * (v - u) ≤ log (1 + exp v) - log (1 + exp u) := by
  have h1 : 0 < 1 + exp u := by positivity
  have h2 : 0 < 1 + exp v := by positivity
  rw [← log_div h2.ne' h1.ne', le_log_iff_exp_le (by positivity)]
  have hp : 0 ≤ sg u := by unfold sg; positivity
  have hq : 1 - sg u = 1 / (1 + exp u) := by rw [sg_eq]; field_simp; ring
  have hp' : 0 ≤ 1 - sg u := by rw [hq]; positivity
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (v - u)) hp' hp (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at hc
  refine hc.trans_eq ?_
  rw [hq, sg_eq, exp_sub]
  field_simp

section det
variable {ι : Type} [Fintype ι] {d : ℕ} (D R : ι → Fin d → ℝ)

/-- The estimating function with weights `w`. -/
noncomputable def G (w : ι → ℝ) (β : Fin d → ℝ) : Fin d → ℝ :=
  ∑ a, w a • (sg (β ⬝ᵥ D a) • D a + R a)

/-- Its potential. -/
noncomputable def Phi (w : ι → ℝ) (β : Fin d → ℝ) : ℝ :=
  ∑ a, w a * (log (1 + exp (β ⬝ᵥ D a)) + β ⬝ᵥ R a)

lemma dot_G (w : ι → ℝ) (β e : Fin d → ℝ) :
    e ⬝ᵥ G D R w β = ∑ a, w a * (sg (β ⬝ᵥ D a) * (e ⬝ᵥ D a) + e ⬝ᵥ R a) := by
  unfold G
  rw [dotProduct_sum]
  simp [dotProduct_add, dotProduct_smul, mul_add]

lemma Phi_tangent {w : ι → ℝ} (hw : ∀ a, 0 ≤ w a) (β β' : Fin d → ℝ) :
    (β' - β) ⬝ᵥ G D R w β ≤ Phi D R w β' - Phi D R w β := by
  rw [dot_G, Phi, Phi, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (hw a)
  have := log_tangent (β ⬝ᵥ D a) (β' ⬝ᵥ D a)
  rw [sub_dotProduct, sub_dotProduct]
  linarith

lemma mono_G (w : ι → ℝ) (β β' : Fin d → ℝ) :
    (β' - β) ⬝ᵥ G D R w β' - (β' - β) ⬝ᵥ G D R w β =
      ∑ a, w a * ((sg (β' ⬝ᵥ D a) - sg (β ⬝ᵥ D a)) * (β' ⬝ᵥ D a - β ⬝ᵥ D a)) := by
  rw [dot_G, dot_G, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sub_dotProduct, sub_dotProduct]
  ring

/-- Radial monotonicity. -/
lemma radial {w : ι → ℝ} (hw : ∀ a, 0 ≤ w a) (β₀ e : Fin d → ℝ) {t r : ℝ} (h : t < r) :
    e ⬝ᵥ G D R w (β₀ + t • e) ≤ e ⬝ᵥ G D R w (β₀ + r • e) := by
  have h1 := mono_G D R w (β₀ + t • e) (β₀ + r • e)
  have h2 : (β₀ + r • e) - (β₀ + t • e) = (r - t) • e := by rw [sub_smul]; abel
  rw [h2, smul_dotProduct, smul_dotProduct, ← smul_sub, smul_eq_mul] at h1
  have h3 : 0 ≤ (r - t) * (e ⬝ᵥ G D R w (β₀ + r • e) - e ⬝ᵥ G D R w (β₀ + t • e)) := by
    rw [h1]; exact Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (sg_mul_nonneg _ _)
  have := nonneg_of_mul_nonneg_right h3 (sub_pos.2 h)
  linarith

lemma unique_root (hspan : ∀ v : Fin d → ℝ, (∀ a, v ⬝ᵥ D a = 0) → v = 0) {w : ι → ℝ} (hw : ∀ a, 0 < w a)
    {β β' : Fin d → ℝ} (h : G D R w β = 0) (h' : G D R w β' = 0) : β' = β := by
  have h1 := mono_G D R w β β'
  rw [h, h', sub_self] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => mul_nonneg (hw a).le (sg_mul_nonneg _ _))).1 h1.symm
  refine sub_eq_zero.1 (hspan _ fun a => ?_)
  have h3 := (mul_eq_zero.1 (h2 a (Finset.mem_univ a))).resolve_left (hw a).ne'
  by_contra hne
  rw [sub_dotProduct] at hne
  exact (sg_mul_pos (sub_ne_zero.1 hne)).ne' h3

lemma pos_radial (hspan : ∀ v : Fin d → ℝ, (∀ a, v ⬝ᵥ D a = 0) → v = 0) {w : ι → ℝ} (hw : ∀ a, 0 < w a)
    {β₀ e : Fin d → ℝ} (h : G D R w β₀ = 0) (he : e ≠ 0) {t : ℝ} (ht : 0 < t) :
    0 < e ⬝ᵥ G D R w (β₀ + t • e) := by
  have h1 := radial D R (fun a => (hw a).le) β₀ e ht
  rw [zero_smul, add_zero, h, dotProduct_zero] at h1
  refine lt_of_le_of_ne h1 fun h0 => ?_
  have h2 := mono_G D R w β₀ (β₀ + t • e)
  rw [h, add_sub_cancel_left, smul_dotProduct, ← h0, smul_zero, dotProduct_zero, sub_zero] at h2
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => mul_nonneg (hw a).le (sg_mul_nonneg _ _))).1 h2.symm
  refine he (hspan _ fun a => ?_)
  have h4 := (mul_eq_zero.1 (h3 a (Finset.mem_univ a))).resolve_left (hw a).ne'
  by_contra hne
  refine (sg_mul_pos (a := (β₀ + t • e) ⬝ᵥ D a) (b := β₀ ⬝ᵥ D a) ?_).ne' h4
  rw [add_dotProduct, smul_dotProduct]
  simpa using ⟨ht.ne', hne⟩

lemma cont_h (β₀ : Fin d → ℝ) (t : ℝ) :
    Continuous fun z : (ι → ℝ) × (Fin d → ℝ) => z.2 ⬝ᵥ G D R z.1 (β₀ + t • z.2) := by
  simp only [dot_G]
  refine continuous_finsetSum _ fun a _ => ?_
  have h1 : Continuous fun z : (ι → ℝ) × (Fin d → ℝ) => z.2 ⬝ᵥ D a := by
    unfold dotProduct; fun_prop
  have h2 : Continuous fun z : (ι → ℝ) × (Fin d → ℝ) => z.2 ⬝ᵥ R a := by
    unfold dotProduct; fun_prop
  have h3 : Continuous fun z : (ι → ℝ) × (Fin d → ℝ) => sg ((β₀ + t • z.2) ⬝ᵥ D a) := by
    refine sg_cont.comp ?_
    simp only [add_dotProduct, smul_dotProduct]
    exact continuous_const.add (h1.const_smul t)
  exact ((continuous_apply a).comp continuous_fst).mul ((h3.mul h1).add h2)

lemma eventually_pos (hspan : ∀ v : Fin d → ℝ, (∀ a, v ⬝ᵥ D a = 0) → v = 0) {w₀ : ι → ℝ} (hw : ∀ a, 0 < w₀ a)
    {β₀ : Fin d → ℝ} (h : G D R w₀ β₀ = 0) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ w in 𝓝 w₀, ∀ e ∈ Metric.sphere (0 : Fin d → ℝ) 1, 0 < e ⬝ᵥ G D R w (β₀ + t • e) := by
  refine (isCompact_sphere (0 : Fin d → ℝ) 1).eventually_forall_of_forall_eventually fun e he => ?_
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  exact (cont_h D R β₀ t).continuousAt.eventually
    (lt_mem_nhds (pos_radial D R hspan hw h he0 ht))

/-- Every root is within `t` of `β₀`. -/
lemma root_near {w : ι → ℝ} (hw : ∀ a, 0 ≤ w a) {β₀ β : Fin d → ℝ} {t : ℝ} (ht : 0 < t)
    (hp : ∀ e ∈ Metric.sphere (0 : Fin d → ℝ) 1, 0 < e ⬝ᵥ G D R w (β₀ + t • e))
    (h : G D R w β = 0) : ‖β - β₀‖ ≤ t := by
  by_contra hlt
  push Not at hlt
  have hr : 0 < ‖β - β₀‖ := ht.trans hlt
  let e := ‖β - β₀‖⁻¹ • (β - β₀)
  have he : e ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
    simp [e, norm_smul, hr.ne']
  have h1 := radial D R hw β₀ e hlt
  have h2 : β₀ + ‖β - β₀‖ • e = β := by
    simp only [e]; rw [smul_inv_smul₀ hr.ne']; abel
  rw [h2, h, dotProduct_zero] at h1
  exact absurd (hp e he) (not_lt.2 h1)

lemma Phi_cont (w : ι → ℝ) : Continuous (Phi D R w) := by
  unfold Phi
  refine continuous_finsetSum _ fun a _ => ?_
  have h1 : Continuous fun z : Fin d → ℝ => z ⬝ᵥ D a := by unfold dotProduct; fun_prop
  have h2 : Continuous fun z : Fin d → ℝ => z ⬝ᵥ R a := by unfold dotProduct; fun_prop
  exact continuous_const.mul (((continuous_const.add (continuous_exp.comp h1)).log
    (fun z => (by positivity : (0 : ℝ) < 1 + exp (z ⬝ᵥ D a)).ne')).add h2)

lemma Phi_deriv (w : ι → ℝ) (β e : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => Phi D R w (β + t • e)) (e ⬝ᵥ G D R w β) 0 := by
  rw [dot_G]
  unfold Phi
  refine HasDerivAt.fun_sum fun a _ => HasDerivAt.const_mul _ (HasDerivAt.add ?_ ?_)
  · have h1 : HasDerivAt (fun t : ℝ => (β + t • e) ⬝ᵥ D a) (e ⬝ᵥ D a) 0 := by
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e ⬝ᵥ D a)).const_add (β ⬝ᵥ D a)
    have h2 := hasDeriv_log ((β + (0 : ℝ) • e) ⬝ᵥ D a)
    have h3 := h2.comp (0 : ℝ) h1
    have h4 : (β + (0 : ℝ) • e) ⬝ᵥ D a = β ⬝ᵥ D a := by simp
    rw [h4] at h3
    exact h3
  · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e ⬝ᵥ R a)).const_add (β ⬝ᵥ R a)

/-- A root exists in the ball: the potential has its minimum inside. -/
lemma root_exists {w : ι → ℝ} (hw : ∀ a, 0 ≤ w a) {β₀ : Fin d → ℝ} {t : ℝ} (ht : 0 < t)
    (hp : ∀ e ∈ Metric.sphere (0 : Fin d → ℝ) 1, 0 < e ⬝ᵥ G D R w (β₀ + t • e)) :
    ∃ β, G D R w β = 0 := by
  obtain ⟨β, hβ, hmin⟩ := (isCompact_closedBall β₀ (2 * t)).exists_isMinOn
    ⟨β₀, Metric.mem_closedBall_self (by positivity)⟩ (Phi_cont D R w).continuousOn
  have hin : β ∈ Metric.ball β₀ (2 * t) := by
    rcases (Metric.mem_closedBall.1 hβ).lt_or_eq with h | h
    · exact h
    exfalso
    have hr : (0 : ℝ) < 2 * t := by positivity
    let e := (2 * t)⁻¹ • (β - β₀)
    have hn : ‖β - β₀‖ = 2 * t := by rw [← dist_eq_norm]; exact h
    have he : e ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
      simp only [e, mem_sphere_zero_iff_norm, norm_smul, hn, norm_inv, Real.norm_of_nonneg hr.le]
      exact inv_mul_cancel₀ hr.ne'
    have h2 : β - (β₀ + t • e) = t • e := by
      have : (2 * t) • e = β - β₀ := smul_inv_smul₀ hr.ne' _
      rw [two_mul, add_smul] at this
      rw [sub_add_eq_sub_sub, ← this]; abel
    have h3 := Phi_tangent D R hw (β₀ + t • e) β
    rw [h2, smul_dotProduct, smul_eq_mul] at h3
    have h4 := mul_pos ht (hp e he)
    have h5 : β₀ + t • e ∈ Metric.closedBall β₀ (2 * t) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        mem_sphere_zero_iff_norm.1 he, Real.norm_of_nonneg ht.le]
      linarith
    have h6 : Phi D R w β ≤ Phi D R w (β₀ + t • e) := hmin h5
    linarith
  refine ⟨β, ?_⟩
  have hdir : ∀ e : Fin d → ℝ, e ⬝ᵥ G D R w β = 0 := fun e => by
    refine IsLocalMin.hasDerivAt_eq_zero ?_ (Phi_deriv D R w β e)
    have hc : ContinuousAt (fun u : ℝ => β + u • e) 0 := by fun_prop
    have hmem : ∀ᶠ u : ℝ in 𝓝 0, β + u • e ∈ Metric.ball β₀ (2 * t) :=
      hc.eventually (Metric.isOpen_ball.mem_nhds (by simpa using hin))
    filter_upwards [hmem] with u hu
    have : Phi D R w β ≤ Phi D R w (β + u • e) := hmin (Metric.ball_subset_closedBall hu)
    simpa using this
  exact dotProduct_eq_zero _ fun e => by rw [dotProduct_comm]; exact hdir e

/-- Deterministic consistency: weights converging to positive weights for which `β₀` is a root. -/
lemma det_consistent (hspan : ∀ v : Fin d → ℝ, (∀ a, v ⬝ᵥ D a = 0) → v = 0) {w₀ : ι → ℝ}
    (hw : ∀ a, 0 < w₀ a) {β₀ : Fin d → ℝ} (h : G D R w₀ β₀ = 0) {w : ℕ → ι → ℝ}
    (hlim : Tendsto w atTop (𝓝 w₀)) :
    (∀ᶠ n in atTop, ∃! β, G D R (w n) β = 0) ∧
      ∀ b : ℕ → Fin d → ℝ, (∀ᶠ n in atTop, G D R (w n) (b n) = 0) → Tendsto b atTop (𝓝 β₀) := by
  have hpos : ∀ᶠ n in atTop, ∀ a, 0 < w n a := by
    rw [eventually_all]
    intro a
    exact (tendsto_pi_nhds.1 hlim a).eventually (lt_mem_nhds (hw a))
  constructor
  · filter_upwards [hpos, hlim.eventually (eventually_pos D R hspan hw h one_pos)] with n h1 h2
    obtain ⟨β, hβ⟩ := root_exists D R (fun a => (h1 a).le) one_pos h2
    exact ⟨β, hβ, fun β' hβ' => unique_root D R hspan h1 hβ hβ'⟩
  · intro b hb
    rw [Metric.tendsto_atTop']
    intro ε hε
    have hev := (hb.and hpos).and
      (hlim.eventually (eventually_pos D R hspan hw h (half_pos hε)))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hN n hn.le
    have := root_near D R (fun a => (h2 a).le) (half_pos hε) h3 h1
    rw [dist_eq_norm]
    linarith
end det

section model
open OMA.S_arxiv_2503_13191_c2 MeasureTheory ProbabilityTheory
variable {E : Type} [Fintype E] [DecidableEq E] {d : ℕ} (s : (E → Bool) → Fin d → ℝ)

lemma density_pos (β : Fin d → ℝ) (x : E → Bool) : 0 < density s β x := by
  unfold density
  exact div_pos (exp_pos _) (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)

/-- An identifiable model has edge increments that span `ℝ^d`. -/
lemma span_of_ident (β₀ : Fin d → ℝ) (h : ∀ β β' : Fin d → ℝ, density s β = density s β' → β = β')
    (v : Fin d → ℝ) (hv : ∀ a : (E → Bool) × E, v ⬝ᵥ delta s a.1 a.2 = 0) : v = 0 := by
  have h1 : ∀ x m (b : Bool), v ⬝ᵥ s (Function.update x m b) = v ⬝ᵥ s x := by
    intro x m b
    have h2 := hv (x, m)
    simp only [delta, dotProduct_sub] at h2
    have h3 : Function.update x m (x m) = x := Function.update_eq_self m x
    cases b <;> cases hx : x m <;> rw [hx] at h3 <;> simp only [h3] at h2 ⊢ <;> linarith
  have h2 : ∀ x y, v ⬝ᵥ s y = v ⬝ᵥ s x := by
    intro x y
    have h3 : ∀ S : Finset E, v ⬝ᵥ s (S.piecewise y x) = v ⬝ᵥ s x := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S _ ih => rw [Finset.piecewise_insert, h1, ih]
    simpa using h3 Finset.univ
  have h3 : density s (β₀ + v) = density s β₀ := by
    funext x
    have h4 : ∀ y, exp (∑ i, (β₀ + v) i * s y i) = exp (∑ i, β₀ i * s y i) * exp (v ⬝ᵥ s x) := by
      intro y
      rw [← exp_add, ← h2 x y]
      congr 1
      simp [dotProduct, add_mul, Finset.sum_add_distrib]
    unfold density
    simp only [h4]
    rw [← Finset.sum_mul, mul_div_mul_right _ _ (exp_pos _).ne']
  simpa using h _ _ h3

/-- The correction term of the Stein equation. -/
def corr (a : (E → Bool) × E) : Fin d → ℝ := s (Function.update a.1 a.2 false) - s a.1

/-- The true parameter solves the population equation. -/
lemma population (β : Fin d → ℝ) :
    G (fun a : (E → Bool) × E => delta s a.1 a.2) (corr s) (fun a => density s β a.1) β = 0 := by
  unfold G
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ => ?_
  let F : (E → Bool) → Fin d → ℝ := fun x =>
    density s β x • (sg (β ⬝ᵥ delta s x m) • delta s x m + corr s (x, m))
  change ∑ x, F x = 0
  let fl : (E → Bool) → (E → Bool) := fun x => Function.update x m (!x m)
  have hfl : Function.Involutive fl := fun x => by simp [fl]
  have h1 : ∑ x, F (fl x) = ∑ x, F x := Equiv.sum_comp (hfl.toPerm fl) F
  have key : ∀ x0 : E → Bool, x0 m = false → F x0 + F (Function.update x0 m true) = 0 := by
    intro x0 hx
    have e0 : Function.update x0 m false = x0 := by rw [← hx]; exact Function.update_eq_self m x0
    simp only [F, corr, delta, Function.update_idem, e0]
    set y := Function.update x0 m true
    set Z := ∑ y : E → Bool, exp (∑ i, β i * s y i)
    have hZ : 0 < Z := Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
    have hσ : sg (β ⬝ᵥ (s y - s x0)) = exp (β ⬝ᵥ s y) / (exp (β ⬝ᵥ s x0) + exp (β ⬝ᵥ s y)) := by
      rw [sg_eq, dotProduct_sub, exp_sub]
      have := exp_pos (β ⬝ᵥ s x0)
      field_simp
    have hd0 : density s β x0 = exp (β ⬝ᵥ s x0) / Z := rfl
    have hd1 : density s β y = exp (β ⬝ᵥ s y) / Z := rfl
    rw [hσ, hd0, hd1]
    have h3 : 0 < exp (β ⬝ᵥ s x0) + exp (β ⬝ᵥ s y) := by positivity
    generalize exp (β ⬝ᵥ s x0) = A at *
    generalize exp (β ⬝ᵥ s y) = B at *
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
    field_simp
    ring
  have h2 : ∀ x, F x + F (fl x) = 0 := by
    intro x
    cases hx : x m
    · simpa [fl, hx] using key x hx
    · have h3 := key (Function.update x m false) (by simp)
      have e1 : Function.update x m true = x := by rw [← hx]; exact Function.update_eq_self m x
      rw [Function.update_idem, e1, add_comm] at h3
      simpa [fl, hx] using h3
  have h4 : ∑ x, F x + ∑ x, F (fl x) = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun x _ => h2 x
  rw [h1, ← two_smul ℝ] at h4
  exact (smul_eq_zero.1 h4).resolve_left two_ne_zero

/-- Empirical weights. -/
noncomputable def emp (x : ℕ → E → Bool) (n : ℕ) (a : (E → Bool) × E) : ℝ :=
  (∑ k ∈ Finset.range n, if x k = a.1 then (1 : ℝ) else 0) / n

/-- The Stein equation is the root equation for the empirical weights. -/
lemma solves_iff (x : ℕ → E → Bool) {n : ℕ} (hn : 0 < n) (β : Fin d → ℝ) :
    SolvesStein s x n β ↔
      G (fun a : (E → Bool) × E => delta s a.1 a.2) (corr s) (emp x n) β = 0 := by
  have h1 : G (fun a : (E → Bool) × E => delta s a.1 a.2) (corr s) (emp x n) β =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ∑ m : E,
        ((1 / (1 + Real.exp (-∑ i, β i * delta s (x k) m i))) • delta s (x k) m
          + s (Function.update (x k) m false) - s (x k)) := by
    unfold G
    rw [Fintype.sum_prod_type]
    simp only [emp, div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
    congr 1
    simp only [Finset.sum_smul, ite_smul, one_smul, zero_smul]
    calc _ = ∑ y : E → Bool, ∑ k ∈ Finset.range n, if x k = y then
            ∑ m : E, (sg (β ⬝ᵥ delta s y m) • delta s y m + corr s (y, m)) else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun _ => Finset.univ) (by simp)]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_ite_eq]
          simp only [Finset.mem_univ, if_true]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [add_sub_assoc, ← one_div]
          rfl
  rw [h1, smul_eq_zero]
  have : (n : ℝ)⁻¹ ≠ 0 := by positivity
  simp only [this, false_or]
  rfl

/-- Strong law for the empirical weights. -/
lemma emp_tendsto {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → E → Bool) (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P) (p : (E → Bool) → ℝ)
    (hp : ∀ k x, P.real {ω | X k ω = x} = p x) :
    ∀ᵐ ω ∂P, Tendsto (fun n => emp (fun k => X k ω) n) atTop (𝓝 fun a => p a.1) := by
  have hone : ∀ x : E → Bool, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, if X k ω = x then (1 : ℝ) else 0) / n) atTop (𝓝 (p x)) := by
    intro x
    let φ : (E → Bool) → ℝ := fun y => if y = x then 1 else 0
    have hφ : Measurable φ := measurable_of_finite φ
    have hmeas : ∀ k, MeasurableSet {ω | X k ω = x} := fun k => hX k (measurableSet_singleton x)
    have heq : ∀ k, (fun ω => φ (X k ω)) = Set.indicator {ω | X k ω = x} 1 := by
      intro k; funext ω; simp [φ, Set.indicator_apply]
    have hint : Integrable (fun ω => φ (X 0 ω)) P := by
      rw [heq]; exact (integrable_const (1 : ℝ)).indicator (hmeas 0)
    have hid : ∀ k, IdentDistrib (X k) (X 0) P P := fun k => by
      refine ⟨(hX k).aemeasurable, (hX 0).aemeasurable, ?_⟩
      refine Measure.ext_of_singleton fun y => ?_
      rw [Measure.map_apply (hX k) (measurableSet_singleton y),
        Measure.map_apply (hX 0) (measurableSet_singleton y)]
      exact (measureReal_eq_measureReal_iff).1 ((hp k y).trans (hp 0 y).symm)
    have h := strong_law_ae_real (μ := P) (fun k ω => φ (X k ω)) hint
      (fun i j hij => (hind.indepFun hij).comp hφ hφ) (fun k => (hid k).comp hφ)
    have hval : ∫ ω, φ (X 0 ω) ∂P = p x := by
      rw [heq, integral_indicator_one (hmeas 0), hp]
    rw [hval] at h
    exact h
  have hall : ∀ᵐ ω ∂P, ∀ x : E → Bool,
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, if X k ω = x then (1 : ℝ) else 0) / n) atTop (𝓝 (p x)) :=
    ae_all_iff.2 hone
  filter_upwards [hall] with ω hω
  exact tendsto_pi_nhds.2 fun a => hω a.1

end model
end W30B

open OMA.S_arxiv_2503_13191_c2 W30B Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13191_c2.main := by
  intro E _ _ d s β₀ Ω _ P _ X hX hind hlaw hident
  filter_upwards [emp_tendsto P X hX hind (density s β₀) hlaw] with ω hω
  obtain ⟨h1, h2⟩ := det_consistent (fun a : (E → Bool) × E => delta s a.1 a.2) (corr s)
    (span_of_ident s β₀ hident) (fun a => density_pos s β₀ a.1) (population s β₀) hω
  constructor
  · filter_upwards [h1, eventually_gt_atTop 0] with n hn hn0
    simpa only [solves_iff s _ hn0] using hn
  · intro b hb
    refine h2 b ?_
    filter_upwards [hb, eventually_gt_atTop 0] with n hn hn0
    exact (solves_iff s _ hn0 _).1 hn
