import OMAStatements.S_mo_309385
import Mathlib

namespace OMA.W3047

open Filter Topology

theorem lim_bot (g h : ℝ → ℝ) (L : ℝ) (hd : ∀ x, HasDerivAt g (h x) x)
    (hg : Tendsto g atBot (𝓝 0)) (hh : Tendsto h atBot (𝓝 L)) : L = 0 := by
  by_contra hL
  have hL' : 0 < |L| := abs_pos.mpr hL
  have hε : 0 < |L| / 4 := by positivity
  have e1 := Metric.tendsto_nhds.mp hg _ hε
  have e2 := Metric.tendsto_nhds.mp hh _ hε
  obtain ⟨T, hT⟩ := Filter.eventually_atBot.mp (e1.and e2)
  have hcont : ContinuousOn g (Set.Icc (T - 1) T) :=
    fun x _ => (hd x).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hs⟩ :=
    exists_hasDerivAt_eq_slope g h (show T - 1 < T by linarith) hcont (fun x _ => hd x)
  have h1 := (hT T le_rfl).1
  have h2 := (hT (T - 1) (by linarith)).1
  have h3 := (hT ξ hξ.2.le).2
  rw [show T - (T - 1) = 1 by ring, div_one] at hs
  simp only [Real.dist_eq, sub_zero] at h1 h2 h3
  rw [abs_lt] at h1 h2 h3
  rcases abs_cases L with ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [hc] at h1 h2 h3 hL' <;> linarith

theorem lim_top (g h : ℝ → ℝ) (L : ℝ) (hd : ∀ x, HasDerivAt g (h x) x)
    (hg : Tendsto g atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 L)) : L = 0 := by
  by_contra hL
  have hL' : 0 < |L| := abs_pos.mpr hL
  have hε : 0 < |L| / 4 := by positivity
  have e1 := Metric.tendsto_nhds.mp hg _ hε
  have e2 := Metric.tendsto_nhds.mp hh _ hε
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (e1.and e2)
  have hcont : ContinuousOn g (Set.Icc T (T + 1)) :=
    fun x _ => (hd x).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hs⟩ :=
    exists_hasDerivAt_eq_slope g h (show T < T + 1 by linarith) hcont (fun x _ => hd x)
  have h1 := (hT T le_rfl).1
  have h2 := (hT (T + 1) (by linarith)).1
  have h3 := (hT ξ hξ.1.le).2
  rw [show T + 1 - T = 1 by ring, div_one] at hs
  simp only [Real.dist_eq, sub_zero] at h1 h2 h3
  rw [abs_lt] at h1 h2 h3
  rcases abs_cases L with ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [hc] at h1 h2 h3 hL' <;> linarith

theorem part1 (n : ℕ) (C D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (R : (Fin n → ℝ) → Fin n → ℝ) (c : ℝ) (uL uR : Fin n → ℝ)
    (u v w : ℝ → Fin n → ℝ) (hC : Continuous C) (hD : Continuous D) (hR : Continuous R)
    (h : OMA.S_mo_309385.SystemFront n C D R c uL uR u v w) : R uL = 0 ∧ R uR = 0 := by
  obtain ⟨_, hphi, heq, huL, huR, hvL, hvR⟩ := h
  have hw : w = fun θ => -(c • v θ + (C (u θ)).mulVec (v θ) + R (u θ)) := by
    funext θ
    rw [eq_neg_iff_add_eq_zero, ← heq θ]
    abel
  have hmv : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => p.1.mulVec p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have key : ∀ (l : Filter ℝ) (uX : Fin n → ℝ), Tendsto u l (𝓝 uX) → Tendsto v l (𝓝 0) →
      Tendsto (fun s => (D (u s)).mulVec (v s)) l (𝓝 0) ∧ Tendsto w l (𝓝 (-R uX)) := by
    intro l uX hu hv
    constructor
    · have h1 : Tendsto (fun s => (D (u s), v s)) l (𝓝 (D uX, 0)) :=
        ((hD.tendsto uX).comp hu).prodMk_nhds hv
      have h2 := (hmv.tendsto (D uX, 0)).comp h1
      rw [Matrix.mulVec_zero] at h2
      exact h2
    · have h1 : Tendsto (fun s => (C (u s), v s)) l (𝓝 (C uX, 0)) :=
        ((hC.tendsto uX).comp hu).prodMk_nhds hv
      have h2 := (hmv.tendsto (C uX, 0)).comp h1
      have h3 := (((tendsto_const_nhds (x := c)).smul hv).add h2).add ((hR.tendsto uX).comp hu)
      rw [hw]
      have h4 := h3.neg
      simp only [Matrix.mulVec_zero, smul_zero, zero_add] at h4
      exact h4
  have coord : ∀ (l : Filter ℝ) (uX : Fin n → ℝ), Tendsto u l (𝓝 uX) → Tendsto v l (𝓝 0) →
      (∀ g h : ℝ → ℝ, ∀ L : ℝ, (∀ x, HasDerivAt g (h x) x) → Tendsto g l (𝓝 0) →
        Tendsto h l (𝓝 L) → L = 0) → R uX = 0 := by
    intro l uX hu hv hlim
    obtain ⟨k1, k2⟩ := key l uX hu hv
    funext i
    have hd : ∀ x, HasDerivAt (fun s => (D (u s)).mulVec (v s) i) (w x i) x :=
      fun x => hasDerivAt_pi.mp (hphi x) i
    have t1 := tendsto_pi_nhds.mp k1 i
    have t2 := tendsto_pi_nhds.mp k2 i
    have := hlim _ _ _ hd t1 t2
    simpa using this
  exact ⟨coord atBot uL huL hvL (fun g h L => lim_bot g h L),
    coord atTop uR huR hvR (fun g h L => lim_top g h L)⟩

theorem tri (s I : ℝ) (h1 : 0 < s → 0 < I) (h2 : s = 0 → I = 0) (h3 : s < 0 → I < 0) :
    (0 < s ↔ 0 < I) ∧ (s = 0 ↔ I = 0) ∧ (s < 0 ↔ I < 0) := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have := h3 hs
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro <;> linarith
  · have := h2 hs
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro <;> linarith
  · have := h1 hs
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro <;> linarith

theorem part2 (κ d c : ℝ) (f : ℝ → ℝ) (uL uR : ℝ) (U V W : ℝ → ℝ)
    (hd : 0 < d) (hf : Continuous f) (hne : uL ≠ uR)
    (h : OMA.S_mo_309385.Front κ d c f uL uR U V W) :
    f uL = 0 ∧ f uR = 0 ∧
      (0 < c + κ ↔ 0 < ∫ s in uL..uR, f s) ∧
      (c + κ = 0 ↔ ∫ s in uL..uR, f s = 0) ∧
      (c + κ < 0 ↔ ∫ s in uL..uR, f s < 0) := by
  obtain ⟨hU, hV, heq, hUL, hUR, hVL, hVR⟩ := h
  have hW : W = fun θ => ((c + κ) * V θ - f (U θ)) / d := by
    funext θ
    rw [eq_div_iff hd.ne']
    linear_combination -(heq θ)
  have fL : f uL = 0 := by
    have t : Tendsto W atBot (𝓝 (((c + κ) * 0 - f uL) / d)) := by
      rw [hW]
      exact ((tendsto_const_nhds.mul hVL).sub ((hf.tendsto uL).comp hUL)).div_const d
    have := lim_bot V W _ hV hVL t
    rw [mul_zero, zero_sub, neg_div, neg_eq_zero, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h hd.ne'
  have fR : f uR = 0 := by
    have t : Tendsto W atTop (𝓝 (((c + κ) * 0 - f uR) / d)) := by
      rw [hW]
      exact ((tendsto_const_nhds.mul hVR).sub ((hf.tendsto uR).comp hUR)).div_const d
    have := lim_top V W _ hV hVR t
    rw [mul_zero, zero_sub, neg_div, neg_eq_zero, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h hd.ne'
  let F : ℝ → ℝ := fun x => ∫ t in uL..x, f t
  have hF : ∀ x, HasDerivAt F (f x) x := fun x => (hf.integral_hasStrictDerivAt uL x).hasDerivAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  let G : ℝ → ℝ := fun θ => d * (V θ * V θ) / 2 + F (U θ)
  have hG : ∀ θ, HasDerivAt G ((c + κ) * (V θ * V θ)) θ := by
    intro θ
    have := ((((hV θ).mul (hV θ)).const_mul d).div_const 2).add ((hF (U θ)).comp θ (hU θ))
    refine this.congr_deriv ?_
    linear_combination -(V θ) * heq θ
  have hGL : Tendsto G atBot (𝓝 0) := by
    have := (((tendsto_const_nhds (x := d)).mul (hVL.mul hVL)).div_const 2).add
      ((hFc.tendsto uL).comp hUL)
    have e : d * (0 * 0) / 2 + F uL = 0 := by
      simp only [mul_zero, zero_div, zero_add, F, intervalIntegral.integral_same]
    rw [e] at this
    exact this
  have hGR : Tendsto G atTop (𝓝 (∫ s in uL..uR, f s)) := by
    have := (((tendsto_const_nhds (x := d)).mul (hVR.mul hVR)).div_const 2).add
      ((hFc.tendsto uR).comp hUR)
    have e : d * (0 * 0) / 2 + F uR = ∫ s in uL..uR, f s := by
      simp only [mul_zero, zero_div, zero_add, F]
    rw [e] at this
    exact this
  have case0 : c + κ = 0 → ∫ s in uL..uR, f s = 0 := by
    intro hs
    have hconst := is_const_of_deriv_eq_zero (f := G) (fun x => (hG x).differentiableAt)
      (fun x => by rw [(hG x).deriv, hs, zero_mul])
    have hGc : G = fun _ => G 0 := funext fun x => hconst x 0
    rw [hGc] at hGL hGR
    have e1 := tendsto_const_nhds_iff.mp hGL
    have e2 := tendsto_const_nhds_iff.mp hGR
    linarith
  have caseNZ : c + κ ≠ 0 → 0 < (∫ s in uL..uR, f s) / (c + κ) := by
    intro hs
    let H : ℝ → ℝ := fun θ => G θ / (c + κ)
    have hH : ∀ θ, HasDerivAt H (V θ * V θ) θ := by
      intro θ
      refine ((hG θ).div_const (c + κ)).congr_deriv ?_
      field_simp
    have hmono : Monotone H := monotone_of_deriv_nonneg (fun x => (hH x).differentiableAt)
      (fun x => by rw [(hH x).deriv]; exact mul_self_nonneg _)
    have hHL : Tendsto H atBot (𝓝 0) := by
      have := hGL.div_const (c + κ)
      rw [zero_div] at this
      exact this
    have hHR : Tendsto H atTop (𝓝 ((∫ s in uL..uR, f s) / (c + κ))) := hGR.div_const (c + κ)
    have lo : ∀ b, 0 ≤ H b := hmono.le_of_tendsto hHL
    have hi : ∀ b, H b ≤ (∫ s in uL..uR, f s) / (c + κ) := hmono.ge_of_tendsto hHR
    rcases (le_trans (lo 0) (hi 0)).lt_or_eq with hlt | heq0
    · exact hlt
    · exfalso
      have hH0 : ∀ b, H b = 0 := fun b => le_antisymm (by linarith [hi b]) (lo b)
      have hV0 : ∀ b, V b = 0 := by
        intro b
        have h1 : HasDerivAt H 0 b := by
          have : H = fun _ => 0 := funext hH0
          rw [this]
          exact hasDerivAt_const b 0
        have := (hH b).unique h1
        exact mul_self_eq_zero.mp this
      have hconst := is_const_of_deriv_eq_zero (f := U) (fun x => (hU x).differentiableAt)
        (fun x => by rw [(hU x).deriv, hV0])
      have hUc' : U = fun _ => U 0 := funext fun x => hconst x 0
      rw [hUc'] at hUL hUR
      exact hne ((tendsto_const_nhds_iff.mp hUL).symm.trans (tendsto_const_nhds_iff.mp hUR))
  have h1 : 0 < c + κ → 0 < ∫ s in uL..uR, f s := fun hs => by
    have := caseNZ hs.ne'
    exact (div_pos_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_lt.mpr hs.le))
  have h3 : c + κ < 0 → ∫ s in uL..uR, f s < 0 := fun hs => by
    have := caseNZ hs.ne
    exact (div_pos_iff.mp this).elim (fun h => absurd h.2 (not_lt.mpr hs.le)) (fun h => h.1)
  exact ⟨fL, fR, tri _ _ h1 case0 h3⟩

noncomputable def Uf (θ : ℝ) : ℝ := (1 + Real.exp (-θ / Real.sqrt 2))⁻¹

noncomputable def Vf (θ : ℝ) : ℝ := Uf θ * (1 - Uf θ) / Real.sqrt 2

noncomputable def Wf (θ : ℝ) : ℝ := (Vf θ * (1 - Uf θ) + Uf θ * (0 - Vf θ)) / Real.sqrt 2

theorem hasDerivAt_Uf (θ : ℝ) : HasDerivAt Uf (Vf θ) θ := by
  have hr : 0 < Real.sqrt 2 := by positivity
  have hE := ((hasDerivAt_neg' θ).div_const (Real.sqrt 2)).exp
  have h1 := (hE.const_add 1).inv
    (show (0:ℝ) < 1 + Real.exp (-θ / Real.sqrt 2) by positivity).ne'
  refine h1.congr_deriv ?_
  simp only [Vf, Uf]
  field_simp
  ring

theorem hasDerivAt_Vf (θ : ℝ) : HasDerivAt Vf (Wf θ) θ := by
  have := (((hasDerivAt_Uf θ).mul ((hasDerivAt_const θ (1:ℝ)).sub (hasDerivAt_Uf θ))).div_const
    (Real.sqrt 2))
  exact this

theorem Uf_bot : Tendsto Uf atBot (𝓝 0) := by
  have hr : 0 < Real.sqrt 2 := by positivity
  have h1 : Tendsto (fun θ : ℝ => -θ / Real.sqrt 2) atBot atTop :=
    tendsto_neg_atBot_atTop.atTop_div_const hr
  have h2 := tendsto_atTop_add_const_left atBot 1 (Real.tendsto_exp_atTop.comp h1)
  exact h2.inv_tendsto_atTop

theorem Uf_top : Tendsto Uf atTop (𝓝 1) := by
  have hr : 0 < Real.sqrt 2 := by positivity
  have h1 : Tendsto (fun θ : ℝ => -θ / Real.sqrt 2) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_div_const hr
  have h2 := (Real.tendsto_exp_atBot.comp h1).const_add 1
  have h3 := h2.inv₀ (by norm_num)
  rw [add_zero, inv_one] at h3
  exact h3

theorem Vf_bot : Tendsto Vf atBot (𝓝 0) := by
  have := (Uf_bot.mul ((tendsto_const_nhds (x := (1:ℝ))).sub Uf_bot)).div_const (Real.sqrt 2)
  rw [zero_mul, zero_div] at this
  exact this

theorem Vf_top : Tendsto Vf atTop (𝓝 0) := by
  have := (Uf_top.mul ((tendsto_const_nhds (x := (1:ℝ))).sub Uf_top)).div_const (Real.sqrt 2)
  rw [sub_self, mul_zero, zero_div] at this
  exact this

theorem eqn (a κ θ : ℝ) :
    (Real.sqrt 2 * (1/2 - a) - κ) * Vf θ + κ * Vf θ - 1 * Wf θ
      - OMA.S_mo_309385.cubic a (Uf θ) = 0 := by
  have hr : 0 < Real.sqrt 2 := by positivity
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Wf, Vf, OMA.S_mo_309385.cubic]
  generalize Uf θ = u
  generalize Real.sqrt 2 = r at hr hr2 ⊢
  field_simp
  linear_combination (u - 3 * u ^ 2 + 2 * u ^ 3) * hr2

theorem part3 (a κ : ℝ) : ∃ U V W, OMA.S_mo_309385.Front κ 1 (Real.sqrt 2 * (1/2 - a) - κ)
    (OMA.S_mo_309385.cubic a) 0 1 U V W :=
  ⟨Uf, Vf, Wf, hasDerivAt_Uf, hasDerivAt_Vf, eqn a κ, Uf_bot, Uf_top, Vf_bot, Vf_top⟩

theorem cubic_cont (a : ℝ) : Continuous (OMA.S_mo_309385.cubic a) := by
  show Continuous (fun u : ℝ => u * (1 - u) * (u - a))
  fun_prop

theorem integral_cubic (a : ℝ) :
    ∫ s in (0:ℝ)..1, OMA.S_mo_309385.cubic a s = (1 - 2 * a) / 12 := by
  have hP : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun x : ℝ => -(x ^ 4) / 4 + (1 + a) * x ^ 3 / 3 - a * x ^ 2 / 2)
      (OMA.S_mo_309385.cubic a x) x := by
    intro x _
    have := ((((hasDerivAt_pow 4 x).neg).div_const 4).add
      (((hasDerivAt_pow 3 x).const_mul (1 + a)).div_const 3)).sub
      (((hasDerivAt_pow 2 x).const_mul a).div_const 2)
    refine this.congr_deriv ?_
    simp only [OMA.S_mo_309385.cubic]
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP ((cubic_cont a).intervalIntegrable 0 1)]
  norm_num
  ring

theorem part4 (a κ : ℝ) : (∃ c U V W, 0 < c + κ ∧
    OMA.S_mo_309385.Front κ 1 c (OMA.S_mo_309385.cubic a) 0 1 U V W) ↔ a < 1/2 := by
  constructor
  · rintro ⟨c, U, V, W, hpos, hF⟩
    have := (part2 κ 1 c _ 0 1 U V W one_pos (cubic_cont a) zero_ne_one hF).2.2.1.mp hpos
    rw [integral_cubic] at this
    linarith
  · intro ha
    obtain ⟨U, V, W, hF⟩ := part3 a κ
    refine ⟨_, U, V, W, ?_, hF⟩
    have h1 : 0 < Real.sqrt 2 := by positivity
    have h2 : 0 < 1/2 - a := by linarith
    rw [sub_add_cancel]
    exact mul_pos h1 h2

end OMA.W3047

theorem OMA.solution : type_of% @OMA.S_mo_309385.main :=
  ⟨fun n C D R c uL uR u v w hC hD hR h => OMA.W3047.part1 n C D R c uL uR u v w hC hD hR h,
    fun κ d c f uL uR U V W hd hf hne h => OMA.W3047.part2 κ d c f uL uR U V W hd hf hne h,
    OMA.W3047.part3, OMA.W3047.part4⟩
