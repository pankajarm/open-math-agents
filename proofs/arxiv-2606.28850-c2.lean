import OMAStatements.S_arxiv_2606_28850_c2
import Mathlib

open Filter Topology Set OMA.S_arxiv_2606_28850_c2
open scoped NNReal

namespace SolProf

section ODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma refl_deriv {γ : ℝ → E} {v : E} {s : ℝ} (h : HasDerivAt γ v (-s)) :
    HasDerivAt (fun s => γ (-s)) (-v) s := by
  have := h.scomp s (hasDerivAt_neg s)
  rw [neg_one_smul] at this
  exact this

lemma uniqF {F : E → E} {K : ℝ≥0} (hL : LipschitzWith K F) {α β : ℝ → E} {N : ℝ}
    (hα : ∀ t, |t| < N → HasDerivAt α (F (α t)) t) (hβ : ∀ t, |t| < N → HasDerivAt β (F (β t)) t)
    (h0 : α 0 = β 0) {t : ℝ} (ht : 0 ≤ t) (htN : t < N) : α t = β t := by
  have hab : ∀ s ∈ Icc 0 t, |s| < N := fun s hs => by rw [abs_of_nonneg hs.1]; exact hs.2.trans_lt htN
  have := dist_le_of_trajectories_ODE (v := fun _ => F) (fun _ => hL) (δ := 0)
    (fun s hs => (hα s (hab s hs)).continuousAt.continuousWithinAt)
    (fun s hs => (hα s (hab s (Ico_subset_Icc_self hs))).hasDerivWithinAt)
    (fun s hs => (hβ s (hab s hs)).continuousAt.continuousWithinAt)
    (fun s hs => (hβ s (hab s (Ico_subset_Icc_self hs))).hasDerivWithinAt) (by simp [h0]) t ⟨ht, le_rfl⟩
  simpa [dist_le_zero] using this

lemma uniq {F : E → E} {K : ℝ≥0} (hL : LipschitzWith K F) {α β : ℝ → E} {N : ℝ}
    (hα : ∀ t, |t| < N → HasDerivAt α (F (α t)) t) (hβ : ∀ t, |t| < N → HasDerivAt β (F (β t)) t)
    (h0 : α 0 = β 0) {t : ℝ} (htN : |t| < N) : α t = β t := by
  rcases le_total 0 t with ht | ht
  · exact uniqF hL hα hβ h0 ht ((le_abs_self t).trans_lt htN)
  · have hr : ∀ γ : ℝ → E, (∀ t, |t| < N → HasDerivAt γ (F (γ t)) t) →
        ∀ t, |t| < N → HasDerivAt (fun s => γ (-s)) ((fun x => -F x) (γ (-t))) t := fun γ hγ s hs =>
      refl_deriv (hγ (-s) (by rwa [abs_neg]))
    have := uniqF (F := fun x => -F x) (K := K) hL.neg (hr α hα) (hr β hβ) (by simpa using h0)
      (t := -t) (by linarith) ((neg_le_abs t).trans_lt htN)
    simpa using this

lemma glob [CompleteSpace E] {F : E → E} {K L : ℝ≥0} (hL : LipschitzWith K F) (hM : ∀ x, ‖F x‖ ≤ L) (x0 : E) :
    ∃ α : ℝ → E, α 0 = x0 ∧ ∀ t, HasDerivAt α (F (α t)) t := by
  have h1 : ∀ n : ℕ, ∃ α : ℝ → E, α 0 = x0 ∧ ∀ t, |t| < (n : ℝ) + 1 → HasDerivAt α (F (α t)) t := fun n => by
    have hP : IsPicardLindelof (fun _ => F) (tmin := -((n : ℝ) + 1)) (tmax := (n : ℝ) + 1)
        ⟨0, by constructor <;> linarith [n.cast_nonneg (α := ℝ)]⟩ x0 (L * (n + 1)) 0 L K :=
      { lipschitzOnWith := fun _ _ => hL.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ x _ => hM x
        mul_max_le := by simp }
    obtain ⟨α, h0, h⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, h0, fun t ht => (h t ⟨(abs_lt.1 ht).1.le, (abs_lt.1 ht).2.le⟩).hasDerivAt
      (Icc_mem_nhds (abs_lt.1 ht).1 (abs_lt.1 ht).2)⟩
  choose A hA0 hA using h1
  have hag : ∀ m n : ℕ, m ≤ n → ∀ t, |t| < (m : ℝ) + 1 → A m t = A n t := fun m n hmn t ht => by
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact uniq hL (hA m) (fun s hs => hA n s (by linarith)) (by rw [hA0, hA0]) ht
  have hfl : ∀ t : ℝ, |t| < (⌈|t|⌉₊ : ℝ) + 1 := fun t => (Nat.le_ceil _).trans_lt (lt_add_one _)
  refine ⟨fun t => A ⌈|t|⌉₊ t, hA0 _, fun t => ?_⟩
  refine (hA _ t (hfl t)).congr_of_eventuallyEq ?_
  have : ∀ᶠ s in 𝓝 t, |s| < (⌈|t|⌉₊ : ℝ) + 1 := continuous_abs.continuousAt.eventually_lt_const (hfl t)
  filter_upwards [this] with s hs
  rcases le_total ⌈|s|⌉₊ ⌈|t|⌉₊ with h | h
  · exact hag _ _ h s (hfl s)
  · exact (hag _ _ h s hs).symm

end ODE

/-- The nonlinearity. -/
noncomputable def g (ω c b p t : ℝ) : ℝ :=
  -(ω - c ^ 2 / 4) * t - c / 2 * t ^ 3 + 3 / 16 * t ^ 5 + b * (t ^ p * t)

variable {ω c b p : ℝ}

lemma H_cmp (hb : 0 ≤ b) (hp : 4 ≤ p) (ha : 0 ≤ ω - c ^ 2 / 4) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    H ω c b p s * t ^ 2 < H ω c b p t * s ^ 2 := by
  have ht := hs.trans hst
  have h1 : s ^ 2 < t ^ 2 := by nlinarith
  have hpw : ∀ x : ℝ, 0 < x → x ^ p = x ^ (p - 2) * x ^ 2 := fun x hx => by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]; norm_num
  have h2 : s ^ (p - 2) ≤ t ^ (p - 2) := Real.rpow_le_rpow hs.le hst.le (by linarith)
  have h3 : 0 ≤ 2 * b / (p + 2) := by positivity
  have h4 : 0 ≤ 2 * b / (p + 2) * ((t ^ (p - 2) - s ^ (p - 2)) * (t ^ 2 * s ^ 2)) :=
    mul_nonneg h3 (mul_nonneg (by linarith) (by positivity))
  have h5 : 0 < (t ^ 2 * s ^ 2) * (t ^ 2 - s ^ 2) := mul_pos (by positivity) (by linarith)
  have h6 : 0 ≤ (ω - c ^ 2 / 4) * (t ^ 2 - s ^ 2) := mul_nonneg ha (by linarith)
  unfold H
  rw [hpw s hs, hpw t ht]
  nlinarith

lemma H_le (hb : 0 ≤ b) (hp : 4 ≤ p) (ha : 0 ≤ ω - c ^ 2 / 4) {k t : ℝ} (hk : 0 < k)
    (hH : H ω c b p k = 0) (ht : H ω c b p t ≤ 0) : t ≤ k := by
  by_contra h
  have := H_cmp hb hp ha hk (not_le.1 h)
  rw [hH, zero_mul] at this
  exact absurd (pos_of_mul_pos_left this (sq_nonneg k)) (not_lt.2 ht)

lemma H_eq (hb : 0 ≤ b) (hp : 4 ≤ p) (ha : 0 ≤ ω - c ^ 2 / 4) {k t : ℝ} (hk : 0 < k)
    (hH : H ω c b p k = 0) (ht0 : 0 < t) (ht : H ω c b p t = 0) : t = k :=
  le_antisymm (H_le hb hp ha hk hH ht.le) (H_le hb hp ha ht0 ht hH.le)

lemma H_cont (hp : 4 ≤ p) : Continuous (H ω c b p) := by
  have : Continuous fun t : ℝ => t ^ p := Real.continuous_rpow_const (by linarith)
  unfold H; fun_prop

lemma H_exists (hb : 0 ≤ b) (hp : 4 ≤ p) (ha : 0 < ω - c ^ 2 / 4 ∨ (ω - c ^ 2 / 4 = 0 ∧ 0 < c)) :
    ∃ k, 0 < k ∧ H ω c b p k = 0 := by
  have ha0 : 0 ≤ ω - c ^ 2 / 4 := by rcases ha with h | h <;> linarith
  have h1 : ∃ s, 0 < s ∧ s < 1 ∧ H ω c b p s < 0 := by
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    rcases ha with h | ⟨h, hc⟩
    · have h0 : H ω c b p 0 < 0 := by
        simp only [H, Real.zero_rpow (by linarith : p ≠ 0)]; norm_num; linarith
      have := ((H_cont (ω := ω) (c := c) (b := b) hp).continuousAt.eventually_lt_const h0).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0))
      obtain ⟨s, hs, hs'⟩ := (this.and hev).exists
      exact ⟨s, hs'.1, hs'.2, hs⟩
    · let q : ℝ → ℝ := fun t => -(c / 4) + t ^ 2 / 16 + 2 * b / (p + 2) * t ^ (p - 2)
      have hq : Continuous q := by
        have : Continuous fun t : ℝ => t ^ (p - 2) := Real.continuous_rpow_const (by linarith)
        fun_prop
      have h0 : q 0 < 0 := by
        simp only [q, Real.zero_rpow (by linarith : p - 2 ≠ 0)]; norm_num; linarith
      have := (hq.continuousAt.eventually_lt_const h0).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
      obtain ⟨s, hs, hs'⟩ := (this.and hev).exists
      refine ⟨s, hs'.1, hs'.2, ?_⟩
      have hpw : s ^ p = s ^ (p - 2) * s ^ 2 := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs'.1]; norm_num
      have : H ω c b p s = q s * s ^ 2 := by simp only [H, q, h, hpw]; ring
      rw [this]
      exact mul_neg_of_neg_of_pos hs (pow_pos hs'.1 2)
  obtain ⟨s, hs0, hs1, hs⟩ := h1
  set T := 4 * (1 + |c| + (ω - c ^ 2 / 4)) with hT
  have hT4 : 4 ≤ T := by have := abs_nonneg c; linarith
  have hTp : 0 ≤ H ω c b p T := by
    have h3 : 0 ≤ 2 * b / (p + 2) * T ^ p := mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
    have hc := le_abs_self c
    have h4 : c * T ^ 2 ≤ |c| * T ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    have h5 : 4 * (1 + |c| + (ω - c ^ 2 / 4)) * T ^ 2 ≤ T ^ 2 * T ^ 2 := by
      rw [← hT]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have h6 : (ω - c ^ 2 / 4) * 16 ≤ (ω - c ^ 2 / 4) * T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) ha0
    unfold H
    nlinarith [sq_nonneg T, h3, h4, h5, h6]
  obtain ⟨k, hk, hk0⟩ := intermediate_value_Icc (by linarith : s ≤ T) (H_cont hp).continuousOn ⟨hs.le, hTp⟩
  exact ⟨k, hs0.trans_le hk.1, hk0⟩

lemma g_pos (hb : 0 ≤ b) (hp : 4 ≤ p) (ha : 0 ≤ ω - c ^ 2 / 4) {k : ℝ} (hk : 0 < k)
    (hH : H ω c b p k = 0) : 0 < g ω c b p k := by
  have h1 : g ω c b p k = k * (2 * H ω c b p k + (ω - c ^ 2 / 4) + k ^ 4 / 16 + b * (p - 2) / (p + 2) * k ^ p) := by
    unfold g H; field_simp; ring
  have h2 : 0 ≤ b * (p - 2) / (p + 2) * k ^ p :=
    mul_nonneg (div_nonneg (mul_nonneg hb (by linarith)) (by linarith)) (Real.rpow_nonneg hk.le _)
  rw [h1, hH]
  have : 0 < k ^ 4 / 16 := by positivity
  exact mul_pos hk (by linarith)

lemma G_deriv (hp : 4 ≤ p) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t => t ^ 2 * H ω c b p t / 2) (g ω c b p t) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ p) (p * t ^ (p - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inr (by linarith))
  have h2 : t ^ (p - 1) * t = t ^ p := by
    rcases ht.eq_or_lt with h | h
    · rw [← h, mul_zero, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add_one h.ne']; congr 1; ring
  have h3 : HasDerivAt (H ω c b p) (-(c / 4 * (2 * t)) + 4 * t ^ 3 / 16 + 2 * b / (p + 2) * (p * t ^ (p - 1))) t := by
    have e1 := ((hasDerivAt_pow 2 t).const_mul (c / 4)).const_sub (-(ω - c ^ 2 / 4))
    have e2 := (hasDerivAt_pow 4 t).div_const 16
    have := (e1.add e2).add (h1.const_mul (2 * b / (p + 2)))
    exact this.congr_deriv (by norm_num)
  have h4 := ((hasDerivAt_pow 2 t).mul h3).div_const 2
  refine h4.congr_deriv ?_
  unfold g H
  rw [← h2]
  have : p + 2 ≠ 0 := by linarith
  push_cast
  field_simp
  ring

lemma g_smooth (hp : 4 ≤ p) : ContDiff ℝ 1 (g ω c b p) := by
  have : ContDiff ℝ 1 fun t : ℝ => t ^ p := by
    simpa using Real.contDiff_rpow_const_of_le (p := p) (n := 1) (by norm_num; linarith)
  unfold g; fun_prop

/-- Clamping to `[l, r]`. -/
noncomputable def cl (l r t : ℝ) : ℝ := max l (min r t)

lemma cl_lip (l r : ℝ) : LipschitzWith 1 (cl l r) := (LipschitzWith.id.const_min r).const_max l

lemma cl_mem {l r : ℝ} (h : l ≤ r) (t : ℝ) : cl l r t ∈ Icc l r :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

lemma cl_of_mem {l r t : ℝ} (h : t ∈ Icc l r) : cl l r t = t := by
  simp [cl, h.1, h.2]

lemma gt_lip (hp : 4 ≤ p) {k : ℝ} (hk : 0 < k) :
    ∃ K, LipschitzWith K fun t => g ω c b p (cl 0 k t) := by
  obtain ⟨K, hK⟩ := (g_smooth (ω := ω) (c := c) (b := b) hp).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc 0 k) isCompact_Icc
  refine ⟨K * 1, ?_⟩
  rw [← lipschitzOnWith_univ] at *
  exact hK.comp (cl_lip 0 k).lipschitzOnWith fun t _ => cl_mem hk.le t

lemma sys_lip (hp : 4 ≤ p) {k : ℝ} (hk : 0 < k) :
    ∃ K, LipschitzWith K fun z : ℝ × ℝ => (z.2, -g ω c b p (cl 0 k z.1)) := by
  obtain ⟨K, hK⟩ := gt_lip (ω := ω) (c := c) (b := b) hp hk
  exact ⟨_, LipschitzWith.prod_snd.prodMk (hK.comp LipschitzWith.prod_fst).neg⟩

/-- Two solutions staying in `[0,k]` with the same data at 0 agree. -/
lemma sys_uniq (hp : 4 ≤ p) {k : ℝ} (hk : 0 < k) {φ ψ χ ξ : ℝ → ℝ}
    (h1 : ∀ x, HasDerivAt φ (ψ x) x) (h2 : ∀ x, HasDerivAt ψ (-g ω c b p (φ x)) x) (h3 : ∀ x, φ x ∈ Icc 0 k)
    (h1' : ∀ x, HasDerivAt χ (ξ x) x) (h2' : ∀ x, HasDerivAt ξ (-g ω c b p (χ x)) x) (h3' : ∀ x, χ x ∈ Icc 0 k)
    (h0 : φ 0 = χ 0) (h0' : ψ 0 = ξ 0) (x : ℝ) : φ x = χ x := by
  obtain ⟨K, hK⟩ := sys_lip (ω := ω) (c := c) (b := b) hp hk
  have := uniq hK (α := fun x => (φ x, ψ x)) (β := fun x => (χ x, ξ x)) (N := |x| + 1)
    (fun t _ => by simpa only [cl_of_mem (h3 t)] using (h1 t).prodMk (h2 t))
    (fun t _ => by simpa only [cl_of_mem (h3' t)] using (h1' t).prodMk (h2' t))
    (by simp [h0, h0']) (lt_add_one |x|)
  exact congrArg Prod.fst this

lemma exist (hb : 0 ≤ b) (hp : 4 ≤ p) (ha : 0 ≤ ω - c ^ 2 / 4) {k : ℝ} (hk : 0 < k)
    (hH : H ω c b p k = 0) : ∃ φ ψ : ℝ → ℝ, φ 0 = k ∧ ψ 0 = 0 ∧ (∀ x, HasDerivAt φ (ψ x) x) ∧
      (∀ x, HasDerivAt ψ (-g ω c b p (φ x)) x) ∧ (∀ x, 0 < φ x) ∧ (∀ x, φ x ≤ k) ∧
      ∀ x, ψ x ^ 2 = -(φ x ^ 2 * H ω c b p (φ x)) := by
  obtain ⟨K, hK⟩ := gt_lip (ω := ω) (c := c) (b := b) hp hk
  set gt : ℝ → ℝ := fun t => g ω c b p (cl 0 k t) with hgt
  have hg0 : g ω c b p 0 = 0 := by simp [g]
  have hGc : Continuous fun t => t ^ 2 * H ω c b p t / 2 := by
    have := H_cont (ω := ω) (c := c) (b := b) hp; fun_prop
  obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 k) hGc.continuousOn
  obtain ⟨m', hm'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 k)
    (g_smooth (ω := ω) (c := c) (b := b) hp).continuous.continuousOn
  have hmpos : 0 ≤ m := (norm_nonneg _).trans (hm 0 ⟨le_rfl, hk.le⟩)
  have hmpos' : 0 ≤ m' := (norm_nonneg _).trans (hm' 0 ⟨le_rfl, hk.le⟩)
  set M : ℝ := m + 2 with hM
  have hMM : -M ≤ M := by linarith
  let F : ℝ × ℝ → ℝ × ℝ := fun z => (cl (-M) M z.2, -gt z.1)
  have hFL : LipschitzWith _ F := ((cl_lip (-M) M).comp LipschitzWith.prod_snd).prodMk
    (hK.comp LipschitzWith.prod_fst).neg
  have hFB : ∀ z, ‖F z‖ ≤ (⟨M + m', by linarith⟩ : ℝ≥0) := fun z => by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have := abs_le.2 (cl_mem hMM z.2)
      change |cl (-M) M z.2| ≤ M + m'
      linarith
    · have := hm' _ (cl_mem hk.le z.1)
      change ‖-gt z.1‖ ≤ M + m'
      rw [norm_neg]; change ‖g ω c b p (cl 0 k z.1)‖ ≤ _; linarith
  obtain ⟨α, hα0, hα⟩ := glob hFL hFB (k, 0)
  set φ : ℝ → ℝ := fun x => (α x).1
  set ψ : ℝ → ℝ := fun x => (α x).2
  have h1 : ∀ x, HasDerivAt φ (cl (-M) M (ψ x)) x := fun x => (hα x).fst
  have h2 : ∀ x, HasDerivAt ψ (-gt (φ x)) x := fun x => (hα x).snd
  have hφ0 : φ 0 = k := congrArg Prod.fst hα0
  have hψ0 : ψ 0 = 0 := congrArg Prod.snd hα0
  -- potentials
  let V : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, gt s
  let W : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, cl (-M) M s
  have hV' : ∀ t, HasDerivAt V (gt t) t := fun t => (hK.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hW' : ∀ t, HasDerivAt W (cl (-M) M t) t := fun t =>
    ((cl_lip (-M) M).continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hVin : ∀ t ∈ Icc 0 k, V t = t ^ 2 * H ω c b p t / 2 := fun t ht => by
    have : ∀ s ∈ uIcc 0 t, HasDerivAt (fun t => t ^ 2 * H ω c b p t / 2) (gt s) s := fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      have : gt s = g ω c b p s := by simp only [hgt, cl_of_mem ⟨hs.1, hs.2.trans ht.2⟩]
      rw [this]; exact G_deriv hp hs.1
    simp only [V]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this (hK.continuous.intervalIntegrable _ _)]
    simp
  have hVk : V k = 0 := by rw [hVin k ⟨hk.le, le_rfl⟩, hH]; simp
  have hVneg : ∀ t ≤ 0, V t = 0 := fun t ht => by
    have : ∀ s ∈ uIcc 0 t, gt s = 0 := fun s hs => by
      rw [uIcc_of_ge ht] at hs
      have : cl 0 k s = 0 := by simp [cl, hs.2]
      simp only [hgt, this, hg0]
    simp only [V]
    rw [intervalIntegral.integral_congr this]; simp
  have hVbig : ∀ t, k < t → 0 < V t := fun t ht => by
    have : ∀ s ∈ uIcc k t, gt s = g ω c b p k := fun s hs => by
      rw [uIcc_of_le ht.le] at hs
      have : cl 0 k s = k := by simp [cl, hs.1, hk.le]
      simp only [hgt, this]
    have h3 : V t = V k + ∫ s in k..t, gt s :=
      (intervalIntegral.integral_add_adjacent_intervals (hK.continuous.intervalIntegrable _ _)
        (hK.continuous.intervalIntegrable _ _)).symm
    rw [h3, hVk, intervalIntegral.integral_congr this, intervalIntegral.integral_const, zero_add, smul_eq_mul]
    exact mul_pos (by linarith) (g_pos hb hp ha hk hH)
  have hWin : ∀ t, |t| ≤ M → W t = t ^ 2 / 2 := fun t ht => by
    have : ∀ s ∈ uIcc 0 t, cl (-M) M s = s := fun s hs => cl_of_mem (abs_le.1 (by
      have := abs_sub_left_of_mem_uIcc hs
      simp only [sub_zero] at this
      exact this.trans ht))
    simp only [W]
    rw [intervalIntegral.integral_congr this, integral_id]; ring
  have hWbig : ∀ t, M ≤ |t| → M ^ 2 / 2 ≤ W t := fun t ht => by
    have hmono : ∀ u v : ℝ, (∀ s ∈ uIcc u v, 0 ≤ (v - u) * cl (-M) M s) → W u ≤ W v := fun u v h => by
      have h3 : W v = W u + ∫ s in u..v, cl (-M) M s :=
        (intervalIntegral.integral_add_adjacent_intervals ((cl_lip (-M) M).continuous.intervalIntegrable _ _)
          ((cl_lip (-M) M).continuous.intervalIntegrable _ _)).symm
      rw [h3]
      rcases lt_trichotomy u v with huv | huv | huv
      · have := intervalIntegral.integral_nonneg huv.le (μ := MeasureTheory.volume) (f := cl (-M) M) fun s hs =>
          nonneg_of_mul_nonneg_right (h s (by rwa [uIcc_of_le huv.le])) (by linarith)
        linarith
      · subst huv; simp
      · have := intervalIntegral.integral_nonneg huv.le (μ := MeasureTheory.volume) (f := fun s => -cl (-M) M s)
          fun s hs => by
            have h4 := h s (by rwa [uIcc_of_ge huv.le])
            by_contra h5
            have := mul_neg_of_neg_of_pos (sub_neg.2 huv) (neg_neg_iff_pos.1 (not_le.1 h5))
            linarith
        rw [intervalIntegral.integral_neg] at this
        rw [intervalIntegral.integral_symm]
        linarith
    rcases le_abs.1 ht with h | h
    · rw [← hWin M (by rw [abs_of_nonneg (by linarith)])]
      refine hmono _ _ fun s hs => ?_
      rw [uIcc_of_le h] at hs
      have : cl (-M) M s = M := by simp [cl, hs.1]; linarith
      rw [this]; exact mul_nonneg (by linarith) (by linarith)
    · rw [← neg_sq, ← hWin (-M) (by rw [abs_neg, abs_of_nonneg (by linarith)])]
      refine hmono _ _ fun s hs => ?_
      rw [uIcc_of_ge (by linarith)] at hs
      have : cl (-M) M s = -M := by simp [cl, hs.2]
      rw [this]; nlinarith
  have hW0 : ∀ t, 0 ≤ W t := fun t => by
    rcases le_total |t| M with h | h
    · rw [hWin t h]; positivity
    · exact le_trans (by positivity) (hWbig t h)
  have hE : ∀ x, W (ψ x) + V (φ x) = 0 := by
    have hd : ∀ x, HasDerivAt (fun x => W (ψ x) + V (φ x)) 0 x := fun x => by
      have := ((hW' (ψ x)).comp x (h2 x)).add ((hV' (φ x)).comp x (h1 x))
      exact this.congr_deriv (by ring)
    intro x
    have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
    rw [this, hφ0, hψ0, hVk]; simp [W]
  have hle : ∀ x, φ x ≤ k := fun x => by
    by_contra h
    have := hVbig _ (not_le.1 h)
    have := hW0 (ψ x)
    have := hE x
    linarith
  have hsmall : ∀ x, 0 ≤ φ x → |ψ x| < M := fun x hx => by
    by_contra h
    have h3 := hWbig _ (not_lt.1 h)
    have h4 := hE x
    rw [hVin _ ⟨hx, hle x⟩] at h4
    have h5 := (abs_le.1 (hm _ ⟨hx, hle x⟩)).1
    nlinarith
  have hpos : ∀ x, 0 < φ x := by
    by_contra h
    obtain ⟨x, hx⟩ := not_forall.1 h
    rw [not_lt] at hx
    have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
    obtain ⟨y, hy⟩ : ∃ y, φ y = 0 := by
      have := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ 0) hφc.continuousOn
      obtain ⟨y, -, hy⟩ := this ⟨hx, by rw [hφ0]; exact hk.le⟩
      exact ⟨y, hy⟩
    have hψy : ψ y = 0 := by
      have h3 := hE y
      rw [hy, hVneg 0 le_rfl, hWin _ (hsmall y hy.ge).le] at h3
      nlinarith
    have hzero : F (0, 0) = 0 := by
      have e1 : cl (-M) M 0 = 0 := cl_of_mem ⟨by linarith, by linarith⟩
      have e2 : cl 0 k 0 = 0 := cl_of_mem ⟨le_rfl, hk.le⟩
      simp only [F, hgt, e1, e2, hg0]; simp
    have := uniq hFL (α := fun s => α (s + y)) (β := fun _ => (0, 0)) (N := |-y| + 1)
      (fun t _ => (hα (t + y)).comp_add_const t y)
      (fun t _ => by rw [hzero]; exact hasDerivAt_const _ _)
      (by simp only [zero_add]; exact Prod.ext hy hψy) (lt_add_one |-y|)
    simp only [neg_add_cancel, hα0, Prod.mk.injEq] at this
    exact hk.ne' this.1
  refine ⟨φ, ψ, hφ0, hψ0, fun x => ?_, fun x => ?_, hpos, hle, fun x => ?_⟩
  · have := h1 x
    rwa [cl_of_mem (abs_le.1 (hsmall x (hpos x).le).le)] at this
  · have := h2 x
    rwa [show gt (φ x) = g ω c b p (φ x) by simp only [hgt, cl_of_mem ⟨(hpos x).le, hle x⟩]] at this
  · have := hE x
    rw [hVin _ ⟨(hpos x).le, hle x⟩, hWin _ (hsmall x (hpos x).le).le] at this
    linarith

/-- If `φ → l` and `φ'² → e` then `e = 0`. -/
lemma lim_zero {φ ψ : ℝ → ℝ} (h1 : ∀ x, HasDerivAt φ (ψ x) x) {l e : ℝ} (hl : Tendsto φ atTop (𝓝 l))
    (he : Tendsto (fun x => ψ x ^ 2) atTop (𝓝 e)) : e = 0 := by
  have h : ∀ n : ℕ, ∃ y ∈ Ioo (n : ℝ) (n + 1), ψ y = φ (n + 1) - φ n := fun n => by
    obtain ⟨y, hy, h⟩ := exists_hasDerivAt_eq_slope φ ψ (lt_add_one (n : ℝ))
      (fun x _ => (h1 x).continuousAt.continuousWithinAt) (fun x _ => h1 x)
    exact ⟨y, hy, by rw [h]; simp⟩
  choose y hy hy' using h
  have hyt : Tendsto y atTop atTop := tendsto_atTop_mono (fun n => (hy n).1.le) tendsto_natCast_atTop_atTop
  have h2 := he.comp hyt
  have h3 : Tendsto (fun n : ℕ => (φ ((n : ℝ) + 1) - φ n) ^ 2) atTop (𝓝 ((l - l) ^ 2)) :=
    ((hl.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).sub
      (hl.comp tendsto_natCast_atTop_atTop)).pow 2
  have h4 : (fun x => ψ x ^ 2) ∘ y = fun n : ℕ => (φ ((n : ℝ) + 1) - φ n) ^ 2 := by
    ext n; simp [hy']
  rw [h4] at h2
  simpa using tendsto_nhds_unique h2 h3

lemma profile_iff {φ ψ : ℝ → ℝ} (hp : 4 ≤ p) (h1 : ∀ x, HasDerivAt φ (ψ x) x)
    (h2 : ∀ x, HasDerivAt ψ (-g ω c b p (φ x)) x) (hpos : ∀ x, 0 < φ x)
    (ht : Tendsto φ atTop (𝓝 0)) (hb : Tendsto φ atBot (𝓝 0)) : IsProfile ω c b p φ := by
  have e1 : deriv φ = ψ := funext fun x => (h1 x).deriv
  have e2 : deriv ψ = fun x => -g ω c b p (φ x) := funext fun x => (h2 x).deriv
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  refine ⟨?_, fun x => ?_, ht, hb⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun x => (h1 x).differentiableAt, by simp, ?_⟩
    rw [e1, contDiff_one_iff_deriv, e2]
    exact ⟨fun x => (h2 x).differentiableAt, ((g_smooth hp).continuous.comp hφc).neg⟩
  · rw [e1, e2, abs_of_pos (hpos x)]
    unfold g; ring

lemma profile_data {χ : ℝ → ℝ} (h : IsProfile ω c b p χ) (hpos : ∀ x, 0 < χ x) :
    (∀ x, HasDerivAt χ (deriv χ x) x) ∧ ∀ x, HasDerivAt (deriv χ) (-g ω c b p (χ x)) x := by
  obtain ⟨hs, heq, -, -⟩ := h
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hs
  refine ⟨fun x => (hs.1 x).hasDerivAt, fun x => ?_⟩
  have h1 := ((contDiff_one_iff_deriv.1 hs.2.2).1 x).hasDerivAt
  have h2 := heq x
  rw [abs_of_pos (hpos x)] at h2
  exact h1.congr_deriv (by unfold g; linarith)

lemma energy {χ ξ : ℝ → ℝ} (hp : 4 ≤ p) (h1 : ∀ x, HasDerivAt χ (ξ x) x)
    (h2 : ∀ x, HasDerivAt ξ (-g ω c b p (χ x)) x) (hpos : ∀ x, 0 < χ x) (ht : Tendsto χ atTop (𝓝 0)) (x : ℝ) :
    ξ x ^ 2 = -(χ x ^ 2 * H ω c b p (χ x)) := by
  have hd : ∀ x, HasDerivAt (fun x => ξ x ^ 2 + 2 * (χ x ^ 2 * H ω c b p (χ x) / 2)) 0 x := fun x => by
    have := ((h2 x).pow 2).add (((G_deriv (ω := ω) (c := c) (b := b) hp (hpos x).le).comp x (h1 x)).const_mul 2)
    exact this.congr_deriv (by push_cast; ring)
  have hc : ∀ y, ξ y ^ 2 = (ξ x ^ 2 + χ x ^ 2 * H ω c b p (χ x)) - χ y ^ 2 * H ω c b p (χ y) := fun y => by
    have : ξ x ^ 2 + 2 * (χ x ^ 2 * H ω c b p (χ x) / 2) = ξ y ^ 2 + 2 * (χ y ^ 2 * H ω c b p (χ y) / 2) :=
      is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x y
    linarith
  have hl : Tendsto (fun y => ξ y ^ 2) atTop (𝓝 ((ξ x ^ 2 + χ x ^ 2 * H ω c b p (χ x)) - 0 ^ 2 * H ω c b p 0)) := by
    rw [show (fun y => ξ y ^ 2) = _ from funext hc]
    exact tendsto_const_nhds.sub ((ht.pow 2).mul ((H_cont hp).continuousAt.tendsto.comp ht))
  have := lim_zero h1 ht hl
  linarith

end SolProf

open SolProf in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_28850_c2.main := by
  intro ω c b p hb hp hadm
  have ha' : 0 < ω - c ^ 2 / 4 ∨ (ω - c ^ 2 / 4 = 0 ∧ 0 < c) := by
    rcases hadm with h | ⟨h, h'⟩
    · left; linarith
    · right; exact ⟨by linarith, h'⟩
  have ha : 0 ≤ ω - c ^ 2 / 4 := by rcases ha' with h | h <;> linarith
  obtain ⟨k, hk, hH⟩ := H_exists hb hp ha'
  obtain ⟨φ, ψ, hφ0, hψ0, h1, h2, hpos, hle, hE⟩ := exist hb hp ha hk hH
  have hmem : ∀ x, φ x ∈ Icc 0 k := fun x => ⟨(hpos x).le, hle x⟩
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  have hz : ∀ x, ψ x = 0 → φ x = k := fun x hx => by
    have := hE x
    rw [hx] at this
    have h3 : φ x ^ 2 * H ω c b p (φ x) = 0 := by linarith
    exact H_eq hb hp ha hk hH (hpos x) ((mul_eq_zero.1 h3).resolve_left (pow_ne_zero 2 (hpos x).ne'))
  have heven : ∀ x, φ (-x) = φ x := by
    refine sys_uniq hp hk (φ := fun x => φ (-x)) (ψ := fun x => -ψ (-x)) (fun x => ?_) (fun x => ?_)
      (fun x => hmem _) h1 h2 hmem (by simp) (by simp [hψ0])
    · exact refl_deriv (h1 (-x))
    · exact (refl_deriv (h2 (-x))).neg.congr_deriv (neg_neg _)
  have hne : ∀ x, 0 < x → ψ x ≠ 0 := by
    intro x hx h0
    obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hx.le) hφc.continuousOn
    have hyk : φ y = k := by
      rcases hy.1.eq_or_lt with h | h
      · rw [← h]; exact hφ0
      · rcases hy.2.eq_or_lt with h' | h'
        · rw [h']; exact hz x h0
        · exact hz y ((hmin.isLocalMin (Icc_mem_nhds h h')).hasDerivAt_eq_zero (h1 y))
    have hconst : ∀ s ∈ Icc 0 x, φ s = k := fun s hs => le_antisymm (hle s) (hyk ▸ hmin hs)
    have hψz : ∀ s ∈ Ioo 0 x, ψ s = 0 := fun s hs => by
      have : φ =ᶠ[𝓝 s] fun _ => k := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu using hconst u (Ioo_subset_Icc_self hu)
      exact (h1 s).unique ((hasDerivAt_const s k).congr_of_eventuallyEq this)
    have hmid : x / 2 ∈ Ioo 0 x := ⟨by linarith, by linarith⟩
    have : ψ =ᶠ[𝓝 (x / 2)] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with u hu using hψz u hu
    have h3 := (h2 (x / 2)).unique ((hasDerivAt_const (x / 2) (0 : ℝ)).congr_of_eventuallyEq this)
    rw [hconst _ (Ioo_subset_Icc_self hmid)] at h3
    have := g_pos hb hp ha hk hH
    linarith
  have hneg : ∀ x, 0 < x → ψ x < 0 := by
    intro x hx
    by_contra h
    have hx' : 0 < ψ x := lt_of_le_of_ne (not_lt.1 h) (hne x hx).symm
    have hall : ∀ y, 0 < y → 0 < ψ y := fun y hy => by
      by_contra h3
      obtain ⟨z, hz0, hz1⟩ := isPreconnected_Ioi.intermediate_value (mem_Ioi.2 hy) (mem_Ioi.2 hx)
        hψc.continuousOn ⟨not_lt.1 h3, hx'.le⟩
      exact hne z hz0 hz1
    have := strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) hφc.continuousOn (fun y hy => by
      rw [interior_Ici] at hy; rw [(h1 y).deriv]; exact hall y hy)
    have := this (self_mem_Ici) (mem_Ici.2 hx.le) hx
    rw [hφ0] at this
    exact absurd (hle x) (not_le.2 this)
  have hanti : StrictAntiOn φ (Ici 0) := strictAntiOn_of_deriv_neg (convex_Ici (0 : ℝ)) hφc.continuousOn
    (fun y hy => by rw [interior_Ici] at hy; rw [(h1 y).deriv]; exact hneg y hy)
  have htop : Tendsto φ atTop (𝓝 0) := by
    have hm : Antitone fun x => φ (max 0 x) := fun x y hxy =>
      hanti.antitoneOn (mem_Ici.2 (le_max_left _ _)) (mem_Ici.2 (le_max_left _ _)) (max_le_max le_rfl hxy)
    have hbd : BddBelow (range fun x => φ (max 0 x)) := ⟨0, by rintro _ ⟨x, rfl⟩; exact (hpos _).le⟩
    have hl := tendsto_atTop_ciInf hm hbd
    set l := ⨅ x, φ (max 0 x)
    have hlim : Tendsto φ atTop (𝓝 l) := hl.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [max_eq_right hx])
    have hl0 : 0 ≤ l := le_ciInf fun x => (hpos _).le
    have hlk : l < k := by
      have : l ≤ φ (max 0 1) := ciInf_le hbd 1
      have h3 := hanti (self_mem_Ici) (mem_Ici.2 zero_le_one) zero_lt_one
      rw [max_eq_right zero_le_one] at this
      linarith
    have h3 : Tendsto (fun x => ψ x ^ 2) atTop (𝓝 (-(l ^ 2 * H ω c b p l))) := by
      simp_rw [hE]
      exact ((hlim.pow 2).mul ((H_cont hp).continuousAt.tendsto.comp hlim)).neg
    have h4 := lim_zero h1 hlim h3
    rcases hl0.eq_or_lt with h5 | h5
    · rwa [← h5] at hlim
    · have : l ^ 2 * H ω c b p l = 0 := by linarith
      have := H_eq hb hp ha hk hH h5 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 h5.ne'))
      linarith
  have hbot : Tendsto φ atBot (𝓝 0) := by
    have := htop.comp tendsto_neg_atBot_atTop
    refine this.congr fun x => heven x
  have key : ∀ χ, IsProfile ω c b p χ → (∀ x, 0 < χ x) → ∀ x₀, deriv χ x₀ = 0 → ∀ x, χ x = φ (x - x₀) := by
    intro χ hχ hχp x₀ hx₀ x
    obtain ⟨e1, e2⟩ := profile_data hχ hχp
    have hEχ := energy hp e1 e2 hχp hχ.2.2.1
    have hHle : ∀ y, H ω c b p (χ y) ≤ 0 := fun y => by
      by_contra h
      have := mul_pos (pow_pos (hχp y) 2) (not_le.1 h)
      have := hEχ y
      have := sq_nonneg (deriv χ y)
      linarith
    have h0 : χ x₀ = k := by
      have := hEχ x₀
      rw [hx₀] at this
      have h3 : χ x₀ ^ 2 * H ω c b p (χ x₀) = 0 := by linarith
      exact H_eq hb hp ha hk hH (hχp x₀) ((mul_eq_zero.1 h3).resolve_left (pow_ne_zero 2 (hχp x₀).ne'))
    have := sys_uniq hp hk (φ := fun s => χ (s + x₀)) (ψ := fun s => deriv χ (s + x₀))
      (fun s => (e1 (s + x₀)).comp_add_const s x₀) (fun s => (e2 (s + x₀)).comp_add_const s x₀)
      (fun s => ⟨(hχp _).le, H_le hb hp ha hk hH (hHle _)⟩) h1 h2 hmem (by simp [h0, hφ0]) (by simp [hx₀, hψ0])
      (x - x₀)
    simpa using this
  refine ⟨k, φ, hk, hH, fun t ht h => H_eq hb hp ha hk hH ht h, profile_iff hp h1 h2 hpos htop hbot, hpos, heven,
    hanti, hφ0, fun x => by rw [(h1 x).deriv]; exact hE x, fun χ hχ hχp => ?_, fun χ hχ hχp hev => ?_⟩
  · have hχc : Continuous χ := hχ.1.continuous
    obtain ⟨x₀, hx₀⟩ := hχc.exists_forall_ge' 0 (by
      rw [cocompact_eq_atBot_atTop, eventually_sup]
      exact ⟨(hχ.2.2.2.eventually_lt_const (hχp 0)).mono fun _ h => h.le,
        (hχ.2.2.1.eventually_lt_const (hχp 0)).mono fun _ h => h.le⟩)
    exact ⟨x₀, key χ hχ hχp x₀ (IsLocalMax.deriv_eq_zero (Eventually.of_forall hx₀))⟩
  · have h3 : deriv χ 0 = 0 := by
      have e1 := (profile_data hχ hχp).1 0
      have e2 : HasDerivAt (fun x => χ (-x)) (-deriv χ 0) 0 := by
        have e1' : HasDerivAt χ (deriv χ 0) (-0) := by simpa using e1
        exact refl_deriv e1'
      have e3 : (fun x => χ (-x)) = χ := funext hev
      rw [e3] at e2
      have := e1.unique e2
      linarith
    funext x
    simpa using key χ hχ hχp 0 h3 x
