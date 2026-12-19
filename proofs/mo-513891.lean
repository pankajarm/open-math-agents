import OMAStatements.S_mo_513891
import Mathlib

/-!
Hopf's Umlaufsatz argument.  The tangent field is a real nonvanishing multiple of the
velocity, so it has the same degree as the velocity.  The degree of the velocity is
computed with Hopf's secant map on the triangle `0 ≤ a ≤ b ≤ 1`, based at a point of
minimal real part, written without normalisation as `G (a, b)` below.
-/

namespace OMA.S_mo_513891.Pf

open Complex

theorem liftR2 (f : ℝ × ℝ → ℂ) (hf : Continuous f) (h0 : ∀ p, f p ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ ∀ p, Complex.exp (L p) = f p := by
  have hU : IsSimplyConnected (Set.univ : Set (ℝ × ℝ)) := by
    have : ContractibleSpace (Set.univ : Set (ℝ × ℝ)) :=
      (convex_univ : Convex ℝ (Set.univ : Set (ℝ × ℝ))).contractibleSpace Set.univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hLc, hL⟩ := Complex.exists_continuousOn_eqOn_exp_comp hU isOpen_univ
    hf.continuousOn (by rintro ⟨p, -, hp⟩; exact h0 p hp)
  exact ⟨L, continuousOn_univ.mp hLc, fun p => hL (Set.mem_univ p)⟩

theorem liftR (f : ℝ → ℂ) (hf : Continuous f) (h0 : ∀ p, f p ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ ∀ p, Complex.exp (L p) = f p := by
  have hU : IsSimplyConnected (Set.univ : Set ℝ) := by
    have : ContractibleSpace (Set.univ : Set ℝ) :=
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).contractibleSpace Set.univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hLc, hL⟩ := Complex.exists_continuousOn_eqOn_exp_comp hU isOpen_univ
    hf.continuousOn (by rintro ⟨p, -, hp⟩; exact h0 p hp)
  exact ⟨L, continuousOn_univ.mp hLc, fun p => hL (Set.mem_univ p)⟩

/-- A continuous function with values in `2 π i ℤ` is constant. -/
theorem uniq (h : ℝ → ℂ) (hc : Continuous h) (h1 : ∀ t, Complex.exp (h t) = 1) (a b : ℝ) :
    h a = h b := by
  have hn : ∀ t, ∃ n : ℤ, h t = n * (2 * Real.pi * I) := fun t =>
    Complex.exp_eq_one_iff.mp (h1 t)
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun t => (h t).im / (2 * Real.pi) := ⟨_, rfl⟩
  have hπ : (0:ℝ) < 2 * Real.pi := by positivity
  have hun : ∀ t (n : ℤ), h t = n * (2 * Real.pi * I) → u t = n := by
    intro t n hnt
    rw [hu]
    simp only [hnt]
    simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat]
    field_simp
    ring
  have huc : Continuous u := by
    rw [hu]; exact (Complex.continuous_im.comp hc).div_const _
  have key : ∀ x y : ℝ, ¬ u x < u y := by
    intro x y hxy
    obtain ⟨nx, hnx⟩ := hn x
    obtain ⟨ny, hny⟩ := hn y
    have ex := hun x nx hnx
    have ey := hun y ny hny
    rw [ex, ey] at hxy
    have hlt : nx < ny := by exact_mod_cast hxy
    have hle : ((nx + 1 : ℤ) : ℝ) ≤ ny := by exact_mod_cast hlt
    push_cast at hle
    have hmem : (nx : ℝ) + 1 / 2 ∈ Set.range u :=
      (isPreconnected_range huc).Icc_subset ⟨x, ex⟩ ⟨y, ey⟩ ⟨by linarith, by linarith⟩
    obtain ⟨t, ht⟩ := hmem
    obtain ⟨nt, hnt⟩ := hn t
    rw [hun t nt hnt] at ht
    have h2 : ((2 * nt : ℤ) : ℝ) = ((2 * nx + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h3 : (2 * nt : ℤ) = 2 * nx + 1 := by exact_mod_cast h2
    omega
  obtain ⟨na, hna⟩ := hn a
  obtain ⟨nb, hnb⟩ := hn b
  have e : u a = u b := le_antisymm (not_lt.mp (key b a)) (not_lt.mp (key a b))
  rw [hun a na hna, hun b nb hnb] at e
  have : na = nb := by exact_mod_cast e
  rw [hna, hnb, this]

theorem uniq2 (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, Complex.exp (f t) = Complex.exp (g t)) (a b : ℝ) :
    f a - g a = f b - g b :=
  uniq (fun t => f t - g t) (hf.sub hg) (fun t => by
    rw [Complex.exp_sub, h t, div_self (Complex.exp_ne_zero _)]) a b

theorem fract_eq (γ : ℝ → ℂ) (hperiod : Function.Periodic γ 1) (x : ℝ) :
    γ (Int.fract x) = γ x := by
  rw [← Int.self_sub_floor]
  simpa using hperiod.sub_int_mul_eq (x := x) ⌊x⌋

theorem inj_shift (γ : ℝ → ℂ) (hperiod : Function.Periodic γ 1)
    (hinj : Set.InjOn γ (Set.Ico 0 1))
    (a b : ℝ) (h0 : 0 < b - a) (h1 : b - a < 1) : γ b ≠ γ a := by
  intro hab
  have hmem : ∀ x, Int.fract x ∈ Set.Ico (0:ℝ) 1 := fun x =>
    ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have := hinj (hmem b) (hmem a) (by rw [fract_eq γ hperiod, fract_eq γ hperiod]; exact hab)
  rw [← Int.self_sub_floor, ← Int.self_sub_floor] at this
  have e : b - a = ((⌊b⌋ - ⌊a⌋ : ℤ) : ℝ) := by push_cast; linarith
  rw [e] at h0 h1
  have h0' : 0 < ⌊b⌋ - ⌊a⌋ := by exact_mod_cast h0
  have h1' : ⌊b⌋ - ⌊a⌋ < 1 := by exact_mod_cast h1
  omega

/-- Hopf's computation, based at the parameter `0` of minimal real part. -/
theorem hopf (g g' : ℝ → ℂ) (hd : ∀ t, HasDerivAt g (g' t) t) (hc : Continuous g')
    (hper : ∀ t, g (t + 1) = g t) (hper' : ∀ t, g' (t + 1) = g' t) (hne : ∀ t, g' t ≠ 0)
    (hinj : ∀ a b : ℝ, 0 < b - a → b - a < 1 → g b ≠ g a)
    (hmin : ∀ t, (g 0).re ≤ (g t).re)
    (L0 : ℝ → ℂ) (hL0c : Continuous L0) (hL0 : ∀ t, Complex.exp (L0 t) = g' t) :
    (L0 1 - L0 0).im = 2 * Real.pi * ((if (g' 0).im < 0 then 1 else -1 : ℤ) : ℝ) := by
  have h1' : g' 1 = g' 0 := by simpa using hper' 0
  have h10 : g 1 = g 0 := by simpa using hper 0
  -- averaged derivative along the chord
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ → ℂ,
      D = fun p => ∫ x in (0:ℝ)..1, g' (p.1 + x * (p.2 - p.1)) := ⟨_, rfl⟩
  have hDc : Continuous D := by
    rw [hD]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (x : ℝ) => g' (p.1 + x * (p.2 - p.1)))
    show Continuous (fun q : (ℝ × ℝ) × ℝ => g' (q.1.1 + q.2 * (q.1.2 - q.1.1)))
    exact hc.comp (by fun_prop)
  have hDid : ∀ a b : ℝ, ((b - a : ℝ) : ℂ) * D (a, b) = g b - g a := by
    intro a b
    rw [hD]
    show ((b - a : ℝ) : ℂ) * ∫ x in (0:ℝ)..1, g' (a + x * (b - a)) = g b - g a
    rw [← intervalIntegral.integral_const_mul]
    have hcont : Continuous (fun x : ℝ => ((b - a : ℝ) : ℂ) * g' (a + x * (b - a))) :=
      continuous_const.mul (hc.comp (by fun_prop))
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun x => g (a + x * (b - a)))
      (f' := fun x => ((b - a : ℝ) : ℂ) * g' (a + x * (b - a)))
      (fun x _ => by
        have hh : HasDerivAt (fun x : ℝ => a + x * (b - a)) (b - a) x := by
          simpa using ((hasDerivAt_id x).mul_const (b - a)).const_add a
        have := (hd (a + x * (b - a))).scomp x hh
        simpa [Function.comp_def, Complex.real_smul] using this)
      (hcont.intervalIntegrable 0 1)
    rw [this]
    simp
  have hDdiag : ∀ a, D (a, a) = g' a := by
    intro a; rw [hD]; simp
  -- Hopf's secant map, without normalisation
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ℂ, G = fun p =>
      ((1 - (p.2 - p.1) : ℝ) : ℂ) * D p - ((p.2 - p.1 : ℝ) : ℂ) * D (p.1 + 1, p.2) :=
    ⟨_, rfl⟩
  have hGc : Continuous G := by
    rw [hG]
    have : Continuous (fun p : ℝ × ℝ => D (p.1 + 1, p.2)) := hDc.comp (by fun_prop)
    fun_prop
  have hGdiag : ∀ a, G (a, a) = g' a := by
    intro a; rw [hG]; simp [hDdiag]
  have hG01 : G (0, 1) = -g' 0 := by
    rw [hG]; simp [hDdiag, h1']
  have hGmid : ∀ a b : ℝ, 0 < b - a → b - a < 1 →
      ∃ κ : ℝ, 0 < κ ∧ G (a, b) = (κ : ℂ) * (g b - g a) := by
    intro a b h0 h1
    refine ⟨(1 - (b - a)) / (b - a) + (b - a) / (1 - (b - a)),
      add_pos (div_pos (by linarith) h0) (div_pos h0 (by linarith)), ?_⟩
    have e1 := hDid a b
    have e2 := hDid (a + 1) b
    rw [hper a] at e2
    have e2' : (((b - a : ℝ) : ℂ) - 1) * D (a + 1, b) = g b - g a := by
      rw [← e2]; push_cast; ring
    rw [hG]
    show ((1 - (b - a) : ℝ) : ℂ) * D (a, b) - ((b - a : ℝ) : ℂ) * D (a + 1, b) =
      (((1 - (b - a)) / (b - a) + (b - a) / (1 - (b - a)) : ℝ) : ℂ) * (g b - g a)
    generalize D (a, b) = D1 at e1 ⊢
    generalize D (a + 1, b) = D2 at e2' ⊢
    generalize g b - g a = Δ at e1 e2' ⊢
    generalize b - a = w at h0 h1 e1 e2' ⊢
    have hw0 : (w : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have hw1 : (1 - (w : ℂ)) ≠ 0 := by
      have : (1 - w : ℝ) ≠ 0 := by linarith
      exact_mod_cast this
    push_cast
    rw [div_add_div _ _ hw0 hw1, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hw0 hw1)]
    linear_combination (1 - (w : ℂ)) ^ 2 * e1 + (w : ℂ) ^ 2 * e2'
  have hGT : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → G (a, b) ≠ 0 := by
    intro a b ha hab hb
    rcases eq_or_lt_of_le hab with h | h
    · subst h; rw [hGdiag]; exact hne _
    · by_cases h1 : b - a < 1
      · obtain ⟨κ, hκ, e⟩ := hGmid a b (by linarith) h1
        rw [e]
        exact mul_ne_zero (by exact_mod_cast hκ.ne') (sub_ne_zero.mpr (hinj a b (by linarith) h1))
      · have ha0 : a = 0 := by linarith
        have hb1 : b = 1 := by linarith
        subst ha0; subst hb1
        rw [hG01]; exact neg_ne_zero.mpr (hne 0)
  -- retraction of the plane onto the triangle
  obtain ⟨cl, hcl⟩ : ∃ cl : ℝ → ℝ, cl = fun x => max 0 (min x 1) := ⟨_, rfl⟩
  have hclc : Continuous cl := by rw [hcl]; fun_prop
  have hcl0 : ∀ x, 0 ≤ cl x := by intro x; rw [hcl]; exact le_max_left _ _
  have hcl1 : ∀ x, cl x ≤ 1 := by
    intro x; rw [hcl]; exact max_le zero_le_one (min_le_right _ _)
  have hclid : ∀ x, 0 ≤ x → x ≤ 1 → cl x = x := by
    intro x h0 h1; rw [hcl]; simp [h0, h1]
  have hcl1' : cl 1 = 1 := hclid 1 zero_le_one le_rfl
  have hcl0' : cl 0 = 0 := hclid 0 le_rfl zero_le_one
  obtain ⟨K, hK⟩ : ∃ K : ℝ × ℝ → ℂ, K = fun p => G (min (cl p.1) (cl p.2), cl p.2) :=
    ⟨_, rfl⟩
  have hKc : Continuous K := by
    rw [hK]
    have h1 : Continuous (fun p : ℝ × ℝ => cl p.1) := hclc.comp continuous_fst
    have h2 : Continuous (fun p : ℝ × ℝ => cl p.2) := hclc.comp continuous_snd
    exact hGc.comp ((h1.min h2).prodMk h2)
  have hKne : ∀ p, K p ≠ 0 := by
    intro p; rw [hK]
    exact hGT _ _ (le_min (hcl0 _) (hcl0 _)) (min_le_right _ _) (hcl1 _)
  obtain ⟨Θ, hΘc, hΘ⟩ := liftR2 K hKc hKne
  -- diagonal
  have hKdiag : ∀ t, K (t, t) = g' (cl t) := by
    intro t; rw [hK]; simp only [min_self]; exact hGdiag _
  have e_diag : L0 (cl 1) - Θ (1, 1) = L0 (cl 0) - Θ (0, 0) :=
    uniq2 (fun t => L0 (cl t)) (fun t => Θ (t, t)) (hL0c.comp hclc)
      (hΘc.comp (continuous_id.prodMk continuous_id)) (fun t => by
        show Complex.exp (L0 (cl t)) = Complex.exp (Θ (t, t))
        rw [hL0, hΘ, hKdiag]) 1 0
  -- the point of minimal real part
  have hy : (g' 0).re = 0 := by
    have hloc : IsLocalMin (fun t => (g t).re) 0 := Filter.Eventually.of_forall hmin
    have hder : HasDerivAt (fun t => (g t).re) (g' 0).re 0 := by
      have := (Complex.reCLM.hasFDerivAt (x := g 0)).comp_hasDerivAt (0:ℝ) (hd 0)
      simpa [Function.comp_def] using this
    exact hloc.hasDerivAt_eq_zero hder
  -- first edge: from `(0,0)` to `(0,1)`
  have hRe1 : ∀ v, 0 ≤ v → v ≤ 1 → 0 ≤ (G (0, v)).re := by
    intro v h0 h1
    rcases eq_or_lt_of_le h0 with h | h
    · subst h; simp [hGdiag, hy]
    · rcases eq_or_lt_of_le h1 with h' | h'
      · subst h'; simp [hG01, hy]
      · obtain ⟨κ, hκ, e⟩ := hGmid 0 v (by linarith) (by linarith)
        rw [e, Complex.re_ofReal_mul, Complex.sub_re]
        exact mul_nonneg hκ.le (sub_nonneg.mpr (hmin v))
  have hK0 : ∀ t, K (0, t) = G (0, cl t) := by
    intro t; rw [hK]
    show G (min (cl 0) (cl t), cl t) = G (0, cl t)
    rw [hcl0', min_eq_left (hcl0 t)]
  have hslit1 : ∀ t, K (0, t) ∈ Complex.slitPlane := by
    intro t
    rw [hK0]
    have hre := hRe1 (cl t) (hcl0 t) (hcl1 t)
    have hne' := hGT 0 (cl t) le_rfl (hcl0 t) (hcl1 t)
    rw [Complex.mem_slitPlane_iff]
    rcases eq_or_lt_of_le hre with h | h
    · right; intro him; apply hne'; apply Complex.ext
      · simp [← h]
      · simp [him]
    · left; exact h
  have hc1 : Continuous (fun t : ℝ => K (0, t)) :=
    hKc.comp (continuous_const.prodMk continuous_id)
  have e1 : Θ (0, 1) - Complex.log (K (0, 1)) = Θ (0, 0) - Complex.log (K (0, 0)) :=
    uniq2 (fun t => Θ (0, t)) (fun t => Complex.log (K (0, t)))
      (hΘc.comp (continuous_const.prodMk continuous_id)) (hc1.clog hslit1) (fun t => by
        show Complex.exp (Θ (0, t)) = Complex.exp (Complex.log (K (0, t)))
        rw [hΘ, Complex.exp_log (hKne _)]) 1 0
  -- second edge: from `(0,1)` to `(1,1)`
  have hRe2 : ∀ a, 0 ≤ a → a ≤ 1 → (G (a, 1)).re ≤ 0 := by
    intro a h0 h1
    rcases eq_or_lt_of_le h1 with h | h
    · subst h; rw [hGdiag, h1', hy]
    · rcases eq_or_lt_of_le h0 with h' | h'
      · subst h'; simp [hG01, hy]
      · obtain ⟨κ, hκ, e⟩ := hGmid a 1 (by linarith) (by linarith)
        rw [e, Complex.re_ofReal_mul, Complex.sub_re, h10]
        exact mul_nonpos_of_nonneg_of_nonpos hκ.le (by linarith [hmin a])
  have hK1 : ∀ t, K (t, 1) = G (cl t, 1) := by
    intro t; rw [hK]
    show G (min (cl t) (cl 1), cl 1) = G (cl t, 1)
    rw [hcl1', min_eq_left (hcl1 t)]
  have hslit2 : ∀ t, -K (t, 1) ∈ Complex.slitPlane := by
    intro t
    rw [hK1]
    have hre := hRe2 (cl t) (hcl0 t) (hcl1 t)
    have hne' := hGT (cl t) 1 (hcl0 t) (hcl1 t) le_rfl
    rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im]
    rcases eq_or_lt_of_le hre with h | h
    · right; intro him; apply hne'; apply Complex.ext
      · simp [h]
      · simpa using him
    · left; linarith
  have hc2 : Continuous (fun t : ℝ => -K (t, 1)) :=
    (hKc.comp (continuous_id.prodMk continuous_const)).neg
  have e2 : Θ (1, 1) - (Complex.log (-K (1, 1)) + Real.pi * I) =
      Θ (0, 1) - (Complex.log (-K (0, 1)) + Real.pi * I) :=
    uniq2 (fun t => Θ (t, 1)) (fun t => Complex.log (-K (t, 1)) + Real.pi * I)
      (hΘc.comp (continuous_id.prodMk continuous_const))
      ((hc2.clog hslit2).add continuous_const) (fun t => by
        show Complex.exp (Θ (t, 1)) = Complex.exp (Complex.log (-K (t, 1)) + Real.pi * I)
        rw [hΘ, Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr (hKne _)),
          Complex.exp_pi_mul_I]
        ring) 1 0
  -- assemble
  have k11 : K (1, 1) = g' 0 := by rw [hKdiag, hcl1', h1']
  have k00 : K (0, 0) = g' 0 := by rw [hKdiag, hcl0']
  have k01 : K (0, 1) = -g' 0 := by rw [hK0, hcl1', hG01]
  rw [hcl1', hcl0'] at e_diag
  rw [k11, k01, neg_neg] at e2
  rw [k01, k00] at e1
  have hL : L0 1 - L0 0 = 2 * (Complex.log (-g' 0) - Complex.log (g' 0)) := by
    linear_combination e_diag + e1 + e2
  rw [hL]
  have hy0 : (g' 0).im ≠ 0 := by
    intro h; apply hne 0; apply Complex.ext
    · simp [hy]
    · simp [h]
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = (g' 0).im := ⟨_, rfl⟩
  have hgI : g' 0 = (y : ℂ) * I := by
    apply Complex.ext
    · simp [hy]
    · simp [hydef]
  rw [← hydef] at hy0
  have him : (2 * (Complex.log (-g' 0) - Complex.log (g' 0))).im =
      2 * (Complex.arg (-g' 0) - Complex.arg (g' 0)) := by
    simp [Complex.log_im]
  rw [him]
  rcases lt_or_gt_of_ne hy0 with hneg | hpos
  · have hc : (g' 0).im < 0 := by rw [← hydef]; exact hneg
    rw [if_pos hc]
    have a1 : Complex.arg (g' 0) = -(Real.pi / 2) := by
      rw [hgI, show ((y : ℂ) * I) = ((-y : ℝ) : ℂ) * (-I) by push_cast; ring,
        Complex.arg_real_mul _ (by linarith), Complex.arg_neg_I]
    have a2 : Complex.arg (-g' 0) = Real.pi / 2 := by
      rw [hgI, show -((y : ℂ) * I) = ((-y : ℝ) : ℂ) * I by push_cast; ring,
        Complex.arg_real_mul _ (by linarith), Complex.arg_I]
    rw [a1, a2]; push_cast; ring
  · have hc : ¬ (g' 0).im < 0 := by rw [← hydef]; exact not_lt.mpr hpos.le
    rw [if_neg hc]
    have a1 : Complex.arg (g' 0) = Real.pi / 2 := by
      rw [hgI, Complex.arg_real_mul _ hpos, Complex.arg_I]
    have a2 : Complex.arg (-g' 0) = -(Real.pi / 2) := by
      rw [hgI, show -((y : ℂ) * I) = ((y : ℝ) : ℂ) * (-I) by ring,
        Complex.arg_real_mul _ hpos, Complex.arg_neg_I]
    rw [a1, a2]; push_cast; ring

end OMA.S_mo_513891.Pf

theorem OMA.solution : type_of% @OMA.S_mo_513891.main := by
  intro c r hr φ hφ hregular γ hγ hperiod hinj hvelocity hlevel
  have hγd : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    ((hγ.differentiable one_ne_zero) t).hasDerivAt
  have hγ'c : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hγ'per : ∀ t, deriv γ (t + 1) = deriv γ t := by
    intro t
    have h1 : (fun x => γ (x + 1)) = γ := funext hperiod
    rw [← deriv_comp_add_const, h1]
  have hmem : ∀ t, γ t ∈ {z ∈ Metric.ball c r | φ z = 0} := by
    intro t; rw [← hlevel]; exact Set.mem_range_self t
  have hball : ∀ t, γ t ∈ Metric.ball c r := fun t => (hmem t).1
  have hzero : ∀ t, φ (γ t) = 0 := fun t => (hmem t).2
  -- lift of the velocity
  obtain ⟨L0, hL0c, hL0⟩ := OMA.S_mo_513891.Pf.liftR (deriv γ) hγ'c hvelocity
  have hconst : ∀ t, L0 (t + 1) - L0 t = L0 (0 + 1) - L0 0 := by
    intro t
    exact OMA.S_mo_513891.Pf.uniq2 (fun t => L0 (t + 1)) L0 (hL0c.comp (by fun_prop)) hL0c
      (fun t => by
        show Complex.exp (L0 (t + 1)) = Complex.exp (L0 t)
        rw [hL0, hL0, hγ'per]) t 0
  -- Hopf at every point of minimal real part
  have hH : ∀ s, (∀ t, (γ s).re ≤ (γ t).re) →
      (L0 (s + 1) - L0 s).im =
        2 * Real.pi * ((if (deriv γ s).im < 0 then 1 else -1 : ℤ) : ℝ) := by
    intro s hs
    have := OMA.S_mo_513891.Pf.hopf (fun t => γ (s + t)) (fun t => deriv γ (s + t))
      (fun t => HasDerivAt.comp_const_add s t (hγd (s + t)))
      (hγ'c.comp (by fun_prop))
      (fun t => by show γ (s + (t + 1)) = γ (s + t); rw [← add_assoc, hperiod])
      (fun t => by
        show deriv γ (s + (t + 1)) = deriv γ (s + t); rw [← add_assoc, hγ'per])
      (fun t => hvelocity _)
      (fun a b h0 h1 => OMA.S_mo_513891.Pf.inj_shift γ hperiod hinj (s + a) (s + b)
        (by linarith) (by linarith))
      (fun t => by simp only [add_zero]; exact hs _)
      (fun t => L0 (s + t)) (hL0c.comp (by fun_prop)) (fun t => hL0 _)
    simp only [add_zero] at this
    exact this
  -- a point of minimal real part
  obtain ⟨s0, hs0⟩ : ∃ s, ∀ t, (γ s).re ≤ (γ t).re := by
    obtain ⟨s, -, hsmin⟩ := (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1)).exists_isMinOn
      (Set.nonempty_Icc.mpr zero_le_one)
      ((Complex.continuous_re.comp hγ.continuous).continuousOn)
    refine ⟨s, fun t => ?_⟩
    have := isMinOn_iff.mp hsmin (Int.fract t)
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    simp only [Function.comp_apply] at this
    rwa [OMA.S_mo_513891.Pf.fract_eq γ hperiod] at this
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = if (deriv γ s0).im < 0 then 1 else -1 := ⟨_, rfl⟩
  have hdeg : ∀ t, (L0 (t + 1)).im - (L0 t).im = 2 * Real.pi * (n : ℝ) := by
    intro t
    rw [← Complex.sub_im, hconst t, ← hconst s0, hH s0 hs0, hn]
  -- the tangent field is a real multiple of the velocity
  have hφd : ∀ t, HasFDerivAt φ (fderiv ℝ φ (γ t)) (γ t) := fun t =>
    ((hφ.differentiableOn one_ne_zero).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hball t))).hasFDerivAt
  have hfc : Continuous (fun t => fderiv ℝ φ (γ t)) :=
    (hφ.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).comp_continuous
      hγ.continuous hball
  have hchain : ∀ t, fderiv ℝ φ (γ t) (deriv γ t) = 0 := by
    intro t
    have h1 := (hφd t).comp_hasDerivAt t (hγd t)
    have h2 : HasDerivAt (φ ∘ γ) 0 t := by
      have : φ ∘ γ = fun _ => (0:ℝ) := funext hzero
      rw [this]; exact hasDerivAt_const t 0
    exact h1.unique h2
  have hdec : ∀ (D : ℂ →L[ℝ] ℝ) (z : ℂ), D z = z.re * D 1 + z.im * D Complex.I := by
    intro D z
    conv_lhs => rw [← Complex.re_add_im z]
    rw [map_add, show (z.re : ℂ) = z.re • (1:ℂ) by simp,
      show (z.im : ℂ) * Complex.I = z.im • Complex.I by simp, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun t =>
      (fderiv ℝ φ (γ t) Complex.I * (deriv γ t).re - fderiv ℝ φ (γ t) 1 * (deriv γ t).im) /
        ((deriv γ t).re ^ 2 + (deriv γ t).im ^ 2) := ⟨_, rfl⟩
  have hN : ∀ t, (deriv γ t).re ^ 2 + (deriv γ t).im ^ 2 ≠ 0 := by
    intro t h
    apply hvelocity t
    have h1 : (deriv γ t).re = 0 := by nlinarith [sq_nonneg (deriv γ t).re, sq_nonneg (deriv γ t).im]
    have h2 : (deriv γ t).im = 0 := by nlinarith [sq_nonneg (deriv γ t).re, sq_nonneg (deriv γ t).im]
    apply Complex.ext
    · simp [h1]
    · simp [h2]
  have htf : ∀ t, OMA.S_mo_513891.tangentField φ (γ t) = (m t : ℂ) * deriv γ t := by
    intro t
    have hch := hchain t
    rw [hdec] at hch
    have hNt := hN t
    rw [hm]
    simp only [OMA.S_mo_513891.tangentField]
    generalize fderiv ℝ φ (γ t) Complex.I = p at hch ⊢
    generalize fderiv ℝ φ (γ t) 1 = q at hch ⊢
    generalize deriv γ t = z at hch hNt ⊢
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      field_simp
      linear_combination z.im * hch
    · simp only [Complex.sub_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      field_simp
      linear_combination (-z.re) * hch
  have htf0 : ∀ t, OMA.S_mo_513891.tangentField φ (γ t) ≠ 0 := by
    intro t h
    apply hregular (γ t) (hball t) (hzero t)
    simp only [OMA.S_mo_513891.tangentField] at h
    have hp : fderiv ℝ φ (γ t) Complex.I = 0 := by
      have := congrArg Complex.re h
      simpa using this
    have hq : fderiv ℝ φ (γ t) 1 = 0 := by
      have := congrArg Complex.im h
      simpa using this
    ext z
    rw [hdec, hp, hq]
    simp
  have hm0 : ∀ t, m t ≠ 0 := by
    intro t h
    apply htf0 t
    rw [htf t, h]
    simp
  have hmc : Continuous m := by
    rw [hm]
    have hp : Continuous (fun t => fderiv ℝ φ (γ t) Complex.I) :=
      hfc.clm_apply continuous_const
    have hq : Continuous (fun t => fderiv ℝ φ (γ t) 1) := hfc.clm_apply continuous_const
    have ha : Continuous (fun t => (deriv γ t).re) := Complex.continuous_re.comp hγ'c
    have hb : Continuous (fun t => (deriv γ t).im) := Complex.continuous_im.comp hγ'c
    exact ((hp.mul ha).sub (hq.mul hb)).div ((ha.pow 2).add (hb.pow 2)) hN
  have hsign : (∀ t, 0 < m t) ∨ (∀ t, m t < 0) := by
    have key : ∀ t1 t2, m t1 < 0 → 0 < m t2 → False := by
      intro t1 t2 h1 h2
      obtain ⟨t, ht⟩ := (isPreconnected_range hmc).Icc_subset ⟨t1, rfl⟩ ⟨t2, rfl⟩
        ⟨h1.le, h2.le⟩
      exact hm0 t ht
    rcases lt_or_gt_of_ne (hm0 0) with h | h
    · right; intro t
      rcases lt_or_gt_of_ne (hm0 t) with h' | h'
      · exact h'
      · exact (key 0 t h h').elim
    · left; intro t
      rcases lt_or_gt_of_ne (hm0 t) with h' | h'
      · exact (key t 0 h' h).elim
      · exact h'
  -- the lift of the tangent field
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℂ, L = fun t =>
      L0 t + ((Real.log |m t| : ℝ) : ℂ) + (if 0 < m 0 then 0 else (Real.pi : ℂ) * Complex.I) :=
    ⟨_, rfl⟩
  have hLc : Continuous L := by
    rw [hL]
    have : Continuous (fun t => Real.log |m t|) :=
      (hmc.abs).log (fun t => abs_ne_zero.mpr (hm0 t))
    exact (hL0c.add (Complex.continuous_ofReal.comp this)).add continuous_const
  refine ⟨n, ⟨L, hLc, fun t => ?_, fun t => ?_⟩, ?_, ?_⟩
  · show Complex.exp (L t) = OMA.S_mo_513891.tangentField φ (γ t)
    rw [htf t, hL]
    simp only
    rw [Complex.exp_add, Complex.exp_add, hL0, ← Complex.ofReal_exp,
      Real.exp_log (abs_pos.mpr (hm0 t))]
    rcases hsign with hpos | hneg
    · rw [if_pos (hpos 0), abs_of_pos (hpos t), Complex.exp_zero]
      ring
    · rw [if_neg (not_lt.mpr (hneg 0).le), abs_of_neg (hneg t), Complex.exp_pi_mul_I]
      push_cast
      ring
  · rw [hL]
    simp only [Complex.add_im, Complex.ofReal_im, add_zero]
    linarith [hdeg t]
  · rw [hn]; split_ifs <;> simp
  · intro s hs
    have h1 := hH s hs
    have h2 := hH s0 hs0
    rw [hconst s] at h1
    rw [hconst s0, h1] at h2
    have hπ : (2 * Real.pi) ≠ 0 := by positivity
    have h3 := mul_left_cancel₀ hπ h2
    rw [hn]
    exact_mod_cast h3.symm
