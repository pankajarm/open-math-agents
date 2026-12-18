import OMAStatements.S_mo_492623

namespace OMA.S_mo_492623

open Set Topology
open scoped unitInterval
noncomputable section
universe u

/-! ## Part 1: Markings, Conjugacy Orbit, and Finite Cover -/

private lemma glues_of_comp_homeomorph {B Y M N : Type u}
    [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace N]
    {i : B → Y} {r : B ≃ₜ B} {t : Y → N} (ht : Glues i r t) (f : N ≃ₜ M) :
    Glues i r (f ∘ t) := by
  refine ⟨f.isQuotientMap.comp ht.1, ht.2.1, ht.2.2.1, fun x y => ?_⟩
  simp only [Function.comp_apply, f.injective.eq_iff]
  exact ht.2.2.2 x y

private lemma homeomorph_of_same_fibers {Y M N : Type u}
    [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace N]
    {q : Y → M} {t : Y → N}
    (hq : IsQuotientMap q) (ht : IsQuotientMap t)
    (hfiber : ∀ x y, q x = q y ↔ t x = t y) :
    ∃ f : M ≃ₜ N, ∀ y, f (q y) = t y := by
  have hsurj_q : Function.Surjective q := hq.surjective
  have hsurj_t : Function.Surjective t := ht.surjective
  let fFun : M → N := fun m => t (Classical.choose (hsurj_q m))
  let gFun : N → M := fun n => q (Classical.choose (hsurj_t n))
  have hf_comp : ∀ y, fFun (q y) = t y := by
    intro y
    have hspec : q (Classical.choose (hsurj_q (q y))) = q y :=
      Classical.choose_spec (hsurj_q (q y))
    exact (hfiber _ _).mp hspec
  have hg_comp : ∀ y, gFun (t y) = q y := by
    intro y
    have hspec : t (Classical.choose (hsurj_t (t y))) = t y :=
      Classical.choose_spec (hsurj_t (t y))
    exact (hfiber _ _).mpr hspec
  have hfg : Function.LeftInverse gFun fFun := by
    intro m
    rcases hsurj_q m with ⟨y, rfl⟩
    rw [hf_comp, hg_comp]
  have hgf : Function.RightInverse gFun fFun := by
    intro n
    rcases hsurj_t n with ⟨y, rfl⟩
    rw [hg_comp, hf_comp]
  have hf_cont : Continuous fFun := by
    rw [hq.continuous_iff]
    have : fFun ∘ q = t := funext hf_comp
    rw [this]
    exact ht.continuous
  have hg_cont : Continuous gFun := by
    rw [ht.continuous_iff]
    have : gFun ∘ t = q := funext hg_comp
    rw [this]
    exact hq.continuous
  exact ⟨⟨⟨fFun, gFun, hfg, hgf⟩, hf_cont, hg_cont⟩, hf_comp⟩

private lemma glues_conj {B Y M : Type u}
    [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace M]
    {i : B → Y} {p : B ≃ₜ B} {q : Y → M} (hp : Glues i p q)
    {e : Y ≃ₜ Y} {a : B ≃ₜ B} (hea : ∀ b, e (i b) = i (a b)) :
    Glues i (a * p * a⁻¹) (q ∘ e.symm) := by
  have hea_symm : ∀ b, e.symm (i b) = i (a.symm b) := by
    intro b
    apply e.injective
    rw [e.apply_symm_apply, hea, a.apply_symm_apply]
  refine ⟨hp.1.comp e.symm.isQuotientMap, ?_, ?_, ?_⟩
  · intro b
    change a (p (a.symm (a (p (a.symm b))))) = b
    rw [a.symm_apply_apply, hp.2.1, a.apply_symm_apply]
  · intro b h
    change a (p (a.symm b)) = b at h
    have h' : p (a.symm b) = a.symm b := by
      apply a.injective
      rw [h, a.apply_symm_apply]
    exact hp.2.2.1 (a.symm b) h'
  · intro x y
    simp only [Function.comp_apply]
    rw [hp.2.2.2 (e.symm x) (e.symm y)]
    constructor
    · rintro (h | ⟨b, hx, hy⟩)
      · exact Or.inl (e.symm.injective h)
      · refine Or.inr ⟨a b, ?_, ?_⟩
        · have := congrArg e hx
          rw [e.apply_symm_apply, hea] at this
          exact this
        · have := congrArg e hy
          rw [e.apply_symm_apply, hea] at this
          change y = i (a (p (a.symm (a b))))
          rw [a.symm_apply_apply]
          exact this
    · rintro (rfl | ⟨b, rfl, rfl⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨a.symm b, hea_symm b, ?_⟩
        change e.symm (i (a (p (a.symm b)))) = i (p (a.symm b))
        rw [hea_symm, a.symm_apply_apply]

private lemma part1 :
    ∀ (B Y M : Type u) [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace M]
      (i : B → Y) (p : B ≃ₜ B) (q : Y → M),
      Function.Injective i → Glues i p q →
      (∀ (N : Type u) [TopologicalSpace N] (r : B ≃ₜ B) (t : Y → N),
        Glues i r t →
        ((∃ (f : M ≃ₜ N) (e : Y ≃ₜ Y) (a : B ≃ₜ B),
          (∀ b, e (i b) = i (a b)) ∧ ∀ y, f (q y) = t (e y)) ↔ r ∈ Markings i q)) ∧
      (∀ r, r ∈ Markings i q ↔ ∃ a : B ≃ₜ B, Extends i a ∧ r = a * p * a⁻¹) ∧
      (∀ (Γ : Type u) [Group Γ] (φ : (B ≃ₜ B) →* Γ),
        (φ '' Markings i q).Finite ↔ FiniteCover i p φ) := by
  intro B Y M _ _ _ i p q hi hp
  have hmark : ∀ r, r ∈ Markings i q ↔ ∃ a : B ≃ₜ B, Extends i a ∧ r = a * p * a⁻¹ := by
    intro r
    constructor
    · rintro ⟨e, a, hea, hr⟩
      refine ⟨a, ⟨e, hea⟩, ?_⟩
      have hconj := glues_conj hp hea
      ext b
      have hfib : (q ∘ e.symm) (i b) = (q ∘ e.symm) (i (r b)) :=
        (hr.2.2.2 (i b) (i (r b))).mpr (Or.inr ⟨b, rfl, rfl⟩)
      rcases (hconj.2.2.2 (i b) (i (r b))).mp hfib with heq | ⟨b', hb1, hb2⟩
      · exact absurd (hi heq).symm (hr.2.2.1 b)
      · have hb' : b = b' := hi hb1
        subst hb'
        exact hi hb2
    · rintro ⟨a, ⟨e, hea⟩, rfl⟩
      exact ⟨e, a, hea, glues_conj hp hea⟩
  refine ⟨?_, hmark, ?_⟩
  · intro N _ r t ht
    constructor
    · rintro ⟨f, e, a, hea, hfe⟩
      refine ⟨e, a, hea, ?_⟩
      have hcomp : q ∘ e.symm = f.symm ∘ t := by
        funext y
        simp only [Function.comp_apply]
        apply f.injective
        rw [f.apply_symm_apply, hfe, e.apply_symm_apply]
      rw [hcomp]
      exact glues_of_comp_homeomorph ht f.symm
    · rintro ⟨e, a, hea, hr⟩
      have hfib : ∀ x y, (q ∘ e.symm) x = (q ∘ e.symm) y ↔ t x = t y := fun x y =>
        (hr.2.2.2 x y).trans (ht.2.2.2 x y).symm
      rcases homeomorph_of_same_fibers hr.1 ht.1 hfib with ⟨f, hf⟩
      refine ⟨f, e, a, hea, fun y => ?_⟩
      have := hf (e y)
      simp only [Function.comp_apply, e.symm_apply_apply] at this
      exact this
  · intro Γ _ φ
    constructor
    · intro hfin
      have himg : φ '' Markings i q = (fun a => φ a * φ p * (φ a)⁻¹) '' {a | Extends i a} := by
        ext γ
        constructor
        · rintro ⟨r, hr, rfl⟩
          rcases (hmark r).mp hr with ⟨a, ha, rfl⟩
          exact ⟨a, ha, by simp [map_mul, map_inv]⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a * p * a⁻¹, (hmark _).mpr ⟨a, ha, rfl⟩, by simp [map_mul, map_inv]⟩
      rw [himg] at hfin
      let F : (B ≃ₜ B) → Γ := fun a => φ a * φ p * (φ a)⁻¹
      have hrep : ∀ γ ∈ F '' {a | Extends i a}, ∃ c, Extends i c ∧ F c = γ := by
        rintro γ ⟨c, hc, rfl⟩
        exact ⟨c, hc, rfl⟩
      let s : Set (B ≃ₜ B) :=
        Set.range (fun γ : ↑(F '' {a | Extends i a}) => Classical.choose (hrep γ.1 γ.2))
      have : Finite ↑(F '' {a | Extends i a}) := hfin.to_subtype
      refine ⟨s, Set.finite_range _, ?_, ?_⟩
      · rintro _ ⟨γ, rfl⟩
        exact (Classical.choose_spec (hrep γ.1 γ.2)).1
      · intro a ha
        have hmem : F a ∈ F '' {a | Extends i a} := ⟨a, ha, rfl⟩
        let c := Classical.choose (hrep (F a) hmem)
        have hc_mem : c ∈ s := ⟨⟨F a, hmem⟩, rfl⟩
        have hc_eq : F c = F a := (Classical.choose_spec (hrep (F a) hmem)).2
        refine ⟨c, hc_mem, ?_⟩
        change (φ c)⁻¹ * φ a * φ p = φ p * ((φ c)⁻¹ * φ a)
        have h1 : φ c * φ p * (φ c)⁻¹ = φ a * φ p * (φ a)⁻¹ := hc_eq
        calc (φ c)⁻¹ * φ a * φ p
            = (φ c)⁻¹ * (φ a * φ p * (φ a)⁻¹) * φ a := by group
          _ = (φ c)⁻¹ * (φ c * φ p * (φ c)⁻¹) * φ a := by rw [← h1]
          _ = φ p * ((φ c)⁻¹ * φ a) := by group
    · rintro ⟨s, hs_fin, _, hs_cov⟩
      have hsub : φ '' Markings i q ⊆ (fun c => φ c * φ p * (φ c)⁻¹) '' s := by
        rintro γ ⟨r, hr, rfl⟩
        rcases (hmark r).mp hr with ⟨a, ha, rfl⟩
        rcases hs_cov a ha with ⟨c, hc, hcomm⟩
        refine ⟨c, hc, ?_⟩
        simp only [map_mul, map_inv]
        have h1 : (φ c)⁻¹ * φ a * φ p = φ p * ((φ c)⁻¹ * φ a) := hcomm
        calc φ c * φ p * (φ c)⁻¹
            = φ c * (φ p * ((φ c)⁻¹ * φ a)) * (φ a)⁻¹ := by group
          _ = φ c * ((φ c)⁻¹ * φ a * φ p) * (φ a)⁻¹ := by rw [← h1]
          _ = φ a * φ p * (φ a)⁻¹ := by group
      exact (hs_fin.image _).subset hsub

/-! ## Part 2: Winding-Number Separation of Shears -/

private lemma circle_exp_mul_int (k : ℤ) :
    Circle.exp ((k : ℝ) * (2 * Real.pi)) = 1 := by
  ext
  rw [Circle.coe_exp, Circle.coe_one]
  push_cast
  rw [mul_assoc]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma circle_exp_eq_one_iff (x : ℝ) :
    Circle.exp x = 1 ↔ ∃ k : ℤ, x = k * (2 * Real.pi) := by
  constructor
  · intro h
    have h1 : Complex.exp (x * Complex.I) = 1 := by
      have := congrArg Subtype.val h
      simpa [Circle.coe_exp] using this
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hre := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at hre
    linarith
  · rintro ⟨k, rfl⟩
    exact circle_exp_mul_int k

private lemma circle_div_ne_neg_one {z w : Circle} (h : ‖(w : ℂ) - (z : ℂ)‖ < 2) :
    ((w / z : Circle) : ℂ) ≠ -1 := by
  intro heq
  have h1 : (w : ℂ) / (z : ℂ) = -1 := by
    simpa [Circle.coe_div] using heq
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have hw : (w : ℂ) = -(z : ℂ) := by
    rwa [div_eq_iff hz, neg_one_mul] at h1
  rw [hw] at h
  have h2 : ‖-(z : ℂ) - (z : ℂ)‖ = 2 := by
    rw [show -(z : ℂ) - (z : ℂ) = (-2 : ℂ) * (z : ℂ) by ring, norm_mul,
        show ‖(-2 : ℂ)‖ = 2 by norm_num, Circle.norm_coe, mul_one]
  linarith

private lemma circle_exp_arg_eq (u : Circle) : Circle.exp (Complex.arg (u : ℂ)) = u := by
  ext
  rw [Circle.coe_exp]
  have h := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  exact h

private lemma circle_exp_sub (x y : ℝ) : Circle.exp x / Circle.exp y = Circle.exp (x - y) := by
  ext
  simp [Circle.coe_div, Circle.coe_exp, ← Complex.exp_sub]

private lemma circle_exp_add (x y : ℝ) : Circle.exp (x + y) = Circle.exp x * Circle.exp y := by
  ext
  simp [Circle.coe_mul, Circle.coe_exp, ← Complex.exp_add]

private lemma circle_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Circle.exp (∑ k ∈ s, f k) = ∏ k ∈ s, Circle.exp (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, circle_exp_add, ih]

private lemma arg_circle_exp_of_lt_pi {θ : ℝ} (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) :
    Complex.arg (Circle.exp θ : ℂ) = θ := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩

private lemma not_homotopic_circle_pow {n m : ℕ} (hnm : n ≠ m)
    (H : C(I × Circle, Circle))
    (h0 : ∀ z, H (0, z) = z ^ n) (h1 : ∀ z, H (1, z) = z ^ m) : False := by
  -- Pull back H to I × I via s ↦ Circle.exp (2π s)
  let e : C(I, Circle) :=
    ⟨fun s => Circle.exp (2 * Real.pi * (s : ℝ)),
      Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)⟩
  let K : C(I × I, Circle) :=
    ⟨fun p => H (p.1, e p.2),
      H.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))⟩
  have huc : UniformContinuous K :=
    CompactSpace.uniformContinuous_of_continuous K.continuous
  rcases Metric.uniformContinuous_iff.mp huc 2 (by norm_num) with ⟨δ, hδ_pos, hδ⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / δ) (2 * ((max n m : ℕ) : ℝ) + 1))
  have hN_pos : (0 : ℝ) < N := by
    have : (0 : ℝ) < 1 / δ := div_pos one_pos hδ_pos
    linarith [le_max_left (1 / δ) (2 * ((max n m : ℕ) : ℝ) + 1)]
  have hN_inv : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : 1 / δ < N := lt_of_le_of_lt (le_max_left _ _) hN
    have := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  have hN_nat : 0 < N := by exact_mod_cast hN_pos
  -- Grid points min (k/N) 1 in I
  let pt : ℕ → I := fun k =>
    ⟨min ((k : ℝ) / N) 1, ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩
  have hpt_val : ∀ k, k ≤ N → ((pt k : I) : ℝ) = (k : ℝ) / N := by
    intro k hk
    exact min_eq_left (by rw [div_le_one hN_pos]; exact_mod_cast hk)
  -- For any t : I and k < N, K(t, (k+1)/N) / K(t, k/N) ≠ -1
  have hstep_ne : ∀ (t : I) (k : ℕ), k < N →
      ((K (t, pt (k + 1)) / K (t, pt k) : Circle) : ℂ) ≠ -1 := by
    intro t k hk
    apply circle_div_ne_neg_one
    have hdist : dist (t, pt (k + 1)) (t, pt k) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      change |((pt (k + 1) : I) : ℝ) - ((pt k : I) : ℝ)| < δ
      rw [hpt_val (k + 1) hk, hpt_val k (Nat.le_of_lt hk)]
      have : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by push_cast; ring
      rw [this, abs_of_pos (div_pos one_pos hN_pos)]
      exact hN_inv
    have hKdist := hδ hdist
    rw [← dist_eq_norm]
    exact hKdist
  -- Discrete winding number W : I → ℝ
  let step : ℕ → I → ℝ := fun k t =>
    Complex.arg ((K (t, pt (k + 1)) / K (t, pt k) : Circle) : ℂ)
  let W : I → ℝ := fun t => ∑ k ∈ Finset.range N, step k t
  -- W is continuous
  have hW_cont : Continuous W := by
    apply continuous_finsetSum
    intro k hk
    have hmem : k < N := Finset.mem_range.mp hk
    have hmap : Continuous (fun t : I =>
        ((K (t, pt (k + 1)) / K (t, pt k) : Circle) : ℂ)) :=
      continuous_subtype_val.comp
        (continuous_div'.comp
          ((K.continuous.comp (continuous_id.prodMk continuous_const)).prodMk
           (K.continuous.comp (continuous_id.prodMk continuous_const))))
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hne : ((K (t, pt (k + 1)) / K (t, pt k) : Circle) : ℂ) ∈ Complex.slitPlane := by
      have hne1 := hstep_ne t k hmem
      have hnorm : ‖((K (t, pt (k + 1)) / K (t, pt k) : Circle) : ℂ)‖ = 1 :=
        Circle.norm_coe _
      rw [Complex.mem_slitPlane_iff]
      by_contra hnot
      push Not at hnot
      have him : ((K (t, pt (k + 1)) / K (t, pt k) : Circle) : ℂ).im = 0 := hnot.2
      have hre_le : ((K (t, pt (k + 1)) / K (t, pt k) : Circle) : ℂ).re ≤ 0 := hnot.1
      have hre_sq : ((K (t, pt (k + 1)) / K (t, pt k) : Circle) : ℂ).re ^ 2 = 1 := by
        have := congrArg (· ^ 2) hnorm
        rw [Complex.sq_norm, Complex.normSq_apply, him] at this
        linarith
      have hre : ((K (t, pt (k + 1)) / K (t, pt k) : Circle) : ℂ).re = -1 := by
        nlinarith
      apply hne1
      apply Complex.ext
      · exact hre.trans (by simp)
      · exact him.trans (by simp)
    exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hne) hmap.continuousAt
  -- For every t : I, Circle.exp (W t) = 1
  have hW_exp : ∀ t : I, Circle.exp (W t) = 1 := by
    intro t
    have hprod : Circle.exp (W t) =
        ∏ k ∈ Finset.range N, (K (t, pt (k + 1)) / K (t, pt k)) := by
      dsimp only [W]
      rw [circle_exp_sum]
      exact Finset.prod_congr rfl fun k _ => circle_exp_arg_eq _
    rw [hprod, Finset.prod_range_div (fun k => K (t, pt k))]
    have hpt0 : pt 0 = 0 := by ext; simp [pt]
    have hptN : pt N = 1 := by ext; simp [pt, div_self (ne_of_gt hN_pos)]
    rw [hpt0, hptN]
    have he01 : e 1 = e 0 := by
      ext
      simp [e]
    simp [K, he01]
  -- W / (2π) is continuous and integer-valued on connected I, hence constant
  have hW_const : W 0 = W 1 := by
    have hInt : ∀ t : I, ∃ k : ℤ, W t / (2 * Real.pi) = k := by
      intro t
      rcases (circle_exp_eq_one_iff (W t)).mp (hW_exp t) with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hk, mul_div_cancel_right₀ _ (by positivity)]
    let fZ : I → ℤ := fun t => Classical.choose (hInt t)
    have hfZ : ∀ t, W t / (2 * Real.pi) = (fZ t : ℝ) := fun t => Classical.choose_spec (hInt t)
    have hcont_fZ : Continuous fZ := by
      rw [continuous_iff_continuousAt]
      intro t
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hW_at : ContinuousAt (fun s => W s / (2 * Real.pi)) t :=
        (hW_cont.continuousAt).div_const _
      rcases Metric.continuousAt_iff.mp hW_at (1 / 2) (by norm_num) with ⟨δ', hδ', hball⟩
      refine ⟨δ', hδ', fun s hs => ?_⟩
      have hd : |(fZ s : ℝ) - (fZ t : ℝ)| < 1 / 2 := by
        simpa [Real.dist_eq, hfZ] using hball hs
      have heq : fZ s = fZ t := by
        have h1 : -1 < (fZ s - fZ t : ℤ) := by
          have : -(1 / 2 : ℝ) < (fZ s : ℝ) - (fZ t : ℝ) := (abs_lt.mp hd).1
          exact_mod_cast (by push_cast; linarith : (-1 : ℝ) < ((fZ s - fZ t : ℤ) : ℝ))
        have h2 : (fZ s - fZ t : ℤ) < 1 := by
          have : (fZ s : ℝ) - (fZ t : ℝ) < 1 / 2 := (abs_lt.mp hd).2
          exact_mod_cast (by push_cast; linarith : ((fZ s - fZ t : ℤ) : ℝ) < (1 : ℝ))
        omega
      simp [heq, hε]
    have h01 : fZ 0 = fZ 1 :=
      IsPreconnected.subsingleton (isConnected_univ.isPreconnected.image fZ hcont_fZ.continuousOn)
        ⟨0, mem_univ _, rfl⟩ ⟨1, mem_univ _, rfl⟩
    have hdiv : W 0 / (2 * Real.pi) = W 1 / (2 * Real.pi) := by rw [hfZ 0, hfZ 1, h01]
    exact (div_left_inj' (by positivity : (2 * Real.pi) ≠ 0)).mp hdiv
  -- Evaluate W 0 = 2π n and W 1 = 2π m
  have hW_eval : ∀ (t : I) (r : ℕ), r ≤ max n m → (∀ z, H (t, z) = z ^ r) →
      W t = 2 * Real.pi * (r : ℝ) := by
    intro t r hr hHt
    have hstep_r : ∀ k ∈ Finset.range N, step k t = 2 * Real.pi * (r : ℝ) / N := by
      intro k hk
      have hk_lt : k < N := Finset.mem_range.mp hk
      change Complex.arg ((H (t, e (pt (k + 1))) / H (t, e (pt k)) : Circle) : ℂ) =
        2 * Real.pi * (r : ℝ) / N
      rw [hHt, hHt]
      have hpow : ∀ s : I, (e s) ^ r = Circle.exp (2 * Real.pi * (r : ℝ) * (s : ℝ)) := by
        intro s
        ext
        change ((Circle.exp (2 * Real.pi * (s : ℝ)) : ℂ) ^ r) =
          (Circle.exp (2 * Real.pi * (r : ℝ) * (s : ℝ)) : ℂ)
        rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hpow, hpow, circle_exp_sub]
      have hsub : 2 * Real.pi * (r : ℝ) * ((pt (k + 1) : I) : ℝ) -
                  2 * Real.pi * (r : ℝ) * ((pt k : I) : ℝ) =
                  2 * Real.pi * (r : ℝ) / N := by
        rw [hpt_val (k + 1) hk_lt, hpt_val k (Nat.le_of_lt hk_lt)]
        push_cast
        ring
      rw [hsub]
      apply arg_circle_exp_of_lt_pi
      · have : 0 ≤ 2 * Real.pi * (r : ℝ) / N := by positivity
        linarith [Real.pi_pos]
      · have hN_gt : 2 * (r : ℝ) < N := by
          have h1 : 2 * ((max n m : ℕ) : ℝ) + 1 < N := lt_of_le_of_lt (le_max_right _ _) hN
          have h2 : (r : ℝ) ≤ ((max n m : ℕ) : ℝ) := by exact_mod_cast hr
          linarith
        rw [div_le_iff₀ hN_pos]
        nlinarith [Real.pi_pos]
    dsimp only [W]
    rw [Finset.sum_congr rfl hstep_r, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [ne_of_gt hN_pos]
  have hW0 := hW_eval 0 n (le_max_left n m) h0
  have hW1 := hW_eval 1 m (le_max_right n m) h1
  rw [hW0, hW1] at hW_const
  have hnm_real : (n : ℝ) = (m : ℝ) := by
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpi hW_const
  exact hnm (Nat.cast_injective hnm_real)

private lemma part2 :
    ∀ (D F W Z M : Type u) [TopologicalSpace D] [TopologicalSpace F]
      [TopologicalSpace W] [TopologicalSpace Z] [TopologicalSpace M]
      (j : C(D, F)) (l : W → Z)
      (p : ((D × Circle) ⊕ W) ≃ₜ ((D × Circle) ⊕ W))
      (q : ((F × Circle) ⊕ Z) → M),
      Glues (pairedInclusion j l) p q → TwistData j p →
      ∃ r : ℕ → (((D × Circle) ⊕ W) ≃ₜ ((D × Circle) ⊕ W)),
        (∀ n, r n ∈ Markings (pairedInclusion j l) q) ∧
        ∀ n m, n ≠ m → Separated (r n) (r m) := by
  intro D F W Z M _ _ _ _ _ j l p q hp ⟨u, v, huv, hpw⟩
  -- Shear homeomorphisms e n on (F × Circle) ⊕ Z and a n on (D × Circle) ⊕ W
  let e : ℕ → ((F × Circle) ⊕ Z) ≃ₜ ((F × Circle) ⊕ Z) := fun n =>
    { toFun := Sum.map (fun xs => (xs.1, (u xs.1) ^ n * xs.2)) id
      invFun := Sum.map (fun xs => (xs.1, ((u xs.1) ^ n)⁻¹ * xs.2)) id
      left_inv := fun x => by
        cases x with
        | inl xs => simp
        | inr z => rfl
      right_inv := fun x => by
        cases x with
        | inl xs => simp
        | inr z => rfl
      continuous_toFun :=
        (continuous_fst.prodMk (((u.continuous.comp continuous_fst).pow n).mul continuous_snd)).sumMap
          continuous_id
      continuous_invFun :=
        (continuous_fst.prodMk
          ((((u.continuous.comp continuous_fst).pow n).inv).mul continuous_snd)).sumMap
          continuous_id }
  let a : ℕ → ((D × Circle) ⊕ W) ≃ₜ ((D × Circle) ⊕ W) := fun n =>
    { toFun := Sum.map (fun ds => (ds.1, (u (j ds.1)) ^ n * ds.2)) id
      invFun := Sum.map (fun ds => (ds.1, ((u (j ds.1)) ^ n)⁻¹ * ds.2)) id
      left_inv := fun x => by
        cases x with
        | inl ds => simp
        | inr w => rfl
      right_inv := fun x => by
        cases x with
        | inl ds => simp
        | inr w => rfl
      continuous_toFun :=
        (continuous_fst.prodMk
          (((u.continuous.comp (j.continuous.comp continuous_fst)).pow n).mul continuous_snd)).sumMap
          continuous_id
      continuous_invFun :=
        (continuous_fst.prodMk
          ((((u.continuous.comp (j.continuous.comp continuous_fst)).pow n).inv).mul
            continuous_snd)).sumMap continuous_id }
  have hea : ∀ n b, e n (pairedInclusion j l b) = pairedInclusion j l (a n b) := by
    intro n b
    cases b with
    | inl ds => rfl
    | inr w => rfl
  let r : ℕ → ((D × Circle) ⊕ W) ≃ₜ ((D × Circle) ⊕ W) := fun n => a n * p * (a n)⁻¹
  refine ⟨r, fun n => ⟨e n, a n, hea n, glues_conj hp (hea n)⟩, fun n m hnm => ?_⟩
  rintro ⟨H, hH0, hH1⟩
  -- Continuous map γ : Circle → (D × Circle) ⊕ W sending z to p (.inl (v z, 1))
  let γ : C(Circle, (D × Circle) ⊕ W) :=
    ⟨fun z => p (.inl (v z, 1)),
      p.continuous.comp (continuous_inl.comp (v.continuous.prodMk continuous_const))⟩
  -- For each n and z, r n (γ z) = .inl (v z, z ^ n)
  have hrγ : ∀ k z, r k (γ z) = .inl (v z, z ^ k) := by
    intro k z
    rcases hpw z with ⟨w, hw⟩
    change a k (p ((a k).symm (p (.inl (v z, 1))))) = .inl (v z, z ^ k)
    have hsymm : (a k).symm (p (.inl (v z, 1))) = p (.inl (v z, 1)) := by
      rw [hw]; rfl
    rw [hsymm, hp.2.1]
    change Sum.inl (v z, (u (j (v z))) ^ k * 1) = Sum.inl (v z, z ^ k)
    rw [huv z, mul_one]
  -- Project H (t, γ z) to Circle (using connectedness of I to stay in .inl)
  let proj : ((D × Circle) ⊕ W) → Circle := Sum.elim Prod.snd (fun _ => 1)
  have hproj_cont : Continuous proj := continuous_snd.sumElim continuous_const
  let H' : C(I × Circle, Circle) :=
    ⟨fun tz => proj (H (tz.1, γ tz.2)),
      hproj_cont.comp (H.continuous.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd)))⟩
  have hH'0 : ∀ z, H' (0, z) = z ^ n := by
    intro z
    simp [H', hH0, hrγ, proj]
  have hH'1 : ∀ z, H' (1, z) = z ^ m := by
    intro z
    simp [H', hH1, hrγ, proj]
  exact not_homotopic_circle_pow hnm H' hH'0 hH'1

end
end OMA.S_mo_492623

theorem OMA.solution : type_of% @OMA.S_mo_492623.main :=
  ⟨OMA.S_mo_492623.part1, OMA.S_mo_492623.part2⟩
