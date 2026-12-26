import OMAStatements.S_mo_72474
import Mathlib

namespace OMA_H_O
open OMA.S_mo_72474 Complex Set Filter Topology
open scoped ComplexConjugate

lemma e1_bound {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖(1 - w) * Complex.exp w - 1‖ ≤ 3 * ‖w‖ ^ 2 := by
  have h1 := Complex.norm_exp_sub_one_sub_id_le hw
  have h2 : ‖1 - w‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) w
    rw [norm_one] at this
    linarith
  have h3 : (1 - w) * Complex.exp w - 1 = (1 - w) * (Complex.exp w - 1 - w) - w ^ 2 := by ring
  rw [h3]
  calc _ ≤ ‖(1 - w) * (Complex.exp w - 1 - w)‖ + ‖w ^ 2‖ := norm_sub_le _ _
    _ ≤ 2 * ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
        rw [norm_mul, norm_pow]
        gcongr
    _ = _ := by ring

section
variable {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hs : Summable (fun n => (a n) ^ 2))
include ha hs

lemma ev_le {c : ℝ} (hc : 0 < c) : ∀ᶠ n in cofinite, a n < c := by
  filter_upwards [hs.tendsto_cofinite_zero.eventually_lt_const (pow_pos hc 2)] with n hn
  exact lt_of_pow_lt_pow_left₀ 2 hc.le hn

lemma ev_bound (R : ℝ) (hR : 0 < R) : ∀ᶠ n in cofinite, ∀ z : ℂ, ‖z‖ ≤ R →
    ‖factor a n z - 1‖ ≤ 3 * R ^ 2 * (a n) ^ 2 := by
  filter_upwards [ev_le ha hs (inv_pos.mpr hR)] with n hn z hz
  have h0 : ‖(a n : ℂ) * z‖ ≤ a n * R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha n).le]
    exact mul_le_mul_of_nonneg_left hz (ha n).le
  have h1 : a n * R ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hn.le hR.le
    rwa [inv_mul_cancel₀ hR.ne'] at this
  refine (e1_bound (h0.trans h1)).trans ?_
  calc _ ≤ 3 * (a n * R) ^ 2 := by gcongr
    _ = _ := by ring

omit ha hs in
lemma factor_diff (a : ℕ → ℝ) (n : ℕ) : Differentiable ℂ (factor a n) := by
  unfold factor
  fun_prop

lemma prod_lu : HasProdLocallyUniformlyOn (factor a) (product a) univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have h := Summable.hasProdUniformlyOn_one_add (f := fun n z => factor a n z - 1) hK
    (hs.mul_left (3 * (max R 1) ^ 2))
    (by
      filter_upwards [ev_bound ha hs (max R 1) (by positivity)] with n hn z hz
      exact hn z ((hR z hz).trans (le_max_left _ _)))
    (fun n => ((factor_diff a n).continuous.sub continuous_const).continuousOn)
  simp only [add_sub_cancel] at h
  exact h

lemma prod_diff : Differentiable ℂ (product a) := by
  rw [← differentiableOn_univ]
  refine TendstoLocallyUniformlyOn.differentiableOn (prod_lu ha hs) ?_ isOpen_univ
  refine Eventually.of_forall fun s => ?_
  exact (Differentiable.fun_finsetProd fun i _ => factor_diff a i).differentiableOn

lemma prod_mult (z : ℂ) : HasProd (fun n => factor a n z) (product a z) :=
  (prod_lu ha hs).hasProd (mem_univ z)

lemma prod_conj (z : ℂ) : product a (conj z) = conj (product a z) := by
  have h := (prod_mult ha hs z).map (starRingEnd ℂ) Complex.continuous_conj
  refine (prod_mult ha hs (conj z)).unique (h.congr_fun ?_)
  intro n
  simp [factor, ← Complex.exp_conj]

lemma prod_zero (z : ℂ) : product a z = 0 ↔ ∃ n, (a n : ℂ) * z = 1 := by
  constructor
  · intro h
    by_contra! hn
    have hf : ∀ n, 1 + (factor a n z - 1) ≠ 0 := by
      intro n
      rw [add_sub_cancel]
      exact mul_ne_zero (sub_ne_zero.mpr (hn n).symm) (Complex.exp_ne_zero _)
    refine tprod_one_add_ne_zero_of_summable hf ?_ (by simp only [add_sub_cancel]; exact h)
    refine Summable.of_norm_bounded_eventually (hs.mul_left (3 * (max ‖z‖ 1) ^ 2)) ?_
    filter_upwards [ev_bound ha hs (max ‖z‖ 1) (by positivity)] with n hn
    rw [norm_norm]
    exact hn z (le_max_left _ _)
  · rintro ⟨n, hn⟩
    exact tprod_of_exists_eq_zero ⟨n, by simp [factor, hn]⟩

lemma comp_zero (m : ℕ) (s : ℂ) : completed m a s = 0 ↔
    (0 < m ∧ (s = 0 ∨ s = 1)) ∨ ∃ n, (a n : ℂ) * spectral s = 1 := by
  rw [completed, mul_eq_zero, prod_zero ha hs, pow_eq_zero_iff', spectral, mul_eq_zero, sub_eq_zero,
    Nat.pos_iff_ne_zero, eq_comm (a := (1 : ℂ))]
  tauto

omit ha hs in
lemma spec_parts {c : ℝ} {s : ℂ} (h : (c : ℂ) * spectral s = 1) :
    c * (s.re * (1 - s.re) + s.im ^ 2) = 1 ∧ c * (s.im * (1 - 2 * s.re)) = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [spectral] at h1 h2
  constructor
  · linarith
  · rcases h2 with h2 | h2
    · simp [h2]
    · rw [show s.im * (1 - 2 * s.re) = 0 by linarith, mul_zero]

omit ha hs in
lemma spec_cases {c : ℝ} (hc : 0 < c) {s : ℂ} (h : (c : ℂ) * spectral s = 1) :
    s.re = 1 / 2 ∨ (s.im = 0 ∧ 0 ≤ s.re ∧ s.re ≤ 1) := by
  obtain ⟨h1, h2⟩ := spec_parts h
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hc.ne') with h3 | h3
  · right
    rw [h3] at h1
    have : 0 < s.re * (1 - s.re) := by
      by_contra! hn
      nlinarith
    exact ⟨h3, by nlinarith, by nlinarith⟩
  · left; linarith

omit ha hs in
lemma spec_fin (c : ℂ) : {s : ℂ | c * spectral s = 1}.Finite := by
  rcases Set.eq_empty_or_nonempty {s : ℂ | c * spectral s = 1} with h | ⟨t, ht⟩
  · rw [h]; exact finite_empty
  · refine (Set.toFinite {t, 1 - t}).subset fun s hs => ?_
    simp only [mem_ofPred_eq] at hs ht
    have hc : c ≠ 0 := by rintro rfl; simp at ht
    have h := mul_left_cancel₀ hc (hs.trans ht.symm)
    have h' : (s - t) * (s - (1 - t)) = 0 := by
      unfold spectral at h
      linear_combination -h
    rcases mul_eq_zero.mp h' with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)

lemma real_fin (m : ℕ) : {s : ℂ | completed m a s = 0 ∧ s.im = 0}.Finite := by
  have hf : {n | ¬ a n < 4}.Finite := ev_le ha hs (by norm_num : (0 : ℝ) < 4)
  refine ((Set.toFinite {(0 : ℂ), 1}).union
    (hf.biUnion fun n _ => spec_fin (a n : ℂ))).subset ?_
  rintro s ⟨h, hi⟩
  rcases (comp_zero ha hs m s).mp h with ⟨_, h⟩ | ⟨n, hn⟩
  · exact Or.inl h
  · refine Or.inr (mem_biUnion (x := n) ?_ hn)
    have h1 := (spec_parts hn).1
    rw [hi] at h1
    have := ha n
    change ¬ a n < 4
    intro h4
    nlinarith [mul_nonneg this.le (sq_nonneg (s.re - 1 / 2))]

lemma small (m : ℕ) :
    (∃ x : ℝ, 1 / 2 < x ∧ x < 1 ∧ completed m a x = 0) ↔ ∃ n, 4 < a n := by
  constructor
  · rintro ⟨x, h1, h2, h⟩
    rcases (comp_zero ha hs m x).mp h with ⟨_, h | h⟩ | ⟨n, hn⟩
    · have : x = 0 := by exact_mod_cast h
      linarith
    · have : x = 1 := by exact_mod_cast h
      linarith
    · refine ⟨n, ?_⟩
      have h3 := (spec_parts hn).1
      simp only [ofReal_re, ofReal_im] at h3
      nlinarith [mul_pos (ha n) (pow_pos (sub_pos.mpr h1) 2)]
  · rintro ⟨n, hn⟩
    have hp := ha n
    have hi : (a n)⁻¹ < 1 / 4 := by
      rw [inv_lt_comm₀ hp (by norm_num)]; norm_num; exact hn
    have hi0 := inv_pos.mpr hp
    have hq := Real.sq_sqrt (show 0 ≤ 1 / 4 - (a n)⁻¹ by linarith)
    have hq0 := Real.sqrt_pos.mpr (show 0 < 1 / 4 - (a n)⁻¹ by linarith)
    set q := √(1 / 4 - (a n)⁻¹)
    refine ⟨1 / 2 + q, by linarith, by nlinarith, (comp_zero ha hs m _).mpr (Or.inr ⟨n, ?_⟩)⟩
    have : a n * ((1 / 2 + q) * (1 - (1 / 2 + q))) = 1 := by
      rw [show (1 / 2 + q) * (1 - (1 / 2 + q)) = (a n)⁻¹ by linarith]
      exact mul_inv_cancel₀ hp.ne'
    unfold spectral
    exact_mod_cast this

end

lemma spec_conj (s : ℂ) : spectral (conj s) = conj (spectral s) := by simp [spectral]
lemma spec_symm (s : ℂ) : spectral (1 - s) = spectral s := by unfold spectral; ring

lemma sample_pos (n : ℕ) : 0 < sample n := by unfold sample; positivity

lemma sample_sum : Summable (fun n => (sample n) ^ 2) := by
  have h := (summable_geometric_of_lt_one (r := (9 / 64 : ℝ)) (by norm_num) (by norm_num)).mul_left
    ((16 / 3) ^ 2)
  refine h.congr fun n => ?_
  rw [sample, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num

end OMA_H_O

open OMA_H_O OMA.S_mo_72474 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_72474.main := by
  refine ⟨?_, ⟨sample_pos, sample_sum, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro m a ha hs
    refine ⟨prod_lu ha hs, ?_, ?_, comp_zero ha hs m, ?_, real_fin ha hs m, small ha hs m⟩
    · have h1 : Differentiable ℂ spectral := by unfold spectral; fun_prop
      exact (h1.pow m).mul ((prod_diff ha hs).comp h1)
    · intro s
      refine ⟨by simp only [completed, spec_symm], ?_⟩
      simp only [completed, spec_conj, prod_conj ha hs, map_mul, map_pow]
    · intro s h
      rcases (comp_zero ha hs m s).mp h with ⟨_, rfl | rfl⟩ | ⟨n, hn⟩
      · right; simp
      · right; simp
      · exact spec_cases (ha n) hn
  · refine (comp_zero sample_pos sample_sum 0 _).mpr (Or.inr ⟨0, ?_⟩)
    norm_num [sample, spectral]
  · refine (comp_zero sample_pos sample_sum 0 _).mpr (Or.inr ⟨0, ?_⟩)
    norm_num [sample, spectral]
  · refine (comp_zero sample_pos sample_sum 0 _).mpr (Or.inr ⟨1, ?_⟩)
    have : sample 1 = 2 := by norm_num [sample]
    rw [this, spectral]
    push_cast
    linear_combination (-1 / 2 : ℂ) * I_sq
  · unfold symmetricPolynomial spectral; fun_prop
  · intro s
    refine ⟨by simp only [symmetricPolynomial, spec_symm], ?_⟩
    simp only [symmetricPolynomial, spec_conj, map_add, map_pow, map_sub, map_div₀, map_one,
      map_ofNat]
  · unfold symmetricPolynomial spectral
    linear_combination (I ^ 2 - I + 5 / 4) * I_sq
