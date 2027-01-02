import OMAStatements.S_mo_123463_c2
import Mathlib

namespace W5D
open OMA.S_mo_123463_c2 Filter

theorem term_norm (m : ℕ) (hm : 1 ≤ m) (s : ℂ) (a : ℕ → ℂ) (t : ℝ) (ht : 1 ≤ t) :
    ‖term m s a t‖ ≤ Real.exp (s.re * t) * t ^ (m - 1) * ∑ k ∈ Finset.range m, ‖a k‖ := by
  rw [term, norm_mul, Complex.norm_exp, mul_assoc]
  have e : (s * t).re = s.re * t := by simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    Complex.norm_natCast]
  have h1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
  have h2 : t ^ k ≤ t ^ (m - 1) := pow_le_pow_right₀ ht (by have := Finset.mem_range.1 hk; omega)
  calc ‖a k‖ * t ^ k / k.factorial ≤ ‖a k‖ * t ^ k := div_le_self (by positivity) h1
    _ ≤ ‖a k‖ * t ^ (m - 1) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := mul_comm _ _

theorem lead (m : ℕ) (hm : 1 ≤ m) (x₀ : ℝ) (c : ℕ → ℂ) :
    Tendsto (fun t : ℝ => term m x₀ c t / ((Real.exp (x₀ * t) * t ^ (m - 1) : ℝ) : ℂ)) atTop
      (nhds (c (m - 1) / ((m - 1).factorial : ℂ))) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : ∀ k ∈ Finset.range n, Tendsto
      (fun t : ℝ => c k / (k.factorial : ℂ) * ((t ^ k / t ^ n : ℝ) : ℂ)) atTop (nhds 0) := by
    intro k hk
    have := tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (Finset.mem_range.1 hk)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp this
    have h3 := h2.const_mul (c k / (k.factorial : ℂ))
    simpa using h3
  have h2 := (tendsto_finsetSum _ h1).add_const (c n / (n.factorial : ℂ))
  simp only [Finset.sum_const_zero, zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : Complex.exp ((x₀ : ℂ) * t) ≠ 0 := Complex.exp_ne_zero _
  rw [term, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_pow,
    mul_div_mul_left _ _ he, Finset.sum_range_succ, add_div, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  · field_simp

theorem pos (ι : Type) (m : ℕ) (x₀ R : ℝ) (X : ℝ → ℝ) (c : ℕ → ℂ) (s : ι → ℂ) (a : ι → ℕ → ℂ)
    (Γ : ℕ → Finset ι) (hm : 1 ≤ m) (hE : Expansion m x₀ R X c s a Γ)
    (hs : Summable (fun j => ∑ k ∈ Finset.range m, ‖a j k‖)) :
    Tendsto (fun t : ℝ => ((X t / (Real.exp (x₀ * t) * t ^ (m - 1)) : ℝ) : ℂ)) atTop
        (nhds (c (m - 1) / ((m - 1).factorial : ℂ))) := by
  have hq : ∀ t : ℝ, 1 ≤ t → ∀ j,
      ‖term m (s j) (a j) t / ((Real.exp (x₀ * t) * t ^ (m - 1) : ℝ) : ℂ)‖ ≤
        Real.exp (-((x₀ - (s j).re) * t)) * ∑ k ∈ Finset.range m, ‖a j k‖ := by
    intro t ht j
    have htp : 0 < t := by linarith
    have hp : 0 < Real.exp (x₀ * t) * t ^ (m - 1) := by positivity
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
    refine (term_norm m hm _ _ t ht).trans (le_of_eq ?_)
    have : Real.exp ((s j).re * t) = Real.exp (-((x₀ - (s j).re) * t)) * Real.exp (x₀ * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  have hq1 : ∀ t : ℝ, 1 ≤ t → ∀ j,
      ‖term m (s j) (a j) t / ((Real.exp (x₀ * t) * t ^ (m - 1) : ℝ) : ℂ)‖ ≤
        ∑ k ∈ Finset.range m, ‖a j k‖ := by
    intro t ht j
    refine (hq t ht j).trans (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_)
    rw [Real.exp_le_one_iff]
    have := (hE.strip j).2
    nlinarith
  have hsum : Tendsto (fun t : ℝ =>
      ∑' j, term m (s j) (a j) t / ((Real.exp (x₀ * t) * t ^ (m - 1) : ℝ) : ℂ)) atTop
      (nhds (∑' _ : ι, 0)) := by
    refine tendsto_tsum_of_dominated_convergence hs ?_ ?_
    · intro j
      refine squeeze_zero_norm' (a := fun t => Real.exp (-((x₀ - (s j).re) * t)) *
        ∑ k ∈ Finset.range m, ‖a j k‖) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with t ht using hq t ht j
      · have h1 : Tendsto (fun t : ℝ => (x₀ - (s j).re) * t) atTop atTop :=
          tendsto_id.const_mul_atTop (sub_pos.2 (hE.strip j).2)
        have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).mul_const
          (∑ k ∈ Finset.range m, ‖a j k‖)
        simpa using h2
    · filter_upwards [eventually_ge_atTop 1] with t ht using hq1 t ht
  rw [tsum_zero] at hsum
  have hfin := (lead m hm x₀ c).add hsum
  rw [add_zero] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have htp : 0 < t := by linarith
  have hp : 0 < Real.exp (x₀ * t) * t ^ (m - 1) := by positivity
  have hpc : ((Real.exp (x₀ * t) * t ^ (m - 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hsq : Summable fun j =>
      term m (s j) (a j) t / ((Real.exp (x₀ * t) * t ^ (m - 1) : ℝ) : ℂ) :=
    Summable.of_norm_bounded hs (hq1 t ht)
  have hst : Summable fun j => term m (s j) (a j) t := by
    have := hsq.mul_right ((Real.exp (x₀ * t) * t ^ (m - 1) : ℝ) : ℂ)
    refine this.congr fun j => ?_
    rw [div_mul_cancel₀ _ hpc]
  have h1 := (hst.hasSum.comp (tendsto_atTop_finset_of_monotone hE.mono hE.exhaust)).const_add
    (term m x₀ c t)
  have h2 := tendsto_nhds_unique (hE.lim t htp) h1
  rw [Complex.ofReal_div, h2, tsum_div_const, add_div]

/-- Decay rates. -/
noncomputable def al (n : ℕ) : ℝ := (1 / 4 : ℝ) ^ (n + 1)

/-- The `n`-th term of the example. -/
noncomputable def g (t : ℝ) (n : ℕ) : ℝ :=
  2 * Real.cos (2 * Real.pi * (n + 1) * t) * (Real.exp (-(al n * t)) - Real.exp (-(2 * al n * t)))

/-- The poles of the example. -/
noncomputable def po (j : ℕ × Bool × Bool) : ℂ :=
  ⟨-((if j.2.1 then 2 else 1) * al j.1), (if j.2.2 then 1 else -1) * (2 * Real.pi * (j.1 + 1))⟩

/-- The coefficients of the example. -/
noncomputable def co (j : ℕ × Bool × Bool) (_ : ℕ) : ℂ := if j.2.1 then -1 else 1

theorem al_pos (n : ℕ) : 0 < al n := by unfold al; positivity

theorem al_le (n : ℕ) : al n ≤ 1 / 4 := by
  unfold al
  calc (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 4) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := pow_one _

theorem al_sum : Summable al := by
  have := (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (1 / 4)
  refine this.congr fun n => ?_
  rw [al, pow_succ']

theorem g_diff (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ Real.exp (-(al n * t)) - Real.exp (-(2 * al n * t)) := by
  rw [sub_nonneg, Real.exp_le_exp]
  nlinarith [mul_nonneg (al_pos n).le ht]

theorem g_sum (t : ℝ) (ht : 0 ≤ t) : Summable (g t) := by
  refine Summable.of_norm_bounded ((al_sum.mul_right (4 * t))) fun n => ?_
  have h0 := mul_nonneg (al_pos n).le ht
  have h1 : Real.exp (-(al n * t)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have h2 := Real.add_one_le_exp (-(2 * al n * t))
  rw [Real.norm_eq_abs, g, abs_mul, abs_mul, abs_of_nonneg (g_diff t ht n),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h3 := Real.abs_cos_le_one (2 * Real.pi * (n + 1) * t)
  have h4 := abs_nonneg (Real.cos (2 * Real.pi * (n + 1) * t))
  have h5 := g_diff t ht n
  have h6 : |Real.cos (2 * Real.pi * (n + 1) * t)| *
      (Real.exp (-(al n * t)) - Real.exp (-(2 * al n * t))) ≤
      Real.exp (-(al n * t)) - Real.exp (-(2 * al n * t)) := mul_le_of_le_one_left h5 h3
  nlinarith

theorem four (t : ℝ) (n : ℕ) :
    ∑ b : Bool × Bool, term 1 (po (n, b)) (co (n, b)) t = ((g t n : ℝ) : ℂ) := by
  have key : ∀ (x y : ℝ), Complex.exp ((⟨x, y⟩ : ℂ) * t) =
      (Real.exp (x * t) : ℂ) * Complex.exp ((y * t : ℝ) * Complex.I) := by
    intro x y
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  have hc : ∀ u : ℝ, (Real.cos u : ℂ) =
      (Complex.exp ((u : ℝ) * Complex.I) + Complex.exp ((-u : ℝ) * Complex.I)) / 2 := by
    intro u
    rw [Complex.ofReal_cos, Complex.cos]; push_cast; ring_nf
  simp only [term, po, co, key, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_range_one,
    pow_zero, Nat.factorial_zero, Nat.cast_one]
  simp only [if_true, Bool.false_eq_true, if_false]
  have e1 : (1 : ℝ) * (2 * Real.pi * (n + 1)) * t = 2 * Real.pi * (n + 1) * t := by ring
  have e2 : (-1 : ℝ) * (2 * Real.pi * (n + 1)) * t = -(2 * Real.pi * (n + 1) * t) := by ring
  have e3 : -((2 : ℝ) * al n) * t = -(2 * al n * t) := by ring
  have e4 : -((1 : ℝ) * al n) * t = -(al n * t) := by ring
  have hg : ((g t n : ℝ) : ℂ) = 2 * (Real.cos (2 * Real.pi * (n + 1) * t) : ℂ) *
      ((Real.exp (-(al n * t)) : ℂ) - (Real.exp (-(2 * al n * t)) : ℂ)) := by
    rw [g, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat]
  rw [hg, hc, e1, e2, e3, e4]
  ring

theorem neg : ∃ (ι : Type) (X : ℝ → ℝ) (s : ι → ℂ) (a : ι → ℕ → ℂ) (Γ : ℕ → Finset ι),
      Expansion 1 0 1 X (fun _ => 1) s a Γ ∧ (∀ j, a j 0 = 1 ∨ a j 0 = -1) ∧
      (∀ ε : ℝ, 0 < ε → {j | -ε < (s j).re}.Infinite) ∧ ¬ Tendsto X atTop (nhds 1) := by
  refine ⟨ℕ × Bool × Bool, fun t => 1 + ∑' n, g t n, po, co,
    fun N => Finset.range N ×ˢ Finset.univ, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨n, b, σ⟩ ⟨n', b', σ'⟩ h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [po] at h1 h2
    have hpi := Real.pi_pos
    have hn : (0 : ℝ) < 2 * Real.pi * (n + 1) := by positivity
    have hn' : (0 : ℝ) < 2 * Real.pi * (n' + 1) := by positivity
    have hσ : σ = σ' := by
      cases σ <;> cases σ' <;> simp at h2 ⊢ <;> linarith
    subst hσ
    have hnn : n = n' := by
      have h3 : 2 * Real.pi * ((n : ℝ) + 1) = 2 * Real.pi * (n' + 1) := by
        cases σ <;> simp only [if_true, Bool.false_eq_true, if_false] at h2 <;> linarith
      have h4 := mul_left_cancel₀ (by positivity) h3
      exact_mod_cast add_right_cancel h4
    subst hnn
    have hb : b = b' := by
      have := al_pos n
      cases b <;> cases b' <;> simp at h1 ⊢ <;> linarith
    rw [hb]
  · rintro ⟨n, b, σ⟩
    have h1 := al_pos n
    have h2 := al_le n
    cases b <;> simp [po] <;> constructor <;> linarith
  · intro B
    obtain ⟨M, hM⟩ := exists_nat_gt B
    refine ((Finset.range M ×ˢ (Finset.univ : Finset (Bool × Bool))).finite_toSet).subset ?_
    rintro ⟨n, b, σ⟩ h
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio, Finset.coe_univ,
      Set.mem_univ, and_true]
    have h1 : |(po (n, b, σ)).im| = 2 * Real.pi * (n + 1) := by
      have : (0 : ℝ) < 2 * Real.pi * (n + 1) := by have := Real.pi_pos; positivity
      cases σ <;> simp only [po, if_true, Bool.false_eq_true, if_false, neg_one_mul, one_mul,
        abs_neg, abs_of_pos this]
    have h2 : |(po (n, b, σ)).im| ≤ B := h
    rw [h1] at h2
    have h3 := Real.pi_gt_three
    have h4 : (n : ℝ) < M := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast h4
  · intro a b h
    exact Finset.product_subset_product_left (Finset.range_mono h)
  · rintro ⟨n, b⟩
    exact ⟨n + 1, by simp⟩
  · intro t ht
    have h1 := (g_sum t ht.le).hasSum.tendsto_sum_nat.const_add 1
    have h2 := (Complex.continuous_ofReal.tendsto _).comp h1
    refine h2.congr fun N => ?_
    rw [Finset.sum_product]
    simp only [Function.comp_apply]
    rw [Finset.sum_congr rfl fun n _ => four t n]
    simp [term]
  · rintro ⟨n, b, σ⟩
    cases b <;> simp [co]
  · intro ε hε
    have h1 : Tendsto al atTop (nhds 0) := al_sum.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := (h1.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    have h2 : (Set.Ici N).Infinite := Set.Ici_infinite N
    refine (h2.image (f := fun n => ((n, false, false) : ℕ × Bool × Bool)) ?_).mono ?_
    · intro x _ y _ h
      exact congrArg Prod.fst h
    · rintro _ ⟨n, hn, rfl⟩
      have := hN n hn
      simp only [Set.mem_ofPred_eq, po, Bool.false_eq_true, if_false]
      linarith
  · intro h
    have h4 : Tendsto (fun n : ℕ => (4 : ℝ) ^ (n + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1)
    have h1 := h.comp h4
    have h2 : ∀ n : ℕ, 1 + 2 * (Real.exp (-1) - Real.exp (-2)) ≤
        1 + ∑' k, g ((4 : ℝ) ^ (n + 1)) k := by
      intro n
      have hp : (0 : ℝ) ≤ 4 ^ (n + 1) := by positivity
      have hcos : ∀ k : ℕ, Real.cos (2 * Real.pi * (k + 1) * (4 : ℝ) ^ (n + 1)) = 1 := by
        intro k
        have e : 2 * Real.pi * ((k : ℝ) + 1) * (4 : ℝ) ^ (n + 1) =
            (((k + 1) * 4 ^ (n + 1) : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [e, Real.cos_nat_mul_two_pi]
      have hg : ∀ k, 0 ≤ g ((4 : ℝ) ^ (n + 1)) k := by
        intro k
        rw [g, hcos]
        have := g_diff _ hp k
        linarith
      have h5 := (g_sum _ hp).le_tsum n (fun k _ => hg k)
      have h6 : g ((4 : ℝ) ^ (n + 1)) n = 2 * (Real.exp (-1) - Real.exp (-2)) := by
        have : al n * 4 ^ (n + 1) = 1 := by
          rw [al, ← mul_pow]; norm_num
        rw [g, hcos, mul_assoc 2 (al n), this]; norm_num
      linarith
    have h3 := ge_of_tendsto' h1 h2
    have h7 : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.2 (by norm_num)
    linarith

end W5D

theorem OMA.solution : type_of% @OMA.S_mo_123463_c2.main := ⟨W5D.pos, W5D.neg⟩
