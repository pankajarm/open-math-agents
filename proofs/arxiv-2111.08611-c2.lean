import OMAStatements.S_arxiv_2111_08611_c2
import Mathlib

/-! Proof: a one-step inequality for each sample, averaging over the sample, and induction on the number of steps. -/

namespace SEG
open OMA.S_arxiv_2111_08611_c2
open scoped RealInnerProductSpace

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}

lemma sq_add (a b : V) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_real a b
  have h2 := norm_sub_sq_real a b
  nlinarith [sq_nonneg ‖a - b‖]

lemma sq_sub (a b : V) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_add_sq_real a b
  have h2 := norm_sub_sq_real a b
  nlinarith [sq_nonneg ‖a + b‖]

/-- the weight of a sample in the constant (10) -/
noncomputable def wt (m : ℝ) : ℝ := if 0 ≤ m then m else 4 * m

lemma quad (m : ℝ) (d a : V) : wt m / 2 * ‖d‖ ^ 2 - 2 * |m| * ‖a‖ ^ 2 ≤ m * ‖d - a‖ ^ 2 := by
  have h1 := sq_sub d a
  have h2 : ‖d‖ ^ 2 ≤ 2 * ‖d - a‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
    have := sq_add (d - a) a
    rwa [sub_add_cancel] at this
  have h3 := sq_nonneg ‖a‖
  unfold wt
  split_ifs with h
  · rw [abs_of_nonneg h]; nlinarith
  · push Not at h
    rw [abs_of_neg h]; nlinarith

/-- one step, one sample -/
lemma one {f : V → V} {l m γ α : ℝ} {z : V} (hl : ∀ x y, ‖f x - f y‖ ≤ l * ‖x - y‖)
    (hm : ∀ x, m * ‖x - z‖ ^ 2 ≤ ⟪f x - f z, x - z⟫) (hγ : 0 < γ) (hs : γ * (4 * |m| + √2 * l) ≤ 1)
    (hα : 0 < α) (hα' : α ≤ 1 / 2) (x : V) :
    ‖x - (α * γ) • f (x - γ • f x) - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 - α * γ * wt m * ‖x - z‖ ^ 2 - 2 * α * γ * ⟪f z, x - z⟫ + 3 * α * γ ^ 2 * ‖f z‖ ^ 2 := by
  set a := γ • f x with ha
  set g := f (x - a) with hg
  set d := x - z with hd
  have hda : x - a - z = d - a := by rw [hd]; abel
  -- strong monotonicity at the extrapolated point
  have h1 : γ * (wt m / 2 * ‖d‖ ^ 2 - 2 * |m| * ‖a‖ ^ 2) ≤ γ * ⟪g - f z, d - a⟫ := by
    have := hm (x - a)
    rw [hda] at this
    exact mul_le_mul_of_nonneg_left ((quad m d a).trans this) hγ.le
  -- Lipschitz bound
  have h2 : ‖γ • g - a‖ ^ 2 ≤ (γ * l) ^ 2 * ‖a‖ ^ 2 := by
    have e : γ • g - a = γ • (g - f x) := by rw [ha, smul_sub]
    have h := hl (x - a) x
    have e2 : x - a - x = -a := by abel
    rw [e2, norm_neg] at h
    rw [e, norm_smul, Real.norm_of_nonneg hγ.le, ← mul_pow, mul_assoc]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h hγ.le) 2
  have h3 := sq_sub (γ • g - a) (γ • f z)
  have h4 : ‖γ • g‖ ^ 2 ≤ 2 * ‖γ • g - γ • f z‖ ^ 2 + 2 * ‖γ • f z‖ ^ 2 := by
    have := sq_add (γ • g - γ • f z) (γ • f z)
    rwa [sub_add_cancel] at this
  have h5 := norm_sub_sq_real (γ • g - γ • f z) a
  have e5 : γ • g - γ • f z - a = γ • g - a - γ • f z := by abel
  rw [e5] at h5
  -- the stepsize condition
  have h6 : 0 ≤ (1 - 4 * |m| * γ - 2 * (γ * l) ^ 2) * ‖a‖ ^ 2 := by
    by_cases ha0 : ‖a‖ = 0
    · rw [ha0]; simp
    · have hl0 : 0 ≤ l := by
        have h := hl (x - a) x
        have e2 : x - a - x = -a := by abel
        rw [e2, norm_neg] at h
        have hpos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0)
        exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) hpos
      refine mul_nonneg ?_ (sq_nonneg _)
      have hq : (√2 * (γ * l)) ^ 2 = 2 * (γ * l) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have hq0 : 0 ≤ √2 * (γ * l) := by positivity
      have hm0 : 0 ≤ 4 * |m| * γ := by positivity
      have hs' : 4 * |m| * γ + √2 * (γ * l) ≤ 1 := by linarith
      nlinarith
  -- inner products
  clear_value d g a
  have i1 : ⟪γ • g, d⟫ = γ * ⟪f z, d⟫ + γ * ⟪g - f z, d - a⟫ + ⟪γ • g - γ • f z, a⟫ := by
    rw [← smul_sub, real_inner_smul_left, real_inner_smul_left, inner_sub_right, inner_sub_left, inner_sub_left]
    ring
  have e : x - (α * γ) • g - z = d - α • (γ • g) := by rw [hd, smul_smul]; abel
  have h7 := norm_sub_sq_real d (α • (γ • g))
  rw [real_inner_smul_right, real_inner_comm, i1, norm_smul, Real.norm_of_nonneg hα.le, mul_pow] at h7
  have h8 : ‖γ • f z‖ ^ 2 = γ ^ 2 * ‖f z‖ ^ 2 := by rw [norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
  rw [e, h7]
  have hT : γ * (wt m / 2 * ‖d‖ ^ 2) + 1 / 4 * ‖γ • g‖ ^ 2 - 3 / 2 * (γ ^ 2 * ‖f z‖ ^ 2) ≤
      γ * ⟪g - f z, d - a⟫ + ⟪γ • g - γ • f z, a⟫ := by
    rw [h8] at h3 h4
    nlinarith
  have hT' := mul_le_mul_of_nonneg_left hT (by linarith : 0 ≤ 2 * α)
  have h9 : α ^ 2 * ‖γ • g‖ ^ 2 ≤ α / 2 * ‖γ • g‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  nlinarith

lemma muBar_eq (μ : Fin n → ℝ) : muBar μ = (n : ℝ)⁻¹ * ∑ i, wt (μ i) := rfl

/-- averaging the one-step inequality -/
lemma avg {F : Fin n → V → V} {ℓ μ : Fin n → ℝ} {z : V} {γ α : ℝ} (h : Setup F ℓ μ z γ) (hn : 0 < n)
    (hα : 0 < α) (hα' : α ≤ 1 / 2) (x : V) :
    (n : ℝ)⁻¹ * ∑ i, ‖step F γ α x i - z‖ ^ 2 ≤
      (1 - α * γ * muBar μ) * ‖x - z‖ ^ 2 + 3 * α * γ ^ 2 * sigmaSq F z := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    one (h.lip i) (h.mono i) h.γ_pos (h.stepsize i) hα hα' x
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hn'.le)
  refine h2.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum, ← sum_inner, h.zero, inner_zero_left, muBar_eq, sigmaSq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma exp_succ (F : Fin n → V → V) (γ α : ℝ) (x z : V) (K : ℕ) :
    expSqDist F γ α x z (K + 1) = (n : ℝ)⁻¹ * ∑ i, expSqDist F γ α (step F γ α x i) z K := by
  simp only [expSqDist]
  rw [← (Fin.consEquiv (fun _ : Fin (K + 1) => Fin n)).sum_comp, Fintype.sum_prod_type, ← Finset.mul_sum, ← mul_assoc,
    pow_succ, mul_inv, mul_comm ((n : ℝ) ^ K)⁻¹]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  simp [iterate, Fin.consEquiv, List.ofFn_succ]

lemma rate_le {F : Fin n → V → V} {ℓ μ : Fin n → ℝ} {z : V} {γ α : ℝ} (h : Setup F ℓ μ z γ) (hn : 0 < n)
    (hl : ∀ i, 0 ≤ ℓ i) (hα : 0 < α) (hα' : α ≤ 1 / 2) : α * γ * muBar μ ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ i, γ * wt (μ i) ≤ 1 := by
    intro i
    have h2 := h.stepsize i
    have h3 : 0 ≤ √2 * ℓ i := mul_nonneg (Real.sqrt_nonneg _) (hl i)
    have h4 : wt (μ i) ≤ 4 * |μ i| + √2 * ℓ i := by
      have := le_abs_self (μ i)
      have := abs_nonneg (μ i)
      unfold wt; split_ifs <;> linarith
    exact (mul_le_mul_of_nonneg_left h4 h.γ_pos.le).trans h2
  have h5 : γ * muBar μ ≤ 1 := by
    rw [muBar_eq]
    have : ∑ i, γ * wt (μ i) ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => h1 i
    rw [← Finset.mul_sum] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    calc γ * ((n : ℝ)⁻¹ * ∑ i, wt (μ i)) = (n : ℝ)⁻¹ * (γ * ∑ i, wt (μ i)) := by ring
      _ ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hn'.le)
      _ = 1 := inv_mul_cancel₀ hn'.ne'
  have h6 : 0 < γ * muBar μ := mul_pos h.γ_pos h.mu_pos
  nlinarith

lemma bound {F : Fin n → V → V} {ℓ μ : Fin n → ℝ} {z : V} {γ α : ℝ} (h : Setup F ℓ μ z γ) (hn : 0 < n)
    (hα : 0 < α) (hα' : α ≤ 1 / 2) (hr : α * γ * muBar μ ≤ 1) (K : ℕ) : ∀ x : V,
    expSqDist F γ α x z K ≤ (1 - α * γ * muBar μ) ^ K * ‖x - z‖ ^ 2 + 3 * γ * sigmaSq F z / muBar μ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ : 0 ≤ sigmaSq F z := mul_nonneg (inv_nonneg.2 hn'.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hμ := h.mu_pos
  have hγ := h.γ_pos
  set c := 3 * γ * sigmaSq F z / muBar μ with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : 3 * α * γ ^ 2 * sigmaSq F z = α * γ * muBar μ * c := by rw [hc]; field_simp
  set ρ := α * γ * muBar μ with hρ
  have hρ0 : 0 < ρ := by positivity
  -- a slightly stronger bound
  have key : ∀ K : ℕ, ∀ x : V, expSqDist F γ α x z K ≤ (1 - ρ) ^ K * ‖x - z‖ ^ 2 + (1 - (1 - ρ) ^ K) * c := by
    intro K
    induction K with
    | zero => intro x; simp [expSqDist, iterate]
    | succ K ih =>
      intro x
      rw [exp_succ]
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => ih (step F γ α x i)
      refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hn'.le)).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_left (avg h hn hα hα' x) (pow_nonneg (sub_nonneg.2 hr) K)
      rw [hc1] at h2
      have h3 : (n : ℝ)⁻¹ * ((n : ℝ) * ((1 - (1 - ρ) ^ K) * c)) = (1 - (1 - ρ) ^ K) * c := by
        rw [← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]
      rw [mul_add, h3]
      have h4 : (n : ℝ)⁻¹ * ((1 - ρ) ^ K * ∑ i, ‖step F γ α x i - z‖ ^ 2) =
        (1 - ρ) ^ K * ((n : ℝ)⁻¹ * ∑ i, ‖step F γ α x i - z‖ ^ 2) := by ring
      rw [h4, pow_succ]
      linarith
  intro x
  refine (key K x).trans ?_
  have h5 : 0 ≤ (1 - ρ) ^ K * c := mul_nonneg (pow_nonneg (sub_nonneg.2 hr) K) hc0
  linarith

end

lemma instance_ok : ∃ (F : Fin 2 → ℝ → ℝ) (ℓ μ : Fin 2 → ℝ) (γ : ℝ), Setup F ℓ μ 0 γ ∧ 0 < sigmaSq F 0 ∧ μ 1 < 0 ∧
    ¬ Monotone (F 1) := by
  refine ⟨![fun x => 10 * x + 1, fun x => -x - 1], ![10, 1], ![10, -1], 1 / 60, ⟨?_, ?_, ?_, by norm_num, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two]
  · intro i x y
    fin_cases i
    · have e : 10 * x + 1 - (10 * y + 1) = 10 * (x - y) := by ring
      simp [Real.norm_eq_abs, e]
    · have e : -x - 1 - (-y - 1) = -(x - y) := by ring
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, e, abs_neg, one_mul]
      exact le_rfl
  · intro i x
    fin_cases i
    · simp; nlinarith
    · simp; nlinarith
  · have h2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    intro i
    fin_cases i
    · simp; nlinarith
    · simp; nlinarith
  · simp [muBar, Fin.sum_univ_two]; norm_num
  · simp [sigmaSq, Fin.sum_univ_two]
  · simp
  · intro h
    have := h (show (0 : ℝ) ≤ 1 by norm_num)
    norm_num at this

end SEG

open SEG in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_08611_c2.main := by
  refine ⟨?_, instance_ok⟩
  intro V _ _ n F ℓ μ z γ α h hα hα' x₀ K
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have := h.mu_pos
      simp [OMA.S_arxiv_2111_08611_c2.muBar] at this
    · exact h0
  by_cases hl : ∀ i, 0 ≤ ℓ i
  · exact bound h hn hα hα' (rate_le h hn hl hα hα') K x₀
  · -- a negative Lipschitz constant forces the space to be trivial
    push Not at hl
    obtain ⟨i, hi⟩ := hl
    have hsub : ∀ x y : V, x = y := by
      intro x y
      by_contra hxy
      have h1 := h.lip i x y
      have h2 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
      nlinarith [norm_nonneg (F i x - F i y)]
    have e1 : ∀ x y : V, ‖x - y‖ = 0 := fun x y => by rw [hsub x y, sub_self, norm_zero]
    have e2 : ∀ x : V, ‖x‖ = 0 := fun x => by rw [hsub x 0, norm_zero]
    simp [OMA.S_arxiv_2111_08611_c2.expSqDist, OMA.S_arxiv_2111_08611_c2.sigmaSq, e2]
