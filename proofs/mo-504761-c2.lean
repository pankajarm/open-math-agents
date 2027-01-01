import OMAStatements.S_mo_504761_c2
import Mathlib

namespace W4g504761
open Polynomial OMA.S_mo_504761_c2

theorem diff_add (ω : ℂ) (p q : ℂ[X]) : diff ω (p + q) = diff ω p + diff ω q := by
  simp only [diff, add_comp]; ring

theorem diff_sub (ω : ℂ) (p q : ℂ[X]) : diff ω (p - q) = diff ω p - diff ω q := by
  simp only [diff, sub_comp]; ring

theorem diff_C (ω c : ℂ) : diff ω (C c) = 0 := by simp [diff]

theorem diff_C_mul (ω c : ℂ) (p : ℂ[X]) : diff ω (C c * p) = C c * diff ω p := by
  simp only [diff, mul_comp, C_comp]; ring

theorem diff_comm (a b : ℂ) (p : ℂ[X]) : diff a (diff b p) = diff b (diff a p) := by
  have : (X + C b : ℂ[X]).comp (X + C a) = (X + C a : ℂ[X]).comp (X + C b) := by
    simp; ring
  simp only [diff, sub_comp, comp_assoc, this]; ring

theorem eval_diff (ω z : ℂ) (p : ℂ[X]) : (diff ω p).eval z = p.eval (z + ω) - p.eval z := by
  simp [diff]

theorem const_of_diff {ω : ℂ} (hω : ω ≠ 0) {p : ℂ[X]} (h : diff ω p = 0) : ∃ c, p = C c := by
  refine ⟨p.eval 0, ?_⟩
  have hn : ∀ n : ℕ, p.eval (n * ω) = p.eval 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := eval_diff ω (n * ω) p
      rw [h, eval_zero, ih] at this
      rw [← sub_eq_zero.1 this.symm]
      congr 1; push_cast; ring
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := Set.range fun n : ℕ => (n : ℂ) * ω)
  · rintro _ ⟨n, rfl⟩
    simp [hn]
  · apply Set.infinite_range_of_injective
    intro a b hab
    exact_mod_cast mul_right_cancel₀ hω hab

theorem surj {ω : ℂ} (hω : ω ≠ 0) (p : ℂ[X]) : ∃ h, diff ω h = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, diff_add _ _ _⟩
  | monomial n a =>
    let B : ℂ[X] := (Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℂ)
    have hB : B.comp (1 + X) = B + C ((n : ℂ) + 1) * X ^ n := by
      have := congrArg (Polynomial.map (algebraMap ℚ ℂ)) (Polynomial.bernoulli_comp_one_add_X (n + 1))
      rw [Polynomial.map_comp] at this
      simpa [B, nsmul_eq_mul] using this
    have hB' : ∀ z, B.eval (1 + z) = B.eval z + ((n : ℂ) + 1) * z ^ n := by
      intro z
      have := congrArg (Polynomial.eval z) hB
      simpa [eval_comp] using this
    refine ⟨C (a * ω ^ n / (n + 1)) * B.comp (C ω⁻¹ * X), ?_⟩
    apply Polynomial.funext
    intro z
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [diff_C_mul, eval_mul, eval_diff]
    simp only [eval_C, eval_comp, eval_mul, eval_X, eval_monomial]
    have e : ω⁻¹ * (z + ω) = 1 + ω⁻¹ * z := by field_simp; ring
    rw [e, hB']
    rw [mul_pow, inv_pow]
    have := pow_ne_zero n hω
    field_simp
    ring

theorem liouville {ω₁ ω₂ : ℂ} (hl : LinearIndependent ℝ ![ω₁, ω₂]) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (h1 : ∀ z, f (z + ω₁) = f z) (h2 : ∀ z, f (z + ω₂) = f z) :
    ∃ c, ∀ z, f z = c := by
  apply hf.exists_const_forall_eq_of_bounded
  let g : ℝ × ℝ → ℂ := fun x => f (x.1 * ω₁ + x.2 * ω₂)
  have hg : Continuous g := by
    have := hf.continuous
    fun_prop
  have hK : IsCompact (g '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image hg
  refine hK.isBounded.subset ?_
  rintro _ ⟨z, rfl⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hl (by simp [Complex.finrank_real_complex])
  have hz : z = (b.repr z 0 : ℝ) * ω₁ + (b.repr z 1 : ℝ) * ω₂ := by
    conv_lhs => rw [← b.sum_repr z]
    simp [b, Fin.sum_univ_two]
  set x := b.repr z 0
  set y := b.repr z 1
  refine ⟨(Int.fract x, Int.fract y), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, ?_⟩
  have p1 : Function.Periodic f ω₁ := h1
  have p2 : Function.Periodic f ω₂ := h2
  show f ((Int.fract x : ℝ) * ω₁ + (Int.fract y : ℝ) * ω₂) = f z
  rw [← p1.sub_zsmul_eq ⌊x⌋ (x := z), ← p2.sub_zsmul_eq ⌊y⌋ (x := z - ⌊x⌋ • ω₁)]
  congr 1
  conv_rhs => rw [hz]
  simp only [Int.fract, zsmul_eq_mul]
  push_cast
  ring

theorem h1_exists {ω₁ : ℂ} (ω₂ : ℂ) (h0 : ω₁ ≠ 0) (p q : ℂ[X]) (h : diff ω₂ p = diff ω₁ q) :
    ∃ c : ℂ, ∃ h, p = diff ω₁ h ∧ q = diff ω₂ h + C c := by
  obtain ⟨u, rfl⟩ := surj h0 p
  have : diff ω₁ (q - diff ω₂ u) = 0 := by rw [diff_sub, ← h, diff_comm, sub_self]
  obtain ⟨c, hc⟩ := const_of_diff h0 this
  exact ⟨c, u, rfl, by rw [← hc]; ring⟩

theorem entire_zero {ω₁ ω₂ : ℂ} (hl : LinearIndependent ℝ ![ω₁, ω₂]) (h0 : ω₁ ≠ 0) (g : ℂ → ℂ)
    (hg : Differentiable ℂ g) (c : ℂ) (h1 : ∀ z, g (z + ω₁) = g z)
    (h2 : ∀ z, g (z + ω₂) = g z + c) : c = 0 := by
  have d1 : ∀ z, deriv g (z + ω₁) = deriv g z := fun z => by
    rw [← deriv_comp_add_const]; congr 1; funext w; exact h1 w
  have d2 : ∀ z, deriv g (z + ω₂) = deriv g z := fun z => by
    rw [← deriv_comp_add_const, ← deriv_add_const (f := g) c]; congr 1; funext w; exact h2 w
  obtain ⟨a, ha⟩ := liouville hl (deriv g) hg.deriv d1 d2
  have hk : ∀ z, g z - a * z = g 0 - a * 0 := by
    intro z
    refine is_const_of_deriv_eq_zero (f := fun z => g z - a * z) (by fun_prop) (fun w => ?_) z 0
    have : HasDerivAt (fun z => g z - a * z) (deriv g w - a * 1) w :=
      (hg w).hasDerivAt.sub ((hasDerivAt_id w).const_mul a)
    rw [this.deriv, ha]; ring
  have e1 := hk ω₁
  have e2 := hk ω₂
  have f1 := h1 0
  have f2 := h2 0
  rw [zero_add] at f1 f2
  have ha0 : a = 0 := by
    have : a * ω₁ = 0 := by linear_combination f1 - e1
    exact (mul_eq_zero.1 this).resolve_right h0
  rw [ha0] at e2
  linear_combination e2 - f2

end W4g504761

open W4g504761 Polynomial OMA.S_mo_504761_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_504761_c2.main := by
  intro ω₁ ω₂ hl
  have h0 : ω₁ ≠ 0 := by simpa using hl.ne_zero 0
  refine ⟨fun p => ⟨fun h => const_of_diff h0 h.1, ?_⟩, liouville hl, ?_, ?_, ?_⟩
  · rintro ⟨c, rfl⟩; exact ⟨diff_C _ _, diff_C _ _⟩
  · intro p q h
    obtain ⟨c, u, hp, hq⟩ := h1_exists ω₂ h0 p q h
    refine ⟨c, ⟨u, hp, hq⟩, ?_⟩
    rintro c' ⟨v, hp', hq'⟩
    obtain ⟨d, hd⟩ := const_of_diff h0 (p := v - u) (by rw [diff_sub, ← hp, ← hp', sub_self])
    have h3 : diff ω₂ v - diff ω₂ u = 0 := by rw [← diff_sub, hd, diff_C]
    apply C_injective
    linear_combination hq - hq' - h3
  · rintro p q h ⟨f, hf, hfz⟩
    obtain ⟨c, u, hp, hq⟩ := h1_exists ω₂ h0 p q h
    have hc : c = 0 := by
      refine entire_zero hl h0 (fun z => f z - u.eval z) (hf.sub u.differentiable) c
        (fun z => ?_) (fun z => ?_)
      · have := (hfz z).1
        rw [hp, eval_diff] at this
        linear_combination -this
      · have := (hfz z).2
        rw [hq, eval_add, eval_diff, eval_C] at this
        linear_combination -this
    exact ⟨u, hp, by rw [hq, hc]; simp⟩
  · intro p
    obtain ⟨u, hu⟩ := surj h0 p
    exact ⟨u, 0, by rw [hu]; simp [diff]⟩
