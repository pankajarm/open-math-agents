import OMAStatements.S_mo_42484_c2
import Mathlib

namespace P3f
open OMA.S_mo_42484_c2

/-- functions with an antidifference in `Target` -/
noncomputable def V : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ F ∈ Target, ∀ x : ℝ, 0 < x → F (x + 1) - F x = f x}
  zero_mem' := ⟨0, Target.zero_mem, by simp⟩
  add_mem' := by
    rintro f g ⟨F, hF, h1⟩ ⟨G, hG, h2⟩
    refine ⟨F + G, Target.add_mem hF hG, fun x hx => ?_⟩
    simp only [Pi.add_apply]; rw [← h1 x hx, ← h2 x hx]; ring
  smul_mem' := by
    rintro c f ⟨F, hF, h1⟩
    refine ⟨c • F, Target.smul_mem c hF, fun x hx => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]; rw [← h1 x hx]; ring

noncomputable def e (n : ℕ) (a : ℝ) : ℝ → ℝ := fun x => x ^ n * Real.exp (a * x)

theorem e_mem (n : ℕ) (a : ℝ) : e n a ∈ Target := Submodule.subset_span (Or.inl ⟨n, a, rfl⟩)

theorem de (n : ℕ) (a : ℝ) : (fun x => e n a (x + 1) - e n a x) ∈ V := ⟨_, e_mem n a, fun _ _ => rfl⟩

theorem de_eq (n : ℕ) (a : ℝ) : (fun x => e n a (x + 1) - e n a x) =
    (Real.exp a - 1) • e n a + ∑ k ∈ Finset.range n, (Real.exp a * (n.choose k)) • e k a := by
  funext x
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
  rw [add_pow, Finset.sum_range_succ, mul_add, mul_one, Real.exp_add]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
  have : ∑ k ∈ Finset.range n, Real.exp a * (n.choose k : ℝ) * (x ^ k * Real.exp (a * x))
      = (∑ k ∈ Finset.range n, x ^ k * (n.choose k : ℝ)) * (Real.exp (a * x) * Real.exp a) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun k _ => by ring)
  rw [this]; ring

theorem e_V (a : ℝ) (n : ℕ) : e n a ∈ V := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases ha : a = 0
  · subst ha
    have h := de (n + 1) 0
    rw [de_eq, Finset.sum_range_succ] at h
    simp only [Real.exp_zero, sub_self, zero_smul, zero_add, one_mul] at h
    have h2 : ∑ k ∈ Finset.range n, ((n + 1).choose k : ℝ) • e k 0 ∈ V :=
      V.sum_mem (fun k hk => V.smul_mem _ (ih k (Finset.mem_range.1 hk)))
    have h3 := (V.add_mem_iff_right h2).1 h
    have hc : (((n + 1).choose n : ℕ) : ℝ) ≠ 0 := by
      rw [Nat.choose_succ_self_right]; positivity
    exact (V.smul_mem_iff hc).1 h3
  · have h := de n a
    rw [de_eq] at h
    have h2 : ∑ k ∈ Finset.range n, (Real.exp a * (n.choose k : ℝ)) • e k a ∈ V :=
      V.sum_mem (fun k hk => V.smul_mem _ (ih k (Finset.mem_range.1 hk)))
    have h3 := (V.add_mem_iff_left h2).1 h
    have hc : Real.exp a - 1 ≠ 0 := by
      rw [sub_ne_zero]; intro h; exact ha (Real.exp_eq_one_iff a |>.1 h)
    exact (V.smul_mem_iff hc).1 h3

noncomputable def g : ℝ → ℝ := fun t => Real.log (Real.Gamma t)

theorem g_smooth (x : ℝ) (hx : 0 < x) (n : ℕ) : ContDiffAt ℝ n g x := by
  have h1 : AnalyticAt ℂ Complex.Gamma (x : ℂ) := by
    have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    refine DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re}) ?_ (ho.mem_nhds (by simpa using hx))
    intro z hz
    refine (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro m hm
    have hz' : 0 < z.re := hz
    rw [hm] at hz'
    simp at hz'
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h2 : ContDiffAt ℝ n Real.Gamma x := (h1.contDiffAt (n := n)).real_of_complex
  exact h2.log (Real.Gamma_pos_of_pos hx).ne'

theorem g_step (k : ℕ) (x : ℝ) (hx : 0 < x) :
    iteratedDeriv k g (x + 1) - iteratedDeriv k g x = iteratedDeriv k Real.log x := by
  have h1 : iteratedDeriv k (fun t => g (t + 1)) x = iteratedDeriv k g (x + 1) := by
    rw [iteratedDeriv_comp_add_const]
  have h2 : (fun t => g (t + 1)) =ᶠ[nhds x] g + Real.log := by
    filter_upwards [lt_mem_nhds hx] with t ht
    simp only [g, Pi.add_apply]
    rw [Real.Gamma_add_one ht.ne', Real.log_mul ht.ne' (Real.Gamma_pos_of_pos ht).ne', add_comm]
  rw [← h1, h2.iteratedDeriv_eq, iteratedDeriv_add (g_smooth x hx k) (Real.contDiffAt_log.2 hx.ne')]
  ring

theorem log_der (m : ℕ) (x : ℝ) :
    iteratedDeriv (m + 1) Real.log x = (-1) ^ m * m.factorial * (1 / x ^ (m + 1)) := by
  rw [iteratedDeriv_succ', Real.deriv_log', iteratedDeriv_eq_iterate]
  have := iter_deriv_inv m x
  rw [this]
  congr 1
  rw [show (-1 - m : ℤ) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]

theorem gk_V (c : ℝ) (hc : 0 ≤ c) (k : ℕ) (f : ℝ → ℝ)
    (h : ∀ x, 0 < x → f x = iteratedDeriv k Real.log (x + c)) : f ∈ V := by
  refine ⟨fun x => iteratedDeriv k g (x + c), Submodule.subset_span (Or.inr ⟨c, k, hc, rfl⟩), ?_⟩
  intro x hx
  rw [h x hx, ← g_step k (x + c) (by linarith), show x + c + 1 = x + 1 + c by ring]

end P3f

open OMA.S_mo_42484_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_42484_c2.main := by
  intro f hf
  have : Summand ≤ P3f.V := by
    refine Submodule.span_le.2 ?_
    rintro f ((⟨n, a, rfl⟩ | ⟨c, hc, rfl⟩) | ⟨c, m, hc, rfl⟩)
    · exact P3f.e_V a n
    · exact P3f.gk_V c hc 0 _ (fun x _ => by rw [iteratedDeriv_zero])
    · have h1 := P3f.gk_V c hc (m + 1) ((((-1) ^ m * m.factorial : ℝ)) • fun x => 1 / (x + c) ^ (m + 1))
        (fun x _ => by rw [P3f.log_der]; rfl)
      refine (P3f.V.smul_mem_iff ?_).1 h1
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast m.factorial_ne_zero)
  exact this hf
