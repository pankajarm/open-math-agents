import OMAStatements.S_mo_4266_c2
import Mathlib

namespace Mo4266C2Proof

open intervalIntegral

lemma step2 (lam : ℝ) (f : ℝ → ℝ) (h : ∀ x, deriv (deriv f) x = -lam * f x) (j : ℕ) :
    iteratedDeriv (j + 2) f = fun x => -lam * iteratedDeriv j f x := by
  have hdd : deriv (deriv f) = fun x => -lam * f x := funext h
  funext x
  rw [iteratedDeriv_succ', iteratedDeriv_succ', hdd, iteratedDeriv_const_mul_field]

lemma energy (a b lam : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h : ∀ x, deriv (deriv f) x = -lam * f x)
    (hbd : (f a = 0 ∧ f b = 0) ∨ (deriv f a = 0 ∧ deriv f b = 0)) :
    ∫ x in a..b, (deriv f x) ^ 2 = lam * ∫ x in a..b, f x ^ 2 := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hf1 : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by simpa using hf.iterate_deriv 1
  have hd1 : Differentiable ℝ (deriv f) := hf1.differentiable (by simp)
  have hc1 : Continuous (deriv f) := hf1.continuous
  have hc2 : Continuous (deriv (deriv f)) := by simpa using (hf.iterate_deriv 2).continuous
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := f) (v := deriv f) (u' := deriv f) (v' := deriv (deriv f))
    (fun x _ => (hd x).hasDerivAt) (fun x _ => (hd1 x).hasDerivAt)
    (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
  have hb0 : f b * deriv f b - f a * deriv f a = 0 := by
    rcases hbd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  rw [hb0] at ibp
  have e1 : (∫ x in a..b, f x * deriv (deriv f) x) = -lam * ∫ x in a..b, f x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext x; rw [h x]; ring
  have e2 : (∫ x in a..b, (deriv f x) ^ 2) = ∫ x in a..b, deriv f x * deriv f x := by
    congr 1; funext x; ring
  rw [e2]; linarith

lemma norms (a b lam : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h : ∀ x, deriv (deriv f) x = -lam * f x)
    (hbd : (f a = 0 ∧ f b = 0) ∨ (deriv f a = 0 ∧ deriv f b = 0))
    (h1 : ∫ x in a..b, f x ^ 2 = 1) :
    ∀ j : ℕ, ∫ x in a..b, (iteratedDeriv j f x) ^ 2 = lam ^ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => simpa using h1
    | 1, _ => simpa [iteratedDeriv_one, h1] using energy a b lam f hf h hbd
    | k + 2, ih =>
      rw [step2 lam f h k]
      have hk := ih k (by omega)
      have e : (fun x => (-lam * iteratedDeriv k f x) ^ 2)
          = fun x => lam ^ 2 * (iteratedDeriv k f x) ^ 2 := by
        funext x; ring
      simp only [e, intervalIntegral.integral_const_mul, hk]
      ring

end Mo4266C2Proof

open Mo4266C2Proof in
theorem OMA.solution : type_of% @OMA.S_mo_4266_c2.main := by
  intro a b lam f _hab hf h hbd h1
  have hn := norms a b lam f hf h hbd h1
  have hs : ∀ s : ℕ, OMA.S_mo_4266_c2.sobolevSq s a b f = ∑ j ∈ Finset.range (s + 1), lam ^ j := by
    intro s
    unfold OMA.S_mo_4266_c2.sobolevSq
    exact Finset.sum_congr rfl (fun j _ => hn j)
  refine ⟨hn, hs, ?_⟩
  intro s hl
  rw [hs s]
  constructor
  · exact Finset.single_le_sum (f := fun j => lam ^ j)
      (fun j _ => by positivity) (Finset.self_mem_range_succ s)
  · have hle : ∀ j ∈ Finset.range (s + 1), lam ^ j ≤ lam ^ s := fun j hj =>
      pow_le_pow_right₀ hl (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    calc ∑ j ∈ Finset.range (s + 1), lam ^ j
        ≤ ∑ _j ∈ Finset.range (s + 1), lam ^ s := Finset.sum_le_sum hle
      _ = (s + 1) * lam ^ s := by simp
