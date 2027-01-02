import OMAStatements.S_mo_146421_c2
import Mathlib

namespace Urn146421

open MeasureTheory Filter Topology OMA.S_mo_146421_c2

theorem iter_integral {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (μ : ℕ → ENNReal) (C : ℕ → Ω → S)
    (hstep : ∀ n (f : S → ENNReal), ∫⁻ ω, f (C (n + 1) ω) ∂P = ∫⁻ ω, step μ f (C n ω) ∂P) :
    ∀ n (f : S → ENNReal), ∫⁻ ω, f (C n ω) ∂P = ∫⁻ ω, (step μ)^[n] f (C 0 ω) ∂P := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ n ih => intro f; rw [hstep, ih, Function.iterate_succ_apply]

theorem start {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (C : ℕ → Ω → S)
    (h0 : ∀ᵐ ω ∂P, C 0 ω = (1, 1)) (h : S → ENNReal) : ∫⁻ ω, h (C 0 ω) ∂P = h (1, 1) := by
  rw [lintegral_congr_ae (h0.mono fun ω hω => by rw [hω])]
  simp

theorem frac_swap (a b : ℕ) (h : 0 < a + b) : frac (b, a) = 1 - frac (a, b) := by
  have h2 : ((a : ℝ) + b) ≠ 0 := by exact_mod_cast h.ne'
  unfold frac
  simp only
  push_cast
  rw [eq_sub_iff_add_eq, add_comm (b : ℝ) a, ← add_div, add_comm (b : ℝ) a, div_self h2]

theorem swap_step (μ : ℕ → ENNReal) (f1 f2 : S → ENNReal)
    (hf : ∀ s : S, 0 < s.1 + s.2 → f1 s = f2 s.swap) :
    ∀ n (s : S), 0 < s.1 + s.2 → (step μ)^[n] f1 s = (step μ)^[n] f2 s.swap := by
  intro n
  induction n with
  | zero => intro s hs; exact hf s hs
  | succ n ih =>
    intro s hs
    obtain ⟨a, b⟩ := s
    simp only at hs
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [step, Prod.swap_prod_mk]
    refine tsum_congr fun k => ?_
    have e1 := ih (a + k, b) (by simp only; omega)
    have e2 := ih (a, b + k) (by simp only; omega)
    simp only [Prod.swap_prod_mk] at e1 e2
    rw [e1, e2, frac_swap a b hs]
    have : (1 : ℝ) - (1 - frac (a, b)) = frac (a, b) := by ring
    rw [this, add_comm]

theorem mul_frac (a b : ℕ) (h : 0 < a + b) :
    ((a + b : ℕ) : ENNReal) * ENNReal.ofReal (frac (a, b)) = a ∧
    ((a + b : ℕ) : ENNReal) * ENNReal.ofReal (1 - frac (a, b)) = b := by
  have h' : ((a + b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have hc : ((a + b : ℕ) : ENNReal) = ENNReal.ofReal ((a + b : ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
  have r1 : ((a + b : ℕ) : ℝ) * frac (a, b) = a := by
    unfold frac; simp only; field_simp
  have r2 : ((a + b : ℕ) : ℝ) * (1 - frac (a, b)) = b := by
    rw [mul_sub, r1, mul_one]; push_cast; ring
  rw [hc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), r1, r2]
  simp

theorem step_one (f : S → ENNReal) (s : S) :
    step (fun k => if k = 1 then 1 else 0) f s =
      ENNReal.ofReal (frac s) * f (s.1 + 1, s.2) + ENNReal.ofReal (1 - frac s) * f (s.1, s.2 + 1) := by
  unfold step
  rw [tsum_eq_single 1]
  · simp
  · intro k hk; simp [hk]

theorem unif : ∀ (n : ℕ) (f : S → ENNReal),
    ((n : ENNReal) + 1) * (step (fun k => if k = 1 then 1 else 0))^[n] f (1, 1) =
      ∑ j ∈ Finset.range (n + 1), f (1 + j, 1 + n - j) := by
  intro n
  induction n with
  | zero => intro f; simp
  | succ n ih =>
    intro f
    rw [Function.iterate_succ_apply]
    set X := (step (fun k => if k = 1 then 1 else 0))^[n] (step (fun k => if k = 1 then 1 else 0) f) (1, 1)
    have h1 := ih (step (fun k => if k = 1 then 1 else 0) f)
    -- each summand
    have hs : ∀ j ∈ Finset.range (n + 1),
        ((n + 2 : ℕ) : ENNReal) * step (fun k => if k = 1 then 1 else 0) f (1 + j, 1 + n - j) =
          ((1 + j : ℕ) : ENNReal) * f (1 + j + 1, 1 + n - j) +
            ((1 + n - j : ℕ) : ENNReal) * f (1 + j, 1 + n - j + 1) := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hab : 1 + j + (1 + n - j) = n + 2 := by omega
      obtain ⟨m1, m2⟩ := mul_frac (1 + j) (1 + n - j) (by omega)
      rw [hab] at m1 m2
      rw [step_one, mul_add, ← mul_assoc, ← mul_assoc, m1, m2]
    have hsum : ((n + 2 : ℕ) : ENNReal) * ∑ j ∈ Finset.range (n + 1),
        step (fun k => if k = 1 then 1 else 0) f (1 + j, 1 + n - j) =
        ((n + 1 : ℕ) : ENNReal) * ∑ j ∈ Finset.range (n + 2), f (1 + j, 1 + (n + 1) - j) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl hs, Finset.sum_add_distrib]
      set a : ℕ → ENNReal := fun j => f (1 + j, 1 + (n + 1) - j) with ha
      have A : ∑ j ∈ Finset.range (n + 1), ((1 + j : ℕ) : ENNReal) * f (1 + j + 1, 1 + n - j) =
          ∑ j ∈ Finset.range (n + 2), (j : ENNReal) * a j := by
        rw [Finset.sum_range_succ' (fun j => (j : ENNReal) * a j)]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ha, Nat.add_comm 1 j]
        simp only
        rw [show 1 + (n + 1) - (j + 1) = 1 + n - j by omega, show 1 + (j + 1) = j + 1 + 1 by omega]
      have B : ∑ j ∈ Finset.range (n + 1), ((1 + n - j : ℕ) : ENNReal) * f (1 + j, 1 + n - j + 1) =
          ∑ j ∈ Finset.range (n + 2), ((1 + n - j : ℕ) : ENNReal) * a j := by
        rw [Finset.sum_range_succ _ (n + 1), show 1 + n - (n + 1) = 0 by omega, Nat.cast_zero, zero_mul,
          add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [ha]
        simp only
        rw [show 1 + n - j + 1 = 1 + (n + 1) - j by omega]
      rw [A, B, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← add_mul, ← Nat.cast_add]
      congr 2
      omega
    have hne : ((n + 1 : ℕ) : ENNReal) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hnt : ((n + 1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    apply (ENNReal.mul_right_inj hne hnt).1
    rw [← hsum, ← h1]
    push_cast
    ring

end Urn146421

open MeasureTheory Filter Topology OMA.S_mo_146421_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_146421_c2.main := by
  intro μ _ Ω _ P _ C Z hC _ h0 hstep hZ
  have conv : ∀ g : ℝ → ENNReal, Continuous g → (∀ x, g x ≤ 1) →
      Tendsto (fun n => (step μ)^[n] (g ∘ frac) (1, 1)) atTop (𝓝 (∫⁻ ω, g (Z ω) ∂P)) := by
    intro g hg hg1
    have e : ∀ n, (step μ)^[n] (g ∘ frac) (1, 1) = ∫⁻ ω, g (frac (C n ω)) ∂P := by
      intro n
      show _ = ∫⁻ ω, (g ∘ frac) (C n ω) ∂P
      rw [Urn146421.iter_integral P μ C hstep n (g ∘ frac), Urn146421.start P C h0]
    simp_rw [e]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (fun n => ?_) ?_ ?_
    · exact (hg.measurable.comp (measurable_of_countable frac)).comp (hC n)
    · exact Filter.Eventually.of_forall fun ω => hg1 _
    · simp
    · exact hZ.mono fun ω hω => (hg.tendsto _).comp hω
  refine ⟨fun g hg hg1 => ?_, fun hμ n f => ?_⟩
  · have hg' : Continuous (fun x => g (1 - x)) := hg.comp (continuous_const.sub continuous_id)
    have e : ∀ n, (step μ)^[n] ((fun x => g (1 - x)) ∘ frac) (1, 1) = (step μ)^[n] (g ∘ frac) (1, 1) := by
      intro n
      have := Urn146421.swap_step μ ((fun x => g (1 - x)) ∘ frac) (g ∘ frac) (fun s hs => by
        obtain ⟨a, b⟩ := s
        simp only [Function.comp, Prod.swap_prod_mk]
        rw [Urn146421.frac_swap a b hs]) n (1, 1) (by norm_num)
      simpa using this
    exact tendsto_nhds_unique (conv g hg hg1)
      ((conv _ hg' (fun x => hg1 _)).congr e)
  · subst hμ
    rw [Urn146421.iter_integral P _ C hstep n f, Urn146421.start P C h0]
    exact Urn146421.unif n f
