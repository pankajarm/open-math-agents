import OMAStatements.S_mo_371820_c2
import Mathlib

namespace W371820
open Finset OMA.S_mo_371820_c2

theorem interf_nonneg {n : ℕ} {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ i j, 0 ≤ β i j)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin n) : 0 ≤ interf β x i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hβ j i) (hx j)

theorem interf_comb {n : ℕ} (β : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) (a b : ℝ)
    (i : Fin n) : interf β (a • x + b • y) i = a * interf β x i + b * interf β y i := by
  simp only [interf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem log_comb {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a * Real.log u + b * Real.log v ≤ Real.log (a * u + b * v) := by
  have := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hu) (Set.mem_Ioi.2 hv) ha hb hab
  simpa [smul_eq_mul] using this

/-- chord inequality: for `0 ≤ s ≤ c`, `(log (1 + c) / c) * s ≤ log (1 + s)`. -/
theorem chord {s c : ℝ} (hs : 0 ≤ s) (hsc : s ≤ c) :
    Real.log (1 + c) / c * s ≤ Real.log (1 + s) := by
  rcases eq_or_lt_of_le (hs.trans hsc) with h | h
  · have hs0 : s = 0 := le_antisymm (h ▸ hsc) hs
    subst hs0; simp [← h]
  · have ht0 : 0 ≤ s / c := div_nonneg hs h.le
    have ht1 : s / c ≤ 1 := (div_le_one h).2 hsc
    have := log_comb (u := 1) (v := 1 + c) one_pos (by linarith) (sub_nonneg.2 ht1) ht0
      (by ring)
    have e : (1 - s / c) * 1 + s / c * (1 + c) = 1 + s := by field_simp; ring
    rw [e, Real.log_one] at this
    calc Real.log (1 + c) / c * s = (1 - s / c) * 0 + s / c * Real.log (1 + c) := by
          field_simp; ring
      _ ≤ Real.log (1 + s) := this

theorem term_eq {t I : ℝ} (ht : 0 ≤ t) (hI : 0 ≤ I) :
    Real.log (1 + t / (1 + I)) = Real.log (1 + t + I) - Real.log (1 + I) := by
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1; field_simp; ring

theorem convex_feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) :
    Convex ℝ (feasible A p) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, fun k => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · have e : ∑ i, A k i * (a • x + b • y) i
        = a * ∑ i, A k i * x i + b * ∑ i, A k i * y i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    calc a * ∑ i, A k i * x i + b * ∑ i, A k i * y i ≤ a * p k + b * p k :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2 k) ha)
            (mul_le_mul_of_nonneg_left (hy.2 k) hb)
      _ = p k := by rw [← add_mul, hab, one_mul]

theorem concave_trivial {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) :
    ConcaveOn ℝ (feasible A p) (trivialBound (n := n)) := by
  refine ⟨convex_feasible A p, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [trivialBound, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := log_comb (u := 1 + x i) (v := 1 + y i) (by linarith [hx.1 i]) (by linarith [hy.1 i])
    ha hb hab
  have e : 1 + (a • x + b • y) i = a * (1 + x i) + b * (1 + y i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (1 - x i * 0) * hab.symm
  rw [e]; exact this

theorem concave_relax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ)
    {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ i j, 0 ≤ β i j) (c : Fin n → ℝ) :
    ConcaveOn ℝ (feasible A p) (relax β c) := by
  refine ⟨convex_feasible A p, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [relax, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hIx := interf_nonneg hβ hx.1 i
  have hIy := interf_nonneg hβ hy.1 i
  have := log_comb (u := 1 + x i + interf β x i) (v := 1 + y i + interf β y i)
    (by linarith [hx.1 i]) (by linarith [hy.1 i]) ha hb hab
  have e : 1 + (a • x + b • y) i + interf β (a • x + b • y) i
      = a * (1 + x i + interf β x i) + b * (1 + y i + interf β y i) := by
    rw [interf_comb]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (1 - x i * 0) * hab.symm
  rw [e, interf_comb]
  nlinarith [this]

theorem rate_le_relax {n : ℕ} {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ i j, 0 ≤ β i j)
    {c x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, interf β x i ≤ c i) :
    rate β x ≤ relax β c x := by
  refine Finset.sum_le_sum fun i _ => ?_
  have hI := interf_nonneg hβ hx i
  rw [term_eq (hx i) hI]
  have := chord hI (hc i)
  linarith

theorem rate_le_trivial {n : ℕ} {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ i j, 0 ≤ β i j)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) : rate β x ≤ trivialBound x := by
  refine Finset.sum_le_sum fun i _ => ?_
  have hI := interf_nonneg hβ hx i
  apply Real.log_le_log (by have := hx i; positivity)
  have : x i / (1 + interf β x i) ≤ x i := div_le_self (hx i) (by linarith)
  linarith

theorem relax_eq_rate {n : ℕ} {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ i j, 0 ≤ β i j)
    {c x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : ∀ i, interf β x i = 0 ∨ interf β x i = c i) : relax β c x = rate β x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hI := interf_nonneg hβ hx i
  rw [term_eq (hx i) hI]
  rcases h i with h0 | hc
  · rw [h0]; simp
  · rcases eq_or_lt_of_le hI with h0 | hpos
    · rw [← h0]; simp
    · rw [← hc]; field_simp

theorem isClosed_feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) :
    IsClosed (feasible A p) := by
  have : feasible A p = (⋂ i, {x : Fin n → ℝ | 0 ≤ x i}) ∩
      ⋂ k, {x : Fin n → ℝ | ∑ i, A k i * x i ≤ p k} := by
    ext x; simp [feasible]
  rw [this]
  refine IsClosed.inter (isClosed_iInter fun i => ?_) (isClosed_iInter fun k => ?_)
  · exact isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_le (by fun_prop) continuous_const

theorem continuousOn_bound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ)
    {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ i j, 0 ≤ β i j) (c : Fin n → ℝ) :
    ContinuousOn (bound β c) (feasible A p) := by
  have hI : ∀ i, Continuous fun x : Fin n → ℝ => interf β x i := by
    intro i; unfold interf; fun_prop
  unfold bound
  refine ContinuousOn.inf ?_ ?_
  · unfold relax
    refine continuousOn_finsetSum _ fun i _ => ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.log (Continuous.continuousOn (by have := hI i; fun_prop)) ?_
      intro x hx
      have := interf_nonneg hβ hx.1 i
      have := hx.1 i
      positivity
    · exact (continuous_const.mul (hI i)).continuousOn
  · unfold trivialBound
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine ContinuousOn.log (Continuous.continuousOn (by fun_prop)) ?_
    intro x hx
    have := hx.1 i
    positivity

end W371820

open Finset OMA.S_mo_371820_c2 W371820 in
theorem OMA.solution : type_of% @OMA.S_mo_371820_c2.main := by
  intro m n A p β hβ
  refine ⟨?_, ?_⟩
  · intro c hc
    have hle : ∀ x ∈ feasible A p, rate β x ≤ bound β c x := fun x hx =>
      le_min (rate_le_relax hβ hx.1 (hc x hx)) (rate_le_trivial hβ hx.1)
    refine ⟨(concave_relax A p hβ c).inf (concave_trivial A p), ?_, ?_⟩
    · exact fun x hx => ⟨hle x hx, min_le_right _ _⟩
    · intro x hx h
      refine le_antisymm ?_ (hle x hx)
      exact (min_le_left _ _).trans (relax_eq_rate hβ hx.1 h).le
  · intro pbar hpbar hgreat ⟨i₀, hp₀, hI₀⟩
    have hcap : ∀ x ∈ feasible A p, ∀ i, interf β x i ≤ interf β pbar i := fun x hx i =>
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hgreat x hx j) (hβ j i)
    have hmono : ∀ x ∈ feasible A p, ∀ i, Real.log (1 + x i) ≤ Real.log (1 + pbar i) :=
      fun x hx i => Real.log_le_log (by linarith [hx.1 i]) (by linarith [hgreat x hx i])
    refine ⟨hcap, fun x hx => Finset.sum_le_sum fun i _ => hmono x hx i, ?_⟩
    have hcomp : IsCompact (feasible A p) :=
      (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := pbar)).of_isClosed_subset
        (isClosed_feasible A p) fun x hx => ⟨fun i => hx.1 i, fun i => hgreat x hx i⟩
    obtain ⟨y, hy, hmax⟩ := hcomp.exists_isMaxOn ⟨pbar, hpbar⟩
      (continuousOn_bound A p hβ (interf β pbar))
    refine ⟨y, hy, fun x hx => hmax hx, ?_⟩
    by_cases hyp : y = pbar
    · subst hyp
      refine (min_le_left _ _).trans_lt ?_
      rw [relax_eq_rate hβ hy.1 fun i => Or.inr rfl]
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
      · have hI := interf_nonneg hβ hy.1 i
        apply Real.log_le_log (by have := hy.1 i; positivity)
        have : y i / (1 + interf β y i) ≤ y i := div_le_self (hy.1 i) (by linarith)
        linarith
      · apply Real.log_lt_log (by positivity)
        have : y i₀ / (1 + interf β y i₀) < y i₀ := div_lt_self hp₀ (by linarith)
        linarith
    · refine (min_le_right _ _).trans_lt ?_
      have : ∃ j, y j ≠ pbar j := by
        by_contra hcon
        exact hyp (funext fun j => not_not.1 fun h => hcon ⟨j, h⟩)
      obtain ⟨j, hj⟩ := this
      refine Finset.sum_lt_sum (fun i _ => hmono y hy i) ⟨j, Finset.mem_univ _, ?_⟩
      exact Real.log_lt_log (by linarith [hy.1 j])
        (by linarith [lt_of_le_of_ne (hgreat y hy j) hj])
