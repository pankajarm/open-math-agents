import OMAStatements.S_mo_438707_c2
import Mathlib

namespace P438707
open OMA.S_mo_438707_c2
open scoped Matrix.Norms.Elementwise Topology

variable {d N : ℕ}

lemma tr_deriv {A B : ℝ → Mat N} {A' B' : Mat N} {t : ℝ} (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s => (A s * B s).trace) ((A t * B').trace + (A' * B t).trace) t := by
  have a : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t := fun i j =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hA i) j
  have b : ∀ i j, HasDerivAt (fun s => B s i j) (B' i j) t := fun i j =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hB i) j
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  have := (a i j).mul (b j i)
  rw [add_comm] at this
  exact this

lemma pair_deriv {m : ℕ} {x : Fin m → ℝ → E d} {P : Fin m → ℝ → Mat N} {x' : Fin m → E d}
    {P' : Fin m → Mat N} {t : ℝ} (hx : ∀ k, HasDerivAt (x k) (x' k) t)
    (hP : ∀ k, HasDerivAt (P k) (P' k) t) (F : E d → Mat N) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    HasDerivAt (fun s => pair m (fun k => x k s) (fun k => P k s) F)
      ((1 / (m : ℝ)) * ∑ k, ((P k t * fderiv ℝ F (x k t) (x' k)).trace + (P' k * F (x k t)).trace)) t := by
  unfold pair
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun k _ => tr_deriv (hP k) ?_)
  exact ((hF.differentiable (by simp)) (x k t)).hasFDerivAt.comp_hasDerivAt t (hx k)

lemma sep {m : ℕ} (y : Fin m → E d) (k : Fin m) (hy : ∀ l, l ≠ k → y l ≠ y k) :
    ∃ f : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ f (y k) = 1 ∧ fderiv ℝ f (y k) = 0 ∧
      ∀ l, l ≠ k → f =ᶠ[𝓝 (y l)] 0 := by
  have hs : (y '' {l | l ≠ k})ᶜ ∈ 𝓝 (y k) := by
    apply (Set.toFinite _).isClosed.isOpen_compl.mem_nhds
    rintro ⟨l, hl, h⟩
    exact hy l hl h
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hs
  refine ⟨f, h3, h2, h5, ?_, fun l hl => ?_⟩
  · apply IsLocalMax.fderiv_eq_zero
    refine Filter.Eventually.of_forall fun z => ?_
    rw [h5]; exact (h4 ⟨z, rfl⟩).2
  · rw [← notMem_tsupport_iff_eventuallyEq]
    exact fun h => h1 h ⟨l, hl, rfl⟩

/-- Testing at one point. -/
lemma test {m : ℕ} (y : Fin m → E d) (P Q Q' : Fin m → Mat N) (a a' : Fin m → E d)
    (h : ∀ F : E d → Mat N, ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
      ∑ k, ((P k * fderiv ℝ F (y k) (a k)).trace + (Q k * F (y k)).trace) =
      ∑ k, ((P k * fderiv ℝ F (y k) (a' k)).trace + (Q' k * F (y k)).trace))
    (k : Fin m) (hy : ∀ l, l ≠ k → y l ≠ y k) (hP : P k ≠ 0) : a k = a' k ∧ Q k = Q' k := by
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := sep y k hy
  have gen : ∀ (g : E d → ℝ) (A : Mat N), ContDiff ℝ (⊤ : ℕ∞) g → 
      fderiv ℝ g (y k) (a k) * (P k * A).trace + g (y k) * f (y k) * (Q k * A).trace =
      fderiv ℝ g (y k) (a' k) * (P k * A).trace + g (y k) * f (y k) * (Q' k * A).trace := by
    intro g A hg
    have hd : ∀ z, HasFDerivAt (fun z => (f z * g z) • A)
        ((f z • fderiv ℝ g z + g z • fderiv ℝ f z).smulRight A) z := fun z =>
      (((f1.differentiable (by simp)) z).hasFDerivAt.mul
        ((hg.differentiable (by simp)) z).hasFDerivAt).smul_const A
    have h1 := h (fun z => (f z * g z) • A) ((f1.mul hg).smul contDiff_const)
      ((f2.mul_right (f' := g)).smul_right (f' := fun _ => A))
    have z0 : ∀ l, l ≠ k → f (y l) = 0 ∧ fderiv ℝ f (y l) = 0 := fun l hl =>
      ⟨(f5 l hl).eq_of_nhds, by rw [(f5 l hl).fderiv_eq]; simp⟩
    rw [Finset.sum_eq_single k, Finset.sum_eq_single k] at h1
    · rw [(hd (y k)).fderiv] at h1
      simpa [f3, f4, mul_comm] using h1
    · intro l _ hl
      rw [(hd (y l)).fderiv]; simp [z0 l hl]
    · simp
    · intro l _ hl
      rw [(hd (y l)).fderiv]; simp [z0 l hl]
    · simp
  constructor
  · have h1 := gen (fun z => inner ℝ (a k - a' k) (z - y k)) (P k).transpose
      (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const))
    have h2 : HasFDerivAt (fun z : E d => inner ℝ (a k - a' k) (z - y k)) (innerSL ℝ (a k - a' k)) (y k) :=
      ((innerSL ℝ (a k - a' k)).hasFDerivAt).comp (y k) ((hasFDerivAt_id (y k)).sub_const (y k))
    rw [h2.fderiv] at h1
    simp only [sub_self, inner_zero_right, zero_mul, add_zero, innerSL_apply_apply] at h1
    have h3 : (P k * (P k).transpose).trace ≠ 0 := by
      intro h0
      apply hP
      have := Matrix.trace_mul_conjTranspose_self_eq_zero_iff (A := P k)
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
      exact this.1 h0
    have h4 := mul_right_cancel₀ h3 h1
    rw [← sub_eq_zero, ← inner_sub_right, inner_self_eq_zero] at h4
    exact sub_eq_zero.1 h4
  · rw [Matrix.ext_iff_trace_mul_right]
    intro A
    have h1 := gen (fun _ => 1) A contDiff_const
    simpa [f3] using h1

lemma ex_deriv (f : ℝ → Mat N) (t : ℝ) (h : DifferentiableAt ℝ f t) : ∃ A : Mat N, HasDerivAt f A t := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L 1, ?_⟩
  have := HasFDerivAt.hasDerivAt (f := f) (f' := L) (x := t) hL
  first
    | exact this
    | convert this

end P438707

theorem OMA.solution : type_of% @OMA.S_mo_438707_c2.main := by
  intro d N m x P v R hx hP hne hs
  constructor
  · intro h k t
    choose P' hP' using fun k => P438707.ex_deriv (P k) t (hP k t)
    have hm : (1 / (m : ℝ)) ≠ 0 := by
      have : 0 < m := k.pos
      positivity
    have := P438707.test (fun k => x k t) (fun k => P k t) P'
      (fun k => OMA.S_mo_438707_c2.react (R t (x k t)) (P k t)) (fun k => deriv (x k) t)
      (fun k => v t (x k t)) (fun F h1 h2 => by
        have e1 := P438707.pair_deriv (fun k => (hx k t).hasDerivAt) hP' F h1
        exact mul_left_cancel₀ hm (e1.unique (h t F h1 h2))) k (fun l hl => hne t l k hl) (hs k t).2
    exact ⟨this.1 ▸ (hx k t).hasDerivAt, this.2 ▸ hP' k⟩
  · intro h t F h1 _
    exact P438707.pair_deriv (fun k => (h k t).1) (fun k => (h k t).2) F h1
