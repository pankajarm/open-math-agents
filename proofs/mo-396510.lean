import OMAStatements.S_mo_396510
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

open scoped ContDiff

noncomputable def w6Gb (a b c d : ℝ) (m : ℤ) (g : ℝ → ℝ) : ℝ → ℝ :=
  fun w => (c * w + d) ^ (m - 1) * g ((a * w + b) / (c * w + d))

lemma w6_zpow_cd (m : ℤ) (x : ℝ) (hx : x ≠ 0) (k : ℕ) :
    ContDiffAt ℝ k (fun x : ℝ => x ^ m) x := by
  rcases m with m | m
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]
    fun_prop
  · simp only [zpow_negSucc]
    exact ContDiffAt.inv (by fun_prop) (pow_ne_zero _ hx)

lemma w6_G_cd (a b c d : ℝ) (m : ℤ) (g : ℝ → ℝ) (k : ℕ) (hg : ContDiff ℝ k g) (w : ℝ)
    (hw : c * w + d ≠ 0) : ContDiffAt ℝ k (w6Gb a b c d m g) w := by
  have h1 : ContDiffAt ℝ k (fun v : ℝ => (c * v + d) ^ (m - 1)) w :=
    (w6_zpow_cd (m - 1) (c * w + d) hw k).comp (f := fun v : ℝ => c * v + d) w (by fun_prop)
  have h2 : ContDiffAt ℝ k (fun v : ℝ => g ((a * v + b) / (c * v + d))) w :=
    hg.contDiffAt.comp w (ContDiffAt.div (by fun_prop) (by fun_prop) hw)
  exact h1.mul h2

lemma w6_G_deriv (a b c d : ℝ) (hdet : a * d - b * c = 1) (m : ℤ) (g : ℝ → ℝ)
    (hg : Differentiable ℝ g) (w : ℝ) (hw : c * w + d ≠ 0) :
    HasDerivAt (w6Gb a b c d m g)
      (((m : ℝ) - 1) * c * w6Gb a b c d (m - 1) g w + w6Gb a b c d (m - 2) (deriv g) w) w := by
  have hl : HasDerivAt (fun v : ℝ => c * v + d) c w := by
    simpa using ((hasDerivAt_id w).const_mul c).add_const d
  have hl2 : HasDerivAt (fun v : ℝ => a * v + b) a w := by
    simpa using ((hasDerivAt_id w).const_mul a).add_const b
  have h1 : HasDerivAt (fun v : ℝ => (c * v + d) ^ (m - 1))
      (((m - 1 : ℤ) : ℝ) * (c * w + d) ^ (m - 1 - 1) * c) w := by
    have := (hasDerivAt_zpow (m - 1) (c * w + d) (Or.inl hw)).comp w hl
    exact this
  have h2 : HasDerivAt (fun v : ℝ => (a * v + b) / (c * v + d))
      ((a * (c * w + d) - (a * w + b) * c) / (c * w + d) ^ 2) w := hl2.div hl hw
  have h3 : HasDerivAt (fun v : ℝ => g ((a * v + b) / (c * v + d)))
      (deriv g ((a * w + b) / (c * w + d)) *
        ((a * (c * w + d) - (a * w + b) * c) / (c * w + d) ^ 2)) w :=
    (hg _).hasDerivAt.comp w h2
  have h4 := h1.mul h3
  have key : ((m - 1 : ℤ) : ℝ) * (c * w + d) ^ (m - 1 - 1) * c * g ((a * w + b) / (c * w + d)) +
      (c * w + d) ^ (m - 1) * (deriv g ((a * w + b) / (c * w + d)) *
        ((a * (c * w + d) - (a * w + b) * c) / (c * w + d) ^ 2)) =
      ((m : ℝ) - 1) * c * w6Gb a b c d (m - 1) g w + w6Gb a b c d (m - 2) (deriv g) w := by
    have hnum : a * (c * w + d) - (a * w + b) * c = 1 := by linear_combination hdet
    rw [hnum]
    simp only [w6Gb]
    have hz : (c * w + d) ^ (m - 1) = (c * w + d) ^ (m - 2 - 1) * (c * w + d) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add₀ hw]; congr 1; push_cast; ring
    rw [hz]
    push_cast
    field_simp
  exact h4.congr_deriv key

lemma w6_bol (a b c d : ℝ) (hdet : a * d - b * c = 1) :
    ∀ n : ℕ, (∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → ∀ w, c * w + d ≠ 0 →
      iteratedDeriv n (w6Gb a b c d n g) w = w6Gb a b c d (-(n:ℤ)) (iteratedDeriv n g) w) ∧
      (∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → ∀ w, c * w + d ≠ 0 →
      iteratedDeriv (n+1) (w6Gb a b c d ((n+1 : ℕ) : ℤ) g) w =
        w6Gb a b c d (-((n+1 : ℕ) : ℤ)) (iteratedDeriv (n+1) g) w) := by
  have hU : IsOpen {v : ℝ | c * v + d ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  intro n
  induction n with
  | zero =>
    constructor
    · intro g hg w hw
      simp [w6Gb]
    · intro g hg w hw
      have hgd : Differentiable ℝ g := (contDiff_infty_iff_deriv.mp hg).1
      simp only [zero_add, iteratedDeriv_one, Nat.cast_one]
      rw [(w6_G_deriv a b c d hdet _ g hgd w hw).deriv]
      norm_num [w6Gb]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    intro g hg w hw
    have hgd : Differentiable ℝ g := (contDiff_infty_iff_deriv.mp hg).1
    have hdg : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
    rw [iteratedDeriv_succ']
    have e1 : ((n + 1 + 1 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((n + 1 + 1 : ℕ) : ℤ) - 2 = (n : ℤ) := by push_cast; ring
    have e3 : (((n + 1 + 1 : ℕ) : ℤ) : ℝ) - 1 = (n:ℝ) + 1 := by push_cast; ring
    have hB : deriv (w6Gb a b c d ((n + 1 + 1 : ℕ) : ℤ) g) =ᶠ[nhds w]
        (fun v => ((n:ℝ) + 1) * c * w6Gb a b c d ((n + 1 : ℕ) : ℤ) g v +
          w6Gb a b c d (n:ℤ) (deriv g) v) := by
      filter_upwards [hU.mem_nhds hw] with v hv
      rw [(w6_G_deriv a b c d hdet _ g hgd v hv).deriv, e1, e2, e3]
    rw [hB.iteratedDeriv_eq]
    have hcd1 : ContDiffAt ℝ (n+1 : ℕ)
        (fun v => ((n:ℝ) + 1) * c * w6Gb a b c d ((n + 1 : ℕ) : ℤ) g v) w :=
      contDiffAt_const.mul (w6_G_cd a b c d _ g (n+1) (contDiff_infty.mp hg (n+1)) w hw)
    have hcd2 : ContDiffAt ℝ (n+1 : ℕ) (w6Gb a b c d (n:ℤ) (deriv g)) w :=
      w6_G_cd a b c d _ (deriv g) (n+1) (contDiff_infty.mp hdg (n+1)) w hw
    rw [iteratedDeriv_fun_add hcd1 hcd2, iteratedDeriv_const_mul_field, ih.2 g hg w hw,
      iteratedDeriv_succ (f := w6Gb a b c d (n:ℤ) (deriv g))]
    have hC : iteratedDeriv n (w6Gb a b c d (n:ℤ) (deriv g)) =ᶠ[nhds w]
        w6Gb a b c d (-(n:ℤ)) (iteratedDeriv n (deriv g)) := by
      filter_upwards [hU.mem_nhds hw] with v hv
      exact ih.1 (deriv g) hdg v hv
    rw [hC.deriv_eq]
    have hdiff : Differentiable ℝ (iteratedDeriv n (deriv g)) := by
      rw [iteratedDeriv_eq_iterate]
      exact (contDiff_infty_iff_deriv.mp (ContDiff.iterate_deriv n hdg)).1
    rw [(w6_G_deriv a b c d hdet _ _ hdiff w hw).deriv]
    rw [← iteratedDeriv_succ', ← iteratedDeriv_succ]
    simp only [w6Gb]
    push_cast
    ring_nf

theorem OMA.solution : type_of% @OMA.S_mo_396510.main := by
  intro a b c d hdet f hf n z hz
  have hf' : ContDiff ℝ ∞ f := hf.of_le le_top
  exact (w6_bol a b c d hdet n).1 f hf' z hz
