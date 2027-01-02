import OMAStatements.S_mo_272240_c2
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_272240_c2


open Finset
variable {G : Type} [Group G] {μ : Walk G} {h : G → ℝ}

private theorem bound (H : MinKernel μ h) (g : G) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, h (x*g) ≤ C * h x := by
  obtain ⟨w, hw, rfl⟩ := μ.generates g
  induction w with
  | nil => exact ⟨1, one_pos, fun x => by simp⟩
  | cons a w ih =>
    have ha := hw a (by simp)
    obtain ⟨C, hC, hcw⟩ := ih (fun s hs => hw s (List.mem_cons_of_mem _ hs))
    have hp := μ.pos a ha
    refine ⟨C * (μ.p a)⁻¹, by positivity, fun x => ?_⟩
    rw [List.prod_cons, ← mul_assoc, mul_assoc C]
    refine (hcw (x*a)).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [le_inv_mul_iff₀ hp]
    exact (single_le_sum (f := fun s => μ.p s * h (x*s))
      (fun s hs => mul_nonneg (μ.pos s hs).le (H.2.1 _).le) ha).trans_eq (H.2.2.1 x)

private theorem translate (H : MinKernel μ h) (a : G)
    (ha : ∀ x, h (a*x) = h (x*a)) (x : G) : h (a*x) = h a * h x := by
  obtain ⟨C,hC,hb⟩ := bound H a
  have hh : Harm μ (fun z => h (a*z)) := by
    intro z
    simpa only [mul_assoc] using H.2.2.1 (a*z)
  simpa only [mul_one] using H.2.2.2 (fun z => h (a*z)) (fun z => (H.2.1 _).le)
    hh ⟨C,hC,fun z => (ha z).trans_le (hb z)⟩ x

private theorem iter {C : ℝ} {a : G} (hC : 0 < C)
    (hb : ∀ x, h (x*a) ≤ C * h x) (n : ℕ) (x : G) :
    h (x*a^n) ≤ C^n * h x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, pow_succ' C, mul_assoc C]
    exact (hb _).trans (mul_le_mul_of_nonneg_left ih hC.le)

private theorem slide {a b c : G} (hc : ∀ x, c*x = x*c) (eq : a*b = c*(b*a))
    (n : ℕ) : a^n * b = c^n * (b * a^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' a, mul_assoc, ih, ← mul_assoc a, ← ((show Commute c a from hc a).pow_left n).eq,
      mul_assoc, ← mul_assoc a, eq, mul_assoc c, mul_assoc b, ← mul_assoc (c^n), ← pow_succ c]

private theorem squareMove {a b c : G} (hc : ∀ x, c*x = x*c) (eq : a*b = c*(b*a))
    (n : ℕ) : a^n * b^n * (a⁻¹)^n * (b⁻¹)^n = (c^n)^n := by
  have hc' (x : G) : c^n*x = x*c^n := (show Commute c x from hc x).pow_left n |>.eq
  have eq' := slide hc eq n
  have aux (m : ℕ) : a^n * b^m = (c^n)^m * (b^m * a^n) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ b, ← mul_assoc, ih, mul_assoc, mul_assoc, eq', ← mul_assoc (b^m),
        ← hc', mul_assoc (c^n), ← mul_assoc (b^m), ← mul_assoc, ← pow_succ]
  rw [aux, inv_pow, inv_pow, mul_assoc ((c^n)^n) (b^n * a^n), mul_assoc (b^n),
    mul_inv_cancel, mul_one, mul_assoc, mul_inv_cancel, mul_one]

private theorem distortion (H : MinKernel μ h) {a b c : G}
    (hc : ∀ x, c*x = x*c) (eq : a*b = c*(b*a)) : h c ≤ 1 := by
  have cp := translate H c (fun x => congrArg h (hc x))
  have powers (n : ℕ) : h (c^n) = (h c)^n := by
    induction n with
    | zero => simpa using H.1
    | succ n ih => rw [pow_succ', cp, ih, pow_succ']
  obtain ⟨A,hA,A'⟩ := bound H a
  obtain ⟨B,hB,B'⟩ := bound H b
  obtain ⟨D,hD,D'⟩ := bound H a⁻¹
  obtain ⟨E,hE,E'⟩ := bound H b⁻¹
  by_contra! ht
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max 1 (E*(D*(B*A)))) ht
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    exact (not_lt_of_ge (le_max_left _ _)) hn
  have h1 : h (a^n) ≤ A^n := by simpa [H.1] using iter hA A' n 1
  have h2 := (iter hB B' n (a^n)).trans
    (mul_le_mul_of_nonneg_left h1 (pow_nonneg hB.le n))
  have h3 := (iter hD D' n (a^n*b^n)).trans
    (mul_le_mul_of_nonneg_left h2 (pow_nonneg hD.le n))
  have h4 := (iter hE E' n (a^n*b^n*(a⁻¹)^n)).trans
    (mul_le_mul_of_nonneg_left h3 (pow_nonneg hE.le n))
  rw [squareMove hc eq, ← pow_mul, powers, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow] at h4
  exact (pow_lt_pow_left₀ ((le_max_right _ _).trans_lt hn) (by positivity) hn0).not_ge h4

private theorem mult (H : MinKernel μ h) (nilp : TwoStep G) (a b : G) :
    h (a*b) = h a * h b := by
  have he (x y : G) : h (x*y) ≤ h (y*x) := by
    obtain ⟨c,hc,eq⟩ := nilp x y
    rw [eq, translate H c (fun z => congrArg h (hc z))]
    exact mul_le_of_le_one_left (H.2.1 _).le (distortion H hc eq)
  exact translate H a (fun x => le_antisymm (he a x) (he x a)) b

private theorem unitSupport (H : MinKernel μ h) (nilp : TwoStep G)
    (s : G) (hs : s ∈ μ.support) : h s = 1 := by
  have avg : (∑ x ∈ μ.support, μ.p x * h x) = 1 := by
    simpa only [one_mul,H.1] using H.2.2.1 1
  have avg' : (∑ x ∈ μ.support, μ.p x * h x⁻¹) = 1 := by
    refine Eq.trans ?_ avg
    apply sum_bij (fun x _ => x⁻¹) (fun x hx => (μ.symm x hx).1)
    · exact fun x _ y _ he => inv_injective he
    · exact fun x hx => ⟨x⁻¹,(μ.symm x hx).1,inv_inv x⟩
    · intro x hx
      rw [(μ.symm x hx).2]
  let f (x : G) := μ.p x * h x + μ.p x * h x⁻¹ - 2 * μ.p x
  have square (x : G) : f x * h x = μ.p x * (h x - 1)^2 := by
    have hh : h x⁻¹ * h x = 1 := by rw [← mult H nilp, inv_mul_cancel,H.1]
    dsimp [f]
    linear_combination μ.p x * hh
  have nonneg (x : G) (hx : x ∈ μ.support) : 0 ≤ f x := by
    apply nonneg_of_mul_nonneg_left _ (H.2.1 x)
    rw [square]
    exact mul_nonneg (μ.pos x hx).le (sq_nonneg _)
  have zero : ∑ x ∈ μ.support, f x = 0 := by
    simp only [f,sum_sub_distrib,sum_add_distrib,← mul_sum,avg,avg',μ.mass]
    norm_num
  have hf := square s
  rw [(sum_eq_zero_iff_of_nonneg nonneg).mp zero s hs, zero_mul] at hf
  have hx := (mul_eq_zero.mp hf.symm).resolve_left (μ.pos s hs).ne'
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_272240_c2.main := by
  intro G inst nilp μ
  have unique (h : G → ℝ) (H : MinKernel μ h) (x : G) : h x = 1 := by
    obtain ⟨w,hw,rfl⟩ := μ.generates x
    induction w with
    | nil => exact H.1
    | cons s w ih =>
      rw [List.prod_cons,mult H nilp,unitSupport H nilp s (hw s (by simp)), one_mul]
      exact ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
  refine ⟨unique,Set.Subsingleton.isClosed ?_⟩
  intro f hf g hg
  exact funext fun x => (unique f hf x).trans (unique g hg x).symm

