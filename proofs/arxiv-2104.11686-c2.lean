import OMAStatements.S_arxiv_2104_11686_c2
import Mathlib

namespace BuckU

open Filter Topology OMA.S_arxiv_2104_11686_c2

lemma const_of {L : ℝ} {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : ∀ x ∈ Set.Ioo 0 L, f' x = 0) : ∀ x ∈ Set.Icc 0 L, f x = f 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h]
  · obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => hf y)
    rw [h0 c ⟨hc.1, hc.2.trans_le hx.2⟩, eq_comm, div_eq_zero_iff] at e
    rcases e with e | e <;> linarith

lemma derivs {u : ℝ → ℝ} (h : ContDiff ℝ 4 u) (k : ℕ) (hk : k < 4) (x : ℝ) :
    HasDerivAt (iteratedDeriv k u) (iteratedDeriv (k + 1) u x) x := by
  rw [iteratedDeriv_succ]
  exact (h.differentiable_iteratedDeriv k (by exact_mod_cast hk) x).hasDerivAt

lemma lam_pos {L lam : ℝ} (hL : 0 < L) {u : ℝ → ℝ} (h : IsEigenfunction L lam u) : 0 < lam := by
  obtain ⟨hc, he, a0, a1, b0, b1, x, hx, hne⟩ := h
  by_contra hlam
  rw [not_lt] at hlam
  have d0 : ∀ x, HasDerivAt u (deriv u x) x := by
    intro x; simpa [iteratedDeriv_one] using derivs hc 0 (by norm_num) x
  have d1 : ∀ x, HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
    intro x; simpa [iteratedDeriv_one] using derivs hc 1 (by norm_num) x
  have d2 := derivs hc 2 (by norm_num)
  have d3 := derivs hc 3 (by norm_num)
  norm_num at d2 d3
  set H : ℝ → ℝ := fun x => iteratedDeriv 2 u x * deriv u x - iteratedDeriv 3 u x * u x
    - lam * (deriv u x * u x) with hH
  have dH : ∀ x, HasDerivAt H (iteratedDeriv 2 u x ^ 2 - lam * deriv u x ^ 2
      - (iteratedDeriv 4 u x + lam * iteratedDeriv 2 u x) * u x) x := by
    intro x
    refine ((((d2 x).mul (d1 x)).sub ((d3 x).mul (d0 x))).sub
      (((d1 x).mul (d0 x)).const_mul lam)).congr_deriv ?_
    ring
  have mono : MonotoneOn H (Set.Icc 0 L) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 L) ?_ ?_ ?_
    · intro y _; exact (dH y).continuousAt.continuousWithinAt
    · intro y _; exact (dH y).differentiableAt.differentiableWithinAt
    · intro y hy; rw [interior_Icc] at hy
      rw [(dH y).deriv, he y (Set.Ioo_subset_Icc_self hy)]
      nlinarith [sq_nonneg (iteratedDeriv 2 u y), sq_nonneg (deriv u y)]
  have H0 : H 0 = 0 := by simp [hH, a0, a1]
  have HL : H L = 0 := by simp [hH, b0, b1]
  have Hz : ∀ y ∈ Set.Icc 0 L, H y = 0 := by
    intro y hy
    have h1 := mono (Set.left_mem_Icc.2 hL.le) hy hy.1
    have h2 := mono hy (Set.right_mem_Icc.2 hL.le) hy.2
    linarith
  have u2 : ∀ y ∈ Set.Ioo 0 L, iteratedDeriv 2 u y = 0 := by
    intro y hy
    have h1 : HasDerivAt H 0 y := by
      refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Icc_mem_nhds hy.1 hy.2] with w hw using Hz w hw
    have h2 := (dH y).unique h1
    rw [he y (Set.Ioo_subset_Icc_self hy)] at h2
    have : iteratedDeriv 2 u y ^ 2 = 0 := by
      nlinarith [sq_nonneg (iteratedDeriv 2 u y), sq_nonneg (deriv u y),
        mul_nonneg (neg_nonneg.2 hlam) (sq_nonneg (deriv u y))]
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have u1 := const_of d1 u2
  have u0 := const_of d0 (fun y hy => by rw [u1 y (Set.Ioo_subset_Icc_self hy), a1])
  exact hne (by rw [u0 x hx, a0])

/-- The explicit solutions. -/
noncomputable def sol (w A B : ℝ) (x : ℝ) : ℝ :=
  A * (1 - Real.cos (w * x)) + B * (w * x - Real.sin (w * x))

lemma dcos (w x : ℝ) : HasDerivAt (fun x => Real.cos (w * x)) (-(w * Real.sin (w * x))) x := by
  have := ((hasDerivAt_id x).const_mul w).cos
  refine this.congr_deriv ?_
  simp; ring

lemma dsin (w x : ℝ) : HasDerivAt (fun x => Real.sin (w * x)) (w * Real.cos (w * x)) x := by
  have := ((hasDerivAt_id x).const_mul w).sin
  refine this.congr_deriv ?_
  simp; ring

lemma dlin (w x : ℝ) : HasDerivAt (fun x => w * x) w x := by
  simpa using (hasDerivAt_id x).const_mul w

lemma sol1 (w A B x : ℝ) : HasDerivAt (sol w A B)
    (w * (A * Real.sin (w * x) + B * (1 - Real.cos (w * x)))) x := by
  refine ((((dcos w x).const_sub 1).const_mul A).add
    (((dlin w x).sub (dsin w x)).const_mul B)).congr_deriv ?_
  ring

lemma sol2 (w A B x : ℝ) : HasDerivAt
    (fun x => w * (A * Real.sin (w * x) + B * (1 - Real.cos (w * x))))
    (w ^ 2 * (A * Real.cos (w * x) + B * Real.sin (w * x))) x := by
  refine ((((dsin w x).const_mul A).add
    (((dcos w x).const_sub 1).const_mul B)).const_mul w).congr_deriv ?_
  ring

lemma sol3 (w A B x : ℝ) : HasDerivAt
    (fun x => w ^ 2 * (A * Real.cos (w * x) + B * Real.sin (w * x)))
    (w ^ 3 * (-A * Real.sin (w * x) + B * Real.cos (w * x))) x := by
  refine ((((dcos w x).const_mul A).add
    ((dsin w x).const_mul B)).const_mul (w ^ 2)).congr_deriv ?_
  ring

lemma sol4 (w A B x : ℝ) : HasDerivAt
    (fun x => w ^ 3 * (-A * Real.sin (w * x) + B * Real.cos (w * x)))
    (-w ^ 4 * (A * Real.cos (w * x) + B * Real.sin (w * x))) x := by
  refine ((((dsin w x).const_mul (-A)).add
    ((dcos w x).const_mul B)).const_mul (w ^ 3)).congr_deriv ?_
  ring

lemma sol_it (w A B : ℝ) :
    deriv (sol w A B) = (fun x => w * (A * Real.sin (w * x) + B * (1 - Real.cos (w * x)))) ∧
    iteratedDeriv 2 (sol w A B) = (fun x => w ^ 2 * (A * Real.cos (w * x) + B * Real.sin (w * x))) ∧
    iteratedDeriv 3 (sol w A B) =
      (fun x => w ^ 3 * (-A * Real.sin (w * x) + B * Real.cos (w * x))) ∧
    iteratedDeriv 4 (sol w A B) =
      (fun x => -w ^ 4 * (A * Real.cos (w * x) + B * Real.sin (w * x))) := by
  have e1 : deriv (sol w A B) = _ := funext fun x => (sol1 w A B x).deriv
  have e2 : iteratedDeriv 2 (sol w A B) =
      (fun x => w ^ 2 * (A * Real.cos (w * x) + B * Real.sin (w * x))) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, e1]; exact funext fun x => (sol2 w A B x).deriv
  have e3 : iteratedDeriv 3 (sol w A B) =
      (fun x => w ^ 3 * (-A * Real.sin (w * x) + B * Real.cos (w * x))) := by
    rw [iteratedDeriv_succ, e2]; exact funext fun x => (sol3 w A B x).deriv
  have e4 : iteratedDeriv 4 (sol w A B) =
      (fun x => -w ^ 4 * (A * Real.cos (w * x) + B * Real.sin (w * x))) := by
    rw [iteratedDeriv_succ, e3]; exact funext fun x => (sol4 w A B x).deriv
  exact ⟨e1, e2, e3, e4⟩

/-- The two boundary equations at the right end. -/
def Bdry (Y A B : ℝ) : Prop :=
  A * (1 - Real.cos Y) + B * (Y - Real.sin Y) = 0 ∧ A * Real.sin Y + B * (1 - Real.cos Y) = 0

lemma classify {L w : ℝ} (hL : 0 < L) (hw : 0 < w) {u : ℝ → ℝ} (h : IsEigenfunction L (w ^ 2) u) :
    ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ Bdry (w * L) A B ∧ ∀ x ∈ Set.Icc 0 L, u x = sol w A B x := by
  obtain ⟨hc, he, a0, a1, b0, b1, x0, hx0, hne⟩ := h
  have d0 : ∀ x, HasDerivAt u (deriv u x) x := by
    intro x; simpa [iteratedDeriv_one] using derivs hc 0 (by norm_num) x
  have d1 : ∀ x, HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
    intro x; simpa [iteratedDeriv_one] using derivs hc 1 (by norm_num) x
  have d2 := derivs hc 2 (by norm_num)
  have d3 := derivs hc 3 (by norm_num)
  norm_num at d2 d3
  set a := iteratedDeriv 2 u 0 with ha
  set b := iteratedDeriv 3 u 0 with hb
  have s1 : ∀ x ∈ Set.Icc 0 L, iteratedDeriv 3 u x + w ^ 2 * deriv u x = b := by
    intro x hx
    have := const_of (L := L) (f := fun x => iteratedDeriv 3 u x + w ^ 2 * deriv u x)
      (fun x => (d3 x).add ((d1 x).const_mul (w ^ 2)))
      (fun y hy => he y (Set.Ioo_subset_Icc_self hy)) x hx
    simpa [a1] using this
  have s2 : ∀ x ∈ Set.Icc 0 L, iteratedDeriv 2 u x + w ^ 2 * u x - b * x = a := by
    intro x hx
    have := const_of (L := L) (f := fun x => iteratedDeriv 2 u x + w ^ 2 * u x - b * x)
      (fun x => ((d2 x).add ((d0 x).const_mul (w ^ 2))).sub (dlin b x))
      (fun y hy => by rw [s1 y (Set.Ioo_subset_Icc_self hy)]; ring) x hx
    simpa [a0] using this
  set A := a / w ^ 2 with hA
  set B := b / w ^ 3 with hB
  have eA : a = A * w ^ 2 := by rw [hA]; field_simp
  have eB : b = B * w ^ 3 := by rw [hB]; field_simp
  have s3 : ∀ x ∈ Set.Icc 0 L,
      (deriv u x - w * (A * Real.sin (w * x) + B * (1 - Real.cos (w * x)))) ^ 2 +
      w ^ 2 * (u x - sol w A B x) ^ 2 = 0 := by
    intro x hx
    have := const_of (L := L) (f := fun x =>
      (deriv u x - w * (A * Real.sin (w * x) + B * (1 - Real.cos (w * x)))) ^ 2 +
      w ^ 2 * (u x - sol w A B x) ^ 2)
      (fun x => (((d1 x).sub (sol2 w A B x)).pow 2).add
        ((((d0 x).sub (sol1 w A B x)).pow 2).const_mul (w ^ 2)))
      (fun y hy => by
        have := s2 y (Set.Ioo_subset_Icc_self hy)
        have e : iteratedDeriv 2 u y = A * w ^ 2 + B * w ^ 3 * y - w ^ 2 * u y := by
          rw [← eA, ← eB]; linarith
        simp only [Pi.sub_apply, e, sol]
        push_cast
        ring) x hx
    simpa [a0, a1, sol] using this
  have s4 : ∀ x ∈ Set.Icc 0 L, u x = sol w A B x ∧
      deriv u x = w * (A * Real.sin (w * x) + B * (1 - Real.cos (w * x))) := by
    intro x hx
    have h1 := s3 x hx
    have h2 : (u x - sol w A B x) ^ 2 = 0 := by
      have : 0 < w ^ 2 := by positivity
      by_contra h
      have : 0 < (u x - sol w A B x) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h)
      nlinarith [sq_nonneg (deriv u x - w * (A * Real.sin (w * x) + B * (1 - Real.cos (w * x)))),
        mul_pos ‹0 < w ^ 2› this]
    rw [h2, mul_zero, add_zero] at h1
    exact ⟨sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2),
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)⟩
  refine ⟨A, B, ?_, ?_, fun x hx => (s4 x hx).1⟩
  · by_contra hcon
    push Not at hcon
    apply hne
    rw [(s4 x0 hx0).1, sol, hcon.1, hcon.2]; ring
  · have hr := s4 L (Set.right_mem_Icc.2 hL.le)
    rw [b0, b1] at hr
    refine ⟨hr.1.symm, ?_⟩
    have := hr.2.symm
    exact (mul_eq_zero.1 this).resolve_left hw.ne'

lemma isEig {L w A B : ℝ} (hL : 0 < L) (hw : 0 < w) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hb : Bdry (w * L) A B) : IsEigenfunction L (w ^ 2) (sol w A B) := by
  obtain ⟨e1, e2, e3, e4⟩ := sol_it w A B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sol; fun_prop
  · intro x _; rw [e4, e2]; ring
  · simp [sol]
  · rw [e1]; simp
  · exact hb.1
  · rw [e1]; simp only; rw [hb.2, mul_zero]
  · by_contra hcon
    push Not at hcon
    have hz : sol w A B =ᶠ[𝓝 (L / 2)] fun _ => (0 : ℝ) := by
      filter_upwards [Icc_mem_nhds (show (0 : ℝ) < L / 2 by linarith) (show L / 2 < L by linarith)]
        with x hx using hcon x hx
    have z2 := hz.iteratedDeriv_eq 2
    have z3 := hz.iteratedDeriv_eq 3
    rw [iteratedDeriv_const, if_neg (by norm_num), e2] at z2
    rw [iteratedDeriv_const, if_neg (by norm_num), e3] at z3
    have y2 := (mul_eq_zero.1 z2).resolve_left (by positivity)
    have y3 := (mul_eq_zero.1 z3).resolve_left (by positivity)
    have p := Real.sin_sq_add_cos_sq (w * (L / 2))
    have hA : A = 0 := by
      linear_combination Real.cos (w * (L / 2)) * y2 - Real.sin (w * (L / 2)) * y3 - A * p
    have hB : B = 0 := by
      linear_combination Real.sin (w * (L / 2)) * y2 + Real.cos (w * (L / 2)) * y3 - B * p
    exact hAB.elim (· hA) (· hB)

/-- The characteristic function. -/
noncomputable def F (y : ℝ) : ℝ := Real.sin y * (Real.sin y - y * Real.cos y)

lemma bdry_iff {y : ℝ} (hy : 0 < y) : (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ Bdry (2 * y) A B) ↔ F y = 0 := by
  have p := Real.sin_sq_add_cos_sq y
  have hs := Real.sin_two_mul y
  have hc : Real.cos (2 * y) = 1 - 2 * Real.sin y ^ 2 := by rw [Real.cos_two_mul]; linarith
  have hdet : (1 - Real.cos (2 * y)) * (1 - Real.cos (2 * y)) -
      Real.sin (2 * y) * (2 * y - Real.sin (2 * y)) = 4 * F y := by
    rw [hs, hc, F]; linear_combination 4 * Real.sin y ^ 2 * p
  constructor
  · rintro ⟨A, B, hAB, h1, h2⟩
    have hA : A * (4 * F y) = 0 := by
      rw [← hdet]; linear_combination (1 - Real.cos (2 * y)) * h1 - (2 * y - Real.sin (2 * y)) * h2
    have hB : B * (4 * F y) = 0 := by
      rw [← hdet]; linear_combination (1 - Real.cos (2 * y)) * h2 - Real.sin (2 * y) * h1
    rcases hAB with h | h
    · have := (mul_eq_zero.1 hA).resolve_left h; linarith
    · have := (mul_eq_zero.1 hB).resolve_left h; linarith
  · intro hF
    rw [hF, mul_zero] at hdet
    have hlt : Real.sin (2 * y) < 2 * y := Real.sin_lt (by linarith)
    refine ⟨-(2 * y - Real.sin (2 * y)), 1 - Real.cos (2 * y), Or.inl (by linarith), ?_, ?_⟩
    · ring
    · linear_combination hdet

lemma simple {L w : ℝ} (hL : 0 < L) (hw : 0 < w) {u v : ℝ → ℝ} (hu : IsEigenfunction L (w ^ 2) u)
    (hv : IsEigenfunction L (w ^ 2) v) : ∃ c : ℝ, ∀ x ∈ Set.Icc 0 L, v x = c * u x := by
  obtain ⟨A, B, h0, ⟨h1, h2⟩, hx⟩ := classify hL hw hu
  obtain ⟨A', B', h0', ⟨h1', h2'⟩, hx'⟩ := classify hL hw hv
  have hY : 0 < w * L := by positivity
  have hlt : 0 < w * L - Real.sin (w * L) := sub_pos.2 (Real.sin_lt hY)
  set P := w * L - Real.sin (w * L)
  set Q := 1 - Real.cos (w * L)
  have hA : A ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_add] at h1
    exact (h0.resolve_left (not_not.2 h)) ((mul_eq_zero.1 h1).resolve_right hlt.ne')
  refine ⟨A' / A, fun x hxx => ?_⟩
  have e1 : B = -(A * Q / P) := by field_simp; linarith
  have e2 : B' = -(A' * Q / P) := by field_simp; linarith
  rw [hx x hxx, hx' x hxx, sol, sol, e1, e2]
  field_simp

/-! ### The positive zeros of the characteristic function -/

noncomputable def p (j : ℕ) (t : ℝ) : ℝ := Real.sin t - (j * Real.pi + t) * Real.cos t

lemma F_shift (j : ℕ) (t : ℝ) : F (j * Real.pi + t) = Real.sin t * p j t := by
  have h1 : Real.sin (j * Real.pi + t) = (-1) ^ j * Real.sin t := by
    rw [add_comm, Real.sin_add_nat_mul_pi]
  have h2 : Real.cos (j * Real.pi + t) = (-1) ^ j * Real.cos t := by
    rw [add_comm, Real.cos_add_nat_mul_pi]
  have h3 : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  rw [F, h1, h2, p]
  linear_combination (Real.sin t * (Real.sin t - (j * Real.pi + t) * Real.cos t)) * h3

lemma p_mono (j : ℕ) : StrictMonoOn (p j) (Set.Icc 0 Real.pi) := by
  have hd : ∀ t, HasDerivAt (p j) ((j * Real.pi + t) * Real.sin t) t := by
    intro t
    refine ((Real.hasDerivAt_sin t).sub (((hasDerivAt_id t).const_add (j * Real.pi)).mul
      (Real.hasDerivAt_cos t))).congr_deriv ?_
    simp
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hd t).deriv]
  have := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have h2 := Real.pi_pos
  have h3 := ht.1
  positivity

lemma p_cont (j : ℕ) : Continuous (p j) := by unfold p; fun_prop

lemma root_ex (j : ℕ) : ∃ t ∈ Set.Ioo 0 (Real.pi / 2), p (j + 1) t = 0 := by
  have hp := Real.pi_pos
  have h0 : p (j + 1) 0 < 0 := by simp [p]; positivity
  have h1 : 0 < p (j + 1) (Real.pi / 2) := by simp [p]
  obtain ⟨t, ht, e⟩ := intermediate_value_Ioo (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    (p_cont (j + 1)).continuousOn ⟨h0, h1⟩
  exact ⟨t, ht, e⟩

noncomputable def r (j : ℕ) : ℝ := (root_ex j).choose
lemma r_mem (j : ℕ) : r j ∈ Set.Ioo 0 (Real.pi / 2) := (root_ex j).choose_spec.1
lemma r_root (j : ℕ) : p (j + 1) (r j) = 0 := (root_ex j).choose_spec.2

/-- All positive zeros in increasing order. -/
noncomputable def z (n : ℕ) : ℝ :=
  ((n / 2 + 1 : ℕ) : ℝ) * Real.pi + if n % 2 = 0 then 0 else r (n / 2)

lemma z_even (i : ℕ) : z (2 * i) = (i + 1) * Real.pi := by
  simp [z]

lemma z_odd (i : ℕ) : z (2 * i + 1) = (i + 1) * Real.pi + r i := by
  have h1 : (2 * i + 1) / 2 = i := by omega
  have h2 : (2 * i + 1) % 2 = 1 := by omega
  simp [z, h1, h2]

lemma z_bounds (n : ℕ) : Real.pi / 2 * (n + 1) < z n ∧ z n ≤ Real.pi / 2 * (n + 2) := by
  have hp := Real.pi_pos
  rcases Nat.even_or_odd' n with ⟨i, h | h⟩
  · rw [h, z_even]; push_cast; constructor <;> nlinarith
  · rw [h, z_odd]; have := r_mem i; push_cast; constructor <;> nlinarith [this.1, this.2]

lemma z_mono : StrictMono z := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hp := Real.pi_pos
  rcases Nat.even_or_odd' n with ⟨i, h | h⟩
  · rw [h, z_even, z_odd]; linarith [(r_mem i).1]
  · have e : 2 * i + 1 + 1 = 2 * (i + 1) := by ring
    rw [h, e, z_even, z_odd]; push_cast; linarith [(r_mem i).2]

lemma F_zero_iff {y : ℝ} (hy : 0 < y) : F y = 0 ↔ ∃ n, z n = y := by
  have hp := Real.pi_pos
  constructor
  · intro hF
    obtain ⟨j, t, ht0, htp, e⟩ : ∃ (j : ℕ) (t : ℝ), 0 ≤ t ∧ t < Real.pi ∧ y = j * Real.pi + t := by
      refine ⟨⌊y / Real.pi⌋₊, y - ⌊y / Real.pi⌋₊ * Real.pi, ?_, ?_, by ring⟩
      · have := Nat.floor_le (div_pos hy hp).le
        rw [le_div_iff₀ hp] at this; linarith
      · have := Nat.lt_floor_add_one (y / Real.pi)
        rw [div_lt_iff₀ hp] at this; linarith
    rw [e, F_shift] at hF
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h, add_zero] at e
      rcases j with _ | j
      · simp at e; linarith
      · exact ⟨2 * j, by rw [z_even, e]; push_cast; ring⟩
    · have hs := Real.sin_pos_of_pos_of_lt_pi h htp
      have hpj := (mul_eq_zero.1 hF).resolve_left hs.ne'
      rcases j with _ | j
      · exfalso
        have := p_mono 0 (Set.left_mem_Icc.2 hp.le) ⟨ht0, htp.le⟩ h
        rw [hpj] at this; simp [p] at this
      · refine ⟨2 * j + 1, ?_⟩
        have hr := r_mem j
        have : r j = t := (p_mono (j + 1)).injOn ⟨hr.1.le, by linarith [hr.2]⟩ ⟨ht0, htp.le⟩
          (by rw [r_root, hpj])
        rw [z_odd, this, e]; push_cast; ring
  · rintro ⟨n, rfl⟩
    rcases Nat.even_or_odd' n with ⟨i, h | h⟩
    · have := F_shift (i + 1) 0
      rw [h, z_even]; push_cast at this; simpa using this
    · have := F_shift (i + 1) (r i)
      rw [h, z_odd]; push_cast at this; rw [this, r_root, mul_zero]

lemma r_lim {e : ℝ} (he : 0 < e) : ∃ J : ℕ, ∀ j, J ≤ j → Real.pi / 2 - e < r j := by
  have hp := Real.pi_pos
  wlog h : e < Real.pi / 2 generalizing e
  · refine ⟨0, fun j _ => ?_⟩; linarith [(r_mem j).1]
  have hs : 0 < Real.sin e := Real.sin_pos_of_pos_of_lt_pi he (by linarith)
  obtain ⟨J, hJ⟩ := exists_nat_gt (1 / (Real.pi * Real.sin e))
  refine ⟨J, fun j hj => ?_⟩
  have hjJ : (J : ℝ) ≤ j := by exact_mod_cast hj
  have hr := r_mem j
  have m1 : Real.pi / 2 - e ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have m2 : r j ∈ Set.Icc 0 Real.pi := ⟨hr.1.le, by linarith [hr.2]⟩
  rw [← (p_mono (j + 1)).lt_iff_lt m1 m2, r_root, p, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  rw [div_lt_iff₀ (by positivity)] at hJ
  have h1 := Real.cos_le_one e
  have h2 : (J : ℝ) * (Real.pi * Real.sin e) ≤ j * (Real.pi * Real.sin e) :=
    mul_le_mul_of_nonneg_right hjJ (by positivity)
  have h3 : 0 < (Real.pi + (Real.pi / 2 - e)) * Real.sin e := mul_pos (by linarith) hs
  push_cast
  nlinarith

/-! ### Counting -/

lemma below_eq {L : ℝ} (hL : 0 < L) {Z : ℝ} (hZ : 0 < Z) : eigenvaluesBelow L Z =
    (fun n => (2 * z n / L) ^ 2) '' {n | z n < L * Real.sqrt Z / 2} := by
  have zpos : ∀ n, 0 < z n := fun n => lt_trans (by positivity) (z_bounds n).1
  ext lam
  constructor
  · rintro ⟨hlt, u, hu⟩
    have hl := lam_pos hL hu
    have hw : 0 < Real.sqrt lam := Real.sqrt_pos.2 hl
    have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hl.le
    rw [← hsq] at hu
    obtain ⟨A, B, h0, hb, _⟩ := classify hL hw hu
    have hy : 0 < Real.sqrt lam * L / 2 := by positivity
    have e : Real.sqrt lam * L = 2 * (Real.sqrt lam * L / 2) := by ring
    rw [e] at hb
    obtain ⟨n, hn⟩ := (F_zero_iff hy).1 ((bdry_iff hy).1 ⟨A, B, h0, hb⟩)
    refine ⟨n, ?_, ?_⟩
    · have := Real.sqrt_lt_sqrt hl.le hlt
      simp only [Set.mem_ofPred_eq, hn]
      nlinarith
    · simp only [hn]; rw [← hsq]; field_simp; simp
  · rintro ⟨n, hn, rfl⟩
    simp only [Set.mem_ofPred_eq] at hn
    have hw : 0 < 2 * z n / L := div_pos (by linarith [zpos n]) hL
    refine ⟨?_, ?_⟩
    · have h1 : 2 * z n / L < Real.sqrt Z := by rw [div_lt_iff₀ hL]; linarith
      calc _ < Real.sqrt Z ^ 2 := pow_lt_pow_left₀ h1 hw.le two_ne_zero
        _ = Z := Real.sq_sqrt hZ.le
    · obtain ⟨A, B, h0, hb⟩ := (bdry_iff (zpos n)).2 ((F_zero_iff (zpos n)).2 ⟨n, rfl⟩)
      have e : 2 * z n = 2 * z n / L * L := by field_simp
      rw [e] at hb
      exact ⟨_, isEig hL hw h0 hb⟩

lemma count {L : ℝ} (hL : 0 < L) {Z : ℝ} (hZ : 0 < Z) : ∃ m : ℕ,
    (eigenvaluesBelow L Z).Finite ∧ N L Z = m ∧ L * Real.sqrt Z / 2 ≤ z m ∧
    ∀ k < m, z k < L * Real.sqrt Z / 2 := by
  have hp := Real.pi_pos
  set Y := L * Real.sqrt Z / 2 with hY
  have hex : ∃ m, Y ≤ z m := by
    obtain ⟨m, hm⟩ := exists_nat_gt (Y / (Real.pi / 2))
    rw [div_lt_iff₀ (by positivity)] at hm
    exact ⟨m, by nlinarith [(z_bounds m).1]⟩
  classical
  refine ⟨Nat.find hex, ?_⟩
  have hs : {n | z n < Y} = (Finset.range (Nat.find hex) : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro h
      exact z_mono.lt_iff_lt.1 (h.trans_le (Nat.find_spec hex))
    · intro h; exact not_le.1 (Nat.find_min hex h)
  have zpos : ∀ n, 0 < z n := fun n => lt_trans (by positivity) (z_bounds n).1
  have inj : Function.Injective fun n => (2 * z n / L) ^ 2 := by
    intro a b hab
    have h1 : 2 * z a / L = 2 * z b / L :=
      (pow_left_inj₀ (div_pos (by linarith [zpos a]) hL).le
        (div_pos (by linarith [zpos b]) hL).le two_ne_zero).1 hab
    have h2 : z a = z b := by field_simp at h1; linarith
    exact z_mono.injective h2
  refine ⟨?_, ?_, Nat.find_spec hex, fun k hk => not_le.1 (Nat.find_min hex hk)⟩
  · rw [below_eq hL hZ, hs]; exact (Finset.finite_toSet _).image _
  · rw [N, below_eq hL hZ, hs, Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset,
      Finset.card_range]

lemma two_terms (L Z : ℝ) : twoTerms L Z = L * Real.sqrt Z / 2 / (Real.pi / 2) - 3 / 2 := by
  have := Real.pi_pos
  rw [twoTerms]; field_simp

end BuckU

open BuckU Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11686_c2.main := by
  intro L hL
  have hp := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam u v hu hv
    have hl := lam_pos hL hu
    refine ⟨hl, ?_⟩
    rw [← Real.sq_sqrt hl.le] at hu hv
    exact simple hL (Real.sqrt_pos.2 hl) hu hv
  · intro Z hZ
    obtain ⟨m, hf, hN, h1, h2⟩ := count hL hZ
    refine ⟨hf, ?_, ?_⟩
    · rw [hN, two_terms]
      have := h1.trans (z_bounds m).2
      have h3 : L * Real.sqrt Z / 2 / (Real.pi / 2) ≤ m + 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    · rw [hN, two_terms]
      have h3 : (m : ℝ) < L * Real.sqrt Z / 2 / (Real.pi / 2) := by
        rw [lt_div_iff₀ (by positivity)]
        rcases m with _ | m
        · have := Real.sqrt_pos.2 hZ
          simp; positivity
        · have := (z_bounds m).1.trans (h2 m (Nat.lt_succ_self m))
          push_cast; linarith
      linarith
  · intro e he
    obtain ⟨J, hJ⟩ := r_lim (show 0 < Real.pi / 2 * e by positivity)
    have hlim : Tendsto (fun Z => L * Real.sqrt Z / 2) atTop atTop :=
      (Real.tendsto_sqrt_atTop.const_mul_atTop hL).atTop_div_const two_pos
    filter_upwards [hlim.eventually_gt_atTop (z (2 * J + 2)), eventually_gt_atTop 0] with Z hZJ hZ
    obtain ⟨m, hf, hN, h1, h2⟩ := count hL hZ
    have hm : 2 * J + 2 < m := z_mono.lt_iff_lt.1 (hZJ.trans_le h1)
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h3 := h2 k (Nat.lt_succ_self k)
    have h4 : Real.pi / 2 * (k + 2) - Real.pi / 2 * e ≤ z k := by
      rcases Nat.even_or_odd' k with ⟨i, h | h⟩
      · rw [h, z_even]; push_cast; nlinarith
      · rw [h, z_odd]; have := hJ i (by omega); push_cast; nlinarith
    rw [hN, two_terms]
    have h5 : (k : ℝ) + 2 - e ≤ L * Real.sqrt Z / 2 / (Real.pi / 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    push_cast
    linarith
  · intro k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hw : 0 < 2 * k * Real.pi / L := by positivity
    obtain ⟨m, hf, hN, h1, h2⟩ := count hL (pow_pos hw 2)
    have e : L * Real.sqrt ((2 * k * Real.pi / L) ^ 2) / 2 = k * Real.pi := by
      rw [Real.sqrt_sq hw.le]; field_simp
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have e2 : ((i + 1 : ℕ) : ℝ) * Real.pi = z (2 * i) := by rw [z_even]; push_cast; ring
    rw [e, e2] at h1 h2
    have hm : m = 2 * i := by
      refine le_antisymm ?_ (z_mono.le_iff_le.1 h1)
      by_contra h
      exact lt_irrefl _ (h2 (2 * i) (by omega))
    have hN2 : OMA.S_arxiv_2104_11686_c2.N L ((2 * ((i + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2)
        = 2 * ((i + 1 : ℕ) : ℝ) - 2 := by rw [hN, hm]; push_cast; ring
    refine ⟨hN2, ?_⟩
    rw [hN2, two_terms, e]
    field_simp
    ring
