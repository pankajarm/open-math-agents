import OMAStatements.S_arxiv_2412_12530_c2
import Mathlib

/-!
Proof for the Bäcklund transform of the zero solution of KP-II. All derivatives of `log f` are polynomials in the
quotients `P n = (∂ₓⁿ f) / f`, whose derivatives in `x`, `y` and `t` are again such polynomials, because `f_y = f_xx` and
`f_t = -4 f_xxx`. The equations then become polynomial identities.
-/

namespace KPTree

open OMA.S_arxiv_2412_12530_c2
open scoped ContDiff

variable {M : ℕ} (lam c : Fin M → ℝ)

/-- The `n`-th `x`-derivative of `f`. -/
noncomputable def F (n : ℕ) (t x y : ℝ) : ℝ :=
  ∑ m, c m * lam m ^ n * Real.exp (lam m * x + lam m ^ 2 * y - 4 * lam m ^ 3 * t)

noncomputable def P (n : ℕ) (t x y : ℝ) : ℝ := F lam c n t x y / F lam c 0 t x y

lemma F_x (n : ℕ) (t x y : ℝ) : HasDerivAt (fun s => F lam c n t s y) (F lam c (n + 1) t x y) x := by
  unfold F
  refine HasDerivAt.fun_sum fun m _ => ?_
  have h : HasDerivAt (fun s => lam m * s + lam m ^ 2 * y - 4 * lam m ^ 3 * t) (lam m) x := by
    simpa using (((hasDerivAt_id x).const_mul (lam m)).add_const (lam m ^ 2 * y)).sub_const (4 * lam m ^ 3 * t)
  refine HasDerivAt.congr_deriv (h.exp.const_mul (c m * lam m ^ n)) ?_
  ring

lemma F_y (n : ℕ) (t x y : ℝ) : HasDerivAt (fun s => F lam c n t x s) (F lam c (n + 2) t x y) y := by
  unfold F
  refine HasDerivAt.fun_sum fun m _ => ?_
  have h : HasDerivAt (fun s => lam m * x + lam m ^ 2 * s - 4 * lam m ^ 3 * t) (lam m ^ 2) y := by
    simpa using (((hasDerivAt_id y).const_mul (lam m ^ 2)).const_add (lam m * x)).sub_const (4 * lam m ^ 3 * t)
  refine HasDerivAt.congr_deriv (h.exp.const_mul (c m * lam m ^ n)) ?_
  ring

lemma F_t (n : ℕ) (t x y : ℝ) : HasDerivAt (fun s => F lam c n s x y) (-4 * F lam c (n + 3) t x y) t := by
  unfold F
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun m _ => ?_
  have h : HasDerivAt (fun s => lam m * x + lam m ^ 2 * y - 4 * lam m ^ 3 * s) (-(4 * lam m ^ 3)) t := by
    simpa using ((hasDerivAt_id t).const_mul (4 * lam m ^ 3)).const_sub (lam m * x + lam m ^ 2 * y)
  refine HasDerivAt.congr_deriv (h.exp.const_mul (c m * lam m ^ n)) ?_
  ring

variable {c}
variable {lam}

lemma F_pos (hM : 0 < M) (hc : ∀ m, 0 < c m) (t x y : ℝ) : 0 < F lam c 0 t x y := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine Finset.sum_pos (fun m _ => ?_) Finset.univ_nonempty
  have := hc m
  positivity

lemma quot {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (h : g x ≠ 0) :
    HasDerivAt (fun s => f s / g s) (f' / g x - f x / g x * (g' / g x)) x := by
  refine HasDerivAt.congr_deriv (hf.fun_div hg h) ?_
  have h' := h
  field_simp

lemma P_x (hM : 0 < M) (hc : ∀ m, 0 < c m) (n : ℕ) (t x y : ℝ) : HasDerivAt (fun s => P lam c n t s y)
    (P lam c (n + 1) t x y - P lam c n t x y * P lam c 1 t x y) x :=
  quot (F_x lam c n t x y) (F_x lam c 0 t x y) (F_pos hM hc t x y).ne'

lemma P_y (hM : 0 < M) (hc : ∀ m, 0 < c m) (n : ℕ) (t x y : ℝ) : HasDerivAt (fun s => P lam c n t x s)
    (P lam c (n + 2) t x y - P lam c n t x y * P lam c 2 t x y) y :=
  quot (F_y lam c n t x y) (F_y lam c 0 t x y) (F_pos hM hc t x y).ne'

lemma P_t (hM : 0 < M) (hc : ∀ m, 0 < c m) (n : ℕ) (t x y : ℝ) : HasDerivAt (fun s => P lam c n s x y)
    (-4 * (P lam c (n + 3) t x y - P lam c n t x y * P lam c 3 t x y)) t := by
  refine HasDerivAt.congr_deriv (quot (F_t lam c n t x y) (F_t lam c 0 t x y) (F_pos hM hc t x y).ne') ?_
  simp only [P, zero_add]; ring

lemma tau_eq (t x y : ℝ) : tau lam c t x y = F lam c 0 t x y := by simp [tau, F]

lemma log_x (hM : 0 < M) (hc : ∀ m, 0 < c m) (t x y : ℝ) :
    HasDerivAt (fun s => Real.log (tau lam c t s y)) (P lam c 1 t x y) x := by
  simp only [tau_eq]
  exact (F_x lam c 0 t x y).log (F_pos hM hc t x y).ne'

lemma v_eq (hM : 0 < M) (hc : ∀ m, 0 < c m) : v lam c = P lam c 1 := by
  funext t x y; exact (log_x hM hc t x y).deriv

lemma iter2 {f g h : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (g x) x) (h2 : ∀ x, HasDerivAt g (h x) x) :
    iteratedDeriv 2 f = h := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun x => (h1 x).deriv]
  exact funext fun x => (h2 x).deriv

lemma iter3 {f g h k : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (g x) x) (h2 : ∀ x, HasDerivAt g (h x) x)
    (h3 : ∀ x, HasDerivAt h (k x) x) : iteratedDeriv 3 f = k := by
  rw [iteratedDeriv_succ, iter2 h1 h2]
  exact funext fun x => (h3 x).deriv

lemma ubar_eq (hM : 0 < M) (hc : ∀ m, 0 < c m) :
    ubar lam c = fun t x y => -2 * (P lam c 2 t x y - P lam c 1 t x y * P lam c 1 t x y) := by
  funext t x y
  rw [ubar, iter2 (fun x => log_x hM hc t x y) (fun x => P_x (lam := lam) hM hc 1 t x y)]

lemma P_smooth (hM : 0 < M) (hc : ∀ m, 0 < c m) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => P lam c n p.1 p.2.1 p.2.2) := by
  unfold P
  refine ContDiff.div ?_ ?_ fun p => (F_pos hM hc _ _ _).ne' <;> unfold F <;> fun_prop

lemma v_yy (hM : 0 < M) (hc : ∀ m, 0 < c m) (t x : ℝ) : iteratedDeriv 2 (P lam c 1 t x) = fun y =>
    P lam c 5 t x y - 2 * P lam c 3 t x y * P lam c 2 t x y - P lam c 1 t x y * P lam c 4 t x y
      + 2 * P lam c 1 t x y * P lam c 2 t x y * P lam c 2 t x y := by
  refine iter2 (fun y => P_y (lam := lam) hM hc 1 t x y) fun y => ?_
  refine HasDerivAt.congr_deriv ((P_y (lam := lam) hM hc 3 t x y).fun_sub ((P_y (lam := lam) hM hc 1 t x y).fun_mul (P_y (lam := lam) hM hc 2 t x y))) ?_
  ring

lemma u_yy (hM : 0 < M) (hc : ∀ m, 0 < c m) (t x : ℝ) :
    iteratedDeriv 2 (fun y => -2 * (P lam c 2 t x y - P lam c 1 t x y * P lam c 1 t x y)) = fun y =>
      -2 * ((P lam c 6 t x y - P lam c 4 t x y * P lam c 2 t x y)
        - 2 * P lam c 2 t x y * (P lam c 4 t x y - P lam c 2 t x y * P lam c 2 t x y)
        - 2 * (P lam c 3 t x y - P lam c 1 t x y * P lam c 2 t x y) ^ 2
        - 2 * P lam c 1 t x y * (P lam c 5 t x y - 2 * P lam c 3 t x y * P lam c 2 t x y
          - P lam c 1 t x y * P lam c 4 t x y + 2 * P lam c 1 t x y * P lam c 2 t x y * P lam c 2 t x y)) := by
  refine iter2 (g := fun y => -2 * ((P lam c 4 t x y - P lam c 2 t x y * P lam c 2 t x y)
      - 2 * (P lam c 1 t x y * (P lam c 3 t x y - P lam c 1 t x y * P lam c 2 t x y)))) (fun y => ?_) fun y => ?_
  · refine HasDerivAt.congr_deriv (((P_y (lam := lam) hM hc 2 t x y).fun_sub ((P_y (lam := lam) hM hc 1 t x y).fun_mul (P_y (lam := lam) hM hc 1 t x y))).const_mul (-2)) ?_
    ring
  · refine HasDerivAt.congr_deriv ((((P_y (lam := lam) hM hc 4 t x y).fun_sub ((P_y (lam := lam) hM hc 2 t x y).fun_mul (P_y (lam := lam) hM hc 2 t x y))).fun_sub
      (((P_y (lam := lam) hM hc 1 t x y).fun_mul ((P_y (lam := lam) hM hc 3 t x y).fun_sub
        ((P_y (lam := lam) hM hc 1 t x y).fun_mul (P_y (lam := lam) hM hc 2 t x y)))).const_mul 2)).const_mul (-2)) ?_
    ring

lemma u_x (hM : 0 < M) (hc : ∀ m, 0 < c m) (t x y : ℝ) :
    HasDerivAt (fun s => -2 * (P lam c 2 t s y - P lam c 1 t s y * P lam c 1 t s y))
      (-2 * (P lam c 3 t x y - 3 * (P lam c 2 t x y * P lam c 1 t x y)
        + 2 * (P lam c 1 t x y * (P lam c 1 t x y * P lam c 1 t x y)))) x := by
  refine HasDerivAt.congr_deriv (((P_x (lam := lam) hM hc 2 t x y).fun_sub ((P_x (lam := lam) hM hc 1 t x y).fun_mul (P_x (lam := lam) hM hc 1 t x y))).const_mul (-2)) ?_
  ring

lemma u_xxx (hM : 0 < M) (hc : ∀ m, 0 < c m) (t y : ℝ) :
    iteratedDeriv 3 (fun s => -2 * (P lam c 2 t s y - P lam c 1 t s y * P lam c 1 t s y)) = fun x =>
      -2 * (P lam c 5 t x y - 5 * P lam c 4 t x y * P lam c 1 t x y - 10 * P lam c 3 t x y * P lam c 2 t x y
        + 20 * P lam c 3 t x y * P lam c 1 t x y ^ 2 + 30 * P lam c 2 t x y ^ 2 * P lam c 1 t x y
        - 60 * P lam c 2 t x y * P lam c 1 t x y ^ 3 + 24 * P lam c 1 t x y ^ 5) := by
  refine iter3 (fun x => u_x (lam := lam) hM hc t x y) (h := fun x => -2 * (P lam c 4 t x y
      - 4 * (P lam c 3 t x y * P lam c 1 t x y) - 3 * (P lam c 2 t x y * P lam c 2 t x y)
      + 12 * (P lam c 2 t x y * (P lam c 1 t x y * P lam c 1 t x y))
      - 6 * ((P lam c 1 t x y * P lam c 1 t x y) * (P lam c 1 t x y * P lam c 1 t x y)))) (fun x => ?_) fun x => ?_
  · have p1 := P_x (lam := lam) hM hc 1 t x y
    have p2 := P_x (lam := lam) hM hc 2 t x y
    have p3 := P_x (lam := lam) hM hc 3 t x y
    refine HasDerivAt.congr_deriv (((p3.fun_sub ((p2.fun_mul p1).const_mul 3)).fun_add
      ((p1.fun_mul (p1.fun_mul p1)).const_mul 2)).const_mul (-2)) ?_
    ring
  · have p1 := P_x (lam := lam) hM hc 1 t x y
    have p2 := P_x (lam := lam) hM hc 2 t x y
    have p3 := P_x (lam := lam) hM hc 3 t x y
    have p4 := P_x (lam := lam) hM hc 4 t x y
    refine HasDerivAt.congr_deriv (((((p4.fun_sub ((p3.fun_mul p1).const_mul 4)).fun_sub ((p2.fun_mul p2).const_mul 3)).fun_add
      ((p2.fun_mul (p1.fun_mul p1)).const_mul 12)).fun_sub
      (((p1.fun_mul p1).fun_mul (p1.fun_mul p1)).const_mul 6)).const_mul (-2)) ?_
    ring

lemma v_xx (hM : 0 < M) (hc : ∀ m, 0 < c m) (t y : ℝ) : iteratedDeriv 2 (fun s => P lam c 1 t s y) = fun x =>
    P lam c 3 t x y - 3 * P lam c 2 t x y * P lam c 1 t x y + 2 * P lam c 1 t x y ^ 3 := by
  refine iter2 (fun x => P_x (lam := lam) hM hc 1 t x y) fun x => ?_
  refine HasDerivAt.congr_deriv ((P_x (lam := lam) hM hc 2 t x y).fun_sub ((P_x (lam := lam) hM hc 1 t x y).fun_mul (P_x (lam := lam) hM hc 1 t x y))) ?_
  ring

lemma system (hM : 0 < M) (hc : ∀ m, 0 < c m) (t : ℝ) : BacklundSystem 0 (v lam c t) (ubar lam c t) := by
  rw [v_eq hM hc, ubar_eq hM hc]
  intro x y
  have h1 : deriv (P lam c 1 t x) y = _ := (P_y (lam := lam) hM hc 1 t x y).deriv
  have h2 := congrFun (v_xx (lam := lam) hM hc t y) x
  have h3 := (P_x (lam := lam) hM hc 1 t x y).deriv
  have h4 := ((P_x (lam := lam) hM hc 1 t x y).fun_pow 2).deriv
  have h5 := (u_x (lam := lam) hM hc t x y).deriv
  have h6 : deriv (fun s => (0 : ℝ → ℝ → ℝ) s y) x = 0 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h2, h4, h5]; push_cast; ring
  · rw [h1, h2, h4, h6]; push_cast; ring
  · rw [h3]; simp only [Pi.zero_apply]; ring

lemma kp (hM : 0 < M) (hc : ∀ m, 0 < c m) :
    SolvesKP (ubar lam c) (fun t x y => -2 * iteratedDeriv 2 (v lam c t x) y) := by
  rw [v_eq hM hc, ubar_eq hM hc]
  intro t x y
  simp only [v_yy (lam := lam) hM hc]
  constructor
  · rw [u_yy (lam := lam) hM hc]
    have p1 := P_x (lam := lam) hM hc 1 t x y
    have p2 := P_x (lam := lam) hM hc 2 t x y
    have p3 := P_x (lam := lam) hM hc 3 t x y
    have p4 := P_x (lam := lam) hM hc 4 t x y
    have p5 := P_x (lam := lam) hM hc 5 t x y
    refine HasDerivAt.congr_deriv ((((p5.fun_sub ((p3.const_mul 2).fun_mul p2)).fun_sub (p1.fun_mul p4)).fun_add
      (((p1.const_mul 2).fun_mul p2).fun_mul p2)).const_mul (-2)) ?_
    ring
  · have ht := (((P_t (lam := lam) hM hc 2 t x y).fun_sub ((P_t (lam := lam) hM hc 1 t x y).fun_mul (P_t (lam := lam) hM hc 1 t x y))).const_mul
      (-2)).deriv
    rw [ht, (u_x (lam := lam) hM hc t x y).deriv, congrFun (u_xxx (lam := lam) hM hc t y) x]
    ring

lemma two (a b r s t x y : ℝ) : ubar ![a, b] ![Real.exp r, Real.exp s] t x y =
      -2 * ((b - a) / 2) ^ 2 /
        Real.cosh (((b - a) * x + (b ^ 2 - a ^ 2) * y - 4 * (b ^ 3 - a ^ 3) * t + (s - r)) / 2) ^ 2 := by
  have hc : ∀ m, 0 < (![Real.exp r, Real.exp s] : Fin 2 → ℝ) m := by
    intro m; fin_cases m <;> simp [Real.exp_pos]
  rw [ubar_eq (by norm_num) hc]
  simp only [P, F, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  set g := (((b - a) * x + (b ^ 2 - a ^ 2) * y - 4 * (b ^ 3 - a ^ 3) * t + (s - r)) / 2) with hg
  set p := (r + (a * x + a ^ 2 * y - 4 * a ^ 3 * t) + (s + (b * x + b ^ 2 * y - 4 * b ^ 3 * t))) / 2 with hp
  have e1 : Real.exp r * Real.exp (a * x + a ^ 2 * y - 4 * a ^ 3 * t) = Real.exp p * Real.exp (-g) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hg, hp]; ring
  have e2 : Real.exp s * Real.exp (b * x + b ^ 2 * y - 4 * b ^ 3 * t) = Real.exp p * Real.exp g := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hg, hp]; ring
  have r1 : ∀ n : ℕ, Real.exp r * a ^ n * Real.exp (a * x + a ^ 2 * y - 4 * a ^ 3 * t) =
      a ^ n * (Real.exp p * Real.exp (-g)) := fun n => by rw [← e1]; ring
  have r2 : ∀ n : ℕ, Real.exp s * b ^ n * Real.exp (b * x + b ^ 2 * y - 4 * b ^ 3 * t) =
      b ^ n * (Real.exp p * Real.exp g) := fun n => by rw [← e2]; ring
  simp only [r1, r2]
  have hE : Real.exp g * Real.exp (-g) = 1 := by rw [← Real.exp_add]; simp
  have h1 := Real.exp_pos g
  have h2 := Real.exp_pos (-g)
  have h3 := Real.exp_pos p
  rw [Real.cosh_eq]
  generalize Real.exp g = X at *
  generalize Real.exp (-g) = Z at *
  generalize Real.exp p = Q at *
  have h4 : X + Z ≠ 0 := by positivity
  have h5 : Z + X ≠ 0 := by positivity
  have h6 : a ^ 0 * (Q * Z) + b ^ 0 * (Q * X) = Q * (X + Z) := by ring
  rw [h6]
  field_simp
  linear_combination (-(b - a) ^ 2) * hE

end KPTree

open KPTree OMA.S_arxiv_2412_12530_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_12530_c2.main := by
  refine ⟨fun M lam c hM hc => ⟨?_, ?_, system hM hc, kp hM hc⟩, two⟩
  · rw [v_eq hM hc]; exact P_smooth hM hc 1
  · rw [ubar_eq hM hc]
    exact contDiff_const.mul ((P_smooth hM hc 2).sub ((P_smooth hM hc 1).mul (P_smooth hM hc 1)))
