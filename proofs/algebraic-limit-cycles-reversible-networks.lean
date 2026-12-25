import OMAStatements.S_algebraic_limit_cycles_reversible_networks
import Mathlib

namespace OMA_H_S
open OMA.S_algebraic_limit_cycles_reversible_networks

lemma mem_S (m : ℕ) (q : ℕ × ℕ) : q ∈ simplexFinset m ↔ q.1 + q.2 ≤ m := by
  unfold simplexFinset
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩

lemma shiftX (n : ℕ) (hn : 1 ≤ n) (f g : ℕ → ℕ → ℝ) (x y : ℝ) :
    ∑ p ∈ simplexFinset (n-1), (f p.1 p.2 * x^p.1 * y^p.2 - g p.1 p.2 * x^(p.1+1) * y^p.2)
    = evalPoly n (fun a b => (if a+b ≤ n-1 then f a b else 0) - (if 1 ≤ a then g (a-1) b else 0)) x y := by
  unfold evalPoly
  simp only [sub_mul, ite_mul, zero_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  · apply Finset.sum_congr
    · ext q; simp only [Finset.mem_filter, mem_S]; omega
    · intros; rfl
  · refine Finset.sum_bij' (fun p _ => (p.1+1, p.2)) (fun p _ => (p.1-1, p.2)) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_filter, mem_S] at ha ⊢; omega
    · intro a ha; simp only [Finset.mem_filter, mem_S] at ha ⊢; omega
    · intro a _; simp
    · intro a ha; simp only [Finset.mem_filter] at ha
      ext <;> simp; omega
    · intro a _; simp

lemma shiftY (n : ℕ) (hn : 1 ≤ n) (f g : ℕ → ℕ → ℝ) (x y : ℝ) :
    ∑ p ∈ simplexFinset (n-1), (f p.1 p.2 * x^p.1 * y^p.2 - g p.1 p.2 * x^p.1 * y^(p.2+1))
    = evalPoly n (fun a b => (if a+b ≤ n-1 then f a b else 0) - (if 1 ≤ b then g a (b-1) else 0)) x y := by
  unfold evalPoly
  simp only [sub_mul, ite_mul, zero_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  · apply Finset.sum_congr
    · ext q; simp only [Finset.mem_filter, mem_S]; omega
    · intros; rfl
  · refine Finset.sum_bij' (fun p _ => (p.1, p.2+1)) (fun p _ => (p.1, p.2-1)) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_filter, mem_S] at ha ⊢; omega
    · intro a ha; simp only [Finset.mem_filter, mem_S] at ha ⊢; omega
    · intro a _; simp
    · intro a ha; simp only [Finset.mem_filter] at ha
      ext <;> simp; omega
    · intro a _; simp

lemma conv (n : ℕ) (hn : 1 ≤ n) (p q : ℕ → ℕ → ℝ) (H : IsCrossStencilCoeffs n p q) :
    ∃ net : CrossStencilNetwork n,
      (∀ x y, netP net x y = evalPoly n p x y) ∧ (∀ x y, netQ net x y = evalPoly n q x y) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  let fX : ℕ → ℕ → ℝ := fun i j => if i = 0 then p 0 j else max (p i j) 0 + 1
  let gX : ℕ → ℕ → ℝ := fun i j => if i+1+j ≤ n-1 then fX (i+1) j - p (i+1) j else - p (i+1) j
  let fY : ℕ → ℕ → ℝ := fun i j => if j = 0 then q i 0 else max (q i j) 0 + 1
  let gY : ℕ → ℕ → ℝ := fun i j => if i+(j+1) ≤ n-1 then fY i (j+1) - q i (j+1) else - q i (j+1)
  have pos : ∀ r : ℝ, 0 < max r 0 + 1 := fun r => by have := le_max_right r 0; linarith
  refine ⟨⟨fX, gX, fY, gY, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j h
    simp only [fX]; split_ifs
    · exact h2 j (by omega)
    · exact pos _
  · intro i j h
    simp only [gX]; split_ifs with c
    · have e : fX (i+1) j = max (p (i+1) j) 0 + 1 := by simp [fX]
      have := le_max_left (p (i+1) j) 0
      linarith
    · have := h3 (i+1) j (by omega) (by omega)
      linarith
  · intro i j h
    simp only [fY]; split_ifs
    · exact h5 i (by omega)
    · exact pos _
  · intro i j h
    simp only [gY]; split_ifs with c
    · have e : fY i (j+1) = max (q i (j+1)) 0 + 1 := by simp [fY]
      have := le_max_left (q i (j+1)) 0
      linarith
    · have := h6 i (j+1) (by omega) (by omega)
      linarith
  · intro x y
    unfold netP
    rw [shiftX n hn]
    unfold evalPoly
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hm => ?_
    rw [mem_S] at hm
    dsimp only at hm ⊢
    congr 2
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      by_cases c : 0 + b ≤ n-1
      · rw [if_pos c, if_neg (by omega), sub_zero]
        simp [fX]
      · have : b = n := by omega
        subst this
        rw [if_neg c, if_neg (by omega), h1, sub_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, a = k+1 := ⟨a-1, by omega⟩
      rw [if_pos (show 1 ≤ k+1 by omega), Nat.add_sub_cancel]
      simp only [gX]
      split_ifs <;> ring
  · intro x y
    unfold netQ
    rw [shiftY n hn]
    unfold evalPoly
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hm => ?_
    rw [mem_S] at hm
    dsimp only at hm ⊢
    congr 2
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      by_cases c : a + 0 ≤ n-1
      · rw [if_pos c, if_neg (by omega), sub_zero]
        simp [fY]
      · have : a = n := by omega
        subst this
        rw [if_neg c, if_neg (by omega), h4, sub_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, b = k+1 := ⟨b-1, by omega⟩
      rw [if_pos (show 1 ≤ k+1 by omega), Nat.add_sub_cancel]
      simp only [gY]
      split_ifs <;> ring

def pc (a b : ℕ) : ℝ := if a = 1 ∧ b = 0 then (-11244806 : ℝ) else if a = 0 ∧ b = 0 then (307176 : ℝ) else if a = 0 ∧ b = 1 then (11078410 : ℝ) else if a = 5 ∧ b = 0 then (-12800 : ℝ) else if a = 4 ∧ b = 1 then (-2560 : ℝ) else if a = 3 ∧ b = 2 then (-4096 : ℝ) else if a = 3 ∧ b = 0 then (366584 : ℝ) else if a = 4 ∧ b = 0 then (-174240 : ℝ) else if a = 3 ∧ b = 1 then (843072 : ℝ) else if a = 2 ∧ b = 2 then (-499584 : ℝ) else if a = 2 ∧ b = 0 then (-3923808 : ℝ) else if a = 2 ∧ b = 3 then (-2560 : ℝ) else if a = 2 ∧ b = 1 then (-349528 : ℝ) else if a = 1 ∧ b = 2 then (-3671320 : ℝ) else if a = 1 ∧ b = 3 then (373440 : ℝ) else if a = 1 ∧ b = 1 then (10562880 : ℝ) else if a = 0 ∧ b = 2 then (74400 : ℝ) else if a = 0 ∧ b = 3 then (31800 : ℝ) else if a = 1 ∧ b = 4 then (-12800 : ℝ) else if a = 0 ∧ b = 4 then (84000 : ℝ) else 0
def qc (a b : ℕ) : ℝ := if a = 1 ∧ b = 0 then (11078390 : ℝ) else if a = 0 ∧ b = 0 then (307224 : ℝ) else if a = 0 ∧ b = 1 then (-11244794 : ℝ) else if a = 4 ∧ b = 1 then (-12800 : ℝ) else if a = 3 ∧ b = 2 then (-2560 : ℝ) else if a = 2 ∧ b = 3 then (-4096 : ℝ) else if a = 2 ∧ b = 1 then (-3671320 : ℝ) else if a = 4 ∧ b = 0 then (84000 : ℝ) else if a = 3 ∧ b = 1 then (373440 : ℝ) else if a = 2 ∧ b = 2 then (-499584 : ℝ) else if a = 2 ∧ b = 0 then (74400 : ℝ) else if a = 3 ∧ b = 0 then (31800 : ℝ) else if a = 1 ∧ b = 3 then (843072 : ℝ) else if a = 1 ∧ b = 1 then (10562880 : ℝ) else if a = 1 ∧ b = 2 then (-349528 : ℝ) else if a = 0 ∧ b = 3 then (366584 : ℝ) else if a = 0 ∧ b = 2 then (-3923808 : ℝ) else if a = 1 ∧ b = 4 then (-2560 : ℝ) else if a = 0 ∧ b = 4 then (-174240 : ℝ) else if a = 0 ∧ b = 5 then (-12800 : ℝ) else 0

def H (a b : ℝ) : ℝ := 5 * (a - 6) ^ 2 - 6 * (a - 6) * (b - 6) + 5 * (b - 6) ^ 2 - 16
def Hx (a b : ℝ) : ℝ := 10*(a-6) - 6*(b-6)
def Hy (a b : ℝ) : ℝ := 10*(b-6) - 6*(a-6)
def M (a b : ℝ) : ℝ := -239*a^2+1040*a*b+1375*b^2+100
def N (a b : ℝ) : ℝ := 1375*a^2+1040*a*b-239*b^2+100
def K (a b : ℝ) : ℝ := 825*a^2-825*b^2+3600*a-3600*b
def VP (a b : ℝ) : ℝ := -6*(a-6)+10*(b-6) + H a b * (-(Hx a b * M a b) + Hy a b * K a b)
def VQ (a b : ℝ) : ℝ := -10*(a-6)+6*(b-6) + H a b * (-(Hy a b * N a b) - Hx a b * K a b)

lemma S5 : simplexFinset 5 = {(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(4,0),(4,1),(5,0)} := by
  decide

lemma evP (x y : ℝ) : evalPoly 5 pc x y = VP x y := by
  unfold evalPoly
  rw [S5]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  norm_num [pc, VP, H, Hx, Hy, M, K]
  ring

lemma evQ (x y : ℝ) : evalPoly 5 qc x y = VQ x y := by
  unfold evalPoly
  rw [S5]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  norm_num [qc, VQ, H, Hx, Hy, N, K]
  ring

lemma coeffs : IsCrossStencilCoeffs 5 pc qc := by
  refine ⟨by norm_num [pc], ?_, ?_, by norm_num [qc], ?_, ?_⟩
  · intro b hb
    have : b ≤ 4 := hb
    interval_cases b <;> norm_num [pc]
  · intro a b ha h
    have : a ≤ 5 := by omega
    have hb : b = 5 - a := by omega
    subst hb
    interval_cases a <;> norm_num [pc]
  · intro a ha
    have : a ≤ 4 := ha
    interval_cases a <;> norm_num [qc]
  · intro a b hb h
    have : b ≤ 5 := by omega
    have ha : a = 5 - b := by omega
    subst ha
    interval_cases b <;> norm_num [qc]

lemma cyc : ∃ (net : CrossStencilNetwork 5) (h : ℝ → ℝ → ℝ) (x y : ℝ → ℝ) (T : ℝ),
      0 < T ∧
      (∀ a b, h a b = 5 * (a - 6) ^ 2 - 6 * (a - 6) * (b - 6) + 5 * (b - 6) ^ 2 - 16) ∧
      (∀ t, 0 < x t ∧ 0 < y t) ∧
      (∀ t, x (t + T) = x t ∧ y (t + T) = y t) ∧
      (∃ t₁ t₂, x t₁ ≠ x t₂) ∧
      (∀ t, HasDerivAt x (netP net (x t) (y t)) t ∧ HasDerivAt y (netQ net (x t) (y t)) t) ∧
      (∀ t, h (x t) (y t) = 0) ∧
      (∀ (u v : ℝ → ℝ) (T' : ℝ), 0 < T' →
        (∀ t, u (t + T') = u t ∧ v (t + T') = v t) →
        (∀ t, HasDerivAt u (netP net (u t) (v t)) t ∧ HasDerivAt v (netQ net (u t) (v t)) t) →
        (∀ t, |h (u t) (v t)| < 8) →
        ∀ t, h (u t) (v t) = 0) := by
  obtain ⟨net, hP, hQ⟩ := conv 5 (by norm_num) pc qc coeffs
  have eP : ∀ a b, netP net a b = VP a b := fun a b => by rw [hP, evP]
  have eQ : ∀ a b, netQ net a b = VQ a b := fun a b => by rw [hQ, evQ]
  let X : ℝ → ℝ := fun t => 6 + 2 * Real.cos (8*t) + Real.sin (8*t)
  let Y : ℝ → ℝ := fun t => 6 + 2 * Real.cos (8*t) - Real.sin (8*t)
  have h0 : ∀ t, H (X t) (Y t) = 0 := by
    intro t
    have := Real.sin_sq_add_cos_sq (8*t)
    simp only [H, X, Y]
    linear_combination 16 * this
  refine ⟨net, H, X, Y, Real.pi/4, by positivity, fun a b => rfl, ?_, ?_, ?_, ?_, h0, ?_⟩
  · intro t
    have a := Real.neg_one_le_cos (8*t)
    have b := Real.neg_one_le_sin (8*t)
    have c := Real.sin_le_one (8*t)
    constructor <;> simp only [X, Y] <;> linarith
  · intro t
    have e : 8*(t + Real.pi/4) = 8*t + 2*Real.pi := by ring
    simp only [X, Y, e, Real.cos_add_two_pi, Real.sin_add_two_pi, and_self]
  · refine ⟨0, Real.pi/8, ?_⟩
    have e : 8*(Real.pi/8) = Real.pi := by ring
    simp only [X, e, mul_zero, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi]
    norm_num
  · intro t
    have hl : HasDerivAt (fun t : ℝ => 8*t) 8 t := by
      simpa using (hasDerivAt_id t).const_mul (8:ℝ)
    have hc := hl.cos
    have hs := hl.sin
    have dx := ((hc.const_mul 2).const_add 6).add hs
    have dy := ((hc.const_mul 2).const_add 6).sub hs
    constructor
    · rw [eP]
      refine dx.congr_deriv ?_
      unfold VP
      rw [h0]
      simp only [X, Y]; ring
    · rw [eQ]
      refine dy.congr_deriv ?_
      unfold VQ
      rw [h0]
      simp only [X, Y]; ring
  · intro u v T hT hper hd hb
    let V : ℝ → ℝ := fun t => H (u t) (v t) ^ 2
    let W : ℝ → ℝ := fun t => -(2 * H (u t) (v t)^2 * (Hx (u t) (v t)^2 * M (u t) (v t) + Hy (u t) (v t)^2 * N (u t) (v t)))
    have dV : ∀ t, HasDerivAt V (W t) t := by
      intro t
      have du := (hd t).1
      have dv := (hd t).2
      rw [eP] at du
      rw [eQ] at dv
      have a := du.sub_const 6
      have b := dv.sub_const 6
      have d := ((((a.pow 2).const_mul 5).sub ((a.const_mul 6).mul b)).add ((b.pow 2).const_mul 5)).sub_const 16
      have d2 := d.pow 2
      refine d2.congr_deriv ?_
      simp only [W, VP, VQ, H, Hx, Hy, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      push_cast
      ring
    have box : ∀ t, 3 < u t ∧ u t < 9 ∧ 3 < v t ∧ v t < 9 := by
      intro t
      have h1 := (abs_lt.1 (hb t)).2
      unfold H at h1
      have hu : (u t - 6)^2 < 9 := by nlinarith [sq_nonneg (3*(u t - 6) - 5*(v t - 6))]
      have hv : (v t - 6)^2 < 9 := by nlinarith [sq_nonneg (5*(u t - 6) - 3*(v t - 6))]
      have a := abs_lt_of_sq_lt_sq' (show (u t - 6)^2 < 3^2 by linarith) (by norm_num)
      have b := abs_lt_of_sq_lt_sq' (show (v t - 6)^2 < 3^2 by linarith) (by norm_num)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [a.1, a.2, b.1, b.2]
    have pos : ∀ t, 0 < M (u t) (v t) ∧ 0 < N (u t) (v t) := by
      intro t
      obtain ⟨a, b, c, d⟩ := box t
      have key : ∀ r s : ℝ, 3 < r → r < 9 → 3 < s → s < 9 → 0 < M r s := by
        intro r s a b c d
        unfold M
        have e1 : r^2 ≤ 81 := by nlinarith
        have e2 : 9 ≤ s^2 := by nlinarith
        have e3 : 9 ≤ r*s := by nlinarith
        linarith
      refine ⟨key _ _ a b c d, ?_⟩
      have := key _ _ c d a b
      unfold M at this
      unfold N
      nlinarith
    have Wle : ∀ t, W t ≤ 0 := by
      intro t
      have := (pos t).1
      have := (pos t).2
      simp only [W, neg_nonpos]
      positivity
    have anti : Antitone V := antitone_of_hasDerivAt_nonpos dV Wle
    have Vper : ∀ t, V (t+T) = V t := fun t => by simp only [V, (hper t).1, (hper t).2]
    intro t
    have cst : ∀ s ∈ Set.Ioo (t - T/2) (t - T/2 + T), V s = V (t - T/2) := by
      intro s hs
      have a := anti hs.1.le
      have b := anti hs.2.le
      rw [Vper] at b
      exact le_antisymm a b
    have ev : V =ᶠ[nhds t] fun _ => V (t - T/2) := by
      filter_upwards [Ioo_mem_nhds (show t - T/2 < t by linarith) (show t < t - T/2 + T by linarith)] with s hs
      exact cst s hs
    have W0 : W t = 0 := (dV t).unique ((hasDerivAt_const t (V (t - T/2))).congr_of_eventuallyEq ev)
    by_contra hne
    have hM := (pos t).1
    have hN := (pos t).2
    have h2 : 0 < H (u t) (v t)^2 := by positivity
    simp only [W, neg_eq_zero] at W0
    have S0 : Hx (u t) (v t)^2 * M (u t) (v t) + Hy (u t) (v t)^2 * N (u t) (v t) = 0 := by
      rcases mul_eq_zero.1 W0 with h | h
      · linarith
      · exact h
    have a0 : 0 ≤ Hx (u t) (v t)^2 * M (u t) (v t) := by positivity
    have b0 : 0 ≤ Hy (u t) (v t)^2 * N (u t) (v t) := by positivity
    have x0 : Hx (u t) (v t) = 0 := by
      have : Hx (u t) (v t)^2 * M (u t) (v t) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact pow_eq_zero_iff two_ne_zero |>.1 h
      · linarith
    have y0 : Hy (u t) (v t) = 0 := by
      have : Hy (u t) (v t)^2 * N (u t) (v t) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact pow_eq_zero_iff two_ne_zero |>.1 h
      · linarith
    unfold Hx at x0
    unfold Hy at y0
    have eu : u t = 6 := by linarith
    have ev' : v t = 6 := by linarith
    have := hb t
    rw [eu, ev'] at this
    norm_num [H] at this

end OMA_H_S

open OMA.S_algebraic_limit_cycles_reversible_networks in
theorem OMA.solution : type_of% @OMA.S_algebraic_limit_cycles_reversible_networks.main := by
  have dbl : ∀ n, 1 ≤ n → 2 * harnackM n = (n - 1) * (n - 2) + if Even n then 2 else 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    have e : Even (k * (k-1)) := Nat.even_mul_pred_self k
    unfold harnackM
    rw [show k+1-1 = k by omega, show k+1-2 = k-1 by omega]
    obtain ⟨r, hr⟩ := e
    split_ifs <;> omega
  have strict : ∀ n, 1 ≤ n → harnackM n ≤ harnackM (n+1) ∧ (3 ≤ n → harnackM n < harnackM (n+1)) := by
    intro n hn
    have a := dbl n hn
    have b := dbl (n+1) (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    rw [show k+1-1 = k by omega, show k+1-2 = k-1 by omega] at a
    rw [show k+1+1-1 = k+1 by omega, show k+1+1-2 = k by omega] at b
    have e : (k+1)*k = k*(k-1) + 2*k := by
      cases k with
      | zero => rfl
      | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [e] at b
    by_cases c : Even (k+1)
    · have c' : ¬ Even (k+1+1) := by simp [Nat.even_add_one, c]
      rw [if_pos c] at a
      rw [if_neg c'] at b
      have : 1 ≤ k := by
        rcases c with ⟨r, hr⟩; omega
      constructor
      · omega
      · intro; omega
    · have c' : Even (k+1+1) := Nat.even_add_one.2 c
      rw [if_neg c] at a
      rw [if_pos c'] at b
      constructor
      · omega
      · intro; omega
  refine ⟨⟨⟨by decide, by decide, by decide, by decide⟩, dbl, ?_, fun n hn => (strict n (by omega)).2 hn⟩, ?_, OMA_H_S.cyc⟩
  · intro n m hn h
    induction h with
    | refl => exact le_rfl
    | step h ih => exact ih.trans (strict _ (le_trans hn h)).1
  · intro n hn
    refine ⟨fun net => ⟨?_, ?_, ?_⟩, fun p q H => OMA_H_S.conv n hn p q H⟩
    · refine ⟨fun a b => (if a+b ≤ n-1 then net.kfX a b else 0) - (if 1 ≤ a then net.kbX (a-1) b else 0),
        fun a b => (if a+b ≤ n-1 then net.kfY a b else 0) - (if 1 ≤ b then net.kbY a (b-1) else 0),
        ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun x y => OMA_H_S.shiftX n hn _ _ x y, fun x y => OMA_H_S.shiftY n hn _ _ x y⟩
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), sub_zero]
      · intro b hb
        dsimp only
        rw [if_pos (by omega), if_neg (by omega), sub_zero]
        exact net.kfX_pos 0 b (by omega)
      · intro a b ha h
        dsimp only
        rw [if_neg (by omega), if_pos ha, zero_sub, neg_lt_zero]
        exact net.kbX_pos _ _ (by omega)
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), sub_zero]
      · intro a ha
        dsimp only
        rw [if_pos (by omega), if_neg (by omega), sub_zero]
        exact net.kfY_pos a 0 (by omega)
      · intro a b hb h
        dsimp only
        rw [if_neg (by omega), if_pos hb, zero_sub, neg_lt_zero]
        exact net.kbY_pos _ _ (by omega)
    · intro y hy
      unfold netP
      refine Finset.sum_pos' (fun p hp => ?_) ⟨(0,0), (OMA_H_S.mem_S _ _).2 (by simp), ?_⟩
      · rw [OMA_H_S.mem_S] at hp
        have := (net.kfX_pos _ _ hp).le
        rw [zero_pow (Nat.succ_ne_zero p.1), mul_zero, zero_mul, sub_zero]
        positivity
      · simpa using net.kfX_pos 0 0 (by omega)
    · intro x hx
      unfold netQ
      refine Finset.sum_pos' (fun p hp => ?_) ⟨(0,0), (OMA_H_S.mem_S _ _).2 (by simp), ?_⟩
      · rw [OMA_H_S.mem_S] at hp
        have := (net.kfY_pos _ _ hp).le
        rw [zero_pow (Nat.succ_ne_zero p.2), mul_zero, sub_zero]
        positivity
      · simpa using net.kfY_pos 0 0 (by omega)
