import OMAStatements.S_mo_310574
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace OMA_mo_310574

open OMA.S_mo_310574

private lemma hull_convex_lt (H : NewtonHull) (a b : Nat) (hab : a < b) (hb : b < H.numEdges) :
    (H.vx (a + 1) - H.vx a) * (H.vy b - H.vy (b + 1)) <
    (H.vx (b + 1) - H.vx b) * (H.vy a - H.vy (a + 1)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a = b
    · subst h
      exact H.convex a hb
    · have hab' : a < b := by omega
      have h1 := ih hab' (by omega)
      have h2 := H.convex b hb
      have hdx_b : 0 < H.vx (b + 1) - H.vx b := by
        have := H.vx_strict b (by omega); omega
      have hdy_b : 0 < H.vy b - H.vy (b + 1) := by
        have := H.vy_strict b (by omega); omega
      -- From h1: dx_a * dy_b < dx_b * dy_a
      -- From h2: dx_b * dy_{b+1} < dx_{b+1} * dy_b
      -- Multiply h1 by dy_{b+1} and h2 by dy_a? Better: multiply h1 by dx_{b+1} and h2 by dx_a
      have hmul1 : (H.vx (a + 1) - H.vx a) * (H.vy b - H.vy (b + 1)) * (H.vx (b + 2) - H.vx (b + 1)) <
          (H.vx (b + 1) - H.vx b) * (H.vy a - H.vy (a + 1)) * (H.vx (b + 2) - H.vx (b + 1)) := by
        have hdx_b1 : 0 < H.vx (b + 2) - H.vx (b + 1) := by
          have : H.vx (b + 1) < H.vx (b + 2) := H.vx_strict (b + 1) hb; omega
        exact Nat.mul_lt_mul_of_pos_right h1 hdx_b1
      have hmul2 : (H.vx (a + 1) - H.vx a) * ((H.vx (b + 1) - H.vx b) * (H.vy (b + 1) - H.vy (b + 2))) <
          (H.vx (a + 1) - H.vx a) * ((H.vx (b + 2) - H.vx (b + 1)) * (H.vy b - H.vy (b + 1))) := by
        have hdx_a : 0 < H.vx (a + 1) - H.vx a := by
          have := H.vx_strict a (by omega); omega
        exact Nat.mul_lt_mul_of_pos_left h2 hdx_a
      have hcomb : (H.vx (b + 1) - H.vx b) * ((H.vx (a + 1) - H.vx a) * (H.vy (b + 1) - H.vy (b + 2))) <
          (H.vx (b + 1) - H.vx b) * ((H.vx (b + 2) - H.vx (b + 1)) * (H.vy a - H.vy (a + 1))) := by
        linarith
      exact Nat.lt_of_mul_lt_mul_left hcomb

private lemma reesVal_edge_eq (H : NewtonHull) (i : Nat) (hi : i < H.numEdges) :
    reesVal (edgeNormal H i) (H.vx i) (H.vy i) =
    reesVal (edgeNormal H i) (H.vx (i + 1)) (H.vy (i + 1)) := by
  simp only [reesVal, edgeNormal]
  set dx := H.vx (i + 1) - H.vx i
  set dy := H.vy i - H.vy (i + 1)
  set g := Nat.gcd dy dx
  have hdy : 0 < dy := by have := H.vy_strict i hi; omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left dx hdy
  have hgd1 : g ∣ dy := Nat.gcd_dvd_left dy dx
  have hgd2 : g ∣ dx := Nat.gcd_dvd_right dy dx
  have h1 : g * (dy / g) = dy := Nat.mul_div_cancel' hgd1
  have h2 : g * (dx / g) = dx := Nat.mul_div_cancel' hgd2
  apply Nat.eq_of_mul_eq_mul_left hg
  have hvx : H.vx i + dx = H.vx (i + 1) := by have := H.vx_strict i hi; omega
  have hvy : H.vy (i + 1) + dy = H.vy i := by have := H.vy_strict i hi; omega
  calc g * (dy / g * H.vx i + dx / g * H.vy i)
      = (g * (dy / g)) * H.vx i + (g * (dx / g)) * H.vy i := by ring
    _ = dy * H.vx i + dx * H.vy i := by rw [h1, h2]
    _ = dy * H.vx i + dx * (H.vy (i + 1) + dy) := by rw [hvy]
    _ = dy * (H.vx i + dx) + dx * H.vy (i + 1) := by ring
    _ = dy * H.vx (i + 1) + dx * H.vy (i + 1) := by rw [hvx]
    _ = (g * (dy / g)) * H.vx (i + 1) + (g * (dx / g)) * H.vy (i + 1) := by rw [h1, h2]
    _ = g * (dy / g * H.vx (i + 1) + dx / g * H.vy (i + 1)) := by ring

private lemma reesVal_step_right (H : NewtonHull) (i m : Nat) (him : i < m) (hm : m < H.numEdges) :
    reesVal (edgeNormal H i) (H.vx m) (H.vy m) <
    reesVal (edgeNormal H i) (H.vx (m + 1)) (H.vy (m + 1)) := by
  simp only [reesVal, edgeNormal]
  set dx := H.vx (i + 1) - H.vx i
  set dy := H.vy i - H.vy (i + 1)
  set g := Nat.gcd dy dx
  have hdy : 0 < dy := by have := H.vy_strict i (by omega); omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left dx hdy
  have h1 : g * (dy / g) = dy := Nat.mul_div_cancel' (Nat.gcd_dvd_left dy dx)
  have h2 : g * (dx / g) = dx := Nat.mul_div_cancel' (Nat.gcd_dvd_right dy dx)
  apply Nat.lt_of_mul_lt_mul_left (a := g)
  have hconv := hull_convex_lt H i m him hm
  have hvx : H.vx m + (H.vx (m + 1) - H.vx m) = H.vx (m + 1) := by
    have := H.vx_strict m hm; omega
  have hvy : H.vy (m + 1) + (H.vy m - H.vy (m + 1)) = H.vy m := by
    have := H.vy_strict m hm; omega
  have hL : g * (dy / g * H.vx m + dx / g * H.vy m) = dy * H.vx m + dx * H.vy m := by
    calc g * (dy / g * H.vx m + dx / g * H.vy m)
        = (g * (dy / g)) * H.vx m + (g * (dx / g)) * H.vy m := by ring
      _ = dy * H.vx m + dx * H.vy m := by rw [h1, h2]
  have hR : g * (dy / g * H.vx (m + 1) + dx / g * H.vy (m + 1)) =
      dy * H.vx (m + 1) + dx * H.vy (m + 1) := by
    calc g * (dy / g * H.vx (m + 1) + dx / g * H.vy (m + 1))
        = (g * (dy / g)) * H.vx (m + 1) + (g * (dx / g)) * H.vy (m + 1) := by ring
      _ = dy * H.vx (m + 1) + dx * H.vy (m + 1) := by rw [h1, h2]
  rw [hL, hR, ← hvx, ← hvy]
  linarith

private lemma reesVal_step_left (H : NewtonHull) (i m : Nat) (hmi : m < i) (hi : i < H.numEdges) :
    reesVal (edgeNormal H i) (H.vx (m + 1)) (H.vy (m + 1)) <
    reesVal (edgeNormal H i) (H.vx m) (H.vy m) := by
  simp only [reesVal, edgeNormal]
  set dx := H.vx (i + 1) - H.vx i
  set dy := H.vy i - H.vy (i + 1)
  set g := Nat.gcd dy dx
  have hdy : 0 < dy := by have := H.vy_strict i hi; omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left dx hdy
  have h1 : g * (dy / g) = dy := Nat.mul_div_cancel' (Nat.gcd_dvd_left dy dx)
  have h2 : g * (dx / g) = dx := Nat.mul_div_cancel' (Nat.gcd_dvd_right dy dx)
  apply Nat.lt_of_mul_lt_mul_left (a := g)
  have hconv := hull_convex_lt H m i hmi hi
  have hvx : H.vx m + (H.vx (m + 1) - H.vx m) = H.vx (m + 1) := by
    have := H.vx_strict m (by omega); omega
  have hvy : H.vy (m + 1) + (H.vy m - H.vy (m + 1)) = H.vy m := by
    have := H.vy_strict m (by omega); omega
  have hL : g * (dy / g * H.vx (m + 1) + dx / g * H.vy (m + 1)) =
      dy * H.vx (m + 1) + dx * H.vy (m + 1) := by
    calc g * (dy / g * H.vx (m + 1) + dx / g * H.vy (m + 1))
        = (g * (dy / g)) * H.vx (m + 1) + (g * (dx / g)) * H.vy (m + 1) := by ring
      _ = dy * H.vx (m + 1) + dx * H.vy (m + 1) := by rw [h1, h2]
  have hR : g * (dy / g * H.vx m + dx / g * H.vy m) = dy * H.vx m + dx * H.vy m := by
    calc g * (dy / g * H.vx m + dx / g * H.vy m)
        = (g * (dy / g)) * H.vx m + (g * (dx / g)) * H.vy m := by ring
      _ = dy * H.vx m + dx * H.vy m := by rw [h1, h2]
  rw [hL, hR, ← hvx, ← hvy]
  linarith

private lemma part1a (H : NewtonHull) (i : Nat) (hi : i < H.numEdges) :
    Nat.gcd (edgeNormal H i).1 (edgeNormal H i).2 = 1 ∧
    reesVal (edgeNormal H i) (H.vx i) (H.vy i) =
      reesVal (edgeNormal H i) (H.vx (i + 1)) (H.vy (i + 1)) ∧
    (∀ j, j ≤ H.numEdges → j ≠ i → j ≠ i + 1 →
      reesVal (edgeNormal H i) (H.vx i) (H.vy i) <
        reesVal (edgeNormal H i) (H.vx j) (H.vy j)) := by
  refine ⟨?_, reesVal_edge_eq H i hi, ?_⟩
  · simp only [edgeNormal]
    have hdy : 0 < H.vy i - H.vy (i + 1) := by have := H.vy_strict i hi; omega
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hdy)
  · intro j hj hji hji1
    by_cases hlt : j < i
    · have hrec : ∀ d, d ≤ i → d ≥ 1 →
          reesVal (edgeNormal H i) (H.vx i) (H.vy i) <
          reesVal (edgeNormal H i) (H.vx (i - d)) (H.vy (i - d)) := by
        intro d
        induction d with
        | zero => omega
        | succ d ih =>
          intro hle _
          by_cases hd : d = 0
          · subst hd
            have h1 := reesVal_step_left H i (i - 1) (by omega) hi
            have heq : i - 1 + 1 = i := by omega
            rwa [heq] at h1
          · have hprev := ih (by omega) (by omega)
            have hstep := reesVal_step_left H i (i - (d + 1)) (by omega) hi
            have heq : i - (d + 1) + 1 = i - d := by omega
            rw [heq] at hstep
            exact Nat.lt_trans hprev hstep
      have := hrec (i - j) (by omega) (by omega)
      have heq : i - (i - j) = j := by omega
      rwa [heq] at this
    · have hgt : i + 1 < j := by omega
      rw [reesVal_edge_eq H i hi]
      have hrec : ∀ d, i + 1 + d ≤ H.numEdges → d ≥ 1 →
          reesVal (edgeNormal H i) (H.vx (i + 1)) (H.vy (i + 1)) <
          reesVal (edgeNormal H i) (H.vx (i + 1 + d)) (H.vy (i + 1 + d)) := by
        intro d
        induction d with
        | zero => omega
        | succ d ih =>
          intro hle _
          by_cases hd : d = 0
          · subst hd
            exact reesVal_step_right H i (i + 1) (by omega) (by omega)
          · have hprev := ih (by omega) (by omega)
            have hstep := reesVal_step_right H i (i + 1 + d) (by omega) (by omega)
            exact Nat.lt_trans hprev hstep
      have := hrec (j - (i + 1)) (by omega) (by omega)
      have heq : i + 1 + (j - (i + 1)) = j := by omega
      rwa [heq] at this

private lemma part1b (H : NewtonHull) (i j : Nat) (hij : i < j) (hj : j < H.numEdges) :
    edgeNormal H i ≠ edgeNormal H j := by
  intro heq
  have h1 := reesVal_edge_eq H j hj
  rw [← heq] at h1
  have h2 := reesVal_step_right H i j hij hj
  omega

private lemma part2a (F : SmoothFan) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ F.numExc) :
    let b := selfIntNeg F k
    b ≥ 1 ∧
    (F.ray (k - 1)).1 + (F.ray (k + 1)).1 = b * (F.ray k).1 ∧
    (F.ray (k - 1)).2 + (F.ray (k + 1)).2 = b * (F.ray k).2 ∧
    (∀ b' : Int,
      (F.ray (k - 1)).1 + (F.ray (k + 1)).1 = b' * (F.ray k).1 → b' = b) := by
  have hd1 : det2 (F.ray (k - 1)) (F.ray k) = 1 := by
    have := F.unimodular (k - 1) (by omega)
    have hk : k - 1 + 1 = k := by omega
    rwa [hk] at this
  have hd2 : det2 (F.ray k) (F.ray (k + 1)) = 1 := F.unimodular k hk2
  have hpos := F.ray_pos k hk1 hk2
  have hx_eq : (F.ray (k - 1)).1 + (F.ray (k + 1)).1 = selfIntNeg F k * (F.ray k).1 := by
    have h1 := hd1
    have h2 := hd2
    simp only [det2, selfIntNeg] at h1 h2 ⊢
    linear_combination -(F.ray (k - 1)).1 * h2 - (F.ray (k + 1)).1 * h1
  have hy_eq : (F.ray (k - 1)).2 + (F.ray (k + 1)).2 = selfIntNeg F k * (F.ray k).2 := by
    have h1 := hd1
    have h2 := hd2
    simp only [det2, selfIntNeg] at h1 h2 ⊢
    linear_combination -(F.ray (k - 1)).2 * h2 - (F.ray (k + 1)).2 * h1
  have hprev_pos : (F.ray (k - 1)).1 ≥ 1 := by
    by_cases hk : k = 1
    · subst hk; simp [F.ray_zero]
    · have := (F.ray_pos (k - 1) (by omega) (by omega)).1; omega
  have hnext_nonneg : (F.ray (k + 1)).1 ≥ 0 := by
    by_cases hk : k = F.numExc
    · subst hk; simp [F.ray_last]
    · have := (F.ray_pos (k + 1) (by omega) (by omega)).1; omega
  have hb_pos : selfIntNeg F k ≥ 1 := by
    nlinarith
  refine ⟨hb_pos, hx_eq, hy_eq, ?_⟩
  intro b' hb'
  nlinarith

private lemma part2b (u v w z : Int × Int)
    (h1 : det2 u v = 1) (h2 : det2 v w = 1) (h3 : det2 w z = 1) :
    let mid : Int × Int := (v.1 + w.1, v.2 + w.2)
    det2 v mid = 1 ∧ det2 mid w = 1 ∧
    det2 u mid = det2 u w + 1 ∧
    det2 mid z = det2 v z + 1 := by
  simp only [det2] at h1 h2 h3 ⊢
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private def ratSumFrom1 : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => ratSumFrom1 n f + f (n + 1)

private lemma ratSumFrom1_cast (n : Nat) (f : Nat → Int) :
    ((sumFrom1 n f : Int) : Rat) = ratSumFrom1 n (fun k => (f k : Rat)) := by
  induction n with
  | zero => simp [sumFrom1, ratSumFrom1]
  | succ n ih => simp [sumFrom1, ratSumFrom1, ih]

private lemma ratSumFrom1_nonneg (n : Nat) (f : Nat → Rat)
    (hf : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ f k) : 0 ≤ ratSumFrom1 n f := by
  induction n with
  | zero => simp [ratSumFrom1]
  | succ n ih =>
    simp only [ratSumFrom1]
    have h1 := ih (fun k hk1 hk2 => hf k hk1 (by omega))
    have h2 := hf (n + 1) (by omega) (by omega)
    linarith

private lemma ratSumFrom1_eq_zero_iff (n : Nat) (f : Nat → Rat)
    (hf : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ f k) (h0 : ratSumFrom1 n f = 0) :
    ∀ k, 1 ≤ k → k ≤ n → f k = 0 := by
  induction n with
  | zero => intro k hk1 hk2; omega
  | succ n ih =>
    simp only [ratSumFrom1] at h0
    have h1 := ratSumFrom1_nonneg n f (fun k hk1 hk2 => hf k hk1 (by omega))
    have h2 := hf (n + 1) (by omega) (by omega)
    have hsum0 : ratSumFrom1 n f = 0 := by linarith
    have hlast0 : f (n + 1) = 0 := by linarith
    intro k hk1 hk2
    by_cases hk : k = n + 1
    · subst hk; exact hlast0
    · exact ih (fun j hj1 hj2 => hf j hj1 (by omega)) hsum0 k hk1 (by omega)

private lemma intForm_rat_identity (F : SmoothFan) (c : Nat → Int) :
    ∀ m, 1 ≤ m → m ≤ F.numExc →
    ratSumFrom1 m (fun k => (selfIntNeg F k : Rat) * ((c k : Rat) * (c k : Rat))) -
      2 * ratSumFrom1 (m - 1) (fun k => (c k : Rat) * (c (k + 1) : Rat)) =
    ((F.ray 0).1 : Rat) / ((F.ray 1).1 : Rat) * ((c 1 : Rat) * (c 1 : Rat)) +
      ratSumFrom1 (m - 1) (fun k =>
        let xk : Rat := ((F.ray k).1 : Rat)
        let xk1 : Rat := ((F.ray (k + 1)).1 : Rat)
        (xk1 * (c k : Rat) - xk * (c (k + 1) : Rat)) *
        (xk1 * (c k : Rat) - xk * (c (k + 1) : Rat)) / (xk * xk1)) +
      ((F.ray (m + 1)).1 : Rat) / ((F.ray m).1 : Rat) * ((c m : Rat) * (c m : Rat)) := by
  intro m hm1 hm2
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      simp only [ratSumFrom1, Nat.sub_self, Nat.zero_add, mul_zero, sub_zero, zero_add, add_zero]
      have hrel := (part2a F 1 (by omega) hm2).2.1
      have hx1 : ((F.ray 1).1 : Rat) ≠ 0 := by
        have := (F.ray_pos 1 (by omega) hm2).1; exact_mod_cast (by omega : (F.ray 1).1 ≠ 0)
      have hrelR : ((F.ray 0).1 : Rat) + ((F.ray 2).1 : Rat) =
          (selfIntNeg F 1 : Rat) * ((F.ray 1).1 : Rat) := by
        exact_mod_cast hrel
      have hb1 : (selfIntNeg F 1 : Rat) =
          (((F.ray 0).1 : Rat) + ((F.ray 2).1 : Rat)) / ((F.ray 1).1 : Rat) := by
        field_simp [hx1]; linarith
      rw [hb1]; ring
    · have ihm := ih (by omega) (by omega)
      have hsub1 : m + 1 - 1 = m := by omega
      have hsub2 : m = (m - 1) + 1 := by omega
      rw [hsub1]
      have hsplit : ratSumFrom1 (m + 1) (fun k => (selfIntNeg F k : Rat) * ((c k : Rat) * (c k : Rat))) =
          ratSumFrom1 m (fun k => (selfIntNeg F k : Rat) * ((c k : Rat) * (c k : Rat))) +
            (selfIntNeg F (m + 1) : Rat) * ((c (m + 1) : Rat) * (c (m + 1) : Rat)) := rfl
      have hsplit2 : ratSumFrom1 m (fun k => (c k : Rat) * (c (k + 1) : Rat)) =
          ratSumFrom1 (m - 1) (fun k => (c k : Rat) * (c (k + 1) : Rat)) +
            (c m : Rat) * (c (m + 1) : Rat) := by
        conv_lhs => rw [hsub2]
        simp only [ratSumFrom1, show m - 1 + 1 = m by omega]
      have hsplit3 : ratSumFrom1 m (fun k =>
          let xk : Rat := ((F.ray k).1 : Rat)
          let xk1 : Rat := ((F.ray (k + 1)).1 : Rat)
          (xk1 * (c k : Rat) - xk * (c (k + 1) : Rat)) *
          (xk1 * (c k : Rat) - xk * (c (k + 1) : Rat)) / (xk * xk1)) =
          ratSumFrom1 (m - 1) (fun k =>
          let xk : Rat := ((F.ray k).1 : Rat)
          let xk1 : Rat := ((F.ray (k + 1)).1 : Rat)
          (xk1 * (c k : Rat) - xk * (c (k + 1) : Rat)) *
          (xk1 * (c k : Rat) - xk * (c (k + 1) : Rat)) / (xk * xk1)) +
          (((F.ray (m + 1)).1 : Rat) * (c m : Rat) - ((F.ray m).1 : Rat) * (c (m + 1) : Rat)) *
          (((F.ray (m + 1)).1 : Rat) * (c m : Rat) - ((F.ray m).1 : Rat) * (c (m + 1) : Rat)) /
            (((F.ray m).1 : Rat) * ((F.ray (m + 1)).1 : Rat)) := by
        conv_lhs => rw [hsub2]
        simp only [ratSumFrom1, show m - 1 + 1 = m by omega]
      rw [hsplit, hsplit2, hsplit3]
      have hrel := (part2a F (m + 1) (by omega) hm2).2.1
      have hxm : ((F.ray m).1 : Rat) ≠ 0 := by
        have := (F.ray_pos m (by omega) (by omega)).1; exact_mod_cast (by omega : (F.ray m).1 ≠ 0)
      have hxm1 : ((F.ray (m + 1)).1 : Rat) ≠ 0 := by
        have := (F.ray_pos (m + 1) (by omega) hm2).1
        exact_mod_cast (by omega : (F.ray (m + 1)).1 ≠ 0)
      have hrelR : ((F.ray m).1 : Rat) + ((F.ray (m + 2)).1 : Rat) =
          (selfIntNeg F (m + 1) : Rat) * ((F.ray (m + 1)).1 : Rat) := by
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub] at hrel
        exact_mod_cast hrel
      have hbm1 : (selfIntNeg F (m + 1) : Rat) =
          (((F.ray m).1 : Rat) + ((F.ray (m + 2)).1 : Rat)) / ((F.ray (m + 1)).1 : Rat) := by
        field_simp [hxm1]; linarith
      have hstep : ((F.ray (m + 1)).1 : Rat) / ((F.ray m).1 : Rat) * ((c m : Rat) * (c m : Rat)) +
          (selfIntNeg F (m + 1) : Rat) * ((c (m + 1) : Rat) * (c (m + 1) : Rat)) -
          2 * ((c m : Rat) * (c (m + 1) : Rat)) =
          (((F.ray (m + 1)).1 : Rat) * (c m : Rat) - ((F.ray m).1 : Rat) * (c (m + 1) : Rat)) *
          (((F.ray (m + 1)).1 : Rat) * (c m : Rat) - ((F.ray m).1 : Rat) * (c (m + 1) : Rat)) /
            (((F.ray m).1 : Rat) * ((F.ray (m + 1)).1 : Rat)) +
          ((F.ray (m + 2)).1 : Rat) / ((F.ray (m + 1)).1 : Rat) *
            ((c (m + 1) : Rat) * (c (m + 1) : Rat)) := by
        rw [hbm1]
        field_simp [hxm, hxm1]
        ring
      linarith

private lemma part3 (F : SmoothFan) (c : Nat → Int)
    (hc : ∃ k, 1 ≤ k ∧ k ≤ F.numExc ∧ c k ≠ 0) : intForm F c < 0 := by
  have hid := intForm_rat_identity F c F.numExc F.numExc_pos (le_refl _)
  have hcast : (-intForm F c : Rat) =
      ratSumFrom1 F.numExc (fun k => (selfIntNeg F k : Rat) * ((c k : Rat) * (c k : Rat))) -
      2 * ratSumFrom1 (F.numExc - 1) (fun k => (c k : Rat) * (c (k + 1) : Rat)) := by
    simp only [intForm, Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, ratSumFrom1_cast]
    ring
  rw [← hcast] at hid
  rw [F.ray_zero, F.ray_last] at hid
  simp only [Int.cast_one, Int.cast_zero, zero_div, zero_mul, add_zero] at hid
  have hx1_pos : (0 : Rat) < ((F.ray 1).1 : Rat) := by
    have := (F.ray_pos 1 (by omega) F.numExc_pos).1
    exact_mod_cast this
  have hterm1 : 0 ≤ (1 : Rat) / ((F.ray 1).1 : Rat) * ((c 1 : Rat) * (c 1 : Rat)) :=
    mul_nonneg (le_of_lt (div_pos one_pos hx1_pos)) (mul_self_nonneg _)
  have hterm2_each : ∀ k, 1 ≤ k → k ≤ F.numExc - 1 →
      0 ≤ (((F.ray (k + 1)).1 : Rat) * (c k : Rat) - ((F.ray k).1 : Rat) * (c (k + 1) : Rat)) *
          (((F.ray (k + 1)).1 : Rat) * (c k : Rat) - ((F.ray k).1 : Rat) * (c (k + 1) : Rat)) /
          (((F.ray k).1 : Rat) * ((F.ray (k + 1)).1 : Rat)) := by
    intro k hk1 hk2
    have hxk : (0 : Rat) < ((F.ray k).1 : Rat) := by
      exact_mod_cast (F.ray_pos k hk1 (by omega)).1
    have hxk1 : (0 : Rat) < ((F.ray (k + 1)).1 : Rat) := by
      exact_mod_cast (F.ray_pos (k + 1) (by omega) (by omega)).1
    have hsq : 0 ≤ (((F.ray (k + 1)).1 : Rat) * (c k : Rat) - ((F.ray k).1 : Rat) * (c (k + 1) : Rat)) *
        (((F.ray (k + 1)).1 : Rat) * (c k : Rat) - ((F.ray k).1 : Rat) * (c (k + 1) : Rat)) :=
      mul_self_nonneg _
    exact div_nonneg hsq (le_of_lt (mul_pos hxk hxk1))
  have hterm2 : 0 ≤ ratSumFrom1 (F.numExc - 1) (fun k =>
      let xk : Rat := ((F.ray k).1 : Rat)
      let xk1 : Rat := ((F.ray (k + 1)).1 : Rat)
      (xk1 * (c k : Rat) - xk * (c (k + 1) : Rat)) *
      (xk1 * (c k : Rat) - xk * (c (k + 1) : Rat)) / (xk * xk1)) :=
    ratSumFrom1_nonneg (F.numExc - 1) _ hterm2_each
  have hnonneg : (0 : Rat) ≤ (-intForm F c : Rat) := by linarith
  have hne0 : (-intForm F c : Rat) ≠ 0 := by
    intro hzero
    have ht1 : (1 : Rat) / ((F.ray 1).1 : Rat) * ((c 1 : Rat) * (c 1 : Rat)) = 0 := by linarith
    have ht2 : ratSumFrom1 (F.numExc - 1) (fun k =>
        let xk : Rat := ((F.ray k).1 : Rat)
        let xk1 : Rat := ((F.ray (k + 1)).1 : Rat)
        (xk1 * (c k : Rat) - xk * (c (k + 1) : Rat)) *
        (xk1 * (c k : Rat) - xk * (c (k + 1) : Rat)) / (xk * xk1)) = 0 := by linarith
    have hc1 : (c 1 : Rat) = 0 := by
      have hinv : (1 : Rat) / ((F.ray 1).1 : Rat) ≠ 0 := ne_of_gt (div_pos one_pos hx1_pos)
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp ht1).resolve_left hinv)
    have hstep0 := ratSumFrom1_eq_zero_iff (F.numExc - 1) _ hterm2_each ht2
    have hall0 : ∀ k, 1 ≤ k → k ≤ F.numExc → (c k : Rat) = 0 := by
      intro k hk1 hk2
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; exact hc1
        · have hck := ih (by omega) (by omega)
          have h0 := hstep0 k (by omega) (by omega)
          have hxk : (0 : Rat) < ((F.ray k).1 : Rat) := by
            exact_mod_cast (F.ray_pos k (by omega) (by omega)).1
          have hxk1 : (0 : Rat) < ((F.ray (k + 1)).1 : Rat) := by
            exact_mod_cast (F.ray_pos (k + 1) (by omega) hk2).1
          have hden : ((F.ray k).1 : Rat) * ((F.ray (k + 1)).1 : Rat) ≠ 0 :=
            ne_of_gt (mul_pos hxk hxk1)
          have hnum : (((F.ray (k + 1)).1 : Rat) * (c k : Rat) -
              ((F.ray k).1 : Rat) * (c (k + 1) : Rat)) *
              (((F.ray (k + 1)).1 : Rat) * (c k : Rat) -
              ((F.ray k).1 : Rat) * (c (k + 1) : Rat)) = 0 :=
            (div_eq_zero_iff.mp h0).resolve_right hden
          have hdiff := mul_self_eq_zero.mp hnum
          rw [hck, mul_zero, zero_sub, neg_eq_zero] at hdiff
          exact (mul_eq_zero.mp hdiff).resolve_left (ne_of_gt hxk)
    obtain ⟨k, hk1, hk2, hck⟩ := hc
    have hckR : (c k : Rat) = 0 := hall0 k hk1 hk2
    exact hck (by exact_mod_cast hckR)
  have hposR : (0 : Rat) < (-intForm F c : Rat) := lt_of_le_of_ne hnonneg hne0.symm
  have hposI : (0 : Int) < -intForm F c := by exact_mod_cast hposR
  omega

private lemma part4 :
    selfIntNeg fanMaximal 1 = 1 ∧
    selfIntNeg fanX2Y3 1 = 2 ∧ selfIntNeg fanX2Y3 2 = 1 ∧ selfIntNeg fanX2Y3 3 = 3 ∧
    edgeNormal hullJ3 0 = (1, 1) ∧ edgeNormal hullJ3 1 = (1, 2) ∧
    selfIntNeg fanJ3 1 = 2 ∧ selfIntNeg fanJ3 2 = 1 := by
  decide

end OMA_mo_310574

theorem OMA.solution : type_of% @OMA.S_mo_310574.main := by
  exact ⟨OMA_mo_310574.part1a, OMA_mo_310574.part1b, OMA_mo_310574.part2a,
    OMA_mo_310574.part2b, OMA_mo_310574.part3, OMA_mo_310574.part4⟩
