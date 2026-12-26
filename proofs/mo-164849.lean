import OMAStatements.S_mo_164849
import Mathlib

open Filter Finset
open scoped Topology
open OMA.S_mo_164849

namespace OMA_H_S

lemma avg_succ {n : ℕ} (t : ℕ) (x : Config n) (f : Config n → ℝ) :
    average (t+1) x f = (∑ i : Fin n, (average t (jump x i true) f + average t (jump x i false) f)) / (2 * (n:ℝ)) := by
  unfold average
  have h : ∑ w : Fin (t+1) → Move n, f (finish (t+1) x w)
      = ∑ m : Move n, ∑ w : Fin t → Move n, f (finish t (jump x m.1 m.2) w) := by
    rw [← (Fin.consEquiv (fun _ : Fin (t+1) => Move n)).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl (fun m _ => sum_congr rfl (fun w _ => ?_))
    change f (finish t (jump x (Fin.cons (α := fun _ => Move n) m w 0).1 (Fin.cons (α := fun _ => Move n) m w 0).2) (Fin.tail (Fin.cons (α := fun _ => Move n) m w))) = _
    rw [Fin.cons_zero, Fin.tail_cons]
  rw [h, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, sum_add_distrib, add_div, sum_div, div_div, ← pow_succ]

lemma pair_avg {n : ℕ} (hn : 0 < n) (a b : Fin n) (hab : a ≠ b) (t : ℕ) (x : Config n) :
    average t x (fun y => if y b < y a then 1 else 0) = gapHeat n t (x b - x a) := by
  induction t generalizing x with
  | zero =>
    simp [average, finish, gapHeat, sub_neg]; congr
  | succ t ih =>
    rw [avg_succ]
    simp only [ih]
    set z := x b - x a with hz
    have key : ∀ i : Fin n, gapHeat n t (jump x i true b - jump x i true a)
        + gapHeat n t (jump x i false b - jump x i false a)
        = 2 * gapHeat n t z
          + (if i = a then gapHeat n t (z-1) + gapHeat n t (z+1) - 2 * gapHeat n t z else 0)
          + (if i = b then gapHeat n t (z-1) + gapHeat n t (z+1) - 2 * gapHeat n t z else 0) := by
      intro i
      by_cases ha : i = a
      · subst ha
        have e1 : jump x i true b - jump x i true i = z - 1 := by
          simp [jump, hab.symm, hz]; ring
        have e2 : jump x i false b - jump x i false i = z + 1 := by
          simp [jump, hab.symm, hz]; ring
        rw [e1, e2, if_pos rfl, if_neg hab]; ring
      · by_cases hb : i = b
        · subst hb
          have e1 : jump x i true i - jump x i true a = z + 1 := by
            simp [jump, hab, hz]; ring
          have e2 : jump x i false i - jump x i false a = z - 1 := by
            simp [jump, hab, hz]; ring
          rw [e1, e2, if_neg ha, if_pos rfl]; ring
        · have e : ∀ c, jump x i c b - jump x i c a = z := by
            intro c
            simp [jump, Ne.symm ha, Ne.symm hb, hz]
          rw [e, e, if_neg ha, if_neg hb]; ring
    simp only [key]
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' univ a, sum_ite_eq' univ b]
    simp only [mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, gapHeat]
    have : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma nonneg_rec {n : ℕ} (hn : 3 ≤ n) (f : ℕ → ℤ → ℝ)
    (hr : ∀ t z, f (t+1) z = (f t (z-1) + f t (z+1) + ((n:ℝ)-2) * f t z) / n)
    (ha : ∀ t, f t (-1) = - f t 0) (h0 : ∀ z, 0 ≤ z → 0 ≤ f 0 z) :
    ∀ t z, 0 ≤ z → 0 ≤ f t z := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    intro z hz
    rw [hr]
    apply div_nonneg _ (by positivity)
    have h1 := ih (z+1) (by omega)
    have h2 := ih z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [show (0:ℤ)-1 = -1 by ring, ha]
      have := mul_nonneg (by linarith : (0:ℝ) ≤ (n:ℝ)-3) h2
      nlinarith
    · have h4 := ih (z-1) (by omega)
      have := mul_nonneg (by linarith : (0:ℝ) ≤ (n:ℝ)-2) h2
      linarith

lemma heat {n : ℕ} (hn : 3 ≤ n) (z : ℤ) (hz : 0 ≤ z) :
    Monotone (fun t => gapHeat n t z) ∧ Tendsto (fun t => gapHeat n t z) atTop (𝓝 (1/2)) := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  set h : ℕ → ℤ → ℝ := fun t z => 1/2 - gapHeat n t z with hh
  have hr : ∀ t z, h (t+1) z = (h t (z-1) + h t (z+1) + ((n:ℝ)-2) * h t z) / n := by
    intro t z
    simp only [hh, gapHeat]
    field_simp
    ring
  have anti : ∀ t z, h t (-1-z) = - h t z := by
    intro t
    induction t with
    | zero =>
      intro z
      simp only [hh, gapHeat]
      by_cases c : z < 0
      · rw [if_pos c, if_neg (by omega)]; norm_num
      · rw [if_neg c, if_pos (by omega)]; norm_num
    | succ t ih =>
      intro z
      rw [hr, hr, show -1-z-1 = -1-(z+1) by ring, show -1-z+1 = -1-(z-1) by ring, ih, ih, ih]
      ring
  have ha : ∀ t, h t (-1) = - h t 0 := fun t => by simpa using anti t 0
  have h00 : ∀ z, 0 ≤ z → h 0 z = 1/2 := fun z hz => by
    simp only [hh, gapHeat, if_neg (not_lt.2 hz), sub_zero]
  have pos := nonneg_rec hn h hr ha (fun z hz => by rw [h00 z hz]; norm_num)
  have dpos := nonneg_rec hn (fun t z => h t z - h (t+1) z)
    (fun t z => by
      show h (t+1) z - h (t+1+1) z = _
      rw [hr (t+1) z]
      conv_lhs => arg 1; rw [hr t z]
      ring)
    (fun t => by
      show h t (-1) - h (t+1) (-1) = -(h t 0 - h (t+1) 0)
      rw [ha, ha]; ring)
    (fun z hz => by
      show 0 ≤ h 0 z - h (0+1) z
      rw [hr, h00 z hz, h00 (z+1) (by omega)]
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      have : h 0 (z-1) ≤ 1/2 := by
        simp only [hh, gapHeat]; split_ifs <;> norm_num
      linarith)
  have anth : ∀ z, 0 ≤ z → Antitone (fun t => h t z) := fun z hz =>
    antitone_nat_of_succ_le (fun t => by have := dpos t z hz; linarith)
  have conv : ∀ z, 0 ≤ z → Tendsto (fun t => h t z) atTop (𝓝 (⨅ t, h t z)) := fun z hz =>
    tendsto_atTop_ciInf (anth z hz) ⟨0, by rintro _ ⟨t, rfl⟩; exact pos t z hz⟩
  set L : ℤ → ℝ := fun z => ⨅ t, h t z with hL
  have eqn : ∀ z, 0 ≤ z → ∀ a : ℝ, Tendsto (fun t => h t (z-1)) atTop (𝓝 a) →
      L z = (a + L (z+1) + ((n:ℝ)-2) * L z) / n := by
    intro z hz a ha'
    have l := (conv z hz).comp (tendsto_add_atTop_nat 1)
    have rr := ((ha'.add (conv (z+1) (by omega))).add ((conv z hz).const_mul ((n:ℝ)-2))).div_const (n:ℝ)
    exact tendsto_nhds_unique l (rr.congr (fun t => (hr t z).symm))
  have e0 : L 1 = 3 * L 0 := by
    have m : Tendsto (fun t => h t (0-1)) atTop (𝓝 (-L 0)) := by
      simp only [zero_sub, ha]; exact (conv 0 le_rfl).neg
    have := eqn 0 le_rfl _ m
    rw [eq_div_iff hn0, zero_add] at this
    linarith
  have lin : ∀ k : ℕ, L k = L 0 * (1 + 2*k) ∧ L (k+1) = L 0 * (3 + 2*k) := by
    intro k
    induction k with
    | zero => simp [e0]; ring
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · push_cast; rw [ih.2]; ring
      · have := eqn ((k:ℤ)+1) (by omega) (L k) (by
          rw [add_sub_cancel_right]; exact conv k (by omega))
        rw [eq_div_iff hn0, ih.2] at this
        push_cast
        rw [ih.1] at this
        linarith
  have L0 : L 0 = 0 := by
    have nn : 0 ≤ L 0 := le_ciInf (fun t => pos t 0 le_rfl)
    by_contra c
    have c' : 0 < L 0 := lt_of_le_of_ne nn (Ne.symm c)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / L 0)
    have b : L k ≤ 1/2 := by
      have := ciInf_le (f := fun t => h t k) ⟨0, by rintro _ ⟨t, rfl⟩; exact pos t k (by omega)⟩ 0
      rwa [h00 k (by omega)] at this
    rw [(lin k).1] at b
    rw [div_lt_iff₀ c'] at hk
    nlinarith
  have Lz : L z = 0 := by
    have := (lin z.toNat).1
    rw [Int.toNat_of_nonneg hz, L0, zero_mul] at this
    exact this
  have g : ∀ t, gapHeat n t z = 1/2 - h t z := fun t => by simp [hh]
  refine ⟨fun a b hab => ?_, ?_⟩
  · have := anth z hz hab
    simp only at this ⊢
    rw [g, g]; linarith
  · have := (conv z hz).const_sub (1/2)
    rw [show (⨅ t, h t z) = 0 from Lz, sub_zero] at this
    exact this.congr (fun t => (g t).symm)

lemma avg_one {n : ℕ} (hn : 0 < n) (t : ℕ) (x : Config n) (f : Config n → ℝ)
    (hf : ∀ w, f (finish t x w) = 1) : average t x f = 1 := by
  unfold average
  simp only [hf, sum_const, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, mul_one]
  have : (n:ℝ) ≠ 0 := by positivity
  push_cast
  rw [mul_comm (n:ℝ), div_self (by positivity)]

lemma gap_bound {n : ℕ} (a b : Fin n) (hab : a ≠ b) (t : ℕ) (x : Config n) (w : Fin t → Move n) :
    x b - x a - t ≤ finish t x w b - finish t x w a := by
  induction t generalizing x with
  | zero => simp [finish]
  | succ t ih =>
    have := ih (jump x (w 0).1 (w 0).2) (Fin.tail w)
    have s : x b - x a - 1 ≤ jump x (w 0).1 (w 0).2 b - jump x (w 0).1 (w 0).2 a := by
      unfold jump
      by_cases ha : a = (w 0).1
      · have hb : b ≠ (w 0).1 := fun h => hab (ha.trans h.symm)
        rw [if_pos ha, if_neg hb]; split_ifs <;> omega
      · rw [if_neg ha]
        by_cases hb : b = (w 0).1
        · rw [if_pos hb]; split_ifs <;> omega
        · rw [if_neg hb]; omega
    simp only [finish]
    push_cast
    omega

lemma sure {n : ℕ} (hn : 0 < n) (t : ℕ) (x : Config n) (hx : ∀ a b : Fin n, a < b → (t:ℤ) ≤ x b - x a)
    (m : ℕ) : invCDF t x m = 1 := by
  refine avg_one hn t x _ (fun w => ?_)
  have : inversions (finish t x w) = 0 := by
    unfold inversions
    refine sum_eq_zero (fun p hp => ?_)
    have hp' : p.1 < p.2 := (mem_filter.1 hp).2
    have h1 := gap_bound p.1 p.2 hp'.ne t x w
    have h2 := hx _ _ hp'
    rw [if_neg (by omega)]
  rw [this, if_pos (Nat.zero_le _)]

lemma const_word {n : ℕ} (i : Fin n) (t : ℕ) (x : Config n) :
    finish t x (fun _ => (i, true)) = fun j => if j = i then x j + t else x j := by
  induction t generalizing x with
  | zero => funext j; simp [finish]
  | succ t ih =>
    simp only [finish]
    rw [show Fin.tail (fun _ : Fin (t+1) => (i, true)) = fun _ => (i, true) from rfl, ih]
    funext j
    by_cases h : j = i
    · simp only [jump, if_pos h, if_true]
      push_cast
      ring
    · simp only [jump, if_neg h]

end OMA_H_S

open OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_164849.main := by
  intro n hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have mean : ∀ (x : Config n) (t : ℕ),
      invMean t x = ∑ p ∈ pairs n, gapHeat n t (x p.2 - x p.1) := by
    intro x t
    have : invMean t x = ∑ p ∈ pairs n, average t x (fun y => if y p.2 < y p.1 then 1 else 0) := by
      unfold invMean average inversions
      rw [← sum_div, sum_comm]
      congr 1
      refine sum_congr rfl (fun w _ => ?_)
      push_cast
      rfl
    rw [this]
    refine sum_congr rfl (fun p hp => ?_)
    exact pair_avg hn p.1 p.2 (mem_filter.1 hp).2.ne t x
  refine ⟨?_, mean, ?_, ?_⟩
  · intro x m
    refine ⟨by simp [invCDF, average, finish]; congr, fun t => ?_⟩
    unfold invCDF
    rw [avg_succ, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro h3 x hx
    have gp : ∀ p ∈ pairs n, 0 ≤ x p.2 - x p.1 := fun p hp => by
      have := hx (mem_filter.1 hp).2; omega
    refine ⟨fun a b hab => ?_, ?_⟩
    · simp only [mean]
      exact sum_le_sum (fun p hp => (heat h3 _ (gp p hp)).1 hab)
    · simp only [mean]
      rw [show (((pairs n).card : ℝ) / 2) = ∑ p ∈ pairs n, (1/2 : ℝ) by
        rw [sum_const, nsmul_eq_mul]; ring]
      exact tendsto_finset_sum _ (fun p hp => (heat h3 _ (gp p hp)).2)
  · intro h2 g hg
    let y : Config n := fun i => (i.val : ℤ) * (g+2)
    let x : Config n := fun i => if i.val = 0 then 0 else (i.val : ℤ) * (g+2) - 2
    have big : ∀ a b : Fin n, a < b → (g:ℤ) + 2 ≤ (b.val:ℤ) * (g+2) - (a.val:ℤ) * (g+2) := by
      intro a b hab
      have : (a.val:ℤ) + 1 ≤ b.val := by exact_mod_cast (show a.val + 1 ≤ b.val from hab)
      have := mul_le_mul_of_nonneg_right this (show (0:ℤ) ≤ g+2 by positivity)
      linarith
    have gx : ∀ a b : Fin n, a < b → (g:ℤ) ≤ x b - x a := by
      intro a b hab
      have hb : b.val ≠ 0 := by have : a.val < b.val := hab; omega
      have := big a b hab
      simp only [x, if_neg hb]
      split_ifs with ha
      · rw [ha] at this; simp at this; omega
      · omega
    have gy : ∀ a b : Fin n, a < b → (g:ℤ) + 2 ≤ y b - y a := big
    refine ⟨x, y, fun a b hab => ?_, fun a b hab => ?_, fun t ht m => ?_, ?_⟩
    · have := gx a b hab; omega
    · have := gy a b hab; omega
    · exact ⟨sure hn t x (fun a b hab => by have := gx a b hab; omega) m,
        sure hn t y (fun a b hab => by have := gy a b hab; omega) m⟩
    · rw [sure hn (g+1) y (fun a b hab => by have := gy a b hab; push_cast; omega) 0]
      let i0 : Fin n := ⟨0, hn⟩
      let i1 : Fin n := ⟨1, by omega⟩
      unfold invCDF average
      rw [div_lt_one (by positivity)]
      have c : ((2 * (n:ℝ)) ^ (g+1)) = ∑ w : Fin (g+1) → Move n, (1:ℝ) := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, mul_one]
        push_cast
        rw [mul_comm (n:ℝ)]
      rw [c]
      refine sum_lt_sum (fun w _ => by dsimp only; split_ifs <;> norm_num) ⟨fun _ => (i0, true), mem_univ _, ?_⟩
      have : 0 < inversions (finish (g+1) x (fun _ => (i0, true))) := by
        unfold inversions
        refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨(i0, i1), ?_, ?_⟩
        · exact mem_filter.2 ⟨mem_univ _, show (0:ℕ) < 1 by norm_num⟩
        · rw [const_word]
          have e : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
          have v1 : x i1 = g := by simp [x, i1]
          have v0 : x i0 = 0 := by simp [x, i0]
          simp only [if_neg e, if_true, v0, v1]
          rw [if_pos (by push_cast; omega)]
          norm_num
      dsimp only
      rw [if_neg (by omega)]
      norm_num
