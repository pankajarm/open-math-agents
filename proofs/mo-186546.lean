import OMAStatements.S_mo_186546
import Mathlib
-- Credit: @pankajarm

namespace OMA.X186546

open OMA.S_mo_186546

theorem natSum_eq (n : ℕ) (g : ℕ → ℤ) : natSum n g = ∑ j ∈ Finset.range n, g j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natSum, ih, Finset.sum_range_succ]

theorem intRangeSum_eq (B : ℕ) (g : ℤ → ℤ) :
    intRangeSum B g = ∑ x ∈ Finset.Icc (-(B : ℤ)) B, g x := by
  rw [intRangeSum, natSum_eq]
  apply Finset.sum_nbij' (fun j : ℕ => (j : ℤ) - B) (fun x : ℤ => (x + B).toNat)
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
    omega
  · intro x hx
    simp only [Finset.mem_range, Finset.mem_Icc] at hx ⊢
    omega
  · intro j _; simp
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    show ((x + B).toNat : ℤ) - B = x
    rw [Int.toNat_of_nonneg (by omega)]; ring
  · intro j _; rfl

theorem chi4_mod (n : ℕ) : chi4 n = chi4 (n % 4) := by
  simp only [chi4, Nat.mod_mod]

theorem chi3_mod (n : ℕ) : chi3 n = chi3 (n % 3) := by
  simp only [chi3, Nat.mod_mod]

def qc4 : QuadChar where
  val := chi4
  val_one := rfl
  val_mul := by
    intro m n
    rw [chi4_mod (m * n), Nat.mul_mod, chi4_mod m, chi4_mod n]
    have hm : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hn : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    generalize m % 4 = a at hm ⊢
    generalize n % 4 = b at hn ⊢
    interval_cases a <;> interval_cases b <;> rfl
  val_range := by
    intro n
    rw [chi4_mod n]
    have hn : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    generalize n % 4 = b at hn ⊢
    interval_cases b <;> decide

def qc3 : QuadChar where
  val := chi3
  val_one := rfl
  val_mul := by
    intro m n
    rw [chi3_mod (m * n), Nat.mul_mod, chi3_mod m, chi3_mod n]
    have hm : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hn : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    generalize m % 3 = a at hm ⊢
    generalize n % 3 = b at hn ⊢
    interval_cases a <;> interval_cases b <;> rfl
  val_range := by
    intro n
    rw [chi3_mod n]
    have hn : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    generalize n % 3 = b at hn ⊢
    interval_cases b <;> decide

theorem chi4_neg (n : ℕ) (h : chi4 n = -1) : n % 4 = 3 := by
  rw [chi4_mod n] at h
  have hn : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize n % 4 = b at hn h ⊢
  interval_cases b <;> first | rfl | (exfalso; revert h; decide)

theorem chi3_neg (n : ℕ) (h : chi3 n = -1) : n % 3 = 2 := by
  rw [chi3_mod n] at h
  have hn : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize n % 3 = b at hn h ⊢
  interval_cases b <;> first | rfl | (exfalso; revert h; decide)

theorem cm_iff (χ : QuadChar) (f : QSeries) :
    HasCMBy χ.val f ↔ (f 0 = 0 ∧ ∀ n : Nat, χ.val n ≠ 0 → twistOp χ.val f n = f n) := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun n hn => ?_⟩
    unfold twistOp
    rcases χ.val_range n with h1 | h1 | h1
    · rw [h n h1]; ring
    · exact absurd h1 hn
    · rw [h1]; ring
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun n hn => ?_⟩
    have := h n (by rw [hn]; norm_num)
    unfold twistOp at this
    rw [hn] at this
    linarith

theorem cm_lin (χ : QuadChar) (f g : QSeries) (c₁ c₂ : Int) :
    HasCMBy χ.val f → HasCMBy χ.val g →
      HasCMBy χ.val (fun n => c₁ * f n + c₂ * g n) := by
  rintro ⟨hf0, hf⟩ ⟨hg0, hg⟩
  refine ⟨by simp [hf0, hg0], fun n hn => by simp [hf n hn, hg n hn]⟩

theorem cm_old (χ : QuadChar) (d : Nat) (f : QSeries) :
    0 < d → χ.val d = 1 → HasCMBy χ.val f → HasCMBy χ.val (oldformShift d f) := by
  rintro hd hχ ⟨h0, h⟩
  refine ⟨by simp [oldformShift, h0], fun n hn => ?_⟩
  unfold oldformShift
  split_ifs with hdn
  · obtain ⟨m, rfl⟩ := hdn
    rw [Nat.mul_div_cancel_left _ hd]
    apply h
    rw [χ.val_mul, hχ, one_mul] at hn
    exact hn
  · rfl

theorem linComb_eq (r : ℕ) (c : Fin r → ℤ) (fs : Fin r → QSeries) (n : ℕ) :
    linComb r c fs n = ∑ i : Fin r, c i * fs i n := by
  rw [linComb, natSum_eq, Finset.sum_range (fun i => if h : i < r then c ⟨i, h⟩ * fs ⟨i, h⟩ n else 0)]
  apply Finset.sum_congr rfl
  intro i _
  rw [dif_pos i.2]

theorem old_indep (r : Nat) (d : Fin r → Nat) (f : QSeries) :
      (∀ i : Fin r, 0 < d i) →
      (∀ i j : Fin r, i.val < j.val → d i < d j) →
      f 0 = 0 → f 1 ≠ 0 →
      ∀ c : Fin r → Int,
        (∀ n : Nat, linComb r c (fun i => oldformShift (d i) f) n = 0) →
        ∀ i : Fin r, c i = 0 := by
  intro hpos hmono _ hf1 c hc
  have key : ∀ k : ℕ, ∀ i : Fin r, i.val = k → c i = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      have h := hc (d i)
      rw [linComb_eq, Finset.sum_eq_single i] at h
      · simp only [oldformShift, dvd_refl, if_true, Nat.div_self (hpos i)] at h
        rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact absurd h hf1
      · intro j _ hji
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
        · rw [ih j.val (hik ▸ hlt) j rfl, zero_mul]
        · have hlt := hmono i j hgt
          have : ¬ d j ∣ d i := fun hdv => absurd (Nat.le_of_dvd (hpos i) hdv) (by omega)
          simp [oldformShift, this]
      · intro h; exact absurd (Finset.mem_univ i) h
  intro i
  exact key i.val i rfl

theorem countPred_add (n m : ℕ) (P : ℕ → Bool) :
    countPred (n + m) P = countPred n P + countPred m (fun i => P (n + i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, countPred, ih, countPred, Nat.add_assoc n m 1]
    omega

theorem countPred_periodic (p : ℕ) (P : ℕ → Bool) (hP : ∀ n, P (n + p) = P n) (t : ℕ) :
    countPred (p * t) P = t * countPred p P := by
  induction t with
  | zero => simp [countPred]
  | succ t ih =>
    rw [Nat.mul_succ, countPred_add, ih]
    have : (fun i => P (p * t + i)) = P := by
      funext i
      clear ih
      induction t with
      | zero => simp
      | succ t ih2 =>
        rw [show p * (t + 1) + i = (p * t + i) + p by ring, hP, ih2]
    rw [this]; ring

theorem supp4_per (n : ℕ) : supp4 (n + 4) = supp4 n := by
  simp only [supp4, chi4_mod (n + 4), Nat.add_mod_right, ← chi4_mod]

theorem supp3_per (n : ℕ) : supp3 (n + 3) = supp3 n := by
  simp only [supp3, chi3_mod (n + 3), Nat.add_mod_right, ← chi3_mod]

theorem suppBoth_per (n : ℕ) : suppBoth (n + 12) = suppBoth n := by
  have h4 : supp4 (n + 12) = supp4 n := by
    rw [show n + 12 = n + 4 + 4 + 4 by ring, supp4_per, supp4_per, supp4_per]
  have h3 : supp3 (n + 12) = supp3 n := by
    rw [show n + 12 = n + 3 + 3 + 3 + 3 by ring, supp3_per, supp3_per, supp3_per, supp3_per]
  simp only [suppBoth, h4, h3]

theorem counts (t : Nat) :
      countPred (4 * t) supp4 = 3 * t ∧
      countPred (3 * t) supp3 = 2 * t ∧
      countPred (12 * t) suppBoth = 6 * t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [countPred_periodic 4 _ supp4_per]
    have : countPred 4 supp4 = 3 := by decide
    rw [this]; ring
  · rw [countPred_periodic 3 _ supp3_per]
    have : countPred 3 supp3 = 2 := by decide
    rw [this]; ring
  · rw [countPred_periodic 12 _ suppBoth_per]
    have : countPred 12 suppBoth = 6 := by decide
    rw [this]; ring

end OMA.X186546

namespace OMA.X186546

open OMA.S_mo_186546 Complex

theorem gaussC (a b : ℤ) (j : ℕ) :
    ((gaussPow a b j).1 : ℂ) + ((gaussPow a b j).2 : ℂ) * I = ((a : ℂ) + (b : ℂ) * I) ^ j := by
  induction j with
  | zero => simp [gaussPow]
  | succ j ih =>
    rw [pow_succ, ← ih]
    simp only [gaussPow, gaussMul]
    push_cast
    linear_combination (-(((gaussPow a b j).2 : ℂ) * (b : ℂ))) * I_sq

noncomputable def om : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

theorem om_sq : om ^ 2 = om - 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [om, pow_two, mul_re, sub_re, one_re]
    linarith
  · simp only [om, pow_two, mul_im, sub_im, one_im]
    ring

theorem om_im : om.im ≠ 0 := by
  simp only [om]
  positivity

theorem om3 : om ^ 3 = -1 := by linear_combination (om + 1) * om_sq

theorem om6 : om ^ 6 = 1 := by linear_combination (om ^ 3 - 1) * om3

theorem eisC (a b : ℤ) (j : ℕ) :
    ((eisPow a b j).1 : ℂ) + ((eisPow a b j).2 : ℂ) * om = ((a : ℂ) + (b : ℂ) * om) ^ j := by
  induction j with
  | zero => simp [eisPow]
  | succ j ih =>
    rw [pow_succ, ← ih]
    simp only [eisPow, eisMul]
    push_cast
    linear_combination (-(((eisPow a b j).2 : ℂ) * (b : ℂ))) * om_sq

theorem gauss_re (a b : ℤ) (j : ℕ) :
    ((gaussPow a b j).1 : ℝ) = (((a : ℂ) + (b : ℂ) * I) ^ j).re := by
  rw [← gaussC]; simp

theorem eis_tr (a b : ℤ) (j : ℕ) :
    ((2 * (eisPow a b j).1 + (eisPow a b j).2 : ℤ) : ℝ) =
      2 * (((a : ℂ) + (b : ℂ) * om) ^ j).re := by
  rw [← eisC]; simp [om]; ring

theorem geo4 (u : ℂ) (h4 : u ^ 4 = 1) (h1 : u ≠ 1) : 1 + u + u ^ 2 + u ^ 3 = 0 := by
  have : (u - 1) * (1 + u + u ^ 2 + u ^ 3) = 0 := by linear_combination h4
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) h1
  · exact h

theorem geo6 (u : ℂ) (h6 : u ^ 6 = 1) (h1 : u ≠ 1) :
    1 + u + u ^ 2 + u ^ 3 + u ^ 4 + u ^ 5 = 0 := by
  have : (u - 1) * (1 + u + u ^ 2 + u ^ 3 + u ^ 4 + u ^ 5) = 0 := by linear_combination h6
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) h1
  · exact h

theorem I_pow_ne (j : ℕ) (hj : j % 4 ≠ 0) : I ^ j ≠ 1 := by
  rw [← Nat.div_add_mod j 4, pow_add, pow_mul, I_pow_four, one_pow, one_mul]
  have : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize j % 4 = r at hj this ⊢
  interval_cases r
  · exact absurd rfl hj
  · intro h; have := congrArg Complex.im h; simp at this
  · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
  · intro h; have := congrArg Complex.im h; simp [pow_succ] at this

theorem om_pow_ne (j : ℕ) (hj : j % 6 ≠ 0) : om ^ j ≠ 1 := by
  rw [← Nat.div_add_mod j 6, pow_add, pow_mul, om6, one_pow, one_mul]
  have : j % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize j % 6 = r at hj this ⊢
  have him := om_im
  interval_cases r
  · exact absurd rfl hj
  · intro h; have := congrArg Complex.im h; simp at this; exact him this
  · rw [om_sq]; intro h; have := congrArg Complex.im h; simp at this; exact him this
  · rw [om3]; intro h; have := congrArg Complex.re h; simp at this; norm_num at this
  · rw [show om ^ 4 = -om by linear_combination om * om3]
    intro h; have := congrArg Complex.im h; simp at this; exact him this
  · rw [show om ^ 5 = 1 - om by linear_combination om ^ 2 * om3 - om_sq]
    intro h; have := congrArg Complex.im h; simp at this; exact him this

noncomputable def box (n : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

theorem theta4_rep (k n : ℕ) (hn : n ≠ 0) :
    theta4 k n = ∑ p ∈ (box n).filter (fun p => p.1 * p.1 + p.2 * p.2 = (n : ℤ)),
      (gaussPow p.1 p.2 (k - 1)).1 := by
  rw [Finset.sum_filter, box, Finset.sum_product]
  simp only [theta4, if_neg hn, intRangeSum_eq]

theorem theta3_rep (k n : ℕ) (hn : n ≠ 0) :
    theta3 k n = ∑ p ∈ (box n).filter (fun p => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 = (n : ℤ)),
      (2 * (eisPow p.1 p.2 (k - 1)).1 + (eisPow p.1 p.2 (k - 1)).2) := by
  rw [Finset.sum_filter, box, Finset.sum_product]
  simp only [theta3, if_neg hn, intRangeSum_eq]

theorem sum_rot (T : Finset (ℤ × ℤ)) (r s : ℤ × ℤ → ℤ × ℤ) (hr : ∀ p ∈ T, r p ∈ T)
    (hs : ∀ p ∈ T, s p ∈ T) (hsr : ∀ p, s (r p) = p) (hrs : ∀ p, r (s p) = p)
    (g : ℤ × ℤ → ℤ) : ∑ p ∈ T, g (r p) = ∑ p ∈ T, g p :=
  Finset.sum_nbij' r s hr hs (fun p _ => hsr p) (fun p _ => hrs p) (fun _ _ => rfl)

theorem theta4_vanish (k n : ℕ) (hk : (k - 1) % 4 ≠ 0) : theta4 k n = 0 := by
  by_cases hn : n = 0
  · simp [theta4, hn]
  rw [theta4_rep k n hn]
  set T := (box n).filter (fun p => p.1 * p.1 + p.2 * p.2 = (n : ℤ)) with hT
  set j := k - 1 with hj
  let G : ℤ × ℤ → ℤ := fun p => (gaussPow p.1 p.2 j).1
  let r : ℤ × ℤ → ℤ × ℤ := fun p => (-p.2, p.1)
  let s : ℤ × ℤ → ℤ × ℤ := fun p => (p.2, -p.1)
  have hr : ∀ p ∈ T, r p ∈ T := by
    rintro ⟨a, b⟩ hp
    simp only [hT, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, r] at hp ⊢
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩
    linarith [hp.2]
  have hs : ∀ p ∈ T, s p ∈ T := by
    rintro ⟨a, b⟩ hp
    simp only [hT, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, s] at hp ⊢
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩
    linarith [hp.2]
  have hsr : ∀ p, s (r p) = p := by rintro ⟨a, b⟩; simp [r, s]
  have hrs : ∀ p, r (s p) = p := by rintro ⟨a, b⟩; simp [r, s]
  have hpt : ∀ p, G p + G (r p) + G (r (r p)) + G (r (r (r p))) = 0 := by
    rintro ⟨a, b⟩
    have hz : ∀ (c d : ℤ), (G (c, d) : ℝ) = (((c : ℂ) + (d : ℂ) * I) ^ j).re :=
      fun c d => gauss_re c d j
    have : ((G (a, b) + G (r (a, b)) + G (r (r (a, b))) + G (r (r (r (a, b)))) : ℤ) : ℝ) = 0 := by
      simp only [r, neg_neg]
      push_cast
      rw [hz, hz, hz, hz, ← add_re, ← add_re, ← add_re]
      have e : ((a : ℂ) + (b : ℂ) * I) ^ j + (((-b : ℤ) : ℂ) + ((a : ℤ) : ℂ) * I) ^ j +
          (((-a : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * I) ^ j + (((b : ℤ) : ℂ) + ((-a : ℤ) : ℂ) * I) ^ j =
          ((a : ℂ) + (b : ℂ) * I) ^ j * (1 + I ^ j + (I ^ j) ^ 2 + (I ^ j) ^ 3) := by
        have e1 : ((-b : ℤ) : ℂ) + ((a : ℤ) : ℂ) * I = I * ((a : ℂ) + (b : ℂ) * I) := by
          push_cast; linear_combination (-(b : ℂ)) * I_sq
        have e2 : ((-a : ℤ) : ℂ) + ((-b : ℤ) : ℂ) * I = I ^ 2 * ((a : ℂ) + (b : ℂ) * I) := by
          push_cast; rw [I_sq]; ring
        have e3 : ((b : ℤ) : ℂ) + ((-a : ℤ) : ℂ) * I = I ^ 3 * ((a : ℂ) + (b : ℂ) * I) := by
          push_cast; linear_combination (-(a : ℂ) * I + (b : ℂ) * (1 - I ^ 2)) * I_sq
        rw [e1, e2, e3, mul_pow, mul_pow, mul_pow]
        ring
      rw [e, geo4 _ (by rw [← pow_mul, mul_comm, pow_mul, I_pow_four, one_pow])
        (I_pow_ne j hk)]
      simp
    exact_mod_cast this
  have e1 := sum_rot T r s hr hs hsr hrs G
  have e2 := sum_rot T r s hr hs hsr hrs (fun p => G (r p))
  have e3 := sum_rot T r s hr hs hsr hrs (fun p => G (r (r p)))
  have htot : ∑ p ∈ T, (G p + G (r p) + G (r (r p)) + G (r (r (r p)))) = 0 :=
    Finset.sum_eq_zero (fun p _ => hpt p)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at htot
  show ∑ p ∈ T, G p = 0
  linarith

end OMA.X186546

namespace OMA.X186546

open OMA.S_mo_186546 Complex

theorem gval (a b : ℤ) (j : ℕ) (w : ℤ) (h : ((a : ℂ) + (b : ℂ) * I) ^ j = (w : ℂ)) :
    (gaussPow a b j).1 = w := by
  have := gauss_re a b j
  rw [h] at this
  simp at this
  exact_mod_cast this

theorem eval (a b : ℤ) (j : ℕ) (w : ℤ) (h : ((a : ℂ) + (b : ℂ) * om) ^ j = (w : ℂ)) :
    2 * (eisPow a b j).1 + (eisPow a b j).2 = 2 * w := by
  have := eis_tr a b j
  rw [h] at this
  simp at this
  have h2 : ((2 * (eisPow a b j).1 + (eisPow a b j).2 : ℤ) : ℝ) = ((2 * w : ℤ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast h2

theorem upow (z : ℂ) (n m : ℕ) (w : ℂ) (hz : z ^ n = w) : z ^ (n * m) = w ^ m := by
  rw [pow_mul, hz]

theorem t4_1 (m : ℕ) : theta4 (4 * m + 1) 1 = 4 := by
  simp [theta4, intRangeSum, natSum]
  rw [gval (-1) 0 (4 * m) 1 (by
        rw [upow _ 4 m 1 (by push_cast; first | linear_combination (I ^ 2 - 1) * I_sq | ring)]
        simp),
      gval 0 (-1) (4 * m) 1 (by
        rw [upow _ 4 m 1 (by push_cast; first | linear_combination (I ^ 2 - 1) * I_sq | ring)]
        simp),
      gval 0 1 (4 * m) 1 (by
        rw [upow _ 4 m 1 (by push_cast; first | linear_combination (I ^ 2 - 1) * I_sq | ring)]
        simp),
      gval 1 0 (4 * m) 1 (by
        rw [upow _ 4 m 1 (by push_cast; first | linear_combination (I ^ 2 - 1) * I_sq | ring)]
        simp)]
  norm_num

theorem t3_1 (m : ℕ) : theta3 (6 * m + 1) 1 = 12 := by
  simp [theta3, intRangeSum, natSum]
  rw [eval (-1) 0 (6 * m) 1 (by
        rw [upow _ 6 m 1 (by push_cast; ring)]
        simp),
      eval (-1) 1 (6 * m) 1 (by
        rw [upow _ 6 m 1 (by
          push_cast; linear_combination om * (om - 2) * (om ^ 2 - 3 * om + 3) * om_sq)]
        simp),
      eval 0 (-1) (6 * m) 1 (by
        rw [upow _ 6 m 1 (by
          push_cast; linear_combination (om - 1) * (om + 1) * (om ^ 2 + om + 1) * om_sq)]
        simp),
      eval 0 1 (6 * m) 1 (by
        rw [upow _ 6 m 1 (by
          push_cast; linear_combination (om - 1) * (om + 1) * (om ^ 2 + om + 1) * om_sq)]
        simp),
      eval 1 (-1) (6 * m) 1 (by
        rw [upow _ 6 m 1 (by
          push_cast; linear_combination om * (om - 2) * (om ^ 2 - 3 * om + 3) * om_sq)]
        simp),
      eval 1 0 (6 * m) 1 (by
        rw [upow _ 6 m 1 (by push_cast; ring)]
        simp)]
  norm_num

theorem t4_2 (m : ℕ) : theta4 (12 * m + 1) 2 = 4 * (-64) ^ m := by
  simp [theta4, intRangeSum, natSum]
  rw [gval (-1) (-1) (12 * m) ((-64) ^ m) (by
        rw [upow _ 12 m (-64) (by
          push_cast
          linear_combination (I ^ 2 + 4 * I + 5) * (I ^ 4 + 2 * I ^ 3 + 2 * I ^ 2 - 2 * I + 1) *
            (I ^ 4 + 6 * I ^ 3 + 14 * I ^ 2 + 18 * I + 13) * I_sq)]
        push_cast; ring),
      gval (-1) 1 (12 * m) ((-64) ^ m) (by
        rw [upow _ 12 m (-64) (by
          push_cast
          linear_combination (I ^ 2 - 4 * I + 5) * (I ^ 4 - 6 * I ^ 3 + 14 * I ^ 2 - 18 * I + 13) *
            (I ^ 4 - 2 * I ^ 3 + 2 * I ^ 2 + 2 * I + 1) * I_sq)]
        push_cast; ring),
      gval 1 (-1) (12 * m) ((-64) ^ m) (by
        rw [upow _ 12 m (-64) (by
          push_cast
          linear_combination (I ^ 2 - 4 * I + 5) * (I ^ 4 - 6 * I ^ 3 + 14 * I ^ 2 - 18 * I + 13) *
            (I ^ 4 - 2 * I ^ 3 + 2 * I ^ 2 + 2 * I + 1) * I_sq)]
        push_cast; ring),
      gval 1 1 (12 * m) ((-64) ^ m) (by
        rw [upow _ 12 m (-64) (by
          push_cast
          linear_combination (I ^ 2 + 4 * I + 5) * (I ^ 4 + 2 * I ^ 3 + 2 * I ^ 2 - 2 * I + 1) *
            (I ^ 4 + 6 * I ^ 3 + 14 * I ^ 2 + 18 * I + 13) * I_sq)]
        push_cast; ring)]
  ring

theorem t3_2 (m : ℕ) : theta3 (12 * m + 1) 2 = 0 := by
  simp [theta3, intRangeSum, natSum]

theorem indep (m : Nat) (c₁ c₂ : Int)
    (h : ∀ n : Nat, c₁ * theta4 (12 * m + 1) n + c₂ * theta3 (12 * m + 1) n = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have h2 := h 2
  rw [t4_2, t3_2] at h2
  have hne : (4 * (-64 : ℤ) ^ m) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  have hc1 : c₁ = 0 := by
    have : c₁ * (4 * (-64) ^ m) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hne
  refine ⟨hc1, ?_⟩
  have h1 := h 1
  have a : theta4 (12 * m + 1) 1 = 4 := by
    rw [show 12 * m + 1 = 4 * (3 * m) + 1 by ring]; exact t4_1 _
  have b : theta3 (12 * m + 1) 1 = 12 := by
    rw [show 12 * m + 1 = 6 * (2 * m) + 1 by ring]; exact t3_1 _
  rw [a, b, hc1] at h1
  linarith

theorem theta4_cm (k : ℕ) : HasCMBy chi4 (theta4 k) := by
  refine ⟨by simp [theta4], fun n hn => ?_⟩
  have h4 := chi4_neg n hn
  have hn0 : n ≠ 0 := by omega
  rw [theta4_rep k n hn0]
  apply Finset.sum_eq_zero
  intro p hp
  exfalso
  rw [Finset.mem_filter] at hp
  have h := congrArg (Int.cast : ℤ → ZMod 4) hp.2
  push_cast at h
  have hn4 : ((n : ℕ) : ZMod 4) = 3 := by
    rw [← ZMod.natCast_mod n 4, h4]; rfl
  rw [hn4] at h
  generalize ((p.1 : ℤ) : ZMod 4) = x at h
  generalize ((p.2 : ℤ) : ZMod 4) = y at h
  revert x y; decide

theorem theta3_cm (k : ℕ) : HasCMBy chi3 (theta3 k) := by
  refine ⟨by simp [theta3], fun n hn => ?_⟩
  have h3 := chi3_neg n hn
  have hn0 : n ≠ 0 := by omega
  rw [theta3_rep k n hn0]
  apply Finset.sum_eq_zero
  intro p hp
  exfalso
  rw [Finset.mem_filter] at hp
  have h := congrArg (Int.cast : ℤ → ZMod 3) hp.2
  push_cast at h
  have hn3 : ((n : ℕ) : ZMod 3) = 2 := by
    rw [← ZMod.natCast_mod n 3, h3]; rfl
  rw [hn3] at h
  generalize ((p.1 : ℤ) : ZMod 3) = x at h
  generalize ((p.2 : ℤ) : ZMod 3) = y at h
  revert x y; decide

theorem theta3_vanish (k n : ℕ) (hk : (k - 1) % 6 ≠ 0) : theta3 k n = 0 := by
  by_cases hn : n = 0
  · simp [theta3, hn]
  rw [theta3_rep k n hn]
  set T := (box n).filter (fun p => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 = (n : ℤ)) with hT
  set j := k - 1 with hj
  let G : ℤ × ℤ → ℤ := fun p => 2 * (eisPow p.1 p.2 j).1 + (eisPow p.1 p.2 j).2
  let r : ℤ × ℤ → ℤ × ℤ := fun p => (-p.2, p.1 + p.2)
  let s : ℤ × ℤ → ℤ × ℤ := fun p => (p.1 + p.2, -p.1)
  have hn1 : (1 : ℤ) ≤ n := by omega
  have bnd : ∀ a b : ℤ, a * a + a * b + b * b = n → -(n : ℤ) ≤ a + b ∧ a + b ≤ n := by
    intro a b hab
    constructor
    · by_contra hc
      push Not at hc
      nlinarith [sq_nonneg (a - b)]
    · by_contra hc
      push Not at hc
      nlinarith [sq_nonneg (a - b)]
  have hr : ∀ p ∈ T, r p ∈ T := by
    rintro ⟨a, b⟩ hp
    simp only [hT, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, r] at hp ⊢
    have := bnd a b hp.2
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩
    linarith [hp.2]
  have hs : ∀ p ∈ T, s p ∈ T := by
    rintro ⟨a, b⟩ hp
    simp only [hT, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, s] at hp ⊢
    have := bnd a b hp.2
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩
    linarith [hp.2]
  have hsr : ∀ p, s (r p) = p := by rintro ⟨a, b⟩; simp [r, s]
  have hrs : ∀ p, r (s p) = p := by rintro ⟨a, b⟩; simp [r, s]
  let φ : ℤ × ℤ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * om
  have hH : ∀ p, (G p : ℝ) = 2 * ((φ p) ^ j).re := fun p => eis_tr p.1 p.2 j
  have hφ : ∀ p, φ (r p) = om * φ p := by
    rintro ⟨c, d⟩
    simp only [φ, r]
    push_cast
    linear_combination (-(d : ℂ)) * om_sq
  have hpt : ∀ p, G p + G (r p) + G (r (r p)) + G (r (r (r p))) + G (r (r (r (r p)))) +
      G (r (r (r (r (r p))))) = 0 := by
    intro p
    have hZ : (φ p) ^ j + (om * φ p) ^ j + (om * (om * φ p)) ^ j +
        (om * (om * (om * φ p))) ^ j + (om * (om * (om * (om * φ p)))) ^ j +
        (om * (om * (om * (om * (om * φ p))))) ^ j = 0 := by
      rw [show (φ p) ^ j + (om * φ p) ^ j + (om * (om * φ p)) ^ j +
        (om * (om * (om * φ p))) ^ j + (om * (om * (om * (om * φ p)))) ^ j +
        (om * (om * (om * (om * (om * φ p))))) ^ j = (φ p) ^ j *
          (1 + om ^ j + (om ^ j) ^ 2 + (om ^ j) ^ 3 + (om ^ j) ^ 4 + (om ^ j) ^ 5) by
        simp only [mul_pow]; ring]
      rw [geo6 _ (by rw [← pow_mul, mul_comm, pow_mul, om6, one_pow]) (om_pow_ne j hk)]
      simp
    have hre := congrArg Complex.re hZ
    simp only [add_re] at hre
    have : ((G p + G (r p) + G (r (r p)) + G (r (r (r p))) + G (r (r (r (r p)))) +
      G (r (r (r (r (r p))))) : ℤ) : ℝ) = 0 := by
      push_cast
      rw [hH, hH, hH, hH, hH, hH]
      simp only [hφ]
      simp only [zero_re] at hre
      linarith
    exact_mod_cast this
  have e1 := sum_rot T r s hr hs hsr hrs G
  have e2 := sum_rot T r s hr hs hsr hrs (fun p => G (r p))
  have e3 := sum_rot T r s hr hs hsr hrs (fun p => G (r (r p)))
  have e4 := sum_rot T r s hr hs hsr hrs (fun p => G (r (r (r p))))
  have e5 := sum_rot T r s hr hs hsr hrs (fun p => G (r (r (r (r p)))))
  have htot : ∑ p ∈ T, (G p + G (r p) + G (r (r p)) + G (r (r (r p))) + G (r (r (r (r p)))) +
      G (r (r (r (r (r p)))))) = 0 :=
    Finset.sum_eq_zero (fun p _ => hpt p)
  simp only [Finset.sum_add_distrib] at htot
  show ∑ p ∈ T, G p = 0
  linarith

end OMA.X186546

theorem OMA.solution : type_of% @OMA.S_mo_186546.main :=
  ⟨⟨OMA.X186546.qc4, rfl⟩, ⟨OMA.X186546.qc3, rfl⟩, OMA.X186546.cm_iff, OMA.X186546.cm_lin,
    fun k => ⟨OMA.X186546.theta4_cm k, OMA.X186546.theta3_cm k⟩,
    OMA.X186546.theta4_vanish, OMA.X186546.theta3_vanish,
    fun m => ⟨OMA.X186546.t4_1 m, OMA.X186546.t3_1 m⟩, OMA.X186546.indep,
    OMA.X186546.cm_old, OMA.X186546.old_indep, OMA.X186546.counts⟩
