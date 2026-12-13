import OMAStatements.S_mo_425757
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210W1.P425757

open OMA.S_mo_425757

/-! ## Group and length facts on `W2` -/

theorem mul_assoc' (x y z : W2) : mulW2 (mulW2 x y) z = mulW2 x (mulW2 y z) := by
  rcases x with ⟨_ | _, a, b⟩ <;> rcases y with ⟨_ | _, c, d⟩ <;> rcases z with ⟨_ | _, e, f⟩ <;>
    simp [mulW2] <;> omega

theorem inv_mul' (w x : W2) : mulW2 (invW2 w) (mulW2 w x) = x := by
  rcases w with ⟨_ | _, a, b⟩ <;> rcases x with ⟨_ | _, c, d⟩ <;> simp [mulW2, invW2] <;> omega

theorem mul_inv' (w x : W2) : mulW2 w (mulW2 (invW2 w) x) = x := by
  rcases w with ⟨_ | _, a, b⟩ <;> rcases x with ⟨_ | _, c, d⟩ <;> simp [mulW2, invW2] <;> omega

theorem inv_mulW2 (w x : W2) : invW2 (mulW2 w x) = mulW2 (invW2 x) (invW2 w) := by
  rcases w with ⟨_ | _, a, b⟩ <;> rcases x with ⟨_ | _, c, d⟩ <;> simp [mulW2, invW2] <;> omega

theorem inv_inv' (w : W2) : invW2 (invW2 w) = w := by
  rcases w with ⟨_ | _, a, b⟩ <;> simp [invW2]

theorem one_mul' (x : W2) : mulW2 (piW2 0 0) x = x := by
  rcases x with ⟨_ | _, c, d⟩ <;> simp [mulW2, piW2]

theorem mul_one' (x : W2) : mulW2 x (piW2 0 0) = x := by
  rcases x with ⟨_ | _, c, d⟩ <;> simp [mulW2, piW2]

theorem eq_mul_iff (w x u : W2) : u = mulW2 w x ↔ x = mulW2 (invW2 w) u := by
  constructor
  · rintro rfl; rw [inv_mul']
  · rintro rfl; rw [mul_inv']

theorem len_inv (w : W2) : lenW2 (invW2 w) = lenW2 w := by
  rcases w with ⟨_ | _, a, b⟩ <;> simp [lenW2, invW2] <;> omega

theorem det_inv (w : W2) : detValW2 (invW2 w) = -detValW2 w := by
  rcases w with ⟨_ | _, a, b⟩ <;> simp [detValW2, invW2] <;> omega

theorem det_mul (w x : W2) : detValW2 (mulW2 w x) = detValW2 w + detValW2 x := by
  rcases w with ⟨_ | _, a, b⟩ <;> rcases x with ⟨_ | _, c, d⟩ <;> simp [detValW2, mulW2] <;> omega

theorem len_mul_le (w x : W2) : lenW2 (mulW2 w x) ≤ lenW2 w + lenW2 x := by
  rcases w with ⟨_ | _, a, b⟩ <;> rcases x with ⟨_ | _, c, d⟩ <;> simp [lenW2, mulW2] <;> omega

theorem len0_mul (w y : W2) (hw : lenW2 w = 0) : lenW2 (mulW2 w y) = lenW2 y := by
  rcases w with ⟨_ | _, a, b⟩ <;> rcases y with ⟨_ | _, c, d⟩ <;> simp [lenW2, mulW2] at * <;> omega

theorem s1_s1 (x : W2) : mulW2 s1W2 (mulW2 s1W2 x) = x := by
  rcases x with ⟨_ | _, c, d⟩ <;> simp [mulW2, s1W2]

theorem s0_s0 (x : W2) : mulW2 s0W2 (mulW2 s0W2 x) = x := by
  rcases x with ⟨_ | _, c, d⟩ <;> simp [mulW2, s0W2] <;> omega

theorem s1_ne (x : W2) : mulW2 s1W2 x ≠ x := by
  rcases x with ⟨_ | _, c, d⟩ <;> simp [mulW2, s1W2]

theorem s0_ne (x : W2) : mulW2 s0W2 x ≠ x := by
  rcases x with ⟨_ | _, c, d⟩ <;> simp [mulW2, s0W2]

theorem len_s1 (x : W2) : lenW2 (mulW2 s1W2 x) = lenW2 x + 1 ∨ lenW2 x = lenW2 (mulW2 s1W2 x) + 1 := by
  rcases x with ⟨_ | _, c, d⟩ <;> simp [lenW2, mulW2, s1W2] <;> omega

theorem len_s0 (x : W2) : lenW2 (mulW2 s0W2 x) = lenW2 x + 1 ∨ lenW2 x = lenW2 (mulW2 s0W2 x) + 1 := by
  rcases x with ⟨_ | _, c, d⟩ <;> simp [lenW2, mulW2, s0W2] <;> omega

theorem not_both (x : W2) :
    ¬ (lenW2 (mulW2 s1W2 x) < lenW2 x ∧ lenW2 (mulW2 s0W2 x) < lenW2 x) := by
  rcases x with ⟨_ | _, c, d⟩ <;> simp [lenW2, mulW2, s1W2, s0W2] <;> omega

theorem exists_dec (x : W2) (h : lenW2 x ≠ 0) :
    lenW2 (mulW2 s1W2 x) < lenW2 x ∨ lenW2 (mulW2 s0W2 x) < lenW2 x := by
  rcases x with ⟨_ | _, c, d⟩ <;> simp [lenW2, mulW2, s1W2, s0W2] at * <;> omega

/-- The simple reflection conjugate to `s1` under a length-zero element. -/
def conjS (w : W2) : W2 := if w.1 then s0W2 else s1W2

theorem conjS_mem (w : W2) : conjS w = s1W2 ∨ conjS w = s0W2 := by
  unfold conjS; split_ifs <;> simp

theorem conjS_comm (w x : W2) (hw : lenW2 w = 0) :
    mulW2 w (mulW2 s1W2 x) = mulW2 (conjS w) (mulW2 w x) := by
  rcases w with ⟨_ | _, a, b⟩ <;> rcases x with ⟨_ | _, c, d⟩ <;>
    simp [conjS, lenW2, mulW2, s1W2, s0W2] at * <;> omega

theorem conjS_comm' (w x : W2) (hw : lenW2 w = 0) :
    mulW2 w (mulW2 s0W2 x) = mulW2 (if w.1 then s1W2 else s0W2) (mulW2 w x) := by
  rcases w with ⟨_ | _, a, b⟩ <;> rcases x with ⟨_ | _, c, d⟩ <;>
    simp [lenW2, mulW2, s1W2, s0W2] at * <;> omega

/-! ## Operators on coefficient functions -/

variable {R : Type} [CommRing R]

/-- Left multiplication by a simple reflection on coefficient functions. -/
def Ls (q : R) (s : W2) (f : W2 → R) : W2 → R := fun u =>
  (if lenW2 (mulW2 s u) < lenW2 u then (q - 1) * f u else 0) +
  (if lenW2 u < lenW2 (mulW2 s u) then q else 1) * f (mulW2 s u)

/-- Left multiplication by a length-zero element. -/
def shiftF (w : W2) (f : W2 → R) : W2 → R := fun u => f (mulW2 (invW2 w) u)

/-- Generic form of the simple-reflection list multiplication. -/
def mulS (q : R) (s : W2) (h : List (W2 × R)) : List (W2 × R) :=
  h.flatMap (fun wc =>
    if lenW2 (mulW2 s wc.1) < lenW2 wc.1 then
      [(wc.1, wc.2 * (q - 1)), (mulW2 s wc.1, wc.2 * q)]
    else [(mulW2 s wc.1, wc.2)])

theorem mulS1_eq (q : R) (h : List (W2 × R)) : heckeMulS1 q h = mulS q s1W2 h := rfl
theorem mulS0_eq (q : R) (h : List (W2 × R)) : heckeMulS0 q h = mulS q s0W2 h := rfl

theorem eval_nil' (u : W2) : heckeEval ([] : List (W2 × R)) u = 0 := by simp [heckeEval]

theorem eval_cons' (x : W2 × R) (h : List (W2 × R)) (u : W2) :
    heckeEval (x :: h) u = (if u = x.1 then x.2 else 0) + heckeEval h u := by
  simp [heckeEval]

theorem eval_append' (h1 h2 : List (W2 × R)) (u : W2) :
    heckeEval (h1 ++ h2) u = heckeEval h1 u + heckeEval h2 u := by
  simp [heckeEval]

theorem Ls_add (q : R) (s : W2) (f g : W2 → R) (u : W2) :
    Ls q s (fun x => f x + g x) u = Ls q s f u + Ls q s g u := by
  simp only [Ls]; split_ifs <;> ring

theorem Ls_smul (q : R) (s : W2) (c : R) (f : W2 → R) (u : W2) :
    Ls q s (fun x => c * f x) u = c * Ls q s f u := by
  simp only [Ls]; split_ifs <;> ring

theorem Ls_zero (q : R) (s : W2) (u : W2) : Ls q s (fun _ => (0 : R)) u = 0 := by
  simp only [Ls]; split_ifs <;> ring

theorem Ls_congr (q : R) (s : W2) (f g : W2 → R) (hfg : ∀ x, f x = g x) : Ls q s f = Ls q s g := by
  have : f = g := funext hfg
  rw [this]

theorem eval_mulS (q : R) (s : W2) (hs : ∀ x, mulW2 s (mulW2 s x) = x)
    (hne : ∀ x, mulW2 s x ≠ x) (hlen : ∀ x, lenW2 (mulW2 s x) ≠ lenW2 x)
    (h : List (W2 × R)) (u : W2) :
    heckeEval (mulS q s h) u = Ls q s (heckeEval h) u := by
  induction h generalizing u with
  | nil =>
    simp only [mulS, List.flatMap_nil, eval_nil']
    rw [show heckeEval ([] : List (W2 × R)) = fun _ => 0 from funext eval_nil', Ls_zero]
  | cons x h ih =>
    have e1 : mulS q s (x :: h) = (if lenW2 (mulW2 s x.1) < lenW2 x.1 then
      [(x.1, x.2 * (q - 1)), (mulW2 s x.1, x.2 * q)] else [(mulW2 s x.1, x.2)]) ++ mulS q s h := by
      simp [mulS, List.flatMap_cons]
    have e2 : heckeEval (x :: h) = fun v => (if v = x.1 then x.2 else 0) + heckeEval h v :=
      funext (eval_cons' x h)
    rw [e1, eval_append', ih, e2, Ls_add]
    congr 1
    obtain ⟨w, c⟩ := x
    simp only [Ls]
    by_cases h1 : u = w
    · subst h1
      have h2 : mulW2 s u ≠ u := hne u
      have h3 : u ≠ mulW2 s u := fun h => h2 h.symm
      by_cases hl : lenW2 (mulW2 s u) < lenW2 u
      · have hl' : ¬ lenW2 u < lenW2 (mulW2 s u) := by omega
        simp [heckeEval, hl, hl', h2, h3]; ring
      · simp [heckeEval, hl, h2, h3]
    · by_cases h2 : mulW2 s u = w
      · have hu : u = mulW2 s w := by rw [← h2, hs]
        subst hu
        simp only [hs]
        by_cases hl : lenW2 (mulW2 s w) < lenW2 w
        · have hl' : ¬ lenW2 w < lenW2 (mulW2 s w) := by omega
          simp [heckeEval, hl, h1]
          ring
        · have hl' : lenW2 w < lenW2 (mulW2 s w) := by
            have := hlen w; omega
          simp [heckeEval, hl, hl', h1]
      · have h3 : u ≠ mulW2 s w := fun h => h2 (by rw [h, hs])
        split_ifs <;> simp [heckeEval, h1, h2, h3]

theorem len_s1_ne (x : W2) : lenW2 (mulW2 s1W2 x) ≠ lenW2 x := by
  rcases len_s1 x with h | h <;> omega

theorem len_s0_ne (x : W2) : lenW2 (mulW2 s0W2 x) ≠ lenW2 x := by
  rcases len_s0 x with h | h <;> omega

theorem eval_S1 (q : R) (h : List (W2 × R)) :
    heckeEval (heckeMulS1 q h) = Ls q s1W2 (heckeEval h) :=
  funext fun u => eval_mulS q s1W2 s1_s1 s1_ne len_s1_ne h u

theorem eval_S0 (q : R) (h : List (W2 × R)) :
    heckeEval (heckeMulS0 q h) = Ls q s0W2 (heckeEval h) :=
  funext fun u => eval_mulS q s0W2 s0_s0 s0_ne len_s0_ne h u

/-- Left multiplication by `T_w` on coefficient functions. -/
def Lop (q : R) (w : W2) (f : W2 → R) : W2 → R :=
  if lenW2 w = 0 then shiftF w f
  else if _ : lenW2 (mulW2 s1W2 w) < lenW2 w then Ls q s1W2 (Lop q (mulW2 s1W2 w) f)
  else if _ : lenW2 (mulW2 s0W2 w) < lenW2 w then Ls q s0W2 (Lop q (mulW2 s0W2 w) f)
  else f
termination_by lenW2 w

theorem eval_shift (w : W2) (h : List (W2 × R)) (u : W2) :
    heckeEval (h.map (fun wc => (mulW2 w wc.1, wc.2))) u = shiftF w (heckeEval h) u := by
  induction h with
  | nil => simp [heckeEval, shiftF]
  | cons x h ih =>
    rw [List.map_cons, eval_cons', ih]
    simp only [shiftF, eval_cons']
    congr 1
    simp only [eq_mul_iff w x.1 u]
    by_cases hx : x.1 = mulW2 (invW2 w) u
    · simp [hx]
    · simp [hx, Ne.symm hx]

theorem eval_mulBasis (q : R) (w : W2) (h : List (W2 × R)) :
    heckeEval (heckeMulBasis q w h) = Lop q w (heckeEval h) := by
  induction hn : lenW2 w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rw [heckeMulBasis, Lop]
    split_ifs with h0 h1 h2
    · exact funext fun u => eval_shift w h u
    · rw [eval_S1, ih _ (by omega) _ rfl]
    · rw [eval_S0, ih _ (by omega) _ rfl]
    · rfl

theorem s_cases_ne {s : W2} (hs : s = s1W2 ∨ s = s0W2) (x : W2) : mulW2 s x ≠ x := by
  rcases hs with rfl | rfl
  · exact s1_ne x
  · exact s0_ne x

theorem s_cases_inv {s : W2} (hs : s = s1W2 ∨ s = s0W2) (x : W2) : mulW2 s (mulW2 s x) = x := by
  rcases hs with rfl | rfl
  · exact s1_s1 x
  · exact s0_s0 x

theorem s_cases_len {s : W2} (hs : s = s1W2 ∨ s = s0W2) (x : W2) :
    lenW2 (mulW2 s x) = lenW2 x + 1 ∨ lenW2 x = lenW2 (mulW2 s x) + 1 := by
  rcases hs with rfl | rfl
  · exact len_s1 x
  · exact len_s0 x

theorem Lop_down (q : R) {s : W2} (hs : s = s1W2 ∨ s = s0W2) (x : W2) (f : W2 → R)
    (hx : lenW2 (mulW2 s x) < lenW2 x) : Lop q x f = Ls q s (Lop q (mulW2 s x) f) := by
  rw [Lop]
  have h0 : lenW2 x ≠ 0 := by omega
  rcases hs with rfl | rfl
  · rw [if_neg h0, dif_pos hx]
  · have h1 : ¬ lenW2 (mulW2 s1W2 x) < lenW2 x := fun h => not_both x ⟨h, hx⟩
    rw [if_neg h0, dif_neg h1, dif_pos hx]

theorem Lop_up (q : R) {s : W2} (hs : s = s1W2 ∨ s = s0W2) (x : W2) (f : W2 → R)
    (hx : lenW2 x < lenW2 (mulW2 s x)) : Lop q (mulW2 s x) f = Ls q s (Lop q x f) := by
  have := Lop_down q hs (mulW2 s x) f (by rw [s_cases_inv hs]; exact hx)
  rw [this, s_cases_inv hs]

theorem Ls_quad (q : R) {s : W2} (hs : s = s1W2 ∨ s = s0W2) (g : W2 → R) (u : W2) :
    Ls q s (Ls q s g) u = (q - 1) * Ls q s g u + q * g u := by
  simp only [Ls]
  rw [s_cases_inv hs]
  rcases s_cases_len hs u with h | h
  · have h1 : ¬ lenW2 (mulW2 s u) < lenW2 u := by omega
    have h2 : lenW2 u < lenW2 (mulW2 s u) := by omega
    simp only [h1, h2, if_true, if_false]
    ring
  · have h1 : lenW2 (mulW2 s u) < lenW2 u := by omega
    have h2 : ¬ lenW2 u < lenW2 (mulW2 s u) := by omega
    simp only [h1, h2, if_true, if_false]
    ring

theorem Ls_shift (q : R) (w s s' : W2) (hw : lenW2 w = 0)
    (hcomm : ∀ y, mulW2 w (mulW2 s y) = mulW2 s' (mulW2 w y)) (G : W2 → R) (u : W2) :
    Ls q s' (fun v => G (mulW2 (invW2 w) v)) u = Ls q s G (mulW2 (invW2 w) u) := by
  have hwi : lenW2 (invW2 w) = 0 := by rw [len_inv]; exact hw
  have e1 : mulW2 (invW2 w) (mulW2 s' u) = mulW2 s (mulW2 (invW2 w) u) := by
    have := hcomm (mulW2 (invW2 w) u)
    rw [mul_inv'] at this
    rw [← this, inv_mul']
  have l1 : lenW2 (mulW2 s' u) = lenW2 (mulW2 s (mulW2 (invW2 w) u)) := by
    rw [← e1, len0_mul _ _ hwi]
  have l2 : lenW2 u = lenW2 (mulW2 (invW2 w) u) := by rw [len0_mul _ _ hwi]
  simp only [Ls]
  rw [e1, l1, l2]

theorem Lop_shift (q : R) (w : W2) (hw : lenW2 w = 0) (x : W2) (f : W2 → R) (u : W2) :
    Lop q (mulW2 w x) f u = Lop q x f (mulW2 (invW2 w) u) := by
  induction hn : lenW2 x using Nat.strong_induction_on generalizing x u with
  | _ n ih =>
    by_cases hx0 : lenW2 x = 0
    · have hwx : lenW2 (mulW2 w x) = 0 := by rw [len0_mul _ _ hw]; exact hx0
      rw [Lop, if_pos hwx, Lop, if_pos hx0]
      simp only [shiftF]
      rw [inv_mulW2, mul_assoc']
    · rcases exists_dec x hx0 with hd | hd
      · -- s1 decreases x
        set s' := conjS w
        have hs' : s' = s1W2 ∨ s' = s0W2 := conjS_mem w
        have hcomm : ∀ y, mulW2 w (mulW2 s1W2 y) = mulW2 s' (mulW2 w y) :=
          fun y => conjS_comm w y hw
        have hwx : mulW2 s' (mulW2 w x) = mulW2 w (mulW2 s1W2 x) := by
          rw [← hcomm]
        have hdec : lenW2 (mulW2 s' (mulW2 w x)) < lenW2 (mulW2 w x) := by
          rw [hwx, len0_mul _ _ hw, len0_mul _ _ hw]; exact hd
        rw [Lop_down q hs' _ f hdec, Lop_down q (Or.inl rfl) x f hd, hwx]
        have : Lop q (mulW2 w (mulW2 s1W2 x)) f =
            fun v => Lop q (mulW2 s1W2 x) f (mulW2 (invW2 w) v) :=
          funext fun v => ih _ (by omega) _ v rfl
        rw [this]
        exact Ls_shift q w s1W2 s' hw hcomm _ u
      · set s' : W2 := if w.1 then s1W2 else s0W2
        have hs' : s' = s1W2 ∨ s' = s0W2 := by
          simp only [s']; split_ifs <;> simp
        have hcomm : ∀ y, mulW2 w (mulW2 s0W2 y) = mulW2 s' (mulW2 w y) :=
          fun y => conjS_comm' w y hw
        have hwx : mulW2 s' (mulW2 w x) = mulW2 w (mulW2 s0W2 x) := by
          rw [← hcomm]
        have hdec : lenW2 (mulW2 s' (mulW2 w x)) < lenW2 (mulW2 w x) := by
          rw [hwx, len0_mul _ _ hw, len0_mul _ _ hw]; exact hd
        rw [Lop_down q hs' _ f hdec, Lop_down q (Or.inr rfl) x f hd, hwx]
        have : Lop q (mulW2 w (mulW2 s0W2 x)) f =
            fun v => Lop q (mulW2 s0W2 x) f (mulW2 (invW2 w) v) :=
          funext fun v => ih _ (by omega) _ v rfl
        rw [this]
        exact Ls_shift q w s0W2 s' hw hcomm _ u

theorem Lop_len0 (q : R) (w : W2) (f : W2 → R) (h0 : lenW2 w = 0) : Lop q w f = shiftF w f := by
  rw [Lop, if_pos h0]

theorem Lop_add (q : R) (w : W2) (f g : W2 → R) (u : W2) :
    Lop q w (fun x => f x + g x) u = Lop q w f u + Lop q w g u := by
  induction hn : lenW2 w using Nat.strong_induction_on generalizing w u with
  | _ n ih =>
    by_cases h0 : lenW2 w = 0
    · rw [Lop_len0 q w _ h0, Lop_len0 q w _ h0, Lop_len0 q w _ h0]; rfl
    · rcases exists_dec w h0 with hd | hd
      · rw [Lop_down q (Or.inl rfl) w _ hd, Lop_down q (Or.inl rfl) w _ hd,
          Lop_down q (Or.inl rfl) w _ hd]
        rw [Ls_congr q s1W2 _ _ (fun v => ih _ (by omega) _ v rfl), Ls_add]
      · rw [Lop_down q (Or.inr rfl) w _ hd, Lop_down q (Or.inr rfl) w _ hd,
          Lop_down q (Or.inr rfl) w _ hd]
        rw [Ls_congr q s0W2 _ _ (fun v => ih _ (by omega) _ v rfl), Ls_add]

theorem Lop_smul (q : R) (w : W2) (c : R) (f : W2 → R) (u : W2) :
    Lop q w (fun x => c * f x) u = c * Lop q w f u := by
  induction hn : lenW2 w using Nat.strong_induction_on generalizing w u with
  | _ n ih =>
    by_cases h0 : lenW2 w = 0
    · rw [Lop_len0 q w _ h0, Lop_len0 q w _ h0]; rfl
    · rcases exists_dec w h0 with hd | hd
      · rw [Lop_down q (Or.inl rfl) w _ hd, Lop_down q (Or.inl rfl) w _ hd]
        rw [Ls_congr q s1W2 _ _ (fun v => ih _ (by omega) _ v rfl), Ls_smul]
      · rw [Lop_down q (Or.inr rfl) w _ hd, Lop_down q (Or.inr rfl) w _ hd]
        rw [Ls_congr q s0W2 _ _ (fun v => ih _ (by omega) _ v rfl), Ls_smul]

theorem Lop_zero (q : R) (w : W2) (u : W2) : Lop q w (fun _ => (0 : R)) u = 0 := by
  have := Lop_smul q w 0 (fun _ => (0 : R)) u
  simpa using this

/-- Action of a list on coefficient functions. -/
def Act (q : R) (h : List (W2 × R)) (f : W2 → R) : W2 → R := fun u =>
  (h.map (fun wc => wc.2 * Lop q wc.1 f u)).sum

theorem Act_nil (q : R) (f : W2 → R) (u : W2) : Act q [] f u = 0 := by simp [Act]

theorem Act_cons (q : R) (x : W2 × R) (h : List (W2 × R)) (f : W2 → R) (u : W2) :
    Act q (x :: h) f u = x.2 * Lop q x.1 f u + Act q h f u := by simp [Act]

theorem Act_append (q : R) (h1 h2 : List (W2 × R)) (f : W2 → R) (u : W2) :
    Act q (h1 ++ h2) f u = Act q h1 f u + Act q h2 f u := by simp [Act]

theorem Act_scale (q : R) (c : R) (h : List (W2 × R)) (f : W2 → R) (u : W2) :
    Act q (h.map (fun ud => (ud.1, c * ud.2))) f u = c * Act q h f u := by
  induction h with
  | nil => simp [Act]
  | cons x h ih => rw [List.map_cons, Act_cons, Act_cons, ih]; ring

theorem Lop_Act (q : R) (w : W2) (h : List (W2 × R)) (f : W2 → R) (u : W2) :
    Lop q w (Act q h f) u = (h.map (fun wc => wc.2 * Lop q w (Lop q wc.1 f) u)).sum := by
  induction h generalizing u with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    have : Act q [] f = fun _ => 0 := funext (Act_nil q f)
    rw [this, Lop_zero]
  | cons x h ih =>
    have : Act q (x :: h) f = fun v => (fun v => x.2 * Lop q x.1 f v) v + Act q h f v :=
      funext (Act_cons q x h f)
    rw [this, Lop_add, Lop_smul, ih]
    simp

theorem Ls_Act (q : R) {s : W2} (hs : s = s1W2 ∨ s = s0W2) (h : List (W2 × R)) (f : W2 → R)
    (u : W2) : Ls q s (Act q h f) u = Act q (mulS q s h) f u := by
  induction h generalizing u with
  | nil =>
    have : Act q [] f = fun _ => 0 := funext (Act_nil q f)
    rw [this, Ls_zero]; simp [mulS, Act]
  | cons x h ih =>
    have e1 : mulS q s (x :: h) = (if lenW2 (mulW2 s x.1) < lenW2 x.1 then
      [(x.1, x.2 * (q - 1)), (mulW2 s x.1, x.2 * q)] else [(mulW2 s x.1, x.2)]) ++ mulS q s h := by
      simp [mulS, List.flatMap_cons]
    have : Act q (x :: h) f = fun v => (fun v => x.2 * Lop q x.1 f v) v + Act q h f v :=
      funext (Act_cons q x h f)
    rw [this, Ls_add, Ls_smul, ih, e1, Act_append]
    congr 1
    split_ifs with hd
    · rw [Act_cons, Act_cons, Act_nil, Lop_down q hs x.1 f hd, Ls_quad q hs]
      rw [← Lop_down q hs x.1 f hd]; ring
    · have hu : lenW2 x.1 < lenW2 (mulW2 s x.1) := by
        rcases s_cases_len hs x.1 with h | h <;> omega
      rw [Act_cons, Act_nil, Lop_up q hs x.1 f hu]; ring

theorem rep (q : R) (w : W2) (h : List (W2 × R)) (f : W2 → R) (u : W2) :
    Lop q w (Act q h f) u = Act q (heckeMulBasis q w h) f u := by
  induction hn : lenW2 w using Nat.strong_induction_on generalizing w u h with
  | _ n ih =>
    rw [heckeMulBasis]
    by_cases h0 : lenW2 w = 0
    · rw [if_pos h0, Lop, if_pos h0]
      simp only [shiftF, Act, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [Function.comp]
      rw [Lop_shift q w h0]
    · rw [if_neg h0]
      split_ifs with h1 h2
      · rw [Lop_down q (Or.inl rfl) w _ h1]
        rw [Ls_congr q s1W2 _ _ (fun v => ih _ (by omega) _ _ v rfl), Ls_Act q (Or.inl rfl)]
        rfl
      · rw [Lop_down q (Or.inr rfl) w _ h2]
        rw [Ls_congr q s0W2 _ _ (fun v => ih _ (by omega) _ _ v rfl), Ls_Act q (Or.inr rfl)]
        rfl
      · exact absurd (exists_dec w h0) (by tauto)

theorem eval_scale (c : R) (l : List (W2 × R)) (u : W2) :
    heckeEval (l.map (fun ud => (ud.1, c * ud.2))) u = c * heckeEval l u := by
  induction l with
  | nil => simp [heckeEval]
  | cons x l ih => rw [List.map_cons, eval_cons', eval_cons', ih]; split_ifs <;> ring

theorem eval_mul (q : R) (h1 h2 : List (W2 × R)) (u : W2) :
    heckeEval (heckeMul q h1 h2) u = Act q h1 (heckeEval h2) u := by
  induction h1 with
  | nil => simp [heckeMul, heckeEval, Act]
  | cons x h1 ih =>
    have : heckeMul q (x :: h1) h2 =
        (heckeMulBasis q x.1 h2).map (fun ud => (ud.1, x.2 * ud.2)) ++ heckeMul q h1 h2 := by
      simp [heckeMul, List.flatMap_cons]
    rw [this, eval_append', ih, eval_scale, eval_mulBasis, Act_cons]

theorem Act_mul (q : R) (h1 h2 : List (W2 × R)) (f : W2 → R) (u : W2) :
    Act q (heckeMul q h1 h2) f u = Act q h1 (Act q h2 f) u := by
  induction h1 with
  | nil => simp [heckeMul, Act]
  | cons x h1 ih =>
    have : heckeMul q (x :: h1) h2 =
        (heckeMulBasis q x.1 h2).map (fun ud => (ud.1, x.2 * ud.2)) ++ heckeMul q h1 h2 := by
      simp [heckeMul, List.flatMap_cons]
    rw [this, Act_append, ih, Act_scale, ← rep, Act_cons]

/-- Indicator function. -/
def dl (v : W2) : W2 → R := fun u => if u = v then 1 else 0

theorem eval_single (v : W2) : heckeEval [(v, (1 : R))] = dl v := by
  funext u; simp [heckeEval, dl]

theorem Ls_dl_up (q : R) {s : W2} (hs : s = s1W2 ∨ s = s0W2) (y : W2)
    (hy : lenW2 y < lenW2 (mulW2 s y)) (u : W2) : Ls q s (dl y) u = dl (mulW2 s y) u := by
  simp only [Ls, dl]
  by_cases h1 : u = y
  · subst h1
    have : ¬ lenW2 (mulW2 s u) < lenW2 u := by omega
    have h2 : mulW2 s u ≠ u := s_cases_ne hs u
    have h3 : u ≠ mulW2 s u := fun h => h2 h.symm
    simp [this, h3, h2]
  · by_cases h2 : mulW2 s u = y
    · have hu : u = mulW2 s y := by rw [← h2, s_cases_inv hs]
      subst hu
      rw [s_cases_inv hs]
      have hne := s_cases_ne hs y
      have h3 : ¬ lenW2 y < lenW2 (mulW2 s y) → False := fun h => h hy
      have h4 : ¬ lenW2 (mulW2 s y) < lenW2 y := by omega
      simp [hne, h4]
    · have hu : u ≠ mulW2 s y := fun h => h2 (by rw [h, s_cases_inv hs])
      simp [h1, h2, hu]

theorem len_mul_s_ge (s x : W2) (hs : s = s1W2 ∨ s = s0W2) :
    lenW2 x ≤ lenW2 (mulW2 s x) + 1 := by
  rcases s_cases_len hs x with h | h <;> omega

theorem ladd (q : R) (w v : W2) (h : lenW2 (mulW2 w v) = lenW2 w + lenW2 v) :
    Lop q w (dl v) = dl (mulW2 w v) := by
  induction hn : lenW2 w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    funext u
    by_cases h0 : lenW2 w = 0
    · rw [Lop_len0 q w _ h0]
      simp only [shiftF, dl]
      by_cases hh : mulW2 (invW2 w) u = v
      · have : u = mulW2 w v := by rw [← hh, mul_inv']
        rw [if_pos hh, if_pos this]
      · have : u ≠ mulW2 w v := fun h => hh (by rw [h, inv_mul'])
        simp [hh, this]
    · rcases exists_dec w h0 with hd | hd
      · have hs : s1W2 = s1W2 ∨ s1W2 = s0W2 := Or.inl rfl
        have e1 : lenW2 (mulW2 (mulW2 s1W2 w) v) = lenW2 (mulW2 s1W2 w) + lenW2 v := by
          have a1 := len_mul_le (mulW2 s1W2 w) v
          have a2 := len_mul_s_ge s1W2 (mulW2 w v) hs
          rw [← mul_assoc'] at a2
          rcases len_s1 w with h' | h' <;> omega
        rw [Lop_down q hs w _ hd, ih _ (by omega) _ e1 rfl, mul_assoc']
        rw [Ls_dl_up q hs _ ?_ u, s1_s1]
        rw [s1_s1, h]
        have a1 := len_mul_le (mulW2 s1W2 w) v
        rw [mul_assoc'] at a1
        omega
      · have hs : s0W2 = s1W2 ∨ s0W2 = s0W2 := Or.inr rfl
        have e1 : lenW2 (mulW2 (mulW2 s0W2 w) v) = lenW2 (mulW2 s0W2 w) + lenW2 v := by
          have a1 := len_mul_le (mulW2 s0W2 w) v
          have a2 := len_mul_s_ge s0W2 (mulW2 w v) hs
          rw [← mul_assoc'] at a2
          rcases len_s0 w with h' | h' <;> omega
        rw [Lop_down q hs w _ hd, ih _ (by omega) _ e1 rfl, mul_assoc']
        rw [Ls_dl_up q hs _ ?_ u, s0_s0]
        rw [s0_s0, h]
        have a1 := len_mul_le (mulW2 s0W2 w) v
        rw [mul_assoc'] at a1
        omega

theorem len_one : lenW2 (piW2 0 0) = 0 := by simp [lenW2, piW2]

theorem Lop_one (q : R) (f : W2 → R) : Lop q (piW2 0 0) f = f := by
  rw [Lop_len0 q _ _ len_one]
  funext u; simp only [shiftF]
  congr 1
  rcases u with ⟨_ | _, c, d⟩ <;> simp [mulW2, invW2, piW2]

theorem eval_eq_Act (q : R) (h : List (W2 × R)) (u : W2) :
    heckeEval h u = Act q h (dl (piW2 0 0)) u := by
  induction h with
  | nil => simp [heckeEval, Act]
  | cons x h ih =>
    rw [eval_cons', Act_cons, ih, ladd q x.1 (piW2 0 0) (by rw [mul_one', len_one]; simp),
      mul_one']
    simp only [dl]
    split_ifs <;> ring

theorem Act_eq_sum (q : R) (h : List (W2 × R)) (S : Finset W2) (hS : ∀ p ∈ h, p.1 ∈ S)
    (f : W2 → R) (u : W2) : Act q h f u = ∑ x ∈ S, heckeEval h x * Lop q x f u := by
  induction h with
  | nil => simp [Act, heckeEval]
  | cons p h ih =>
    rw [Act_cons, ih (fun p' hp' => hS p' (List.mem_cons_of_mem _ hp'))]
    simp only [eval_cons', add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro b _ hb; simp [hb]
    · intro hp; exact absurd (hS p (List.mem_cons_self ..)) hp

theorem Act_congr (q : R) (h h' : List (W2 × R)) (he : heckeEval h = heckeEval h')
    (f : W2 → R) : Act q h f = Act q h' f := by
  classical
  funext u
  let S : Finset W2 := (h.map Prod.fst).toFinset ∪ (h'.map Prod.fst).toFinset
  rw [Act_eq_sum q h S (fun p hp => by simp [S]; left; exact ⟨p.2, hp⟩) f u,
    Act_eq_sum q h' S (fun p hp => by simp [S]; right; exact ⟨p.2, hp⟩) f u, he]

theorem Act_single (q : R) (w : W2) (f : W2 → R) (u : W2) :
    Act q [(w, 1)] f u = Lop q w f u := by simp [Act]

theorem Lop_comp (q : R) (x y : W2) (h : lenW2 (mulW2 x y) = lenW2 x + lenW2 y) (f : W2 → R)
    (u : W2) : Lop q (mulW2 x y) f u = Lop q x (Lop q y f) u := by
  have e : heckeEval (heckeMul q [(x, (1 : R))] [(y, 1)]) = heckeEval [(mulW2 x y, (1 : R))] := by
    funext v
    rw [eval_mul, Act_single, eval_single, eval_single, ladd q x y h]
  have := congrFun (Act_congr q _ _ e f) u
  rw [Act_mul, Act_single, Act_single] at this
  have e2 : Act q [(y, 1)] f = Lop q y f := funext (Act_single q y f)
  rw [e2] at this
  exact this.symm

theorem eval_mul_single (q : R) (w : W2) (h2 : List (W2 × R)) (u : W2) :
    heckeEval (heckeMul q [(w, 1)] h2) u = Lop q w (heckeEval h2) u := by
  rw [eval_mul, Act_single]

theorem part1e (q : R) (w1 w2 : W2) (h : lenW2 (mulW2 w1 w2) = lenW2 w1 + lenW2 w2) :
    heckeEval (heckeMul q [(w1, 1)] [(w2, 1)]) = heckeEval [(mulW2 w1 w2, (1 : R))] := by
  funext u
  rw [eval_mul_single, eval_single, ladd q _ _ h, eval_single]

theorem Ls_dl_down (q : R) {s : W2} (hs : s = s1W2 ∨ s = s0W2) (y : W2)
    (hy : lenW2 (mulW2 s y) < lenW2 y) (u : W2) :
    Ls q s (dl y) u = (q - 1) * dl y u + q * dl (mulW2 s y) u := by
  have h1 : Ls q s (dl y) = Ls q s (Ls q s (dl (mulW2 s y))) := by
    congr 1
    funext v
    rw [Ls_dl_up q hs _ (by rw [s_cases_inv hs]; exact hy), s_cases_inv hs]
  rw [h1, Ls_quad q hs]
  rw [Ls_dl_up q hs _ (by rw [s_cases_inv hs]; exact hy), s_cases_inv hs]

theorem ss_one {s : W2} (hs : s = s1W2 ∨ s = s0W2) : mulW2 s s = piW2 0 0 := by
  rcases hs with rfl | rfl <;> rfl

theorem len_s {s : W2} (hs : s = s1W2 ∨ s = s0W2) : lenW2 s = 1 := by
  rcases hs with rfl | rfl <;> rfl

theorem Lop_s (q : R) {s : W2} (hs : s = s1W2 ∨ s = s0W2) (f : W2 → R) : Lop q s f = Ls q s f := by
  rw [Lop_down q hs s f (by rw [ss_one hs, len_s hs, len_one]; omega), ss_one hs, Lop_one]

theorem part1quad (q : R) {s : W2} (hs : s = s1W2 ∨ s = s0W2) :
    heckeEval (heckeMul q [(s, 1)] [(s, 1)]) = heckeEval [(s, q - 1), (piW2 0 0, q)] := by
  funext u
  rw [eval_mul_single, eval_single, Lop_s q hs,
    Ls_dl_down q hs s (by rw [ss_one hs, len_s hs, len_one]; omega), ss_one hs]
  simp only [heckeEval, dl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  split_ifs <;> ring

theorem part1conj (q : R) (a b c : W2) (h1 : lenW2 (mulW2 b c) = lenW2 b + lenW2 c)
    (h2 : lenW2 (mulW2 a (mulW2 b c)) = lenW2 a + lenW2 (mulW2 b c)) :
    heckeEval (heckeMul q (heckeMul q [(a, 1)] [(b, 1)]) [(c, 1)]) =
      heckeEval [(mulW2 a (mulW2 b c), (1 : R))] := by
  funext u
  rw [eval_mul, Act_mul, Act_single]
  have : Act q [(b, 1)] (heckeEval [(c, (1 : R))]) = dl (mulW2 b c) := by
    funext v; rw [Act_single, eval_single, ladd q _ _ h1]
  rw [this, ladd q _ _ h2, eval_single]

theorem part1 (R : Type) [CommRing R] (q : R) :
      (heckeEval (heckeMul q [(s1W2, 1)] [(s1W2, 1)]) =
        heckeEval [(s1W2, q - 1), (piW2 0 0, q)]) ∧
      (heckeEval (heckeMul q [(s0W2, 1)] [(s0W2, 1)]) =
        heckeEval [(s0W2, q - 1), (piW2 0 0, q)]) ∧
      (heckeEval (heckeMul q (heckeMul q [(omW2, 1)] [(s1W2, 1)]) [(omInvW2, 1)]) =
        heckeEval [(s0W2, 1)]) ∧
      (heckeEval (heckeMul q (heckeMul q [(omW2, 1)] [(s0W2, 1)]) [(omInvW2, 1)]) =
        heckeEval [(s1W2, 1)]) ∧
      (∀ (w1 w2 : W2), lenW2 (mulW2 w1 w2) = lenW2 w1 + lenW2 w2 →
        heckeEval (heckeMul q [(w1, 1)] [(w2, 1)]) = heckeEval [(mulW2 w1 w2, 1)]) := by
  refine ⟨part1quad q (Or.inl rfl), part1quad q (Or.inr rfl), ?_, ?_, fun w1 w2 h => part1e q w1 w2 h⟩
  · have := part1conj q omW2 s1W2 omInvW2 (by rfl) (by rfl)
    rw [this]; rfl
  · have := part1conj q omW2 s0W2 omInvW2 (by rfl) (by rfl)
    rw [this]; rfl

/-- The inverse of `T_s` as a list. -/
def Yl (q qInv : R) (s : W2) : List (W2 × R) := [(s, qInv), (piW2 0 0, -(qInv * (q - 1)))]

theorem Act_Y (q qInv : R) {s : W2} (hs : s = s1W2 ∨ s = s0W2) (f : W2 → R) :
    Act q (Yl q qInv s) f = fun v => qInv * Ls q s f v + (-(qInv * (q - 1))) * f v := by
  funext v
  simp only [Yl, Act_cons, Act_nil, Lop_s q hs, Lop_one]
  ring

theorem YL (q qInv : R) (hq : q * qInv = 1) {s : W2} (hs : s = s1W2 ∨ s = s0W2) (f : W2 → R)
    (u : W2) : Ls q s (Act q (Yl q qInv s) f) u = f u := by
  rw [Act_Y q qInv hs, Ls_add, Ls_smul, Ls_smul, Ls_quad q hs]
  linear_combination f u * hq

theorem YR (q qInv : R) (hq : q * qInv = 1) {s : W2} (hs : s = s1W2 ∨ s = s0W2) (g : W2 → R)
    (u : W2) : Act q (Yl q qInv s) (Ls q s g) u = g u := by
  rw [Act_Y q qInv hs]
  simp only
  rw [Ls_quad q hs]
  linear_combination g u * hq

theorem inv_len0 (q qInv : R) (w : W2) (h0 : lenW2 w = 0) :
    invBasis q qInv w = [(invW2 w, 1)] := by
  rw [invBasis, if_pos h0]

theorem inv_s1 (q qInv : R) (w : W2) (h0 : lenW2 w ≠ 0)
    (h1 : lenW2 (mulW2 s1W2 w) < lenW2 w) :
    invBasis q qInv w = heckeMul q (invBasis q qInv (mulW2 s1W2 w)) (Yl q qInv s1W2) := by
  rw [invBasis, if_neg h0, dif_pos h1]; rfl

theorem inv_s0 (q qInv : R) (w : W2) (h0 : lenW2 w ≠ 0)
    (h2 : lenW2 (mulW2 s0W2 w) < lenW2 w) :
    invBasis q qInv w = heckeMul q (invBasis q qInv (mulW2 s0W2 w)) (Yl q qInv s0W2) := by
  have h1 : ¬ lenW2 (mulW2 s1W2 w) < lenW2 w := fun h => not_both w ⟨h, h2⟩
  rw [invBasis, if_neg h0, dif_neg h1, dif_pos h2]; rfl

theorem Act_congr_f (q : R) (h : List (W2 × R)) (f g : W2 → R) (hfg : ∀ v, f v = g v) (u : W2) :
    Act q h f u = Act q h g u := by
  rw [funext hfg]

theorem Lop_congr_f (q : R) (w : W2) (f g : W2 → R) (hfg : ∀ v, f v = g v) (u : W2) :
    Lop q w f u = Lop q w g u := by
  rw [funext hfg]

theorem inv_ops (q qInv : R) (hq : q * qInv = 1) (w : W2) :
    (∀ f u, Lop q w (Act q (invBasis q qInv w) f) u = f u) ∧
    (∀ f u, Act q (invBasis q qInv w) (Lop q w f) u = f u) := by
  induction hn : lenW2 w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases h0 : lenW2 w = 0
    · rw [inv_len0 q qInv w h0]
      have hi : lenW2 (invW2 w) = 0 := by rw [len_inv]; exact h0
      constructor
      · intro f u
        rw [Lop_len0 q w _ h0]
        simp only [shiftF, Act_single, Lop_len0 q _ _ hi, inv_inv', mul_inv']
      · intro f u
        rw [Act_single, Lop_len0 q _ _ hi, Lop_len0 q w _ h0]
        simp only [shiftF, inv_inv', inv_mul']
    · rcases exists_dec w h0 with hd | hd
      · have hs : s1W2 = s1W2 ∨ s1W2 = s0W2 := Or.inl rfl
        obtain ⟨ih1, ih2⟩ := ih _ (by omega) (mulW2 s1W2 w) rfl
        rw [inv_s1 q qInv w h0 hd]
        constructor
        · intro f u
          rw [Lop_down q hs w _ hd]
          have : ∀ v, Lop q (mulW2 s1W2 w) (Act q (heckeMul q (invBasis q qInv (mulW2 s1W2 w))
              (Yl q qInv s1W2)) f) v = Act q (Yl q qInv s1W2) f v := by
            intro v
            rw [Lop_congr_f q _ _ _ (fun x => Act_mul q _ _ f x)]
            exact ih1 _ v
          rw [Ls_congr q s1W2 _ _ this, YL q qInv hq hs]
        · intro f u
          rw [Act_mul, Lop_down q hs w _ hd,
            Act_congr_f q _ _ (Lop q (mulW2 s1W2 w) f) (fun v => YR q qInv hq hs _ v)]
          exact ih2 f u
      · have hs : s0W2 = s1W2 ∨ s0W2 = s0W2 := Or.inr rfl
        obtain ⟨ih1, ih2⟩ := ih _ (by omega) (mulW2 s0W2 w) rfl
        rw [inv_s0 q qInv w h0 hd]
        constructor
        · intro f u
          rw [Lop_down q hs w _ hd]
          have : ∀ v, Lop q (mulW2 s0W2 w) (Act q (heckeMul q (invBasis q qInv (mulW2 s0W2 w))
              (Yl q qInv s0W2)) f) v = Act q (Yl q qInv s0W2) f v := by
            intro v
            rw [Lop_congr_f q _ _ _ (fun x => Act_mul q _ _ f x)]
            exact ih1 _ v
          rw [Ls_congr q s0W2 _ _ this, YL q qInv hq hs]
        · intro f u
          rw [Act_mul, Lop_down q hs w _ hd,
            Act_congr_f q _ _ (Lop q (mulW2 s0W2 w) f) (fun v => YR q qInv hq hs _ v)]
          exact ih2 f u

theorem part2a (q qInv : R) (hq : q * qInv = 1) (w : W2) :
    heckeEval (heckeMul q [(w, 1)] (invBasis q qInv w)) = heckeEval [(piW2 0 0, (1 : R))] ∧
    heckeEval (heckeMul q (invBasis q qInv w) [(w, 1)]) = heckeEval [(piW2 0 0, (1 : R))] := by
  obtain ⟨h1, h2⟩ := inv_ops q qInv hq w
  constructor
  · funext u
    rw [eval_mul_single, Lop_congr_f q w _ _ (fun v => eval_eq_Act q _ v), h1, eval_single]
  · funext u
    rw [eval_mul, eval_single]
    have : dl w = Lop q w (dl (piW2 0 0)) := by
      rw [ladd q w _ (by rw [mul_one', len_one]; rfl), mul_one']
    rw [this, h2, eval_single]

theorem det_s {s : W2} (hs : s = s1W2 ∨ s = s0W2) (x : W2) : detValW2 (mulW2 s x) = detValW2 x := by
  rcases hs with rfl | rfl <;> rw [det_mul] <;> simp [detValW2, s1W2, s0W2]

theorem keys_mulS (q : R) {s : W2} (hs : s = s1W2 ∨ s = s0W2) (l : List (W2 × R)) (p : W2 × R)
    (hp : p ∈ mulS q s l) : ∃ e ∈ l, (p.1 = e.1 ∨ p.1 = mulW2 s e.1) := by
  simp only [mulS, List.mem_flatMap] at hp
  obtain ⟨e, he, hp⟩ := hp
  refine ⟨e, he, ?_⟩
  split_ifs at hp
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · left; rfl
    · right; rfl
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    subst hp; right; rfl

theorem keys_mulBasis (q : R) (x : W2) (h : List (W2 × R)) (p : W2 × R)
    (hp : p ∈ heckeMulBasis q x h) :
    ∃ p' ∈ h, lenW2 p.1 ≤ lenW2 x + lenW2 p'.1 ∧ detValW2 p.1 = detValW2 x + detValW2 p'.1 := by
  induction hn : lenW2 x using Nat.strong_induction_on generalizing x p with
  | _ n ih =>
    rw [heckeMulBasis] at hp
    split_ifs at hp with h0 h1 h2
    · simp only [List.mem_map] at hp
      obtain ⟨p', hp', rfl⟩ := hp
      exact ⟨p', hp', by rw [← hn]; exact len_mul_le _ _, det_mul _ _⟩
    · have hs : s1W2 = s1W2 ∨ s1W2 = s0W2 := Or.inl rfl
      rw [mulS1_eq] at hp
      obtain ⟨e, he, hpe⟩ := keys_mulS q hs _ p hp
      obtain ⟨p', hp', hl, hd⟩ := ih _ (by omega) _ e he rfl
      refine ⟨p', hp', ?_, ?_⟩
      · rcases hpe with h | h <;> rw [h]
        · omega
        · have := len_mul_s_ge s1W2 (mulW2 s1W2 e.1) hs
          rw [s1_s1] at this
          rcases len_s1 e.1 with h' | h' <;> omega
      · rcases hpe with h | h
        · rw [h, hd, det_s hs]
        · rw [h, det_s hs, hd, det_s hs]
    · have hs : s0W2 = s1W2 ∨ s0W2 = s0W2 := Or.inr rfl
      rw [mulS0_eq] at hp
      obtain ⟨e, he, hpe⟩ := keys_mulS q hs _ p hp
      obtain ⟨p', hp', hl, hd⟩ := ih _ (by omega) _ e he rfl
      refine ⟨p', hp', ?_, ?_⟩
      · rcases hpe with h | h <;> rw [h]
        · omega
        · rcases len_s0 e.1 with h' | h' <;> omega
      · rcases hpe with h | h
        · rw [h, hd, det_s hs]
        · rw [h, det_s hs, hd, det_s hs]
    · exact absurd (exists_dec x h0) (by tauto)

theorem keys_mul (q : R) (h1 h2 : List (W2 × R)) (p : W2 × R) (hp : p ∈ heckeMul q h1 h2) :
    ∃ a ∈ h1, ∃ b ∈ h2, lenW2 p.1 ≤ lenW2 a.1 + lenW2 b.1 ∧
      detValW2 p.1 = detValW2 a.1 + detValW2 b.1 := by
  simp only [heckeMul, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨a, ha, p0, hp0, rfl⟩ := hp
  obtain ⟨b, hb, hl, hd⟩ := keys_mulBasis q a.1 h2 p0 hp0
  exact ⟨a, ha, b, hb, hl, hd⟩

theorem keys_inv (q qInv : R) (w : W2) (p : W2 × R) (hp : p ∈ invBasis q qInv w) :
    lenW2 p.1 ≤ lenW2 w ∧ detValW2 p.1 = -detValW2 w := by
  induction hn : lenW2 w using Nat.strong_induction_on generalizing w p with
  | _ n ih =>
    by_cases h0 : lenW2 w = 0
    · rw [inv_len0 q qInv w h0] at hp
      simp at hp; subst hp
      exact ⟨by rw [len_inv]; omega, det_inv w⟩
    · rcases exists_dec w h0 with hd | hd
      · rw [inv_s1 q qInv w h0 hd] at hp
        obtain ⟨a, ha, b, hb, hl, hdt⟩ := keys_mul q _ _ p hp
        obtain ⟨ia, ib⟩ := ih _ (by omega) _ a ha rfl
        simp only [Yl, List.mem_cons, List.mem_nil_iff, or_false] at hb
        rw [det_s (Or.inl rfl)] at ib
        have hl1 := len_s1 w
        rcases hb with rfl | rfl
        · have e1 : lenW2 s1W2 = 1 := rfl
          have e2 : detValW2 s1W2 = 0 := rfl
          simp only [e1, e2] at hl hdt
          constructor <;> omega
        · have e1 : lenW2 (piW2 0 0) = 0 := rfl
          have e2 : detValW2 (piW2 0 0) = 0 := rfl
          simp only [e1, e2] at hl hdt
          constructor <;> omega
      · rw [inv_s0 q qInv w h0 hd] at hp
        obtain ⟨a, ha, b, hb, hl, hdt⟩ := keys_mul q _ _ p hp
        obtain ⟨ia, ib⟩ := ih _ (by omega) _ a ha rfl
        simp only [Yl, List.mem_cons, List.mem_nil_iff, or_false] at hb
        rw [det_s (Or.inr rfl)] at ib
        have hl1 := len_s0 w
        rcases hb with rfl | rfl
        · have e1 : lenW2 s0W2 = 1 := rfl
          have e2 : detValW2 s0W2 = 0 := rfl
          simp only [e1, e2] at hl hdt
          constructor <;> omega
        · have e1 : lenW2 (piW2 0 0) = 0 := rfl
          have e2 : detValW2 (piW2 0 0) = 0 := rfl
          simp only [e1, e2] at hl hdt
          constructor <;> omega

theorem eval_ne_key (h : List (W2 × R)) (u : W2) (hu : heckeEval h u ≠ 0) : ∃ p ∈ h, p.1 = u := by
  induction h with
  | nil => simp [heckeEval] at hu
  | cons x h ih =>
    rw [eval_cons'] at hu
    by_cases hx : u = x.1
    · exact ⟨x, List.mem_cons_self .., hx.symm⟩
    · rw [if_neg hx, zero_add] at hu
      obtain ⟨p, hp, e⟩ := ih hu
      exact ⟨p, List.mem_cons_of_mem _ hp, e⟩

theorem part2b (q qInv : R) (w u : W2) (h : heckeEval (invBasis q qInv w) u ≠ 0) :
    lenW2 u ≤ lenW2 w ∧ detValW2 u = -detValW2 w := by
  obtain ⟨p, hp, rfl⟩ := eval_ne_key _ u h
  exact keys_inv q qInv w p hp

theorem len_rs {s : W2} (hs : s = s1W2 ∨ s = s0W2) (x : W2) :
    lenW2 (mulW2 x s) = lenW2 x + 1 ∨ lenW2 x = lenW2 (mulW2 x s) + 1 := by
  rcases hs with rfl | rfl <;> rcases x with ⟨_ | _, c, d⟩ <;>
    simp [lenW2, mulW2, s1W2, s0W2] <;> omega

theorem inv_s {s : W2} (hs : s = s1W2 ∨ s = s0W2) : invW2 s = s := by
  rcases hs with rfl | rfl <;> rfl

theorem eval_Y (q qInv : R) (s : W2) :
    heckeEval (Yl q qInv s) = fun v => qInv * dl s v + (-(qInv * (q - 1))) * dl (piW2 0 0) v := by
  funext v; simp only [Yl, heckeEval, dl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  split_ifs <;> ring

theorem dl_ne (x y : W2) (h : lenW2 x ≠ lenW2 y) : dl (R := R) x y = 0 := by
  simp only [dl]; rw [if_neg]; intro e; exact h (by rw [e])

theorem lead_step (q qInv : R) {s : W2} (hs : s = s1W2 ∨ s = s0W2) (w : W2)
    (hd : lenW2 (mulW2 s w) < lenW2 w) (X : List (W2 × R))
    (ihX : heckeEval X (invW2 (mulW2 s w)) = qInv ^ lenW2 (mulW2 s w))
    (hkeys : ∀ p ∈ X, lenW2 p.1 ≤ lenW2 (mulW2 s w)) :
    heckeEval (heckeMul q X (Yl q qInv s)) (invW2 w) = qInv ^ lenW2 w := by
  classical
  have hlw : lenW2 w = lenW2 (mulW2 s w) + 1 := by rcases s_cases_len hs w with h | h <;> omega
  set z := invW2 (mulW2 s w) with hz
  have hzs : mulW2 z s = invW2 w := by
    rw [hz, inv_mulW2, mul_assoc', inv_s hs, ss_one hs, mul_one']
  have hlz : lenW2 z = lenW2 (mulW2 s w) := len_inv _
  have hliw : lenW2 (invW2 w) = lenW2 w := len_inv w
  rw [eval_mul]
  set S : Finset W2 := (X.map Prod.fst).toFinset ∪ {z}
  rw [Act_eq_sum q X S (fun p hp => by
    simp only [S, Finset.mem_union, List.mem_toFinset, List.mem_map]; left; exact ⟨p, hp, rfl⟩),
    eval_Y]
  have hY : ∀ b, Lop q b (fun v => qInv * dl s v + (-(qInv * (q - 1))) * dl (piW2 0 0) v) (invW2 w)
      = qInv * Lop q b (dl s) (invW2 w) + (-(qInv * (q - 1))) * dl b (invW2 w) := by
    intro b
    rw [Lop_add, Lop_smul, Lop_smul, ladd q b (piW2 0 0) (by rw [mul_one', len_one]; rfl), mul_one']
  rw [Finset.sum_eq_single z]
  · rw [hY, ihX, ladd q z s (by rw [hzs, hliw, hlz, len_s hs]; omega), hzs,
      dl_ne z (invW2 w) (by rw [hlz, hliw]; omega)]
    simp only [dl, if_pos rfl]
    rw [hlw, pow_succ]; simp
  · intro b _ hb
    by_cases hX : heckeEval X b = 0
    · rw [hX, zero_mul]
    · obtain ⟨p, hp, hpb⟩ := eval_ne_key X b hX
      have hlb : lenW2 b ≤ lenW2 (mulW2 s w) := hpb ▸ hkeys p hp
      rw [hY, dl_ne b (invW2 w) (by omega)]
      rcases len_rs hs b with hr | hr
      · have hbz : mulW2 b s ≠ invW2 w := by
          intro e
          apply hb
          have : b = mulW2 (mulW2 b s) s := by rw [mul_assoc', ss_one hs, mul_one']
          rw [this, e, ← hzs, mul_assoc', ss_one hs, mul_one']
        rw [ladd q b s (by rw [hr, len_s hs])]
        simp only [dl]; rw [if_neg (fun e => hbz e.symm)]; ring
      · have hbb : mulW2 (mulW2 b s) s = b := by rw [mul_assoc', ss_one hs, mul_one']
        have hl' : lenW2 (mulW2 (mulW2 b s) s) = lenW2 (mulW2 b s) + lenW2 s := by
          rw [hbb, len_s hs]; omega
        have e1 : Lop q b (dl s) (invW2 w) = Lop q (mulW2 b s) (Lop q s (dl s)) (invW2 w) := by
          rw [← Lop_comp q (mulW2 b s) s hl', hbb]
        have e2 : Lop q s (dl s) = fun v => (q - 1) * dl s v + q * dl (piW2 0 0) v := by
          funext v
          rw [Lop_s q hs, Ls_dl_down q hs s (by rw [ss_one hs, len_one, len_s hs]; omega), ss_one hs]
        rw [e1, e2, Lop_add, Lop_smul, Lop_smul, ladd q (mulW2 b s) s hl', hbb,
          ladd q (mulW2 b s) (piW2 0 0) (by rw [mul_one', len_one]; rfl), mul_one',
          dl_ne b (invW2 w) (by omega), dl_ne (mulW2 b s) (invW2 w) (by omega)]
        ring
  · intro hz'; exact absurd (by simp [S]) hz'

theorem part2c (q qInv : R) (w : W2) :
    heckeEval (invBasis q qInv w) (invW2 w) = qInv ^ lenW2 w := by
  induction hn : lenW2 w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases h0 : lenW2 w = 0
    · rw [inv_len0 q qInv w h0, ← hn, h0]
      simp [heckeEval]
    · rw [← hn]
      rcases exists_dec w h0 with hd | hd
      · rw [inv_s1 q qInv w h0 hd]
        exact lead_step q qInv (Or.inl rfl) w hd _ (ih _ (by omega) _ rfl)
          (fun p hp => (keys_inv q qInv _ p hp).1)
      · rw [inv_s0 q qInv w h0 hd]
        exact lead_step q qInv (Or.inr rfl) w hd _ (ih _ (by omega) _ rfl)
          (fun p hp => (keys_inv q qInv _ p hp).1)

theorem pi_mul (a b c d : ℤ) : mulW2 (piW2 a b) (piW2 c d) = piW2 (a + c) (b + d) := rfl

theorem len_pi_add (a1 b1 a2 b2 : ℤ) (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) :
    lenW2 (mulW2 (piW2 a1 b1) (piW2 a2 b2)) = lenW2 (piW2 a1 b1) + lenW2 (piW2 a2 b2) := by
  rw [pi_mul]; simp only [lenW2, piW2]; omega

theorem P_comm (q : R) (a1 b1 a2 b2 : ℤ) (h1 : b1 ≤ a1) (h2 : b2 ≤ a2) (f : W2 → R) (u : W2) :
    Lop q (piW2 a1 b1) (Lop q (piW2 a2 b2) f) u = Lop q (piW2 (a1 + a2) (b1 + b2)) f u := by
  rw [← Lop_comp q _ _ (len_pi_add a1 b1 a2 b2 h1 h2), pi_mul]

theorem PQ_comm (q qInv : R) (hq : q * qInv = 1) (a b c d : ℤ) (h1 : b ≤ a) (h2 : d ≤ c)
    (g : W2 → R) (u : W2) :
    Lop q (piW2 a b) (Act q (invBasis q qInv (piW2 c d)) g) u =
      Act q (invBasis q qInv (piW2 c d)) (Lop q (piW2 a b) g) u := by
  obtain ⟨i1, i2⟩ := inv_ops q qInv hq (piW2 c d)
  rw [← i2 (Lop q (piW2 a b) (Act q (invBasis q qInv (piW2 c d)) g)) u]
  apply Act_congr_f
  intro v
  rw [P_comm q c d a b h2 h1, show c + a = a + c by ring, show d + b = b + d by ring,
    ← P_comm q a b c d h1 h2]
  exact Lop_congr_f q _ _ _ (fun x => i1 g x) v

theorem part3b (q qInv : R) (hq : q * qInv = 1) (a1 b1 c1 d1 a2 b2 c2 d2 : ℤ)
    (h1 : b1 ≤ a1) (h2 : d1 ≤ c1) (h3 : b2 ≤ a2) (h4 : d2 ≤ c2)
    (e1 : a1 - c1 = a2 - c2) (e2 : b1 - d1 = b2 - d2) (g : W2 → R) (u : W2) :
    Lop q (piW2 a1 b1) (Act q (invBasis q qInv (piW2 c1 d1)) g) u =
      Lop q (piW2 a2 b2) (Act q (invBasis q qInv (piW2 c2 d2)) g) u := by
  obtain ⟨j1, j2⟩ := inv_ops q qInv hq (piW2 c2 d2)
  obtain ⟨k1, k2⟩ := inv_ops q qInv hq (piW2 c1 d1)
  -- LHS = Q2 (P_a2 g)
  have L : Lop q (piW2 a1 b1) (Act q (invBasis q qInv (piW2 c1 d1)) g) u =
      Act q (invBasis q qInv (piW2 c2 d2)) (Lop q (piW2 a2 b2) g) u := by
    rw [← j2 (Lop q (piW2 a1 b1) (Act q (invBasis q qInv (piW2 c1 d1)) g)) u]
    apply Act_congr_f
    intro v
    rw [P_comm q c2 d2 a1 b1 h4 h1, show c2 + a1 = a2 + c1 by omega,
      show d2 + b1 = b2 + d1 by omega, ← P_comm q a2 b2 c1 d1 h3 h2]
    exact Lop_congr_f q _ _ _ (fun x => k1 g x) v
  rw [L, PQ_comm q qInv hq a2 b2 c2 d2 h3 h4]

theorem QQ (q qInv : R) (hq : q * qInv = 1) (c1 d1 c2 d2 : ℤ) (h2 : d1 ≤ c1) (h4 : d2 ≤ c2)
    (g : W2 → R) (u : W2) :
    Act q (invBasis q qInv (piW2 c1 d1)) (Act q (invBasis q qInv (piW2 c2 d2)) g) u =
      Act q (invBasis q qInv (piW2 (c1 + c2) (d1 + d2))) g u := by
  obtain ⟨j1, j2⟩ := inv_ops q qInv hq (piW2 c2 d2)
  obtain ⟨k1, k2⟩ := inv_ops q qInv hq (piW2 c1 d1)
  obtain ⟨m1, m2⟩ := inv_ops q qInv hq (piW2 (c1 + c2) (d1 + d2))
  rw [← m2 (Act q (invBasis q qInv (piW2 c1 d1)) (Act q (invBasis q qInv (piW2 c2 d2)) g)) u]
  apply Act_congr_f
  intro v
  rw [show c1 + c2 = c2 + c1 by ring, show d1 + d2 = d2 + d1 by ring,
    ← P_comm q c2 d2 c1 d1 h4 h2]
  rw [Lop_congr_f q _ _ _ (fun x => k1 _ x)]
  exact j1 g v

theorem part3c (q qInv : R) (hq : q * qInv = 1) (a1 b1 c1 d1 a2 b2 c2 d2 : ℤ)
    (h1 : b1 ≤ a1) (h2 : d1 ≤ c1) (h3 : b2 ≤ a2) (h4 : d2 ≤ c2) :
    heckeEval
      (heckeMul q
        (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1)))
        (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2)))) =
      heckeEval
        (heckeMul q [(piW2 (a1 + a2) (b1 + b2), 1)]
          (invBasis q qInv (piW2 (c1 + c2) (d1 + d2)))) := by
  funext u
  set g : W2 → R := dl (piW2 0 0)
  rw [eval_mul, Act_mul, Act_single, eval_mul_single]
  have eR : ∀ v, heckeEval (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2))) v =
      Lop q (piW2 a2 b2) (Act q (invBasis q qInv (piW2 c2 d2)) g) v := by
    intro v
    rw [eval_mul_single]
    exact Lop_congr_f q _ _ _ (fun x => eval_eq_Act q _ x) v
  rw [Lop_congr_f q _ _ _ (fun x => Act_congr_f q _ _ _ eR x)]
  rw [Lop_congr_f q _ _ _ (fun x => (PQ_comm q qInv hq a2 b2 c1 d1 h3 h2 _ x).symm)]
  rw [P_comm q a1 b1 a2 b2 h1 h3]
  rw [Lop_congr_f q _ _ _ (fun x => QQ q qInv hq c1 d1 c2 d2 h2 h4 g x)]
  exact (Lop_congr_f q _ _ _ (fun x => eval_eq_Act q _ x) u).symm

theorem part3 (R : Type) [CommRing R] (q qInv : R) (hq : q * qInv = 1) :
      (∀ (a1 b1 a2 b2 : Int), b1 ≤ a1 → b2 ≤ a2 →
        heckeEval (heckeMul q [(piW2 a1 b1, 1)] [(piW2 a2 b2, 1)]) =
          heckeEval [(piW2 (a1 + a2) (b1 + b2), 1)]) ∧
      (∀ (a1 b1 c1 d1 a2 b2 c2 d2 : Int),
        b1 ≤ a1 → d1 ≤ c1 → b2 ≤ a2 → d2 ≤ c2 →
        a1 - c1 = a2 - c2 → b1 - d1 = b2 - d2 →
        heckeEval (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1))) =
          heckeEval (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2)))) ∧
      (∀ (a1 b1 c1 d1 a2 b2 c2 d2 : Int),
        b1 ≤ a1 → d1 ≤ c1 → b2 ≤ a2 → d2 ≤ c2 →
        heckeEval
          (heckeMul q
            (heckeMul q [(piW2 a1 b1, 1)] (invBasis q qInv (piW2 c1 d1)))
            (heckeMul q [(piW2 a2 b2, 1)] (invBasis q qInv (piW2 c2 d2)))) =
          heckeEval
            (heckeMul q [(piW2 (a1 + a2) (b1 + b2), 1)]
              (invBasis q qInv (piW2 (c1 + c2) (d1 + d2))))) := by
  refine ⟨fun a1 b1 a2 b2 h1 h2 => ?_, fun a1 b1 c1 d1 a2 b2 c2 d2 h1 h2 h3 h4 e1 e2 => ?_,
    fun a1 b1 c1 d1 a2 b2 c2 d2 h1 h2 h3 h4 => part3c q qInv hq a1 b1 c1 d1 a2 b2 c2 d2 h1 h2 h3 h4⟩
  · rw [part1e q _ _ (len_pi_add a1 b1 a2 b2 h1 h2), pi_mul]
  · funext u
    rw [eval_mul_single, eval_mul_single,
      Lop_congr_f q _ _ _ (fun x => eval_eq_Act q _ x),
      Lop_congr_f q (piW2 a2 b2) _ _ (fun x => eval_eq_Act q _ x)]
    exact part3b q qInv hq a1 b1 c1 d1 a2 b2 c2 d2 h1 h2 h3 h4 e1 e2 _ u

theorem part4a (q qInv : R) (hq : q * qInv = 1) :
    heckeEval (invBasis q qInv (piW2 1 0)) =
      heckeEval [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))] := by
  funext u
  have h0 : lenW2 (piW2 1 0) ≠ 0 := by decide
  have h1 : lenW2 (mulW2 s1W2 (piW2 1 0)) < lenW2 (piW2 1 0) := by decide
  have h2 : lenW2 (mulW2 s1W2 (piW2 1 0)) = 0 := by decide
  rw [inv_s1 q qInv _ h0 h1, inv_len0 q qInv _ h2, eval_mul, Act_single,
    Lop_len0 q _ _ (by decide), eval_Y]
  have e1 : invW2 (mulW2 s1W2 (piW2 1 0)) = omInvW2 := by decide
  have e2 : invW2 (invW2 (mulW2 s1W2 (piW2 1 0))) = omW2 := by decide
  simp only [shiftF, e2, heckeEval, dl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have c1 : (mulW2 omW2 u = s1W2) ↔ u = piW2 (-1) 0 := by
    constructor
    · intro h; have := congrArg (mulW2 omInvW2) h; rw [← mul_assoc'] at this
      rw [show mulW2 omInvW2 omW2 = piW2 0 0 by decide, one_mul'] at this; rw [this]; decide
    · rintro rfl; decide
  have c2 : (mulW2 omW2 u = piW2 0 0) ↔ u = omInvW2 := by
    constructor
    · intro h; have := congrArg (mulW2 omInvW2) h; rw [← mul_assoc'] at this
      rw [show mulW2 omInvW2 omW2 = piW2 0 0 by decide, one_mul'] at this; rw [this]; decide
    · rintro rfl; decide
  have hne : piW2 (-1) 0 ≠ omInvW2 := by decide
  by_cases hu1 : u = piW2 (-1) 0
  · have hA := c1.mpr hu1
    have hu2 : u ≠ omInvW2 := by rw [hu1]; exact hne
    have hB := mt c2.mp hu2
    rw [if_pos hA, if_neg hB, if_pos hu1, if_neg hu2]; ring
  · have hA := mt c1.mp hu1
    by_cases hu2 : u = omInvW2
    · have hB := c2.mpr hu2
      rw [if_neg hA, if_pos hB, if_neg hu1, if_pos hu2]
      linear_combination (-1 : R) * hq
    · have hB := mt c2.mp hu2
      rw [if_neg hA, if_neg hB, if_neg hu1, if_neg hu2]; ring

theorem part4 (R : Type) [CommRing R] (q qInv : R) (hq : q * qInv = 1) :
      (heckeEval (invBasis q qInv (piW2 1 0)) =
        heckeEval [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))]) ∧
      (heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (omInvW2, -(1 - qInv))]) =
        heckeEval [(piW2 0 0, 1)]) ∧
      (∀ (c : R),
        heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (s1W2, -c)]) s1W2 =
          1 - qInv) ∧
      (q ≠ 1 → ∀ (c : R),
        heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (s1W2, -c)]) ≠
          heckeEval [(piW2 0 0, 1)]) := by
  have h4c : ∀ (c : R),
      heckeEval (heckeMul q [(piW2 1 0, 1)] [(piW2 (-1) 0, qInv), (s1W2, -c)]) s1W2 = 1 - qInv := by
    intro c
    rw [eval_mul_single, Lop_down q (Or.inl rfl) _ _ (by decide),
      Lop_len0 q _ _ (by decide)]
    simp only [Ls, shiftF]
    have e1 : mulW2 s1W2 s1W2 = piW2 0 0 := by decide
    have e2 : mulW2 s1W2 (piW2 1 0) = omW2 := by decide
    have e3 : invW2 omW2 = omInvW2 := by decide
    have e4 : mulW2 omInvW2 s1W2 = piW2 (-1) 0 := by decide
    have e5 : mulW2 omInvW2 (piW2 0 0) = omInvW2 := by decide
    have l1 : lenW2 (piW2 0 0) < lenW2 s1W2 := by decide
    have l2 : ¬ lenW2 s1W2 < lenW2 (piW2 0 0) := by decide
    rw [e1, e2, e3, e4, e5, if_pos l1, if_neg l2]
    simp only [heckeEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have n1 : omInvW2 ≠ piW2 (-1) 0 := by decide
    have n2 : omInvW2 ≠ s1W2 := by decide
    have n3 : piW2 (-1) 0 ≠ s1W2 := by decide
    simp only [n1, n2, n3, if_true, if_false]
    linear_combination hq
  refine ⟨part4a q qInv hq, ?_, h4c, ?_⟩
  · funext u
    rw [eval_mul_single, ← part4a q qInv hq, ← eval_mul_single]
    exact congrFun (part2a q qInv hq _).1 u
  · intro hq1 c h
    have := congrFun h s1W2
    rw [h4c] at this
    have hz : heckeEval [(piW2 0 0, (1 : R))] s1W2 = 0 := by
      simp only [heckeEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [if_neg (by decide)]; ring
    rw [hz] at this
    apply hq1
    linear_combination hq + q * this


theorem p5a : ∀ (n : Nat) (lam mu : Fin n → Int),
    domLenSum n (fun i => lam i + mu i) = domLenSum n lam + domLenSum n mu := by
  intro n
  induction n with
  | zero => intro lam mu; simp [domLenSum]
  | succ n ih =>
    intro lam mu
    have h := ih (fun i => lam i.succ) (fun i => mu i.succ)
    simp only [domLenSum, List.sum_ofFn]
    try simp only at h
    rw [h]
    have hs : (∑ i : Fin n, (lam 0 + mu 0 - (lam i.succ + mu i.succ))) =
        ∑ i : Fin n, (lam 0 - lam i.succ) + ∑ i : Fin n, (mu 0 - mu i.succ) := by
      rw [← Finset.sum_add_distrib]; congr 1; funext i; ring
    rw [hs]; ring

theorem foldl_mul_one {A : Type} [Ring A] (f : Nat → A) :
    ∀ (l : List Nat) (a : A),
      l.foldl (fun acc i => acc * f i) a = a * l.foldl (fun acc i => acc * f i) 1 := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons x l ih =>
    intro a
    simp only [List.foldl_cons]
    rw [ih (a * f x), ih (1 * f x), one_mul, mul_assoc]

theorem p5b (A : Type) [Ring A] (q qInv : A) (gen : Nat → A) (om omInv : A)
    (hqc : ∀ x : A, q * x = x * q) (hic : ∀ x : A, qInv * x = x * qInv)
    (hq : q * qInv = 1) (ho1 : om * omInv = 1) (ho2 : omInv * om = 1)
    (hquad : ∀ i : Nat, gen i * gen i = (q - 1) * gen i + q)
    (word : List Nat) (k : Int) :
    heckeWordProd gen om omInv word k * heckeWordInv q qInv gen om omInv word k = 1 ∧
    heckeWordInv q qInv gen om omInv word k * heckeWordProd gen om omInv word k = 1 := by
  have hq' : qInv * q = 1 := by rw [hic q, hq]
  have gl : ∀ i, gen i * (qInv * (gen i - (q - 1))) = 1 := by
    intro i
    have : (q - 1) * gen i = gen i * (q - 1) := by rw [sub_mul, mul_sub, hqc, one_mul, mul_one]
    rw [← mul_assoc, ← hic (gen i), mul_assoc, mul_sub, hquad, ← this, add_sub_cancel_left, hq']
  have gr : ∀ i, (qInv * (gen i - (q - 1))) * gen i = 1 := by
    intro i
    rw [mul_assoc, sub_mul, hquad, add_sub_cancel_left, hq']
  set P : List Nat → A := fun l => l.foldl (fun acc i => acc * gen i) 1 with hP
  set Pi : List Nat → A := fun l =>
    l.reverse.foldl (fun acc i => acc * (qInv * (gen i - (q - 1)))) 1 with hPi
  have key : ∀ l, P l * Pi l = 1 ∧ Pi l * P l = 1 := by
    intro l
    induction l with
    | nil => simp [hP, hPi]
    | cons x l ih =>
      have e1 : P (x :: l) = gen x * P l := by
        simp only [hP, List.foldl_cons]
        rw [foldl_mul_one gen l (1 * gen x), one_mul]
      have e2 : Pi (x :: l) = Pi l * (qInv * (gen x - (q - 1))) := by
        simp only [hPi, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [e1, e2]
      constructor
      · rw [mul_assoc, ← mul_assoc (P l), ih.1, one_mul, gl]
      · rw [mul_assoc, ← mul_assoc _ (gen x), gr, one_mul, ih.2]
  have hc : Commute om omInv := by
    unfold Commute SemiconjBy; rw [ho1, ho2]
  have pw1 : ∀ m : Nat, om ^ m * omInv ^ m = 1 := by
    intro m; rw [← hc.mul_pow, ho1, one_pow]
  have pw2 : ∀ m : Nat, omInv ^ m * om ^ m = 1 := by
    intro m; rw [← hc.symm.mul_pow, ho2, one_pow]
  obtain ⟨k1, k2⟩ := key word
  have hInv : ∀ s : A, word.reverse.foldl (fun acc i => acc * (qInv * (gen i - (q - 1)))) s =
      s * Pi word := by
    intro s; simp only [hPi]
    exact foldl_mul_one (fun i => qInv * (gen i - (q - 1))) word.reverse s
  cases k with
  | ofNat m =>
    simp only [heckeWordProd, heckeWordInv]
    rw [hInv]
    change P word * om ^ m * (omInv ^ m * Pi word) = 1 ∧ omInv ^ m * Pi word * (P word * om ^ m) = 1
    constructor
    · rw [mul_assoc, ← mul_assoc (om ^ m), pw1, one_mul, k1]
    · rw [mul_assoc, ← mul_assoc (Pi word), k2, one_mul, pw2]
  | negSucc m =>
    simp only [heckeWordProd, heckeWordInv]
    rw [hInv]
    change P word * omInv ^ (m + 1) * (om ^ (m + 1) * Pi word) = 1 ∧
      om ^ (m + 1) * Pi word * (P word * omInv ^ (m + 1)) = 1
    constructor
    · rw [mul_assoc, ← mul_assoc (omInv ^ (m + 1)), pw2, one_mul, k1]
    · rw [mul_assoc, ← mul_assoc (Pi word), k2, one_mul, pw1]

end OMA.X210W1.P425757

open OMA.X210W1.P425757 in
theorem OMA.solution : type_of% @OMA.S_mo_425757.main :=
  ⟨fun R _ q => part1 R q,
   fun R _ q qInv hq => ⟨fun w => part2a q qInv hq w, fun w u h => part2b q qInv w u h,
     fun w => part2c q qInv w⟩,
   fun R _ q qInv hq => part3 R q qInv hq,
   fun R _ q qInv hq => part4 R q qInv hq,
   ⟨p5a, fun A _ q qInv gen om omInv h1 h2 h3 h4 h5 h6 word k =>
     p5b A q qInv gen om omInv h1 h2 h3 h4 h5 h6 word k⟩⟩
