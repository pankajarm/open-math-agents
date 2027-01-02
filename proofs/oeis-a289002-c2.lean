import OMAStatements.S_oeis_a289002_c2
import Mathlib

namespace F2A289002

open OMA.S_oeis_a289002_c2

/-- Letters are 0 or 1 and there is no factor 11. -/
def ok : List ℕ → Prop
  | [] => True
  | [x] => x ≤ 1
  | x :: y :: l => x ≤ 1 ∧ ¬ (x = 1 ∧ y = 1) ∧ ok (y :: l)

lemma ok_zero_cons (w : List ℕ) : ok (0 :: w) ↔ ok w := by
  cases w with
  | nil => simp [ok]
  | cons y l => simp [ok]

lemma ok_tail {x : ℕ} {w : List ℕ} (h : ok (x :: w)) : ok w := by
  cases w with
  | nil => trivial
  | cons y l => exact h.2.2

lemma ok_step : ∀ n (l : List ℕ), l.length ≤ n → ok l → ok (step l) := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    simp [step, ok]
  | succ n ih =>
    intro l hl hok
    match l, hok with
    | [], _ => simp [step, ok]
    | [x], h =>
      have hx : x ≤ 1 := h
      interval_cases x <;> simp [step, ok]
    | x :: y :: l, h =>
      obtain ⟨hx, hxy, hrest⟩ := h
      have hy : y ≤ 1 := by
        cases l with
        | nil => exact hrest
        | cons z l' => exact hrest.1
      have hl' : ok l := ok_tail hrest
      have ihl := ih l (by simp at hl; omega) hl'
      interval_cases x <;> interval_cases y
      · simp only [step]
        simp [ok, ok_zero_cons, ihl]
      · simp only [step]
        simp [ok, ok_zero_cons, ihl]
      · simp only [step]
        simp only [ok_zero_cons]
        exact ihl
      · exact absurd ⟨rfl, rfl⟩ hxy

lemma ok_iter (k : ℕ) : ok (iter k) := by
  induction k with
  | zero => simp [iter, ok]
  | succ k ih => exact ok_step _ _ le_rfl ih

lemma ok_getD : ∀ (l : List ℕ), ok l → ∀ i, l.getD i 0 ≤ 1 ∧
    ¬ (l.getD i 0 = 1 ∧ l.getD (i + 1) 0 = 1)
  | [], _, i => by simp
  | [x], h, i => by
    have hx : x ≤ 1 := h
    cases i with
    | zero => simp [hx]
    | succ i => simp
  | x :: y :: l, h, i => by
    obtain ⟨hx, hxy, hrest⟩ := h
    have ih := ok_getD (y :: l) hrest
    cases i with
    | zero =>
      refine ⟨by simpa using hx, ?_⟩
      simpa using hxy
    | succ i =>
      have := ih i
      simpa using this

/-- Two words agree on their first L letters. -/
def agree (L : ℕ) (w v : List ℕ) : Prop := L ≤ w.length ∧ L ≤ v.length ∧ w.take L = v.take L

lemma agree_mono {L L' : ℕ} {w v : List ℕ} (h : L' ≤ L) (hw : agree L w v) : agree L' w v := by
  obtain ⟨h1, h2, h3⟩ := hw
  refine ⟨by omega, by omega, ?_⟩
  have := congrArg (List.take L') h3
  rwa [List.take_take, List.take_take, min_eq_left h] at this

lemma agree_append (B : List ℕ) {L : ℕ} {w v : List ℕ} (h : agree L w v) :
    agree (B.length + L) (B ++ w) (B ++ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp; omega, by simp; omega, ?_⟩
  rw [List.take_append, List.take_append]
  simp [h3]

lemma step_agree : ∀ n L (w v : List ℕ), L ≤ n → ok w → ok v → agree L w v →
    agree (3 * (L / 2)) (step w) (step v) := by
  intro n
  induction n with
  | zero =>
    intro L w v hL _ _ _
    have : L = 0 := by omega
    subst this
    simp [agree]
  | succ n ih =>
    intro L w v hL hw hv hag
    rcases Nat.lt_or_ge L 2 with hL2 | hL2
    · rw [show L / 2 = 0 by omega]
      simp [agree]
    · obtain ⟨h1, h2, h3⟩ := hag
      match w, v, hw, hv, h1, h2, h3 with
      | x :: y :: w', x' :: y' :: v', hw, hv, h1, h2, h3 =>
        have e : L = (L - 2) + 2 := by omega
        rw [e] at h3
        simp only [List.take_succ_cons, List.cons.injEq] at h3
        obtain ⟨rfl, rfl, h3⟩ := h3
        obtain ⟨hx, hxy, hrest⟩ := hw
        have hw' : ok w' := ok_tail hrest
        have hv' : ok v' := ok_tail hv.2.2
        have hy : y ≤ 1 := by
          cases w' with
          | nil => exact hrest
          | cons z l' => exact hrest.1
        have hag' : agree (L - 2) w' v' := ⟨by simp at h1; omega, by simp at h2; omega, h3⟩
        have ih' := ih (L - 2) w' v' (by omega) hw' hv' hag'
        have e3 : 3 * (L / 2) = 3 + 3 * ((L - 2) / 2) := by omega
        rw [e3]
        interval_cases x <;> interval_cases y
        · simp only [step]
          have := agree_append [0, 0, 1, 0] ih'
          exact agree_mono (by simp) this
        · simp only [step]
          exact agree_append [1, 0, 0] ih'
        · simp only [step]
          exact agree_append [0, 0, 0] ih'
        · exact absurd ⟨rfl, rfl⟩ hxy
      | [], _, _, _, h1, _, _ => simp at h1; omega
      | [_], _, _, _, h1, _, _ => simp at h1; omega
      | _ :: _ :: _, [], _, _, _, h2, _ => simp at h2; omega
      | _ :: _ :: _, [_], _, _, _, h2, _ => simp at h2; omega

lemma agree_iter (k : ℕ) (hk : 1 ≤ k) : agree (k + 3) (iter k) (iter (k + 1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      unfold agree
      decide
    · have h := step_agree _ (k + 3) (iter k) (iter (k + 1)) le_rfl (ok_iter k) (ok_iter (k + 1))
        (ih hpos)
      have h' : agree (3 * ((k + 3) / 2)) (iter (k + 1)) (iter (k + 1 + 1)) := h
      exact agree_mono (by omega) h'

lemma getD_of_agree {L : ℕ} {w v : List ℕ} (h : agree L w v) {i : ℕ} (hi : i < L) :
    w.getD i 0 = v.getD i 0 := by
  obtain ⟨_, _, h3⟩ := h
  have e1 : (w.take L).getD i 0 = w.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  have e2 : (v.take L).getD i 0 = v.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  rw [← e1, ← e2, h3]

lemma W_le (i : ℕ) : W i ≤ 1 := (ok_getD _ (ok_iter (i + 1)) i).1

lemma W_no11 (i : ℕ) : ¬ (W i = 1 ∧ W (i + 1) = 1) := by
  have e : W i = (iter (i + 2)).getD i 0 := getD_of_agree (agree_iter (i + 1) (by omega)) (by omega)
  have := (ok_getD _ (ok_iter (i + 2)) i).2
  unfold W at e ⊢
  rw [e]
  exact this

lemma W0 : W 0 = 0 := by decide
lemma W1 : W 1 = 0 := by decide
lemma W2 : W 2 = 1 := by decide

/-- Every prefix has at least as many 0s as 1s; one more when it ends in 0. -/
lemma count_zero (L : ℕ) : L ≤ 2 * Nat.count (fun i => W i = 0) L ∧
    (1 ≤ L → W (L - 1) = 0 → L + 1 ≤ 2 * Nat.count (fun i => W i = 0) L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Nat.count_succ]
    by_cases h : W L = 0
    · rw [if_pos h]
      refine ⟨by omega, fun _ _ => by omega⟩
    · rw [if_neg h]
      have h1 : W L = 1 := by have := W_le L; omega
      rcases Nat.eq_zero_or_pos L with hL | hL
      · subst hL; exact absurd W0 h
      · have hprev : W (L - 1) = 0 := by
          have := W_no11 (L - 1)
          rw [show L - 1 + 1 = L by omega] at this
          have := W_le (L - 1)
          by_contra hc
          omega
        have := ih2 hL hprev
        refine ⟨by omega, fun _ h' => ?_⟩
        rw [show L + 1 - 1 = L by omega] at h'
        exact absurd h' h

lemma zeros_infinite : (Set.ofPred (fun i => W i = 0)).Infinite := by
  intro hfin
  have := Nat.count_le_card hfin (2 * (hfin.toFinset.card + 1))
  have := (count_zero (2 * (hfin.toFinset.card + 1))).1
  omega

lemma upper (n : ℕ) (hn : 1 ≤ n) : a n < 2 * n := by
  unfold a
  have h := (count_zero (2 * n - 1)).1
  have : Nat.nth (fun i => W i = 0) (n - 1) < 2 * n - 1 := Nat.nth_lt_of_lt_count (by omega)
  omega

lemma lower (n : ℕ) (hn : 3 ≤ n) : n < a n := by
  unfold a
  have hc3 : Nat.count (fun i => W i = 0) 3 = 2 := by
    simp [Nat.count_succ, W0, W1, W2]
  have hadd := Nat.count_add (p := fun i => W i = 0) 3 (n - 3)
  have hle : Nat.count (fun k => W (3 + k) = 0) (n - 3) ≤ n - 3 := Nat.count_le _
  rw [show 3 + (n - 3) = n by omega] at hadd
  have hcn : Nat.count (fun i => W i = 0) n ≤ n - 1 := by omega
  have := (Nat.count_le_iff_le_nth zeros_infinite).1 hcn
  omega

lemma a1 : a 1 = 1 := by
  unfold a
  simp [Nat.nth_zero_of_zero (p := fun i => W i = 0) W0]

lemma a2 : a 2 = 2 := by
  unfold a
  have hc : Nat.count (fun i => W i = 0) 1 = 1 := by simp [Nat.count_succ, W0]
  have := Nat.nth_count (p := fun i => W i = 0) (n := 1) W1
  rw [hc] at this
  simp [this]

end F2A289002

open F2A289002 in
theorem OMA.solution : type_of% @OMA.S_oeis_a289002_c2.main := by
  refine ⟨fun n hn => ⟨lower n hn, upper n (by omega)⟩, ⟨a1, a2⟩, ?_, ?_⟩
  · intro m hm n hn
    have hl := lower n hn
    have hu := upper n (by omega)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hl' : (n : ℝ) < (OMA.S_oeis_a289002_c2.a n : ℝ) := by exact_mod_cast hl
    have hu' : (OMA.S_oeis_a289002_c2.a n : ℝ) < 2 * n := by exact_mod_cast hu
    have h1 : (OMA.S_oeis_a289002_c2.a n : ℝ) / n < 2 := by
      rw [div_lt_iff₀ hnpos]; linarith
    have h2 : 1 < (OMA.S_oeis_a289002_c2.a n : ℝ) / n := by
      rw [lt_div_iff₀ hnpos]; linarith
    constructor <;> linarith
  · intro m
    rw [a1, a2]
    norm_num
