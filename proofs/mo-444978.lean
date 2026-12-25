import OMAStatements.S_mo_444978
import Mathlib

namespace OMA_H_S
open OMA.S_mo_444978

universe u
variable {M : Type u} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] {E : M → M}

theorem succ_le (h : IOpenExp M E) {a b : M} (hab : a < b) : a + 1 ≤ b := by
  obtain ⟨c, hc⟩ := h.sub a b hab.le
  have : 0 < c := by
    rcases (h.nonneg c).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, add_zero] at hc; exact absurd hc hab.ne
  rw [← hc]; exact add_le_add le_rfl (h.discrete c this)

theorem eadd (h : IOpenExp M E) (a b : M) : E (a + b) = E a * E b := by
  refine h.induction (fun x => E (a + x) = E a * E x)
    (.eq (.exp (.add (.param a) .var)) (.mul (.param _) (.exp .var))) ?_ ?_ b
  · simp [h.exp_zero]
  · intro x hx
    rw [← add_assoc, h.exp_succ, h.exp_succ, hx]; ring

theorem epos (h : IOpenExp M E) (a : M) : 0 < E a := by
  rcases (h.nonneg (E a)).lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    obtain ⟨c, hc⟩ : ∃ c : M, True := ⟨0, trivial⟩
    have all : ∀ x, E (a + x) = 0 := by
      intro x; rw [eadd h, ← h1, zero_mul]
    by_cases ha : a = 0
    · rw [ha, h.exp_zero] at h1; exact zero_ne_one h1
    have key : ∀ x, ¬ E x = 0 := by
      refine h.induction (fun x => ¬ E x = 0) (.not (.eq (.exp .var) (.param 0))) ?_ ?_
      · rw [h.exp_zero]; exact one_ne_zero
      · intro x hx
        rw [h.exp_succ]; exact (mul_pos two_pos (lt_of_le_of_ne (h.nonneg _) (Ne.symm hx))).ne'
    exact key a h1.symm

theorem one_le_e (h : IOpenExp M E) (a : M) : 1 ≤ E a := h.discrete _ (epos h a)

theorem lt_e (h : IOpenExp M E) (a : M) : a < E a := by
  have : ∀ x, x + 1 ≤ E x := by
    refine h.induction (fun x => x + 1 ≤ E x) (.le (.add .var (.param 1)) (.exp .var)) ?_ ?_
    · simp [h.exp_zero]
    · intro x hx
      rw [h.exp_succ, two_mul]
      exact add_le_add hx (one_le_e h x)
  exact lt_of_lt_of_le (lt_add_one a) (this a)

theorem emono (h : IOpenExp M E) {a b : M} (hab : a ≤ b) : E a ≤ E b := by
  obtain ⟨c, hc⟩ := h.sub a b hab
  rw [← hc, eadd h]
  exact le_mul_of_one_le_right (epos h a).le (one_le_e h c)

theorem e1 (h : IOpenExp M E) : E 1 = 2 := by
  have := h.exp_succ 0
  rwa [zero_add, h.exp_zero, mul_one] at this

theorem exlen (h : IOpenExp M E) (a : M) (ha : 0 < a) : ∃ n, E n ≤ a ∧ a < E (n+1) := by
  by_contra hc
  have : ∀ x, E x ≤ a := by
    refine h.induction (fun x => E x ≤ a) (.le (.exp .var) (.param a)) ?_ ?_
    · rw [h.exp_zero]; exact h.discrete a ha
    · intro x hx
      exact not_lt.1 (fun h2 => hc ⟨x, hx, h2⟩)
  exact absurd (this a) (not_le.2 (lt_e h a))

theorem lenuniq (h : IOpenExp M E) {a n m : M} (h1 : E n ≤ a) (h2 : a < E (n+1))
    (h3 : E m ≤ a) (h4 : a < E (m+1)) : n = m := by
  rcases lt_trichotomy n m with c | c | c
  · exact absurd (lt_of_lt_of_le h2 (le_trans (emono h (succ_le h c)) h3)) (lt_irrefl _)
  · exact c
  · exact absurd (lt_of_lt_of_le h4 (le_trans (emono h (succ_le h c)) h1)) (lt_irrefl _)

theorem exdiv (h : IOpenExp M E) (a d : M) (hd : 0 < d) : ∃ q r, r < d ∧ a = q * d + r := by
  have : ∃ q, q * d ≤ a ∧ a < (q+1) * d := by
    by_contra hc
    have : ∀ x, x * d ≤ a := by
      refine h.induction (fun x => x * d ≤ a) (.le (.mul .var (.param d)) (.param a)) ?_ ?_
      · rw [zero_mul]; exact h.nonneg a
      · intro x hx
        exact not_lt.1 (fun h2 => hc ⟨x, hx, h2⟩)
    have h1 := this (a+1)
    have h2 : a + 1 ≤ (a+1) * d :=
      le_mul_of_one_le_right (h.nonneg _) (h.discrete d hd)
    exact absurd (le_trans h2 h1) (not_le.2 (lt_add_one a))
  obtain ⟨q, h1, h2⟩ := this
  obtain ⟨r, hr⟩ := h.sub _ _ h1
  refine ⟨q, r, ?_, hr.symm⟩
  rw [← hr, add_mul, one_mul] at h2
  exact lt_of_add_lt_add_left h2

theorem divuniq (h : IOpenExp M E) {q r q' r' d : M} (hr : r < d) (hr' : r' < d)
    (e : q * d + r = q' * d + r') : q = q' ∧ r = r' := by
  have key : ∀ q r q' r' : M, r < d → q < q' → q * d + r < q' * d + r' := by
    intro q r q' r' hr c
    calc q * d + r < q * d + d := add_lt_add_of_le_of_lt le_rfl hr
      _ = (q+1) * d := by ring
      _ ≤ q' * d := mul_le_mul_of_nonneg_right (succ_le h c) (h.nonneg d)
      _ ≤ q' * d + r' := le_add_of_nonneg_right (h.nonneg _)
  rcases lt_trichotomy q q' with c | c | c
  · exact absurd e (key q r q' r' hr c).ne
  · subst c; exact ⟨rfl, add_left_cancel e⟩
  · exact absurd e (key q' r' q r hr' c).ne'

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_444978.main := by
  intro M _ _ _ E h
  refine ⟨eadd h, lt_e h, ?_⟩
  classical
  have L : ∀ a : M, ∃ n, 0 < a → E n ≤ a ∧ a < E (n+1) := by
    intro a
    by_cases ha : 0 < a
    · obtain ⟨n, hn⟩ := exlen h a ha; exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun c => absurd c ha⟩
  choose len hlen using L
  have S : ∀ a : M, ∃ s, 0 < a → E (len a) + s = a ∧ s < E (len a) := by
    intro a
    by_cases ha : 0 < a
    · obtain ⟨s, hs⟩ := h.sub _ _ (hlen a ha).1
      refine ⟨s, fun _ => ⟨hs, ?_⟩⟩
      have h2 := (hlen a ha).2
      rw [h.exp_succ, two_mul] at h2
      exact lt_of_add_lt_add_left (lt_of_eq_of_lt hs h2)
    · exact ⟨0, fun c => absurd c ha⟩
  choose s hs using S
  let cat : M → M → M := fun a b => a * E (len b) + s b
  have hcat : ∀ a b, cat a b = a * E (len b) + s b := fun _ _ => rfl
  have cpos : ∀ a b : M, 0 < a → 0 < cat a b := fun a b ha =>
    lt_of_lt_of_le (mul_pos ha (epos h _)) (le_add_of_nonneg_right (h.nonneg _))
  have luniq : ∀ a n : M, 0 < a → E n ≤ a → a < E (n+1) → len a = n := fun a n ha h1 h2 =>
    lenuniq h (hlen a ha).1 (hlen a ha).2 h1 h2
  have clen : ∀ a b : M, 0 < a → 0 < b → len (cat a b) = len a + len b := by
    intro a b ha hb
    apply luniq _ _ (cpos a b ha)
    · rw [eadd h, hcat]
      exact le_trans (mul_le_mul_of_nonneg_right (hlen a ha).1 (h.nonneg _))
        (le_add_of_nonneg_right (h.nonneg _))
    · have e : len a + len b + 1 = (len a + 1) + len b := by ring
      rw [e, eadd h (len a + 1), hcat]
      calc a * E (len b) + s b < a * E (len b) + E (len b) :=
            add_lt_add_of_le_of_lt le_rfl (hs b hb).2
        _ = (a+1) * E (len b) := by ring
        _ ≤ E (len a + 1) * E (len b) :=
            mul_le_mul_of_nonneg_right (succ_le h (hlen a ha).2) (h.nonneg _)
  have l1 : len (1:M) = 0 := by
    apply luniq _ _ one_pos
    · rw [h.exp_zero]
    · rw [zero_add, e1 h]; exact one_lt_two
  have s1 : s (1:M) = 0 := by
    have := (hs 1 one_pos).1
    rw [l1, h.exp_zero] at this
    exact add_left_cancel (this.trans (add_zero 1).symm)
  have two_pos' : (0:M) < 2 := two_pos
  have h23 : (2:M) < 3 := by
    rw [← two_add_one_eq_three]; exact lt_add_one _
  have three_pos' : (0:M) < 3 := lt_trans two_pos' h23
  have e2 : E (1+1) = (4:M) := by
    rw [h.exp_succ, e1 h]; norm_num
  have h34 : (3:M) < 4 := by
    have : (4:M) = 3 + 1 := by norm_num
    rw [this]; exact lt_add_one _
  have l2 : len (2:M) = 1 := by
    apply luniq _ _ two_pos'
    · rw [e1 h]
    · rw [e2]; exact lt_trans h23 h34
  have l3 : len (3:M) = 1 := by
    apply luniq _ _ three_pos'
    · rw [e1 h]; exact h23.le
    · rw [e2]; exact h34
  have s2 : s (2:M) = 0 := by
    have := (hs 2 two_pos').1
    rw [l2, e1 h] at this
    exact add_left_cancel (this.trans (add_zero 2).symm)
  have s3 : s (3:M) = 1 := by
    have := (hs 3 three_pos').1
    rw [l3, e1 h] at this
    exact add_left_cancel (this.trans two_add_one_eq_three.symm)
  have len0 : ∀ a : M, 0 < a → len a = 0 → a = 1 := by
    intro a ha h0
    have h2 := (hlen a ha).2
    rw [h0, zero_add, e1 h, ← one_add_one_eq_two] at h2
    refine le_antisymm (not_lt.1 (fun c => ?_)) (h.discrete a ha)
    exact absurd (succ_le h c) (not_le.2 h2)
  refine ⟨len, cat, hlen, ?_, clen, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    refine ⟨cpos a b ha, ?_⟩
    rw [hcat, add_assoc, add_comm (s b), (hs b hb).1]
  · intro a ha
    constructor
    · rw [hcat, one_mul, (hs a ha).1]
    · rw [hcat, l1, h.exp_zero, s1, mul_one, add_zero]
  · intro a b c ha hb hc
    have key : s (cat b c) = s b * E (len c) + s c := by
      have h1 := (hs (cat b c) (cpos b c hb)).1
      rw [clen b c hb hc] at h1
      apply add_left_cancel (a := E (len b + len c))
      rw [h1, hcat, eadd h, ← add_assoc, ← add_mul, (hs b hb).1]
    rw [hcat (cat a b), hcat a b, hcat a (cat b c), clen b c hb hc, key, eadd h]
    ring
  · intro a b c d ha hb hc hd e
    have gen : ∀ a b c d : M, 0 < a → 0 < b → 0 < c → 0 < d → cat a b = cat c d →
        len d ≤ len b → ∃ w, 0 < w ∧ cat a w = c ∧ cat w d = b := by
      intro a b c d ha hb hc hd e hle
      obtain ⟨k, hk⟩ := h.sub _ _ hle
      have eb : E (len b) = E k * E (len d) := by
        rw [← hk, eadd h, mul_comm]
      obtain ⟨q, r, hr, hq⟩ := exdiv h (s b) (E (len d)) (epos h _)
      have qlt : q < E k := by
        by_contra hcon
        have h1 : E (len b) ≤ s b := by
          rw [eb, hq]
          exact le_trans (mul_le_mul_of_nonneg_right (not_lt.1 hcon) (h.nonneg _))
            (le_add_of_nonneg_right (h.nonneg _))
        exact absurd (hs b hb).2 (not_lt.2 h1)
      have e' : (a * E k + q) * E (len d) + r = c * E (len d) + s d := by
        rw [← hcat c d, ← e, hcat a b, eb, hq]; ring
      obtain ⟨u1, u2⟩ := divuniq h hr (hs d hd).2 e'
      have wpos : 0 < E k + q := lt_of_lt_of_le (epos h k) (le_add_of_nonneg_right (h.nonneg _))
      have lw : len (E k + q) = k := by
        apply luniq _ _ wpos (le_add_of_nonneg_right (h.nonneg _))
        rw [h.exp_succ, two_mul]
        exact add_lt_add_of_le_of_lt le_rfl qlt
      have sw : s (E k + q) = q := by
        have := (hs _ wpos).1
        rw [lw] at this
        exact add_left_cancel this
      refine ⟨E k + q, wpos, ?_, ?_⟩
      · rw [hcat, lw, sw, u1]
      · rw [hcat, add_mul, ← eb, ← u2, add_assoc, ← hq, (hs b hb).1]
    rcases le_total (len d) (len b) with c1 | c1
    · obtain ⟨w, hw, h1, h2⟩ := gen a b c d ha hb hc hd e c1
      exact ⟨w, hw, Or.inl ⟨h1, h2⟩⟩
    · obtain ⟨w, hw, h1, h2⟩ := gen c d a b hc hd ha hb e.symm c1
      exact ⟨w, hw, Or.inr ⟨h1, h2⟩⟩
  · refine ⟨h23.ne, ?_, ?_, ?_⟩
    · exact (one_lt_two (α := M)).ne'
    · exact (lt_trans one_lt_two h23).ne'
    · intro a b ha hb hab
      have l : len a + len b = 1 := by
        rw [← clen a b ha hb]
        rcases hab with c | c <;> rw [c]
        · exact l2
        · exact l3
      rcases (h.nonneg (len a)).lt_or_eq with c | c
      · right
        apply len0 b hb
        have h1 := h.discrete _ c
        refine le_antisymm (not_lt.1 (fun d => ?_)) (h.nonneg _)
        have : (1:M) < len a + len b := lt_of_lt_of_le (lt_add_of_pos_right 1 d) (add_le_add h1 le_rfl)
        exact this.ne' l
      · exact Or.inl (len0 a ha c.symm)
  · intro a ha
    by_cases c : a = 1
    · exact Or.inl c
    right
    have a2 : 2 ≤ a := by
      rw [← one_add_one_eq_two]
      exact succ_le h (lt_of_le_of_ne (h.discrete a ha) (Ne.symm c))
    obtain ⟨q, r, hr, hq⟩ := exdiv h a 2 two_pos'
    have qpos : 0 < q := by
      rcases (h.nonneg q).lt_or_eq with d | d
      · exact d
      · rw [← d, zero_mul, zero_add] at hq
        exact absurd a2 (not_le.2 (hq ▸ hr))
    refine ⟨q, qpos, ?_⟩
    rcases (h.nonneg r).lt_or_eq with d | d
    · have : r = 1 := by
        refine le_antisymm (not_lt.1 (fun g => ?_)) (h.discrete r d)
        have := succ_le h g
        rw [one_add_one_eq_two] at this
        exact absurd hr (not_lt.2 this)
      right
      rw [hcat, l3, s3, e1 h, hq, this]
    · left
      rw [hcat, l2, s2, e1 h, hq, ← d]
  · intro a i j ha hij
    obtain ⟨q, r, hr, hq⟩ := exdiv h a (E j) (epos h _)
    have qlo : E i ≤ q := by
      by_contra hcon
      have h1 : a < E i * E j := by
        rw [hq]
        calc q * E j + r < q * E j + E j := add_lt_add_of_le_of_lt le_rfl hr
          _ = (q+1) * E j := by ring
          _ ≤ E i * E j := mul_le_mul_of_nonneg_right (succ_le h (not_le.1 hcon)) (h.nonneg _)
      rw [← eadd h, hij] at h1
      exact absurd (hlen a ha).1 (not_le.2 h1)
    have qhi : q < E (i+1) := by
      by_contra hcon
      have h1 : E (i+1) * E j ≤ a := by
        rw [hq]
        exact le_trans (mul_le_mul_of_nonneg_right (not_lt.1 hcon) (h.nonneg _))
          (le_add_of_nonneg_right (h.nonneg _))
      have e : i + 1 + j = len a + 1 := by rw [← hij]; ring
      rw [← eadd h, e] at h1
      exact absurd (hlen a ha).2 (not_lt.2 h1)
    have qpos : 0 < q := lt_of_lt_of_le (epos h i) qlo
    have tpos : 0 < E j + r := lt_of_lt_of_le (epos h j) (le_add_of_nonneg_right (h.nonneg _))
    have lt : len (E j + r) = j := by
      apply luniq _ _ tpos (le_add_of_nonneg_right (h.nonneg _))
      rw [h.exp_succ, two_mul]
      exact add_lt_add_of_le_of_lt le_rfl hr
    have st : s (E j + r) = r := by
      have := (hs _ tpos).1
      rw [lt] at this
      exact add_left_cancel this
    refine ⟨(q, E j + r), ⟨qpos, tpos, luniq _ _ qpos qlo qhi, lt, ?_⟩, ?_⟩
    · show cat q (E j + r) = a
      rw [hcat, lt, st, hq]
    · rintro ⟨x, y⟩ ⟨hx, hy, _, ly, hc⟩
      simp only at hx hy ly hc
      rw [hcat, ly, hq] at hc
      have sy := hs y hy
      rw [ly] at sy
      obtain ⟨u1, u2⟩ := divuniq h sy.2 hr hc
      rw [Prod.mk.injEq]
      exact ⟨u1, by rw [← sy.1, u2]⟩
