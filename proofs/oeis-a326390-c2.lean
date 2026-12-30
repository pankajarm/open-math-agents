import OMAStatements.S_oeis_a326390_c2

/-!
Proof of the corrected edition of A326390 (pairs kept at a second seating).

The seats are identified with `ZMod n` (for `n = m + 1` this is `Fin (m + 1)` itself and
`finRotate` is adding one; see `kept_bridge`, `entry_bridge`, `sum_bridge`).

Mean. For a fixed seat `i`, the seatings with `p (i+1) = p i + 1` number `n!/(n-1)`: the
seatings with prescribed values at two seats are equally many for all pairs of distinct
values (`pair_const`, by composing with a permutation of the values), so each such set has
`n!/(n(n-1))` elements (`pair_count`), and there are `n` admissible pairs (`shift_count`).
The same holds for `p i = p (i+1) + 1`, the two events exclude each other for `n >= 3`
(`not_both`), and summing over the seats gives `kept_total`.

T(n,n-2). Along a stretch of kept seats the values go up by one each or down by one each
(`run`). A seating with exactly two broken pairs therefore consists of two such stretches;
comparing the value next to the start of the second stretch with the values of the first
shows that one stretch goes up through `L` values and the other goes down through the
rest, with `2 <= L <= n - 2` (`classify`). Conversely each choice of the first seat `c` of
the rising stretch, its length `L` and its first value `x` gives one seating (`form_exists`)
with exactly two broken pairs (`form_card`), and the seating determines `(c, L, x)`
(`form_unique`). That is `n * (n - 3) * n` seatings (`countZ`).

Quartic. At `n = 5` the printed polynomial is 14057/12, not an integer (`quartic_fails`).
-/

namespace A326390Proof

section zmod
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma cz {t : ℕ} (h0 : 0 < t) (ht : t < n) : (t : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h0 ht

omit [NeZero n] in
lemma ci {s t : ℕ} (hs : s < n) (ht : t < n) (h : (s : ZMod n) = t) : s = t := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h

omit [NeZero n] in
lemma csplit {a b : ℕ} (h : a + b = n) : (a : ZMod n) + (b : ZMod n) = 0 := by
  rw [← Nat.cast_add, h, ZMod.natCast_self]

lemma cover (c j : ZMod n) : ∃ s : ℕ, s < n ∧ j = c + (s : ZMod n) :=
  ⟨(j - c).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩

omit [NeZero n] in
lemma two_ne (hn : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  have := cz (n := n) (t := 2) (by norm_num) (by omega)
  simpa using this

/-- Seat `i` keeps its pair in increasing order. -/
def up (p : Equiv.Perm (ZMod n)) (i : ZMod n) : Prop := p (i + 1) = p i + 1

/-- Seat `i` keeps its pair in decreasing order. -/
def dn (p : Equiv.Perm (ZMod n)) (i : ZMod n) : Prop := p i = p (i + 1) + 1

omit [NeZero n] in
lemma not_both (hn : 3 ≤ n) (p : Equiv.Perm (ZMod n)) (i : ZMod n) : ¬ (up p i ∧ dn p i) := by
  rintro ⟨h1, h2⟩
  unfold up at h1
  unfold dn at h2
  apply two_ne hn
  linear_combination -h1 - h2

omit [NeZero n] in
/-- Along a stretch of kept seats the values run up by one each, or down by one each. -/
lemma run (hn : 3 ≤ n) (p : Equiv.Perm (ZMod n)) (d : ZMod n) :
    ∀ m : ℕ, (∀ t : ℕ, t < m → up p (d + t) ∨ dn p (d + t)) →
      (∀ t : ℕ, t ≤ m → p (d + t) = p d + t) ∨ (∀ t : ℕ, t ≤ m → p (d + t) = p d - t) := by
  intro m
  induction m with
  | zero =>
    intro _; left; intro t ht
    obtain rfl : t = 0 := by omega
    simp
  | succ m ih =>
    intro h
    have h2 := two_ne hn
    have hpos : ∀ t : ℕ, d + ((t + 1 : ℕ) : ZMod n) = d + (t : ZMod n) + 1 := by
      intro t; push_cast; ring
    rcases ih (fun t ht => h t (by omega)) with hu | hd
    · rcases h m (by omega) with hs | hs
      · left; intro t ht
        rcases Nat.lt_or_ge t (m + 1) with h' | h'
        · exact hu t (by omega)
        · obtain rfl : t = m + 1 := by omega
          have e := hu m le_rfl
          unfold up at hs
          rw [hpos, hs, e]; push_cast; ring
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · right; intro t ht
          rcases Nat.eq_zero_or_pos t with rfl | h'
          · simp
          · obtain rfl : t = 1 := by omega
            unfold dn at hs
            simp only [Nat.cast_zero, add_zero, Nat.cast_one] at hs ⊢
            linear_combination -hs
        · exfalso
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
          have e1 := hu (k + 1) le_rfl
          have e0 := hu k (by omega)
          unfold dn at hs
          have e2 : p (d + ((k + 1 : ℕ) : ZMod n) + 1) = p (d + (k : ZMod n)) := by
            rw [e0]; rw [e1] at hs; push_cast at hs ⊢; linear_combination -hs
          have e3 := p.injective e2
          apply h2
          push_cast at e3
          linear_combination e3
    · rcases h m (by omega) with hs | hs
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · left; intro t ht
          rcases Nat.eq_zero_or_pos t with rfl | h'
          · simp
          · obtain rfl : t = 1 := by omega
            unfold up at hs
            simp only [Nat.cast_zero, add_zero, Nat.cast_one] at hs ⊢
            exact hs
        · exfalso
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
          have e1 := hd (k + 1) le_rfl
          have e0 := hd k (by omega)
          unfold up at hs
          have e2 : p (d + ((k + 1 : ℕ) : ZMod n) + 1) = p (d + (k : ZMod n)) := by
            rw [e0, hs, e1]; push_cast; ring
          have e3 := p.injective e2
          apply h2
          push_cast at e3
          linear_combination e3
      · right; intro t ht
        rcases Nat.lt_or_ge t (m + 1) with h' | h'
        · exact hd t (by omega)
        · obtain rfl : t = m + 1 := by omega
          have e := hd m le_rfl
          unfold dn at hs
          rw [hpos]
          rw [e] at hs
          push_cast
          linear_combination -hs

/-- The shape of a seating with exactly two broken pairs: `L` values going up from `x`,
then the other values going down from `x - 1`. -/
def Form (p : Equiv.Perm (ZMod n)) (c : ZMod n) (L : ℕ) (x : ZMod n) : Prop :=
  (∀ t : ℕ, t < L → p (c + t) = x + t) ∧
    (∀ t : ℕ, t < n - L → p (c + L + t) = x - 1 - t)

lemma form_kept (hn : 4 ≤ n) {p : Equiv.Perm (ZMod n)} {c x : ZMod n} {L : ℕ} (hL : 2 ≤ L)
    (hL' : L ≤ n - 2) (h : Form p c L x) (i : ZMod n) :
    (up p i ∨ dn p i) ↔ (i ≠ c + ((L - 1 : ℕ) : ZMod n) ∧ i ≠ c - 1) := by
  obtain ⟨s, hs, rfl⟩ := cover c i
  have hc0 := h.1 0 (by omega)
  have hl0 := h.2 0 (by omega)
  simp only [Nat.cast_zero, add_zero, sub_zero] at hc0 hl0
  by_cases h1 : s + 1 < L
  · have e0 := h.1 s (by omega)
    have e1 := h.1 (s + 1) h1
    have hu : up p (c + s) := by
      unfold up
      rw [show c + (s : ZMod n) + 1 = c + ((s + 1 : ℕ) : ZMod n) by push_cast; ring, e1, e0]
      push_cast; ring
    refine iff_of_true (Or.inl hu) ⟨?_, ?_⟩
    · intro e
      have := ci hs (by omega) (add_left_cancel e)
      omega
    · intro e
      have : ((s + 1 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination e
      exact cz (by omega) (by omega) this
  by_cases h2 : s + 1 = L
  · have e0 := h.1 s (by omega)
    have es : (s : ZMod n) = (L : ZMod n) - 1 := by
      rw [← h2]; push_cast; ring
    have e1 : p (c + (s : ZMod n) + 1) = x - 1 := by
      rw [show c + (s : ZMod n) + 1 = c + L by rw [es]; ring]; exact hl0
    refine iff_of_false ?_ ?_
    · rintro (hu | hd)
      · unfold up at hu
        rw [e1, e0] at hu
        have : ((L + 1 : ℕ) : ZMod n) = 0 := by push_cast; rw [es] at hu; linear_combination -hu
        exact cz (by omega) (by omega) this
      · unfold dn at hd
        rw [e1, e0] at hd
        exact cz (n := n) (t := s) (by omega) (by omega) (by linear_combination hd)
    · intro hh
      apply hh.1
      rw [← h2]; simp
  by_cases h3 : s + 1 < n
  · obtain ⟨t, rfl⟩ : ∃ t, s = L + t := ⟨s - L, by omega⟩
    have e0 := h.2 t (by omega)
    have e1 := h.2 (t + 1) (by omega)
    have hd : dn p (c + ((L + t : ℕ) : ZMod n)) := by
      unfold dn
      rw [show c + ((L + t : ℕ) : ZMod n) + 1 = c + L + ((t + 1 : ℕ) : ZMod n) by push_cast; ring,
        show c + ((L + t : ℕ) : ZMod n) = c + L + (t : ZMod n) by push_cast; ring, e1, e0]
      push_cast; ring
    refine iff_of_true (Or.inr hd) ⟨?_, ?_⟩
    · intro e
      have := ci hs (by omega) (add_left_cancel e)
      omega
    · intro e
      have : ((L + t + 1 : ℕ) : ZMod n) = 0 := by push_cast at e ⊢; linear_combination e
      exact cz (by omega) (by omega) this
  · have hs' : s = L + (n - L - 1) := by omega
    have hz : (s : ZMod n) + 1 = 0 := by
      have := csplit (n := n) (a := s) (b := 1) (by omega)
      simpa using this
    have e0 := h.2 (n - L - 1) (by omega)
    have hpos : c + (L : ZMod n) + ((n - L - 1 : ℕ) : ZMod n) = c + (s : ZMod n) := by
      rw [hs']; push_cast; ring
    rw [hpos] at e0
    have e1 : p (c + (s : ZMod n) + 1) = x := by
      rw [show c + (s : ZMod n) + 1 = c by linear_combination hz]; exact hc0
    have hq : ((n - L - 1 : ℕ) : ZMod n) = -(L : ZMod n) - 1 := by
      have := csplit (n := n) (a := n - L - 1) (b := L + 1) (by omega)
      push_cast at this ⊢
      linear_combination this
    refine iff_of_false ?_ ?_
    · rintro (hu | hd)
      · unfold up at hu
        rw [e1, e0, hq] at hu
        exact cz (n := n) (t := L + 1) (by omega) (by omega) (by push_cast; linear_combination -hu)
      · unfold dn at hd
        rw [e1, e0, hq] at hd
        exact cz (n := n) (t := L - 1) (by omega) (by omega)
          (by rw [Nat.cast_sub (by omega)]; push_cast; linear_combination hd)
    · intro hh
      apply hh.2
      linear_combination hz

end zmod

section zmod2
variable {n : ℕ} [NeZero n]

open Classical in
/-- The number of seats that keep their pair. -/
noncomputable def keptZ (p : Equiv.Perm (ZMod n)) : ℕ :=
  (Finset.univ.filter (fun i => p (i + 1) = p i + 1 ∨ p i = p (i + 1) + 1)).card

lemma form_card (hn : 4 ≤ n) {p : Equiv.Perm (ZMod n)} {c x : ZMod n} {L : ℕ} (hL : 2 ≤ L)
    (hL' : L ≤ n - 2) (h : Form p c L x) : keptZ p = n - 2 := by
  classical
  unfold keptZ
  have e : (Finset.univ.filter (fun i => p (i + 1) = p i + 1 ∨ p i = p (i + 1) + 1))
      = (Finset.univ.erase (c + ((L - 1 : ℕ) : ZMod n))).erase (c - 1) := by
    ext i
    have := form_kept hn hL hL' h i
    unfold up dn at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [this, and_comm]
  have hne : c - 1 ≠ c + ((L - 1 : ℕ) : ZMod n) := by
    intro e'
    apply cz (n := n) (t := L) (by omega) (by omega)
    rw [Nat.cast_sub (by omega)] at e'
    push_cast at e'
    linear_combination -e'
  rw [e, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  omega

lemma form_ext {p q : Equiv.Perm (ZMod n)} {c x : ZMod n} {L : ℕ} (hL : L ≤ n)
    (h : Form p c L x) (h' : Form q c L x) : p = q := by
  ext j
  obtain ⟨s, hs, rfl⟩ := cover c j
  by_cases h1 : s < L
  · rw [h.1 s h1, h'.1 s h1]
  · obtain ⟨t, rfl⟩ : ∃ t, s = L + t := ⟨s - L, by omega⟩
    have e : c + ((L + t : ℕ) : ZMod n) = c + L + (t : ZMod n) := by push_cast; ring
    rw [e, h.2 t (by omega), h'.2 t (by omega)]

lemma form_unique (hn : 4 ≤ n) {p : Equiv.Perm (ZMod n)} {c x c' x' : ZMod n} {L L' : ℕ}
    (hL : 2 ≤ L) (hL' : L ≤ n - 2) (hM : 2 ≤ L') (hM' : L' ≤ n - 2)
    (h : Form p c L x) (h' : Form p c' L' x') : c = c' ∧ L = L' ∧ x = x' := by
  have k := form_kept hn hL hL' h
  have k' := form_kept hn hM hM' h'
  have upc : ∀ {c x : ZMod n} {L : ℕ}, 2 ≤ L → Form p c L x → up p c := by
    intro c x L hL h
    have e0 := h.1 0 (by omega)
    have e1 := h.1 1 (by omega)
    simp only [Nat.cast_zero, add_zero, Nat.cast_one] at e0 e1
    unfold up
    rw [e1, e0]
  have dnc : dn p (c + L) := by
    have e0 := h.2 0 (by omega)
    have e1 := h.2 1 (by omega)
    simp only [Nat.cast_zero, add_zero, Nat.cast_one, sub_zero] at e0 e1
    unfold dn
    rw [e1, e0]; ring
  have hcast : ∀ L : ℕ, 1 ≤ L → ((L - 1 : ℕ) : ZMod n) = (L : ZMod n) - 1 := by
    intro L hL; rw [Nat.cast_sub hL]; simp
  have hc : c = c' := by
    have b1 : ¬ (up p (c' - 1) ∨ dn p (c' - 1)) := by
      rw [k']; intro hh; exact hh.2 rfl
    rw [k] at b1
    by_contra hcc
    have : c' - 1 = c + ((L - 1 : ℕ) : ZMod n) := by
      by_contra h1
      apply b1
      refine ⟨h1, fun h2 => hcc ?_⟩
      linear_combination -h2
    rw [hcast L (by omega)] at this
    have e : c' = c + L := by linear_combination this
    have u := upc hM h'
    rw [e] at u
    exact not_both (by omega) p _ ⟨u, dnc⟩
  subst hc
  have hx : x = x' := by
    have e0 := h.1 0 (by omega)
    have e0' := h'.1 0 (by omega)
    rw [e0] at e0'
    simpa using e0'
  refine ⟨rfl, ?_, hx⟩
  have b2 : ¬ (up p (c + ((L' - 1 : ℕ) : ZMod n)) ∨ dn p (c + ((L' - 1 : ℕ) : ZMod n))) := by
    rw [k']; intro hh; exact hh.1 rfl
  rw [k] at b2
  by_contra hLL
  apply b2
  refine ⟨fun e => hLL ?_, fun e => ?_⟩
  · have := ci (n := n) (by omega) (by omega) (add_left_cancel e)
    omega
  · rw [hcast L' (by omega)] at e
    exact cz (n := n) (t := L') (by omega) (by omega) (by linear_combination e)

lemma form_exists (c x : ZMod n) (L : ℕ) (hL : L ≤ n) : ∃ p : Equiv.Perm (ZMod n), Form p c L x := by
  let π : ℕ → ℕ := fun s => if s < L then s else n - 1 + L - s
  let f : ZMod n → ZMod n := fun i => x + ((π (i - c).val : ℕ) : ZMod n)
  have hπ : ∀ s, s < n → π s < n := by
    intro s hs
    simp only [π]
    split_ifs <;> omega
  have hπi : ∀ s s', s < n → s' < n → π s = π s' → s = s' := by
    intro s s' hs hs' e
    simp only [π] at e
    split_ifs at e <;> omega
  have hinj : Function.Injective f := by
    intro i j hij
    simp only [f] at hij
    have e1 := ci (hπ _ (ZMod.val_lt _)) (hπ _ (ZMod.val_lt _)) (add_left_cancel hij)
    have e2 := hπi _ _ (ZMod.val_lt _) (ZMod.val_lt _) e1
    have e3 := ZMod.val_injective n e2
    exact sub_left_injective e3
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), ?_, ?_⟩
  · intro t ht
    show f (c + t) = x + t
    simp only [f]
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
    simp only [π]
    rw [if_pos ht]
  · intro t ht
    show f (c + L + t) = x - 1 - t
    simp only [f]
    rw [show c + (L : ZMod n) + (t : ZMod n) - c = ((L + t : ℕ) : ZMod n) by push_cast; ring,
      ZMod.val_natCast_of_lt (by omega)]
    simp only [π]
    rw [if_neg (by omega)]
    have := csplit (n := n) (a := n - 1 + L - (L + t)) (b := t + 1) (by omega)
    push_cast at this
    linear_combination this

end zmod2

section classify
variable {n : ℕ} [NeZero n]

/-- Every seating with exactly two broken pairs has the two-run shape. -/
lemma classify (hn : 4 ≤ n) (p : Equiv.Perm (ZMod n)) (h : keptZ p = n - 2) :
    ∃ (c : ZMod n) (L : ℕ) (x : ZMod n), 2 ≤ L ∧ L ≤ n - 2 ∧ Form p c L x := by
  classical
  have hn3 : 3 ≤ n := by omega
  unfold keptZ at h
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod n)))
    (fun i => p (i + 1) = p i + 1 ∨ p i = p (i + 1) + 1)
  rw [h, Finset.card_univ, ZMod.card] at hsum
  have h2 : (Finset.univ.filter (fun i => ¬ (p (i + 1) = p i + 1 ∨ p i = p (i + 1) + 1))).card
      = 2 := by omega
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.1 h2
  have hkept : ∀ i, i ≠ a → i ≠ b → up p i ∨ dn p i := by
    intro i ha hb
    by_contra hh
    have : i ∈ Finset.univ.filter (fun i => ¬ (p (i + 1) = p i + 1 ∨ p i = p (i + 1) + 1)) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩
    rw [hset] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    tauto
  have hbrk : ¬ (up p b ∨ dn p b) := by
    have : b ∈ Finset.univ.filter (fun i => ¬ (p (i + 1) = p i + 1 ∨ p i = p (i + 1) + 1)) := by
      rw [hset]; simp
    exact (Finset.mem_filter.1 this).2
  have hnu : ¬ up p b := fun hh => hbrk (Or.inl hh)
  have hnd : ¬ dn p b := fun hh => hbrk (Or.inr hh)
  obtain ⟨L, hLn, hbL⟩ := cover a b
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with rfl | hpos
    · exfalso; apply hab; rw [hbL]; simp
    · exact hpos
  have hLc : ((L - 1 : ℕ) : ZMod n) = (L : ZMod n) - 1 := by rw [Nat.cast_sub hL1]; simp
  set c : ZMod n := a + 1 with hc
  have hbpos : b = c + ((L - 1 : ℕ) : ZMod n) := by rw [hLc, hbL, hc]; ring
  have hb1 : b + 1 = c + L := by rw [hbL, hc]; ring
  have keptA : ∀ t : ℕ, t < L - 1 → up p (c + t) ∨ dn p (c + t) := by
    intro t ht
    apply hkept
    · intro e
      exact cz (n := n) (t := t + 1) (by omega) (by omega) (by push_cast; rw [hc] at e; linear_combination e)
    · intro e
      have : ((t + 1 : ℕ) : ZMod n) = (L : ZMod n) := by
        push_cast; rw [hc, hbL] at e; linear_combination e
      have := ci (n := n) (by omega) hLn this
      omega
  have keptB : ∀ t : ℕ, t < n - L - 1 → up p (c + L + t) ∨ dn p (c + L + t) := by
    intro t ht
    apply hkept
    · intro e
      exact cz (n := n) (t := L + t + 1) (by omega) (by omega)
        (by push_cast; rw [hc] at e; linear_combination e)
    · intro e
      exact cz (n := n) (t := t + 1) (by omega) (by omega)
        (by push_cast; rw [hc, hbL] at e; linear_combination e)
  have rA := run hn3 p c (L - 1) keptA
  have rB := run hn3 p (c + L) (n - L - 1) keptB
  have cov : ∀ y : ZMod n, (∃ s : ℕ, s < L ∧ y = p (c + s)) ∨
      (∃ t : ℕ, t < n - L ∧ y = p (c + L + t)) := by
    intro y
    obtain ⟨s, hs, hj⟩ := cover c (p.symm y)
    have hy : y = p (c + s) := by rw [← hj]; simp
    by_cases h1 : s < L
    · exact Or.inl ⟨s, h1, hy⟩
    · refine Or.inr ⟨s - L, by omega, ?_⟩
      rw [hy]; congr 1
      have : ((s : ℕ) : ZMod n) = ((L + (s - L) : ℕ) : ZMod n) := by congr 1; omega
      rw [this]; push_cast; ring
  have hinj : ∀ s : ℕ, s < L → p (c + s) ≠ p (c + L) := by
    intro s hs e
    have := ci (n := n) (by omega) hLn (add_left_cancel (p.injective e))
    omega
  have tz : ∀ t : ℕ, t < n - L → ((t : ZMod n) + 1 ≠ 0) := by
    intro t ht e
    exact cz (n := n) (t := t + 1) (by omega) (by omega) (by push_cast; exact e)
  have hpb1 : p (b + 1) = p (c + L) := by rw [hb1]
  have hLn0 : (L : ZMod n) + ((n - L : ℕ) : ZMod n) = 0 := csplit (by omega)
  rcases rA with hA | hA <;> rcases rB with hB | hB
  · -- up, up
    exfalso
    have hpb : p b = p c + ((L - 1 : ℕ) : ZMod n) := by rw [hbpos]; exact hA (L - 1) le_rfl
    rcases cov (p (c + L) - 1) with ⟨s, hs, e⟩ | ⟨t, ht, e⟩
    · rw [hA s (by omega)] at e
      by_cases h1 : s + 1 < L
      · apply hinj (s + 1) h1
        rw [hA (s + 1) (by omega)]; push_cast; linear_combination -e
      · have hs' : s = L - 1 := by omega
        subst hs'
        apply hnu
        unfold up
        rw [hpb1, hpb]; linear_combination e
    · rw [hB t (by omega)] at e
      exact tz t ht (by linear_combination -e)
  · -- up, down
    have hpb : p b = p c + ((L - 1 : ℕ) : ZMod n) := by rw [hbpos]; exact hA (L - 1) le_rfl
    rcases cov (p (c + L) + 1) with ⟨s, hs, e⟩ | ⟨t, ht, e⟩
    · rw [hA s (by omega)] at e
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · have hw : p (c + L) = p c - 1 := by push_cast at e; linear_combination e
        have hL2 : 2 ≤ L := by
          by_contra hlt
          have hL : L = 1 := by omega
          subst hL
          apply hnd
          unfold dn
          rw [hpb1, hpb, hw]; simp
        have hLn2 : L ≤ n - 2 := by
          by_contra hlt
          have hL : L + 1 = n := by omega
          apply hnu
          unfold up
          have := csplit (n := n) (a := L) (b := 1) hL
          rw [hpb1, hpb, hw, hLc]
          push_cast at this
          linear_combination -this
        refine ⟨c, L, p c, hL2, hLn2, fun t ht => hA t (by omega), fun t ht => ?_⟩
        rw [hB t (by omega), hw]
      · exfalso
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        apply hinj s' (by omega)
        rw [hA s' (by omega)]; push_cast at e; linear_combination -e
    · exfalso
      rw [hB t (by omega)] at e
      exact tz t ht (by linear_combination e)
  · -- down, up
    have hpb : p b = p c - ((L - 1 : ℕ) : ZMod n) := by rw [hbpos]; exact hA (L - 1) le_rfl
    rcases cov (p (c + L) - 1) with ⟨s, hs, e⟩ | ⟨t, ht, e⟩
    · rw [hA s (by omega)] at e
      rcases Nat.eq_zero_or_pos s with rfl | hpos
      · have hw : p (c + L) = p c + 1 := by push_cast at e; linear_combination e
        have hL2 : 2 ≤ L := by
          by_contra hlt
          have hL : L = 1 := by omega
          subst hL
          apply hnu
          unfold up
          rw [hpb1, hpb, hw]; simp
        have hLn2 : L ≤ n - 2 := by
          by_contra hlt
          have hL : L + 1 = n := by omega
          apply hnd
          unfold dn
          have := csplit (n := n) (a := L) (b := 1) hL
          rw [hpb1, hpb, hw, hLc]
          push_cast at this
          linear_combination -this
        refine ⟨c + L, n - L, p (c + L), by omega, by omega, fun t ht => hB t (by omega),
          fun t ht => ?_⟩
        have ht' : t < L := by omega
        rw [show c + (L : ZMod n) + ((n - L : ℕ) : ZMod n) + (t : ZMod n) = c + t by
          linear_combination hLn0, hA t (by omega), hw]
        ring
      · exfalso
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        apply hinj s' (by omega)
        rw [hA s' (by omega)]; push_cast at e; linear_combination -e
    · exfalso
      rw [hB t (by omega)] at e
      exact tz t ht (by linear_combination -e)
  · -- down, down
    exfalso
    have hpb : p b = p c - ((L - 1 : ℕ) : ZMod n) := by rw [hbpos]; exact hA (L - 1) le_rfl
    rcases cov (p (c + L) + 1) with ⟨s, hs, e⟩ | ⟨t, ht, e⟩
    · rw [hA s (by omega)] at e
      by_cases h1 : s + 1 < L
      · apply hinj (s + 1) h1
        rw [hA (s + 1) (by omega)]; push_cast; linear_combination -e
      · have hs' : s = L - 1 := by omega
        subst hs'
        apply hnd
        unfold dn
        rw [hpb1, hpb]; linear_combination -e
    · rw [hB t (by omega)] at e
      exact tz t ht (by linear_combination e)

end classify

section count
variable {n : ℕ} [NeZero n]

open Classical in
/-- Seatings on `ZMod n` with `k` kept pairs. -/
noncomputable def entryZ (n k : ℕ) [NeZero n] : ℕ :=
  (Finset.univ.filter (fun p : Equiv.Perm (ZMod n) => keptZ p = k)).card

theorem countZ (hn : 4 ≤ n) : entryZ n (n - 2) = n ^ 2 * (n - 3) := by
  classical
  unfold entryZ
  have ex : ∀ a : ZMod n × ℕ × ZMod n, ∃ p : Equiv.Perm (ZMod n),
      a.2.1 ≤ n → Form p a.1 a.2.1 a.2.2 := by
    intro a
    by_cases h : a.2.1 ≤ n
    · obtain ⟨p, hp⟩ := form_exists a.1 a.2.2 a.2.1 h
      exact ⟨p, fun _ => hp⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose g hg using ex
  have hcard : ((Finset.univ : Finset (ZMod n)) ×ˢ
      (Finset.Icc 2 (n - 2) ×ˢ (Finset.univ : Finset (ZMod n)))).card = n ^ 2 * (n - 3) := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, ZMod.card, Nat.card_Icc]
    have : n - 2 + 1 - 2 = n - 3 := by omega
    rw [this]; ring
  rw [← hcard]
  symm
  refine Finset.card_bij (fun a _ => g a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and, and_true] at ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      form_card hn ha.1 ha.2 (hg a (by omega))⟩
  · intro a ha a' ha' e
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and, and_true] at ha ha'
    have h1 := hg a (by omega)
    have h2 := hg a' (by omega)
    rw [e] at h1
    obtain ⟨e1, e2, e3⟩ := form_unique hn ha.1 ha.2 ha'.1 ha'.2 h1 h2
    exact Prod.ext e1 (Prod.ext e2 e3)
  · intro p hp
    obtain ⟨c, L, x, hL, hL', hF⟩ := classify hn p (Finset.mem_filter.1 hp).2
    refine ⟨(c, L, x), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and, and_true]
      exact ⟨hL, hL'⟩
    · exact form_ext (L := L) (by omega) (hg (c, L, x) (by show L ≤ n; omega)) hF

end count

section perms
variable {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] in
lemma ex_perm {y z y' z' : α} (hyz : y ≠ z) (hyz' : y' ≠ z') :
    ∃ τ : Equiv.Perm α, τ y = y' ∧ τ z = z' := by
  have hz1 : Equiv.swap y y' z ≠ y' := by
    intro e
    have : Equiv.swap y y' z = Equiv.swap y y' y := by rw [e, Equiv.swap_apply_left]
    exact hyz ((Equiv.swap y y').injective this).symm
  refine ⟨Equiv.swap (Equiv.swap y y' z) z' * Equiv.swap y y', ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hz1) hyz']
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

lemma pair_const {a b y z y' z' : α} (hyz : y ≠ z) (hyz' : y' ≠ z') :
    (Finset.univ.filter (fun p : Equiv.Perm α => p a = y ∧ p b = z)).card
      = (Finset.univ.filter (fun p : Equiv.Perm α => p a = y' ∧ p b = z')).card := by
  obtain ⟨τ, h1, h2⟩ := ex_perm hyz hyz'
  refine Finset.card_equiv (Equiv.mulLeft τ) ?_
  intro p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft,
    Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨e1, e2⟩; exact ⟨by rw [e1, h1], by rw [e2, h2]⟩
  · rintro ⟨e1, e2⟩
    exact ⟨τ.injective (by rw [e1, h1]), τ.injective (by rw [e2, h2])⟩

lemma pair_count {a b y z : α} (hab : a ≠ b) (hyz : y ≠ z) :
    (Finset.univ.filter (fun p : Equiv.Perm α => p a = y ∧ p b = z)).card
      * (Fintype.card α * (Fintype.card α - 1)) = (Fintype.card α).factorial := by
  have h1 : (Finset.univ : Finset (Equiv.Perm α)).card = (Fintype.card α).factorial := by
    rw [Finset.card_univ, Fintype.card_perm]
  have h3 : (Finset.univ : Finset (Equiv.Perm α)).card
      = ∑ q ∈ (Finset.univ : Finset α).offDiag,
        (Finset.univ.filter (fun p : Equiv.Perm α => (p a, p b) = q)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_coe.2 (Finset.mem_offDiag.2
      ⟨Finset.mem_univ _, Finset.mem_univ _, fun e => hab (p.injective e)⟩))
  have h2 : ∀ q ∈ (Finset.univ : Finset α).offDiag,
      (Finset.univ.filter (fun p : Equiv.Perm α => (p a, p b) = q)).card
        = (Finset.univ.filter (fun p : Equiv.Perm α => p a = y ∧ p b = z)).card := by
    rintro ⟨y', z'⟩ hq
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hq
    simp only [Prod.mk.injEq]
    exact pair_const hq hyz
  rw [← h1, h3, Finset.sum_congr rfl h2, Finset.sum_const, Finset.offDiag_card, Finset.card_univ,
    smul_eq_mul, Nat.mul_sub, mul_one, mul_comm]

lemma shift_count {a b : α} (hab : a ≠ b) (σ : α → α) (hσ : ∀ y, σ y ≠ y) :
    (Finset.univ.filter (fun p : Equiv.Perm α => p b = σ (p a))).card * (Fintype.card α - 1)
      = (Fintype.card α).factorial := by
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨a⟩
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Equiv.Perm α => p a)
    (t := (Finset.univ : Finset α)) (fun p _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  have h2 : ∀ y ∈ (Finset.univ : Finset α),
      ((Finset.univ.filter (fun p : Equiv.Perm α => p b = σ (p a))).filter
        (fun p => p a = y)).card * (Fintype.card α * (Fintype.card α - 1))
        = (Fintype.card α).factorial := by
    intro y _
    rw [← pair_count (a := a) (b := b) (y := y) (z := σ y) hab (hσ y).symm]
    congr 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e1, e2⟩; exact ⟨e2, by rw [e1, e2]⟩
    · rintro ⟨e1, e2⟩; exact ⟨by rw [e2, e1], e1⟩
  calc Fintype.card α * ((∑ y ∈ (Finset.univ : Finset α),
        ((Finset.univ.filter (fun p : Equiv.Perm α => p b = σ (p a))).filter
          (fun p => p a = y)).card) * (Fintype.card α - 1))
      = ∑ y ∈ (Finset.univ : Finset α),
        ((Finset.univ.filter (fun p : Equiv.Perm α => p b = σ (p a))).filter
          (fun p => p a = y)).card * (Fintype.card α * (Fintype.card α - 1)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _; ring
    _ = Fintype.card α * (Fintype.card α).factorial := by
        rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_univ, smul_eq_mul]

end perms

section mean
open OMA.S_oeis_a326390_c2
variable {n : ℕ} [NeZero n]

/-- Summed over all seatings, the kept pairs number `2 n n! / (n - 1)`. -/
lemma kept_total (hn : 3 ≤ n) :
    (∑ p : Equiv.Perm (ZMod n), keptZ p) * (n - 1) = n * (2 * n.factorial) := by
  classical
  have h1 : (1 : ZMod n) ≠ 0 := by
    have := cz (n := n) (t := 1) (by norm_num) (by omega)
    simpa using this
  have hc : Fintype.card (ZMod n) = n := ZMod.card n
  have hterm : ∀ i : ZMod n,
      (Finset.univ.filter (fun p : Equiv.Perm (ZMod n) =>
        p (i + 1) = p i + 1 ∨ p i = p (i + 1) + 1)).card * (n - 1) = 2 * n.factorial := by
    intro i
    have hi : i ≠ i + 1 := by
      intro e; apply h1; linear_combination -e
    have hσ : ∀ y : ZMod n, y + 1 ≠ y := by
      intro y e; apply h1; linear_combination e
    have hu := shift_count (a := i) (b := i + 1) hi (fun y => y + 1) hσ
    have hd := shift_count (a := i + 1) (b := i) hi.symm (fun y => y + 1) hσ
    rw [hc] at hu hd
    rw [Finset.filter_or, Finset.card_union_of_disjoint, add_mul, hu, hd, two_mul]
    rw [Finset.disjoint_filter]
    intro p _ e1 e2
    exact not_both hn p i ⟨e1, e2⟩
  have hswap : ∑ p : Equiv.Perm (ZMod n), keptZ p
      = ∑ i : ZMod n, (Finset.univ.filter (fun p : Equiv.Perm (ZMod n) =>
        p (i + 1) = p i + 1 ∨ p i = p (i + 1) + 1)).card := by
    unfold keptZ
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, Finset.sum_mul, Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const,
    Finset.card_univ, hc, smul_eq_mul]

lemma kept_bridge (m : ℕ) (p : Equiv.Perm (Fin (m + 1))) :
    kept p = keptZ (n := m + 1) p := by
  unfold kept keptZ
  simp only [finRotate_apply]
  congr

lemma entry_bridge (m k : ℕ) : entry (m + 1) k = entryZ (m + 1) k := by
  unfold entry entryZ
  refine Finset.card_bij (fun p _ => p) ?_ ?_ ?_
  · intro p hp
    have hp' := (Finset.mem_filter.1 hp).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (kept_bridge m p).symm.trans hp'⟩
  · intro p _ q _ h; exact h
  · intro p hp
    have hp' := (Finset.mem_filter.1 hp).2
    exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, (kept_bridge m p).trans hp'⟩, rfl⟩

lemma sum_bridge (m : ℕ) : ∑ p : Equiv.Perm (Fin (m + 1)), kept p
    = ∑ p : Equiv.Perm (ZMod (m + 1)), keptZ p := by
  refine Finset.sum_bij (fun p _ => p) ?_ ?_ ?_ ?_
  · intro p _; exact Finset.mem_univ _
  · intro p _ q _ h; exact h
  · intro p _; exact ⟨p, Finset.mem_univ _, rfl⟩
  · intro p _; exact kept_bridge m p

omit [NeZero n] in
lemma sum_entry (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), k * entry n k = ∑ p : Equiv.Perm (Fin n), kept p := by
  have hle : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), kept p ∈ Finset.range (n + 1) := by
    intro p _
    rw [Finset.mem_range]
    have : kept p ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hle (fun p => kept p)]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.1 hp).2), Finset.sum_const,
    smul_eq_mul, entry, mul_comm]

theorem mean_eq (n : ℕ) (hn : 3 ≤ n) : mean n = 2 / ((n : ℝ) - 1) + 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hT := kept_total (n := m + 1) hn
  rw [← sum_bridge, ← sum_entry] at hT
  have hT' : ((∑ k ∈ Finset.range (m + 1 + 1), k * entry (m + 1) k : ℕ) : ℝ)
      * (((m + 1 : ℕ) : ℝ) - 1) = ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1).factorial : ℝ)) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hT
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at this
    push_cast at this ⊢
    exact this
  have hn1 : (((m + 1 : ℕ) : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1)
    intro e; linarith
  have hF : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
  unfold mean
  have hcast : (∑ k ∈ Finset.range (m + 1 + 1), (k : ℝ) * (entry (m + 1) k : ℝ))
      = ((∑ k ∈ Finset.range (m + 1 + 1), k * entry (m + 1) k : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast, div_eq_iff hF]
  apply mul_right_cancel₀ hn1
  rw [hT']
  field_simp
  ring

theorem mean_lim : Filter.Tendsto mean Filter.atTop (nhds 2) := by
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) - 1) Filter.atTop Filter.atTop := by
    have := Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ)
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [sub_eq_add_neg] using this
  have h2 := ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop h1).add_const 2
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  exact (mean_eq n hn).symm

theorem near_diag (n : ℕ) (hn : 3 < n) : entry n (n - 2) = n ^ 2 * (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [entry_bridge]
  exact countZ (n := m + 1) (by omega)

theorem quartic_fails :
    ¬ (∀ n : ℕ, 4 < n → (entry n (n - 3) : ℚ) =
      3 / 4 * (n : ℚ) ^ 4 + 6 * (n : ℚ) ^ 3 + 2 / 3 * (n : ℚ) ^ 2 - 14 * (n : ℚ) + 6) := by
  intro h
  have h5 := h 5 (by norm_num)
  have h6 : ((12 * entry 5 (5 - 3) : ℕ) : ℚ) = ((14057 : ℕ) : ℚ) := by
    push_cast; rw [h5]; norm_num
  have h7 : 12 * entry 5 (5 - 3) = 14057 := Nat.cast_injective h6
  omega

end mean
end A326390Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a326390_c2.main :=
  ⟨⟨A326390Proof.mean_eq, A326390Proof.mean_lim⟩, A326390Proof.near_diag,
    A326390Proof.quartic_fails⟩
