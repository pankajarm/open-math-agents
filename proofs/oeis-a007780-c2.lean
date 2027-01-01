import OMAStatements.S_oeis_a007780_c2
import Mathlib

namespace Tchuka
open OMA.S_oeis_a007780_c2

lemma sow_left (q : ℕ) : ∀ (r a b c : ℕ), sow (3 * q + r) .left ⟨a, b, c⟩ = sow r .left ⟨a + q, b + q, c + q⟩ := by
  induction q with
  | zero => intro r a b c; simp
  | succ q ih =>
    intro r a b c
    have : 3 * (q + 1) + r = (3 * q + r) + 1 + 1 + 1 := by ring
    rw [this]
    simp only [sow, Place.next, Board.drop]
    rw [ih]
    congr 2 <;> ring

lemma sow_right (q : ℕ) : ∀ (r a b c : ℕ), sow (3 * q + r) .right ⟨a, b, c⟩ = sow r .right ⟨a + q, b + q, c + q⟩ := by
  induction q with
  | zero => intro r a b c; simp
  | succ q ih =>
    intro r a b c
    have : 3 * (q + 1) + r = (3 * q + r) + 1 + 1 + 1 := by ring
    rw [this]
    simp only [sow, Place.next, Board.drop]
    rw [ih]
    congr 2 <;> ring

/-- last place after sowing -/
def lastP : Bool → ℕ → Place
  | true, 0 => .left
  | true, 1 => .right
  | true, _ => .ruma
  | false, 0 => .right
  | false, 1 => .ruma
  | false, _ => .left

def pl : Bool → Place
  | true => .left
  | false => .right

lemma sf_left (a b c : ℕ) : sowFrom ⟨a, b, c⟩ .left = (lastP true (a % 3), ⟨a / 3, b + (a + 2) / 3, c + (a + 1) / 3⟩) := by
  have h := sow_left (a / 3) (a % 3) 0 b c
  rw [Nat.div_add_mod] at h
  simp only [sowFrom, Board.count, Board.lift]
  rw [h]
  have h3 : a % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h] <;> simp [sow, Place.next, Board.drop, lastP] <;> omega

lemma sf_right (a b c : ℕ) : sowFrom ⟨a, b, c⟩ .right = (lastP false (b % 3), ⟨a + (b + 1) / 3, b / 3, c + (b + 2) / 3⟩) := by
  have h := sow_right (b / 3) (b % 3) a 0 c
  rw [Nat.div_add_mod] at h
  simp only [sowFrom, Board.count, Board.lift]
  rw [h]
  have h3 : b % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h] <;> simp [sow, Place.next, Board.drop, lastP] <;> omega

lemma turn_iff (h : Board) (p : Place) (h' : Board) : Turn h p h' ↔
    ((sowFrom h p).1 = .ruma ∧ h' = (sowFrom h p).2) ∨
    ((sowFrom h p).1 ≠ .ruma ∧ 2 ≤ (sowFrom h p).2.count (sowFrom h p).1 ∧
      Turn (sowFrom h p).2 (sowFrom h p).1 h') := by
  constructor
  · intro t
    cases t with
    | stop _ _ h1 => exact Or.inl ⟨h1, rfl⟩
    | relay _ _ _ h1 h2 h3 => exact Or.inr ⟨h1, h2, h3⟩
  · rintro (⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
    · exact Turn.stop _ _ h1
    · exact Turn.relay _ _ _ h1 h2 h3

lemma win_iff (h : Board) : Winnable h ↔ (h.left = 0 ∧ h.right = 0) ∨
    (∃ h', 0 < h.left ∧ Turn h .left h' ∧ Winnable h') ∨ (∃ h', 0 < h.right ∧ Turn h .right h' ∧ Winnable h') := by
  constructor
  · intro w
    cases w with
    | won _ h1 h2 => exact Or.inl ⟨h1, h2⟩
    | move _ p h' h1 h2 h3 h4 =>
      cases p with
      | left => exact Or.inr (Or.inl ⟨h', h2, h3, h4⟩)
      | right => exact Or.inr (Or.inr ⟨h', h2, h3, h4⟩)
      | ruma => exact absurd rfl h1
  · rintro (⟨h1, h2⟩ | ⟨h', h1, h2, h3⟩ | ⟨h', h1, h2, h3⟩)
    · exact .won _ h1 h2
    · exact .move _ .left h' (by simp) h1 h2 h3
    · exact .move _ .right h' (by simp) h1 h2 h3

/-! evaluator; the ruma is not tracked -/

lemma turn_left (a b c : ℕ) (h' : Board) : Turn ⟨a, b, c⟩ .left h' ↔
    (a % 3 = 2 ∧ h' = ⟨a / 3, b + (a + 2) / 3, c + (a + 1) / 3⟩) ∨
    (a % 3 = 0 ∧ 2 ≤ a / 3 ∧ Turn ⟨a / 3, b + (a + 2) / 3, c + (a + 1) / 3⟩ .left h') ∨
    (a % 3 = 1 ∧ 2 ≤ b + (a + 2) / 3 ∧ Turn ⟨a / 3, b + (a + 2) / 3, c + (a + 1) / 3⟩ .right h') := by
  rw [turn_iff, sf_left]
  have h3 : a % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h] <;> simp [lastP, Board.count]

lemma turn_right (a b c : ℕ) (h' : Board) : Turn ⟨a, b, c⟩ .right h' ↔
    (b % 3 = 1 ∧ h' = ⟨a + (b + 1) / 3, b / 3, c + (b + 2) / 3⟩) ∨
    (b % 3 = 0 ∧ 2 ≤ b / 3 ∧ Turn ⟨a + (b + 1) / 3, b / 3, c + (b + 2) / 3⟩ .right h') ∨
    (b % 3 = 2 ∧ 2 ≤ a + (b + 1) / 3 ∧ Turn ⟨a + (b + 1) / 3, b / 3, c + (b + 2) / 3⟩ .left h') := by
  rw [turn_iff, sf_right]
  have h3 : b % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h] <;> simp [lastP, Board.count]

/-- `go f m a b`: m = 0 choose, m = 1 sow left, m = 2 sow right. 0 = out of fuel, 1 = lost, 2 = winnable. -/
def go : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | f + 1, 0, a, b =>
      if a = 0 ∧ b = 0 then 2 else
      (fun x y => if x = 2 ∨ y = 2 then 2 else if x = 1 ∧ y = 1 then 1 else 0)
        (if a = 0 then 1 else go f 1 a b) (if b = 0 then 1 else go f 2 a b)
  | f + 1, 1, a, b =>
      if a % 3 = 2 then go f 0 (a / 3) (b + (a + 2) / 3)
      else if a % 3 = 0 then (if 2 ≤ a / 3 then go f 1 (a / 3) (b + (a + 2) / 3) else 1)
      else (if 2 ≤ b + (a + 2) / 3 then go f 2 (a / 3) (b + (a + 2) / 3) else 1)
  | f + 1, _ + 2, a, b =>
      if b % 3 = 1 then go f 0 (a + (b + 1) / 3) (b / 3)
      else if b % 3 = 0 then (if 2 ≤ b / 3 then go f 2 (a + (b + 1) / 3) (b / 3) else 1)
      else (if 2 ≤ a + (b + 1) / 3 then go f 1 (a + (b + 1) / 3) (b / 3) else 1)

def P : ℕ → Board → Prop
  | 0, h => Winnable h
  | 1, h => ∃ h', Turn h .left h' ∧ Winnable h'
  | _ + 2, h => ∃ h', Turn h .right h' ∧ Winnable h'

def Ok (x : ℕ) (p : Prop) : Prop := (x = 2 → p) ∧ (x = 1 → ¬ p)

lemma Ok.congr {x : ℕ} {p q : Prop} (h : Ok x p) (e : q ↔ p) : Ok x q := by
  unfold Ok at *; rw [e]; exact h

lemma ok1 {p : Prop} (h : ¬ p) : Ok 1 p := ⟨by norm_num, fun _ => h⟩

lemma go_ok (f : ℕ) : ∀ m a b c, Ok (go f m a b) (P m ⟨a, b, c⟩) := by
  induction f with
  | zero => intro m a b c; constructor <;> simp [go]
  | succ f ih =>
    intro m a b c
    match m with
    | 0 =>
      by_cases h0 : a = 0 ∧ b = 0
      · simp only [go, if_pos h0]
        exact ⟨fun _ => .won _ h0.1 h0.2, by norm_num⟩
      · have hx : Ok (if a = 0 then 1 else go f 1 a b) (0 < a ∧ P 1 ⟨a, b, c⟩) := by
          split_ifs with h
          · exact ok1 (by omega)
          · exact (ih 1 a b c).congr (and_iff_right (by omega))
        have hy : Ok (if b = 0 then 1 else go f 2 a b) (0 < b ∧ P 2 ⟨a, b, c⟩) := by
          split_ifs with h
          · exact ok1 (by omega)
          · exact (ih 2 a b c).congr (and_iff_right (by omega))
        have e : P 0 ⟨a, b, c⟩ ↔ (0 < a ∧ P 1 ⟨a, b, c⟩) ∨ (0 < b ∧ P 2 ⟨a, b, c⟩) := by
          simp only [P]
          rw [win_iff]
          simp only [h0, false_or, exists_and_left]
        simp only [go, if_neg h0]
        generalize (if a = 0 then 1 else go f 1 a b) = x at *
        generalize (if b = 0 then 1 else go f 2 a b) = y at *
        refine Ok.congr ?_ e
        unfold Ok at *
        split_ifs with h1 h2
        · exact ⟨fun _ => h1.imp hx.1 hy.1, by norm_num⟩
        · exact ⟨by norm_num, fun _ h => h.elim (hx.2 h2.1) (hy.2 h2.2)⟩
        · exact ⟨by norm_num, by norm_num⟩
    | 1 =>
      simp only [go]
      split_ifs with h1 h2 h3 h3
      · exact (ih 0 _ _ (c + (a + 1) / 3)).congr (by
          simp only [P]
          constructor
          · rintro ⟨h', t, w⟩
            rw [turn_left] at t
            rcases t with t | t | t
            · rwa [t.2] at w
            · exact absurd t.1 (by omega)
            · exact absurd t.1 (by omega)
          · intro w
            exact ⟨_, (turn_left _ _ _ _).2 (Or.inl ⟨h1, rfl⟩), w⟩)
      · exact (ih 1 _ _ (c + (a + 1) / 3)).congr (by
          simp only [P]; refine exists_congr fun h' => and_congr_left fun _ => ?_
          rw [turn_left]; simp [h2, h3])
      · exact ok1 (by
          simp only [P]
          rintro ⟨h', t, _⟩
          rw [turn_left] at t
          rcases t with t | t | t
          · exact absurd t.1 (by omega)
          · exact h3 t.2.1
          · exact absurd t.1 (by omega))
      · have h4 : a % 3 = 1 := by omega
        exact (ih 2 _ _ (c + (a + 1) / 3)).congr (by
          simp only [P]; refine exists_congr fun h' => and_congr_left fun _ => ?_
          rw [turn_left]; simp [h4, h3])
      · have h4 : a % 3 = 1 := by omega
        exact ok1 (by
          simp only [P]
          rintro ⟨h', t, _⟩
          rw [turn_left] at t
          rcases t with t | t | t
          · exact absurd t.1 (by omega)
          · exact absurd t.1 (by omega)
          · exact h3 t.2.1)
    | m + 2 =>
      simp only [go]
      split_ifs with h1 h2 h3 h3
      · exact (ih 0 _ _ (c + (b + 2) / 3)).congr (by
          simp only [P]
          constructor
          · rintro ⟨h', t, w⟩
            rw [turn_right] at t
            rcases t with t | t | t
            · rwa [t.2] at w
            · exact absurd t.1 (by omega)
            · exact absurd t.1 (by omega)
          · intro w
            exact ⟨_, (turn_right _ _ _ _).2 (Or.inl ⟨h1, rfl⟩), w⟩)
      · exact (ih 2 _ _ (c + (b + 2) / 3)).congr (by
          simp only [P]; refine exists_congr fun h' => and_congr_left fun _ => ?_
          rw [turn_right]; simp [h2, h3])
      · exact ok1 (by
          simp only [P]
          rintro ⟨h', t, _⟩
          rw [turn_right] at t
          rcases t with t | t | t
          · exact absurd t.1 (by omega)
          · exact h3 t.2.1
          · exact absurd t.1 (by omega))
      · have h4 : b % 3 = 2 := by omega
        exact (ih 1 _ _ (c + (b + 2) / 3)).congr (by
          simp only [P]; refine exists_congr fun h' => and_congr_left fun _ => ?_
          rw [turn_right]; simp [h4, h3])
      · have h4 : b % 3 = 2 := by omega
        exact ok1 (by
          simp only [P]
          rintro ⟨h', t, _⟩
          rw [turn_right] at t
          rcases t with t | t | t
          · exact absurd t.1 (by omega)
          · exact absurd t.1 (by omega)
          · exact h3 t.2.1)

lemma table : ∀ n < 201, go 60 0 n n =
    if n ∈ ([1, 2, 3, 6, 9, 11, 18, 20, 27, 30, 54, 81, 162, 168] : List ℕ) then 1 else 2 := by
  decide +kernel

lemma third (n : ℕ) (hn : n ≤ 200) :
    Losing n ↔ n ∈ ([1, 2, 3, 6, 9, 11, 18, 20, 27, 30, 54, 81, 162, 168] : List ℕ) := by
  have h := table n (by omega)
  have k := go_ok 60 0 n n 0
  rw [h] at k
  constructor
  · intro l
    by_contra hc
    rw [if_neg hc] at k
    exact l.2 (k.1 rfl)
  · intro hm
    rw [if_pos hm] at k
    refine ⟨?_, k.2 rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hm
    · exact h

/-! the two families -/

lemma noL (i : ℕ) : ∀ b c h', ¬ Turn ⟨3 ^ (i + 1), b, c⟩ .left h' := by
  induction i with
  | zero => intro b c h'; rw [turn_left]; norm_num
  | succ i ih =>
    intro b c h'
    have e : 3 ^ (i + 1 + 1) / 3 = 3 ^ (i + 1) := by rw [pow_succ]; omega
    have e2 : 3 ^ (i + 1 + 1) % 3 = 0 := by rw [pow_succ]; omega
    rw [turn_left, e, e2]
    rintro (h | h | h)
    · exact absurd h.1 (by norm_num)
    · exact ih _ _ _ h.2.2
    · exact absurd h.1 (by norm_num)

lemma noR (i : ℕ) : ∀ a c h', ¬ Turn ⟨a, 3 ^ (i + 1), c⟩ .right h' := by
  induction i with
  | zero => intro b c h'; rw [turn_right]; norm_num
  | succ i ih =>
    intro b c h'
    have e : 3 ^ (i + 1 + 1) / 3 = 3 ^ (i + 1) := by rw [pow_succ]; omega
    have e2 : 3 ^ (i + 1 + 1) % 3 = 0 := by rw [pow_succ]; omega
    rw [turn_right, e, e2]
    rintro (h | h | h)
    · exact absurd h.1 (by norm_num)
    · exact ih _ _ _ h.2.2
    · exact absurd h.1 (by norm_num)

lemma twoL (i : ℕ) : ∀ b c h', Turn ⟨2 * 3 ^ i, b, c⟩ .left h' → h'.left = 0 ∧ h'.right = b + 3 ^ i := by
  induction i with
  | zero =>
    intro b c h'; rw [turn_left]; norm_num
    rintro rfl; simp
  | succ i ih =>
    intro b c h'
    have e : 2 * 3 ^ (i + 1) / 3 = 2 * 3 ^ i := by rw [pow_succ]; omega
    have e2 : 2 * 3 ^ (i + 1) % 3 = 0 := by rw [pow_succ]; omega
    have e3 : (2 * 3 ^ (i + 1) + 2) / 3 = 2 * 3 ^ i := by rw [pow_succ]; omega
    rw [turn_left, e, e2, e3]
    rintro (h | h | h)
    · exact absurd h.1 (by norm_num)
    · have := ih _ _ _ h.2.2
      refine ⟨this.1, this.2.trans ?_⟩
      rw [pow_succ]; ring
    · exact absurd h.1 (by norm_num)

lemma twoR (i : ℕ) : ∀ a c h',
    Turn ⟨a, 2 * 3 ^ i, c⟩ .right h' → ∃ c', 2 ≤ a + 3 ^ i ∧ Turn ⟨a + 3 ^ i, 0, c'⟩ .left h' := by
  induction i with
  | zero =>
    intro a c h'; rw [turn_right]; norm_num
    intro h1 h2; exact ⟨h1, _, h2⟩
  | succ i ih =>
    intro a c h'
    have e : 2 * 3 ^ (i + 1) / 3 = 2 * 3 ^ i := by rw [pow_succ]; omega
    have e2 : 2 * 3 ^ (i + 1) % 3 = 0 := by rw [pow_succ]; omega
    have e3 : (2 * 3 ^ (i + 1) + 1) / 3 = 2 * 3 ^ i := by rw [pow_succ]; omega
    have e4 : a + 2 * 3 ^ i + 3 ^ i = a + 3 ^ (i + 1) := by rw [pow_succ]; ring
    rw [turn_right, e, e2, e3]
    rintro (h | h | h)
    · exact absurd h.1 (by norm_num)
    · have := ih _ _ _ h.2.2
      rwa [e4] at this
    · exact absurd h.1 (by norm_num)

lemma first (i : ℕ) : Losing (3 ^ i) := by
  cases i with
  | zero => exact (third 1 (by norm_num)).2 (by simp)
  | succ i =>
    refine ⟨by positivity, ?_⟩
    rw [win_iff]
    rintro (h | ⟨h', _, h, _⟩ | ⟨h', _, h, _⟩)
    · have : 0 < 3 ^ (i + 1) := by positivity
      exact absurd h.1 this.ne'
    · exact noL _ _ _ _ h
    · exact noR _ _ _ _ h

lemma second (i : ℕ) : Losing (2 * 3 ^ i) := by
  have hp : 0 < 3 ^ i := by positivity
  have e : 2 * 3 ^ i + 3 ^ i = 3 ^ (i + 1) := by rw [pow_succ]; ring
  refine ⟨by positivity, ?_⟩
  rw [win_iff]
  rintro (h | ⟨h', _, h, w⟩ | ⟨h', _, h, _⟩)
  · have := h.1
    simp at this
  · have := twoL _ _ _ _ h
    rw [e] at this
    obtain ⟨a, b, c⟩ := h'
    obtain ⟨rfl, rfl⟩ := this
    rw [win_iff] at w
    rcases w with h | ⟨h', h0, _, _⟩ | ⟨h', _, h, _⟩
    · have : 0 < 3 ^ (i + 1) := by positivity
      exact absurd h.2 this.ne'
    · exact absurd h0 (by simp)
    · exact noR _ _ _ _ h
  · obtain ⟨c', _, h⟩ := twoR _ _ _ _ h
    rw [e] at h
    exact noL _ _ _ _ h

end Tchuka

theorem OMA.solution : type_of% @OMA.S_oeis_a007780_c2.main :=
  ⟨Tchuka.first, Tchuka.second, Tchuka.third⟩
