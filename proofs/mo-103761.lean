import OMAStatements.S_mo_103761
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_103761

namespace OMA.P103761

theorem iterFn_succ' {α : Type} (f : α → α) (k : Nat) (x : α) :
    iterFn f (k + 1) x = iterFn f k (f x) := by
  induction k with
  | zero => rfl
  | succ k ih => show f (iterFn f (k + 1) x) = f (iterFn f k (f x)); rw [ih]

theorem iter_add_one (k x : Nat) : iterFn (fun y => y + 1) k x = x + k := by
  induction k with
  | zero => rfl
  | succ k ih => show iterFn (fun y => y + 1) k x + 1 = x + (k + 1); rw [ih]; omega

theorem iter_two (k x : Nat) : iterFn (fun y => 2 * y) k x = 2 ^ k * x := by
  induction k with
  | zero => simp [iterFn]
  | succ k ih => show 2 * iterFn (fun y => 2 * y) k x = 2 ^ (k + 1) * x; rw [ih, pow_succ]; ring

theorem f0_eq : fgh (ordNat 0) = fun n => n + 1 := by funext n; rfl

theorem f1_eq : fgh (ordNat 1) = fun n => 2 * n := by
  funext n
  show iterFn (fgh (ordNat 0)) n n = 2 * n
  rw [f0_eq, iter_add_one]; omega

theorem f2_eq (n : Nat) : fgh (ordNat 2) n = 2 ^ n * n := by
  show iterFn (fgh (ordNat 1)) n n = 2 ^ n * n
  rw [f1_eq, iter_two]

theorem iter_ge (f : Nat → Nat) (hf : ∀ x, 1 ≤ x → x < f x) :
    ∀ k x, 1 ≤ x → x ≤ iterFn f k x := by
  intro k
  induction k with
  | zero => intro x _; exact le_refl _
  | succ k ih =>
    intro x hx
    have h1 := ih x hx
    show x ≤ f (iterFn f k x)
    have := hf (iterFn f k x) (by omega)
    omega

theorem growth : ∀ α : TreeOrd, ∀ n : Nat, 1 ≤ n → n < fgh α n := by
  intro α
  induction α with
  | zero => intro n _; show n < n + 1; omega
  | succ a ih =>
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    show k + 1 < fgh a (iterFn (fgh a) k (k + 1))
    have h1 := iter_ge (fgh a) ih k (k + 1) hn
    have := ih (iterFn (fgh a) k (k + 1)) (by omega)
    omega
  | lim g ih => intro n hn; exact ih n n hn

theorem dom (α : TreeOrd) (n : Nat) (hn : 1 ≤ n) : fgh α n ≤ fgh (.succ α) n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  show fgh α (k + 1) ≤ iterFn (fgh α) (k + 1) (k + 1)
  rw [iterFn_succ']
  have := growth α (k + 1) hn
  exact iter_ge (fgh α) (growth α) k _ (by omega)

theorem dom_strict (α : TreeOrd) (n : Nat) (hn : 2 ≤ n) : fgh α n < fgh (.succ α) n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  show fgh α (k + 2) < iterFn (fgh α) (k + 2) (k + 2)
  rw [iterFn_succ', iterFn_succ']
  have h1 := growth α (k + 2) (by omega)
  have h2 := growth α (fgh α (k + 2)) (by omega)
  have := iter_ge (fgh α) (growth α) k (fgh α (fgh α (k + 2))) (by omega)
  omega

theorem part1 : part1_fgh_growth :=
  ⟨fun n => rfl, fun n => by rw [f1_eq], f2_eq, fun n => rfl, growth, dom, dom_strict,
    fun n hn => ⟨growth _ n hn, growth _ n hn⟩⟩

/-! Tapes -/

theorem listOnes_cons (b : Bool) (l : List Bool) :
    listOnes (b :: l) = (if b then 1 else 0) + listOnes l := by
  cases b <;> simp [listOnes] <;> omega

theorem listOnes_replicate_true (n : Nat) : listOnes (List.replicate n true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, listOnes_cons, ih]; simp; omega

theorem listOnes_replicate_false (n : Nat) : listOnes (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, listOnes_cons, ih]; simp

theorem listOnes_append (l1 l2 : List Bool) : listOnes (l1 ++ l2) = listOnes l1 + listOnes l2 := by
  induction l1 with
  | nil => simp [listOnes]
  | cons b l ih => rw [List.cons_append, listOnes_cons, listOnes_cons, ih]; omega

theorem tapeOnes_moveLeft (t : Tape) : tapeOnes (moveLeft t) = tapeOnes t := by
  obtain ⟨L, c, R⟩ := t
  cases L with
  | nil => cases c <;> simp [moveLeft, tapeOnes, listOnes_cons, listOnes] <;> omega
  | cons b bs => cases b <;> cases c <;> simp [moveLeft, tapeOnes, listOnes_cons] <;> omega

theorem tapeOnes_moveRight (t : Tape) : tapeOnes (moveRight t) = tapeOnes t := by
  obtain ⟨L, c, R⟩ := t
  cases R with
  | nil => cases c <;> simp [moveRight, tapeOnes, listOnes_cons, listOnes] <;> omega
  | cons b bs => cases b <;> cases c <;> simp [moveRight, tapeOnes, listOnes_cons] <;> omega

theorem tapeOnes_write (t : Tape) (b : Bool) (d : Dir) :
    tapeOnes (writeAndMove t b d) ≤ tapeOnes t + 1 := by
  cases d
  · simp only [writeAndMove]; rw [tapeOnes_moveLeft]
    simp only [tapeOnes]; split <;> omega
  · simp only [writeAndMove]; rw [tapeOnes_moveRight]
    simp only [tapeOnes]; split <;> omega

theorem step_eq {M : TM} {q : Fin M.states} {t : Tape} {q' : Fin M.states} {b : Bool} {d : Dir}
    (h : M.trans q t.cur = some (q', b, d)) :
    step M ⟨q, t⟩ = some ⟨q', writeAndMove t b d⟩ := by
  simp only [step, h]

theorem haltsAt_succ (M : TM) (t : Nat) (c : Config M) (out : Tape) :
    haltsAt M (t + 1) c out ↔ ∃ c', step M c = some c' ∧ haltsAt M t c' out := by
  simp only [haltsAt]
  cases step M c <;> simp

theorem haltsAt_of_step {M : TM} {t : Nat} {c c' : Config M} {out : Tape}
    (h : step M c = some c') (h' : haltsAt M t c' out) : haltsAt M (t + 1) c out :=
  (haltsAt_succ M t c out).2 ⟨c', h, h'⟩

theorem step_ones {M : TM} {c c' : Config M} (h : step M c = some c') :
    tapeOnes c'.tape ≤ tapeOnes c.tape + 1 := by
  obtain ⟨q, t⟩ := c
  simp only [step] at h
  split at h
  · simp at h
  · rename_i q' b d _
    simp only [Option.some.injEq] at h
    subst h
    exact tapeOnes_write t b d

theorem ones_le_gen (M : TM) : ∀ (t : Nat) (c : Config M) (out : Tape),
    haltsAt M t c out → tapeOnes out ≤ tapeOnes c.tape + t := by
  intro t
  induction t with
  | zero => intro c out h; simp only [haltsAt] at h; rw [h.2]; omega
  | succ t ih =>
    intro c out h
    obtain ⟨c', h1, h2⟩ := (haltsAt_succ M t c out).1 h
    have := ih c' out h2
    have := step_ones h1
    omega

theorem ones_le (M : TM) (t : Nat) (out : Tape) (h : haltsAt M t ⟨M.start, blankTape⟩ out) :
    tapeOnes out ≤ t := by
  have := ones_le_gen M t _ out h
  simpa [blankTape, tapeOnes, listOnes] using this

/-! composePrefix -/

def pq (M : TM) (m i : Nat) (h : i < m) : Fin (composePrefix M m).states :=
  ⟨M.states + i, by show M.states + i < M.states + m; omega⟩

def liftQ (M : TM) (m : Nat) (q : Fin M.states) : Fin (composePrefix M m).states :=
  ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right M.states m)⟩

theorem cp_trans_lift (M : TM) (m : Nat) (q : Fin M.states) (b : Bool) :
    (composePrefix M m).trans (liftQ M m q) b =
      (M.trans q b).map (fun x => (liftQ M m x.1, x.2.1, x.2.2)) := by
  simp only [composePrefix, liftQ]
  rw [dif_pos q.isLt]
  cases M.trans q b with
  | none => rfl
  | some x => obtain ⟨q', w, d⟩ := x; rfl

theorem sim (M : TM) (m : Nat) : ∀ (t : Nat) (q : Fin M.states) (tp : Tape) (out : Tape),
    haltsAt M t ⟨q, tp⟩ out → haltsAt (composePrefix M m) t ⟨liftQ M m q, tp⟩ out := by
  intro t
  induction t with
  | zero =>
    intro q tp out h
    simp only [haltsAt] at h ⊢
    refine ⟨?_, h.2⟩
    rw [cp_trans_lift]; simp [h.1]
  | succ t ih =>
    intro q tp out h
    obtain ⟨c', h1, h2⟩ := (haltsAt_succ M t _ out).1 h
    simp only [step] at h1
    split at h1
    · simp at h1
    · rename_i q' b d hq
      simp only [Option.some.injEq] at h1
      subst h1
      apply haltsAt_of_step _ (ih _ _ _ h2)
      apply step_eq
      rw [cp_trans_lift]; simp [hq]

theorem prefix_run (M : TM) (m : Nat) (t : Nat) (out : Tape)
    (h : haltsAt (composePrefix M m) t ⟨liftQ M m M.start, unaryTape m⟩ out) :
    ∀ d i (hi : i + d + 1 = m),
      haltsAt (composePrefix M m) (t + d + 1)
        ⟨pq M m i (by omega), unaryTape i⟩ out := by
  intro d
  induction d with
  | zero =>
    intro i hi
    apply haltsAt_of_step _ h
    have : unaryTape m = writeAndMove (unaryTape i) true .L := by
      subst hi; simp [unaryTape, writeAndMove, moveLeft, List.replicate_succ]
    rw [this]
    apply step_eq
    simp only [composePrefix, pq]
    rw [dif_neg (by show ¬ (M.states + i < M.states); omega),
      dif_neg (by show ¬ (M.states + i + 1 < M.states + m); omega)]
    rfl
  | succ d ih =>
    intro i hi
    have h2 := ih (i + 1) (by omega)
    have e : t + (d + 1) + 1 = (t + d + 1) + 1 := by omega
    rw [e]
    apply haltsAt_of_step _ h2
    have : unaryTape (i + 1) = writeAndMove (unaryTape i) true .L := by
      simp [unaryTape, writeAndMove, moveLeft, List.replicate_succ]
    rw [this]
    apply step_eq
    simp only [composePrefix, pq]
    rw [dif_neg (by show ¬ (M.states + i < M.states); omega),
      dif_pos (by show M.states + i + 1 < M.states + m; omega)]
    rfl

theorem cp_run (M : TM) (m : Nat) (t : Nat) (out : Tape)
    (h : haltsAt M t ⟨M.start, unaryTape m⟩ out) :
    haltsAt (composePrefix M m) (t + m) ⟨(composePrefix M m).start, blankTape⟩ out := by
  have h1 := sim M m t M.start _ out h
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : (composePrefix M 0).start = liftQ M 0 M.start := by
      simp [composePrefix, liftQ]
    rw [this]; exact h1
  · have h2 := prefix_run M m t out h1 (m - 1) 0 (by omega)
    have e : t + (m - 1) + 1 = t + m := by omega
    rw [e] at h2
    have : (composePrefix M m).start = pq M m 0 hm := by
      simp only [composePrefix, pq]; rw [dif_neg (by omega)]; rfl
    rw [this]
    exact h2

theorem bridge (α : TreeOrd) (M : TM) (hM : tmComputes M (fgh α)) (m : Nat) :
    ∃ t : Nat, ∃ out : Tape,
      haltsAt (composePrefix M m) t ⟨(composePrefix M m).start, blankTape⟩ out ∧
      tapeOnes out = fgh α m ∧ fgh α m ≤ t := by
  obtain ⟨t, out, h, ho⟩ := hM m
  have h' := cp_run M m t out h
  refine ⟨t + m, out, h', ho, ?_⟩
  rw [← ho]; exact ones_le _ _ _ h'

theorem part2 : part2_tm_bb_bridge := by
  refine ⟨ones_le, ?_⟩
  intro α M hM m
  obtain ⟨t, out, h, ho, hle⟩ := bridge α M hM m
  refine ⟨rfl, ⟨t, out, h, ho, hle⟩, ?_, ?_⟩
  · intro B hB; rw [← ho]; exact hB _ rfl t out h
  · intro B hB; exact le_trans hle (hB _ rfl t out h)


/-! Part 3 -/

def HW (M : TM) (c : Config M) (P : Tape → Prop) : Prop :=
  ∃ t out, haltsAt M t c out ∧ P out

theorem hw_step {M : TM} {q : Fin M.states} {t : Tape} {q' : Fin M.states} {b : Bool} {d : Dir}
    {P : Tape → Prop} (h : M.trans q t.cur = some (q', b, d))
    (H : HW M ⟨q', writeAndMove t b d⟩ P) : HW M ⟨q, t⟩ P := by
  obtain ⟨n, out, h1, h2⟩ := H
  exact ⟨n + 1, out, haltsAt_of_step (step_eq h) h1, h2⟩

theorem hw_halt {M : TM} {c : Config M} {P : Tape → Prop}
    (h : M.trans c.state c.tape.cur = none) (hp : P c.tape) : HW M c P :=
  ⟨0, c.tape, ⟨h, rfl⟩, hp⟩

def tp (L l : List Bool) : Tape := ⟨L, l.headD false, l.tail⟩

theorem moveRight_eq (L : List Bool) (c : Bool) (R : List Bool) :
    moveRight ⟨L, c, R⟩ = tp (c :: L) R := by
  cases R <;> rfl

def S1 (q : Nat) (h : q < 8) : Fin tmF1.states := ⟨q, h⟩

theorem skipR (q : Fin tmF1.states) (hq : tmF1.trans q true = some (q, true, Dir.R))
    (P : Tape → Prop) : ∀ a L l, HW tmF1 ⟨q, tp (List.replicate a true ++ L) l⟩ P →
      HW tmF1 ⟨q, tp L (List.replicate a true ++ l)⟩ P := by
  intro a
  induction a with
  | zero => intro L l h; simpa using h
  | succ a ih =>
    intro L l h
    have e : List.replicate (a + 1) true ++ L = List.replicate a true ++ true :: L := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [e] at h
    have h2 := ih _ _ h
    rw [List.replicate_succ, List.cons_append]
    exact hw_step hq (by simp only [writeAndMove, tp]; rw [moveRight_eq]; exact h2)

theorem skipL (q : Fin tmF1.states) (hq : tmF1.trans q true = some (q, true, Dir.L))
    (P : Tape → Prop) : ∀ a L x R,
      HW tmF1 ⟨q, ⟨L, x, List.replicate (a + 1) true ++ R⟩⟩ P →
      HW tmF1 ⟨q, ⟨List.replicate a true ++ x :: L, true, R⟩⟩ P := by
  intro a
  induction a with
  | zero => intro L x R h; exact hw_step hq (by simpa [writeAndMove, moveLeft] using h)
  | succ a ih =>
    intro L x R h
    have e : List.replicate (a + 1 + 1) true ++ R = List.replicate (a + 1) true ++ true :: R := by
      rw [List.replicate_succ' (n := a + 1), List.append_assoc]; rfl
    rw [e] at h
    have h2 := ih _ _ _ h
    rw [List.replicate_succ, List.cons_append]
    exact hw_step hq (by simp only [writeAndMove, moveLeft]; exact h2)

theorem six (P : Tape → Prop) : ∀ a E R,
    HW tmF1 ⟨S1 7 (by omega), ⟨E, false, List.replicate (a + 1) true ++ R⟩⟩ P →
    HW tmF1 ⟨S1 6 (by omega), ⟨List.replicate a true ++ false :: E, true, R⟩⟩ P := by
  intro a E R h
  cases a with
  | zero => exact hw_step (q' := S1 7 (by omega)) rfl (by simpa [writeAndMove, moveLeft] using h)
  | succ a =>
    have e : List.replicate (a + 1 + 1) true ++ R = List.replicate (a + 1) true ++ true :: R := by
      rw [List.replicate_succ' (n := a + 1), List.append_assoc]; rfl
    rw [e] at h
    have h2 := skipL (S1 7 (by omega)) rfl P a E false (true :: R) h
    rw [List.replicate_succ, List.cons_append]
    exact hw_step (q' := S1 7 (by omega)) rfl (by simp only [writeAndMove, moveLeft]; exact h2)

theorem mid (P : Tape → Prop) (k j : Nat) (E S : List Bool) (hS1 : S.headD false = false)
    (hS2 : S.tail = List.replicate (2 * j) true)
    (h : HW tmF1 ⟨S1 5 (by omega), ⟨List.replicate k true ++ false :: E, false,
      List.replicate (2 * j + 2) true⟩⟩ P) :
    HW tmF1 ⟨S1 1 (by omega), tp E (List.replicate (k + 1) true ++ S)⟩ P := by
  rw [List.replicate_succ, List.cons_append]
  show HW tmF1 ⟨S1 1 (by omega), ⟨E, true, List.replicate k true ++ S⟩⟩ P
  refine hw_step (q' := S1 2 (by omega)) rfl ?_
  simp only [writeAndMove]; rw [moveRight_eq]
  refine skipR (S1 2 (by omega)) rfl P k _ _ ?_
  have eS : tp (List.replicate k true ++ false :: E) S =
      ⟨List.replicate k true ++ false :: E, false, List.replicate (2 * j) true⟩ := by
    simp only [tp, hS1, hS2]
  rw [eS]
  refine hw_step (q' := S1 3 (by omega)) rfl ?_
  simp only [writeAndMove]; rw [moveRight_eq]
  rw [← List.append_nil (List.replicate (2 * j) true)]
  refine skipR (S1 3 (by omega)) rfl P (2 * j) _ _ ?_
  show HW tmF1 ⟨S1 3 (by omega), ⟨_, false, []⟩⟩ P
  refine hw_step (q' := S1 4 (by omega)) rfl ?_
  simp only [writeAndMove]; rw [moveRight_eq]
  show HW tmF1 ⟨S1 4 (by omega), ⟨_, false, []⟩⟩ P
  refine hw_step (q' := S1 5 (by omega)) rfl ?_
  simp only [writeAndMove, moveLeft]
  refine skipL (S1 5 (by omega)) rfl P (2 * j) _ _ _ ?_
  have e : List.replicate (2 * j + 1) true ++ [true] = List.replicate (2 * j + 2) true := by
    rw [← List.replicate_succ']
  rw [e]; exact h

theorem tapeOnes_mk (L : List Bool) (c : Bool) (R : List Bool) :
    tapeOnes ⟨L, c, R⟩ = listOnes L + (if c then 1 else 0) + listOnes R := rfl

theorem round : ∀ k j e (S : List Bool), S.headD false = false →
    S.tail = List.replicate (2 * j) true →
    HW tmF1 ⟨S1 1 (by omega), tp (List.replicate (e + 1) false) (List.replicate (k + 1) true ++ S)⟩
      (fun out => tapeOnes out = 2 * (j + k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro j e S hS1 hS2
    refine mid _ 0 j _ S hS1 hS2 ?_
    show HW tmF1 ⟨S1 5 (by omega), ⟨false :: List.replicate (e + 1) false, false, _⟩⟩ _
    refine hw_step (q' := S1 6 (by omega)) rfl ?_
    simp only [writeAndMove, moveLeft]
    refine hw_step (q' := S1 1 (by omega)) rfl ?_
    simp only [writeAndMove, moveLeft, moveRight]
    refine hw_halt rfl ?_
    simp only [tapeOnes_mk, listOnes_cons, listOnes_replicate_false, listOnes_replicate_true]
    simp; ring
  | succ k ih =>
    intro j e S hS1 hS2
    refine mid _ (k + 1) j _ S hS1 hS2 ?_
    rw [List.replicate_succ, List.cons_append]
    refine hw_step (q' := S1 6 (by omega)) rfl ?_
    simp only [writeAndMove, moveLeft]
    refine six _ k _ _ ?_
    refine hw_step (q' := S1 1 (by omega)) rfl ?_
    simp only [writeAndMove]; rw [moveRight_eq]
    have h := ih (j + 1) (e + 1) (false :: List.replicate (2 * j + 2) true) rfl
      (by simp; ring_nf)
    obtain ⟨t, out, h1, h2⟩ := h
    refine ⟨t, out, ?_, ?_⟩
    · rw [List.replicate_succ (n := e + 1)] at h1
      exact h1
    · show tapeOnes out = _; rw [h2]; ring

theorem f1_computes : tmComputes tmF1 (fgh (ordNat 1)) := by
  intro n
  rw [f1_eq]
  cases n with
  | zero =>
    show HW tmF1 ⟨S1 0 (by omega), ⟨[], false, []⟩⟩ _
    refine hw_step (q' := S1 1 (by omega)) rfl ?_
    refine hw_halt rfl ?_
    rfl
  | succ k =>
    show HW tmF1 ⟨S1 0 (by omega), ⟨[], false, List.replicate (k + 1) true⟩⟩ _
    refine hw_step (q' := S1 1 (by omega)) rfl ?_
    simp only [writeAndMove]; rw [moveRight_eq]
    have h := round k 0 0 [] rfl rfl
    rw [List.append_nil] at h
    obtain ⟨t, out, h1, h2⟩ := h
    exact ⟨t, out, h1, by show tapeOnes out = _; rw [h2]; ring⟩

theorem f0_computes : tmComputes tmF0 (fgh (ordNat 0)) := by
  intro n
  refine ⟨1, moveRight ⟨[], true, List.replicate n true⟩, ?_, ?_⟩
  · exact haltsAt_of_step (c' := ⟨⟨1, by decide⟩, moveRight ⟨[], true, List.replicate n true⟩⟩)
      rfl ⟨rfl, rfl⟩
  · show _ = n + 1
    rw [tapeOnes_moveRight, tapeOnes_mk, listOnes_replicate_true]; simp [listOnes]; omega

theorem loop_never : ∀ t (c : Config tmLoop) out, ¬ haltsAt tmLoop t c out := by
  intro t
  induction t with
  | zero => intro c out h; simp [haltsAt, tmLoop] at h
  | succ t ih =>
    intro c out h
    obtain ⟨c', h1, h2⟩ := (haltsAt_succ _ t c out).1 h
    exact ih c' out h2

theorem part3 : part3_witnesses := by
  refine ⟨rfl, f0_computes, rfl, f1_computes, ?_, ?_, ?_, ⟨rfl, fun t out => loop_never t _ out⟩⟩
  · intro m hB
    obtain ⟨t, out, h, _, hle⟩ := bridge _ tmF0 f0_computes m
    have := hB _ rfl t out h
    rw [f0_eq] at hle
    simp at hle
    omega
  · intro m hm hB
    obtain ⟨t, out, h, _, hle⟩ := bridge _ tmF1 f1_computes m
    have := hB _ rfl t out h
    rw [f1_eq] at hle
    simp at hle
    omega
  · intro m hm hB
    obtain ⟨t, out, h, ho, _⟩ := bridge _ tmF1 f1_computes m
    have := hB _ rfl t out h
    rw [f1_eq] at ho
    simp at ho
    omega

end OMA.P103761

theorem OMA.solution : type_of% @OMA.S_mo_103761.main :=
  ⟨OMA.P103761.part1, OMA.P103761.part2, OMA.P103761.part3⟩
