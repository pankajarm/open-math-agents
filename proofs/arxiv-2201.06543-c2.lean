import OMAStatements.S_arxiv_2201_06543_c2
open OMA.S_arxiv_2201_06543_c2

private theorem twice (a : Nat) (s : State) : toggle a (toggle a s) = s := by
  funext i
  by_cases h : i = a <;> simp [toggle,h]

private theorem commuteT (a b : Nat) (s : State) :
    toggle a (toggle b s) = toggle b (toggle a s) := by
  funext i
  unfold toggle
  split <;> split <;> simp_all

private theorem liftRel {I : Graph} {u v : List Nat} (h : Cox I u v) (s : State) :
    Art I (label u s) (label v s) := by
  induction h generalizing s with
  | refl => exact .refl _
  | del a w =>
    simp only [label, twice, show toggle a s a = !(s a) from by simp [toggle]]
    exact .del _ _ _
  | @swap a b w ne edge =>
    have ha : toggle b s a = s a := by simp [toggle, ne]
    have hb : toggle a s b = s b := by simp [toggle, Ne.symm ne]
    simp only [label, ha, hb, commuteT b a]
    exact .swap _ _ _ ne edge
  | push a _ ih => exact .push _ (ih _)
  | symm _ ih => exact .symm (ih _)
  | trans _ _ ih jh => exact .trans (ih _) (jh _)

private theorem projectRel {I : Graph} {u v : List Letter} (h : Art I u v) :
    Cox I (u.map Prod.fst) (v.map Prod.fst) := by
  induction h with
  | refl => exact .refl _
  | del => exact .del _ _
  | swap _ _ _ ne edge => exact .swap _ ne edge
  | push _ _ ih => exact .push _ ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

private theorem forget (w : List Nat) (s : State) : (label w s).map Prod.fst = w := by
  induction w generalizing s with
  | nil => rfl
  | cons a t ih => simp [label, ih]

private theorem moveT (w : List Nat) (a : Nat) (s : State) :
    advance w (toggle a s) = toggle a (advance w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons b t ih => rw [advance, advance, commuteT b a, ih]

private theorem resetState (w : List Nat) (s : State) :
    advance w (advance w s) = s := by
  induction w generalizing s with
  | nil => rfl
  | cons a t ih => rw [advance, advance, ← moveT, twice, ih]

private theorem splitLabel (u v : List Nat) (s : State) :
    label (u ++ v) s = label u s ++ label v (advance u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons a t ih => simp [label, advance, ih]

private theorem powerLabel (u v : List Nat) (s : State) (n : Nat) :
    label (copies u n ++ v) s =
    copies (label u s ++ label u (advance u s)) (n/2) ++
      (copies (label u s) (n%2) ++ label v (if n%2 = 0 then s else advance u s)) := by
  match n with
  | 0 => rfl
  | 1 => simp [copies, splitLabel]
  | n+2 =>
    rw [show (n+2)/2 = n/2+1 by omega, show (n+2)%2 = n%2 by omega]
    rw [copies, copies, List.append_assoc, List.append_assoc, splitLabel, splitLabel,
      resetState, powerLabel u v s n, copies]
    simp only [List.append_assoc]

private theorem compressed (W : Blocks Nat) (s : State) :
    label (expand W) s = expand (convert W s) := by
  induction W generalizing s with
  | nil => rfl
  | cons b t ih =>
    obtain ⟨u,n⟩ := b
    rw [expand, powerLabel, ih]
    rfl

private theorem sizes (W : Blocks Nat) (s : State) :
    (convert W s).length = 2 * W.length ∧ size (convert W s) = 3 * size W := by
  have len (w : List Nat) (q : State) : (label w q).length = w.length := by
    simpa using congrArg List.length (forget w q)
  induction W generalizing s with
  | nil => simp [convert, size]
  | cons b t ih =>
    obtain ⟨u,n⟩ := b
    specialize ih (if n%2 = 0 then s else advance u s)
    simp only [convert, size, List.length_cons, List.length_append, len]
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_06543_c2.main := by
  intro I W s
  refine ⟨?_, sizes W s⟩
  rw [← compressed]
  constructor
  · exact fun h => liftRel h s
  · intro h
    simpa only [forget, List.map_nil] using projectRel h
