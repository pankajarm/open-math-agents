import OMAStatements.S_arxiv_2105_04237_c2
import Mathlib.Init

open OMA.S_arxiv_2105_04237_c2 OMA.S_arxiv_2105_04237_c2.Slice

variable {A : Type}

private theorem invariant {v w : List (Slice A)} (h : Moves v w) :
    code v = code w := by
  induction h with
  | refl => rfl
  | sym _ ih => exact ih.symm
  | join _ _ ih jh => exact ih.trans jh
  | push s _ ih => exact congrArg (step s) ih
  | unit w =>
    change step (layer [] []) (code w) = code w
    cases code w with
    | mk a s => cases s; rfl
  | stack l r a b w =>
    change step (layer l r) (step (layer a b) (code w)) = step (layer (l ++ a) (r ++ b)) (code w)
    obtain ⟨x, y, z⟩ := code w
    simp [step, List.append_assoc]
  | up w =>
    change step over (step under (code w)) = code w
    obtain ⟨x, y, z⟩ := code w
    simp [step]
  | down w =>
    change step under (step over (code w)) = code w
    obtain ⟨x, y, z⟩ := code w
    simp [step]
  | slideUp l r w =>
    change step over (step (layer l r) (code w)) = step (layer r l) (step over (code w))
    obtain ⟨x, y, z⟩ := code w
    rfl
  | slideDown l r w =>
    change step under (step (layer l r) (code w)) = step (layer r l) (step under (code w))
    obtain ⟨x, y, z⟩ := code w
    rfl

private def twist : Int → List (Slice A)
  | .ofNat n => List.replicate n over
  | .negSucc n => List.replicate (n+1) under

private theorem pos (z : Int) : Moves ((over : Slice A) :: twist z) (twist (z+1)) := by
  cases z with
  | ofNat n =>
    rw [show Int.ofNat n + 1 = Int.ofNat (n+1) by rfl]
    simp only [twist, List.replicate_succ]
    exact Moves.refl _
  | negSucc n =>
    cases n with
    | zero => exact Moves.up []
    | succ n =>
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      exact Moves.up (List.replicate (n+1) under)

private theorem neg (z : Int) : Moves ((under : Slice A) :: twist z) (twist (z-1)) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact Moves.refl _
    | succ n =>
      rw [show Int.ofNat (n+1) - 1 = Int.ofNat n by exact Int.add_sub_cancel (Int.ofNat n) 1]
      exact Moves.down (List.replicate n over)
  | negSucc n =>
    rw [show Int.negSucc n - 1 = Int.negSucc (n+1) by omega]
    exact Moves.refl _

private def nf (s : List A × List A × Int) := layer s.1 s.2.1 :: twist s.2.2

private theorem once (s : Slice A) (c : List A × List A × Int) :
    Moves (s :: nf c) (nf (step s c)) := by
  obtain ⟨l,r,z⟩ := c
  cases s with
  | layer a b => exact Moves.stack a b l r _
  | over => exact (Moves.slideUp l r _).join (Moves.push _ (pos z))
  | under => exact (Moves.slideDown l r _).join (Moves.push _ (neg z))

private theorem normalize (w : List (Slice A)) : Moves w (nf (code w)) := by
  induction w with
  | nil => exact (Moves.unit []).sym
  | cons s w ih => exact (Moves.push s ih).join (once s (code w))

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04237_c2.main := by
  intro A inst v w
  unfold same
  rw [decide_eq_true_eq]
  constructor
  · intro h
    have hv := normalize v
    rw [h] at hv
    exact hv.join (normalize w).sym
  · exact invariant
