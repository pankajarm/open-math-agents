import OMAStatements.S_mo_100876_c2
import Mathlib.Init

open OMA.S_mo_100876_c2

private theorem stable {M : Machine} {A B : Oracle} (ext : refines A B)
    {k l s y : Nat} (hk : k ≤ l) (he : run M A k s = some y) :
    run M B l s = some y := by
  induction k generalizing l s with
  | zero => simp [run] at he
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      cases h : M s with
      | inl x => simpa [run,h] using he
      | inr p =>
        obtain ⟨i,f⟩ := p
        cases e : A i with
        | none => simp [run,h,e] at he
        | some b =>
          have e' := ext i b e
          simp [run,h,e] at he
          simpa [run,h,e'] using ih (l := l) (by omega) he

private theorem exactMax (n : Nat) (f : Word → Nat) :
    (∃ w : Word, w.length = n ∧ f w = bound n f) ∧
      ∀ w : Word, w.length = n → f w ≤ bound n f := by
  induction n generalizing f with
  | zero =>
    refine ⟨⟨[],rfl,rfl⟩,?_⟩
    intro w hw
    cases w <;> simp_all [bound]
  | succ n ih =>
    obtain ⟨⟨v,hv,ev⟩,ub⟩ := ih (fun w => f (false::w))
    obtain ⟨⟨w,hw,ew⟩,uc⟩ := ih (fun w => f (true::w))
    rw [bound]
    constructor
    · by_cases h : f (false::v) ≤ f (true::w)
      · exact ⟨true::w,by simp [hw],by omega⟩
      · exact ⟨false::v,by simp [hv],by omega⟩
    · intro t ht
      cases t with
      | nil => simp at ht
      | cons b t =>
        simp at ht
        cases b
        · exact Nat.le_trans (ub t ht) (Nat.le_max_left _ _)
        · exact Nat.le_trans (uc t ht) (Nat.le_max_right _ _)

theorem OMA.solution : type_of% @OMA.S_mo_100876_c2.main := by
  intro M Q A tree branch level n
  obtain ⟨att,le⟩ := exactMax n (value M Q n)
  obtain ⟨v,hv,ev⟩ := branch n
  let w := v.take n
  have hw : w.length = n := by simp [w,List.length_take,Nat.min_eq_left hv]
  obtain ⟨y,hy⟩ := level w
  rw [hw] at hy
  have ext : refines (readBits (Q w)) (fun i => some (A i)) :=
    fun i b e => ev i b (tree v n i b e)
  refine ⟨att,w,hw,le w hw,?_⟩
  intro k hk
  have e := stable ext hk hy
  simpa [value,hy] using e
