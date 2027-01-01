import OMAStatements.S_oeis_a186783_c2
import Mathlib.Init

open OMA.S_oeis_a186783_c2

private def score (s : State) : Nat :=
  let (a,b,c,_) := s
  [0,0,0,0,0,0,0,5,0,3,0,2,0,2,5,0,0,0,1,6,0,0,0,0,4,0,0,1,3,0,4,0,0,4,0,3,5,0,0,2,0,0,0,0,2,3,0,0,0,1,4,0,2,0,3,0,3,4,0,0,0,0,0,0][16*a.val+4*b.val+c.val]?.getD 0

private abbrev localCheck (s : State) : Prop :=
  (score s = 0 ↔ s = goal) ∧ score s ≤ 6 ∧ (score s = 6 ↔ s = far) ∧
  (∀ i : Fin 3, valid (move i s) ∧ score s ≤ score (move i s)+1) ∧
  (0 < score s → ∃ i : Fin 3, score (move i s)+1 = score s)

private theorem checked (s : State) (h : valid s) : localCheck s := by
  have table : ∀ a b c d : I, valid (a,b,c,d) → localCheck (a,b,c,d) := by
    decide +kernel
  exact table _ _ _ _ h

private theorem lower (w : List (Fin 3)) (s : State) (h : valid s)
    (hs : run w s = goal) : score s ≤ w.length := by
  induction w generalizing s with
  | nil =>
    exact Nat.le_of_eq ((checked s h).1.mpr hs)
  | cons i w ih =>
    obtain ⟨hv,hl⟩ := (checked s h).2.2.2.1 i
    have hh := ih (move i s) hv hs
    rw [List.length_cons]
    omega

private theorem attain (k : Nat) (s : State) (h : valid s) (he : score s = k) :
    ∃ w : List (Fin 3), run w s = goal ∧ w.length = k := by
  induction k generalizing s with
  | zero => exact ⟨[],(checked s h).1.mp he,rfl⟩
  | succ k ih =>
    have hc := checked s h
    obtain ⟨i,hi⟩ := hc.2.2.2.2 (by omega)
    obtain ⟨w,hw,hl⟩ := ih (move i s) (hc.2.2.2.1 i).1 (by omega)
    exact ⟨i::w,hw,by rw [List.length_cons,hl]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a186783_c2.main := by
  refine ⟨by decide,?_⟩
  intro s h
  obtain ⟨w,hw,hl⟩ := attain (score s) s h rfl
  refine ⟨w,hw,?_⟩
  rw [hl]
  have hc := checked s h
  exact ⟨hc.2.1,fun v => lower v s h,hc.2.2.1⟩
