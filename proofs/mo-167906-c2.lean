import OMAStatements.S_mo_167906_c2
import Mathlib.Data.Fintype.Basic

open OMA.S_mo_167906_c2

private theorem alternate (a b : Prop) :
    recurs (fun n => if n % 2 = 0 then a else b) ↔ a ∨ b := by
  constructor
  · intro h
    obtain ⟨k,_,hk⟩ := h 0
    split at hk
    · exact Or.inl hk
    · exact Or.inr hk
  · rintro (ha | hb) n
    · exact ⟨2*n,by omega,by simp [show 2*n%2 = 0 by omega,ha]⟩
    · exact ⟨2*n+1,by omega,by simp [show (2*n+1)%2 ≠ 0 by omega,hb]⟩

private theorem finiteChoice {I : Type} (P : Nat → I → Prop) (s : List I)
    (h : recurs (fun n => ∃ i ∈ s, P n i)) : ∃ i ∈ s, recurs (fun n => P n i) := by
  induction s with
  | nil =>
    obtain ⟨_,_,_,hm,_⟩ := h 0
    simp at hm
  | cons i s ih =>
    by_cases hi : recurs (fun n => P n i)
    · exact ⟨i,by simp,hi⟩
    unfold recurs at hi
    obtain ⟨n, hn⟩ := not_forall.mp hi
    have ht : recurs (fun n => ∃ j ∈ s, P n j) := by
      intro m
      obtain ⟨k,hk,j,hm,hj⟩ := h (m+n)
      rcases List.mem_cons.mp hm with rfl | hs
      · exact (hn ⟨k,by omega,hj⟩).elim
      · exact ⟨k,by omega,j,hs,hj⟩
    obtain ⟨j,hj,hr⟩ := ih ht
    exact ⟨j,List.mem_cons.mpr (Or.inr hj),hr⟩

theorem OMA.solution : type_of% @OMA.S_mo_167906_c2.main := by
  intro I l all f
  constructor
  · intro h
    have join (p q : I → Prop) : f (fun i => p i ∨ q i) ↔ f p ∨ f q := by
      let X (n : Nat) := if n % 2 = 0 then p else q
      have eq : (fun i => recurs (fun n => X n i)) = fun i => p i ∨ q i := by
        funext i
        apply propext
        simpa only [X, ite_apply] using alternate (p i) (q i)
      rw [← eq, h X, ← alternate (f p) (f q)]
      simp only [X, apply_ite f]
    intro p
    have formula (s : List I) :
        f (fun j => j ∈ s ∧ p j) ↔
        f (fun _ => False) ∨ ∃ i ∈ s, p i ∧ f (fun j => j = i) := by
      induction s with
      | nil => simp
      | cons i s ih =>
        by_cases hp : p i
        · have eq : (fun j => j ∈ i::s ∧ p j) =
              fun j => (j = i) ∨ (j ∈ s ∧ p j) := by
            funext j
            simp only [List.mem_cons]
            by_cases hj : j = i <;> simp [hj, hp]
          rw [eq, join, ih]
          simp [hp, or_left_comm]
        · have eq : (fun j => j ∈ i::s ∧ p j) = fun j => j ∈ s ∧ p j := by
            funext j
            by_cases hj : j = i <;> simp [hj, hp]
          rw [eq, ih]
          simp [hp]
    simpa [all] using formula l
  · intro h X
    rw [h]
    constructor
    · rintro (hz | ⟨i,hr,hi⟩) n
      · exact ⟨n,le_rfl,(h _).mpr (Or.inl hz)⟩
      · obtain ⟨k,hk,hx⟩ := hr n
        exact ⟨k,hk,(h _).mpr (Or.inr ⟨i,hx,hi⟩)⟩
    · intro hr
      by_cases hz : f (fun _ => False)
      · exact Or.inl hz
      have hf : recurs (fun n => ∃ i ∈ l, X n i ∧ f (fun j => j = i)) := by
        intro n
        obtain ⟨k,hk,hx⟩ := hr n
        obtain ⟨i,hi,hf⟩ := ((h _).mp hx).resolve_left hz
        exact ⟨k,hk,i,all i,hi,hf⟩
      obtain ⟨i,_,hi⟩ := finiteChoice (fun n i => X n i ∧ f (fun j => j = i)) l hf
      obtain ⟨_,_,_,hfi⟩ := hi 0
      refine Or.inr ⟨i,?_,hfi⟩
      intro n
      obtain ⟨k,hk,hx,_⟩ := hi n
      exact ⟨k,hk,hx⟩
