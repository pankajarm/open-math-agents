import OMAStatements.S_mo_176680_c2
import Mathlib.Init

open OMA.S_mo_176680_c2

set_option synthInstance.maxSize 1024 in
private theorem impossible (c : Fin 6 → Fin 3) : ¬ proper wheel c := by
  intro h
  have blocked : ∀ t a b d e f : Fin 3,
      t ≠ a → t ≠ b → t ≠ d → t ≠ e → t ≠ f →
      a ≠ b → b ≠ d → d ≠ e → e ≠ f → f ≠ a → False := by
    intro t a b d e f h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    omega
  exact blocked (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
    (h _ _ (by decide)) (h _ _ (by decide)) (h _ _ (by decide))
    (h _ _ (by decide)) (h _ _ (by decide)) (h _ _ (by decide))
    (h _ _ (by decide)) (h _ _ (by decide)) (h _ _ (by decide)) (h _ _ (by decide))

private theorem extend {V : Type} (G : Graph V) (u v : V) (c : V → Fin 3)
    (hc : proper G c) (h : c u ≠ c v) : proper (addEdge G u v) c := by
  rintro i j (he|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact hc _ _ he
  · exact h
  · exact Ne.symm h

private theorem restored : ∀ i j, addEdge exampleGraph 0 1 i j ↔ wheel i j := by
  unfold addEdge exampleGraph
  decide +kernel

set_option synthInstance.maxSize 1024 in
theorem OMA.solution : type_of% @OMA.S_mo_176680_c2.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro V G u v
    constructor
    · constructor
      · rintro ⟨c,hc⟩
        by_cases h : c u = c v
        · exact .inr ⟨c,hc,h⟩
        · exact .inl ⟨c,extend G u v c hc h⟩
      · rintro (⟨c,hc⟩|⟨c,hc,_⟩)
        · exact ⟨c,fun i j h => hc i j (.inl h)⟩
        · exact ⟨c,hc⟩
    · rintro ⟨f,hf⟩ c hc
      by_cases h : c u = c v
      · exact h
      · exact False.elim (impossible (fun i => c (f i))
          (fun i j he => extend G u v c hc h _ _ (hf i j he)))
  · refine ⟨fun i => if i.val < 2 then 0 else if i.val%2 = 0 then 1 else 2,?_⟩
    unfold proper exampleGraph
    decide +kernel
  · exact ⟨id,fun i j h => (restored i j).mpr h⟩
  · simp only [restored]
    have no : ∀ a b c d : Fin 6, (decide (wheel a b) && decide (wheel a c) &&
        decide (wheel a d) && decide (wheel b c) && decide (wheel b d) &&
        decide (wheel c d)) = false := by decide +kernel
    rintro ⟨a,b,c,d,h1,h2,h3,h4,h5,h6⟩
    have h := no a b c d
    simp [h1,h2,h3,h4,h5,h6] at h
