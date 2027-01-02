import OMAStatements.S_arxiv_2609_20071_c2
import Mathlib.Init

open OMA.S_arxiv_2609_20071_c2

private theorem propagate {m n : Nat} {c : Fin m → Fin n → Option Nat}
    {d : Vertex → Int} {x y : Vertex} {b : Bool}
    (flip : ∀ a z, Link c a z → d z = -d a) (w : Walk c x y b) :
    d y = if b then -d x else d x := by
  induction w with
  | start => rfl
  | @step u v j _ edge ih =>
    rw [flip _ _ edge, ih]
    cases j <;> simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20071_c2.main := by
  classical
  intro m n c G M x
  have construct (hn : ¬ Signed c G M x) :
      ∃ d, Feasible c G M d ∧
        ∀ y, (d y = 0 ∨ d y = 1 ∨ d y = -1) ∧ (d y ≠ 0 ↔ ∃ b, Walk c x y b) := by
    let s : Int := if ∃ y, Walk c x y false ∧ M y then -1 else 1
    have unit : s = -1 ∨ s = 1 := by unfold s; split <;> simp
    let d : Vertex → Int := fun y =>
      if Walk c x y false then s else if Walk c x y true then -s else 0
    have even (y) (w : Walk c x y false) : d y = s := if_pos w
    have odd (y) (w : Walk c x y true) : d y = -s := by
      have h : ¬ Walk c x y false := fun e => hn (.inr (.inl ⟨y, e, w⟩))
      simp [d, h, w]
    have off (y) (h : ¬ Walk c x y false) (k : ¬ Walk c x y true) : d y = 0 := by
      simp [d, h, k]
    refine ⟨d, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro y g
      exact off y (fun w => hn (.inl ⟨y, false, w, g⟩))
        (fun w => hn (.inl ⟨y, true, w, g⟩))
    · intro y z e
      have back : Link c z y := e.elim Or.inr Or.inl
      by_cases w : Walk c x y false
      · rw [even y w, odd z (w.step e)]
      by_cases u : Walk c x y true
      · rw [odd y u, even z (u.step e)]
        omega
      have h := off z (fun a => u (a.step back)) (fun a => w (a.step back))
      rw [h, off y w u]
      omega
    · intro y hy
      by_cases w : Walk c x y false
      · rw [even y w, show s = -1 from if_pos ⟨y, w, hy⟩]
        decide
      by_cases u : Walk c x y true
      · have h : ¬ ∃ z, Walk c x z false ∧ M z := by
          intro h
          obtain ⟨z, a, b⟩ := h
          exact hn (.inr (.inr ⟨z, y, a, b, u, hy⟩))
        rw [odd y u, show s = 1 from if_neg h]
        decide
      rw [off y w u]
      decide
    · intro y
      by_cases w : Walk c x y false
      · rw [even y w]
        exact ⟨by omega, fun _ => ⟨false, w⟩, fun _ => by omega⟩
      by_cases u : Walk c x y true
      · rw [odd y u]
        exact ⟨by omega, fun _ => ⟨true, u⟩, fun _ => by omega⟩
      rw [off y w u]
      refine ⟨.inl rfl, fun h => (h rfl).elim, ?_⟩
      rintro ⟨b, hb⟩
      cases b
      · exact (w hb).elim
      · exact (u hb).elim
  refine ⟨⟨?_, ?_⟩, construct⟩
  · intro h d hd
    rcases h with ⟨y, b, w, g⟩ | ⟨y, a, b⟩ | ⟨y, z, a, u, b, v⟩
    · have e := propagate hd.2.1 w
      rw [hd.1 y g] at e
      cases b <;> simp at e <;> omega
    · have p := propagate hd.2.1 a
      have q := propagate hd.2.1 b
      simp at p q
      omega
    · have p := propagate hd.2.1 a
      have q := propagate hd.2.1 b
      have e := hd.2.2 _ u
      have f := hd.2.2 _ v
      simp at p q
      omega
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨d, hd, live⟩ := construct hn
    exact (live x).2.mpr ⟨false, Walk.start⟩ (h d hd)
