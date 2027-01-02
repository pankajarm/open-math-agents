import OMAStatements.S_arxiv_2002_06164_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2002_06164_c2

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_06164_c2.main := by
  intro A
  have pull {X Y : Type} {B U : X → Prop} {C V : Y → Prop}
      {f : X → Tag → ℝ} {g : Y → Tag → ℝ} (p : Y → X)
      (hB : ∀ y, C y → B (p y)) (hU : ∀ y, V y → U (p y))
      (agree : ∀ y, C y ∨ V y → ∀ i, f (p y) i = g y i) :
      dissects A B U f → dissects A C V g := by
    rintro ⟨cover, sep⟩
    constructor
    · intro y hy
      obtain ⟨i, hi, h⟩ := cover _ (hB y hy)
      rw [agree y (Or.inl hy)] at h
      exact ⟨i, hi, h⟩
    · intro y hy i j hi hj pi pj
      rw [← agree y (Or.inr hy)] at pi pj
      exact sep _ (hU y hy) i j hi hj pi pj
  constructor
  · apply pull (fun y : ℝ × ℝ => (1-y.2,y.1,y.2,1-y.1))
    · rintro y ⟨a,b,c,d⟩
      dsimp [oct]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro y ⟨a,b,c,d⟩
      dsimp [oct]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro y _ ⟨a,b⟩
      cases a <;> cases b <;> dsimp [half, triangle] <;> ring
  · apply pull (fun x : Quad => ((x.2.1-x.2.2.2+1)/2, (x.2.2.1-x.1+1)/2))
    · rintro x ⟨a,b,c,d,e,f,g,h,_⟩
      dsimp [square]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro x ⟨a,b,c,d,e,f,g,h,_⟩
      dsimp [square]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro x h ⟨a,b⟩
      have total : x.1 + x.2.1 + x.2.2.1 + x.2.2.2 = 2 := by
        rcases h with ⟨_,_,_,_,_,_,_,_,e⟩ | ⟨_,_,_,_,_,_,_,_,e⟩ <;> exact e
      cases a <;> cases b <;> dsimp [half, triangle] <;> linarith
