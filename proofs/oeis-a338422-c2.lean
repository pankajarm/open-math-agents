import OMAStatements.S_oeis_a338422_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_oeis_a338422_c2

private def grid : List (ℝ × ℝ) :=
  [(-1,-1),(-1,0),(-1,1),(0,-1),(0,0),(0,1),(1,-1),(1,0),(1,1)]

private def rim (R s : ℝ) : List (ℝ × ℝ) :=
  [(-1,-s),(-1,s),(0,-R),(0,R),(1,-s),(1,s)]

private lemma grid_mem (x y : ℝ) : (x,y) ∈ grid ↔ slot x ∧ slot y := by
  simp only [grid,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,slot]
  grind

private lemma edge_mem (R s x y : ℝ) (h : R^2 = 1+s^2) :
    (x,y) ∈ rim R s ↔ slot x ∧ x^2+y^2 = R^2 := by
  constructor
  · intro a
    simp only [rim,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at a
    rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [slot,h]
  · rintro ⟨xslot,onCircle⟩
    rcases xslot with rfl | rfl | rfl
    · have hy : y^2 = s^2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with rfl|rfl <;> simp [rim]
    · have hy : y^2 = R^2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with rfl|rfl <;> simp [rim]
    · have hy : y^2 = s^2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with rfl|rfl <;> simp [rim]

private lemma slotBound {x : ℝ} (h : slot x) : x^2 ≤ 1 := by
  rcases h with rfl|rfl|rfl <;> norm_num

theorem OMA.solution : type_of% @OMA.S_oeis_a338422_c2.main := by
  intro R s hr hs eq
  have hrim : ∀ x y, (x,y) ∈ (rim R s).map Prod.swap ↔ slot y ∧ x^2+y^2 = R^2 := by
    intro x y
    rw [add_comm, ← edge_mem R s y x eq]
    simp only [rim,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
      Prod.swap, Prod.mk.injEq]
    grind
  have outer : ∀ x y, slot x → slot y → x^2+y^2 ≠ R^2 := by
    intro x y hx hy
    nlinarith [slotBound hx,slotBound hy]
  have ne1 : -s ≠ s := by linarith
  have ne2 : -R ≠ R := by linarith
  refine ⟨grid ++ (rim R s ++ (rim R s).map Prod.swap),?_,by simp [grid,rim],?_⟩
  · apply List.nodup_append.mpr
    refine ⟨by norm_num [grid], ?_, ?_⟩
    · apply List.nodup_append.mpr
      refine ⟨by norm_num [rim,ne1,ne2], by norm_num [rim,ne1,ne2], ?_⟩
      rintro ⟨x,y⟩ a _ b rfl
      obtain ⟨sx,circ⟩ := (edge_mem R s x y eq).mp a
      exact outer x y sx ((hrim x y).mp b).1 circ
    · rintro ⟨x,y⟩ a _ b rfl
      obtain ⟨sx,sy⟩ := (grid_mem x y).mp a
      apply outer x y sx sy
      rcases List.mem_append.mp b with b|b
      · exact ((edge_mem R s x y eq).mp b).2
      · exact ((hrim x y).mp b).2
  · intro x y
    rw [List.mem_append,List.mem_append,grid_mem,edge_mem R s x y eq,hrim]
    unfold vertex
    grind
