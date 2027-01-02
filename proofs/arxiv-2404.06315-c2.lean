import OMAStatements.S_arxiv_2404_06315_c2
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel

open OMA.S_arxiv_2404_06315_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_06315_c2.main := by
  intro V av H E F he hf ef fe
  have projected (v : V × V) : singular H E F (project H E F v) := by
    constructor <;> simp only [project,map_sub,map_neg,he,hf,ef,fe] <;> abel
  have fixed (v : V × V) : singular H E F v ↔ project H E F v = v := by
    constructor
    · rintro ⟨h,k⟩
      apply Prod.ext
      · change H v.1 - E v.2 = v.1
        rw [← h]
        abel
      · change -F v.1 - H v.2 = v.2
        rw [← k]
        abel
    · intro h
      exact h ▸ projected v
  refine ⟨fun v => ⟨projected v,fixed v⟩,?_,?_⟩
  · intro v
    refine ⟨?_,?_,?_⟩
    · constructor <;> constructor <;> simp only [iota,map_neg,he,hf,ef,fe] <;> abel
    · exact sub_self _
    · simp [iota,Prod.ext_iff]
      grind
  · intro v
    constructor
    · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
      refine ⟨-b.2,a.1,b.1 + a.2,?_⟩
      have pa := (fixed a).mp ha
      have pb := (fixed b).mp hb
      change _ = b.1 - a.2
      calc
        _ = (project H E F b).1 - (project H E F a).2 := by
          simp only [project,map_neg,map_add]
          abel
        _ = _ := by rw [pb,pa]
    · rintro ⟨x,y,z,rfl⟩
      refine ⟨(project H E F (y,0),project H E F (z,-x)),⟨projected _,projected _⟩,?_⟩
      simp only [kappa,project,map_neg,map_zero]
      abel
