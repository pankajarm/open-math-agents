import OMAStatements.S_arxiv_2603_08404_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.Abel

open OMA.S_arxiv_2603_08404_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08404_c2.main := by
  intro A B _ _ _ _ d w p C F K r ε hr hf hd hw hp hk D δ
  have cancel {x y : B} (h : r • x = r • y) : x = y := by
    simpa only [inv_smul_smul₀ hr] using congrArg (fun z : B => r⁻¹ • z) h
  have bij : Function.Bijective (OMA.S_arxiv_2603_08404_c2.cmp F K r) := by
    constructor
    · rintro ⟨a,b⟩ ⟨c,e⟩ h
      simp only [OMA.S_arxiv_2603_08404_c2.cmp, Prod.mk.injEq] at h
      have eq := hf.1 (cancel h.2)
      subst e
      exact Prod.ext (hf.1 (add_right_cancel h.1)) rfl
    · rintro ⟨u,v⟩
      obtain ⟨y,hy⟩ := hf.2 (r⁻¹ • v)
      obtain ⟨x,hx⟩ := hf.2 (u - r • K y)
      exact ⟨(x,y), by simp [OMA.S_arxiv_2603_08404_c2.cmp,hx,hy,smul_inv_smul₀ hr]⟩
  have sq (z : A × A) : D (D z) = 0 := by
    simp only [D,cone,map_add,map_smul,hd,zero_add,smul_zero]
    rw [← smul_add,hw,smul_zero]
    rfl
  have intertwine (z : A × A) : δ (OMA.S_arxiv_2603_08404_c2.cmp F K r z) = OMA.S_arxiv_2603_08404_c2.cmp F K r (D z) := by
    simp only [OMA.S_arxiv_2603_08404_c2.cmp,δ,D,cone,map_add,map_smul,one_smul,hp]
    rw [add_assoc,← smul_add,hk,smul_add,add_assoc,smul_comm ε r]
  refine ⟨sq,?_,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := bij.2 y
    rw [intertwine,intertwine,sq]
    simp [OMA.S_arxiv_2603_08404_c2.cmp]
  · let l : (A × A) →ₗ[ℝ] (B × B) := {
      toFun := OMA.S_arxiv_2603_08404_c2.cmp F K r
      map_add' := by
        intro x y
        apply Prod.ext
        · simp [OMA.S_arxiv_2603_08404_c2.cmp,smul_add]; abel
        · simp [OMA.S_arxiv_2603_08404_c2.cmp,smul_add]
      map_smul' := by
        intro t x
        change OMA.S_arxiv_2603_08404_c2.cmp F K r (t • x) = t • OMA.S_arxiv_2603_08404_c2.cmp F K r x
        simp [OMA.S_arxiv_2603_08404_c2.cmp,smul_add,smul_comm r t] }
    let e : (A × A) ≃ₗ[ℝ] (B × B) := {l, Equiv.ofBijective _ bij with}
    exact ⟨e,fun x => ⟨rfl,intertwine x⟩⟩
  · constructor
    · intro h y
      have g := congrArg Prod.fst (h (0,y))
      apply cancel
      simpa [OMA.S_arxiv_2603_08404_c2.cmp,D,δ,cone] using g
    · intro g z
      simp [OMA.S_arxiv_2603_08404_c2.cmp,D,δ,cone,hp,g,smul_comm ε r]
