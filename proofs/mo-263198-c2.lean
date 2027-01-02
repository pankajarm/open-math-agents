import OMAStatements.S_mo_263198_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

open OMA.S_mo_263198_c2

theorem OMA.solution : type_of% @OMA.S_mo_263198_c2.main := by
  intro D _ space time m₀ nls window data phase K C S H compact realize high bisect near stable
  classical
  by_contra no
  have localBd (d : K) :
      ∃ W : Set D, IsOpen W ∧ d.val ∈ W ∧ ∃ side B,
        ∀ v t, C v → (∃ x ∈ W, normedAt data phase v t x) → ¬ H v t side B := by
    obtain ⟨u,hu,eq⟩ := realize d d.property
    have fails : ¬ ∀ side r, H u 0 side r :=
      fun h => no ⟨u,hu,eq.symm ▸ d.property,h⟩
    push Not at fails
    obtain ⟨side,r,h⟩ := fails
    obtain ⟨W,op,hd,B,b⟩ := stable u hu side r h
    exact ⟨W,op,eq ▸ hd,side,B,b⟩
  choose W hw using localBd
  have cov : K ⊆ ⋃ d, W d := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x,hx⟩,(hw ⟨x,hx⟩).2.1⟩
  obtain ⟨s,hs⟩ := compact.elim_finite_subcover W (fun d => (hw d).1) cov
  obtain ⟨A,nA⟩ := near _ (isOpen_biUnion fun d _ => (hw d).1) hs
  choose dir B bound using fun d => (hw d).2.2
  have ub (t : Finset K) : ∃ M : ℝ, A ≤ M ∧ ∀ d ∈ t, B d ≤ M := by
    induction t using Finset.induction_on with
    | empty => exact ⟨A,le_rfl,by simp⟩
    | @insert x t _ ih =>
      obtain ⟨M,hM,h⟩ := ih
      refine ⟨max (B x) M,hM.trans (le_max_right _ _),?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|mem
      · exact le_max_left _ _
      exact (h y mem).trans (le_max_right _ _)
  obtain ⟨M,hM,h⟩ := ub s
  obtain ⟨u,a,b,hu,wh,le,big⟩ := high (2*M)
  obtain ⟨t,at',tb,w₁,w₂,h₁,h₂⟩ := bisect u a b hu wh le
  have both (side : Bool) (r : ℝ) (hr : r ≤ M) : H u t side r := by
    cases side
    · exact ⟨a,t,at',w₁,rfl,by linarith⟩
    · exact ⟨t,b,tb,w₂,rfl,by linarith⟩
  obtain ⟨x,mem,hx⟩ := nA u t hu (both true A hM) (both false A hM)
  obtain ⟨d,hd,xd⟩ := Set.mem_iUnion₂.mp mem
  exact bound d u t hu ⟨x,xd,hx⟩ (both _ _ (h d hd))
