import OMAStatements.S_mo_157840_c2
import Mathlib

open SimpleGraph OMA.S_mo_157840_c2

private theorem line_adj {V : Type} {G : SimpleGraph V} (x y : G.edgeSet) (u : V)
    (hx : u ∈ (x : Sym2 V)) (hy : u ∈ (y : Sym2 V)) (hne : x ≠ y) : G.lineGraph.Adj x y :=
  lineGraph_adj_iff_exists.mpr ⟨hne, u, hx, hy⟩

private theorem no_ind_claw {V : Type} {G : SimpleGraph V} (e₀ e₁ e₂ e₃ : G.edgeSet)
    (h₁ : G.lineGraph.Adj e₀ e₁) (h₂ : G.lineGraph.Adj e₀ e₂) (h₃ : G.lineGraph.Adj e₀ e₃)
    (n₁₂ : e₁ ≠ e₂) (n₁₃ : e₁ ≠ e₃) (n₂₃ : e₂ ≠ e₃) :
    G.lineGraph.Adj e₁ e₂ ∨ G.lineGraph.Adj e₁ e₃ ∨ G.lineGraph.Adj e₂ e₃ := by
  rw [lineGraph_adj_iff_exists] at h₁ h₂ h₃
  obtain ⟨-, v₁, hv₁, hw₁⟩ := h₁
  obtain ⟨-, v₂, hv₂, hw₂⟩ := h₂
  obtain ⟨-, v₃, hv₃, hw₃⟩ := h₃
  obtain ⟨a, b, hab⟩ : ∃ a b, (e₀ : Sym2 V) = s(a, b) := by
    induction (e₀ : Sym2 V) using Sym2.ind with
    | _ a b => exact ⟨a, b, rfl⟩
  rw [hab, Sym2.mem_iff] at hv₁ hv₂ hv₃
  have key : v₁ = v₂ ∨ v₁ = v₃ ∨ v₂ = v₃ := by
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl <;> rcases hv₃ with rfl | rfl <;> tauto
  rcases key with h | h | h
  · exact Or.inl (line_adj e₁ e₂ v₁ hw₁ (h ▸ hw₂) n₁₂)
  · exact Or.inr (Or.inl (line_adj e₁ e₃ v₁ hw₁ (h ▸ hw₃) n₁₃))
  · exact Or.inr (Or.inr (line_adj e₂ e₃ v₂ hw₂ (h ▸ hw₃) n₂₃))

private theorem claw_adj_iff (i j : Fin 4) :
    claw.Adj i j ↔ i ≠ j ∧ ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)) := by
  simp [claw, SimpleGraph.fromRel_adj]

private theorem claw_facts :
    claw.Adj 0 1 ∧ claw.Adj 0 2 ∧ claw.Adj 0 3 ∧
      ¬ claw.Adj 1 2 ∧ ¬ claw.Adj 1 3 ∧ ¬ claw.Adj 2 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [claw_adj_iff] <;> decide

private theorem claw_not_ind {V : Type} (G : SimpleGraph V) : ¬ (claw ⊴ G.lineGraph) := by
  rintro ⟨f⟩
  obtain ⟨c01, c02, c03, c12, c13, c23⟩ := claw_facts
  have hinj : Function.Injective f := f.injective
  have a1 : G.lineGraph.Adj (f 0) (f 1) := by rwa [f.map_adj_iff]
  have a2 : G.lineGraph.Adj (f 0) (f 2) := by rwa [f.map_adj_iff]
  have a3 : G.lineGraph.Adj (f 0) (f 3) := by rwa [f.map_adj_iff]
  have n12 : f 1 ≠ f 2 := fun h => absurd (hinj h) (by decide)
  have n13 : f 1 ≠ f 3 := fun h => absurd (hinj h) (by decide)
  have n23 : f 2 ≠ f 3 := fun h => absurd (hinj h) (by decide)
  rcases no_ind_claw (f 0) (f 1) (f 2) (f 3) a1 a2 a3 n12 n13 n23 with h | h | h
  · exact c12 (f.map_adj_iff.mp h)
  · exact c13 (f.map_adj_iff.mp h)
  · exact c23 (f.map_adj_iff.mp h)

theorem OMA.solution : type_of% @OMA.S_mo_157840_c2.main := by
  refine ⟨fun V G e₀ e₁ e₂ e₃ h₁ h₂ h₃ n₁₂ n₁₃ n₂₃ =>
    no_ind_claw e₀ e₁ e₂ e₃ h₁ h₂ h₃ n₁₂ n₁₃ n₂₃, fun V G => claw_not_ind G, claw_facts⟩
