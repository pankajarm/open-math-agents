import OMAStatements.S_mo_144853
import Mathlib

namespace MO144853Proof

open OMA.S_mo_144853

private def vertFn (t : Fin 19) (i : Fin 3) : Fin 11 :=
  match t.1, i.1 with
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 5
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 5
  | 3, 0 => 2 | 3, 1 => 0 | 3, 2 => 5
  | 4, 0 => 0 | 4, 1 => 2 | 4, 2 => 6
  | 5, 0 => 2 | 5, 1 => 3 | 5, 2 => 6
  | 6, 0 => 3 | 6, 1 => 0 | 6, 2 => 6
  | 7, 0 => 0 | 7, 1 => 3 | 7, 2 => 7
  | 8, 0 => 3 | 8, 1 => 1 | 8, 2 => 7
  | 9, 0 => 1 | 9, 1 => 0 | 9, 2 => 7
  | 10, 0 => 4 | 10, 1 => 2 | 10, 2 => 8
  | 11, 0 => 2 | 11, 1 => 1 | 11, 2 => 8
  | 12, 0 => 1 | 12, 1 => 4 | 12, 2 => 8
  | 13, 0 => 4 | 13, 1 => 3 | 13, 2 => 9
  | 14, 0 => 3 | 14, 1 => 2 | 14, 2 => 9
  | 15, 0 => 2 | 15, 1 => 4 | 15, 2 => 9
  | 16, 0 => 4 | 16, 1 => 1 | 16, 2 => 10
  | 17, 0 => 1 | 17, 1 => 3 | 17, 2 => 10
  | 18, 0 => 3 | 18, 1 => 4 | 18, 2 => 10
  | _, _ => 0

private def edgeFn (t : Fin 19) (i : Fin 3) : Fin 29 :=
  match t.1, i.1 with
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 1
  | 1, 0 => 1 | 1, 1 => 3 | 1, 2 => 4
  | 2, 0 => 5 | 2, 1 => 6 | 2, 2 => 3
  | 3, 0 => 7 | 3, 1 => 4 | 3, 2 => 6
  | 4, 0 => 7 | 4, 1 => 8 | 4, 2 => 9
  | 5, 0 => 10 | 5, 1 => 11 | 5, 2 => 8
  | 6, 0 => 12 | 6, 1 => 9 | 6, 2 => 11
  | 7, 0 => 12 | 7, 1 => 13 | 7, 2 => 14
  | 8, 0 => 15 | 8, 1 => 16 | 8, 2 => 13
  | 9, 0 => 2 | 9, 1 => 14 | 9, 2 => 16
  | 10, 0 => 17 | 10, 1 => 18 | 10, 2 => 19
  | 11, 0 => 5 | 11, 1 => 20 | 11, 2 => 18
  | 12, 0 => 21 | 12, 1 => 19 | 12, 2 => 20
  | 13, 0 => 22 | 13, 1 => 23 | 13, 2 => 24
  | 14, 0 => 10 | 14, 1 => 25 | 14, 2 => 23
  | 15, 0 => 17 | 15, 1 => 24 | 15, 2 => 25
  | 16, 0 => 21 | 16, 1 => 26 | 16, 2 => 27
  | 17, 0 => 15 | 17, 1 => 28 | 17, 2 => 26
  | 18, 0 => 22 | 18, 1 => 27 | 18, 2 => 28
  | _, _ => 0

private def oppFn (d : Fin 19 × Fin 3) : Fin 19 × Fin 3 :=
  match d.1.1, d.2.1 with
  | 0, 0 => (0, 0) | 0, 1 => (9, 0) | 0, 2 => (1, 0)
  | 1, 0 => (0, 2) | 1, 1 => (2, 2) | 1, 2 => (3, 1)
  | 2, 0 => (11, 0) | 2, 1 => (3, 2) | 2, 2 => (1, 1)
  | 3, 0 => (4, 0) | 3, 1 => (1, 2) | 3, 2 => (2, 1)
  | 4, 0 => (3, 0) | 4, 1 => (5, 2) | 4, 2 => (6, 1)
  | 5, 0 => (14, 0) | 5, 1 => (6, 2) | 5, 2 => (4, 1)
  | 6, 0 => (7, 0) | 6, 1 => (4, 2) | 6, 2 => (5, 1)
  | 7, 0 => (6, 0) | 7, 1 => (8, 2) | 7, 2 => (9, 1)
  | 8, 0 => (17, 0) | 8, 1 => (9, 2) | 8, 2 => (7, 1)
  | 9, 0 => (0, 1) | 9, 1 => (7, 2) | 9, 2 => (8, 1)
  | 10, 0 => (15, 0) | 10, 1 => (11, 2) | 10, 2 => (12, 1)
  | 11, 0 => (2, 0) | 11, 1 => (12, 2) | 11, 2 => (10, 1)
  | 12, 0 => (16, 0) | 12, 1 => (10, 2) | 12, 2 => (11, 1)
  | 13, 0 => (18, 0) | 13, 1 => (14, 2) | 13, 2 => (15, 1)
  | 14, 0 => (5, 0) | 14, 1 => (15, 2) | 14, 2 => (13, 1)
  | 15, 0 => (10, 0) | 15, 1 => (13, 2) | 15, 2 => (14, 1)
  | 16, 0 => (12, 0) | 16, 1 => (17, 2) | 16, 2 => (18, 1)
  | 17, 0 => (8, 0) | 17, 1 => (18, 2) | 17, 2 => (16, 1)
  | 18, 0 => (13, 0) | 18, 1 => (16, 2) | 18, 2 => (17, 1)
  | _, _ => (0, 0)

private def nextCornerFn (d : Fin 19 × Fin 3) : Fin 19 × Fin 3 :=
  ((oppFn d).1, (oppFn d).2 + 1)

private lemma link_bounded :
    ∀ d₁ d₂ : Fin 19 × Fin 3, vertFn d₁.1 d₁.2 = vertFn d₂.1 d₂.2 →
      ∃ k : Fin 10, nextCornerFn^[k.1] d₁ = d₂ := by
  decide +kernel

private lemma adj_of_zero :
    ∀ u : Fin 11,
      Relation.ReflTransGen (fun a b => ∃ t i, vertFn t i = a ∧ vertFn t (i + 1) = b) 0 u := by
  intro u
  have h01 : ∃ t i, vertFn t i = 0 ∧ vertFn t (i + 1) = 1 := ⟨1, 0, rfl, rfl⟩
  have h02 : ∃ t i, vertFn t i = 0 ∧ vertFn t (i + 1) = 2 := ⟨4, 0, rfl, rfl⟩
  have h03 : ∃ t i, vertFn t i = 0 ∧ vertFn t (i + 1) = 3 := ⟨7, 0, rfl, rfl⟩
  have h05 : ∃ t i, vertFn t i = 0 ∧ vertFn t (i + 1) = 5 := ⟨3, 1, rfl, rfl⟩
  have h06 : ∃ t i, vertFn t i = 0 ∧ vertFn t (i + 1) = 6 := ⟨6, 1, rfl, rfl⟩
  have h07 : ∃ t i, vertFn t i = 0 ∧ vertFn t (i + 1) = 7 := ⟨9, 1, rfl, rfl⟩
  have h14 : ∃ t i, vertFn t i = 1 ∧ vertFn t (i + 1) = 4 := ⟨12, 0, rfl, rfl⟩
  have h18 : ∃ t i, vertFn t i = 1 ∧ vertFn t (i + 1) = 8 := ⟨11, 1, rfl, rfl⟩
  have h29 : ∃ t i, vertFn t i = 2 ∧ vertFn t (i + 1) = 9 := ⟨14, 1, rfl, rfl⟩
  have h1_10 : ∃ t i, vertFn t i = 1 ∧ vertFn t (i + 1) = 10 := ⟨16, 1, rfl, rfl⟩
  fin_cases u
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h01
  · exact Relation.ReflTransGen.single h02
  · exact Relation.ReflTransGen.single h03
  · exact (Relation.ReflTransGen.single h01).tail h14
  · exact Relation.ReflTransGen.single h05
  · exact Relation.ReflTransGen.single h06
  · exact Relation.ReflTransGen.single h07
  · exact (Relation.ReflTransGen.single h01).tail h18
  · exact (Relation.ReflTransGen.single h02).tail h29
  · exact (Relation.ReflTransGen.single h01).tail h1_10

private lemma adj_symm :
    ∀ u v : Fin 11,
      (∃ t i, vertFn t i = u ∧ vertFn t (i + 1) = v) →
      (∃ t i, vertFn t i = v ∧ vertFn t (i + 1) = u) := by
  decide +kernel

private lemma adj_to_zero (u : Fin 11) :
    Relation.ReflTransGen (fun a b => ∃ t i, vertFn t i = a ∧ vertFn t (i + 1) = b) u 0 := by
  induction adj_of_zero u with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact Relation.ReflTransGen.head (adj_symm _ _ h) ih

private def counterexample : DiskTriangulation 10 where
  numEdges := 29
  numFaces := 19
  eb := 0
  vert := vertFn
  edge := edgeFn
  bdry_dart := (0, 0)
  opp := oppFn
  bdry_unique := by decide +kernel
  bdry_loop := by decide
  no_interior_loops := by decide +kernel
  opp_bdry := by decide
  opp_ne_self := by decide +kernel
  opp_invol := by decide +kernel
  opp_edge := by decide +kernel
  opp_orient := by decide +kernel
  edge_unique := by decide +kernel
  edge_surj := by decide +kernel
  no_interior_multiedge := by decide +kernel
  vertex_link_single := by
    intro x
    refine ⟨?_, ?_⟩
    · revert x
      decide +kernel
    · intro d₁ d₂ h₁ h₂
      obtain ⟨k, hk⟩ := link_bounded d₁ d₂ (h₁.trans h₂.symm)
      exact ⟨k.1, hk⟩
  connected := fun u v => (adj_to_zero u).trans (adj_of_zero v)
  euler_disk := by decide

private def indepSet : Finset (Fin 11) := {5, 6, 7, 8, 9, 10}

private lemma indepSet_no_adj :
    ∀ u ∈ indepSet, ∀ v ∈ indepSet, ¬ counterexample.Adj u v := by
  change ∀ u ∈ indepSet, ∀ v ∈ indepSet, ¬ ∃ t i, vertFn t i = u ∧ vertFn t (i + 1) = v
  decide +kernel

private lemma counterexample_not_hamiltonian : ¬ HasHamiltonianCircuit counterexample := by
  rintro ⟨f, hf⟩
  let S : Finset (Fin 11) := Finset.univ.filter (fun i => f i ∈ indepSet)
  have hS_card : S.card = 6 := by
    have hbij : S.card = indepSet.card := by
      refine Finset.card_bij (fun i _ => f i) (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun i₁ _ i₂ _ h => f.injective h) (fun y hy => ⟨f.symm y, ?_, f.apply_symm_apply y⟩)
      simp [S, hy]
    rw [hbij]
    decide
  let S' : Finset (Fin 11) := S.image (fun i : Fin 11 => i + 1)
  have hS'_card : S'.card = 6 := by
    rw [Finset.card_image_of_injective S (fun a b h => add_right_cancel h), hS_card]
  have hdisj : Disjoint S S' := by
    rw [Finset.disjoint_left]
    intro j hjS hjS'
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hjS'
    have hiI : f i ∈ indepSet := (Finset.mem_filter.mp hiS).2
    have hjI : f (i + 1) ∈ indepSet := (Finset.mem_filter.mp hjS).2
    exact indepSet_no_adj (f i) hiI (f (i + 1)) hjI (hf i)
  have hle : (S ∪ S').card ≤ (Finset.univ : Finset (Fin 11)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj, hS_card, hS'_card, Finset.card_univ,
    Fintype.card_fin] at hle
  omega

end MO144853Proof

theorem OMA.solution : type_of% @OMA.S_mo_144853.main := by
  intro h
  exact MO144853Proof.counterexample_not_hamiltonian (h 10 MO144853Proof.counterexample)
