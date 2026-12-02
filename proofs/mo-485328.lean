import OMAStatements.S_mo_485328
import Mathlib

theorem OMA.aux485328_gen_eq_zero (G : OMA.S_mo_485328.Graph Unit) :
    OMA.S_mo_485328.gen ℝ G = 0 := by
  unfold OMA.S_mo_485328.gen
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hj : OMA.S_mo_485328.joinG G G = G := by
    unfold OMA.S_mo_485328.joinG
    convert Finset.union_self G
  have hmem : Finsupp.single (OMA.S_mo_485328.joinG G G) (1 : ℝ) - Finsupp.single G 1
      - Finsupp.single G 1 ∈ OMA.S_mo_485328.relations ℝ Unit := by
    unfold OMA.S_mo_485328.relations
    exact Submodule.subset_span ⟨G, G, rfl⟩
  rw [hj] at hmem
  have h2 := Submodule.neg_mem _ hmem
  simpa using h2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485328.main) := by
  intro h
  obtain ⟨N, -, hN⟩ := h ℝ Unit 1 one_ne_zero
  have h1 := hN {((), ())}
  rw [OMA.aux485328_gen_eq_zero, map_zero] at h1
  have hd : OMA.S_mo_485328.deg ({((), ())} : OMA.S_mo_485328.Graph Unit) () = 2 := by
    unfold OMA.S_mo_485328.deg
    simp [Finset.filter_singleton]
  unfold OMA.S_mo_485328.weight at h1
  rw [Finset.sum_singleton, hd] at h1
  norm_num at h1
