import OMAStatements.S_mo_499183_c2
import Mathlib.Algebra.Group.Subgroup.Map

open OMA.S_mo_499183_c2

private theorem inclusion {I G : Type} [Group G] {s : I → G} {m : I → I → ℕ}
    (h : cox s m) (A B : Set I) : par s A ≤ par s B ↔ A ⊆ B := by
  constructor
  · intro le i hi
    exact (h.2.1 B i).mp (le ((h.2.1 A i).mpr hi))
  · intro sub
    exact Subgroup.closure_mono (Set.image_mono sub)

theorem OMA.solution : type_of% @OMA.S_mo_499183_c2.main := by
  intro I J G H gg gh s t m n hs ht d hd
  have criterion : lifts s t d ↔ ∀ i j, n (d i) (d j) ∣ m i j := by
    constructor
    · rintro ⟨f, _, hf, _⟩ i j
      apply (ht.2.2.1 (d i) (d j) (m i j)).mp
      have h := (hs.2.2.1 i j (m i j)).mpr (Nat.dvd_refl _)
      simpa only [map_pow, map_mul, map_one, hf] using congrArg f h
    · intro h
      obtain ⟨f, hf⟩ := hs.2.2.2 H (fun i => t (d i))
        (fun i j => (ht.2.2.1 _ _ _).mpr (h i j))
      have hp (A : Set I) : (par s A).map f = par t (d '' A) := by
        unfold par
        rw [MonoidHom.map_closure, Set.image_image, Set.image_image]
        simp only [hf]
      refine ⟨f, ?_, hf, hp⟩
      intro y
      have he : d '' Set.univ = Set.univ := by
        apply Set.eq_univ_of_forall
        intro j
        obtain ⟨i, rfl⟩ := hd j
        exact ⟨i, Set.mem_univ _, rfl⟩
      have hy : y ∈ (par s Set.univ).map f := by
        rw [hp, he, ht.1]
        exact Subgroup.mem_top _
      obtain ⟨x, _, hxy⟩ := hy
      exact ⟨x, hxy⟩
  refine ⟨?_, ?_, criterion, ?_⟩
  · intro A B
    rw [inclusion ht, inclusion hs]
    exact Set.image_subset_iff
  · intro B
    have he : d '' (d ⁻¹' B) = B := by
      apply Set.Subset.antisymm
      · rintro _ ⟨i, hi, rfl⟩
        exact hi
      · intro j hj
        obtain ⟨i, rfl⟩ := hd j
        exact ⟨i, hj, rfl⟩
    rw [he]
  · intro i j hm hn h
    have hdvd := criterion.mp h i j
    rw [hm, hn] at hdvd
    exact (by decide : ¬ (3:ℕ) ∣ 2) hdvd
