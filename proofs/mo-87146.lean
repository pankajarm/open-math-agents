import OMAStatements.S_mo_87146
import Mathlib

theorem OMA.mo87146_sf (R : Type*) [Ring R] [IsArtinianRing R] :
    OMA.S_mo_87146.SupremumFounded (Submodule R (ℕ →₀ R)) := by
  intro x y hxy
  obtain ⟨v, hvy, hvx⟩ := SetLike.exists_of_lt hxy
  set N := Submodule.span R ({v} : Set (ℕ →₀ R)) with hN
  have hNy : N ≤ y := by rw [Submodule.span_le]; simpa using hvy
  haveI : IsArtinian R N := isArtinian_span_of_finite R (Set.finite_singleton v)
  obtain ⟨t, ht, hmin⟩ := (wellFounded_lt (α := Submodule R N)).has_min
    {t | ¬ Submodule.map N.subtype t ≤ x} ⟨⊤, by
      simp only [Set.mem_setOf_eq, Submodule.map_subtype_top]
      intro h; exact hvx (h (Submodule.subset_span rfl))⟩
  refine ⟨Submodule.map N.subtype t, ⟨le_trans (Submodule.map_subtype_le N t) hNy, ht⟩, ?_⟩
  rintro u ⟨-, hux⟩ hut
  have huN : u ≤ N := le_trans hut (Submodule.map_subtype_le N t)
  have hu : Submodule.map N.subtype (Submodule.comap N.subtype u) = u := by
    rw [Submodule.map_comap_subtype]; exact inf_eq_right.mpr huN
  have hle : Submodule.comap N.subtype u ≤ t := by
    rw [← Submodule.map_le_map_iff_of_injective N.injective_subtype, hu]; exact hut
  have hnlt := hmin (Submodule.comap N.subtype u) (by simp only [Set.mem_setOf_eq, hu]; exact hux)
  have heq : Submodule.comap N.subtype u = t := by
    by_contra hne; exact hnlt (lt_of_le_of_ne hle hne)
  rw [← heq, hu]

def OMA.mo87146_T (R : Type*) [Ring R] (n : ℕ) : Submodule R (ℕ →₀ R) where
  carrier := {f | ∀ i < n, f i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by intro i _; simp
  smul_mem' := by
    intro c a ha i hi
    simp [ha i hi]

theorem OMA.solution : type_of% @OMA.S_mo_87146.main := by
  intro R _ _ _
  refine ⟨OMA.mo87146_sf R, ⟨Finsupp.single 0 1, ?_⟩, ⊥, ?_⟩
  · let g : R → Submodule.span R ({Finsupp.single 0 1} : Set (ℕ →₀ R)) :=
      fun r => ⟨r • Finsupp.single 0 1, Submodule.smul_mem _ r (Submodule.subset_span rfl)⟩
    refine Infinite.of_injective g ?_
    intro a b hab
    have h1 := congrArg Subtype.val hab
    have := congrArg (fun f : ℕ →₀ R => f 0) h1
    simpa [g] using this
  · intro hc
    rw [CompleteLattice.isCompactElement_iff_le_of_directed_sSup_le] at hc
    obtain ⟨z, ⟨n, rfl⟩, hz⟩ := hc (Set.range (fun n => OrderDual.toDual (OMA.mo87146_T R n)))
      (Set.range_nonempty _)
      (by
        rw [directedOn_range]
        apply Monotone.directed_le
        intro a b hab
        change OMA.mo87146_T R b ≤ OMA.mo87146_T R a
        intro f hf i hi
        exact hf i (lt_of_lt_of_le hi hab))
      (by
        rw [OrderDual.toDual_le, ofDual_sSup]
        intro f hf
        rw [Submodule.mem_bot]
        ext i
        have := (Submodule.mem_sInf.mp hf) (OMA.mo87146_T R (i + 1)) ⟨i + 1, rfl⟩
        exact this i (Nat.lt_succ_self i))
    change OMA.mo87146_T R n ≤ ⊥ at hz
    have hmem : Finsupp.single n (1 : R) ∈ OMA.mo87146_T R n := by
      intro i hi
      simp [Nat.ne_of_gt hi]
    have := hz hmem
    rw [Submodule.mem_bot] at this
    have := congrArg (fun z => z n) this
    simp at this
