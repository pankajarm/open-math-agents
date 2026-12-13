import OMAStatements.S_mo_366586
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_366586.main := by
  intro HX HN HQ _ _ _ α β δ h1 h2 h3 hQ
  have kerβ : ∀ i, 1 ≤ i → (β i).ker = ⊤ := by
    intro i hi
    have := hQ i hi
    ext x; simp [AddMonoidHom.mem_ker, Subsingleton.elim (β i x) 0]
  have rangeδ : ∀ i, 1 ≤ i → (δ i).range = ⊥ := by
    intro i hi
    have := hQ i hi
    ext x; constructor
    · rintro ⟨y, rfl⟩; simp [Subsingleton.elim y 0]
    · intro hx; rw [AddSubgroup.mem_bot] at hx; subst hx; exact ⟨0, map_zero _⟩
  have surjα : ∀ i, 1 ≤ i → Function.Surjective (α i) := by
    intro i hi
    rw [← AddMonoidHom.range_eq_top, h1, kerβ i hi]
  have α1ker : (δ 0).range = (α 1).ker := h3 0
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, surjα i (by omega)⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [← AddMonoidHom.ker_eq_bot_iff, ← h3 j, rangeδ j (by omega)]
  · intro hs
    refine ⟨?_, surjα 1 le_rfl, α1ker.symm⟩
    rw [← AddMonoidHom.ker_eq_bot_iff, ← h2 0]
    ext y; constructor
    · rintro ⟨x, rfl⟩
      have : x ∈ (α 0).range := by rw [AddMonoidHom.range_eq_top.mpr hs]; trivial
      rw [h1 0] at this
      exact this
    · intro hy; rw [AddSubgroup.mem_bot] at hy; subst hy; exact ⟨0, map_zero _⟩
  · intro hs hN hQ0
    have inj : Function.Injective (δ 0) := by
      rw [← AddMonoidHom.ker_eq_bot_iff, ← h2 0]
      ext y; constructor
      · rintro ⟨x, rfl⟩
        have : x ∈ (α 0).range := by rw [AddMonoidHom.range_eq_top.mpr hs]; trivial
        rw [h1 0] at this
        exact this
      · intro hy; rw [AddSubgroup.mem_bot] at hy; subst hy; exact ⟨0, map_zero _⟩
    have surj : Function.Surjective (δ 0) := by
      rw [← AddMonoidHom.range_eq_top, α1ker]
      ext x; simp [AddMonoidHom.mem_ker, Subsingleton.elim (α 1 x) 0]
    refine ⟨⟨inj, surj⟩, ?_⟩
    intro hinj
    obtain ⟨a, b, hab⟩ := hQ0.exists_pair_ne
    exact hab (inj (hinj (Subsingleton.elim _ _)))
