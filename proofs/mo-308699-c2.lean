import OMAStatements.S_mo_308699_c2

open OMA.S_mo_308699_c2

theorem OMA.solution : type_of% @OMA.S_mo_308699_c2.main := by
  classical
  intro K V _ _ _ _ _ _ T hd
  have fibers (L : Projectivization K V) :
      (Eigen T L → Nonempty (Planes T L ≃ Projectivization K (V ⧸ L.submodule))) ∧
      (¬ Eigen T L → ∃! P : Projectivization K (V ⧸ L.submodule),
        (L.submodule.map T).map L.submodule.mkQ ≤ P.submodule) := by
    let S := (L.submodule.map T).map L.submodule.mkQ
    have bot : S = ⊥ ↔ Eigen T L := by
      unfold S Eigen
      rw [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
    constructor
    · intro he
      have hall (P : Projectivization K (V ⧸ L.submodule)) : S ≤ P.submodule := by
        rw [bot.mpr he]
        exact bot_le
      exact ⟨Equiv.subtypeUnivEquiv hall⟩
    · intro he
      have hdS : Module.finrank K S = 1 :=
        le_antisymm (((Submodule.finrank_map_le _ _).trans
          (Submodule.finrank_map_le T L.submodule)).trans L.finrank_submodule.le)
          (Submodule.one_le_finrank_iff.mpr (mt bot.mp he))
      refine ⟨Projectivization.mk'' S hdS, ?_, ?_⟩
      · change S ≤ (Projectivization.mk'' S hdS).submodule
        rw [Projectivization.submodule_mk'']
      · intro P hP
        apply Projectivization.submodule_injective
        rw [Projectivization.submodule_mk'']
        exact (Submodule.eq_of_le_of_finrank_eq hP (hdS.trans P.finrank_submodule.symm)).symm
  refine ⟨fibers, ?_⟩
  letI := Fintype.ofFinite (Projectivization K V)
  have count (L : Projectivization K V) :
      Nat.card (Planes T L) = 1 + Nat.card K * (if Eigen T L then 1 else 0) := by
    by_cases h : Eigen T L
    · have dim := L.submodule.finrank_quotient_add_finrank
      rw [hd, L.finrank_submodule] at dim
      rw [if_pos h, Nat.card_congr ((fibers L).1 h).some,
        Projectivization.card_of_finrank_two _ _ (by omega), mul_one, add_comm]
    · rw [if_neg h, mul_zero, add_zero]
      obtain ⟨P, hp, uniq⟩ := (fibers L).2 h
      exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b =>
        Subtype.ext ((uniq _ a.2).trans (uniq _ b.2).symm)⟩, ⟨⟨P,hp⟩⟩⟩
  letI : ∀ L : Projectivization K V, Finite (Planes T L) := by
    intro L
    letI : Finite (V ⧸ L.submodule) := Finite.of_surjective _ L.submodule.mkQ_surjective
    exact inferInstance
  rw [Nat.card_sigma]
  simp_rw [count]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Nat.card_eq_fintype_card (α := Projectivization K V),
    Nat.card_eq_fintype_card (α := {L // Eigen T L}), Fintype.card_subtype]
  all_goals simp
