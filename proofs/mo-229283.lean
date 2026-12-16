import OMAStatements.S_mo_229283
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229283.main := by
  intro R P _ _ _ _ _ _ _ x m u hx hspan C
  have hCdef : C = Submodule.span R (Set.range u) := rfl
  have key : ∃ r : R, r ≠ 0 ∧ ∀ p : P, r • p ∈ C := by
    set I : Ideal R := Ideal.span {x}
    have h1 : C.map (I • (⊤ : Submodule R P)).mkQ = ⊤ := by
      rw [hCdef, Submodule.map_span, ← hspan, ← Set.range_comp]
      rfl
    have h2 : C ⊔ I • (⊤ : Submodule R P) = ⊤ := by
      have := congrArg (Submodule.comap (I • (⊤ : Submodule R P)).mkQ) h1
      rw [Submodule.comap_map_mkQ, Submodule.comap_top] at this
      rw [sup_comm]; exact this
    have h3 : (⊤ : Submodule R (P ⧸ C)) ≤ I • (⊤ : Submodule R (P ⧸ C)) := by
      have := congrArg (Submodule.map C.mkQ) h2
      rw [Submodule.map_sup, Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] at this
      rw [Submodule.mkQ_map_self, bot_sup_eq] at this
      exact this.ge
    obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I ⊤
      (Module.Finite.fg_top) h3
    refine ⟨r, ?_, ?_⟩
    · rintro rfl
      apply hx.not_isUnit
      rw [zero_sub, Ideal.neg_mem_iff, Ideal.mem_span_singleton] at hr1
      exact isUnit_of_dvd_one hr1
    · intro p
      have := hr (C.mkQ p) Submodule.mem_top
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
      exact this
  obtain ⟨r, hr0, hr⟩ := key
  clear_value C
  have htop : (∀ (r : R) (p : P), r ≠ 0 → r • p ∈ C → p ∈ C) → C = ⊤ := fun h =>
    eq_top_iff.2 fun p _ => h r p hr0 (hr p)
  refine ⟨⟨fun h r p _ _ => h ▸ Submodule.mem_top, htop⟩, ⟨?_, ?_⟩⟩
  · intro h
    refine ⟨Empty, 0, ?_⟩
    intro a b _
    induction a using Submodule.Quotient.induction_on
    induction b using Submodule.Quotient.induction_on
    rw [Submodule.Quotient.eq, h]
    exact Submodule.mem_top
  · rintro ⟨ι, f, hf⟩
    apply htop
    intro s p hs hsp
    have h0 : f (C.mkQ (s • p)) = 0 := by
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero C).2 hsp, map_zero]
    rw [map_smul, map_smul, smul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact absurd h0 hs
    · have : C.mkQ p = 0 := hf (by rw [h0, map_zero])
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this

