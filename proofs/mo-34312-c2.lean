import OMAStatements.S_mo_34312_c2
import Mathlib

namespace KRad34312

open LieAlgebra OMA.S_mo_34312_c2

variable {K L : Type} [Field K] [LieRing L] [LieAlgebra K L]

lemma quotHom_apply (I : LieIdeal K L) (x : L) :
    quotHom K L I x = LieSubmodule.Quotient.mk' I x := rfl

lemma quotHom_surj (I : LieIdeal K L) : Function.Surjective (quotHom K L I) :=
  LieSubmodule.Quotient.surjective_mk' I

lemma ker_quotHom (I : LieIdeal K L) : (quotHom K L I).ker = I := by
  ext x
  rw [LieHom.mem_ker, quotHom_apply, LieSubmodule.Quotient.mk_eq_zero]

variable {L' : Type} [LieRing L'] [LieAlgebra K L']

lemma map_derived_le (f : L →ₗ⁅K⁆ L') (J : LieIdeal K L) (k : ℕ) :
    (derivedSeriesOfIdeal K L k J).map f ≤ derivedSeriesOfIdeal K L' k (J.map f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [derivedSeriesOfIdeal_succ]
    exact le_trans (LieIdeal.map_bracket_le f) (LieSubmodule.mono_lie ih ih)

lemma map_derived_eq (f : L →ₗ⁅K⁆ L') (hf : Function.Surjective f) (J : LieIdeal K L) (k : ℕ) :
    (derivedSeriesOfIdeal K L k J).map f = derivedSeriesOfIdeal K L' k (J.map f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [derivedSeriesOfIdeal_succ]
    rw [LieIdeal.map_bracket_eq f hf, ih]

variable [CharZero K] [Module.Finite K L]

/-- The preimage of a solvable ideal of `L ⧸ I`, for `I` inside the radical, lies in the radical. -/
lemma comap_le_radical (I : LieIdeal K L) (hI : I ≤ radical K L) (S : LieIdeal K (L ⧸ I))
    (hS : ∃ k, derivedSeriesOfIdeal K (L ⧸ I) k S = ⊥) :
    S.comap (quotHom K L I) ≤ radical K L := by
  obtain ⟨k, hk⟩ := hS
  obtain ⟨m, hm⟩ := (LieAlgebra.isSolvable_iff K (radical K L)).mp inferInstance
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hm
  set J := S.comap (quotHom K L I)
  have h1 : derivedSeriesOfIdeal K L k J ≤ I := by
    rw [← ker_quotHom I, ← LieIdeal.map_eq_bot_iff, ← le_bot_iff]
    calc (derivedSeriesOfIdeal K L k J).map (quotHom K L I)
        ≤ derivedSeriesOfIdeal K (L ⧸ I) k (J.map (quotHom K L I)) := map_derived_le _ _ _
      _ ≤ derivedSeriesOfIdeal K (L ⧸ I) k S :=
          derivedSeriesOfIdeal_mono (LieIdeal.map_comap_le) k
      _ = ⊥ := hk
  have h2 : derivedSeriesOfIdeal K L (m + k) J = ⊥ := by
    rw [derivedSeriesOfIdeal_add, ← le_bot_iff, ← hm]
    exact derivedSeriesOfIdeal_mono (h1.trans hI) m
  have : IsSolvable J := LieAlgebra.IsSolvable.mk (R := K) (k := m + k)
    ((LieIdeal.derivedSeries_eq_bot_iff J _).mpr h2)
  exact (LieIdeal.solvable_iff_le_radical K L J).mp this

/-- If the quotient has trivial Killing radical, the radical lies in the ideal. -/
lemma radical_le (I : LieIdeal K L) (h : LieIdeal.killingCompl K (L ⧸ I) ⊤ = ⊥) :
    radical K L ≤ I := by
  have : IsKilling K (L ⧸ I) := ⟨h⟩
  have hrad : radical K (L ⧸ I) = ⊥ := HasTrivialRadical.radical_eq_bot
  obtain ⟨m, hm⟩ := (LieAlgebra.isSolvable_iff K (radical K L)).mp inferInstance
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hm
  have hsol : IsSolvable ((radical K L).map (quotHom K L I)) := by
    refine LieAlgebra.IsSolvable.mk (R := K) (k := m) ?_
    rw [LieIdeal.derivedSeries_eq_bot_iff, ← map_derived_eq _ (quotHom_surj I), hm]
    simp
  have h3 : (radical K L).map (quotHom K L I) ≤ radical K (L ⧸ I) :=
    (LieIdeal.solvable_iff_le_radical K (L ⧸ I) _).mp hsol
  rw [hrad, le_bot_iff, LieIdeal.map_eq_bot_iff, ker_quotHom] at h3
  exact h3

lemma chain_mono (n : ℕ) : killingChain K L n ≤ killingChain K L (n + 1) := by
  intro x hx
  change x ∈ (LieIdeal.killingCompl K (L ⧸ killingChain K L n) ⊤).comap
      (quotHom K L (killingChain K L n))
  rw [LieIdeal.mem_comap]
  have : quotHom K L (killingChain K L n) x = 0 := by
    rw [← LieHom.mem_ker, ker_quotHom]; exact hx
  rw [this]; exact zero_mem _

lemma chain_le (n : ℕ) : killingChain K L n ≤ radical K L := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    apply comap_le_radical _ ih
    obtain ⟨k, hk⟩ := (LieAlgebra.isSolvable_iff K (radical K (L ⧸ killingChain K L n))).mp
      inferInstance
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
    refine ⟨k, ?_⟩
    rw [← le_bot_iff, ← hk]
    exact derivedSeriesOfIdeal_mono (killingCompl_top_le_radical K _) k

lemma chain_strict (n : ℕ) (hne : killingChain K L n ≠ radical K L) :
    killingChain K L n < killingChain K L (n + 1) := by
  refine lt_of_le_of_ne (chain_mono n) fun heq => hne ?_
  refine le_antisymm (chain_le n) (radical_le _ ?_)
  set I := killingChain K L n
  have hS : (LieIdeal.killingCompl K (L ⧸ I) ⊤).comap (quotHom K L I) = I := heq.symm
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := quotHom_surj I y
  have hx : x ∈ (LieIdeal.killingCompl K (L ⧸ I) ⊤).comap (quotHom K L I) :=
    LieIdeal.mem_comap.mpr hy
  rw [hS] at hx
  have : quotHom K L I x = 0 := by rw [← LieHom.mem_ker, ker_quotHom]; exact hx
  rw [this]; exact zero_mem _

lemma chain_rank (n : ℕ) : killingChain K L n = radical K L ∨
    n ≤ Module.finrank K (LieSubmodule.toSubmodule (killingChain K L n)) := by
  induction n with
  | zero => right; exact Nat.zero_le _
  | succ n ih =>
    by_cases h : killingChain K L (n + 1) = radical K L
    · left; exact h
    right
    have hne : killingChain K L n ≠ radical K L := by
      intro h'
      apply h
      exact le_antisymm (chain_le _) (h' ▸ chain_mono n)
    have hlt := chain_strict n hne
    have hlt' : LieSubmodule.toSubmodule (killingChain K L n) <
        LieSubmodule.toSubmodule (killingChain K L (n + 1)) := hlt
    have := Submodule.finrank_lt_finrank_of_lt hlt'
    rcases ih with ih | ih
    · exact absurd ih hne
    · omega

end KRad34312

open KRad34312 in
theorem OMA.solution : type_of% @OMA.S_mo_34312_c2.main := by
  intro K L _ _ _ _ _
  refine ⟨chain_mono, chain_le, chain_strict, ?_⟩
  set r := Module.finrank K (LieSubmodule.toSubmodule (LieAlgebra.radical K L))
  rcases chain_rank (K := K) (L := L) r with h | h
  · exact h
  · by_contra hne
    have hlt : LieSubmodule.toSubmodule (OMA.S_mo_34312_c2.killingChain K L r) <
        LieSubmodule.toSubmodule (LieAlgebra.radical K L) :=
      lt_of_le_of_ne (chain_le r) (fun e => hne (LieSubmodule.toSubmodule_injective e))
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
