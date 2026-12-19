import OMAStatements.S_mo_353925
import Mathlib
-- Credit: @pankajarm

open MvPolynomial

namespace OMA.X283w2E

open Module

lemma finrank_le_of_le' {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {s t : Submodule K M} [FiniteDimensional K t] (h : s ≤ t) :
    finrank K s ≤ finrank K t := by
  rcases h.lt_or_eq with h | h
  · exact (Submodule.finrank_lt_finrank_of_lt h).le
  · rw [h]

open Classical in
lemma fin_family {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]
    (V : Submodule K M) [FiniteDimensional K V] (W : ι → Submodule K M) :
    ∃ s : Finset ι, s.card ≤ finrank K V ∧
      ∀ x ∈ V, (∀ i ∈ s, x ∈ W i) → ∀ i, x ∈ W i := by
  let Q : Finset ι → Submodule K M := fun s => V ⊓ ⨅ i ∈ s, W i
  have memQ : ∀ s x, x ∈ Q s ↔ x ∈ V ∧ ∀ i ∈ s, x ∈ W i := by
    intro s x
    simp only [Q, Submodule.mem_inf, Submodule.mem_iInf]
  have QleV : ∀ s, Q s ≤ V := fun s => inf_le_left
  have hfd : ∀ s, FiniteDimensional K (Q s) := fun s =>
    Submodule.finiteDimensional_of_le (QleV s)
  have hex : ∃ m, ∃ s : Finset ι, finrank K (Q s) = m ∧ s.card + m ≤ finrank K V := by
    refine ⟨finrank K (Q ∅), ∅, rfl, ?_⟩
    simp only [Finset.card_empty, zero_add]
    exact finrank_le_of_le' (QleV ∅)
  obtain ⟨s, hs1, hs2⟩ := Nat.find_spec hex
  refine ⟨s, by omega, ?_⟩
  intro x hxV hxs i
  by_contra hxi
  have hlt : Q (insert i s) < Q s := by
    rw [SetLike.lt_iff_le_and_exists]
    refine ⟨fun y hy => ?_, x, (memQ s x).mpr ⟨hxV, hxs⟩, fun hx => ?_⟩
    · rw [memQ] at hy ⊢
      exact ⟨hy.1, fun j hj => hy.2 j (Finset.mem_insert_of_mem hj)⟩
    · exact hxi (((memQ _ x).mp hx).2 i (Finset.mem_insert_self i s))
  have hr := Submodule.finrank_lt_finrank_of_lt hlt
  have hmin := Nat.find_min' hex ⟨insert i s, rfl, by
    have := Finset.card_insert_le i s
    omega⟩
  omega


open OMA.S_mo_353925

lemma aeval_moment {n : ℕ} (A : Mat n) (z : Coord n → ℂ) :
    aeval z (moment A) = ∑ i, ∑ j, z (Sum.inr i) * A i j * z (Sum.inl j) := by
  simp [moment, map_sum]

lemma conormal_eq {n : ℕ} {U : Type} (Y : U → Mat n) :
    conormal Y = zeroLocus ℂ (J Y) := by
  ext z
  simp only [conormal, Set.mem_ofPred_eq, mem_zeroLocus_iff, J]
  constructor
  · intro h p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨u, rfl⟩
      rw [aeval_moment]; exact h u
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro a x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
  · intro h u
    rw [← aeval_moment]
    exact h _ (Ideal.subset_span ⟨u, rfl⟩)

lemma vanish_iff {n : ℕ} {U : Type} (Y : U → Mat n) (p : P n) :
    (∀ z ∈ conormal Y, aeval z p = 0) ↔ p ∈ (J Y).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff, conormal_eq]

lemma reduced_iff {n : ℕ} {G U : Type} [Group G] (R : G → Mat n) (Y : U → Mat n) :
    IsReduced (reduction R Y) ↔
      ∀ p, p ∈ (⨅ g, fixed R Y g) → p ∈ (J Y).radical → p ∈ J Y := by
  constructor
  · intro hred p hpS hpr
    obtain ⟨k, hk⟩ := hpr
    let a : reduction R Y := ⟨proj Y p, Subalgebra.mem_map.mpr ⟨p, hpS, rfl⟩⟩
    have ha : a ^ k = 0 := by
      apply Subtype.ext
      change (proj Y p) ^ k = 0
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hk
    have h0 : a = 0 := hred.eq_zero a ⟨k, ha⟩
    have : proj Y p = 0 := congrArg Subtype.val h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  · intro H
    refine ⟨fun x ⟨k, hk⟩ => ?_⟩
    obtain ⟨p, hpS, hpx⟩ := Subalgebra.mem_map.mp x.property
    have hk' : (proj Y p) ^ k = 0 := by
      rw [hpx]; exact congrArg Subtype.val hk
    rw [← map_pow] at hk'
    have hpk : p ^ k ∈ J Y := Ideal.Quotient.eq_zero_iff_mem.mp hk'
    have hpJ := H p hpS ⟨k, hpk⟩
    apply Subtype.ext
    change x.val = 0
    rw [← hpx]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpJ

lemma all_tests {n : ℕ} {G U : Type} [Group G] (R : G → Mat n) (Y : U → Mat n) (p : P n) :
    (∀ i, p ∈ test R Y i) ↔ p ∈ (⨅ g, fixed R Y g) ∧ p ∈ (J Y).radical := by
  rw [← vanish_iff, Algebra.mem_iInf]
  constructor
  · intro h
    exact ⟨fun g => h (.inl g), fun z hz => h (.inr ⟨z, hz⟩)⟩
  · rintro ⟨h1, h2⟩ (g | z)
    · exact h1 g
    · exact h2 z.val z.property

theorem res {n : ℕ} {G U : Type} [Group G] (R : G → Mat n) (Y : U → Mat n) :
    IsReduced (reduction R Y) ↔ ∀ d : ℕ, ∃ s : Finset (G ⊕ ↥(conormal Y)),
      s.card ≤ Module.finrank ℂ (restrictTotalDegree (Coord n) ℂ d) ∧
      ∀ p : P n, p.totalDegree ≤ d → (∀ i ∈ s, p ∈ test R Y i) → p ∈ J Y := by
  rw [reduced_iff]
  constructor
  · intro H d
    obtain ⟨s, hs, hall⟩ := fin_family (restrictTotalDegree (Coord n) ℂ d) (test R Y)
    refine ⟨s, hs, fun p hp hps => ?_⟩
    have := (all_tests R Y p).mp
      (hall p ((mem_restrictTotalDegree _ _ _).mpr hp) hps)
    exact H p this.1 this.2
  · intro H p hpS hpr
    obtain ⟨s, _, hs⟩ := H p.totalDegree
    exact hs p le_rfl fun i _ => (all_tests R Y p).mpr ⟨hpS, hpr⟩ i

end OMA.X283w2E

theorem OMA.solution : type_of% @OMA.S_mo_353925.main := by
  intro n G U _ R Y
  exact OMA.X283w2E.res R Y
