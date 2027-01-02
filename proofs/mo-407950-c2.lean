import OMAStatements.S_mo_407950_c2
import Mathlib

namespace DZ4
open OMA.S_mo_407950_c2

/-- clauses true on all of `s` -/
noncomputable def implied {N : ℕ} (s : Set (Fin N → Bool)) : Finset (Clause N) := by
  classical exact Finset.univ.filter (fun c => ∀ σ ∈ s, Sat c σ)

theorem upper (N : ℕ) : W N ≤ 2 ^ ((2 * N) ^ 3) := by
  classical
  let φ : {s : Set (Fin N → Bool) // ∃ (M : ℕ) (f : Fin M → Clause N), solSet N M f = s} →
      Finset (Clause N) := fun s => implied s.1
  have hφ : Function.Injective φ := by
    have key : ∀ s : {s : Set (Fin N → Bool) // ∃ (M : ℕ) (f : Fin M → Clause N),
        solSet N M f = s}, s.1 = {σ | ∀ c ∈ implied s.1, Sat c σ} := by
      rintro ⟨s, M, f, rfl⟩
      ext σ
      simp only [Set.mem_ofPred_eq, implied, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hσ c hc; exact hc σ hσ
      · intro h m
        exact h (f m) (fun τ hτ => hτ m)
    intro a b hab
    apply Subtype.ext
    rw [key a, key b]
    simp only [φ] at hab
    rw [hab]
  unfold W
  calc Nat.card _ ≤ Nat.card (Finset (Clause N)) := Nat.card_le_card_of_injective φ hφ
    _ = 2 ^ ((2 * N) ^ 3) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_finset]
      congr 1
      simp [Fintype.card_prod, mul_comm]

/-- the positive clause on a 3-subset -/
noncomputable def posClause {N : ℕ} (t : Finset (Fin N)) (h : t.card = 3) : Clause N :=
  fun i => (t.orderEmbOfFin h i, true)

lemma sat_pos {N : ℕ} (t : Finset (Fin N)) (h : t.card = 3) (σ : Fin N → Bool) :
    Sat (posClause t h) σ ↔ ∃ v ∈ t, σ v = true := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, t.orderEmbOfFin_mem h i, hi⟩
  · rintro ⟨v, hv, hσ⟩
    have : v ∈ Set.range (t.orderEmbOfFin h) := by
      rw [Finset.range_orderEmbOfFin]; exact hv
    obtain ⟨i, rfl⟩ := this
    exact ⟨i, hσ⟩

theorem lower (N : ℕ) : 2 ^ (N.choose 3) ≤ W N := by
  classical
  let T := {t : Finset (Fin N) // t ∈ Finset.powersetCard 3 Finset.univ}
  have hT : ∀ t : T, t.1.card = 3 := fun t => (Finset.mem_powersetCard.mp t.2).2
  let formula : Finset T → Set (Fin N → Bool) := fun 𝒯 =>
    solSet N 𝒯.card (fun m => posClause (𝒯.equivFin.symm m).1 (hT _))
  have hmem : ∀ (𝒯 : Finset T) (σ : Fin N → Bool),
      σ ∈ formula 𝒯 ↔ ∀ t ∈ 𝒯, ∃ v ∈ t.1, σ v = true := by
    intro 𝒯 σ
    simp only [formula, solSet, Set.mem_ofPred_eq, sat_pos]
    constructor
    · intro h t ht
      have := h (𝒯.equivFin ⟨t, ht⟩)
      simpa using this
    · intro h m
      exact h _ (𝒯.equivFin.symm m).2
  let ψ : Finset T → {s : Set (Fin N → Bool) // ∃ (M : ℕ) (f : Fin M → Clause N),
      solSet N M f = s} := fun 𝒯 => ⟨formula 𝒯, _, _, rfl⟩
  have hψ : Function.Injective ψ := by
    intro 𝒜 ℬ hab
    have hab' : formula 𝒜 = formula ℬ := congrArg Subtype.val hab
    -- σ_t is false exactly on t
    have crit : ∀ (𝒯 : Finset T) (t : T),
        (fun v => decide (v ∉ t.1)) ∈ formula 𝒯 ↔ t ∉ 𝒯 := by
      intro 𝒯 t
      rw [hmem]
      constructor
      · intro h ht
        obtain ⟨v, hv, hσ⟩ := h t ht
        simp [hv] at hσ
      · intro h t' ht'
        by_contra hcon
        push Not at hcon
        have hsub : t'.1 ⊆ t.1 := by
          intro v hv
          have := hcon v hv
          simpa using this
        have : t'.1 = t.1 := Finset.eq_of_subset_of_card_le hsub (by rw [hT t, hT t'])
        exact h (Subtype.ext this ▸ ht')
    ext t
    have h1 := crit 𝒜 t
    have h2 := crit ℬ t
    rw [hab'] at h1
    constructor
    · intro ht; by_contra hb; exact (h1.mp (h2.mpr hb)) ht
    · intro ht; by_contra ha; exact (h2.mp (h1.mpr ha)) ht
  unfold W
  calc 2 ^ (N.choose 3) = Nat.card (Finset T) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_coe,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := by
      have : Finite {s : Set (Fin N → Bool) // ∃ (M : ℕ) (f : Fin M → Clause N),
        solSet N M f = s} := inferInstance
      exact Nat.card_le_card_of_injective ψ hψ

end DZ4

theorem OMA.solution : type_of% @OMA.S_mo_407950_c2.main := fun N => ⟨DZ4.lower N, DZ4.upper N⟩
