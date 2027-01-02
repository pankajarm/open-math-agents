import OMAStatements.S_mo_249885_c2
import Mathlib

namespace PUltraAux

open OMA.S_mo_249885_c2

theorem extend {P : Type} [PartialOrder P] (F : Set P) (hF : IsPFilter F) :
    ∃ U : Set P, F ⊆ U ∧ IsPUltra U := by
  obtain ⟨m, hFm, hmax⟩ := zorn_subset_nonempty {G : Set P | IsPFilter G} (by
    intro c hcS hc hne
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    obtain ⟨G0, hG0⟩ := hne
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := (hcS hG0).1
      exact ⟨x, Set.mem_sUnion_of_mem hx hG0⟩
    · intro p q hp hpq
      obtain ⟨G, hG, hpG⟩ := Set.mem_sUnion.1 hp
      exact Set.mem_sUnion_of_mem ((hcS hG).2.1 p q hpG hpq) hG
    · intro p hp q hq
      obtain ⟨G1, hG1, hp1⟩ := Set.mem_sUnion.1 hp
      obtain ⟨G2, hG2, hq2⟩ := Set.mem_sUnion.1 hq
      rcases hc.total hG1 hG2 with h12 | h21
      · obtain ⟨r, hr, hrp, hrq⟩ := (hcS hG2).2.2 p (h12 hp1) q hq2
        exact ⟨r, Set.mem_sUnion_of_mem hr hG2, hrp, hrq⟩
      · obtain ⟨r, hr, hrp, hrq⟩ := (hcS hG1).2.2 p hp1 q (h21 hq2)
        exact ⟨r, Set.mem_sUnion_of_mem hr hG1, hrp, hrq⟩) F hF
  refine ⟨m, hFm, hmax.prop, fun G hG hmG => ?_⟩
  exact (hmax.eq_of_subset hG hmG).symm

theorem atom {P : Type} [PartialOrder P] (a : P) (ha : ∀ b : P, b ≤ a → b = a) :
    IsPUltra {p : P | a ≤ p} := by
  refine ⟨⟨⟨a, le_refl a⟩, fun p q hp hpq => le_trans hp hpq,
    fun p hp q hq => ⟨a, le_refl a, hp, hq⟩⟩, fun G hG hsub => ?_⟩
  apply Set.Subset.antisymm _ hsub
  intro q hq
  obtain ⟨r, hr, hra, hrq⟩ := hG.2.2 a (hsub (le_refl a)) q hq
  have : r = a := ha r hra
  subst this
  exact hrq

theorem noMin (D : DenseSets) : ∃ E : DenseSets, E < D := by
  obtain ⟨x, hx⟩ := D.2.nonempty
  refine ⟨⟨D.1 \ {x}, D.2.sdiff_singleton x⟩, ?_⟩
  rw [lt_iff_le_not_ge]
  refine ⟨fun y hy => hy.1, fun h => ?_⟩
  have := h hx
  exact this.2 rfl

theorem free (U : Set DenseSets) (hU : IsPUltra U) (F : Finset ℝ) (D : DenseSets) (hD : D ∈ U) :
    ∃ E ∈ U, E.1 = D.1 \ (F : Set ℝ) := by
  let cut : DenseSets → DenseSets := fun E => ⟨E.1 \ (F : Set ℝ), E.2.sdiff_finset F⟩
  let G : Set DenseSets := {X | ∃ E ∈ U, cut E ≤ X}
  have hcut : ∀ E, cut E ≤ E := fun E y hy => hy.1
  have hcutmono : ∀ E E' : DenseSets, E ≤ E' → cut E ≤ cut E' :=
    fun E E' h y hy => ⟨h hy.1, hy.2⟩
  have hG : IsPFilter G := by
    refine ⟨⟨cut D, D, hD, le_refl _⟩, ?_, ?_⟩
    · rintro p q ⟨E, hE, hEp⟩ hpq
      exact ⟨E, hE, le_trans hEp hpq⟩
    · rintro p ⟨E1, hE1, h1⟩ q ⟨E2, hE2, h2⟩
      obtain ⟨E3, hE3, h31, h32⟩ := hU.1.2.2 E1 hE1 E2 hE2
      exact ⟨cut E3, ⟨E3, hE3, le_refl _⟩, le_trans (hcutmono _ _ h31) h1,
        le_trans (hcutmono _ _ h32) h2⟩
  have hsub : U ⊆ G := fun E hE => ⟨E, hE, hcut E⟩
  have hGU : G = U := hU.2 G hG hsub
  have hmem : cut D ∈ G := ⟨D, hD, le_refl _⟩
  rw [hGU] at hmem
  exact ⟨cut D, hmem, rfl⟩

theorem empty_inter (U : Set DenseSets) (hU : IsPUltra U) (x : ℝ) : ∃ D ∈ U, x ∉ D.1 := by
  obtain ⟨D, hD⟩ := hU.1.1
  obtain ⟨E, hE, hEeq⟩ := free U hU {x} D hD
  refine ⟨E, hE, ?_⟩
  rw [hEeq]
  intro h
  exact h.2 (by simp)

end PUltraAux

theorem OMA.solution : type_of% @OMA.S_mo_249885_c2.main :=
  ⟨fun _ _ F hF => PUltraAux.extend F hF, fun _ _ a ha => PUltraAux.atom a ha,
    PUltraAux.noMin, fun U hU F D hD => PUltraAux.free U hU F D hD,
    fun U hU x => PUltraAux.empty_inter U hU x⟩
