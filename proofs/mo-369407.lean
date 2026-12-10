import OMAStatements.S_mo_369407
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369407.main := by
  intro R _ p q _ _
  constructor
  · rintro ⟨γ⟩
    refine ⟨fun r => γ ⁻¹' PrimeSpectrum.zeroLocus {r}, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      exact (PrimeSpectrum.isClosed_zeroLocus {r}).preimage γ.continuous
    · ext τ; simp [PrimeSpectrum.mem_zeroLocus]
    · ext τ
      simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
        SetLike.mem_coe, Set.mem_empty_iff_false, iff_false]
      exact (γ τ).isPrime.ne_top ∘ (Ideal.eq_top_iff_one _).mpr
    · intro r s
      ext τ
      simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
        SetLike.mem_coe, Set.mem_union]
      exact (γ τ).isPrime.mul_mem_iff_mem_or_mem
    · intro r s τ hτ
      simp only [Set.mem_inter_iff, Set.mem_preimage, PrimeSpectrum.mem_zeroLocus,
        Set.singleton_subset_iff, SetLike.mem_coe] at hτ ⊢
      exact (γ τ).asIdeal.add_mem hτ.1 hτ.2
    · intro r
      simp [PrimeSpectrum.mem_zeroLocus, γ.source]
    · intro r
      simp [PrimeSpectrum.mem_zeroLocus, γ.target]
  · rintro ⟨Z, hc, h0, h1, hmul, hadd, hp, hq⟩
    have hneg : ∀ r, Z r ⊆ Z (-r) := by
      intro r
      rw [show -r = (-1) * r by ring, hmul]
      exact Set.subset_union_right
    let I : unitInterval → Ideal R := fun τ =>
      { carrier := {r | τ ∈ Z r}
        add_mem' := fun ha hb => hadd _ _ ⟨ha, hb⟩
        zero_mem' := by simp [h0]
        smul_mem' := fun c x hx => by
          change τ ∈ Z (c * x)
          rw [hmul]; exact Or.inr hx }
    have memI : ∀ τ r, r ∈ I τ ↔ τ ∈ Z r := fun _ _ => Iff.rfl
    have hprime : ∀ τ, (I τ).IsPrime := by
      intro τ
      refine ⟨?_, ?_⟩
      · rw [Ne, Ideal.eq_top_iff_one, memI, h1]; simp
      · intro x y hxy
        rw [memI, hmul] at hxy
        exact hxy
    let f : unitInterval → PrimeSpectrum R := fun τ => ⟨I τ, hprime τ⟩
    have hf : Continuous f := by
      rw [continuous_iff_isClosed]
      intro s hs
      obtain ⟨S, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus s).mp hs
      have : f ⁻¹' PrimeSpectrum.zeroLocus S = ⋂ r ∈ S, Z r := by
        ext τ
        simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.mem_iInter]
        constructor
        · intro h r hr; exact h hr
        · intro h r hr; exact h r hr
      rw [this]
      exact isClosed_biInter fun r _ => hc r
    refine ⟨⟨⟨f, hf⟩, ?_, ?_⟩⟩
    · ext r; exact hp r
    · ext r; exact hq r

