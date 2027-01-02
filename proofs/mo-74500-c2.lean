import OMAStatements.S_mo_74500_c2
import Mathlib
-- No part of the parent's merged proof (PR #291817) is reused.

theorem OMA.solution : type_of% @OMA.S_mo_74500_c2.main := by
  intro A F _ _ _ e he2 hker
  set N := LinearMap.range e with hN
  have hle : N ≤ LinearMap.ker e := by
    rintro _ ⟨y, rfl⟩
    simp [he2]
  set i : (F ⧸ N) →ₗ[A] F := N.liftQ e hle with hi
  have hie : ∀ x, e x = i (N.mkQ x) := by
    intro x; simp [hi]
  have hinj : Function.Injective i := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro p hp
    obtain ⟨x, rfl⟩ := N.mkQ_surjective p
    rw [LinearMap.mem_ker, ← hie] at hp
    have : x ∈ N := by rw [← hker]; exact hp
    simp only [Submodule.mem_bot, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero N).2 this
  have hrange : LinearMap.range i = LinearMap.ker N.mkQ := by
    rw [Submodule.ker_mkQ]
    apply le_antisymm
    · rintro _ ⟨p, rfl⟩
      obtain ⟨x, rfl⟩ := N.mkQ_surjective p
      rw [← hie]; exact ⟨x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨N.mkQ x, (hie x).symm⟩
  have hpi : ∀ p, N.mkQ (i p) = 0 := by
    intro p
    have : i p ∈ LinearMap.range i := ⟨p, rfl⟩
    rw [hrange] at this
    exact this
  refine ⟨i, hie, hinj, hrange, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    let L : ((F ⧸ N) × (F ⧸ N)) →ₗ[A] F := s.coprod i
    have hL : ∀ a b, L (a, b) = s a + i b := by intro a b; simp [L]
    have hbij : Function.Bijective L := by
      constructor
      · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        rintro ⟨a, b⟩ h
        rw [LinearMap.mem_ker, hL] at h
        have ha : a = 0 := by
          have := congrArg N.mkQ h
          rwa [map_add, hs, hpi, add_zero, map_zero] at this
        subst ha
        rw [map_zero, zero_add] at h
        have hb : b = 0 := hinj (by rw [h, map_zero])
        subst hb
        simp
      · intro x
        have hmem : x - s (N.mkQ x) ∈ LinearMap.range i := by
          rw [hrange, LinearMap.mem_ker, map_sub, hs, sub_self]
        obtain ⟨b, hb⟩ := hmem
        exact ⟨(N.mkQ x, b), by rw [hL, hb]; abel⟩
    refine ⟨LinearEquiv.ofBijective L hbij, ?_, ?_⟩
    · intro a b
      simp only [LinearEquiv.ofBijective_apply, hL, map_add, hs, hpi, add_zero]
    · intro a b
      simp only [LinearEquiv.ofBijective_apply, hL, map_add, hie, hs, hpi, map_zero,
        zero_add, add_zero]
  · rintro ⟨Φ, h1, _⟩
    exact ⟨Φ.toLinearMap.comp (LinearMap.inl A _ _), fun p => by simp [h1]⟩
