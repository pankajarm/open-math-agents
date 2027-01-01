import OMAStatements.S_mo_136113_c2
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Group.Submonoid.Membership

open OMA.S_mo_136113_c2

theorem OMA.solution : type_of% @OMA.S_mo_136113_c2.main := by
  intro R G _ _ t M L _ _ _ _ j _ ρ
  let S := Submonoid.powers t
  have zero (x : M) : j x = 0 ↔ ∃ n : ℕ, t ^ n • x = 0 := by
    rw [IsLocalizedModule.eq_zero_iff S j]
    constructor
    · rintro ⟨⟨s,hs⟩,h⟩
      obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff s t).mp hs
      exact ⟨n,h⟩
    · rintro ⟨n,h⟩
      exact ⟨⟨t ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n,rfl⟩⟩,h⟩
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h x
      exact (zero x).mp (h.elim _ _)
    intro h
    have allzero (y : L) : y = 0 := by
      obtain ⟨⟨x,s⟩,hy⟩ := IsLocalizedModule.surj S j y
      apply IsLocalizedModule.smul_injective j s
      exact hy.trans (((zero x).mpr (h x)).trans (smul_zero s).symm)
    exact ⟨fun x y => (allzero x).trans (allzero y).symm⟩
  · let τ : G →* Module.End R L := {
      toFun := fun g => IsLocalizedModule.map S j j (ρ g)
      map_one' := by
        rw [map_one]
        exact IsLocalizedModule.map_id S j
      map_mul' := by
        intro g h
        rw [map_mul]
        exact IsLocalizedModule.map_comp' S j j j (ρ h) (ρ g) }
    have hj : Intertwines ρ τ j :=
      fun g x => (IsLocalizedModule.map_apply S j j (ρ g) x).symm
    refine ⟨τ, ⟨hj, ?_⟩, ?_⟩
    · intro N _ _ σ ht u hu
      have units (s : S) : IsUnit (algebraMap R (Module.End R N) s) := by
        rcases s with ⟨s,hs⟩
        obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff s t).mp hs
        change IsUnit (algebraMap R (Module.End R N) (t ^ n))
        rw [map_pow]
        exact ht.pow _
      obtain ⟨v,hv,uniq⟩ := IsLocalizedModule.is_universal S j u units
      refine ⟨v, ⟨hv, ?_⟩, fun w hw => uniq w hw.1⟩
      have hv' (x : M) : v (j x) = u x := LinearMap.congr_fun hv x
      intro g
      have he : v.comp (τ g) = (σ g).comp v := by
        apply IsLocalizedModule.ext S j units
        apply LinearMap.ext
        intro x
        simp only [LinearMap.comp_apply, ← hj g, hv', hu g]
      exact fun y => LinearMap.congr_fun he y
    · intro σ hσ
      apply MonoidHom.ext
      intro g
      apply IsLocalizedModule.linearMap_ext S j j
      exact LinearMap.ext fun x => (hσ.1 g x).symm.trans (hj g x)
  · intro A B _ _ _ _ p q h
    exact IsLocalizedModule.map_exact S (LocalizedModule.mkLinearMap S A) j
      (LocalizedModule.mkLinearMap S B) p q h
