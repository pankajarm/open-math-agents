import OMAStatements.S_mo_349754_c2
import Mathlib

open OMA.S_mo_349754_c2

namespace W4hAR

/-- the inverse translate stays in the component -/
private lemma comp_iter (Γ : ARData) (P : Γ.V) (n : ℕ) : ∀ M,
    (fun o : Option Γ.V => o.bind Γ.tauInv)^[n] (some P) = some M → Γ.comp M = Γ.comp P := by
  induction n with
  | zero => intro M h; rw [Function.iterate_zero, id, Option.some_inj] at h; rw [h]
  | succ n ih =>
    intro M h
    rw [Function.iterate_succ_apply', Option.bind_eq_some_iff] at h
    obtain ⟨N, h1, h2⟩ := h
    obtain ⟨E, h3, h4⟩ := Γ.mesh N M h2
    exact ((Quot.sound h3).trans (Quot.sound h4)).symm.trans (ih N h1)

private lemma exists_proj (Γ : ARData) : ∀ c ∈ Γ.postComps, ∃ P ∈ Γ.proj, Γ.comp P = c := by
  intro c hc
  obtain ⟨M, rfl⟩ := Quot.exists_rep c
  obtain ⟨P, hP, n, hn⟩ := hc M rfl
  exact ⟨P, hP, (comp_iter Γ P n M hn).symm⟩

end W4hAR

open W4hAR in
theorem OMA.solution : type_of% @OMA.S_mo_349754_c2.main := by
  intro Γ hf
  have hsub : Γ.postComps ⊆ Γ.comp '' Γ.proj := fun c hc => exists_proj Γ c hc
  have hfi := hf.image Γ.comp
  have h1 := Set.ncard_le_ncard hsub hfi
  have h2 := Set.ncard_image_le (f := Γ.comp) hf
  refine ⟨exists_proj Γ, hfi.subset hsub, h1.trans h2, fun h => ?_, fun ⟨hi, hp⟩ => ?_⟩
  · have h3 : Γ.postComps = Γ.comp '' Γ.proj :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) hfi
    refine ⟨(Set.ncard_image_iff hf).mp (by omega), fun P hP => ?_⟩
    rw [h3]
    exact ⟨P, hP, rfl⟩
  · have h3 : Γ.postComps = Γ.comp '' Γ.proj :=
      Set.Subset.antisymm hsub (by rintro _ ⟨P, hP, rfl⟩; exact hp P hP)
    rw [h3, Set.ncard_image_of_injOn hi]
