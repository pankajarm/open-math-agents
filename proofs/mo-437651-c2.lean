import OMAStatements.S_mo_437651_c2
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.Submodule.Equiv

open OMA.S_mo_437651_c2

namespace ProjectiveTuples

private lemma scalar {R : Type} [CommRing R] {n : ℕ} (hn : 0 < n)
    (L : Vec R n →ₗ[R] Vec R n)
    (h : ∀ v, (∃ i, v i = 1) → ∃ u : Rˣ, L v = (u : R) • v) :
    ∃ u : Rˣ, ∀ v, L v = (u : R) • v := by
  let e (i : Fin n) : Vec R n := Pi.single i 1
  let a : Fin n := ⟨0, hn⟩
  obtain ⟨u, hu⟩ := h (e a) ⟨a, by simp [e]⟩
  have he (i : Fin n) : L (e i) = (u : R) • e i := by
    by_cases hi : i = a
    · exact hi.symm ▸ hu
    obtain ⟨w, hw⟩ := h (e i) ⟨i, by simp [e]⟩
    obtain ⟨z, hz⟩ := h (e a + e i) ⟨a, by simp [e, Ne.symm hi]⟩
    rw [map_add, hu, hw] at hz
    have h₁ : (u : R) = (z : R) := by
      simpa [e, Ne.symm hi] using congrFun hz a
    have h₂ : (w : R) = (z : R) := by
      simpa [e, hi] using congrFun hz i
    rw [hw, h₁, h₂]
  have hl : L = (u : R) • (LinearMap.id : Vec R n →ₗ[R] Vec R n) := by
    apply LinearMap.pi_ext
    intro i x
    have hs : (Pi.single i x : Vec R n) = x • e i := by
      funext j
      by_cases hj : j = i <;> simp [e, hj]
    rw [hs, map_smul, map_smul, he]
    rfl
  exact ⟨u, fun v => DFunLike.congr_fun hl v⟩

end ProjectiveTuples

open ProjectiveTuples

theorem OMA.solution : type_of% @OMA.S_mo_437651_c2.main := by
  intro R _ n hn A B h₁ h₂
  obtain ⟨u, hu⟩ := scalar hn (B.comp A) h₁
  obtain ⟨w, hw⟩ := scalar hn (A.comp B) h₂
  have hinj : Function.Injective A := by
    intro x y h
    have eq : (u : R) • x = (u : R) • y := by
      rw [← hu, ← hu, LinearMap.comp_apply, LinearMap.comp_apply, h]
    simpa [smul_smul] using congrArg (fun z : Vec R n => (↑u⁻¹ : R) • z) eq
  have hsurj : Function.Surjective A := by
    intro x
    refine ⟨(↑w⁻¹ : R) • B x, ?_⟩
    have hx : A (B x) = (w : R) • x := hw x
    rw [map_smul, hx, smul_smul, Units.inv_mul, one_smul]
  let e := LinearEquiv.ofBijective A ⟨hinj, hsurj⟩
  refine ⟨e, fun _ => rfl, fun C => ⟨?_, ?_⟩⟩
  · intro hC
    have h : ∀ v, (∃ i, v i = 1) → ∃ z : Rˣ, e.symm (C v) = (z : R) • v := by
      intro v hv
      obtain ⟨z, hz⟩ := hC v hv
      refine ⟨z, ?_⟩
      rw [hz, map_smul]
      exact congrArg (fun t => (z : R) • t) (e.symm_apply_apply v)
    obtain ⟨z, hz⟩ := scalar hn (e.symm.toLinearMap.comp C) h
    refine ⟨z, fun v => ?_⟩
    have he : e.symm (C v) = (z : R) • v := hz v
    change C v = (z : R) • e v
    rw [← map_smul, ← he, e.apply_symm_apply]
  · rintro ⟨z, hz⟩ v _
    exact ⟨z, hz v⟩
