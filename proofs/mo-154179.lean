import OMAStatements.S_mo_154179
import Mathlib
-- Credit: @pankajarm

open MvPolynomial Cardinal

namespace OMA.X242w1C

theorem card_ideals (k : Type) [Field k] [Infinite k] (σ : Type) [Finite σ] :
    #(Ideal (MvPolynomial σ k)) ≤ #k := by
  have hinj : Function.Injective
      (fun I : Ideal (MvPolynomial σ k) => (IsNoetherian.noetherian I).choose) := by
    intro I J h
    have hI := (IsNoetherian.noetherian I).choose_spec
    have hJ := (IsNoetherian.noetherian J).choose_spec
    simp only at h
    rw [← hI, ← hJ, h]
  have : Infinite (MvPolynomial σ k) := Infinite.of_injective C (C_injective σ k)
  calc #(Ideal (MvPolynomial σ k)) ≤ #(Finset (MvPolynomial σ k)) := mk_le_of_injective hinj
    _ = #(MvPolynomial σ k) := mk_finset_of_infinite _
    _ ≤ #k ⊔ #σ ⊔ ℵ₀ := cardinalMk_le_max
    _ ≤ #k := by
      have h1 : ℵ₀ ≤ #k := aleph0_le_mk k
      have h2 : #σ ≤ #k := ((lt_aleph0_of_finite σ).le).trans h1
      simp [h1, h2]

theorem res :
    ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] (n : ℕ)
      (x : Fin (n + 1) → A), Function.Surjective (aeval (R := k) x) →
      (∃ j, x j ≠ 0) →
      let V := Submodule.span k (Set.range x)
      let graph := fun (a : V) => fun i : Option (Fin (n + 1)) => i.elim (a : A) x
      let ideal := fun a => RingHom.ker (aeval (R := k) (graph a))
      (∀ a, Function.Surjective (aeval (R := k) (graph a)) ∧
        ∀ d : ℕ, (Submodule.span k (Set.range (graph a))) ^ d = V ^ d ∧
          Module.finrank k ↥((Submodule.span k (Set.range (graph a))) ^ d) =
            Module.finrank k ↥(V ^ d)) ∧
      Function.Injective ideal ∧
      (Infinite k → ∀ S : Set (Ideal (MvPolynomial (Option (Fin (n + 1))) k)),
        Set.range ideal ⊆ S → #S = #k) := by
  intro k A _ _ _ n x hsurj hne V graph ideal
  have hspan : ∀ a : V, Submodule.span k (Set.range (graph a)) = V := by
    intro a
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      cases i with
      | none => exact a.2
      | some i => exact Submodule.subset_span ⟨i, rfl⟩
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨some i, rfl⟩
  have hinj : Function.Injective ideal := by
    intro a b hab
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp a.2
    let P : MvPolynomial (Option (Fin (n + 1))) k :=
      X none - ∑ i, c i • X (some i)
    have hev : ∀ e : V, aeval (graph e) P = (e : A) - ∑ i, c i • x i := by
      intro e
      simp only [P, map_sub, map_sum, map_smul, aeval_X]
      rfl
    have hPa : P ∈ ideal a := by
      show aeval (graph a) P = 0
      rw [hev, hc, sub_self]
    rw [hab] at hPa
    have hPb : aeval (graph b) P = 0 := hPa
    rw [hev, hc, sub_eq_zero] at hPb
    exact Subtype.ext hPb.symm
  refine ⟨fun a => ⟨?_, fun d => by rw [hspan a]; exact ⟨rfl, rfl⟩⟩, hinj, ?_⟩
  · intro p
    obtain ⟨q, hq⟩ := hsurj p
    refine ⟨rename some q, ?_⟩
    rw [aeval_rename]
    exact hq
  · intro hk S hS
    apply le_antisymm
    · exact (mk_set_le S).trans (card_ideals k _)
    · obtain ⟨j, hj⟩ := hne
      let v : V := ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩
      have hv : v ≠ 0 := fun h => hj (congrArg Subtype.val h)
      calc #k ≤ #V := mk_le_of_injective (smul_left_injective k hv)
        _ = #(Set.range ideal) := (mk_range_eq ideal hinj).symm
        _ ≤ #S := mk_le_mk_of_subset hS

end OMA.X242w1C

theorem OMA.solution : type_of% @OMA.S_mo_154179.main := OMA.X242w1C.res
