import OMAStatements.S_mo_326956
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_326956

theorem sSup_acts_zero {A T : Type} [Ring A] [AddCommGroup T] [Module A T] (t : T)
    (s : Set (Submodule A A)) (h : ∀ L ∈ s, ∀ x ∈ L, x • t = 0) :
    ∀ x ∈ sSup s, x • t = 0 := by
  have hle : sSup s ≤ LinearMap.ker (LinearMap.toSpanSingleton A T t) := by
    refine sSup_le fun L hL x hx => ?_
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    exact h L hL x hx
  intro x hx
  have := hle hx
  rwa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at this

theorem simple_kills {A S T : Type} [Ring A] [AddCommGroup S] [Module A S]
    [AddCommGroup T] [Module A T] [IsSimpleModule A S] [IsSimpleModule A T]
    (L : Submodule A A) [IsSimpleModule A L] (e : L ≃ₗ[A] S)
    (hST : ¬ Nonempty (S ≃ₗ[A] T)) : ∀ x ∈ L, ∀ t : T, x • t = 0 := by
  intro x hx t
  let f : L →ₗ[A] T := (LinearMap.toSpanSingleton A T t).comp L.subtype
  rcases LinearMap.bijective_or_eq_zero f with hb | h0
  · exact absurd ⟨e.symm.trans (LinearEquiv.ofBijective f hb)⟩ hST
  · have := LinearMap.congr_fun h0 ⟨x, hx⟩
    simpa [f] using this

theorem nonsimple_kills {A S : Type} [Ring A] [AddCommGroup S] [Module A S]
    [IsSimpleModule A S]
    (L : Submodule A A) [IsSimpleModule A L] (hL : ¬ Nonempty (L ≃ₗ[A] S)) :
    ∀ x ∈ L, ∀ t : S, x • t = 0 := by
  intro x hx t
  let f : L →ₗ[A] S := (LinearMap.toSpanSingleton A S t).comp L.subtype
  rcases LinearMap.bijective_or_eq_zero f with hb | h0
  · exact absurd ⟨LinearEquiv.ofBijective f hb⟩ hL
  · have := LinearMap.congr_fun h0 ⟨x, hx⟩
    simpa [f] using this

theorem idem_exists (A : Type) [Ring A] [IsSemisimpleRing A] (S : Type) [AddCommGroup S]
    [Module A S] [IsSimpleModule A S] :
    ∃ e : A, (∀ t : S, e • t = t) ∧
      ∀ (T : Type) [AddCommGroup T] [Module A T], IsSimpleModule A T →
        ¬ Nonempty (S ≃ₗ[A] T) → ∀ t : T, e • t = 0 := by
  let P : Set (Submodule A A) := {L | IsSimpleModule A L}
  let I : Submodule A A := sSup {L | IsSimpleModule A L ∧ Nonempty (L ≃ₗ[A] S)}
  let J : Submodule A A := sSup {L | IsSimpleModule A L ∧ ¬ Nonempty (L ≃ₗ[A] S)}
  have htop : sSup P = ⊤ := IsSemisimpleModule.sSup_simples_eq_top A A
  have hle : sSup P ≤ I ⊔ J := by
    refine sSup_le fun L hL => ?_
    by_cases h : Nonempty (L ≃ₗ[A] S)
    · exact le_sup_of_le_left (le_sSup ⟨hL, h⟩)
    · exact le_sup_of_le_right (le_sSup ⟨hL, h⟩)
  have h1 : (1 : A) ∈ I ⊔ J := by
    rw [htop] at hle; exact hle Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 h1
  refine ⟨y, ?_, ?_⟩
  · intro t
    have hz0 : z • t = 0 := by
      refine sSup_acts_zero t _ ?_ z hz
      rintro L ⟨hL, hn⟩ x hx
      have := hL
      exact nonsimple_kills L hn x hx t
    have : y = 1 - z := by rw [← hyz]; abel
    rw [this, sub_smul, one_smul, hz0, sub_zero]
  · intro T _ _ hT hST t
    refine sSup_acts_zero t _ ?_ y hy
    rintro L ⟨hL, ⟨e⟩⟩ x hx
    have := hL
    exact simple_kills L e hST x hx t

theorem trace_of_id {A M : Type} [Ring A] [AddCommGroup M] [Module ℂ M] [Module A M]
    [SMulCommClass A ℂ M] [FiniteDimensional ℂ M] (a : A) (h : ∀ t : M, a • t = t) :
    LinearMap.trace ℂ M (DistribSMul.toLinearMap ℂ M a) = Module.finrank ℂ M := by
  have : DistribSMul.toLinearMap ℂ M a = LinearMap.id := by
    ext t; exact h t
  rw [this, LinearMap.trace_id]

theorem trace_of_zero {A M : Type} [Ring A] [AddCommGroup M] [Module ℂ M] [Module A M]
    [SMulCommClass A ℂ M] [FiniteDimensional ℂ M] (a : A) (h : ∀ t : M, a • t = 0) :
    LinearMap.trace ℂ M (DistribSMul.toLinearMap ℂ M a) = 0 := by
  have : DistribSMul.toLinearMap ℂ M a = 0 := by
    ext t; exact h t
  rw [this, map_zero]

end OMA.S_mo_326956

open OMA.S_mo_326956 in
theorem OMA.solution : type_of% @OMA.S_mo_326956.main := by
  intro N ι _ _ V A _ _ q M _ _ _ _ _ hq hS hSS hiso
  have hE : ∀ i, ∃ e : A, (∀ t : M i 0, e • t = t) ∧
      ∀ (T : Type) [AddCommGroup T] [Module A T], IsSimpleModule A T →
        ¬ Nonempty (M i 0 ≃ₗ[A] T) → ∀ t : T, e • t = 0 := fun i =>
    idem_exists A (M i 0)
  choose e he1 he2 using hE
  refine ⟨fun i => Function.surjInv hq (e i), ?_⟩
  have hq' : ∀ i, q (Function.surjInv hq (e i)) = e i := fun i => Function.surjInv_eq hq _
  have part1 : ∀ i j n, n ≤ N →
      coeff q M j n (Function.surjInv hq (e i)) = if i = j ∧ n = 0 then 1 else 0 := by
    intro i j n hn
    unfold coeff
    rw [hq']
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rw [trace_of_id (e i) (he1 i)]
      have := IsSimpleModule.nontrivial A (M i 0)
      have : (Module.finrank ℂ (M i 0) : ℂ) ≠ 0 := by
        exact_mod_cast (Module.finrank_pos (R := ℂ) (M := M i 0)).ne'
      exact div_self this
    · rcases hSS j n hn with hs | hs
      · have hn' : ¬ Nonempty (M i 0 ≃ₗ[A] M j n) := fun hne => h (hiso i j n hn hne)
        rw [trace_of_zero (e i) (he2 i (M j n) hs hn'), zero_div]
      · rw [trace_of_zero (e i) (fun t => Subsingleton.elim _ _), zero_div]
  refine ⟨part1, ?_⟩
  intro i j n m hn hm
  simp only [part1 _ _ _ hn, part1 _ _ _ hm]
  by_cases hn0 : n = 0 <;> by_cases hm0 : m = 0 <;> by_cases hij : i = j <;>
    simp [hn0, hm0, hij, Finset.sum_ite_eq', eq_comm (a := j)]
