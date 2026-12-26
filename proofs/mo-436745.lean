import OMAStatements.S_mo_436745
import Mathlib

namespace OMA_H_mo436745
open OMA.S_mo_436745 Module

abbrev R (K : Type) [Field K] (p : ℕ) := {c : K // c ^ p = c}

lemma R_card (K : Type) [Field K] (p : ℕ) (hp : 1 < p) :
    Finite (R K p) ∧ Nat.card (R K p) ≤ p := by
  classical
  have hne : (Polynomial.X ^ p - Polynomial.X : Polynomial K) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero K hp
  have hdeg : (Polynomial.X ^ p - Polynomial.X : Polynomial K).natDegree = p :=
    FiniteField.X_pow_card_sub_X_natDegree_eq K hp
  let s := (Polynomial.X ^ p - Polynomial.X : Polynomial K).roots.toFinset
  let f : R K p → s := fun c => ⟨c.1, by
    simp only [s, Multiset.mem_toFinset]
    rw [Polynomial.mem_roots hne]
    simp [c.2]⟩
  have hf : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun z : s => z.1) h)
  refine ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg.le)

lemma card_fixed (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : V →+ V) (hF : ∀ c : K, ∀ x, F (c • x) = c ^ p • F x) :
    Finite (fixed F) ∧ Nat.card (fixed F) ≤ p ^ finrank K V := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨hfin, hcard⟩ := R_card K p hp
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent K {x : V | F x = x}
  haveI : Finite b := hli.setFinite
  haveI := Fintype.ofFinite b
  have key : ∀ x : fixed F, ∃ c : b → R K p, ∑ i, (c i).1 • (i : V) = x.1 := by
    intro x
    have hx : x.1 ∈ Submodule.span K (Set.range (Subtype.val : b → V)) := by
      rw [Subtype.range_coe, hspan]
      exact Submodule.subset_span x.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
    have h1 : ∑ i, (c i) ^ p • (i : V) = x.1 := by
      have := x.2
      rw [← hc, map_sum] at this
      rw [← hc, ← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hF, show F (i : V) = i from hbS i.2]
    have h2 : ∑ i, ((c i) ^ p - c i) • (i : V) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [h1, hc, sub_self]
    have h3 := Fintype.linearIndependent_iff.1 hli _ h2
    exact ⟨fun i => ⟨c i, sub_eq_zero.1 (h3 i)⟩, hc⟩
  choose φ hφ using key
  have hinj : Function.Injective φ := fun x y h => Subtype.ext (by rw [← hφ x, ← hφ y, h])
  refine ⟨Finite.of_injective φ hinj, (Nat.card_le_card_of_injective φ hinj).trans ?_⟩
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := b)]
  exact (Nat.pow_le_pow_left hcard _).trans
    (Nat.pow_le_pow_right hp.le hli.fintype_card_le_finrank)

lemma trace_apply (L S : Type) [Field L] [Fintype S] (a : S → L) :
    traceOn L S a = ∑ i, a i := by
  simp [traceOn]

lemma trace_nondeg (L S : Type) [Field L] [Fintype S] (a : S → L)
    (h : ∀ b, traceOn L S (a * b) = 0) : a = 0 := by
  classical
  funext i
  have := h (Pi.single i 1)
  rw [trace_apply] at this
  simpa [Pi.single_apply] using this

lemma onFixed_bij {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (F : V →+ V) (G : W →+ W) (e : V ≃ₗ[K] W)
    (he : ∀ x, e (F x) = G (e x)) : Function.Bijective (onFixed F G e he) := by
  constructor
  · intro x y h
    exact Subtype.ext (e.injective (congrArg Subtype.val h))
  · intro y
    refine ⟨⟨e.symm y.1, e.injective ?_⟩, Subtype.ext (e.apply_symm_apply _)⟩
    rw [he, e.apply_symm_apply, y.2]

end OMA_H_mo436745

open OMA.S_mo_436745 OMA_H_mo436745 in
theorem OMA.solution : type_of% @OMA.S_mo_436745.main := by
  intro p _ K _ _ V _ _ _ F hF
  obtain ⟨h1, h2⟩ := card_fixed p K V F hF
  refine ⟨h1, h2, ?_⟩
  intro L _ _
  refine ⟨inferInstance, trace_nondeg L _, ?_⟩
  intro W _ _ G _ e he
  let E := Equiv.ofBijective _ (onFixed_bij F G e he)
  refine ⟨AlgEquiv.ofBijective
    (Pi.algHom L _ fun x => Pi.evalAlgHom L (fun _ => L) (onFixed F G e he x)) ?_,
    fun a x => rfl, ?_⟩
  · constructor
    · intro a b h
      funext y
      obtain ⟨x, rfl⟩ := E.surjective y
      exact congrFun h x
    · intro a
      refine ⟨fun y => a (E.symm y), funext fun x => ?_⟩
      exact congrArg a (E.symm_apply_apply x)
  · intro a
    rw [trace_apply, trace_apply]
    exact Equiv.sum_comp E a
