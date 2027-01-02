import OMAStatements.S_mo_409486_c2
import Mathlib

namespace P409486
open OMA.S_mo_409486_c2

lemma finite_of {V : Type} {Loc : V → Type} [∀ v, Finite (Loc v)] (b : ∀ v, Loc v)
    (h : {v | Nontrivial (Loc v)}.Finite) : (globalPacket b).Finite := by
  have := h.to_subtype
  have hinj : Function.Injective
      (fun (π : ∀ v, Loc v) (v : {v | Nontrivial (Loc v)}) => π v.1) := by
    intro π ρ e
    funext v
    by_cases hv : Nontrivial (Loc v)
    · exact congrFun e ⟨v, hv⟩
    · rw [not_nontrivial_iff_subsingleton] at hv
      exact Subsingleton.elim _ _
  have : Finite (∀ v, Loc v) := Finite.of_injective _ hinj
  exact Set.toFinite _

lemma infinite_of {V : Type} {Loc : V → Type} (b : ∀ v, Loc v) (A : Set (∀ v, Loc v))
    (hA : A ⊆ globalPacket b) (J : Set V) (hJ : J.Infinite) (h : ∀ j ∈ J, ∃ π ∈ A, π j ≠ b j) :
    A.Infinite := by
  intro hf
  refine hJ ((hf.biUnion (t := fun π => {v | π v ≠ b v}) fun π hπ => hA hπ).subset ?_)
  intro j hj
  obtain ⟨π, hπ, hne⟩ := h j hj
  exact Set.mem_biUnion hπ hne

lemma allowed_infinite {V M : Type} [CommGroup M] [Finite M] {Loc : V → Type} (b : ∀ v, Loc v)
    (χ : ∀ v, Loc v → M) (ε : M) (hb : {v | χ v (b v) ≠ 1}.Finite)
    (π₀ : ∀ v, Loc v) (h0 : π₀ ∈ globalPacket b) (hε : ∏ᶠ v, χ v (π₀ v) = ε)
    (hN : {v | Nontrivial (Loc v)}.Infinite) :
    {π | π ∈ globalPacket b ∧ ∏ᶠ v, χ v (π v) = ε}.Infinite := by
  classical
  let I : Set V := {v | Nontrivial (Loc v)} \ ({v | π₀ v ≠ b v} ∪ {v | χ v (b v) ≠ 1})
  have hI : I.Infinite := hN.sdiff (Set.Finite.union h0 hb)
  have hc : ∀ v, ∃ c : Loc v, v ∈ I → c ≠ b v := by
    intro v
    by_cases hv : v ∈ I
    · have : Nontrivial (Loc v) := hv.1
      obtain ⟨c, hc⟩ := exists_ne (b v)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨b v, fun h => absurd h hv⟩
  choose c hc using hc
  obtain ⟨x, hx⟩ : ∃ x : M, {v | v ∈ I ∧ χ v (c v) = x}.Infinite := by
    by_contra hcon
    push Not at hcon
    refine hI ((Set.finite_iUnion fun x => hcon x).subset ?_)
    intro v hv
    exact Set.mem_iUnion.2 ⟨χ v (c v), hv, rfl⟩
  refine infinite_of b _ (fun π h => h.1) _ hx ?_
  intro j hj
  have hpos : 0 < Nat.card M := Nat.card_pos
  obtain ⟨T', hT', hcard⟩ := (hx.sdiff (Set.finite_singleton j)).exists_subset_card_eq (Nat.card M - 1)
  have hjT : j ∉ T' := fun h => (hT' h).2 rfl
  let T := insert j T'
  have hTc : T.card = Nat.card M := by
    rw [Finset.card_insert_of_notMem hjT, hcard]; omega
  have hT : ∀ v ∈ T, v ∈ I ∧ χ v (c v) = x := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hj
    · exact (hT' hv).1
  let π : ∀ v, Loc v := fun v => if v ∈ T then c v else π₀ v
  have hval : ∀ v, χ v (π v) = χ v (π₀ v) * (if v ∈ T then x else 1) := by
    intro v
    by_cases hv : v ∈ T
    · obtain ⟨⟨-, h2⟩, h3⟩ := hT v hv
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h2
      simp only [π, if_pos hv, h3, h2.1, h2.2, one_mul]
    · simp only [π, if_neg hv, mul_one]
  refine ⟨π, ⟨?_, ?_⟩, ?_⟩
  · refine (Set.Finite.union h0 T.finite_toSet).subset ?_
    intro v hv
    by_cases h : v ∈ T
    · exact Or.inr h
    · left
      have : π v = π₀ v := if_neg h
      rw [Set.mem_ofPred_eq, this] at hv
      exact hv
  · have hfin1 : (Function.mulSupport fun v => χ v (π₀ v)).Finite := by
      refine (Set.Finite.union h0 hb).subset ?_
      intro v hv
      by_cases h : π₀ v = b v
      · right
        rw [Function.mem_mulSupport, h] at hv
        exact hv
      · exact Or.inl h
    have hsub : (Function.mulSupport fun v => if v ∈ T then x else 1) ⊆ (T : Set V) := by
      intro v hv
      by_contra h
      exact hv (if_neg h)
    rw [finprod_congr hval, finprod_mul_distrib hfin1 (T.finite_toSet.subset hsub), hε,
      finprod_eq_prod_of_mulSupport_subset _ hsub, Finset.prod_ite_mem, Finset.inter_self,
      Finset.prod_const, hTc, pow_card_eq_one', mul_one]
  · have : π j = c j := if_pos (Finset.mem_insert_self _ _)
    rw [this]
    exact hc j hj.1

end P409486

open OMA.S_mo_409486_c2 P409486 in
theorem OMA.solution : type_of% @OMA.S_mo_409486_c2.main := by
  classical
  intro V S _ _ Loc _ b χ ε hb
  refine ⟨⟨fun h hf => h (finite_of b hf), fun h => ?_⟩, ⟨fun h => ⟨h.nonempty, fun hf => ?_⟩, ?_⟩, ?_⟩
  · refine infinite_of b _ subset_rfl _ h ?_
    intro j hj
    have : Nontrivial (Loc j) := hj
    obtain ⟨c, hc⟩ := exists_ne (b j)
    refine ⟨Function.update b j c, (Set.finite_singleton j).subset ?_, by simpa using hc⟩
    intro v hv
    by_contra hne
    exact hv (Function.update_of_ne hne _ _)
  · exact h ((finite_of b hf).subset fun π hπ => hπ.1)
  · rintro ⟨⟨π₀, h0, hε⟩, hN⟩
    exact allowed_infinite b χ ε hb π₀ h0 hε hN
  · intro hs
    ext π
    have : π = b := funext fun v => Subsingleton.elim _ _
    subst this
    simp [globalPacket]
