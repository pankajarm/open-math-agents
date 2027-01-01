import OMAStatements.S_mo_460956_c2
import Mathlib

namespace TarskiCut
open OMA.S_mo_460956_c2

variable {L : Type}

lemma mono_of (D : Set L → L → Prop) (hr : Refl D) (hc : Cut D) : Mono D :=
  fun Γ Δ α h hs => hc Γ Δ α h fun β hβ => hr Δ β (hs hβ)

lemma repr_iff (D : Set L → L → Prop) :
    (Refl D ∧ Cut D) ↔ ∃ 𝒯 : Set (Set L), ∀ Γ α, D Γ α ↔ ∀ T ∈ 𝒯, Γ ⊆ T → α ∈ T := by
  constructor
  · rintro ⟨hr, hc⟩
    refine ⟨{T | ∀ α, D T α → α ∈ T}, fun Γ α => ⟨fun h T hT hs => hT α (mono_of D hr hc Γ T α h hs), fun h => ?_⟩⟩
    have := h {β | D Γ β} (fun β hβ => hc _ Γ β hβ fun γ hγ => hγ) (fun β hβ => hr Γ β hβ)
    exact this
  · rintro ⟨𝒯, h⟩
    refine ⟨fun Γ α hα => (h Γ α).2 fun T _ hs => hs hα, fun Γ Δ α h1 h2 => (h Δ α).2 fun T hT hs => ?_⟩
    exact (h Γ α).1 h1 T hT fun β hβ => (h Δ β).1 (h2 β hβ) T hT hs

lemma cut_iff (D : Set L → L → Prop) (hr : Refl D) : Cut D ↔ Mono D ∧ CumCut D := by
  constructor
  · intro hc
    refine ⟨mono_of D hr hc, fun Γ Δ α h1 h2 => hc _ Γ α h2 ?_⟩
    rintro β (hβ | hβ)
    · exact hr Γ β hβ
    · exact h1 β hβ
  · rintro ⟨hm, hk⟩ Γ Δ α h1 h2
    exact hk Δ Γ α h2 (hm Γ _ α h1 Set.subset_union_right)

lemma finitary_cut (D : Set L → L → Prop) (hf : Finitary D) (hm : Mono D) (ho : OneCut D) : Cut D := by
  intro Γ Δ α h1 h2
  obtain ⟨Γ₀, hs, hfin, h3⟩ := hf Γ α h1
  have key : ∀ S : Set L, S.Finite → (∀ β ∈ S, D Δ β) → D (S ∪ Δ) α → D Δ α := by
    intro S hS
    induction S, hS using Set.Finite.induction_on with
    | empty => intro _ h; simpa using h
    | @insert a S _ _ ih =>
      intro hb h
      refine ih (fun β hβ => hb β (Set.mem_insert_of_mem _ hβ)) ?_
      refine ho _ a α (hm Δ _ a (hb a (Set.mem_insert _ _)) Set.subset_union_right) ?_
      rwa [← Set.insert_union]
  exact key Γ₀ hfin (fun β hβ => h2 β (hs hβ)) (hm Γ₀ _ α h3 Set.subset_union_left)

lemma ex_nonmono (L : Type) [Nontrivial L] : ∃ D : Set L → L → Prop, Refl D ∧ CumCut D ∧ ¬ Mono D := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne L
  refine ⟨fun Γ α => α ∈ Γ ∨ (Γ = ∅ ∧ α = a), fun Γ α h => Or.inl h, ?_, ?_⟩
  · intro Γ Δ α h1 h2
    rcases h2 with (h | h) | ⟨h, rfl⟩
    · exact Or.inl h
    · exact h1 α h
    · exact Or.inr ⟨(Set.union_empty_iff.1 h).1, rfl⟩
  · intro h
    rcases h ∅ {b} a (Or.inr ⟨rfl, rfl⟩) (Set.empty_subset _) with h | ⟨h, _⟩
    · exact hab h
    · exact Set.singleton_ne_empty b h

lemma ex_nonrefl (L : Type) [Nontrivial L] : ∃ D : Set L → L → Prop, Cut D ∧ ¬ Refl D ∧ ¬ Mono D := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne L
  refine ⟨fun Γ α => Γ = {a} ∧ α = a, ?_, ?_, ?_⟩
  · rintro Γ Δ α ⟨rfl, rfl⟩ h
    exact h α rfl
  · intro h
    exact hab (h {b} b rfl).2.symm
  · intro h
    have h1 := (h {a} {a, b} a ⟨rfl, rfl⟩ (by simp)).1
    have h2 : b ∈ ({a} : Set L) := h1 ▸ (by simp)
    exact hab h2.symm

lemma ex_onecut : ∃ D : Set ℕ → ℕ → Prop, Refl D ∧ Mono D ∧ OneCut D ∧ ¬ Cut D := by
  refine ⟨fun Γ α => α ∈ Γ ∨ Even α ∨ (Γ ∩ {n | Even n}).Infinite, fun Γ α h => Or.inl h, ?_, ?_, ?_⟩
  · rintro Γ Δ α (h | h | h) hs
    · exact Or.inl (hs h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (h.mono (Set.inter_subset_inter_left _ hs)))
  · rintro Γ β α h1 (h | h | h)
    · rcases Set.mem_insert_iff.1 h with rfl | h
      · exact h1
      · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr fun hfin => h ((hfin.insert β).subset ?_))
      rintro x ⟨hx | hx, hx'⟩
      · exact Or.inl hx
      · exact Or.inr ⟨hx, hx'⟩
  · intro h
    have hinf : ({n : ℕ | Even n} ∩ {n | Even n}).Infinite := by
      rw [Set.inter_self]
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n) ?_ ?_
      · intro m n hmn
        simpa using hmn
      · intro n
        exact even_two_mul n
    rcases h {n | Even n} ∅ 1 (Or.inr (Or.inr hinf)) (fun β hβ => Or.inr (Or.inl hβ)) with h | h | h
    · exact h
    · exact absurd h (by decide)
    · simp at h

end TarskiCut

open TarskiCut in
theorem OMA.solution : type_of% @OMA.S_mo_460956_c2.main := by
  refine ⟨fun L D => ⟨repr_iff D, mono_of D, cut_iff D, fun hf _ hm ho => finitary_cut D hf hm ho⟩,
    fun L _ => ⟨ex_nonmono L, ex_nonrefl L⟩, ex_onecut⟩
