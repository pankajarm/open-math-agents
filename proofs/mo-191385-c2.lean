import OMAStatements.S_mo_191385_c2
import Mathlib

namespace W5_191385
open OMA.S_mo_191385_c2

theorem compact_sup {M : Type} [CompleteLattice M] {a b : M} (ha : IsCompactElement a)
    (hb : IsCompactElement b) : IsCompactElement (a ⊔ b) := by
  classical
  have := CompleteLattice.isCompactElement_finsetSup (f := id) ({a, b} : Finset M) (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ha
    · rw [Finset.mem_singleton.1 hx]; exact hb)
  simpa using this

theorem part1 (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] [CompleteLattice M]
    [IsCompactlyGenerated M] :
    DefinablyGenerated L M ↔ ∀ k : M, IsCompactElement k → k ∈ DefinableElements L M := by
  classical
  constructor
  · intro h k hk
    obtain ⟨S, hS, hne, hdir, hlub⟩ := h k
    obtain ⟨x, hx, hkx⟩ := hk S k hne hdir hlub le_rfl
    have : x = k := le_antisymm (hlub.1 hx) hkx
    exact this ▸ hS hx
  · intro h x
    refine ⟨{c | IsCompactElement c ∧ c ≤ x}, fun c hc => h c hc.1, ⟨⊥, ?_, bot_le⟩, ?_, ?_⟩
    · simpa using CompleteLattice.isCompactElement_finsetSup (f := id) (∅ : Finset M) (by simp)
    · intro a ha b hb
      exact ⟨a ⊔ b, ⟨compact_sup ha.1 hb.1, sup_le ha.2 hb.2⟩, le_sup_left, le_sup_right⟩
    · have := isLUB_sSup {c : M | IsCompactElement c ∧ c ≤ x}
      rwa [sSup_compact_le_eq] at this

theorem part2 (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] [PartialOrder M]
    [Countable L.Symbols] (h : DefinablyGenerated L M) : OrderSeparable M := by
  refine ⟨DefinableElements L M, ?_, fun x => ?_⟩
  · have hφ : ∀ a : DefinableElements L M, ∃ φ : L.Formula (Fin 1),
        {x : Fin 1 → M | x 0 ∈ ({a.1} : Set M)} = Set.ofPred φ.Realize := fun a =>
      Set.empty_definable_iff.1 a.2
    choose φ hφ using hφ
    refine Set.countable_coe_iff.1 (Function.Injective.countable (f := φ) fun a b hab => ?_)
    have h1 : (fun _ => a.1 : Fin 1 → M) ∈ {x : Fin 1 → M | x 0 ∈ ({b.1} : Set M)} := by
      rw [hφ b, ← hab, ← hφ a]; exact rfl
    exact Subtype.ext h1
  · obtain ⟨S, hS, -, -, hl⟩ := h x
    exact ⟨S, hS, hl⟩

theorem part3 : OrderSeparable (Set ℕ) ∧
      ¬ @DefinablyGenerated FirstOrder.Language.order (Set ℕ) (FirstOrder.Language.orderStructure (Set ℕ)) _ := by
  constructor
  · refine ⟨Set.range (fun n : ℕ => ({n} : Set ℕ)), Set.countable_range _, fun x => ?_⟩
    refine ⟨(fun n : ℕ => ({n} : Set ℕ)) '' x, Set.image_subset_range _ _, ?_, ?_⟩
    · rintro _ ⟨n, hn, rfl⟩
      exact Set.singleton_subset_iff.2 hn
    · intro y hy n hn
      exact hy ⟨n, hn, rfl⟩ rfl
  · let _ := FirstOrder.Language.orderStructure (Set ℕ)
    have : FirstOrder.Language.order.OrderedStructure (Set ℕ) := ⟨fun x => Iff.rfl⟩
    intro h
    obtain ⟨S, hS, hne, hdir, hlub⟩ := h {0}
    -- some member of `S` contains `0`, so it is `{0}`
    have h0 : ({0} : Set ℕ) ∈ S := by
      have : ∃ s ∈ S, (0 : ℕ) ∈ s := by
        by_contra hcon
        push Not at hcon
        have : ({0} : Set ℕ) ≤ ∅ := hlub.2 fun s hs n hn => by
          have : n = 0 := hlub.1 hs hn
          exact hcon s hs (this ▸ hn)
        exact this rfl
      obtain ⟨s, hs, h0⟩ := this
      have : s = {0} := Set.Subset.antisymm (hlub.1 hs) (Set.singleton_subset_iff.2 h0)
      exact this ▸ hs
    obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.1 (hS h0)
    -- the automorphism of `P(ω)` that swaps `0` and `1`
    let g : Set ℕ ≃o Set ℕ := (Equiv.swap 0 1).toOrderIsoSet
    have hg : g {0} = {1} := by
      show (Equiv.swap 0 1 : ℕ → ℕ) '' {0} = {1}
      rw [Set.image_singleton, Equiv.swap_apply_left]
    have h1 : φ.Realize (fun _ : Fin 1 => ({0} : Set ℕ)) := by
      have : (fun _ : Fin 1 => ({0} : Set ℕ)) ∈ Set.ofPred φ.Realize := by rw [← hφ]; exact rfl
      exact this
    have h2 : φ.Realize (g ∘ (fun _ : Fin 1 => ({0} : Set ℕ))) :=
      (FirstOrder.Language.StrongHomClass.realize_formula g φ).2 h1
    have h3 : (g ∘ (fun _ : Fin 1 => ({0} : Set ℕ))) ∈
        {x : Fin 1 → Set ℕ | x 0 ∈ ({{0}} : Set (Set ℕ))} := by rw [hφ]; exact h2
    have h4 : g {0} = {0} := h3
    rw [hg] at h4
    exact one_ne_zero (Set.singleton_injective h4)

end W5_191385

theorem OMA.solution : type_of% @OMA.S_mo_191385_c2.main :=
  ⟨W5_191385.part1, W5_191385.part2, W5_191385.part3⟩
