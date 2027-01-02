import OMAStatements.S_mo_277743_c2
import Mathlib

/-! A tuple is algebraic over B iff each coordinate is algebraic over the coordinates of B; in a pure infinite set acl A = A by transpositions. -/

namespace HomeSort
open FirstOrder Set OMA.S_mo_277743_c2

section general
variable {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]

lemma sub_acl (A : Set M) : A ⊆ acl L M A := fun x hx =>
  ⟨{x}, by
    have := Set.Definable.singleton_of_mem (L := L) hx
    exact this, Set.finite_singleton x, rfl⟩

lemma acl_mono {A B : Set M} (h : A ⊆ B) : acl L M A ⊆ acl L M B := fun _ ⟨s, hs, hf, hx⟩ =>
  ⟨s, Set.Definable.mono hs h, hf, hx⟩

lemma aclPow_eq (n : ℕ) (B : Set (Fin n → M)) : aclPow L M n B = {p | ∀ i, p i ∈ acl L M (coords B)} := by
  ext p
  constructor
  · rintro ⟨s, hs, hf, hp⟩ i
    refine ⟨(fun q : Fin n → M => q i) '' s, ?_, hf.image _, ⟨p, hp, rfl⟩⟩
    have h := hs.image_comp (fun _ : Fin 1 => i)
    have e : {x : Fin 1 → M | x 0 ∈ (fun q : Fin n → M => q i) '' s} = (fun g : Fin n → M => g ∘ fun _ : Fin 1 => i) '' s := by
      ext x
      constructor
      · rintro ⟨q, hq, hx⟩
        exact ⟨q, hq, by funext j; rw [Subsingleton.elim j 0]; exact hx⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, rfl⟩
    change (coords B).Definable L {x : Fin 1 → M | x 0 ∈ (fun q : Fin n → M => q i) '' s}
    rw [e]; exact h
  · intro h
    choose s hs hf hp using h
    refine ⟨{q | ∀ i, q i ∈ s i}, ?_, ?_, hp⟩
    · have : {q : Fin n → M | ∀ i, q i ∈ s i} = ⋂ i, {q | q i ∈ s i} := by ext; simp
      rw [this]
      refine Set.definable_iInter_of_finite fun i => ?_
      exact Set.Definable.preimage_comp (fun _ : Fin 1 => i) (hs i)
    · simpa [Set.pi] using Set.Finite.pi' hf

lemma coords_pow {n : ℕ} (hn : 1 ≤ n) (A : Set M) : coords {p : Fin n → M | ∀ i, p i ∈ A} = A := by
  ext x
  constructor
  · rintro ⟨p, hp, i, rfl⟩; exact hp i
  · intro hx; exact ⟨fun _ => x, fun _ => hx, ⟨0, by omega⟩, rfl⟩

lemma closed_eq {n : ℕ} (hn : 1 ≤ n) (B : Set (Fin n → M)) (hB : aclPow L M n B = B) :
    acl L M (coords B) = coords B ∧ {p : Fin n → M | ∀ i, p i ∈ coords B} = B := by
  rw [aclPow_eq] at hB
  have h1 : acl L M (coords B) = coords B := by
    refine Subset.antisymm (fun x hx => ?_) (sub_acl _)
    have : (fun _ : Fin n => x) ∈ B := by rw [← hB]; exact fun _ => hx
    exact ⟨_, this, ⟨0, by omega⟩, rfl⟩
  exact ⟨h1, by rw [h1] at hB; exact hB⟩

lemma iso {n : ℕ} (hn : 1 ≤ n) :
    Nonempty ({A : Set M // acl L M A = A} ≃o {B : Set (Fin n → M) // aclPow L M n B = B}) :=
  ⟨{ toFun := fun A => ⟨{p | ∀ i, p i ∈ A.1}, by rw [aclPow_eq, coords_pow hn, A.2]⟩
     invFun := fun B => ⟨coords B.1, (closed_eq hn B.1 B.2).1⟩
     left_inv := fun A => Subtype.ext (coords_pow hn A.1)
     right_inv := fun B => Subtype.ext (closed_eq hn B.1 B.2).2
     map_rel_iff' := by
       rintro ⟨A, hA⟩ ⟨B, hB⟩
       exact ⟨fun h x hx => h (show (fun _ : Fin n => x) ∈ {p : Fin n → M | ∀ i, p i ∈ A} from fun _ => hx) ⟨0, by omega⟩,
         fun h p hp i => h (hp i)⟩ }⟩

end general

lemma inv {X : Type} [FirstOrder.Language.empty.Structure X] (A s : Set X) (hs : A.Definable₁ FirstOrder.Language.empty s) (σ : X ≃ X) (hσ : ∀ a ∈ A, σ a = a) (x : X) (hx : x ∈ s) :
    σ x ∈ s := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hs
  have h1 : (fun _ : Fin 1 => x) ∈ {y : Fin 1 → X | y 0 ∈ s} := hx
  rw [hφ] at h1
  have h2 := (FirstOrder.Language.StrongHomClass.realize_formula (L := FirstOrder.Language.empty) σ φ).2 h1
  have h3 : (fun _ : Fin 1 => σ x) ∈ {y : Fin 1 → X | y 0 ∈ s} := by
    rw [hφ]
    change φ.Realize (Sum.elim Subtype.val fun _ => σ x)
    suffices e : (Sum.elim Subtype.val fun _ => σ x : A ⊕ Fin 1 → X) = σ ∘ Sum.elim Subtype.val fun _ => x by
      rw [e]; exact h2
    funext i
    rcases i with a | i
    · exact (hσ a a.2).symm
    · rfl
  exact h3

lemma acl_pure (X : Type) [Infinite X] [FirstOrder.Language.empty.Structure X] (A : Set X) : acl FirstOrder.Language.empty X A = A := by
  classical
  refine Subset.antisymm ?_ (sub_acl A)
  rintro x ⟨s, hs, hf, hx⟩
  obtain ⟨A₀, hA₀, hs₀⟩ := Set.definable_iff_finitely_definable.1 hs
  by_contra hxA
  obtain ⟨y, hy⟩ := ((A₀.finite_toSet.union hf).infinite_compl).nonempty
  simp only [mem_compl_iff, mem_union, not_or] at hy
  have := inv _ s hs₀ (Equiv.swap x y) (fun a ha => Equiv.swap_apply_of_ne_of_ne
    (fun h => hxA (h ▸ hA₀ ha)) (fun h => hy.1 (h ▸ ha))) x hx
  rw [Equiv.swap_apply_left] at this
  exact hy.2 this

lemma no_exchange (X : Type) [Infinite X] [FirstOrder.Language.empty.Structure X] (n : ℕ) (hn : 2 ≤ n) : ¬ Exchange (aclPow FirstOrder.Language.empty X n) := by
  classical
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₁ ≠ i₀ := by simp [i₀, i₁]
  have e : ∀ B : Set (Fin n → X), aclPow FirstOrder.Language.empty X n B = {p | ∀ i, p i ∈ coords B} := fun B => by
    rw [aclPow_eq, acl_pure]
  have := h ∅ (Function.update (fun _ => y) i₀ x) (fun _ => x)
  simp only [e] at this
  have h2 := this (fun _ => ⟨Function.update (fun _ => y) i₀ x, Set.mem_insert _ _, i₀, Function.update_self _ _ _⟩) (fun h => by
    obtain ⟨p, hp, _⟩ := h i₀; exact hp) i₁
  obtain ⟨p, hp, j, hj⟩ := h2
  simp only [insert_empty_eq, mem_singleton_iff] at hp
  subst hp
  simp [Function.update_of_ne hi] at hj
  exact hxy hj

end HomeSort

open HomeSort OMA.S_mo_277743_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_277743_c2.main := by
  refine ⟨fun X _ _ => ⟨⟨fun A => sub_acl A, fun _ _ h => acl_mono h, fun A => by simp only [acl_pure], ?_⟩, no_exchange X⟩,
    fun L M _ n hn => iso hn⟩
  intro A a b hb hb'
  rw [acl_pure] at hb hb' ⊢
  rcases hb with rfl | h
  · exact Set.mem_insert _ _
  · exact (hb' h).elim
