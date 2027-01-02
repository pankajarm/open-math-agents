import OMAStatements.S_wp_advances_in_mathematics_c2
import Mathlib

namespace PfKeisler
open OMA.S_wp_advances_in_mathematics_c2 FirstOrder Language

lemma los {I : Type} (D : Ultrafilter I) {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M] [Nonempty M]
    (rep : (D : Filter I).Product (fun _ : I => M) → I → M)
    (hrep : ∀ p, ((rep p : I → M) : (D : Filter I).Product fun _ : I => M) = p)
    (φ : L.Formula ((D : Filter I).Product (fun _ : I => M) ⊕ Unit)) (y : I → M) :
    φ.Realize (Sum.elim id fun _ => ((y : I → M) : (D : Filter I).Product fun _ : I => M)) ↔
      ∀ᶠ i in (D : Filter I), φ.Realize (Sum.elim (fun p => rep p i) fun _ => y i) := by
  have h := Ultraproduct.realize_formula_cast (u := D) (M := fun _ : I => M) φ (Sum.elim rep fun _ => y)
  have e1 : (fun i => ((Sum.elim rep (fun _ : Unit => y) i : I → M) : (D : Filter I).Product fun _ : I => M)) =
      Sum.elim id fun _ => ((y : I → M) : (D : Filter I).Product fun _ : I => M) := by
    funext i; rcases i with p | _
    · exact hrep p
    · rfl
  have e2 : ∀ a, (fun i => (Sum.elim rep (fun _ : Unit => y) i) a) = Sum.elim (fun p => rep p a) fun _ => y a := by
    intro a; funext i; rcases i with p | _ <;> rfl
  rw [e1] at h
  simp only [e2] at h
  exact h

theorem countable_sat (I : Type) [Infinite I] [Countable I] (D : Ultrafilter I) (hD : IsRegular D)
    (L : FirstOrder.Language.{0, 0}) (T : L.Theory) : Saturates D T := by
  classical
  intro M _ _ _ J φ hJ hfin
  obtain ⟨X, hX, hXf⟩ := hD
  have : Countable J := by
    rw [← Cardinal.mk_le_aleph0_iff]; exact hJ.trans (Cardinal.mk_le_aleph0_iff.2 inferInstance)
  obtain ⟨e, he⟩ := exists_injective_nat J
  have hq : ∀ p : (D : Filter I).Product (fun _ : I => M), ∃ r : I → M, ((r : I → M) : (D : Filter I).Product fun _ : I => M) = p :=
    fun p => Quotient.exists_rep p
  choose rep hrep using hq
  have hSf : ∀ n : ℕ, {j : J | e j < n}.Finite := fun n => (Set.finite_lt_nat n).preimage he.injOn
  let A : ℕ → I → Prop := fun n i => ∃ m : M, ∀ j, e j < n → (φ j).Realize (Sum.elim (fun p => rep p i) fun _ => m)
  have hA : ∀ n, ∀ᶠ i in (D : Filter I), A n i := by
    intro n
    obtain ⟨x, hx⟩ := hfin (hSf n).toFinset
    have h1 : ∀ j ∈ (hSf n).toFinset, ∀ᶠ i in (D : Filter I), (φ j).Realize (Sum.elim (fun p => rep p i) fun _ => rep x i) := by
      intro j hj
      have := hx j hj
      rw [← hrep x] at this
      rwa [los D rep hrep] at this
    have h2 := (Filter.eventually_all_finset _).2 h1
    filter_upwards [h2] with i hi
    exact ⟨rep x i, fun j hj => hi j (by simpa using hj)⟩
  have hA0 : ∀ i, A 0 i := fun i => ⟨Classical.arbitrary M, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  let c : I → ℕ := fun i => (hXf i).toFinset.card
  have hc : ∀ k, ∀ᶠ i in (D : Filter I), k ≤ c i := by
    intro k
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq I k
    have : ∀ᶠ i in (D : Filter I), ∀ j ∈ s, i ∈ X j := (Filter.eventually_all_finset _).2 fun j _ => hX j
    filter_upwards [this] with i hi
    rw [← hs]
    exact Finset.card_le_card fun j hj => by simpa using hi j hj
  let n : I → ℕ := fun i => Nat.findGreatest (fun n => A n i) (c i)
  have hn : ∀ i, A (n i) i := fun i => Nat.findGreatest_spec (P := fun n => A n i) (Nat.zero_le _) (hA0 i)
  choose y hy using hn
  refine ⟨((y : I → M) : (D : Filter I).Product fun _ : I => M), fun j => ?_⟩
  rw [los D rep hrep]
  filter_upwards [hc (e j + 1), hA (e j + 1)] with i h1 h2
  exact hy i j (Nat.lt_of_succ_le (Nat.le_findGreatest (P := fun n => A n i) h1 h2))

lemma finite_sat (I : Type) (L : FirstOrder.Language.{0, 0}) (P : Type) [L.Structure P] [Finite P] : IsSuccSaturated I L P := by
  classical
  intro J φ _ h
  by_contra hc
  push Not at hc
  choose f hf using hc
  have := Fintype.ofFinite P
  obtain ⟨x, hx⟩ := h (Finset.univ.image f)
  exact hf x (hx _ (Finset.mem_image_of_mem f (Finset.mem_univ x)))

lemma finite_model {L : FirstOrder.Language.{0, 0}} {T : L.Theory} (hT : T.IsComplete) {M P : Type} [L.Structure M] [Nonempty M]
    [L.Structure P] [Nonempty P] (hM : M ⊨ T) (hP : P ⊨ T) [Finite M] : Finite P := by
  have key : ¬ (M ⊨ Sentence.cardGe L (Nat.card M + 1)) := by
    rw [Sentence.realize_cardGe]
    have := Fintype.ofFinite M
    simp
  rcases hT.2 (Sentence.cardGe L (Nat.card M + 1)) with h | h
  · exact absurd (h.realize_sentence M) key
  · have h1 := h.realize_sentence P
    rw [Sentence.realize_not, Sentence.realize_cardGe, not_le] at h1
    exact Cardinal.lt_aleph0_iff_finite.1 (h1.trans (Cardinal.natCast_lt_aleph0))

theorem bottom {L₁ L₂ : FirstOrder.Language.{0, 0}} (T₁ : L₁.Theory) (T₂ : L₂.Theory) (hT : T₁.IsComplete)
    (h : ∃ (M : Type) (_ : L₁.Structure M) (_ : Nonempty M), M ⊨ T₁ ∧ Finite M) : KeislerLE T₁ T₂ := by
  obtain ⟨M, _, _, hM, _⟩ := h
  intro I _ D _ _ N _ _ hN
  have hP : ((D : Filter I).Product fun _ : I => N) ⊨ T₁ := by
    rw [Theory.model_iff]
    intro σ hσ
    rw [Ultraproduct.sentence_realize]
    exact Filter.Eventually.of_forall fun _ => hN.realize_of_mem σ hσ
  have := finite_model hT hM hP
  exact finite_sat I L₁ _

end PfKeisler

theorem OMA.solution : type_of% @OMA.S_wp_advances_in_mathematics_c2.main := by
  refine ⟨PfKeisler.countable_sat, fun L₁ L₂ T₁ T₂ => ⟨fun h I _ D => h I D, fun h I _ D hD => ?_⟩,
    fun L₁ L₂ T₁ T₂ => PfKeisler.bottom T₁ T₂, fun L T I _ D _ h => h,
    fun L₁ L₂ L₃ T₁ T₂ T₃ h1 h2 I _ D hD h => h1 I D hD (h2 I D hD h)⟩
  by_cases hI : Countable I
  · exact fun _ => PfKeisler.countable_sat I D hD L₁ T₁
  · have : Uncountable I := not_countable_iff.1 hI
    exact h I D hD
