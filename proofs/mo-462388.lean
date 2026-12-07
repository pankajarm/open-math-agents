import OMAStatements.S_mo_462388
import Mathlib

theorem OMA.aux_inj (I : Finset (ℕ → Bool)) : ∃ n : ℕ, ∀ a ∈ I, ∀ b ∈ I,
    (∀ i < n, a i = b i) → a = b := by
  classical
  have h : ∀ a b : ℕ → Bool, ∃ k : ℕ, a ≠ b → a k ≠ b k := by
    intro a b
    by_cases hab : a = b
    · exact ⟨0, fun h => (h hab).elim⟩
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hab
      exact ⟨k, fun _ => hk⟩
  choose k hk using h
  refine ⟨(I ×ˢ I).sup (fun q => k q.1 q.2 + 1), fun a ha b hb hab => ?_⟩
  by_contra hne
  have hle : k a b + 1 ≤ (I ×ˢ I).sup (fun q => k q.1 q.2 + 1) :=
    Finset.le_sup (f := fun q : (ℕ → Bool) × (ℕ → Bool) => k q.1 q.2 + 1) (s := I ×ˢ I)
      (b := (a, b)) (Finset.mem_product.mpr ⟨ha, hb⟩)
  exact hk a b hne (hab _ (by omega))

open TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_462388.main := by
  intro p hp
  letI : TopologicalSpace (ZMod p) := ⊥
  have : DiscreteTopology (ZMod p) := ⟨rfl⟩
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · classical
    refine ⟨⟨⋃ n : ℕ, Set.range (fun g : (Fin n → Bool) → ZMod p =>
      fun x : ℕ → Bool => g (fun i => x i)), Set.countable_iUnion (fun n => Set.countable_range _), ?_⟩⟩
    rw [dense_iff_inter_open]
    rintro U hU ⟨f, hf⟩
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU f hf
    obtain ⟨n, hn⟩ := OMA.aux_inj I
    let r : I → (Fin n → Bool) := fun a => fun i => a.1 i
    have hr : Function.Injective r := by
      intro a b hab
      apply Subtype.ext
      apply hn a.1 a.2 b.1 b.2
      intro i hi
      exact congrFun hab ⟨i, hi⟩
    let g : (Fin n → Bool) → ZMod p := Function.extend r (fun a => f a.1) 0
    refine ⟨fun x => g (fun i => x i), hsub ?_, Set.mem_iUnion.mpr ⟨n, g, rfl⟩⟩
    intro a ha
    have : g (fun i => a i) = f a := hr.extend_apply (fun a => f a.1) 0 ⟨a, ha⟩
    simp only
    rw [this]
    exact (hu a ha).2
  · intro hm
    classical
    have hcl : IsClosed ({0} : Set ((ℕ → Bool) → ZMod p)) := isClosed_singleton
    obtain ⟨T, hTo, hTc, hT⟩ := hcl.isGδ
    have h : ∀ t ∈ T, ∃ I : Finset (ℕ → Bool), ∀ g : (ℕ → Bool) → ZMod p,
        (∀ a ∈ I, g a = 0) → g ∈ t := by
      intro t ht
      have h0 : (0 : (ℕ → Bool) → ZMod p) ∈ t := by
        have : (0 : (ℕ → Bool) → ZMod p) ∈ ⋂₀ T := hT ▸ rfl
        exact this t ht
      obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp (hTo t ht) 0 h0
      refine ⟨I, fun g hg => hsub ?_⟩
      intro a ha
      rw [hg a ha]
      exact (hu a ha).2
    choose! I hI using h
    have hS : (⋃ t ∈ T, (I t : Set (ℕ → Bool))).Countable :=
      hTc.biUnion (fun t _ => (I t).countable_toSet)
    obtain ⟨j, hj⟩ : ∃ j, j ∉ ⋃ t ∈ T, (I t : Set (ℕ → Bool)) := by
      by_contra hc
      push Not at hc
      have : (Set.univ : Set (ℕ → Bool)).Countable :=
        hS.mono (fun x _ => hc x)
      have hc2 : Countable (ℕ → Bool) := Set.countable_univ_iff.mp this
      obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
      have hs : Function.Surjective (fun g : ℕ → Bool => {n : ℕ | g n = true}) := by
        intro S
        exact ⟨fun n => decide (n ∈ S), by ext n; simp⟩
      exact Function.cantor_surjective _ (hs.comp he)
    let f : (ℕ → Bool) → ZMod p := Function.update 0 j 1
    have hfT : f ∈ ⋂₀ T := by
      intro t ht
      apply hI t ht
      intro a ha
      have : a ≠ j := by
        rintro rfl
        exact hj (Set.mem_biUnion ht ha)
      simp [f, Function.update_of_ne this]
    rw [← hT] at hfT
    have := congrFun (Set.mem_singleton_iff.mp hfT) j
    simp [f] at this

