import OMAStatements.S_mo_32329
import Mathlib
-- Credit: @pankajarm

theorem x198_d_gen (n : ℕ) (e : Fin n → ℕ) (he : Function.Injective e) (T : Finset ℕ)
    (hT : Finset.univ.image e = T) :
    Even n ↔
      ∃ (S₁ S₂ : Finset ℕ),
        Disjoint S₁ S₂ ∧
        S₁ ∪ S₂ = T ∧
        (∀ h : 0 < n, e ⟨0, h⟩ ∈ S₁) ∧
        (∀ h : 0 < n, e ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ ∈ S₂) ∧
        (∀ (i : ℕ) (h : i + 1 < n),
          e ⟨i, Nat.lt_of_succ_lt h⟩ ∈ S₁ ↔ e ⟨i + 1, h⟩ ∈ S₂) := by
  subst hT
  have memA : ∀ (P : Fin n → Prop) [DecidablePred P] (i : Fin n),
      e i ∈ (Finset.univ.filter P).image e ↔ P i := by
    intro P _ i
    constructor
    · intro h
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
      rw [he hji] at hj
      exact (Finset.mem_filter.mp hj).2
    · intro h
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  constructor
  · intro hn
    refine ⟨(Finset.univ.filter (fun i : Fin n => Even i.val)).image e,
      (Finset.univ.filter (fun i : Fin n => ¬ Even i.val)).image e, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx1
      rw [memA] at hx1 hx2
      exact hx2 hx1
    · ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter]
      constructor
      · rintro (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) <;> exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        by_cases h : Even i.val
        · exact Or.inl ⟨i, h, rfl⟩
        · exact Or.inr ⟨i, h, rfl⟩
    · intro h
      rw [memA]
      exact Even.zero
    · intro h
      rw [memA]
      show ¬ Even (n - 1)
      intro h2
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
      simp only [Nat.zero_add] at hn h2
      rw [Nat.add_sub_cancel] at h2
      rw [Nat.even_add_one] at hn
      exact hn h2
    · intro i h
      rw [memA, memA]
      show Even i ↔ ¬ Even (i + 1)
      rw [Nat.even_add_one, not_not]
  · rintro ⟨S₁, S₂, hd, hu, h0, hl, halt⟩
    have hcov : ∀ i : Fin n, e i ∈ S₁ ∨ e i ∈ S₂ := by
      intro i
      have : e i ∈ S₁ ∪ S₂ := by
        rw [hu]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      exact Finset.mem_union.mp this
    have key : ∀ (i : ℕ) (h : i < n), (e ⟨i, h⟩ ∈ S₁ ↔ Even i) := by
      intro i
      induction i with
      | zero => intro h; simp only [Even.zero, iff_true]; exact h0 h
      | succ k ih =>
        intro h
        have h1 := ih (Nat.lt_of_succ_lt h)
        have h2 := halt k h
        rw [Nat.even_add_one]
        constructor
        · intro hm hk
          exact Finset.disjoint_left.mp hd hm (h2.mp (h1.mpr hk))
        · intro hk
          rcases hcov ⟨k + 1, h⟩ with hm | hm
          · exact hm
          · exact absurd (h1.mp (h2.mpr hm)) hk
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact Even.zero
    · have hl' := hl hn
      have hne : ¬ e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∈ S₁ :=
        fun hm => Finset.disjoint_left.mp hd hm hl'
      rw [key] at hne
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
      simp only [Nat.zero_add, Nat.add_sub_cancel] at hne ⊢
      rw [Nat.even_add_one]
      exact hne

theorem OMA.solution : type_of% @OMA.S_mo_32329.main := by
  intro S
  exact x198_d_gen S.card (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl).injective S
    (S.image_orderEmbOfFin_univ rfl)
