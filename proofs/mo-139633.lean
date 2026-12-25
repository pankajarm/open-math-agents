import OMAStatements.S_mo_139633
import Mathlib

open Cardinal OMA.S_mo_139633

theorem OMA.solution : type_of% @OMA.S_mo_139633.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro n hn Λ hΛ I hI
    have h0 : ℵ₀ < ℵ_ (n : Ordinal) := by
      rw [← aleph_zero, aleph_lt_aleph]
      exact_mod_cast hn
    have hreg : (ℵ_ (n : Ordinal)).IsRegular := by
      have : (n : Ordinal) = Order.succ ((n - 1 : ℕ) : Ordinal) := by
        rw [← Ordinal.add_one_eq_succ]
        exact_mod_cast (Nat.sub_add_cancel hn).symm
      rw [this, Order.succ_eq_add_one, aleph_add_one]
      exact isRegular_succ (aleph0_le_aleph _)
    have hΛ' : #Λ = #((ℵ_ (n : Ordinal)).ord.ToType) := by
      rw [mk_toType, card_ord]; exact hΛ
    obtain ⟨φ⟩ := Cardinal.eq.1 hΛ'
    have hcof : Order.cof ((ℵ_ (n : Ordinal)).ord.ToType) = ℵ_ (n : Ordinal) := by
      rw [Ordinal.cof_toType, hreg.cof_ord]
    have hne : Nonempty Λ := by
      rw [← mk_ne_zero_iff, hΛ]
      exact (aleph_pos _).ne'
    let le : Λ → Λ → Prop := fun a b => φ a ≤ φ b
    have bdd : ∀ s : Set Λ, s.Countable → ∃ u : Λ, ∀ a ∈ s, le a u := by
      intro s hs
      have : ¬ IsCofinal (φ '' s) := by
        intro hc
        have h1 := Order.cof_le hc
        rw [hcof] at h1
        have h2 : #(φ '' s) ≤ ℵ₀ := (hs.image _).le_aleph0
        exact absurd (h1.trans h2) (not_le.2 h0)
      unfold IsCofinal at this
      push Not at this
      obtain ⟨u, hu⟩ := this
      refine ⟨φ.symm u, fun a ha => ?_⟩
      show φ a ≤ φ (φ.symm u)
      rw [φ.apply_symm_apply]
      exact (hu _ ⟨a, ha, rfl⟩).le
    have he : ∀ z : Set Λ, ∃ e : ℕ → Λ, z.Countable → z.Nonempty → z = Set.range e := by
      intro z
      by_cases h : z.Countable ∧ z.Nonempty
      · obtain ⟨e, he⟩ := h.1.exists_eq_range h.2
        exact ⟨e, fun _ _ => he⟩
      · exact ⟨fun _ => Classical.choice hne, fun a b => absurd ⟨a, b⟩ h⟩
    choose e he using he
    have key : ∃ k : ℕ, ∀ η : Λ, {z : Set Λ | le η (e z k)} ∉ I := by
      by_contra hc
      push Not at hc
      choose η hη using hc
      obtain ⟨u, hu⟩ := bdd (Set.range η) (Set.countable_range _)
      apply hI.proper
      have hU := hI.iUnion (fun k => {z : Set Λ | le (η k) (e z k)}) hη
      have hU2 := hI.iUnion (fun k => Nat.casesOn k {z : Set Λ | ¬ z.Countable}
        (fun k => Nat.casesOn k {z : Set Λ | u ∉ z} (fun _ => ⋃ k, {z : Set Λ | le (η k) (e z k)}))) (by
          rintro (_|_|k)
          · exact hI.countable
          · exact hI.fine u
          · exact hU)
      refine hI.down _ _ ?_ hU2
      intro z _
      rw [Set.mem_iUnion]
      by_cases h1 : z.Countable
      · by_cases h2 : u ∈ z
        · refine ⟨2, ?_⟩
          show z ∈ ⋃ k, {z : Set Λ | le (η k) (e z k)}
          rw [Set.mem_iUnion]
          have h3 := he z h1 ⟨u, h2⟩
          rw [h3] at h2
          obtain ⟨j, hj⟩ := h2
          refine ⟨j, ?_⟩
          show le (η j) (e z j)
          rw [hj]
          exact hu _ ⟨j, rfl⟩
        · exact ⟨1, h2⟩
      · exact ⟨0, h1⟩
    obtain ⟨k, hk⟩ := key
    let X : Λ → Set (Set Λ) := fun a => {z | z.Countable ∧ z.Nonempty ∧ e z k = a}
    let A : Set Λ := {a | X a ∉ I}
    have unb : ∀ η : Λ, ∃ a ∈ A, le η a := by
      intro η
      by_contra hc
      push Not at hc
      apply hk η
      have hD := hI.normal (fun a => {z : Set Λ | z ∈ X a ∧ le η a}) (by
        intro a
        by_cases ha : le η a
        · have : X a ∈ I := by
            by_contra h
            exact hc a h ha
          exact hI.down _ _ (fun z hz => hz.1) this
        · have : {z : Set Λ | z ∈ X a ∧ le η a} = ∅ := by
            ext z; simp [ha]
          rw [this]
          exact hI.down _ _ (Set.empty_subset _) hI.countable)
      have hU2 := hI.iUnion (fun m => Nat.casesOn m {z : Set Λ | ¬ z.Countable}
        (fun m => Nat.casesOn m {z : Set Λ | η ∉ z} (fun _ => {z : Set Λ | ∃ a ∈ z, z ∈ {z : Set Λ | z ∈ X a ∧ le η a}}))) (by
          rintro (_|_|m)
          · exact hI.countable
          · exact hI.fine η
          · exact hD)
      refine hI.down _ _ ?_ hU2
      intro z hz
      rw [Set.mem_iUnion]
      by_cases h1 : z.Countable
      · by_cases h2 : η ∈ z
        · refine ⟨2, ?_⟩
          have hne' : z.Nonempty := ⟨η, h2⟩
          have h3 := he z h1 hne'
          have h4 : e z k ∈ z := by
            have : e z k ∈ Set.range (e z) := ⟨k, rfl⟩
            rwa [← h3] at this
          exact ⟨e z k, h4, ⟨h1, hne', rfl⟩, hz⟩
        · exact ⟨1, h2⟩
      · exact ⟨0, h1⟩
    refine ⟨A, X, ?_, fun a ha => ha, ?_⟩
    · have hc : IsCofinal (φ '' A) := by
        intro x
        obtain ⟨a, ha, h⟩ := unb (φ.symm x)
        refine ⟨φ a, ⟨a, ha, rfl⟩, ?_⟩
        have : φ (φ.symm x) ≤ φ a := h
        rwa [φ.apply_symm_apply] at this
      have h1 := Order.cof_le hc
      rw [hcof, mk_image_eq φ.injective] at h1
      exact le_antisymm ((mk_set_le A).trans hΛ.le) h1
    · intro a _ b _ hab
      rw [Set.disjoint_left]
      intro z h1 h2
      exact hab (h1.2.2.symm.trans h2.2.2)
  · intro Λ _ I hI hsat S hS W hW href
    have union : ∀ X : ℕ → Set (Set Λ), (∀ n, X n ∈ I) → (⋃ n, X n) ∈ I := hI.iUnion
    have empty : (∅ : Set (Set Λ)) ∈ I := hI.down _ _ (Set.empty_subset _) hI.countable
    have two : ∀ A B : Set (Set Λ), A ∈ I → B ∈ I → A ∪ B ∈ I := by
      intro A B hA hB
      refine hI.down _ _ ?_ (union (fun n => Nat.casesOn n A (fun _ => B)) (by
        rintro (_|n)
        · exact hA
        · exact hB))
      rintro z (h | h)
      · exact Set.mem_iUnion.2 ⟨0, h⟩
      · exact Set.mem_iUnion.2 ⟨1, h⟩
    have emb : ∀ n, Nonempty (W n ↪ Λ) := fun n =>
      (Cardinal.le_def _ _).1 (hsat (W n) (fun X hX => ((hW n).pos X hX).1) (hW n).disj)
    let ι := fun n => Classical.choice (emb n)
    let Y : ℕ → Λ → Set (Set Λ) := fun n a => {z | ∃ w : W n, ι n w = a ∧ z ∈ w.1}
    have Yeq : ∀ n (w : W n), Y n (ι n w) = w.1 := by
      intro n w
      ext z
      constructor
      · rintro ⟨w', h, hz⟩
        rwa [(ι n).injective h] at hz
      · intro hz; exact ⟨w, rfl, hz⟩
    have cover : ∀ n, {z : Set Λ | z ∈ S ∧ ∀ a ∈ z, z ∉ Y n a} ∈ I := by
      intro n
      by_contra h
      obtain ⟨X, hX, hpos⟩ := (hW n).max _ h (fun z hz => hz.1)
      apply hpos
      refine hI.down _ _ ?_ (hI.fine (ι n ⟨X, hX⟩))
      rintro z ⟨⟨_, h2⟩, h3⟩ h4
      exact h2 _ h4 (by rw [Yeq n ⟨X, hX⟩]; exact h3)
    have disj : ∀ n, {z : Set Λ | ∃ a ∈ z, z ∈ {z : Set Λ | ∃ b ∈ z, z ∈ {z : Set Λ | a ≠ b ∧ z ∈ Y n a ∧ z ∈ Y n b}}} ∈ I := by
      intro n
      refine hI.normal _ (fun a => hI.normal _ (fun b => ?_))
      by_cases hab : a = b
      · exact hI.down _ _ (fun z hz => absurd hab hz.1) empty
      by_cases ha : ∃ w : W n, ι n w = a
      swap
      · exact hI.down _ _ (fun z hz => by
          obtain ⟨w, hw, _⟩ := hz.2.1
          exact absurd ⟨w, hw⟩ ha) empty
      by_cases hb : ∃ w : W n, ι n w = b
      swap
      · exact hI.down _ _ (fun z hz => by
          obtain ⟨w, hw, _⟩ := hz.2.2
          exact absurd ⟨w, hw⟩ hb) empty
      obtain ⟨u, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := hb
      have huv : u.1 ≠ v.1 := fun h => hab (by rw [Subtype.ext h])
      refine hI.down _ _ ?_ ((hW n).disj _ u.2 _ v.2 huv)
      intro z hz
      rw [Yeq, Yeq] at hz
      exact hz.2
    have par : ∀ n (w : W (n+1)), ∃ v : W n, w.1 ⊆ v.1 := by
      intro n w
      obtain ⟨v, hv, h⟩ := href n _ w.2
      exact ⟨⟨v, hv⟩, h⟩
    choose p hp using par
    let q : ℕ → Λ → Λ := fun n b => if h : ∃ w : W (n+1), ι (n+1) w = b then ι n (p n h.choose) else b
    have closed : ∀ n, {z : Set Λ | ∃ b ∈ z, z ∈ {z : Set Λ | q n b ∉ z}} ∈ I :=
      fun n => hI.normal _ (fun b => hI.fine (q n b))
    have null := union _ (fun n => two _ _ (two _ _ (cover n) (disj n)) (closed n))
    have : ∃ z ∈ S, z ∉ ⋃ n, ({z : Set Λ | z ∈ S ∧ ∀ a ∈ z, z ∉ Y n a} ∪
        {z : Set Λ | ∃ a ∈ z, z ∈ {z : Set Λ | ∃ b ∈ z, z ∈ {z : Set Λ | a ≠ b ∧ z ∈ Y n a ∧ z ∈ Y n b}}}) ∪
        {z : Set Λ | ∃ b ∈ z, z ∈ {z : Set Λ | q n b ∉ z}} := by
      by_contra h
      push Not at h
      exact hS (hI.down _ _ h null)
    obtain ⟨z, hzS, hz⟩ := this
    rw [Set.mem_iUnion] at hz
    push Not at hz
    have ex : ∀ n, ∃ a ∈ z, z ∈ Y n a := by
      intro n
      by_contra h
      push Not at h
      exact hz n (Or.inl (Or.inl ⟨hzS, h⟩))
    choose a haz haY using ex
    choose w hwa hwz using haY
    refine ⟨fun n => (w n).1, fun n => (w n).2, fun n => ?_, ⟨z, Set.mem_iInter.2 hwz⟩⟩
    have hq : q n (a (n+1)) = ι n (p n (w (n+1))) := by
      have h : ∃ w' : W (n+1), ι (n+1) w' = a (n+1) := ⟨w (n+1), hwa _⟩
      have : h.choose = w (n+1) := (ι (n+1)).injective (h.choose_spec.trans (hwa _).symm)
      simp only [q, dif_pos h, this]
    have hqz : q n (a (n+1)) ∈ z := by
      by_contra h
      exact hz n (Or.inr ⟨_, haz (n+1), h⟩)
    have heq : a n = q n (a (n+1)) := by
      by_contra h
      refine hz n (Or.inl (Or.inr ⟨a n, haz n, q n (a (n+1)), hqz, h, ⟨w n, hwa n, hwz n⟩, ?_⟩))
      rw [hq, Yeq]
      exact hp _ _ (hwz (n+1))
    have : w n = p n (w (n+1)) := (ι n).injective ((hwa n).trans (heq.trans hq))
    show (w (n+1)).1 ⊆ (w n).1
    rw [this]
    exact hp _ _
