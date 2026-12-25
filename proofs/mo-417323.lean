import OMAStatements.S_mo_417323

namespace OMA.S_mo_417323.Sol1

open Function Cardinal Set

lemma meet {κ : Ordinal.{0}} {P U : Set (Set Ordinal.{0})} (W : Witness κ P U) (hκ : 0 < κ)
    {C : Set Ordinal.{0}} (hC : Club κ C) (hCP : C ∈ P) {X : Set Ordinal.{0}} (hX : X ∈ U) :
    ∃ ξ ∈ C, ξ ∈ X := by
  let φ : Fm := .neg (.all 2 (.neg (.and (.mem 2 0) (.and (.lt 0 2) (.lt 2 1)))))
  let A : ℕ → Set Ordinal.{0} := fun _ => C
  let e : ℕ → Ordinal.{0} := fun _ => 0
  have hsat : ∀ ξ x, Sat κ A φ (update (update e 0 ξ) 1 x) ↔
      ∃ y < κ, y ∈ C ∧ ξ < y ∧ y < x := by
    intro ξ x
    simp [φ, A, Sat]
  have hD := W.normal φ A e 0 1 (by decide) (fun _ => hCP) (fun _ => hκ) (by
    intro ξ hξ
    obtain ⟨γ, hγC, hξγ⟩ := hC.2.1 ξ hξ
    apply W.up _ (W.tail γ (hC.1 hγC))
    · exact W.definable φ A (update e 0 ξ) 1 (fun _ => hCP) (by
        intro n; simp only [update_apply]; split_ifs <;> simp [e, hκ, hξ])
    · rintro x ⟨h1, h2⟩
      exact ⟨h2, (hsat ξ x).2 ⟨γ, hC.1 hγC, hγC, hξγ, h1⟩⟩)
  have hT := W.tail 0 hκ
  obtain ⟨x, hx⟩ := W.complete (fun n => if n = 0 then X else if n = 1 then
      {x | x < κ ∧ ∀ ξ < x, Sat κ A φ (update (update e 0 ξ) 1 x)}
      else {x | 0 < x ∧ x < κ}) (by
    intro n; split_ifs
    · exact hX
    · exact hD
    · exact hT)
  have h0 := Set.mem_iInter.1 hx 0
  have h1 := Set.mem_iInter.1 hx 1
  have h2 := Set.mem_iInter.1 hx 2
  simp only [one_ne_zero, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
    Set.mem_ofPred_eq] at h0 h1 h2
  refine ⟨x, hC.2.2 x h1.1 h2.1.ne' ?_, h0⟩
  intro ξ hξ
  obtain ⟨y, -, hyC, h3, h4⟩ := (hsat ξ x).1 (h1.2 ξ hξ)
  exact ⟨y, hyC, h3, h4⟩

lemma pos {κ : Ordinal.{0}} (h : Ramsey κ) : 0 < κ :=
  lt_of_le_of_lt zero_le h.1

lemma part1 : ∀ α κ, Rank α κ → MahloRamsey α κ := by
  intro α
  refine Ordinal.induction (p := fun α => ∀ κ, Rank α κ → MahloRamsey α κ) α ?_
  intro α IH κ hR
  rw [Rank] at hR
  rw [MahloRamsey]
  refine ⟨hR.1, fun β hβ C hC => ?_⟩
  obtain ⟨P, U, W, hCP, X, hX, hXr⟩ := hR.2 β hβ C hC.1
  obtain ⟨ξ, hξC, hξX⟩ := meet W (pos hR.1) hC hCP hX
  exact ⟨ξ, hξC, IH β hβ ξ (hXr ξ hξX)⟩

lemma part2 : ∀ α κ, Rank (α + 1) κ → Stationary κ (Rank α) ∧ ∃ ξ < κ, MahloRamsey α ξ := by
  intro α κ hR
  rw [Rank] at hR
  have hlt : α < α + 1 := Order.lt_add_one_iff.2 le_rfl
  refine ⟨fun C hC => ?_, ?_⟩
  · obtain ⟨P, U, W, hCP, X, hX, hXr⟩ := hR.2 α hlt C hC.1
    obtain ⟨ξ, hξC, hξX⟩ := meet W (pos hR.1) hC hCP hX
    exact ⟨ξ, hξC, hXr ξ hξX⟩
  · obtain ⟨P, U, W, -, X, hX, hXr⟩ := hR.2 α hlt ∅ (Set.empty_subset _)
    obtain ⟨ξ, hξ⟩ := W.complete (fun _ => X) (fun _ => hX)
    have hξX : ξ ∈ X := Set.mem_iInter.1 hξ 0
    exact ⟨ξ, W.sub X (W.ultra_sub hX) hξX, part1 α ξ (hXr ξ hξX)⟩

end OMA.S_mo_417323.Sol1

open OMA.S_mo_417323.Sol1 in
theorem OMA.solution : type_of% @OMA.S_mo_417323.main := by
  refine ⟨part1, part2, ?_⟩
  intro α κ _ hno hR
  obtain ⟨ξ, hξ, hM⟩ := (part2 α κ hR).2
  exact hno ξ hξ hM
