import OMAStatements.S_arxiv_2306_10387_c2
import Mathlib

namespace ExtSat

open OMA.S_arxiv_2306_10387_c2

lemma card_le_of_copy {P : Type} [PartialOrder P] [Fintype P] {n : ℕ} {E : Type} [Finite E]
    {F : Set (Set (Fin n) × Set E)} (h : HasCopy P F) : Fintype.card P ≤ F.ncard := by
  obtain ⟨f, hf⟩ := h
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ,
    ← Set.ncard_image_of_injective _ f.injective]
  exact Set.ncard_le_ncard (by rintro _ ⟨x, -, rfl⟩; exact hf x) (Set.toFinite _)

lemma exists_label (P : Type) [PartialOrder P] [Fintype P] :
    ∃ l : P → ℕ, Function.Injective l ∧ Monotone l ∧ ∀ x, l x < Fintype.card P := by
  classical
  let e : LinearExtension P ≃ P := Equiv.refl P
  have : Fintype (LinearExtension P) := Fintype.ofEquiv P e.symm
  have hc : Fintype.card (LinearExtension P) = Fintype.card P := Fintype.card_congr e
  let o := monoEquivOfFin (LinearExtension P) hc
  refine ⟨fun x => (o.symm (toLinearExtension x) : ℕ), ?_, ?_, fun x => (o.symm _).2⟩
  · intro x y h
    exact o.symm.injective (Fin.ext h)
  · intro x y h
    exact o.symm.monotone (toLinearExtension.monotone h)

open Classical in
/-- trace on `[n]` -/
noncomputable def tr {P : Type} [PartialOrder P] (p : P) (l : P → ℕ) (n : ℕ) (s : P) : Set (Fin n) :=
  if s < p then ∅ else if p < s then Set.univ else {j | (j : ℕ) ≤ l s}

section
variable {P : Type} [PartialOrder P] [Fintype P] {p : P} {l : P → ℕ} {n : ℕ}

lemma tr_mono (hl : Monotone l) {s t : P} (h : s ≤ t) : tr p l n s ⊆ tr p l n t := by
  unfold tr
  by_cases h1 : s < p
  · simp [h1]
  by_cases h2 : p < t
  · have : ¬ t < p := fun h => lt_asymm h h2
    simp [h2, this]
  have h3 : ¬ t < p := fun h' => h1 (lt_of_le_of_lt h h')
  have h4 : ¬ p < s := fun h' => h2 (lt_of_lt_of_le h' h)
  simp only [h1, h2, h3, h4, if_false]
  intro j hj
  exact le_trans hj (hl h)

lemma tr_inj (hn : Fintype.card P < n) (hl : Function.Injective l) (hc : ∀ x, l x < Fintype.card P)
    (hd : ∀ x y, x < p → y < p → x = y) (hu : ∀ x y, p < x → p < y → x = y)
    {s t : P} (h : tr p l n s = tr p l n t) : s = t := by
  have hmid : ∀ x, ({j : Fin n | (j : ℕ) ≤ l x} : Set (Fin n)) ≠ ∅ := fun x h0 => by
    have : (⟨0, by omega⟩ : Fin n) ∈ ({j : Fin n | (j : ℕ) ≤ l x} : Set (Fin n)) := Nat.zero_le _
    rw [h0] at this; exact this
  have hmid' : ∀ x, ({j : Fin n | (j : ℕ) ≤ l x} : Set (Fin n)) ≠ Set.univ := fun x h0 => by
    have : (⟨n - 1, by omega⟩ : Fin n) ∈ ({j : Fin n | (j : ℕ) ≤ l x} : Set (Fin n)) := by
      rw [h0]; trivial
    have h1 : n - 1 ≤ l x := this
    have := hc x; omega
  have hne : (∅ : Set (Fin n)) ≠ Set.univ := fun h0 => by
    have : (⟨0, by omega⟩ : Fin n) ∈ (∅ : Set (Fin n)) := by rw [h0]; trivial
    exact this
  unfold tr at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8
  · exact hd _ _ h1 h2
  · exact absurd h hne
  · exact absurd h.symm (hmid _)
  · exact absurd h.symm hne
  · exact hu _ _ h4 h6
  · exact absurd h.symm (hmid' _)
  · exact absurd h (hmid _)
  · exact absurd h (hmid' _)
  · have hs := hc s
    have ht := hc t
    have a1 : (⟨l s, by omega⟩ : Fin n) ∈ ({j : Fin n | (j : ℕ) ≤ l t} : Set (Fin n)) := by
      rw [← h]; exact le_refl (l s)
    have a2 : (⟨l t, by omega⟩ : Fin n) ∈ ({j : Fin n | (j : ℕ) ≤ l s} : Set (Fin n)) := by
      rw [h]; exact le_refl (l t)
    exact hl (le_antisymm a1 a2)

open Classical in
/-- the family, as a map on `P` with the value at `p` prescribed -/
noncomputable def mp (p : P) (l : P → ℕ) (n : ℕ) (B : Set (Fin n)) (s : P) : Set (Fin n) × Set P :=
  (if s = p then B else tr p l n s, Set.Iic s)

lemma mp_le (hl : Monotone l) (B : Set (Fin n)) (s t : P) : mp p l n B s ≤ mp p l n B t ↔ s ≤ t := by
  constructor
  · intro h; exact Set.Iic_subset_Iic.1 h.2
  · intro h
    refine ⟨?_, Set.Iic_subset_Iic.2 h⟩
    simp only [mp]
    split_ifs with h1 h2 h2
    · exact subset_rfl
    · have : p < t := lt_of_le_of_ne (h1 ▸ h) (Ne.symm h2)
      have h3 : ¬ t < p := fun h => lt_asymm h this
      simp [tr, this, h3]
    · have : s < p := lt_of_le_of_ne (h2 ▸ h) h1
      simp [tr, this]
    · exact tr_mono hl h

lemma construct (hn : Fintype.card P < n) (hd : ∀ x y, x < p → y < p → x = y)
    (hu : ∀ x y, p < x → p < y → x = y) :
    ∃ F : Set (Set (Fin n) × Set P), External P F ∧ F.ncard = Fintype.card P - 1 := by
  classical
  obtain ⟨l, hl, hm, hc⟩ := exists_label P
  let g : P → Set (Fin n) × Set P := fun s => (tr p l n s, Set.Iic s)
  have hg : Function.Injective g := fun s t h => tr_inj hn hl hc hd hu (congrArg Prod.fst h)
  have hcard : (g '' {p}ᶜ).ncard = Fintype.card P - 1 := by
    rw [Set.ncard_image_of_injective _ hg, Set.ncard_compl, Set.ncard_singleton,
      Nat.card_eq_fintype_card]
  have hpos : 0 < Fintype.card P := Fintype.card_pos_iff.2 ⟨p⟩
  refine ⟨g '' {p}ᶜ, ⟨fun h => ?_, ⟨Set.Iic p, fun B _ => ?_⟩, ?_⟩, hcard⟩
  · have := card_le_of_copy h; omega
  · refine ⟨OrderEmbedding.ofMapLEIff (mp p l n B) (mp_le hm B), fun x => ?_⟩
    by_cases hx : x = p
    · left; subst hx; simp [mp]
    · right; exact ⟨x, hx, by simp [mp, g, hx]⟩
  · rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩ h
    rw [tr_inj hn hl hc hd hu h]

lemma lower (hn : Fintype.card P < n) {E : Type} [Finite E] (F : Set (Set (Fin n) × Set E))
    (h : External P F) : Fintype.card P - 1 ≤ F.ncard := by
  by_contra hlt
  push Not at hlt
  obtain ⟨A, hA⟩ := h.2.1
  have : ∃ B : Set (Fin n), (B, A) ∉ F := by
    by_contra hall
    push Not at hall
    have h1 : (Set.univ : Set (Set (Fin n))).ncard ≤ F.ncard := by
      rw [← Set.ncard_image_of_injective Set.univ (f := fun B : Set (Fin n) => (B, A))
        (fun a b h => congrArg Prod.fst h)]
      exact Set.ncard_le_ncard (by rintro _ ⟨B, -, rfl⟩; exact hall B) (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin] at h1
    have := Nat.lt_two_pow_self (n := n)
    omega
  obtain ⟨B, hB⟩ := this
  have h1 := card_le_of_copy (hA B hB)
  have h2 := Set.ncard_insert_le (B, A) F
  omega

lemma small (p : P) (n : ℕ) : ∃ F : Set (Set (Fin n) × Set Empty), External P F ∧ F.ncard ≤ 2 ^ n := by
  have hfin : ({F : Set (Set (Fin n) × Set Empty) | ¬ HasCopy P F}).Finite := Set.toFinite _
  obtain ⟨F, hF⟩ := hfin.exists_maximal ⟨∅, fun ⟨f, hf⟩ => hf p⟩
  refine ⟨F, ⟨hF.1, ⟨∅, fun B hB => ?_⟩, fun X _ Y _ h => Prod.ext h (Subsingleton.elim _ _)⟩, ?_⟩
  · by_contra hc
    exact hB (hF.2 hc (Set.subset_insert _ _) (Set.mem_insert _ _))
  · have h1 := Set.ncard_le_ncard (Set.subset_univ F) (Set.toFinite _)
    rw [Set.ncard_univ] at h1
    simpa [Nat.card_eq_fintype_card] using h1

end

end ExtSat

open ExtSat in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_10387_c2.main := by
  intro P _ _ p hd hu
  refine ⟨⟨2 ^ Fintype.card P, fun n => ?_⟩, fun n hn => ⟨?_, fun E _ F h => lower hn F h⟩⟩
  · rcases Nat.lt_or_ge (Fintype.card P) n with hn | hn
    · obtain ⟨F, h1, h2⟩ := construct hn hd hu
      refine ⟨P, inferInstance, F, h1, ?_⟩
      have := Nat.lt_two_pow_self (n := Fintype.card P)
      omega
    · obtain ⟨F, h1, h2⟩ := small p n
      exact ⟨Empty, inferInstance, F, h1, h2.trans (Nat.pow_le_pow_right (by norm_num) hn)⟩
  · obtain ⟨F, h1, h2⟩ := construct hn hd hu
    exact ⟨P, inferInstance, F, h1, h2⟩
