import OMAStatements.S_mo_468945_c2
import Mathlib

namespace SliceLB468945

open OMA.S_mo_468945_c2

lemma mem_sym {n : ℕ} {x : ℤ} : x ∈ symIcc n ↔ -(n : ℤ) ≤ x ∧ x ≤ n := by
  simp [symIcc]

lemma diff (n : ℕ) (b : ℤ → ℤ → ℂ) (j k l : ℤ) (hj : j ∈ symIcc n) (hl : l ∈ symIcc n)
    (a a' : ℤ → ℤ → ℤ → ℂ)
    (h : ∀ j' k' l', (j', k', l') ≠ (j, k, l) → a' j' k' l' = a j' k' l') :
    coeffC a' b n j k 0 - coeffC a b n j k 0 = (a' j k l - a j k l) * b 0 (-l) := by
  have hd : ∀ j₁ l₁, a' j₁ k l₁ - a j₁ k l₁ =
      if j₁ = j ∧ l₁ = l then a' j k l - a j k l else 0 := by
    intro j₁ l₁
    split_ifs with hh
    · rw [hh.1, hh.2]
    · rw [h j₁ k l₁ (by intro e; simp only [Prod.mk.injEq] at e; exact hh ⟨e.1, e.2.2⟩), sub_self]
  have e : coeffC a' b n j k 0 - coeffC a b n j k 0 =
      ∑ j₁ ∈ symIcc n, ∑ j₂ ∈ symIcc n, ∑ l₁ ∈ symIcc n, ∑ l₂ ∈ symIcc n,
        if j₁ + j₂ = j ∧ l₁ + l₂ = 0 then
          (if j₁ = j ∧ l₁ = l then a' j k l - a j k l else 0) * b j₂ l₂ else 0 := by
    unfold coeffC
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ =>
      Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => ?_
    rw [← hd]
    split_ifs <;> ring
  have h0 : (0 : ℤ) ∈ symIcc n := by rw [mem_sym]; omega
  have hml : -l ∈ symIcc n := by rw [mem_sym] at hl ⊢; omega
  rw [e, Finset.sum_eq_single j, Finset.sum_eq_single 0, Finset.sum_eq_single l,
    Finset.sum_eq_single (-l)]
  · simp
  · intro l₂ _ hne
    rw [if_neg]
    rintro ⟨_, h2⟩
    exact hne (by omega)
  · intro hh; exact absurd hml hh
  · intro l₁ _ hne
    refine Finset.sum_eq_zero fun l₂ _ => ?_
    simp [hne]
  · intro hh; exact absurd hl hh
  · intro j₂ _ hne
    refine Finset.sum_eq_zero fun l₁ _ => Finset.sum_eq_zero fun l₂ _ => ?_
    rw [if_neg]
    rintro ⟨h1, _⟩
    exact hne (by omega)
  · intro hh; exact absurd h0 hh
  · intro j₁ _ hne
    refine Finset.sum_eq_zero fun j₂ _ => Finset.sum_eq_zero fun l₁ _ =>
      Finset.sum_eq_zero fun l₂ _ => ?_
    simp [hne]
  · intro hh; exact absurd hj hh

end SliceLB468945

open OMA.S_mo_468945_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_468945_c2.main := by
  intro n b hb
  refine ⟨fun j hj k l hl a a' h => ?_, ?_⟩
  · have hd := SliceLB468945.diff n b j k l hj hl a a' h
    refine ⟨hd, fun hne heq => ?_⟩
    have hml : -l ∈ symIcc n := by rw [SliceLB468945.mem_sym] at hl ⊢; omega
    rw [heq, sub_self] at hd
    exact mul_ne_zero (sub_ne_zero.mpr hne) (hb _ hml) hd.symm
  · rw [Finset.card_product, Finset.card_product]
    have : (symIcc n).card = 2 * n + 1 := by
      simp only [symIcc, Int.card_Icc]
      omega
    rw [this]; ring
