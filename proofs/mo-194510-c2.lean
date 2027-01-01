import OMAStatements.S_mo_194510_c2
import Mathlib

open OMA.S_mo_194510_c2 Finset

namespace W3aMo194510

/-- Inversions of `σ` among the letters `0, …, n+1`. -/
def invSet (n : ℕ) (σ : Equiv.Perm ℕ) : Finset (ℕ × ℕ) :=
  (range (n + 2) ×ˢ range (n + 2)).filter (fun p => p.1 < p.2 ∧ σ p.2 < σ p.1)

theorem swap_rev {i x y : ℕ} (hxy : x < y)
    (h : Equiv.swap i (i + 1) y < Equiv.swap i (i + 1) x) : x = i ∧ y = i + 1 := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at h
  split_ifs at h <;> omega

theorem step (n i : ℕ) (σ : Equiv.Perm ℕ) :
    (invSet n (simple i * σ)).card ≤ (invSet n σ).card + 1 := by
  refine le_trans (card_le_card (t := insert (σ⁻¹ i, σ⁻¹ (i + 1)) (invSet n σ)) ?_)
    (card_insert_le _ _)
  intro p hp
  rw [invSet, mem_filter] at hp
  simp only [Equiv.Perm.mul_apply, simple] at hp
  obtain ⟨hw, hlt, hs⟩ := hp
  by_cases h : σ p.2 < σ p.1
  · exact mem_insert_of_mem (by simp only [invSet, mem_filter]; exact ⟨hw, hlt, h⟩)
  · have hne : σ p.1 ≠ σ p.2 := fun e => by
      have := σ.injective e
      omega
    have h2 : σ p.1 < σ p.2 := by omega
    obtain ⟨e1, e2⟩ := swap_rev h2 hs
    have : p = (σ⁻¹ i, σ⁻¹ (i + 1)) := by
      ext
      · exact Equiv.Perm.eq_inv_iff_eq.mpr e1
      · exact Equiv.Perm.eq_inv_iff_eq.mpr e2
    rw [this]
    exact mem_insert_self _ _

theorem inv_le (n : ℕ) : ∀ w : List ℕ, (invSet n (evaluate w)).card ≤ w.length
  | [] => by
    have : invSet n (evaluate []) = ∅ := by
      rw [invSet, filter_eq_empty_iff]
      intro p _ hp
      simp only [evaluate, List.map_nil, List.prod_nil, Equiv.Perm.one_apply] at hp
      omega
    rw [this]
    simp
  | i :: w => by
    have e : evaluate (i :: w) = simple i * evaluate w := by
      simp [evaluate]
    rw [e, List.length_cons]
    exact le_trans (step n i _) (Nat.add_le_add_right (inv_le n w) 1)

theorem inv_swap (n : ℕ) : 2 * n + 1 ≤ (invSet n (Equiv.swap 0 (n + 1))).card := by
  let A := (Icc 1 (n + 1)).image (fun b => ((0 : ℕ), b))
  let B := (Icc 1 n).image (fun a => (a, n + 1))
  have hA : A.card = n + 1 := by
    rw [card_image_of_injective _ (fun x y h => by simpa using h)]
    simp
  have hB : B.card = n := by
    rw [card_image_of_injective _ (fun x y h => by simpa using h)]
    simp
  have hd : Disjoint A B := by
    rw [disjoint_left]
    intro p hpA hpB
    simp only [A, B, mem_image, mem_Icc] at hpA hpB
    obtain ⟨b, -, rfl⟩ := hpA
    obtain ⟨a, ha, h⟩ := hpB
    have h1 := congrArg Prod.fst h
    simp only at h1
    subst h1
    exact absurd ha.1 (by decide)
  have hsub : A ∪ B ⊆ invSet n (Equiv.swap 0 (n + 1)) := by
    intro p hp
    rw [mem_union] at hp
    simp only [invSet, mem_filter, mem_product, mem_range]
    rcases hp with hp | hp
    · simp only [A, mem_image, mem_Icc] at hp
      obtain ⟨b, hb, rfl⟩ := hp
      simp only
      rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
      split_ifs <;> omega
    · simp only [B, mem_image, mem_Icc] at hp
      obtain ⟨a, ha, rfl⟩ := hp
      simp only
      rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
      split_ifs <;> first | omega | contradiction
  have := card_le_card hsub
  rw [card_union_of_disjoint hd, hA, hB] at this
  omega

theorem eval_word : ∀ n : ℕ, evaluate (word n) = Equiv.swap 0 (n + 1)
  | 0 => by simp [evaluate, word, simple]
  | n + 1 => by
    have e : evaluate (word (n + 1)) = simple (n + 1) * (evaluate (word n) * simple (n + 1)) := by
      simp [evaluate, word]
    rw [e, eval_word n, ← mul_assoc, simple,
      Equiv.mul_swap_eq_swap_mul (Equiv.swap (n + 1) (n + 1 + 1)) 0 (n + 1),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), Equiv.swap_apply_left, mul_assoc,
      Equiv.swap_mul_self, mul_one]

theorem word_le : ∀ n : ℕ, ∀ i ∈ word n, i ≤ n
  | 0 => by simp [word]
  | n + 1 => by
    intro i hi
    simp only [word, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h
    · omega
    · have := word_le n i h
      omega
    · omega

theorem word_len : ∀ n : ℕ, (word n).length = 2 * n + 1
  | 0 => rfl
  | n + 1 => by
    simp only [word, List.length_cons, List.length_append, List.length_nil, word_len n]
    omega

theorem count_zero : ∀ n : ℕ, (word n).count 0 = 1
  | 0 => rfl
  | n + 1 => by
    simp only [word, List.count_cons, List.count_append, count_zero n]
    simp

theorem count_top (n : ℕ) : (word (n + 1)).count (n + 1) = 2 := by
  have h0 : (word n).count (n + 1) = 0 := by
    rw [List.count_eq_zero]
    intro h
    have := word_le n _ h
    omega
  simp only [word, List.count_cons, List.count_append, h0]
  simp

end W3aMo194510

theorem OMA.solution : type_of% @OMA.S_mo_194510_c2.main := by
  intro n
  refine ⟨W3aMo194510.word_le n, W3aMo194510.eval_word n, W3aMo194510.word_len n, ?_, ?_⟩
  · intro w hw
    have h1 := W3aMo194510.inv_le n w
    rw [hw] at h1
    exact le_trans (W3aMo194510.inv_swap n) h1
  · intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨W3aMo194510.count_zero _, W3aMo194510.count_top m⟩
