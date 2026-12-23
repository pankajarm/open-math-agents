import OMAStatements.S_mse_2861089
import Mathlib
-- Credit: @pankajarm

open OMA.S_mse_2861089

theorem x143w2_mono_insert {V : Type} [DecidableEq V] (colour : V → V → Bool)
    (hsym : ∀ x y, colour x y = colour y x) (c : Bool) (x : V) (t : Finset V)
    (ht : monochromatic colour c t) (hx : ∀ y ∈ t, colour x y = c) :
    monochromatic colour c (insert x t) := by
  intro u hu v hv huv
  rw [Finset.mem_insert] at hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact absurd rfl huv
  · exact hx v hv
  · rw [hsym]; exact hx u hu
  · exact ht u hu v hv huv

theorem x143w2_single {V : Type} [DecidableEq V] (colour : V → V → Bool) (c : Bool)
    (s : Finset V) (hs : 1 ≤ s.card) : ∃ t ⊆ s, 1 ≤ t.card ∧ monochromatic colour c t := by
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hs
  refine ⟨{x}, by simpa using hx, by simp, ?_⟩
  intro u hu v hv huv
  rw [Finset.mem_singleton] at hu hv
  exact absurd (hu.trans hv.symm) huv

theorem x143w2_ramsey {V : Type} [DecidableEq V] (colour : V → V → Bool)
    (hsym : ∀ x y, colour x y = colour y x) :
    ∀ a b : ℕ, ∀ s : Finset V, (a+b).choose a ≤ s.card →
      (∃ t ⊆ s, a+1 ≤ t.card ∧ monochromatic colour true t) ∨
      (∃ t ⊆ s, b+1 ≤ t.card ∧ monochromatic colour false t) := by
  intro a
  induction a with
  | zero =>
    intro b s hs
    left
    simpa using x143w2_single colour true s (by simpa using hs)
  | succ a iha =>
    intro b
    induction b with
    | zero =>
      intro s hs
      right
      simpa using x143w2_single colour false s (by simpa using hs)
    | succ b ihb =>
      intro s hs
      have hc : (a + 1 + (b + 1)).choose (a + 1) =
          (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
        rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by ring, Nat.choose_succ_succ,
          show a + (b + 1) = a + b + 1 by ring, show a + 1 + b = a + b + 1 by ring]
      rw [hc] at hs
      have hpos : 0 < (a + (b + 1)).choose a := Nat.choose_pos (by omega)
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
      set R := (s.erase x).filter (fun y => colour x y = true) with hR
      set B := (s.erase x).filter (fun y => ¬ colour x y = true) with hB
      have hcard : R.card + B.card = s.card - 1 := by
        rw [hR, hB, Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hx]
      have hRs : R ⊆ s := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hBs : B ⊆ s := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hxR : x ∉ R := by simp [hR]
      have hxB : x ∉ B := by simp [hB]
      by_cases h1 : (a + (b + 1)).choose a ≤ R.card
      · rcases iha (b + 1) R h1 with ⟨t, ht, htc, htm⟩ | ⟨t, ht, htc, htm⟩
        · left
          refine ⟨insert x t, Finset.insert_subset hx (ht.trans hRs), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem (fun h => hxR (ht h))]; omega
          · apply x143w2_mono_insert colour hsym true x t htm
            intro y hy
            have := ht hy
            simp only [hR, Finset.mem_filter] at this
            exact this.2
        · right; exact ⟨t, ht.trans hRs, htc, htm⟩
      · have h2 : (a + 1 + b).choose (a + 1) ≤ B.card := by omega
        rcases ihb B h2 with ⟨t, ht, htc, htm⟩ | ⟨t, ht, htc, htm⟩
        · left; exact ⟨t, ht.trans hBs, htc, htm⟩
        · right
          refine ⟨insert x t, Finset.insert_subset hx (ht.trans hBs), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem (fun h => hxB (ht h))]; omega
          · apply x143w2_mono_insert colour hsym false x t htm
            intro y hy
            have := ht hy
            simp only [hB, Finset.mem_filter] at this
            simpa using this.2

theorem OMA.solution : type_of% @OMA.S_mse_2861089.main := by
  intro V _ colour hsym
  refine ⟨x143w2_ramsey colour hsym, ?_⟩
  intro n s hs
  have hle : (n + n).choose n ≤ 4 ^ n := by
    calc (n + n).choose n ≤ 2 ^ (n + n) := Nat.choose_le_two_pow _ _
      _ = 4 ^ n := by rw [← two_mul, pow_mul]; norm_num
  rcases x143w2_ramsey colour hsym n n s (hle.trans hs) with ⟨t, ht, h1, h2⟩ | ⟨t, ht, h1, h2⟩
  · exact ⟨true, t, ht, h1, h2⟩
  · exact ⟨false, t, ht, h1, h2⟩
