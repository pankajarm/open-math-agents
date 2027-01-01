import OMAStatements.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem_c2
import Mathlib

namespace WPrk
open OMA.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem_c2 Finset Filter Topology

lemma apf_mono {k : ℕ} {A B : Finset ℕ} (h : APFree k B) (hAB : A ⊆ B) : APFree k A :=
  fun a d hd hA => h a d hd (fun i hi => hAB (hA i hi))

lemma le_r {k N : ℕ} {A : Finset ℕ} (hA : A ⊆ range N) (hf : APFree k A) : A.card ≤ r k N := by
  classical
  simp only [r]
  apply Finset.le_sup (f := Finset.card)
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hA, hf⟩

lemma r_le {k N b : ℕ} (h : ∀ A ⊆ range N, APFree k A → A.card ≤ b) : r k N ≤ b := by
  classical
  simp only [r]
  apply Finset.sup_le
  intro A hA
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  exact h A hA.1 hA.2

lemma subadd (k m n : ℕ) : r k (m + n) ≤ r k m + r k n := by
  classical
  apply r_le
  intro A hA hf
  set A1 := A.filter (· < m)
  set A2 := (A.filter (fun x => ¬ x < m)).image (· - m)
  have h1 : A1.card ≤ r k m := le_r (by
      intro x hx
      simp only [A1, mem_filter] at hx
      exact mem_range.2 hx.2) (apf_mono hf (filter_subset _ _))
  have h2 : A2.card ≤ r k n := by
    apply le_r
    · intro x hx
      simp only [A2, mem_image, mem_filter] at hx
      obtain ⟨y, ⟨hy, hy2⟩, rfl⟩ := hx
      have := mem_range.1 (hA hy)
      exact mem_range.2 (by omega)
    · intro a d hd hall
      apply hf (a + m) d hd
      intro i hi
      obtain ⟨y, hy, hye⟩ := mem_image.1 (hall i hi)
      simp only [mem_filter] at hy
      have : y = a + m + i * d := by omega
      rw [← this]
      exact hy.1
  have h3 : A2.card = (A.filter (fun x => ¬ x < m)).card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
    simp only at hxy
    omega
  have h4 := card_filter_add_card_filter_not (s := A) (fun x => x < m)
  have h5 : A1.card = (A.filter (· < m)).card := rfl
  omega

lemma r_self (k : ℕ) (hk : 2 ≤ k) : r k k = k - 1 := by
  apply le_antisymm
  · apply r_le
    intro A hA hf
    by_contra hc
    have : A = range k := eq_of_subset_of_card_le hA (by rw [card_range]; omega)
    apply hf 0 1 one_pos
    intro i hi
    rw [this]
    simpa using hi
  · have := le_r (k := k) (N := k) (A := range (k - 1)) (by
      intro x hx; simp at hx ⊢; omega) (by
      intro a d hd hall
      have := mem_range.1 (hall (k - 1) (by omega))
      have : k - 1 ≤ (k - 1) * d := Nat.le_mul_of_pos_right _ hd
      omega)
    simpa using this

end WPrk

open WPrk OMA.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem_c2 in
theorem OMA.solution : type_of% @OMA.S_wp_determine_growth_rate_of_rk_n_see_szemeredi_s_theorem_c2.main := by
  intro k hk
  have hs : Subadditive (fun N => (r k N : ℝ)) := by
    intro m n
    show (r k (m + n) : ℝ) ≤ r k m + r k n
    exact_mod_cast subadd k m n
  have hb : BddBelow (Set.range fun N : ℕ => (r k N : ℝ) / N) :=
    ⟨0, by rintro _ ⟨N, rfl⟩; positivity⟩
  refine ⟨fun m n => subadd k m n, r_self k hk, hs.lim, ?_, ?_, hs.tendsto_lim hb⟩
  · exact ge_of_tendsto' (hs.tendsto_lim hb) (fun N => by positivity)
  · have := hs.lim_le_div hb (n := k) (by omega)
    rw [r_self k hk, Nat.cast_sub (by omega)] at this
    simpa using this
