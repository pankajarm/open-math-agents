import OMAStatements.S_arxiv_2103_01040_c2
import Mathlib

namespace W24f
open OMA.S_arxiv_2103_01040_c2

variable {n : ℕ} {T : Finset (Fin n)} {b : Fin n → Bool}

lemma diff_sub {x y : Fin n → Bool} (hx : x ∈ subcube T b) (hy : y ∈ subcube T b) :
    (Finset.univ.filter fun i => x i ≠ y i) ⊆ T := by
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  by_contra hT
  exact hi ((hx i hT).trans (hy i hT).symm)

lemma ham_le {x y : Fin n → Bool} (hx : x ∈ subcube T b) (hy : y ∈ subcube T b) : hamming x y ≤ T.card :=
  Finset.card_le_card (diff_sub hx hy)

lemma ham_eq_iff {x y : Fin n → Bool} (hx : x ∈ subcube T b) (hy : y ∈ subcube T b) :
    hamming x y = T.card ↔ y = flipOn T x := by
  constructor
  · intro h
    have heq := Finset.eq_of_subset_of_card_le (diff_sub hx hy) (le_of_eq h.symm)
    funext i
    unfold flipOn
    by_cases hi : i ∈ T
    · rw [if_pos hi]
      rw [← heq] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hxi : x i <;> cases hyi : y i <;> simp_all
    · rw [if_neg hi]
      exact (hy i hi).trans (hx i hi).symm
  · rintro rfl
    unfold hamming
    rw [show (Finset.univ.filter fun i => x i ≠ flipOn T x i) = T from ?_]
    ext i
    by_cases hi : i ∈ T <;> cases hxi : x i <;> simp [flipOn, hi]

theorem vr_iff (T : Finset (Fin n)) (b : Fin n → Bool) (S : Finset (Fin n → Bool)) (hT : 0 < T.card)
    (hS : ↑S ⊆ subcube T b) : IsVRSimplex (T.card - 1) S ↔ ∀ x ∈ S, flipOn T x ∉ S := by
  constructor
  · intro h x hx hfx
    have h1 := h x hx _ hfx
    have h2 := (ham_eq_iff (hS hx) (hS hfx)).2 rfl
    omega
  · intro h x hx y hy
    have h1 := ham_le (hS hx) (hS hy)
    have h2 : hamming x y ≠ T.card := fun he => h x hx (((ham_eq_iff (hS hx) (hS hy)).1 he) ▸ hy)
    omega

end W24f

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_01040_c2.main :=
  fun _ T b S hT hS => W24f.vr_iff T b S hT hS
