import OMAStatements.S_mo_360747
import Mathlib

namespace OMA.W215_360747

open OMA.S_mo_360747

theorem bit_cases (x : Bool) : bit x = 0 ∨ bit x = 1 := by
  cases x <;> simp [bit]

theorem sum_one {L R : Type*} [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (w : L × R → ℝ) (b : L × R → Bool) :
    (∑ e ∈ E, w e * bit (b e)) = ∑ e ∈ E.filter (fun e => b e = true), w e := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  cases b e <;> simp [bit]

theorem sum_two {L R : Type*} [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (p : L × R → L × R → ℝ) (b : L × R → Bool)
    (y : (L × R) → (L × R) → ℝ)
    (hy : ∀ e ∈ E, ∀ f ∈ E.erase e, y e f = bit (b e) * bit (b f)) :
    (∑ e ∈ E, ∑ f ∈ E.erase e, p e f * y e f) =
      ∑ e ∈ E.filter (fun e => b e = true),
        ∑ f ∈ (E.filter (fun e => b e = true)).erase e, p e f := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [← Finset.filter_erase, Finset.sum_filter]
  split_ifs with hbe
  · refine Finset.sum_congr rfl (fun f hf => ?_)
    rw [hy e he f hf, hbe]
    cases b f <;> simp [bit]
  · refine Finset.sum_eq_zero (fun f hf => ?_)
    rw [hy e he f hf]
    simp at hbe
    simp [bit, hbe]

end OMA.W215_360747

open OMA.S_mo_360747 OMA.W215_360747 in
theorem OMA.solution : type_of% @OMA.S_mo_360747.main := by
  intro L R _ _ E w p b v
  dsimp only
  have hmatch : (∀ e ∈ E.filter (fun e => b e = true), ∀ f ∈ E.filter (fun e => b e = true),
      e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2) ↔
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → bit (b e) + bit (b f) ≤ 1) := by
    constructor
    · intro h e he f hf hef hs
      by_cases hbe : b e = true
      · by_cases hbf : b f = true
        · have := h e (Finset.mem_filter.mpr ⟨he, hbe⟩) f (Finset.mem_filter.mpr ⟨hf, hbf⟩) hef
          rcases hs with hs | hs
          · exact absurd hs this.1
          · exact absurd hs this.2
        · simp at hbf
          simp [bit, hbe, hbf]
      · simp at hbe
        cases b f <;> simp [bit, hbe]
    · intro h e he f hf hef
      rw [Finset.mem_filter] at he hf
      by_contra hs
      rw [not_and_or, not_not, not_not] at hs
      have := h e he.1 f hf.1 hef hs
      simp [bit, he.2, hf.2] at this
      norm_num at this
  constructor
  · rintro ⟨hM, hv⟩
    refine ⟨hmatch.mp hM, fun e f => bit (b e) * bit (b f), fun e _ f _ => ?_, ?_⟩
    · cases hbe : b e <;> cases hbf : b f <;> simp [bit, hbe, hbf]
    · rw [sum_one, sum_two E p b _ (fun _ _ _ _ => rfl), hv]
  · rintro ⟨hM, y, hy, hv⟩
    refine ⟨hmatch.mpr hM, ?_⟩
    have hy' : ∀ e ∈ E, ∀ f ∈ E.erase e, y e f = bit (b e) * bit (b f) := by
      intro e he f hf
      obtain ⟨a1, a2, a3, a4⟩ := hy e he f hf
      cases hbe : b e <;> cases hbf : b f <;> simp [bit, hbe, hbf] at a1 a2 a3 a4 ⊢ <;> linarith
    rw [hv, sum_one, sum_two E p b y hy']
