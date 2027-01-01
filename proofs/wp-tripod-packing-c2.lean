import OMAStatements.S_wp_tripod_packing_c2
import Mathlib

namespace V3tripod
open OMA.S_wp_tripod_packing_c2

theorem third (k l : Fin 3) : ∃ m : Fin 3, m ≠ k ∧ m ≠ l := by
  fin_cases k <;> fin_cases l <;> first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ |
    exact ⟨2, by decide, by decide⟩

theorem diag_disjoint {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    Disjoint (tripodCells (fun _ : Fin 3 => i)) (tripodCells (fun _ : Fin 3 => j)) := by
  rw [Set.disjoint_left]
  rintro c ⟨k, -, hk⟩ ⟨l, -, hl⟩
  obtain ⟨m, hmk, hml⟩ := third k l
  have h1 := hk m hmk
  have h2 := hl m hml
  exact hij (Fin.ext (h1.symm.trans h2))

theorem lower (n : ℕ) : IsPackingSize n n := by
  refine ⟨Finset.univ.image (fun i : Fin n => fun _ : Fin 3 => i), ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · simp
    · intro i j h
      exact congrFun h 0
  · intro a ha b hb hab
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    apply diag_disjoint
    intro h; exact hab (by rw [h])

theorem meet {n : ℕ} (a b : Fin 3 → Fin n) (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 ≤ b 2) :
    ¬ Disjoint (tripodCells a) (tripodCells b) := by
  rw [Set.not_disjoint_iff]
  refine ⟨fun k => (b k).val, ⟨2, h2, ?_⟩, ⟨2, le_rfl, fun _ _ => rfl⟩⟩
  intro o ho
  fin_cases o
  · simp [h0]
  · simp [h1]
  · exact absurd rfl ho

theorem upper (n size : ℕ) (h : IsPackingSize n size) : size ≤ n ^ 2 := by
  obtain ⟨S, rfl, hS⟩ := h
  have : S.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := by
    apply Finset.card_le_card_of_injOn (fun a => (a 0, a 1))
    · intro a _; simp
    · intro a ha b hb hab
      simp only [Prod.mk.injEq] at hab
      by_contra hne
      rcases le_total (a 2) (b 2) with h2 | h2
      · exact meet a b hab.1 hab.2 h2 (hS ha hb hne)
      · exact meet b a hab.1.symm hab.2.symm h2 (hS hb ha (Ne.symm hne))
  simpa [sq] using this

end V3tripod

theorem OMA.solution : type_of% @OMA.S_wp_tripod_packing_c2.main :=
  fun n _ => ⟨V3tripod.lower n, V3tripod.upper n⟩
