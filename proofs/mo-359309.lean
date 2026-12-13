import OMAStatements.S_mo_359309
import Mathlib
-- Credit: @pankajarm

namespace OMA.X199w3B

theorem two_ne {F : Type} [Field F] [Fintype F] (h : Odd (Fintype.card F)) : (2 : F) ≠ 0 := by
  apply Ring.two_ne_zero
  intro h2
  rw [FiniteField.even_card_iff_char_two] at h2
  rw [Nat.odd_iff] at h
  omega

theorem fiber {F : Type} [Field F] [Fintype F] [DecidableEq F] (h : Odd (Fintype.card F))
    (a : F) (ha : a ≠ 0) :
    ((Finset.univ.erase (0 : F)).filter (fun c => c ^ 2 = a ^ 2)).card = 2 := by
  have hne : a ≠ -a := by
    intro h'
    have : (2 : F) * a = 0 := by rw [two_mul]; nth_rewrite 1 [h']; ring
    rcases mul_eq_zero.mp this with h1 | h1
    · exact two_ne h h1
    · exact ha h1
  have : (Finset.univ.erase (0 : F)).filter (fun c => c ^ 2 = a ^ 2) = {a, -a} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_insert, Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg]
    constructor
    · rintro ⟨_, h2⟩; exact h2
    · rintro (h2 | h2)
      · exact ⟨h2 ▸ ha, Or.inl h2⟩
      · exact ⟨by rw [h2]; exact neg_ne_zero.mpr ha, Or.inr h2⟩
  rw [this, Finset.card_pair hne]

theorem img {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    (Finset.univ.erase (0 : F)).image (fun x : F => x ^ 2) =
      ((Finset.univ : Finset F).image (fun x : F => x ^ 2)).erase 0 := by
  ext b
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨pow_ne_zero 2 ha, a, rfl⟩
  · rintro ⟨hb, a, rfl⟩
    exact ⟨a, fun h0 => hb (by rw [h0]; ring), rfl⟩

theorem nonzero_count {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (h : Odd (Fintype.card F)) :
    Fintype.card F - 1 = 2 * (((Finset.univ : Finset F).image (fun x : F => x ^ 2)).erase 0).card := by
  have h1 := Finset.card_eq_sum_card_image (fun x : F => x ^ 2) (Finset.univ.erase (0 : F))
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h1
  rw [h1, img.symm, mul_comm]
  rw [Finset.sum_const_nat]
  intro b hb
  rw [img] at hb
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and] at hb
  obtain ⟨hb0, a, rfl⟩ := hb
  exact fiber h a (fun h0 => hb0 (by rw [h0]; ring))

theorem p1 {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    (Finset.univ.image (Option.map (fun x : F => x ^ 2))) =
      Finset.cons none (((Finset.univ : Finset F).image (fun x : F => x ^ 2)).map
        Function.Embedding.some) (by simp) := by
  ext o
  cases o with
  | none => simp
  | some b =>
    simp only [Finset.mem_cons, reduceCtorEq, false_or, Finset.mem_map, Finset.mem_image,
      Finset.mem_univ, true_and, Function.Embedding.some_apply, Option.some.injEq]
    constructor
    · rintro ⟨o, ho⟩
      cases o with
      | none => simp at ho
      | some a => exact ⟨a ^ 2, ⟨a, rfl⟩, by simpa using ho⟩
    · rintro ⟨c, ⟨a, rfl⟩, rfl⟩
      exact ⟨some a, rfl⟩

end OMA.X199w3B

theorem OMA.solution : type_of% @OMA.S_mo_359309.main := by
  intro F _ _ _ h
  intro squaresF squaresP1
  have h1 := OMA.X199w3B.nonzero_count h
  have hmem : (0 : F) ∈ squaresF := by
    simp only [squaresF, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨0, by ring⟩
  have h2 : squaresF.card = (squaresF.erase 0).card + 1 :=
    (Finset.card_erase_add_one hmem).symm
  have h3 : squaresP1.card = squaresF.card + 1 := by
    simp only [squaresP1, OMA.X199w3B.p1, Finset.card_cons, Finset.card_map]
    rfl
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  change Fintype.card F - 1 = 2 * (squaresF.erase 0).card at h1
  refine ⟨by omega, by omega, by omega⟩
