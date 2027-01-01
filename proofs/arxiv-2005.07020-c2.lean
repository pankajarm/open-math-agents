import OMAStatements.S_arxiv_2005_07020_c2
import Mathlib

namespace CoreAux

open OMA.S_arxiv_2005_07020_c2

lemma c_set (m : ℕ) : {v : Fin 2 → ℤ | ∑ i, v i = 0 ∧ twiceSize v = 2 * m} =
    (fun x : ℤ => ![x, -x]) '' {x : ℤ | 2 * x ^ 2 - x = m} := by
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_image, twiceSize, Fin.sum_univ_two]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : v 1 = -v 0 := by linarith
    rw [h3] at h2
    refine ⟨v 0, ?_, ?_⟩
    · push_cast at h2
      simp at h2
      linarith
    · ext i; fin_cases i <;> simp [h3]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by simp, ?_⟩
    simp
    linarith

lemma sc_set (m : ℕ) : {v : Fin 3 → ℤ | (∀ i, v i.rev = -v i) ∧ twiceSize v = 2 * m} =
    (fun x : ℤ => ![x, 0, -x]) '' {x : ℤ | 3 * x ^ 2 - 2 * x = m} := by
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_image, twiceSize, Fin.sum_univ_three]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : v 2 = -v 0 := h1 0
    have h4 : v 1 = -v 1 := h1 1
    have h5 : v 1 = 0 := by omega
    rw [h3, h5] at h2
    refine ⟨v 0, ?_, ?_⟩
    · push_cast at h2
      simp at h2
      linarith
    · ext i; fin_cases i <;> simp [h3, h5]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · intro i; fin_cases i <;> simp [Fin.rev]
    · simp
      linarith

lemma card_le_one {s : Set ℤ} (hs : ∀ x ∈ s, ∀ y ∈ s, x = y) (P : Prop) [Decidable P]
    (h : s.Nonempty ↔ P) : s.ncard = if P then 1 else 0 := by
  split_ifs with hP
  · obtain ⟨x, hx⟩ := h.2 hP
    rw [Set.ncard_eq_one]
    exact ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => hs y hy x hx⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty.1 (fun hn => hP (h.1 hn)), Set.ncard_empty]

lemma int_sq {a : ℕ} (h : ∃ y : ℤ, y ^ 2 = a) : IsSquare a := by
  obtain ⟨y, hy⟩ := h
  refine ⟨y.natAbs, ?_⟩
  zify
  rw [← abs_mul, abs_mul_self, ← hy]; ring

open Classical in
lemma c_eq (m : ℕ) : c 2 m = if IsSquare (8 * m + 1) then 1 else 0 := by
  rw [c, c_set, Set.ncard_image_of_injective _ (fun x y h => by simpa using congrFun h 0)]
  apply card_le_one
  · intro x hx y hy
    simp only [Set.mem_setOf_eq] at hx hy
    have : (x - y) * (2 * (x + y) - 1) = 0 := by linear_combination hx - hy
    rcases mul_eq_zero.1 this with h | h <;> omega
  · constructor
    · rintro ⟨x, hx⟩
      simp only [Set.mem_setOf_eq] at hx
      exact int_sq ⟨4 * x - 1, by push_cast; linear_combination 8 * hx⟩
    · rintro ⟨r, hr⟩
      zify at hr
      have h4 : (r : ℤ) % 4 = 0 ∨ (r : ℤ) % 4 = 1 ∨ (r : ℤ) % 4 = 2 ∨ (r : ℤ) % 4 = 3 := by omega
      obtain ⟨q, hq⟩ : ∃ q : ℤ, (r : ℤ) = 4 * q + r % 4 := ⟨r / 4, by omega⟩
      rcases h4 with h | h | h | h <;> rw [h] at hq <;> rw [hq] at hr
      · ring_nf at hr; omega
      · exact ⟨-q, by simp only [Set.mem_setOf_eq]; linarith⟩
      · ring_nf at hr; omega
      · exact ⟨q + 1, by simp only [Set.mem_setOf_eq]; linarith⟩

open Classical in
lemma sc_eq (m : ℕ) : sc 3 m = if IsSquare (3 * m + 1) then 1 else 0 := by
  rw [sc, sc_set, Set.ncard_image_of_injective _ (fun x y h => by simpa using congrFun h 0)]
  apply card_le_one
  · intro x hx y hy
    simp only [Set.mem_setOf_eq] at hx hy
    have : (x - y) * (3 * (x + y) - 2) = 0 := by linear_combination hx - hy
    rcases mul_eq_zero.1 this with h | h <;> omega
  · constructor
    · rintro ⟨x, hx⟩
      simp only [Set.mem_setOf_eq] at hx
      exact int_sq ⟨3 * x - 1, by push_cast; linear_combination 3 * hx⟩
    · rintro ⟨r, hr⟩
      zify at hr
      have h4 : (r : ℤ) % 3 = 0 ∨ (r : ℤ) % 3 = 1 ∨ (r : ℤ) % 3 = 2 := by omega
      obtain ⟨q, hq⟩ : ∃ q : ℤ, (r : ℤ) = 3 * q + r % 3 := ⟨r / 3, by omega⟩
      rcases h4 with h | h | h <;> rw [h] at hq <;> rw [hq] at hr
      · ring_nf at hr; omega
      · exact ⟨-q, by simp only [Set.mem_setOf_eq]; linarith⟩
      · exact ⟨q + 1, by simp only [Set.mem_setOf_eq]; linarith⟩

lemma sq_mul_iff (v a : ℕ) (hv : 0 < v) : IsSquare (v ^ 2 * a) ↔ IsSquare a := by
  constructor
  · rintro ⟨w, hw⟩
    have hd : v ^ 2 ∣ w ^ 2 := ⟨a, by rw [hw]; ring⟩
    obtain ⟨q, rfl⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).1 hd
    refine ⟨q, Nat.eq_of_mul_eq_mul_left (pow_pos hv 2) ?_⟩
    rw [hw]; ring
  · rintro ⟨w, rfl⟩
    exact ⟨v * w, by ring⟩

lemma gen (u v m k : ℕ) (hu : 0 < u) (hv : 0 < v)
    (h : v ^ 2 * (8 * m + 1) = u ^ 2 * (3 * k + 1)) : c 2 m = sc 3 k := by
  classical
  have e : IsSquare (8 * m + 1) ↔ IsSquare (3 * k + 1) := by
    rw [← sq_mul_iff v _ hv, h, sq_mul_iff u _ hu]
  rw [c_eq, sc_eq]
  simp only [e]

end CoreAux

open CoreAux in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07020_c2.main := by
  have h1 : ∀ n : ℕ, OMA.S_arxiv_2005_07020_c2.c 2 (3 * n) = OMA.S_arxiv_2005_07020_c2.sc 3 (8 * n) :=
    fun n => gen 1 1 _ _ one_pos one_pos (by ring)
  refine ⟨h1, ?_, gen⟩
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 6 * k ^ 2 + k) ?_ ?_
  · intro a b hab
    have hm : StrictMono (fun k : ℕ => 6 * k ^ 2 + k) := by
      intro x y hxy
      have := Nat.pow_le_pow_left hxy.le 2
      change 6 * x ^ 2 + x < 6 * y ^ 2 + y
      omega
    exact hm.injective hab
  · intro k
    have h2 : OMA.S_arxiv_2005_07020_c2.c 2 (3 * (6 * k ^ 2 + k)) = 1 := by
      rw [c_eq, if_pos]
      exact ⟨12 * k + 1, by ring⟩
    exact ⟨h2, (h1 _) ▸ h2⟩
