import OMAStatements.S_mo_423396_c2
import Mathlib

namespace P423396

open OMA.S_mo_423396_c2

lemma T_eq (g : Matrix (Fin 2) (Fin 2) ℤ) :
    T g = !![g 1 1, g 0 0 * g 1 1 - g 0 1 * g 1 0; 1, g 0 0] := by
  have e1 : (0 : Fin 4) - 1 = 3 := by decide
  have e2 : (2 : Fin 4) - 1 = 1 := by decide
  have e3 : (3 : Fin 4) - 1 = 2 := by decide
  have n0 : (Fin.natAdd 2 (0 : Fin 2) : Fin 4) = 2 := by decide
  have n1 : (Fin.natAdd 2 (1 : Fin 2) : Fin 4) = 3 := by decide
  have c0 : (Fin.castLE (by omega) (0 : Fin 2) : Fin 4) = 0 := by decide
  have c1 : (Fin.castLE (by omega) (1 : Fin 2) : Fin 4) = 1 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T, E, twist, F, Matrix.det_fin_two, e1, e2, e3, n0, n1, c0, c1]
  ring

lemma tnn_iff (g : Matrix (Fin 2) (Fin 2) ℤ) :
    IsTNN g ↔ (0 ≤ g 0 0 ∧ 0 ≤ g 0 1 ∧ 0 ≤ g 1 0 ∧ 0 ≤ g 1 1) ∧ g 0 1 * g 1 0 ≤ g 0 0 * g 1 1 := by
  constructor
  · intro h
    have h1 : ∀ i j : Fin 2, 0 ≤ g i j := by
      intro i j
      have : 0 ≤ (g.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).det := h 1 (OrderEmbedding.ofStrictMono (fun _ => i) (fun a b hab => by omega))
        (OrderEmbedding.ofStrictMono (fun _ => j) (fun a b hab => by omega))
      simpa [Matrix.det_fin_one] using this
    refine ⟨⟨h1 _ _, h1 _ _, h1 _ _, h1 _ _⟩, ?_⟩
    have := h 2 (RelEmbedding.refl _) (RelEmbedding.refl _)
    simpa [Matrix.det_fin_two] using this
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩ l I J
    have hl : l ≤ 2 := by simpa using Fintype.card_le_of_injective I I.injective
    have h0 : ∀ i j : Fin 2, 0 ≤ g i j := by
      intro i j; fin_cases i <;> fin_cases j <;> simpa
    interval_cases l
    · simp
    · simpa [Matrix.det_fin_one] using h0 _ _
    · have hid : ∀ K : Fin 2 ↪o Fin 2, K 0 = 0 ∧ K 1 = 1 := by
        intro K
        have : K 0 < K 1 := K.strictMono (by decide)
        omega
      simp [Matrix.det_fin_two, hid I, hid J]
      exact h5

lemma it00 (n x z : ℕ) (q : Tab) :
    (step 0 0)^[n] (⟨x, 0, z⟩, q) = (⟨x + n, 0, z⟩, ⟨q.ones + n, q.twos, q.low⟩) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [step, Tab.insert, add_assoc]

lemma it01 (n : ℕ) (p q : Tab) :
    (step 0 1)^[n] (p, q) = (⟨p.ones, p.twos + n, p.low⟩, ⟨q.ones + n, q.twos, q.low⟩) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [step, Tab.insert, add_assoc]

lemma it11 (n : ℕ) (p q : Tab) :
    (step 1 1)^[n] (p, q) = (⟨p.ones, p.twos + n, p.low⟩, ⟨q.ones, q.twos + n, q.low⟩) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [step, Tab.insert, add_assoc]

lemma it10 (n : ℕ) (p q : Tab) :
    (step 1 0)^[n] (p, q) = (⟨p.ones + n, p.twos - n, p.low + min n p.twos⟩,
      ⟨q.ones, q.twos + (n - p.twos), q.low + min n p.twos⟩) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h : n < p.twos
    · have h' : 0 < p.twos - n := by omega
      simp only [step, Tab.insert, h', if_true, Prod.mk.injEq, Tab.mk.injEq]
      simp
      omega
    · have h' : ¬ 0 < p.twos - n := by omega
      simp only [step, Tab.insert, h', if_true, if_false, Prod.mk.injEq, Tab.mk.injEq]
      simp
      omega

lemma rsk_eq (g : Matrix (Fin 2) (Fin 2) ℕ) :
    rsk g = (⟨g 0 0 + g 1 0, (g 0 1 - g 1 0) + g 1 1, min (g 1 0) (g 0 1)⟩,
      ⟨g 0 0 + g 0 1, (g 1 0 - g 0 1) + g 1 1, min (g 1 0) (g 0 1)⟩) := by
  simp [rsk, it00, it01, it10, it11]

lemma rsk_bij : Set.BijOn rsk Set.univ TabPairs := by
  refine ⟨?_, ?_, ?_⟩
  · intro g _
    rw [rsk_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
  · intro g _ h _ hgh
    rw [rsk_eq, rsk_eq] at hgh
    simp only [Prod.mk.injEq, Tab.mk.injEq] at hgh
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · rintro ⟨⟨p1, p2, l⟩, ⟨q1, q2, l'⟩⟩ hs
    obtain ⟨hs1, hs2, hs3, hs4⟩ := hs
    dsimp only at hs1 hs2 hs3 hs4
    refine ⟨!![min p1 q1 - l, l + (q1 - p1); l + (p1 - q1), min p2 q2], trivial, ?_⟩
    rw [rsk_eq]
    simp
    omega

lemma diag_eq (g : Matrix (Fin 2) (Fin 2) ℕ) :
    min (rsk g).1.ones (rsk g).2.ones - (rsk g).1.low = g 0 0 ∧
    min (rsk g).1.twos (rsk g).2.twos = g 1 1 ∧
    offProd (rsk g) = g 0 1 * g 1 0 := by
  rw [rsk_eq]
  refine ⟨by simp only; omega, by simp only; omega, ?_⟩
  simp only [offProd]
  rcases le_total (g 0 1) (g 1 0) with h | h
  · rw [min_eq_right h]
    congr 1; omega
  · rw [min_eq_left h, mul_comm (g 0 1)]
    congr 1; omega

lemma tnn_nat (g : Matrix (Fin 2) (Fin 2) ℕ) :
    IsTNN (g.map (↑)) ↔ g 0 1 * g 1 0 ≤ g 0 0 * g 1 1 := by
  rw [tnn_iff]
  simp only [Matrix.map_apply]
  constructor
  · rintro ⟨-, h⟩; exact_mod_cast h
  · intro h; exact ⟨by simp, by exact_mod_cast h⟩

end P423396

open OMA.S_mo_423396_c2 P423396 in
theorem OMA.solution : type_of% @OMA.S_mo_423396_c2.main := by
  refine ⟨T_eq, fun g => ?_, rsk_bij, fun g => ?_, fun g hg => ?_, fun g => ?_, ?_⟩
  · rw [T_eq (T (T g)), T_eq (T g), T_eq g]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  · obtain ⟨h1, h2, h3⟩ := diag_eq g
    rw [tnn_nat, h3, diagProd, h1, h2]
  · obtain ⟨h1, h2, h3⟩ := diag_eq g
    have hle := (tnn_nat g).1 hg
    refine ⟨!![g 1 1, g 0 0 * g 1 1 - g 0 1 * g 1 0; 1, g 0 0], ?_, ?_, ?_⟩
    · rw [T_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      push_cast [Nat.cast_sub hle]; ring
    · rw [tnn_nat]
      simp
      rw [mul_comm (g 1 1)]
      omega
    · rw [rsk_eq]
      simp only [tabAction, diagProd, h1, h2, h3]
      simp
  · rw [tnn_nat, tnn_iff, T_eq]
    simp only [Matrix.map_apply]
    simp
    constructor
    · intro h
      have h' : (g 0 1 : ℤ) * g 1 0 ≤ g 0 0 * g 1 1 := by exact_mod_cast h
      refine ⟨h', ?_⟩
      have : (0:ℤ) ≤ (g 0 1 : ℤ) * g 1 0 := by positivity
      linarith [mul_comm (g 1 1 : ℤ) (g 0 0)]
    · rintro ⟨h, -⟩
      exact_mod_cast h
  · refine ⟨!![1, -1; -1, 1], ?_, ?_⟩
    · rw [tnn_iff, T_eq]; simp
    · rw [tnn_iff]; simp
