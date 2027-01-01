import OMAStatements.S_mo_133973_c2
import Mathlib

namespace P133973
open OMA.S_mo_133973_c2 Matrix

variable {k : Type} [Field k] {n : ℕ}

lemma scalar_one (A B N N' : Matrix (Fin n) (Fin n) k) (hAB : A * B = 1) (r : Fin n)
    (hN : N * N = 0) (hr : N r r = 0) (hN' : N' * N' = 0) (c : k)
    (h : A * (1 + N') = c • ((1 + N) * A)) : A * N' = N * A := by
  set M : Matrix (Fin n) (Fin n) k := (c - 1) • 1 + c • N with hM
  have h1 : A * N' = M * A := by
    have : A * N' = A * (1 + N') - A := by rw [mul_add, mul_one]; abel
    rw [this, h, hM]
    simp only [add_mul, smul_mul_assoc, one_mul, smul_add]
    module
  have h2 : M * M = 0 := by
    have : M * M * A = 0 := by
      rw [mul_assoc, ← h1, ← mul_assoc, ← h1, mul_assoc, hN', mul_zero]
    calc M * M = M * M * A * B := by rw [mul_assoc (M * M), hAB, mul_one]
      _ = 0 := by rw [this, zero_mul]
  have h3 : M * M = ((c - 1) * (c - 1)) • 1 + (2 * c * (c - 1)) • N := by
    rw [hM]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hN, smul_zero]
    module
  have h4 := congrFun (congrFun (h3.symm.trans h2) r) r
  simp [hr] at h4
  have hc : c = 1 := by linear_combination h4
  rw [h1, hM, hc]; simp

lemma uni {i j : Fin n} (hij : i < j) (t : k) : IsUnitri (1 + Matrix.single i j t) := by
  constructor
  · intro l
    have : ¬ (i = l ∧ j = l) := by rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hij
    simp [Matrix.single_apply, this]
  · intro p q hpq
    have : ¬ (i = p ∧ j = q) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hij hpq
    simp [Matrix.single_apply, this, Matrix.one_apply_ne hpq.ne']

lemma sq0 {i j : Fin n} (hij : i ≠ j) (t : k) :
    Matrix.single i j t * Matrix.single i j t = 0 := by
  rw [Matrix.single_mul_single_of_ne]; exact hij.symm

lemma map_uni (δ : k ≃+* k) (i j : Fin n) (t : k) :
    (1 + Matrix.single i j t).map δ = 1 + Matrix.single i j (δ t) := by
  ext p q
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, map_add]
  split_ifs <;> simp

lemma inv_uni {i j : Fin n} (hij : i ≠ j) (t : k) :
    ((1 + Matrix.single i j t)⁻¹)ᵀ = 1 + Matrix.single j i (-t) := by
  have : (1 + Matrix.single i j t)⁻¹ = 1 + Matrix.single i j (-t) := by
    apply Matrix.inv_eq_right_inv
    rw [add_mul, mul_add, mul_add, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
    simp only [mul_one, one_mul, add_zero]
    rw [add_assoc, ← Matrix.single_add]; simp
  rw [this, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single]

lemma ent (A : Matrix (Fin n) (Fin n) k) (i j i' j' : Fin n) (s t : k)
    (h : A * Matrix.single i' j' s = Matrix.single i j t * A) (p q : Fin n) :
    (if q = j' then A p i' * s else 0) = if p = i then t * A j q else 0 := by
  have := congrFun (congrFun h p) q
  simp only [Matrix.mul_apply, Matrix.single_apply] at this
  simpa [ite_and, eq_comm] using this

end P133973

open P133973 OMA.S_mo_133973_c2 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_133973_c2.main := by
  intro k _ m A δ
  have hAB : A.val * (A⁻¹).val = 1 := by rw [← Units.val_mul]; simp
  have hBA : (A⁻¹).val * A.val = 1 := by rw [← Units.val_mul]; simp
  have col : ∀ q, ¬ ∀ p, A.val p q = 0 := by
    intro q h
    have := congrFun (congrFun hBA q) q
    simp [Matrix.mul_apply, h] at this
  have l0 : ∀ i : Fin (m + 2), i ≠ 0 → 0 < i := fun i h => Fin.pos_iff_ne_zero.2 h
  refine ⟨⟨fun H => ?_, ?_⟩, fun hm H => ?_⟩
  · have E : ∀ i j : Fin (m + 2), i < j → ∀ t p q,
        (if q = j then A.val p i * δ t else 0) = if p = i then t * A.val j q else 0 := by
      intro i j hij t p q
      obtain ⟨c, hc⟩ := H _ (uni hij t)
      rw [map_uni] at hc
      exact ent _ _ _ _ _ _ _ (scalar_one _ _ _ _ hAB i (sq0 hij.ne t)
        (by simp [Matrix.single_apply, hij.ne']) (sq0 hij.ne _) c hc) p q
    have z1 : ∀ i j p : Fin (m + 2), i < j → p ≠ i → A.val p i = 0 := by
      intro i j p hij hp
      simpa [hp] using E i j hij 1 p j
    have z2 : ∀ j q : Fin (m + 2), 0 < j → q ≠ j → A.val j q = 0 := by
      intro j q hj hq
      simpa [hq] using (E 0 j hj 1 0 q).symm
    have d : ∀ j : Fin (m + 2), 0 < j → ∀ t, A.val 0 0 * δ t = t * A.val j j := by
      intro j hj t
      simpa using E 0 j hj t 0 j
    have hl : (0 : Fin (m + 2)) < Fin.last (m + 1) := Fin.last_pos
    have a0 : A.val 0 0 ≠ 0 := by
      intro h
      refine col 0 fun p => ?_
      by_cases hp : p = 0
      · rw [hp, h]
      · exact z1 0 _ p hl hp
    have d1 : ∀ j : Fin (m + 2), A.val j j = A.val 0 0 := by
      intro j
      by_cases hj : j = 0
      · rw [hj]
      · simpa using (d j (l0 j hj) 1).symm
    refine ⟨?_, A.val 0 0, A.val 0 (Fin.last (m + 1)) / A.val 0 0, ?_⟩
    · ext t
      have := d _ hl t
      rw [d1 (Fin.last (m + 1)), mul_comm t] at this
      simpa using mul_left_cancel₀ a0 this
    · ext p q
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq
        have : ¬ (0 = p ∧ Fin.last (m + 1) = p) := by rintro ⟨h, h'⟩; exact hl.ne (h.trans h'.symm)
        simp [this, d1 p]
      · by_cases hq : q = Fin.last (m + 1)
        · by_cases hp : p = 0
          · subst hp; subst hq
            simp [hl.ne, mul_div_cancel₀ _ a0]
          · have : ¬ (0 = p ∧ Fin.last (m + 1) = q) := fun h => hp h.1.symm
            simp [hpq, this, z2 p q (l0 p hp) (Ne.symm hpq)]
        · have : ¬ (0 = p ∧ Fin.last (m + 1) = q) := fun h => hq h.2.symm
          simp [hpq, this, z1 q _ p (Fin.lt_last_iff_ne_last.2 hq) hpq]
  · rintro ⟨rfl, a, b, hA⟩ X ⟨h1, h2⟩
    refine ⟨1, ?_⟩
    have hX : X.map (RingEquiv.refl k) = X := by ext; simp
    set S : Matrix (Fin (m + 2)) (Fin (m + 2)) k := Matrix.single 0 (Fin.last (m + 1)) 1 with hS
    have e1 : S * X = S := by
      ext p q
      have : ∀ q, X (Fin.last (m + 1)) q = if Fin.last (m + 1) = q then 1 else 0 := by
        intro q
        split_ifs with h
        · rw [← h, h1]
        · exact h2 _ _ (Fin.lt_last_iff_ne_last.2 (Ne.symm h))
      simp [hS, Matrix.mul_apply, Matrix.single_apply, ite_and, this]
    have e2 : X * S = S := by
      ext p q
      have : ∀ p, X p 0 = if 0 = p then 1 else 0 := by
        intro p
        split_ifs with h
        · rw [← h, h1]
        · exact h2 _ _ (l0 _ (Ne.symm h))
      simp [hS, Matrix.mul_apply, Matrix.single_apply, ite_and, this]
      split_ifs <;> simp_all
    rw [hX, hA, one_smul]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, e1, e2]
  · have E : ∀ i : Fin (m + 2), i < Fin.last (m + 1) → ∀ p, p ≠ i → A.val p (Fin.last (m + 1)) = 0 := by
      intro i hij p hp
      obtain ⟨c, hc⟩ := H _ (uni hij 1)
      rw [map_uni, inv_uni hij.ne] at hc
      have := ent _ _ _ _ _ _ _ (scalar_one _ _ _ _ hAB i (sq0 hij.ne 1)
        (by simp [Matrix.single_apply, hij.ne']) (sq0 hij.ne' _) c hc) p i
      simpa [hp] using this
    have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
    have h1l : (1 : Fin (m + 2)) < Fin.last (m + 1) := by
      rw [Fin.lt_def]; simp; omega
    refine col (Fin.last (m + 1)) fun p => ?_
    by_cases hp : p = 0
    · exact E 1 h1l p (by rw [hp]; exact h01)
    · exact E 0 Fin.last_pos p hp
