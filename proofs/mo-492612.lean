import OMAStatements.S_mo_492612

namespace OMA.S_mo_492612

/-! ### Part 1: Herschend-Iyama equivalence -/

private lemma tauN_pow {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : CartanDatum ι) (n l : ℕ) :
    (tauN n D) ^ l = ((-1 : ℤ) ^ (n * l)) • (D.C * (nakayama D) ^ l * D.Cinv) := by
  induction l with
  | zero =>
    simp [D.mul_inv]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [tauN, nakayama]
    rw [smul_mul_smul_comm, ← pow_add, Nat.mul_succ]
    congr 1
    calc D.C * (D.Cinv * D.C.transpose) ^ k * D.Cinv * (D.C.transpose * D.Cinv)
        = D.C * ((D.Cinv * D.C.transpose) ^ k * (D.Cinv * D.C.transpose)) * D.Cinv := by
          simp only [Matrix.mul_assoc]

private theorem part1 :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : CartanDatum ι)
        (n l : ℕ) (σ : Equiv.Perm ι),
      D.C * nakayama D = D.C.transpose ∧
      (IsNHomogeneous D n l σ ↔ IsTwistedFracCY D n l σ) := by
  intro ι _ _ D n l σ
  have hCN : D.C * nakayama D = D.C.transpose := by
    simp only [nakayama, ← Matrix.mul_assoc, D.mul_inv, Matrix.one_mul]
  refine ⟨hCN, ?_⟩
  have hsign : ((-1 : ℤ) ^ (n * l)) * ((-1 : ℤ) ^ (n * l)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hLHS : (tauN n D) ^ l * D.C.transpose =
      ((-1 : ℤ) ^ (n * l)) • (D.C * (nakayama D) ^ (l + 1)) := by
    rw [tauN_pow, smul_mul_assoc, pow_succ]
    congr 1
    simp only [nakayama, Matrix.mul_assoc]
  unfold IsNHomogeneous IsTwistedFracCY
  rw [hLHS]
  constructor
  · intro h
    have h1 := congrArg (fun M => ((-1 : ℤ) ^ (n * l)) • (D.Cinv * M)) h
    rw [Matrix.mul_smul, smul_smul, hsign, one_smul, ← Matrix.mul_assoc, D.inv_mul,
        Matrix.one_mul, ← Matrix.mul_assoc, D.inv_mul, Matrix.one_mul] at h1
    exact h1
  · intro h
    rw [h, Matrix.mul_smul, smul_smul, hsign, one_smul]

/-! ### Part 2a: General Kronecker tensor product closure -/

private lemma kron_mul {ι κ : Type} [Fintype ι] [Fintype κ]
    (A₁ A₂ : Matrix ι ι ℤ) (B₁ B₂ : Matrix κ κ ℤ) :
    kron A₁ B₁ * kron A₂ B₂ = kron (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kron, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma kron_one {ι κ : Type} [DecidableEq ι] [DecidableEq κ] :
    kron (1 : Matrix ι ι ℤ) (1 : Matrix κ κ ℤ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kron, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

private lemma kron_transpose {ι κ : Type} (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    (kron A B).transpose = kron A.transpose B.transpose := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rfl

private lemma kron_pow {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (k : ℕ) :
    (kron A B) ^ k = kron (A ^ k) (B ^ k) := by
  induction k with
  | zero => simp [kron_one]
  | succ m ih => rw [pow_succ, pow_succ, pow_succ, ih, kron_mul]

private lemma kron_smul {ι κ : Type} (a b : ℤ) (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    kron (a • A) (b • B) = (a * b) • kron A B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kron, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  ring

private lemma kron_permMatrix {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (σ₁ : Equiv.Perm ι) (σ₂ : Equiv.Perm κ) :
    kron (permMatrix σ₁) (permMatrix σ₂) = permMatrix (Equiv.prodCongr σ₁ σ₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kron, permMatrix, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq]
  by_cases h1 : i₁ = σ₁ j₁ <;> by_cases h2 : i₂ = σ₂ j₂ <;> simp [h1, h2]

private theorem part2a :
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
        (D₁ : CartanDatum ι) (D₂ : CartanDatum κ),
      ∃ D : CartanDatum (ι × κ),
        D.C = kron D₁.C D₂.C ∧
        D.Cinv = kron D₁.Cinv D₂.Cinv ∧
        nakayama D = kron (nakayama D₁) (nakayama D₂) ∧
        ∀ (n₁ n₂ l : ℕ) (σ₁ : Equiv.Perm ι) (σ₂ : Equiv.Perm κ),
          IsNHomogeneous D₁ n₁ l σ₁ →
          IsNHomogeneous D₂ n₂ l σ₂ →
          IsNHomogeneous D (n₁ + n₂) l (Equiv.prodCongr σ₁ σ₂) := by
  intro ι κ _ _ _ _ D₁ D₂
  let D : CartanDatum (ι × κ) := {
    C := kron D₁.C D₂.C
    Cinv := kron D₁.Cinv D₂.Cinv
    mul_inv := by rw [kron_mul, D₁.mul_inv, D₂.mul_inv, kron_one]
    inv_mul := by rw [kron_mul, D₁.inv_mul, D₂.inv_mul, kron_one]
  }
  have hN : nakayama D = kron (nakayama D₁) (nakayama D₂) := by
    simp only [nakayama, D, kron_transpose, kron_mul]
  refine ⟨D, rfl, rfl, hN, ?_⟩
  intro n₁ n₂ l σ₁ σ₂ h1 h2
  rw [(part1 ι D₁ n₁ l σ₁).2] at h1
  rw [(part1 κ D₂ n₂ l σ₂).2] at h2
  rw [(part1 (ι × κ) D (n₁ + n₂) l (Equiv.prodCongr σ₁ σ₂)).2]
  unfold IsTwistedFracCY at h1 h2 ⊢
  rw [hN, kron_pow, h1, h2, kron_smul, ← pow_add, ← Nat.add_mul, kron_permMatrix]

/-! ### Computable `Fin n` matrix helpers for fast `decide` -/

private def matMulFin {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ((List.finRange n).map (fun k => A i k * B k j)).sum

private lemma matrix_mul_eq_matMulFin {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    A * B = matMulFin A B := by
  ext i j
  simp only [Matrix.mul_apply, matMulFin, Matrix.of_apply]
  rfl

private lemma matrix_eq_of_all {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ)
    (h : (List.finRange n).all (fun i => (List.finRange n).all (fun j => decide (A i j = B i j))) = true) :
    A = B := by
  ext i j
  rw [List.all_eq_true] at h
  have hi := h i (List.mem_finRange i)
  rw [List.all_eq_true] at hi
  exact of_decide_eq_true (hi j (List.mem_finRange j))

private def matOneFin (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = j then 1 else 0

private lemma matrix_one_eq_matOneFin (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℤ) = matOneFin n := by
  ext i j; simp [matOneFin, Matrix.one_apply]

private def matPowFin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℕ → Matrix (Fin n) (Fin n) ℤ
  | 0 => matOneFin n
  | k + 1 => matMulFin (matPowFin A k) A

private lemma matrix_pow_eq_matPowFin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    A ^ k = matPowFin A k := by
  induction k with
  | zero => rw [pow_zero, matrix_one_eq_matOneFin]; rfl
  | succ m ih => rw [pow_succ, ih, matrix_mul_eq_matMulFin]; rfl

private lemma nakayama_eq_matMulFin {n : ℕ} (D : CartanDatum (Fin n)) :
    nakayama D = matMulFin D.Cinv D.C.transpose :=
  matrix_mul_eq_matMulFin D.Cinv D.C.transpose

/-! ### Part 3: Canonical homogeneous families -/

private def cartanA3AltInv : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -1
    | 1, 1 => 1
    | 1, 2 => -1
    | 2, 2 => 1
    | _, _ => 0

private def datumA3Alt : CartanDatum (Fin 3) where
  C := cartanA3Alt
  Cinv := cartanA3AltInv
  mul_inv := by rw [matrix_mul_eq_matMulFin, matrix_one_eq_matOneFin]; apply matrix_eq_of_all; rfl
  inv_mul := by rw [matrix_mul_eq_matMulFin, matrix_one_eq_matOneFin]; apply matrix_eq_of_all; rfl

private def permA3 : Equiv.Perm (Fin 3) :=
  Equiv.swap ⟨0, by decide⟩ ⟨2, by decide⟩

private def cartanA5SymInv : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -1
    | 1, 1 => 1
    | 2, 1 => -1
    | 2, 2 => 1
    | 2, 3 => -1
    | 3, 3 => 1
    | 3, 4 => -1
    | 4, 4 => 1
    | _, _ => 0

private def datumA5Sym : CartanDatum (Fin 5) where
  C := cartanA5Sym
  Cinv := cartanA5SymInv
  mul_inv := by rw [matrix_mul_eq_matMulFin, matrix_one_eq_matOneFin]; apply matrix_eq_of_all; rfl
  inv_mul := by rw [matrix_mul_eq_matMulFin, matrix_one_eq_matOneFin]; apply matrix_eq_of_all; rfl

private def permA5 : Equiv.Perm (Fin 5) where
  toFun i := ⟨4 - i.1, by omega⟩
  invFun i := ⟨4 - i.1, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)

private def cartanD4StarInv : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 1 => 1
    | 2, 2 => 1
    | 3, 0 => -1
    | 3, 1 => -1
    | 3, 2 => -1
    | 3, 3 => 1
    | _, _ => 0

private def datumD4Star : CartanDatum (Fin 4) where
  C := cartanD4Star
  Cinv := cartanD4StarInv
  mul_inv := by rw [matrix_mul_eq_matMulFin, matrix_one_eq_matOneFin]; apply matrix_eq_of_all; rfl
  inv_mul := by rw [matrix_mul_eq_matMulFin, matrix_one_eq_matOneFin]; apply matrix_eq_of_all; rfl

private def cartanCan2222Inv : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -1
    | 1, 1 => 1
    | 2, 0 => -1
    | 2, 2 => 1
    | 3, 0 => -1
    | 3, 3 => 1
    | 4, 0 => -1
    | 4, 4 => 1
    | 5, 0 => 2
    | 5, 1 => -1
    | 5, 2 => -1
    | 5, 3 => -1
    | 5, 4 => -1
    | 5, 5 => 1
    | _, _ => 0

private def datumCan2222 : CartanDatum (Fin 6) where
  C := cartanCan2222
  Cinv := cartanCan2222Inv
  mul_inv := by rw [matrix_mul_eq_matMulFin, matrix_one_eq_matOneFin]; apply matrix_eq_of_all; rfl
  inv_mul := by rw [matrix_mul_eq_matMulFin, matrix_one_eq_matOneFin]; apply matrix_eq_of_all; rfl

private lemma datumA3Alt_hom : IsNHomogeneous datumA3Alt 1 1 permA3 := by
  rw [(part1 (Fin 3) datumA3Alt 1 1 permA3).2]
  unfold IsTwistedFracCY
  rw [matrix_pow_eq_matPowFin, nakayama_eq_matMulFin]
  apply matrix_eq_of_all; rfl

private lemma datumD4Star_hom : IsNHomogeneous datumD4Star 1 2 (Equiv.refl (Fin 4)) := by
  rw [(part1 (Fin 4) datumD4Star 1 2 (Equiv.refl (Fin 4))).2]
  unfold IsTwistedFracCY
  rw [matrix_pow_eq_matPowFin, nakayama_eq_matMulFin]
  apply matrix_eq_of_all; rfl

private theorem part3 :
    (∃ (D : CartanDatum (Fin 3)) (σ : Equiv.Perm (Fin 3)),
        D.C = cartanA3Alt ∧ IsNHomogeneous D 1 1 σ ∧ IsNoProjInj D) ∧
     (∃ (D : CartanDatum (Fin 5)) (σ : Equiv.Perm (Fin 5)),
        D.C = cartanA5Sym ∧ IsNHomogeneous D 1 2 σ ∧ IsNoProjInj D) ∧
     (∃ (D : CartanDatum (Fin 4)),
        D.C = cartanD4Star ∧ IsNHomogeneous D 1 2 (Equiv.refl (Fin 4)) ∧ IsNoProjInj D) ∧
     (∃ (D : CartanDatum (Fin 6)),
        D.C = cartanCan2222 ∧ IsNHomogeneous D 2 1 (Equiv.refl (Fin 6)) ∧ IsNoProjInj D) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨datumA3Alt, permA3, rfl, datumA3Alt_hom, ?_⟩
    intro j k h
    have h' : ∀ i : Fin 3, datumA3Alt.C.transpose i j = datumA3Alt.C i k := fun i => congrFun h i
    revert j k h'
    decide
  · refine ⟨datumA5Sym, permA5, rfl, ?_, ?_⟩
    · rw [(part1 (Fin 5) datumA5Sym 1 2 permA5).2]
      unfold IsTwistedFracCY
      rw [matrix_pow_eq_matPowFin, nakayama_eq_matMulFin]
      apply matrix_eq_of_all; rfl
    · intro j k h
      have h' : ∀ i : Fin 5, datumA5Sym.C.transpose i j = datumA5Sym.C i k := fun i => congrFun h i
      revert j k h'
      decide
  · refine ⟨datumD4Star, rfl, datumD4Star_hom, ?_⟩
    intro j k h
    have h' : ∀ i : Fin 4, datumD4Star.C.transpose i j = datumD4Star.C i k := fun i => congrFun h i
    revert j k h'
    decide
  · refine ⟨datumCan2222, rfl, ?_, ?_⟩
    · rw [(part1 (Fin 6) datumCan2222 2 1 (Equiv.refl (Fin 6))).2]
      unfold IsTwistedFracCY
      rw [matrix_pow_eq_matPowFin, nakayama_eq_matMulFin]
      apply matrix_eq_of_all; rfl
    · intro j k h
      have h' : ∀ i : Fin 6, datumCan2222.C.transpose i j = datumCan2222.C i k := fun i => congrFun h i
      revert j k h'
      decide

/-! ### Part 2b: Arbitrary global dimension existence via iterated tensor powers -/

private theorem part2b :
    ∀ n : ℕ, 1 ≤ n →
      (∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
         (D : CartanDatum ι) (σ : Equiv.Perm ι),
        Fintype.card ι = 3 ^ n ∧ IsNHomogeneous D n 1 σ) ∧
      (∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
         (D : CartanDatum κ),
        Fintype.card κ = 4 ^ n ∧ IsNHomogeneous D n 2 (Equiv.refl κ)) := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      exact ⟨⟨Fin 3, inferInstance, inferInstance, datumA3Alt, permA3, by simp, datumA3Alt_hom⟩,
             ⟨Fin 4, inferInstance, inferInstance, datumD4Star, by simp, datumD4Star_hom⟩⟩
    | succ m =>
      obtain ⟨⟨ι, _, _, D₁, σ₁, hcard₁, hhom₁⟩, ⟨κ, _, _, D₂, hcard₂, hhom₂⟩⟩ := ih (by omega)
      constructor
      · obtain ⟨D, _, _, _, hprod⟩ := part2a ι (Fin 3) D₁ datumA3Alt
        refine ⟨ι × Fin 3, inferInstance, inferInstance, D, Equiv.prodCongr σ₁ permA3, ?_, ?_⟩
        · rw [Fintype.card_prod, hcard₁, Fintype.card_fin, ← pow_succ]
        · exact hprod (m + 1) 1 1 σ₁ permA3 hhom₁ datumA3Alt_hom
      · obtain ⟨D, _, _, _, hprod⟩ := part2a κ (Fin 4) D₂ datumD4Star
        refine ⟨κ × Fin 4, inferInstance, inferInstance, D, ?_, ?_⟩
        · rw [Fintype.card_prod, hcard₂, Fintype.card_fin, ← pow_succ]
        · have h := hprod (m + 1) 1 2 (Equiv.refl κ) (Equiv.refl (Fin 4)) hhom₂ datumD4Star_hom
          have hrefl : Equiv.prodCongr (Equiv.refl κ) (Equiv.refl (Fin 4)) =
              Equiv.refl (κ × Fin 4) := by
            ext ⟨a, b⟩ <;> rfl
          rwa [hrefl] at h

/-! ### Part 4: Non-homogeneity of non-symmetric Dynkin quivers -/

private lemma not_twistedFracCY_of_bad_entry {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : CartanDatum ι) (l : ℕ) (σ : Equiv.Perm ι)
    (hbad : ∃ i j : ι, ((nakayama D) ^ (l + 1)) i j ≠ 0 ∧
                       ((nakayama D) ^ (l + 1)) i j ≠ (-1 : ℤ) ^ l) :
    ¬ IsTwistedFracCY D 1 l σ := by
  intro h
  rcases hbad with ⟨i, j, h0, h1⟩
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, permMatrix, Matrix.of_apply, smul_eq_mul, one_mul] at hij
  split_ifs at hij
  · simp only [mul_one] at hij; exact h1 hij
  · simp only [mul_zero] at hij; exact h0 hij

private lemma mat_pow_mod {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (p : ℕ) (hp : M ^ p = 1) (k : ℕ) :
    M ^ k = M ^ (k % p) := by
  conv_lhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, hp, one_pow, Matrix.one_mul]

private lemma negOne_pow_mod {p : ℕ} (hp : 2 ∣ p) (k : ℕ) :
    (-1 : ℤ) ^ k = (-1 : ℤ) ^ (k % p) := by
  rcases hp with ⟨m, rfl⟩
  conv_lhs => rw [← Nat.div_add_mod k (2 * m), pow_add, mul_assoc, pow_mul]
  have hsq : (-1 : ℤ) ^ 2 = 1 := by norm_num
  rw [hsq, one_pow, one_mul]

private def cartanA2Inv : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -1
    | 1, 1 => 1
    | _, _ => 0

private def datumA2 : CartanDatum (Fin 2) where
  C := cartanA2
  Cinv := cartanA2Inv
  mul_inv := by rw [matrix_mul_eq_matMulFin, matrix_one_eq_matOneFin]; apply matrix_eq_of_all; rfl
  inv_mul := by rw [matrix_mul_eq_matMulFin, matrix_one_eq_matOneFin]; apply matrix_eq_of_all; rfl

private def cartanA3LinInv : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -1
    | 1, 1 => 1
    | 2, 1 => -1
    | 2, 2 => 1
    | _, _ => 0

private def datumA3Lin : CartanDatum (Fin 3) where
  C := cartanA3Lin
  Cinv := cartanA3LinInv
  mul_inv := by rw [matrix_mul_eq_matMulFin, matrix_one_eq_matOneFin]; apply matrix_eq_of_all; rfl
  inv_mul := by rw [matrix_mul_eq_matMulFin, matrix_one_eq_matOneFin]; apply matrix_eq_of_all; rfl

private def cartanA4AltInv : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -1
    | 1, 1 => 1
    | 1, 2 => -1
    | 2, 2 => 1
    | 3, 2 => -1
    | 3, 3 => 1
    | _, _ => 0

private def datumA4Alt : CartanDatum (Fin 4) where
  C := cartanA4Alt
  Cinv := cartanA4AltInv
  mul_inv := by rw [matrix_mul_eq_matMulFin, matrix_one_eq_matOneFin]; apply matrix_eq_of_all; rfl
  inv_mul := by rw [matrix_mul_eq_matMulFin, matrix_one_eq_matOneFin]; apply matrix_eq_of_all; rfl

private lemma exists_bad_entry_of_all {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : (List.finRange p).all (fun r =>
      (List.finRange n).any (fun i => (List.finRange n).any (fun j =>
        matPowFin A ((r.1 + 1) % p) i j != 0 &&
        matPowFin A ((r.1 + 1) % p) i j != (-1 : ℤ) ^ r.1))) = true) :
    ∀ r : Fin p, ∃ i j : Fin n,
      matPowFin A ((r.1 + 1) % p) i j ≠ 0 ∧
      matPowFin A ((r.1 + 1) % p) i j ≠ (-1 : ℤ) ^ r.1 := by
  intro r
  rw [List.all_eq_true] at h
  have hr := h r (List.mem_finRange r)
  rw [List.any_eq_true] at hr
  rcases hr with ⟨i, _, hi⟩
  rw [List.any_eq_true] at hi
  rcases hi with ⟨j, _, hij⟩
  simp only [Bool.and_eq_true, bne_iff_ne] at hij
  exact ⟨i, j, hij.1, hij.2⟩

private theorem part4 :
    (∃ D : CartanDatum (Fin 2), D.C = cartanA2 ∧
        ∀ (l : ℕ) (σ : Equiv.Perm (Fin 2)), ¬ IsNHomogeneous D 1 l σ) ∧
     (∃ D : CartanDatum (Fin 3), D.C = cartanA3Lin ∧
        ∀ (l : ℕ) (σ : Equiv.Perm (Fin 3)), ¬ IsNHomogeneous D 1 l σ) ∧
     (∃ D : CartanDatum (Fin 4), D.C = cartanA4Alt ∧
        ∀ (l : ℕ) (σ : Equiv.Perm (Fin 4)), ¬ IsNHomogeneous D 1 l σ) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨datumA2, rfl, fun l σ h => ?_⟩
    rw [(part1 (Fin 2) datumA2 1 l σ).2] at h
    have hp : (nakayama datumA2) ^ 6 = 1 := by
      rw [matrix_pow_eq_matPowFin, nakayama_eq_matMulFin, matrix_one_eq_matOneFin]
      apply matrix_eq_of_all; rfl
    have hbad := exists_bad_entry_of_all (p := 6) (matMulFin datumA2.Cinv datumA2.C.transpose) rfl
    apply not_twistedFracCY_of_bad_entry datumA2 l σ ?_ h
    rw [mat_pow_mod (nakayama datumA2) 6 hp (l + 1), negOne_pow_mod ⟨3, rfl⟩ l,
        matrix_pow_eq_matPowFin, nakayama_eq_matMulFin]
    have hmod : (l + 1) % 6 = (l % 6 + 1) % 6 := by omega
    rw [hmod]
    exact hbad ⟨l % 6, Nat.mod_lt l (by decide)⟩
  · refine ⟨datumA3Lin, rfl, fun l σ h => ?_⟩
    rw [(part1 (Fin 3) datumA3Lin 1 l σ).2] at h
    have hp : (nakayama datumA3Lin) ^ 4 = 1 := by
      rw [matrix_pow_eq_matPowFin, nakayama_eq_matMulFin, matrix_one_eq_matOneFin]
      apply matrix_eq_of_all; rfl
    have hbad := exists_bad_entry_of_all (p := 4) (matMulFin datumA3Lin.Cinv datumA3Lin.C.transpose) rfl
    apply not_twistedFracCY_of_bad_entry datumA3Lin l σ ?_ h
    rw [mat_pow_mod (nakayama datumA3Lin) 4 hp (l + 1), negOne_pow_mod ⟨2, rfl⟩ l,
        matrix_pow_eq_matPowFin, nakayama_eq_matMulFin]
    have hmod : (l + 1) % 4 = (l % 4 + 1) % 4 := by omega
    rw [hmod]
    exact hbad ⟨l % 4, Nat.mod_lt l (by decide)⟩
  · refine ⟨datumA4Alt, rfl, fun l σ h => ?_⟩
    rw [(part1 (Fin 4) datumA4Alt 1 l σ).2] at h
    have hp : (nakayama datumA4Alt) ^ 10 = 1 := by
      rw [matrix_pow_eq_matPowFin, nakayama_eq_matMulFin, matrix_one_eq_matOneFin]
      apply matrix_eq_of_all; rfl
    have hbad := exists_bad_entry_of_all (p := 10) (matMulFin datumA4Alt.Cinv datumA4Alt.C.transpose) rfl
    apply not_twistedFracCY_of_bad_entry datumA4Alt l σ ?_ h
    rw [mat_pow_mod (nakayama datumA4Alt) 10 hp (l + 1), negOne_pow_mod ⟨5, rfl⟩ l,
        matrix_pow_eq_matPowFin, nakayama_eq_matMulFin]
    have hmod : (l + 1) % 10 = (l % 10 + 1) % 10 := by omega
    rw [hmod]
    exact hbad ⟨l % 10, Nat.mod_lt l (by decide)⟩

end OMA.S_mo_492612

theorem OMA.solution : type_of% @OMA.S_mo_492612.main :=
  ⟨OMA.S_mo_492612.part1, OMA.S_mo_492612.part2a, OMA.S_mo_492612.part2b,
   OMA.S_mo_492612.part3, OMA.S_mo_492612.part4⟩
