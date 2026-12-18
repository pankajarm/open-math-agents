import OMAStatements.S_mo_101538
import Mathlib.Tactic.Ring

namespace OMA.S_mo_101538_Proof

open OMA.S_mo_101538

private lemma finSumInt_zero : ∀ {n : Nat} (f : Fin n → Int),
    (∀ i, f i = 0) → finSumInt f = 0
  | 0, _, _ => rfl
  | _ + 1, f, hf => by
    simp only [finSumInt]
    rw [finSumInt_zero _ (fun i => hf i.castSucc), hf ⟨_, Nat.lt_succ_self _⟩]
    ring

private lemma finSumInt_add : ∀ {n : Nat} (f g : Fin n → Int),
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [finSumInt]
    rw [finSumInt_add]
    ring

private lemma finSumInt_mul_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    finSumInt (fun i => c * f i) = c * finSumInt f
  | 0, _, _ => by simp [finSumInt]
  | _ + 1, c, f => by
    simp only [finSumInt]
    rw [finSumInt_mul_left]
    ring

private lemma finSumInt_mul_right : ∀ {n : Nat} (f : Fin n → Int) (c : Int),
    finSumInt (fun i => f i * c) = finSumInt f * c
  | 0, _, _ => by simp [finSumInt]
  | _ + 1, f, c => by
    simp only [finSumInt]
    rw [finSumInt_mul_right]
    ring

private lemma finSumInt_comm : ∀ {m n : Nat} (f : Fin m → Fin n → Int),
    finSumInt (fun i => finSumInt (fun j => f i j)) =
      finSumInt (fun j => finSumInt (fun i => f i j))
  | 0, n, f => by
    simp only [finSumInt]
    symm
    exact finSumInt_zero _ (fun _ => rfl)
  | m + 1, n, f => by
    simp only [finSumInt]
    rw [finSumInt_comm (fun i j => f i.castSucc j), ← finSumInt_add]

private lemma finSumInt_single : ∀ {n : Nat} (f : Fin n → Int) (k : Fin n),
    (∀ i, i ≠ k → f i = 0) → finSumInt f = f k
  | 0, _, k, _ => Fin.elim0 k
  | n + 1, f, k, hf => by
    simp only [finSumInt]
    by_cases hk : k.1 = n
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hkeq
      rw [finSumInt_zero _ (fun i => hf i.castSucc (fun h => by
        have := congrArg Fin.val h; dsimp at this; omega))]
      ring
    · have hklt : k.1 < n := by omega
      let k' : Fin n := ⟨k.1, hklt⟩
      have hkeq : k'.castSucc = k := Fin.ext rfl
      rw [finSumInt_single (fun i => f i.castSucc) k' (fun i hi => by
        apply hf i.castSucc
        intro h
        apply hi
        apply Fin.ext
        have := congrArg Fin.val h
        exact this)]
      rw [hf ⟨n, Nat.lt_succ_self n⟩ (fun h => hk (congrArg Fin.val h).symm)]
      rw [hkeq]
      ring

private lemma finSumInt_two : ∀ {n : Nat} (f : Fin n → Int) (k1 k2 : Fin n),
    k1 ≠ k2 → (∀ i, i ≠ k1 → i ≠ k2 → f i = 0) → finSumInt f = f k1 + f k2
  | 0, _, k1, _, _, _ => Fin.elim0 k1
  | n + 1, f, k1, k2, hne, hf => by
    simp only [finSumInt]
    by_cases h1 : k1.1 = n
    · have hk1 : k1 = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h1
      subst hk1
      have h2 : k2.1 < n := by
        have := k2.2
        have hne' : k2.1 ≠ n := fun h => hne (Fin.ext h.symm)
        omega
      let k2' : Fin n := ⟨k2.1, h2⟩
      rw [finSumInt_single (fun i => f i.castSucc) k2' (fun i hi => by
        apply hf i.castSucc
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
        · intro h; apply hi; have := congrArg Fin.val h; exact Fin.ext this)]
      have : k2'.castSucc = k2 := Fin.ext rfl
      rw [this]; ring
    · by_cases h2 : k2.1 = n
      · have hk2 : k2 = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext h2
        subst hk2
        have h1' : k1.1 < n := by omega
        let k1' : Fin n := ⟨k1.1, h1'⟩
        rw [finSumInt_single (fun i => f i.castSucc) k1' (fun i hi => by
          apply hf i.castSucc
          · intro h; apply hi; have := congrArg Fin.val h; exact Fin.ext this
          · intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        have : k1'.castSucc = k1 := Fin.ext rfl
        rw [this]
      · have h1' : k1.1 < n := by omega
        have h2' : k2.1 < n := by omega
        let k1' : Fin n := ⟨k1.1, h1'⟩
        let k2' : Fin n := ⟨k2.1, h2'⟩
        rw [finSumInt_two (fun i => f i.castSucc) k1' k2'
          (fun h => hne (by have := congrArg Fin.val h; exact Fin.ext this))
          (fun i hi1 hi2 => by
            apply hf i.castSucc
            · intro h; apply hi1; have := congrArg Fin.val h; exact Fin.ext this
            · intro h; apply hi2; have := congrArg Fin.val h; exact Fin.ext this)]
        rw [hf ⟨n, Nat.lt_succ_self n⟩ (fun h => h1 (congrArg Fin.val h).symm)
          (fun h => h2 (congrArg Fin.val h).symm)]
        have hc1 : k1'.castSucc = k1 := Fin.ext rfl
        have hc2 : k2'.castSucc = k2 := Fin.ext rfl
        rw [hc1, hc2]; ring

private lemma finSumInt_even : ∀ {n : Nat} (f : Fin n → Int),
    (∀ i, ∃ m : Int, f i = 2 * m) → ∃ m : Int, finSumInt f = 2 * m
  | 0, _, _ => ⟨0, rfl⟩
  | _ + 1, f, hf => by
    rcases finSumInt_even (fun i => f i.castSucc) (fun i => hf i.castSucc) with ⟨m1, hm1⟩
    rcases hf ⟨_, Nat.lt_succ_self _⟩ with ⟨m2, hm2⟩
    refine ⟨m1 + m2, ?_⟩
    simp only [finSumInt]
    rw [hm1, hm2]; ring

private lemma matMul_assoc {n : Nat} (A B C : Mat n Int) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  trans finSumInt (fun k => finSumInt (fun l => A i l * B l k * C k j))
  · congr 1; funext k; rw [← finSumInt_mul_right]
  · rw [finSumInt_comm]
    congr 1; funext l
    rw [← finSumInt_mul_left]
    congr 1; funext k; ring

private lemma matMul_id_left {n : Nat} (A : Mat n Int) : matMul (matId n) A = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSumInt_single _ i (fun k hk => by simp [hk.symm])]
  simp

private lemma matMul_id_right {n : Nat} (A : Mat n Int) : matMul A (matId n) = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSumInt_single _ j (fun k hk => by simp [hk])]
  simp

private lemma matTranspose_id (n : Nat) : matTranspose (matId n) = matId n := by
  funext i j
  simp only [matTranspose, matId]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma matTranspose_mul {n : Nat} (A B : Mat n Int) :
    matTranspose (matMul A B) = matMul (matTranspose B) (matTranspose A) := by
  funext i j
  simp only [matTranspose, matMul]
  congr 1; funext k; ring

private lemma part1_inv (g : Nat) (H : Mat g Int) :
    matMul (realInvMat H) (realInvMat H) = matId (g + g) := by
  funext i j
  simp only [matMul, matId]
  by_cases hi : i.1 < g
  · by_cases hj : j.1 < g
    · rw [finSumInt_single _ i (fun k hk => by
        simp only [realInvMat]
        by_cases hkg : k.1 < g
        · have hne : i.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
          simp [hi, hkg, hne]
        · simp [hkg, hj])]
      simp only [realInvMat, hi, hj, ↓reduceDIte, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        simp [hij, hne]
    · have hne : i ≠ j := fun h => hj (h ▸ hi)
      rw [if_neg hne]
      rw [finSumInt_two _ i j hne (fun k hk1 hk2 => by
        simp only [realInvMat]
        by_cases hkg : k.1 < g
        · have hne1 : i.1 ≠ k.1 := fun h => hk1 (Fin.ext h.symm)
          simp [hi, hkg, hne1]
        · have hne2 : k.1 ≠ j.1 := fun h => hk2 (Fin.ext h)
          simp [hkg, hj, hne2])]
      simp only [realInvMat, hi, hj, ↓reduceDIte, ↓reduceIte]
      ring
  · by_cases hj : j.1 < g
    · have hne : i ≠ j := fun h => hi (h ▸ hj)
      rw [if_neg hne]
      exact finSumInt_zero _ (fun k => by
        simp only [realInvMat]
        by_cases hkg : k.1 < g
        · simp [hi, hkg]
        · simp [hkg, hj])
    · rw [finSumInt_single _ i (fun k hk => by
        simp only [realInvMat]
        by_cases hkg : k.1 < g
        · simp [hi, hkg]
        · have hne : i.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
          simp [hi, hkg, hne])]
      simp only [realInvMat, hi, hj, ↓reduceDIte, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        simp [hij, hne]

private lemma mTJ_entry (g : Nat) (H : Mat g Int) (i j : Fin (g + g)) :
    matMul (matTranspose (realInvMat H)) (sympJ g) i j =
      if hi : i.1 < g then
        if hj : j.1 < g then 0
        else if i.1 = j.1 - g then 1 else 0
      else
        if hj : j.1 < g then
          if i.1 - g = j.1 then 1 else 0
        else
          H ⟨j.1 - g, by omega⟩ ⟨i.1 - g, by omega⟩ := by
  simp only [matMul, matTranspose]
  by_cases hi : i.1 < g
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j.1 < g
    · simp only [hj, ↓reduceDIte]
      exact finSumInt_zero _ (fun k => by
        simp only [realInvMat, sympJ]
        by_cases hkg : k.1 < g
        · simp [hkg, hj]
        · simp [hkg, hi])
    · simp only [hj, ↓reduceDIte]
      rw [finSumInt_single _ i (fun k hk => by
        simp only [realInvMat]
        by_cases hkg : k.1 < g
        · have hne : k.1 ≠ i.1 := fun h => hk (Fin.ext h)
          simp [hkg, hi, hne]
        · simp [hkg, hi])]
      simp only [realInvMat, sympJ, hi, hj, ↓reduceDIte, ↓reduceIte]
      split <;> ring
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j.1 < g
    · simp only [hj, ↓reduceDIte]
      rw [finSumInt_single _ i (fun k hk => by
        simp only [realInvMat, sympJ]
        by_cases hkg : k.1 < g
        · simp [hkg, hj]
        · have hne : k.1 ≠ i.1 := fun h => hk (Fin.ext h)
          simp [hkg, hi, hne])]
      simp only [realInvMat, sympJ, hi, hj, ↓reduceDIte, ↓reduceIte]
      split <;> ring
    · simp only [hj, ↓reduceDIte]
      let k0 : Fin (g + g) := ⟨j.1 - g, by omega⟩
      rw [finSumInt_single _ k0 (fun k hk => by
        simp only [sympJ]
        by_cases hkg : k.1 < g
        · have hne : k.1 ≠ j.1 - g := fun h => hk (Fin.ext h)
          simp [hkg, hj, hne]
        · simp [hkg, hj])]
      simp only [realInvMat, sympJ, k0, hi, hj, ↓reduceDIte, ↓reduceIte,
        show j.1 - g < g by omega]
      ring

private lemma part1_symp (g : Nat) (H : Mat g Int) :
    matMul (matMul (matTranspose (realInvMat H)) (sympJ g)) (realInvMat H) =
      matNeg (sympJ g) ↔ IsSymmetric H := by
  have hentry : ∀ i j : Fin (g + g),
      matMul (matMul (matTranspose (realInvMat H)) (sympJ g)) (realInvMat H) i j =
        if hi : i.1 < g then
          if hj : j.1 < g then 0
          else if i.1 = j.1 - g then -1 else 0
        else
          if hj : j.1 < g then
            if i.1 - g = j.1 then 1 else 0
          else
            H ⟨i.1 - g, by omega⟩ ⟨j.1 - g, by omega⟩ -
              H ⟨j.1 - g, by omega⟩ ⟨i.1 - g, by omega⟩ := by
    intro i j
    change finSumInt (fun k => matMul (matTranspose (realInvMat H)) (sympJ g) i k * realInvMat H k j) = _
    have hrew : (fun k => matMul (matTranspose (realInvMat H)) (sympJ g) i k * realInvMat H k j) =
        (fun k => (if hi : i.1 < g then
          if hk : k.1 < g then 0 else if i.1 = k.1 - g then 1 else 0
        else
          if hk : k.1 < g then if i.1 - g = k.1 then 1 else 0
          else H ⟨k.1 - g, by omega⟩ ⟨i.1 - g, by omega⟩) * realInvMat H k j) := by
      funext k; rw [mTJ_entry]
    rw [hrew]
    by_cases hi : i.1 < g
    · simp only [hi, ↓reduceDIte]
      by_cases hj : j.1 < g
      · simp only [hj, ↓reduceDIte]
        exact finSumInt_zero _ (fun k => by
          by_cases hkg : k.1 < g
          · simp [hkg]
          · simp [realInvMat, hkg, hj])
      · simp only [hj, ↓reduceDIte]
        let k0 : Fin (g + g) := ⟨i.1 + g, by omega⟩
        rw [finSumInt_single _ k0 (fun k hk => by
          by_cases hkg : k.1 < g
          · simp [hkg]
          · have hne : i.1 ≠ k.1 - g := fun h => hk (Fin.ext (by dsimp [k0]; omega))
            simp [hkg, hne])]
        simp only [k0, realInvMat, hj, ↓reduceDIte,
          show ¬(i.1 + g < g) by omega, show i.1 + g - g = i.1 by omega, ↓reduceIte]
        by_cases hij : i.1 = j.1 - g
        · have h1 : i.1 + g = j.1 := by omega
          rw [if_pos hij, if_pos h1]; ring
        · have h1 : i.1 + g ≠ j.1 := by omega
          rw [if_neg hij, if_neg h1]; ring
    · simp only [hi, ↓reduceDIte]
      by_cases hj : j.1 < g
      · simp only [hj, ↓reduceDIte]
        let k0 : Fin (g + g) := ⟨i.1 - g, by omega⟩
        rw [finSumInt_single _ k0 (fun k hk => by
          by_cases hkg : k.1 < g
          · have hne : i.1 - g ≠ k.1 := fun h => hk (Fin.ext h.symm)
            simp [hkg, hne]
          · simp [realInvMat, hkg, hj])]
        simp only [k0, realInvMat, hj, ↓reduceDIte, show i.1 - g < g by omega, ↓reduceIte]
        split <;> ring
      · simp only [hj, ↓reduceDIte]
        let k1 : Fin (g + g) := ⟨i.1 - g, by omega⟩
        have hne : k1 ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp [k1] at this; omega
        rw [finSumInt_two _ k1 j hne (fun k hk1 hk2 => by
          by_cases hkg : k.1 < g
          · have hne1 : i.1 - g ≠ k.1 := fun h => hk1 (Fin.ext h.symm)
            simp [hkg, hne1]
          · have hne2 : k.1 ≠ j.1 := fun h => hk2 (Fin.ext h)
            simp [realInvMat, hkg, hj, hne2])]
        simp only [k1, realInvMat, hj, ↓reduceDIte, show i.1 - g < g by omega, ↓reduceIte]
        ring
  constructor
  · intro heq a b
    have h := congrFun (congrFun heq ⟨a.1 + g, by omega⟩) ⟨b.1 + g, by omega⟩
    rw [hentry] at h
    simp only [matNeg, sympJ, show ¬(a.1 + g < g) by omega, show ¬(b.1 + g < g) by omega,
      ↓reduceDIte, ↓reduceIte, show a.1 + g - g = a.1 by omega, show b.1 + g - g = b.1 by omega] at h
    have ha : (⟨a.1, a.2⟩ : Fin g) = a := Fin.ext rfl
    have hb : (⟨b.1, b.2⟩ : Fin g) = b := Fin.ext rfl
    rw [ha, hb] at h
    omega
  · intro hsym
    funext i j
    rw [hentry]
    simp only [matNeg, sympJ]
    by_cases hi : i.1 < g
    · by_cases hj : j.1 < g
      · simp [hi, hj]
      · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
        split <;> simp
    · by_cases hj : j.1 < g
      · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
        split <;> simp
      · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
        rw [hsym ⟨i.1 - g, by omega⟩ ⟨j.1 - g, by omega⟩]
        ring

private lemma part2 (g : Nat) (k : Type) [Field k] (h2 : ((2 : Int) : k) ≠ 0) :
    (∀ (H : Mat g Int) (Z : ComplexMat g k),
      IsRealPeriodFor H Z ↔ ∀ i j, ((2 : Int) : k) * Z.re i j = (H i j : k)) ∧
    (∀ Z : ComplexMat g k,
      IsRealPeriodFor (matZero g) Z ↔ IsPurelyImaginary Z) := by
  have h1 : ∀ (H : Mat g Int) (Z : ComplexMat g k),
      IsRealPeriodFor H Z ↔ ∀ i j, ((2 : Int) : k) * Z.re i j = (H i j : k) := by
    intro H Z
    constructor
    · intro h i j
      have hij := h i j
      have hcast : ((2 : Int) : k) = 1 + 1 := by norm_num
      rw [hcast]
      calc (1 + 1) * Z.re i j = Z.re i j + Z.re i j := by ring
        _ = (-Z.re i j + (H i j : k)) + Z.re i j := by rw [← hij]
        _ = (H i j : k) := by ring
    · intro h i j
      have hij := h i j
      have hcast : ((2 : Int) : k) = 1 + 1 := by norm_num
      rw [hcast] at hij
      calc Z.re i j = -Z.re i j + (1 + 1) * Z.re i j := by ring
        _ = -Z.re i j + (H i j : k) := by rw [hij]
  refine ⟨h1, fun Z => ?_⟩
  rw [h1 (matZero g) Z]
  constructor
  · intro h i j
    have hij := h i j
    simp only [matZero, Int.cast_zero] at hij
    exact (mul_eq_zero.mp hij).resolve_left h2
  · intro h i j
    simp only [matZero, Int.cast_zero, h i j, mul_zero]

private lemma isEvenMat_mul_left {g : Nat} (A H : Mat g Int) (hH : IsEvenMat H) :
    IsEvenMat (matMul A H) := by
  intro i j
  apply finSumInt_even
  intro k
  rcases hH k j with ⟨m, hm⟩
  exact ⟨A i k * m, by rw [hm]; ring⟩

private lemma isEvenMat_mul_right {g : Nat} (H A : Mat g Int) (hH : IsEvenMat H) :
    IsEvenMat (matMul H A) := by
  intro i j
  apply finSumInt_even
  intro k
  rcases hH i k with ⟨m, hm⟩
  exact ⟨m * A k j, by rw [hm]; ring⟩

private lemma part3 :
    (∀ (g : Nat) (A B H : Mat g Int), IsGLInt A →
      (IsEvenMat (sympAct A B H) ↔ IsEvenMat H)) ∧
    (∀ (g : Nat) (H : Mat g Int),
      (∃ B : Mat g Int, IsSymmetric B ∧ sympAct (matId g) B H = matZero g) ↔
      (IsSymmetric H ∧ IsEvenMat H)) := by
  constructor
  · intro g A B H ⟨Ainv, hinvL, _⟩
    constructor
    · intro hev
      have hAHA : IsEvenMat (matMul (matMul A H) (matTranspose A)) := by
        intro i j
        rcases hev i j with ⟨m, hm⟩
        simp only [sympAct, matAdd, matScale] at hm
        exact ⟨m - B i j, by omega⟩
      have hH_eq : H = matMul (matMul Ainv (matMul (matMul A H) (matTranspose A)))
          (matTranspose Ainv) := by
        rw [← matMul_assoc Ainv (matMul A H) (matTranspose A), ← matMul_assoc Ainv A H,
            hinvL, matMul_id_left, matMul_assoc H (matTranspose A) (matTranspose Ainv),
            ← matTranspose_mul Ainv A, hinvL, matTranspose_id, matMul_id_right]
      rw [hH_eq]
      exact isEvenMat_mul_right _ _ (isEvenMat_mul_left _ _ hAHA)
    · intro hH i j
      rcases isEvenMat_mul_right _ (matTranspose A) (isEvenMat_mul_left A H hH) i j with ⟨m, hm⟩
      refine ⟨m + B i j, ?_⟩
      simp only [sympAct, matAdd, matScale]
      rw [hm]; ring
  · intro g H
    have hact : ∀ B : Mat g Int, sympAct (matId g) B H = matAdd H (matScale 2 B) := by
      intro B
      simp only [sympAct, matMul_id_left, matTranspose_id, matMul_id_right]
    constructor
    · rintro ⟨B, hBsym, hzero⟩
      rw [hact] at hzero
      have hent : ∀ i j, H i j = -(2 * B i j) := by
        intro i j
        have h := congrFun (congrFun hzero i) j
        simp only [matAdd, matScale, matZero] at h
        omega
      refine ⟨fun i j => by rw [hent i j, hent j i, hBsym i j],
              fun i j => ⟨-B i j, by rw [hent i j]; ring⟩⟩
    · rintro ⟨hHsym, hHev⟩
      refine ⟨fun i j => -(H i j / 2), ?_, ?_⟩
      · intro i j; dsimp only; rw [hHsym i j]
      · rw [hact]
        funext i j
        simp only [matAdd, matScale, matZero]
        rcases hHev i j with ⟨m, hm⟩
        omega

private lemma part4 :
    (IsSymmetric rhombicH1 ∧
      ∀ A B : Mat 1 Int, IsGLInt A → sympAct A B rhombicH1 ≠ matZero 1) ∧
    (IsSymmetric nonDividingH2 ∧
      ∀ A B : Mat 2 Int, IsGLInt A → sympAct A B nonDividingH2 ≠ matZero 2) := by
  refine ⟨⟨fun _ _ => rfl, ?_⟩, ⟨?_, ?_⟩⟩
  · intro A B hGL hzero
    have hev : IsEvenMat (sympAct A B rhombicH1) := by
      rw [hzero]; exact fun _ _ => ⟨0, rfl⟩
    have h1 := (part3.1 1 A B rhombicH1 hGL).1 hev ⟨0, by omega⟩ ⟨0, by omega⟩
    rcases h1 with ⟨m, hm⟩
    simp only [rhombicH1] at hm
    omega
  · intro i j
    simp only [nonDividingH2]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro A B hGL hzero
    have hev : IsEvenMat (sympAct A B nonDividingH2) := by
      rw [hzero]; exact fun _ _ => ⟨0, rfl⟩
    have h1 := (part3.1 2 A B nonDividingH2 hGL).1 hev ⟨0, by omega⟩ ⟨1, by omega⟩
    rcases h1 with ⟨m, hm⟩
    simp only [nonDividingH2] at hm
    have hne : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [if_neg hne] at hm
    omega

end OMA.S_mo_101538_Proof

theorem OMA.solution : type_of% @OMA.S_mo_101538.main :=
  ⟨fun g H => ⟨OMA.S_mo_101538_Proof.part1_inv g H, OMA.S_mo_101538_Proof.part1_symp g H⟩,
   fun g k _ h2 => OMA.S_mo_101538_Proof.part2 g k h2,
   OMA.S_mo_101538_Proof.part3,
   OMA.S_mo_101538_Proof.part4⟩
