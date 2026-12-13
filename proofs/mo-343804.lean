import OMAStatements.S_mo_343804
import Mathlib

namespace W20h
open OMA.S_mo_343804

theorem four_ne {K : Type} [Field K] (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have : (4 : K) = 2 * 2 := by norm_num
  rw [this]; exact mul_ne_zero h2 h2

theorem q_assoc (K : Type) [Field K] (x y z : Fin 4 → K) :
    quatMul (quatMul x y) z = quatMul x (quatMul y z) := by
  funext r
  fin_cases r <;> simp [quatMul] <;> ring

theorem q_one (K : Type) [Field K] (x : Fin 4 → K) :
    quatMul quatOne x = x ∧ quatMul x quatOne = x := by
  constructor <;> funext r <;> fin_cases r <;> simp [quatMul, quatOne]

theorem q_center (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (x : Fin 4 → K) :
    (∀ y : Fin 4 → K, quatMul x y = quatMul y x) ↔ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  constructor
  · intro h
    have e1 := congrFun (h (quatBasis 1)) 2
    have e2 := congrFun (h (quatBasis 1)) 3
    have e3 := congrFun (h (quatBasis 2)) 3
    simp [quatMul, quatBasis] at e1 e2 e3
    refine ⟨?_, ?_, ?_⟩
    · have : (2 : K) * x 1 = 0 := by linear_combination e3
      exact (mul_eq_zero.mp this).resolve_left h2
    · have : (2 : K) * x 2 = 0 := by linear_combination -e2
      exact (mul_eq_zero.mp this).resolve_left h2
    · have : (2 : K) * x 3 = 0 := by linear_combination e1
      exact (mul_eq_zero.mp this).resolve_left h2
  · rintro ⟨h1, h2', h3⟩ y
    funext r
    fin_cases r <;> simp [quatMul, h1, h2', h3] <;> ring

set_option maxHeartbeats 8000000 in
theorem q_envel (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatEnvel (quatEnvelInv T) = T ∧ quatEnvelInv (quatEnvel T) = T := by
  have h4 := four_ne h2
  constructor
  · funext r c
    fin_cases r <;> fin_cases c <;>
      simp [quatEnvel, quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis] <;>
      field_simp <;> ring
  · funext r c
    fin_cases r <;> fin_cases c <;>
      simp [quatEnvel, quatEnvelInv, Fin.sum_univ_four, quatMul, quatBasis] <;>
      field_simp <;> ring

theorem q_sep (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    (fun r => ∑ a : Fin 4, ∑ b : Fin 4,
          quatSepIdem (K := K) a b * quatMul (quatBasis a) (quatBasis b) r) = quatOne := by
  have h4 := four_ne h2
  funext r
  fin_cases r <;> simp [Fin.sum_univ_four, quatSepIdem, quatMul, quatBasis, quatOne] <;>
    field_simp <;> ring

set_option maxHeartbeats 4000000 in
theorem q_sepc (K : Type) [Field K] (x : Fin 4 → K) (p q : Fin 4) :
    (∑ a : Fin 4, ∑ b : Fin 4,
          x a * quatSepIdem (K := K) b q * quatMul (quatBasis a) (quatBasis b) p) =
        (∑ a : Fin 4, ∑ b : Fin 4,
          quatSepIdem (K := K) p a * x b * quatMul (quatBasis a) (quatBasis b) q) := by
  fin_cases p <;> fin_cases q <;>
    simp [Fin.sum_univ_four, quatSepIdem, quatMul, quatBasis] <;> ring

set_option maxHeartbeats 8000000 in
theorem q_b1b2 (K : Type) [Field K] (U : Fin 4 → Fin 4 → Fin 4 → K) : quatB1 (quatB2 U) = 0 := by
  funext r
  fin_cases r <;> simp [quatB1, quatB2, Fin.sum_univ_four, quatMul, quatBasis] <;> ring

theorem q_trd (K : Type) [Field K] (T : Fin 4 → Fin 4 → K) : quatTrd (quatB1 T) = 0 := by
  simp [quatTrd, quatB1, Fin.sum_univ_four, quatMul, quatBasis]

set_option maxHeartbeats 4000000 in
theorem q_s0 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (x : Fin 4 → K) :
    quatB1 (quatS0 x) = x - x 0 • quatOne := by
  have h4 := four_ne h2
  funext r
  fin_cases r <;>
    simp [quatB1, quatS0, quatSepIdem, Fin.sum_univ_four, quatMul, quatBasis, quatOne] <;>
    field_simp <;> ring

set_option maxHeartbeats 16000000 in
theorem q_s1 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (T : Fin 4 → Fin 4 → K) :
    quatB2 (quatS1 T) + quatS0 (quatB1 T) = T := by
  have h4 := four_ne h2
  funext p q
  fin_cases p <;> fin_cases q <;>
    simp [quatB2, quatS1, quatS0, quatB1, quatSepIdem, Fin.sum_univ_four, quatMul,
      quatBasis] <;>
    field_simp <;> ring

theorem part1 : ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      (∀ x y z : Fin 4 → K, quatMul (quatMul x y) z = quatMul x (quatMul y z)) ∧
      (∀ x : Fin 4 → K, quatMul quatOne x = x ∧ quatMul x quatOne = x) ∧
      (∀ x : Fin 4 → K, (∀ y : Fin 4 → K, quatMul x y = quatMul y x) ↔
        x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0) ∧
      (∀ T : Fin 4 → Fin 4 → K, quatEnvel (quatEnvelInv T) = T ∧ quatEnvelInv (quatEnvel T) = T) ∧
      ((fun r => ∑ a : Fin 4, ∑ b : Fin 4,
          quatSepIdem (K := K) a b * quatMul (quatBasis a) (quatBasis b) r) = quatOne) ∧
      (∀ x : Fin 4 → K, ∀ p q : Fin 4,
        (∑ a : Fin 4, ∑ b : Fin 4,
          x a * quatSepIdem (K := K) b q * quatMul (quatBasis a) (quatBasis b) p) =
        (∑ a : Fin 4, ∑ b : Fin 4,
          quatSepIdem (K := K) p a * x b * quatMul (quatBasis a) (quatBasis b) q)) ∧
      (∀ U : Fin 4 → Fin 4 → Fin 4 → K, quatB1 (quatB2 U) = 0) ∧
      (∀ T : Fin 4 → Fin 4 → K, quatTrd (quatB1 T) = 0) ∧
      (∀ x : Fin 4 → K, quatB1 (quatS0 x) = x - x 0 • quatOne) ∧
      (∀ T : Fin 4 → Fin 4 → K, quatB2 (quatS1 T) + quatS0 (quatB1 T) = T) := by
  intro K _ h2
  exact ⟨q_assoc K, q_one K, q_center K h2, q_envel K h2, q_sep K h2, q_sepc K, q_b1b2 K,
    q_trd K, q_s0 K h2, q_s1 K h2⟩

set_option maxHeartbeats 4000000 in
theorem c_hom (K : Type) [Field K] (x y : Fin 4 → Fin 2 → K) :
    quatCplxToMat2 (quatCplxMul x y) = cplxMatMul (quatCplxToMat2 x) (quatCplxToMat2 y) := by
  funext i j t
  fin_cases i <;> fin_cases j <;> fin_cases t <;>
    simp [quatCplxToMat2, quatCplxMul, cplxMatMul, cplxMul] <;> ring

theorem c_left (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (x : Fin 4 → Fin 2 → K) :
    mat2ToQuatCplx (quatCplxToMat2 x) = x := by
  funext r t
  fin_cases r <;> fin_cases t <;>
    simp [mat2ToQuatCplx, quatCplxToMat2, cplxMul] <;> field_simp <;> ring

theorem c_right (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (A : Fin 2 → Fin 2 → Fin 2 → K) :
    quatCplxToMat2 (mat2ToQuatCplx A) = A := by
  funext i j t
  fin_cases i <;> fin_cases j <;> fin_cases t <;>
    simp [mat2ToQuatCplx, quatCplxToMat2, cplxMul] <;> field_simp <;> ring

theorem part2 : ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      (∀ x y : Fin 4 → Fin 2 → K,
        quatCplxToMat2 (quatCplxMul x y) = cplxMatMul (quatCplxToMat2 x) (quatCplxToMat2 y)) ∧
      (∀ x : Fin 4 → Fin 2 → K, mat2ToQuatCplx (quatCplxToMat2 x) = x) ∧
      (∀ A : Fin 2 → Fin 2 → Fin 2 → K, quatCplxToMat2 (mat2ToQuatCplx A) = A) := by
  intro K _ h2
  exact ⟨c_hom K, c_left K h2, c_right K h2⟩

end W20h

namespace W20h
open OMA.S_mo_343804

theorem m_b1b2 (R : Type) [CommRing R] (n : ℕ)
    (U : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R) : matB1 (matB2 U) = 0 := by
  funext a d
  simp only [matB1, matB2, Pi.zero_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hA : ∑ b : Fin n, ∑ e : Fin n, U a e e b b d = ∑ b : Fin n, ∑ e : Fin n, U a b b e e d :=
    Finset.sum_comm
  have hB : ∑ b : Fin n, ∑ e : Fin n, U e b b d a e = ∑ b : Fin n, ∑ e : Fin n, U b e e d a b :=
    Finset.sum_comm
  have hC : ∑ b : Fin n, ∑ e : Fin n, U b d a e e b = ∑ b : Fin n, ∑ e : Fin n, U e d a b b e :=
    Finset.sum_comm
  linear_combination hA + hB + hC

theorem m_tr0b1 (R : Type) [CommRing R] (n : ℕ) (T : Fin n → Fin n → Fin n → Fin n → R) :
    matTr0 (matB1 T) = 0 := by
  simp only [matTr0, matB1, Finset.sum_sub_distrib]
  have hA : ∑ a : Fin n, ∑ b : Fin n, T a b b a = ∑ a : Fin n, ∑ b : Fin n, T b a a b :=
    Finset.sum_comm
  linear_combination hA

theorem m_tr1b2 (R : Type) [CommRing R] (n : ℕ)
    (U : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R) : matTr1 (matB2 U) = matTr2 U := by
  simp only [matTr1, matTr2, matB2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ a : Fin n, ∑ b : Fin n, ∑ e : Fin n, U a e e b b a
      = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, U a b b c c a :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
  have h3 : ∑ a : Fin n, ∑ b : Fin n, ∑ e : Fin n, U e b b a a e
      = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, U a b b c c a := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
  linear_combination h1 + h3

theorem m_iota (R : Type) [CommRing R] (n : ℕ) (hn : 1 ≤ n) (r : R) :
    matTr0 (matIota0 hn r) = r ∧ matTr1 (matIota1 hn r) = r := by
  constructor
  · simp [matTr0, matIota0]
  · simp only [matTr1, matIota1]
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem m_h0 (R : Type) [CommRing R] (n : ℕ) (hn : 1 ≤ n) (A : Fin n → Fin n → R) :
    matB1 (matH0 hn A) = A - matIota0 hn (matTr0 A) := by
  funext a d
  simp only [matB1, matH0, matIota0, matTr0, Pi.sub_apply, Finset.sum_sub_distrib, and_self]
  rw [Finset.sum_ite_eq' Finset.univ (⟨0, hn⟩ : Fin n) (fun _ => A a d)]
  by_cases ha : a = ⟨0, hn⟩ <;> by_cases hd : d = ⟨0, hn⟩ <;> simp [ha, hd]

theorem m_h1 (R : Type) [CommRing R] (n : ℕ) (hn : 1 ≤ n)
    (T : Fin n → Fin n → Fin n → Fin n → R) : matB2 (matH1 hn T) + matH0 hn (matB1 T) = T := by
  funext a d e f
  simp only [matB2, matH1, matH0, matB1, Pi.add_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, and_self]
  rw [Finset.sum_ite_eq' Finset.univ (⟨0, hn⟩ : Fin n) (fun _ => T a d e f)]
  by_cases hde : d = ⟨0, hn⟩ ∧ e = ⟨0, hn⟩
  · simp only [hde, and_self, if_true, Finset.mem_univ]
    ring
  · simp only [hde, if_false, if_true, Finset.sum_const_zero, Finset.mem_univ]
    ring

theorem part3 : ∀ (R : Type) [CommRing R] (n : ℕ) (hn : 1 ≤ n),
      (∀ U : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R, matB1 (matB2 U) = 0) ∧
      (∀ T : Fin n → Fin n → Fin n → Fin n → R, matTr0 (matB1 T) = 0) ∧
      (∀ U : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → R, matTr1 (matB2 U) = matTr2 U) ∧
      (∀ r : R, matTr0 (matIota0 hn r) = r ∧ matTr1 (matIota1 hn r) = r) ∧
      (∀ A : Fin n → Fin n → R, matB1 (matH0 hn A) = A - matIota0 hn (matTr0 A)) ∧
      (∀ T : Fin n → Fin n → Fin n → Fin n → R,
        matB2 (matH1 hn T) + matH0 hn (matB1 T) = T) := by
  intro R _ n hn
  exact ⟨m_b1b2 R n, m_tr0b1 R n, m_tr1b2 R n, m_iota R n hn, m_h0 R n hn, m_h1 R n hn⟩

end W20h

theorem OMA.solution : type_of% @OMA.S_mo_343804.main :=
  ⟨W20h.part1, W20h.part2, W20h.part3⟩
