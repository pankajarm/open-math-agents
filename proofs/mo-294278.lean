import OMAStatements.S_mo_294278
import Mathlib

namespace OMA.W267

def RL : List (List ℤ) :=
  [[0,2,-2,0],
  [0,0,2,-2],
  [0,0,0,2],
  [1,-1,-1,-1],
  [-2,-2,0,0],
  [-2,0,-2,0],
  [-2,0,0,-2],
  [-2,0,0,0],
  [-2,0,0,2],
  [-2,0,2,0],
  [-2,2,0,0],
  [-1,-1,-1,-1],
  [-1,-1,-1,1],
  [-1,-1,1,-1],
  [-1,-1,1,1],
  [-1,1,-1,-1],
  [-1,1,-1,1],
  [-1,1,1,-1],
  [-1,1,1,1],
  [0,-2,-2,0],
  [0,-2,0,-2],
  [0,-2,0,0],
  [0,-2,0,2],
  [0,-2,2,0],
  [0,0,-2,-2],
  [0,0,-2,0],
  [0,0,-2,2],
  [0,0,0,-2],
  [0,0,2,0],
  [0,0,2,2],
  [0,2,0,-2],
  [0,2,0,0],
  [0,2,0,2],
  [0,2,2,0],
  [1,-1,-1,1],
  [1,-1,1,-1],
  [1,-1,1,1],
  [1,1,-1,-1],
  [1,1,-1,1],
  [1,1,1,-1],
  [1,1,1,1],
  [2,-2,0,0],
  [2,0,-2,0],
  [2,0,0,-2],
  [2,0,0,0],
  [2,0,0,2],
  [2,0,2,0],
  [2,2,0,0]]

def CL : List (List ℤ) :=
  [[0,1,-1,0],
  [0,0,1,-1],
  [0,0,0,2],
  [1,-1,-1,-1],
  [-1,-1,0,0],
  [-1,0,-1,0],
  [-1,0,0,-1],
  [-2,0,0,0],
  [-1,0,0,1],
  [-1,0,1,0],
  [-1,1,0,0],
  [-1,-1,-1,-1],
  [-1,-1,-1,1],
  [-1,-1,1,-1],
  [-1,-1,1,1],
  [-1,1,-1,-1],
  [-1,1,-1,1],
  [-1,1,1,-1],
  [-1,1,1,1],
  [0,-1,-1,0],
  [0,-1,0,-1],
  [0,-2,0,0],
  [0,-1,0,1],
  [0,-1,1,0],
  [0,0,-1,-1],
  [0,0,-2,0],
  [0,0,-1,1],
  [0,0,0,-2],
  [0,0,2,0],
  [0,0,1,1],
  [0,1,0,-1],
  [0,2,0,0],
  [0,1,0,1],
  [0,1,1,0],
  [1,-1,-1,1],
  [1,-1,1,-1],
  [1,-1,1,1],
  [1,1,-1,-1],
  [1,1,-1,1],
  [1,1,1,-1],
  [1,1,1,1],
  [1,-1,0,0],
  [1,0,-1,0],
  [1,0,0,-1],
  [2,0,0,0],
  [1,0,0,1],
  [1,0,1,0],
  [1,1,0,0]]

def SL : List (List ℕ) :=
  [[23,30,2,3,5,4,6,7,8,10,9,11,12,15,16,13,14,17,18,19,24,25,26,0,20,21,22,27,31,32,1,28,29,33,34,37,38,35,36,39,40,42,41,43,44,45,47,46],
  [30,26,28,3,4,6,5,7,9,8,10,11,13,12,14,15,17,16,18,20,19,21,23,22,24,27,1,25,2,29,0,31,33,32,35,34,36,37,39,38,40,41,43,42,44,46,45,47],
  [0,29,27,34,4,5,8,7,6,9,10,12,11,14,13,16,15,18,17,19,22,21,20,23,26,25,24,2,28,1,32,31,30,33,3,36,35,38,37,40,39,41,42,45,44,43,46,47],
  [0,1,34,18,4,5,6,11,19,20,24,7,12,13,21,15,25,27,3,8,9,14,22,23,10,16,26,17,35,41,30,37,42,43,2,28,36,31,38,39,44,29,32,33,40,45,46,47],
  [5,1,2,3,47,0,30,31,32,33,10,37,38,39,40,15,16,17,18,42,43,44,45,46,24,25,26,27,28,29,6,7,8,9,34,35,36,11,12,13,14,41,19,20,21,22,23,4],
  [47,6,2,3,23,46,1,28,29,9,33,35,36,13,14,39,40,17,18,41,20,21,22,4,43,44,45,27,7,8,30,31,32,10,34,11,12,37,38,15,16,19,42,24,25,26,5,0],
  [0,46,7,3,22,26,45,2,8,29,32,34,12,36,14,38,16,40,18,19,41,21,4,23,42,25,5,44,28,9,47,31,10,33,11,35,13,37,15,39,17,20,24,43,27,6,1,30],
  [0,1,2,11,41,42,43,44,45,46,47,3,34,35,36,37,38,39,40,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,12,13,14,15,16,17,18,4,5,6,7,8,9,10],
  [0,9,44,12,20,24,6,27,43,1,30,11,3,13,35,15,37,17,39,19,4,21,41,23,5,25,42,7,28,46,10,31,47,33,34,14,36,16,38,18,40,22,26,8,2,45,29,32],
  [10,43,2,13,19,5,24,25,26,42,0,11,12,3,34,15,16,37,38,4,20,21,22,41,6,7,8,27,44,45,30,31,32,47,14,35,36,17,18,39,40,23,9,1,28,29,46,33],
  [42,1,2,15,4,19,20,21,22,23,41,11,12,13,14,3,34,35,36,5,6,7,8,9,24,25,26,27,28,29,43,44,45,46,16,17,18,37,38,39,40,10,0,30,31,32,33,47],
  [0,1,12,44,29,32,33,18,8,9,10,40,2,28,14,31,16,17,7,45,46,36,22,23,47,38,26,39,13,4,30,15,5,6,34,35,21,37,25,27,11,41,42,43,3,19,20,24],
  [0,4,40,3,1,30,6,17,33,9,10,27,39,13,28,15,31,7,18,43,20,35,46,23,24,37,47,11,14,29,5,16,32,8,44,21,36,25,38,12,2,41,42,19,34,45,22,26],
  [6,47,14,3,26,5,0,16,8,32,10,25,12,38,2,15,7,31,18,19,42,34,22,45,24,11,4,37,40,29,30,17,9,33,21,44,36,27,13,39,28,41,20,43,35,23,46,1],
  [8,1,38,21,24,5,6,15,0,30,10,11,25,27,37,7,16,17,31,19,20,3,42,43,4,12,26,13,39,47,9,18,32,33,34,35,44,14,2,28,40,41,22,23,36,45,46,29],
  [45,1,16,3,4,22,23,14,8,9,29,21,12,13,7,36,2,28,18,19,20,11,5,6,41,34,26,35,17,10,46,40,32,33,25,27,15,44,38,39,31,24,42,43,37,0,30,47],
  [43,10,36,25,4,20,6,13,23,9,1,11,21,7,14,27,35,17,28,19,5,12,22,8,24,3,41,15,18,29,30,39,46,33,34,16,2,37,44,31,40,26,42,0,38,45,32,47],
  [0,41,18,27,4,5,19,12,8,22,26,11,7,21,14,25,16,34,2,6,20,13,9,23,24,15,10,3,36,29,42,38,32,45,17,35,28,37,31,44,40,1,30,43,39,33,46,47],
  [0,1,34,18,4,5,6,11,19,20,24,7,12,13,21,15,25,27,3,8,9,14,22,23,10,16,26,17,35,41,30,37,42,43,2,28,36,31,38,39,44,29,32,33,40,45,46,47],
  [0,20,2,39,9,10,6,7,8,4,5,17,18,13,14,15,16,11,12,33,1,28,29,23,30,31,32,27,21,22,24,25,26,19,40,35,36,37,38,3,34,46,47,43,44,45,41,42],
  [24,33,21,38,8,5,10,7,4,9,6,16,12,18,14,15,11,17,13,26,32,2,22,29,0,25,19,31,28,23,30,27,20,1,34,40,36,37,3,39,35,45,42,47,44,41,46,43],
  [19,1,2,37,10,5,6,7,8,9,4,15,16,17,18,11,12,13,14,0,30,31,32,33,24,25,26,27,28,29,20,21,22,23,38,39,40,3,34,35,36,47,42,43,44,45,46,41],
  [26,23,31,3,6,5,4,7,10,9,8,11,15,13,17,12,16,14,18,24,20,27,30,1,19,25,0,21,28,33,22,2,32,29,37,35,39,34,38,36,40,43,42,41,44,47,46,45],
  [23,30,2,3,5,4,6,7,8,10,9,11,12,15,16,13,14,17,18,19,24,25,26,0,20,21,22,27,31,32,1,28,29,33,34,37,38,35,36,39,40,42,41,43,44,45,47,46],
  [32,1,25,36,4,8,9,7,5,6,10,14,12,13,11,18,16,17,15,22,23,21,19,20,29,2,26,28,27,24,33,31,0,30,34,35,3,40,38,39,37,41,45,46,44,42,43,47],
  [33,24,2,35,4,9,6,7,8,5,10,13,14,11,12,17,18,15,16,23,20,21,22,19,1,28,29,27,25,26,30,31,32,0,36,3,34,39,40,37,38,41,46,43,44,45,42,47],
  [30,26,28,3,4,6,5,7,9,8,10,11,13,12,14,15,17,16,18,20,19,21,23,22,24,27,1,25,2,29,0,31,33,32,35,34,36,37,39,38,40,41,43,42,44,46,45,47],
  [0,29,27,34,4,5,8,7,6,9,10,12,11,14,13,16,15,18,17,19,22,21,20,23,26,25,24,2,28,1,32,31,30,33,3,36,35,38,37,40,39,41,42,45,44,43,46,47],
  [33,24,2,35,4,9,6,7,8,5,10,13,14,11,12,17,18,15,16,23,20,21,22,19,1,28,29,27,25,26,30,31,32,0,36,3,34,39,40,37,38,41,46,43,44,45,42,47],
  [32,1,25,36,4,8,9,7,5,6,10,14,12,13,11,18,16,17,15,22,23,21,19,20,29,2,26,28,27,24,33,31,0,30,34,35,3,40,38,39,37,41,45,46,44,42,43,47],
  [26,23,31,3,6,5,4,7,10,9,8,11,15,13,17,12,16,14,18,24,20,27,30,1,19,25,0,21,28,33,22,2,32,29,37,35,39,34,38,36,40,43,42,41,44,47,46,45],
  [19,1,2,37,10,5,6,7,8,9,4,15,16,17,18,11,12,13,14,0,30,31,32,33,24,25,26,27,28,29,20,21,22,23,38,39,40,3,34,35,36,47,42,43,44,45,46,41],
  [24,33,21,38,8,5,10,7,4,9,6,16,12,18,14,15,11,17,13,26,32,2,22,29,0,25,19,31,28,23,30,27,20,1,34,40,36,37,3,39,35,45,42,47,44,41,46,43],
  [0,20,2,39,9,10,6,7,8,4,5,17,18,13,14,15,16,11,12,33,1,28,29,23,30,31,32,27,21,22,24,25,26,19,40,35,36,37,38,3,34,46,47,43,44,45,41,42],
  [0,41,18,27,4,5,19,12,8,22,26,11,7,21,14,25,16,34,2,6,20,13,9,23,24,15,10,3,36,29,42,38,32,45,17,35,28,37,31,44,40,1,30,43,39,33,46,47],
  [43,10,36,25,4,20,6,13,23,9,1,11,21,7,14,27,35,17,28,19,5,12,22,8,24,3,41,15,18,29,30,39,46,33,34,16,2,37,44,31,40,26,42,0,38,45,32,47],
  [45,1,16,3,4,22,23,14,8,9,29,21,12,13,7,36,2,28,18,19,20,11,5,6,41,34,26,35,17,10,46,40,32,33,25,27,15,44,38,39,31,24,42,43,37,0,30,47],
  [8,1,38,21,24,5,6,15,0,30,10,11,25,27,37,7,16,17,31,19,20,3,42,43,4,12,26,13,39,47,9,18,32,33,34,35,44,14,2,28,40,41,22,23,36,45,46,29],
  [6,47,14,3,26,5,0,16,8,32,10,25,12,38,2,15,7,31,18,19,42,34,22,45,24,11,4,37,40,29,30,17,9,33,21,44,36,27,13,39,28,41,20,43,35,23,46,1],
  [0,4,40,3,1,30,6,17,33,9,10,27,39,13,28,15,31,7,18,43,20,35,46,23,24,37,47,11,14,29,5,16,32,8,44,21,36,25,38,12,2,41,42,19,34,45,22,26],
  [0,1,12,44,29,32,33,18,8,9,10,40,2,28,14,31,16,17,7,45,46,36,22,23,47,38,26,39,13,4,30,15,5,6,34,35,21,37,25,27,11,41,42,43,3,19,20,24],
  [42,1,2,15,4,19,20,21,22,23,41,11,12,13,14,3,34,35,36,5,6,7,8,9,24,25,26,27,28,29,43,44,45,46,16,17,18,37,38,39,40,10,0,30,31,32,33,47],
  [10,43,2,13,19,5,24,25,26,42,0,11,12,3,34,15,16,37,38,4,20,21,22,41,6,7,8,27,44,45,30,31,32,47,14,35,36,17,18,39,40,23,9,1,28,29,46,33],
  [0,9,44,12,20,24,6,27,43,1,30,11,3,13,35,15,37,17,39,19,4,21,41,23,5,25,42,7,28,46,10,31,47,33,34,14,36,16,38,18,40,22,26,8,2,45,29,32],
  [0,1,2,11,41,42,43,44,45,46,47,3,34,35,36,37,38,39,40,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,12,13,14,15,16,17,18,4,5,6,7,8,9,10],
  [0,46,7,3,22,26,45,2,8,29,32,34,12,36,14,38,16,40,18,19,41,21,4,23,42,25,5,44,28,9,47,31,10,33,11,35,13,37,15,39,17,20,24,43,27,6,1,30],
  [47,6,2,3,23,46,1,28,29,9,33,35,36,13,14,39,40,17,18,41,20,21,22,4,43,44,45,27,7,8,30,31,32,10,34,11,12,37,38,15,16,19,42,24,25,26,5,0],
  [5,1,2,3,47,0,30,31,32,33,10,37,38,39,40,15,16,17,18,42,43,44,45,46,24,25,26,27,28,29,6,7,8,9,34,35,36,11,12,13,14,41,19,20,21,22,23,4]]

def KL : List (List ℤ) :=
  [[1,0,0,0],
  [0,1,0,0],
  [0,0,1,0],
  [0,0,0,1],
  [-2,-3,-4,-2],
  [-1,-3,-4,-2],
  [-1,-2,-4,-2],
  [-1,-2,-3,-2],
  [-1,-2,-2,-2],
  [-1,-1,-2,-2],
  [0,-1,-2,-2],
  [-1,-2,-3,-1],
  [-1,-2,-2,-1],
  [-1,-1,-2,-1],
  [-1,-1,-1,-1],
  [0,-1,-2,-1],
  [0,-1,-1,-1],
  [0,0,-1,-1],
  [0,0,0,-1],
  [-1,-2,-2,0],
  [-1,-1,-2,0],
  [-1,-1,-1,0],
  [-1,-1,0,0],
  [-1,0,0,0],
  [0,-1,-2,0],
  [0,-1,-1,0],
  [0,-1,0,0],
  [0,0,-1,0],
  [0,1,1,0],
  [0,1,2,0],
  [1,1,0,0],
  [1,1,1,0],
  [1,1,2,0],
  [1,2,2,0],
  [0,0,1,1],
  [0,1,1,1],
  [0,1,2,1],
  [1,1,1,1],
  [1,1,2,1],
  [1,2,2,1],
  [1,2,3,1],
  [0,1,2,2],
  [1,1,2,2],
  [1,2,2,2],
  [1,2,3,2],
  [1,2,4,2],
  [1,3,4,2],
  [2,3,4,2]]

def DL : List (List ℤ) :=
  [[1,0,0,0],
  [0,1,0,0],
  [0,0,1,0],
  [0,0,0,1],
  [-2,-3,-2,-1],
  [-1,-3,-2,-1],
  [-1,-2,-2,-1],
  [-2,-4,-3,-2],
  [-1,-2,-1,-1],
  [-1,-1,-1,-1],
  [0,-1,-1,-1],
  [-2,-4,-3,-1],
  [-2,-4,-2,-1],
  [-2,-2,-2,-1],
  [-2,-2,-1,-1],
  [0,-2,-2,-1],
  [0,-2,-1,-1],
  [0,0,-1,-1],
  [0,0,0,-1],
  [-1,-2,-1,0],
  [-1,-1,-1,0],
  [-2,-2,-1,0],
  [-1,-1,0,0],
  [-1,0,0,0],
  [0,-1,-1,0],
  [0,-2,-1,0],
  [0,-1,0,0],
  [0,0,-1,0],
  [0,2,1,0],
  [0,1,1,0],
  [1,1,0,0],
  [2,2,1,0],
  [1,1,1,0],
  [1,2,1,0],
  [0,0,1,1],
  [0,2,1,1],
  [0,2,2,1],
  [2,2,1,1],
  [2,2,2,1],
  [2,4,2,1],
  [2,4,3,1],
  [0,1,1,1],
  [1,1,1,1],
  [1,2,1,1],
  [2,4,3,2],
  [1,2,2,1],
  [1,3,2,1],
  [2,3,2,1]]

def R (i : Fin 48) (k : Fin 4) : ℤ := (RL.getD i.1 []).getD k.1 0
def C (i : Fin 48) (k : Fin 4) : ℤ := (CL.getD i.1 []).getD k.1 0
def S (i j : Fin 48) : Fin 48 := ⟨((SL.getD i.1 []).getD j.1 0) % 48, Nat.mod_lt _ (by decide)⟩
def K (i : Fin 48) (t : Fin 4) : ℤ := (KL.getD i.1 []).getD t.1 0
def D (i : Fin 48) (t : Fin 4) : ℤ := (DL.getD i.1 []).getD t.1 0
def dt (a b : Fin 4 → ℤ) : ℤ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3
def Pr (i j : Fin 48) : ℤ := dt (C i) (R j) / 2

theorem h_pr : ∀ i j : Fin 48, dt (C i) (R j) = 2 * Pr i j := by decide +kernel
theorem h_two : ∀ i : Fin 48, Pr i i = 2 := by decide +kernel
theorem h_rt : ∀ i j : Fin 48, ∀ k : Fin 4, R j k - Pr i j * R i k = R (S i j) k := by decide +kernel
theorem h_co : ∀ i j : Fin 48, ∀ k : Fin 4, C j k - Pr j i * C i k = C (S i j) k := by decide +kernel
theorem h_inv : ∀ i j : Fin 48, S i (S i j) = j := by decide +kernel
theorem h_Rinj : ∀ i j : Fin 48, (∀ k, R i k = R j k) → i = j := by decide +kernel
theorem h_Cinj : ∀ i j : Fin 48, (∀ k, C i k = C j k) → i = j := by decide +kernel
theorem h_red : ∀ i j : Fin 48, (∀ k, R i k = R j k) ∨ (∀ k, R i k = - R j k) ∨
    ∃ k l : Fin 4, R i k * R j l - R i l * R j k ≠ 0 := by decide +kernel
theorem h_K : ∀ i : Fin 48, ∀ k : Fin 4,
    R i k = K i 0 * R 0 k + K i 1 * R 1 k + K i 2 * R 2 k + K i 3 * R 3 k := by decide +kernel
theorem h_D : ∀ i : Fin 48, ∀ k : Fin 4,
    C i k = D i 0 * C 0 k + D i 1 * C 1 k + D i 2 * C 2 k + D i 3 * C 3 k := by decide +kernel
theorem h_Ks : ∀ i : Fin 48, (∀ t, 0 ≤ K i t) ∨ (∀ t, K i t ≤ 0) := by decide +kernel
theorem h_Ds : ∀ i : Fin 48, (∀ t, 0 ≤ D i t) ∨ (∀ t, D i t ≤ 0) := by decide +kernel

abbrev M4 := Fin 4 → ℝ

noncomputable def rt (i : Fin 48) : M4 := fun k => (R i k : ℝ) / 2

noncomputable def co (i : Fin 48) : Module.Dual ℝ M4 where
  toFun x := ∑ k, (C i k : ℝ) * x k
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)

theorem co_apply (i : Fin 48) (x : M4) : co i x = ∑ k, (C i k : ℝ) * x k := rfl

theorem co_rt (i j : Fin 48) : co i (rt j) = (Pr i j : ℝ) := by
  have h : ((dt (C i) (R j) : ℤ) : ℝ) = ((2 * Pr i j : ℤ) : ℝ) := by rw [h_pr i j]
  simp only [dt] at h
  push_cast at h
  rw [co_apply, Fin.sum_univ_four]
  simp only [rt]
  linarith

theorem co_single (i : Fin 48) (k : Fin 4) : co i (Pi.single k 1) = (C i k : ℝ) := by
  rw [co_apply]
  simp [Pi.single_apply]

theorem rt_inj : Function.Injective rt := by
  intro i j h
  apply h_Rinj
  intro k
  have := congrFun h k
  simp only [rt] at this
  exact_mod_cast (by linarith : (R i k : ℝ) = R j k)

theorem co_inj : Function.Injective co := by
  intro i j h
  apply h_Cinj
  intro k
  have := LinearMap.congr_fun h (Pi.single k 1)
  rw [co_single, co_single] at this
  exact_mod_cast this

noncomputable def P : RootPairing (Fin 48) ℝ M4 (Module.Dual ℝ M4) where
  toLinearMap := Module.Dual.eval ℝ M4
  root := ⟨rt, rt_inj⟩
  coroot := ⟨co, co_inj⟩
  root_coroot_two i := by
    simp only [Function.Embedding.coeFn_mk, Module.Dual.eval_apply, co_rt, h_two]
    norm_num
  reflectionPerm i := ⟨S i, S i, fun j => h_inv i j, fun j => h_inv i j⟩
  reflectionPerm_root i j := by
    simp only [Function.Embedding.coeFn_mk, Module.Dual.eval_apply, co_rt, Equiv.coe_fn_mk]
    funext k
    have h : ((R j k - Pr i j * R i k : ℤ) : ℝ) = ((R (S i j) k : ℤ) : ℝ) := by rw [h_rt i j k]
    push_cast at h
    simp only [rt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h / 2
  reflectionPerm_coroot i j := by
    simp only [Function.Embedding.coeFn_mk, Module.Dual.eval_apply, co_rt, Equiv.coe_fn_mk]
    refine LinearMap.ext fun x => ?_
    have h : ∀ k, ((C j k - Pr j i * C i k : ℤ) : ℝ) = ((C (S i j) k : ℤ) : ℝ) := fun k => by
      rw [h_co i j k]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, co_apply, Fin.sum_univ_four, smul_eq_mul]
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    push_cast at h0 h1 h2 h3
    rw [← h0, ← h1, ← h2, ← h3]
    ring

theorem P_root (i : Fin 48) : P.root i = rt i := rfl
theorem P_coroot (i : Fin 48) : P.coroot i = co i := rfl
theorem P_coroot' (i : Fin 48) (x : M4) : P.coroot' i x = co i x := rfl

theorem vR00 : R 0 0 = 0 := by decide
theorem vC00 : C 0 0 = 0 := by decide
theorem vR01 : R 0 1 = 2 := by decide
theorem vC01 : C 0 1 = 1 := by decide
theorem vR02 : R 0 2 = -2 := by decide
theorem vC02 : C 0 2 = -1 := by decide
theorem vR03 : R 0 3 = 0 := by decide
theorem vC03 : C 0 3 = 0 := by decide
theorem vR10 : R 1 0 = 0 := by decide
theorem vC10 : C 1 0 = 0 := by decide
theorem vR11 : R 1 1 = 0 := by decide
theorem vC11 : C 1 1 = 0 := by decide
theorem vR12 : R 1 2 = 2 := by decide
theorem vC12 : C 1 2 = 1 := by decide
theorem vR13 : R 1 3 = -2 := by decide
theorem vC13 : C 1 3 = -1 := by decide
theorem vR20 : R 2 0 = 0 := by decide
theorem vC20 : C 2 0 = 0 := by decide
theorem vR21 : R 2 1 = 0 := by decide
theorem vC21 : C 2 1 = 0 := by decide
theorem vR22 : R 2 2 = 0 := by decide
theorem vC22 : C 2 2 = 0 := by decide
theorem vR23 : R 2 3 = 2 := by decide
theorem vC23 : C 2 3 = 2 := by decide
theorem vR30 : R 3 0 = 1 := by decide
theorem vC30 : C 3 0 = 1 := by decide
theorem vR31 : R 3 1 = -1 := by decide
theorem vC31 : C 3 1 = -1 := by decide
theorem vR32 : R 3 2 = -1 := by decide
theorem vC32 : C 3 2 = -1 := by decide
theorem vR33 : R 3 3 = -1 := by decide
theorem vC33 : C 3 3 = -1 := by decide

theorem tn (a : ℤ) (h : 0 ≤ a) : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg h

instance P_cryst : P.IsCrystallographic := ⟨fun i j => ⟨Pr j i, by
  change (algebraMap ℤ ℝ (Pr j i)) = co j (rt i)
  rw [co_rt]; simp⟩⟩

instance P_red : P.IsReduced := by
  constructor
  intro i j hli
  rcases h_red i j with h | h | ⟨k, l, h⟩
  · left; rw [P_root, P_root]; funext k; simp only [rt]; rw [h k]
  · right; rw [P_root, P_root]; funext k; simp only [rt, Pi.neg_apply]; rw [h k]; push_cast; ring
  · exfalso; apply hli; rw [LinearIndependent.pair_iff]; intro s t hst
    have hk := congrFun hst k
    have hl := congrFun hst l
    simp only [P_root, rt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk hl
    have hm : ((R i k * R j l - R i l * R j k : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h
    push_cast at hm
    have e1 : s * ((R i k : ℝ) * R j l - R i l * R j k) = 0 := by
      linear_combination (R j l : ℝ) * 2 * hk - (R j k : ℝ) * 2 * hl
    have e2 : t * ((R i k : ℝ) * R j l - R i l * R j k) = 0 := by
      linear_combination (R i k : ℝ) * 2 * hl - (R i l : ℝ) * 2 * hk
    exact ⟨(mul_eq_zero.1 e1).resolve_right hm, (mul_eq_zero.1 e2).resolve_right hm⟩

theorem memc {V : Type} [AddCommMonoid V] (T : Set V) (a b c d : ℕ) (x0 x1 x2 x3 : V)
    (h0 : x0 ∈ T) (h1 : x1 ∈ T) (h2 : x2 ∈ T) (h3 : x3 ∈ T) :
    a • x0 + b • x1 + c • x2 + d • x3 ∈ AddSubmonoid.closure T := by
  have hs : T ⊆ AddSubmonoid.closure T := AddSubmonoid.subset_closure
  exact add_mem (add_mem (add_mem (nsmul_mem (hs h0) a)
    (nsmul_mem (hs h1) b)) (nsmul_mem (hs h2) c))
    (nsmul_mem (hs h3) d)

theorem rt_decomp (i : Fin 48) (k : Fin 4) : rt i k = (K i 0 : ℝ) * rt 0 k + (K i 1 : ℝ) * rt 1 k
    + (K i 2 : ℝ) * rt 2 k + (K i 3 : ℝ) * rt 3 k := by
  have h : ((R i k : ℤ) : ℝ) = ((K i 0 * R 0 k + K i 1 * R 1 k + K i 2 * R 2 k + K i 3 * R 3 k : ℤ) : ℝ) := by
    rw [← h_K i k]
  push_cast at h
  simp only [rt]
  linear_combination h / 2

theorem co_decomp (i : Fin 48) (x : M4) : co i x = (D i 0 : ℝ) * co 0 x + (D i 1 : ℝ) * co 1 x
    + (D i 2 : ℝ) * co 2 x + (D i 3 : ℝ) * co 3 x := by
  have h : ∀ k, ((C i k : ℤ) : ℝ) = ((D i 0 * C 0 k + D i 1 * C 1 k + D i 2 * C 2 k + D i 3 * C 3 k : ℤ) : ℝ) :=
    fun k => by rw [← h_D i k]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  push_cast at h0 h1 h2 h3
  simp only [co_apply, Fin.sum_univ_four]
  linear_combination x 0 * h0 + x 1 * h1 + x 2 * h2 + x 3 * h3

theorem mem4 (V : Type) (f : Fin 48 → V) (t : Fin 48) (ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) :
    f t ∈ f '' ((({0, 1, 2, 3} : Finset (Fin 48)) : Set (Fin 48))) := by
  apply Set.mem_image_of_mem
  rcases ht with rfl | rfl | rfl | rfl <;> simp

noncomputable def B : P.Base where
  support := {0, 1, 2, 3}
  linearIndepOn_root := by
    rw [linearIndepOn_finset_iff]
    intro f hf
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at hf
    have h0 := congrFun hf 0
    have h1 := congrFun hf 1
    have h2 := congrFun hf 2
    have h3 := congrFun hf 3
    simp only [P_root, rt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vR00, vC00, vR01, vC01, vR02, vC02, vR03, vC03, vR10, vC10, vR11, vC11, vR12, vC12, vR13, vC13, vR20, vC20, vR21, vC21, vR22, vC22, vR23, vC23, vR30, vC30, vR31, vC31, vR32, vC32, vR33, vC33] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> linarith
  linearIndepOn_coroot := by
    rw [linearIndepOn_finset_iff]
    intro f hf
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at hf
    have h0 := LinearMap.congr_fun hf (Pi.single 0 1)
    have h1 := LinearMap.congr_fun hf (Pi.single 1 1)
    have h2 := LinearMap.congr_fun hf (Pi.single 2 1)
    have h3 := LinearMap.congr_fun hf (Pi.single 3 1)
    simp only [P_coroot, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      co_single, vR00, vC00, vR01, vC01, vR02, vC02, vR03, vC03, vR10, vC10, vR11, vC11, vR12, vC12, vR13, vC13, vR20, vC20, vR21, vC21, vR22, vC22, vR23, vC23, vR30, vC30, vR31, vC31, vR32, vC32, vR33, vC33] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> linarith
  root_mem_or_neg_mem i := by
    rcases h_Ks i with h | h
    · left
      have e : P.root i = (K i 0).toNat • P.root 0 + (K i 1).toNat • P.root 1 +
          (K i 2).toNat • P.root 2 + (K i 3).toNat • P.root 3 := by
        funext k
        simp only [P_root, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, tn _ (h 0), tn _ (h 1),
          tn _ (h 2), tn _ (h 3)]
        exact rt_decomp i k
      rw [e]
      exact memc _ _ _ _ _ _ _ _ _ (mem4 _ _ _ (by simp)) (mem4 _ _ _ (by simp))
        (mem4 _ _ _ (by simp)) (mem4 _ _ _ (by simp))
    · right
      have e : -P.root i = (-K i 0).toNat • P.root 0 + (-K i 1).toNat • P.root 1 +
          (-K i 2).toNat • P.root 2 + (-K i 3).toNat • P.root 3 := by
        funext k
        simp only [P_root, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Pi.mul_apply, Pi.natCast_apply,
          tn _ (neg_nonneg.2 (h 0)), tn _ (neg_nonneg.2 (h 1)),
          tn _ (neg_nonneg.2 (h 2)), tn _ (neg_nonneg.2 (h 3))]
        rw [rt_decomp i k]; push_cast; ring
      rw [e]
      exact memc _ _ _ _ _ _ _ _ _ (mem4 _ _ _ (by simp)) (mem4 _ _ _ (by simp))
        (mem4 _ _ _ (by simp)) (mem4 _ _ _ (by simp))
  coroot_mem_or_neg_mem i := by
    rcases h_Ds i with h | h
    · left
      have e : P.coroot i = (D i 0).toNat • P.coroot 0 + (D i 1).toNat • P.coroot 1 +
          (D i 2).toNat • P.coroot 2 + (D i 3).toNat • P.coroot 3 := by
        refine LinearMap.ext fun x => ?_
        simp only [P_coroot, LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul, tn _ (h 0),
          tn _ (h 1), tn _ (h 2), tn _ (h 3)]
        exact co_decomp i x
      rw [e]
      exact memc _ _ _ _ _ _ _ _ _ (mem4 _ _ _ (by simp)) (mem4 _ _ _ (by simp))
        (mem4 _ _ _ (by simp)) (mem4 _ _ _ (by simp))
    · right
      have e : -P.coroot i = (-D i 0).toNat • P.coroot 0 + (-D i 1).toNat • P.coroot 1 +
          (-D i 2).toNat • P.coroot 2 + (-D i 3).toNat • P.coroot 3 := by
        refine LinearMap.ext fun x => ?_
        simp only [P_coroot, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
          nsmul_eq_mul, tn _ (neg_nonneg.2 (h 0)), tn _ (neg_nonneg.2 (h 1)),
          tn _ (neg_nonneg.2 (h 2)), tn _ (neg_nonneg.2 (h 3))]
        rw [co_decomp i x]; push_cast; ring
      rw [e]
      exact memc _ _ _ _ _ _ _ _ _ (mem4 _ _ _ (by simp)) (mem4 _ _ _ (by simp))
        (mem4 _ _ _ (by simp)) (mem4 _ _ _ (by simp))

noncomputable def u : M4 := rt 0 + (2 : ℝ) • rt 1 + (2 : ℝ) • rt 2

theorem co_u (i : Fin 48) : co i u = ((Pr i 0 + 2 * Pr i 1 + 2 * Pr i 2 : ℤ) : ℝ) := by
  simp only [u, map_add, map_smul, co_rt, smul_eq_mul]
  push_cast; ring

end OMA.W267

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294278.main) := by
  intro h
  have hsub : ({0, 1, 2} : Finset (Fin 48)) ⊆ OMA.W267.B.support := by
    show ({0, 1, 2} : Finset (Fin 48)) ⊆ {0, 1, 2, 3}
    decide
  have hspan : OMA.W267.u ∈ Submodule.span ℝ
      ((fun i => OMA.W267.P.root i) '' (({0, 1, 2} : Finset (Fin 48)) : Set (Fin 48))) := by
    have hs : ∀ t : Fin 48, (t = 0 ∨ t = 1 ∨ t = 2) → OMA.W267.rt t ∈ Submodule.span ℝ
        ((fun i => OMA.W267.P.root i) '' (({0, 1, 2} : Finset (Fin 48)) : Set (Fin 48))) := by
      intro t ht
      apply Submodule.subset_span
      refine ⟨t, ?_, rfl⟩
      rcases ht with rfl | rfl | rfl <;> simp
    exact Submodule.add_mem _ (Submodule.add_mem _ (hs 0 (by simp))
      (Submodule.smul_mem _ _ (hs 1 (by simp)))) (Submodule.smul_mem _ _ (hs 2 (by simp)))
  have hcond : ∀ i ∈ ({0, 1, 2} : Finset (Fin 48)),
      OMA.W267.P.coroot' i OMA.W267.u = if i = 1 then (1 : ℝ) else 0 := by
    intro i hi
    rw [OMA.W267.P_coroot', OMA.W267.co_u]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · have e : OMA.W267.Pr 0 0 + 2 * OMA.W267.Pr 0 1 + 2 * OMA.W267.Pr 0 2 = 0 := by decide
      rw [e]; simp
    · have e : OMA.W267.Pr 1 0 + 2 * OMA.W267.Pr 1 1 + 2 * OMA.W267.Pr 1 2 = 1 := by decide
      rw [e]; simp
    · have e : OMA.W267.Pr 2 0 + 2 * OMA.W267.Pr 2 1 + 2 * OMA.W267.Pr 2 2 = 0 := by decide
      rw [e]; simp
  have h3 : (3 : Fin 48) ∈ OMA.W267.B.support := by
    show (3 : Fin 48) ∈ ({0, 1, 2, 3} : Finset (Fin 48))
    decide
  have hfin := h (Fin 48) OMA.W267.M4 (Module.Dual ℝ OMA.W267.M4) OMA.W267.P OMA.W267.B {0, 1, 2} 1
    OMA.W267.u hsub (by decide) hspan hcond 3 h3
  rw [OMA.W267.P_coroot', OMA.W267.co_u] at hfin
  have e : OMA.W267.Pr 3 0 + 2 * OMA.W267.Pr 3 1 + 2 * OMA.W267.Pr 3 2 = -2 := by decide
  rw [e] at hfin
  norm_num at hfin
