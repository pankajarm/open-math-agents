import OMAStatements.S_mo_207100
import Mathlib

namespace W41G
open OMA.S_mo_207100
open scoped Matrix

def φ (z : CInt) : GaussianInt := ⟨z.re, z.im⟩

lemma φ_inj {z w : CInt} (h : φ z = φ w) : z = w := by
  cases z; cases w
  simp only [φ, Zsqrtd.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1; subst h2; rfl

@[simp] lemma φ_add (z w : CInt) : φ (CInt.add z w) = φ z + φ w := by
  ext <;> simp [φ, CInt.add]
@[simp] lemma φ_mul (z w : CInt) : φ (CInt.mul z w) = φ z * φ w := by
  ext <;> simp [φ, CInt.mul] <;> ring
@[simp] lemma φ_zero : φ CInt.zero = 0 := by ext <;> simp [φ, CInt.zero]
@[simp] lemma φ_one : φ CInt.one = 1 := by ext <;> simp [φ, CInt.one]
@[simp] lemma φ_ofInt (k : Int) : φ (CInt.ofInt k) = (k : GaussianInt) := by
  ext <;> simp [φ, CInt.ofInt]
@[simp] lemma φ_conj (z : CInt) : φ (CInt.conj z) = star (φ z) := by
  ext <;> simp [φ, CInt.conj]
@[simp] lemma φ_sum (n : Nat) (f : Fin n → CInt) : φ (sumCInt n f) = ∑ i, φ (f i) := by
  induction n with
  | zero => simp [sumCInt]
  | succ k ih =>
    simp only [sumCInt, φ_add, ih, Fin.sum_univ_castSucc]
    rfl
lemma φ_normSq (z : CInt) : φ z * star (φ z) = ((CInt.normSq z : ℤ) : GaussianInt) := by
  ext <;> simp [φ, CInt.normSq] <;> ring

def M {n : Nat} (A : Mat n) : Matrix (Fin n) (Fin n) GaussianInt := Matrix.of fun j k => φ (A j k)
@[simp] lemma M_apply {n : Nat} (A : Mat n) (j k : Fin n) : M A j k = φ (A j k) := rfl
lemma M_ext {n : Nat} {A B : Mat n} (h : M A = M B) : A = B := by
  funext j k; exact φ_inj (by rw [← M_apply, h, M_apply])
lemma M_mul {n : Nat} (A B : Mat n) : M (matMul A B) = M A * M B := by
  refine Matrix.ext fun j k => ?_; simp [matMul, Matrix.mul_apply]
lemma M_adj {n : Nat} (A : Mat n) : M (matAdj A) = (M A)ᴴ := by
  refine Matrix.ext fun j k => ?_; simp [matAdj, Matrix.conjTranspose_apply]
lemma M_one (n : Nat) : M (matOne n) = 1 := by
  refine Matrix.ext fun j k => ?_; by_cases h : j = k <;> simp [matOne, Matrix.one_apply, h]
lemma M_smul {n : Nat} (s : CInt) (A : Mat n) : M (matSmul s A) = φ s • M A := by
  refine Matrix.ext fun j k => ?_; simp [matSmul]
lemma tr_M {n : Nat} (A : Mat n) : φ (matTrace A) = Matrix.trace (M A) := by
  simp [matTrace, Matrix.trace]
lemma M_expDiag {n : Nat} (A : Mat n) :
    M (expDiag A) = Matrix.diagonal (fun j => φ (A j j)) := by
  refine Matrix.ext fun j k => ?_; by_cases h : j = k <;> simp [expDiag, Matrix.diagonal_apply, h]
lemma M_pow {n : Nat} (A : Mat n) (L : Nat) : M (matPow A L) = (M A) ^ L := by
  induction L with
  | zero => simp [matPow, M_one]
  | succ L ih => rw [matPow, M_mul, ih, pow_succ]

lemma part1 : Part1CommutingSquare := by
  intro n c H A ⟨hnorm, hHH⟩
  have hHH' : M H * (M H)ᴴ = (((n : ℤ) * c : ℤ) : GaussianInt) • (1 : Matrix _ _ _) := by
    have : matMul H (matAdj H) = matSmul (CInt.ofInt ((n : Int) * c)) (matOne n) := by
      funext j k; exact hHH j k
    have h2 := congrArg M this
    rwa [M_mul, M_adj, M_smul, M_one, φ_ofInt] at h2
  have htr : Matrix.trace ((M H)ᴴ * (M A * M H)) = (((n : ℤ) * c : ℤ) : GaussianInt) *
      Matrix.trace (M A) := by
    rw [Matrix.trace_mul_comm, mul_assoc, hHH', Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · apply φ_inj
    rw [tr_M, M_mul, M_adj, M_mul, htr, φ_mul, φ_ofInt, tr_M]
  · intro j k
    apply φ_inj
    by_cases hjk : j = k
    · subst hjk
      rw [← M_apply, M_expDiag, Matrix.diagonal_apply_eq, ← M_apply, M_mul, M_mul, M_expDiag,
        M_adj]
      rw [Matrix.mul_apply]
      simp only [Matrix.diagonal_mul, Matrix.conjTranspose_apply]
      have hterm : ∀ r, M H j r * (φ (matMul (matAdj H) (matMul A H) r r) * star (M H j r)) =
          (c : GaussianInt) * φ (matMul (matAdj H) (matMul A H) r r) := by
        intro r
        rw [mul_comm (φ _) _, ← mul_assoc, M_apply, φ_normSq, hnorm]
      simp only [hterm, ← Finset.mul_sum]
      have h3 : ∑ r, φ (matMul (matAdj H) (matMul A H) r r) =
          (((n : ℤ) * c : ℤ) : GaussianInt) * Matrix.trace (M A) := by
        rw [← htr, ← M_adj, ← M_mul, ← M_mul]
        rfl
      rw [h3]
      simp [matSmul, matOne, tr_M]
      push_cast; ring
    · simp [expDiag, matSmul, matOne, hjk]


lemma φ_listSum (l : List CInt) : φ (listSumCInt l) = (l.map φ).sum := by
  induction l with
  | nil => simp [listSumCInt]
  | cons z zs ih => simp [listSumCInt, ih]

lemma sum_flatMap' {α β : Type} (l : List α) (g : α → List β) (F : β → GaussianInt) :
    ((l.flatMap g).map F).sum = (l.map (fun a => ((g a).map F).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

lemma chain_eq {n : Nat} (W : Mat n) (L : Nat) : ∀ a b : Fin n,
    φ (chainPartFn W L a b) = ((M W) ^ (L + 1)) a b := by
  induction L with
  | zero =>
    intro a b
    simp [chainPartFn, allSpins, listSumCInt, chainWeight]
  | succ L ih =>
    intro a b
    have h1 : ∀ s : Fin n, ((allSpins n L).map (fun rest => φ (chainWeight W s b rest))).sum =
        ((M W) ^ (L + 1)) s b := by
      intro s
      rw [← ih]
      simp [chainPartFn, φ_listSum, List.map_map, Function.comp_def]
    have h2 : φ (chainPartFn W (L + 1) a b) =
        ((List.finRange n).map (fun s => ((allSpins n L).map
          (fun rest => φ (chainWeight W a b (s :: rest)))).sum)).sum := by
      simp only [chainPartFn, φ_listSum, List.map_map, allSpins]
      rw [sum_flatMap']
      simp [List.map_map, Function.comp_def]
    rw [h2]
    simp only [chainWeight, φ_mul, List.sum_map_mul_left, h1]
    rw [← Fin.sum_univ_def, pow_succ' (M W) (L + 1), Matrix.mul_apply]
    rfl

lemma cycle_eq {n : Nat} (W : Mat n) (L : Nat) :
    φ (cyclePartFn W L) = Matrix.trace ((M W) ^ (L + 1)) := by
  simp only [cyclePartFn, φ_sum, chain_eq]
  rfl

lemma part2 : Part2StatMechBridge := by
  refine ⟨fun n L W a b => ?_, fun n L W => ?_⟩
  · apply φ_inj
    rw [chain_eq, ← M_apply, M_pow]
  · apply φ_inj
    rw [cycle_eq, tr_M, M_pow]

lemma mul_conj_eq (z : CInt) : CInt.mul z (CInt.conj z) = ⟨z.normSq, 0⟩ := by
  cases z with
  | mk a b =>
    simp only [CInt.mul, CInt.conj, CInt.normSq, CInt.mk.injEq]
    constructor <;> ring

lemma M_ising (x y : CInt) : M (isingMat x y) = !![φ x, φ y; φ y, φ x] := by
  refine Matrix.ext fun j k => ?_
  fin_cases j <;> fin_cases k <;> rfl

lemma part3 : Part3TypeIIAndConcreteModels := by
  refine ⟨fun n c H => ?_, ?_, ?_, fun x y => ⟨?_, ?_⟩⟩
  · unfold IsComplexHadamard IsTypeIISpinModel
    refine and_congr (forall₂_congr fun j k => ?_) Iff.rfl
    rw [show matAdj H k j = CInt.conj (H j k) from rfl, mul_conj_eq]
    simp [CInt.ofInt]
  · unfold IsComplexHadamard
    decide
  · unfold IsComplexHadamard
    decide
  · apply φ_inj
    rw [cycle_eq, M_ising]
    simp [Matrix.trace_fin_two, pow_succ, Matrix.mul_fin_two]
    ring
  · apply φ_inj
    rw [cycle_eq, M_ising]
    simp [Matrix.trace_fin_two, pow_succ, Matrix.mul_fin_two]
    ring

lemma part4 : Part4JonesProjection := by
  refine ⟨fun n j k => ?_, fun n => ?_, fun n A j k => ?_⟩
  · apply φ_inj
    simp [matMul, jonesProj, matSmul]
  · apply φ_inj
    simp [matTrace, jonesProj]
  · apply φ_inj
    rw [← M_apply, M_mul, M_mul, M_expDiag]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, matSmul, jonesProj, tr_M, Matrix.trace]

end W41G

theorem OMA.solution : type_of% @OMA.S_mo_207100.main :=
  ⟨W41G.part1, W41G.part2, W41G.part3, W41G.part4⟩
