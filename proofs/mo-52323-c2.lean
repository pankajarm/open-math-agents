import OMAStatements.S_mo_52323_c2
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

open Matrix OMA.S_mo_52323_c2
variable {n : ℕ} {K : Type} [Field K] [CharP K 2]

private lemma diagonalLaw (A B : M n K) (h : Bᵀ = B) (i : Fin n) :
    (A * B * Aᵀ) i i = ∑ j, A i j ^ 2 * B j j := by
  let U : M n K := Matrix.of fun j k => if j < k then B j k else 0
  have split : B = U + Uᵀ + diagonal B.diag := by
    ext j k
    rcases lt_trichotomy j k with hl|rfl|hl
    · simp [U,hl,hl.ne,not_lt_of_ge hl.le]
    · simp [U]
    · have he : B k j = B j k := congrArg (fun X : M n K => X j k) h
      simp [U,hl,hl.ne',not_lt_of_ge hl.le,he]
  have flip : A * Uᵀ * Aᵀ = (A * U * Aᵀ)ᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  conv => lhs; rw [split]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, flip,
    Matrix.add_apply, Matrix.add_apply, transpose_apply, CharTwo.add_self_eq_zero, zero_add,
    Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, Matrix.diag_apply, Matrix.transpose_apply]
  ring

omit [CharP K 2] in
private lemma symEntry (A B : M n K) (h : Bᵀ = B) (i : Fin n) :
    (B * Aᵀ) i i = (A * B) i i := by
  have eq : B * Aᵀ = (A * B)ᵀ := by rw [transpose_mul,h]
  rw [eq,transpose_apply]

private lemma vanishDiag (X Y : Big n K) (hx : sp X) (hy : sp Y) (i : Fin n) :
    (X*Y-Y*X).toBlocks₁₂ i i = 0 ∧ (X^2).toBlocks₁₂ i i = 0 := by
  obtain ⟨A,B,C,hB,_,rfl⟩ := hx
  obtain ⟨D,E,F,hE,_,rfl⟩ := hy
  rw [pow_two, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply]
  change (A * E + B * Dᵀ) i i - (D * B + E * Aᵀ) i i = 0 ∧
    (A * B + B * Aᵀ) i i = 0
  simp only [Matrix.add_apply, symEntry D B hB, symEntry A E hE, symEntry A B hB,
    CharTwo.add_self_eq_zero]
  exact ⟨sub_eq_zero.mpr (add_comm _ _),True.intro⟩

theorem OMA.solution : type_of% @OMA.S_mo_52323_c2.main := by
  intro n K _
  constructor
  · intro z B
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, pow_two]
  intro _
  refine ⟨?_,diagonalLaw,?_⟩
  · intro v
    exact ⟨diagonal v,diagonal_transpose _,by simp⟩
  intro i
  refine ⟨?_,?_,?_,?_⟩
  · intro X Y a u v
    constructor <;> ext <;> simp [action, Matrix.toBlocks₁₂] <;> ring
  · intro X Y hx hy v
    obtain ⟨h,k⟩ := vanishDiag X Y hx hy i
    simp [action,h,k]
  · intro X a v
    simp [action]
  · rintro ⟨v,hv,hinv⟩
    have h : sp (fromBlocks (0:M n K) (1:M n K) (0:M n K) (0:M n K)) :=
      ⟨0,1,0,transpose_one,transpose_zero,by simp⟩
    have e := congrArg Prod.fst (hinv _ h)
    simp [action,hv] at e
