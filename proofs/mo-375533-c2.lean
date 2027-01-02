import OMAStatements.S_mo_375533_c2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

open OMA.S_mo_375533_c2 Matrix Kronecker
variable {I : Type} [Fintype I] [DecidableEq I] (T : Matrix I (I × I × I) ℝ)

private lemma contract {Q : Matrix I I ℝ} (h : fixes T Q) :
    Q * (T * Tᵀ) = (T * Tᵀ) * Q := by
  let R := Q ⊗ₖ (Q ⊗ₖ Q)
  have r : R * Rᵀ = 1 := by
    change (Q ⊗ₖ (Q ⊗ₖ Q)) * (Qᵀ ⊗ₖ (Qᵀ ⊗ₖ Qᵀ)) = 1
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h.2.1, one_kronecker_one, one_kronecker_one]
  have conj : Q * (T * Tᵀ) * Qᵀ = T * Tᵀ := by
    calc
      _ = (Q*T) * (Q*T)ᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = (T*R) * (T*R)ᵀ := by rw [h.2.2]
      _ = _ := by
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R, r, Matrix.one_mul]
  calc
    _ = Q * (T * Tᵀ) * Qᵀ * Q := by rw [Matrix.mul_assoc, h.1, Matrix.mul_one]
    _ = _ := by rw [conj]

private lemma diagTest (s : I → Bool) :
    fixes T (diagonal fun i => sgn (s i)) ↔ test T s := by
  let d := fun i => sgn (s i)
  have sq : (diagonal d)ᵀ * diagonal d = 1 := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    have H : (fun i => d i * d i) = fun _ => (1:ℝ) := by
      funext i
      dsimp [d]
      cases s i <;> simp [sgn]
    rw [H, diagonal_one]
  unfold fixes
  refine ⟨fun h => ?_, fun ht => ⟨sq, by rw [diagonal_transpose] at sq ⊢; exact sq, ?_⟩⟩
  · intro i j k l hT
    have H := h.2.2
    rw [diagonal_kronecker_diagonal, diagonal_kronecker_diagonal] at H
    have g := congrArg (fun M => M i (j,k,l)) H
    simp only [diagonal_mul, mul_diagonal] at g
    exact mul_left_cancel₀ hT ((mul_comm _ _).trans g)
  · rw [diagonal_kronecker_diagonal, diagonal_kronecker_diagonal]
    apply Matrix.ext
    rintro i ⟨j,k,l⟩
    simp only [diagonal_mul, mul_diagonal]
    rcases eq_or_ne (T i (j,k,l)) 0 with hz | hz
    · simp [hz]
    rw [ht i j k l hz, mul_comm]

private lemma diagForm {d : I → ℝ} (hd : T * Tᵀ = diagonal d) (hi : Function.Injective d)
    {Q : Matrix I I ℝ} (h : fixes T Q) :
    ∃ s : I → Bool, Q = diagonal (fun i => sgn (s i)) := by
  have hm := contract T h
  rw [hd] at hm
  have he : Q = diagonal (fun i => Q i i) := by
    apply Matrix.ext
    intro i j
    rcases eq_or_ne i j with rfl | hne
    · simp
    rw [diagonal_apply_ne _ hne]
    have H := congrArg (fun M => M i j) hm
    simp only [mul_diagonal, diagonal_mul] at H
    by_contra hn
    exact hne (hi (mul_left_cancel₀ hn ((mul_comm _ _).trans H.symm)))
  have hh := h.1
  conv_lhs at hh => rw [he]
  rw [diagonal_transpose, diagonal_mul_diagonal] at hh
  refine ⟨fun i => decide (Q i i = -1), he.trans ?_⟩
  apply congrArg diagonal
  funext i
  have H := congrArg (fun M => M i i) hh
  simp only [diagonal_apply_eq, one_apply_eq] at H
  rcases mul_self_eq_one_iff.mp H with h1 | h1 <;> norm_num [h1, sgn]

theorem OMA.solution : type_of% @OMA.S_mo_375533_c2.main := by
  intro I hI de T
  refine ⟨fun Q => contract T, ?_⟩
  intro d hd hi
  let F : {s // test T s} → {Q // fixes T Q} :=
    fun s => ⟨_, (diagTest T s.val).mpr s.property⟩
  have hf : Function.Bijective F := by
    constructor
    · intro s t h
      apply Subtype.ext
      funext i
      have a : sgn (s.val i) = sgn (t.val i) := by
        simpa [F] using congrArg (fun Q : {Q // fixes T Q} => Q.val i i) h
      cases hs : s.val i <;> cases ht : t.val i <;> first | rfl | norm_num [hs,ht,sgn] at a
    · rintro ⟨Q,hQ⟩
      obtain ⟨s,rfl⟩ := diagForm T hd hi hQ
      exact ⟨⟨s,(diagTest T s).mp hQ⟩,rfl⟩
  exact ⟨Equiv.ofBijective F hf, fun _ => rfl⟩
