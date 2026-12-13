import OMAStatements.S_mo_307481
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open OMA.S_mo_307481

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem w25d_det6 {K : Type} [Field K] (a b c d e f g h i j k l m n o : K) :
    Matrix.det !![0, a, b, c, d, e; -a, 0, f, g, h, i; -b, -f, 0, j, k, l; -c, -g, -j, 0, m, n;
      -d, -h, -k, -m, 0, o; -e, -i, -l, -n, -o, 0] =
    (a * j * o - a * k * n + a * l * m - b * g * o + b * h * n - b * i * m + c * f * o - c * h * l +
      c * i * k - d * f * n + d * g * l - d * i * j + e * f * m - e * g * k + e * h * j) ^ 2 := by
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.submatrix_apply,
    Fin.succAbove_zero, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.det_fin_zero, Fin.val_zero, Fin.val_succ,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

theorem w25d_skew_rel {K : Type} [Field K] (A : Skew6 K) (i j : Fin 6) : A.1 j i = -A.1 i j := by
  have h : A.1.transpose = -A.1 := A.2
  exact congrFun (congrFun h i) j

theorem w25d_diag {K : Type} [Field K] [NeZero (2:K)] (A : Skew6 K) (i : Fin 6) : A.1 i i = 0 := by
  have h := w25d_skew_rel A i i
  have h2 : (2:K) * A.1 i i = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne 2)

theorem w25d_part1a {K : Type} [Field K] [NeZero (2:K)] (A : Skew6 K) :
    pfaffian6 A ^ 2 = Matrix.det A.1 := by
  have hM : A.1 = !![0, A.1 0 1, A.1 0 2, A.1 0 3, A.1 0 4, A.1 0 5;
      -A.1 0 1, 0, A.1 1 2, A.1 1 3, A.1 1 4, A.1 1 5;
      -A.1 0 2, -A.1 1 2, 0, A.1 2 3, A.1 2 4, A.1 2 5;
      -A.1 0 3, -A.1 1 3, -A.1 2 3, 0, A.1 3 4, A.1 3 5;
      -A.1 0 4, -A.1 1 4, -A.1 2 4, -A.1 3 4, 0, A.1 4 5;
      -A.1 0 5, -A.1 1 5, -A.1 2 5, -A.1 3 5, -A.1 4 5, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w25d_diag] <;> exact w25d_skew_rel A _ _
  have key := w25d_det6 (A.1 0 1) (A.1 0 2) (A.1 0 3) (A.1 0 4) (A.1 0 5) (A.1 1 2) (A.1 1 3)
    (A.1 1 4) (A.1 1 5) (A.1 2 3) (A.1 2 4) (A.1 2 5) (A.1 3 4) (A.1 3 5) (A.1 4 5)
  rw [← hM] at key
  rw [key]
  rfl

theorem w25d_eval_eq {K : Type} [Field K] (A : Skew6 K) (x y : Fin 6 → K) :
    skewEval A x y = Matrix.toBilin' A.1 x y := by
  rw [Matrix.toBilin'_apply]; rfl

theorem w25d_eval_swap {K : Type} [Field K] (A : Skew6 K) (x y : Fin 6 → K) :
    skewEval A y x = -skewEval A x y := by
  unfold skewEval
  conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [w25d_skew_rel A i j]
  ring

theorem w25d_eval_diag {K : Type} [Field K] [NeZero (2:K)] (A : Skew6 K) (x : Fin 6 → K) :
    skewEval A x x = 0 := by
  have h := w25d_eval_swap A x x
  have h2 : (2:K) * skewEval A x x = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne 2)

theorem w25d_pair_wedge {K : Type} [Field K] [NeZero (2:K)] (A : Skew6 K) (u v : Fin 6 → K) :
    skewPair A (wedge2 u v) = skewEval A u v := by
  have h1 : (∑ i : Fin 6, ∑ j : Fin 6, A.1 i j * (wedge2 u v).1 i j) =
      skewEval A u v - skewEval A v u := by
    unfold skewEval
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    show A.1 i j * (u i * v j - v i * u j) = _
    ring
  unfold skewPair
  rw [h1, w25d_eval_swap A u v]
  have h2 : (2:K) ≠ 0 := NeZero.ne 2
  rw [sub_neg_eq_add, ← two_mul, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

theorem w25d_det_zero {K : Type} [Field K] (M : Matrix (Fin 6) (Fin 6) K) (b : Fin 4 → Fin 6 → K)
    (hb : LinearIndependent K b) (hiso : ∀ i j, dotProduct (b i) (Matrix.mulVec M (b j)) = 0) : M.det = 0 := by
  by_contra hdet
  let B : Matrix (Fin 4) (Fin 6) K := Matrix.of b
  have hrB : B.rank = 4 := by
    have := LinearIndependent.rank_matrix (M := B) hb
    simpa using this
  have hz : B * (M * B.transpose) = 0 := by
    ext i j
    exact hiso i j
  have h1 := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
  rw [Matrix.rank_mul_eq_right_of_det_ne_zero M B.transpose hdet, Matrix.rank_transpose, hrB] at h1
  simp at h1

theorem w25d_span_iso {K : Type} [Field K] (B : (Fin 6 → K) →ₗ[K] (Fin 6 → K) →ₗ[K] K)
    (S : Set (Fin 6 → K)) (h : ∀ x ∈ S, ∀ y ∈ S, B x y = 0) :
    ∀ x ∈ Submodule.span K S, ∀ y ∈ Submodule.span K S, B x y = 0 := by
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hxS =>
    induction hy using Submodule.span_induction with
    | mem y hyS => exact h x hxS y hyS
    | zero => simp
    | add y z _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
    | smul c y _ h1 => rw [map_smul, h1, smul_zero]
  | zero => simp
  | add x z _ _ h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
  | smul c x _ h1 => rw [map_smul, LinearMap.smul_apply, h1, smul_zero]

def w25dEv {K : Type} [Field K] (x y : Fin 6 → K) : Skew6 K →ₗ[K] K where
  toFun A := skewEval A x y
  map_add' A B := by
    simp only [skewEval, AddMemClass.coe_add, Matrix.add_apply, mul_add,
      add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [skewEval, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring

theorem w25d_part1b {K : Type} [Field K] [NeZero (2 : K)] (L : Submodule K (Skew6 K))
    (hL : Module.finrank K (skewPerp L) = 6) (u₁ v₁ u₂ v₂ : Fin 6 → K)
    (hli : LinearIndependent K ![u₁, v₁, u₂, v₂]) (h1 : wedge2 u₁ v₁ ∈ L)
    (h2 : wedge2 u₂ v₂ ∈ L) :
    2 ≤ Module.finrank K (incidenceLine L u₁ v₁ u₂ v₂) ∧
    (∀ A ∈ skewPerp L, skewEval A u₁ v₁ = 0 ∧ skewEval A u₂ v₂ = 0) ∧
    (∀ A ∈ incidenceLine L u₁ v₁ u₂ v₂,
      (∀ x ∈ Submodule.span K ({u₁, v₁, u₂, v₂} : Set (Fin 6 → K)),
        ∀ y ∈ Submodule.span K ({u₁, v₁, u₂, v₂} : Set (Fin 6 → K)),
          skewEval A.1 x y = 0) ∧
      pfaffian6 A.1 = 0 ∧ Matrix.det A.1.1 = 0) := by
  have hev : ∀ A ∈ skewPerp L, skewEval A u₁ v₁ = 0 ∧ skewEval A u₂ v₂ = 0 := by
    intro A hA
    have hA' : ∀ B ∈ L, skewPair A B = 0 := hA
    exact ⟨(w25d_pair_wedge A u₁ v₁) ▸ hA' _ h1, (w25d_pair_wedge A u₂ v₂) ▸ hA' _ h2⟩
  refine ⟨?_, hev, ?_⟩
  · let F : skewPerp L →ₗ[K] (Fin 4 → K) := LinearMap.pi (fun i : Fin 4 =>
      (w25dEv (![u₁, u₁, v₁, v₁] i) (![u₂, v₂, u₂, v₂] i)).comp (skewPerp L).subtype)
    have hker : LinearMap.ker F ≤ incidenceLine L u₁ v₁ u₂ v₂ := by
      intro A hA
      have hA' : F A = 0 := LinearMap.mem_ker.mp hA
      show skewEval A.1 u₁ u₂ = 0 ∧ skewEval A.1 u₁ v₂ = 0 ∧ skewEval A.1 v₁ u₂ = 0 ∧
        skewEval A.1 v₁ v₂ = 0
      exact ⟨congrFun hA' 0, congrFun hA' 1, congrFun hA' 2, congrFun hA' 3⟩
    have e1 := LinearMap.finrank_range_add_finrank_ker (V := skewPerp L) (V₂ := Fin 4 → K) F
    have e2 : Module.finrank K (LinearMap.range F) ≤ 4 := by
      have := Submodule.finrank_le (LinearMap.range F)
      rw [Module.finrank_fin_fun] at this
      exact this
    have e3 := Submodule.finrank_mono hker
    rw [hL] at e1
    omega
  · intro A hA
    have hA' : skewEval A.1 u₁ u₂ = 0 ∧ skewEval A.1 u₁ v₂ = 0 ∧ skewEval A.1 v₁ u₂ = 0 ∧
        skewEval A.1 v₁ v₂ = 0 := hA
    obtain ⟨e1, e2, e3, e4⟩ := hA'
    obtain ⟨e5, e6⟩ := hev A.1 A.2
    have hS : ∀ x ∈ ({u₁, v₁, u₂, v₂} : Set (Fin 6 → K)),
        ∀ y ∈ ({u₁, v₁, u₂, v₂} : Set (Fin 6 → K)), Matrix.toBilin' A.1.1 x y = 0 := by
      intro x hx y hy
      rw [← w25d_eval_eq]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        first
        | (simp only [w25d_eval_diag, e1, e2, e3, e4, e5, e6]; done)
        | (rw [w25d_eval_swap]; simp only [e1, e2, e3, e4, e5, e6, neg_zero]; done)
    have hspan := w25d_span_iso (Matrix.toBilin' A.1.1) _ hS
    have hmem : ∀ i, ![u₁, v₁, u₂, v₂] i ∈ Submodule.span K ({u₁, v₁, u₂, v₂} : Set (Fin 6 → K)) := by
      intro i
      apply Submodule.subset_span
      fin_cases i <;> simp
    have hdet : Matrix.det A.1.1 = 0 := by
      apply w25d_det_zero A.1.1 ![u₁, v₁, u₂, v₂] hli
      intro i j
      rw [← Matrix.toBilin'_apply']
      exact hspan _ (hmem i) _ (hmem j)
    refine ⟨fun x hx y hy => ?_, ?_, hdet⟩
    · rw [w25d_eval_eq]; exact hspan x hx y hy
    · have := w25d_part1a A.1
      rw [hdet] at this
      exact (pow_eq_zero_iff (by norm_num)).mp this

theorem w25d_part2 {H : Type} [AddCommGroup H] (Λ : K3Degree14Lattice H) :
    let lClass : H × ℤ := (Λ.l, 0)
    let deltaClass : H × ℤ := (0, 1)
    let gClass : H × ℤ := ((2 : ℤ) • Λ.l, -5)
    Nat.gcd 2 5 = 1 ∧
    bbfQuad Λ gClass = 6 ∧
    fujikiQuartic Λ gClass = 108 ∧
    bbfBilinear Λ gClass lClass = 28 ∧
    bbfBilinear Λ gClass deltaClass = 10 ∧
    excCurvePairing Λ gClass = 5 ∧
    (∀ a b : ℤ, a = 2 → 0 < b → bbfQuad Λ (a • Λ.l, -b) = 6 →
      a = 2 ∧ b = 5 ∧ (a • Λ.l, -b) = gClass) := by
  intro lClass deltaClass gClass
  have hll := Λ.l_deg14
  have h22 : Λ.b ((2:ℤ) • Λ.l) ((2:ℤ) • Λ.l) = 56 := by
    rw [Λ.b_smul_left, Λ.b_smul_right, hll]; norm_num
  have h2l : Λ.b ((2:ℤ) • Λ.l) Λ.l = 28 := by rw [Λ.b_smul_left, hll]; norm_num
  have h20 : Λ.b ((2:ℤ) • Λ.l) 0 = 0 := by
    have := Λ.b_smul_right 0 ((2:ℤ) • Λ.l) 0
    simpa using this
  have hq : bbfQuad Λ gClass = 6 := by
    show Λ.b ((2:ℤ) • Λ.l) ((2:ℤ) • Λ.l) - 2 * (-5) * (-5) = 6
    rw [h22]; norm_num
  refine ⟨by norm_num, hq, ?_, ?_, ?_, ?_, ?_⟩
  · show 3 * (bbfQuad Λ gClass) ^ 2 = 108
    rw [hq]; norm_num
  · show Λ.b ((2:ℤ) • Λ.l) Λ.l - 2 * (-5) * 0 = 28
    rw [h2l]; norm_num
  · show Λ.b ((2:ℤ) • Λ.l) 0 - 2 * (-5) * 1 = 10
    rw [h20]; norm_num
  · show -(-5:ℤ) = 5
    norm_num
  · intro a b ha hb hq'
    subst ha
    have h6 : Λ.b ((2:ℤ) • Λ.l) ((2:ℤ) • Λ.l) - 2 * (-b) * (-b) = 6 := hq'
    rw [h22] at h6
    have hb5 : b = 5 := by nlinarith
    subst hb5
    exact ⟨rfl, rfl, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_307481.main := by
  refine ⟨?_, ?_⟩
  · intro K _ _
    exact ⟨fun A => w25d_part1a A,
      fun L hL u₁ v₁ u₂ v₂ hli h1 h2 => w25d_part1b L hL u₁ v₁ u₂ v₂ hli h1 h2⟩
  · intro H _ Λ
    exact w25d_part2 Λ
