import OMAStatements.S_mo_196006
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210W1.P196006

open OMA.S_mo_196006 Matrix

variable {n : Nat} {R : Type} [CommRing R]

@[simp] theorem eLast_cs (j : Fin n) : eLast n R (Fin.castSucc j) = 0 := by
  simp [eLast, Fin.castSucc_ne_last]

@[simp] theorem eLast_last : eLast n R (Fin.last n) = 1 := by
  simp [eLast]

@[simp] theorem u_cs_cs (v : Fin n → R) (i j : Fin n) :
    unipotentEmbed v (Fin.castSucc i) (Fin.castSucc j) = if i = j then 1 else 0 := by
  simp [unipotentEmbed]

@[simp] theorem u_cs_last (v : Fin n → R) (i : Fin n) :
    unipotentEmbed v (Fin.castSucc i) (Fin.last n) = v i := by
  simp [unipotentEmbed]

@[simp] theorem u_last (v : Fin n → R) (j : Fin (n + 1)) :
    unipotentEmbed v (Fin.last n) j = eLast n R j := by
  simp [unipotentEmbed]

@[simp] theorem l_cs_cs (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    leviEmbed A (Fin.castSucc i) (Fin.castSucc j) = A i j := by
  simp [leviEmbed]

@[simp] theorem l_cs_last (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    leviEmbed A (Fin.castSucc i) (Fin.last n) = 0 := by
  simp [leviEmbed]

@[simp] theorem l_last (A : Matrix (Fin n) (Fin n) R) (j : Fin (n + 1)) :
    leviEmbed A (Fin.last n) j = eLast n R j := by
  simp [leviEmbed]

omit [CommRing R] in
theorem ext_blocks (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h1 : ∀ i j : Fin n, M (Fin.castSucc i) (Fin.castSucc j) = N (Fin.castSucc i) (Fin.castSucc j))
    (h2 : ∀ i : Fin n, M (Fin.castSucc i) (Fin.last n) = N (Fin.castSucc i) (Fin.last n))
    (h3 : ∀ j, M (Fin.last n) j = N (Fin.last n) j) : M = N := by
  ext i j
  induction i using Fin.lastCases with
  | last => exact h3 j
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact h2 i
    | cast j => exact h1 i j

theorem lastRow_mul (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hM : ∀ j, M (Fin.last n) j = eLast n R j) (j : Fin (n + 1)) :
    (M * N) (Fin.last n) j = N (Fin.last n) j := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [hM]

theorem topLeft_mul (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hN : ∀ j, N (Fin.last n) j = eLast n R j) (i j : Fin n) :
    (M * N) (Fin.castSucc i) (Fin.castSucc j) =
      (M.submatrix Fin.castSucc Fin.castSucc * N.submatrix Fin.castSucc Fin.castSucc) i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mul_apply]
  simp [hN]

theorem ul_cs_cs (v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (unipotentEmbed v * leviEmbed A) (Fin.castSucc i) (Fin.castSucc j) = A i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp

theorem ul_cs_last (v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (unipotentEmbed v * leviEmbed A) (Fin.castSucc i) (Fin.last n) = v i := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp

theorem ul_last (v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) (j : Fin (n + 1)) :
    (unipotentEmbed v * leviEmbed A) (Fin.last n) j = eLast n R j := by
  rw [lastRow_mul _ _ (u_last v)]; simp

theorem lu_eq (v : Fin n → R) (A : Matrix (Fin n) (Fin n) R) :
    leviEmbed A * unipotentEmbed v = unipotentEmbed (A *ᵥ v) * leviEmbed A := by
  apply ext_blocks
  · intro i j
    rw [ul_cs_cs, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp
  · intro i
    rw [ul_cs_last, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [Matrix.mulVec, dotProduct]
  · intro j
    rw [ul_last, lastRow_mul _ _ (l_last A)]; simp

theorem u_zero : unipotentEmbed (0 : Fin n → R) = 1 := by
  apply ext_blocks
  · intro i j; simp [Matrix.one_apply]
  · intro i; simp [Matrix.one_apply, Fin.castSucc_ne_last]
  · intro j; simp [Matrix.one_apply, eLast, eq_comm]

theorem u_add (v w : Fin n → R) :
    unipotentEmbed (v + w) = unipotentEmbed v * unipotentEmbed w := by
  apply ext_blocks
  · intro i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp
  · intro i; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp [add_comm]
  · intro j; rw [lastRow_mul _ _ (u_last v)]; simp

theorem l_one : leviEmbed (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  apply ext_blocks
  · intro i j; simp [Matrix.one_apply]
  · intro i; simp [Matrix.one_apply, Fin.castSucc_ne_last]
  · intro j; simp [Matrix.one_apply, eLast, eq_comm]

theorem l_mul (A B : Matrix (Fin n) (Fin n) R) :
    leviEmbed (A * B) = leviEmbed A * leviEmbed B := by
  apply ext_blocks
  · intro i j; rw [l_cs_cs, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]; simp
  · intro i; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]; simp
  · intro j; rw [lastRow_mul _ _ (l_last A)]; simp

theorem mir_one : IsMirabolic (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :=
  ⟨fun j => by simp [Matrix.one_apply, eLast, eq_comm], isUnit_one⟩

theorem mir_mul (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hM : IsMirabolic M) (hN : IsMirabolic N) : IsMirabolic (M * N) :=
  ⟨fun j => by rw [lastRow_mul _ _ hM.1]; exact hN.1 j, hM.2.mul hN.2⟩

theorem mir_inv (M Minv : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hM : IsMirabolic M) (h1 : M * Minv = 1) (h2 : Minv * M = 1) : IsMirabolic Minv := by
  refine ⟨fun j => ?_, ⟨⟨Minv, M, h2, h1⟩, rfl⟩⟩
  rw [← lastRow_mul M Minv hM.1, h1]
  simp [Matrix.one_apply, eLast, eq_comm]

theorem mir_u (v : Fin n → R) : IsMirabolic (unipotentEmbed v) :=
  ⟨u_last v, ⟨⟨unipotentEmbed v, unipotentEmbed (-v), by rw [← u_add]; simp [u_zero],
    by rw [← u_add]; simp [u_zero]⟩, rfl⟩⟩

theorem mir_l (A : Matrix (Fin n) (Fin n) R) (hA : IsUnit A) : IsMirabolic (leviEmbed A) := by
  obtain ⟨U, rfl⟩ := hA
  exact ⟨l_last _, ⟨⟨leviEmbed U.val, leviEmbed U⁻¹.val, by rw [← l_mul, U.mul_inv, l_one],
    by rw [← l_mul, U.inv_mul, l_one]⟩, rfl⟩⟩

theorem factor (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    IsMirabolic M ↔
      ∃ (v : Fin n → R) (A : Matrix (Fin n) (Fin n) R),
        IsUnit A ∧ M = unipotentEmbed v * leviEmbed A ∧
        ∀ (v' : Fin n → R) (A' : Matrix (Fin n) (Fin n) R),
          M = unipotentEmbed v' * leviEmbed A' → v' = v ∧ A' = A := by
  constructor
  · intro hM
    set v : Fin n → R := fun i => M (Fin.castSucc i) (Fin.last n) with hv
    set A : Matrix (Fin n) (Fin n) R := M.submatrix Fin.castSucc Fin.castSucc with hAdef
    have hMeq : M = unipotentEmbed v * leviEmbed A := by
      apply ext_blocks
      · intro i j; rw [ul_cs_cs]; rfl
      · intro i; rw [ul_cs_last]
      · intro j; rw [ul_last]; exact hM.1 j
    refine ⟨v, A, ?_, hMeq, ?_⟩
    · obtain ⟨U, hU⟩ := hM.2
      have hN := mir_inv M (U⁻¹).val hM (by rw [← hU]; exact U.mul_inv) (by rw [← hU]; exact U.inv_mul)
      have hAB : A * (U⁻¹).val.submatrix Fin.castSucc Fin.castSucc = 1 := by
        ext i j
        rw [hAdef, ← topLeft_mul M _ hN.1, ← hU, U.mul_inv]
        simp [Matrix.one_apply]
      have hBA : (U⁻¹).val.submatrix Fin.castSucc Fin.castSucc * A = 1 :=
        mul_eq_one_comm.mp hAB
      exact ⟨⟨A, _, hAB, hBA⟩, rfl⟩
    · intro v' A' h'
      constructor
      · funext i
        have := congrFun (congrFun h' (Fin.castSucc i)) (Fin.last n)
        rw [ul_cs_last] at this
        rw [← this]
      · ext i j
        have := congrFun (congrFun h' (Fin.castSucc i)) (Fin.castSucc j)
        rw [ul_cs_cs] at this
        rw [← this]; rfl
  · rintro ⟨v, A, hA, hM, -⟩
    rw [hM]
    exact mir_mul _ _ (mir_u v) (mir_l A hA)

theorem vecMul_eLast (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)) :
    Matrix.vecMul (eLast n R) A j = A (Fin.last n) j := by
  simp [Matrix.vecMul, dotProduct, eLast]

theorem trans_field {m : Nat} {K : Type} [Field K] (ξ η : Fin m → K) (hξ : ξ ≠ 0) (hη : η ≠ 0) :
    ∃ A : Matrix (Fin m) (Fin m) K, IsUnit A ∧ Matrix.vecMul ξ A = η := by
  let f : (K ∙ ξ) ≃ₗ[K] (K ∙ η) := (LinearEquiv.toSpanNonzeroSingleton K _ ξ hξ).symm ≪≫ₗ
    LinearEquiv.toSpanNonzeroSingleton K _ η hη
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  have hgξ : g ξ = η := by
    have := hg ⟨ξ, Submodule.mem_span_singleton_self ξ⟩
    rw [← this]
    simp only [f, LinearEquiv.trans_apply]
    rw [← LinearEquiv.toSpanNonzeroSingleton_one K _ ξ hξ, LinearEquiv.symm_apply_apply,
      LinearEquiv.toSpanNonzeroSingleton_one]
  refine ⟨(LinearMap.toMatrix' g.toLinearMap)ᵀ, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, LinearMap.det_toMatrix']
    exact LinearEquiv.isUnit_det' g
  · rw [Matrix.vecMul_transpose, LinearMap.toMatrix'_mulVec]
    exact hgξ

end OMA.X210W1.P196006

open OMA.S_mo_196006 OMA.X210W1.P196006 in
theorem OMA.solution : type_of% @OMA.S_mo_196006.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n R _
    exact ⟨mir_one, mir_mul, fun M Minv hM h1 h2 => mir_inv M Minv hM h1 h2⟩
  · intro n R _
    refine ⟨u_zero, u_add, mir_u, ?_, l_one, l_mul, mir_l, ?_, ?_, factor⟩
    · intro v w h
      funext i
      have := congrFun (congrFun h (Fin.castSucc i)) (Fin.last n)
      simpa using this
    · intro A B h
      ext i j
      have := congrFun (congrFun h (Fin.castSucc i)) (Fin.castSucc j)
      simpa using this
    · intro A Ainv v h
      rw [lu_eq, mul_assoc, ← l_mul, h, l_one, mul_one]
  · intro n K _
    refine ⟨?_, fun ξ η hξ hη => trans_field ξ η hξ hη⟩
    intro A ξ hA hξ h
    apply hξ
    obtain ⟨U, rfl⟩ := hA
    have := congrArg (fun x => Matrix.vecMul x (U⁻¹).val) h
    simp only [Matrix.vecMul_vecMul, U.mul_inv, Matrix.vecMul_one, Matrix.zero_vecMul] at this
    exact this
  · intro n R _ A hA
    constructor
    · intro h
      exact ⟨fun j => by rw [← vecMul_eLast A j, h], hA⟩
    · intro h
      funext j
      rw [vecMul_eLast]
      exact h.1 j
