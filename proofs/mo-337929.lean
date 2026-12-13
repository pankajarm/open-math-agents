import OMAStatements.S_mo_337929
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_337929 Matrix

lemma glAct_mk_x214 {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (v : Fin n → ℂ)
    (hv : v ≠ 0) (hAv : A.val *ᵥ v ≠ 0) :
    glAct A (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ (A.val *ᵥ v) hAv := by
  unfold glAct
  exact Projectivization.map_mk _ _ v hv

lemma mulVec_ne_x214 {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (v : Fin n → ℂ)
    (hv : v ≠ 0) : A.val *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have h1 : A.inv *ᵥ (A.val *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, A.inv_val, Matrix.one_mulVec]
  rw [← h1, h, Matrix.mulVec_zero]

lemma eig_x214 {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (h : ∀ p : Projectivization ℂ (Fin n → ℂ), glAct A p = p) (v : Fin n → ℂ) (hv : v ≠ 0) :
    ∃ a : ℂ, A.val *ᵥ v = a • v := by
  have := h (Projectivization.mk ℂ v hv)
  rw [glAct_mk_x214 A v hv (mulVec_ne_x214 A v hv),
    Projectivization.mk_eq_mk_iff'] at this
  obtain ⟨a, ha⟩ := this
  exact ⟨a, ha.symm⟩

lemma single_ne_x214 {n : ℕ} (i : Fin n) : (Pi.single i (1 : ℂ) : Fin n → ℂ) ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

theorem OMA.solution : type_of% @OMA.S_mo_337929.main := by
  intro n hn
  refine ⟨?_, ?_, ?_⟩
  · intro p
    induction p using Projectivization.ind with
    | h v hv =>
      rw [glAct_mk_x214 _ v hv (mulVec_ne_x214 _ v hv)]
      congr 1
      simp
  · intro A B p
    induction p using Projectivization.ind with
    | h v hv =>
      rw [glAct_mk_x214 _ v hv (mulVec_ne_x214 _ v hv),
        glAct_mk_x214 _ v hv (mulVec_ne_x214 _ v hv),
        glAct_mk_x214 _ _ (mulVec_ne_x214 _ v hv) (mulVec_ne_x214 _ _ (mulVec_ne_x214 _ v hv))]
      congr 1
      simp [Matrix.mulVec_mulVec]
  · intro A
    constructor
    · intro h
      have hv : ∀ j : Fin n, ∃ a : ℂ, A.val *ᵥ Pi.single j 1 = a • Pi.single j 1 :=
        fun j => eig_x214 A h _ (single_ne_x214 j)
      choose a ha using hv
      have key : ∀ i j, a i = a j := by
        intro i j
        by_cases hij : i = j
        · rw [hij]
        have hne : (Pi.single i (1 : ℂ) + Pi.single j 1 : Fin n → ℂ) ≠ 0 := by
          intro h0
          have := congrFun h0 i
          simp [hij] at this
        obtain ⟨b, hb⟩ := eig_x214 A h _ hne
        rw [Matrix.mulVec_add, ha i, ha j] at hb
        have hi := congrFun hb i
        have hj := congrFun hb j
        simp [hij, Ne.symm hij] at hi hj
        rw [hi, hj]
      have hentry : ∀ i j, A.val i j = a j * (if i = j then 1 else 0) := by
        intro i j
        have := congrFun (ha j) i
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul] at this
        rw [this]
        by_cases hij : i = j <;> simp [hij]
      let i0 : Fin n := ⟨0, by omega⟩
      have hc : a i0 ≠ 0 := by
        intro h0
        have hA0 : A.val = 0 := by
          ext i j
          rw [hentry, key j i0, h0]
          simp
        have h1 := A.val_inv
        rw [hA0, Matrix.zero_mul] at h1
        have : Nonempty (Fin n) := ⟨i0⟩
        exact zero_ne_one h1
      refine ⟨Units.mk0 (a i0) hc, ?_⟩
      ext i j
      rw [hentry, key j i0]
      simp [Matrix.one_apply]
    · rintro ⟨c, hc⟩ p
      induction p using Projectivization.ind with
      | h v hv =>
        rw [glAct_mk_x214 _ v hv (mulVec_ne_x214 _ v hv), Projectivization.mk_eq_mk_iff']
        refine ⟨(c : ℂ), ?_⟩
        rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec]
