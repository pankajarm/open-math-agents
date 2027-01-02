import OMAStatements.S_mo_427364_c2
import Mathlib

namespace W6

theorem notSurj (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (hM : 2 ≤ |M.det|) :
    ∃ j : Fin n, ∀ k : Fin n → ℤ, M.mulVec k ≠ Pi.single j 1 := by
  by_contra h
  push Not at h
  choose k hk using h
  have hMN : M * Matrix.of (fun i j => k j i) = 1 := by
    ext i j
    have := congrFun (hk j) i
    simp only [Matrix.mulVec, dotProduct] at this
    simp only [Matrix.mul_apply, Matrix.of_apply, this]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Matrix.one_apply_ne hij]
  have hd := congrArg Matrix.det hMN
  rw [Matrix.det_mul, Matrix.det_one] at hd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hd with h1 | h1 <;> rw [h1] at hM <;> norm_num at hM

theorem reduce (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (hM : 2 ≤ |M.det|) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ ∀ i, |(M.updateCol i v).det| < |M.det| := by
  obtain ⟨j, hj⟩ := notSurj n M hM
  have hD : M.det ≠ 0 := by intro h; rw [h] at hM; norm_num at hM
  set u := M.adjugate.mulVec (Pi.single j 1) with hu
  set k : Fin n → ℤ := fun i => u i / M.det with hk
  refine ⟨Pi.single j 1 - M.mulVec k, ?_, ?_⟩
  · intro h
    exact hj k (sub_eq_zero.mp h).symm
  · intro i
    have hc : (M.updateCol i (Pi.single j 1 - M.mulVec k)).det = u i % M.det := by
      rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hu, hk]
      have := Int.mul_ediv_add_emod (u i) M.det
      linarith
    rw [hc, abs_of_nonneg (Int.emod_nonneg _ hD)]
    exact Int.emod_lt_abs _ hD

theorem slope_eq (p q : Fin 2 → ℤ) (hp : p ≠ 0) (hq : q ≠ 0) (h : p 0 * q 1 - p 1 * q 0 = 0) :
    OMA.S_mo_427364_c2.slope p = OMA.S_mo_427364_c2.slope q := by
  unfold OMA.S_mo_427364_c2.slope
  by_cases ha : p 0 = 0
  · have hp1 : p 1 ≠ 0 := by
      intro h1; apply hp; funext i; fin_cases i <;> simp [ha, h1]
    have hb : q 0 = 0 := by
      rw [ha] at h
      rcases mul_eq_zero.mp (by linarith : p 1 * q 0 = 0) with h2 | h2
      · exact absurd h2 hp1
      · exact h2
    simp [ha, hb]
  · by_cases hb : q 0 = 0
    · exfalso
      rw [hb] at h
      have hq1 : q 1 = 0 := by
        rcases mul_eq_zero.mp (by linarith : p 0 * q 1 = 0) with h2 | h2
        · exact absurd h2 ha
        · exact h2
      apply hq; funext i; fin_cases i <;> simp [hb, hq1]
    · have ha' : (p 0 : ℚ) ≠ 0 := by exact_mod_cast ha
      have hb' : (q 0 : ℚ) ≠ 0 := by exact_mod_cast hb
      have h' : (p 0 : ℚ) * q 1 - p 1 * q 0 = 0 := by exact_mod_cast h
      field_simp
      linarith

end W6

theorem OMA.solution : type_of% @OMA.S_mo_427364_c2.main := by
  refine ⟨W6.reduce, ?_, ?_⟩
  swap
  · refine ⟨?_, ?_, ?_⟩
    · intro M hM
      unfold OMA.S_mo_427364_c2.slopeSymbol
      split_ifs with h
      · rfl
      · push Not at h
        rw [W6.slope_eq (M.transpose 1) (M.transpose 0) h.2 h.1]
        · ring
        · rw [Matrix.det_fin_two] at hM
          simp only [Matrix.transpose_apply]
          linarith
    · intro M v hM hv
      have e0 : (M.updateCol 0 v).transpose 0 = v := by
        funext i; simp
      have e1 : (M.updateCol 0 v).transpose 1 = M.transpose 1 := by
        funext i; simp
      have f0 : (M.updateCol 1 v).transpose 0 = M.transpose 0 := by
        funext i; simp
      have f1 : (M.updateCol 1 v).transpose 1 = v := by
        funext i; simp
      rw [Fin.sum_univ_two]
      unfold OMA.S_mo_427364_c2.slopeSymbol
      rw [e0, e1, f0, f1]
      simp only [hv, hM 0, hM 1, or_self, if_false]
      ring
    · simp [OMA.S_mo_427364_c2.slopeSymbol, OMA.S_mo_427364_c2.slope, funext_iff,
        Fin.forall_fin_two]
  intro n A _ φ h0 hrel h1 M
  induction h : M.det.natAbs using Nat.strong_induction_on generalizing M with
  | _ d ih =>
    rcases Nat.lt_or_ge d 2 with hd | hd
    · interval_cases d
      · exact h0 M (Int.natAbs_eq_zero.mp h)
      · exact h1 M (by rw [Int.abs_eq_natAbs, h]; rfl)
    · have h2 : 2 ≤ |M.det| := by rw [Int.abs_eq_natAbs, h]; exact_mod_cast hd
      obtain ⟨v, hv, hlt⟩ := W6.reduce n M h2
      have hcol : ∀ j, M.transpose j ≠ 0 := by
        intro j hj
        have : M.det = 0 := by
          rw [← Matrix.det_transpose]
          exact Matrix.det_eq_zero_of_row_eq_zero j (fun i => congrFun hj i)
        rw [this] at h2; norm_num at h2
      rw [hrel M v hcol hv]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      refine ih _ ?_ _ rfl
      have := hlt i
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, h] at this
      exact_mod_cast this
