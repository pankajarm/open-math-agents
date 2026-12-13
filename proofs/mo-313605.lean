import OMAStatements.S_mo_313605
import Mathlib
-- Credit: @pankajarm

namespace OMA.P313605

theorem ip_unitary {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (hU : U.conjTranspose * U = 1)
    (u v : Fin N → ℂ) :
    ∑ i : Fin N, star ((U.mulVec u) i) * (U.mulVec v) i = ∑ i : Fin N, star (u i) * v i := by
  have h1 : ∀ w x : Fin N → ℂ, ∑ i : Fin N, star (w i) * x i = (star w) ⬝ᵥ x := by
    intro w x; simp [dotProduct]
  rw [h1, h1, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

theorem comp_two {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i0 i1 : Fin N) (h : i0 ≠ i1)
    (a b c : ℂ)
    (hv : (fun i => star ((a • Pi.single i0 (1:ℂ) + b • Pi.single i1 (1:ℂ) : Fin N → ℂ) i))
      = c • M.mulVec (a • Pi.single i0 (1:ℂ) + b • Pi.single i1 (1:ℂ))) :
    star a = c * (a * M i0 i0 + b * M i0 i1) ∧ star b = c * (a * M i1 i0 + b * M i1 i1) := by
  have e0 := congrFun hv i0
  have e1 := congrFun hv i1
  simp [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one, h, h.symm,
    Pi.single_apply] at e0 e1
  exact ⟨e0, e1⟩

end OMA.P313605

open OMA.P313605 in
theorem OMA.solution : type_of% @OMA.S_mo_313605.main := by
  intro N ip fsProb tau
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U hU
    have hip : ∀ u v : Fin N → ℂ, ip (U.mulVec u) (U.mulVec v) = ip u v :=
      fun u v => ip_unitary U hU u v
    refine ⟨fun u v => ⟨hip u v, ?_⟩, ?_⟩
    · simp only [fsProb, hip]
    constructor
    · intro hv
      have hoff : ∀ i j : Fin N, i ≠ j → U i j = 0 := by
        intro i j hij
        obtain ⟨c, hc⟩ := hv (Pi.single j 1)
        have := congrFun hc i
        simpa [Matrix.mulVec_single_one, Pi.single_apply, hij] using this
      have hdiag : ∀ i j : Fin N, U i i = U j j := by
        intro i j
        by_cases hij : i = j
        · rw [hij]
        obtain ⟨c, hc⟩ := hv (Pi.single i 1 + Pi.single j 1)
        have h1 := congrFun hc i
        have h2 := congrFun hc j
        simp [Matrix.mulVec_add, Matrix.mulVec_single_one, Pi.single_apply, hij,
          Ne.symm hij, hoff i j hij, hoff j i (Ne.symm hij)] at h1 h2
        rw [h1, h2]
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN
        exact ⟨1, by simp, Subsingleton.elim _ _⟩
      · let i0 : Fin N := ⟨0, hN⟩
        refine ⟨U i0 i0, ?_, ?_⟩
        · have := congrFun (congrFun hU i0) i0
          rw [Matrix.mul_apply] at this
          rw [Finset.sum_eq_single i0] at this
          · simp only [Matrix.conjTranspose_apply, Matrix.one_apply_eq] at this
            have h2 : ((‖U i0 i0‖ ^ 2 : ℝ) : ℂ) = 1 := by
              rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]; exact this
            have h2' : ‖U i0 i0‖ ^ 2 = 1 := by exact_mod_cast h2
            have h3 : 0 ≤ ‖U i0 i0‖ := norm_nonneg _
            nlinarith
          · intro k _ hk
            simp [Matrix.conjTranspose_apply, hoff k i0 hk]
          · simp
        · ext i j
          by_cases hij : i = j
          · subst hij; simp [hdiag i i0]
          · simp [hoff i j hij, hij]
    · rintro ⟨lam, -, rfl⟩ v
      exact ⟨lam, by simp [Matrix.smul_mulVec, Matrix.one_mulVec]⟩
  · intro u v
    refine ⟨by funext i; simp [tau], ?_⟩
    have hs : ∀ w x : Fin N → ℂ, ip (tau w) (tau x) = star (ip w x) := by
      intro w x; simp [ip, tau, star_sum, mul_comm]
    simp only [fsProb, hs, Complex.star_def, Complex.conj_re, Complex.norm_conj]
  · intro U hU
    constructor
    · ext i j
      have := congrArg star (congrFun (congrFun hU i) j)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_sum,
        star_mul, star_star] at this ⊢
      rw [Matrix.one_apply] at this ⊢
      split_ifs at this ⊢ <;> simpa [mul_comm] using this
    · intro v
      funext i
      simp [tau, Matrix.mulVec, dotProduct, star_sum]
  · intro hN ⟨M, hM⟩
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have use : ∀ a b : ℂ, ∃ c : ℂ, c ≠ 0 ∧ star a = c * (a * M i0 i0 + b * M i0 i1) ∧
        star b = c * (a * M i1 i0 + b * M i1 i1) := by
      intro a b
      obtain ⟨c, hc, h⟩ := hM (a • Pi.single i0 (1:ℂ) + b • Pi.single i1 (1:ℂ))
      exact ⟨c, hc, comp_two M i0 i1 h01 a b c h⟩
    obtain ⟨c0, hc0, -, h0b⟩ := use 1 0
    obtain ⟨c1, hc1, h1a, -⟩ := use 0 1
    simp at h0b h1a
    have hM10 : M i1 i0 = 0 := by
      rcases h0b with h | h
      · exact absurd h hc0
      · exact h
    have hM01 : M i0 i1 = 0 := by
      rcases h1a with h | h
      · exact absurd h hc1
      · exact h
    obtain ⟨c, hc, ha, hb⟩ := use 1 1
    obtain ⟨d, hd, hda, hdb⟩ := use 1 Complex.I
    simp [hM10, hM01] at ha hb hda hdb
    have : M i0 i0 = M i1 i1 := by
      have := ha.symm.trans hb
      exact mul_left_cancel₀ hc this
    rw [this] at hda
    have : Complex.I = -Complex.I := by
      have e : -Complex.I = Complex.I * (d * M i1 i1) := by rw [hdb]; ring
      rw [← hda] at e; simpa using e.symm
    have := congrArg Complex.im this
    norm_num at this
