import OMAStatements.S_mo_377511
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_377511.Aux

open Matrix Equiv

noncomputable def epsF {N : ℕ} (f : Fin N → Fin N) : ℂ :=
  ∑ σ : Perm (Fin N), if f = ⇑σ then ((Perm.sign σ : ℤ) : ℂ) else 0

lemma det_formula {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    A.det = ∑ f : Fin N → Fin N, (∏ r, A r (f r)) * epsF f := by
  rw [← det_transpose, det_apply']
  unfold epsF
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, transpose_apply]
  ring

lemma epsF_eq {N : ℕ} (j : Fin N → Fin N) :
    epsF j = ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix j id).det := by
  rw [det_formula]
  rw [Finset.sum_eq_single j]
  · simp [one_apply]
  · intro f _ hf
    have : ∃ r, j r ≠ f r := by
      by_contra h; simp only [not_exists, not_not] at h; exact hf (funext fun r => (h r).symm)
    obtain ⟨r, hr⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [one_apply, hr]), zero_mul]
  · simp

lemma block {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : g.det = 1) (j : Fin N → Fin N) :
    ∑ f : Fin N → Fin N, (∏ r, g (j r) (f r)) * epsF f = epsF j := by
  have h1 := det_formula (g.submatrix j id)
  simp only [submatrix_apply, id] at h1
  rw [← h1, epsF_eq]
  have : g.submatrix j id = ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix j id) * g := by
    ext a b; simp [mul_apply, one_apply]
  rw [this, det_mul, hg, mul_one]


noncomputable def blk (N c : ℕ) : Fin c × Fin N ≃ Fin (N * c) :=
  finProdFinEquiv.trans (finCongr (mul_comm c N))

noncomputable def vec (N c : ℕ) : (Fin (N * c) → Fin N) → ℂ :=
  fun i => ∏ b : Fin c, epsF (fun r => i (blk N c (b, r)))

noncomputable def resh (N c : ℕ) : (Fin (N * c) → Fin N) ≃ (Fin c → Fin N → Fin N) :=
  ((blk N c).arrowCongr (Equiv.refl (Fin N))).symm.trans (Equiv.curry _ _ _)

lemma resh_apply (N c : ℕ) (i : Fin (N * c) → Fin N) (b : Fin c) (r : Fin N) :
    resh N c i b r = i (blk N c (b, r)) := by
  simp [resh, Equiv.arrowCongr]

lemma resh_apply' (N c : ℕ) (i : Fin (N * c) → Fin N) (b : Fin c) :
    resh N c i b = fun r => i (blk N c (b, r)) := funext (resh_apply N c i b)

lemma vec_inv {N c : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : g.det = 1) :
    OMA.S_mo_377511.act g (N * c) (vec N c) = vec N c := by
  funext j
  unfold OMA.S_mo_377511.act vec
  have hp : ∀ i : Fin (N * c) → Fin N, (∏ k, g (j k) (i k)) =
      ∏ b : Fin c, ∏ r : Fin N, g (j (blk N c (b, r))) (i (blk N c (b, r))) := by
    intro i
    rw [← Fintype.prod_prod_type']
    exact (Fintype.prod_equiv (blk N c) _ _ (fun _ => rfl)).symm
  simp_rw [hp, ← Finset.prod_mul_distrib]
  rw [Fintype.sum_equiv (resh N c) _
    (fun φ => ∏ b : Fin c, (∏ r, g (j (blk N c (b, r))) (φ b r)) * epsF (φ b))
    (fun i => by simp only [resh_apply'])]
  rw [← Fintype.prod_sum (fun b (f : Fin N → Fin N) =>
    (∏ r, g (j (blk N c (b, r))) (f r)) * epsF f)]
  refine Finset.prod_congr rfl (fun b _ => ?_)
  exact block g hg (fun r => j (blk N c (b, r)))

lemma epsF_id (N : ℕ) : epsF (fun r : Fin N => r) = 1 := by
  rw [epsF_eq]; show ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix id id).det = 1; simp

lemma vec_ne (N c : ℕ) : vec N c ≠ 0 := by
  intro h
  have := congrFun h (fun k => ((blk N c).symm k).2)
  simp only [vec, Pi.zero_apply] at this
  simp [Equiv.symm_apply_apply, epsF_id] at this

end OMA.S_mo_377511.Aux

namespace OMA.S_mo_377511.Aux

lemma act_scalar {N n : ℕ} (ω : ℂ) (v : (Fin n → Fin N) → ℂ) :
    OMA.S_mo_377511.act (ω • (1 : Matrix (Fin N) (Fin N) ℂ)) n v = ω ^ n • v := by
  funext j
  unfold OMA.S_mo_377511.act
  rw [Finset.sum_eq_single j]
  · simp [Matrix.one_apply, Finset.prod_const]
  · intro i _ hij
    have : ∃ k, j k ≠ i k := by
      by_contra h; simp only [not_exists, not_not] at h; exact hij (funext fun k => (h k).symm)
    obtain ⟨k, hk⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Matrix.one_apply, hk]), zero_mul]
  · simp

end OMA.S_mo_377511.Aux

theorem OMA.solution : type_of% @OMA.S_mo_377511.main := by
  intro N hN n hn
  constructor
  · rintro ⟨v, hv0, hv⟩
    have hω := Complex.isPrimitiveRoot_exp N hN.ne'
    set ω := Complex.exp (2 * Real.pi * Complex.I / N) with hωdef
    have hmem : ω • (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      have hn1 : ‖ω‖ = 1 := hω.norm'_eq_one hN.ne'
      refine ⟨?_, ?_⟩
      · rw [star_smul, star_one, smul_mul_smul_comm, mul_one]
        have : ω * star ω = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn1]; simp
        rw [this, one_smul]
      · rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hω.pow_eq_one]
    have h1 := hv _ hmem
    rw [OMA.S_mo_377511.Aux.act_scalar] at h1
    have : ∃ j, v j ≠ 0 := by
      by_contra h; simp only [not_exists, not_not] at h; exact hv0 (funext h)
    obtain ⟨j, hj⟩ := this
    have h2 := congrFun h1 j
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have : ω ^ n = 1 := by
      have h3 : (ω ^ n - 1) * v j = 0 := by rw [sub_mul, h2]; ring
      rcases mul_eq_zero.mp h3 with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hj
    exact hω.dvd_of_pow_eq_one n this
  · rintro ⟨c, rfl⟩
    exact ⟨OMA.S_mo_377511.Aux.vec N c, OMA.S_mo_377511.Aux.vec_ne N c,
      fun g hg => OMA.S_mo_377511.Aux.vec_inv g (Matrix.mem_specialUnitaryGroup_iff.mp hg).2⟩
