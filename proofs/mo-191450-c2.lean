import OMAStatements.S_mo_191450_c2

open Polynomial
namespace OMA.S_mo_191450_c2

private noncomputable def omegaCut {n : ℕ} (ω : Fin n → ℂ) (i : Fin n) : Polynomial ℂ :=
  ∏ j ∈ Finset.univ.erase i, (X - C (ω j))

private lemma omega_eq_mul_cut {n : ℕ} (ω : Fin n → ℂ) (i : Fin n) :
    Omega n ω = (X - C (ω i)) * omegaCut ω i := by
  unfold Omega omegaCut
  exact (Finset.mul_prod_erase Finset.univ (fun j => X - C (ω j)) (Finset.mem_univ i)).symm

private lemma omegaCut_monic {n : ℕ} (ω : Fin n → ℂ) (i : Fin n) :
    (omegaCut ω i).Monic :=
  monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C (ω j))

private lemma omegaCut_natDegree {n : ℕ} (ω : Fin n → ℂ) (i : Fin n) :
    (omegaCut ω i).natDegree = n - 1 := by
  rw [omegaCut, natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (ω j))]
  simp

private lemma omega_monic {n : ℕ} (ω : Fin n → ℂ) : (Omega n ω).Monic :=
  monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C (ω j))

private lemma omega_natDegree {n : ℕ} (ω : Fin n → ℂ) : (Omega n ω).natDegree = n := by
  rw [Omega, natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (ω j))]
  simp

private lemma omegaCut_eval_ne {n : ℕ} {ω : Fin n → ℂ} {i j : Fin n} (h : j ≠ i) :
    (omegaCut ω i).eval (ω j) = 0 := by
  rw [omegaCut, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩) (by simp)

private lemma omegaCut_eval_self {n : ℕ} {ω : Fin n → ℂ} (hw : Function.Injective ω) (i : Fin n) :
    (omegaCut ω i).eval (ω i) ≠ 0 := by
  rw [omegaCut, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
  exact fun h => (Finset.mem_erase.mp hj).1 (hw h.symm)

private lemma omega_deriv_eval {n : ℕ} (ω : Fin n → ℂ) (i : Fin n) :
    (derivative (Omega n ω)).eval (ω i) = (omegaCut ω i).eval (ω i) := by
  rw [omega_eq_mul_cut ω i]
  simp [derivative_mul, derivative_sub]

private lemma omega_deriv2_eval {n : ℕ} (ω : Fin n → ℂ) (i : Fin n) :
    (derivative (derivative (Omega n ω))).eval (ω i) =
      2 * (derivative (omegaCut ω i)).eval (ω i) := by
  rw [omega_eq_mul_cut ω i]
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    derivative_add, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  ring

private lemma derivative_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    derivative (∏ j ∈ s, (X - C (f j))) =
      ∑ j ∈ s, ∏ k ∈ s.erase j, (X - C (f k)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, derivative_sub, derivative_X, derivative_C,
      sub_zero, one_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hja : j ≠ a := fun h => ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert (by simp [ha])]

private lemma omega_logderiv_eq {n : ℕ} (ω : Fin n → ℂ) (hw : Function.Injective ω) (i : Fin n) :
    (derivative (derivative (Omega n ω))).eval (ω i) / (derivative (Omega n ω)).eval (ω i) =
      ∑ j ∈ Finset.univ.erase i, (2 : ℂ) / (ω i - ω j) := by
  rw [omega_deriv2_eval, omega_deriv_eval]
  have hcut : (omegaCut ω i).eval (ω i) ≠ 0 := omegaCut_eval_self hw i
  have hder : (derivative (omegaCut ω i)).eval (ω i) =
      ∑ j ∈ Finset.univ.erase i, ∏ k ∈ (Finset.univ.erase i).erase j, (ω i - ω k) := by
    rw [omegaCut, derivative_prod_X_sub_C, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_prod]
    simp
  rw [hder, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hprod : (omegaCut ω i).eval (ω i) =
      (ω i - ω j) * ∏ k ∈ (Finset.univ.erase i).erase j, (ω i - ω k) := by
    rw [omegaCut, eval_prod, ← Finset.mul_prod_erase _ _ hj]
    simp
  have hne : ω i - ω j ≠ 0 :=
    sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hw h.symm))
  have hsubne : (∏ k ∈ (Finset.univ.erase i).erase j, (ω i - ω k)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact hcut hprod
  rw [hprod]
  field_simp

private lemma dualEta_eq_cut {n : ℕ} (ω η : Fin n → ℂ) (i : Fin n) :
    dualEta n ω η i =
      2 * (derivative (omegaCut ω i)).eval (ω i) / (omegaCut ω i).eval (ω i) - η i := by
  rw [dualEta, omega_deriv2_eval, omega_deriv_eval]

private lemma dualEta_eq_sum {n : ℕ} (ω η : Fin n → ℂ) (hw : Function.Injective ω) (i : Fin n) :
    dualEta n ω η i = (∑ j ∈ Finset.univ.erase i, (2 : ℂ) / (ω i - ω j)) - η i := by
  rw [dualEta, omega_logderiv_eq ω hw i]

private noncomputable def polyOfVec (d : ℕ) : (Fin (d + 1) → ℂ) →ₗ[ℂ] Polynomial ℂ where
  toFun v := ∑ k : Fin (d + 1), C (v k) * X ^ (k : ℕ)
  map_add' u v := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_C_mul,
      Finset.mul_sum, mul_assoc]

private lemma polyOfVec_natDegree (d : ℕ) (v : Fin (d + 1) → ℂ) :
    (polyOfVec d v).natDegree ≤ d := by
  change (∑ k : Fin (d + 1), C (v k) * X ^ (k : ℕ)).natDegree ≤ d
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.lt_succ_iff.mp k.isLt))

private lemma coeff_polyOfVec (d : ℕ) (v : Fin (d + 1) → ℂ) (k : Fin (d + 1)) :
    (polyOfVec d v).coeff (k : ℕ) = v k := by
  simp only [polyOfVec, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    have hne : (k : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
    simp [hne]
  · simp

private lemma polyOfVec_coeff (d : ℕ) (p : Polynomial ℂ) (hp : p.natDegree ≤ d) :
    polyOfVec d (fun k : Fin (d + 1) => p.coeff (k : ℕ)) = p := by
  ext m
  by_cases hm : m < d + 1
  · exact coeff_polyOfVec d (fun k : Fin (d + 1) => p.coeff (k : ℕ)) ⟨m, hm⟩
  · have hdeg : (polyOfVec d (fun k : Fin (d + 1) => p.coeff (k : ℕ))).natDegree < m :=
      lt_of_le_of_lt (polyOfVec_natDegree d _) (by omega)
    have hpdeg : p.natDegree < m := lt_of_le_of_lt hp (by omega)
    rw [coeff_eq_zero_of_natDegree_lt hdeg, coeff_eq_zero_of_natDegree_lt hpdeg]

private lemma constraintMatrix_mulVec_eq (n d : ℕ) (ω η : Fin n → ℂ)
    (v : Fin (d + 1) → ℂ) (i : Fin n) :
    (constraintMatrix n d ω η).mulVecLin v i =
      η i * (polyOfVec d v).eval (ω i) - (derivative (polyOfVec d v)).eval (ω i) := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, constraintMatrix, Matrix.of_apply,
    polyOfVec, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum, map_sum,
    derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
    eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private noncomputable def kerEquiv (n d : ℕ) (ω η : Fin n → ℂ) :
    LinearMap.ker (constraintMatrix n d ω η).mulVecLin ≃ₗ[ℂ] Z n d ω η where
  toFun v := ⟨polyOfVec d v.1, ⟨polyOfVec_natDegree d v.1, fun i => by
    have h0 : (constraintMatrix n d ω η).mulVecLin v.1 i = 0 := congrFun v.2 i
    rw [constraintMatrix_mulVec_eq] at h0
    exact (sub_eq_zero.mp h0).symm⟩⟩
  invFun p := ⟨fun k => p.1.coeff (k : ℕ), by
    rw [LinearMap.mem_ker]
    funext i
    rw [constraintMatrix_mulVec_eq, polyOfVec_coeff d p.1 p.2.1, p.2.2 i, sub_self]
    rfl⟩
  left_inv v := by
    ext k
    exact coeff_polyOfVec d v.1 k
  right_inv p := Subtype.ext (polyOfVec_coeff d p.1 p.2.1)
  map_add' u v := by
    apply Subtype.ext
    exact map_add (polyOfVec d) u.1 v.1
  map_smul' c v := by
    apply Subtype.ext
    exact map_smul (polyOfVec d) c v.1

private lemma finrank_Z_add_rank (n d : ℕ) (ω η : Fin n → ℂ) :
    Module.finrank ℂ (Z n d ω η) + (constraintMatrix n d ω η).rank = d + 1 := by
  have h := (constraintMatrix n d ω η).mulVecLin.finrank_range_add_finrank_ker
  have hdom : Module.finrank ℂ (Fin (d + 1) → ℂ) = d + 1 := by simp
  rw [hdom, (kerEquiv n d ω η).finrank_eq] at h
  change (constraintMatrix n d ω η).rank + Module.finrank ℂ (Z n d ω η) = d + 1 at h
  omega

private lemma rank_add_finrank_ker_transpose (n d : ℕ) (ω η : Fin n → ℂ) :
    (constraintMatrix n d ω η).rank +
      Module.finrank ℂ (LinearMap.ker (constraintMatrix n d ω η).transpose.mulVecLin) = n := by
  have h := (constraintMatrix n d ω η).transpose.mulVecLin.finrank_range_add_finrank_ker
  have hdom : Module.finrank ℂ (Fin n → ℂ) = n := by simp
  rw [hdom] at h
  have htr : (constraintMatrix n d ω η).transpose.rank = (constraintMatrix n d ω η).rank :=
    Matrix.rank_transpose (constraintMatrix n d ω η)
  change (constraintMatrix n d ω η).transpose.rank +
    Module.finrank ℂ (LinearMap.ker (constraintMatrix n d ω η).transpose.mulVecLin) = n at h
  rw [htr] at h
  exact h

private lemma Z_finrank_eq_zero_iff (n d : ℕ) (ω η : Fin n → ℂ) :
    Module.finrank ℂ (Z n d ω η) = 0 ↔ Z n d ω η = ⊥ := by
  rw [← (kerEquiv n d ω η).finrank_eq, Submodule.finrank_eq_zero]
  constructor
  · intro hbot
    rw [Submodule.eq_bot_iff] at hbot ⊢
    intro p hp
    have h0 : (kerEquiv n d ω η).symm ⟨p, hp⟩ = 0 :=
      Subtype.ext (hbot _ ((kerEquiv n d ω η).symm ⟨p, hp⟩).2)
    have h1 := congrArg (fun x => (kerEquiv n d ω η x).1) h0
    simpa using h1
  · intro hbot
    rw [Submodule.eq_bot_iff] at hbot ⊢
    intro v hv
    have h0 : kerEquiv n d ω η ⟨v, hv⟩ = 0 :=
      Subtype.ext (hbot _ (kerEquiv n d ω η ⟨v, hv⟩).2)
    have h1 := congrArg (fun x => ((kerEquiv n d ω η).symm x).1) h0
    simpa using h1

private lemma dvd_sq_of_eval_zero_of_deriv_zero {p : Polynomial ℂ} {a : ℂ}
    (h0 : p.eval a = 0) (h1 : (derivative p).eval a = 0) :
    (X - C a) ^ 2 ∣ p := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr h0
  have hq : q.eval a = 0 := by
    simpa [derivative_mul, derivative_sub] using h1
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.mpr hq
  exact ⟨r, by ring⟩

private lemma isCoprime_X_sub_C {a b : ℂ} (h : a ≠ b) : IsCoprime (X - C a) (X - C b) := by
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr h.symm
  calc
    C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
        = C (b - a)⁻¹ * C (b - a) := by simp only [map_sub]; ring
    _ = C ((b - a)⁻¹ * (b - a)) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hba, map_one]

private lemma omega_sq_dvd_of_eval_deriv_zero {n : ℕ} {ω : Fin n → ℂ} (hw : Function.Injective ω)
    {r : Polynomial ℂ} (h0 : ∀ i, r.eval (ω i) = 0) (h1 : ∀ i, (derivative r).eval (ω i) = 0) :
    Omega n ω ^ 2 ∣ r := by
  have hprod : Omega n ω ^ 2 = ∏ i : Fin n, (X - C (ω i)) ^ 2 := by
    rw [Omega, Finset.prod_pow]
  rw [hprod]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact (isCoprime_X_sub_C (fun h => hij (hw h))).pow
  · intro i _
    exact dvd_sq_of_eval_zero_of_deriv_zero (h0 i) (h1 i)

private lemma eq_zero_of_omega_sq_dvd_of_natDegree_le {n : ℕ} {ω : Fin n → ℂ} {r : Polynomial ℂ}
    (hdvd : Omega n ω ^ 2 ∣ r) (hdeg : r.natDegree ≤ 2 * n - 1) (hn : 1 ≤ n) :
    r = 0 := by
  by_contra hr
  have hle := Polynomial.natDegree_le_of_dvd hdvd hr
  have hmon : (Omega n ω).Monic := omega_monic ω
  have hdeg2 : (Omega n ω ^ 2).natDegree = 2 * n := by
    rw [hmon.natDegree_pow, omega_natDegree]
  omega

private noncomputable def dualPoly {n : ℕ} (ω η : Fin n → ℂ) : (Fin n → ℂ) →ₗ[ℂ] Polynomial ℂ where
  toFun c := ∑ i : Fin n, C (c i) * (C (η i) * (X - C (ω i)) - 1) * omegaCut ω i ^ 2
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_C_mul,
      Finset.mul_sum, mul_assoc]

private lemma dualPoly_natDegree_le {n : ℕ} (ω η : Fin n → ℂ) (hn : 1 ≤ n) (c : Fin n → ℂ) :
    (dualPoly ω η c).natDegree ≤ 2 * n - 1 := by
  change (∑ i : Fin n, C (c i) * (C (η i) * (X - C (ω i)) - 1) * omegaCut ω i ^ 2).natDegree ≤
    2 * n - 1
  apply natDegree_sum_le_of_forall_le
  intro i _
  have h1 : (C (η i) * (X - C (ω i)) - 1).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    simp only [natDegree_one, max_le_iff, Nat.zero_le, and_true]
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
  have h2 : (omegaCut ω i ^ 2).natDegree ≤ 2 * (n - 1) := by
    exact (natDegree_pow_le).trans (by rw [omegaCut_natDegree])
  have h3 := natDegree_mul_le (p := C (c i) * (C (η i) * (X - C (ω i)) - 1))
    (q := omegaCut ω i ^ 2)
  have h4 := (natDegree_C_mul_le (c i) (C (η i) * (X - C (ω i)) - 1)).trans h1
  omega

private lemma dualPoly_eval {n : ℕ} (ω η : Fin n → ℂ) (c : Fin n → ℂ) (j : Fin n) :
    (dualPoly ω η c).eval (ω j) = -c j * (omegaCut ω j).eval (ω j) ^ 2 := by
  simp only [dualPoly, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum]
  rw [Finset.sum_eq_single j]
  · simp [eval_mul, eval_sub, eval_X, eval_C, eval_pow]
  · intro i _ hij
    simp [eval_mul, eval_pow, omegaCut_eval_ne (Ne.symm hij)]
  · simp

private lemma dualPoly_deriv_eval {n : ℕ} (ω η : Fin n → ℂ) (hw : Function.Injective ω)
    (c : Fin n → ℂ) (j : Fin n) :
    (derivative (dualPoly ω η c)).eval (ω j) =
      dualEta n ω η j * (dualPoly ω η c).eval (ω j) := by
  rw [dualPoly_eval, dualEta_eq_cut]
  simp only [dualPoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, eval_finsetSum]
  rw [Finset.sum_eq_single j]
  · have hcut : (omegaCut ω j).eval (ω j) ≠ 0 := omegaCut_eval_self hw j
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub, derivative_one,
      sub_zero, derivative_X, mul_one, derivative_pow, Nat.cast_ofNat,
      eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_pow, sub_self,
      mul_zero, zero_sub]
    field_simp
    ring
  · intro i _ hij
    have hz : (omegaCut ω i).eval (ω j) = 0 := omegaCut_eval_ne (Ne.symm hij)
    simp [derivative_mul, pow_two, hz]
  · simp

private lemma dualPoly_injective {n : ℕ} (ω η : Fin n → ℂ) (hw : Function.Injective ω) :
    Function.Injective (dualPoly ω η) := by
  intro c₁ c₂ h
  funext j
  have hev := congrArg (fun p => p.eval (ω j)) h
  rw [dualPoly_eval, dualPoly_eval] at hev
  have hne : (omegaCut ω j).eval (ω j) ^ 2 ≠ 0 := pow_ne_zero 2 (omegaCut_eval_self hw j)
  have hneg : -c₁ j = -c₂ j := mul_right_cancel₀ hne hev
  exact neg_inj.mp hneg

private lemma dualPoly_surjective_Z {n : ℕ} (ω η : Fin n → ℂ) (hn : 1 ≤ n)
    (hw : Function.Injective ω) {q : Polynomial ℂ} (hq : q ∈ Z n (2 * n - 1) ω (dualEta n ω η)) :
    ∃ c : Fin n → ℂ, dualPoly ω η c = q := by
  let c : Fin n → ℂ := fun j => -q.eval (ω j) / (omegaCut ω j).eval (ω j) ^ 2
  refine ⟨c, ?_⟩
  let r : Polynomial ℂ := q - dualPoly ω η c
  have hdeg : r.natDegree ≤ 2 * n - 1 :=
    (natDegree_sub_le _ _).trans (max_le hq.1 (dualPoly_natDegree_le ω η hn c))
  have h0 : ∀ j, r.eval (ω j) = 0 := by
    intro j
    have hcut : (omegaCut ω j).eval (ω j) ≠ 0 := omegaCut_eval_self hw j
    simp only [r, eval_sub, dualPoly_eval, c]
    field_simp
    ring
  have h1 : ∀ j, (derivative r).eval (ω j) = 0 := by
    intro j
    simp only [r, derivative_sub, eval_sub, hq.2 j, dualPoly_deriv_eval ω η hw c j]
    have hj := h0 j
    simp only [r, eval_sub] at hj
    have heq : q.eval (ω j) = (dualPoly ω η c).eval (ω j) := sub_eq_zero.mp hj
    rw [heq, sub_self]
  have hdvd : Omega n ω ^ 2 ∣ r := omega_sq_dvd_of_eval_deriv_zero hw h0 h1
  have hr0 : r = 0 := eq_zero_of_omega_sq_dvd_of_natDegree_le hdvd hdeg hn
  exact (sub_eq_zero.mp hr0).symm

private noncomputable def remPoly {n : ℕ} (ω η : Fin n → ℂ) (p : Polynomial ℂ) (c : Fin n → ℂ) :
    Polynomial ℂ :=
  ∑ i : Fin n,
    C (c i) *
      (C (η i * p.eval (ω i) - (derivative p).eval (ω i)) * (X - C (ω i)) - C (p.eval (ω i))) *
      omegaCut ω i ^ 2

private lemma omega_sq_dvd_mul_dualPoly_sub_remPoly {n : ℕ} (ω η : Fin n → ℂ)
    (p : Polynomial ℂ) (c : Fin n → ℂ) :
    Omega n ω ^ 2 ∣ (p * dualPoly ω η c - remPoly ω η p c) := by
  simp only [dualPoly, LinearMap.coe_mk, AddHom.coe_mk, remPoly, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  let F : Polynomial ℂ :=
    p * (C (η i) * (X - C (ω i)) - 1) -
      (C (η i * p.eval (ω i) - (derivative p).eval (ω i)) * (X - C (ω i)) - C (p.eval (ω i)))
  have hF0 : F.eval (ω i) = 0 := by
    simp only [F, eval_sub, eval_mul, eval_C, eval_X, eval_one, sub_self, mul_zero, zero_sub]
    ring
  have hF1 : (derivative F).eval (ω i) = 0 := by
    simp only [F, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_one, sub_zero, derivative_X, mul_one, eval_sub, eval_add, eval_mul, eval_C,
      eval_X, eval_one, sub_self, mul_zero, zero_sub]
    ring
  obtain ⟨s, hs⟩ := dvd_sq_of_eval_zero_of_deriv_zero hF0 hF1
  refine ⟨C (c i) * s, ?_⟩
  have hOm : Omega n ω ^ 2 = (X - C (ω i)) ^ 2 * omegaCut ω i ^ 2 := by
    rw [omega_eq_mul_cut ω i, mul_pow]
  rw [hOm]
  have hdiff :
      p * (C (c i) * (C (η i) * (X - C (ω i)) - 1) * omegaCut ω i ^ 2) -
        C (c i) *
          (C (η i * p.eval (ω i) - (derivative p).eval (ω i)) * (X - C (ω i)) - C (p.eval (ω i))) *
          omegaCut ω i ^ 2 =
        C (c i) * F * omegaCut ω i ^ 2 := by
    dsimp only [F]
    ring
  rw [hdiff, hs]
  ring

private lemma remPoly_natDegree_le {n : ℕ} (ω η : Fin n → ℂ) (hn : 1 ≤ n)
    (p : Polynomial ℂ) (c : Fin n → ℂ) :
    (remPoly ω η p c).natDegree ≤ 2 * n - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  have h1 : (C (η i * p.eval (ω i) - (derivative p).eval (ω i)) * (X - C (ω i)) -
      C (p.eval (ω i))).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    simp only [natDegree_C, max_le_iff, Nat.zero_le, and_true]
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
  have h2 : (omegaCut ω i ^ 2).natDegree ≤ 2 * (n - 1) :=
    natDegree_pow_le.trans (by rw [omegaCut_natDegree])
  have h3 := natDegree_mul_le
    (p := C (c i) * (C (η i * p.eval (ω i) - (derivative p).eval (ω i)) * (X - C (ω i)) -
      C (p.eval (ω i))))
    (q := omegaCut ω i ^ 2)
  have h4 := (natDegree_C_mul_le (c i) _).trans h1
  omega

private lemma coeff_remPoly_top {n : ℕ} (ω η : Fin n → ℂ) (hn : 1 ≤ n)
    (p : Polynomial ℂ) (c : Fin n → ℂ) :
    (remPoly ω η p c).coeff (2 * n - 1) =
      ∑ i : Fin n, c i * (η i * p.eval (ω i) - (derivative p).eval (ω i)) := by
  rw [remPoly, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsplit :
      C (c i) *
        (C (η i * p.eval (ω i) - (derivative p).eval (ω i)) * (X - C (ω i)) - C (p.eval (ω i))) *
        omegaCut ω i ^ 2 =
      C (c i * (η i * p.eval (ω i) - (derivative p).eval (ω i))) *
          ((X - C (ω i)) * omegaCut ω i ^ 2) -
        C (c i * p.eval (ω i)) * omegaCut ω i ^ 2 := by
    simp only [map_mul]
    ring
  rw [hsplit, coeff_sub, coeff_C_mul, coeff_C_mul]
  have hlow : (omegaCut ω i ^ 2).natDegree < 2 * n - 1 := by
    have hle : (omegaCut ω i ^ 2).natDegree ≤ 2 * (n - 1) :=
      natDegree_pow_le.trans (by rw [omegaCut_natDegree])
    omega
  rw [coeff_eq_zero_of_natDegree_lt hlow, mul_zero, sub_zero]
  have hmon : ((X - C (ω i)) * omegaCut ω i ^ 2).Monic :=
    (monic_X_sub_C (ω i)).mul ((omegaCut_monic ω i).pow 2)
  have hdeg : ((X - C (ω i)) * omegaCut ω i ^ 2).natDegree = 2 * n - 1 := by
    rw [Monic.natDegree_mul (monic_X_sub_C (ω i)) ((omegaCut_monic ω i).pow 2),
      natDegree_X_sub_C, (omegaCut_monic ω i).natDegree_pow, omegaCut_natDegree]
    omega
  rw [← hdeg, hmon.coeff_natDegree, mul_one]

private lemma coeff_mul_dualPoly_top {n : ℕ} (ω η : Fin n → ℂ) (hn : 1 ≤ n)
    (p : Polynomial ℂ) (c : Fin n → ℂ) (hdeg : (p * dualPoly ω η c).natDegree ≤ 2 * n - 1) :
    (p * dualPoly ω η c).coeff (2 * n - 1) =
      ∑ i : Fin n, c i * (η i * p.eval (ω i) - (derivative p).eval (ω i)) := by
  have hdvd := omega_sq_dvd_mul_dualPoly_sub_remPoly ω η p c
  have hsubdeg : (p * dualPoly ω η c - remPoly ω η p c).natDegree ≤ 2 * n - 1 :=
    (natDegree_sub_le _ _).trans (max_le hdeg (remPoly_natDegree_le ω η hn p c))
  have heq : p * dualPoly ω η c = remPoly ω η p c :=
    sub_eq_zero.mp (eq_zero_of_omega_sq_dvd_of_natDegree_le hdvd hsubdeg hn)
  rw [heq, coeff_remPoly_top ω η hn p c]

private lemma transpose_mulVec_apply (n d : ℕ) (ω η : Fin n → ℂ) (c : Fin n → ℂ)
    (k : Fin (d + 1)) :
    (constraintMatrix n d ω η).transpose.mulVecLin c k =
      ∑ i : Fin n, c i * (η i * (X ^ (k : ℕ)).eval (ω i) -
        (derivative (X ^ (k : ℕ))).eval (ω i)) := by
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    constraintMatrix, Matrix.of_apply, eval_pow, eval_X, derivative_X_pow, eval_mul, eval_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma dualPoly_coeff_zero_of_mem_ker_transpose {n d : ℕ} {ω η : Fin n → ℂ} (hn : 1 ≤ n)
    {c : Fin n → ℂ} (hc : c ∈ LinearMap.ker (constraintMatrix n d ω η).transpose.mulVecLin) :
    ∀ k : ℕ, k ≤ d + 1 → k ≤ 2 * n → ∀ m : ℕ, 2 * n - k ≤ m → (dualPoly ω η c).coeff m = 0 := by
  intro k
  induction k with
  | zero =>
    intro _ _ m hm
    have hlt : (dualPoly ω η c).natDegree < m :=
      lt_of_le_of_lt (dualPoly_natDegree_le ω η hn c) (by omega)
    exact coeff_eq_zero_of_natDegree_lt hlt
  | succ k ih =>
    intro hkd hk2n m hm
    have hprev : ∀ r : ℕ, 2 * n - k ≤ r → (dualPoly ω η c).coeff r = 0 :=
      ih (by omega) (by omega)
    by_cases hgt : 2 * n - k ≤ m
    · exact hprev m hgt
    · have hm_eq : m = 2 * n - 1 - k := by omega
      subst hm_eq
      have hdegq : (dualPoly ω η c).natDegree ≤ 2 * n - 1 - k := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro r hr
        exact hprev r (by omega)
      have hmuldeg : (X ^ k * dualPoly ω η c).natDegree ≤ 2 * n - 1 := by
        have hle := natDegree_mul_le (p := (X : Polynomial ℂ) ^ k) (q := dualPoly ω η c)
        rw [natDegree_X_pow] at hle
        omega
      have htop := coeff_mul_dualPoly_top ω η hn (X ^ k) c hmuldeg
      have hker : (constraintMatrix n d ω η).transpose.mulVecLin c ⟨k, by omega⟩ = 0 :=
        congrFun hc ⟨k, by omega⟩
      rw [transpose_mulVec_apply] at hker
      have hcoeff : (X ^ k * dualPoly ω η c).coeff (2 * n - 1) =
          (dualPoly ω η c).coeff (2 * n - 1 - k) := by
        have hadd : (2 * n - 1 - k) + k = 2 * n - 1 := by omega
        rw [← hadd, coeff_X_pow_mul]
        simp
      rw [← hcoeff, htop]
      exact hker

private lemma mem_ker_transpose_iff_dualPoly_natDegree {n d : ℕ} (ω η : Fin n → ℂ)
    (hn : 1 ≤ n) (hd : d ≤ 2 * n - 2) (c : Fin n → ℂ) :
    c ∈ LinearMap.ker (constraintMatrix n d ω η).transpose.mulVecLin ↔
      (dualPoly ω η c).natDegree ≤ 2 * n - 2 - d := by
  constructor
  · intro hc
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    exact dualPoly_coeff_zero_of_mem_ker_transpose hn hc (d + 1) le_rfl (by omega) m (by omega)
  · intro hdeg
    rw [LinearMap.mem_ker]
    funext k
    rw [transpose_mulVec_apply]
    have hmuldeg : (X ^ (k : ℕ) * dualPoly ω η c).natDegree ≤ 2 * n - 2 := by
      have hle := natDegree_mul_le (p := (X : Polynomial ℂ) ^ (k : ℕ)) (q := dualPoly ω η c)
      rw [natDegree_X_pow] at hle
      have hk := k.isLt
      omega
    have htop := coeff_mul_dualPoly_top ω η hn (X ^ (k : ℕ)) c (by omega)
    rw [← htop]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

private noncomputable def transposeKerEquivDualZ (n d : ℕ) (ω η : Fin n → ℂ)
    (hn : 1 ≤ n) (hw : Function.Injective ω) (hd : d ≤ 2 * n - 2) :
    LinearMap.ker (constraintMatrix n d ω η).transpose.mulVecLin ≃ₗ[ℂ]
      Z n (2 * n - 2 - d) ω (dualEta n ω η) :=
  LinearEquiv.ofBijective
    { toFun := fun c => ⟨dualPoly ω η c.1,
        ⟨(mem_ker_transpose_iff_dualPoly_natDegree ω η hn hd c.1).mp c.2,
          fun j => dualPoly_deriv_eval ω η hw c.1 j⟩⟩
      map_add' := fun c₁ c₂ => Subtype.ext (map_add (dualPoly ω η) c₁.1 c₂.1)
      map_smul' := fun a c => Subtype.ext (map_smul (dualPoly ω η) a c.1) }
    ⟨by
        intro c₁ c₂ h
        apply Subtype.ext
        exact dualPoly_injective ω η hw (congrArg Subtype.val h),
     by
        rintro ⟨q, hqdeg, hqder⟩
        have hqbig : q ∈ Z n (2 * n - 1) ω (dualEta n ω η) := ⟨by omega, hqder⟩
        obtain ⟨c, hc⟩ := dualPoly_surjective_Z ω η hn hw hqbig
        have hcmem : c ∈ LinearMap.ker (constraintMatrix n d ω η).transpose.mulVecLin := by
          rw [mem_ker_transpose_iff_dualPoly_natDegree ω η hn hd c, hc]
          exact hqdeg
        exact ⟨⟨c, hcmem⟩, Subtype.ext hc⟩⟩

private lemma rank_full_of_large_d (n d : ℕ) (ω η : Fin n → ℂ)
    (hw : Function.Injective ω) (hd : 2 * n - 1 ≤ d) :
    Module.finrank ℂ (Z n d ω η) = d + 1 - n := by
  by_cases hn : n = 0
  · subst hn
    have h1 := finrank_Z_add_rank 0 d ω η
    have h2 := rank_add_finrank_ker_transpose 0 d ω η
    omega
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hker0 : LinearMap.ker (constraintMatrix n d ω η).transpose.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      have hzero : dualPoly ω η c = 0 := by
        ext m
        exact dualPoly_coeff_zero_of_mem_ker_transpose hn1 hc (2 * n) (by omega) le_rfl m (by omega)
      have hzero' : dualPoly ω η c = dualPoly ω η 0 := by
        rw [hzero, map_zero]
      exact dualPoly_injective ω η hw hzero'
    have h1 := finrank_Z_add_rank n d ω η
    have h2 := rank_add_finrank_ker_transpose n d ω η
    rw [hker0, finrank_bot, add_zero] at h2
    omega

private lemma duality_small_d (n d : ℕ) (ω η : Fin n → ℂ)
    (hn : 1 ≤ n) (hw : Function.Injective ω) (hd : d ≤ 2 * n - 2) :
    Module.finrank ℂ (Z n d ω η) + n =
        (d + 1) + Module.finrank ℂ (Z n (2 * n - 2 - d) ω (dualEta n ω η)) ∧
      (constraintMatrix n d ω η).rank +
        Module.finrank ℂ (Z n (2 * n - 2 - d) ω (dualEta n ω η)) = n := by
  have h1 := finrank_Z_add_rank n d ω η
  have h2 := rank_add_finrank_ker_transpose n d ω η
  have heq := (transposeKerEquivDualZ n d ω η hn hw hd).finrank_eq
  rw [heq] at h2
  exact ⟨by omega, h2⟩

private lemma poly_eq_C_of_natDegree_le_zero {q : Polynomial ℂ} (hq : q.natDegree ≤ 0) :
    q = C (q.coeff 0) := by
  ext m
  cases m with
  | zero => simp
  | succ m =>
    rw [coeff_C_succ]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

private lemma poly_eq_linear_of_natDegree_le_one {q : Polynomial ℂ} (hq : q.natDegree ≤ 1) :
    q = C (q.coeff 1) * X + C (q.coeff 0) := by
  ext m
  match m with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    have hlt : q.natDegree < m + 2 := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt, coeff_add, coeff_C_mul_X, coeff_C]
    simp

private lemma dual_zero_nonempty_iff (n : ℕ) (ω η : Fin n → ℂ) (hw : Function.Injective ω) :
    Z n 0 ω (dualEta n ω η) ≠ ⊥ ↔
      ∀ i : Fin n, η i = ∑ j ∈ Finset.univ.erase i, (2 : ℂ) / (ω i - ω j) := by
  constructor
  · intro hne
    rw [Submodule.ne_bot_iff] at hne
    obtain ⟨q, hqmem, hq0⟩ := hne
    have hqc := poly_eq_C_of_natDegree_le_zero hqmem.1
    have hc0 : q.coeff 0 ≠ 0 := by
      intro hc
      apply hq0
      rw [hqc, hc, map_zero]
    intro i
    have hdi := hqmem.2 i
    rw [hqc, derivative_C, eval_zero, eval_C] at hdi
    have hde : dualEta n ω η i = 0 := by
      rcases mul_eq_zero.mp hdi.symm with h | h
      · exact h
      · exact absurd h hc0
    rw [dualEta_eq_sum ω η hw i] at hde
    exact (sub_eq_zero.mp hde).symm
  · intro hall
    rw [Submodule.ne_bot_iff]
    refine ⟨1, ⟨by simp, fun i => ?_⟩, one_ne_zero⟩
    rw [dualEta_eq_sum ω η hw i, hall i, sub_self, zero_mul, derivative_one, eval_zero]

private lemma dual_one_nonempty_iff (n : ℕ) (ω η : Fin n → ℂ) (hw : Function.Injective ω) :
    Z n 1 ω (dualEta n ω η) ≠ ⊥ ↔
      (∀ i : Fin n, η i = ∑ j ∈ Finset.univ.erase i, (2 : ℂ) / (ω i - ω j)) ∨
      ∃ α : ℂ, (∀ i : Fin n, ω i ≠ α) ∧
        ∀ i : Fin n, η i =
          (∑ j ∈ Finset.univ.erase i, (2 : ℂ) / (ω i - ω j)) - 1 / (ω i - α) := by
  constructor
  · intro hne
    rw [Submodule.ne_bot_iff] at hne
    obtain ⟨q, hqmem, hq0⟩ := hne
    have hqlin := poly_eq_linear_of_natDegree_le_one hqmem.1
    by_cases ha : q.coeff 1 = 0
    · left
      have hqdeg0 : q.natDegree ≤ 0 := by
        rw [hqlin, ha]
        simp
      have hne0 : Z n 0 ω (dualEta n ω η) ≠ ⊥ := by
        rw [Submodule.ne_bot_iff]
        exact ⟨q, ⟨hqdeg0, hqmem.2⟩, hq0⟩
      exact (dual_zero_nonempty_iff n ω η hw).mp hne0
    · right
      refine ⟨-(q.coeff 0) / q.coeff 1, ?_, ?_⟩
      · intro i heq
        have hdi := hqmem.2 i
        rw [hqlin] at hdi
        simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
          derivative_X, mul_one, add_zero, eval_C, eval_add, eval_mul, eval_X] at hdi
        have hval : q.coeff 1 * ω i + q.coeff 0 = 0 := by
          rw [heq]
          field_simp
          ring
        rw [hval, mul_zero] at hdi
        exact ha hdi
      · intro i
        have hdi := hqmem.2 i
        rw [hqlin] at hdi
        simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
          derivative_X, mul_one, add_zero, eval_C, eval_add, eval_mul, eval_X] at hdi
        have hfac : q.coeff 1 * ω i + q.coeff 0 =
            q.coeff 1 * (ω i - -(q.coeff 0) / q.coeff 1) := by
          field_simp
          ring
        rw [hfac] at hdi
        have h1 : 1 = dualEta n ω η i * (ω i - -(q.coeff 0) / q.coeff 1) := by
          apply mul_left_cancel₀ ha
          calc
            q.coeff 1 * 1 = q.coeff 1 := mul_one _
            _ = dualEta n ω η i * (q.coeff 1 * (ω i - -(q.coeff 0) / q.coeff 1)) := hdi
            _ = q.coeff 1 * (dualEta n ω η i * (ω i - -(q.coeff 0) / q.coeff 1)) := by ring
        have hdiffne : ω i - -(q.coeff 0) / q.coeff 1 ≠ 0 := by
          intro hz
          rw [hz, mul_zero] at h1
          exact one_ne_zero h1
        have hde : dualEta n ω η i = 1 / (ω i - -(q.coeff 0) / q.coeff 1) := by
          rw [eq_div_iff hdiffne]
          exact h1.symm
        rw [dualEta_eq_sum ω η hw i] at hde
        have heq := congrArg (fun z => (∑ j ∈ Finset.univ.erase i, (2 : ℂ) / (ω i - ω j)) - z) hde
        simpa using heq
  · rintro (hall | ⟨α, hne, hall⟩)
    · rw [Submodule.ne_bot_iff]
      refine ⟨1, ⟨by simp, fun i => ?_⟩, one_ne_zero⟩
      rw [dualEta_eq_sum ω η hw i, hall i, sub_self, zero_mul, derivative_one, eval_zero]
    · rw [Submodule.ne_bot_iff]
      refine ⟨X - C α, ⟨by rw [natDegree_X_sub_C], fun i => ?_⟩, X_sub_C_ne_zero α⟩
      have hdiff : ω i - α ≠ 0 := sub_ne_zero.mpr (hne i)
      rw [dualEta_eq_sum ω η hw i, hall i]
      simp only [derivative_sub, derivative_X, derivative_C, sub_zero, eval_one, eval_sub,
        eval_X, eval_C]
      field_simp
      ring

end OMA.S_mo_191450_c2

open OMA.S_mo_191450_c2

theorem OMA.solution : type_of% @OMA.S_mo_191450_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n d ω η hw hd
    exact rank_full_of_large_d n d ω η hw hd
  · intro n d ω η
    exact finrank_Z_add_rank n d ω η
  · intro n d ω η hn hw hd
    exact duality_small_d n d ω η hn hw hd
  · intro n d ω η hn hw hnd hd
    obtain ⟨hdim, hrk⟩ := duality_small_d n d ω η hn hw hd
    have hbot := Z_finrank_eq_zero_iff n (2 * n - 2 - d) ω (dualEta n ω η)
    refine ⟨by omega, ?_, ?_⟩
    · constructor
      · intro h
        exact hbot.mp (by omega)
      · intro h
        have hz := hbot.mpr h
        omega
    · constructor
      · intro h
        exact hbot.mp (by omega)
      · intro h
        have hz := hbot.mpr h
        omega
  · intro n ω hw i
    exact omega_logderiv_eq ω hw i
  · intro n ω η hn hw
    obtain ⟨_, hrk⟩ := duality_small_d n (2 * n - 2) ω η hn hw le_rfl
    have hsub : 2 * n - 2 - (2 * n - 2) = 0 := Nat.sub_self _
    rw [hsub] at hrk
    have hbot := Z_finrank_eq_zero_iff n 0 ω (dualEta n ω η)
    have hlt : (constraintMatrix n (2 * n - 2) ω η).rank < n ↔
        Z n 0 ω (dualEta n ω η) ≠ ⊥ := by
      constructor
      · intro h h0
        have hz := hbot.mpr h0
        omega
      · intro h
        have hnz : Module.finrank ℂ (Z n 0 ω (dualEta n ω η)) ≠ 0 :=
          fun hz => h (hbot.mp hz)
        omega
    exact hlt.trans (dual_zero_nonempty_iff n ω η hw)
  · intro n ω η hn hw
    obtain ⟨_, hrk⟩ := duality_small_d n (2 * n - 3) ω η (by omega) hw (by omega)
    have hsub : 2 * n - 2 - (2 * n - 3) = 1 := by omega
    rw [hsub] at hrk
    have hbot := Z_finrank_eq_zero_iff n 1 ω (dualEta n ω η)
    have hlt : (constraintMatrix n (2 * n - 3) ω η).rank < n ↔
        Z n 1 ω (dualEta n ω η) ≠ ⊥ := by
      constructor
      · intro h h0
        have hz := hbot.mpr h0
        omega
      · intro h
        have hnz : Module.finrank ℂ (Z n 1 ω (dualEta n ω η)) ≠ 0 :=
          fun hz => h (hbot.mp hz)
        omega
    exact hlt.trans (dual_one_nonempty_iff n ω η hw)
