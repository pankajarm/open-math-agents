import OMAStatements.S_mo_56242

namespace OMA.P_mo_56242

open OMA.S_mo_56242 Matrix UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology

lemma factorization_five : Factorization {5} 5 := by
  refine ⟨by norm_num, by simp, ?_, ?_⟩
  · intro P hP
    rw [Finset.mem_singleton] at hP; subst hP
    right; right; right
    exact ⟨by decide, by decide⟩
  · intro P hP Q hQ hne
    rw [Finset.mem_singleton] at hP hQ
    exact absurd (hP.trans hQ.symm) hne

def mat1 : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 5, 0]
def mat2 : Matrix (Fin 2) (Fin 2) ℤ := !![5, -2; 15, -5]
def gamma0 : SL(2, ℤ) := ⟨!![2, 1; 5, 3], by decide⟩

noncomputable def g1 : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (mat1.map (Int.castRingHom ℚ)) (by
    norm_num [mat1, Matrix.det_fin_two])

noncomputable def g2 : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (mat2.map (Int.castRingHom ℚ)) (by
    norm_num [mat2, Matrix.det_fin_two])

lemma isRep_g1 : IsRepresentative 5 5 g1 :=
  ⟨mat1, rfl, by decide, by decide, by decide, by decide⟩

lemma isRep_g2 : IsRepresentative 5 5 g2 :=
  ⟨mat2, rfl, by decide, by decide, by decide, by decide⟩

lemma gamma0_mem : gamma0 ∈ CongruenceSubgroup.Gamma0 5 := by
  rw [CongruenceSubgroup.Gamma0_mem]
  decide

lemma jacobiSym_five (n : ℤ) :
    jacobiSym n 5 = if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [jacobiSym.mod_left]
  have h1 : ∀ m : ℤ, jacobiSym m 5 = legendreSym 5 m := fun m => by
    simp [jacobiSym, Nat.primeFactorsList_prime (Fact.out : Nat.Prime 5)]
  have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hmod with h | h | h | h | h
  · rw [show n % (5 : ℕ) = 0 by exact_mod_cast h, h]; simp [jacobiSym]
  · rw [show n % (5 : ℕ) = 1 by exact_mod_cast h, h]; simp [jacobiSym]
  · rw [show n % (5 : ℕ) = 2 by exact_mod_cast h, h, jacobiSym.at_two (by decide)]; decide
  · rw [show n % (5 : ℕ) = 3 by exact_mod_cast h, h]
    have h35 : jacobiSym 3 5 = jacobiSym 5 3 := by
      have := jacobiSym.quadratic_reciprocity (a := 3) (b := 5) (by decide) (by decide)
      simpa using this
    rw [h35, jacobiSym.mod_left, show (5 : ℤ) % (3 : ℕ) = 2 by decide, jacobiSym.at_two (by decide)]
    decide
  · rw [show n % (5 : ℕ) = 4 by exact_mod_cast h, h]
    have h45 : jacobiSym 4 5 = 1 := by
      rw [show (4 : ℤ) = 2 * 2 by norm_num, jacobiSym.mul_left, jacobiSym.at_two (by decide)]
      decide
    rw [h45]
    decide

lemma char_five (n : ℤ) :
    character {5} n = if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1 := by
  simp only [character, Finset.prod_singleton, localChar,
    show (5 : ℤ) ≠ -4 by decide, show (5 : ℤ) ≠ 8 by decide, show (5 : ℤ) ≠ -8 by decide,
    ite_false, show (5 : ℤ).natAbs = 5 by rfl]
  exact jacobiSym_five n

lemma char_gamma0 : character {5} (gamma0.val 1 1) = -1 := by
  rw [char_five]
  have h11 : gamma0.val 1 1 = 3 := rfl
  rw [h11]
  decide

lemma realGL_g2_eq : realGL g2 = (gamma0 : GL (Fin 2) ℝ) * realGL g1 := by
  have hcoe : ∀ (A : SL(2, ℤ)) (i j : Fin 2),
      ((SpecialLinearGroup.toGL (SpecialLinearGroup.map (Int.castRingHom ℝ) A)) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (A.val i j : ℝ) := fun _ _ _ => rfl
  ext i j
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hcoe]
  fin_cases i <;> fin_cases j <;>
    simp [realGL, g1, g2, mat1, mat2, gamma0] <;> norm_num

lemma atkinSlash_g2_eq {k : ℤ} {f : ℍ → ℂ} (hf : IsForm 5 {5} k f) :
    atkinSlash k 5 g2 f = - atkinSlash k 5 g1 f := by
  unfold atkinSlash
  rw [realGL_g2_eq, SlashAction.slash_mul]
  have hγ : f ∣[k] gamma0 = (-1 : ℂ) • f := by
    have := hf.2.2 gamma0 gamma0_mem
    rw [char_gamma0] at this
    simpa using this
  have hγ' : f ∣[k] (gamma0 : GL (Fin 2) ℝ) = (-1 : ℂ) • f := hγ
  rw [hγ', neg_one_smul, SlashAction.neg_slash, smul_neg]

lemma realGL_g1_sq : realGL g1 * realGL g1 = Units.map (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ)).toMonoidHom (Units.mk0 (-5 : ℝ) (by norm_num)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realGL, g1, mat1, Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one] <;>
    norm_num

lemma real_smul_slash (c : ℝ) (k : ℤ) (g : GL (Fin 2) ℝ) (f : ℍ → ℂ) :
    ((c : ℂ) • f) ∣[k] g = (c : ℂ) • (f ∣[k] g) := by
  ext z
  simp [ModularForm.slash_def, mul_assoc]

lemma sub_slash (k : ℤ) (g : GL (Fin 2) ℝ) (f₁ f₂ : ℍ → ℂ) :
    (f₁ - f₂) ∣[k] g = (f₁ ∣[k] g) - (f₂ ∣[k] g) := by
  rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash, ← sub_eq_add_neg]

lemma atkinSlash_g1_involution (f : ℍ → ℂ) :
    atkinSlash 4 5 g1 (atkinSlash 4 5 g1 f) = f := by
  unfold atkinSlash
  have hcast : ((Real.sqrt (5 : ℕ) : ℂ) ^ (2 - (4 : ℤ))) = (((Real.sqrt (5 : ℕ)) ^ (2 - (4 : ℤ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, real_smul_slash, smul_smul, ← SlashAction.slash_mul, realGL_g1_sq]
  ext z
  simp only [Pi.smul_apply, smul_eq_mul, ModularForm.slash_def,
    UpperHalfPlane.denom, Matrix.GeneralLinearGroup.val_det_apply]
  have hmul : (((Real.sqrt (5 : ℕ)) ^ (2 - (4 : ℤ)) : ℝ) : ℂ) *
      (((Real.sqrt (5 : ℕ)) ^ (2 - (4 : ℤ)) : ℝ) : ℂ) = (25 : ℂ)⁻¹ := by
    have hsq : Real.sqrt (5 : ℝ) ^ (2 : ℕ) = 5 := Real.sq_sqrt (by norm_num)
    have h2 : (Real.sqrt (5 : ℕ)) ^ (2 - (4 : ℤ)) = (5 : ℝ)⁻¹ := by
      rw [show (2 - (4 : ℤ)) = -(2 : ℤ) by norm_num, _root_.zpow_neg, zpow_two]
      norm_cast
      rw [← sq, hsq]
    rw [h2]
    norm_num
  rw [hmul]
  let m : GL (Fin 2) ℝ := Units.map (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ)).toMonoidHom
    (Units.mk0 (-5 : ℝ) (by norm_num))
  have hm_det : (m : Matrix (Fin 2) (Fin 2) ℝ).det = 25 := by
    simp [m, Algebra.algebraMap_eq_smul_one, Matrix.det_fin_two, Matrix.smul_apply]
    norm_num
  have hσ : ∀ w : ℂ, UpperHalfPlane.σ m w = w := fun w => by
    unfold UpperHalfPlane.σ
    rw [if_pos]
    · rfl
    · rw [Matrix.GeneralLinearGroup.val_det_apply, hm_det]; norm_num
  have hm00 : m.val 0 0 = -5 := by
    simp [m, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
  have hm01 : m.val 0 1 = 0 := by
    simp [m, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
  have hm10 : m.val 1 0 = 0 := by
    simp [m, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
  have hm11 : m.val 1 1 = -5 := by
    simp [m, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
  have hsmul : m • z = z := by
    ext
    rw [UpperHalfPlane.coe_smul, UpperHalfPlane.num, UpperHalfPlane.denom, hσ, hm00, hm01, hm10, hm11]
    norm_num
  change (25 : ℂ)⁻¹ * (UpperHalfPlane.σ m (f (m • z)) *
      ((|(m : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ ((4 : ℤ) - 1) *
      ((↑(m.val 1 0) * (z : ℂ) + ↑(m.val 1 1)) ^ (-4 : ℤ))) = f z
  rw [hσ, hsmul, hm_det, hm10, hm11]
  norm_num [_root_.zpow_neg]
  ring

lemma isForm_atkinSlash {f : ℍ → ℂ} (hf : IsForm 5 {5} 4 f) :
    IsForm 5 {5} 4 (atkinSlash 4 5 g1 f) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold atkinSlash
    have hmd : MDiff (f ∣[(4 : ℤ)] realGL g1) := hf.1.slash 4 (realGL g1)
    exact hmd.const_smul _
  · intro c hc g hg
    unfold atkinSlash
    have hcast : ((Real.sqrt (5 : ℕ) : ℂ) ^ (2 - (4 : ℤ))) = (((Real.sqrt (5 : ℕ)) ^ (2 - (4 : ℤ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, real_smul_slash, ← SlashAction.slash_mul]
    have hc' : IsCusp ((realGL g1) • c) 𝒮ℒ := by
      rw [isCusp_SL2Z_iff] at hc ⊢
      rcases hc with ⟨q, rfl⟩
      refine ⟨g1 • q, ?_⟩
      change OnePoint.map (Rat.castHom ℝ) (g1 • q) = realGL g1 • OnePoint.map (Rat.castHom ℝ) q
      rw [OnePoint.map_smul]
      rfl
    have hb := hf.2.1 ((realGL g1) • c) hc' (realGL g1 * g) (by rw [mul_smul, hg])
    exact hb.const_smul_left _
  · intro γ hγ
    rw [CongruenceSubgroup.Gamma0_mem] at hγ
    have h5 : (5 : ℤ) ∣ γ.val 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ
    rcases h5 with ⟨c', hc'⟩
    let γ' : SL(2, ℤ) := ⟨!![γ.val 1 1, -c'; -(5 * γ.val 0 1), γ.val 0 0], by
      have hdet := γ.prop
      rw [Matrix.det_fin_two] at hdet ⊢
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [hc'] at hdet
      linarith⟩
    have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma0 5 := by
      rw [CongruenceSubgroup.Gamma0_mem]
      change ((-(5 * γ.val 0 1) : ℤ) : ZMod 5) = 0
      push_cast
      simp [show (5 : ZMod 5) = 0 by decide]
    have hcomm : realGL g1 * (γ : GL (Fin 2) ℝ) = (γ' : GL (Fin 2) ℝ) * realGL g1 := by
      have hcoe : ∀ (A : SL(2, ℤ)) (i j : Fin 2),
          ((SpecialLinearGroup.toGL (SpecialLinearGroup.map (Int.castRingHom ℝ) A)) : Matrix (Fin 2) (Fin 2) ℝ) i j =
          (A.val i j : ℝ) := fun _ _ _ => rfl
      ext i j
      simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hcoe]
      fin_cases i <;> fin_cases j
      · simp [realGL, g1, mat1, γ']; rw [hc']; push_cast; ring
      · simp [realGL, g1, mat1, γ']
      · simp [realGL, g1, mat1, γ']; ring
      · simp [realGL, g1, mat1, γ']
    have hchar_eq : character {5} (γ'.val 1 1) = character {5} (γ.val 1 1) := by
      have hdet := γ.prop
      rw [Matrix.det_fin_two] at hdet
      have hprod : (γ.val 0 0 % 5) * (γ.val 1 1 % 5) % 5 = 1 := by
        have h1 : γ.val 0 0 * γ.val 1 1 = 1 + 5 * (γ.val 0 1 * c') := by
          rw [hc'] at hdet; linarith
        rw [← Int.mul_emod, h1]
        omega
      rw [char_five, char_five]
      change (if γ.val 0 0 % 5 = 0 then 0 else if γ.val 0 0 % 5 = 1 ∨ γ.val 0 0 % 5 = 4 then 1 else -1) =
        if γ.val 1 1 % 5 = 0 then 0 else if γ.val 1 1 % 5 = 1 ∨ γ.val 1 1 % 5 = 4 then 1 else -1
      have ha : γ.val 0 0 % 5 = 0 ∨ γ.val 0 0 % 5 = 1 ∨ γ.val 0 0 % 5 = 2 ∨ γ.val 0 0 % 5 = 3 ∨ γ.val 0 0 % 5 = 4 := by omega
      have hb : γ.val 1 1 % 5 = 0 ∨ γ.val 1 1 % 5 = 1 ∨ γ.val 1 1 % 5 = 2 ∨ γ.val 1 1 % 5 = 3 ∨ γ.val 1 1 % 5 = 4 := by omega
      rcases ha with ha | ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb | hb <;>
        simp only [ha, hb] at hprod ⊢ <;> omega
    unfold atkinSlash
    have hcast : ((Real.sqrt (5 : ℕ) : ℂ) ^ (2 - (4 : ℤ))) = (((Real.sqrt (5 : ℕ)) ^ (2 - (4 : ℤ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast]
    change ((((Real.sqrt (5 : ℕ)) ^ (2 - (4 : ℤ)) : ℝ) : ℂ) • (f ∣[(4 : ℤ)] realGL g1)) ∣[(4 : ℤ)] (γ : GL (Fin 2) ℝ) =
      (character {5} (γ.val 1 1) : ℂ) • (((Real.sqrt (5 : ℕ)) ^ (2 - (4 : ℤ)) : ℝ) : ℂ) • (f ∣[(4 : ℤ)] realGL g1)
    rw [real_smul_slash, ← SlashAction.slash_mul, hcomm, SlashAction.slash_mul]
    have hact : f ∣[(4 : ℤ)] (γ' : GL (Fin 2) ℝ) = (((character {5} (γ'.val 1 1) : ℤ) : ℝ) : ℂ) • f := by
      have h := hf.2.2 γ' hγ'_mem
      simpa only [ModularForm.SL_slash, Complex.ofReal_intCast] using h
    rw [hact, real_smul_slash, hchar_eq, smul_comm]
    norm_cast

lemma isForm_add {f₁ f₂ : ℍ → ℂ} (h1 : IsForm 5 {5} 4 f₁) (h2 : IsForm 5 {5} 4 f₂) :
    IsForm 5 {5} 4 (f₁ + f₂) := by
  refine ⟨h1.1.add h2.1, fun c hc g hg => ?_, fun γ hγ => ?_⟩
  · rw [SlashAction.add_slash]
    exact (h1.2.1 c hc g hg).add (h2.2.1 c hc g hg)
  · rw [SlashAction.add_slash, h1.2.2 γ hγ, h2.2.2 γ hγ, smul_add]

lemma isForm_sub {f₁ f₂ : ℍ → ℂ} (h1 : IsForm 5 {5} 4 f₁) (h2 : IsForm 5 {5} 4 f₂) :
    IsForm 5 {5} 4 (f₁ - f₂) := by
  refine ⟨h1.1.sub h2.1, fun c hc g hg => ?_, fun γ hγ => ?_⟩
  · rw [sub_slash]
    exact (h1.2.1 c hc g hg).sub (h2.2.1 c hc g hg)
  · change (f₁ - f₂) ∣[(4 : ℤ)] (γ : GL (Fin 2) ℝ) = _
    rw [sub_slash]
    have h1γ : f₁ ∣[(4 : ℤ)] (γ : GL (Fin 2) ℝ) = (character {5} (γ.val 1 1) : ℂ) • f₁ := h1.2.2 γ hγ
    have h2γ : f₂ ∣[(4 : ℤ)] (γ : GL (Fin 2) ℝ) = (character {5} (γ.val 1 1) : ℂ) • f₂ := h2.2.2 γ hγ
    rw [h1γ, h2γ, smul_sub]

lemma disproof_of_nonzero_form {f0 : ℍ → ℂ} (hf0 : IsForm 5 {5} 4 f0) (hne : f0 ≠ 0) :
    ¬ (type_of% @OMA.S_mo_56242.main) := by
  intro hmain
  let fplus : ℍ → ℂ := f0 + atkinSlash 4 5 g1 f0
  let fminus : ℍ → ℂ := f0 - atkinSlash 4 5 g1 f0
  have hf1 : IsForm 5 {5} 4 (atkinSlash 4 5 g1 f0) := isForm_atkinSlash hf0
  have hfplus : IsForm 5 {5} 4 fplus := isForm_add hf0 hf1
  have hfminus : IsForm 5 {5} 4 fminus := isForm_sub hf0 hf1
  have hact_plus : atkinSlash 4 5 g1 fplus = (1 : ℂ) • fplus := by
    simp only [fplus, atkinSlash, SlashAction.add_slash, smul_add, one_smul]
    have hinv := atkinSlash_g1_involution f0
    unfold atkinSlash at hinv
    rw [hinv, add_comm]
  have hact_minus : atkinSlash 4 5 g1 fminus = (-1 : ℂ) • fminus := by
    simp only [fminus, atkinSlash, sub_slash, smul_sub, neg_one_smul]
    have hinv := atkinSlash_g1_involution f0
    unfold atkinSlash at hinv
    rw [hinv]
    ext z
    simp [sub_eq_add_neg, add_comm]
  have hsum_ne : fplus ≠ 0 ∨ fminus ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext z
    have h1 : fplus z = 0 := congrFun h.1 z
    have h2 : fminus z = 0 := congrFun h.2 z
    simp only [fplus, fminus, Pi.add_apply, Pi.sub_apply] at h1 h2
    have : (2 : ℂ) * f0 z = 0 := by linear_combination h1 + h2
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hcontra : ∀ (h : ℍ → ℂ) (d : ℤ), (d = 1 ∨ d = -1) → IsForm 5 {5} 4 h → h ≠ 0 →
      atkinSlash 4 5 g1 h = (d : ℂ) • h → False := by
    intro h d hd hh hne_h heig
    have h1 := hmain 5 {5} factorization_five 4 (fun _ => g1)
      (fun P hP => by rw [Finset.mem_singleton] at hP; subst hP; exact isRep_g1)
      (fun _ => d) (fun _ _ => hd) h hh
    have h2 := hmain 5 {5} factorization_five 4 (fun _ => g2)
      (fun P hP => by rw [Finset.mem_singleton] at hP; subst hP; exact isRep_g2)
      (fun _ => d) (fun _ _ => hd) h hh
    have hrhs := h1.mp (fun P hP => by rw [Finset.mem_singleton] at hP; subst hP; exact heig)
    have hg2 := h2.mpr hrhs 5 (Finset.mem_singleton_self 5)
    change atkinSlash 4 5 g2 h = (d : ℂ) • h at hg2
    rw [atkinSlash_g2_eq hh, heig] at hg2
    apply hne_h
    ext z
    have hz := congrFun hg2 z
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hz
    have hd_ne : (d : ℂ) ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
    have h2d : (2 : ℂ) * (d : ℂ) * h z = 0 := by linear_combination -hz
    exact (mul_eq_zero.mp h2d).resolve_left (mul_ne_zero (by norm_num) hd_ne)
  rcases hsum_ne with hp | hm
  · exact hcontra fplus 1 (Or.inl rfl) hfplus hp (by simpa using hact_plus)
  · exact hcontra fminus (-1) (Or.inr rfl) hfminus hm (by simpa using hact_minus)

noncomputable def E1 : ModularForm (CongruenceSubgroup.Gamma 5) 4 :=
  ModularForm.eisensteinSeriesMF (k := 4) (by norm_num) ![0, (1 : ZMod 5)]

noncomputable def E2 : ModularForm (CongruenceSubgroup.Gamma 5) 4 :=
  ModularForm.eisensteinSeriesMF (k := 4) (by norm_num) ![0, (2 : ZMod 5)]

noncomputable def f0 : ℍ → ℂ := (E1 : ℍ → ℂ) - (E2 : ℍ → ℂ)

lemma eisensteinSeries_neg_four (a : Fin 2 → ZMod 5) :
    eisensteinSeries (-a) 4 = eisensteinSeries a 4 := by
  ext z
  simp only [eisensteinSeries]
  let e : EisensteinSeries.gammaSet 5 1 (-a) ≃ EisensteinSeries.gammaSet 5 1 a :=
    { toFun := fun x => ⟨-x.1, by
        rcases x.2 with ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · ext i
          have hi := congrFun h1 i
          simp only [Function.comp_apply, Pi.neg_apply] at hi ⊢
          rw [Int.cast_neg, hi, neg_neg]
        · simpa using h2⟩
      invFun := fun x => ⟨-x.1, by
        rcases x.2 with ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · ext i
          have hi := congrFun h1 i
          simp only [Function.comp_apply, Pi.neg_apply] at hi ⊢
          rw [Int.cast_neg, hi]
        · simpa using h2⟩
      left_inv := fun x => Subtype.ext (neg_neg x.1)
      right_inv := fun x => Subtype.ext (neg_neg x.1) }
  rw [← e.tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [e, Equiv.coe_fn_mk, EisensteinSeries.eisSummand, Pi.neg_apply, Int.cast_neg]
  have : (-(x.1 0 : ℂ) * (z : ℂ) + -(x.1 1 : ℂ)) = -((x.1 0 : ℂ) * (z : ℂ) + (x.1 1 : ℂ)) := by ring
  rw [this]
  norm_num [_root_.zpow_neg]
  ring

lemma isForm_f0 : IsForm 5 {5} 4 f0 := by
  refine ⟨E1.holo'.sub E2.holo', ?_, ?_⟩
  · intro c hc g hg
    have hc' : IsCusp c (Subgroup.map (SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma 5)) := by
      have hle : Subgroup.map (SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma 5) ≤ 𝒮ℒ := by
        rintro _ ⟨γ, _, rfl⟩
        exact ⟨γ, rfl⟩
      have hrel : (Subgroup.map (SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma 5)).relIndex 𝒮ℒ ≠ 0 := by
        rw [Subgroup.relIndex, Subgroup.index]
        have hsurj : Function.Surjective (fun (q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma 5) =>
            Quotient.liftOn' q
              (fun γ => (⟨SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩ : 𝒮ℒ) :
                SL(2, ℤ) → 𝒮ℒ ⧸ (Subgroup.map (SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma 5)).subgroupOf 𝒮ℒ)
              (fun γ₁ γ₂ h => by
                rw [QuotientGroup.eq]
                exact ⟨γ₁⁻¹ * γ₂, QuotientGroup.leftRel_apply.mp h, by simp⟩)) := by
          rintro ⟨⟨_, γ, rfl⟩⟩
          exact ⟨γ, rfl⟩
        have : Finite (𝒮ℒ ⧸ (Subgroup.map (SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma 5)).subgroupOf 𝒮ℒ) :=
          Finite.of_surjective _ hsurj
        exact Nat.card_pos.ne'
      exact (isCusp_iff_of_relIndex_ne_zero hle hrel c).mpr hc
    unfold f0
    rw [sub_slash]
    exact (E1.bdd_at_cusps' hc' g hg).sub (E2.bdd_at_cusps' hc' g hg)
  · intro γ hγ
    rw [CongruenceSubgroup.Gamma0_mem] at hγ
    have hE1 : (E1 : ℍ → ℂ) ∣[(4 : ℤ)] γ = eisensteinSeries (![0, (1 : ZMod 5)] ᵥ* γ) 4 :=
      EisensteinSeries.eisensteinSeries_slash_apply ![0, (1 : ZMod 5)] 4 γ
    have hE2 : (E2 : ℍ → ℂ) ∣[(4 : ℤ)] γ = eisensteinSeries (![0, (2 : ZMod 5)] ᵥ* γ) 4 :=
      EisensteinSeries.eisensteinSeries_slash_apply ![0, (2 : ZMod 5)] 4 γ
    have hvec : ∀ (d : ZMod 5), (![0, d] ᵥ* γ) = ![0, d * (γ.val 1 1 : ZMod 5)] := by
      intro d
      ext i
      fin_cases i
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hγ]
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hsub : f0 ∣[(4 : ℤ)] γ = ((E1 : ℍ → ℂ) ∣[(4 : ℤ)] γ) - ((E2 : ℍ → ℂ) ∣[(4 : ℤ)] γ) :=
      sub_slash 4 (γ : GL (Fin 2) ℝ) (E1 : ℍ → ℂ) (E2 : ℍ → ℂ)
    rw [hsub, hE1, hE2, hvec 1, hvec 2, one_mul]
    rw [char_five]
    have hdet := γ.prop
    rw [Matrix.det_fin_two] at hdet
    have h5 : (5 : ℤ) ∣ γ.val 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ
    have hne0 : γ.val 1 1 % 5 ≠ 0 := by
      intro h0
      rcases h5 with ⟨c', hc'⟩
      have : (5 : ℤ) ∣ 1 := by
        have h1 : (5 : ℤ) ∣ γ.val 1 1 := Int.dvd_of_emod_eq_zero h0
        rcases h1 with ⟨d', hd'⟩
        exact ⟨γ.val 0 0 * d' - γ.val 0 1 * c', by rw [hc', hd'] at hdet; linarith⟩
      omega
    have hmod : γ.val 1 1 % 5 = 1 ∨ γ.val 1 1 % 5 = 2 ∨ γ.val 1 1 % 5 = 3 ∨ γ.val 1 1 % 5 = 4 := by omega
    have hcast : ∀ r : ℤ, γ.val 1 1 % 5 = r → (γ.val 1 1 : ZMod 5) = (r : ZMod 5) := by
      intro r hr
      have : (γ.val 1 1 : ZMod 5) = ((γ.val 1 1 % 5 : ℤ) : ZMod 5) := by
        rw [← ZMod.intCast_mod]; rfl
      rw [this, hr]
    have hE1_def : (E1 : ℍ → ℂ) = eisensteinSeries ![0, (1 : ZMod 5)] 4 := rfl
    have hE2_def : (E2 : ℍ → ℂ) = eisensteinSeries ![0, (2 : ZMod 5)] 4 := rfl
    rcases hmod with h | h | h | h
    · rw [h, hcast 1 h]
      simp [f0, hE1_def, hE2_def]
    · rw [h, hcast 2 h]
      simp only [Int.cast_ofNat]
      have h22 : (![0, (2 : ZMod 5) * 2] : Fin 2 → ZMod 5) = -![0, (1 : ZMod 5)] := by
        ext i; fin_cases i <;> decide
      rw [h22, eisensteinSeries_neg_four]
      simp [f0, hE1_def, hE2_def]
    · rw [h, hcast 3 h]
      simp only [Int.cast_ofNat]
      have h13 : (![0, (3 : ZMod 5)] : Fin 2 → ZMod 5) = -![0, (2 : ZMod 5)] := by
        ext i; fin_cases i <;> decide
      have h23 : (![0, (2 : ZMod 5) * 3] : Fin 2 → ZMod 5) = ![0, (1 : ZMod 5)] := by
        ext i; fin_cases i <;> decide
      rw [h13, h23, eisensteinSeries_neg_four]
      simp [f0, hE1_def, hE2_def]
    · rw [h, hcast 4 h]
      simp only [Int.cast_ofNat]
      have h14 : (![0, (4 : ZMod 5)] : Fin 2 → ZMod 5) = -![0, (1 : ZMod 5)] := by
        ext i; fin_cases i <;> decide
      have h24 : (![0, (2 : ZMod 5) * 4] : Fin 2 → ZMod 5) = -![0, (2 : ZMod 5)] := by
        ext i; fin_cases i <;> decide
      rw [h14, h24, eisensteinSeries_neg_four, eisensteinSeries_neg_four]
      simp [f0, hE1_def, hE2_def]

lemma tendsto_eisensteinSeries_atImInfty (a : Fin 2 → ZMod 5) :
    Tendsto (fun n : ℕ => eisensteinSeries a 4 ⟨(n + 2 : ℝ) * Complex.I, by simp; positivity⟩)
      atTop (nhds (∑' x : EisensteinSeries.gammaSet 5 1 a,
        if x.1 0 = 0 then ((x.1 1 : ℂ)) ^ (-4 : ℤ) else 0)) := by
  let z : ℕ → ℍ := fun n => ⟨(n + 2 : ℝ) * Complex.I, by simp; positivity⟩
  have hbound : Summable (fun x : EisensteinSeries.gammaSet 5 1 a =>
      (EisensteinSeries.r ⟨⟨5, 2⟩, by norm_num⟩ : ℝ) ^ (-4 : ℤ) * ‖x.1‖ ^ (-4 : ℤ)) := by
    have h1 : Summable (fun x : Fin 2 → ℤ =>
        (EisensteinSeries.r ⟨⟨5, 2⟩, by norm_num⟩ : ℝ) ^ (-4 : ℤ) * ‖x‖ ^ (-4 : ℤ)) := by
      exact_mod_cast (EisensteinSeries.summable_one_div_norm_rpow (by norm_num : (2 : ℝ) < (4 : ℤ))).mul_left
        ((EisensteinSeries.r ⟨⟨5, 2⟩, by norm_num⟩ : ℝ) ^ (-4 : ℤ))
    exact h1.subtype _
  refine tendsto_tsum_of_dominated_convergence hbound ?_ ?_
  · intro x
    by_cases hx0 : x.1 0 = 0
    · simp only [hx0, ite_true, EisensteinSeries.eisSummand, Int.cast_zero, zero_mul, zero_add]
      exact tendsto_const_nhds
    · simp only [hx0, ite_false, EisensteinSeries.eisSummand]
      have hne : (x.1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx0
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (ε⁻¹ ^ (1 / 4 : ℝ) / |((x.1 0 : ℝ))|)
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_zero_right, norm_zpow, _root_.zpow_neg]
      have him : |(x.1 0 : ℝ)| * (n + 2 : ℝ) ≤ ‖(x.1 0 : ℂ) * (z n : ℂ) + (x.1 1 : ℂ)‖ := by
        have h1 : ‖(x.1 0 : ℂ) * (z n : ℂ) + (x.1 1 : ℂ)‖ ≥ |((x.1 0 : ℂ) * (z n : ℂ) + (x.1 1 : ℂ)).im| :=
          Complex.abs_im_le_norm _
        have h2 : ((x.1 0 : ℂ) * (z n : ℂ) + (x.1 1 : ℂ)).im = (x.1 0 : ℝ) * (n + 2 : ℝ) := by
          simp [z]
        rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 2)] at h1
        exact h1
      have hpos : 0 < |(x.1 0 : ℝ)| * (n + 2 : ℝ) := mul_pos (abs_pos.mpr hne) (by positivity)
      have hle : (‖(x.1 0 : ℂ) * (z n : ℂ) + (x.1 1 : ℂ)‖ ^ (4 : ℤ))⁻¹ ≤
          ((|(x.1 0 : ℝ)| * (n + 2 : ℝ)) ^ (4 : ℕ))⁻¹ := by
        exact inv_anti₀ (pow_pos hpos 4) (pow_le_pow_left₀ hpos.le him 4)
      refine lt_of_le_of_lt hle ?_
      rw [inv_lt_comm₀ (pow_pos hpos 4) hε]
      have hgt : ε⁻¹ ^ (1 / 4 : ℝ) < |(x.1 0 : ℝ)| * (n + 2 : ℝ) := by
        have h1 : (N : ℝ) < (n + 2 : ℝ) := by exact_mod_cast (show N < n + 2 by omega)
        have h2 : ε⁻¹ ^ (1 / 4 : ℝ) / |(x.1 0 : ℝ)| < (n + 2 : ℝ) := lt_trans hN h1
        rw [mul_comm]
        exact (div_lt_iff₀ (abs_pos.mpr hne)).mp h2
      have hpow : (ε⁻¹ ^ (1 / 4 : ℝ)) ^ (4 : ℕ) < (|(x.1 0 : ℝ)| * (n + 2 : ℝ)) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ hgt (Real.rpow_nonneg (inv_nonneg.mpr hε.le) _) (by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hε.le),
        show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one] at hpow
  · refine Eventually.of_forall fun n x => ?_
    simp only [EisensteinSeries.eisSummand, norm_zpow]
    have hmem : z n ∈ UpperHalfPlane.verticalStrip 5 2 := by
      simp [UpperHalfPlane.verticalStrip, z]
    have hb : ‖(x.1 0 : ℂ) * (z n : ℂ) + (x.1 1 : ℂ)‖ ^ (-4 : ℤ) ≤
        (EisensteinSeries.r ⟨⟨5, 2⟩, by norm_num⟩ : ℝ) ^ (-4 : ℤ) * ‖x.1‖ ^ (-4 : ℤ) := by
      exact_mod_cast EisensteinSeries.summand_bound_of_mem_verticalStrip
        (by norm_num : (0 : ℝ) ≤ (4 : ℤ)) x.1 (by norm_num) hmem
    simpa [z] using hb

lemma f0_ne_zero : f0 ≠ 0 := by
  intro hzero
  have h1 := tendsto_eisensteinSeries_atImInfty ![0, (1 : ZMod 5)]
  have h2 := tendsto_eisensteinSeries_atImInfty ![0, (2 : ZMod 5)]
  have hdiff := h1.sub h2
  have hzero_fun : (fun n : ℕ =>
      eisensteinSeries ![0, (1 : ZMod 5)] 4 ⟨(n + 2 : ℝ) * Complex.I, by simp; positivity⟩ -
      eisensteinSeries ![0, (2 : ZMod 5)] 4 ⟨(n + 2 : ℝ) * Complex.I, by simp; positivity⟩) =
      fun _ => (0 : ℂ) := by
    funext n
    exact congrFun hzero ⟨(n + 2 : ℝ) * Complex.I, by simp; positivity⟩
  rw [hzero_fun] at hdiff
  have heq : (0 : ℂ) =
      (∑' x : EisensteinSeries.gammaSet 5 1 ![0, (1 : ZMod 5)],
        if x.1 0 = 0 then ((x.1 1 : ℂ)) ^ (-4 : ℤ) else 0) -
      (∑' x : EisensteinSeries.gammaSet 5 1 ![0, (2 : ZMod 5)],
        if x.1 0 = 0 then ((x.1 1 : ℂ)) ^ (-4 : ℤ) else 0) :=
    tendsto_nhds_unique tendsto_const_nhds hdiff
  have hsum2 : (∑' x : EisensteinSeries.gammaSet 5 1 ![0, (2 : ZMod 5)],
      if x.1 0 = 0 then ((x.1 1 : ℂ)) ^ (-4 : ℤ) else 0) = 0 := by
    have hfun : (fun x : EisensteinSeries.gammaSet 5 1 ![0, (2 : ZMod 5)] =>
        if x.1 0 = 0 then ((x.1 1 : ℂ)) ^ (-4 : ℤ) else 0) = fun _ => (0 : ℂ) := by
      funext x
      split_ifs with hx0
      · exfalso
        rcases x.2 with ⟨hmod, hgcd⟩
        have h1 : (x.1 1 : ZMod 5) = 2 := by simpa using congrFun hmod 1
        have h2 : (x.1 1).natAbs = 1 := by
          have := hgcd
          simp [hx0, Matrix.vecHead, Matrix.vecTail] at this
          exact this
        rcases Int.natAbs_eq_iff.mp h2 with h | h
        · rw [h] at h1; exact absurd h1 (by decide)
        · rw [h] at h1; exact absurd h1 (by decide)
      · rfl
    rw [hfun, tsum_zero]
  have hsum1 : (∑' x : EisensteinSeries.gammaSet 5 1 ![0, (1 : ZMod 5)],
      if x.1 0 = 0 then ((x.1 1 : ℂ)) ^ (-4 : ℤ) else 0) = 1 := by
    let x0 : EisensteinSeries.gammaSet 5 1 ![0, (1 : ZMod 5)] :=
      ⟨![0, 1], ⟨by ext i; fin_cases i <;> simp, by decide⟩⟩
    rw [tsum_eq_single x0]
    · simp [x0]
    · intro x hx
      split_ifs with hx0
      · exfalso
        apply hx
        apply Subtype.ext
        rcases x.2 with ⟨hmod, hgcd⟩
        have h1 : (x.1 1 : ZMod 5) = 1 := by simpa using congrFun hmod 1
        have h2 : (x.1 1).natAbs = 1 := by
          have := hgcd
          simp [hx0, Matrix.vecHead, Matrix.vecTail] at this
          exact this
        rcases Int.natAbs_eq_iff.mp h2 with h | h
        · ext i; fin_cases i <;> simp [x0, hx0, h]
        · rw [h] at h1; exact absurd h1 (by decide)
      · rfl
  rw [hsum1, hsum2, sub_zero] at heq
  exact zero_ne_one heq

end OMA.P_mo_56242

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_56242.main) :=
  OMA.P_mo_56242.disproof_of_nonzero_form OMA.P_mo_56242.isForm_f0 OMA.P_mo_56242.f0_ne_zero
