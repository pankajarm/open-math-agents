import OMAStatements.S_mo_81837_c2
import Mathlib

namespace OMA.S_mo_81837_c2

open CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm UpperHalfPlane Pointwise


/-- restriction to a smaller group -/
def res {Γ Δ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (h : Δ ≤ Γ) (f : CuspForm Γ k) : CuspForm Δ k where
  toFun := f
  slash_action_eq' γ hγ := f.slash_action_eq' γ (h hγ)
  holo' := f.holo'
  zero_at_cusps' hc := f.zero_at_cusps' (hc.mono h)

theorem mg (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) :
    (mapGL ℝ γ : Matrix (Fin 2) (Fin 2) ℝ) i j = ((γ.1 i j : ℤ) : ℝ) := rfl

theorem sl (k : ℤ) (f : ℍ → ℂ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    f ∣[k] γ = f ∣[k] (mapGL ℝ γ) := rfl

noncomputable def dg (N : ℕ) [NeZero N] : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(N : ℝ), 0; 0, 1] (by simp [NeZero.ne N])

theorem conj1 (N : ℕ) [NeZero N] (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h : Gamma N ≤ Γ) :
    (G01 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (dg N)⁻¹ • Γ.map (mapGL ℝ) := by
  rintro _ ⟨γ, ⟨h0, h1⟩, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  have h0' : ((γ 1 0 : ℤ) : ZMod (N ^ 2)) = 0 := Gamma0_mem.1 h0
  obtain ⟨ha, hd, hc⟩ := (Gamma1_mem N γ).1 h1
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0'
  obtain ⟨c, hc'⟩ := h0'
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  let δ : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![γ 0 0, N * γ 0 1; N * c, γ 1 1], by
      rw [Matrix.det_fin_two_of]; rw [hc'] at hdet; push_cast at hdet; linarith⟩
  refine ⟨δ, h (Gamma_mem.2 ⟨by simpa [δ] using ha, by simp [δ], by simp [δ], by simpa [δ] using hd⟩), ?_⟩
  rw [← map_inv, inv_inv, ConjAct.toConjAct_smul, eq_mul_inv_iff_mul_eq]
  ext i j
  have hcR : ((γ 1 0 : ℤ) : ℝ) = N ^ 2 * c := by rw [hc']; push_cast; ring
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, mg, mg, mg, mg]
  fin_cases i <;> fin_cases j <;>
    simp [δ, dg, Matrix.GeneralLinearGroup.mkOfDetNeZero, hcR] <;> ring

theorem G01_conj (N : ℕ) {γ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hγ : γ ∈ Gamma0 (N ^ 2))
    (hδ : δ ∈ G01 N) : γ * δ * γ⁻¹ ∈ G01 N := by
  obtain ⟨h0, h1⟩ := hδ
  refine ⟨(Gamma0 (N ^ 2)).mul_mem ((Gamma0 (N ^ 2)).mul_mem hγ h0) ((Gamma0 (N ^ 2)).inv_mem hγ), ?_⟩
  change _ ∈ Gamma1 N
  obtain ⟨ha, hd, hc⟩ := (Gamma1_mem N δ).1 h1
  have hg : ((γ 1 0 : ℤ) : ZMod N) = 0 := by
    have := Gamma0_mem.1 hγ
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this ⊢
    exact (Dvd.intro_left (N : ℤ) (by push_cast; ring)).trans this
  have hdet := congrArg (Int.cast : ℤ → ZMod N) γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  push_cast at hdet
  rw [hg] at hdet
  rw [Gamma1_mem]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, ha, hd, hc, hg] <;>
    linear_combination hdet

theorem conj2 (N : ℕ) {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hγ : γ ∈ Gamma0 (N ^ 2)) :
    (G01 N).map (mapGL ℝ) ≤ ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (G01 N).map (mapGL ℝ) := by
  rintro _ ⟨δ, hδ, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  refine ⟨γ * δ * γ⁻¹, G01_conj N hγ hδ, ?_⟩
  rw [← map_inv, inv_inv, ConjAct.toConjAct_smul, map_mul, map_mul, map_inv]

noncomputable def base (N : ℕ) [NeZero N] {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)}
    (h : Gamma N ≤ Γ) {k : ℤ} (f : CuspForm (Γ.map (mapGL ℝ)) k) : CuspForm ((G01 N).map (mapGL ℝ)) k :=
  ((N : ℂ) ^ (k - 1))⁻¹ • res (conj1 N Γ h) (CuspForm.translate f (dg N))

theorem base_apply (N : ℕ) [NeZero N] {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)}
    (h : Gamma N ≤ Γ) {k : ℤ} (f : CuspForm (Γ.map (mapGL ℝ)) k) (τ : ℍ) :
    base N h f τ = f (mulPt N τ) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hdet : 0 < ((dg N).det : ℝ) := by simpa [dg] using hN
  have e : dg N • τ = mulPt N τ := by
    ext; rw [coe_smul_of_det_pos hdet]; simp [dg, num, denom, mulPt]
  change ((N : ℂ) ^ (k - 1))⁻¹ * ((f : ℍ → ℂ) ∣[k] dg N) τ = _
  rw [ModularForm.slash_def]
  simp only [e]
  have hs : ∀ z, σ (dg N) z = z := fun z => by rw [σ, if_pos hdet]; rfl
  rw [hs]
  have hd : denom (dg N) τ = 1 := by simp [dg, denom]
  have hdd : ((dg N).det : ℝ) = N := by simp [dg]
  have hz : ((N : ℂ) ^ (k - 1)) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hN.ne')
  rw [hd, hdd, one_zpow, mul_one, abs_of_pos hN]
  push_cast
  field_simp

theorem base_mem {N : ℕ} {k : ℤ} (f : CuspForm ((G01 N).map (mapGL ℝ)) k)
    {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ} (h : γ ∈ G01 N) : (f : ℍ → ℂ) ∣[k] γ = f :=
  f.slash_action_eq' _ ⟨γ, h, rfl⟩

theorem dvdN {N : ℕ} {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ} (h : γ ∈ Gamma0 (N ^ 2)) :
    ((γ 1 0 : ℤ) : ZMod N) = 0 := by
  have := Gamma0_mem.1 h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this ⊢
  exact (Dvd.intro_left (N : ℤ) (by push_cast; ring)).trans this

theorem detN (N : ℕ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (h : γ ∈ Gamma0 (N ^ 2)) :
    ((γ 0 0 : ℤ) : ZMod N) * ((γ 1 1 : ℤ) : ZMod N) = 1 := by
  have hdet := congrArg (Int.cast : ℤ → ZMod N) γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  push_cast at hdet
  rw [dvdN h] at hdet
  linear_combination hdet

theorem slash_dep {N : ℕ} {k : ℤ} (f : CuspForm ((G01 N).map (mapGL ℝ)) k)
    {γ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hγ : γ ∈ Gamma0 (N ^ 2)) (hδ : δ ∈ Gamma0 (N ^ 2))
    (h : ((γ 1 1 : ℤ) : ZMod N) = ((δ 1 1 : ℤ) : ZMod N)) : (f : ℍ → ℂ) ∣[k] γ = (f : ℍ → ℂ) ∣[k] δ := by
  have hm : γ * δ⁻¹ ∈ G01 N := by
    refine ⟨(Gamma0 (N ^ 2)).mul_mem hγ ((Gamma0 (N ^ 2)).inv_mem hδ), ?_⟩
    change _ ∈ Gamma1 N
    have h1 := detN N γ hγ
    have h2 := detN N δ hδ
    have h3 := dvdN hγ
    have h4 := dvdN hδ
    rw [Gamma1_mem]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, h3, h4]
    · rw [← h, h1]
    · rw [h, mul_comm, h2]
  have : γ = (γ * δ⁻¹) * δ := by group
  rw [this, SlashAction.slash_mul, base_mem f hm]

theorem exists_rep (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) :
    ∃ γ ∈ Gamma0 (N ^ 2), ((γ 1 1 : ℤ) : ZMod N) = u := by
  have hc : Nat.Coprime (u : ZMod N).val (N ^ 2) := (ZMod.val_coe_unit_coprime u).pow_right 2
  have hc' : IsCoprime ((u : ZMod N).val : ℤ) ((N ^ 2 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hc
  obtain ⟨a, b, hab⟩ := hc'
  let γ : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![a, -b; ((N ^ 2 : ℕ) : ℤ), ((u : ZMod N).val : ℤ)], by
    rw [Matrix.det_fin_two_of]; linarith⟩
  have h1 : γ 1 0 = ((N ^ 2 : ℕ) : ℤ) := rfl
  have h2 : γ 1 1 = ((u : ZMod N).val : ℤ) := rfl
  refine ⟨γ, ?_, ?_⟩
  · rw [Gamma0_mem, h1, Int.cast_natCast]; exact ZMod.natCast_self (N ^ 2)
  · rw [h2]; simp

noncomputable def rep (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) := (exists_rep N u).choose
theorem rep1 (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) : rep N u ∈ Gamma0 (N ^ 2) :=
  (exists_rep N u).choose_spec.1
theorem rep2 (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) : (((rep N u) 1 1 : ℤ) : ZMod N) = u :=
  (exists_rep N u).choose_spec.2

noncomputable def act (N : ℕ) [NeZero N] {k : ℤ} (f : CuspForm ((G01 N).map (mapGL ℝ)) k)
    (u : (ZMod N)ˣ) : CuspForm ((G01 N).map (mapGL ℝ)) k :=
  res (conj2 N (rep1 N u)) (CuspForm.translate f (mapGL ℝ (rep N u)))

theorem act_coe (N : ℕ) [NeZero N] {k : ℤ} (f : CuspForm ((G01 N).map (mapGL ℝ)) k)
    (u : (ZMod N)ˣ) : (act N f u : ℍ → ℂ) = (f : ℍ → ℂ) ∣[k] rep N u := rfl

noncomputable def comp (N : ℕ) [NeZero N] {k : ℤ} (f : CuspForm ((G01 N).map (mapGL ℝ)) k)
    (χ : DirichletCharacter ℂ N) : CuspForm ((G01 N).map (mapGL ℝ)) k :=
  ∑ u : (ZMod N)ˣ, ((N.totient : ℂ)⁻¹ * χ (u⁻¹ : (ZMod N)ˣ)) • act N f u

theorem comp_coe (N : ℕ) [NeZero N] {k : ℤ} (f : CuspForm ((G01 N).map (mapGL ℝ)) k)
    (χ : DirichletCharacter ℂ N) : (comp N f χ : ℍ → ℂ) =
      ∑ u : (ZMod N)ˣ, ((N.totient : ℂ)⁻¹ * χ (u⁻¹ : (ZMod N)ˣ)) • ((f : ℍ → ℂ) ∣[k] rep N u) := by
  have : ∀ s : Finset (ZMod N)ˣ, ((∑ u ∈ s, ((N.totient : ℂ)⁻¹ * χ (u⁻¹ : (ZMod N)ˣ)) • act N f u :
      CuspForm ((G01 N).map (mapGL ℝ)) k) : ℍ → ℂ) =
      ∑ u ∈ s, ((N.totient : ℂ)⁻¹ * χ (u⁻¹ : (ZMod N)ˣ)) • ((f : ℍ → ℂ) ∣[k] rep N u) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  exact this _

theorem sl_smul (k : ℤ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (f : ℍ → ℂ) (c : ℂ) :
    (c • f) ∣[k] γ = c • (f ∣[k] γ) := by
  funext τ
  rw [ModularForm.SL_slash_apply, Pi.smul_apply, Pi.smul_apply, ModularForm.SL_slash_apply]
  simp [mul_assoc]

theorem comp_slash (N : ℕ) [NeZero N] {k : ℤ} (f : CuspForm ((G01 N).map (mapGL ℝ)) k)
    (χ : DirichletCharacter ℂ N) {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hγ : γ ∈ Gamma0 (N ^ 2)) :
    (comp N f χ : ℍ → ℂ) ∣[k] γ = χ ((γ 1 1 : ℤ) : ZMod N) • (comp N f χ : ℍ → ℂ) := by
  have hu : IsUnit ((γ 1 1 : ℤ) : ZMod N) := IsUnit.of_mul_eq_one_right _ (detN N γ hγ)
  obtain ⟨g, hg⟩ := hu
  rw [comp_coe, SlashAction.sum_slash, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun u => ?_
  rw [sl_smul, ← SlashAction.slash_mul, smul_smul]
  have e : (f : ℍ → ℂ) ∣[k] (rep N u * γ) = (f : ℍ → ℂ) ∣[k] rep N (u * g) := by
    refine slash_dep f ((Gamma0 (N ^ 2)).mul_mem (rep1 N u) hγ) (rep1 N _) ?_
    rw [rep2]
    simp [Matrix.mul_apply, Fin.sum_univ_two, dvdN (rep1 N u), rep2, hg]
  rw [e]
  congr 1
  rw [← hg, Equiv.coe_mulRight, mul_inv, Units.val_mul, map_mul]
  have : χ (g : ZMod N) * χ ((g⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by rw [← map_mul]; simp
  linear_combination (-(N.totient : ℂ)⁻¹ * χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) * this

theorem sum_comp (N : ℕ) [NeZero N] {k : ℤ} (f : CuspForm ((G01 N).map (mapGL ℝ)) k) :
    ∑ χ : DirichletCharacter ℂ N, (comp N f χ : ℍ → ℂ) = f := by
  simp_rw [comp_coe]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Finset.mul_sum]
  have hs : ∀ u : (ZMod N)ˣ, ∑ χ : DirichletCharacter ℂ N, χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) =
      if u = 1 then (N.totient : ℂ) else 0 := fun u => by
    have := DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit 1
    simp only [map_one, mul_one] at this
    rw [← ZMod.inv_coe_unit, this]
    simp
  simp_rw [hs]
  rw [Finset.sum_eq_single 1]
  · have : (N.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (NeZero.pos N)).ne'
    rw [if_pos rfl, inv_mul_cancel₀ this, one_smul,
      slash_dep f (rep1 N 1) (Gamma0 (N ^ 2)).one_mem (by rw [rep2]; simp), SlashAction.slash_one]
  · intro u _ hu; rw [if_neg hu]; simp
  · simp

theorem sol : type_of% @OMA.S_mo_81837_c2.main := by
  intro N _ Γ h k f
  refine ⟨comp N (base N h f), fun χ γ hγ => comp_slash N _ χ hγ, fun τ => ?_⟩
  rw [← base_apply N h f τ]
  have := congrFun (sum_comp N (base N h f)) τ
  rw [← this, Finset.sum_apply]

end OMA.S_mo_81837_c2

theorem OMA.solution : type_of% @OMA.S_mo_81837_c2.main := OMA.S_mo_81837_c2.sol
