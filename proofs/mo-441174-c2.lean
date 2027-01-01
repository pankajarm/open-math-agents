import OMAStatements.S_mo_441174_c2
import Mathlib

namespace P1Gal
open OMA.S_mo_441174_c2

abbrev Gal := Qbar ≃ₐ[ℚ] Qbar

theorem conj_mem (z : Qbar) : (starRingEnd ℂ) (z : ℂ) ∈ Qbar := by
  have h := mem_algebraicClosure_iff.mp z.2
  exact mem_algebraicClosure_iff.mpr (h.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom)

noncomputable def cHom : Qbar →ₐ[ℚ] Qbar :=
  AlgHom.codRestrict (((Complex.conjAe.restrictScalars ℚ).toAlgHom).comp Qbar.val) Qbar.toSubalgebra
    (fun z => conj_mem z)

theorem cHom_coe (z : Qbar) : (cHom z : ℂ) = (starRingEnd ℂ) (z : ℂ) := rfl

noncomputable def c : Gal :=
  AlgEquiv.ofAlgHom cHom cHom
    (by ext z; simp [cHom_coe]) (by ext z; simp [cHom_coe])

theorem c_coe (z : Qbar) : (c z : ℂ) = (starRingEnd ℂ) (z : ℂ) := rfl

theorem real_mem {x : ℝ} {z : Qbar} (h : (z : ℂ).re = x) : (x : ℂ) ∈ Qbar := by
  have e : (x : ℂ) = ((z : ℂ) + (starRingEnd ℂ) (z : ℂ)) / 2 := by
    rw [Complex.add_conj, h]; push_cast; ring
  rw [e]
  exact div_mem (add_mem z.2 (conj_mem z)) (by exact_mod_cast natCast_mem Qbar 2)

theorem I_mem : Complex.I ∈ Qbar := by
  refine mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (n := 2) two_pos ?_)
  rw [Complex.I_sq]
  exact (isAlgebraic_one).neg

theorem sq_mem {x : ℝ} (hx : 0 ≤ x) (h : (x : ℂ) ∈ Qbar) : ((Real.sqrt x : ℝ) : ℂ) ∈ Qbar := by
  refine mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (n := 2) two_pos ?_)
  rw [← Complex.ofReal_pow, Real.sq_sqrt hx]
  exact mem_algebraicClosure_iff.mp h

/-- An automorphism commuting with conjugation sends real numbers to real numbers. -/
theorem real_image {s : Gal} (hs : s * c = c * s) {x : ℝ} (h : (x : ℂ) ∈ Qbar) :
    ∃ y : ℝ, (s ⟨x, h⟩ : ℂ) = y := by
  have h1 : s (c ⟨x, h⟩) = c (s ⟨x, h⟩) := congrArg (fun f : Gal => f ⟨x, h⟩) hs
  have h2 : c ⟨x, h⟩ = ⟨x, h⟩ := Subtype.ext (by rw [c_coe]; exact Complex.conj_ofReal x)
  rw [h2] at h1
  have h3 := congrArg (Subtype.val) h1
  rw [c_coe] at h3
  exact ⟨_, (Complex.conj_eq_iff_re.mp h3.symm).symm⟩

theorem nonneg_image {s : Gal} (hs : s * c = c * s) {x : ℝ} (hx : 0 ≤ x) (h : (x : ℂ) ∈ Qbar)
    {y : ℝ} (hy : (s ⟨x, h⟩ : ℂ) = y) : 0 ≤ y := by
  obtain ⟨w, hw⟩ := real_image hs (sq_mem hx h)
  have e : (⟨x, h⟩ : Qbar) = ⟨_, sq_mem hx h⟩ ^ 2 := Subtype.ext (by
    change (x : ℂ) = ((Real.sqrt x : ℝ) : ℂ) ^ 2
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx])
  have h2 : (s ⟨x, h⟩ : ℂ) = (w : ℂ) ^ 2 := by
    rw [e, map_pow]
    change (s _ : ℂ) ^ 2 = _
    rw [hw]
  rw [hy] at h2
  have : y = w ^ 2 := by exact_mod_cast h2
  rw [this]; positivity

theorem rat_mem (q : ℚ) : (((q : ℝ)) : ℂ) ∈ Qbar := by
  have := Qbar.algebraMap_mem q
  simpa using this

theorem fix_real {s : Gal} (hs : s * c = c * s) {x : ℝ} (h : (x : ℂ) ∈ Qbar) :
    s ⟨x, h⟩ = ⟨x, h⟩ := by
  obtain ⟨y, hy⟩ := real_image hs h
  have hrat : ∀ q : ℚ, (s ⟨((q : ℝ) : ℂ), rat_mem q⟩ : ℂ) = ((q : ℝ) : ℂ) := by
    intro q
    have e : (⟨((q : ℝ) : ℂ), rat_mem q⟩ : Qbar) = algebraMap ℚ Qbar q := Subtype.ext (by simp)
    rw [e, s.commutes]; simp
  have key1 : ∀ q : ℚ, (q : ℝ) ≤ x → (q : ℝ) ≤ y := by
    intro q hq
    have hm : ((x - q : ℝ) : ℂ) ∈ Qbar := by
      rw [Complex.ofReal_sub]; exact sub_mem h (rat_mem q)
    have e : (⟨((x - q : ℝ) : ℂ), hm⟩ : Qbar) = ⟨x, h⟩ - ⟨_, rat_mem q⟩ :=
      Subtype.ext (Complex.ofReal_sub _ _)
    have := nonneg_image hs (sub_nonneg.mpr hq) hm (y := y - q) (by
      rw [e, map_sub]
      change (s _ : ℂ) - (s _ : ℂ) = _
      rw [hy, hrat, Complex.ofReal_sub])
    linarith
  have key2 : ∀ q : ℚ, x ≤ (q : ℝ) → y ≤ (q : ℝ) := by
    intro q hq
    have hm : ((q - x : ℝ) : ℂ) ∈ Qbar := by
      rw [Complex.ofReal_sub]; exact sub_mem (rat_mem q) h
    have e : (⟨((q - x : ℝ) : ℂ), hm⟩ : Qbar) = ⟨_, rat_mem q⟩ - ⟨x, h⟩ :=
      Subtype.ext (Complex.ofReal_sub _ _)
    have := nonneg_image hs (sub_nonneg.mpr hq) hm (y := q - y) (by
      rw [e, map_sub]
      change (s _ : ℂ) - (s _ : ℂ) = _
      rw [hy, hrat, Complex.ofReal_sub])
    linarith
  have hxy : y = x := by
    apply le_antisymm
    · by_contra hlt
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.mp hlt)
      exact absurd (key2 q h1.le) (not_le.mpr h2)
    · by_contra hlt
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.mp hlt)
      exact absurd (key1 q h2.le) (not_le.mpr h1)
  exact Subtype.ext (by rw [hy, hxy])

theorem centralizer {s : Gal} (hs : s * c = c * s) : s = 1 ∨ s = c := by
  have hre : ∀ z : Qbar, (((z : ℂ).re : ℝ) : ℂ) ∈ Qbar := fun z => real_mem rfl
  have him : ∀ z : Qbar, (((z : ℂ).im : ℝ) : ℂ) ∈ Qbar := by
    intro z
    refine real_mem (z := ⟨-(Complex.I * z), neg_mem (mul_mem I_mem z.2)⟩) ?_
    simp
  have hdec : ∀ z : Qbar, z = ⟨_, hre z⟩ + ⟨_, him z⟩ * ⟨_, I_mem⟩ := fun z =>
    Subtype.ext (Complex.re_add_im (z : ℂ)).symm
  have hs' : ∀ z : Qbar, (s z : ℂ) = ((z : ℂ).re : ℂ) + ((z : ℂ).im : ℂ) * (s ⟨_, I_mem⟩ : ℂ) := by
    intro z
    conv_lhs => rw [hdec z, map_add, map_mul, fix_real hs, fix_real hs]
    rfl
  have hI : (s ⟨_, I_mem⟩ : ℂ) ^ 2 = Complex.I ^ 2 := by
    have e : (⟨_, I_mem⟩ : Qbar) ^ 2 = -1 := Subtype.ext Complex.I_sq
    have := congrArg (Subtype.val) (congrArg s e)
    rw [map_pow, map_neg, map_one] at this
    rw [Complex.I_sq]; exact this
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hI with h | h
  · left
    ext z
    rw [hs' z, h]; exact Complex.re_add_im _
  · right
    ext z
    rw [hs' z, h, c_coe]
    apply Complex.ext <;> simp

theorem c_sq : c * c = 1 := by
  ext z
  change (c (c z) : ℂ) = z
  rw [c_coe, c_coe, Complex.conj_conj]

theorem c_ne : c ≠ 1 := by
  intro h
  have h1 := congrArg (fun f : Gal => (f ⟨_, I_mem⟩ : ℂ)) h
  have h2 : (starRingEnd ℂ) Complex.I = Complex.I := h1
  have := congrArg Complex.im h2
  norm_num at this

theorem c_order : orderOf c = 2 :=
  orderOf_eq_prime (by rw [pow_two, c_sq]) c_ne

theorem conj_central (g s : Gal) (h : s * (g * c * g⁻¹) = (g * c * g⁻¹) * s) :
    s ∈ Subgroup.zpowers (g * c * g⁻¹) := by
  have h' : (g⁻¹ * s * g) * c = c * (g⁻¹ * s * g) := by
    calc (g⁻¹ * s * g) * c = g⁻¹ * (s * (g * c * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * c * g⁻¹) * s) * g := by rw [h]
      _ = _ := by group
  rcases centralizer h' with e | e
  · have : s = 1 := by
      calc s = g * (g⁻¹ * s * g) * g⁻¹ := by group
        _ = 1 := by rw [e]; group
    rw [this]; exact one_mem _
  · have : s = g * c * g⁻¹ := by
      calc s = g * (g⁻¹ * s * g) * g⁻¹ := by group
        _ = _ := by rw [e]
    rw [this]; exact Subgroup.mem_zpowers _

end P1Gal

open P1Gal OMA.S_mo_441174_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_441174_c2.main := by
  refine ⟨c, c_coe, c_order, fun s => ⟨centralizer, ?_⟩, fun g K hg => ?_⟩
  · rintro (rfl | rfl)
    · rw [one_mul, mul_one]
    · rfl
  have hcomm : ∀ x ∈ Subgroup.zpowers (g * c * g⁻¹), ∀ y ∈ Subgroup.zpowers (g * c * g⁻¹),
      x * y = y * x := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact (Commute.refl _).zpow_zpow m n
  have hle : Subgroup.zpowers (g * c * g⁻¹) ≤ K.fixingSubgroup := by
    rwa [Subgroup.zpowers_le]
  refine ⟨⟨⟨hle, hcomm⟩, fun B hB hAB s hs => ?_⟩, ?_, fun A hA hgA => ?_⟩
  · exact conj_central g s (hB.2 s hs _ (hAB (Subgroup.mem_zpowers _)))
  · rw [Nat.card_zpowers]
    have : orderOf (MulAut.conj g c) = orderOf c :=
      orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective c
    rw [← c_order, ← this, MulAut.conj_apply]
  · apply le_antisymm
    · exact fun s hs => conj_central g s (hA.prop.2 s hs _ hgA)
    · rwa [Subgroup.zpowers_le]
