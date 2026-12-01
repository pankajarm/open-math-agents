import OMAStatements.S_mo_470412
import Mathlib

theorem mo470412_zpow_emod (w : ℂ) (n : ℤ) (hw : w ^ n = 1) (k : ℤ) : w ^ k = w ^ (k % n) := by
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp
  have hw0 : w ≠ 0 := by
    intro h; subst h
    simp [zero_zpow _ hn] at hw
  conv_lhs => rw [← Int.mul_ediv_add_emod k n]
  rw [zpow_add₀ hw0, zpow_mul, hw, one_zpow, one_mul]

theorem mo470412_fwd (k : ℤ) (a : ℂ → ℂ)
    (h0 : ∀ z : ℂ, 0 < z.im → a z ≠ 0)
    (h : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ z : ℂ, 0 < z.im →
          a ((((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
              (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))) =
            (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ k * a z) : 12 ∣ k := by
  let S : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  let R : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, 1], by simp [Matrix.det_fin_two]⟩
  -- the point i
  have hI := h S Complex.I (by simp)
  have eI : ((((S 0 0 : ℤ) : ℂ) * Complex.I + ((S 0 1 : ℤ) : ℂ)) /
              (((S 1 0 : ℤ) : ℂ) * Complex.I + ((S 1 1 : ℤ) : ℂ))) = Complex.I := by
    simp [S]
  have eI' : (((S 1 0 : ℤ) : ℂ) * Complex.I + ((S 1 1 : ℤ) : ℂ)) = Complex.I := by simp [S]
  rw [eI, eI'] at hI
  have hIk : Complex.I ^ k = 1 := by
    have := h0 Complex.I (by simp)
    have h2 : (Complex.I ^ k - 1) * a Complex.I = 0 := by rw [sub_mul, ← hI]; ring
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact sub_eq_zero.mp h3
    · exact absurd h3 this
  have h4 : 4 ∣ k := by
    rw [mo470412_zpow_emod Complex.I 4 (by rw [show (4:ℤ) = ((4:ℕ):ℤ) by norm_num, zpow_natCast, Complex.I_pow_four]) k] at hIk
    have hr0 : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
    have hr1 : k % 4 < 4 := Int.emod_lt_of_pos k (by norm_num)
    obtain ⟨r, hr⟩ : ∃ r : ℕ, k % 4 = (r : ℤ) := ⟨(k % 4).toNat, (Int.toNat_of_nonneg hr0).symm⟩
    rw [hr, zpow_natCast] at hIk
    have : r < 4 := by omega
    interval_cases r
    · omega
    · have := congrArg Complex.im hIk; simp at this
    · simp at hIk; norm_num at hIk
    · simp [pow_succ] at hIk
      have := congrArg Complex.re hIk; simp at this
  -- the point rho
  set s : ℝ := Real.sqrt 3 with hs
  have hss : s * s = 3 := Real.mul_self_sqrt (by norm_num)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  set ρ : ℂ := ⟨-1/2, s/2⟩ with hρ
  have hρim : 0 < ρ.im := by simp [hρ]; linarith
  have hR := h R ρ hρim
  have eR' : (((R 1 0 : ℤ) : ℂ) * ρ + ((R 1 1 : ℤ) : ℂ)) = ⟨1/2, s/2⟩ := by
    simp [R]; apply Complex.ext <;> simp [hρ] <;> norm_num
  have eR : ((((R 0 0 : ℤ) : ℂ) * ρ + ((R 0 1 : ℤ) : ℂ)) /
              (((R 1 0 : ℤ) : ℂ) * ρ + ((R 1 1 : ℤ) : ℂ))) = ρ := by
    rw [eR']
    have hne : (⟨1/2, s/2⟩ : ℂ) ≠ 0 := by
      intro e; have := congrArg Complex.re e; simp at this
    rw [div_eq_iff hne]
    simp [R]
    apply Complex.ext <;> simp [hρ] <;> nlinarith
  rw [eR, eR'] at hR
  set ζ : ℂ := ⟨1/2, s/2⟩ with hζ
  have hζk : ζ ^ k = 1 := by
    have := h0 ρ hρim
    have h2 : (ζ ^ k - 1) * a ρ = 0 := by rw [sub_mul, ← hR]; ring
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact sub_eq_zero.mp h3
    · exact absurd h3 this
  obtain ⟨q, rfl⟩ := h4
  set ω : ℂ := ⟨-1/2, -s/2⟩ with hω
  have hζ4 : ζ ^ (4:ℤ) = ω := by
    rw [show (4:ℤ) = ((4:ℕ):ℤ) from rfl, zpow_natCast]
    apply Complex.ext <;> simp [hζ, hω, pow_succ] <;> nlinarith
  rw [zpow_mul, hζ4] at hζk
  have hω3 : ω ^ (3:ℤ) = 1 := by
    rw [show (3:ℤ) = ((3:ℕ):ℤ) from rfl, zpow_natCast]
    apply Complex.ext <;> simp [hω, pow_succ] <;> nlinarith
  rw [mo470412_zpow_emod ω 3 hω3 q] at hζk
  have hr0 : 0 ≤ q % 3 := Int.emod_nonneg q (by norm_num)
  have hr1 : q % 3 < 3 := Int.emod_lt_of_pos q (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, q % 3 = (r : ℤ) := ⟨(q % 3).toNat, (Int.toNat_of_nonneg hr0).symm⟩
  rw [hr, zpow_natCast] at hζk
  have : r < 3 := by omega
  interval_cases r
  · omega
  · have := congrArg Complex.re hζk; simp [hω] at this; norm_num at this
  · have := congrArg Complex.re hζk; simp [hω, pow_succ] at this; nlinarith

open UpperHalfPlane MatrixGroups in
theorem mo470412_bwd (m : ℤ) : ∃ a : ℂ → ℂ, DifferentiableOn ℂ a {z : ℂ | 0 < z.im} ∧
        (∀ z : ℂ, 0 < z.im → a z ≠ 0) ∧
        ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ z : ℂ, 0 < z.im →
          a ((((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
              (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))) =
            (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ (12 * m) * a z := by
  let D := CuspForm.discriminant
  refine ⟨fun z => (D (ofComplex z)) ^ m, ?_, ?_, ?_⟩
  · have h : DifferentiableOn ℂ (D ∘ ofComplex) {z : ℂ | 0 < z.im} :=
      UpperHalfPlane.mdifferentiable_iff.mp (CuspFormClass.holo D)
    intro z hz
    exact ((h z hz).zpow (Or.inl (by
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz]
      exact ModularForm.discriminant_ne_zero _)))
  · intro z hz
    simp only [ofComplex_apply_of_im_pos hz]
    exact zpow_ne_zero _ (ModularForm.discriminant_ne_zero _)
  · intro g z hz
    have hgz : ofComplex ((((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
              (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))) = g • (⟨z, hz⟩ : ℍ) := by
      have := (g • (⟨z, hz⟩ : ℍ)).im_pos
      rw [specialLinearGroup_apply] at this ⊢
      simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at this ⊢
      rw [ofComplex_apply_of_im_pos this]
    simp only [hgz, ofComplex_apply_of_im_pos hz]
    have := SlashInvariantForm.slash_action_eqn'' D (γ := Matrix.SpecialLinearGroup.mapGL ℝ g)
      (MonoidHom.mem_range.mpr ⟨g, rfl⟩) (⟨z, hz⟩ : ℍ)
    rw [ModularGroup.sl_moeb]
    rw [show Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) g)
      = Matrix.SpecialLinearGroup.mapGL ℝ g from rfl, this, mul_zpow, ← zpow_mul]
    simp [denom]

theorem OMA.solution : type_of% @OMA.S_mo_470412.main := by
  intro k _
  constructor
  · rintro ⟨a, _, h0, h⟩
    exact mo470412_fwd k a h0 h
  · rintro ⟨m, rfl⟩
    exact mo470412_bwd m
