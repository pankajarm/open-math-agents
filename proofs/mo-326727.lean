import OMAStatements.S_mo_326727
import Mathlib

namespace OMA.W274

theorem tele {G : Type*} [Group G] (h : ℕ → G) (m : ℕ)
    (hh : ∀ k, 1 ≤ k → k ≤ 2 * m → h (2 * m + 1 - k) = (h k)⁻¹) :
    (((List.range (2 * m + 1)).reverse).map h).prod = h 0 := by
  rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [two_mul, List.range_add, List.map_append, List.reverse_append, List.map_append,
    List.prod_append]
  set A := (List.range m).map (fun j => h (j + 1)) with hA
  have e1 : ((List.map Nat.succ (List.range m)).reverse.map h) = A.reverse := by
    rw [hA, List.map_reverse, List.map_map]; rfl
  have e2 : ((List.map Nat.succ (List.map (fun x => m + x) (List.range m))).reverse.map h)
      = A.map (fun g => g⁻¹) := by
    apply List.ext_getElem
    · simp [hA]
    · intro j h1 h2
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_map,
        List.length_range, hA, List.length_reverse] at h1 h2 ⊢
      have := hh (j + 1) (by omega) (by omega)
      rw [← this]
      congr 1
      omega
  rw [e1, e2]
  have := List.prod_inv_reverse A.reverse
  rw [List.map_reverse, List.reverse_reverse] at this
  rw [← this, inv_mul_cancel, one_mul]

def sv (u v : ℂ) : ℂ := u - v
def av (u v : ℂ) : ℂ := 1 + Complex.I * (u + v)

def Mt (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 - sv u v * av u v * sv u v ^ 2, sv u v * av u v ^ 2;
     -(sv u v * (sv u v ^ 2) ^ 2), 1 + sv u v * av u v * sv u v ^ 2]

theorem Mt_det (u v : ℂ) : (Mt u v).det = 1 := by
  rw [Mt, Matrix.det_fin_two_of]; ring

noncomputable def ff (z : Circle) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Mt (z : ℂ) (z : ℂ)⁻¹, Mt_det _ _⟩

theorem Mt_inv (u v : ℂ) : Mt v u * Mt u v = 1 := by
  have h1 : sv v u = - sv u v := by simp [sv]
  have h2 : av v u = av u v := by simp [av, add_comm]
  rw [Mt, Mt, h1, h2, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem ff_inv (z : Circle) : ff z⁻¹ = (ff z)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  apply Subtype.ext
  simp only [ff, Circle.coe_inv, inv_inv,
    Matrix.SpecialLinearGroup.coe_one]
  exact Mt_inv _ _

theorem ff_one : ff 1 = 1 := by
  apply Subtype.ext
  simp only [ff, Matrix.SpecialLinearGroup.coe_one, Circle.coe_one, inv_one]
  rw [Mt, Matrix.one_fin_two]
  simp [sv]

theorem samp_odd (m : ℕ) : OMA.S_mo_326727.sampledProduct ff (2 * m + 1) = 1 := by
  unfold OMA.S_mo_326727.sampledProduct
  have hl : ∀ L : List ℕ, (do let a ← L; pure (a : ℝ)) = L.map (fun a : ℕ => (a : ℝ)) := by
    intro L; induction L <;> simp_all
  rw [hl, List.map_map]
  refine (tele (fun k : ℕ => ff (Circle.exp (2 * Real.pi * (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ))))
    m ?_).trans ?_
  · intro k hk1 hk2
    rw [← ff_inv]
    congr 1
    rw [← Circle.exp_neg]
    have : (2 * Real.pi * ((2 * m + 1 - k : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ))
        = -(2 * Real.pi * (k : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) + 2 * Real.pi := by
      rw [Nat.cast_sub (by omega)]
      have hpos : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      push_cast
      ring
    rw [this, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · simp [ff_one]

theorem rho_one : spectralRadius ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  simp [spectralRadius, spectrum.one_eq]

open scoped ENNReal NNReal in
theorem not_growth : ¬ (∃ r : ℝ≥0, 1 < r ∧ ∀ᶠ n : ℕ in Filter.atTop,
          (r : ℝ≥0∞) ^ n ≤ spectralRadius ℂ
            (OMA.S_mo_326727.sampledProduct ff n : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rintro ⟨r, hr, hev⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  have h := hN (2 * N + 1) (by omega)
  rw [samp_odd, Matrix.SpecialLinearGroup.coe_one, rho_one] at h
  have h1 : (1 : ℝ≥0∞) < (r : ℝ≥0∞) ^ (2 * N + 1) := by
    exact one_lt_pow₀ (by exact_mod_cast hr) (by omega)
  exact absurd h (not_le.mpr h1)

theorem ev1 (z : Circle) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits z) (LaurentPolynomial.T 1) = z := by
  rw [LaurentPolynomial.eval₂_T]; simp

theorem evm1 (z : Circle) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits z) (LaurentPolynomial.T (-1)) =
      (z : ℂ)⁻¹ := by
  rw [LaurentPolynomial.eval₂_T]; simp

theorem laurent_ok : ∀ i j, ∃ p : LaurentPolynomial ℂ, ∀ z : Circle,
    ff z i j = LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits z) p := by
  let S : LaurentPolynomial ℂ := LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)
  let A : LaurentPolynomial ℂ :=
    1 + LaurentPolynomial.C Complex.I * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))
  have hS : ∀ z : Circle, LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits z) S
      = sv z (z : ℂ)⁻¹ := by
    intro z; simp only [S, map_sub, ev1, evm1, sv]
  have hA : ∀ z : Circle, LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits z) A
      = av z (z : ℂ)⁻¹ := by
    intro z
    simp only [A, map_add, map_mul, map_one, ev1, evm1, av, LaurentPolynomial.eval₂_C,
      RingHom.id_apply]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨1 - S * A * S ^ 2, fun z => by
      simp only [map_sub, map_mul, map_pow, map_neg, map_add, map_one, hS, hA]; simp [ff, Mt]⟩
  · exact ⟨S * A ^ 2, fun z => by
      simp only [map_sub, map_mul, map_pow, map_neg, map_add, map_one, hS, hA]; simp [ff, Mt]⟩
  · exact ⟨-(S * (S ^ 2) ^ 2), fun z => by
      simp only [map_sub, map_mul, map_pow, map_neg, map_add, map_one, hS, hA]; simp [ff, Mt]⟩
  · exact ⟨1 + S * A * S ^ 2, fun z => by
      simp only [map_sub, map_mul, map_pow, map_neg, map_add, map_one, hS, hA]; simp [ff, Mt]⟩

end OMA.W274

namespace OMA.W274

noncomputable def xs (c : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, c; 0, 1], by simp [Matrix.det_fin_two_of]⟩

noncomputable def ys (c : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, 0; c, 1], by simp [Matrix.det_fin_two_of]⟩

theorem xs_coe (c : ℂ) : (xs c : Matrix (Fin 2) (Fin 2) ℂ) = !![1, c; 0, 1] := rfl
theorem ys_coe (c : ℂ) : (ys c : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; c, 1] := rfl

theorem xs_add (a b : ℂ) : xs (a + b) = xs a * xs b := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, xs_coe, xs_coe, xs_coe, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem decomp (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hx : ∀ c, xs c ∈ H) (hy : ∀ c, ys c ∈ H) : H = ⊤ := by
  have key : ∀ h : Matrix.SpecialLinearGroup (Fin 2) ℂ, (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 →
      h ∈ H := by
    intro h hc
    set c := (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    have hdet := h.2
    rw [Matrix.det_fin_two] at hdet
    have e : h = xs (((h : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - 1) / c) * ys c *
        xs (((h : Matrix (Fin 2) (Fin 2) ℂ) 1 1 - 1) / c) := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, xs_coe, xs_coe,
        ys_coe, Matrix.mul_fin_two, Matrix.mul_fin_two]
      ext i j; fin_cases i <;> fin_cases j
      · simp; field_simp; ring
      · simp; field_simp; linear_combination (-1 : ℂ) * hdet
      · simp [c]
      · simp; field_simp; ring
    rw [e]
    exact H.mul_mem (H.mul_mem (hx _) (hy _)) (hx _)
  rw [eq_top_iff]
  intro h _
  by_cases hc : (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
  · have hdet := h.2
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have ha : (h : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
    have h1 : ys 1 * h ∈ H := by
      apply key
      rw [Matrix.SpecialLinearGroup.coe_mul, ys_coe, Matrix.eta_fin_two (h : Matrix (Fin 2) (Fin 2) ℂ), Matrix.mul_fin_two]
      simpa [hc] using ha
    have : h = ys (-1) * (ys 1 * h) := by
      rw [← mul_assoc]
      have : ys (-1) * ys 1 = 1 := by
        apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one, ys_coe, ys_coe,
          Matrix.mul_fin_two, Matrix.one_fin_two]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [this, one_mul]
    rw [this]
    exact H.mul_mem (hy _) h1
  · exact key h hc

end OMA.W274

namespace OMA.W274

theorem lower (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hx : ∀ c, xs c ∈ H) (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (hg : g ∈ H)
    (hr : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0) : ∀ c, ys c ∈ H := by
  intro c
  set r := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 with hr_def
  set w := xs (-(g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 / r) * g *
    xs (-(g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 / r) with hw
  have hwH : w ∈ H := H.mul_mem (H.mul_mem (hx _) hg) (hx _)
  have hdet := g.2
  rw [Matrix.det_fin_two, ← hr_def] at hdet
  have e : ys c = w * xs (-c / r ^ 2) * w⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    rw [hw]
    simp only [Matrix.SpecialLinearGroup.coe_mul, xs_coe, ys_coe]
    rw [Matrix.eta_fin_two (g : Matrix (Fin 2) (Fin 2) ℂ)]
    simp only [Matrix.mul_fin_two, ← hr_def]
    ext i j; fin_cases i <;> fin_cases j
    · simp
    · simp; field_simp; simp
    · simp; field_simp; simp
    · simp; field_simp; linear_combination (-c) * hdet
  rw [e]
  exact H.mul_mem (H.mul_mem hwH (hx _)) (H.inv_mem hwH)

end OMA.W274

namespace OMA.W274

theorem pow_nil (N : Matrix (Fin 2) (Fin 2) ℂ) (hN : N * N = 0) (m : ℕ) :
    (1 + N) ^ m = 1 + (m : ℂ) • N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, hN, smul_zero,
      add_zero, Nat.cast_succ, add_smul, one_smul]
    abel

theorem ff_pow (z : Circle) (m : ℕ) :
    ((ff z ^ m : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      1 + (m : ℂ) • (Mt z (z : ℂ)⁻¹ - 1) := by
  rw [Matrix.SpecialLinearGroup.coe_pow]
  have : ((ff z : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      1 + (Mt z (z : ℂ)⁻¹ - 1) := by simp [ff]
  rw [this]
  apply pow_nil
  rw [Mt, Matrix.one_fin_two]
  simp only [Matrix.of_sub_of, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

open Filter Topology in
theorem limit_mem (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hcl : IsClosed (H : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ)))
    (hsub : Set.range ff ⊆ H) (zs : ℕ → Circle) (ζ κ : ℂ) (hζ0 : ζ ≠ 0) (hζ : ζ⁻¹ = ζ)
    (hz : Tendsto (fun m => (zs m : ℂ)) atTop (𝓝 ζ))
    (hκ : ∀ᶠ m : ℕ in atTop, (m : ℂ) * sv (zs m) (zs m : ℂ)⁻¹ = κ) :
    xs (κ * av ζ ζ ^ 2) ∈ H := by
  have hs : Tendsto (fun m => sv (zs m) (zs m : ℂ)⁻¹) atTop (𝓝 0) := by
    have := hz.sub (hz.inv₀ hζ0)
    rw [hζ, sub_self] at this
    exact this
  have ha : Tendsto (fun m => av (zs m) (zs m : ℂ)⁻¹) atTop (𝓝 (av ζ ζ)) := by
    have := tendsto_const_nhds (x := (1 : ℂ)).add
      ((hz.add (hz.inv₀ hζ0)).const_mul Complex.I)
    rw [hζ] at this
    exact this
  let g : ℕ → Matrix.SpecialLinearGroup (Fin 2) ℂ := fun m => ff (zs m) ^ m
  have hgH : ∀ m, g m ∈ H := fun m => H.pow_mem (hsub ⟨zs m, rfl⟩) m
  have hlim : Tendsto g atTop (𝓝 (xs (κ * av ζ ζ ^ 2))) := by
    refine ((Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2)
      (R := ℂ)).isInducing.tendsto_nhds_iff).2 ?_
    show Tendsto (fun m => ((g m : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ)) atTop (𝓝 ((xs (κ * av ζ ζ ^ 2) :
        Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))
    rw [xs_coe]
    have hev : (fun m => ((g m : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ)) =ᶠ[atTop] fun m =>
        !![1 - κ * av (zs m) (zs m : ℂ)⁻¹ * sv (zs m) (zs m : ℂ)⁻¹ ^ 2,
           κ * av (zs m) (zs m : ℂ)⁻¹ ^ 2;
           -(κ * (sv (zs m) (zs m : ℂ)⁻¹ ^ 2) ^ 2),
           1 + κ * av (zs m) (zs m : ℂ)⁻¹ * sv (zs m) (zs m : ℂ)⁻¹ ^ 2] := by
      filter_upwards [hκ] with m hm
      simp only [g]
      rw [ff_pow, ← hm, Mt, Matrix.one_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    refine Tendsto.congr' hev.symm ?_
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one]
      have := tendsto_const_nhds (x := (1 : ℂ)).sub
        ((tendsto_const_nhds (x := κ)).mul ha |>.mul (hs.pow 2))
      simpa using this
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      exact (tendsto_const_nhds (x := κ)).mul (ha.pow 2)
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      have := ((tendsto_const_nhds (x := κ)).mul ((hs.pow 2).pow 2)).neg
      simpa using this
    · simp only [Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have := tendsto_const_nhds (x := (1 : ℂ)).add
        ((tendsto_const_nhds (x := κ)).mul ha |>.mul (hs.pow 2))
      simpa using this
  exact hcl.mem_of_tendsto hlim (Eventually.of_forall hgH)

end OMA.W274

namespace OMA.W274

theorem s_exp (t : ℝ) : sv (Circle.exp t) ((Circle.exp t : ℂ))⁻¹ =
    2 * (Real.sin t : ℂ) * Complex.I := by
  rw [sv, Circle.coe_exp, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
  ring

open Filter Topology in
theorem dir_mem (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hcl : IsClosed (H : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ)))
    (hsub : Set.range ff ⊆ H) (y : ℝ) (φ : ℝ) (ζ : ℂ) (hζ0 : ζ ≠ 0) (hζ : ζ⁻¹ = ζ)
    (hφ : Complex.exp (φ * Complex.I) = ζ) (σ : ℂ)
    (hσ : ∀ t : ℝ, (Real.sin (t + φ) : ℂ) = σ * Real.sin t) :
    xs ((2 * σ * y * Complex.I) * av ζ ζ ^ 2) ∈ H := by
  have h0 : Tendsto (fun m : ℕ => Real.arcsin (y / m)) atTop (𝓝 0) := by
    have := (Real.continuous_arcsin.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat y)
    rw [Real.arcsin_zero] at this
    exact this
  apply limit_mem H hcl hsub (fun m => Circle.exp (Real.arcsin (y / m) + φ)) ζ _ hζ0 hζ
  · have hc : Continuous fun t : ℝ => Complex.exp (((t + φ : ℝ) : ℂ) * Complex.I) := by
      fun_prop
    have := (hc.tendsto 0).comp h0
    simp only [zero_add] at this
    rw [hφ] at this
    simp only [Circle.coe_exp]
    exact this
  · obtain ⟨M, hM⟩ := exists_nat_gt |y|
    filter_upwards [eventually_ge_atTop (M + 1)] with m hm
    rw [s_exp, hσ, Real.sin_arcsin]
    · have hm0 : (m : ℂ) ≠ 0 := by
        have : (0 : ℝ) < m := by
          have : (M : ℝ) + 1 ≤ m := by exact_mod_cast hm
          linarith [abs_nonneg y]
        exact_mod_cast this.ne'
      push_cast
      field_simp
    · have hmpos : (|y|) < (m : ℝ) := by
        have : (M : ℝ) + 1 ≤ m := by exact_mod_cast hm
        linarith
      have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (abs_nonneg y) hmpos
      rw [le_div_iff₀ hm0]
      linarith [neg_abs_le y]
    · have hmpos : (|y|) < (m : ℝ) := by
        have : (M : ℝ) + 1 ≤ m := by exact_mod_cast hm
        linarith
      have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (abs_nonneg y) hmpos
      rw [div_le_iff₀ hm0]
      linarith [le_abs_self y]

theorem all_top (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ))
    (hcl : IsClosed (H : Set (Matrix.SpecialLinearGroup (Fin 2) ℂ)))
    (hsub : Set.range ff ⊆ H) : H = ⊤ := by
  have d1 : ∀ y : ℝ, xs ((2 * 1 * y * Complex.I) * av 1 1 ^ 2) ∈ H := fun y =>
    dir_mem H hcl hsub y 0 1 one_ne_zero inv_one (by simp) 1 (fun t => by simp)
  have d2 : ∀ y : ℝ, xs ((2 * (-1) * y * Complex.I) * av (-1) (-1) ^ 2) ∈ H := fun y =>
    dir_mem H hcl hsub y Real.pi (-1) (by norm_num) (by simp) Complex.exp_pi_mul_I (-1)
      (fun t => by rw [Real.sin_add_pi]; push_cast; ring)
  have hx : ∀ c, xs c ∈ H := by
    intro c
    have e : c = (2 * 1 * ((-c.re / 16 - c.im / 12 : ℝ) : ℂ) * Complex.I) * av 1 1 ^ 2 +
        (2 * (-1) * ((-c.re / 16 + c.im / 12 : ℝ) : ℂ) * Complex.I) * av (-1) (-1) ^ 2 := by
      apply Complex.ext <;> simp [av, pow_two] <;> ring
    rw [e, xs_add]
    exact H.mul_mem (d1 _) (d2 _)
  have hg : ff (Circle.exp (Real.pi / 2)) ∈ H := hsub ⟨_, rfl⟩
  have hr : ((ff (Circle.exp (Real.pi / 2)) : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := by
    have : ((ff (Circle.exp (Real.pi / 2)) : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -(sv (Circle.exp (Real.pi / 2))
        ((Circle.exp (Real.pi / 2) : ℂ))⁻¹ * (sv (Circle.exp (Real.pi / 2))
        ((Circle.exp (Real.pi / 2) : ℂ))⁻¹ ^ 2) ^ 2) := by
      simp [ff, Mt]
    rw [this, s_exp, Real.sin_pi_div_two]
    simp
  exact decomp H hx (lower H hx _ hg hr)

end OMA.W274

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326727.main) := by
  intro h
  rcases h 2 (by norm_num) OMA.W274.ff OMA.W274.laurent_ok with hg | ⟨H, hne, hcl, hsub⟩
  · exact OMA.W274.not_growth hg
  · exact hne (OMA.W274.all_top H hcl hsub)
