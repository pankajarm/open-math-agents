import OMAStatements.S_mo_512906

open OMA.S_mo_512906

lemma W46_reg_cases (p : Regular) : p.val.1 = 0 ∨ p.val.1 = 1 := by
  obtain ⟨h1, h2⟩ := p.property
  rcases mul_eq_zero.mp h1 with h | h
  · exact Or.inl h
  · right; rw [h, add_zero] at h2; exact h2

lemma W46_const (γ : unitInterval → Regular) (hγ : Continuous γ) :
    (γ 0).val.1 = (γ 1).val.1 := by
  set h : unitInterval → ℝ := fun t => ((γ t).val.1).re with hh
  have hc : Continuous h := Complex.continuous_re.comp
    (continuous_fst.comp (continuous_subtype_val.comp hγ))
  have key : ∀ t, h t = 0 ∨ h t = 1 := by
    intro t
    rcases W46_reg_cases (γ t) with e | e
    · left; simp [hh, e]
    · right; simp [hh, e]
  by_contra hne
  rcases W46_reg_cases (γ 0) with e0 | e0 <;> rcases W46_reg_cases (γ 1) with e1 | e1
  · exact hne (e0.trans e1.symm)
  · have hm : (1/2 : ℝ) ∈ Set.Icc (h 0) (h 1) := by
      simp only [hh, e0, e1, Complex.zero_re, Complex.one_re]; constructor <;> norm_num
    obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hc hm
    rcases key t with k | k <;> rw [ht] at k <;> norm_num at k
  · have hm : (1/2 : ℝ) ∈ Set.Icc (h 1) (h 0) := by
      simp only [hh, e0, e1, Complex.zero_re, Complex.one_re]; constructor <;> norm_num
    obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hc hm
    rcases key t with k | k <;> rw [ht] at k <;> norm_num at k
  · exact hne (e0.trans e1.symm)

theorem OMA.solution : type_of% @OMA.S_mo_512906.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z hxy hne
    have hs : x + y ≠ 0 := by
      rcases mul_eq_zero.mp hxy with h | h
      · rw [h, zero_add]; rcases hne with h' | h'
        · exact absurd h h'
        · exact h'
      · rw [h, add_zero]; rcases hne with h' | h'
        · exact h'
        · exact absurd h h'
    refine ⟨(x + y)⁻¹, ⟨inv_ne_zero hs, ⟨((x + y)⁻¹ * x, (x + y)⁻¹ * y, (x + y)⁻¹ * z), ?_, ?_⟩, rfl⟩, ?_⟩
    · show (x + y)⁻¹ * x * ((x + y)⁻¹ * y) = 0
      rw [mul_mul_mul_comm, hxy, mul_zero]
    · show (x + y)⁻¹ * x + (x + y)⁻¹ * y = 1
      rw [← mul_add, inv_mul_cancel₀ hs]
    · rintro r ⟨-, p, hp⟩
      have h2 := p.property.2
      rw [hp] at h2
      simp only at h2
      rw [← mul_add] at h2
      exact eq_inv_of_mul_eq_one_left h2
  · intro a b
    refine ⟨?_, by simp [classes, left], by simp [classes, right]⟩
    intro γ hγ
    simp only [classes, W46_const γ hγ]
  · intro f hf
    funext p
    obtain ⟨⟨u, w, z⟩, h1, h2⟩ := p
    simp only at h1 h2
    rcases mul_eq_zero.mp h1 with hu | hw
    · subst hu
      have hw : w = 1 := by simpa using h2
      subst hw
      have hpath := hf (fun t : unitInterval => right (((t : ℝ) : ℂ) * z))
        (Continuous.subtype_mk (by fun_prop) _)
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one, Complex.ofReal_zero, Complex.ofReal_one,
        zero_mul, one_mul] at hpath
      simp only [classes, if_true]
      rw [hpath]
      rfl
    · subst hw
      have hu : u = 1 := by simpa using h2
      subst hu
      have hpath := hf (fun t : unitInterval => left (((t : ℝ) : ℂ) * z))
        (Continuous.subtype_mk (by fun_prop) _)
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one, Complex.ofReal_zero, Complex.ofReal_one,
        zero_mul, one_mul] at hpath
      simp only [classes, one_ne_zero, if_false]
      rw [hpath]
      rfl
  · rintro ⟨g, hg, hcl⟩
    let A : Cone := ⟨(1, 0, 0), by simp⟩
    let B : Cone := ⟨(0, 0, 1), by simp⟩
    let C : Cone := ⟨(0, 1, 0), by simp⟩
    have m1 : ∀ t : unitInterval, ((1 - ((t : ℝ) : ℂ), (0 : ℂ), ((t : ℝ) : ℂ)) : ℂ × ℂ × ℂ).1 *
        ((1 - ((t : ℝ) : ℂ), (0 : ℂ), ((t : ℝ) : ℂ)) : ℂ × ℂ × ℂ).2.1 = 0 ∧
        ((1 - ((t : ℝ) : ℂ), (0 : ℂ), ((t : ℝ) : ℂ)) : ℂ × ℂ × ℂ) ≠ (0, 0, 0) := by
      intro t
      refine ⟨by simp, ?_⟩
      intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      rw [h3, sub_zero] at h1
      exact one_ne_zero h1
    have m2 : ∀ t : unitInterval, (((0 : ℂ), ((t : ℝ) : ℂ), 1 - ((t : ℝ) : ℂ)) : ℂ × ℂ × ℂ).1 *
        (((0 : ℂ), ((t : ℝ) : ℂ), 1 - ((t : ℝ) : ℂ)) : ℂ × ℂ × ℂ).2.1 = 0 ∧
        (((0 : ℂ), ((t : ℝ) : ℂ), 1 - ((t : ℝ) : ℂ)) : ℂ × ℂ × ℂ) ≠ (0, 0, 0) := by
      intro t
      refine ⟨by simp, ?_⟩
      intro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, h2, h3⟩ := h
      rw [h2, sub_zero] at h3
      exact one_ne_zero h3
    have p1 := hg (fun t : unitInterval => (⟨_, m1 t⟩ : Cone))
      (Continuous.subtype_mk (by fun_prop) m1)
    have p2 := hg (fun t : unitInterval => (⟨_, m2 t⟩ : Cone))
      (Continuous.subtype_mk (by fun_prop) m2)
    have eA : g A = 1 := by
      rw [hcl (left 0) A rfl]; simp [classes, left]
    have eC : g C = 0 := by
      rw [hcl (right 0) C rfl]; simp [classes, right]
    have q1 : g A = g B := by
      convert p1 using 2 <;> simp [A, B]
    have q2 : g B = g C := by
      convert p2 using 2 <;> simp [B, C]
    rw [q1, q2, eC] at eA
    exact zero_ne_one eA
