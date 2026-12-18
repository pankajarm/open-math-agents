import OMAStatements.S_mo_466863

open OMA.S_mo_466863

private lemma nonresonant_one : Nonresonant (1 : Mat 1) := by
  intro a ha b hb k hk
  have h1 : ∀ c : ℂ, c ∈ spectrum ℂ (1 : Mat 1) → c = 1 := by
    intro c hc
    by_contra hne
    have hsub : c - 1 ≠ 0 := sub_ne_zero.mpr hne
    rw [spectrum.mem_iff] at hc
    apply hc
    rw [show algebraMap ℂ (Mat 1) c - 1 = algebraMap ℂ (Mat 1) (c - 1) by simp]
    exact (IsUnit.mk0 (c - 1) hsub).map (algebraMap ℂ (Mat 1))
  have ha1 : a = 1 := h1 a ha
  have hb1 : b = 1 := h1 b hb
  subst ha1
  subst hb1
  simp at hk
  exact Int.cast_eq_zero.mp hk.symm

private lemma localExp_one : localExponential (1 : Mat 1) = 1 := by
  unfold localExponential
  set z : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := Mat 1)]
  have hterm : ∀ n : ℕ, (n.factorial : ℂ)⁻¹ • (z • (1 : Mat 1)) ^ n =
      (z ^ n / (n.factorial : ℂ)) • (1 : Mat 1) := by
    intro n
    rw [smul_pow, one_pow, smul_smul, div_eq_inv_mul]
  simp_rw [hterm]
  have hsum : HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (NormedSpace.exp z) :=
    NormedSpace.expSeries_div_hasSum_exp z
  rw [(hsum.smul_const (1 : Mat 1)).tsum_eq, ← Complex.exp_eq_exp_ℂ]
  have hz : Complex.exp z = 1 := Complex.exp_two_pi_mul_I
  rw [hz, one_smul]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466863.main) := by
  intro h
  obtain ⟨e⟩ := h 1 1 Nat.one_pos Nat.one_pos (fun _ => 1) (fun _ => nonresonant_one)
  have hm : MultiplicativeTuples (fun _ : Fin 1 => (1 : Mat 1)) := by
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro j
      refine ⟨1, ?_⟩
      simp [conjugate, localExp_one]
    · simp
  have hx : AdditiveSpace (fun _ : Fin 1 => (1 : Mat 1)) := e.symm (Quot.mk _ hm)
  refine Quot.inductionOn hx (fun B => ?_)
  obtain ⟨g, hg⟩ := B.2.1 0
  have hB0 : B.1 0 = 1 := by
    rw [← hg, conjugate, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hsum : B.1 0 = 0 := by
    simpa using B.2.2
  have h10 : (1 : Mat 1) = 0 := hB0.symm.trans hsum
  have := congr_fun (congr_fun h10 0) 0
  simp at this
