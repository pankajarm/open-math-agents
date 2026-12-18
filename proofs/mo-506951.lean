import OMAStatements.S_mo_506951

open OMA.S_mo_506951

private lemma laurent_conj_mem {f : ℝ → ℂ} (hf : f ∈ laurentSubring) :
    (fun θ => starRingEnd ℂ (f θ)) ∈ laurentSubring := by
  refine Subring.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ hf
  · rintro g (⟨c, rfl⟩ | rfl | rfl)
    · exact Subring.subset_closure (Or.inl ⟨starRingEnd ℂ c, rfl⟩)
    · have heq : (fun θ => starRingEnd ℂ (tFunc θ)) = tInvFunc := by
        funext θ
        apply Complex.ext <;> simp [tFunc, tInvFunc]
      rw [heq]
      exact Subring.subset_closure (Or.inr (Or.inr rfl))
    · have heq : (fun θ => starRingEnd ℂ (tInvFunc θ)) = tFunc := by
        funext θ
        apply Complex.ext <;> simp [tFunc, tInvFunc]
      rw [heq]
      exact Subring.subset_closure (Or.inr (Or.inl rfl))
  · have : (fun θ : ℝ => starRingEnd ℂ ((0 : ℝ → ℂ) θ)) = 0 := by funext θ; simp
    rw [this]; exact laurentSubring.zero_mem
  · have : (fun θ : ℝ => starRingEnd ℂ ((1 : ℝ → ℂ) θ)) = 1 := by funext θ; simp
    rw [this]; exact laurentSubring.one_mem
  · intro x y _ _ hx hy
    have heq : (fun θ => starRingEnd ℂ ((x + y) θ)) =
        (fun θ => starRingEnd ℂ (x θ)) + (fun θ => starRingEnd ℂ (y θ)) := by
      funext θ; exact map_add (starRingEnd ℂ) (x θ) (y θ)
    rw [heq]
    exact laurentSubring.add_mem hx hy
  · intro x _ hx
    have heq : (fun θ => starRingEnd ℂ ((-x) θ)) = -(fun θ => starRingEnd ℂ (x θ)) := by
      funext θ; exact map_neg (starRingEnd ℂ) (x θ)
    rw [heq]
    exact laurentSubring.neg_mem hx
  · intro x y _ _ hx hy
    have heq : (fun θ => starRingEnd ℂ ((x * y) θ)) =
        (fun θ => starRingEnd ℂ (x θ)) * (fun θ => starRingEnd ℂ (y θ)) := by
      funext θ; exact map_mul (starRingEnd ℂ) (x θ) (y θ)
    rw [heq]
    exact laurentSubring.mul_mem hx hy

private lemma laurent_continuous_and_periodic {f : ℝ → ℂ} (hf : f ∈ laurentSubring) :
    Continuous f ∧ f (2 * Real.pi) = f 0 := by
  refine Subring.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ hf
  · rintro g (⟨c, rfl⟩ | rfl | rfl)
    · exact ⟨continuous_const, rfl⟩
    · refine ⟨?_, ?_⟩
      · have heq : tFunc = fun θ => (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
          funext θ; apply Complex.ext <;> simp [tFunc, -Complex.ofReal_cos, -Complex.ofReal_sin]
        rw [heq]
        exact (Complex.continuous_ofReal.comp Real.continuous_cos).sub
          (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin))
      · apply Complex.ext <;> simp [tFunc, Real.cos_two_pi, Real.sin_two_pi]
    · refine ⟨?_, ?_⟩
      · have heq : tInvFunc = fun θ => (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
          funext θ; apply Complex.ext <;> simp [tInvFunc, -Complex.ofReal_cos, -Complex.ofReal_sin]
        rw [heq]
        exact (Complex.continuous_ofReal.comp Real.continuous_cos).add
          (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin))
      · apply Complex.ext <;> simp [tInvFunc, Real.cos_two_pi, Real.sin_two_pi]
  · exact ⟨continuous_const, rfl⟩
  · exact ⟨continuous_const, rfl⟩
  · rintro x y _ _ ⟨hcx, hpx⟩ ⟨hcy, hpy⟩
    exact ⟨hcx.add hcy, by simp [hpx, hpy]⟩
  · rintro x _ ⟨hcx, hpx⟩
    exact ⟨hcx.neg, by simp [hpx]⟩
  · rintro x y _ _ ⟨hcx, hpx⟩ ⟨hcy, hpy⟩
    exact ⟨hcx.mul hcy, by simp [hpx, hpy]⟩

private noncomputable def evalRealHom (θ : ℝ) : RealCircleRing →+* ℝ where
  toFun a := (a.1.1 θ).re
  map_one' := rfl
  map_mul' a b := by
    show (a.1.1 θ * b.1.1 θ).re = (a.1.1 θ).re * (b.1.1 θ).re
    simp [a.2 θ, b.2 θ]
  map_zero' := rfl
  map_add' a b := by
    show (a.1.1 θ + b.1.1 θ).re = (a.1.1 θ).re + (b.1.1 θ).re
    simp

private lemma evalRealHom_continuous (a : RealCircleRing) :
    Continuous (fun θ => evalRealHom θ a) :=
  Complex.continuous_re.comp (laurent_continuous_and_periodic a.1.2).1

private lemma evalRealHom_periodic (a : RealCircleRing) :
    evalRealHom (2 * Real.pi) a = evalRealHom 0 a := by
  simp only [evalRealHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [(laurent_continuous_and_periodic a.1.2).2]

private lemma evalReal_xGen (θ : ℝ) : evalRealHom θ xGen = Real.cos θ := by
  simp [evalRealHom, xGen, -Complex.ofReal_cos]

private lemma evalReal_yGen (θ : ℝ) : evalRealHom θ yGen = Real.sin θ := by
  simp [evalRealHom, yGen, -Complex.ofReal_sin]

private lemma evalReal_halfA (θ : ℝ) : evalRealHom θ halfA = 1 / 2 := by
  simp [evalRealHom, halfA]

private lemma xGen_sq_add_yGen_sq : xGen * xGen + yGen * yGen = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  funext θ
  apply Complex.ext
  · show (Real.cos θ : ℂ).re * (Real.cos θ : ℂ).re - (Real.cos θ : ℂ).im * (Real.cos θ : ℂ).im +
      ((Real.sin θ : ℂ).re * (Real.sin θ : ℂ).re - (Real.sin θ : ℂ).im * (Real.sin θ : ℂ).im) = 1
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    linarith [Real.cos_sq_add_sin_sq θ]
  · show (Real.cos θ : ℂ).re * (Real.cos θ : ℂ).im + (Real.cos θ : ℂ).im * (Real.cos θ : ℂ).re +
      ((Real.sin θ : ℂ).re * (Real.sin θ : ℂ).im + (Real.sin θ : ℂ).im * (Real.sin θ : ℂ).re) = 0
    simp

private lemma two_mul_halfA : (2 : RealCircleRing) * halfA = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  funext θ
  show (2 : ℂ) * (1 / 2 : ℂ) = 1
  norm_num

private lemma part1 :
    ∀ b : LaurentC, ∃! p : RealCircleRing × RealCircleRing,
      b = (p.1 : LaurentC) + iConst * (p.2 : LaurentC) := by
  intro b
  let bbar : LaurentC := ⟨fun θ => starRingEnd ℂ (b.1 θ), laurent_conj_mem b.2⟩
  let halfC : LaurentC := ⟨Function.const ℝ (1 / 2 : ℂ), Subring.subset_closure (Or.inl ⟨1 / 2, rfl⟩)⟩
  let p1 : RealCircleRing :=
    ⟨halfC * (b + bbar), fun θ => by
      show ((1 / 2 : ℂ) * (b.1 θ + starRingEnd ℂ (b.1 θ))).im = 0
      simp⟩
  let p2 : RealCircleRing :=
    ⟨-(iConst * halfC) * (b - bbar), fun θ => by
      show (-(Complex.I * (1 / 2 : ℂ)) * (b.1 θ - starRingEnd ℂ (b.1 θ))).im = 0
      simp⟩
  refine ⟨(p1, p2), ?_, ?_⟩
  · apply Subtype.ext
    funext θ
    apply Complex.ext
    · show (b.1 θ).re = ((1 / 2 : ℂ) * (b.1 θ + starRingEnd ℂ (b.1 θ)) +
        Complex.I * (-(Complex.I * (1 / 2 : ℂ)) * (b.1 θ - starRingEnd ℂ (b.1 θ)))).re
      simp; ring
    · show (b.1 θ).im = ((1 / 2 : ℂ) * (b.1 θ + starRingEnd ℂ (b.1 θ)) +
        Complex.I * (-(Complex.I * (1 / 2 : ℂ)) * (b.1 θ - starRingEnd ℂ (b.1 θ)))).im
      simp; ring
  · rintro ⟨q1, q2⟩ hq
    have h12 : ∀ θ : ℝ, (q1.1.1 θ).re = (p1.1.1 θ).re ∧ (q2.1.1 θ).re = (p2.1.1 θ).re := by
      intro θ
      have hθ : b.1 θ = q1.1.1 θ + Complex.I * q2.1.1 θ := congrFun (congrArg Subtype.val hq) θ
      have hp1 : (p1.1.1 θ).re = (b.1 θ).re := by
        show ((1 / 2 : ℂ) * (b.1 θ + starRingEnd ℂ (b.1 θ))).re = (b.1 θ).re
        simp; ring
      have hp2 : (p2.1.1 θ).re = (b.1 θ).im := by
        show (-(Complex.I * (1 / 2 : ℂ)) * (b.1 θ - starRingEnd ℂ (b.1 θ))).re = (b.1 θ).im
        simp; ring
      rw [hp1, hp2, hθ]
      simp [q1.2 θ, q2.2 θ]
    apply Prod.ext
    · apply Subtype.ext; apply Subtype.ext; funext θ
      apply Complex.ext
      · exact (h12 θ).1
      · rw [q1.2 θ, p1.2 θ]
    · apply Subtype.ext; apply Subtype.ext; funext θ
      apply Complex.ext
      · exact (h12 θ).2
      · rw [q2.2 θ, p2.2 θ]

private lemma part2 : mobiusIdem * mobiusIdem = mobiusIdem := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mobiusIdem]
  · have h := xGen_sq_add_yGen_sq
    have h2 := two_mul_halfA
    have : halfA * (1 + xGen) * (halfA * (1 + xGen)) + halfA * yGen * (halfA * yGen) =
        halfA * (halfA * 2) * (1 + xGen) + halfA * halfA * (xGen * xGen + yGen * yGen - 1) := by ring
    rw [this, h, sub_self, mul_zero, add_zero]
    have h2' : halfA * 2 = 1 := by rw [mul_comm]; exact h2
    rw [h2', mul_one]
  · have h2 := two_mul_halfA
    have : halfA * (1 + xGen) * (halfA * yGen) + halfA * yGen * (halfA * (1 - xGen)) =
        halfA * (2 * halfA) * yGen := by ring
    rw [this, h2, mul_one]
  · have h2 := two_mul_halfA
    have : halfA * yGen * (halfA * (1 + xGen)) + halfA * (1 - xGen) * (halfA * yGen) =
        halfA * (2 * halfA) * yGen := by ring
    rw [this, h2, mul_one]
  · have h := xGen_sq_add_yGen_sq
    have h2 := two_mul_halfA
    have : halfA * yGen * (halfA * yGen) + halfA * (1 - xGen) * (halfA * (1 - xGen)) =
        halfA * (halfA * 2) * (1 - xGen) + halfA * halfA * (xGen * xGen + yGen * yGen - 1) := by ring
    rw [this, h, sub_self, mul_zero, add_zero]
    have h2' : halfA * 2 = 1 := by rw [mul_comm]; exact h2
    rw [h2', mul_one]

private lemma part3 :
    SameK0Class (mobiusIdem.map Subtype.val) (trivialRank1Idem.map Subtype.val) := by
  refine ⟨0, ?_⟩
  let tC : LaurentC := ⟨tFunc, Subring.subset_closure (Or.inr (Or.inl rfl))⟩
  let tInvC : LaurentC := ⟨tInvFunc, Subring.subset_closure (Or.inr (Or.inr rfl))⟩
  let halfC : LaurentC := ⟨Function.const ℝ (1 / 2 : ℂ), Subring.subset_closure (Or.inl ⟨1 / 2, rfl⟩)⟩
  let U : Matrix (Fin (2 + 0)) (Fin (1 + 0)) LaurentC :=
    !![halfC * (1 + tInvC); halfC * iConst * (1 - tInvC)]
  let W : Matrix (Fin (1 + 0)) (Fin (2 + 0)) LaurentC :=
    !![halfC * (1 + tC), -halfC * iConst * (1 - tC)]
  refine ⟨U, W, ?_, ?_⟩
  · ext i j θ
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_one, U, W, blockDiagIdem, mobiusIdem,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Fin.isValue, halfC, tC, tInvC, iConst, halfA, xGen, yGen] <;>
      apply Complex.ext <;>
      simp [tFunc, tInvFunc, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
      nlinarith [Real.cos_sq_add_sin_sq θ]
  · ext i j θ
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, U, W, blockDiagIdem, trivialRank1Idem,
      Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Matrix.one_apply_eq, halfC, tC, tInvC, iConst]
    apply Complex.ext <;>
      simp [tFunc, tInvFunc] <;>
      nlinarith [Real.cos_sq_add_sin_sq θ]

private noncomputable def kernelVec (k : ℕ) (θ : ℝ) (i : Fin (2 + k)) : ℝ :=
  if i.val = 0 then -Real.sin (θ / 2)
  else if i.val = 1 then Real.cos (θ / 2)
  else 0

private lemma kernelVec_sq_sum (k : ℕ) (θ : ℝ) :
    ∑ i : Fin (2 + k), kernelVec k θ i * kernelVec k θ i = 1 := by
  have hsub : ∑ i : Fin (2 + k), kernelVec k θ i * kernelVec k θ i =
      kernelVec k θ ⟨0, by omega⟩ * kernelVec k θ ⟨0, by omega⟩ +
      kernelVec k θ ⟨1, by omega⟩ * kernelVec k θ ⟨1, by omega⟩ := by
    rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩]
    · simp
    · rintro x _ ⟨hx0, hx1⟩
      have h0 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
      have h1 : x.val ≠ 1 := fun h => hx1 (Fin.ext h)
      simp [kernelVec, h0, h1]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hsub]
  simp only [kernelVec, ↓reduceIte, one_ne_zero]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

private lemma mobius_mul_kernelVec (k : ℕ) (θ : ℝ) (r : Fin (2 + k)) :
    ∑ m : Fin (2 + k),
      evalRealHom θ (blockDiagIdem mobiusIdem (1 : Matrix (Fin k) (Fin k) RealCircleRing) r m) *
        kernelVec k θ m = 0 := by
  have hsub : ∑ m : Fin (2 + k),
      evalRealHom θ (blockDiagIdem mobiusIdem (1 : Matrix (Fin k) (Fin k) RealCircleRing) r m) *
        kernelVec k θ m =
      evalRealHom θ (blockDiagIdem mobiusIdem (1 : Matrix (Fin k) (Fin k) RealCircleRing) r ⟨0, by omega⟩) *
        kernelVec k θ ⟨0, by omega⟩ +
      evalRealHom θ (blockDiagIdem mobiusIdem (1 : Matrix (Fin k) (Fin k) RealCircleRing) r ⟨1, by omega⟩) *
        kernelVec k θ ⟨1, by omega⟩ := by
    rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩]
    · simp
    · rintro x _ ⟨hx0, hx1⟩
      have h0 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
      have h1 : x.val ≠ 1 := fun h => hx1 (Fin.ext h)
      simp [kernelVec, h0, h1]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hsub]
  by_cases hr0 : r.val = 0
  · have hr2 : r.val < 2 := by omega
    have hcos : Real.cos θ = 2 * (Real.cos (θ / 2)) ^ 2 - 1 := by
      have := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      exact this
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have := Real.sin_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      exact this
    simp only [blockDiagIdem, hr2, dite_true, Nat.zero_lt_two, Nat.one_lt_two, kernelVec,
      ↓reduceIte, one_ne_zero]
    have hrfin : (⟨r.val, hr2⟩ : Fin 2) = 0 := Fin.ext hr0
    rw [hrfin]
    change evalRealHom θ (mobiusIdem 0 0) * (-Real.sin (θ / 2)) +
      evalRealHom θ (mobiusIdem 0 1) * Real.cos (θ / 2) = 0
    simp only [mobiusIdem, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_mul, map_add, map_one, evalReal_halfA, evalReal_xGen, evalReal_yGen]
    rw [hcos, hsin]
    ring
  · by_cases hr1 : r.val = 1
    · have hr2 : r.val < 2 := by omega
      have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at this
        linarith [Real.sin_sq_add_cos_sq (θ / 2)]
      have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        have := Real.sin_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at this
        exact this
      simp only [blockDiagIdem, hr2, dite_true, Nat.zero_lt_two, Nat.one_lt_two, kernelVec,
        ↓reduceIte, one_ne_zero]
      have hrfin : (⟨r.val, hr2⟩ : Fin 2) = 1 := Fin.ext hr1
      rw [hrfin]
      change evalRealHom θ (mobiusIdem 1 0) * (-Real.sin (θ / 2)) +
        evalRealHom θ (mobiusIdem 1 1) * Real.cos (θ / 2) = 0
      simp only [mobiusIdem, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_mul, map_sub, map_one, evalReal_halfA, evalReal_xGen, evalReal_yGen]
      rw [hcos, hsin]
      ring
    · have hr2 : ¬ (r.val < 2) := by omega
      simp [blockDiagIdem, hr2]

private lemma mobius_symm (k : ℕ) (r m : Fin (2 + k)) :
    blockDiagIdem mobiusIdem (1 : Matrix (Fin k) (Fin k) RealCircleRing) r m =
      blockDiagIdem mobiusIdem (1 : Matrix (Fin k) (Fin k) RealCircleRing) m r := by
  unfold blockDiagIdem
  split_ifs with hr hm hm'
  · have hsym2 : ∀ a b : Fin 2, mobiusIdem a b = mobiusIdem b a := by
      intro a b; fin_cases a <;> fin_cases b <;> rfl
    exact hsym2 ⟨r.val, hr⟩ ⟨m.val, hm⟩
  · rfl
  · rfl
  · by_cases h : r.val - 2 = m.val - 2
    · have hfin : (⟨r.val - 2, by omega⟩ : Fin k) = ⟨m.val - 2, by omega⟩ := Fin.ext h
      rw [hfin]
    · have h1 : (⟨r.val - 2, by omega⟩ : Fin k) ≠ ⟨m.val - 2, by omega⟩ := fun heq => h (congrArg Fin.val heq)
      have h2 : (⟨m.val - 2, by omega⟩ : Fin k) ≠ ⟨r.val - 2, by omega⟩ := h1.symm
      simp [Matrix.one_apply_ne h1, Matrix.one_apply_ne h2]

private lemma part4 : ¬ SameK0Class mobiusIdem trivialRank1Idem := by
  rintro ⟨k, U, W, hUW, hWU⟩
  have hWU_one : W * U = (1 : Matrix (Fin (1 + k)) (Fin (1 + k)) RealCircleRing) := by
    rw [hWU]
    ext i j
    unfold blockDiagIdem trivialRank1Idem
    split_ifs with hi hj hj'
    · have hi0 : i.val = 0 := by omega
      have hj0 : j.val = 0 := by omega
      have hij : i = j := Fin.ext (by omega)
      subst hij
      simp
    · have : i ≠ j := fun h => hj (by rw [← h]; exact hi)
      simp [Matrix.one_apply_ne this]
    · have : i ≠ j := fun h => hi (by rw [h]; exact hj')
      simp [Matrix.one_apply_ne this]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val - 1, by omega⟩ : Fin k) ≠ ⟨j.val - 1, by omega⟩ := by
          intro h; apply hij; apply Fin.ext
          have := congrArg Fin.val h; dsimp at this; omega
        simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hne]
  set E_k : Matrix (Fin (2 + k)) (Fin (2 + k)) RealCircleRing :=
    blockDiagIdem mobiusIdem (1 : Matrix (Fin k) (Fin k) RealCircleRing)
  have hWE : W * E_k = W := by
    calc
      W * E_k = W * (U * W) := by rw [← hUW]
      _ = (W * U) * W := (Matrix.mul_assoc W U W).symm
      _ = (1 : Matrix (Fin (1 + k)) (Fin (1 + k)) RealCircleRing) * W := by rw [hWU_one]
      _ = W := Matrix.one_mul W
  have hEU : E_k * U = U := by
    calc
      E_k * U = (U * W) * U := by rw [← hUW]
      _ = U * (W * U) := Matrix.mul_assoc U W U
      _ = U * (1 : Matrix (Fin (1 + k)) (Fin (1 + k)) RealCircleRing) := by rw [hWU_one]
      _ = U := Matrix.mul_one U
  let M : ℝ → Matrix (Fin (2 + k)) (Fin (2 + k)) ℝ := fun θ i j =>
    if hj : j.val < 1 + k then evalRealHom θ (U i ⟨j.val, hj⟩)
    else kernelVec k θ i
  let N : ℝ → Matrix (Fin (2 + k)) (Fin (2 + k)) ℝ := fun θ i j =>
    if hi : i.val < 1 + k then evalRealHom θ (W ⟨i.val, hi⟩ j)
    else kernelVec k θ j
  have hNM : ∀ θ : ℝ, N θ * M θ = 1 := by
    intro θ
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i.val < 1 + k
    · by_cases hj : j.val < 1 + k
      · simp only [N, M, hi, hj, dite_true]
        have hsum : ∑ x : Fin (2 + k), evalRealHom θ (W ⟨i.val, hi⟩ x) * evalRealHom θ (U x ⟨j.val, hj⟩) =
            evalRealHom θ ((W * U) ⟨i.val, hi⟩ ⟨j.val, hj⟩) := by
          simp [Matrix.mul_apply, map_sum, map_mul]
        rw [hsum, hWU_one]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.val, hi⟩ : Fin (1 + k)) ≠ ⟨j.val, hj⟩ := fun h =>
            hij (Fin.ext (by have := congrArg Fin.val h; simpa using this))
          simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hne]
      · simp only [N, M, hi, hj, dite_true, dite_false]
        have hij : i ≠ j := fun h => hj (by rw [← h]; exact hi)
        rw [Matrix.one_apply_ne hij]
        have hW : ∀ x : Fin (2 + k), evalRealHom θ (W ⟨i.val, hi⟩ x) =
            ∑ r : Fin (2 + k), evalRealHom θ (W ⟨i.val, hi⟩ r) * evalRealHom θ (E_k r x) := by
          intro x
          have h1 := congrFun (congrFun hWE ⟨i.val, hi⟩) x
          rw [← h1]
          simp [Matrix.mul_apply, map_sum, map_mul]
        calc
          ∑ x : Fin (2 + k), evalRealHom θ (W ⟨i.val, hi⟩ x) * kernelVec k θ x
              = ∑ x : Fin (2 + k), (∑ r : Fin (2 + k), evalRealHom θ (W ⟨i.val, hi⟩ r) * evalRealHom θ (E_k r x)) * kernelVec k θ x := by
                congr 1; ext x; rw [hW x]
          _ = ∑ r : Fin (2 + k), evalRealHom θ (W ⟨i.val, hi⟩ r) * (∑ x : Fin (2 + k), evalRealHom θ (E_k r x) * kernelVec k θ x) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                exact Finset.sum_comm
          _ = 0 := by
                apply Finset.sum_eq_zero
                intro r _
                rw [mobius_mul_kernelVec k θ r, mul_zero]
    · by_cases hj : j.val < 1 + k
      · simp only [N, M, hi, hj, dite_false, dite_true]
        have hij : i ≠ j := fun h => hi (by rw [h]; exact hj)
        rw [Matrix.one_apply_ne hij]
        have hU : ∀ x : Fin (2 + k), evalRealHom θ (U x ⟨j.val, hj⟩) =
            ∑ r : Fin (2 + k), evalRealHom θ (E_k x r) * evalRealHom θ (U r ⟨j.val, hj⟩) := by
          intro x
          have h1 := congrFun (congrFun hEU x) ⟨j.val, hj⟩
          rw [← h1]
          simp [Matrix.mul_apply, map_sum, map_mul]
        calc
          ∑ x : Fin (2 + k), kernelVec k θ x * evalRealHom θ (U x ⟨j.val, hj⟩)
              = ∑ x : Fin (2 + k), kernelVec k θ x * (∑ r : Fin (2 + k), evalRealHom θ (E_k x r) * evalRealHom θ (U r ⟨j.val, hj⟩)) := by
                congr 1; ext x; rw [hU x]
          _ = ∑ r : Fin (2 + k), (∑ x : Fin (2 + k), evalRealHom θ (E_k r x) * kernelVec k θ x) * evalRealHom θ (U r ⟨j.val, hj⟩) := by
                simp_rw [Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                congr 1; ext r; congr 1; ext x
                have hsym : E_k r x = E_k x r := mobius_symm k r x
                rw [hsym]
                ring
          _ = 0 := by
                apply Finset.sum_eq_zero
                intro r _
                rw [mobius_mul_kernelVec k θ r, zero_mul]
      · simp only [N, M, hi, hj, dite_false]
        have hij : i = j := Fin.ext (by omega)
        subst hij
        rw [Matrix.one_apply_eq]
        exact kernelVec_sq_sum k θ
  have hdet_ne : ∀ θ : ℝ, (M θ).det ≠ 0 := by
    intro θ h0
    have h1 : (N θ * M θ).det = (1 : Matrix (Fin (2 + k)) (Fin (2 + k)) ℝ).det := by rw [hNM θ]
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hcont_entry : ∀ i j : Fin (2 + k), Continuous (fun θ => M θ i j) := by
    intro i j
    by_cases hj : j.val < 1 + k
    · simp only [M, hj, dite_true]
      exact evalRealHom_continuous (U i ⟨j.val, hj⟩)
    · simp only [M, hj, dite_false]
      unfold kernelVec
      split_ifs
      · exact (Real.continuous_sin.comp (continuous_id.div_const 2)).neg
      · exact Real.continuous_cos.comp (continuous_id.div_const 2)
      · exact continuous_const
  have hcont : Continuous (fun θ => (M θ).det) := by
    simp_rw [Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ => ?_
    exact (continuous_finsetProd _ fun i _ => hcont_entry (σ i) i).const_smul _
  let lastIdx : Fin (2 + k) := ⟨1 + k, by omega⟩
  have hM2pi : M (2 * Real.pi) =
      (M 0).updateCol lastIdx ((-1 : ℝ) • fun i => M 0 i lastIdx) := by
    ext i j
    by_cases hj : j.val < 1 + k
    · have hjne : j ≠ lastIdx := fun h => by
        have := congrArg Fin.val h; dsimp [lastIdx] at this; omega
      rw [Matrix.updateCol_ne hjne]
      simp only [M, hj, dite_true]
      exact evalRealHom_periodic (U i ⟨j.val, hj⟩)
    · have hjeq : j = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
      rw [hjeq, Matrix.updateCol_self]
      have hnot : ¬ (lastIdx.val < 1 + k) := by dsimp [lastIdx]; omega
      simp only [M, hnot, dite_false, Pi.smul_apply, smul_eq_mul, neg_one_mul]
      unfold kernelVec
      split_ifs
      · simp [show 2 * Real.pi / 2 = Real.pi by ring, Real.sin_pi]
      · simp [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi]
      · simp
  have hdet_neg : (M (2 * Real.pi)).det = -(M 0).det := by
    rw [hM2pi, Matrix.det_updateCol_smul]
    simp [Matrix.updateCol_eq_self]
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  rcases lt_or_gt_of_ne (hdet_ne 0) with hlt | hgt
  · have hmem : (0 : ℝ) ∈ Set.Icc ((M 0).det) ((M (2 * Real.pi)).det) := by
      rw [hdet_neg]; exact ⟨le_of_lt hlt, by linarith⟩
    rcases intermediate_value_Icc hpi hcont.continuousOn hmem with ⟨θ, _, hθ⟩
    exact hdet_ne θ hθ
  · have hmem : (0 : ℝ) ∈ Set.Icc ((M (2 * Real.pi)).det) ((M 0).det) := by
      rw [hdet_neg]; exact ⟨by linarith, le_of_lt hgt⟩
    rcases intermediate_value_Icc' hpi hcont.continuousOn hmem with ⟨θ, _, hθ⟩
    exact hdet_ne θ hθ

theorem OMA.solution : type_of% @OMA.S_mo_506951.main :=
  ⟨part1, part2, part3, part4⟩
