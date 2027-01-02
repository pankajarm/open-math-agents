import OMAStatements.S_mo_454332_c2

open OMA.S_mo_454332_c2
open MvPolynomial Finset Filter Topology
open scoped Cardinal
noncomputable section
namespace DominantInterpolation
variable {n q : ℕ}

open Cardinal in
private lemma embed (K : Type) [Field K] [CharZero K] (hk : #K ≤ ℵ₀) :
    Nonempty (K →+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℤ ℂ
  have hu : ℵ₀ < #ℂ := (aleph0_lt_mk (α := ℝ)).trans_le
    ((le_def ℝ ℂ).mpr ⟨⟨Complex.ofReal, Complex.ofReal_injective⟩⟩)
  have eq := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht mk_int.le hu
  have hst : #s ≤ #t := by
    rw [← eq]
    exact (mk_subtype_le _).trans (hk.trans hu.le)
  obtain ⟨e⟩ := (le_def _ _).mp hst
  let A := Algebra.adjoin ℤ (Set.range (Subtype.val : s → K))
  let f := (aeval (R := ℤ) ((Subtype.val : t → ℂ) ∘ e)).toRingHom.comp
    hs.1.aevalEquiv.symm.toRingEquiv.toRingHom
  have hf : Function.Injective f := by
    intro x y hxy
    apply hs.1.aevalEquiv.symm.injective
    exact (algebraicIndependent_iff_injective_aeval.mp (ht.1.comp e e.injective)) hxy
  let : Algebra A ℂ := f.toAlgebra
  let : Module.IsTorsionFree A ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  let : Algebra.IsAlgebraic A K := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : K →ₐ[A] ℂ).toRingHom⟩

open Cardinal in
private lemma coefficientField {K : Type} [Field K] [CharZero K]
    (P : Fin q → MvPolynomial (Fin n) K) :
    ∃ (F : Subfield K) (Q : Fin q → MvPolynomial (Fin n) F),
      (∀ i, MvPolynomial.map F.subtype (Q i) = P i) ∧ Nonempty (F →+* ℂ) := by
  classical
  let S := univ.biUnion (fun i => (P i).support.image (fun m => coeff m (P i)))
  let F := Subfield.closure (S : Set K)
  have hF : #F ≤ ℵ₀ := (Subfield.cardinalMk_closure_le_max _).trans
    (max_le (lt_aleph0_of_finite _).le le_rfl)
  have hmem (i : Fin q) (m : Fin n →₀ ℕ) : coeff m (P i) ∈ F := by
    by_cases h : coeff m (P i) = 0
    · rw [h]
      exact F.zero_mem
    refine Subfield.subset_closure (show coeff m (P i) ∈ S from ?_)
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨m, mem_support_iff.mpr h, rfl⟩⟩
  let Q (i : Fin q) :=
    ∑ m ∈ (P i).support, monomial m (⟨coeff m (P i), hmem i m⟩ : F)
  refine ⟨F, Q, ?_, embed F hF⟩
  intro i
  simp only [Q, map_sum, map_monomial]
  exact (as_sum (P i)).symm

variable {ι : Type}

/-- The squared modulus on the grid x + a y is itself a polynomial in x,y
when both grid parameters are real. -/
private def modulusPoly (a : ℂ) (Q : MvPolynomial ι ℂ) : MvPolynomial (ι ⊕ ι) ℂ :=
  aeval (fun i => X (Sum.inl i) + C a * X (Sum.inr i)) Q *
  aeval (fun i => X (Sum.inl i) + C (starRingEnd ℂ a) * X (Sum.inr i))
    (MvPolynomial.map (starRingEnd ℂ) Q)

private lemma eval_modulus (a : ℂ) (Q : MvPolynomial ι ℂ) (t : ι ⊕ ι → ℂ) :
    eval t (modulusPoly a Q) =
    eval (fun i => t (.inl i) + a * t (.inr i)) Q *
    eval (fun i => t (.inl i) + starRingEnd ℂ a * t (.inr i))
      (MvPolynomial.map (starRingEnd ℂ) Q) := by
  rw [← aeval_eq_eval, modulusPoly, map_mul, comp_aeval_apply, comp_aeval_apply]
  simp only [map_add, map_mul, aeval_C, aeval_X, aeval_eq_eval]
  rfl

/-- If a is nonreal, the two factors can be evaluated independently. -/
private lemma split_eval (a : ℂ) (ha : starRingEnd ℂ a ≠ a) (z b : ι → ℂ) :
    ∃ t : ι ⊕ ι → ℂ, ∀ Q : MvPolynomial ι ℂ,
      eval t (modulusPoly a Q) = eval z Q * starRingEnd ℂ (eval b Q) := by
  let w := starRingEnd ℂ ∘ b
  let y := fun i => (w i - z i) / (starRingEnd ℂ a - a)
  let t : ι ⊕ ι → ℂ := Sum.elim (fun i => z i - a * y i) y
  have hz : (fun i => t (.inl i) + a * t (.inr i)) = z := by
    funext i
    exact sub_add_cancel _ _
  have hw : (fun i => t (.inl i) + starRingEnd ℂ a * t (.inr i)) = w := by
    funext i
    change z i - a * y i + starRingEnd ℂ a * y i = w i
    rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_mul]
    exact (congrArg (z i + ·) (mul_div_cancel₀ _ (sub_ne_zero.mpr ha))).trans
      (add_sub_cancel _ _)
  refine ⟨t, fun Q => ?_⟩
  rw [eval_modulus, hz, hw, map_eval]

/-- A finite family of nonzero, pairwise distinct polynomials can be separated
already at a single point with natural number coordinates. -/
private lemma separate_grid {κ : Type} [Fintype κ] (B : κ → MvPolynomial ι ℂ)
    (hn : ∀ i, B i ≠ 0) (hi : Function.Injective B) :
    ∃ t : ι → ℕ, (∀ i, eval (fun j => (t j : ℂ)) (B i) ≠ 0) ∧
      Function.Injective (fun i => eval (fun j => (t j : ℂ)) (B i)) := by
  classical
  let Z := ∏ i, B i * ∏ j ∈ univ.erase i, (B i - B j)
  have hnZ : Z ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hn i) ?_
    refine prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
    exact fun h => (mem_erase.mp hj).1 (hi h).symm
  have hx : ∃ t : ι → ℕ, eval (fun j => (t j : ℂ)) Z ≠ 0 := by
    by_contra! h
    apply hnZ
    apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℂ))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
    intro x hx
    have hx' (i : ι) : ∃ k : ℕ, (k : ℂ) = x i := hx i (Set.mem_univ i)
    choose u hu using hx'
    rw [map_zero, ← funext hu]
    exact h u
  obtain ⟨t, htZ⟩ := hx
  simp only [Z, map_prod, map_mul, map_sub, prod_ne_zero_iff, mul_ne_zero_iff] at htZ
  refine ⟨t, fun i => (htZ i (mem_univ i)).1, ?_⟩
  intro i j he
  by_contra hij
  exact (htZ i (mem_univ i)).2 j (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)
    (sub_eq_zero.mpr he)

/-- A common nonzero base value rules out constant phases. In a real subfield
one uses ordinary squares. In the nonreal case one freezes the conjugate
factor at the common base value. -/
private lemma modulus_grid {κ F : Type} [Field F] (f : F →+* ℂ)
    (A : κ → MvPolynomial ι ℂ) (hi : Function.Injective A) (b : ι → ℂ) (d : ℂ)
    (hd : d ≠ 0) (hb : ∀ i, eval b (A i) = d)
    (hr : (∀ x, starRingEnd ℂ (f x) = f x) →
      ∀ i, MvPolynomial.map (starRingEnd ℂ) (A i) = A i) :
    ∃ a : F, (∀ i, modulusPoly (f a) (A i) ≠ 0) ∧
      Function.Injective (fun i => modulusPoly (f a) (A i)) := by
  by_cases hreal : ∀ x, starRingEnd ℂ (f x) = f x
  · have hs (i : κ) (z : ι → ℂ) :
        eval (Sum.elim z (fun _ => 0)) (modulusPoly (f 0) (A i)) =
        eval z (A i ^ 2) := by
      simp [eval_modulus, hr hreal, pow_two]
    refine ⟨0, ?_, ?_⟩
    · intro i h
      have hh := hs i b
      rw [h, map_zero, map_pow, hb] at hh
      exact pow_ne_zero 2 hd hh.symm
    · intro i j he
      dsimp only at he
      have hsq : A i ^ 2 = A j ^ 2 := by
        apply MvPolynomial.funext
        intro z
        rw [← hs, ← hs, he]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact hi h
      · have hh := hb i
        rw [h, map_neg, hb] at hh
        exact False.elim (hd (neg_eq_self.mp hh))
  · push Not at hreal
    obtain ⟨a, ha⟩ := hreal
    have hc : starRingEnd ℂ d ≠ 0 := by simpa using hd
    refine ⟨a, ?_, ?_⟩
    · intro i hz
      obtain ⟨t, ht⟩ := split_eval (f a) ha b b
      have h := ht (A i)
      rw [hz, map_zero, hb] at h
      exact mul_ne_zero hd hc h.symm
    · intro i j he
      dsimp only at he
      apply hi
      apply MvPolynomial.funext
      intro z
      obtain ⟨t, ht⟩ := split_eval (f a) ha z b
      have h := congrArg (eval t) he
      rw [ht, ht, hb, hb] at h
      exact mul_right_cancel₀ hc h

private lemma separate_norm {κ F : Type} [Field F] [Fintype κ] (f : F →+* ℂ)
    (A : κ → MvPolynomial ι F) (hi : Function.Injective A) (b : ι → F) (d : F)
    (hd : d ≠ 0) (hb : ∀ i, eval b (A i) = d) :
    ∃ z : ι → F, (∀ i, f (eval z (A i)) ≠ 0) ∧
      Function.Injective (fun i => ‖f (eval z (A i))‖) := by
  let B := fun i => MvPolynomial.map f (A i)
  have hiB : Function.Injective B := (MvPolynomial.map_injective f f.injective).comp hi
  have hbB (i : κ) : eval (f ∘ b) (B i) = f d := by
    rw [← hb i, map_eval]
  have hr (h : ∀ x, starRingEnd ℂ (f x) = f x) (i : κ) :
      MvPolynomial.map (starRingEnd ℂ) (B i) = B i := by
    have hf : (starRingEnd ℂ).comp f = f := RingHom.ext h
    unfold B
    rw [MvPolynomial.map_map, hf]
  have hdB : f d ≠ 0 := fun h => hd (f.injective (h.trans (map_zero _).symm))
  obtain ⟨a, hn, hinj⟩ := modulus_grid f B hiB _ _ hdB hbB hr
  obtain ⟨t, ht, ht'⟩ := separate_grid _ hn hinj
  let z := fun i => (t (.inl i) : F) + a * (t (.inr i) : F)
  have h1 : (fun i => (t (.inl i) : ℂ) + f a * (t (.inr i) : ℂ)) = f ∘ z := by
    funext i
    simp [z]
  have h2 : (fun i => (t (.inl i) : ℂ) + starRingEnd ℂ (f a) * (t (.inr i) : ℂ)) =
      starRingEnd ℂ ∘ (f ∘ z) := by
    funext i
    simp [z]
  have e (i : κ) : eval (fun j => (t j : ℂ)) (modulusPoly (f a) (B i)) =
      ((‖f (eval z (A i))‖ ^ 2 : ℝ) : ℂ) := by
    rw [eval_modulus, h1, h2, ← map_eval (starRingEnd ℂ), map_eval f]
    exact (Complex.mul_conj _).trans (congrArg Complex.ofReal (Complex.normSq_eq_norm_sq _))
  refine ⟨z, ?_, ?_⟩
  · intro i h
    apply ht i
    simp [e, h]
  · intro i j h
    apply ht'
    exact (e i).trans ((congrArg (fun r : ℝ => ((r ^ 2 : ℝ) : ℂ)) h).trans (e j).symm)

variable {K : Type} [Field K] [CharZero K]

/-- A different block of n variables for each column of the determinant. -/
private def block (P : Fin q → MvPolynomial (Fin n) K) (σ : Equiv.Perm (Fin q)) :
    MvPolynomial (Fin q × Fin n) K :=
  ∏ j, rename (fun i => (j, i)) (P (σ j))

omit [CharZero K] in
private lemma eval_block (P : Fin q → MvPolynomial (Fin n) K) (σ : Equiv.Perm (Fin q))
    (z : Fin q × Fin n → K) :
    eval z (block P σ) = ∏ j, eval (fun i => z (j, i)) (P (σ j)) := by
  simp only [block, map_prod, eval_rename, Function.comp_def]

/-- Fixing all but block k recovers P_(σ k) up to a nonzero scalar. -/
private lemma injective_block (P : Fin q → MvPolynomial (Fin n) K)
    (hp : ∀ i j, i ≠ j → ∀ c : K, P i ≠ c • P j)
    (u : Fin n → K) (hu : ∀ i, eval u (P i) ≠ 0) :
    Function.Injective (block P) := by
  intro σ τ he
  apply Equiv.Perm.ext
  intro k
  let D := fun ρ : Equiv.Perm (Fin q) => ∏ j ∈ univ.erase k, eval u (P (ρ j))
  have hd : D σ ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => hu (σ j))
  by_contra hne
  apply hp (σ k) (τ k) hne (D τ / D σ)
  apply MvPolynomial.funext
  intro v
  let z : Fin q × Fin n → K := fun ji => if ji.1 = k then v ji.2 else u ji.2
  have hev (ρ : Equiv.Perm (Fin q)) :
      eval z (block P ρ) = D ρ * eval v (P (ρ k)) := by
    rw [eval_block, ← prod_erase_mul univ _ (mem_univ k)]
    congr 1
    · refine prod_congr rfl ?_
      intro j hj
      simp [z, (mem_erase.mp hj).1]
    · simp [z]
  apply mul_left_cancel₀ hd
  rw [smul_eq_C_mul, map_mul, eval_C, ← mul_assoc, mul_div_cancel₀ _ hd, ← hev, ← hev, he]

private lemma nodes (f : K →+* ℂ) (P : Fin q → MvPolynomial (Fin n) K)
    (hn : ∀ i, P i ≠ 0) (hp : ∀ i j, i ≠ j → ∀ c : K, P i ≠ c • P j) :
    ∃ x : Fin q → Fin n → K,
      (∀ σ : Equiv.Perm (Fin q), f (∏ j, eval (x j) (P (σ j))) ≠ 0) ∧
      Function.Injective (fun σ : Equiv.Perm (Fin q) => ‖f (∏ j, eval (x j) (P (σ j)))‖) := by
  have hprod : (∏ i, P i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hn i
  have hu : ∃ u, eval u (∏ i, P i) ≠ 0 := by
    by_contra! h
    exact hprod (MvPolynomial.funext (fun u => (h u).trans (map_zero _).symm))
  obtain ⟨u, hd⟩ := hu
  rw [map_prod] at hd
  have hnu : ∀ i, eval u (P i) ≠ 0 := fun i => prod_ne_zero_iff.mp hd i (mem_univ i)
  have hb (σ : Equiv.Perm (Fin q)) :
      eval (fun ji => u ji.2) (block P σ) = ∏ j, eval u (P j) := by
    rw [eval_block]
    exact Equiv.prod_comp σ (fun j => eval u (P j))
  obtain ⟨z, hz, hi⟩ := separate_norm f _ (injective_block P hp u hnu) _ _ hd hb
  exact ⟨fun j i => z (j, i), by simpa only [eval_block] using hz,
    by simpa only [eval_block] using hi⟩

/-- After dividing through by the largest base to the m-th power, only one
summand has a nonzero limit. -/
private lemma dominant [Fintype ι] [Nonempty ι] (a b : ι → ℂ) (ha : ∀ i, a i ≠ 0)
    (hi : Function.Injective (fun i => ‖a i‖)) (hb : ∀ i, b i ≠ 0) :
    ∀ᶠ m : ℕ in atTop, (∑ i, b i * (a i) ^ m) ≠ 0 := by
  classical
  obtain ⟨r, _, hr⟩ := exists_max_image univ (fun i => ‖a i‖) univ_nonempty
  have h : Tendsto (fun m : ℕ => ∑ i, b i * (a i / a r) ^ m) atTop
      (𝓝 (∑ i, if i = r then b r else 0)) := by
    apply tendsto_finsetSum (f := fun i m => b i * (a i / a r) ^ m)
      (a := fun i => if i = r then b r else 0)
    intro i _
    by_cases hri : i = r
    · subst i
      simp [ha r]
    · have hlt : ‖a i / a r‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr (ha r))]
        exact lt_of_le_of_ne (hr i (mem_univ i)) (fun he => hri (hi he))
      simpa [hri] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).const_mul (b i)
  have hn := h.eventually_ne (b₂ := 0) (by simpa using hb r)
  filter_upwards [hn] with m hm
  intro hz
  apply hm
  simp only [div_pow]
  simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul, hz, zero_mul]

private def mat (P : Fin q → MvPolynomial (Fin n) K) (x : Fin q → Fin n → K)
    (m : ℕ) : Matrix (Fin q) (Fin q) K :=
  Matrix.of (fun i j => eval (x j) (P i) ^ m)

/-- First work inside a coefficient field embedded in the complex numbers.
The embedding is used only to certify that a determinant is nonzero. -/
private lemma good_mat_emb (f : K →+* ℂ) (P : Fin q → MvPolynomial (Fin n) K)
    (hn : ∀ i, P i ≠ 0) (hp : ∀ i j, i ≠ j → ∀ c : K, P i ≠ c • P j) :
    ∃ x : Fin q → Fin n → K, ∀ᶠ m : ℕ in atTop, (mat P x m).det ≠ 0 := by
  obtain ⟨x, hx, hi⟩ := nodes f P hn hp
  let b := fun σ : Equiv.Perm (Fin q) => ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hb : ∀ σ, b σ ≠ 0 := fun σ => Int.cast_ne_zero.mpr (Units.ne_zero _)
  refine ⟨x, ?_⟩
  filter_upwards [dominant _ b hx hi hb] with m hm
  intro hz
  have he := congrArg f hz
  simp only [mat, Matrix.det_apply', Matrix.of_apply, prod_pow, map_sum, map_mul,
    map_intCast, map_pow, map_zero] at he
  exact hm he

/-- Choose all nodes in the field generated by the coefficients, then view
them in K. Determinant nonvanishing is preserved by the inclusion. -/
private lemma good_mat (P : Fin q → MvPolynomial (Fin n) K)
    (hn : ∀ i, P i ≠ 0) (hp : ∀ i j, i ≠ j → ∀ c : K, P i ≠ c • P j) :
    ∃ x : Fin q → Fin n → K, ∀ᶠ m : ℕ in atTop, (mat P x m).det ≠ 0 := by
  obtain ⟨F, Q, hQ, ⟨f⟩⟩ := coefficientField P
  have hnQ (i : Fin q) : Q i ≠ 0 := by
    intro hz
    apply hn i
    rw [← hQ, hz, map_zero]
  have hpQ (i j : Fin q) (hij : i ≠ j) (c : F) : Q i ≠ c • Q j := by
    intro he
    apply hp i j hij (F.subtype c)
    rw [← hQ, he, smul_eq_C_mul, map_mul, MvPolynomial.map_C, hQ, smul_eq_C_mul]
  obtain ⟨x, hx⟩ := good_mat_emb f Q hnQ hpQ
  refine ⟨fun j => F.subtype ∘ x j, ?_⟩
  filter_upwards [hx] with m hm
  have e : F.subtype.mapMatrix (mat Q x m) = mat P (fun j => F.subtype ∘ x j) m := by
    ext i j
    change F.subtype (eval (x j) (Q i) ^ m) =
      eval (F.subtype ∘ x j) (P i) ^ m
    rw [map_pow, map_eval, hQ]
  intro hz
  apply hm
  apply F.subtype.injective
  rw [RingHom.map_det, e, hz, map_zero]

omit [CharZero K] in
private lemma sample_phi {p : ℕ} (P : Fin q → MvPolynomial (Fin n) K)
    (hP : ∀ i, (P i).IsHomogeneous p) (x : Fin q → Fin n → K)
    (m : ℕ) (c : Fin q → K) :
    phi P hP m (sample (p * m) x c) = (mat P x m).mulVec c := by
  funext i
  simp only [phi, sample, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply,
    aeval_eq_eval, map_pow, mat, Matrix.mulVec, Matrix.of_apply, dotProduct, mul_comm]

end DominantInterpolation
open DominantInterpolation

theorem OMA.solution : type_of% @OMA.S_mo_454332_c2.main := by
  intro K _ _ n q p _ P hP hn hp
  obtain ⟨x, hx⟩ := good_mat P hn hp
  obtain ⟨M, hM⟩ := eventually_atTop.mp hx
  refine ⟨x, M, fun m hm => ?_⟩
  let A := mat P x m
  have hA : IsUnit A.det := IsUnit.mk0 _ (hM m hm)
  have hy (y : Fin q → K) : phi P hP m (sample (p * m) x (A⁻¹.mulVec y)) = y := by
    rw [sample_phi, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  refine ⟨fun y => ⟨_, hy y⟩, fun y => ⟨_, hy y, ?_⟩⟩
  intro c hc
  rw [sample_phi] at hc
  rw [← hc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
end
