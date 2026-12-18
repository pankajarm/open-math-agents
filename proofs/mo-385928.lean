import OMAStatements.S_mo_385928

namespace OMA.Mo385928

open scoped TensorProduct

abbrev A := DualNumber ℚ
abbrev K := DualNumber ℚ

noncomputable abbrev I_B : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1}

abbrev B := MvPolynomial (Fin 2) ℚ ⧸ I_B

noncomputable abbrev mkB : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] B :=
  Ideal.Quotient.mkₐ ℚ I_B

noncomputable abbrev a : B := mkB (MvPolynomial.X 0)
noncomputable abbrev b : B := mkB (MvPolynomial.X 1)

lemma a_sq : a ^ 2 = 0 := by
  change Ideal.Quotient.mk I_B (MvPolynomial.X 0 ^ 2) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))

lemma a_mul_b : a * b = 0 := by
  change Ideal.Quotient.mk I_B (MvPolynomial.X 0 * MvPolynomial.X 1) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-! ### FinitePresentation of DualNumber ℚ and Free/Finite of DualNumber ℚ -/

noncomputable def dualEquivQuot :
    A ≃ₐ[ℚ] Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2} :=
  AlgEquiv.ofAlgHom
    (DualNumber.lift ⟨(Algebra.ofId ℚ _, Ideal.Quotient.mk _ Polynomial.X),
      ⟨by
        change Ideal.Quotient.mk _ (Polynomial.X * Polynomial.X) = 0
        rw [← sq]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),
       fun _ => Commute.all _ _⟩⟩)
    (Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2})
      (Polynomial.aeval (DualNumber.eps : A))
      (fun p hp => by
        rw [Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp
        simp [sq]))
    (by
      apply Ideal.Quotient.algHom_ext
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.liftₐ_apply]
      change (DualNumber.lift _) (Polynomial.aeval (DualNumber.eps : A) Polynomial.X) = _
      simp)
    (by
      apply DualNumber.algHom_ext
      simp only [AlgHom.comp_apply, AlgHom.id_apply, DualNumber.lift_apply_eps,
        Ideal.Quotient.liftₐ_apply]
      change Polynomial.aeval (DualNumber.eps : A) Polynomial.X = DualNumber.eps
      simp)

instance : Algebra.FinitePresentation ℚ A := by
  have hfp : Algebra.FinitePresentation ℚ
      (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}) := by
    refine Algebra.FinitePresentation.of_surjective
      (f := Ideal.Quotient.mkₐ ℚ (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2}))
      (Ideal.Quotient.mkₐ_surjective ℚ _) ?_
    have hker : RingHom.ker
        (Ideal.Quotient.mkₐ ℚ (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2})).toRingHom =
        Ideal.span {(Polynomial.X : Polynomial ℚ) ^ 2} := Ideal.mk_ker
    rw [hker]
    exact Submodule.fg_span_singleton _
  exact Algebra.FinitePresentation.equiv dualEquivQuot.symm

noncomputable def dualLinearEquiv : K ≃ₗ[ℚ] ℚ × ℚ :=
  { toFun := fun x => (x.fst, x.snd)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun p => TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
    left_inv := fun x => by
      ext <;> simp
    right_inv := fun p => by
      ext <;> simp }

instance : Module.Free ℚ K := Module.Free.of_equiv dualLinearEquiv.symm
instance : Module.Finite ℚ K := Module.Finite.equiv dualLinearEquiv.symm

/-! ### Universal map ι and Represents -/

noncomputable def u_elem : B ⊗[ℚ] K :=
  a ⊗ₜ[ℚ] (1 : K) + b ⊗ₜ[ℚ] (DualNumber.eps : K)

lemma u_elem_mul_self : u_elem * u_elem = 0 := by
  let : Semiring (B ⊗[ℚ] K) := Algebra.TensorProduct.instSemiring
  simp only [u_elem, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, DualNumber.eps_mul_eps, TensorProduct.tmul_zero, add_zero]
  rw [← sq, a_sq, a_mul_b, mul_comm b a, a_mul_b]
  simp

noncomputable def ι : A →ₐ[ℚ] B ⊗[ℚ] K :=
  DualNumber.lift ⟨(Algebra.ofId ℚ (B ⊗[ℚ] K), u_elem),
    ⟨u_elem_mul_self, fun x => (Algebra.commutes x u_elem).symm⟩⟩

lemma ι_eps : ι DualNumber.eps = u_elem := by
  simp [ι]

noncomputable def tensorDualEquiv (R : Type) [CommRing R] [Algebra ℚ R] :
    R ⊗[ℚ] K ≃ₐ[R] DualNumber R :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (Algebra.ofId R (DualNumber R))
      (DualNumber.lift ⟨(Algebra.ofId ℚ (DualNumber R), (DualNumber.eps : DualNumber R)),
        ⟨DualNumber.eps_mul_eps, fun x => (Algebra.commutes x _).symm⟩⟩)
      (fun _ _ => Commute.all _ _))
    (DualNumber.lift ⟨(Algebra.ofId R (R ⊗[ℚ] K), (1 : R) ⊗ₜ[ℚ] (DualNumber.eps : K)),
      ⟨by simp, fun x => (Algebra.commutes x _).symm⟩⟩)
    (by
      apply DualNumber.algHom_ext
      simp)
    (by
      apply Algebra.TensorProduct.ext'
      intro r k
      have hk : k = algebraMap ℚ K k.fst + algebraMap ℚ K k.snd * DualNumber.eps := by
        ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
      rw [hk]
      simp [TensorProduct.tmul_add, Algebra.algebraMap_eq_smul_one,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', map_add, AlgHom.map_smul_of_tower,
        Algebra.TensorProduct.one_def])

lemma represents_ι : OMA.S_mo_385928.Represents ℚ A K B ι := by
  intro R _ _
  constructor
  · -- Injective
    intro f g hfg
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    have h1 := congr_arg (fun φ => tensorDualEquiv R (φ DualNumber.eps)) hfg
    simp only [AlgHom.comp_apply, ι_eps, u_elem, map_add, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, map_one, tensorDualEquiv] at h1
    fin_cases i
    · have hf := congr_arg TrivSqZeroExt.fst h1
      simpa [a, TrivSqZeroExt.algebraMap_eq_inl] using hf
    · have hs := congr_arg TrivSqZeroExt.snd h1
      simpa [b, TrivSqZeroExt.algebraMap_eq_inl] using hs
  · -- Surjective
    intro ψ
    let z : DualNumber R := tensorDualEquiv R (ψ DualNumber.eps)
    have hz : z * z = 0 := by
      rw [← map_mul, ← map_mul, DualNumber.eps_mul_eps, map_zero, map_zero]
    have hx2 : z.fst ^ 2 = 0 := by
      have := congr_arg TrivSqZeroExt.fst hz
      simpa [sq] using this
    have hxy : z.fst * z.snd = 0 := by
      have h2 := congr_arg TrivSqZeroExt.snd hz
      simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_zero, smul_eq_mul] at h2
      have h2' : (2 : ℚ) • (z.fst * z.snd) = 0 := by
        rw [two_smul]
        simpa [mul_comm] using h2
      have h2'' : algebraMap ℚ R 2 * (z.fst * z.snd) = 0 := by
        rwa [Algebra.smul_def] at h2'
      have hinv : algebraMap ℚ R (2⁻¹ : ℚ) * (algebraMap ℚ R 2 * (z.fst * z.snd)) = 0 := by
        rw [h2'', mul_zero]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), map_one, one_mul] at hinv
      exact hinv
    let f0 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] R := MvPolynomial.aeval ![z.fst, z.snd]
    have hf0_ker : ∀ p ∈ I_B, f0 p = 0 := by
      have hle : I_B ≤ RingHom.ker f0.toRingHom := by
        rw [Ideal.span_le]
        rintro p (rfl | rfl)
        · simp [RingHom.mem_ker, f0, hx2]
        · simp [RingHom.mem_ker, f0, hxy]
      exact fun p hp => hle hp
    let f : B →ₐ[ℚ] R := Ideal.Quotient.liftₐ I_B f0 hf0_ker
    refine ⟨f, ?_⟩
    apply DualNumber.algHom_ext
    apply (tensorDualEquiv R).injective
    simp only [AlgHom.comp_apply, ι_eps, u_elem, map_add, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, map_one]
    have hfa : f a = z.fst := by
      change f0 (MvPolynomial.X 0) = z.fst
      simp [f0]
    have hfb : f b = z.snd := by
      change f0 (MvPolynomial.X 1) = z.snd
      simp [f0]
    rw [hfa, hfb]
    ext <;> simp [tensorDualEquiv, z, TrivSqZeroExt.algebraMap_eq_inl]

/-! ### Coefficient functionals on B -/

lemma coeff_vanish_on_IB (d : Fin 2 →₀ ℕ) (hd : d 0 = 0 ∨ (d 0 = 1 ∧ d 1 = 0))
    {p : MvPolynomial (Fin 2) ℚ} (hp : p ∈ I_B) : MvPolynomial.coeff d p = 0 := by
  rw [Ideal.mem_span_pair] at hp
  obtain ⟨u, v, rfl⟩ := hp
  rw [MvPolynomial.coeff_add]
  have hu : MvPolynomial.coeff d (u * MvPolynomial.X 0 ^ 2) = 0 := by
    rw [mul_comm, sq, mul_assoc, MvPolynomial.coeff_X_mul']
    split_ifs with h1
    · rw [MvPolynomial.coeff_X_mul']
      split_ifs with h2
      · exfalso
        have h1' : 0 < d 0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h1)
        have h2' : 0 < (d - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h2)
        simp at h2'
        omega
      · rfl
    · rfl
  have hv : MvPolynomial.coeff d (v * (MvPolynomial.X 0 * MvPolynomial.X 1)) = 0 := by
    rw [mul_comm, mul_assoc, MvPolynomial.coeff_X_mul']
    split_ifs with h1
    · rw [MvPolynomial.coeff_X_mul']
      split_ifs with h2
      · exfalso
        have h1' : 0 < d 0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h1)
        have h2' : 0 < (d - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h2)
        simp at h2'
        omega
      · rfl
    · rfl
  rw [hu, hv, add_zero]

noncomputable def coeffB (d : Fin 2 →₀ ℕ) (hd : d 0 = 0 ∨ (d 0 = 1 ∧ d 1 = 0)) : B →ₗ[ℚ] ℚ :=
  Submodule.liftQ (I_B.restrictScalars ℚ) (MvPolynomial.lcoeff ℚ d)
    (fun _ hp => LinearMap.mem_ker.mpr (coeff_vanish_on_IB d hd hp))

noncomputable abbrev c1 : B →ₗ[ℚ] ℚ := coeffB 0 (Or.inl rfl)
noncomputable abbrev ca : B →ₗ[ℚ] ℚ := coeffB (Finsupp.single 0 1) (Or.inr ⟨by simp, by simp⟩)
noncomputable abbrev cb : B →ₗ[ℚ] ℚ := coeffB (Finsupp.single 1 1) (Or.inl (by simp))

lemma ca_mul_a (x : B) : ca (a * x) = c1 x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change MvPolynomial.coeff (Finsupp.single 0 1) (MvPolynomial.X 0 * p) = MvPolynomial.coeff 0 p
  rw [← add_zero (Finsupp.single (0 : Fin 2) 1), MvPolynomial.coeff_X_mul]

lemma cb_mul_a (x : B) : cb (a * x) = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change MvPolynomial.coeff (Finsupp.single 1 1) (MvPolynomial.X 0 * p) = 0
  rw [MvPolynomial.coeff_X_mul']
  split_ifs with h
  · exfalso; simp at h
  · rfl

lemma ca_mul_b (x : B) : ca (b * x) = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change MvPolynomial.coeff (Finsupp.single 0 1) (MvPolynomial.X 1 * p) = 0
  rw [MvPolynomial.coeff_X_mul']
  split_ifs with h
  · exfalso; simp at h
  · rfl

lemma cb_mul_b (x : B) : cb (b * x) = c1 x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change MvPolynomial.coeff (Finsupp.single 1 1) (MvPolynomial.X 1 * p) = MvPolynomial.coeff 0 p
  rw [← add_zero (Finsupp.single (1 : Fin 2) 1), MvPolynomial.coeff_X_mul]

lemma a_mul_eq_zero_of_c1_eq_zero {x : B} (hx : c1 x = 0) : a * x = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hp0 : MvPolynomial.coeff 0 p = 0 := hx
  change Ideal.Quotient.mk I_B (MvPolynomial.X 0 * p) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have hp_mem : p ∈ Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1} := by
    have hker : RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ)) =
        Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1} := by
      ext q
      simp only [RingHom.mem_ker]
      constructor
      · intro hq
        have hq0 : MvPolynomial.coeff 0 q = 0 := by
          rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]; exact hq
        rw [q.as_sum]
        refine Ideal.sum_mem _ fun d hd => ?_
        have hd0 : d ≠ 0 := fun h => by
          rw [h] at hd
          exact MvPolynomial.mem_support_iff.mp hd hq0
        have hex : ∃ i : Fin 2, 0 < d i := by
          by_contra h
          push Not at h
          apply hd0
          ext i
          exact Nat.eq_zero_of_le_zero (h i)
        obtain ⟨i, hi⟩ := hex
        have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d q) =
            MvPolynomial.monomial (d - Finsupp.single i 1) (MvPolynomial.coeff d q) * MvPolynomial.X i := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
          congr 2
          apply Finsupp.ext
          intro j
          by_cases hji : j = i
          · subst hji; simp; omega
          · simp [hji]
        rw [hmon]
        refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
        fin_cases i <;> simp
      · intro hq
        have hle : Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1} ≤
            RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ)) := by
          rw [Ideal.span_le]
          rintro r (rfl | rfl) <;> simp [RingHom.mem_ker]
        exact hle hq
    rw [← hker, RingHom.mem_ker, MvPolynomial.eval_zero]
    exact hp0
  rw [Ideal.mem_span_pair] at hp_mem
  obtain ⟨u, v, rfl⟩ := hp_mem
  have hEq : MvPolynomial.X 0 * (u * MvPolynomial.X 0 + v * MvPolynomial.X 1) =
      u * MvPolynomial.X 0 ^ 2 + v * (MvPolynomial.X 0 * MvPolynomial.X 1) := by ring
  rw [hEq]
  exact Ideal.add_mem _
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-! ### Part 1: a annihilates Module.Dual B (Ω[B⁄ℚ]) -/

lemma a_smul_dual_eq_zero (φ : Module.Dual B (Ω[B⁄ℚ])) : a • φ = 0 := by
  let D : Derivation ℚ B B := KaehlerDifferential.linearMapEquivDerivation ℚ B φ
  have hDa : a * D a = 0 := by
    have h0 : D (a ^ 2) = 0 := by rw [a_sq, map_zero]
    rw [sq, D.leibniz, smul_eq_mul] at h0
    have h2' : algebraMap ℚ B 2 * (a * D a) = 0 := by
      rw [map_ofNat, two_mul]; exact h0
    have hinv : algebraMap ℚ B (2⁻¹ : ℚ) * (algebraMap ℚ B 2 * (a * D a)) = 0 := by
      rw [h2', mul_zero]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), map_one, one_mul] at hinv
    exact hinv
  have hDb : a * D b = 0 := by
    have h0 : D (a * b) = 0 := by rw [a_mul_b, map_zero]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul] at h0
    have hca := congr_arg ca h0
    rw [map_add, map_zero, ca_mul_a, ca_mul_b, add_zero] at hca
    exact a_mul_eq_zero_of_c1_eq_zero hca
  have hDx : ∀ x : B, a * D x = 0 := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℚ I_B x
    induction p using MvPolynomial.induction_on with
    | C q =>
      change a * D (algebraMap ℚ B q) = 0
      rw [D.map_algebraMap, mul_zero]
    | add p q hp hq =>
      rw [map_add, map_add, mul_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
      have h1 : a * (mkB p * D (mkB (MvPolynomial.X i))) = 0 := by
        rw [mul_left_comm]
        fin_cases i
        · change mkB p * (a * D a) = 0; rw [hDa, mul_zero]
        · change mkB p * (a * D b) = 0; rw [hDb, mul_zero]
      have h2 : a * (mkB (MvPolynomial.X i) * D (mkB p)) = 0 := by
        rw [mul_left_comm, hp, mul_zero]
      rw [h1, h2, add_zero]
  apply LinearMap.ext
  intro ω
  change a * φ ω = 0
  have hmem : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D ℚ B)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨x, rfl⟩
    exact hDx x
  · simp
  · intro u v _ _ hu hv
    rw [map_add, mul_add, hu, hv, add_zero]
  · intro r u _ hu
    rw [map_smul, smul_eq_mul, mul_left_comm, hu, mul_zero]

/-! ### Part 2: a does NOT annihilate (B ⊗[ℚ] K) ⊗[A] Module.Dual A (Ω[A⁄ℚ]) -/

noncomputable def L_map : B ⊗[ℚ] K →ₗ[ℚ] ℚ :=
  TensorProduct.lift
    { toFun := fun p =>
        { toFun := fun k => ca p * k.fst - cb p * k.snd
          map_add' := fun x y => by simp; ring
          map_smul' := fun r x => by simp; ring }
      map_add' := fun p q => by ext x; simp; ring
      map_smul' := fun r p => by ext x; simp; ring }

lemma L_map_tmul (p : B) (k : K) : L_map (p ⊗ₜ[ℚ] k) = ca p * k.fst - cb p * k.snd := rfl

lemma L_map_u_mul (z : B ⊗[ℚ] K) : L_map (u_elem * z) = 0 := by
  let : Semiring (B ⊗[ℚ] K) := Algebra.TensorProduct.instSemiring
  induction z using TensorProduct.induction_on with
  | zero =>
    have h0 : u_elem * (0 : B ⊗[ℚ] K) = 0 := mul_zero u_elem
    rw [h0, map_zero]
  | add x y hx hy =>
    have hadd : u_elem * (x + y) = u_elem * x + u_elem * y := mul_add u_elem x y
    rw [hadd, map_add, hx, hy, add_zero]
  | tmul p k =>
    have h1 : u_elem * (p ⊗ₜ[ℚ] k) = (a * p) ⊗ₜ[ℚ] k + (b * p) ⊗ₜ[ℚ] (DualNumber.eps * k) := by
      calc (a ⊗ₜ[ℚ] (1 : K) + b ⊗ₜ[ℚ] (DualNumber.eps : K)) * (p ⊗ₜ[ℚ] k)
          = (a ⊗ₜ[ℚ] (1 : K)) * (p ⊗ₜ[ℚ] k) + (b ⊗ₜ[ℚ] (DualNumber.eps : K)) * (p ⊗ₜ[ℚ] k) :=
            add_mul _ _ _
        _ = (a * p) ⊗ₜ[ℚ] (1 * k) + (b * p) ⊗ₜ[ℚ] (DualNumber.eps * k) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        _ = (a * p) ⊗ₜ[ℚ] k + (b * p) ⊗ₜ[ℚ] (DualNumber.eps * k) := by rw [one_mul]
    rw [h1, map_add, L_map_tmul, L_map_tmul, ca_mul_a, cb_mul_a, ca_mul_b, cb_mul_b]
    simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul]

noncomputable def c_dual : Module.Dual A (Ω[A⁄ℚ]) →ₗ[ℚ] ℚ :=
  { toFun := fun δ => (δ (KaehlerDifferential.D ℚ A DualNumber.eps)).snd
    map_add' := fun _ _ => rfl
    map_smul' := fun r δ => by
      change (r • δ (KaehlerDifferential.D ℚ A DualNumber.eps)).snd =
        r * (δ (KaehlerDifferential.D ℚ A DualNumber.eps)).snd
      simp }

lemma c_dual_eps_smul (δ : Module.Dual A (Ω[A⁄ℚ])) : c_dual ((DualNumber.eps : A) • δ) = 0 := by
  let D : Derivation ℚ A A := KaehlerDifferential.linearMapEquivDerivation ℚ A δ
  have h0 : D ((DualNumber.eps : A) ^ 2) = 0 := by
    rw [sq, DualNumber.eps_mul_eps, map_zero]
  rw [sq, D.leibniz, smul_eq_mul] at h0
  have h2 : (2 : ℚ) • ((DualNumber.eps : A) * D DualNumber.eps) = 0 := by
    rw [two_smul]; exact h0
  have hmul : (DualNumber.eps : A) * D DualNumber.eps = 0 := by
    have := congr_arg ((2⁻¹ : ℚ) • ·) h2
    simpa [smul_smul] using this
  change ((DualNumber.eps : A) * D DualNumber.eps).snd = 0
  rw [hmul]
  rfl

noncomputable def eulerDeriv : Derivation ℚ A A :=
  { toFun := fun x => TrivSqZeroExt.inr x.snd
    map_add' := fun x y => by ext <;> simp
    map_smul' := fun r x => by ext <;> simp
    map_one_eq_zero' := by ext <;> simp
    leibniz' := fun x y => by ext <;> simp; ring }

noncomputable def δ₀ : Module.Dual A (Ω[A⁄ℚ]) :=
  (KaehlerDifferential.linearMapEquivDerivation ℚ A).symm eulerDeriv

lemma c_dual_δ₀ : c_dual δ₀ = 1 := by
  have h : δ₀ (KaehlerDifferential.D ℚ A DualNumber.eps) = eulerDeriv DualNumber.eps := by
    change (KaehlerDifferential.linearMapEquivDerivation ℚ A δ₀) DualNumber.eps = _
    simp [δ₀]
  change (δ₀ (KaehlerDifferential.D ℚ A DualNumber.eps)).snd = 1
  rw [h]
  simp [eulerDeriv]

end OMA.Mo385928

open scoped TensorProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385928.main) := by
  intro hmain
  have h := hmain ℚ OMA.Mo385928.A OMA.Mo385928.K OMA.Mo385928.B
    OMA.Mo385928.ι OMA.Mo385928.represents_ι
  let : CommSemiring (OMA.Mo385928.B ⊗[ℚ] OMA.Mo385928.K) := Algebra.TensorProduct.instCommSemiring
  let : Algebra OMA.Mo385928.A (OMA.Mo385928.B ⊗[ℚ] OMA.Mo385928.K) :=
    OMA.Mo385928.ι.toRingHom.toAlgebra
  let : Module OMA.Mo385928.A (OMA.Mo385928.B ⊗[ℚ] OMA.Mo385928.K) := Algebra.toModule
  let : Module OMA.Mo385928.B
      ((OMA.Mo385928.B ⊗[ℚ] OMA.Mo385928.K) ⊗[OMA.Mo385928.A]
        Module.Dual OMA.Mo385928.A (Ω[OMA.Mo385928.A⁄ℚ])) :=
    Module.compHom _ (algebraMap OMA.Mo385928.B (OMA.Mo385928.B ⊗[ℚ] OMA.Mo385928.K))
  obtain ⟨e⟩ := h
  let : Module OMA.Mo385928.A ℚ := Module.compHom ℚ (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom
  have hL_smul : ∀ (x : OMA.Mo385928.A) (z : OMA.Mo385928.B ⊗[ℚ] OMA.Mo385928.K),
      OMA.Mo385928.L_map (x • z) = x • OMA.Mo385928.L_map z := by
    intro x z
    have hx : x = algebraMap ℚ OMA.Mo385928.A x.fst +
        algebraMap ℚ OMA.Mo385928.A x.snd * DualNumber.eps := by
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
    have hsmul : x • z = x.fst • z + x.snd • (OMA.Mo385928.u_elem * z) := by
      change OMA.Mo385928.ι x * z = _
      conv_lhs => rw [hx]
      rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, OMA.Mo385928.ι_eps,
        add_mul, mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def]
    rw [hsmul, map_add, map_smul, map_smul, OMA.Mo385928.L_map_u_mul, smul_zero, add_zero]
    rfl
  have hc_smul : ∀ (x : OMA.Mo385928.A) (δ : Module.Dual OMA.Mo385928.A (Ω[OMA.Mo385928.A⁄ℚ])),
      OMA.Mo385928.c_dual (x • δ) = x • OMA.Mo385928.c_dual δ := by
    intro x δ
    have hx : x = algebraMap ℚ OMA.Mo385928.A x.fst +
        algebraMap ℚ OMA.Mo385928.A x.snd * DualNumber.eps := by
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
    have hsmul : x • δ = x.fst • δ + x.snd • ((DualNumber.eps : OMA.Mo385928.A) • δ) := by
      apply LinearMap.ext
      intro ω
      change x * δ ω = x.fst • δ ω + x.snd • ((DualNumber.eps : OMA.Mo385928.A) * δ ω)
      conv_lhs => rw [hx]
      rw [add_mul, mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def]
    rw [hsmul, map_add, map_smul, map_smul, OMA.Mo385928.c_dual_eps_smul, smul_zero, add_zero]
    rfl
  let Φ : (OMA.Mo385928.B ⊗[ℚ] OMA.Mo385928.K) ⊗[OMA.Mo385928.A]
      Module.Dual OMA.Mo385928.A (Ω[OMA.Mo385928.A⁄ℚ]) →ₗ[OMA.Mo385928.A] ℚ :=
    TensorProduct.lift
      { toFun := fun z =>
          { toFun := fun δ => OMA.Mo385928.L_map z * OMA.Mo385928.c_dual δ
            map_add' := fun d1 d2 => by rw [map_add, mul_add]
            map_smul' := fun x δ => by
              rw [hc_smul]
              change OMA.Mo385928.L_map z * (x.fst * OMA.Mo385928.c_dual δ) =
                x.fst * (OMA.Mo385928.L_map z * OMA.Mo385928.c_dual δ)
              ring }
        map_add' := fun z1 z2 => by ext δ; simp [add_mul]
        map_smul' := fun x z => by
          ext δ
          change OMA.Mo385928.L_map (x • z) * OMA.Mo385928.c_dual δ =
            x.fst * (OMA.Mo385928.L_map z * OMA.Mo385928.c_dual δ)
          rw [hL_smul]
          change (x.fst * OMA.Mo385928.L_map z) * OMA.Mo385928.c_dual δ = _
          ring }
  let w : (OMA.Mo385928.B ⊗[ℚ] OMA.Mo385928.K) ⊗[OMA.Mo385928.A]
      Module.Dual OMA.Mo385928.A (Ω[OMA.Mo385928.A⁄ℚ]) :=
    ((1 : OMA.Mo385928.B) ⊗ₜ[ℚ] (1 : OMA.Mo385928.K)) ⊗ₜ[OMA.Mo385928.A] OMA.Mo385928.δ₀
  have haw0 : OMA.Mo385928.a • w = 0 := by
    have h1 : OMA.Mo385928.a • e.symm w = 0 := OMA.Mo385928.a_smul_dual_eq_zero (e.symm w)
    have h2 : e (OMA.Mo385928.a • e.symm w) = 0 := by rw [h1, map_zero]
    rwa [map_smul, LinearEquiv.apply_symm_apply] at h2
  have hΦ0 : Φ (OMA.Mo385928.a • w) = 0 := by rw [haw0, map_zero]
  have hΦ1 : Φ (OMA.Mo385928.a • w) = 1 := by
    have haw : OMA.Mo385928.a • w =
        (OMA.Mo385928.a ⊗ₜ[ℚ] (1 : OMA.Mo385928.K)) ⊗ₜ[OMA.Mo385928.A] OMA.Mo385928.δ₀ := by
      change ((OMA.Mo385928.a ⊗ₜ[ℚ] (1 : OMA.Mo385928.K)) *
          ((1 : OMA.Mo385928.B) ⊗ₜ[ℚ] (1 : OMA.Mo385928.K))) ⊗ₜ[OMA.Mo385928.A] OMA.Mo385928.δ₀ = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
    rw [haw]
    change OMA.Mo385928.L_map (OMA.Mo385928.a ⊗ₜ[ℚ] (1 : OMA.Mo385928.K)) *
      OMA.Mo385928.c_dual OMA.Mo385928.δ₀ = 1
    rw [OMA.Mo385928.L_map_tmul, OMA.Mo385928.c_dual_δ₀]
    have hca : OMA.Mo385928.ca OMA.Mo385928.a = 1 := by
      change MvPolynomial.coeff (Finsupp.single 0 1) (MvPolynomial.X 0) = 1
      simp [MvPolynomial.coeff_X]
    have hcb : OMA.Mo385928.cb OMA.Mo385928.a = 0 := by
      change MvPolynomial.coeff (Finsupp.single 1 1) (MvPolynomial.X 0) = 0
      rw [MvPolynomial.coeff_X]
      refine if_neg ?_
      intro h
      have := congr_arg (fun f => f (0 : Fin 2)) h
      simp at this
    rw [hca, hcb]
    simp
  rw [hΦ1] at hΦ0
  exact one_ne_zero hΦ0
