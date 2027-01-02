import OMAStatements.S_mo_439360_c2

/-!
Proof of `OMA.S_mo_439360_c2.main` (full resolution of MathOverflow 439360: existence, algebraic
collapse `x = y = 0`, exact identification `U ≃⋆ₐ[ℂ] C([-1, 1], ℂ)`, `K`-theory via
contractibility and direct matrix projection/unitary classification `K_0(U) ≅ ℤ, K_1(U) = 0`,
and non-redundancy of the norm bound `‖z‖ ≤ 1`).

Credit: @pankajarm (corrected edition); adapts the collapse and functional-calculus universal
property argument from the parent proof `proofs/mo-439360.lean` by @Interne52105110 (PR #203564).
-/

noncomputable section

namespace OMA.Mo439360C2

open OMA.S_mo_439360_c2 CStarAlgebra

universe u

private abbrev I1 : Set ℝ := Set.Icc (-1 : ℝ) 1
private abbrev I01 : Set ℝ := Set.Icc (0 : ℝ) 1

private lemma collapse {B : Type u} [CStarAlgebra B] {a b c : B}
    (hr : relations a b c) : a = 0 ∧ b = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := hr
  have hxyx : a * b * a = 0 := by
    calc a * b * a = a * (a * c - c * a) * a := by rw [h5]
      _ = (a * a) * c * a - a * c * (a * a) := by noncomm_ring
      _ = 0 := by rw [h1, sub_self]
  have hss : star (b * a) * (b * a) = 0 := by
    rw [star_mul, h2, h4]
    calc a * b * (b * a) = a * (b * b) * a := by noncomm_ring
      _ = 0 := by rw [h3, hxyx]
  have hba : b * a = 0 := (CStarRing.star_mul_self_eq_zero_iff _).1 hss
  have hab : a * b = 0 := by
    have := congrArg star hba
    rwa [star_mul, h2, h4, star_zero] at this
  have e1' : a * (a * c - c * a) = 0 := by rw [h5]; exact hab
  have e2' : (a * c - c * a) * a = 0 := by rw [h5]; exact hba
  have e1 : a * c = a * c * a := by
    calc a * c = a * c - a * (a * c - c * a) := by rw [e1', sub_zero]
      _ = (a * c - (a * a) * c) + a * c * a := by noncomm_ring
      _ = a * c * a := by rw [h1, sub_self, zero_add]
  have e2 : c * a = a * c * a := by
    calc c * a = (a * c - c * a) * a + c * a := by rw [e2', zero_add]
      _ = a * c * a + (c * a - c * (a * a)) := by noncomm_ring
      _ = a * c * a := by rw [h1, sub_self, add_zero]
  have hb0 : b = 0 := by
    rw [← h5]
    exact sub_eq_zero.2 (e1.trans e2.symm)
  have ha0 : a = 0 := by
    have := h6
    rw [hb0, zero_mul, mul_zero, sub_zero] at this
    exact neg_eq_zero.1 this.symm
  exact ⟨ha0, hb0⟩

private def zGen : C(I1, ℂ) :=
  ⟨fun t => Complex.I * (t : ℝ),
    continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val)⟩

private lemma relations_zGen : relations (0 : C(I1, ℂ)) 0 zGen := by
  refine ⟨mul_zero 0, star_zero _, mul_zero 0, star_zero _, by simp, by simp, ?_, ?_⟩
  · ext t
    change star (Complex.I * (t : ℝ)) = -(Complex.I * (t : ℝ))
    simp
  · refine (ContinuousMap.norm_le _ zero_le_one).2 fun t => ?_
    change ‖Complex.I * ((t : ℝ) : ℂ)‖ ≤ 1
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨t.2.1, t.2.2⟩

private lemma univ_CI1 :
    ∀ (B : Type u) [CStarAlgebra B] (a b c : B),
      relations a b c →
        ∃! f : StarAlgHom ℂ C(I1, ℂ) B, f 0 = a ∧ f 0 = b ∧ f zGen = c := by
  intro B _ a b c hr
  obtain ⟨ha0, hb0⟩ := collapse hr
  obtain ⟨-, -, -, -, -, -, h7, h8⟩ := hr
  let S : Set ℂ := {w : ℂ | w.re = 0 ∧ ‖w‖ ≤ 1}
  have hS_compact : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_eq Complex.continuous_re continuous_const).inter
        (isClosed_le continuous_norm continuous_const))
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset
        fun w hw => mem_closedBall_zero_iff.2 hw.2)
  have _ : CompactSpace S := isCompact_iff_compactSpace.1 hS_compact
  let hHomeo : I1 ≃ₜ S :=
    { toFun := fun t => ⟨Complex.I * (t : ℝ), by
        refine ⟨by simp, ?_⟩
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ⟨t.2.1, t.2.2⟩⟩
      invFun := fun w => ⟨w.1.im, by
        have hre : w.1.re = 0 := w.2.1
        have hnorm : ‖w.1‖ ≤ 1 := w.2.2
        have habs : |w.1.im| ≤ 1 := by
          calc |w.1.im| ≤ ‖w.1‖ := Complex.abs_im_le_norm w.1
            _ ≤ 1 := hnorm
        exact abs_le.mp habs⟩
      left_inv := fun t => by
        ext
        simp
      right_inv := fun w => by
        apply Subtype.ext
        apply Complex.ext
        · simp [w.2.1]
        · simp
      continuous_toFun := by
        exact (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := by
        exact (Complex.continuous_im.comp continuous_subtype_val).subtype_mk _ }
  let eSI : C(I1, ℂ) ≃⋆ₐ[ℂ] C(S, ℂ) :=
    StarAlgEquiv.ofStarAlgHom
      (ContinuousMap.compStarAlgHom' ℂ ℂ (hHomeo.symm : C(S, I1)))
      (ContinuousMap.compStarAlgHom' ℂ ℂ (hHomeo : C(I1, S)))
      (by
        apply StarAlgHom.ext
        intro f
        ext t
        change f (hHomeo.symm (hHomeo t)) = f t
        rw [hHomeo.symm_apply_apply])
      (by
        apply StarAlgHom.ext
        intro f
        ext w
        change f (hHomeo (hHomeo.symm w)) = f w
        rw [hHomeo.apply_symm_apply])
  have heSI_z : eSI zGen = ContinuousMap.restrict S (ContinuousMap.id ℂ) := by
    ext w
    change Complex.I * (w.1.im : ℂ) = w.1
    apply Complex.ext
    · simp [w.2.1]
    · simp
  have hn : IsStarNormal c := ⟨by rw [h7]; exact (Commute.refl c).neg_left⟩
  have heq : cfc (star · : ℂ → ℂ) c = cfc (- · : ℂ → ℂ) c := by
    rw [cfc_star_id (ha := hn), cfc_neg_id (ha := hn), h7]
  have hsp : spectrum ℂ c ⊆ S := by
    intro k hk
    rcases subsingleton_or_nontrivial B with hB | hB
    · exact absurd (isUnit_of_subsingleton _) (spectrum.mem_iff.1 hk)
    · have hsk : (spectrum ℂ c).EqOn (star · : ℂ → ℂ) (- · : ℂ → ℂ) :=
        eqOn_of_cfc_eq_cfc heq (ha := hn)
      have h2' : (star k).re = (-k).re := congrArg Complex.re (hsk hk)
      rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at h2'
      exact ⟨by linarith, (spectrum.norm_le_norm_of_mem hk).trans h8⟩
  let g : C(spectrum ℂ c, S) := ⟨Set.inclusion hsp, continuous_inclusion hsp⟩
  let φS : StarAlgHom ℂ C(S, ℂ) B := (cfcHom hn).comp (ContinuousMap.compStarAlgHom' ℂ ℂ g)
  have hφS_id : φS (ContinuousMap.restrict S (ContinuousMap.id ℂ)) = c := by
    have hgz : (ContinuousMap.compStarAlgHom' ℂ ℂ g)
        (ContinuousMap.restrict S (ContinuousMap.id ℂ)) =
        ContinuousMap.restrict (spectrum ℂ c) (ContinuousMap.id ℂ) := by
      ext x
      rfl
    rw [show φS = (cfcHom hn).comp (ContinuousMap.compStarAlgHom' ℂ ℂ g) from rfl,
      StarAlgHom.comp_apply, hgz, cfcHom_id hn]
  let φ : StarAlgHom ℂ C(I1, ℂ) B := φS.comp eSI.toStarAlgHom
  have hφz : φ zGen = c := by
    change φS (eSI zGen) = c
    rw [heSI_z, hφS_id]
  refine ⟨φ, ⟨by rw [map_zero, ha0], by rw [map_zero, hb0], hφz⟩, ?_⟩
  rintro ψ ⟨-, -, hψz⟩
  have hψS : ψ.comp eSI.symm.toStarAlgHom = φS := by
    refine ContinuousMap.UniqueHom.eq_of_continuous_of_map_id S _ _
      (map_continuous _) (map_continuous _) ?_
    change ψ (eSI.symm (ContinuousMap.restrict S (ContinuousMap.id ℂ))) =
      φS (ContinuousMap.restrict S (ContinuousMap.id ℂ))
    rw [hφS_id, ← heSI_z, eSI.symm_apply_apply, hψz]
  ext f
  have := congrArg (fun h : StarAlgHom ℂ C(S, ℂ) B => h (eSI f)) hψS
  simpa [φ] using this

private lemma part1 :
    ∃ (U : Type) (s : CStarAlgebra U),
      let _ : CStarAlgebra U := s
      ∃ x y z : U, relations x y z ∧
        ∀ (B : Type u) [CStarAlgebra B] (a b c : B),
          relations a b c →
            ∃! f : StarAlgHom ℂ U B, f x = a ∧ f y = b ∧ f z = c :=
  ⟨C(I1, ℂ), inferInstance, 0, 0, zGen, relations_zGen, univ_CI1⟩

private lemma universal_equiv {U : Type} [CStarAlgebra U] {x y z : U}
    (hU : IsUniversalTrigCStar U x y z) :
    x = 0 ∧ y = 0 ∧ (∀ a b : U, a * b = b * a) ∧
    ∃ e : U ≃⋆ₐ[ℂ] C(I1, ℂ),
      e x = 0 ∧ e y = 0 ∧ ∀ t : I1, e z t = Complex.I * (t : ℝ) := by
  obtain ⟨hx0, hy0⟩ := collapse hU.1
  obtain ⟨f, ⟨hfx, hfy, hfz⟩, hf_uniq⟩ := hU.2 C(I1, ℂ) 0 0 zGen relations_zGen
  obtain ⟨g, ⟨hgx, hgy, hgz⟩, hg_uniq⟩ := univ_CI1.{0} U x y z hU.1
  have hgf : g.comp f = StarAlgHom.id ℂ U :=
    (hU.2 U x y z hU.1).unique
      ⟨by simp [hfx, hgx], by simp [hfy, hgy], by simp [hfz, hgz]⟩
      ⟨rfl, rfl, rfl⟩
  have hfg : f.comp g = StarAlgHom.id ℂ C(I1, ℂ) :=
    (univ_CI1.{0} C(I1, ℂ) 0 0 zGen relations_zGen).unique
      ⟨by simp [hgx, hfx], by simp [hgy, hfy], by simp [hgz, hfz]⟩
      ⟨rfl, rfl, rfl⟩
  let e : U ≃⋆ₐ[ℂ] C(I1, ℂ) := StarAlgEquiv.ofStarAlgHom f g hgf hfg
  have hcomm : ∀ a b : U, a * b = b * a := fun a b => by
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  refine ⟨hx0, hy0, hcomm, e, hfx, hfy, fun t => ?_⟩
  change f z t = Complex.I * (t : ℝ)
  rw [hfz]
  rfl

private lemma part2 :
    (∀ (B : Type u) [CStarAlgebra B] (a b c : B), relations a b c → a = 0 ∧ b = 0) ∧
    (∀ (U : Type) [CStarAlgebra U] (x y z : U),
      IsUniversalTrigCStar U x y z →
      x = 0 ∧ y = 0 ∧ (∀ a b : U, a * b = b * a) ∧
      ∃ e : U ≃⋆ₐ[ℂ] C(I1, ℂ),
        e x = 0 ∧ e y = 0 ∧ ∀ t : I1, e z t = Complex.I * (t : ℝ)) :=
  ⟨fun _ _ _ _ _ hr => collapse hr, fun _ _ _ _ _ hU => universal_equiv hU⟩

private lemma spectrum_finite_finDim {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [FiniteDimensional ℂ B] (u : B) : (spectrum ℂ u).Finite := by
  have hint : IsIntegral ℂ u := Algebra.IsIntegral.isIntegral u
  let p : Polynomial ℂ := minpoly ℂ u
  have hp_ne : p ≠ 0 := minpoly.ne_zero hint
  have hsub : spectrum ℂ u ⊆ {k : ℂ | p.IsRoot k} := by
    intro k hk
    by_contra hnot
    have heval : p.eval k ≠ 0 := hnot
    have hdvd : Polynomial.X - Polynomial.C k ∣ p - Polynomial.C (p.eval k) := by
      rw [Polynomial.dvd_iff_isRoot]
      simp [Polynomial.IsRoot]
    obtain ⟨q, hq⟩ := hdvd
    have hq_u := congrArg (Polynomial.aeval u) hq
    dsimp only [p] at hq_u
    simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, minpoly.aeval,
      zero_sub] at hq_u
    let inv_el : B := (p.eval k)⁻¹ • Polynomial.aeval u q
    have hleft : (algebraMap ℂ B k - u) * inv_el = 1 := by
      have h1 : (algebraMap ℂ B k - u) * Polynomial.aeval u q = algebraMap ℂ B (p.eval k) := by
        have := congrArg Neg.neg hq_u
        simp only [neg_neg] at this
        calc (algebraMap ℂ B k - u) * Polynomial.aeval u q
            = -((u - algebraMap ℂ B k) * Polynomial.aeval u q) := by noncomm_ring
          _ = algebraMap ℂ B (p.eval k) := this.symm
      rw [show inv_el = (p.eval k)⁻¹ • Polynomial.aeval u q from rfl, mul_smul_comm, h1,
        Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ heval, one_smul]
    have hright : inv_el * (algebraMap ℂ B k - u) = 1 := by
      have hcomm : Commute (Polynomial.aeval u q) (algebraMap ℂ B k - u) := by
        have hc1 : Commute (Polynomial.aeval u q) (algebraMap ℂ B k) :=
          Algebra.commutes k (Polynomial.aeval u q) |>.symm
        have hc2 : Commute (Polynomial.aeval u q) u := by
          change Polynomial.aeval u q * u = u * Polynomial.aeval u q
          have hX : Polynomial.aeval u (Polynomial.X : Polynomial ℂ) = u := Polynomial.aeval_X u
          calc Polynomial.aeval u q * u
              = Polynomial.aeval u q * Polynomial.aeval u Polynomial.X := by rw [hX]
            _ = Polynomial.aeval u (q * Polynomial.X) := (map_mul _ _ _).symm
            _ = Polynomial.aeval u (Polynomial.X * q) := by rw [mul_comm]
            _ = u * Polynomial.aeval u q := by rw [map_mul, hX]
        exact hc1.sub_right hc2
      rw [show inv_el = (p.eval k)⁻¹ • Polynomial.aeval u q from rfl, smul_mul_assoc,
        hcomm.eq, ← mul_smul_comm]
      exact hleft
    exact hk ⟨⟨algebraMap ℂ B k - u, inv_el, hleft, hright⟩, rfl⟩
  exact (p.roots.toFinset.finite_toSet).subset fun k hk => by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
    exact hsub hk

private abbrev EucOp (n : ℕ) := EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)

private lemma unitary_path_to_one_complex (n : ℕ) (W : Matrix (Fin n) (Fin n) ℂ)
    (hW1 : star W * W = 1) (hW2 : W * star W = 1) :
    ∃ γ : I01 → Matrix (Fin n) (Fin n) ℂ,
      Continuous γ ∧
      (∀ t : I01, star (γ t) * γ t = 1 ∧ γ t * star (γ t) = 1) ∧
      γ ⟨0, by norm_num⟩ = 1 ∧
      γ ⟨1, by norm_num⟩ = W := by
  let toOpFun : Matrix (Fin n) (Fin n) ℂ → EucOp n := fun M =>
    M.toEuclideanLin.toContinuousLinearMap
  let toMatFun : EucOp n → Matrix (Fin n) (Fin n) ℂ := fun T =>
    Matrix.toEuclideanLin.symm T.toLinearMap
  have htoOp_star : ∀ M : Matrix (Fin n) (Fin n) ℂ, toOpFun (star M) = star (toOpFun M) := by
    intro M
    ext v i
    have hadj : ContinuousLinearMap.adjoint (toOpFun M) =
        (LinearMap.adjoint M.toEuclideanLin).toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun x => ?_
      apply ext_inner_right ℂ
      intro y
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact (LinearMap.adjoint_inner_left M.toEuclideanLin y x).symm
    change (Matrix.toEuclideanLin M.conjTranspose v) i =
      (ContinuousLinearMap.adjoint (toOpFun M) v) i
    rw [hadj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rfl
  have htoOp_mul : ∀ M N : Matrix (Fin n) (Fin n) ℂ,
      toOpFun (M * N) = toOpFun M * toOpFun N := by
    intro M N
    ext v i
    change (Matrix.toLpLin 2 2 (M * N) v) i =
      (Matrix.toLpLin 2 2 M (Matrix.toLpLin 2 2 N v)) i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have htoOp_one : toOpFun 1 = 1 := by
    ext v i
    change (Matrix.toLpLin 2 2 (1 : Matrix (Fin n) (Fin n) ℂ) v) i = v i
    simp only [Matrix.toLpLin_apply, Matrix.one_mulVec]
  have hleft_inv : ∀ M : Matrix (Fin n) (Fin n) ℂ, toMatFun (toOpFun M) = M := by
    intro M
    exact Matrix.toEuclideanLin.symm_apply_apply M
  have hright_inv : ∀ T : EucOp n, toOpFun (toMatFun T) = T := by
    intro T
    ext v i
    change (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm T.toLinearMap) v) i = (T v) i
    rw [Matrix.toEuclideanLin.apply_symm_apply]
    rfl
  have htoMat_mul : ∀ S T : EucOp n, toMatFun (S * T) = toMatFun S * toMatFun T := by
    intro S T
    calc toMatFun (S * T) = toMatFun (toOpFun (toMatFun S) * toOpFun (toMatFun T)) := by
          rw [hright_inv, hright_inv]
      _ = toMatFun (toOpFun (toMatFun S * toMatFun T)) := by rw [htoOp_mul]
      _ = toMatFun S * toMatFun T := hleft_inv _
  have htoMat_star : ∀ T : EucOp n, toMatFun (star T) = star (toMatFun T) := by
    intro T
    calc toMatFun (star T) = toMatFun (star (toOpFun (toMatFun T))) := by rw [hright_inv]
      _ = toMatFun (toOpFun (star (toMatFun T))) := by rw [htoOp_star]
      _ = star (toMatFun T) := hleft_inv _
  have htoMat_one : toMatFun 1 = 1 := by
    rw [← htoOp_one, hleft_inv]
  have htoMat_cont : Continuous toMatFun := by
    let L : EucOp n →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      Matrix.toEuclideanLin.symm.toLinearMap.comp (ContinuousLinearMap.coeLM ℂ)
    exact L.continuous_of_finiteDimensional
  let u : EucOp n := toOpFun W
  have hu1 : star u * u = 1 := by
    rw [← htoOp_star, ← htoOp_mul, hW1, htoOp_one]
  have hu2 : u * star u = 1 := by
    rw [← htoOp_star, ← htoOp_mul, hW2, htoOp_one]
  have hn : IsStarNormal u := ⟨by change star u * u = u * star u; rw [hu1, hu2]⟩
  have hsp_fin : (spectrum ℂ u).Finite := spectrum_finite_finDim u
  have _ : Finite (spectrum ℂ u) := hsp_fin.to_subtype
  have _ : DiscreteTopology (spectrum ℂ u) := Finite.instDiscreteTopology
  have _ : CompactSpace (spectrum ℂ u) := Finite.compactSpace
  have hsp_norm : ∀ z ∈ spectrum ℂ u, ‖z‖ = 1 := by
    intro z hz
    rcases subsingleton_or_nontrivial (EucOp n) with hB | hB
    · exact absurd (isUnit_of_subsingleton _) (spectrum.mem_iff.1 hz)
    · have hcfc_eq : cfc (fun w : ℂ => star w * id w) u = cfc (fun _ : ℂ => (1 : ℂ)) u := by
        rw [cfc_mul (f := star) (g := id) (hf := continuous_star.continuousOn)
            (hg := continuous_id.continuousOn),
          cfc_star_id (ha := hn), cfc_id ℂ u, cfc_const (R := ℂ) (1 : ℂ) u, hu1]
        simp
      have heqOn := eqOn_of_cfc_eq_cfc hcfc_eq (ha := hn)
      have hz1 : star z * z = 1 := heqOn hz
      have hsq : ‖z‖ ^ 2 = 1 := by
        have h1 : (‖z‖ : ℂ) ^ 2 = star z * z := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          norm_cast
        have h2 : ((‖z‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
          simpa using h1.trans hz1
        exact Complex.ofReal_injective h2
      nlinarith [norm_nonneg z]
  let gPath : I01 → C(spectrum ℂ u, ℂ) := fun s =>
    ⟨fun z => Complex.exp ((s.1 : ℂ) * (Complex.I * (Complex.arg z.1 : ℂ))),
      continuous_of_discreteTopology⟩
  have hgPath_cont : Continuous gPath := by
    refine ContinuousMap.continuous_of_continuous_uncurry gPath ?_
    refine continuous_prod_of_discrete_right.mpr fun z => ?_
    dsimp only [Function.uncurry, gPath, ContinuousMap.coe_mk]
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
  let φ_cfc : C(spectrum ℂ u, ℂ) →⋆ₐ[ℂ] EucOp n := cfcHom (R := ℂ) hn
  let γOp : I01 → EucOp n := fun s => φ_cfc (gPath s)
  let γ : I01 → Matrix (Fin n) (Fin n) ℂ := fun s => toMatFun (γOp s)
  have hcfc_cont : Continuous φ_cfc := by
    refine Metric.continuous_iff.mpr fun f ε hε => ⟨ε, hε, fun g hfg => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    calc ‖φ_cfc (g - f)‖ ≤ ‖g - f‖ := NonUnitalStarAlgHom.norm_apply_le φ_cfc (g - f)
      _ = dist g f := (dist_eq_norm g f).symm
      _ < ε := hfg
  refine ⟨γ, htoMat_cont.comp (hcfc_cont.comp hgPath_cont), ?_, ?_, ?_⟩
  · intro s
    have hunit_C : star (gPath s) * gPath s = 1 ∧ gPath s * star (gPath s) = 1 := by
      have h1 : ∀ z : spectrum ℂ u,
          star (gPath s z) * gPath s z = 1 ∧ gPath s z * star (gPath s z) = 1 := by
        intro z
        have hstar : star (Complex.exp ((s.1 : ℂ) * (Complex.I * (Complex.arg z.1 : ℂ)))) =
            Complex.exp (-((s.1 : ℂ) * (Complex.I * (Complex.arg z.1 : ℂ)))) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1
          simp
        change star (Complex.exp ((s.1 : ℂ) * (Complex.I * (Complex.arg z.1 : ℂ)))) *
            Complex.exp ((s.1 : ℂ) * (Complex.I * (Complex.arg z.1 : ℂ))) = 1 ∧
          Complex.exp ((s.1 : ℂ) * (Complex.I * (Complex.arg z.1 : ℂ))) *
            star (Complex.exp ((s.1 : ℂ) * (Complex.I * (Complex.arg z.1 : ℂ)))) = 1
        rw [hstar, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, add_neg_cancel,
          Complex.exp_zero]
        exact ⟨rfl, rfl⟩
      exact ⟨by ext z; exact (h1 z).1, by ext z; exact (h1 z).2⟩
    constructor
    · rw [show γ s = toMatFun (γOp s) from rfl, ← htoMat_star, ← htoMat_mul,
        show γOp s = cfcHom hn (gPath s) from rfl, ← map_star, ← map_mul, hunit_C.1,
        map_one, htoMat_one]
    · rw [show γ s = toMatFun (γOp s) from rfl, ← htoMat_star, ← htoMat_mul,
        show γOp s = cfcHom hn (gPath s) from rfl, ← map_star, ← map_mul, hunit_C.2,
        map_one, htoMat_one]
  · have hg0 : gPath ⟨0, by norm_num⟩ = 1 := by
      ext z
      change Complex.exp ((0 : ℂ) * (Complex.I * (Complex.arg z.1 : ℂ))) = 1
      simp
    change toMatFun (cfcHom hn (gPath ⟨0, by norm_num⟩)) = 1
    rw [hg0, map_one, htoMat_one]
  · have hg1 : gPath ⟨1, by norm_num⟩ = ContinuousMap.restrict (spectrum ℂ u) (ContinuousMap.id ℂ) := by
      ext z
      change Complex.exp ((1 : ℂ) * (Complex.I * (Complex.arg z.1 : ℂ))) = z.1
      rw [one_mul, mul_comm]
      have hnorm1 : (‖z.1‖ : ℂ) = 1 := by
        rw [hsp_norm z.1 z.2]
        simp
      have hpolar := Complex.norm_mul_exp_arg_mul_I z.1
      rw [hnorm1, one_mul] at hpolar
      exact hpolar
    change toMatFun (cfcHom hn (gPath ⟨1, by norm_num⟩)) = W
    rw [hg1, cfcHom_id hn, hleft_inv]

private lemma concat_paths {X : Type*} [TopologicalSpace X]
    (γ₁ γ₂ : I01 → X) (h₁ : Continuous γ₁) (h₂ : Continuous γ₂)
    (hjoin : γ₁ ⟨1, by norm_num⟩ = γ₂ ⟨0, by norm_num⟩) :
    ∃ γ : I01 → X, Continuous γ ∧
      γ ⟨0, by norm_num⟩ = γ₁ ⟨0, by norm_num⟩ ∧
      γ ⟨1, by norm_num⟩ = γ₂ ⟨1, by norm_num⟩ ∧
      ∀ t : I01, (∃ s : I01, γ t = γ₁ s) ∨ (∃ s : I01, γ t = γ₂ s) := by
  let f₁ : I01 → I01 := fun t => ⟨min 1 (2 * t.1),
    ⟨le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩⟩
  let f₂ : I01 → I01 := fun t => ⟨max 0 (2 * t.1 - 1),
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩⟩
  have hf₁ : Continuous f₁ := by
    exact (continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk _
  have hf₂ : Continuous f₂ := by
    exact (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)).subtype_mk _
  let γ : I01 → X := fun t => if t.1 ≤ (1 / 2 : ℝ) then γ₁ (f₁ t) else γ₂ (f₂ t)
  have hcont : Continuous γ := by
    refine Continuous.if_le (h₁.comp hf₁) (h₂.comp hf₂) continuous_subtype_val continuous_const ?_
    intro t ht
    have hf1_eq : f₁ t = ⟨1, by norm_num⟩ := by
      ext
      dsimp only [f₁]
      rw [ht]
      norm_num
    have hf2_eq : f₂ t = ⟨0, by norm_num⟩ := by
      ext
      dsimp only [f₂]
      rw [ht]
      norm_num
    rw [hf1_eq, hf2_eq, hjoin]
  refine ⟨γ, hcont, ?_, ?_, fun t => ?_⟩
  · have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [γ, if_pos h0]
    congr 1
    ext
    dsimp only [f₁]
    norm_num
  · have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    simp only [γ, if_neg h1]
    congr 1
    ext
    dsimp only [f₂]
    norm_num
  · by_cases ht : t.1 ≤ 1 / 2
    · exact Or.inl ⟨f₁ t, by dsimp only [γ]; rw [if_pos ht]⟩
    · exact Or.inr ⟨f₂ t, by dsimp only [γ]; rw [if_neg ht]⟩

private lemma matrix_map_mul {A B : Type*} [Ring A] [Ring B] [StarRing A] [StarRing B]
    [Algebra ℂ A] [Algebra ℂ B] {n : ℕ}
    (φ : StarAlgHom ℂ A B) (M N : Matrix (Fin n) (Fin n) A) :
    (M * N).map φ = M.map φ * N.map φ := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma matrix_map_star {A B : Type*} [Ring A] [Ring B] [StarRing A] [StarRing B]
    [Algebra ℂ A] [Algebra ℂ B] {n : ℕ}
    (φ : StarAlgHom ℂ A B) (M : Matrix (Fin n) (Fin n) A) :
    (star M).map φ = star (M.map φ) := by
  ext i j
  simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, map_star]

private lemma matrix_map_one {A B : Type*} [Ring A] [Ring B] [StarRing A] [StarRing B]
    [Algebra ℂ A] [Algebra ℂ B] {n : ℕ}
    (φ : StarAlgHom ℂ A B) : (1 : Matrix (Fin n) (Fin n) A).map φ = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma matrix_map_canonicalProj {A B : Type*} [Ring A] [Ring B] [StarRing A] [StarRing B]
    [Algebra ℂ A] [Algebra ℂ B] {n r : ℕ}
    (φ : StarAlgHom ℂ A B) :
    (canonicalProj (U := A) n r).map φ = canonicalProj (U := B) n r := by
  ext i j
  by_cases h : i = j
  · subst h
    by_cases hr : i.1 < r <;> simp [canonicalProj, hr]
  · simp [canonicalProj, h]

private lemma trace_canonicalProj {n r : ℕ} (hr : r ≤ n) :
    Matrix.trace (canonicalProj (U := ℂ) n r) = (r : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, canonicalProj, Matrix.diagonal_apply_eq]
  rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter fun i : Fin n => i.1 < r).card = r := by
    let e : {i : Fin n // i.1 < r} ≃ Fin r :=
      { toFun := fun i => ⟨i.1.1, i.2⟩
        invFun := fun k => ⟨⟨k.1, lt_of_lt_of_le k.2 hr⟩, k.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe]
    have h1 : Fintype.card (Finset.univ.filter fun i : Fin n => i.1 < r) =
        Fintype.card {i : Fin n // i.1 < r} :=
      Fintype.card_congr
        { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, Fintype.card_congr e, Fintype.card_fin]
  rw [hcard]

private lemma trace_proj_nat {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP1 : P * P = P) (hP2 : star P = P) :
    ∃ k : ℕ, Matrix.trace P = (k : ℂ) := by
  have hH : P.IsHermitian := hP2
  have hspec := hH.spectral_theorem
  let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
  have hUU : U * star U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
  have hUstarU : star U * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hPeq : P = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hspec
  have hDD : D * D = D := by
    have h1 : U * (D * D) * star U = U * D * star U := by
      calc U * (D * D) * star U = (U * D * star U) * (U * D * star U) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (star U) U, hUstarU, Matrix.one_mul]
        _ = P * P := by rw [hPeq]
        _ = P := hP1
        _ = U * D * star U := hPeq
    symm
    calc D = (star U * U) * D * (star U * U) := by rw [hUstarU, Matrix.one_mul, Matrix.mul_one]
      _ = star U * (U * D * star U) * U := by simp only [Matrix.mul_assoc]
      _ = star U * (U * (D * D) * star U) * U := by rw [h1]
      _ = (star U * U) * (D * D) * (star U * U) := by simp only [Matrix.mul_assoc]
      _ = D * D := by rw [hUstarU, Matrix.one_mul, Matrix.mul_one]
  have heig : ∀ i : Fin n, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    intro i
    have hi := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hDD
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply] at hi
    have hreal : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul]
      exact hi
    have hfac : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have htr : Matrix.trace P = Matrix.trace D := by
    rw [hPeq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUstarU, Matrix.one_mul]
  rw [htr, Matrix.trace]
  let S1 : Finset (Fin n) := Finset.univ.filter fun i => hH.eigenvalues i = 1
  refine ⟨S1.card, ?_⟩
  simp only [Matrix.diag_apply, D, Matrix.diagonal_apply_eq, Function.comp_apply]
  change ∑ i : Fin n, (hH.eigenvalues i : ℂ) = (S1.card : ℂ)
  have hsum : ∑ i : Fin n, (hH.eigenvalues i : ℂ) = ∑ _i ∈ S1, (1 : ℂ) := by
    rw [← Finset.sum_subset (Finset.subset_univ S1)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2, Complex.ofReal_one]
    · intro i _ hi
      have hne1 : hH.eigenvalues i ≠ 1 := fun h1 => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      rcases heig i with h0 | h1
      · rw [h0, Complex.ofReal_zero]
      · exact absurd h1 hne1
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma proj_conj_canonicalProj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP1 : P * P = P) (hP2 : star P = P) :
    ∃ (r : ℕ) (V : Matrix (Fin n) (Fin n) ℂ),
      r ≤ n ∧ star V * V = 1 ∧ V * star V = 1 ∧
      V * canonicalProj n r * star V = P := by
  have hH : P.IsHermitian := hP2
  let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
  have hUU : U * star U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
  have hUstarU : star U * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hPeq : P = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hDD : D * D = D := by
    have h1 : U * (D * D) * star U = U * D * star U := by
      calc U * (D * D) * star U = (U * D * star U) * (U * D * star U) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (star U) U, hUstarU, Matrix.one_mul]
        _ = P * P := by rw [hPeq]
        _ = P := hP1
        _ = U * D * star U := hPeq
    symm
    calc D = (star U * U) * D * (star U * U) := by rw [hUstarU, Matrix.one_mul, Matrix.mul_one]
      _ = star U * (U * D * star U) * U := by simp only [Matrix.mul_assoc]
      _ = star U * (U * (D * D) * star U) * U := by rw [h1]
      _ = (star U * U) * (D * D) * (star U * U) := by simp only [Matrix.mul_assoc]
      _ = D * D := by rw [hUstarU, Matrix.one_mul, Matrix.mul_one]
  have heig : ∀ i : Fin n, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    intro i
    have hi := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hDD
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply] at hi
    have hreal : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul]
      exact hi
    have hfac : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  let S1 : Finset (Fin n) := Finset.univ.filter fun i => hH.eigenvalues i = 1
  let r : ℕ := S1.card
  have hr_le : r ≤ n := by
    simpa [r] using S1.card_le_univ
  let T1 : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < r
  have hT1_card : T1.card = r := by
    let e : {i : Fin n // i.1 < r} ≃ Fin r :=
      { toFun := fun i => ⟨i.1.1, i.2⟩
        invFun := fun k => ⟨⟨k.1, lt_of_lt_of_le k.2 hr_le⟩, k.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.card_coe]
    have h1 : Fintype.card T1 = Fintype.card {i : Fin n // i.1 < r} :=
      Fintype.card_congr
        { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, Fintype.card_congr e, Fintype.card_fin]
  have hcard1 : Fintype.card {i : Fin n // i ∈ T1} = Fintype.card {i : Fin n // i ∈ S1} := by
    simp [Fintype.card_coe, hT1_card, r]
  have hcard2 : Fintype.card {i : Fin n // i ∉ T1} = Fintype.card {i : Fin n // i ∉ S1} := by
    have hc1 := Fintype.card_subtype_compl (fun i : Fin n => i ∈ T1)
    have hc2 := Fintype.card_subtype_compl (fun i : Fin n => i ∈ S1)
    omega
  let e1 : {i : Fin n // i ∈ T1} ≃ {i : Fin n // i ∈ S1} := Fintype.equivOfCardEq hcard1
  let e2 : {i : Fin n // i ∉ T1} ≃ {i : Fin n // i ∉ S1} := Fintype.equivOfCardEq hcard2
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ T1)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S1)))
  have hσ_mem : ∀ i : Fin n, i.1 < r ↔ σ i ∈ S1 := by
    intro i
    by_cases hi : i ∈ T1
    · have hi' : i.1 < r := (Finset.mem_filter.mp hi).2
      have hσi : σ i = (e1 ⟨i, hi⟩ : Fin n) := by
        simp [σ, Equiv.sumCompl_symm_apply_of_pos hi]
      rw [hσi]
      exact ⟨fun _ => (e1 ⟨i, hi⟩).2, fun _ => hi'⟩
    · have hi' : ¬ i.1 < r := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hσi : σ i = (e2 ⟨i, hi⟩ : Fin n) := by
        simp [σ, Equiv.sumCompl_symm_apply_of_neg hi]
      rw [hσi]
      exact ⟨fun h => absurd h hi', fun h => absurd h (e2 ⟨i, hi⟩).2⟩
  let Pσ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if i = σ j then (1 : ℂ) else 0
  have hPσ_star : star Pσ = Matrix.of fun i j => if σ i = j then (1 : ℂ) else 0 := by
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Pσ, Matrix.of_apply]
    by_cases h : j = σ i
    · rw [if_pos h, if_pos h.symm, star_one]
    · rw [if_neg h, if_neg (Ne.symm h), star_zero]
  have hPσ1 : star Pσ * Pσ = 1 := by
    ext i j
    rw [hPσ_star, Matrix.mul_apply, Matrix.one_apply]
    simp only [Pσ, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases h : i = j
      · subst h; simp
      · have hne : σ i ≠ σ j := fun h' => h (σ.injective h')
        simp [h, hne]
    · intro k _ hk
      rw [if_neg (Ne.symm hk), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPσ2 : Pσ * star Pσ = 1 := by
    ext i j
    rw [hPσ_star, Matrix.mul_apply, Matrix.one_apply]
    simp only [Pσ, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases h : i = j
      · subst h; simp
      · simp [h]
    · intro k _ hk
      have hne : i ≠ σ k := fun h' => hk (by rw [h', σ.symm_apply_apply])
      rw [if_neg hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPσ_diag : Pσ * canonicalProj n r * star Pσ = D := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Pσ, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · rw [if_pos (σ.apply_symm_apply i).symm, one_mul, Matrix.mul_apply, hPσ_star]
      simp only [canonicalProj, Matrix.diagonal_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (σ.symm i)]
      · rw [if_pos rfl, σ.apply_symm_apply]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl]
          dsimp only [D]
          rw [Matrix.diagonal_apply_eq]
          simp only [Function.comp_apply, mul_one]
          change (if (σ.symm i).1 < r then (1 : ℂ) else 0) = (hH.eigenvalues i : ℂ)
          by_cases hlt : (σ.symm i).1 < r
          · rw [if_pos hlt]
            have hmem : i ∈ S1 := by
              have := (hσ_mem (σ.symm i)).mp hlt
              rwa [σ.apply_symm_apply] at this
            rw [(Finset.mem_filter.mp hmem).2, Complex.ofReal_one]
          · rw [if_neg hlt]
            have hnot : i ∉ S1 := by
              intro hmem
              apply hlt
              rw [hσ_mem (σ.symm i), σ.apply_symm_apply]
              exact hmem
            have hne1 : hH.eigenvalues i ≠ 1 := fun h1 => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            rcases heig i with h0 | h1
            · rw [h0, Complex.ofReal_zero]
            · exact absurd h1 hne1
        · rw [if_neg hij, mul_zero]
          dsimp only [D]
          rw [Matrix.diagonal_apply_ne _ hij]
      · intro k _ hk
        rw [if_neg (Ne.symm hk), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      have hne : i ≠ σ k := fun h' => hk (by rw [h', σ.symm_apply_apply])
      rw [if_neg hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  let V : Matrix (Fin n) (Fin n) ℂ := U * Pσ
  refine ⟨r, V, hr_le, ?_, ?_, ?_⟩
  · rw [show V = U * Pσ from rfl, star_mul]
    calc star Pσ * star U * (U * Pσ) = star Pσ * (star U * U) * Pσ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUstarU, Matrix.mul_one, hPσ1]
  · rw [show V = U * Pσ from rfl, star_mul]
    calc U * Pσ * (star Pσ * star U) = U * (Pσ * star Pσ) * star U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPσ2, Matrix.mul_one, hUU]
  · rw [show V = U * Pσ from rfl, star_mul]
    calc U * Pσ * canonicalProj n r * (star Pσ * star U)
        = U * (Pσ * canonicalProj n r * star Pσ) * star U := by simp only [Matrix.mul_assoc]
      _ = U * D * star U := by rw [hPσ_diag]
      _ = P := hPeq.symm

private lemma part3 :
    ∀ (U : Type) [CStarAlgebra U] (x y z : U),
      IsUniversalTrigCStar U x y z →
      (∃ (ev : U →⋆ₐ[ℂ] ℂ) (ι : ℂ →⋆ₐ[ℂ] U) (H : I01 → U →⋆ₐ[ℂ] U),
        (∀ c : ℂ, ι c = algebraMap ℂ U c) ∧
        ev.comp ι = StarAlgHom.id ℂ ℂ ∧
        H ⟨0, by norm_num⟩ = ι.comp ev ∧
        H ⟨1, by norm_num⟩ = StarAlgHom.id ℂ U ∧
        ∀ a : U, Continuous (fun t : I01 => H t a)) ∧
      (∀ (n : ℕ) (p : Matrix (Fin n) (Fin n) U),
        p * p = p → star p = p →
        ∃! r : ℕ, r ≤ n ∧
          ∃ γ : I01 → Matrix (Fin n) (Fin n) U,
            Continuous γ ∧
            (∀ t, γ t * γ t = γ t ∧ star (γ t) = γ t) ∧
            γ ⟨0, by norm_num⟩ = p ∧
            γ ⟨1, by norm_num⟩ = canonicalProj n r) ∧
      (∀ (n r₁ r₂ : ℕ), r₁ ≤ n → r₂ ≤ n →
        ((∃ v : Matrix (Fin n) (Fin n) U,
            star v * v = canonicalProj n r₁ ∧ v * star v = canonicalProj n r₂) ↔
          r₁ = r₂)) ∧
      (∀ (n : ℕ) (w : Matrix (Fin n) (Fin n) U),
        star w * w = 1 → w * star w = 1 →
        ∃ γ : I01 → Matrix (Fin n) (Fin n) U,
          Continuous γ ∧
          (∀ t, star (γ t) * γ t = 1 ∧ γ t * star (γ t) = 1) ∧
          γ ⟨0, by norm_num⟩ = 1 ∧
          γ ⟨1, by norm_num⟩ = w) := by
  intro U _ x y z hU
  obtain ⟨-, -, -, e, -, -, -⟩ := universal_equiv hU
  let ev : U →⋆ₐ[ℂ] ℂ :=
    { toFun := fun a => e a ⟨0, by norm_num⟩
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul]
      map_zero' := by simp
      map_add' := fun a b => by simp [map_add]
      commutes' := fun c => by
        change (e (algebraMap ℂ U c)) ⟨0, by norm_num⟩ = c
        rw [AlgHomClass.commutes]
        rfl
      map_star' := fun a => by simp [map_star] }
  let ι : ℂ →⋆ₐ[ℂ] U :=
    { toFun := algebraMap ℂ U
      map_one' := map_one _
      map_mul' := map_mul _
      map_zero' := map_zero _
      map_add' := map_add _
      commutes' := fun _ => rfl
      map_star' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul, star_one] }
  let scaleMap : I01 → C(I1, I1) := fun s =>
    ⟨fun t => ⟨s.1 * t.1, by
        constructor
        · nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]
        · nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩, by
      exact (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  let H : I01 → U →⋆ₐ[ℂ] U := fun s =>
    e.symm.toStarAlgHom.comp ((ContinuousMap.compStarAlgHom' ℂ ℂ (scaleMap s)).comp e.toStarAlgHom)
  have hev_ι : ev.comp ι = StarAlgHom.id ℂ ℂ := by
    ext c
    change e (algebraMap ℂ U c) ⟨0, by norm_num⟩ = c
    rw [AlgHomClass.commutes]
    rfl
  have hH0 : H ⟨0, by norm_num⟩ = ι.comp ev := by
    ext a
    apply e.injective
    ext t
    change e (e.symm ((e a).comp (scaleMap ⟨0, by norm_num⟩))) t =
      e (algebraMap ℂ U (e a ⟨0, by norm_num⟩)) t
    rw [e.apply_symm_apply, AlgHomClass.commutes]
    have h0 : scaleMap ⟨0, by norm_num⟩ t = ⟨0, by norm_num⟩ := by
      ext
      simp [scaleMap]
    change e a (scaleMap ⟨0, by norm_num⟩ t) = e a ⟨0, by norm_num⟩
    rw [h0]
  have hH1 : H ⟨1, by norm_num⟩ = StarAlgHom.id ℂ U := by
    ext a
    apply e.injective
    ext t
    change e (e.symm ((e a).comp (scaleMap ⟨1, by norm_num⟩))) t = e a t
    rw [e.apply_symm_apply]
    have h1 : scaleMap ⟨1, by norm_num⟩ t = t := by
      ext
      simp [scaleMap]
    change e a (scaleMap ⟨1, by norm_num⟩ t) = e a t
    rw [h1]
  have hstarAlgHom_cont : ∀ {A B : Type} [CStarAlgebra A] [CStarAlgebra B] (φ : StarAlgHom ℂ A B),
      Continuous φ := by
    intro A B _ _ φ
    refine Metric.continuous_iff.mpr fun a ε hε => ⟨ε, hε, fun b hab => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    calc ‖φ (b - a)‖ ≤ ‖b - a‖ := NonUnitalStarAlgHom.norm_apply_le φ (b - a)
      _ = dist b a := (dist_eq_norm b a).symm
      _ < ε := hab
  have hH_cont : ∀ a : U, Continuous (fun s : I01 => H s a) := by
    intro a
    have hc1 : Continuous (fun s : I01 => (e a).comp (scaleMap s)) := by
      refine ContinuousMap.continuous_of_continuous_uncurry
        (fun s : I01 => (e a).comp (scaleMap s)) ?_
      have harg : Continuous fun p : I01 × I1 => scaleMap p.1 p.2 := by
        exact ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      exact (e a).continuous.comp harg
    exact (hstarAlgHom_cont e.symm.toStarAlgHom).comp hc1
  have hev_cont : Continuous ev := hstarAlgHom_cont ev
  have hι_cont : Continuous ι := hstarAlgHom_cont ι
  refine ⟨⟨ev, ι, H, fun _ => rfl, hev_ι, hH0, hH1, hH_cont⟩, ?_, ?_, ?_⟩
  · intro n p hp1 hp2
    let p0 : Matrix (Fin n) (Fin n) ℂ := p.map ev
    have hp0_1 : p0 * p0 = p0 := by
      rw [← matrix_map_mul ev, hp1]
    have hp0_2 : star p0 = p0 := by
      rw [← matrix_map_star ev, hp2]
    obtain ⟨r, V, hr_le, hV1, hV2, hVconj⟩ := proj_conj_canonicalProj hp0_1 hp0_2
    obtain ⟨γV, hγV_cont, hγV_unit, hγV0, hγV1⟩ := unitary_path_to_one_complex n V hV1 hV2
    let rev : I01 → I01 := fun t => ⟨1 - t.1, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩
    have hrev_cont : Continuous rev := by
      exact (continuous_const.sub continuous_subtype_val).subtype_mk _
    let γ1 : I01 → Matrix (Fin n) (Fin n) U := fun t => p.map (H (rev t))
    have hγ1_cont : Continuous γ1 :=
      continuous_pi fun i => continuous_pi fun j => (hH_cont (p i j)).comp hrev_cont
    have hγ1_proj : ∀ t : I01, γ1 t * γ1 t = γ1 t ∧ star (γ1 t) = γ1 t := fun t =>
      ⟨by dsimp only [γ1]; rw [← matrix_map_mul (H (rev t)), hp1],
       by dsimp only [γ1]; rw [← matrix_map_star (H (rev t)), hp2]⟩
    have hγ1_0 : γ1 ⟨0, by norm_num⟩ = p := by
      have hrev0 : rev ⟨0, by norm_num⟩ = ⟨1, by norm_num⟩ := by ext; simp [rev]
      ext i j
      change H (rev ⟨0, by norm_num⟩) (p i j) = p i j
      rw [hrev0, hH1]
      rfl
    have hγ1_1 : γ1 ⟨1, by norm_num⟩ = p0.map ι := by
      have hrev1 : rev ⟨1, by norm_num⟩ = ⟨0, by norm_num⟩ := by ext; simp [rev]
      ext i j
      change H (rev ⟨1, by norm_num⟩) (p i j) = ι (ev (p i j))
      rw [hrev1, hH0]
      rfl
    let γ2C : I01 → Matrix (Fin n) (Fin n) ℂ := fun t =>
      γV (rev t) * canonicalProj n r * star (γV (rev t))
    let γ2 : I01 → Matrix (Fin n) (Fin n) U := fun t => (γ2C t).map ι
    have hγ2C_cont : Continuous γ2C := by
      have h1 : Continuous (fun t : I01 => γV (rev t)) := hγV_cont.comp hrev_cont
      exact (h1.mul continuous_const).mul h1.star
    have hγ2_cont : Continuous γ2 :=
      continuous_pi fun i => continuous_pi fun j =>
        hι_cont.comp ((continuous_apply j).comp ((continuous_apply i).comp hγ2C_cont))
    have hcp_proj : canonicalProj (U := ℂ) n r * canonicalProj n r = canonicalProj n r ∧
        star (canonicalProj (U := ℂ) n r) = canonicalProj n r := by
      constructor
      · ext i j
        by_cases h : i = j
        · subst h
          by_cases hlt : i.1 < r <;> simp [canonicalProj, hlt]
        · simp [canonicalProj, h]
      · ext i j
        by_cases h : i = j
        · subst h
          by_cases hlt : i.1 < r <;> simp [canonicalProj, hlt]
        · simp [canonicalProj, h, Ne.symm h]
    have hγ2_proj : ∀ t : I01, γ2 t * γ2 t = γ2 t ∧ star (γ2 t) = γ2 t := by
      intro t
      have hC1 : γ2C t * γ2C t = γ2C t := by
        dsimp only [γ2C]
        calc γV (rev t) * canonicalProj n r * star (γV (rev t)) *
              (γV (rev t) * canonicalProj n r * star (γV (rev t)))
            = γV (rev t) * canonicalProj n r * (star (γV (rev t)) * γV (rev t)) *
              canonicalProj n r * star (γV (rev t)) := by simp only [Matrix.mul_assoc]
          _ = γV (rev t) * (canonicalProj n r * canonicalProj n r) * star (γV (rev t)) := by
              rw [(hγV_unit (rev t)).1, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
          _ = γV (rev t) * canonicalProj n r * star (γV (rev t)) := by rw [hcp_proj.1]
      have hC2 : star (γ2C t) = γ2C t := by
        dsimp only [γ2C]
        rw [star_mul, star_mul, star_star, hcp_proj.2, Matrix.mul_assoc]
      exact ⟨by dsimp only [γ2]; rw [← matrix_map_mul ι, hC1],
             by dsimp only [γ2]; rw [← matrix_map_star ι, hC2]⟩
    have hγ2_0 : γ2 ⟨0, by norm_num⟩ = p0.map ι := by
      have hrev0 : rev ⟨0, by norm_num⟩ = ⟨1, by norm_num⟩ := by ext; simp [rev]
      dsimp only [γ2, γ2C]
      rw [hrev0, hγV1, hVconj]
    have hγ2_1 : γ2 ⟨1, by norm_num⟩ = canonicalProj n r := by
      have hrev1 : rev ⟨1, by norm_num⟩ = ⟨0, by norm_num⟩ := by ext; simp [rev]
      dsimp only [γ2, γ2C]
      rw [hrev1, hγV0, star_one, Matrix.one_mul, Matrix.mul_one, matrix_map_canonicalProj]
    obtain ⟨γ, hγ_cont, hγ0, hγ1, hγ_mem⟩ :=
      concat_paths γ1 γ2 hγ1_cont hγ2_cont (hγ1_1.trans hγ2_0.symm)
    refine ⟨r, ⟨hr_le, γ, hγ_cont, fun t => ?_, hγ0.trans hγ1_0, hγ1.trans hγ2_1⟩, ?_⟩
    · rcases hγ_mem t with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [hs]; exact hγ1_proj s
      · rw [hs]; exact hγ2_proj s
    · rintro r' ⟨hr'_le, γ', hγ'_cont, hγ'_proj, hγ'_0, hγ'_1⟩
      let trF : I01 → ℂ := fun t => Matrix.trace ((γ' t).map ev)
      have htrF_cont : Continuous trF :=
        continuous_finsetSum _ fun i _ =>
          hev_cont.comp ((continuous_apply i).comp ((continuous_apply i).comp hγ'_cont))
      have htrF_nat : ∀ t : I01, ∃ k : ℕ, trF t = (k : ℂ) := fun t =>
        trace_proj_nat
          (by rw [← matrix_map_mul ev, (hγ'_proj t).1])
          (by rw [← matrix_map_star ev, (hγ'_proj t).2])
      let A : Set I01 := {t : I01 | trF t = trF ⟨0, by norm_num⟩}
      have hA_closed : IsClosed A := isClosed_eq htrF_cont continuous_const
      have hA_open : IsOpen A := by
        have hEq : A = {t : I01 | dist (trF t) (trF ⟨0, by norm_num⟩) < 1} := by
          ext t
          constructor
          · intro ht
            rw [Set.mem_ofPred_eq] at ht ⊢
            rw [ht, dist_self]
            exact zero_lt_one
          · intro ht
            rw [Set.mem_ofPred_eq] at ht ⊢
            obtain ⟨k1, hk1⟩ := htrF_nat t
            obtain ⟨k0, hk0⟩ := htrF_nat ⟨0, by norm_num⟩
            rw [hk1, hk0] at ht ⊢
            have hdist : |(k1 : ℝ) - (k0 : ℝ)| < 1 := by
              have : dist (k1 : ℂ) (k0 : ℂ) = |(k1 : ℝ) - (k0 : ℝ)| := by
                rw [Complex.dist_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
                  ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              rwa [← this]
            have hkeq : k1 = k0 := by
              have h1 : -1 < (k1 : ℝ) - (k0 : ℝ) := (abs_lt.mp hdist).1
              have h2 : (k1 : ℝ) - (k0 : ℝ) < 1 := (abs_lt.mp hdist).2
              have h3 : (k1 : ℤ) - (k0 : ℤ) = 0 := by
                have hi1 : (-1 : ℤ) < (k1 : ℤ) - (k0 : ℤ) := by exact_mod_cast h1
                have hi2 : (k1 : ℤ) - (k0 : ℤ) < (1 : ℤ) := by exact_mod_cast h2
                omega
              omega
            rw [hkeq]
        rw [hEq]
        exact isOpen_lt (htrF_cont.dist continuous_const) continuous_const
      have _ : ConnectedSpace I01 :=
        isConnected_iff_connectedSpace.mp (isConnected_Icc (show (0 : ℝ) ≤ 1 by norm_num))
      have hA_univ : A = Set.univ :=
        IsClopen.eq_univ ⟨hA_closed, hA_open⟩ ⟨⟨0, by norm_num⟩, rfl⟩
      have htr_eq : trF ⟨1, by norm_num⟩ = trF ⟨0, by norm_num⟩ := by
        have : (⟨1, by norm_num⟩ : I01) ∈ A := by rw [hA_univ]; trivial
        exact this
      have htr_r' : trF ⟨1, by norm_num⟩ = (r' : ℂ) := by
        dsimp only [trF]
        rw [hγ'_1, matrix_map_canonicalProj, trace_canonicalProj hr'_le]
      have htr_r : trF ⟨0, by norm_num⟩ = (r : ℂ) := by
        dsimp only [trF]
        rw [hγ'_0]
        change Matrix.trace p0 = (r : ℂ)
        rw [← hVconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV1, Matrix.one_mul,
          trace_canonicalProj hr_le]
      have hcast : (r' : ℂ) = (r : ℂ) := htr_r'.symm.trans (htr_eq.trans htr_r)
      exact Nat.cast_injective hcast
  · intro n r₁ r₂ hr₁ hr₂
    constructor
    · rintro ⟨v, hv1, hv2⟩
      have htr1 : Matrix.trace (star (v.map ev) * (v.map ev)) = (r₁ : ℂ) := by
        have h1 : star (v.map ev) * (v.map ev) = canonicalProj (U := ℂ) n r₁ := by
          rw [← matrix_map_star ev, ← matrix_map_mul ev,
            hv1, matrix_map_canonicalProj]
        rw [h1, trace_canonicalProj hr₁]
      have htr2 : Matrix.trace ((v.map ev) * star (v.map ev)) = (r₂ : ℂ) := by
        have h2 : (v.map ev) * star (v.map ev) = canonicalProj (U := ℂ) n r₂ := by
          rw [← matrix_map_star ev, ← matrix_map_mul ev,
            hv2, matrix_map_canonicalProj]
        rw [h2, trace_canonicalProj hr₂]
      have hcast : (r₁ : ℂ) = (r₂ : ℂ) := by
        rw [← htr1, ← htr2, Matrix.trace_mul_comm]
      exact Nat.cast_injective hcast
    · rintro rfl
      refine ⟨canonicalProj n r₁, ?_, ?_⟩
      · ext i j
        by_cases h : i = j
        · subst h
          by_cases hlt : i.1 < r₁ <;>
            simp [canonicalProj, Matrix.star_eq_conjTranspose, hlt]
        · simp [canonicalProj, Matrix.star_eq_conjTranspose, h]
      · ext i j
        by_cases h : i = j
        · subst h
          by_cases hlt : i.1 < r₁ <;>
            simp [canonicalProj, Matrix.star_eq_conjTranspose, hlt]
        · simp [canonicalProj, Matrix.star_eq_conjTranspose, h]
  · intro n w hw1 hw2
    let w0 : Matrix (Fin n) (Fin n) ℂ := w.map ev
    have hw0_1 : star w0 * w0 = 1 := by
      rw [← matrix_map_star ev, ← matrix_map_mul ev, hw1, matrix_map_one]
    have hw0_2 : w0 * star w0 = 1 := by
      rw [← matrix_map_star ev, ← matrix_map_mul ev, hw2, matrix_map_one]
    obtain ⟨γC, hγC_cont, hγC_unit, hγC0, hγC1⟩ := unitary_path_to_one_complex n w0 hw0_1 hw0_2
    let γ1 : I01 → Matrix (Fin n) (Fin n) U := fun t => (γC t).map ι
    have hγ1_cont : Continuous γ1 :=
      continuous_pi fun i => continuous_pi fun j =>
        hι_cont.comp ((continuous_apply j).comp ((continuous_apply i).comp hγC_cont))
    have hγ1_unit : ∀ t : I01, star (γ1 t) * γ1 t = 1 ∧ γ1 t * star (γ1 t) = 1 := fun t =>
      ⟨by dsimp only [γ1]; rw [← matrix_map_star ι, ← matrix_map_mul ι, (hγC_unit t).1, matrix_map_one],
       by dsimp only [γ1]; rw [← matrix_map_star ι, ← matrix_map_mul ι, (hγC_unit t).2, matrix_map_one]⟩
    have hγ1_0 : γ1 ⟨0, by norm_num⟩ = 1 := by
      dsimp only [γ1]
      rw [hγC0, matrix_map_one]
    have hγ1_1 : γ1 ⟨1, by norm_num⟩ = w0.map ι := by
      dsimp only [γ1]
      rw [hγC1]
    let γ2 : I01 → Matrix (Fin n) (Fin n) U := fun t => w.map (H t)
    have hγ2_cont : Continuous γ2 :=
      continuous_pi fun i => continuous_pi fun j => hH_cont (w i j)
    have hγ2_unit : ∀ t : I01, star (γ2 t) * γ2 t = 1 ∧ γ2 t * star (γ2 t) = 1 := fun t =>
      ⟨by dsimp only [γ2]; rw [← matrix_map_star (H t), ← matrix_map_mul (H t), hw1, matrix_map_one],
       by dsimp only [γ2]; rw [← matrix_map_star (H t), ← matrix_map_mul (H t), hw2, matrix_map_one]⟩
    have hγ2_0 : γ2 ⟨0, by norm_num⟩ = w0.map ι := by
      ext i j
      change H ⟨0, by norm_num⟩ (w i j) = ι (ev (w i j))
      rw [hH0]
      rfl
    have hγ2_1 : γ2 ⟨1, by norm_num⟩ = w := by
      ext i j
      change H ⟨1, by norm_num⟩ (w i j) = w i j
      rw [hH1]
      rfl
    obtain ⟨γ, hγ_cont, hγ0, hγ1, hγ_mem⟩ :=
      concat_paths γ1 γ2 hγ1_cont hγ2_cont (hγ1_1.trans hγ2_0.symm)
    refine ⟨γ, hγ_cont, fun t => ?_, hγ0.trans hγ1_0, hγ1.trans hγ2_1⟩
    rcases hγ_mem t with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs]; exact hγ1_unit s
    · rw [hs]; exact hγ2_unit s

private lemma part4 :
    ¬ ∃ (U : Type) (s : CStarAlgebra U),
        let _ : CStarAlgebra U := s
        ∃ x y z : U, relationsUnbounded x y z ∧
          ∀ (B : Type) [CStarAlgebra B] (a b c : B),
            relationsUnbounded a b c →
              ∃ f : StarAlgHom ℂ U B, f x = a ∧ f y = b ∧ f z = c := by
  rintro ⟨U, s, x, y, z, -, huniv⟩
  let c : ℂ := ((‖z‖ + 1 : ℝ) : ℂ) * Complex.I
  have hc : relationsUnbounded (0 : ℂ) 0 c := by
    refine ⟨mul_zero 0, star_zero _, mul_zero 0, star_zero _, by simp, by simp, ?_⟩
    simp [c]
  obtain ⟨f, -, -, hfz⟩ := huniv ℂ 0 0 c hc
  have hle : ‖f z‖ ≤ ‖z‖ := NonUnitalStarAlgHom.norm_apply_le f z
  have hnorm_c : ‖c‖ = ‖z‖ + 1 := by
    dsimp only [c]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hfz, hnorm_c] at hle
  linarith

end OMA.Mo439360C2

theorem OMA.solution : type_of% @OMA.S_mo_439360_c2.main :=
  ⟨OMA.Mo439360C2.part1, OMA.Mo439360C2.part2, OMA.Mo439360C2.part3, OMA.Mo439360C2.part4⟩
