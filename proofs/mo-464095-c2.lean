import OMAStatements.S_mo_464095_c2

open OMA.S_mo_464095_c2
open scoped TensorProduct

private theorem torsorComparison {A : Type} [CommRing A] [Algebra ℝ A]
    (σ : A ≃ₐ[ℝ] A) (dim : Module.finrank ℝ A = 2)
    (u v : A) (hu : σ u = -u) (hv : v * u = 1) :
    ∃ e : (A ⊗[ℝ] A) ≃ₗ[ℝ] A × A, ∀ x y : A, e (x ⊗ₜ[ℝ] y) = (x*y, x*σ y) := by
  let m : A ⊗[ℝ] A →ₗ[ℝ] A := TensorProduct.lift (LinearMap.mul ℝ A)
  let can : A ⊗[ℝ] A →ₗ[ℝ] A × A :=
    m.prod (m.comp (TensorProduct.map LinearMap.id σ.toLinearMap))
  have formula (x y : A) : can (x ⊗ₜ[ℝ] y) = (x*y, x*σ y) := by
    change (m (x ⊗ₜ[ℝ] y), m (TensorProduct.map LinearMap.id σ.toLinearMap (x ⊗ₜ[ℝ] y))) = _
    rw [TensorProduct.map_tmul]
    simp only [m, TensorProduct.lift.tmul]
    rfl
  have half (t : A) : (1 / 2 : ℝ) • (t + t) = t := by
    rw [← two_smul ℝ t, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  have onto : Function.Surjective can := by
    rintro ⟨x, y⟩
    refine ⟨(1 / 2 : ℝ) • (((x + y) ⊗ₜ[ℝ] (1 : A)) + (((x - y) * v) ⊗ₜ[ℝ] u)), ?_⟩
    rw [map_smul, map_add, formula, formula, map_one, hu, mul_neg, mul_assoc, hv, mul_one, mul_one]
    apply Prod.ext
    · change (1 / 2 : ℝ) • ((x + y) + (x - y)) = x
      rw [show (x + y) + (x - y) = x + x by abel, half]
    · change (1 / 2 : ℝ) • ((x + y) + -(x - y)) = y
      rw [show (x + y) + -(x - y) = y + y by abel, half]
  have : Module.Finite ℝ A := Module.finite_of_finrank_pos (by rw [dim]; decide)
  have : Module.Finite ℝ (A ⊗[ℝ] A) :=
    Module.finite_of_finrank_pos (by rw [Module.finrank_tensorProduct, dim]; decide)
  have deq : Module.finrank ℝ (A ⊗[ℝ] A) = Module.finrank ℝ (A × A) := by
    rw [Module.finrank_tensorProduct, Module.finrank_prod, dim]
  have inj : Function.Injective can :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank deq).mpr onto
  exact ⟨LinearEquiv.ofBijective can ⟨inj, onto⟩, formula⟩

private theorem splitDim : Module.finrank ℝ (ℝ × ℝ) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

private theorem splitTest : TwoTorsor exchange := by
  refine ⟨inferInstance, splitDim, fun _ => rfl, ?_,
    torsorComparison exchange splitDim (1,-1) (1,-1) ?_ ?_⟩
  · rintro ⟨x, y⟩
    change (y, x) = (x, y) ↔ ∃ r : ℝ, (r, r) = (x, y)
    constructor
    · intro h
      exact ⟨x, Prod.ext rfl (Prod.mk.inj h).2⟩
    · rintro ⟨r, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
  · change ((-1, 1) : ℝ × ℝ) = (-1, - -1)
    rw [neg_neg]
  · apply Prod.ext <;> norm_num

private theorem complexTest : TwoTorsor Complex.conjAe := by
  have dim : Module.finrank ℝ ℂ = 2 := Complex.equivRealProdLm.finrank_eq.trans splitDim
  refine ⟨Module.Finite.equiv Complex.equivRealProdLm.symm, dim,
    fun z => Complex.conj_conj z, ?_,
    torsorComparison Complex.conjAe dim Complex.I (-Complex.I) Complex.conj_I ?_⟩
  · intro z
    change (starRingEnd ℂ) z = z ↔ ∃ r : ℝ, (r : ℂ) = z
    exact ⟨fun h => ⟨z.re, Complex.conj_eq_iff_re.mp h⟩, by
      rintro ⟨r, rfl⟩
      exact Complex.conj_ofReal r⟩
  · rw [neg_mul, Complex.I_mul_I, neg_neg]

private theorem noRealSection : ¬ Nonempty (ℂ →ₐ[ℝ] ℝ) := by
  rintro ⟨f⟩
  have eq := congrArg f Complex.I_mul_I
  rw [map_mul, map_neg, map_one] at eq
  nlinarith [sq_nonneg (f Complex.I)]

private theorem complexStructure (Y : Graded ℂ) :
    ∃ j : Hom Y Y, compose j j = -identity Y := by
  refine ⟨fun _ => Complex.I • LinearMap.id, ?_⟩
  funext n
  apply LinearMap.ext
  intro x
  change Complex.I • (Complex.I • x) = -x
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

private theorem obstruction : ¬ HasAdditiveEmbedding (ℝ × ℝ) ℂ := by
  rintro ⟨F, e, unit, comp⟩
  let X : Graded (ℝ × ℝ) := { V := fun _ => ℝ × ℝ }
  obtain ⟨j, hj⟩ := complexStructure (F X)
  obtain ⟨u, rfl⟩ := (e X X).surjective j
  have square : compose u u = -identity X := by
    apply (e X X).injective
    rw [comp, map_neg, unit, hj]
  let L : (ℝ × ℝ) →ₗ[ℝ × ℝ] (ℝ × ℝ) := u 0
  have squareOne : L (L 1) = -1 := DFunLike.congr_fun (congrFun square 0) (1 : ℝ × ℝ)
  have h : L 1 * L 1 = -(1 : ℝ × ℝ) := by
    calc
      _ = L ((L 1) • (1 : ℝ × ℝ)) := (map_smul L (L 1) (1 : ℝ × ℝ)).symm
      _ = _ := by rw [smul_eq_mul, mul_one]; exact squareOne
  have bad : (L 1).1 * (L 1).1 = -1 := congrArg Prod.fst h
  nlinarith [sq_nonneg (L 1).1]

theorem OMA.solution : type_of% @OMA.S_mo_464095_c2.main := by
  exact ⟨splitTest, complexTest, ⟨AlgHom.fst ℝ ℝ ℝ⟩, noRealSection, obstruction⟩
