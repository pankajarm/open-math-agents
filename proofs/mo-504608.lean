import OMAStatements.S_mo_504608

namespace OMA.S_mo_504608

/-! ### Basis vectors and helper lemmas -/

private def latE1 {g : ℕ} (i : Fin g) : Lattice g :=
  (fun j => if j = i then 1 else 0, fun _ => 0)

private def latE2 {g : ℕ} (i : Fin g) : Lattice g :=
  (fun _ => 0, fun j => if j = i then 1 else 0)

private def realE1 {g : ℕ} (i : Fin g) : RealH1 g :=
  (fun j => if j = i then 1 else 0, fun _ => 0)

private def realE2 {g : ℕ} (i : Fin g) : RealH1 g :=
  (fun _ => 0, fun j => if j = i then 1 else 0)

private lemma embed_latE1 {g : ℕ} (i : Fin g) : embedLattice g (latE1 i) = realE1 i := by
  ext j
  · simp only [embedLattice, AddMonoidHom.coe_mk, ZeroHom.coe_mk, latE1, realE1]
    split_ifs <;> simp
  · simp [embedLattice, latE1, realE1]

private lemma embed_latE2 {g : ℕ} (i : Fin g) : embedLattice g (latE2 i) = realE2 i := by
  ext j
  · simp [embedLattice, latE2, realE2]
  · simp only [embedLattice, AddMonoidHom.coe_mk, ZeroHom.coe_mk, latE2, realE2]
    split_ifs <;> simp

private lemma sympFormZ_latE1 {g : ℕ} (x : Lattice g) (i : Fin g) :
    sympFormZ g x (latE1 i) = -x.2 i := by
  simp [sympFormZ, latE1]

private lemma sympFormZ_latE2 {g : ℕ} (x : Lattice g) (i : Fin g) :
    sympFormZ g x (latE2 i) = x.1 i := by
  simp [sympFormZ, latE2]

private lemma sympFormR_realE1 {g : ℕ} (x : RealH1 g) (i : Fin g) :
    sympFormR g x (realE1 i) = -x.2 i := by
  simp [sympFormR, realE1]

private lemma sympFormR_realE2 {g : ℕ} (x : RealH1 g) (i : Fin g) :
    sympFormR g x (realE2 i) = x.1 i := by
  simp [sympFormR, realE2]

private lemma lattice_decomp {g : ℕ} (y : Lattice g) :
    y = ∑ i : Fin g, (y.1 i • latE1 i + y.2 i • latE2 i) := by
  ext j
  · simp [Prod.fst_sum, Finset.sum_apply, latE1, latE2]; rfl
  · simp [Prod.snd_sum, Finset.sum_apply, latE1, latE2]; rfl

private lemma realH1_decomp {g : ℕ} (y : RealH1 g) :
    y = ∑ i : Fin g, (y.1 i • realE1 i + y.2 i • realE2 i) := by
  ext j
  · simp [Prod.fst_sum, Finset.sum_apply, realE1, realE2]
  · simp [Prod.snd_sum, Finset.sum_apply, realE1, realE2]

/-! ### Part 1: Alternation and skew-symmetry -/

private lemma part1 (g : ℕ) (x y : Lattice g) :
    sympFormZ g x x = 0 ∧ sympFormZ g x y = -sympFormZ g y x := by
  constructor
  · simp only [sympFormZ]
    refine Finset.sum_eq_zero fun i _ => by ring
  · simp only [sympFormZ, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

/-! ### Part 2: Bijectivity of `poincareMu g` -/

private def poincareMuInv (g : ℕ) (φ : H1CohomZ g) : Lattice g :=
  (fun i => φ (latE2 i), fun i => -φ (latE1 i))

private lemma part2 (g : ℕ) : Function.Bijective (poincareMu g) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨poincareMuInv g, ?_, ?_⟩
  · intro x
    ext i
    · change sympFormZ g x (latE2 i) = x.1 i
      exact sympFormZ_latE2 x i
    · change -sympFormZ g x (latE1 i) = x.2 i
      rw [sympFormZ_latE1]; ring
  · intro φ
    ext y
    conv_rhs => rw [lattice_decomp y]
    rw [map_sum]
    change sympFormZ g (poincareMuInv g φ) y = _
    simp only [sympFormZ, poincareMuInv, map_add, map_zsmul, zsmul_eq_mul, Int.cast_id]
    refine Finset.sum_congr rfl fun i _ => by ring

/-! ### Part 3: Unimodularity over `ℝ` -/

private noncomputable def sympDualRInv (g : ℕ) (φ : RealH1Cohom g) : RealH1 g :=
  (fun i => φ (realE2 i), fun i => -φ (realE1 i))

private lemma sympDualR_left_inv (g : ℕ) (v : RealH1 g) :
    sympDualRInv g (sympDualR g v) = v := by
  ext i
  · change sympFormR g v (realE2 i) = v.1 i
    exact sympFormR_realE2 v i
  · change -sympFormR g v (realE1 i) = v.2 i
    rw [sympFormR_realE1]; ring

private lemma sympDualR_right_inv (g : ℕ) (φ : RealH1Cohom g) :
    sympDualR g (sympDualRInv g φ) = φ := by
  ext y
  conv_rhs => rw [realH1_decomp y]
  rw [map_sum]
  change sympFormR g (sympDualRInv g φ) y = _
  simp only [sympFormR, sympDualRInv, map_add, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma part3 (g : ℕ) (φ : RealH1Cohom g) :
    φ ∈ integralDualSubgroup g ↔ ∃ x : Lattice g, sympDualR g (embedLattice g x) = φ := by
  constructor
  · intro hφ
    have h1 : ∀ i : Fin g, ∃ a : ℤ, φ (realE2 i) = a := fun i => by
      rw [← embed_latE2 i]; exact hφ (latE2 i)
    have h2 : ∀ i : Fin g, ∃ b : ℤ, φ (realE1 i) = b := fun i => by
      rw [← embed_latE1 i]; exact hφ (latE1 i)
    choose a ha using h1
    choose b hb using h2
    refine ⟨(a, fun i => -b i), ?_⟩
    have hv : embedLattice g (a, fun i => -b i) = sympDualRInv g φ := by
      ext i
      · simp [embedLattice, sympDualRInv, ha i]
      · simp [embedLattice, sympDualRInv, hb i]
    rw [hv, sympDualR_right_inv]
  · rintro ⟨x, rfl⟩ y
    refine ⟨sympFormZ g x y, ?_⟩
    change sympFormR g (embedLattice g x) (embedLattice g y) = (sympFormZ g x y : ℝ)
    simp [sympFormR, sympFormZ, embedLattice]

/-! ### Part 4: Principal polarization isomorphism `JacTorus g ≃+ DualJacTorus g` -/

private lemma sympDualR_mem_iff (g : ℕ) (v : RealH1 g) :
    sympDualR g v ∈ integralDualSubgroup g ↔ v ∈ latticeSubgroup g := by
  rw [part3 g (sympDualR g v)]
  constructor
  · rintro ⟨x, hx⟩
    have hv : embedLattice g x = v := by
      have := congrArg (sympDualRInv g) hx
      rwa [sympDualR_left_inv, sympDualR_left_inv] at this
    exact ⟨x, hv⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩

private lemma part4 (g : ℕ) :
    ∃ Φ : JacTorus g ≃+ DualJacTorus g,
      ∀ v : RealH1 g, Φ (QuotientAddGroup.mk v) = QuotientAddGroup.mk (sympDualR g v) := by
  let toF : JacTorus g →+ DualJacTorus g :=
    QuotientAddGroup.lift (latticeSubgroup g)
      ((QuotientAddGroup.mk' (integralDualSubgroup g)).comp (sympDualR g).toAddMonoidHom)
      (fun v hv => by
        change QuotientAddGroup.mk (sympDualR g v) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        exact (sympDualR_mem_iff g v).mpr hv)
  let invF : DualJacTorus g →+ JacTorus g :=
    QuotientAddGroup.lift (integralDualSubgroup g)
      ((QuotientAddGroup.mk' (latticeSubgroup g)).comp
        { toFun := sympDualRInv g
          map_zero' := by ext i <;> simp [sympDualRInv]
          map_add' := fun φ₁ φ₂ => by ext i <;> simp [sympDualRInv]; ring })
      (fun φ hφ => by
        change QuotientAddGroup.mk (sympDualRInv g φ) = 0
        rw [QuotientAddGroup.eq_zero_iff, ← sympDualR_mem_iff, sympDualR_right_inv]
        exact hφ)
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun q => QuotientAddGroup.induction_on q fun v => by
      change QuotientAddGroup.mk (sympDualRInv g (sympDualR g v)) = QuotientAddGroup.mk v
      rw [sympDualR_left_inv]
    right_inv := fun q => QuotientAddGroup.induction_on q fun φ => by
      change QuotientAddGroup.mk (sympDualR g (sympDualRInv g φ)) = QuotientAddGroup.mk φ
      rw [sympDualR_right_inv]
    map_add' := toF.map_add
  }, fun _ => rfl⟩

/-! ### Part 5 & Part 6: Abel-Jacobi basepoint independence and degree shift -/

private lemma abelJacobiExt_add_const {X : Type} {g : ℕ} (u : X → JacTorus g)
    (c : JacTorus g) (D : X →₀ ℤ) :
    abelJacobiExt (fun p => u p + c) D = abelJacobiExt u D + divDeg D • c := by
  induction D using Finsupp.induction with
  | zero => simp
  | single_add p n D _ _ ih =>
    rw [map_add, map_add, map_add, ih, add_zsmul]
    simp only [abelJacobiExt, divDeg, Finsupp.liftAddHom_apply_single,
      zmultiplesHom_apply, AddMonoidHom.id_apply, zsmul_add]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, ← add_assoc]
    congr 1
    exact add_comm _ _

private lemma part5 (X : Type) (g : ℕ) (u : X → JacTorus g) (c : JacTorus g) (D : X →₀ ℤ)
    (hD : divDeg D = 0) :
    abelJacobiExt (fun p => u p + c) D = abelJacobiExt u D := by
  rw [abelJacobiExt_add_const, hD, zero_zsmul, add_zero]

private lemma part6 (X : Type) (g : ℕ) (u : X → JacTorus g) (p₀ : X) (d : ℤ)
    (hu : u p₀ = 0) :
    ∃ e : { D : X →₀ ℤ // divDeg D = 0 } ≃ { D : X →₀ ℤ // divDeg D = d },
      ∀ D : { D : X →₀ ℤ // divDeg D = 0 },
        abelJacobiExt u (e D).val = abelJacobiExt u D.val := by
  refine ⟨{
    toFun := fun D => ⟨D.val + Finsupp.single p₀ d, by
      rw [map_add, D.2, zero_add]; simp [divDeg]⟩
    invFun := fun D => ⟨D.val - Finsupp.single p₀ d, by
      rw [map_sub, D.2]; simp [divDeg]⟩
    left_inv := fun D => Subtype.ext (by simp)
    right_inv := fun D => Subtype.ext (by simp)
  }, fun D => by
    simp [map_add, abelJacobiExt, hu]⟩

/-! ### Part 7 & Part 8: Concrete genus-1 and genus-2 checks -/

private lemma not_int_eq_half (n : ℤ) : (n : ℝ) ≠ (1 / 2 : ℝ) := by
  intro h
  have h2 : ((2 * n : ℤ) : ℝ) = (1 : ℝ) := by
    push_cast
    rw [h]
    ring
  have h2z : 2 * n = 1 := by exact_mod_cast h2
  omega

private lemma part7 :
    halfPeriod1 ≠ 0 ∧ halfPeriod1 + halfPeriod1 = 0 ∧
    QuotientAddGroup.mk (s := integralDualSubgroup 1)
      (sympDualR 1 (fun _ => (1 / 2 : ℝ), fun _ => (0 : ℝ))) ≠ 0 := by
  have hne : halfPeriod1 ≠ 0 := by
    intro h
    rw [halfPeriod1, QuotientAddGroup.eq_zero_iff] at h
    rcases h with ⟨x, hx⟩
    have h0 := congrFun (congrArg Prod.fst hx) 0
    exact not_int_eq_half (x.1 0) h0
  have h2 : halfPeriod1 + halfPeriod1 = 0 := by
    change QuotientAddGroup.mk ((fun _ => (1 / 2 : ℝ), fun _ => (0 : ℝ)) +
      (fun _ => (1 / 2 : ℝ), fun _ => (0 : ℝ))) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨(fun _ => 1, fun _ => 0), ?_⟩
    ext i
    · simp only [embedLattice, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_add, Pi.add_apply,
        Int.cast_one]
      ring
    · simp [embedLattice]
  have hdual : QuotientAddGroup.mk (s := integralDualSubgroup 1)
      (sympDualR 1 (fun _ => (1 / 2 : ℝ), fun _ => (0 : ℝ))) ≠ 0 := by
    intro h
    rw [QuotientAddGroup.eq_zero_iff] at h
    rcases h (latE2 0) with ⟨n, hn⟩
    rw [embed_latE2 0] at hn
    change sympFormR 1 (fun _ => (1 / 2 : ℝ), fun _ => (0 : ℝ)) (realE2 0) = (n : ℝ) at hn
    rw [sympFormR_realE2] at hn
    exact not_int_eq_half n hn.symm
  exact ⟨hne, h2, hdual⟩

private lemma part8 :
    poincareMu 1 (fun _ => 1, fun _ => 0) (fun _ => 0, fun _ => 1) = 1 ∧
    poincareMu 2
      (fun i => if i.val = 0 then 1 else 0, fun _ => 0)
      (fun _ => 0, fun i => if i.val = 0 then 1 else 0) = 1 := by
  constructor
  · simp [poincareMu, sympFormZ]
  · decide

end OMA.S_mo_504608

theorem OMA.solution : type_of% @OMA.S_mo_504608.main :=
  ⟨OMA.S_mo_504608.part1,
   OMA.S_mo_504608.part2,
   OMA.S_mo_504608.part3,
   OMA.S_mo_504608.part4,
   OMA.S_mo_504608.part5,
   OMA.S_mo_504608.part6,
   OMA.S_mo_504608.part7,
   OMA.S_mo_504608.part8⟩
