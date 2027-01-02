import OMAStatements.S_mo_331917_c2
import Mathlib

namespace OMA.P_mo_331917_c2

open OMA.S_mo_331917_c2


variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module ℚ_[p] V]
  (ρ : GalK K →* (V →ₗ[ℚ_[p]] V)) (j : ℤ)

lemma T1 (h : IsTwistedSubquotient p K V ρ j) :
    ∃ U : Subgroup (GalK K), IsOpen (U : Set (GalK K)) ∧ ∀ g ∈ U, ∀ v, ρ g v = cyc p K j g • v := by
  obtain ⟨X, _, _, W, φ, ho, hs, he⟩ := h
  refine ⟨⨅ x : X, MulAction.stabilizer (GalK K) x, ?_, ?_⟩
  · rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite ho
  · intro g hg v
    obtain ⟨f, rfl⟩ := hs v
    obtain ⟨h, h'⟩ := he g f
    rw [h']
    congr 2
    apply Subtype.ext
    funext x
    have : g⁻¹ • x = x := (Subgroup.inv_mem _ ((Subgroup.mem_iInf.1 hg) x) : g⁻¹ ∈ MulAction.stabilizer (GalK K) x)
    show f.1 (g⁻¹ • x) = f.1 x
    rw [this]

lemma cyc_mul (g h : GalK K) : cyc p K j (g * h) = cyc p K j g * cyc p K j h := by
  have : (g * h).toRingEquiv = g.toRingEquiv * h.toRingEquiv := rfl
  unfold cyc
  rw [this, map_mul, mul_zpow]; push_cast; rfl

lemma cyc_one : cyc p K j 1 = 1 := by
  have : (1 : GalK K).toRingEquiv = 1 := rfl
  unfold cyc
  rw [this, map_one, one_zpow]; simp

lemma cyc_ne (g : GalK K) : cyc p K j g ≠ 0 := fun h => by
  have := cyc_mul p K j g g⁻¹
  rw [h, mul_inv_cancel, cyc_one, zero_mul] at this
  exact one_ne_zero this

/-- the untwisted representation -/
noncomputable def sg : GalK K →* (V →ₗ[ℚ_[p]] V) where
  toFun g := (cyc p K j g)⁻¹ • ρ g
  map_one' := by rw [cyc_one, map_one, inv_one, one_smul]
  map_mul' g h := by
    rw [cyc_mul, map_mul, mul_inv, smul_mul_smul_comm]

lemma abs (G F V : Type) [Group G] [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] (σ : G →* (V →ₗ[F] V))
    [Finite (G ⧸ σ.ker)] : ∃ (X : Type) (_ : Finite X) (_ : MulAction G X) (Φ : (X → F) →ₗ[F] V),
      (∀ x : X, σ.ker ≤ MulAction.stabilizer G x) ∧ Function.Surjective Φ ∧ ∀ (g : G) f, σ g (Φ f) = Φ fun x => f (g⁻¹ • x) := by
  have : Fintype (G ⧸ σ.ker) := Fintype.ofFinite _
  let b := Module.finBasis F V
  obtain ⟨T, hT0⟩ : ∃ T : G ⧸ σ.ker → (V →ₗ[F] V), ∀ a : G, T (a : G ⧸ σ.ker) = σ a := by
    refine ⟨fun q => σ q.out, fun a => ?_⟩
    have h : (((a : G ⧸ σ.ker).out : G) : G ⧸ σ.ker) = a := QuotientGroup.out_eq' _
    have h2 := (MonoidHom.mem_ker).1 (QuotientGroup.eq.1 h)
    have h3 : a = (a : G ⧸ σ.ker).out * ((a : G ⧸ σ.ker).out⁻¹ * a) := by group
    conv_rhs => rw [h3, map_mul, h2, mul_one]
  have hT : ∀ (g : G) q, T (g • q) = σ g * T q := by
    intro g q
    induction q using QuotientGroup.induction_on with
    | H a =>
      have h1 : g • (a : G ⧸ σ.ker) = ((g * a : G) : G ⧸ σ.ker) := rfl
      rw [h1, hT0, hT0, map_mul]
  let act : MulAction (G) ((G ⧸ σ.ker) × Fin (Module.finrank F V)) :=
    { smul := fun g x => (g • x.1, x.2)
      one_smul := fun x => Prod.ext (one_smul _ x.1) rfl
      mul_smul := fun g h x => Prod.ext (mul_smul g h x.1) rfl }
  let Φ : ((G ⧸ σ.ker) × Fin (Module.finrank F V) → F) →ₗ[F] V :=
    ∑ x, (LinearMap.proj x : ((G ⧸ σ.ker) × Fin (Module.finrank F V) → F) →ₗ[F] F).smulRight (T x.1 (b x.2))
  have hΦ : ∀ f, Φ f = ∑ x, f x • T x.1 (b x.2) := fun f => by simp [Φ]
  refine ⟨(G ⧸ σ.ker) × Fin (Module.finrank F V), inferInstance, act, Φ, ?_, ?_, ?_⟩
  · rintro ⟨q, i⟩
    intro g hg
    rw [MulAction.mem_stabilizer_iff]
    refine Prod.ext ?_ rfl
    show g • q = q
    induction q using QuotientGroup.induction_on with
    | H a =>
      show ((g * a : G) : G ⧸ σ.ker) = a
      rw [eq_comm, QuotientGroup.eq]
      have := (inferInstance : σ.ker.Normal).conj_mem g hg a⁻¹
      simpa [mul_assoc] using this
  · intro v
    classical
    refine ⟨∑ i, b.repr v i • Pi.single (((1 : G) : G ⧸ σ.ker), i) 1, ?_⟩
    rw [map_sum]
    conv_rhs => rw [← b.sum_repr v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hΦ, Finset.sum_eq_single (((1 : G) : G ⧸ σ.ker), i) (fun x _ hx => by rw [Pi.single_eq_of_ne hx, zero_smul]) (by simp)]
    have : T ((1 : G) : G ⧸ σ.ker) = 1 := by rw [hT0, map_one]
    rw [this, Pi.single_eq_same, one_smul]; rfl
  · intro g f
    rw [hΦ, hΦ, map_sum]
    conv_rhs => rw [← Equiv.sum_comp (MulAction.toPerm g)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, MulAction.toPerm_apply, inv_smul_smul]
    have : T (g • x).1 = σ g * T x.1 := hT g x.1
    rw [this]; rfl

lemma T2 [CharZero K] [FiniteDimensional ℚ_[p] V]
    (h : ∃ U : Subgroup (GalK K), IsOpen (U : Set (GalK K)) ∧ ∀ g ∈ U, ∀ v, ρ g v = cyc p K j g • v) : IsTwistedSubquotient p K V ρ j := by
  obtain ⟨U, hU, h⟩ := h
  have hker : U ≤ (sg p K V ρ j).ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    ext v
    show (cyc p K j g)⁻¹ • ρ g v = v
    rw [h g hg v, smul_smul, inv_mul_cancel₀ (cyc_ne p K j g), one_smul]
  have hN : IsOpen ((sg p K V ρ j).ker : Set (GalK K)) := Subgroup.isOpen_mono hker hU
  have : Finite (GalK K ⧸ (sg p K V ρ j).ker) := (sg p K V ρ j).ker.quotient_finite_of_isOpen hN
  obtain ⟨X, hX, act, Φ, h1, h2, h3⟩ := abs (GalK K) ℚ_[p] V (sg p K V ρ j)
  refine ⟨X, hX, act, ⊤, Φ.comp (Submodule.subtype ⊤), fun x => Subgroup.isOpen_mono (h1 x) hN, fun v => ?_, fun g f => ⟨trivial, ?_⟩⟩
  · obtain ⟨f, hf⟩ := h2 v
    exact ⟨⟨f, trivial⟩, hf⟩
  · have hg : ∀ v, ρ g v = cyc p K j g • sg p K V ρ j g v := fun v => by
      show _ = cyc p K j g • ((cyc p K j g)⁻¹ • ρ g v)
      rw [smul_smul, mul_inv_cancel₀ (cyc_ne p K j g), one_smul]
    rw [hg]
    exact congrArg _ (h3 g f.1)

end OMA.P_mo_331917_c2

theorem OMA.solution : type_of% @OMA.S_mo_331917_c2.main := by
  intro p _ K _ _ _ V _ _ _ ρ j
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  exact ⟨OMA.P_mo_331917_c2.T1 p K V ρ j, OMA.P_mo_331917_c2.T2 p K V ρ j⟩
