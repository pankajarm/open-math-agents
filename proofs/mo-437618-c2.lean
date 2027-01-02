import OMAStatements.S_mo_437618_c2

open OMA.S_mo_437618_c2
open scoped TensorProduct

namespace OrbitFrame
noncomputable section
variable {G R M : Type} [Group G] [Fintype G] [CommRing R] [MulSemiringAction G R]
  [AddCommGroup M] [Module R M] [DistribMulAction G M]

private lemma separate (p : PrimeSpectrum R) (hf : FreeAt G R p)
    (c : G → R) (hc : c 1 ∉ p.asIdeal) :
    ∃ a : R, (∑ g : G, (g • a) * c g) ∉ p.asIdeal := by
  classical
  let S := R ⧸ p.asIdeal
  let π : R →+* S := Ideal.Quotient.mk p.asIdeal
  let χ : G → (R →* S) :=
    fun g => (π.comp (MulSemiringAction.toRingHom G R g)).toMonoidHom
  have inj : Function.Injective χ := by
    intro g h e
    by_contra hne
    obtain ⟨a, ha⟩ := hf g h hne
    exact ha (Ideal.Quotient.eq.mp (DFunLike.congr_fun e a))
  have li := (linearIndependent_monoidHom R S).comp χ inj
  by_contra! h
  have vanish : ∑ g : G, π (c g) • ((fun f : R →* S => (f : R → S)) ∘ χ) g = 0 := by
    funext a
    rw [Finset.sum_apply]
    have ha : π (∑ g : G, (g • a) * c g) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h a)
    rw [map_sum] at ha
    change (∑ g : G, π (c g) * π (g • a)) = 0
    simpa only [map_mul, mul_comm] using ha
  have hzero := linearIndependent_iff'.mp li Finset.univ (fun g => π (c g)) vanish 1
    (Finset.mem_univ 1)
  exact hc (Ideal.Quotient.eq_zero_iff_mem.mp hzero)

omit [CommRing R] [MulSemiringAction G R] [Module R M] in
private lemma trace_fixed (v : M) (h : G) :
    h • (∑ g : G, g • v) = ∑ g : G, g • v := by
  rw [Finset.smul_sum]
  simp_rw [smul_smul]
  exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => g • v)

variable (compat : ∀ (g : G) (a : R) (x : M), g • (a • x) = (g • a) • (g • x))

private def translate
    (compat : ∀ (g : G) (a : R) (x : M), g • (a • x) = (g • a) • (g • x))
    (l : M →ₗ[R] R) (g : G) : M →ₗ[R] R where
  toFun x := g • l (g⁻¹ • x)
  map_add' x y := by simp [smul_add]
  map_smul' r x := by
    rw [compat, map_smul, smul_eq_mul, smul_mul', smul_inv_smul, RingHom.id_apply,
      smul_eq_mul]

include compat in
private lemma dual_fixed (l : M →ₗ[R] R) (h : G) (x : M) :
    (∑ g : G, translate compat l g) (h • x) = h • (∑ g : G, translate compat l g) x := by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft h)]
  apply Finset.sum_congr rfl
  intro g _
  change (h*g) • l ((h*g)⁻¹ • h • x) = h • g • l (g⁻¹ • x)
  rw [mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]

include compat in
private lemma frame (p : PrimeSpectrum R) (hf : FreeAt G R p)
    (l : M →ₗ[R] R) (x : M) (hx : l x ∉ p.asIdeal) :
    ∃ (s : M) (t : M →ₗ[R] R), (∀ g : G, g • s = s) ∧
      (∀ (g : G) (y : M), t (g • y) = g • t y) ∧ t s ∉ p.asIdeal := by
  obtain ⟨a, ha⟩ := separate p hf (fun g => l (g • x)) (by simpa using hx)
  let s := ∑ g : G, g • (a • x)
  have hs : ∀ g : G, g • s = s := trace_fixed _
  have hl : l s ∉ p.asIdeal := by
    unfold s
    rw [map_sum]
    simpa only [compat, map_smul, smul_eq_mul] using ha
  obtain ⟨b, hb⟩ := separate p hf (fun g => g • l s) (by simpa using hl)
  let t := ∑ g : G, translate compat (b • l) g
  refine ⟨s, t, hs, dual_fixed compat (b • l), ?_⟩
  unfold t
  rw [LinearMap.sum_apply]
  change (∑ g : G, g • (b * l (g⁻¹ • s))) ∉ p.asIdeal
  simpa only [hs, smul_mul'] using hb

omit [DistribMulAction G M] in
private lemma basis_on_open (A : Type) [CommRing A] [Algebra R A]
    (s : M) (l : M →ₗ[R] R)
    (exchange : ∀ (x y : M), l x • y = l y • x)
    (hl : IsUnit (algebraMap R A (l s))) :
    ∃ e : A ≃ₗ[A] (A ⊗[R] M), e 1 = (1 : A) ⊗ₜ[R] s := by
  let T : (A ⊗[R] M) →ₗ[A] A :=
    (TensorProduct.AlgebraTensorModule.rid R A A).toLinearMap.comp (l.baseChange A)
  let F : A →ₗ[A] (A ⊗[R] M) := LinearMap.toSpanSingleton A _ ((1 : A) ⊗ₜ[R] s)
  have hF (a : A) : F a = a ⊗ₜ[R] s := by
    change a • ((1 : A) ⊗ₜ[R] s) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hT (a : A) (y : M) : T (a ⊗ₜ[R] y) = algebraMap R A (l y) * a := by
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def]
  have hi : Function.Injective F := by
    intro a b h
    have ht := congrArg T h
    rw [hF, hF, hT, hT] at ht
    exact hl.mul_left_cancel ht
  have hs : Function.Surjective F := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a+b, map_add _ _ _⟩
    | tmul a y =>
      obtain ⟨u, hu⟩ := hl
      let b := (↑(u⁻¹) : A) * a
      have e : l s • b = a := by
        rw [Algebra.smul_def, ← hu]
        simp [b]
      refine ⟨l y • b, ?_⟩
      rw [hF, TensorProduct.smul_tmul, ← exchange, ← TensorProduct.smul_tmul, e]
  exact ⟨LinearEquiv.ofBijective F ⟨hi,hs⟩, hF 1⟩

end
end OrbitFrame

theorem OMA.solution : type_of% @OMA.S_mo_437618_c2.main := by
  intro G R M _ _ _ _ _ _ _ U _ hU hf hL compat p hp
  obtain ⟨l, x, hx⟩ := hL.2 p hp
  obtain ⟨s, t, hs, ht, hts⟩ := OrbitFrame.frame compat p (hf p hp) l x hx
  have hfixed (g : G) : g • t s = t s := by rw [← ht, hs]
  refine ⟨s, t, hs, ht, hfixed, ?_, fun A _ _ hu =>
    OrbitFrame.basis_on_open A s t (hL.1 t) hu⟩
  intro g
  refine ⟨hU p hp g, ?_⟩
  change g • t s ∉ p.asIdeal
  rwa [hfixed]
