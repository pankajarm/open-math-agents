import OMAStatements.S_mo_344978_c2

/-!
# Proof of `mo-344978-c2`: Counterexample and positive conditions for self-retracts

Source: https://mathoverflow.net/questions/344978
Credit: @pankajarm, @dogaozden, @Interne52105110

Prior edition credits:
- Parent statement `statements/mo-344978.lean` (PR #90318): @dogaozden.
- Parent first proof `proofs/mo-344978.lean` (PR #90323): @dogaozden.
- Parent shortened proof on `main` (PR #172745): @Interne52105110 (adapted below
  in `MO344978Parent` for the first conjunct).
- This completing edition `mo-344978-c2` (Vasconcelos commutative-module,
  Noetherian module, Noetherian ring, finitely generated commutative ring, and
  Malcev residually finite group conditions): @pankajarm.
-/

namespace MO344978Parent

abbrev V := ℕ →₀ ℚ
abbrev R := Module.End ℚ V

noncomputable def σ : V ≃ₗ[ℚ] V × V :=
  (Finsupp.domLCongr Equiv.natSumNatEquivNat.symm).trans (Finsupp.sumFinsuppLEquivProdFinsupp ℚ)

noncomputable def Φ : R →ₗ[R] R × R where
  toFun x := (x ∘ₗ (σ.symm : V × V →ₗ[ℚ] V) ∘ₗ LinearMap.inl ℚ V V,
    x ∘ₗ (σ.symm : V × V →ₗ[ℚ] V) ∘ₗ LinearMap.inr ℚ V V)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp [Module.End.mul_apply]

noncomputable def Ψ : R × R →ₗ[R] R where
  toFun p := (LinearMap.coprod p.1 p.2) ∘ₗ (σ : V →ₗ[ℚ] V × V)
  map_add' p q := by ext; simp; abel
  map_smul' r p := by ext; simp [Module.End.mul_apply]

lemma ΦΨ (p : R × R) : Φ (Ψ p) = p := by
  ext v <;> simp [Ψ, Φ]

noncomputable def g : R →ₗ[R] R := Ψ ∘ₗ LinearMap.inl R R R

lemma g_inj : Function.Injective g := by
  intro x y h
  have := congrArg (fun z => (Φ z).1) h
  simpa [g, ΦΨ] using this

noncomputable def e : R →ₗ[R] R := g ∘ₗ LinearMap.fst R R R ∘ₗ Φ

lemma e_apply (x : R) : e x = g (Φ x).1 := rfl

lemma parent_counterexample :
    ∃ (R : Type) (_ : Ring R) (M : Type) (_ : AddCommGroup M) (_ : Module R M),
      Module.FinitePresentation R M ∧
        ∃ e : M →ₗ[R] M, e ∘ₗ e = e ∧ e ≠ LinearMap.id ∧ Nonempty (LinearMap.range e ≃ₗ[R] M) := by
  refine ⟨R, inferInstance, R, inferInstance, inferInstance, inferInstance, e, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, e_apply, g, LinearMap.inl_apply, ΦΨ]
  · intro h
    have h1 := LinearMap.congr_fun h (Ψ (0, 1))
    rw [e_apply, ΦΨ, LinearMap.id_apply] at h1
    have h2 := congrArg (fun z => (Φ z).2) h1
    simp only [g, LinearMap.comp_apply, LinearMap.inl_apply, ΦΨ] at h2
    have h3 : (1 : R) ≠ 0 := one_ne_zero
    exact h3 h2.symm
  · have hr : LinearMap.range e = LinearMap.range g := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩; exact ⟨(Φ x).1, rfl⟩
      · rintro _ ⟨x, rfl⟩
        refine ⟨g x, ?_⟩
        simp only [e_apply, g, LinearMap.comp_apply, LinearMap.inl_apply, ΦΨ]
    exact ⟨(LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective g g_inj).symm⟩

end MO344978Parent

namespace MO344978Positive

lemma module_idempotent_eq_id_of_hopfian {R : Type} [Ring R] {M : Type} [AddCommGroup M]
    [Module R M] (hhopf : ∀ p : M →ₗ[R] M, Function.Surjective p → Function.Injective p)
    (e : M →ₗ[R] M) (hidem : e ∘ₗ e = e) (hiso : Nonempty (LinearMap.range e ≃ₗ[R] M)) :
    e = LinearMap.id := by
  rcases hiso with ⟨φ⟩
  let p : M →ₗ[R] M := φ.toLinearMap ∘ₗ e.rangeRestrict
  have hpsurj : Function.Surjective p := by
    intro y
    rcases (φ.symm y).2 with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have hmem : e.rangeRestrict x = φ.symm y := Subtype.ext hx
    change φ (e.rangeRestrict x) = y
    rw [hmem, φ.apply_symm_apply]
  have hpinj : Function.Injective p := hhopf p hpsurj
  ext x
  have hpe : p (e x) = p x := by
    change φ ⟨e (e x), _⟩ = φ ⟨e x, _⟩
    congr 1
    apply Subtype.ext
    exact LinearMap.congr_fun hidem x
  exact hpinj hpe

lemma comm_module_no_self_retract (R : Type) [CommRing R] (M : Type) [AddCommGroup M]
    [Module R M] [Module.Finite R M] (e : M →ₗ[R] M)
    (hidem : e ∘ₗ e = e) (hiso : Nonempty (LinearMap.range e ≃ₗ[R] M)) :
    e = LinearMap.id :=
  module_idempotent_eq_id_of_hopfian
    (fun p hp => OrzechProperty.injective_of_surjective_endomorphism p hp) e hidem hiso

def iterLinearMap {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    (p : M →ₗ[R] M) : ℕ → (M →ₗ[R] M)
  | 0 => LinearMap.id
  | n + 1 => p ∘ₗ iterLinearMap p n

lemma iterLinearMap_surjective {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    {p : M →ₗ[R] M} (hp : Function.Surjective p) :
    ∀ n, Function.Surjective (iterLinearMap p n)
  | 0 => Function.surjective_id
  | n + 1 => hp.comp (iterLinearMap_surjective hp n)

lemma noetherian_module_hopfian {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    [IsNoetherian R M] (p : M →ₗ[R] M) (hp : Function.Surjective p) :
    Function.Injective p := by
  let K : ℕ →o Submodule R M :=
    { toFun := fun n => LinearMap.ker (iterLinearMap p n)
      monotone' := monotone_nat_of_le_succ fun n x hx => by
        change p (iterLinearMap p n x) = 0
        rw [hx, map_zero] }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R M) K
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := iterLinearMap_surjective hp n x
  have hy : y ∈ K (n + 1) := by
    change p (iterLinearMap p n y) = 0
    exact hx
  rw [← hn (n + 1) (Nat.le_succ n)] at hy
  exact hy

lemma noetherian_module_no_self_retract (R : Type) [Ring R] (M : Type) [AddCommGroup M]
    [Module R M] [IsNoetherian R M] (e : M →ₗ[R] M)
    (hidem : e ∘ₗ e = e) (hiso : Nonempty (LinearMap.range e ≃ₗ[R] M)) :
    e = LinearMap.id :=
  module_idempotent_eq_id_of_hopfian (noetherian_module_hopfian) e hidem hiso

def iterRingHom {A : Type} [Ring A] (p : A →+* A) : ℕ → (A →+* A)
  | 0 => RingHom.id A
  | n + 1 => p.comp (iterRingHom p n)

lemma iterRingHom_surjective {A : Type} [Ring A] {p : A →+* A} (hp : Function.Surjective p) :
    ∀ n, Function.Surjective (iterRingHom p n)
  | 0 => Function.surjective_id
  | n + 1 => hp.comp (iterRingHom_surjective hp n)

lemma noetherian_ring_hopfian {A : Type} [Ring A] [IsNoetherianRing A]
    (p : A →+* A) (hp : Function.Surjective p) :
    Function.Injective p := by
  let K : ℕ →o Ideal A :=
    { toFun := fun n => RingHom.ker (iterRingHom p n)
      monotone' := monotone_nat_of_le_succ fun n x hx => by
        change p (iterRingHom p n x) = 0
        rw [hx, map_zero] }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian A A) K
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := iterRingHom_surjective hp n x
  have hy : y ∈ K (n + 1) := by
    change p (iterRingHom p n y) = 0
    exact hx
  rw [← hn (n + 1) (Nat.le_succ n)] at hy
  exact hy

lemma noetherian_ring_no_self_retract (A : Type) [Ring A] [IsNoetherianRing A]
    (e : A →+* A) (hidem : e.comp e = e) (hiso : Nonempty (e.range ≃+* A)) :
    e = RingHom.id A := by
  rcases hiso with ⟨φ⟩
  let p : A →+* A := φ.toRingHom.comp e.rangeRestrict
  have hpsurj : Function.Surjective p := by
    intro y
    rcases (φ.symm y).2 with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have hmem : e.rangeRestrict x = φ.symm y := Subtype.ext hx
    change φ (e.rangeRestrict x) = y
    rw [hmem, φ.apply_symm_apply]
  have hpinj : Function.Injective p := noetherian_ring_hopfian p hpsurj
  ext x
  have hpe : p (e x) = p x := by
    change φ ⟨e (e x), _⟩ = φ ⟨e x, _⟩
    congr 1
    apply Subtype.ext
    exact RingHom.congr_fun hidem x
  exact hpinj hpe

lemma fg_comm_ring_no_self_retract (A : Type) [CommRing A] [Algebra.FiniteType ℤ A]
    (e : A →+* A) (hidem : e.comp e = e) (hiso : Nonempty (e.range ≃+* A)) :
    e = RingHom.id A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  exact noetherian_ring_no_self_retract A e hidem hiso

lemma malcev_hopfian {G : Type} [Group G] [Group.FG G]
    (hres : ∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ g ∉ N)
    (p : G →* G) (hp : Function.Surjective p) :
    Function.Injective p := by
  rw [injective_iff_map_eq_one]
  intro g hpg
  by_contra hg1
  obtain ⟨N, hNnorm, hNfin, hgN⟩ := hres g hg1
  have : N.Normal := hNnorm
  have : N.FiniteIndex := hNfin
  let Q := G ⧸ N
  have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨S, hS⟩ := (inferInstance : Group.FG G).out
  have hhom_fin : Finite (G →* Q) := by
    apply Finite.of_injective (fun (φ : G →* Q) (s : S) => φ s.1)
    intro φ₁ φ₂ heq
    have hle : Subgroup.closure (S : Set G) ≤ MonoidHom.eqLocus φ₁ φ₂ := by
      rw [Subgroup.closure_le]
      intro s hs
      exact congrFun heq ⟨s, hs⟩
    rw [hS, top_le_iff] at hle
    ext x
    have hx : x ∈ MonoidHom.eqLocus φ₁ φ₂ := by
      rw [hle]
      trivial
    exact hx
  let T : (G →* Q) → (G →* Q) := fun φ => φ.comp p
  have hTinj : Function.Injective T := by
    intro φ₁ φ₂ heq
    ext y
    obtain ⟨x, rfl⟩ := hp y
    exact DFunLike.congr_fun heq x
  have hTsurj : Function.Surjective T := Finite.injective_iff_surjective.mp hTinj
  obtain ⟨ψ, hψ⟩ := hTsurj (QuotientGroup.mk' N)
  have hq : QuotientGroup.mk' N g = 1 := by
    rw [← hψ]
    change ψ (p g) = 1
    rw [hpg, map_one]
  have hgmem : g ∈ N := by
    have : g ∈ (QuotientGroup.mk' N).ker := hq
    rwa [QuotientGroup.ker_mk'] at this
  exact hgN hgmem

lemma fg_residually_finite_group_no_self_retract (G : Type) [Group G] [Group.FG G]
    (hres : ∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ g ∉ N)
    (e : G →* G) (hidem : e.comp e = e) (hiso : Nonempty (e.range ≃* G)) :
    e = MonoidHom.id G := by
  rcases hiso with ⟨φ⟩
  let p : G →* G := φ.toMonoidHom.comp e.rangeRestrict
  have hpsurj : Function.Surjective p := by
    intro y
    rcases (φ.symm y).2 with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have hmem : e.rangeRestrict x = φ.symm y := Subtype.ext hx
    change φ (e.rangeRestrict x) = y
    rw [hmem, φ.apply_symm_apply]
  have hpinj : Function.Injective p := malcev_hopfian hres p hpsurj
  ext x
  have hpe : p (e x) = p x := by
    change φ ⟨e (e x), _⟩ = φ ⟨e x, _⟩
    congr 1
    apply Subtype.ext
    exact DFunLike.congr_fun hidem x
  exact hpinj hpe

end MO344978Positive

theorem OMA.solution : type_of% @OMA.S_mo_344978_c2.main :=
  ⟨MO344978Parent.parent_counterexample,
   MO344978Positive.comm_module_no_self_retract,
   MO344978Positive.noetherian_module_no_self_retract,
   MO344978Positive.noetherian_ring_no_self_retract,
   MO344978Positive.fg_comm_ring_no_self_retract,
   MO344978Positive.fg_residually_finite_group_no_self_retract⟩
