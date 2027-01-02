import OMAStatements.S_mo_99143_c2
import Mathlib

namespace SuppProof
open OMA.S_mo_99143_c2 nonZeroDivisors

section
variable {R : Type} [CommRing R] [IsDomain R] {M : Type} [AddCommGroup M] [Module R M]

/-- The localization map. -/
noncomputable abbrev loc (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] :
    M →ₗ[R] LocalizedModule R⁰ M := LocalizedModule.mkLinearMap R⁰ M

lemma loc_zero (m : M) : loc R M m = 0 ↔ ∃ c : R, c ≠ 0 ∧ c • m = 0 := by
  rw [IsLocalizedModule.eq_zero_iff R⁰ (loc R M)]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, nonZeroDivisors.ne_zero c.2, hc⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩, h⟩

lemma loc_surj (x : LocalizedModule R⁰ M) : ∃ (c : R) (m : M), c ≠ 0 ∧ c • x = loc R M m := by
  obtain ⟨⟨m, s⟩, h⟩ := IsLocalizedModule.surj R⁰ (loc R M) x
  exact ⟨s, m, nonZeroDivisors.ne_zero s.2, h⟩

lemma loc_cancel {c : R} (hc : c ≠ 0) (x : LocalizedModule R⁰ M) (h : c • x = 0) : x = 0 :=
  LocalizedModule.eq_zero_of_smul_eq_zero c (mem_nonZeroDivisors_of_ne_zero hc) x h

lemma loc_bij {c : R} (hc : c ≠ 0) : Function.Bijective fun x : LocalizedModule R⁰ M => c • x := by
  have h := (Module.End.isUnit_iff _).1
    (IsLocalizedModule.map_units (loc R M) ⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩)
  exact h

lemma not_generic : ¬ Generic R M ↔ ∀ m : M, ∃ c : R, c ≠ 0 ∧ c • m = 0 := by
  unfold Generic
  rw [not_nontrivial_iff_subsingleton]
  constructor
  · intro h m
    exact (loc_zero m).1 (Subsingleton.elim _ _)
  · intro h
    refine ⟨fun x y => ?_⟩
    have h0 : ∀ x : LocalizedModule R⁰ M, x = 0 := by
      intro x
      obtain ⟨c, m, hc, hx⟩ := loc_surj x
      rw [(loc_zero m).2 (h m)] at hx
      exact loc_cancel hc x hx
    rw [h0 x, h0 y]

variable [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ)
include hϖ

lemma bij_all {V : Type} [AddCommGroup V] [Module R V] (h : ¬ Special R V ϖ) {c : R} (hc : c ≠ 0) :
    Function.Bijective fun v : V => c • v := by
  have h1 : Function.Bijective fun v : V => ϖ • v := not_not.1 h
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
  have h2 : ∀ n : ℕ, Function.Bijective fun v : V => ϖ ^ n • v := by
    intro n
    induction n with
    | zero =>
      have : (fun v : V => ϖ ^ 0 • v) = id := by funext v; simp
      rw [this]; exact Function.bijective_id
    | succ n ih =>
      have := ih.comp h1
      have h4 : (fun v : V => ϖ ^ (n + 1) • v) = (fun v => ϖ ^ n • v) ∘ fun v => ϖ • v := by
        funext v
        simp [pow_succ, mul_smul]
      rw [h4]; exact this
  have h3 : Function.Bijective fun v : V => (u : R) • v := by
    have := MulAction.bijective (β := V) u
    exact this
  have := h3.comp (h2 n)
  convert this using 2 with v
  simp [mul_smul]

lemma split_iff : ¬ Edge R M ↔
    ∃ (V T : Type) (_ : AddCommGroup V) (_ : AddCommGroup T) (_ : Module R V) (_ : Module R T),
      ¬ Special R V ϖ ∧ ¬ Generic R T ∧ Nonempty (M ≃ₗ[R] V × T) := by
  unfold Edge
  rw [not_not]
  constructor
  · rintro ⟨s, hs⟩
    have hs' : ∀ x, loc R M (s x) = x := fun x => LinearMap.congr_fun hs x
    refine ⟨LocalizedModule R⁰ M, LinearMap.ker (loc R M), inferInstance, inferInstance,
      inferInstance, inferInstance, ?_, ?_, ⟨?_⟩⟩
    · exact not_not.2 (loc_bij hϖ.ne_zero)
    · rw [not_generic]
      rintro ⟨m, hm⟩
      obtain ⟨c, hc, h⟩ := (loc_zero m).1 hm
      exact ⟨c, hc, Subtype.ext h⟩
    · refine LinearEquiv.ofBijective ((loc R M).prod
        ((LinearMap.id - s ∘ₗ loc R M).codRestrict (LinearMap.ker (loc R M)) fun m => by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hs']
          simp)) ⟨?_, ?_⟩
      · rw [injective_iff_map_eq_zero]
        intro m hm
        have h1 : loc R M m = 0 := congrArg Prod.fst hm
        have h2 : m - s (loc R M m) = 0 := congrArg (fun q => (q.2 : M)) hm
        rw [h1, map_zero, sub_zero] at h2
        exact h2
      · rintro ⟨x, t, ht⟩
        have ht' : loc R M t = 0 := ht
        refine ⟨s x + t, Prod.ext ?_ (Subtype.ext ?_)⟩
        · change loc R M (s x + t) = x
          rw [map_add, hs', ht', add_zero]
        · change s x + t - s (loc R M (s x + t)) = t
          rw [map_add, hs', ht', add_zero, add_sub_cancel_left]
  · rintro ⟨V, T, _, _, _, _, hV, hT, ⟨e⟩⟩
    rw [not_generic] at hT
    let i : V →ₗ[R] M := e.symm.toLinearMap ∘ₗ LinearMap.inl R V T
    have hb : Function.Bijective (loc R M ∘ₗ i) := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro v hv
        obtain ⟨c, hc, h⟩ := (loc_zero (i v)).1 hv
        rw [← map_smul] at h
        have h1 : i (c • v) = i 0 := by rw [h, map_zero]
        have h2 : c • v = 0 := congrArg Prod.fst (e.symm.injective h1)
        exact (bij_all hϖ hV hc).1 (by simpa using h2)
      · intro x
        obtain ⟨c, m, hc, hx⟩ := loc_surj x
        obtain ⟨v, hv⟩ := (bij_all hϖ hV hc).2 (e m).1
        obtain ⟨d, hd, hdt⟩ := hT (e m).2
        have hv' : c • v = (e m).1 := hv
        refine ⟨v, ?_⟩
        have h1 : d • (c • i v - m) = 0 := by
          apply e.injective
          rw [map_smul, map_sub, map_smul, map_zero]
          have : e (i v) = (v, 0) := e.apply_symm_apply _
          rw [this]
          apply Prod.ext
          · simp [hv']
          · simp [hdt]
        have h2 : loc R M (c • i v - m) = 0 := (loc_zero _).2 ⟨d, hd, h1⟩
        rw [map_sub, map_smul, ← hx, ← smul_sub] at h2
        exact sub_eq_zero.1 (loc_cancel hc _ h2)
    let E := LinearEquiv.ofBijective _ hb
    refine ⟨i ∘ₗ E.symm.toLinearMap, ?_⟩
    ext x
    exact E.apply_symm_apply x

lemma edge_ends (h : Edge R M) : Generic R M ∧ Special R M ϖ := by
  constructor
  · by_contra hg
    unfold Generic at hg
    rw [not_nontrivial_iff_subsingleton] at hg
    exact h ⟨0, LinearMap.ext fun x => Subsingleton.elim _ _⟩
  · by_contra hs
    refine h (not_not.1 ((split_iff (M := M) hϖ).2 ⟨M, Unit, inferInstance, inferInstance, inferInstance,
      inferInstance, hs, ?_, ⟨(LinearEquiv.prodUnique).symm⟩⟩))
    rw [not_generic]
    exact fun _ => ⟨1, one_ne_zero, rfl⟩

lemma edge_fin [Module.Finite R M] : Edge R M ↔ Generic R M := by
  refine ⟨fun h => (edge_ends hϖ h).1, fun hg => ?_⟩
  rintro ⟨s, hs⟩
  have hsurj : Function.Surjective (loc R M) := fun x => ⟨s x, LinearMap.congr_fun hs x⟩
  have : Module.Finite R (LocalizedModule R⁰ M) := Module.Finite.of_surjective _ hsurj
  have hN := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {ϖ})
    (⊤ : Submodule R (LocalizedModule R⁰ M)) Module.Finite.fg_top (by
      intro x _
      obtain ⟨y, hy⟩ := (loc_bij (M := M) hϖ.ne_zero).2 x
      have hy' : ϖ • y = x := hy
      rw [← hy']
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial)
    (by
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_singleton_le_iff_mem]
      exact (IsLocalRing.mem_maximalIdeal ϖ).2 hϖ.not_isUnit)
  have hg' : Nontrivial (LocalizedModule R⁰ M) := hg
  obtain ⟨x, hx⟩ := exists_ne (0 : LocalizedModule R⁰ M)
  exact hx ((Submodule.eq_bot_iff _).1 hN x trivial)

lemma gen_R : Generic R R := by
  by_contra h
  obtain ⟨c, hc, h1⟩ := not_generic.1 h 1
  exact hc (by simpa using h1)

variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

omit hϖ in
lemma torsionK {c : R} (hc : c ≠ 0) : algebraMap R K c ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hc

omit hϖ in
lemma gen_K {T : Type} [AddCommGroup T] [Module R T] : Generic R (K × T) := by
  by_contra h
  obtain ⟨c, hc, h1⟩ := not_generic.1 h (1, 0)
  have h2 : c • (1 : K) = 0 := congrArg Prod.fst h1
  rw [Algebra.smul_def, mul_one] at h2
  exact torsionK K hc h2

lemma spec_K : ¬ Special R K ϖ := by
  refine not_not.2 ⟨fun x y h => ?_, fun y => ⟨(algebraMap R K ϖ)⁻¹ * y, ?_⟩⟩
  · simp only [Algebra.smul_def] at h
    exact mul_left_cancel₀ (torsionK K hϖ.ne_zero) h
  · simp only [Algebra.smul_def]
    rw [← mul_assoc, mul_inv_cancel₀ (torsionK K hϖ.ne_zero), one_mul]

omit hϖ in
lemma gen_Q : ¬ Generic R (Quot R K) := by
  rw [not_generic]
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  refine ⟨b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine ⟨a, ?_⟩
  rw [Algebra.smul_def, mul_div_cancel₀ _ (torsionK K (nonZeroDivisors.ne_zero hb))]
  rfl

lemma exQ : ∃ q : Quot R K, q ≠ 0 ∧ ϖ • q = 0 := by
  refine ⟨Submodule.Quotient.mk (algebraMap R K ϖ)⁻¹, ?_, ?_⟩
  · rw [Ne, Submodule.Quotient.mk_eq_zero]
    rintro ⟨a, ha⟩
    have ha' : algebraMap R K a = (algebraMap R K ϖ)⁻¹ := ha
    have h1 : algebraMap R K (ϖ * a) = algebraMap R K 1 := by
      rw [map_mul, ha', mul_inv_cancel₀ (torsionK K hϖ.ne_zero), map_one]
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one _ (IsFractionRing.injective R K h1))
  · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨1, ?_⟩
    rw [Algebra.smul_def, mul_inv_cancel₀ (torsionK K hϖ.ne_zero)]
    exact map_one (algebraMap R K)

lemma spec_Q : Special R (Quot R K) ϖ := by
  intro h
  obtain ⟨q, hq, h1⟩ := exQ hϖ K
  exact hq (h.1 (by simpa using h1))

lemma spec_KQ : Special R (K × Quot R K) ϖ := by
  intro h
  obtain ⟨q, hq, h1⟩ := exQ hϖ K
  have h2 : ((0, q) : K × Quot R K) = 0 := h.1 (by
    change ϖ • ((0, q) : K × Quot R K) = ϖ • 0
    rw [Prod.smul_mk, h1, smul_zero, smul_zero]; rfl)
  exact hq (congrArg Prod.snd h2)

end

end SuppProof

theorem OMA.solution : type_of% @OMA.S_mo_99143_c2.main := by
  intro R K _ _ _ _ _ _ ϖ hϖ
  have hgK : OMA.S_mo_99143_c2.Generic R K := by
    by_contra h
    obtain ⟨c, hc, h1⟩ := SuppProof.not_generic.1 h 1
    rw [Algebra.smul_def, mul_one] at h1
    exact SuppProof.torsionK K hc h1
  have hR : OMA.S_mo_99143_c2.Edge R R := (SuppProof.edge_fin hϖ).2 (SuppProof.gen_R hϖ)
  exact ⟨⟨hgK, SuppProof.spec_K hϖ K, SuppProof.gen_Q K, SuppProof.spec_Q hϖ K⟩,
    ⟨SuppProof.gen_R hϖ, (SuppProof.edge_ends hϖ hR).2, SuppProof.gen_K K, SuppProof.spec_KQ hϖ K, hR,
      (SuppProof.split_iff hϖ).2 ⟨K, _, inferInstance, inferInstance, inferInstance, inferInstance,
        SuppProof.spec_K hϖ K, SuppProof.gen_Q K, ⟨LinearEquiv.refl _ _⟩⟩⟩,
    fun M _ _ h => SuppProof.edge_ends hϖ h, fun M _ _ => SuppProof.split_iff hϖ,
    fun M _ _ _ => SuppProof.edge_fin hϖ⟩
