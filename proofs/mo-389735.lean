import OMAStatements.S_mo_389735
import Mathlib

-- Credit: @pankajarm

namespace OMA.P389735

open MvPowerSeries

theorem memI {σ O : Type} [Finite σ] [CommRing O] (n : ℕ) (s : MvPowerSeries σ O) :
    s - ((truncTotal n s : MvPolynomial σ O) : MvPowerSeries σ O) ∈
      (Ideal.span (Set.range (MvPowerSeries.X (σ := σ) (R := O)))) ^ n := by
  set t := s - ((truncTotal n s : MvPolynomial σ O) : MvPowerSeries σ O) with ht
  have h0 : truncTotal n t = 0 := by
    ext x
    by_cases hx : x.degree < n
    · simp [t, coeff_truncTotal _ hx]
    · push Not at hx; simp [coeff_truncTotal_eq_zero _ hx]
  let Φ := toAdicCompletionAlgEquiv σ O
  have h1 : Φ t ∈ (MvPolynomial.idealOfVars σ O ^ n • ⊤ :
      Submodule (MvPolynomial σ O) (AdicCompletion (MvPolynomial.idealOfVars σ O) (MvPolynomial σ O))) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (MvPolynomial.idealOfVars_fg σ O)]
    rw [LinearMap.mem_ker]
    show (Φ t).val n = 0
    rw [toAdicCompletionAlgEquiv_apply, toAdicCompletion_apply_eq_mk_truncTotal, h0]
    rfl
  have h2 : t = Φ.symm (Φ t) := (Φ.symm_apply_apply t).symm
  rw [h2]
  refine Submodule.smul_induction_on h1 ?_ ?_
  · intro j hj a _
    rw [map_smul, Algebra.smul_def]
    apply Ideal.mul_mem_right
    have : Ideal.map (algebraMap (MvPolynomial σ O) (MvPowerSeries σ O)) (MvPolynomial.idealOfVars σ O ^ n)
        ≤ (Ideal.span (Set.range (MvPowerSeries.X (σ := σ) (R := O)))) ^ n := by
      rw [Ideal.map_pow, Ideal.map_span]
      apply Ideal.pow_right_mono
      apply Ideal.span_mono
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (MvPolynomial.coe_X i).symm⟩
    exact this (Ideal.mem_map_of_mem _ hj)
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb


theorem step6 {O R X : Type} [CommRing O] [CommRing R] {g : ℕ} [AddCommGroup X] [Module R X]
    [Module (MvPowerSeries (Fin g) O) X] (m : Ideal R) (r : Fin g → R) (hrm : ∀ i, r i ∈ m)
    (hrX : ∀ i (x : X), (MvPowerSeries.X i : MvPowerSeries (Fin g) O) • x = r i • x)
    (hact : ∀ s : MvPowerSeries (Fin g) O, ∃ r : R, ∀ x : X, s • x = r • x) :
    ∀ n : ℕ, ∀ t ∈ (Ideal.span (Set.range (MvPowerSeries.X (σ := Fin g) (R := O)))) ^ n,
      ∀ x : X, t • x ∈ (m ^ n • ⊤ : Submodule R X) := by
  have Q : ∀ n : ℕ, ∀ a ∈ Ideal.span (Set.range (MvPowerSeries.X (σ := Fin g) (R := O))),
      ∀ z ∈ (m ^ n • ⊤ : Submodule R X), a • z ∈ (m ^ (n + 1) • ⊤ : Submodule R X) := by
    intro n a ha z hz
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [hrX, pow_succ', Submodule.mul_smul]
      exact Submodule.smul_mem_smul (hrm i) hz
    | zero => rw [zero_smul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb
    | smul c a _ ha =>
      obtain ⟨rc, hrc⟩ := hact c
      rw [smul_eq_mul, mul_smul, hrc]
      exact Submodule.smul_mem _ _ ha
  intro n
  induction n with
  | zero => intro t _ x; simp
  | succ n ih =>
    intro t ht x
    rw [pow_succ'] at ht
    refine Submodule.mul_induction_on ht ?_ ?_
    · intro a ha b hb; rw [mul_smul]; exact Q n a ha _ (ih b hb x)
    · intro a b ha hb; rw [add_smul]; exact add_mem ha hb

theorem step5 {O R X : Type} [CommRing O] [CommRing R] [Algebra O R] {g : ℕ} [AddCommGroup X]
    [Module O X] [Module R X] [IsScalarTower O R X]
    [Module (MvPowerSeries (Fin g) O) X] [IsScalarTower O (MvPowerSeries (Fin g) O) X]
    (r : Fin g → R)
    (hrX : ∀ i (x : X), (MvPowerSeries.X i : MvPowerSeries (Fin g) O) • x = r i • x)
    (p : MvPolynomial (Fin g) O) :
    ∀ x : X, (p : MvPowerSeries (Fin g) O) • x = MvPolynomial.aeval r p • x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro x
    rw [MvPolynomial.coe_C, MvPolynomial.aeval_C, MvPowerSeries.c_eq_algebraMap,
      algebraMap_smul, algebraMap_smul]
  | add p q hp hq => intro x; rw [MvPolynomial.coe_add, add_smul, hp, hq, map_add, add_smul]
  | mul_X p i hp =>
    intro x
    rw [MvPolynomial.coe_mul, mul_smul, MvPolynomial.coe_X, hrX, hp, map_mul,
      MvPolynomial.aeval_X, mul_smul]


theorem finR {R S X : Type} [CommRing R] [CommRing S] [AddCommGroup X] [Module R X] [Module S X]
    (hfin : Module.Finite S X) (hact : ∀ s : S, ∃ r : R, ∀ x : X, s • x = r • x) :
    Module.Finite R X := by
  obtain ⟨T, hT⟩ := hfin.fg_top
  refine ⟨⟨T, ?_⟩⟩
  rw [eq_top_iff]
  intro x hx0
  clear hx0
  have hx : x ∈ Submodule.span S (T : Set X) := hT ▸ trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul s y _ hy =>
    obtain ⟨r, hr⟩ := hact s
    rw [hr]; exact Submodule.smul_mem _ _ hy

theorem chooseR {O R X : Type} [CommRing O] [IsLocalRing O] [CommRing R] [IsLocalRing R] {g : ℕ}
    [AddCommGroup X] [Module R X] [Module (MvPowerSeries (Fin g) O) X]
    (hfin : Module.Finite (MvPowerSeries (Fin g) O) X)
    (hact : ∀ s : MvPowerSeries (Fin g) O, ∃ r : R, ∀ x : X, s • x = r • x) (i : Fin g) :
    ∃ r ∈ IsLocalRing.maximalIdeal R, ∀ x : X,
      (MvPowerSeries.X i : MvPowerSeries (Fin g) O) • x = r • x := by
  obtain ⟨r, hr⟩ := hact (MvPowerSeries.X i)
  by_cases hm : r ∈ IsLocalRing.maximalIdeal R
  · exact ⟨r, hm, hr⟩
  · have hu : IsUnit r := by
      by_contra h; exact hm ((IsLocalRing.mem_maximalIdeal r).mpr h)
    obtain ⟨u, rfl⟩ := hu
    have hbot : (⊤ : Submodule (MvPowerSeries (Fin g) O) X) = ⊥ := by
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
        (Ideal.span {(MvPowerSeries.X i : MvPowerSeries (Fin g) O)})
      · exact hfin.fg_top
      · intro x _
        have : x = (MvPowerSeries.X i : MvPowerSeries (Fin g) O) • ((↑u⁻¹ : R) • x) := by
          rw [hr, smul_smul, Units.mul_inv, one_smul]
        rw [this]
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
      · rw [Ideal.span_le, Set.singleton_subset_iff,
          IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
        show _ ∈ IsLocalRing.maximalIdeal _
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
          MvPowerSeries.constantCoeff_X]
        exact not_isUnit_zero
    refine ⟨0, zero_mem _, fun x => ?_⟩
    have hx : x ∈ (⊥ : Submodule (MvPowerSeries (Fin g) O) X) := hbot ▸ trivial
    rw [(Submodule.mem_bot _).mp hx, smul_zero, smul_zero]


theorem key {O R X : Type} [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] {g : ℕ}
    [AddCommGroup X] [Module O X] [Module R X] [IsScalarTower O R X]
    [Module (MvPowerSeries (Fin g) O) X] [IsScalarTower O (MvPowerSeries (Fin g) O) X]
    (hfin : Module.Finite (MvPowerSeries (Fin g) O) X)
    (hact : ∀ s : MvPowerSeries (Fin g) O, ∃ r : R, ∀ x : X, s • x = r • x) :
    Module.Finite R X ∧
      ∃ ι : MvPowerSeries (Fin g) O →ₐ[O] R, ∀ (s : MvPowerSeries (Fin g) O) (x : X),
        s • x = ι s • x := by
  have hRfin : Module.Finite R X := finR hfin hact
  refine ⟨hRfin, ?_⟩
  choose r hrm hrX using chooseR (O := O) (R := R) hfin hact
  set m := IsLocalRing.maximalIdeal R
  let ev : MvPolynomial (Fin g) O →ₐ[O] R := MvPolynomial.aeval r
  have hJ : ∀ n, MvPolynomial.idealOfVars (Fin g) O ^ n ≤ (m ^ n).comap ev := by
    intro n
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    apply Ideal.pow_right_mono
    rw [Ideal.map_le_iff_le_comap, MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simpa [ev] using hrm i
  let f : (n : ℕ) → MvPowerSeries (Fin g) O →ₐ[O] R ⧸ m ^ n := fun n =>
    (Ideal.quotientMapₐ (m ^ n) ev (hJ n)).comp
      ((MvPowerSeries.truncTotalAlgHom (Fin g) O n).restrictScalars O)
  have hf : ∀ {a b : ℕ} (hle : a ≤ b),
      (Ideal.Quotient.factorₐ O (Ideal.pow_le_pow_right hle)).comp (f b) = f a := by
    intro a b hle
    ext s
    simp only [f, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      MvPowerSeries.truncTotalAlgHom_apply, Ideal.Quotient.factorₐ_apply]
    change Ideal.Quotient.factor _ (Ideal.Quotient.mk (m ^ b) (ev (MvPowerSeries.truncTotal b s))) =
      Ideal.Quotient.mk (m ^ a) (ev (MvPowerSeries.truncTotal a s))
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
    exact hJ a (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl s)
  let ι := IsAdicComplete.liftAlgHom m f hf
  refine ⟨ι, fun s x => ?_⟩
  have hkey : ∀ n, s • x - ι s • x ∈ (m ^ n • ⊤ : Submodule R X) := by
    intro n
    have h1 := step6 m r hrm hrX hact n _ (memI n s) x
    have h2 := step5 r hrX (MvPowerSeries.truncTotal n s) x
    have h3 : ev (MvPowerSeries.truncTotal n s) - ι s ∈ m ^ n := by
      have := IsAdicComplete.mk_liftAlgHom m f hf n s
      rw [← Ideal.Quotient.eq]
      exact this.symm
    have h4 : (ev (MvPowerSeries.truncTotal n s) - ι s) • x ∈ (m ^ n • ⊤ : Submodule R X) :=
      Submodule.smul_mem_smul h3 trivial
    have e : s • x - ι s • x = (s - ((MvPowerSeries.truncTotal n s : MvPolynomial (Fin g) O) :
        MvPowerSeries (Fin g) O)) • x + (ev (MvPowerSeries.truncTotal n s) - ι s) • x := by
      rw [sub_smul, sub_smul, h2]; abel
    rw [e]; exact add_mem h1 h4
  have hK := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := X) m
    (IsLocalRing.maximalIdeal_le_jacobson _)
  have hmem : s • x - ι s • x ∈ (⨅ i : ℕ, m ^ i • ⊤ : Submodule R X) :=
    (Submodule.mem_iInf _).mpr hkey
  rw [hK] at hmem
  exact sub_eq_zero.mp ((Submodule.mem_bot R).mp hmem)

end OMA.P389735

theorem OMA.solution : type_of% @OMA.S_mo_389735.main := by
  intro O _ _ _ _ R _ _ _ _ _ _ g X _ _ _ _ _ _ hfin hact
  exact OMA.P389735.key hfin hact
