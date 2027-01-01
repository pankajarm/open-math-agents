import OMAStatements.S_mo_320543_c2
import Mathlib

open CategoryTheory TensorProduct

namespace MO320543C2

open OMA.S_mo_320543_c2

section Local

variable {A : Type} [Ring A] [IsLocalRing A]

/-- Non-units of a Noetherian local ring lie in the Jacobson radical. -/
theorem mem_jacobson [IsNoetherianRing A] {x : A} (hx : ¬ IsUnit x) : x ∈ Ring.jacobson A := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  have h1 : ¬ IsUnit (-(y * x)) := by
    rw [IsUnit.neg_iff]
    rintro ⟨u, hu⟩
    have h : (↑u⁻¹ * y) * x = 1 := by rw [mul_assoc, ← hu, Units.inv_mul]
    exact hx ⟨⟨x, ↑u⁻¹ * y, mul_eq_one_symm h, h⟩, rfl⟩
  obtain ⟨u, hu⟩ := (IsLocalRing.isUnit_or_isUnit_of_add_one
    (show -(y * x) + (1 + y * x) = 1 by abel)).resolve_left h1
  refine ⟨↑u⁻¹, ?_⟩
  have : (↑u⁻¹ : A) * (1 + y * x) = 1 := by rw [← hu, Units.inv_mul]
  rw [Ideal.mem_bot, mul_assoc, sub_eq_zero, ← this]
  noncomm_ring

/-- In an Artinian local ring some nonzero element kills the radical from the left. -/
theorem exists_annihilator [IsArtinianRing A] :
    ∃ s : A, s ≠ 0 ∧ ∀ x ∈ Ring.jacobson A, s * x = 0 := by
  classical
  have hnil : ∃ n, Ring.jacobson A ^ n = 0 := IsSemiprimaryRing.isNilpotent
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hnil = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have h := Nat.find_spec hnil
    rw [h0, Submodule.pow_zero, Ideal.one_eq_top] at h
    exact top_ne_bot h
  have h1 : Ring.jacobson A ^ m ≠ 0 := Nat.find_min hnil (by omega)
  have h2 := Nat.find_spec hnil
  rw [hm] at h2
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  refine ⟨s, hs0, fun x hx => ?_⟩
  have h3 : s * x ∈ Ring.jacobson A ^ m * Ring.jacobson A := Ideal.mul_mem_mul hs hx
  rw [← Submodule.pow_succ, h2] at h3
  simpa using h3

/-- A finitely generated projective module killed by such an element is zero. -/
theorem subsingleton_of_killed [IsNoetherianRing A] {K : Type} [AddCommGroup K] [Module A K]
    [Module.Finite A K] [Module.Projective A K] {s : A} (hs0 : s ≠ 0)
    (hK : ∀ v : K, s • v = 0) : Subsingleton K := by
  obtain ⟨g, hg⟩ := Module.projective_def'.mp ‹Module.Projective A K›
  have htop : (⊤ : Submodule A K) = ⊥ := by
    refine Submodule.FG.eq_bot_of_le_jacobson_smul Module.Finite.fg_top fun v _ => ?_
    have hv : Finsupp.linearCombination A id (g v) = v := LinearMap.congr_fun hg v
    rw [← hv, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun y _ => Submodule.smul_mem_smul ?_ trivial
    refine mem_jacobson fun hu => hs0 ?_
    have h : s * g v y = 0 := by
      have := congrArg (fun w => w y) (g.map_smul s v)
      simpa [hK] using this.symm
    exact (hu.mul_left_eq_zero).mp h
  exact (Submodule.subsingleton_iff A).mp (subsingleton_of_bot_eq_top htop.symm)

omit [IsLocalRing A] in
/-- A finite generating set none of whose elements is redundant. -/
theorem exists_irredundant (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ t : Finset M, Submodule.span A (t : Set M) = ⊤ ∧
      ∀ t' ⊂ t, Submodule.span A (t' : Set M) ≠ ⊤ := by
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule A M).FG)
  induction t using Finset.strongInduction with
  | H t ih =>
    by_cases h : ∃ t' ⊂ t, Submodule.span A (t' : Set M) = ⊤
    · obtain ⟨t', h1, h2⟩ := h
      exact ih t' h1 h2
    · push Not at h
      exact ⟨t, ht, h⟩

/-- Relations between irredundant generators have all coefficients in the radical. -/
theorem coeff_mem [IsNoetherianRing A] {M : Type} [AddCommGroup M] [Module A M] {t : Finset M}
    (ht : Submodule.span A (t : Set M) = ⊤)
    (hmin : ∀ t' ⊂ t, Submodule.span A (t' : Set M) ≠ ⊤) (v : t →₀ A)
    (hv : Finsupp.linearCombination A ((↑) : t → M) v = 0) (i : t) : v i ∈ Ring.jacobson A := by
  classical
  refine mem_jacobson fun ⟨u, hu⟩ => hmin (t.erase i) (Finset.erase_ssubset i.2) ?_
  set P := Submodule.span A ((t.erase i : Finset M) : Set M) with hP
  have hmem : ∀ j : t, j ≠ i → (j : M) ∈ P := fun j hj =>
    Submodule.subset_span (by simpa using fun h => hj (Subtype.ext h))
  have hi : (i : M) ∈ P := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hv
    have h1 : v i • (i : M) ∈ P := by
      rw [eq_neg_of_add_eq_zero_left hv]
      exact P.neg_mem (P.sum_mem fun j hj => P.smul_mem _ (hmem j (Finset.ne_of_mem_erase hj)))
    have h2 := P.smul_mem (↑u⁻¹ : A) h1
    rwa [← hu, smul_smul, Units.inv_mul, one_smul] at h2
  rw [eq_top_iff, ← ht, Submodule.span_le]
  intro x hx
  by_cases h : (⟨x, hx⟩ : t) = i
  · rw [← h] at hi
    exact hi
  · exact hmem ⟨x, hx⟩ h

/-- Finite projective dimension implies projective for finitely generated modules. -/
theorem projective_of_hasProjectiveDimensionLT [IsArtinianRing A] (n : ℕ) :
    ∀ M : ModuleCat.{0} A, Module.Finite A M → HasProjectiveDimensionLT M (n + 1) →
      Module.Projective A M := by
  induction n with
  | zero =>
    intro M _ h
    rw [IsProjective.iff_projective]
    exact (projective_iff_hasProjectiveDimensionLT_one).mpr h
  | succ n ih =>
    intro M _ h
    obtain ⟨t, ht, hmin⟩ := exists_irredundant (A := A) M
    let f : (t →₀ A) →ₗ[A] M := Finsupp.linearCombination A ((↑) : t → M)
    have hf : Function.Surjective f := by
      rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
      simpa using ht
    have hS := LinearMap.shortExact_shortComplexKer hf
    have h1 : HasProjectiveDimensionLT f.shortComplexKer.X₁ (n + 1) :=
      (hS.hasProjectiveDimensionLT_X₃_iff n
        ((IsProjective.iff_projective (t →₀ A)).mp inferInstance)).mp h
    have hp : Module.Projective A (LinearMap.ker f) :=
      ih f.shortComplexKer.X₁ (inferInstanceAs (Module.Finite A (LinearMap.ker f))) h1
    obtain ⟨s, hs0, hs⟩ := exists_annihilator (A := A)
    have hsub : Subsingleton (LinearMap.ker f) := by
      refine subsingleton_of_killed hs0 fun v => ?_
      apply Subtype.ext
      ext i
      exact hs _ (coeff_mem ht hmin v.1 v.2 i)
    have hinj : Function.Injective f :=
      LinearMap.ker_eq_bot.mp ((Submodule.subsingleton_iff_eq_bot).mp hsub)
    exact Module.Projective.of_equiv (LinearEquiv.ofBijective f ⟨hinj, hf⟩)

theorem finitisticDimension_eq_zero [IsArtinianRing A] : finitisticDimension A = 0 := by
  apply le_antisymm
  · apply sSup_le
    rintro d ⟨M, hM, htop, rfl⟩
    obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff M).mp htop
    have hp := projective_of_hasProjectiveDimensionLT n M hM hn
    have h0 := (projective_iff_hasProjectiveDimensionLE_zero M).mp
      ((IsProjective.iff_projective M).mp hp)
    exact_mod_cast (projectiveDimension_le_iff M 0).mpr h0
  · have h := ModuleCat.projectiveDimension_eq_zero_of_projective (ModuleCat.of A A)
    refine le_sSup ⟨ModuleCat.of A A, inferInstance, ?_, h⟩
    rw [h]
    exact ne_of_beq_false rfl

/-- A local ring is indecomposable as a module over itself. -/
theorem indecomposable_self [IsNoetherianRing A] : IsIndecomposable A A := by
  refine ⟨inferInstance, fun N N' h => ?_⟩
  have h1 : (1 : A) ∈ N ⊔ N' := by rw [h.sup_eq_top]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab with hu | hu
  · right
    have : N = ⊤ := Ideal.eq_top_of_isUnit_mem N ha hu
    rw [this] at h
    exact top_disjoint.mp h.disjoint
  · left
    have : N' = ⊤ := Ideal.eq_top_of_isUnit_mem N' hb hu
    rw [this] at h
    exact disjoint_top.mp h.disjoint

end Local

section Transfer

variable {R M M' : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

theorem indecomposable_of_equiv (e : M ≃ₗ[R] M') (h : IsIndecomposable R M) :
    IsIndecomposable R M' := by
  refine ⟨have := h.1; e.symm.toEquiv.nontrivial, fun N N' hN => ?_⟩
  have h1 := h.2 _ _ ((Submodule.orderIsoMapComap e).symm.isCompl hN)
  have key : ∀ P : Submodule R M', P.comap (e : M →ₗ[R] M') = ⊥ → P = ⊥ := by
    intro P hP
    rw [Submodule.eq_bot_iff] at hP ⊢
    intro x hx
    have := hP (e.symm x) (by simpa using hx)
    simpa using this
  exact h1.imp (key N) (key N')

theorem isBasicModule (h : IsIndecomposable R M) : IsBasicModule R M := by
  refine ⟨1, fun _ => ⊤, ?_, fun _ => indecomposable_of_equiv Submodule.topEquiv.symm h,
    fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  exact ⟨iSupIndep_subsingleton _, by simp⟩

end Transfer

instance {A : Type} [Ring A] [IsLocalRing A] : IsLocalRing Aᵐᵒᵖ where
  isUnit_or_isUnit_of_add_one {a b} h := by
    have h' : a.unop + b.unop = 1 := congrArg MulOpposite.unop h
    exact (IsLocalRing.isUnit_or_isUnit_of_add_one h').imp
      (fun u => by simpa using u) (fun u => by simpa using u)

/-- The right module `A` is the regular module of the opposite ring. -/
def opEquiv (A : Type) [Ring A] : Aᵐᵒᵖ ≃ₗ[Aᵐᵒᵖ] A where
  toFun := MulOpposite.unop
  invFun := MulOpposite.op
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- A bimodule that is indecomposable as a left module is indecomposable. -/
theorem bimodule_indecomposable (k A : Type) [Field k] [Ring A] [Algebra k A]
    (h : IsIndecomposable A A) : RegularBimoduleIndecomposable k A := by
  letI : Module (A ⊗[k] Aᵐᵒᵖ) A := TensorProduct.Algebra.module
  refine ⟨h.1, fun N N' hN => ?_⟩
  have hsmul : ∀ (a x : A), (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x = a • x := by
    intro a x
    rw [TensorProduct.Algebra.smul_def]
    simp
  let r : Submodule (A ⊗[k] Aᵐᵒᵖ) A → Submodule A A := fun P =>
    { carrier := P
      add_mem' := P.add_mem
      zero_mem' := P.zero_mem
      smul_mem' := fun a x hx => by
        rw [← hsmul]
        exact P.smul_mem _ hx }
  have hc : IsCompl (r N) (r N') := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      exact (Submodule.disjoint_def.mp hN.disjoint) x hx hx'
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x ∈ N ⊔ N' := by rw [hN.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
      exact Submodule.mem_sup.mpr ⟨a, ha, b, hb, hab⟩
  have key : ∀ P, r P = ⊥ → P = ⊥ := by
    intro P hP
    rw [Submodule.eq_bot_iff] at hP ⊢
    exact hP
  exact (h.2 _ _ hc).imp (key N) (key N')

end MO320543C2

open MO320543C2 in
theorem OMA.solution : type_of% @OMA.S_mo_320543_c2.main := by
  intro k A _ _ _ _ _
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : Module.Finite k Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k)
  have : IsArtinianRing Aᵐᵒᵖ := IsArtinianRing.of_finite k Aᵐᵒᵖ
  have h1 := finitisticDimension_eq_zero (A := A)
  have h2 := finitisticDimension_eq_zero (A := Aᵐᵒᵖ)
  have : Module.Projective Aᵐᵒᵖ A := Module.Projective.of_equiv (opEquiv A)
  refine ⟨h1, h2, bimodule_indecomposable k A indecomposable_self,
    isBasicModule indecomposable_self,
    isBasicModule (indecomposable_of_equiv (opEquiv A) indecomposable_self), ?_, ?_⟩
  · rw [h2]
    exact ModuleCat.projectiveDimension_eq_zero_of_projective (ModuleCat.of Aᵐᵒᵖ A)
  · rw [h1]
    exact ModuleCat.projectiveDimension_eq_zero_of_projective (ModuleCat.of A A)
