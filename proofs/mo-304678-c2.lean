import OMAStatements.S_mo_304678_c2

namespace OMA.P_mo_304678_c2

open OMA.S_mo_304678_c2

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Part 1: Properties of orthogonal reflections -/

private lemma inner_self_pos_of_ne_zero {α : V} (hα : α ≠ 0) : 0 < inner ℝ α α := by
  rw [real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hα)

private lemma inner_self_ne_zero_of_ne_zero {α : V} (hα : α ≠ 0) : inner ℝ α α ≠ 0 :=
  ne_of_gt (inner_self_pos_of_ne_zero hα)

private lemma orthRefl_self {α : V} (hα : α ≠ 0) : orthRefl α α = -α := by
  unfold orthRefl
  have hne : inner ℝ α α ≠ 0 := inner_self_ne_zero_of_ne_zero hα
  have hcoef : (2 * inner ℝ α α) / inner ℝ α α = 2 := by
    field_simp [hne]
  rw [hcoef]
  module

private lemma orthRefl_add (α u v : V) :
    orthRefl α (u + v) = orthRefl α u + orthRefl α v := by
  unfold orthRefl
  rw [inner_add_left]
  have hcoef : (2 * (inner ℝ u α + inner ℝ v α)) / inner ℝ α α =
      (2 * inner ℝ u α) / inner ℝ α α + (2 * inner ℝ v α) / inner ℝ α α := by
    ring
  rw [hcoef, add_smul]
  abel

private lemma orthRefl_smul (α : V) (c : ℝ) (v : V) :
    orthRefl α (c • v) = c • orthRefl α v := by
  unfold orthRefl
  rw [real_inner_smul_left]
  have hcoef : (2 * (c * inner ℝ v α)) / inner ℝ α α =
      c * ((2 * inner ℝ v α) / inner ℝ α α) := by
    ring
  rw [hcoef, mul_smul, smul_sub]

private lemma orthRefl_neg_left (α v : V) : orthRefl (-α) v = orthRefl α v := by
  unfold orthRefl
  rw [inner_neg_right, inner_neg_left, inner_neg_right, neg_neg]
  have hcoef : (2 * -inner ℝ v α) / inner ℝ α α = -((2 * inner ℝ v α) / inner ℝ α α) := by
    ring
  rw [hcoef, neg_smul, smul_neg, neg_neg]

private lemma orthRefl_neg_right (α v : V) : orthRefl α (-v) = -orthRefl α v := by
  have h := orthRefl_smul α (-1 : ℝ) v
  simpa using h

private lemma orthRefl_inner_self {α : V} (hα : α ≠ 0) (v : V) :
    inner ℝ (orthRefl α v) α = -inner ℝ v α := by
  unfold orthRefl
  rw [inner_sub_left, real_inner_smul_left]
  have hne : inner ℝ α α ≠ 0 := inner_self_ne_zero_of_ne_zero hα
  field_simp [hne]
  ring

private lemma orthRefl_invol {α : V} (hα : α ≠ 0) (v : V) :
    orthRefl α (orthRefl α v) = v := by
  have hinner : inner ℝ (orthRefl α v) α = -inner ℝ v α := orthRefl_inner_self hα v
  change orthRefl α v - ((2 * inner ℝ (orthRefl α v) α) / inner ℝ α α) • α = v
  rw [hinner]
  unfold orthRefl
  have hcoef : (2 * -inner ℝ v α) / inner ℝ α α = -((2 * inner ℝ v α) / inner ℝ α α) := by
    ring
  rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma orthRefl_inner {α : V} (hα : α ≠ 0) (u v : V) :
    inner ℝ (orthRefl α u) (orthRefl α v) = inner ℝ u v := by
  unfold orthRefl
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right,
    real_inner_comm α v]
  have hne : inner ℝ α α ≠ 0 := inner_self_ne_zero_of_ne_zero hα
  field_simp [hne]
  ring

private lemma orthRefl_norm {α : V} (hα : α ≠ 0) (v : V) :
    ‖orthRefl α v‖ = ‖v‖ := by
  have hsq : ‖orthRefl α v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, orthRefl_inner hα]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma orthRefl_eq_self_of_inner_zero {α v : V} (h : inner ℝ v α = 0) :
    orthRefl α v = v := by
  simp [orthRefl, h]

private lemma orthRefl_eq_self_iff {α : V} (hα : α ≠ 0) (v : V) :
    orthRefl α v = v ↔ inner ℝ v α = 0 := by
  constructor
  · intro h
    have hsub : ((2 * inner ℝ v α) / inner ℝ α α) • α = 0 := by
      unfold orthRefl at h
      exact sub_eq_self.mp h
    have hcoef : (2 * inner ℝ v α) / inner ℝ α α = 0 := (smul_eq_zero.mp hsub).resolve_right hα
    have hmul : 2 * inner ℝ v α = 0 :=
      (div_eq_zero_iff.mp hcoef).resolve_right (inner_self_ne_zero_of_ne_zero hα)
    linarith
  · exact orthRefl_eq_self_of_inner_zero

private noncomputable def orthReflEquiv {α : V} (hα : α ≠ 0) : V ≃ₗᵢ[ℝ] V where
  toFun := orthRefl α
  map_add' := orthRefl_add α
  map_smul' := orthRefl_smul α
  invFun := orthRefl α
  left_inv := orthRefl_invol hα
  right_inv := orthRefl_invol hα
  norm_map' := orthRefl_norm hα

private lemma orthReflEquiv_apply {α : V} (hα : α ≠ 0) (v : V) :
    orthReflEquiv hα v = orthRefl α v :=
  rfl

private lemma orthReflEquiv_symm_apply {α : V} (hα : α ≠ 0) (v : V) :
    (orthReflEquiv hα)⁻¹ v = orthRefl α v :=
  rfl

/-! ### Part 2: Root partition and `rho = rhoL + rhoU` -/

private lemma ne_zero_of_mem_roots (R : ParabolicRootSystem V) {α : V} (hα : α ∈ R.roots) :
    α ≠ 0 := by
  intro h
  subst h
  exact R.zero_not_mem hα

private lemma neg_mem_roots (R : ParabolicRootSystem V) {α : V} (hα : α ∈ R.roots) :
    -α ∈ R.roots := by
  have hne : α ≠ 0 := ne_zero_of_mem_roots R hα
  rw [← orthRefl_self hne]
  exact R.refl_mem α hα α hα

private lemma mem_posRoots (R : ParabolicRootSystem V) {α : V} :
    α ∈ posRoots R ↔ α ∈ R.roots ∧ 0 < inner ℝ R.v0 α := by
  simp [posRoots]

private lemma mem_leviRoots (R : ParabolicRootSystem V) {α : V} :
    α ∈ leviRoots R ↔ α ∈ R.roots ∧ inner ℝ R.x α = 0 := by
  simp [leviRoots]

private lemma mem_posLeviRoots (R : ParabolicRootSystem V) {α : V} :
    α ∈ posLeviRoots R ↔ α ∈ R.roots ∧ 0 < inner ℝ R.v0 α ∧ inner ℝ R.x α = 0 := by
  simp [posLeviRoots, posRoots, and_assoc]

private lemma mem_nilRoots (R : ParabolicRootSystem V) {α : V} :
    α ∈ nilRoots R ↔ α ∈ R.roots ∧ 0 < inner ℝ R.x α := by
  simp [nilRoots]

private lemma nilRoots_subset_posRoots (R : ParabolicRootSystem V) :
    nilRoots R ⊆ posRoots R := by
  intro α hα
  rcases (mem_nilRoots R).mp hα with ⟨hmem, hxpos⟩
  rw [mem_posRoots]
  refine ⟨hmem, ?_⟩
  have hvne : inner ℝ R.v0 α ≠ 0 := R.v0_regular α hmem
  rcases lt_or_gt_of_ne hvne with hlt | hgt
  · exfalso
    have hneg_mem : -α ∈ R.roots := neg_mem_roots R hmem
    have hneg_v0 : 0 < inner ℝ R.v0 (-α) := by
      rw [inner_neg_right]
      linarith
    have hneg_x : 0 ≤ inner ℝ R.x (-α) := R.x_nonneg_pos (-α) hneg_mem hneg_v0
    rw [inner_neg_right] at hneg_x
    linarith
  · exact hgt

private lemma disjoint_posLeviRoots_nilRoots (R : ParabolicRootSystem V) :
    Disjoint (posLeviRoots R) (nilRoots R) := by
  rw [Finset.disjoint_left]
  intro α hL hU
  have hx0 : inner ℝ R.x α = 0 := ((mem_posLeviRoots R).mp hL).2.2
  have hxpos : 0 < inner ℝ R.x α := ((mem_nilRoots R).mp hU).2
  linarith

private lemma posRoots_eq_disjUnion (R : ParabolicRootSystem V) :
    posRoots R = (posLeviRoots R).disjUnion (nilRoots R) (disjoint_posLeviRoots_nilRoots R) := by
  ext α
  rw [Finset.mem_disjUnion, mem_posRoots, mem_posLeviRoots, mem_nilRoots]
  constructor
  · rintro ⟨hmem, hv0⟩
    have hxnn : 0 ≤ inner ℝ R.x α := R.x_nonneg_pos α hmem hv0
    rcases eq_or_lt_of_le hxnn with hx0 | hxpos
    · exact Or.inl ⟨hmem, hv0, hx0.symm⟩
    · exact Or.inr ⟨hmem, hxpos⟩
  · rintro (⟨hmem, hv0, _⟩ | ⟨hmem, hxpos⟩)
    · exact ⟨hmem, hv0⟩
    · exact (mem_posRoots R).mp (nilRoots_subset_posRoots R ((mem_nilRoots R).mpr ⟨hmem, hxpos⟩))

private lemma rho_eq_rhoL_add_rhoU (R : ParabolicRootSystem V) :
    rho R = rhoL R + rhoU R := by
  unfold rho rhoL rhoU
  rw [posRoots_eq_disjUnion R, Finset.sum_disjUnion, smul_add]

/-! ### Part 3: Levi Weyl group and averaging identity -/

private noncomputable def leviGen (R : ParabolicRootSystem V) (β : V) (hβ : β ∈ leviRoots R) :
    V ≃ₗᵢ[ℝ] V :=
  orthReflEquiv (ne_zero_of_mem_roots R ((mem_leviRoots R).mp hβ).1)

private noncomputable def leviWeyl (R : ParabolicRootSystem V) : Subgroup (V ≃ₗᵢ[ℝ] V) :=
  Subgroup.closure {g : V ≃ₗᵢ[ℝ] V | ∃ (β : V) (hβ : β ∈ leviRoots R), g = leviGen R β hβ}

private lemma leviGen_mem_leviWeyl (R : ParabolicRootSystem V) (β : V) (hβ : β ∈ leviRoots R) :
    leviGen R β hβ ∈ leviWeyl R :=
  Subgroup.subset_closure ⟨β, hβ, rfl⟩

private lemma leviGen_apply (R : ParabolicRootSystem V) (β : V) (hβ : β ∈ leviRoots R) (v : V) :
    leviGen R β hβ v = orthRefl β v :=
  rfl

private lemma inner_x_orthRefl_levi (R : ParabolicRootSystem V) {β : V} (hβ : β ∈ leviRoots R)
    (v : V) : inner ℝ R.x (orthRefl β v) = inner ℝ R.x v := by
  have hβx : inner ℝ R.x β = 0 := ((mem_leviRoots R).mp hβ).2
  unfold orthRefl
  rw [inner_sub_right, real_inner_smul_right, hβx, mul_zero, sub_zero]

private lemma leviWeyl_mem_roots_iff (R : ParabolicRootSystem V) {w : V ≃ₗᵢ[ℝ] V}
    (hw : w ∈ leviWeyl R) : ∀ α : V, w α ∈ R.roots ↔ α ∈ R.roots := by
  refine Subgroup.closure_induction
    (p := fun (w : V ≃ₗᵢ[ℝ] V) _ => ∀ α : V, w α ∈ R.roots ↔ α ∈ R.roots)
    ?mem ?one ?mul ?inv hw
  · rintro g ⟨β, hβ, rfl⟩ α
    have hβr : β ∈ R.roots := ((mem_leviRoots R).mp hβ).1
    have hβne : β ≠ 0 := ne_zero_of_mem_roots R hβr
    constructor
    · intro h
      have h2 := R.refl_mem β hβr (orthRefl β α) h
      rwa [orthRefl_invol hβne] at h2
    · intro h
      exact R.refl_mem β hβr α h
  · intro α
    rfl
  · intro x y _ _ hx hy α
    exact (hx (y α)).trans (hy α)
  · intro x _ hx α
    have h := (hx (x⁻¹ α)).symm
    have hcancel : x (x⁻¹ α) = α := x.apply_symm_apply α
    rwa [hcancel] at h

private lemma leviWeyl_inner_x (R : ParabolicRootSystem V) {w : V ≃ₗᵢ[ℝ] V}
    (hw : w ∈ leviWeyl R) : ∀ v : V, inner ℝ R.x (w v) = inner ℝ R.x v := by
  refine Subgroup.closure_induction
    (p := fun (w : V ≃ₗᵢ[ℝ] V) _ => ∀ v : V, inner ℝ R.x (w v) = inner ℝ R.x v)
    ?mem ?one ?mul ?inv hw
  · rintro g ⟨β, hβ, rfl⟩ v
    exact inner_x_orthRefl_levi R hβ v
  · intro v
    rfl
  · intro x y _ _ hx hy v
    exact (hx (y v)).trans (hy v)
  · intro x _ hx v
    have h := hx (x⁻¹ v)
    have hcancel : x (x⁻¹ v) = v := x.apply_symm_apply v
    rw [hcancel] at h
    exact h.symm

private lemma leviWeyl_mem_leviRoots_iff (R : ParabolicRootSystem V) {w : V ≃ₗᵢ[ℝ] V}
    (hw : w ∈ leviWeyl R) (α : V) : w α ∈ leviRoots R ↔ α ∈ leviRoots R := by
  rw [mem_leviRoots, mem_leviRoots, leviWeyl_mem_roots_iff R hw, leviWeyl_inner_x R hw]

private lemma leviWeyl_mem_nilRoots_iff (R : ParabolicRootSystem V) {w : V ≃ₗᵢ[ℝ] V}
    (hw : w ∈ leviWeyl R) (α : V) : w α ∈ nilRoots R ↔ α ∈ nilRoots R := by
  rw [mem_nilRoots, mem_nilRoots, leviWeyl_mem_roots_iff R hw, leviWeyl_inner_x R hw]

private lemma leviWeyl_fixes_orth (R : ParabolicRootSystem V) {w : V ≃ₗᵢ[ℝ] V}
    (hw : w ∈ leviWeyl R) {v : V} (hv : OrthToLevi R v) : w v = v := by
  refine Subgroup.closure_induction (p := fun (w : V ≃ₗᵢ[ℝ] V) _ => w v = v)
    ?mem ?one ?mul ?inv hw
  · rintro g ⟨β, hβ, rfl⟩
    exact orthRefl_eq_self_of_inner_zero (hv β hβ)
  · rfl
  · intro x y _ _ hx hy
    show x (y v) = v
    rw [hy, hx]
  · intro x _ hx
    apply x.injective
    have hcancel : x (x⁻¹ v) = v := x.apply_symm_apply v
    rw [hcancel, hx]

private lemma leviWeyl_sub_mem_span (R : ParabolicRootSystem V) {w : V ≃ₗᵢ[ℝ] V}
    (hw : w ∈ leviWeyl R) :
    ∀ v : V, w v - v ∈ Submodule.span ℝ (leviRoots R : Set V) := by
  refine Subgroup.closure_induction
    (p := fun (w : V ≃ₗᵢ[ℝ] V) _ => ∀ v : V, w v - v ∈ Submodule.span ℝ (leviRoots R : Set V))
    ?mem ?one ?mul ?inv hw
  · rintro g ⟨β, hβ, rfl⟩ v
    have hsub : orthRefl β v - v = (-((2 * inner ℝ v β) / inner ℝ β β)) • β := by
      unfold orthRefl
      module
    change orthRefl β v - v ∈ Submodule.span ℝ (leviRoots R : Set V)
    rw [hsub]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hβ)
  · intro v
    show v - v ∈ Submodule.span ℝ (leviRoots R : Set V)
    rw [sub_self]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy v
    have hsplit : (x * y) v - v = (x (y v) - y v) + (y v - v) := by
      show x (y v) - v = (x (y v) - y v) + (y v - v)
      abel
    rw [hsplit]
    exact Submodule.add_mem _ (hx (y v)) (hy v)
  · intro x _ hx v
    have hneg : x⁻¹ v - v = -(x (x⁻¹ v) - x⁻¹ v) := by
      have hcancel : x (x⁻¹ v) = v := x.apply_symm_apply v
      rw [hcancel]
      abel
    rw [hneg]
    exact Submodule.neg_mem _ (hx (x⁻¹ v))

private lemma leviWeyl_mem_span (R : ParabolicRootSystem V) {w : V ≃ₗᵢ[ℝ] V}
    (hw : w ∈ leviWeyl R) {u : V} (hu : u ∈ Submodule.span ℝ (leviRoots R : Set V)) :
    w u ∈ Submodule.span ℝ (leviRoots R : Set V) := by
  refine Submodule.span_induction (p := fun u _ => w u ∈ Submodule.span ℝ (leviRoots R : Set V))
    ?mem ?zero ?add ?smul hu
  · intro β hβ
    have hβ' : w β ∈ leviRoots R := (leviWeyl_mem_leviRoots_iff R hw β).mpr hβ
    exact Submodule.subset_span hβ'
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

private noncomputable def leviRestrict (R : ParabolicRootSystem V) :
    leviWeyl R → (R.roots → R.roots) :=
  fun w α => ⟨w.1 α.1, (leviWeyl_mem_roots_iff R w.2 α.1).mpr α.2⟩

private lemma leviRestrict_injective (R : ParabolicRootSystem V) :
    Function.Injective (leviRestrict R) := by
  intro w₁ w₂ h
  apply Subtype.ext
  ext v
  let g : V ≃ₗᵢ[ℝ] V := w₁.1⁻¹ * w₂.1
  have hg_mem : g ∈ leviWeyl R := (leviWeyl R).mul_mem ((leviWeyl R).inv_mem w₁.2) w₂.2
  have hg_roots : ∀ α ∈ R.roots, g α = α := by
    intro α hα
    have h12 : w₁.1 α = w₂.1 α := congrArg Subtype.val (congrFun h ⟨α, hα⟩)
    show w₁.1⁻¹ (w₂.1 α) = α
    rw [← h12]
    exact w₁.1.symm_apply_apply α
  have hg_span : ∀ u ∈ Submodule.span ℝ (leviRoots R : Set V), g u = u := by
    intro u hu
    refine Submodule.span_induction (p := fun u _ => g u = u) ?mem ?zero ?add ?smul hu
    · intro β hβ
      exact hg_roots β ((mem_leviRoots R).mp hβ).1
    · exact map_zero g
    · intro x y _ _ hx hy
      rw [map_add, hx, hy]
    · intro c x _ hx
      rw [map_smul, hx]
  have hgv_sub : g v - v ∈ Submodule.span ℝ (leviRoots R : Set V) :=
    leviWeyl_sub_mem_span R hg_mem v
  have hgu : g (g v - v) = g v - v := hg_span (g v - v) hgv_sub
  have hinner0 : inner ℝ (g v - v) (g v - v) = 0 := by
    rw [inner_sub_left]
    have hisom : inner ℝ (g v) (g v - v) = inner ℝ v (g v - v) := by
      conv_lhs => rw [← hgu]
      exact g.inner_map_map v (g v - v)
    rw [hisom, sub_self]
  have hgv_eq : g v = v := sub_eq_zero.mp (inner_self_eq_zero.mp hinner0)
  have h1 : w₁.1 (g v) = w₁.1 v := congrArg w₁.1 hgv_eq
  have h2 : w₁.1 (g v) = w₂.1 v := w₁.1.apply_symm_apply (w₂.1 v)
  exact h1.symm.trans h2

private lemma leviWeyl_finite (R : ParabolicRootSystem V) : Finite (leviWeyl R) :=
  Finite.of_injective (leviRestrict R) (leviRestrict_injective R)

private lemma rhoU_orthToLevi (R : ParabolicRootSystem V) : OrthToLevi R (rhoU R) := by
  intro β hβ
  have hβr : β ∈ R.roots := ((mem_leviRoots R).mp hβ).1
  have hβne : β ≠ 0 := ne_zero_of_mem_roots R hβr
  rw [← orthRefl_eq_self_iff hβne]
  let g : V ≃ₗᵢ[ℝ] V := leviGen R β hβ
  have hg_mem : g ∈ leviWeyl R := leviGen_mem_leviWeyl R β hβ
  show g (rhoU R) = rhoU R
  unfold rhoU
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_bij (fun α _ => g α) ?hi ?i_inj ?i_surj ?h
  · intro α hα
    exact (leviWeyl_mem_nilRoots_iff R hg_mem α).mpr hα
  · intro α₁ _ α₂ _ h
    exact g.injective h
  · intro α hα
    refine ⟨g α, (leviWeyl_mem_nilRoots_iff R hg_mem α).mpr hα, ?_⟩
    exact orthRefl_invol hβne α
  · intro _ _
    rfl

private lemma rhoL_mem_span (R : ParabolicRootSystem V) :
    rhoL R ∈ Submodule.span ℝ (leviRoots R : Set V) := by
  unfold rhoL
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro α hα
  have hmem : α ∈ leviRoots R := by
    rcases (mem_posLeviRoots R).mp hα with ⟨h1, _, h3⟩
    exact (mem_leviRoots R).mpr ⟨h1, h3⟩
  exact Submodule.subset_span hmem

private lemma inner_eq_zero_of_orthToLevi_of_mem_span (R : ParabolicRootSystem V) {s u : V}
    (hs : OrthToLevi R s) (hu : u ∈ Submodule.span ℝ (leviRoots R : Set V)) :
    inner ℝ s u = 0 := by
  refine Submodule.span_induction (p := fun u _ => inner ℝ s u = 0) ?mem ?zero ?add ?smul hu
  · intro β hβ
    exact hs β hβ
  · exact inner_zero_right s
  · intro x y _ _ hx hy
    rw [inner_add_right, hx, hy, add_zero]
  · intro c x _ hx
    rw [real_inner_smul_right, hx, mul_zero]

private lemma sum_leviWeyl_rhoL (R : ParabolicRootSystem V) [Fintype (leviWeyl R)] :
    ∑ w : leviWeyl R, w.1 (rhoL R) = 0 := by
  let s : V := ∑ w : leviWeyl R, w.1 (rhoL R)
  have hs_span : s ∈ Submodule.span ℝ (leviRoots R : Set V) := by
    apply Submodule.sum_mem
    intro w _
    exact leviWeyl_mem_span R w.2 (rhoL_mem_span R)
  have hs_orth : OrthToLevi R s := by
    intro β hβ
    have hβr : β ∈ R.roots := ((mem_leviRoots R).mp hβ).1
    have hβne : β ≠ 0 := ne_zero_of_mem_roots R hβr
    rw [← orthRefl_eq_self_iff hβne]
    let r : leviWeyl R := ⟨leviGen R β hβ, leviGen_mem_leviWeyl R β hβ⟩
    show r.1 s = s
    dsimp only [s]
    rw [map_sum]
    have hstep : ∀ w : leviWeyl R, r.1 (w.1 (rhoL R)) = (r * w).1 (rhoL R) := fun _ => rfl
    simp_rw [hstep]
    exact Equiv.sum_comp (Equiv.mulLeft r) (fun w : leviWeyl R => w.1 (rhoL R))
  have hinner0 : inner ℝ s s = 0 :=
    inner_eq_zero_of_orthToLevi_of_mem_span R hs_orth hs_span
  exact inner_self_eq_zero.mp hinner0

private lemma sum_leviWeyl_inner_rhoL (R : ParabolicRootSystem V) [Fintype (leviWeyl R)] (α : V) :
    ∑ w : leviWeyl R, inner ℝ (rhoL R) (w.1 α) = 0 := by
  have hstep : ∀ w : leviWeyl R, inner ℝ (rhoL R) (w.1 α) = inner ℝ ((w⁻¹).1 (rhoL R)) α := by
    intro w
    have hisom := w.1.inner_map_map ((w⁻¹).1 (rhoL R)) α
    have hcancel : w.1 ((w⁻¹).1 (rhoL R)) = rhoL R := w.1.apply_symm_apply (rhoL R)
    rw [hcancel] at hisom
    exact hisom
  simp_rw [hstep]
  rw [← sum_inner]
  have hsum : ∑ w : leviWeyl R, (w⁻¹).1 (rhoL R) = ∑ w : leviWeyl R, w.1 (rhoL R) :=
    Equiv.sum_comp (Equiv.inv (leviWeyl R)) (fun w : leviWeyl R => w.1 (rhoL R))
  rw [hsum, sum_leviWeyl_rhoL R, inner_zero_left]

private lemma master_averaging (R : ParabolicRootSystem V) [Fintype (leviWeyl R)]
    {lam : V} (hlam : OrthToLevi R lam) (α : V) :
    ∑ w : leviWeyl R, inner ℝ (lam + rho R) (w.1 α) =
      (Fintype.card (leviWeyl R) : ℝ) * inner ℝ (lam + rhoU R) α := by
  have horth : OrthToLevi R (lam + rhoU R) := by
    intro β hβ
    rw [inner_add_left, hlam β hβ, rhoU_orthToLevi R β hβ, add_zero]
  have hsplit : lam + rho R = (lam + rhoU R) + rhoL R := by
    rw [rho_eq_rhoL_add_rhoU R]
    abel
  have hterm : ∀ w : leviWeyl R,
      inner ℝ (lam + rho R) (w.1 α) =
        inner ℝ (lam + rhoU R) α + inner ℝ (rhoL R) (w.1 α) := by
    intro w
    rw [hsplit, inner_add_left]
    congr 1
    have hfix : w.1 (lam + rhoU R) = lam + rhoU R := leviWeyl_fixes_orth R w.2 horth
    conv_lhs => rw [← hfix]
    exact w.1.inner_map_map (lam + rhoU R) α
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    sum_leviWeyl_inner_rhoL R α, add_zero]

private lemma weaklyFair_of_weaklyGood (R : ParabolicRootSystem V)
    {lam : V} (hlam : OrthToLevi R lam) (hgood : WeaklyGood R lam) :
    WeaklyFair R lam := by
  have : Finite (leviWeyl R) := leviWeyl_finite R
  let : Fintype (leviWeyl R) := Fintype.ofFinite (leviWeyl R)
  intro α hα
  have hsum_nn : 0 ≤ ∑ w : leviWeyl R, inner ℝ (lam + rho R) (w.1 α) := by
    apply Finset.sum_nonneg
    intro w _
    exact hgood (w.1 α) ((leviWeyl_mem_nilRoots_iff R w.2 α).mpr hα)
  rw [master_averaging R hlam α] at hsum_nn
  have hcard : (0 : ℝ) < (Fintype.card (leviWeyl R) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  exact nonneg_of_mul_nonneg_right hsum_nn hcard

private lemma strictlyFair_of_strictlyGood (R : ParabolicRootSystem V)
    {lam : V} (hlam : OrthToLevi R lam) (hgood : StrictlyGood R lam) :
    StrictlyFair R lam := by
  have : Finite (leviWeyl R) := leviWeyl_finite R
  let : Fintype (leviWeyl R) := Fintype.ofFinite (leviWeyl R)
  intro α hα
  have hsum_pos : 0 < ∑ w : leviWeyl R, inner ℝ (lam + rho R) (w.1 α) := by
    apply Finset.sum_pos
    · intro w _
      exact hgood (w.1 α) ((leviWeyl_mem_nilRoots_iff R w.2 α).mpr hα)
    · exact ⟨(1 : leviWeyl R), Finset.mem_univ _⟩
  rw [master_averaging R hlam α] at hsum_pos
  have hcard : (0 : ℝ) < (Fintype.card (leviWeyl R) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  exact pos_of_mul_pos_right hsum_pos (le_of_lt hcard)

private lemma both_signs_and_neg_rhoU (R : ParabolicRootSystem V)
    (hne_ex : ∃ α ∈ nilRoots R, inner ℝ (rhoL R) α ≠ 0) :
    (∃ α ∈ nilRoots R, 0 < inner ℝ (rhoL R) α) ∧
    (∃ α ∈ nilRoots R, inner ℝ (rhoL R) α < 0) ∧
    OrthToLevi R (-rhoU R) ∧
    WeaklyFair R (-rhoU R) ∧
    ¬ WeaklyGood R (-rhoU R) := by
  have : Finite (leviWeyl R) := leviWeyl_finite R
  let : Fintype (leviWeyl R) := Fintype.ofFinite (leviWeyl R)
  rcases hne_ex with ⟨α₀, hα₀, hne⟩
  have hsum0 : ∑ w : leviWeyl R, inner ℝ (rhoL R) (w.1 α₀) = 0 :=
    sum_leviWeyl_inner_rhoL R α₀
  have hpos_ex : ∃ α ∈ nilRoots R, 0 < inner ℝ (rhoL R) α := by
    by_contra h
    push Not at h
    have hnn : ∀ w ∈ (Finset.univ : Finset (leviWeyl R)),
        0 ≤ -inner ℝ (rhoL R) (w.1 α₀) := by
      intro w _
      have hwα : w.1 α₀ ∈ nilRoots R := (leviWeyl_mem_nilRoots_iff R w.2 α₀).mpr hα₀
      linarith [h (w.1 α₀) hwα]
    have hneg_sum : ∑ w : leviWeyl R, (-inner ℝ (rhoL R) (w.1 α₀)) = 0 := by
      rw [Finset.sum_neg_distrib, hsum0, neg_zero]
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hneg_sum
    have h1 := hall0 (1 : leviWeyl R) (Finset.mem_univ _)
    have h1' : inner ℝ (rhoL R) α₀ = 0 := by
      have : -inner ℝ (rhoL R) α₀ = 0 := h1
      linarith
    exact hne h1'
  have hneg_ex : ∃ α ∈ nilRoots R, inner ℝ (rhoL R) α < 0 := by
    by_contra h
    push Not at h
    have hnn : ∀ w ∈ (Finset.univ : Finset (leviWeyl R)),
        0 ≤ inner ℝ (rhoL R) (w.1 α₀) := by
      intro w _
      exact h (w.1 α₀) ((leviWeyl_mem_nilRoots_iff R w.2 α₀).mpr hα₀)
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0
    have h1 := hall0 (1 : leviWeyl R) (Finset.mem_univ _)
    exact hne h1
  have horth_neg : OrthToLevi R (-rhoU R) := by
    intro β hβ
    rw [inner_neg_left, rhoU_orthToLevi R β hβ, neg_zero]
  have hwf_neg : WeaklyFair R (-rhoU R) := by
    intro α _
    rw [neg_add_cancel, inner_zero_left]
  have hnot_wg : ¬ WeaklyGood R (-rhoU R) := by
    intro hwg
    rcases hneg_ex with ⟨α₁, hα₁, hlt⟩
    have hge := hwg α₁ hα₁
    have heq : -rhoU R + rho R = rhoL R := by
      rw [rho_eq_rhoL_add_rhoU R]
      abel
    rw [heq] at hge
    linarith
  exact ⟨hpos_ex, hneg_ex, horth_neg, hwf_neg, hnot_wg⟩

private lemma general_part (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ParabolicRootSystem V) :
    rho R = rhoL R + rhoU R ∧
    OrthToLevi R (rhoU R) ∧
    (∀ lam : V, OrthToLevi R lam → WeaklyGood R lam → WeaklyFair R lam) ∧
    (∀ lam : V, OrthToLevi R lam → StrictlyGood R lam → StrictlyFair R lam) ∧
    ((∃ α ∈ nilRoots R, inner ℝ (rhoL R) α ≠ 0) →
      (∃ α ∈ nilRoots R, 0 < inner ℝ (rhoL R) α) ∧
      (∃ α ∈ nilRoots R, inner ℝ (rhoL R) α < 0) ∧
      OrthToLevi R (-rhoU R) ∧
      WeaklyFair R (-rhoU R) ∧
      ¬ WeaklyGood R (-rhoU R)) :=
  ⟨rho_eq_rhoL_add_rhoU R,
   rhoU_orthToLevi R,
   fun _ hlam hgood => weaklyFair_of_weaklyGood R hlam hgood,
   fun _ hlam hgood => strictlyFair_of_strictlyGood R hlam hgood,
   both_signs_and_neg_rhoU R⟩

end General

/-! ### Part 4: Explicit type `A_2` counterexample in `EuclideanSpace ℝ (Fin 3)` -/

section Counterexample

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def mk3 (a b c : ℝ) : E3 :=
  WithLp.toLp 2 ![a, b, c]

private lemma mk3_apply_0 (a b c : ℝ) : mk3 a b c 0 = a := rfl
private lemma mk3_apply_1 (a b c : ℝ) : mk3 a b c 1 = b := rfl
private lemma mk3_apply_2 (a b c : ℝ) : mk3 a b c 2 = c := rfl

private lemma mk3_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    mk3 a₁ b₁ c₁ + mk3 a₂ b₂ c₂ = mk3 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  ext i
  fin_cases i <;> rfl

private lemma mk3_sub (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    mk3 a₁ b₁ c₁ - mk3 a₂ b₂ c₂ = mk3 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := by
  ext i
  fin_cases i <;> rfl

private lemma mk3_neg (a b c : ℝ) :
    -mk3 a b c = mk3 (-a) (-b) (-c) := by
  ext i
  fin_cases i <;> rfl

private lemma mk3_smul (t a b c : ℝ) :
    t • mk3 a b c = mk3 (t * a) (t * b) (t * c) := by
  ext i
  fin_cases i <;> rfl

private lemma mk3_zero : (0 : E3) = mk3 0 0 0 := by
  ext i
  fin_cases i <;> rfl

private lemma mk3_eq_iff (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    mk3 a₁ b₁ c₁ = mk3 a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact congrFun (congrArg WithLp.ofLp h) 0
    · exact congrFun (congrArg WithLp.ofLp h) 1
    · exact congrFun (congrArg WithLp.ofLp h) 2
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private lemma inner_mk3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    inner ℝ (mk3 a₁ b₁ c₁) (mk3 a₂ b₂ c₂) = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, mk3_apply_0, mk3_apply_1, mk3_apply_2]
  ring

private noncomputable def r01 : E3 := mk3 1 (-1) 0
private noncomputable def r10 : E3 := mk3 (-1) 1 0
private noncomputable def r12 : E3 := mk3 0 1 (-1)
private noncomputable def r21 : E3 := mk3 0 (-1) 1
private noncomputable def r02 : E3 := mk3 1 0 (-1)
private noncomputable def r20 : E3 := mk3 (-1) 0 1

private noncomputable def a2Roots : Finset E3 :=
  {r01, r10, r12, r21, r02, r20}

private lemma neg_r01 : -r01 = r10 := by
  unfold r01 r10; rw [mk3_neg]; norm_num

private lemma neg_r10 : -r10 = r01 := by
  unfold r01 r10; rw [mk3_neg]; norm_num

private lemma neg_r12 : -r12 = r21 := by
  unfold r12 r21; rw [mk3_neg]; norm_num

private lemma neg_r21 : -r21 = r12 := by
  unfold r12 r21; rw [mk3_neg]; norm_num

private lemma neg_r02 : -r02 = r20 := by
  unfold r02 r20; rw [mk3_neg]; norm_num

private lemma neg_r20 : -r20 = r02 := by
  unfold r02 r20; rw [mk3_neg]; norm_num

private lemma a2Roots_neg_mem {α : E3} (hα : α ∈ a2Roots) : -α ∈ a2Roots := by
  simp only [a2Roots, Finset.mem_insert, Finset.mem_singleton] at hα ⊢
  rcases hα with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl neg_r01)
  · exact Or.inl neg_r10
  · exact Or.inr (Or.inr (Or.inr (Or.inl neg_r12)))
  · exact Or.inr (Or.inr (Or.inl neg_r21))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr neg_r02))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl neg_r20))))

private lemma orthRefl_pos_pos_mem {α β : E3}
    (hα : α = r01 ∨ α = r12 ∨ α = r02)
    (hβ : β = r01 ∨ β = r12 ∨ β = r02) :
    orthRefl α β ∈ a2Roots := by
  simp only [a2Roots, Finset.mem_insert, Finset.mem_singleton]
  rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl
  · refine Or.inr (Or.inl ?_)
    unfold orthRefl r01 r10; rw [inner_mk3, mk3_smul, mk3_sub, mk3_eq_iff]; norm_num
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    unfold orthRefl r01 r12 r02; rw [inner_mk3, inner_mk3, mk3_smul, mk3_sub, mk3_eq_iff]; norm_num
  · refine Or.inr (Or.inr (Or.inl ?_))
    unfold orthRefl r01 r12 r02; rw [inner_mk3, inner_mk3, mk3_smul, mk3_sub, mk3_eq_iff]; norm_num
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    unfold orthRefl r01 r12 r02; rw [inner_mk3, inner_mk3, mk3_smul, mk3_sub, mk3_eq_iff]; norm_num
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    unfold orthRefl r12 r21; rw [inner_mk3, mk3_smul, mk3_sub, mk3_eq_iff]; norm_num
  · refine Or.inl ?_
    unfold orthRefl r01 r12 r02; rw [inner_mk3, inner_mk3, mk3_smul, mk3_sub, mk3_eq_iff]; norm_num
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    unfold orthRefl r01 r02 r21; rw [inner_mk3, inner_mk3, mk3_smul, mk3_sub, mk3_eq_iff]; norm_num
  · refine Or.inr (Or.inl ?_)
    unfold orthRefl r12 r02 r10; rw [inner_mk3, inner_mk3, mk3_smul, mk3_sub, mk3_eq_iff]; norm_num
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    unfold orthRefl r02 r20; rw [inner_mk3, mk3_smul, mk3_sub, mk3_eq_iff]; norm_num

private lemma a2Roots_refl_mem : ∀ α ∈ a2Roots, ∀ β ∈ a2Roots, orthRefl α β ∈ a2Roots := by
  have hpos_any : ∀ α : E3, (α = r01 ∨ α = r12 ∨ α = r02) →
      ∀ β ∈ a2Roots, orthRefl α β ∈ a2Roots := by
    intro α hα β hβ
    simp only [a2Roots, Finset.mem_insert, Finset.mem_singleton] at hβ
    rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact orthRefl_pos_pos_mem hα (Or.inl rfl)
    · rw [← neg_r01, orthRefl_neg_right]
      exact a2Roots_neg_mem (orthRefl_pos_pos_mem hα (Or.inl rfl))
    · exact orthRefl_pos_pos_mem hα (Or.inr (Or.inl rfl))
    · rw [← neg_r12, orthRefl_neg_right]
      exact a2Roots_neg_mem (orthRefl_pos_pos_mem hα (Or.inr (Or.inl rfl)))
    · exact orthRefl_pos_pos_mem hα (Or.inr (Or.inr rfl))
    · rw [← neg_r02, orthRefl_neg_right]
      exact a2Roots_neg_mem (orthRefl_pos_pos_mem hα (Or.inr (Or.inr rfl)))
  intro α hα β hβ
  simp only [a2Roots, Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpos_any r01 (Or.inl rfl) β hβ
  · rw [← neg_r01, orthRefl_neg_left]
    exact hpos_any r01 (Or.inl rfl) β hβ
  · exact hpos_any r12 (Or.inr (Or.inl rfl)) β hβ
  · rw [← neg_r12, orthRefl_neg_left]
    exact hpos_any r12 (Or.inr (Or.inl rfl)) β hβ
  · exact hpos_any r02 (Or.inr (Or.inr rfl)) β hβ
  · rw [← neg_r02, orthRefl_neg_left]
    exact hpos_any r02 (Or.inr (Or.inr rfl)) β hβ

private noncomputable def a2v0 : E3 := mk3 2 0 (-2)
private noncomputable def a2x : E3 := mk3 1 1 (-2)

private noncomputable def a2System : ParabolicRootSystem E3 where
  roots := a2Roots
  zero_not_mem := by
    simp only [a2Roots, Finset.mem_insert, Finset.mem_singleton, mk3_zero,
      r01, r10, r12, r21, r02, r20, mk3_eq_iff]
    norm_num
  refl_mem := a2Roots_refl_mem
  v0 := a2v0
  v0_regular := by
    intro α hα
    simp only [a2Roots, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · dsimp only [a2v0, r01, r10, r12, r21, r02, r20]
        rw [inner_mk3]
        norm_num
  x := a2x
  x_nonneg_pos := by
    intro α hα hv0
    simp only [a2Roots, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · dsimp only [a2v0, a2x, r01, r10, r12, r21, r02, r20] at hv0 ⊢
        rw [inner_mk3] at hv0 ⊢
        linarith

private lemma a2_posLeviRoots_eq : posLeviRoots a2System = {r01} := by
  ext α
  rw [mem_posLeviRoots, Finset.mem_singleton]
  change (α ∈ a2Roots ∧ 0 < inner ℝ a2v0 α ∧ inner ℝ a2x α = 0) ↔ α = r01
  constructor
  · rintro ⟨hα, hv0, hx0⟩
    simp only [a2Roots, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; unfold a2v0 r10 at hv0; rw [inner_mk3] at hv0; norm_num at hv0
    · exfalso; unfold a2x r12 at hx0; rw [inner_mk3] at hx0; norm_num at hx0
    · exfalso; unfold a2x r21 at hx0; rw [inner_mk3] at hx0; norm_num at hx0
    · exfalso; unfold a2x r02 at hx0; rw [inner_mk3] at hx0; norm_num at hx0
    · exfalso; unfold a2x r20 at hx0; rw [inner_mk3] at hx0; norm_num at hx0
  · rintro rfl
    refine ⟨by simp [a2Roots], ?_, ?_⟩
    · unfold a2v0 r01; rw [inner_mk3]; norm_num
    · unfold a2x r01; rw [inner_mk3]; norm_num

private lemma a2_nilRoots_eq : nilRoots a2System = {r12, r02} := by
  ext α
  rw [mem_nilRoots, Finset.mem_insert, Finset.mem_singleton]
  change (α ∈ a2Roots ∧ 0 < inner ℝ a2x α) ↔ α = r12 ∨ α = r02
  constructor
  · rintro ⟨hα, hx⟩
    simp only [a2Roots, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; unfold a2x r01 at hx; rw [inner_mk3] at hx; norm_num at hx
    · exfalso; unfold a2x r10 at hx; rw [inner_mk3] at hx; norm_num at hx
    · exact Or.inl rfl
    · exfalso; unfold a2x r21 at hx; rw [inner_mk3] at hx; norm_num at hx
    · exact Or.inr rfl
    · exfalso; unfold a2x r20 at hx; rw [inner_mk3] at hx; norm_num at hx
  · rintro (rfl | rfl)
    · refine ⟨by simp [a2Roots], ?_⟩
      unfold a2x r12; rw [inner_mk3]; norm_num
    · refine ⟨by simp [a2Roots], ?_⟩
      unfold a2x r02; rw [inner_mk3]; norm_num

private lemma r12_ne_r02 : r12 ≠ r02 := by
  unfold r12 r02
  rw [ne_eq, mk3_eq_iff]
  norm_num

private lemma a2_rhoL_eq : rhoL a2System = mk3 ((1 : ℝ) / 2) (-(1 : ℝ) / 2) 0 := by
  unfold rhoL
  rw [a2_posLeviRoots_eq, Finset.sum_singleton]
  unfold r01
  rw [mk3_smul, mk3_eq_iff]
  norm_num

private lemma a2_rhoU_eq : rhoU a2System = mk3 ((1 : ℝ) / 2) ((1 : ℝ) / 2) (-1) := by
  unfold rhoU
  rw [a2_nilRoots_eq, Finset.sum_pair r12_ne_r02]
  unfold r12 r02
  rw [mk3_add, mk3_smul, mk3_eq_iff]
  norm_num

private lemma a2_inner_self {α : E3} (hα : α ∈ a2Roots) : inner ℝ α α = 2 := by
  simp only [a2Roots, Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · dsimp only [r01, r10, r12, r21, r02, r20]
      rw [inner_mk3]
      norm_num

private lemma a2_inner_pos_pos {α β : E3}
    (hα : α = r01 ∨ α = r12 ∨ α = r02)
    (hβ : β = r01 ∨ β = r12 ∨ β = r02) :
    ∃ k : ℤ, inner ℝ β α = (k : ℝ) ∧ k ≠ 0 := by
  rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl
  · exact ⟨2, by unfold r01; rw [inner_mk3]; norm_num, by omega⟩
  · exact ⟨-1, by unfold r01 r12; rw [inner_mk3]; norm_num, by omega⟩
  · exact ⟨1, by unfold r01 r02; rw [inner_mk3]; norm_num, by omega⟩
  · exact ⟨-1, by unfold r01 r12; rw [inner_mk3]; norm_num, by omega⟩
  · exact ⟨2, by unfold r12; rw [inner_mk3]; norm_num, by omega⟩
  · exact ⟨1, by unfold r12 r02; rw [inner_mk3]; norm_num, by omega⟩
  · exact ⟨1, by unfold r01 r02; rw [inner_mk3]; norm_num, by omega⟩
  · exact ⟨1, by unfold r12 r02; rw [inner_mk3]; norm_num, by omega⟩
  · exact ⟨2, by unfold r02; rw [inner_mk3]; norm_num, by omega⟩

private lemma a2_inner_int_ne_zero {α β : E3} (hα : α ∈ a2Roots) (hβ : β ∈ a2Roots) :
    ∃ k : ℤ, inner ℝ β α = (k : ℝ) ∧ k ≠ 0 := by
  have hpos_any : ∀ α : E3, (α = r01 ∨ α = r12 ∨ α = r02) →
      ∀ β ∈ a2Roots, ∃ k : ℤ, inner ℝ β α = (k : ℝ) ∧ k ≠ 0 := by
    intro α hαp β hβm
    simp only [a2Roots, Finset.mem_insert, Finset.mem_singleton] at hβm
    rcases hβm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact a2_inner_pos_pos hαp (Or.inl rfl)
    · rcases a2_inner_pos_pos hαp (Or.inl rfl) with ⟨k, hk, hkne⟩
      refine ⟨-k, ?_, by omega⟩
      rw [← neg_r01, inner_neg_left, hk]; push_cast; ring
    · exact a2_inner_pos_pos hαp (Or.inr (Or.inl rfl))
    · rcases a2_inner_pos_pos hαp (Or.inr (Or.inl rfl)) with ⟨k, hk, hkne⟩
      refine ⟨-k, ?_, by omega⟩
      rw [← neg_r12, inner_neg_left, hk]; push_cast; ring
    · exact a2_inner_pos_pos hαp (Or.inr (Or.inr rfl))
    · rcases a2_inner_pos_pos hαp (Or.inr (Or.inr rfl)) with ⟨k, hk, hkne⟩
      refine ⟨-k, ?_, by omega⟩
      rw [← neg_r02, inner_neg_left, hk]; push_cast; ring
  simp only [a2Roots, Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpos_any r01 (Or.inl rfl) β hβ
  · rcases hpos_any r01 (Or.inl rfl) β hβ with ⟨k, hk, hkne⟩
    refine ⟨-k, ?_, by omega⟩
    rw [← neg_r01, inner_neg_right, hk]; push_cast; ring
  · exact hpos_any r12 (Or.inr (Or.inl rfl)) β hβ
  · rcases hpos_any r12 (Or.inr (Or.inl rfl)) β hβ with ⟨k, hk, hkne⟩
    refine ⟨-k, ?_, by omega⟩
    rw [← neg_r12, inner_neg_right, hk]; push_cast; ring
  · exact hpos_any r02 (Or.inr (Or.inr rfl)) β hβ
  · rcases hpos_any r02 (Or.inr (Or.inr rfl)) β hβ with ⟨k, hk, hkne⟩
    refine ⟨-k, ?_, by omega⟩
    rw [← neg_r02, inner_neg_right, hk]; push_cast; ring

private lemma a2_isCrystallographic : IsCrystallographic a2System := by
  intro α hα β hβ
  rcases a2_inner_int_ne_zero hα hβ with ⟨k, hk, _⟩
  refine ⟨k, ?_⟩
  rw [a2_inner_self hα, hk]
  ring

private lemma a2_isReduced : IsReduced a2System := by
  intro α hα c hc
  have h1 : inner ℝ (c • α) (c • α) = 2 := a2_inner_self hc
  rw [real_inner_smul_left, real_inner_smul_right, a2_inner_self hα] at h1
  have hsq : c ^ 2 = 1 := by nlinarith
  exact sq_eq_one_iff.mp hsq

private lemma a2_isIrreducible : IsIrreducible a2System := by
  refine ⟨⟨r01, by simp [a2System, a2Roots]⟩, ?_⟩
  intro A B ⟨α, hαA⟩ ⟨β, hβB⟩ hA hB _ horth
  rcases a2_inner_int_ne_zero (hB hβB) (hA hαA) with ⟨k, hk, hkne⟩
  have h0 : inner ℝ α β = 0 := horth α hαA β hβB
  rw [h0] at hk
  have hk0 : k = 0 := by exact_mod_cast hk.symm
  exact hkne hk0

private lemma counterexample_part :
    ∃ (R : ParabolicRootSystem E3) (lam : E3),
      IsCrystallographic R ∧
      IsReduced R ∧
      IsIrreducible R ∧
      (∃ α ∈ nilRoots R, 0 < inner ℝ (rhoL R) α) ∧
      (∃ α ∈ nilRoots R, inner ℝ (rhoL R) α < 0) ∧
      OrthToLevi R lam ∧
      StrictlyFair R lam ∧
      ¬ WeaklyGood R lam := by
  refine ⟨a2System, (-(3 : ℝ) / 4) • rhoU a2System,
    a2_isCrystallographic, a2_isReduced, a2_isIrreducible, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨r02, ?_, ?_⟩
    · rw [a2_nilRoots_eq]; simp
    · rw [a2_rhoL_eq]; unfold r02; rw [inner_mk3]; norm_num
  · refine ⟨r12, ?_, ?_⟩
    · rw [a2_nilRoots_eq]; simp
    · rw [a2_rhoL_eq]; unfold r12; rw [inner_mk3]; norm_num
  · intro β hβ
    rw [real_inner_smul_left, rhoU_orthToLevi a2System β hβ, mul_zero]
  · intro α hα
    have hsum : (-(3 : ℝ) / 4) • rhoU a2System + rhoU a2System =
        ((1 : ℝ) / 4) • rhoU a2System := by
      module
    rw [hsum, real_inner_smul_left, a2_rhoU_eq]
    rw [a2_nilRoots_eq, Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl
    · unfold r12; rw [inner_mk3]; norm_num
    · unfold r02; rw [inner_mk3]; norm_num
  · intro hwg
    have hr12 : r12 ∈ nilRoots a2System := by
      rw [a2_nilRoots_eq]; simp
    have hge := hwg r12 hr12
    have hsplit : (-(3 : ℝ) / 4) • rhoU a2System + rho a2System =
        ((1 : ℝ) / 4) • rhoU a2System + rhoL a2System := by
      rw [rho_eq_rhoL_add_rhoU a2System]
      module
    rw [hsplit, inner_add_left, real_inner_smul_left, a2_rhoU_eq, a2_rhoL_eq] at hge
    unfold r12 at hge
    rw [inner_mk3, inner_mk3] at hge
    norm_num at hge

end Counterexample

end OMA.P_mo_304678_c2

theorem OMA.solution : type_of% @OMA.S_mo_304678_c2.main :=
  ⟨OMA.P_mo_304678_c2.general_part, OMA.P_mo_304678_c2.counterexample_part⟩
