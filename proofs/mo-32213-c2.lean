import OMAStatements.S_mo_32213_c2
import Mathlib

namespace P32213
open OMA.S_mo_32213_c2
open scoped Pointwise ENNReal

variable {Γ : Type} {S : Set Γ}

theorem ext_mem (f : Hardy S) {x : Γ} (h : x ∈ S) : ext f x = f ⟨x, h⟩ := dif_pos h
theorem ext_not (f : Hardy S) {x : Γ} (h : x ∉ S) : ext f x = 0 := dif_neg h
theorem ext_coe (f : Hardy S) (x : S) : ext f x = f x := dif_pos x.2

theorem ext_add (f g : Hardy S) (x : Γ) : ext (f + g) x = ext f x + ext g x := by
  by_cases h : x ∈ S
  · rw [ext_mem _ h, ext_mem _ h, ext_mem _ h]; rfl
  · rw [ext_not _ h, ext_not _ h, ext_not _ h, add_zero]

theorem ext_smul (c : ℂ) (f : Hardy S) (x : Γ) : ext (c • f) x = c * ext f x := by
  by_cases h : x ∈ S
  · rw [ext_mem _ h, ext_mem _ h]; rfl
  · rw [ext_not _ h, ext_not _ h, mul_zero]

variable [Group Γ]

theorem p2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num

theorem bound (g : Γ) (f : Hardy S) (s : Finset S) :
    ∑ x ∈ s, ‖ext f (g⁻¹ * x)‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
  classical
  let u : Finset Γ := s.image fun x : S => g⁻¹ * (x : Γ)
  have h1 : ∑ x ∈ s, ‖ext f (g⁻¹ * x)‖ ^ (2 : ℝ≥0∞).toReal = ∑ y ∈ u, ‖ext f y‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [Finset.sum_image]
    intro a _ b _ h
    exact Subtype.ext (mul_left_cancel h)
  have h2 : ∑ y ∈ u, ‖ext f y‖ ^ (2 : ℝ≥0∞).toReal = ∑ y ∈ u with y ∈ S, ‖ext f y‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : y ∈ S
    · rw [if_pos h]
    · rw [if_neg h, ext_not _ h, norm_zero, Real.zero_rpow p2.ne']
  have h3 : ∑ y ∈ u with y ∈ S, ‖ext f y‖ ^ (2 : ℝ≥0∞).toReal = ∑ y ∈ u.subtype (· ∈ S), ‖f y‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [← Finset.sum_subtype_eq_sum_filter]
    exact Finset.sum_congr rfl fun y _ => by rw [ext_coe]
  rw [h1, h2, h3]
  exact lp.sum_rpow_le_norm_rpow p2 f _

/-- The operators. -/
noncomputable def toep (S : Set Γ) (g : Γ) : Hardy S →L[ℂ] Hardy S :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => ext f (g⁻¹ * x), (memℓp_gen_iff'' p2).2 ⟨_, by positivity, bound g f⟩⟩
      map_add' := fun f h => lp.ext (funext fun x => ext_add f h _)
      map_smul' := fun c f => lp.ext (funext fun x => ext_smul c f _) } 1
    (fun f => by rw [one_mul]; exact lp.norm_le_of_forall_sum_le p2 (norm_nonneg _) (bound g f))

theorem toep_apply (g : Γ) (f : Hardy S) (x : S) : toep S g f x = ext f (g⁻¹ * x) := rfl

/-- Restriction of the coordinates to a subset. -/
def res (D : Set S) : Hardy S →ₗ[ℂ] (D → ℂ) where
  toFun f d := f d.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Group Γ] in
theorem res_surj (D : Set S) [Finite D] (v : D → ℂ) : ∃ f : Hardy S, res D f = v ∧ ∀ x, x ∉ D → f x = 0 := by
  classical
  have := Fintype.ofFinite D
  have hm : ∀ d : D, ∀ x : S, (lp.single 2 d.1 (v d) : Hardy S) x = if x = d.1 then v d else 0 := by
    intro d x
    by_cases h : x = d.1
    · rw [if_pos h, h]; exact lp.single_apply_self _ _ _
    · rw [if_neg h]; exact lp.single_apply_ne _ _ _ h
  have hs : ∀ x : S, (∑ d, lp.single 2 d.1 (v d) : Hardy S) x = ∑ d : D, if x = d.1 then v d else 0 := by
    intro x
    rw [lp.coeFn_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun d _ => hm d x
  refine ⟨∑ d, lp.single 2 d.1 (v d), ?_, ?_⟩
  · funext x
    change (∑ d, lp.single 2 d.1 (v d) : Hardy S) x.1 = v x
    rw [hs, Finset.sum_eq_single x (fun b _ hb => if_neg fun h => hb (Subtype.ext h.symm)) (by simp), if_pos rfl]
  · intro x hx
    rw [hs]
    exact Finset.sum_eq_zero fun d _ => if_neg fun h : x = d.1 => hx (h ▸ d.2)

/-- The functions supported in `D`. -/
def sup (D : Set S) : Submodule ℂ (Hardy S) where
  carrier := {f | ∀ x, x ∉ D → f x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {f g} hf hg x hx => by
    change f x + g x = 0
    rw [hf x hx, hg x hx, add_zero]
  smul_mem' := fun c f hf x hx => by
    change c * f x = 0
    rw [hf x hx, mul_zero]

theorem sup_bij (D : Set S) [Finite D] : Function.Bijective (res D ∘ₗ (sup D).subtype) := by
  constructor
  · intro f g h
    refine Subtype.ext (lp.ext (funext fun x => ?_))
    by_cases hx : x ∈ D
    · exact congrFun h ⟨x, hx⟩
    · rw [f.2 x hx, g.2 x hx]
  · intro v
    obtain ⟨f, hf, hf'⟩ := res_surj D v
    exact ⟨⟨f, hf'⟩, hf⟩

theorem sup_fin (D : Set S) [Finite D] : FiniteDimensional ℂ (sup D) :=
  Module.Finite.of_injective _ (sup_bij D).1

theorem sup_rank (D : Set S) [Finite D] : Module.finrank ℂ (sup D) = D.ncard := by
  have := Fintype.ofFinite D
  rw [(LinearEquiv.ofBijective _ (sup_bij D)).finrank_eq, Module.finrank_fintype_fun_eq_card, Set.ncard_eq_toFinset_card',
    Set.toFinset_card]

/-- The points of `S` which are moved out of `S` by `g`. -/
def out (S : Set Γ) (g : Γ) : Set S := {x | g * (x : Γ) ∉ S}

theorem ker_eq (g : Γ) : LinearMap.ker (toep S g).toLinearMap = sup (out S g) := by
  ext f
  rw [LinearMap.mem_ker]
  constructor
  · intro h x hx
    have hx' : g * (x : Γ) ∈ S := not_not.1 hx
    have h1 : toep S g f ⟨_, hx'⟩ = 0 := by
      have h2 : toep S g f = 0 := h
      rw [h2]; rfl
    rw [toep_apply] at h1
    simpa [ext_coe] using h1
  · intro h
    refine lp.ext (funext fun x => ?_)
    change toep S g f x = 0
    rw [toep_apply]
    by_cases hx : g⁻¹ * (x : Γ) ∈ S
    · rw [ext_mem _ hx]
      refine h _ fun h1 => h1 ?_
      change g * (g⁻¹ * (x : Γ)) ∈ S
      rw [mul_inv_cancel_left]; exact x.2
    · exact ext_not _ hx

theorem mem_range (g : Γ) (f : Hardy S) : f ∈ LinearMap.range (toep S g).toLinearMap ↔ ∀ x ∈ out S g⁻¹, f x = 0 := by
  constructor
  · rintro ⟨u, rfl⟩ x hx
    exact ext_not _ hx
  · intro h
    refine ⟨toep S g⁻¹ f, lp.ext (funext fun x => ?_)⟩
    change toep S g (toep S g⁻¹ f) x = f x
    rw [toep_apply]
    by_cases hx : g⁻¹ * (x : Γ) ∈ S
    · rw [ext_mem _ hx, toep_apply, inv_inv]
      change ext f (g * (g⁻¹ * (x : Γ))) = f x
      rw [mul_inv_cancel_left, ext_coe]
    · rw [ext_not _ hx, h x hx]

theorem range_eq (g : Γ) : LinearMap.range (toep S g).toLinearMap = LinearMap.ker (res (out S g⁻¹)) := by
  ext f
  rw [mem_range, LinearMap.mem_ker]
  exact ⟨fun h => funext fun d => h d.1 d.2, fun h x hx => congrFun h ⟨x, hx⟩⟩

theorem closed_range (g : Γ) : IsClosed (Set.range (toep S g)) := by
  have h : Set.range (toep S g) = ⋂ x ∈ out S g⁻¹, {f : Hardy S | f x = 0} := by
    ext f
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact mem_range g f
  rw [h]
  refine isClosed_biInter fun x _ => isClosed_eq ?_ continuous_const
  have hL : LipschitzWith 1 (fun f : Hardy S => f x) := LipschitzWith.of_dist_le_mul fun f h => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact lp.norm_apply_le_norm (by norm_num) (f - h) x
  exact hL.continuous

theorem out_image (g : Γ) : Subtype.val '' out S g = S \ g⁻¹ • S := by
  ext x
  simp only [out, Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inv_smul_set_iff, smul_eq_mul]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩

theorem out_ncard (g : Γ) : (out S g).ncard = (S \ g⁻¹ • S).ncard := by
  rw [← out_image, Set.ncard_image_of_injective _ Subtype.val_injective]

theorem diff_ncard (g : Γ) : (S \ g⁻¹ • S).ncard = (g • S \ S).ncard := by
  have h : g • (S \ g⁻¹ • S) = g • S \ S := by rw [Set.smul_set_sdiff, smul_inv_smul]
  rw [← h]
  exact (Set.ncard_image_of_injective _ (MulAction.injective g)).symm

theorem index_eq (hS : ∀ g : Γ, (S \ g • S).Finite) (g : Γ) :
    IsFredholm (toep S g) ∧ index (toep S g) = ((g • S \ S).ncard : ℤ) - (S \ g • S).ncard := by
  have hf : ∀ g, Finite (out S g) := fun g => by
    have : (Subtype.val '' out S g).Finite := by rw [out_image]; exact hS _
    exact (this.of_finite_image Subtype.val_injective.injOn).to_subtype
  have := hf g
  have := hf g⁻¹
  have hs : Function.Surjective (res (out S g⁻¹)) := fun v => by
    obtain ⟨f, hf, -⟩ := res_surj (out S g⁻¹) v
    exact ⟨f, hf⟩
  let e := (Submodule.quotEquivOfEq _ _ (range_eq (S := S) g)).trans ((res (out S g⁻¹)).quotKerEquivOfSurjective hs)
  have i1 : FiniteDimensional ℂ (LinearMap.ker (toep S g).toLinearMap) := by rw [ker_eq]; exact sup_fin _
  have i2 : FiniteDimensional ℂ (Hardy S ⧸ LinearMap.range (toep S g).toLinearMap) := Module.Finite.of_injective _ e.injective
  refine ⟨⟨i1, i2, closed_range g⟩, ?_⟩
  have := Fintype.ofFinite (out S g⁻¹)
  rw [index, ker_eq, sup_rank, e.finrank_eq, Module.finrank_fintype_fun_eq_card, ← Set.toFinset_card,
    ← Set.ncard_eq_toFinset_card', out_ncard, out_ncard, diff_ncard, inv_inv]

omit [Group Γ] in
theorem cocycle {A B C : Set Γ} (h1 : (A \ B).Finite) (h2 : (B \ A).Finite) (h3 : (B \ C).Finite) (h4 : (C \ B).Finite) :
    ((A \ C).ncard : ℤ) - (C \ A).ncard = ((A \ B).ncard - (B \ A).ncard) + ((B \ C).ncard - (C \ B).ncard) := by
  classical
  let U := (A \ B) ∪ (B \ A) ∪ (B \ C) ∪ (C \ B)
  have hU : U.Finite := ((h1.union h2).union h3).union h4
  have key : ∀ X Y : Set Γ, X \ Y ⊆ U → Y \ X ⊆ U → ((X \ Y).ncard : ℤ) - (Y \ X).ncard = (X ∩ U).ncard - (Y ∩ U).ncard := by
    intro X Y hX hY
    have a1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (X ∩ U) Y (hU.subset Set.inter_subset_right)
    have a2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Y ∩ U) X (hU.subset Set.inter_subset_right)
    have b1 : (X ∩ U) \ Y = X \ Y := by ext x; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hX h⟩, h.2⟩⟩
    have b2 : (Y ∩ U) \ X = Y \ X := by ext x; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hY h⟩, h.2⟩⟩
    have b3 : X ∩ U ∩ Y = Y ∩ U ∩ X := by ext x; simp only [Set.mem_inter_iff]; tauto
    rw [b1] at a1
    rw [b2, ← b3] at a2
    omega
  rw [key A C, key A B, key B C]
  · ring
  all_goals
    intro x hx
    simp only [U, Set.mem_union, Set.mem_sdiff] at hx ⊢
    tauto

end P32213

open OMA.S_mo_32213_c2 P32213 in
open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_32213_c2.main := by
  have hom : ∀ (Γ : Type) [Group Γ] (S : Set Γ), (∀ g : Γ, (S \ g • S).Finite) →
      ∃ φ : Γ →* Multiplicative ℤ, ∀ g, φ g = Multiplicative.ofAdd (((g • S \ S).ncard : ℤ) - (S \ g • S).ncard) := by
    intro Γ _ S hS
    have hS' : ∀ g : Γ, (g • S \ S).Finite := fun g => by
      have h : g • (S \ g⁻¹ • S) = g • S \ S := by rw [Set.smul_set_sdiff, smul_inv_smul]
      rw [← h]; exact (hS g⁻¹).smul_set
    refine ⟨MonoidHom.mk' (fun g => Multiplicative.ofAdd (((g • S \ S).ncard : ℤ) - (S \ g • S).ncard)) fun g h => ?_, fun _ => rfl⟩
    have e1 : (g * h) • S \ g • S = g • (h • S \ S) := by rw [Set.smul_set_sdiff, mul_smul]
    have e2 : g • S \ (g * h) • S = g • (S \ h • S) := by rw [Set.smul_set_sdiff, mul_smul]
    have n : ∀ X : Set Γ, (g • X).ncard = X.ncard := fun X => Set.ncard_image_of_injective _ (MulAction.injective g)
    have := cocycle (A := (g * h) • S) (B := g • S) (C := S) (by rw [e1]; exact (hS' h).smul_set) (by rw [e2]; exact (hS h).smul_set)
      (hS' g) (hS g)
    rw [this, e1, e2, n, n, add_comm, ofAdd_add]
  constructor
  · intro Γ _ S hS
    refine ⟨toep S, fun g f x => rfl, fun g h => ?_, index_eq hS, ?_⟩
    · have hf : Finite (out S g⁻¹) := by
        have : (Subtype.val '' out S g⁻¹).Finite := by rw [out_image]; exact hS _
        exact (this.of_finite_image Subtype.val_injective.injOn).to_subtype
      have := sup_fin (out S g⁻¹)
      refine Submodule.finiteDimensional_of_le (S₂ := sup (out S g⁻¹)) ?_
      rintro _ ⟨f, rfl⟩ x hx
      have hx' : g⁻¹ * (x : Γ) ∈ S := not_not.1 hx
      change toep S g (toep S h f) x - toep S (g * h) f x = 0
      rw [toep_apply, toep_apply, ext_mem _ hx', toep_apply, mul_inv_rev, mul_assoc, sub_self]
    · obtain ⟨φ, hφ⟩ := hom Γ S hS
      exact ⟨φ, fun g => by rw [hφ, (index_eq hS g).2]⟩
  · rintro S rfl
    set S : Set (Multiplicative ℤ) := {x | 0 ≤ x.toAdd} with hSd
    have hS : ∀ g : Multiplicative ℤ, (S \ g • S).Finite := by
      intro g
      refine ((Set.finite_Ico 0 g.toAdd).image Multiplicative.ofAdd).subset ?_
      rintro x ⟨h1, h2⟩
      refine ⟨x.toAdd, ⟨h1, ?_⟩, rfl⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem] at h2
      have h3 : ¬ 0 ≤ -g.toAdd + x.toAdd := h2
      change x.toAdd < g.toAdd
      omega
    refine ⟨hS, fun T hT n => ?_⟩
    have hT' : T = toep S := by
      funext g
      ext f : 1
      exact lp.ext (funext fun x => hT g f x)
    obtain ⟨φ, hφ⟩ := hom _ S hS
    have h1 : φ (Multiplicative.ofAdd 1) = Multiplicative.ofAdd (-1) := by
      rw [hφ]
      have e1 : Multiplicative.ofAdd (1 : ℤ) • S \ S = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨h1, h2⟩
        rw [Set.mem_smul_set_iff_inv_smul_mem] at h1
        have h3 : 0 ≤ -(1 : ℤ) + x.toAdd := h1
        have h4 : ¬ 0 ≤ x.toAdd := h2
        omega
      have e2 : S \ Multiplicative.ofAdd (1 : ℤ) • S = {1} := by
        ext x
        rw [Set.mem_sdiff, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_singleton_iff]
        have h3 : (Multiplicative.ofAdd (1 : ℤ))⁻¹ • x ∈ S ↔ 0 ≤ -(1 : ℤ) + x.toAdd := Iff.rfl
        have h4 : x ∈ S ↔ 0 ≤ x.toAdd := Iff.rfl
        have h5 : x = 1 ↔ x.toAdd = 0 := Iff.rfl
        rw [h3, h4, h5]; omega
      rw [e1, e2]; simp
    have h2 : φ (Multiplicative.ofAdd n) = Multiplicative.ofAdd (-n) := by
      have : Multiplicative.ofAdd n = Multiplicative.ofAdd (1 : ℤ) ^ n := by rw [← ofAdd_zsmul]; simp
      rw [this, map_zpow, h1, ← ofAdd_zsmul]; simp
    rw [hT', (index_eq hS _).2]
    rw [hφ] at h2
    exact Multiplicative.ofAdd.injective h2
