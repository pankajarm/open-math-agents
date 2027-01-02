import OMAStatements.S_mo_48576_c2
import Mathlib

namespace P48576
open OMA.S_mo_48576_c2
open scoped Classical ENNReal

lemma two_pos' : 0 < (2 : ℝ≥0∞).toReal := by norm_num

/-- Composition with a permutation, on ℓ². -/
noncomputable def U {G : Type} (σ : G ≃ G) : ell2 G →L[ℂ] ell2 G :=
  LinearIsometry.toContinuousLinearMap
    { toFun := fun ξ => ⟨fun x => ξ (σ x), by
        have h := (memℓp_gen_iff two_pos').1 ξ.2
        exact memℓp_gen ((σ.summable_iff (f := fun x => ‖ξ x‖ ^ (2 : ℝ≥0∞).toReal)).2 h)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun ξ => by
        rw [lp.norm_eq_tsum_rpow two_pos', lp.norm_eq_tsum_rpow two_pos']
        congr 1
        exact σ.tsum_eq (fun x => ‖ξ x‖ ^ (2 : ℝ≥0∞).toReal) }

lemma U_apply {G : Type} (σ : G ≃ G) (ξ : ell2 G) (x : G) : U σ ξ x = ξ (σ x) := rfl

variable {G : Type} [Group G]

noncomputable def lam (g : G) : ell2 G →L[ℂ] ell2 G := U (Equiv.mulLeft g⁻¹)
noncomputable def rho (g : G) : ell2 G →L[ℂ] ell2 G := U (Equiv.mulRight g)

lemma lam_apply (g : G) (ξ : ell2 G) (x : G) : lam g ξ x = ξ (g⁻¹ * x) := rfl
lemma rho_apply (g : G) (ξ : ell2 G) (x : G) : rho g ξ x = ξ (x * g) := rfl

lemma lam_mem (g : G) : lam g ∈ leftTranslations G := ⟨g, fun _ _ => rfl⟩

lemma eq_lam {T : ell2 G →L[ℂ] ell2 G} (h : T ∈ leftTranslations G) : ∃ g, T = lam g := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, ContinuousLinearMap.ext fun ξ => lp.ext (funext fun x => hg ξ x)⟩

lemma lam_LG (g : G) : lam g ∈ LG G := by
  rw [LG, Subalgebra.mem_centralizer_iff]
  intro S hS
  exact ((Subalgebra.mem_centralizer_iff ℂ).1 hS _ (lam_mem g)).symm

lemma rho_comm {T : ell2 G →L[ℂ] ell2 G} (hT : T ∈ LG G) (g : G) : rho g * T = T * rho g := by
  refine (Subalgebra.mem_centralizer_iff ℂ).1 hT _ ((Subalgebra.mem_centralizer_iff ℂ).2 fun S hS => ?_)
  obtain ⟨h, rfl⟩ := eq_lam hS
  refine ContinuousLinearMap.ext fun ξ => lp.ext (funext fun x => ?_)
  change ξ (h⁻¹ * x * g) = ξ (h⁻¹ * (x * g))
  rw [mul_assoc]

noncomputable def δ (g : G) : ell2 G := lp.single 2 g (1 : ℂ)

lemma δ_apply (g x : G) : δ g x = if x = g then 1 else 0 := by
  simp [δ, lp.single_apply, Pi.single_apply]

lemma lam_δ (g h : G) : lam g (δ h) = δ (g * h) := by
  refine lp.ext (funext fun x => ?_)
  rw [lam_apply, δ_apply, δ_apply]
  simp only [inv_mul_eq_iff_eq_mul]

lemma rho_δ (g h : G) : rho g (δ h) = δ (h * g⁻¹) := by
  refine lp.ext (funext fun x => ?_)
  rw [rho_apply, δ_apply, δ_apply]
  simp only [eq_mul_inv_iff_mul_eq]

lemma ext_δ {S T : ell2 G →L[ℂ] ell2 G} (h : ∀ g, S (δ g) = T (δ g)) : S = T := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  have h1 := lp.hasSum_single (p := 2) (by norm_num) ξ
  have h2 (i : G) : (lp.single 2 i (ξ i) : ell2 G) = ξ i • δ i := by
    rw [δ, ← lp.single_smul]; simp
  have e1 := h1.mapL S
  have e2 := h1.mapL T
  simp only [h2, map_smul, h] at e1 e2
  exact e1.unique e2

lemma vanish (ξ : ell2 G) (x : G) (K : Set G) (hK : K.Infinite) (h : ∀ y ∈ K, ξ y = ξ x) : ξ x = 0 := by
  by_contra hne
  have hs := (memℓp_gen_iff two_pos').1 ξ.2
  have hpos : 0 < ‖ξ x‖ ^ (2 : ℝ≥0∞).toReal := Real.rpow_pos_of_pos (norm_pos_iff.2 hne) _
  have hev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hpos)
  refine hK ((Filter.eventually_cofinite.1 hev).subset fun y hy => ?_)
  simp [h y hy]

lemma icc_factor (hG : ∀ g : G, g ≠ 1 → (Set.range fun h : G => h * g * h⁻¹).Infinite) : IsFactorLG G := by
  intro T hT hc
  have hl (g : G) : lam g * T = T * lam g := hc _ (lam_LG g)
  have hr (g : G) := rho_comm hT g
  have hinv (g x : G) : T (δ 1) (g * x * g⁻¹) = T (δ 1) x := by
    have h1 : lam g⁻¹ (rho g⁻¹ (T (δ 1))) = T (δ 1) := by
      have e1 : rho g⁻¹ (T (δ 1)) = T (rho g⁻¹ (δ 1)) := DFunLike.congr_fun (hr g⁻¹) _
      have e2 : ∀ η, lam g⁻¹ (T η) = T (lam g⁻¹ η) := fun η => DFunLike.congr_fun (hl g⁻¹) _
      rw [e1, e2, rho_δ, lam_δ]; congr 2; group
    have h2 := congrArg (fun ξ : ell2 G => ξ x) h1
    simp only [lam_apply, rho_apply, inv_inv] at h2
    exact h2
  refine ⟨T (δ 1) 1, ext_δ fun g => ?_⟩
  have h1 : T (δ 1) = T (δ 1) 1 • δ 1 := by
    refine lp.ext (funext fun x => ?_)
    change _ = T (δ 1) 1 * δ 1 x
    rw [δ_apply]
    split_ifs with hx
    · rw [hx, mul_one]
    · rw [mul_zero]
      refine vanish _ x _ (hG x hx) ?_
      rintro _ ⟨g, rfl⟩
      exact hinv g x
  have e : T (lam g (δ 1)) = lam g (T (δ 1)) := (DFunLike.congr_fun (hl g) _).symm
  have h3 : lam g (δ 1) = δ g := by rw [lam_δ, mul_one]
  rw [← h3, e]
  conv_lhs => rw [h1]
  rw [map_smul]; rfl

lemma factor_icc (hF : IsFactorLG G) (g : G) (hg : g ≠ 1) : (Set.range fun h : G => h * g * h⁻¹).Infinite := by
  intro hfin
  set K : Finset G := hfin.toFinset with hK
  have hmem (x : G) : x ∈ K ↔ ∃ h, h * g * h⁻¹ = x := by simp [hK]
  have hconj (h x : G) : x ∈ K → h * x * h⁻¹ ∈ K := by
    rw [hmem, hmem]; rintro ⟨k, rfl⟩; exact ⟨h * k, by group⟩
  let T : ell2 G →L[ℂ] ell2 G := ∑ k ∈ K, lam k
  have hT : T ∈ LG G := sum_mem fun k _ => lam_LG k
  have hmul (h k : G) : lam h * lam k = lam (h * k) := by
    refine ContinuousLinearMap.ext fun ξ => lp.ext (funext fun x => ?_)
    change ξ (k⁻¹ * (h⁻¹ * x)) = ξ ((h * k)⁻¹ * x)
    congr 1; group
  have hT' : T ∈ Subalgebra.centralizer ℂ (leftTranslations G) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro S hS
    obtain ⟨h, rfl⟩ := eq_lam hS
    simp only [T, Finset.mul_sum, Finset.sum_mul, hmul]
    refine Finset.sum_nbij' (fun k => h * k * h⁻¹) (fun k => h⁻¹ * k * h) (fun k hk => hconj h k hk)
      (fun k hk => by simpa using hconj h⁻¹ k hk) (fun k _ => by group) (fun k _ => by group) (fun k _ => by
        congr 1; group)
  obtain ⟨c, hc⟩ := hF T hT fun S hS => ((Subalgebra.mem_centralizer_iff ℂ).1 hS T hT').symm
  have h1 : T (δ 1) g = 1 := by
    have : T (δ 1) = ∑ k ∈ K, δ k := by
      simp only [T, ContinuousLinearMap.sum_apply, lam_δ, mul_one]
    rw [this, lp.coeFn_sum, Finset.sum_apply]
    simp only [δ_apply]
    rw [Finset.sum_ite_eq, if_pos ((hmem g).2 ⟨1, by group⟩)]
  have h2 : T (δ 1) g = 0 := by
    rw [hc]
    change c * δ 1 g = 0
    rw [δ_apply, if_neg hg, mul_zero]
  exact one_ne_zero (h1.symm.trans h2)

/-- An element conjugated into `{z, z⁻¹}` by the generators has a finite conjugacy class. -/
lemma fin_class {R : FreeGroup (Fin 2)} (z : PresentedGroup {R})
    (h : ∀ i : Fin 2, let x : PresentedGroup {R} := PresentedGroup.of i
      x * z * x⁻¹ = z ∨ x * z * x⁻¹ = z⁻¹) : ¬ (Set.range fun h => h * z * h⁻¹).Infinite := by
  let H : Subgroup (PresentedGroup {R}) :=
    { carrier := {h | h * z * h⁻¹ = z ∨ h * z * h⁻¹ = z⁻¹}
      one_mem' := by left; group
      mul_mem' := fun {u v} hu hv => by
        have e : u * v * z * (u * v)⁻¹ = u * (v * z * v⁻¹) * u⁻¹ := by group
        have e' : u * z⁻¹ * u⁻¹ = (u * z * u⁻¹)⁻¹ := by group
        change u * v * z * (u * v)⁻¹ = z ∨ u * v * z * (u * v)⁻¹ = z⁻¹
        rw [e]
        rcases hv with hv | hv <;> rcases hu with hu | hu <;> simp [hv, e', hu]
      inv_mem' := fun {u} hu => by
        change u⁻¹ * z * u⁻¹⁻¹ = z ∨ u⁻¹ * z * u⁻¹⁻¹ = z⁻¹
        rcases hu with hu | hu
        · left; nth_rewrite 1 [← hu]; group
        · right
          have : z = (u * z * u⁻¹)⁻¹ := by rw [hu, inv_inv]
          nth_rewrite 1 [this]; group }
  have hH (x) : x ∈ H := PresentedGroup.generated_by {R} H h x
  rw [Set.not_infinite]
  refine (Set.toFinite {z, z⁻¹}).subset ?_
  rintro _ ⟨x, rfl⟩
  exact hH x

lemma not_factor {R : FreeGroup (Fin 2)} (hR : Relator R) : ¬ IsFactorLG (PresentedGroup {R}) := by
  intro hF
  have key := factor_icc hF
  have hrel : PresentedGroup.mk {R} R = 1 := PresentedGroup.one_of_mem rfl
  have e0 : PresentedGroup.mk {R} (FreeGroup.of 0) = PresentedGroup.of 0 := rfl
  have e1 : PresentedGroup.mk {R} (FreeGroup.of 1) = PresentedGroup.of 1 := rfl
  rcases hR with ⟨p, q, hp, hq, h⟩ | ⟨m, hm, h⟩ | ⟨m, hm, h⟩
  · have hr2 := congrArg (PresentedGroup.mk {R}) h
    rw [hrel, map_mul, map_inv, map_pow, map_pow, e0, e1, eq_comm, mul_inv_eq_one] at hr2
    refine fin_class (PresentedGroup.of 0 ^ p) ?_ (key _ ?_)
    · rw [Fin.forall_fin_two]
      refine ⟨Or.inl ?_, Or.inl ?_⟩
      · rw [mul_inv_eq_iff_eq_mul]; exact (Commute.refl _).pow_right p
      · rw [hr2, mul_inv_eq_iff_eq_mul]; exact (Commute.refl _).pow_right q
    · intro h1
      let f : Fin 2 → Multiplicative ℤ := ![Multiplicative.ofAdd (q : ℤ), Multiplicative.ofAdd (p : ℤ)]
      have hf : ∀ r ∈ ({R} : Set _), FreeGroup.lift f r = 1 := by
        rintro r rfl
        rw [h, map_mul, map_inv, map_pow, map_pow, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, mul_inv_eq_one]
        change Multiplicative.ofAdd (q : ℤ) ^ p = Multiplicative.ofAdd (p : ℤ) ^ q
        rw [← ofAdd_nsmul, ← ofAdd_nsmul, nsmul_eq_mul, nsmul_eq_mul, mul_comm]
      have h2 := congrArg (PresentedGroup.toGroup hf) h1
      rw [map_pow, PresentedGroup.toGroup.of, map_one] at h2
      have h3 := congrArg Multiplicative.toAdd h2
      simp [f] at h3
      omega
  · have hr2 := congrArg (PresentedGroup.mk {R}) h
    rw [hrel, map_mul, map_mul, map_mul, map_inv, map_inv, map_pow, e0, e1, eq_comm, mul_inv_eq_one] at hr2
    refine fin_class (PresentedGroup.of 1 ^ m) ?_ (key _ ?_)
    · rw [Fin.forall_fin_two]
      refine ⟨Or.inl hr2, Or.inl ?_⟩
      rw [mul_inv_eq_iff_eq_mul]; exact (Commute.refl _).pow_right m
    · intro h1
      let f : Fin 2 → Multiplicative ℤ := ![1, Multiplicative.ofAdd (1 : ℤ)]
      have hf : ∀ r ∈ ({R} : Set _), FreeGroup.lift f r = 1 := by
        rintro r rfl
        rw [h]; simp [f]
      have h2 := congrArg (PresentedGroup.toGroup hf) h1
      rw [map_pow, PresentedGroup.toGroup.of, map_one] at h2
      have h3 := congrArg Multiplicative.toAdd h2
      simp [f] at h3
      omega
  · have hr2 := congrArg (PresentedGroup.mk {R}) h
    rw [hrel, map_mul, map_mul, map_mul, map_inv, map_pow, e0, e1, eq_comm, mul_eq_one_iff_eq_inv] at hr2
    refine fin_class (PresentedGroup.of 1 ^ m) ?_ (key _ ?_)
    · rw [Fin.forall_fin_two]
      refine ⟨Or.inr hr2, Or.inl ?_⟩
      rw [mul_inv_eq_iff_eq_mul]; exact (Commute.refl _).pow_right m
    · intro h1
      let f : Fin 2 → DihedralGroup 0 := ![DihedralGroup.sr 0, DihedralGroup.r 1]
      have hf : ∀ r ∈ ({R} : Set _), FreeGroup.lift f r = 1 := by
        rintro r rfl
        rw [h]
        simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, f, Matrix.cons_val_zero, Matrix.cons_val_one,
          DihedralGroup.r_one_pow, DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr,
          DihedralGroup.r_mul_r, DihedralGroup.one_def]
        congr 1; ring
      have h2 := congrArg (PresentedGroup.toGroup hf) h1
      rw [map_pow, PresentedGroup.toGroup.of, map_one] at h2
      replace h2 : (DihedralGroup.r 1 : DihedralGroup 0) ^ m = 1 := h2
      rw [DihedralGroup.r_one_pow, DihedralGroup.one_def, DihedralGroup.r.injEq] at h2
      have h3 : (m : ℤ) = 0 := by exact_mod_cast h2
      omega

end P48576

theorem OMA.solution : type_of% @OMA.S_mo_48576_c2.main :=
  ⟨fun _ _ => ⟨P48576.factor_icc, P48576.icc_factor⟩, fun _ hR => P48576.not_factor hR⟩
