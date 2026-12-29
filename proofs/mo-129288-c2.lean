import OMAStatements.S_mo_129288_c2

namespace OMA.P_mo_129288_c2

open Filter Topology
open OMA.S_mo_129288_c2

noncomputable section

/-! ### Basic algebra of asymptotic equivalence and strict asymptotic order -/

private lemma ev_ne_zero_left_of_equiv {x y : ℕ → ℝ} (h : AsympEquiv x y) :
    ∀ᶠ i in atTop, x i ≠ 0 := by
  rcases h with ⟨c, hc, h⟩
  exact (h.eventually_ne hc).mono fun i hi h0 => hi (by simp [h0])

private lemma ev_ne_zero_right_of_equiv {x y : ℕ → ℝ} (h : AsympEquiv x y) :
    ∀ᶠ i in atTop, y i ≠ 0 := by
  rcases h with ⟨c, hc, h⟩
  exact (h.eventually_ne hc).mono fun i hi h0 => hi (by simp [h0])

private lemma asympEquiv_refl {x : ℕ → ℝ} (hx : ∀ᶠ i in atTop, x i ≠ 0) :
    AsympEquiv x x :=
  ⟨1, one_ne_zero, tendsto_const_nhds.congr' (hx.mono fun _ hi => (div_self hi).symm)⟩

private lemma asympEquiv_symm {x y : ℕ → ℝ} (h : AsympEquiv x y) :
    AsympEquiv y x := by
  rcases h with ⟨c, hc, h⟩
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  simpa only [inv_div] using h.inv₀ hc

private lemma asympEquiv_trans {x y z : ℕ → ℝ}
    (hxy : AsympEquiv x y) (hyz : AsympEquiv y z) : AsympEquiv x z := by
  have hy : ∀ᶠ i in atTop, y i ≠ 0 := ev_ne_zero_right_of_equiv hxy
  rcases hxy with ⟨c₁, hc₁, h₁⟩
  rcases hyz with ⟨c₂, hc₂, h₂⟩
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
  exact (h₁.mul h₂).congr' (hy.mono fun _ hi => div_mul_div_cancel₀ hi)

private lemma asympLt_irrefl {x : ℕ → ℝ} (hx : ∀ᶠ i in atTop, x i ≠ 0) :
    ¬ AsympLt x x := by
  intro h
  have h1 : Tendsto (fun i => x i / x i) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr' (hx.mono fun _ hi => (div_self hi).symm)
  exact one_ne_zero (tendsto_nhds_unique h1 h)

private lemma asympLt_not_equiv {x y : ℕ → ℝ} (h : AsympLt x y) :
    ¬ AsympEquiv x y := by
  rintro ⟨c, hc, h2⟩
  exact hc (tendsto_nhds_unique h2 h)

private lemma asympLt_asymm {x y : ℕ → ℝ}
    (hx : ∀ᶠ i in atTop, x i ≠ 0) (hy : ∀ᶠ i in atTop, y i ≠ 0)
    (hxy : AsympLt x y) : ¬ AsympLt y x := by
  intro hyx
  have hmul : Tendsto (fun i => (x i / y i) * (y i / x i)) atTop (𝓝 (0 : ℝ)) := by
    simpa using hxy.mul hyx
  have h1 : Tendsto (fun i => (x i / y i) * (y i / x i)) atTop (𝓝 (1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ((hx.and hy).mono fun i ⟨hxi, hyi⟩ => ?_)
    field_simp [hxi, hyi]
  exact one_ne_zero (tendsto_nhds_unique h1 hmul)

private lemma asympLt_trans {x y z : ℕ → ℝ} (hy : ∀ᶠ i in atTop, y i ≠ 0)
    (hxy : AsympLt x y) (hyz : AsympLt y z) : AsympLt x z := by
  have hmul : Tendsto (fun i => (x i / y i) * (y i / z i)) atTop (𝓝 (0 : ℝ)) := by
    simpa using hxy.mul hyz
  exact hmul.congr' (hy.mono fun _ hi => div_mul_div_cancel₀ hi)

private lemma asympLt_of_equiv_left {x y z : ℕ → ℝ}
    (hxy : AsympEquiv x y) (hyz : AsympLt y z) : AsympLt x z := by
  have hy : ∀ᶠ i in atTop, y i ≠ 0 := ev_ne_zero_right_of_equiv hxy
  rcases hxy with ⟨c, _, h₁⟩
  have hmul : Tendsto (fun i => (x i / y i) * (y i / z i)) atTop (𝓝 (0 : ℝ)) := by
    simpa using h₁.mul hyz
  exact hmul.congr' (hy.mono fun _ hi => div_mul_div_cancel₀ hi)

private lemma asympLt_of_equiv_right {x y z : ℕ → ℝ}
    (hxy : AsympLt x y) (hyz : AsympEquiv y z) : AsympLt x z := by
  have hy : ∀ᶠ i in atTop, y i ≠ 0 := ev_ne_zero_left_of_equiv hyz
  rcases hyz with ⟨c, _, h₂⟩
  have hmul : Tendsto (fun i => (x i / y i) * (y i / z i)) atTop (𝓝 (0 : ℝ)) := by
    simpa using hxy.mul h₂
  exact hmul.congr' (hy.mono fun _ hi => div_mul_div_cancel₀ hi)

private lemma asympEquiv_mul {x₁ y₁ x₂ y₂ : ℕ → ℝ}
    (h₁ : AsympEquiv x₁ y₁) (h₂ : AsympEquiv x₂ y₂) :
    AsympEquiv (x₁ * x₂) (y₁ * y₂) := by
  rcases h₁ with ⟨c₁, hc₁, t₁⟩
  rcases h₂ with ⟨c₂, hc₂, t₂⟩
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
  simpa only [Pi.mul_apply, mul_div_mul_comm] using t₁.mul t₂

private lemma asympLt_mul_right {x y z : ℕ → ℝ}
    (hz : ∀ᶠ i in atTop, z i ≠ 0) (hxy : AsympLt x y) :
    AsympLt (x * z) (y * z) := by
  refine hxy.congr' (hz.mono fun i hzi => ?_)
  dsimp only
  simp only [Pi.mul_apply]
  exact (mul_div_mul_right (x i) (y i) hzi).symm

/-! ### Part 1: Finite-dimensional comparable sequence spaces -/

private lemma exists_maximal_of_finrank_succ {V : Submodule ℝ (ℕ → ℝ)}
    (hfin : Module.Finite ℝ V) (hcomp : IsComparableSpace V)
    {m : ℕ} (hdim : Module.finrank ℝ V = m + 1) :
    ∃ e : V, e ≠ 0 ∧ ∀ x : V, x ≠ 0 → ¬ AsympLt e.1 x.1 := by
  classical
  by_contra hno
  push Not at hno
  have hpos : 0 < Module.finrank ℝ V := by omega
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  rcases exists_ne (0 : V) with ⟨x₀, hx₀⟩
  have hstep : ∀ x : V, x ≠ 0 → ∃ y : V, y ≠ 0 ∧ AsympLt x.1 y.1 := hno
  let next : {x : V // x ≠ 0} → {x : V // x ≠ 0} := fun ⟨x, hx⟩ =>
    ⟨Classical.choose (hstep x hx), (Classical.choose_spec (hstep x hx)).1⟩
  have hnext_lt : ∀ p : {x : V // x ≠ 0}, AsympLt p.1.1 (next p).1.1 := fun p =>
    (Classical.choose_spec (hstep p.1 p.2)).2
  let seq : ℕ → {x : V // x ≠ 0} := fun n => next^[n] ⟨x₀, hx₀⟩
  have hseq_lt : ∀ a b : ℕ, a < b → AsympLt (seq a).1.1 (seq b).1.1 := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base =>
      simpa [seq, Function.iterate_succ_apply'] using hnext_lt (seq a)
    | succ k _ ih =>
      have h2 : AsympLt (seq k).1.1 (seq (k + 1)).1.1 := by
        simpa [seq, Function.iterate_succ_apply'] using hnext_lt (seq k)
      have hne : ∀ᶠ i in atTop, (seq k).1.1 i ≠ 0 :=
        hcomp.1 _ (seq k).1.2 (Subtype.coe_ne_coe.mpr (seq k).2)
      exact asympLt_trans hne ih h2
  let g : Fin (m + 2) → V := fun k => (seq k.1).1
  have hli : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnotzero
    push Not at hnotzero
    let S : Finset (Fin (m + 2)) := Finset.univ.filter fun k => c k ≠ 0
    have hS : S.Nonempty := by
      rcases hnotzero with ⟨k, hk⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let M : Fin (m + 2) := S.max' hS
    have hM_mem : M ∈ S := Finset.max'_mem S hS
    have hcM : c M ≠ 0 := (Finset.mem_filter.mp hM_mem).2
    have hc_gt : ∀ k : Fin (m + 2), M < k → c k = 0 := by
      intro k hk
      by_contra hck
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩
      exact not_lt_of_ge (Finset.le_max' S k hkS) hk
    have hM_ev : ∀ᶠ i in atTop, (g M).1 i ≠ 0 :=
      hcomp.1 _ (g M).2 (Subtype.coe_ne_coe.mpr (seq M.1).2)
    have hterm : ∀ k : Fin (m + 2),
        Tendsto (fun i => c k * (g k).1 i / (g M).1 i) atTop
          (𝓝 (if k = M then c M else 0)) := by
      intro k
      rcases lt_trichotomy k M with hlt | rfl | hgt
      · simp only [ne_of_lt hlt, ↓reduceIte]
        have hlt_seq : AsympLt (g k).1 (g M).1 := hseq_lt k.1 M.1 hlt
        have := hlt_seq.const_mul (c k)
        simpa [mul_div_assoc] using this
      · simp only [↓reduceIte]
        refine tendsto_const_nhds.congr' (hM_ev.mono fun i hi => ?_)
        dsimp only
        rw [mul_div_assoc, div_self hi, mul_one]
      · simp only [ne_of_gt hgt, ↓reduceIte, hc_gt k hgt, zero_mul, zero_div]
        exact tendsto_const_nhds
    have hsum_tendsto :
        Tendsto (fun i => ∑ k : Fin (m + 2), c k * (g k).1 i / (g M).1 i) atTop
          (𝓝 (∑ k : Fin (m + 2), if k = M then c M else 0)) :=
      tendsto_finsetSum Finset.univ fun k _ => hterm k
    have hsum_val : (∑ k : Fin (m + 2), if k = M then c M else 0) = c M := by
      simp
    rw [hsum_val] at hsum_tendsto
    have hsum_zero : ∀ i, (∑ k : Fin (m + 2), c k * (g k).1 i / (g M).1 i) = 0 := by
      intro i
      rw [← Finset.sum_div]
      have h0 : (∑ k : Fin (m + 2), c k * (g k).1 i) = 0 := by
        have hcoe : (∑ k : Fin (m + 2), c k • g k).1 i = (0 : V).1 i := by rw [hc]
        simpa [Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcoe
      rw [h0, zero_div]
    have hzero_tendsto :
        Tendsto (fun i => ∑ k : Fin (m + 2), c k * (g k).1 i / (g M).1 i) atTop (𝓝 (0 : ℝ)) := by
      simp only [hsum_zero]
      exact tendsto_const_nhds
    exact hcM (tendsto_nhds_unique hsum_tendsto hzero_tendsto)
  have hcard : Fintype.card (Fin (m + 2)) ≤ Module.finrank ℝ V :=
    hli.fintype_card_le_finrank
  simp only [Fintype.card_fin, hdim] at hcard
  omega

private lemma part1_aux : ∀ d : ℕ, ∀ (V : Submodule ℝ (ℕ → ℝ)),
    Module.Finite ℝ V → Module.finrank ℝ V = d → IsComparableSpace V →
    ∃ Φ : V →ₗ[ℝ] Polynomial ℝ,
      Function.Injective Φ ∧
      (∀ p : Polynomial ℝ, (p = 0 ∨ p.natDegree < d) ↔ p ∈ LinearMap.range Φ) ∧
      (∀ x y : V, x ≠ 0 → y ≠ 0 → (AsympLt x.1 y.1 ↔ (Φ x).degree < (Φ y).degree)) ∧
      (∀ x y : V, x ≠ 0 → y ≠ 0 → (AsympEquiv x.1 y.1 ↔ (Φ x).degree = (Φ y).degree)) ∧
      (∀ x y : V, x ≠ 0 → y ≠ 0 → AsympEquiv x.1 y.1 →
        Tendsto (fun i => x.1 i / y.1 i) atTop
          (𝓝 ((Φ x).leadingCoeff / (Φ y).leadingCoeff))) := by
  intro d
  induction d with
  | zero =>
    intro V hfin hdim _
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hdim
    refine ⟨0, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y _
      exact Subsingleton.elim x y
    · intro p
      simp only [Nat.not_lt_zero, or_false, LinearMap.range_zero, Submodule.mem_bot]
    · intro x _ hx _
      exact (hx (Subsingleton.elim x 0)).elim
    · intro x _ hx _
      exact (hx (Subsingleton.elim x 0)).elim
    · intro x _ hx _ _
      exact (hx (Subsingleton.elim x 0)).elim
  | succ m ih =>
    intro V hfin hdim hcomp
    rcases exists_maximal_of_finrank_succ hfin hcomp hdim with ⟨e, he_ne, he_max⟩
    have he_ev : ∀ᶠ i in atTop, e.1 i ≠ 0 :=
      hcomp.1 _ e.2 (Subtype.coe_ne_coe.mpr he_ne)
    have hexists_lim : ∀ x : V, ∃ r : ℝ, Tendsto (fun i => x.1 i / e.1 i) atTop (𝓝 r) := by
      intro x
      by_cases hx : x = 0
      · refine ⟨0, ?_⟩
        simp [hx]
      · have hxval : x.1 ≠ 0 := Subtype.coe_ne_coe.mpr hx
        have heval : e.1 ≠ 0 := Subtype.coe_ne_coe.mpr he_ne
        rcases hcomp.2 _ x.2 _ e.2 hxval heval with hlt | ⟨c, _, hc⟩ | hgt
        · exact ⟨0, hlt⟩
        · exact ⟨c, hc⟩
        · exact (he_max x hx hgt).elim
    let Lfun : V → ℝ := fun x => Classical.choose (hexists_lim x)
    have hL_tendsto : ∀ x : V, Tendsto (fun i => x.1 i / e.1 i) atTop (𝓝 (Lfun x)) :=
      fun x => Classical.choose_spec (hexists_lim x)
    let L : V →ₗ[ℝ] ℝ :=
      { toFun := Lfun
        map_add' := fun x y => by
          have h1 : Tendsto (fun i => (x + y).1 i / e.1 i) atTop (𝓝 (Lfun x + Lfun y)) := by
            simpa [add_div] using (hL_tendsto x).add (hL_tendsto y)
          exact tendsto_nhds_unique (hL_tendsto (x + y)) h1
        map_smul' := fun c x => by
          have h1 : Tendsto (fun i => (c • x).1 i / e.1 i) atTop (𝓝 (c * Lfun x)) := by
            simpa [mul_div_assoc] using (hL_tendsto x).const_mul c
          exact tendsto_nhds_unique (hL_tendsto (c • x)) h1 }
    have hLe : L e = 1 := by
      have h1 : Tendsto (fun i => e.1 i / e.1 i) atTop (𝓝 (1 : ℝ)) :=
        tendsto_const_nhds.congr' (he_ev.mono fun _ hi => (div_self hi).symm)
      exact tendsto_nhds_unique (hL_tendsto e) h1
    have hL_surj : Function.Surjective L := fun r =>
      ⟨r • e, by simp [map_smul, hLe]⟩
    have hL_range : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hL_surj
    have hker_dim : Module.finrank ℝ (LinearMap.ker L) = m := by
      have hrt := LinearMap.finrank_range_add_finrank_ker L
      rw [hL_range, finrank_top, Module.finrank_self, hdim] at hrt
      omega
    let W : Submodule ℝ (ℕ → ℝ) := (LinearMap.ker L).map V.subtype
    have hW_le : W ≤ V := Submodule.map_subtype_le V (LinearMap.ker L)
    let eW : LinearMap.ker L ≃ₗ[ℝ] W :=
      Submodule.equivMapOfInjective V.subtype Subtype.val_injective (LinearMap.ker L)
    have hW_fin : Module.Finite ℝ W := Module.Finite.equiv eW
    have hW_dim : Module.finrank ℝ W = m := by
      rw [← eW.finrank_eq, hker_dim]
    have hW_comp : IsComparableSpace W :=
      ⟨fun x hx hx0 => hcomp.1 x (hW_le hx) hx0,
       fun x hx y hy hx0 hy0 => hcomp.2 x (hW_le hx) y (hW_le hy) hx0 hy0⟩
    rcases ih W hW_fin hW_dim hW_comp with ⟨ΦW, hΦW_inj, hΦW_rng, hΦW_lt, hΦW_eq, hΦW_lc⟩
    have hmem_W : ∀ x : V, (x - L x • e).1 ∈ W := by
      intro x
      refine ⟨x - L x • e, ?_, rfl⟩
      change L (x - L x • e) = 0
      rw [map_sub, map_smul, hLe, smul_eq_mul, mul_one, sub_self]
    let π : V →ₗ[ℝ] W :=
      { toFun := fun x => ⟨(x - L x • e).1, hmem_W x⟩
        map_add' := fun x y => by
          apply Subtype.ext
          ext i
          simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add]
          ring
        map_smul' := fun c x => by
          apply Subtype.ext
          ext i
          simp only [Submodule.coe_smul_of_tower, Submodule.coe_sub, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply, map_smul]
          ring }
    let Φ : V →ₗ[ℝ] Polynomial ℝ := ΦW.comp π + LinearMap.smulRight L (Polynomial.X ^ m)
    have hΦ_apply : ∀ x : V, Φ x = ΦW (π x) + Polynomial.C (L x) * Polynomial.X ^ m := by
      intro x
      change ΦW (π x) + L x • Polynomial.X ^ m = _
      rw [Polynomial.smul_eq_C_mul]
    have hΦW_deg_lt : ∀ w : W, (ΦW w).degree < (m : WithBot ℕ) := by
      intro w
      by_cases hw : ΦW w = 0
      · rw [hw, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe m
      · have hmem : ΦW w ∈ LinearMap.range ΦW := ⟨w, rfl⟩
        rcases (hΦW_rng (ΦW w)).mpr hmem with h0 | hdeg
        · exact (hw h0).elim
        · rw [Polynomial.degree_eq_natDegree hw]
          exact WithBot.coe_lt_coe.mpr hdeg
    have hΦ_eq_of_L_zero : ∀ x : V, L x = 0 → Φ x = ΦW (π x) := by
      intro x hLx
      rw [hΦ_apply, hLx, map_zero, zero_mul, add_zero]
    have hπ_val_of_L_zero : ∀ x : V, L x = 0 → (π x).1 = x.1 := by
      intro x hLx
      change (x - L x • e).1 = x.1
      rw [hLx, zero_smul, sub_zero]
    have hΦ_deg_of_L_ne : ∀ x : V, L x ≠ 0 → (Φ x).degree = (m : WithBot ℕ) := by
      intro x hLx
      rw [hΦ_apply]
      have hdeg_mon : (Polynomial.C (L x) * Polynomial.X ^ m).degree = (m : WithBot ℕ) :=
        Polynomial.degree_C_mul_X_pow m hLx
      have hlt : (ΦW (π x)).degree < (Polynomial.C (L x) * Polynomial.X ^ m).degree := by
        rw [hdeg_mon]
        exact hΦW_deg_lt (π x)
      rw [Polynomial.degree_add_eq_right_of_degree_lt hlt, hdeg_mon]
    have hΦ_lc_of_L_ne : ∀ x : V, L x ≠ 0 → (Φ x).leadingCoeff = L x := by
      intro x hLx
      rw [hΦ_apply]
      have hdeg_mon : (Polynomial.C (L x) * Polynomial.X ^ m).degree = (m : WithBot ℕ) :=
        Polynomial.degree_C_mul_X_pow m hLx
      have hlt : (ΦW (π x)).degree < (Polynomial.C (L x) * Polynomial.X ^ m).degree := by
        rw [hdeg_mon]
        exact hΦW_deg_lt (π x)
      rw [Polynomial.leadingCoeff_add_of_degree_lt hlt, Polynomial.leadingCoeff_C_mul_X_pow]
    have hAsympLt_of_L_zero : ∀ x : V, L x = 0 → AsympLt x.1 e.1 := by
      intro x hLx
      have := hL_tendsto x
      change Tendsto (fun i => x.1 i / e.1 i) atTop (𝓝 (L x)) at this
      rwa [hLx] at this
    have hAsympEquiv_of_L_ne : ∀ x : V, L x ≠ 0 → AsympEquiv x.1 e.1 := by
      intro x hLx
      exact ⟨L x, hLx, hL_tendsto x⟩
    refine ⟨Φ, ?_, ?_, ?_, ?_, ?_⟩
    · -- (A) Injectivity
      rw [injective_iff_map_eq_zero]
      intro x hΦx
      by_cases hLx : L x = 0
      · rw [hΦ_eq_of_L_zero x hLx] at hΦx
        have hπ0 : π x = 0 := hΦW_inj (by rw [hΦx, map_zero])
        apply Subtype.ext
        rw [← hπ_val_of_L_zero x hLx, hπ0]
        rfl
      · have hdeg := hΦ_deg_of_L_ne x hLx
        rw [hΦx, Polynomial.degree_zero] at hdeg
        exact absurd hdeg (WithBot.bot_ne_coe)
    · -- (B) Range characterization
      intro p
      constructor
      · intro hp
        let a : ℝ := p.coeff m
        let q : Polynomial ℝ := p - Polynomial.C a * Polynomial.X ^ m
        have hq : q = 0 ∨ q.natDegree < m := by
          by_cases hq0 : q = 0
          · exact Or.inl hq0
          · right
            have hle : q.natDegree ≤ m := by
              have h1 : p.natDegree ≤ m := by
                rcases hp with rfl | hlt
                · simp
                · omega
              have h2 : (Polynomial.C a * Polynomial.X ^ m).natDegree ≤ m :=
                Polynomial.natDegree_C_mul_X_pow_le a m
              exact le_trans (Polynomial.natDegree_sub_le p _) (max_le h1 h2)
            have hne : q.natDegree ≠ m := by
              intro heq
              have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
              rw [Polynomial.leadingCoeff, heq] at hlc
              have hcm : q.coeff m = 0 := by
                simp [q, a]
              exact hlc hcm
            omega
        rcases (hΦW_rng q).mp hq with ⟨w, hw⟩
        have hw_mem : w.1 ∈ V := hW_le w.2
        have hLw : L ⟨w.1, hw_mem⟩ = 0 := by
          rcases w.2 with ⟨v, hv, hveq⟩
          have hv_eq : v = ⟨w.1, hw_mem⟩ := Subtype.ext hveq
          rw [← hv_eq]
          exact LinearMap.mem_ker.mp hv
        let x : V := ⟨w.1, hw_mem⟩ + a • e
        have hLx : L x = a := by
          simp [x, map_add, map_smul, hLw, hLe]
        have hπx : π x = w := by
          apply Subtype.ext
          change (x - L x • e).1 = w.1
          rw [hLx]
          ext i
          simp [x]
        refine ⟨x, ?_⟩
        rw [hΦ_apply, hπx, hLx, hw]
        simp [q]
      · rintro ⟨x, rfl⟩
        by_cases hLx : L x = 0
        · rw [hΦ_eq_of_L_zero x hLx]
          rcases (hΦW_rng (ΦW (π x))).mpr ⟨π x, rfl⟩ with h0 | hlt
          · exact Or.inl h0
          · exact Or.inr (Nat.lt_succ_of_lt hlt)
        · right
          have hdeg := hΦ_deg_of_L_ne x hLx
          have hnd := Polynomial.natDegree_eq_of_degree_eq_some hdeg
          omega
    · -- (C) AsympLt ↔ degree <
      intro x y hx hy
      have hx_ev : ∀ᶠ i in atTop, x.1 i ≠ 0 := hcomp.1 _ x.2 (Subtype.coe_ne_coe.mpr hx)
      have hy_ev : ∀ᶠ i in atTop, y.1 i ≠ 0 := hcomp.1 _ y.2 (Subtype.coe_ne_coe.mpr hy)
      by_cases hLx : L x = 0 <;> by_cases hLy : L y = 0
      · have hπx_ne : π x ≠ 0 := fun h => hx (Subtype.ext (by rw [← hπ_val_of_L_zero x hLx, h]; rfl))
        have hπy_ne : π y ≠ 0 := fun h => hy (Subtype.ext (by rw [← hπ_val_of_L_zero y hLy, h]; rfl))
        rw [hΦ_eq_of_L_zero x hLx, hΦ_eq_of_L_zero y hLy,
          ← hπ_val_of_L_zero x hLx, ← hπ_val_of_L_zero y hLy]
        exact hΦW_lt (π x) (π y) hπx_ne hπy_ne
      · have hlt_lhs : AsympLt x.1 y.1 :=
          asympLt_of_equiv_right (hAsympLt_of_L_zero x hLx)
            (asympEquiv_symm (hAsympEquiv_of_L_ne y hLy))
        have hlt_rhs : (Φ x).degree < (Φ y).degree := by
          rw [hΦ_eq_of_L_zero x hLx, hΦ_deg_of_L_ne y hLy]
          exact hΦW_deg_lt (π x)
        exact iff_of_true hlt_lhs hlt_rhs
      · have hyx : AsympLt y.1 x.1 :=
          asympLt_of_equiv_right (hAsympLt_of_L_zero y hLy)
            (asympEquiv_symm (hAsympEquiv_of_L_ne x hLx))
        have hnot_lhs : ¬ AsympLt x.1 y.1 := fun h => asympLt_asymm hx_ev hy_ev h hyx
        have hnot_rhs : ¬ (Φ x).degree < (Φ y).degree := by
          rw [hΦ_deg_of_L_ne x hLx, hΦ_eq_of_L_zero y hLy]
          exact not_lt_of_gt (hΦW_deg_lt (π y))
        exact iff_of_false hnot_lhs hnot_rhs
      · have heq_lhs : AsympEquiv x.1 y.1 :=
          asympEquiv_trans (hAsympEquiv_of_L_ne x hLx)
            (asympEquiv_symm (hAsympEquiv_of_L_ne y hLy))
        have hnot_lhs : ¬ AsympLt x.1 y.1 := fun h => asympLt_not_equiv h heq_lhs
        have hnot_rhs : ¬ (Φ x).degree < (Φ y).degree := by
          rw [hΦ_deg_of_L_ne x hLx, hΦ_deg_of_L_ne y hLy]
          exact lt_irrefl _
        exact iff_of_false hnot_lhs hnot_rhs
    · -- (D) AsympEquiv ↔ degree =
      intro x y hx hy
      by_cases hLx : L x = 0 <;> by_cases hLy : L y = 0
      · have hπx_ne : π x ≠ 0 := fun h => hx (Subtype.ext (by rw [← hπ_val_of_L_zero x hLx, h]; rfl))
        have hπy_ne : π y ≠ 0 := fun h => hy (Subtype.ext (by rw [← hπ_val_of_L_zero y hLy, h]; rfl))
        rw [hΦ_eq_of_L_zero x hLx, hΦ_eq_of_L_zero y hLy,
          ← hπ_val_of_L_zero x hLx, ← hπ_val_of_L_zero y hLy]
        exact hΦW_eq (π x) (π y) hπx_ne hπy_ne
      · have hlt : AsympLt x.1 y.1 :=
          asympLt_of_equiv_right (hAsympLt_of_L_zero x hLx)
            (asympEquiv_symm (hAsympEquiv_of_L_ne y hLy))
        have hnot_lhs : ¬ AsympEquiv x.1 y.1 := asympLt_not_equiv hlt
        have hnot_rhs : (Φ x).degree ≠ (Φ y).degree := by
          rw [hΦ_eq_of_L_zero x hLx, hΦ_deg_of_L_ne y hLy]
          exact ne_of_lt (hΦW_deg_lt (π x))
        exact iff_of_false hnot_lhs hnot_rhs
      · have hlt : AsympLt y.1 x.1 :=
          asympLt_of_equiv_right (hAsympLt_of_L_zero y hLy)
            (asympEquiv_symm (hAsympEquiv_of_L_ne x hLx))
        have hnot_lhs : ¬ AsympEquiv x.1 y.1 := fun h => asympLt_not_equiv hlt (asympEquiv_symm h)
        have hnot_rhs : (Φ x).degree ≠ (Φ y).degree := by
          rw [hΦ_deg_of_L_ne x hLx, hΦ_eq_of_L_zero y hLy]
          exact ne_of_gt (hΦW_deg_lt (π y))
        exact iff_of_false hnot_lhs hnot_rhs
      · have heq_lhs : AsympEquiv x.1 y.1 :=
          asympEquiv_trans (hAsympEquiv_of_L_ne x hLx)
            (asympEquiv_symm (hAsympEquiv_of_L_ne y hLy))
        have heq_rhs : (Φ x).degree = (Φ y).degree := by
          rw [hΦ_deg_of_L_ne x hLx, hΦ_deg_of_L_ne y hLy]
        exact iff_of_true heq_lhs heq_rhs
    · -- (E) Exact limiting ratio
      intro x y hx hy heq
      by_cases hLx : L x = 0 <;> by_cases hLy : L y = 0
      · have hπx_ne : π x ≠ 0 := fun h => hx (Subtype.ext (by rw [← hπ_val_of_L_zero x hLx, h]; rfl))
        have hπy_ne : π y ≠ 0 := fun h => hy (Subtype.ext (by rw [← hπ_val_of_L_zero y hLy, h]; rfl))
        rw [hΦ_eq_of_L_zero x hLx, hΦ_eq_of_L_zero y hLy]
        have heq' : AsympEquiv (π x).1 (π y).1 := by
          rwa [hπ_val_of_L_zero x hLx, hπ_val_of_L_zero y hLy]
        simpa [hπ_val_of_L_zero x hLx, hπ_val_of_L_zero y hLy] using
          hΦW_lc (π x) (π y) hπx_ne hπy_ne heq'
      · exfalso
        exact asympLt_not_equiv
          (asympLt_of_equiv_right (hAsympLt_of_L_zero x hLx)
            (asympEquiv_symm (hAsympEquiv_of_L_ne y hLy)))
          heq
      · exfalso
        exact asympLt_not_equiv
          (asympLt_of_equiv_right (hAsympLt_of_L_zero y hLy)
            (asympEquiv_symm (hAsympEquiv_of_L_ne x hLx)))
          (asympEquiv_symm heq)
      · rw [hΦ_lc_of_L_ne x hLx, hΦ_lc_of_L_ne y hLy]
        have hdiv : Tendsto (fun i => (x.1 i / e.1 i) / (y.1 i / e.1 i)) atTop (𝓝 (L x / L y)) :=
          (hL_tendsto x).div (hL_tendsto y) hLy
        exact hdiv.congr' (he_ev.mono fun i hi => div_div_div_cancel_right₀ hi (x.1 i) (y.1 i))

private lemma part1 :
    ∀ (V : Submodule ℝ (ℕ → ℝ)), Module.Finite ℝ V → IsComparableSpace V →
      let d := Module.finrank ℝ V
      ∃ (ord : V → WithBot ℕ) (Φ : V →ₗ[ℝ] Polynomial ℝ),
        (∀ x : V, ord x = ⊥ ↔ x = 0) ∧
        (∀ (x : V) (n : ℕ), ord x = n → n < d) ∧
        (∀ (c : ℝ) (x : V), c ≠ 0 → ord (c • x) = ord x) ∧
        (∀ x y : V, ord (x + y) ≤ max (ord x) (ord y)) ∧
        (∀ x y : V, ord x ≠ ord y → ord (x + y) = max (ord x) (ord y)) ∧
        (∀ x y : V, x ≠ 0 → y ≠ 0 → (AsympLt x.1 y.1 ↔ ord x < ord y)) ∧
        (∀ x y : V, x ≠ 0 → y ≠ 0 → (AsympEquiv x.1 y.1 ↔ ord x = ord y)) ∧
        Function.Injective Φ ∧
        (∀ p : Polynomial ℝ, (p = 0 ∨ p.natDegree < d) ↔ p ∈ LinearMap.range Φ) ∧
        (∀ x : V, (Φ x).degree = ord x) ∧
        (∀ x y : V, x ≠ 0 → y ≠ 0 → AsympEquiv x.1 y.1 →
          Tendsto (fun i => x.1 i / y.1 i) atTop
            (𝓝 ((Φ x).leadingCoeff / (Φ y).leadingCoeff))) := by
  intro V hfin hcomp
  rcases part1_aux (Module.finrank ℝ V) V hfin rfl hcomp with
    ⟨Φ, hΦ_inj, hΦ_rng, hΦ_lt, hΦ_eq, hΦ_lc⟩
  refine ⟨fun x => (Φ x).degree, Φ, ?_, ?_, ?_, ?_, ?_, hΦ_lt, hΦ_eq, hΦ_inj, hΦ_rng,
    fun _ => rfl, hΦ_lc⟩
  · intro x
    dsimp only
    rw [Polynomial.degree_eq_bot]
    exact ⟨fun h => hΦ_inj (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩
  · intro x n hdeg
    dsimp only at hdeg
    have hne : Φ x ≠ 0 := by
      intro h0
      rw [h0, Polynomial.degree_zero] at hdeg
      exact WithBot.bot_ne_coe hdeg
    rcases (hΦ_rng (Φ x)).mpr ⟨x, rfl⟩ with h0 | hlt
    · exact (hne h0).elim
    · rwa [Polynomial.natDegree_eq_of_degree_eq_some hdeg] at hlt
  · intro c x hc
    dsimp only
    rw [map_smul, Polynomial.smul_eq_C_mul, Polynomial.degree_C_mul hc]
  · intro x y
    dsimp only
    rw [map_add]
    exact Polynomial.degree_add_le (Φ x) (Φ y)
  · intro x y hne
    dsimp only at hne ⊢
    rw [map_add]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right (le_of_lt hlt)]
      exact Polynomial.degree_add_eq_right_of_degree_lt hlt
    · rw [max_eq_left (le_of_lt hgt)]
      exact Polynomial.degree_add_eq_left_of_degree_lt hgt

/-! ### Part 2: 3-sequence cancellation counterexample -/

private lemma neg_one_pow_bounds (i : ℕ) : -1 ≤ (-1 : ℝ) ^ i ∧ (-1 : ℝ) ^ i ≤ 1 := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, pow_mul]
    norm_num
  · rw [pow_succ, pow_mul]
    norm_num

private lemma tendsto_inv_add_one :
    Tendsto (fun i : ℕ => ((i : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  have h1 : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_inv_atTop_zero.comp h1

private lemma part2 :
    ∃ X₁ X₂ X₃ : ℕ → ℝ,
      (∀ i, 0 < X₁ i ∧ 0 < X₂ i ∧ 0 < X₃ i) ∧
      AsympLt X₃ X₁ ∧ AsympLt X₃ X₂ ∧ AsympEquiv X₁ X₂ ∧
      (∀ᶠ i in atTop, (X₂ - X₁) i ≠ 0) ∧
      ¬ AsympComparable (X₂ - X₁) X₃ := by
  let X₁ : ℕ → ℝ := fun i => ((i : ℝ) + 1) ^ 2
  let X₂ : ℕ → ℝ := fun i => ((i : ℝ) + 1) ^ 2 + (2 + (-1 : ℝ) ^ i) * ((i : ℝ) + 1)
  let X₃ : ℕ → ℝ := fun i => (i : ℝ) + 1
  have hpos_i : ∀ i : ℕ, (0 : ℝ) < (i : ℝ) + 1 := fun i => by positivity
  have hcoef_pos : ∀ i : ℕ, (1 : ℝ) ≤ 2 + (-1 : ℝ) ^ i := fun i => by
    have := (neg_one_pow_bounds i).1; linarith
  have hcoef_le : ∀ i : ℕ, 2 + (-1 : ℝ) ^ i ≤ (3 : ℝ) := fun i => by
    have := (neg_one_pow_bounds i).2; linarith
  have hlt31 : AsympLt X₃ X₁ := by
    refine tendsto_inv_add_one.congr fun i => ?_
    have hi : (i : ℝ) + 1 ≠ 0 := ne_of_gt (hpos_i i)
    simp only [X₃, X₁]
    field_simp [hi]
  have heq21 : AsympEquiv X₂ X₁ := by
    refine ⟨1, one_ne_zero, ?_⟩
    have hrem : Tendsto (fun i : ℕ => (2 + (-1 : ℝ) ^ i) / ((i : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
      refine squeeze_zero (fun i => div_nonneg (by linarith [hcoef_pos i]) (le_of_lt (hpos_i i)))
        (fun i => div_le_div_of_nonneg_right (hcoef_le i) (le_of_lt (hpos_i i))) ?_
      have h3 : Tendsto (fun i : ℕ => (3 : ℝ) * ((i : ℝ) + 1)⁻¹) atTop (𝓝 ((3 : ℝ) * 0)) :=
        tendsto_inv_add_one.const_mul 3
      simpa [div_eq_mul_inv] using h3
    have hadd : Tendsto (fun i : ℕ => (1 : ℝ) + (2 + (-1 : ℝ) ^ i) / ((i : ℝ) + 1))
        atTop (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.add hrem
    refine hadd.congr fun i => ?_
    have hi : (i : ℝ) + 1 ≠ 0 := ne_of_gt (hpos_i i)
    simp only [X₂, X₁]
    field_simp [hi]
  have heq12 : AsympEquiv X₁ X₂ := asympEquiv_symm heq21
  have hlt32 : AsympLt X₃ X₂ := asympLt_of_equiv_right hlt31 heq12
  have hdiff : ∀ i : ℕ, (X₂ - X₁) i = (2 + (-1 : ℝ) ^ i) * ((i : ℝ) + 1) := by
    intro i
    simp [X₂, X₁]
  have hdiff_div : ∀ i : ℕ, (X₂ - X₁) i / X₃ i = 2 + (-1 : ℝ) ^ i := by
    intro i
    rw [hdiff i]
    have hi : (i : ℝ) + 1 ≠ 0 := ne_of_gt (hpos_i i)
    simp only [X₃]
    exact mul_div_cancel_right₀ _ hi
  have hno_lim : ∀ L : ℝ, ¬ Tendsto (fun i => (X₂ - X₁) i / X₃ i) atTop (𝓝 L) := by
    intro L hL
    have heven_atTop : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    have hodd_atTop : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    have h3 : Tendsto (fun n : ℕ => (X₂ - X₁) (2 * n) / X₃ (2 * n)) atTop (𝓝 (3 : ℝ)) := by
      refine tendsto_const_nhds.congr fun n => ?_
      rw [hdiff_div, pow_mul]
      norm_num
    have h1 : Tendsto (fun n : ℕ => (X₂ - X₁) (2 * n + 1) / X₃ (2 * n + 1)) atTop (𝓝 (1 : ℝ)) := by
      refine tendsto_const_nhds.congr fun n => ?_
      rw [hdiff_div, pow_succ, pow_mul]
      norm_num
    have hL3 : L = 3 := tendsto_nhds_unique (hL.comp heven_atTop) h3
    have hL1 : L = 1 := tendsto_nhds_unique (hL.comp hodd_atTop) h1
    linarith
  refine ⟨X₁, X₂, X₃, ?_, hlt31, hlt32, heq12, ?_, ?_⟩
  · intro i
    have h1 : 0 < X₁ i := sq_pos_of_pos (hpos_i i)
    have h3 : 0 < X₃ i := hpos_i i
    have h2 : 0 < X₂ i := by
      have hterm : 0 < (2 + (-1 : ℝ) ^ i) * ((i : ℝ) + 1) :=
        mul_pos (by linarith [hcoef_pos i]) (hpos_i i)
      dsimp only [X₂]
      linarith
    exact ⟨h1, h2, h3⟩
  · refine Eventually.of_forall fun i => ?_
    rw [hdiff i]
    exact ne_of_gt (mul_pos (by linarith [hcoef_pos i]) (hpos_i i))
  · rintro (hlt | ⟨c, _, hc⟩ | hgt)
    · exact hno_lim 0 hlt
    · exact hno_lim c hc
    · have heven_atTop : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
      have h3inv : Tendsto (fun n : ℕ => X₃ (2 * n) / (X₂ - X₁) (2 * n)) atTop (𝓝 ((3 : ℝ)⁻¹)) := by
        refine tendsto_const_nhds.congr fun n => ?_
        have h := hdiff_div (2 * n)
        rw [← inv_div, h, pow_mul]
        norm_num
      have h0 : (0 : ℝ) = (3 : ℝ)⁻¹ := tendsto_nhds_unique (hgt.comp heven_atTop) h3inv
      norm_num at h0

/-! ### Part 3: Rosenlicht ordered abelian value group on ComparableSeqField -/

private abbrev Nz (K : ComparableSeqField) : Type :=
  {x : ℕ → ℝ // x ∈ K.carrier ∧ ∀ᶠ i in atTop, x i ≠ 0}

private def oneNz (K : ComparableSeqField) : Nz K :=
  ⟨1, K.carrier.one_mem, Eventually.of_forall fun _ => one_ne_zero⟩

private def mulNz (K : ComparableSeqField) (x y : Nz K) : Nz K :=
  ⟨x.1 * y.1, K.carrier.mul_mem x.2.1 y.2.1,
    (x.2.2.and y.2.2).mono fun _ ⟨hxi, hyi⟩ => mul_ne_zero hxi hyi⟩

private def invNz (K : ComparableSeqField) (x : Nz K) : Nz K :=
  let h := K.has_inv x.1 x.2.1 x.2.2
  ⟨Classical.choose h, (Classical.choose_spec h).1,
    (Classical.choose_spec h).2.mono fun _ hi hy0 => by simp [hy0] at hi⟩

private lemma invNz_spec (K : ComparableSeqField) (x : Nz K) :
    ∀ᶠ i in atTop, x.1 i * (invNz K x).1 i = 1 :=
  (Classical.choose_spec (K.has_inv x.1 x.2.1 x.2.2)).2

private def valSetoid (K : ComparableSeqField) : Setoid (Nz K) where
  r x y := AsympEquiv x.1 y.1
  iseqv :=
    { refl := fun x => asympEquiv_refl x.2.2
      symm := fun h => asympEquiv_symm h
      trans := fun h1 h2 => asympEquiv_trans h1 h2 }

private def ValGrp (K : ComparableSeqField) : Type :=
  Quotient (valSetoid K)

private def valZero (K : ComparableSeqField) : ValGrp K :=
  Quotient.mk (valSetoid K) (oneNz K)

private def valAdd (K : ComparableSeqField) : ValGrp K → ValGrp K → ValGrp K :=
  Quotient.lift₂ (fun x y => Quotient.mk (valSetoid K) (mulNz K x y))
    (fun _ _ _ _ h1 h2 => Quotient.sound (asympEquiv_mul h1 h2))

private def valNeg (K : ComparableSeqField) : ValGrp K → ValGrp K :=
  Quotient.lift (fun x => Quotient.mk (valSetoid K) (invNz K x))
    (fun x y hxy => Quotient.sound (by
      have h1 : AsympEquiv y.1 x.1 := asympEquiv_symm hxy
      rcases h1 with ⟨c, hc, ht⟩
      refine ⟨c, hc, ht.congr' (((invNz_spec K x).and (invNz_spec K y)).mono fun i ⟨hxi, hyi⟩ => ?_)⟩
      dsimp only
      have hix : (invNz K x).1 i = (x.1 i)⁻¹ := eq_inv_of_mul_eq_one_right hxi
      have hiy : (invNz K y).1 i = (y.1 i)⁻¹ := eq_inv_of_mul_eq_one_right hyi
      rw [hix, hiy, inv_div_inv]))

private def valLt (K : ComparableSeqField) : ValGrp K → ValGrp K → Prop :=
  Quotient.lift₂ (fun x y => AsympLt x.1 y.1)
    (fun _ _ _ _ h1 h2 => propext
      ⟨fun h => asympLt_of_equiv_right (asympLt_of_equiv_left (asympEquiv_symm h1) h) h2,
       fun h => asympLt_of_equiv_right (asympLt_of_equiv_left h1 h) (asympEquiv_symm h2)⟩)

private lemma valLt_irrefl (K : ComparableSeqField) (a : ValGrp K) : ¬ valLt K a a :=
  Quotient.inductionOn a fun x => asympLt_irrefl x.2.2

private lemma valLt_asymm (K : ComparableSeqField) {a b : ValGrp K} :
    valLt K a b → ¬ valLt K b a :=
  Quotient.inductionOn₂ a b fun x y => asympLt_asymm x.2.2 y.2.2

private lemma valLt_trans (K : ComparableSeqField) {a b c : ValGrp K} :
    valLt K a b → valLt K b c → valLt K a c :=
  Quotient.inductionOn₃ a b c fun _ y _ => asympLt_trans y.2.2

private lemma part3 :
    ∀ K : ComparableSeqField,
      ∃ (G : Type) (_ : AddCommGroup G) (_ : LinearOrder G) (_ : IsOrderedAddMonoid G)
        (v : {x : ℕ → ℝ // x ∈ K.carrier ∧ ∀ᶠ i in atTop, x i ≠ 0} → G),
        Function.Surjective v ∧
        (∀ x y : {x : ℕ → ℝ // x ∈ K.carrier ∧ ∀ᶠ i in atTop, x i ≠ 0},
          AsympLt x.1 y.1 ↔ v x < v y) ∧
        (∀ x y : {x : ℕ → ℝ // x ∈ K.carrier ∧ ∀ᶠ i in atTop, x i ≠ 0},
          AsympEquiv x.1 y.1 ↔ v x = v y) ∧
        (∀ x y : {x : ℕ → ℝ // x ∈ K.carrier ∧ ∀ᶠ i in atTop, x i ≠ 0},
          ∃ xy : {z : ℕ → ℝ // z ∈ K.carrier ∧ ∀ᶠ i in atTop, z i ≠ 0},
            xy.1 = x.1 * y.1 ∧ v xy = v x + v y) ∧
        (∀ (x y s : {x : ℕ → ℝ // x ∈ K.carrier ∧ ∀ᶠ i in atTop, x i ≠ 0}),
          s.1 = x.1 + y.1 → v s ≤ max (v x) (v y)) := by
  intro K
  let gZero : Zero (ValGrp K) := ⟨valZero K⟩
  let gAdd : Add (ValGrp K) := ⟨valAdd K⟩
  let gNeg : Neg (ValGrp K) := ⟨valNeg K⟩
  let gGrp : AddCommGroup (ValGrp K) :=
    { zero := valZero K
      add := valAdd K
      neg := valNeg K
      add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
        Quotient.sound (by
          change AsympEquiv (mulNz K (mulNz K x y) z).1 (mulNz K x (mulNz K y z)).1
          have h : (mulNz K (mulNz K x y) z).1 = (mulNz K x (mulNz K y z)).1 :=
            mul_assoc x.1 y.1 z.1
          rw [h]
          exact asympEquiv_refl (mulNz K x (mulNz K y z)).2.2)
      zero_add := fun a => Quotient.inductionOn a fun x =>
        Quotient.sound (by
          change AsympEquiv (mulNz K (oneNz K) x).1 x.1
          have h : (mulNz K (oneNz K) x).1 = x.1 := one_mul x.1
          rw [h]
          exact asympEquiv_refl x.2.2)
      add_zero := fun a => Quotient.inductionOn a fun x =>
        Quotient.sound (by
          change AsympEquiv (mulNz K x (oneNz K)).1 x.1
          have h : (mulNz K x (oneNz K)).1 = x.1 := mul_one x.1
          rw [h]
          exact asympEquiv_refl x.2.2)
      add_comm := fun a b => Quotient.inductionOn₂ a b fun x y =>
        Quotient.sound (by
          change AsympEquiv (mulNz K x y).1 (mulNz K y x).1
          have h : (mulNz K x y).1 = (mulNz K y x).1 := mul_comm x.1 y.1
          rw [h]
          exact asympEquiv_refl (mulNz K y x).2.2)
      neg_add_cancel := fun a => Quotient.inductionOn a fun x =>
        Quotient.sound (by
          refine ⟨1, one_ne_zero, tendsto_const_nhds.congr' ((invNz_spec K x).mono fun i hi => ?_)⟩
          change (1 : ℝ) = ((invNz K x).1 i * x.1 i) / (1 : ℝ)
          rw [div_one, mul_comm, hi])
      nsmul := @nsmulRec (ValGrp K) gZero gAdd
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := @zsmulRec (ValGrp K) gZero gAdd gNeg (@nsmulRec (ValGrp K) gZero gAdd)
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl }
  let gOrd : LinearOrder (ValGrp K) :=
    { le := fun a b => valLt K a b ∨ a = b
      lt := valLt K
      le_refl := fun _ => Or.inr rfl
      le_trans := fun a b c hab hbc => by
        rcases hab with h1 | rfl
        · rcases hbc with h2 | rfl
          · exact Or.inl (valLt_trans K h1 h2)
          · exact Or.inl h1
        · exact hbc
      le_antisymm := fun a b hab hba => by
        rcases hab with h1 | rfl
        · rcases hba with h2 | rfl
          · exact (valLt_asymm K h1 h2).elim
          · rfl
        · rfl
      lt_iff_le_not_ge := fun a b => by
        constructor
        · intro h
          refine ⟨Or.inl h, ?_⟩
          rintro (hba | rfl)
          · exact valLt_asymm K h hba
          · exact valLt_irrefl K _ h
        · rintro ⟨hab | rfl, hnot⟩
          · exact hab
          · exact (hnot (Or.inr rfl)).elim
      le_total := fun a b => Quotient.inductionOn₂ a b fun x y => by
        rcases K.comparable x.1 x.2.1 y.1 y.2.1 x.2.2 y.2.2 with hlt | heq | hgt
        · exact Or.inl (Or.inl hlt)
        · exact Or.inl (Or.inr (Quotient.sound heq))
        · exact Or.inr (Or.inl hgt)
      toDecidableLE := Classical.decRel _ }
  have hord : IsOrderedAddMonoid (ValGrp K) :=
    { add_le_add_left := fun a b hab c => by
        rcases hab with hlt | rfl
        · left
          refine Quotient.inductionOn₃ a b c (fun x y z hxy => ?_) hlt
          exact asympLt_mul_right z.2.2 hxy
        · exact Or.inr rfl }
  let v : Nz K → ValGrp K := Quotient.mk (valSetoid K)
  refine ⟨ValGrp K, gGrp, gOrd, hord, v, Quotient.mk_surjective, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact Iff.rfl
  · intro x y
    exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩
  · intro x y
    exact ⟨mulNz K x y, rfl, rfl⟩
  · have haux : ∀ (x y s : Nz K), s.1 = x.1 + y.1 → v x ≤ v y → v s ≤ v y := by
      intro x y s hs hxy
      have hy_ev : ∀ᶠ i in atTop, y.1 i ≠ 0 := y.2.2
      have hex : ∃ c : ℝ, Tendsto (fun i => x.1 i / y.1 i) atTop (𝓝 c) := by
        rcases hxy with hlt | heq
        · exact ⟨0, hlt⟩
        · rcases Quotient.exact heq with ⟨c, _, ht⟩
          exact ⟨c, ht⟩
      rcases hex with ⟨c, hc⟩
      have hsum : Tendsto (fun i => s.1 i / y.1 i) atTop (𝓝 (c + 1)) := by
        have h1 : Tendsto (fun i => x.1 i / y.1 i + 1) atTop (𝓝 (c + 1)) :=
          hc.add tendsto_const_nhds
        refine h1.congr' (hy_ev.mono fun i hyi => ?_)
        dsimp only
        rw [hs, Pi.add_apply, add_div, div_self hyi]
      by_cases hc1 : c + 1 = 0
      · left
        change AsympLt s.1 y.1
        rwa [hc1] at hsum
      · right
        exact Quotient.sound ⟨c + 1, hc1, hsum⟩
    intro x y s hs
    rcases le_total (v x) (v y) with hxy | hyx
    · rw [max_eq_right hxy]
      exact haux x y s hs hxy
    · rw [max_eq_left hyx]
      exact haux y x s (by rw [hs, add_comm]) hyx

/-! ### Part 4: Rank-2 obstruction to real-valued multiplicative order -/

private lemma part4 :
    let f : ℕ → ℝ := fun i => (i : ℝ) + 1
    let g : ℕ → ℝ := fun i => Real.exp (i : ℝ)
    let H : Set (ℕ → ℝ) := {h | ∃ m n : ℤ, h = fun i => (f i) ^ m * (g i) ^ n}
    (∀ k : ℤ, AsympLt (fun i => (f i) ^ k) g) ∧
    ¬ ∃ w : (ℕ → ℝ) → ℝ,
      (∀ a ∈ H, ∀ b ∈ H, w (a * b) = w a + w b) ∧
      (∀ a ∈ H, ∀ b ∈ H, AsympLt a b → w a < w b) := by
  dsimp only
  let f : ℕ → ℝ := fun i => (i : ℝ) + 1
  let g : ℕ → ℝ := fun i => Real.exp (i : ℝ)
  let H : Set (ℕ → ℝ) := {h | ∃ m n : ℤ, h = fun i => (f i) ^ m * (g i) ^ n}
  have hf_pos : ∀ i : ℕ, 0 < f i := fun i => by dsimp only [f]; positivity
  have hg_pos : ∀ i : ℕ, 0 < g i := fun i => Real.exp_pos (i : ℝ)
  have hpow_lt : ∀ k : ℤ, AsympLt (fun i => (f i) ^ k) g := by
    intro k
    let n : ℕ := k.toNat
    have hkn : k ≤ (n : ℤ) := by omega
    have hupper : Tendsto (fun i : ℕ => (f i) ^ n / g i) atTop (𝓝 (0 : ℝ)) := by
      have hf_atTop : Tendsto f atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h1 : Tendsto (fun i : ℕ => (f i) ^ n * Real.exp (-(f i))) atTop (𝓝 (0 : ℝ)) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hf_atTop
      have h2 : Tendsto (fun i : ℕ => Real.exp 1 * ((f i) ^ n * Real.exp (-(f i))))
          atTop (𝓝 (0 : ℝ)) := by
        simpa using h1.const_mul (Real.exp 1)
      refine h2.congr fun i => ?_
      dsimp only [f, g]
      rw [div_eq_mul_inv, ← Real.exp_neg]
      have hexp : Real.exp 1 * Real.exp (-((i : ℝ) + 1)) = Real.exp (-(i : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        Real.exp 1 * (((i : ℝ) + 1) ^ n * Real.exp (-((i : ℝ) + 1)))
            = ((i : ℝ) + 1) ^ n * (Real.exp 1 * Real.exp (-((i : ℝ) + 1))) := by ring
        _ = ((i : ℝ) + 1) ^ n * Real.exp (-(i : ℝ)) := by rw [hexp]
    refine squeeze_zero (fun i => div_nonneg (zpow_nonneg (le_of_lt (hf_pos i)) k)
      (le_of_lt (hg_pos i))) (fun i => ?_) hupper
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (hg_pos i))
    have h1 : (1 : ℝ) ≤ f i := by dsimp only [f]; linarith [Nat.cast_nonneg (α := ℝ) i]
    calc
      (f i) ^ k ≤ (f i) ^ (n : ℤ) := zpow_le_zpow_right₀ h1 hkn
      _ = (f i) ^ n := zpow_natCast (f i) n
  refine ⟨hpow_lt, ?_⟩
  rintro ⟨w, hmul, hlt⟩
  have h1_mem : (1 : ℕ → ℝ) ∈ H := ⟨0, 0, by ext i; simp⟩
  have hf_mem : f ∈ H := ⟨1, 0, by ext i; simp⟩
  have hg_mem : g ∈ H := ⟨0, 1, by ext i; simp⟩
  have hfpow_mem : ∀ n : ℕ, f ^ n ∈ H := fun n =>
    ⟨(n : ℤ), 0, by ext i; simp [Pi.pow_apply, zpow_natCast]⟩
  have hw1 : w 1 = 0 := by
    have h := hmul 1 h1_mem 1 h1_mem
    rw [one_mul] at h
    linarith
  have h1_lt_f : AsympLt (1 : ℕ → ℝ) f := by
    refine tendsto_inv_add_one.congr fun i => ?_
    simp [f, one_div]
  have hwf_pos : 0 < w f := by
    have h := hlt 1 h1_mem f hf_mem h1_lt_f
    linarith
  have hw_pow : ∀ n : ℕ, w (f ^ n) = (n : ℝ) * w f := by
    intro n
    induction n with
    | zero =>
      simp [hw1]
    | succ n ih =>
      rw [pow_succ, hmul (f ^ n) (hfpow_mem n) f hf_mem, ih, Nat.cast_add, Nat.cast_one]
      ring
  rcases exists_nat_gt (w g / w f) with ⟨n, hn⟩
  have hlt_ng : AsympLt (f ^ n) g := by
    have heq : (f ^ n : ℕ → ℝ) = fun i => (f i) ^ (n : ℤ) := by
      ext i
      simp [Pi.pow_apply, zpow_natCast]
    rw [heq]
    exact hpow_lt (n : ℤ)
  have hwn_lt : w (f ^ n) < w g := hlt (f ^ n) (hfpow_mem n) g hg_mem hlt_ng
  rw [hw_pow n] at hwn_lt
  have hmul_lt : w g < (n : ℝ) * w f := (div_lt_iff₀ hwf_pos).mp hn
  linarith

end

end OMA.P_mo_129288_c2

theorem OMA.solution : type_of% @OMA.S_mo_129288_c2.main :=
  ⟨OMA.P_mo_129288_c2.part1,
   OMA.P_mo_129288_c2.part2,
   OMA.P_mo_129288_c2.part3,
   OMA.P_mo_129288_c2.part4⟩
