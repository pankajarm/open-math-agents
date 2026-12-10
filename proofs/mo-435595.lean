import OMAStatements.S_mo_435595
import Mathlib

namespace OMA.W217b

open scoped ENNReal

variable {Y : Type}

theorem two_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num

theorem normsq (f : lp (fun _ : Y => ℂ) 2) : ‖f‖ ^ 2 = ∑' y, ‖f y‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) f
  rw [two_toReal] at this
  simpa [Real.rpow_two] using this

theorem summ (f : lp (fun _ : Y => ℂ) 2) : Summable (fun y => ‖f y‖ ^ 2) := by
  have := (lp.memℓp f).summable (by rw [two_toReal]; norm_num)
  rw [two_toReal] at this
  simpa [Real.rpow_two] using this

theorem mem_of_summ (f : Y → ℂ) (h : Summable (fun y => ‖f y‖ ^ 2)) :
    Memℓp f 2 := by
  apply memℓp_gen
  rw [two_toReal]
  simpa [Real.rpow_two] using h

def comp (σ : Y ≃ Y) (f : lp (fun _ : Y => ℂ) 2) : lp (fun _ : Y => ℂ) 2 :=
  ⟨fun y => f (σ y), mem_of_summ _ ((σ.summable_iff (f := fun y => ‖f y‖ ^ 2)).mpr (summ f))⟩

@[simp] theorem comp_apply (σ : Y ≃ Y) (f : lp (fun _ : Y => ℂ) 2) (y : Y) :
    comp σ f y = f (σ y) := rfl

theorem comp_norm (σ : Y ≃ Y) (f : lp (fun _ : Y => ℂ) 2) : ‖comp σ f‖ = ‖f‖ := by
  have h1 := normsq (comp σ f)
  have h2 := normsq f
  simp only [comp_apply] at h1
  rw [σ.tsum_eq (fun y => ‖f y‖ ^ 2)] at h1
  rw [← h2] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

noncomputable def compL (σ : Y ≃ Y) : lp (fun _ : Y => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Y => ℂ) 2 where
  toFun := comp σ
  invFun := comp σ.symm
  map_add' f g := by ext y; simp
  map_smul' c f := by ext y; simp
  left_inv f := by ext y; simp
  right_inv f := by ext y; simp
  norm_map' f := comp_norm σ f

@[simp] theorem compL_apply (σ : Y ≃ Y) (f : lp (fun _ : Y => ℂ) 2) (y : Y) :
    compL σ f y = f (σ y) := rfl

section grp

variable {G : Type} [Group G] (H : Subgroup G) (φ : H → ℤ)

open Classical in
noncomputable def Φ (g : G) : ℤ := if h : g ∈ H then φ ⟨g, h⟩ else 0

theorem Φ_mul (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) {x y : G} (hx : x ∈ H) (hy : y ∈ H) :
    Φ H φ (x * y) = Φ H φ x + Φ H φ y := by
  unfold Φ
  rw [dif_pos (H.mul_mem hx hy), dif_pos hx, dif_pos hy]
  exact hφ ⟨x, hx⟩ ⟨y, hy⟩

theorem Φ_one (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) : Φ H φ 1 = 0 := by
  have := Φ_mul H φ hφ H.one_mem H.one_mem
  simp only [mul_one] at this
  linarith


theorem coc_mem (g : G) (q : G ⧸ H) : ((g • q).out)⁻¹ * g * q.out ∈ H := by
  have h1 : ((((g • q).out : G)) : G ⧸ H) = ((g * q.out : G) : G ⧸ H) := by
    rw [QuotientGroup.out_eq']
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  rw [mul_assoc]
  exact QuotientGroup.eq.mp h1

noncomputable def coc (g : G) (q : G ⧸ H) : ℤ := Φ H φ (((g • q).out)⁻¹ * g * q.out)

noncomputable def T (g : G) (y : (G ⧸ H) × ℤ) : (G ⧸ H) × ℤ := (g • y.1, y.2 + coc H φ g y.1)

theorem T_one (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) (y : (G ⧸ H) × ℤ) : T H φ 1 y = y := by
  unfold T coc
  simp [Φ_one H φ hφ]

theorem T_mul (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) (a b : G) (y : (G ⧸ H) × ℤ) :
    T H φ (a * b) y = T H φ a (T H φ b y) := by
  unfold T coc
  simp only [mul_smul]
  have := Φ_mul H φ hφ (coc_mem H a (b • y.1)) (coc_mem H b y.1)
  have e : ((a • b • y.1).out)⁻¹ * (a * b) * y.1.out =
      ((a • b • y.1).out)⁻¹ * a * (b • y.1).out * (((b • y.1).out)⁻¹ * b * y.1.out) := by group
  rw [e, this]
  ext <;> simp <;> ring

noncomputable def σ (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) (g : G) : (G ⧸ H) × ℤ ≃ (G ⧸ H) × ℤ where
  toFun := T H φ g
  invFun := T H φ g⁻¹
  left_inv y := by rw [← T_mul H φ hφ, inv_mul_cancel, T_one H φ hφ]
  right_inv y := by rw [← T_mul H φ hφ, mul_inv_cancel, T_one H φ hφ]

noncomputable def rep (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) (g : G) :
    lp (fun _ : (G ⧸ H) × ℤ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : (G ⧸ H) × ℤ => ℂ) 2 :=
  compL (σ H φ hφ g⁻¹)

theorem rep_apply (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) (g : G)
    (f : lp (fun _ : (G ⧸ H) × ℤ => ℂ) 2) (y : (G ⧸ H) × ℤ) :
    rep H φ hφ g f y = f (T H φ g⁻¹ y) := rfl

/-- the open set acting trivially -/
def U : Set G := {n | ∀ q : G ⧸ H, ∃ h : (q.out)⁻¹ * n * q.out ∈ H, φ ⟨_, h⟩ = 0}

theorem T_U (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) {n : G} (hn : n ∈ U H φ)
    (y : (G ⧸ H) × ℤ) : T H φ n y = y := by
  obtain ⟨h, h0⟩ := hn y.1
  have hq : n • y.1 = y.1 := by
    have : ((y.1.out : G) : G ⧸ H) = ((n * y.1.out : G) : G ⧸ H) := by
      apply QuotientGroup.eq.mpr
      rw [← mul_assoc]; exact h
    rw [QuotientGroup.out_eq'] at this
    conv_lhs => rw [← QuotientGroup.out_eq' y.1]
    exact this.symm
  unfold T coc
  rw [hq]
  unfold Φ
  rw [dif_pos h, h0]
  simp

theorem T_U' (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) {n : G} (hn : n ∈ U H φ)
    (g : G) (y : (G ⧸ H) × ℤ) : T H φ (g * n)⁻¹ y = T H φ g⁻¹ y := by
  rw [mul_inv_rev, T_mul H φ hφ]
  have : T H φ n⁻¹ (T H φ g⁻¹ y) = T H φ n⁻¹ (T H φ n (T H φ g⁻¹ y)) := by rw [T_U H φ hφ hn]
  rw [this, ← T_mul H φ hφ, inv_mul_cancel, T_one H φ hφ]

theorem rep_U (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) {n : G} (hn : n ∈ U H φ) (g : G) :
    rep H φ hφ (g * n) = rep H φ hφ g := by
  ext f y
  rw [rep_apply, rep_apply, T_U' H φ hφ hn]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem U_open (hH : IsOpen (H : Set G)) (hc : Continuous φ) [Finite (G ⧸ H)] :
    IsOpen (U H φ) := by
  let W : Set G := Subtype.val '' (φ ⁻¹' {0})
  have hW : IsOpen W := hH.isOpenMap_subtype_val _ (hc.isOpen_preimage _ (isOpen_discrete _))
  have : U H φ = ⋂ q : G ⧸ H, (fun n => (q.out)⁻¹ * n * q.out) ⁻¹' W := by
    ext n
    simp only [U, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, W, Set.mem_image,
      Set.mem_singleton_iff]
    constructor
    · intro h q
      obtain ⟨h1, h2⟩ := h q
      exact ⟨⟨_, h1⟩, h2, rfl⟩
    · intro h q
      obtain ⟨⟨x, hx⟩, h2, h3⟩ := h q
      simp only at h3
      subst h3
      exact ⟨hx, h2⟩
  rw [this]
  apply isOpen_iInter_of_finite
  intro q
  exact hW.preimage (by fun_prop)

theorem one_mem_U (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) : (1 : G) ∈ U H φ := by
  intro q
  refine ⟨by simp, ?_⟩
  have := Φ_one H φ hφ
  unfold Φ at this
  simp only [mul_one, inv_mul_cancel] at *
  rw [dif_pos H.one_mem] at this
  exact this

theorem rep_cont (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) (hH : IsOpen (H : Set G))
    (hc : Continuous φ) [Finite (G ⧸ H)] (v : lp (fun _ : (G ⧸ H) × ℤ => ℂ) 2) :
    Continuous (fun g : G => rep H φ hφ g v) := by
  rw [continuous_iff_continuousAt]
  intro g0
  have hO : IsOpen {g : G | g0⁻¹ * g ∈ U H φ} :=
    (U_open H φ hH hc).preimage (by fun_prop)
  have hmem : g0 ∈ {g : G | g0⁻¹ * g ∈ U H φ} := by
    simp only [Set.mem_setOf_eq, inv_mul_cancel]; exact one_mem_U H φ hφ
  apply (continuousAt_const (y := rep H φ hφ g0 v)).congr
  filter_upwards [hO.mem_nhds hmem] with g hg
  have := rep_U H φ hφ hg g0
  rw [mul_inv_cancel_left] at this
  rw [this]

theorem no_inv (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) (hs : Function.Surjective φ)
    (v : lp (fun _ : (G ⧸ H) × ℤ => ℂ) 2) (hv : ∀ g, rep H φ hφ g v = v) : v = 0 := by
  have hT : ∀ g y, v (T H φ g y) = v y := by
    intro g y
    have := congrArg (fun f : lp (fun _ : (G ⧸ H) × ℤ => ℂ) 2 => f y) (hv g⁻¹)
    simpa [rep_apply] using this
  let q0 : G ⧸ H := ((1 : G) : G ⧸ H)
  have hconst : ∀ y, v y = v (q0, 0) := by
    rintro ⟨q, m⟩
    obtain ⟨⟨e, he⟩, hem⟩ := hs m
    let g : G := q.out * e * (q0.out)⁻¹
    have hg : g • q0 = q := by
      have h1 : g • q0 = ((g * q0.out : G) : G ⧸ H) := by
        conv_lhs => rw [← QuotientGroup.out_eq' q0]
        rfl
      rw [h1]
      have : g * q0.out = q.out * e := by simp [g]
      rw [this]
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      apply QuotientGroup.eq.mpr
      simpa using H.inv_mem he
    have hy : T H φ g (q0, 0) = (q, m) := by
      unfold T coc
      simp only
      rw [hg]
      have : (q.out)⁻¹ * g * q0.out = e := by simp [g, mul_assoc]
      rw [this]
      unfold Φ
      rw [dif_pos he, hem]
      simp
    rw [← hy, hT]
  have hsum := summ v
  have : ‖v (q0, 0)‖ ^ 2 = 0 := by
    have h2 : Summable (fun _ : (G ⧸ H) × ℤ => ‖v (q0, 0)‖ ^ 2) := by
      convert hsum using 2 with y; rw [hconst y]
    have := h2.tendsto_cofinite_zero
    exact tendsto_nhds_unique tendsto_const_nhds this
  have h0 : v (q0, 0) = 0 := by simpa using this
  ext y
  rw [hconst y, h0]; rfl

theorem fol (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) [Fintype (G ⧸ H)]
    (C M : ℕ) (g : G) (hC : ∀ q, |coc H φ g⁻¹ q| ≤ C) (w : lp (fun _ : (G ⧸ H) × ℤ => ℂ) 2)
    (hw : ∀ y, w y = if 0 ≤ y.2 ∧ y.2 < M then 1 else 0) :
    ‖rep H φ hφ g w - w‖ ^ 2 ≤ Fintype.card (G ⧸ H) * (4 * C) := by
  classical
  let A : Finset ℤ := Finset.Ico (-(C:ℤ)) C ∪ Finset.Ico ((M:ℤ) - C) (M + C)
  let S : Finset ((G ⧸ H) × ℤ) := Finset.univ ×ˢ A
  have hpt : ∀ y, ‖(rep H φ hφ g w - w) y‖ ^ 2 ≤ if y ∈ S then 1 else 0 := by
    rintro ⟨q, m⟩
    have hT : T H φ g⁻¹ (q, m) = (g⁻¹ • q, m + coc H φ g⁻¹ q) := rfl
    rw [lp.coeFn_sub, Pi.sub_apply, rep_apply, hT, hw, hw]
    have hcq := hC q
    rw [abs_le] at hcq
    simp only [S, A, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_Ico]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  have hS : Summable (fun y : (G ⧸ H) × ℤ => if y ∈ S then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := S) (by intro b hb; simp [hb])
  rw [normsq]
  calc ∑' y, ‖(rep H φ hφ g w - w) y‖ ^ 2 ≤ ∑' y : (G ⧸ H) × ℤ, if y ∈ S then (1:ℝ) else 0 :=
        Summable.tsum_le_tsum hpt (summ _) hS
    _ = S.card := by
        rw [tsum_eq_sum (s := S) (by intro b hb; simp [hb])]
        simp
    _ ≤ Fintype.card (G ⧸ H) * (4 * C) := by
        have h1 : S.card = Fintype.card (G ⧸ H) * A.card := by simp [S]
        have h2 : A.card ≤ 4 * C := by
          refine (Finset.card_union_le _ _).trans ?_
          simp only [Int.card_Ico]
          omega
        rw [h1]
        exact_mod_cast Nat.mul_le_mul_left _ h2

theorem almost (hφ : ∀ a b : H, φ (a * b) = φ a + φ b) (hH : IsOpen (H : Set G))
    (hc : Continuous φ) [Fintype (G ⧸ H)] (K : Set G) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : lp (fun _ : (G ⧸ H) × ℤ => ℂ) 2, ‖v‖ = 1 ∧
      ∀ g ∈ K, ‖rep H φ hφ g v - v‖ < ε := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : K => {g : G | (i : G)⁻¹ * g ∈ U H φ})
    (fun i => (U_open H φ hH hc).preimage (by fun_prop))
    (by
      intro g hg
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      exact ⟨⟨g, hg⟩, by simpa using one_mem_U H φ hφ⟩)
  let C : ℕ := ∑ i ∈ t, ∑ q : G ⧸ H, (coc H φ ((i : G))⁻¹ q).natAbs
  have hC : ∀ i ∈ t, ∀ q, |coc H φ ((i : G))⁻¹ q| ≤ C := by
    intro i hi q
    have h1 : (coc H φ ((i : G))⁻¹ q).natAbs ≤ ∑ q : G ⧸ H, (coc H φ ((i : G))⁻¹ q).natAbs :=
      Finset.single_le_sum (f := fun q => (coc H φ ((i : G))⁻¹ q).natAbs) (by intros; omega)
        (Finset.mem_univ q)
    have h2 := Finset.single_le_sum (f := fun i : K => ∑ q : G ⧸ H, (coc H φ ((i : G))⁻¹ q).natAbs)
      (by intros; omega) hi
    have h3 : (coc H φ ((i : G))⁻¹ q).natAbs ≤ C := h1.trans h2
    rw [Int.abs_eq_natAbs]; exact_mod_cast h3
  obtain ⟨M, hM⟩ := exists_nat_gt ((Fintype.card (G ⧸ H) * (4 * C) : ℝ) / ε ^ 2)
  have hε2 : 0 < ε ^ 2 := by positivity
  have hM' : (Fintype.card (G ⧸ H) * (4 * C) : ℝ) < ε ^ 2 * M := by
    rw [div_lt_iff₀ hε2] at hM; linarith
  have hMpos : (0 : ℝ) < M := by
    have : (0 : ℝ) ≤ (Fintype.card (G ⧸ H) * (4 * C) : ℝ) / ε ^ 2 := by positivity
    linarith
  let wf : (G ⧸ H) × ℤ → ℂ := fun y => if 0 ≤ y.2 ∧ y.2 < M then 1 else 0
  let S0 : Finset ((G ⧸ H) × ℤ) := Finset.univ ×ˢ Finset.Ico 0 (M : ℤ)
  have hwS : Summable (fun y => ‖wf y‖ ^ 2) := by
    apply summable_of_ne_finset_zero (s := S0)
    intro b hb
    simp only [S0, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Ico] at hb
    simp [wf, hb]
  let w : lp (fun _ : (G ⧸ H) × ℤ => ℂ) 2 := ⟨wf, mem_of_summ wf hwS⟩
  have hw : ∀ y, w y = if 0 ≤ y.2 ∧ y.2 < M then 1 else 0 := fun y => rfl
  have q0 : G ⧸ H := ((1 : G) : G ⧸ H)
  have hwM : (M : ℝ) ≤ ‖w‖ ^ 2 := by
    rw [normsq]
    have := Summable.sum_le_tsum ({q0} ×ˢ Finset.Ico 0 (M : ℤ)) (fun _ _ => by positivity) hwS
    refine le_trans ?_ this
    rw [Finset.sum_product, Finset.sum_singleton]
    have : ∀ m ∈ Finset.Ico 0 (M : ℤ), ‖wf (q0, m)‖ ^ 2 = 1 := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      simp [wf, hm]
    rw [Finset.sum_congr rfl this]
    simp
  have hwpos : 0 < ‖w‖ := by
    have : 0 < ‖w‖ ^ 2 := lt_of_lt_of_le hMpos hwM
    by_contra h
    have : ‖w‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    simp_all
  refine ⟨((‖w‖ : ℂ))⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hwpos.ne']
  · intro g hg
    obtain ⟨i, hi, hgi⟩ : ∃ i ∈ t, (i : G)⁻¹ * g ∈ U H φ := by
      have := ht hg
      simp only [Set.mem_iUnion, Set.mem_setOf_eq] at this
      obtain ⟨i, hi, h⟩ := this
      exact ⟨i, hi, h⟩
    have hge : rep H φ hφ g = rep H φ hφ (i : G) := by
      have := rep_U H φ hφ hgi (i : G)
      rwa [mul_inv_cancel_left] at this
    rw [hge, map_smul, ← smul_sub, norm_smul, norm_inv, Complex.norm_real, norm_norm]
    have hf := fol H φ hφ C M (i : G) (hC i hi) w hw
    have h4 : ‖rep H φ hφ (i : G) w - w‖ ^ 2 < (ε * ‖w‖) ^ 2 := by
      rw [mul_pow]
      calc _ ≤ _ := hf
        _ < ε ^ 2 * M := hM'
        _ ≤ ε ^ 2 * ‖w‖ ^ 2 := by gcongr
    have h5 : ‖rep H φ hφ (i : G) w - w‖ < ε * ‖w‖ :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) h4
    rw [inv_mul_lt_iff₀ hwpos]
    linarith

end grp

end OMA.W217b

open OMA.S_mo_435595 in
theorem OMA.solution : type_of% @OMA.S_mo_435595.main := by
  intro G _ _ _ _ hT
  rintro ⟨H, hfin, hcl, φ, hφ, hc, hs⟩
  have hH : IsOpen (H : Set G) := H.isOpen_of_isClosed_of_finiteIndex hcl
  have : Finite (G ⧸ H) := inferInstance
  have := Fintype.ofFinite (G ⧸ H)
  let π : OMA.S_mo_435595.UnitaryRep G (lp (fun _ : (G ⧸ H) × ℤ => ℂ) 2) :=
    { toFun := OMA.W217b.rep H φ hφ
      map_one' := by
        intro v; ext y; rw [OMA.W217b.rep_apply, inv_one, OMA.W217b.T_one H φ hφ]
      map_mul' := by
        intro a b v; ext y
        rw [OMA.W217b.rep_apply, OMA.W217b.rep_apply, OMA.W217b.rep_apply, mul_inv_rev,
          OMA.W217b.T_mul H φ hφ]
      continuous_apply := fun v => OMA.W217b.rep_cont H φ hφ hH hc v }
  obtain ⟨v, hv0, hv⟩ := hT _ π (fun K hK ε hε => OMA.W217b.almost H φ hφ hH hc K hK ε hε)
  exact hv0 (OMA.W217b.no_inv H φ hφ hs v hv)

