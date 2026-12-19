import OMAStatements.S_mo_326012
import Mathlib

namespace OMA.W3016

open Module OMA.S_mo_326012

universe u

section basics

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {β : LinearMap.BilinForm ℝ V}

omit [FiniteDimensional ℝ V] in
theorem skew (hβa : ∀ x, β x x = 0) (x y : V) : β x y = -β y x := by
  have h := hβa (x + y)
  simp only [map_add, LinearMap.add_apply, hβa x, hβa y] at h
  linarith

omit [FiniteDimensional ℝ V] in
theorem nondegB (hβa : ∀ x, β x x = 0) (hβn : ∀ x, (∀ y, β x y = 0) → x = 0) :
    β.Nondegenerate := by
  refine ⟨hβn, fun y hy => hβn y (fun x => ?_)⟩
  rw [skew hβa, hy x, neg_zero]

theorem lag_perp (hβa : ∀ x, β x x = 0) (hβn : ∀ x, (∀ y, β x y = 0) → x = 0)
    {L : Submodule ℝ V} (hL : IsLagrangian β L) {y : V} (hy : ∀ x ∈ L, β x y = 0) : y ∈ L := by
  have hfin := LinearMap.BilinForm.finrank_orthogonal (nondegB hβa hβn) L
  have hle : L ≤ β.orthogonal L := fun x hx =>
    LinearMap.BilinForm.mem_orthogonal_iff.2 fun z hz => hL.1 z hz x hx
  have heq : L = β.orthogonal L := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [hfin]; have := hL.2; omega)
  rw [heq]
  exact LinearMap.BilinForm.mem_orthogonal_iff.2 fun z hz => hy z hz

end basics

-- parity

section parity

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {β : LinearMap.BilinForm ℝ V}

variable (β) in
noncomputable def chartForm (W L0 L1 : Submodule ℝ V) (h1 : IsCompl L1 W) :
    QuadraticForm ℝ L0 :=
  LinearMap.BilinMap.toQuadraticMap
    (β.compl₁₂ (L1.projection W h1 ∘ₗ L0.subtype) L0.subtype)

omit [FiniteDimensional ℝ V] in
theorem chartForm_apply (W L0 L1 : Submodule ℝ V) (h1 : IsCompl L1 W) (x : L0) :
    chartForm β W L0 L1 h1 x = β (L1.projection W h1 x) x := rfl

omit [FiniteDimensional ℝ V] in
theorem proj_sub_mem {W L1 : Submodule ℝ V} (h1 : IsCompl L1 W) (x : V) :
    L1.projection W h1 x - x ∈ W := by
  have h : L1.projection W h1 (x - L1.projection W h1 x) = 0 := by
    rw [map_sub, Submodule.projection_apply_of_mem_left h1 (Submodule.projection_apply_mem h1 x),
      sub_self]
  have := (Submodule.projection_apply_eq_zero_iff h1).1 h
  rw [← neg_sub]
  exact W.neg_mem this

omit [FiniteDimensional ℝ V] in
theorem proj_unique {W L1 : Submodule ℝ V} (h1 : IsCompl L1 W) {x y : V} (hy : y ∈ L1)
    (hyx : y - x ∈ W) : y = L1.projection W h1 x := by
  have hm : y - L1.projection W h1 x ∈ W := by
    have := W.sub_mem hyx (proj_sub_mem h1 x)
    rwa [sub_sub_sub_cancel_right] at this
  have hm2 : y - L1.projection W h1 x ∈ L1 := L1.sub_mem hy (Submodule.projection_apply_mem h1 x)
  have : y - L1.projection W h1 x = 0 := by
    have := h1.disjoint
    rw [Submodule.disjoint_def] at this
    exact this _ hm2 hm
  exact sub_eq_zero.1 this

omit [FiniteDimensional ℝ V] in
theorem chart_pos_iff {W L1 : Submodule ℝ V} (h1 : IsCompl L1 W) (x : V) :
    (∀ y ∈ L1, y - x ∈ W → 0 < β y x) ↔ 0 < β (L1.projection W h1 x) x := by
  constructor
  · intro h; exact h _ (Submodule.projection_apply_mem h1 x) (proj_sub_mem h1 x)
  · intro h y hy hyx; rw [proj_unique h1 hy hyx]; exact h

omit [FiniteDimensional ℝ V] in
theorem chart_neg_iff {W L1 : Submodule ℝ V} (h1 : IsCompl L1 W) (x : V) :
    (∀ y ∈ L1, y - x ∈ W → β y x < 0) ↔ β (L1.projection W h1 x) x < 0 := by
  constructor
  · intro h; exact h _ (Submodule.projection_apply_mem h1 x) (proj_sub_mem h1 x)
  · intro h y hy hyx; rw [proj_unique h1 hy hyx]; exact h

omit [FiniteDimensional ℝ V] in
theorem finrank_map_sub {L0 : Submodule ℝ V} (S : Submodule ℝ L0) :
    finrank ℝ (S.map L0.subtype) = finrank ℝ S :=
  (Submodule.equivMapOfInjective L0.subtype L0.injective_subtype S).finrank_eq.symm

omit [FiniteDimensional ℝ V] in
theorem finrank_comap_sub {L0 S : Submodule ℝ V} (h : S ≤ L0) :
    finrank ℝ (S.comap L0.subtype) = finrank ℝ S :=
  (Submodule.comapSubtypeEquivOfLe h).finrank_eq

theorem posIndex_eq {W L0 L1 : Submodule ℝ V} (h1 : IsCompl L1 W) :
    chartPosIndex β W L0 L1 = sigPos (chartForm β W L0 L1 h1) := by
  have hG := sigPos_isGreatest (chartForm β W L0 L1 h1)
  unfold chartPosIndex
  rw [← hG.csSup_eq]
  congr 1
  ext d
  constructor
  · rintro ⟨S, hS, rfl, hpos⟩
    refine ⟨S.comap L0.subtype, finrank_comap_sub hS, fun x hx => ?_⟩
    have hx' : (x : L0) ≠ 0 := fun h => hx (Subtype.ext h)
    have hx'' : ((x : L0) : V) ≠ 0 := fun h => hx' (Subtype.ext h)
    have := (chart_pos_iff (β := β) h1 _).1 (hpos _ x.2 hx'')
    exact this
  · rintro ⟨S, rfl, hpos⟩
    refine ⟨S.map L0.subtype, Submodule.map_subtype_le _ _, finrank_map_sub S, ?_⟩
    rintro x ⟨z, hz, rfl⟩ hx
    refine (chart_pos_iff (β := β) h1 _).2 ?_
    have hz' : (⟨z, hz⟩ : S) ≠ 0 := fun h => hx (by
      have := congrArg (fun w : S => ((w : L0) : V)) h; simpa using this)
    exact hpos ⟨z, hz⟩ hz'

theorem negIndex_eq {W L0 L1 : Submodule ℝ V} (h1 : IsCompl L1 W) :
    chartNegIndex β W L0 L1 = sigNeg (chartForm β W L0 L1 h1) := by
  have hG := sigNeg_isGreatest (chartForm β W L0 L1 h1)
  unfold chartNegIndex
  rw [← hG.csSup_eq]
  congr 1
  ext d
  constructor
  · rintro ⟨S, hS, rfl, hneg⟩
    refine ⟨S.comap L0.subtype, finrank_comap_sub hS, fun x hx => ?_⟩
    have hx' : (x : L0) ≠ 0 := fun h => hx (Subtype.ext h)
    have hx'' : ((x : L0) : V) ≠ 0 := fun h => hx' (Subtype.ext h)
    have := (chart_neg_iff (β := β) h1 _).1 (hneg _ x.2 hx'')
    show 0 < -(chartForm β W L0 L1 h1 x)
    rw [chartForm_apply]
    simp only [Submodule.subtype_apply] at this
    linarith
  · rintro ⟨S, rfl, hneg⟩
    refine ⟨S.map L0.subtype, Submodule.map_subtype_le _ _, finrank_map_sub S, ?_⟩
    rintro x ⟨z, hz, rfl⟩ hx
    refine (chart_neg_iff (β := β) h1 _).2 ?_
    have hz' : (⟨z, hz⟩ : S) ≠ 0 := fun h => hx (by
      have := congrArg (fun w : S => ((w : L0) : V)) h; simpa using this)
    have := hneg ⟨z, hz⟩ hz'
    have e : (QuadraticMap.restrict (-chartForm β W L0 L1 h1) S) ⟨z, hz⟩ =
      -β (L1.projection W h1 z) z := rfl
    rw [e] at this
    simp only [Submodule.subtype_apply]
    linarith


omit [FiniteDimensional ℝ V] in
theorem form_symm (hβa : ∀ x, β x x = 0) {W L0 L1 : Submodule ℝ V} (h1 : IsCompl L1 W)
    (hW : IsLagrangian β W) (hL0 : IsLagrangian β L0) (hL1 : IsLagrangian β L1)
    {x x' : V} (hx : x ∈ L0) (hx' : x' ∈ L0) :
    β (L1.projection W h1 x) x' = β (L1.projection W h1 x') x := by
  have h0 : β x x' = 0 := hL0.1 x hx x' hx'
  have hww := hW.1 _ (proj_sub_mem h1 x) _ (proj_sub_mem h1 x')
  have h11 := hL1.1 _ (Submodule.projection_apply_mem h1 x) _ (Submodule.projection_apply_mem h1 x')
  have hsk := skew hβa x (L1.projection W h1 x')
  simp only [map_sub, LinearMap.sub_apply] at hww
  linarith

theorem radical_iff (hβa : ∀ x, β x x = 0) (hβn : ∀ x, (∀ y, β x y = 0) → x = 0)
    {W L0 L1 : Submodule ℝ V} (h0 : IsCompl W L0) (h1 : IsCompl L1 W)
    (hW : IsLagrangian β W) (hL0 : IsLagrangian β L0) (hL1 : IsLagrangian β L1) (x : L0) :
    x ∈ (chartForm β W L0 L1 h1).radical ↔ (x : V) ∈ L1 := by
  rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker]
  have key : (QuadraticMap.polarBilin (chartForm β W L0 L1 h1)) x = 0 ↔
      ∀ y ∈ L0, β (L1.projection W h1 x) y = 0 := by
    rw [LinearMap.ext_iff]
    constructor
    · intro h y hy
      have := h ⟨y, hy⟩
      rw [QuadraticMap.polarBilin_apply_apply, chartForm, LinearMap.BilinMap.polar_toQuadraticMap,
        LinearMap.zero_apply] at this
      simp only [LinearMap.compl₁₂_apply, LinearMap.coe_comp, Function.comp_apply,
        Submodule.subtype_apply] at this
      rw [form_symm hβa h1 hW hL0 hL1 hy x.2] at this
      linarith
    · intro h y
      rw [QuadraticMap.polarBilin_apply_apply, chartForm, LinearMap.BilinMap.polar_toQuadraticMap,
        LinearMap.zero_apply]
      simp only [LinearMap.compl₁₂_apply, LinearMap.coe_comp, Function.comp_apply,
        Submodule.subtype_apply]
      rw [form_symm hβa h1 hW hL0 hL1 y.2 x.2, h y y.2, add_zero]
  rw [key]
  constructor
  · intro h
    have hP : L1.projection W h1 x ∈ L0 := by
      apply lag_perp hβa hβn hL0
      intro z hz
      rw [skew hβa, h z hz, neg_zero]
    have hm : L1.projection W h1 x - x ∈ L0 := L0.sub_mem hP x.2
    have hw := proj_sub_mem h1 (x : V)
    have hz : L1.projection W h1 x - x = 0 := by
      have := h0.disjoint
      rw [Submodule.disjoint_def] at this
      exact this _ hw hm
    rw [← sub_eq_zero.1 hz]
    exact Submodule.projection_apply_mem h1 _
  · intro h y hy
    rw [Submodule.projection_apply_of_mem_left h1 h]
    exact hL0.1 _ x.2 _ hy

theorem finrank_radical (hβa : ∀ x, β x x = 0) (hβn : ∀ x, (∀ y, β x y = 0) → x = 0)
    {W L0 L1 : Submodule ℝ V} (h0 : IsCompl W L0) (h1 : IsCompl L1 W)
    (hW : IsLagrangian β W) (hL0 : IsLagrangian β L0) (hL1 : IsLagrangian β L1) :
    finrank ℝ (chartForm β W L0 L1 h1).radical = finrank ℝ (L0 ⊓ L1 : Submodule ℝ V) := by
  have e : (chartForm β W L0 L1 h1).radical = (L0 ⊓ L1).comap L0.subtype := by
    ext x
    rw [radical_iff hβa hβn h0 h1 hW hL0 hL1, Submodule.mem_comap, Submodule.mem_inf]
    simp
  rw [e, finrank_comap_sub inf_le_left]

theorem index_sum {n : ℕ} (hV : finrank ℝ V = 2 * n) (hβa : ∀ x, β x x = 0)
    (hβn : ∀ x, (∀ y, β x y = 0) → x = 0)
    {W L0 L1 : Submodule ℝ V} (hW : IsLagrangian β W) (hL0 : IsLagrangian β L0)
    (hL1 : IsLagrangian β L1) (h0 : IsCompl W L0) (h1 : IsCompl W L1) :
    chartPosIndex β W L0 L1 + chartNegIndex β W L0 L1 +
      finrank ℝ (L0 ⊓ L1 : Submodule ℝ V) = n := by
  rw [posIndex_eq h1.symm, negIndex_eq h1.symm,
    ← finrank_radical hβa hβn h0 h1.symm hW hL0 hL1,
    QuadraticForm.sigPos_add_sigNeg_add_radical]
  have := hL0.2; omega


theorem sig_eq {n : ℕ} (hV : finrank ℝ V = 2 * n) (hβa : ∀ x, β x x = 0)
    (hβn : ∀ x, (∀ y, β x y = 0) → x = 0)
    {W L0 L1 : Submodule ℝ V} (hW : IsLagrangian β W) (hL0 : IsLagrangian β L0)
    (hL1 : IsLagrangian β L1) (h0 : IsCompl W L0) (h1 : IsCompl W L1) :
    (chartSignature β W L0 L1 : ℝ) = (n : ℝ) - (finrank ℝ (L0 ⊓ L1 : Submodule ℝ V) : ℝ) -
      2 * (chartNegIndex β W L0 L1 : ℝ) := by
  have h := index_sum hV hβa hβn hW hL0 hL1 h0 h1
  have hR : ((chartPosIndex β W L0 L1 : ℕ) : ℝ) + (chartNegIndex β W L0 L1 : ℝ) +
      (finrank ℝ (L0 ⊓ L1 : Submodule ℝ V) : ℝ) = (n : ℝ) := by exact_mod_cast h
  unfold chartSignature
  push_cast
  linarith

theorem parity {n : ℕ} (hV : finrank ℝ V = 2 * n) (hβa : ∀ x, β x x = 0)
    (hβn : ∀ x, (∀ y, β x y = 0) → x = 0) {lam₀ lam₁ : unitInterval → Submodule ℝ V}
    (hp0 : IsLagrangianPath β lam₀) (hp1 : IsLagrangianPath β lam₁)
    (h00 : lam₀ 0 = lam₁ 0) (h11 : IsCompl (lam₀ 1) (lam₁ 1))
    (D : ChartSubdivision V) (hD : IsChartSubdivision β lam₀ lam₁ D) :
    ∃ k : ℤ, (n : ℝ) / 2 - chartMaslov β lam₀ lam₁ D = k := by
  obtain ⟨ht0, htN, hj⟩ := hD
  set d : ℕ → ℝ := fun j => (finrank ℝ (lam₀ (D.t j) ⊓ lam₁ (D.t j) : Submodule ℝ V) : ℝ)
    with hd
  set m : ℕ → ℕ → ℤ := fun j i => (chartNegIndex β (D.W j) (lam₀ (D.t i)) (lam₁ (D.t i)) : ℤ)
    with hm
  have hterm : ∀ j ∈ Finset.range D.N,
      ((chartSignature β (D.W j) (lam₀ (D.t (j + 1))) (lam₁ (D.t (j + 1))) : ℝ) -
        chartSignature β (D.W j) (lam₀ (D.t j)) (lam₁ (D.t j))) / 2 =
      (d j - d (j + 1)) / 2 - (((m j (j + 1) - m j j : ℤ)) : ℝ) := by
    intro j hjN
    rw [Finset.mem_range] at hjN
    obtain ⟨hle, hWL, htr⟩ := hj j hjN
    have hA := htr (D.t j) le_rfl hle
    have hB := htr (D.t (j + 1)) hle le_rfl
    rw [sig_eq hV hβa hβn hWL (hp0.1 _) (hp1.1 _) hA.1 hA.2,
      sig_eq hV hβa hβn hWL (hp0.1 _) (hp1.1 _) hB.1 hB.2]
    simp only [hd, hm]
    push_cast
    ring
  refine ⟨∑ j ∈ Finset.range D.N, (m j (j + 1) - m j j), ?_⟩
  unfold chartMaslov
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_range_sub' d D.N]
  have hd0 : d 0 = n := by
    show (finrank ℝ (lam₀ (D.t 0) ⊓ lam₁ (D.t 0) : Submodule ℝ V) : ℝ) = n
    rw [ht0, h00, inf_idem]
    have := (hp1.1 0).2
    rw [hV] at this
    exact_mod_cast (by omega : finrank ℝ (lam₁ 0) = n)
  have hdN : d D.N = 0 := by
    show (finrank ℝ (lam₀ (D.t D.N) ⊓ lam₁ (D.t D.N) : Submodule ℝ V) : ℝ) = 0
    rw [htN, h11.inf_eq_bot, finrank_bot]
    simp
  rw [hd0, hdN]
  push_cast
  ring

end parity


section existence

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {β : LinearMap.BilinForm ℝ V}

omit [FiniteDimensional ℝ V] in
theorem lag_finrank {n : ℕ} (hV : finrank ℝ V = 2 * n) {L : Submodule ℝ V}
    (hL : IsLagrangian β L) : finrank ℝ L = n := by
  have := hL.2; omega

theorem exists_transverse {n : ℕ} (hV : finrank ℝ V = 2 * n) (hβa : ∀ x, β x x = 0)
    (hβn : ∀ x, (∀ y, β x y = 0) → x = 0) {L0 L1 : Submodule ℝ V}
    (hL0 : IsLagrangian β L0) (hL1 : IsLagrangian β L1) :
    ∃ W : Submodule ℝ V, IsLagrangian β W ∧ IsCompl W L0 ∧ IsCompl W L1 := by
  set C : Submodule ℝ V := L0ᗮ with hCdef
  have hC : IsCompl L0 C := Submodule.isCompl_orthogonal L0
  have hn0 : finrank ℝ L0 = n := lag_finrank hV hL0
  have hfC : finrank ℝ C = n := by
    have := Submodule.finrank_add_finrank_orthogonal L0
    rw [← hCdef] at this
    omega
  set Φ : L0 →ₗ[ℝ] Module.Dual ℝ C := (β.compl₁₂ C.subtype L0.subtype).flip with hΦ
  have hΦapp : ∀ (l : L0) (c : C), Φ l c = β c l := fun l c => rfl
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro l hl
    have h1 : ∀ c : C, β c l = 0 := fun c => by
      rw [← hΦapp, hl, LinearMap.zero_apply]
    have h2 : ∀ v : V, β v l = 0 := by
      intro v
      have hv : v ∈ L0 ⊔ C := by rw [hC.sup_eq_top]; trivial
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hv
      rw [map_add, LinearMap.add_apply, hL0.1 a ha l l.2, h1 ⟨c, hc⟩, add_zero]
    have h3 : (l : V) = 0 := hβn l (fun y => by rw [skew hβa, h2 y, neg_zero])
    exact Subtype.ext h3
  have hrank : finrank ℝ L0 = finrank ℝ (Module.Dual ℝ C) := by
    rw [Subspace.dual_finrank_eq, hn0, hfC]
  have hΦsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hΦinj
  set ΦE : L0 ≃ₗ[ℝ] Module.Dual ℝ C := LinearEquiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩ with hΦE
  set F : ℝ → C →ₗ[ℝ] Module.Dual ℝ C := fun t =>
    (-(1 / 2 : ℝ)) • (β.compl₁₂ C.subtype C.subtype).flip + t • innerₗ C with hF
  have hFapp : ∀ (t : ℝ) (c c' : C), F t c' c = -(1 / 2) * β c c' + t * inner ℝ c' c := by
    intro t c c'
    simp only [hF, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply,
      LinearMap.compl₁₂_apply, Submodule.subtype_apply, innerₗ_apply_apply, smul_eq_mul]
  set T : ℝ → C →ₗ[ℝ] L0 := fun t => ΦE.symm.toLinearMap ∘ₗ F t with hT
  have hTspec : ∀ (t : ℝ) (c c' : C), β c (T t c') = -(1 / 2) * β c c' + t * inner ℝ c' c := by
    intro t c c'
    rw [← hFapp, ← hΦapp]
    congr 1
    show Φ (ΦE.symm (F t c')) = F t c'
    exact ΦE.apply_symm_apply (F t c')
  set G : ℝ → C →ₗ[ℝ] V := fun t => C.subtype + L0.subtype ∘ₗ T t with hG
  have hGapp : ∀ (t : ℝ) (c : C), G t c = (c : V) + (T t c : V) := fun t c => rfl
  have hGinj : ∀ t, Function.Injective (G t) := by
    intro t
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    rw [hGapp] at hc
    have hmem : (c : V) ∈ L0 := by
      rw [eq_neg_of_add_eq_zero_left hc]; exact L0.neg_mem (T t c).2
    have : (c : V) = 0 := by
      have := hC.disjoint
      rw [Submodule.disjoint_def] at this
      exact this _ hmem c.2
    exact Subtype.ext this
  have hinner_symm : ∀ c c' : C, inner ℝ c' c = inner ℝ c c' := fun c c' => real_inner_comm _ _
  have hGG : ∀ (t t' : ℝ) (c c' : C),
      β (G t c) (G t' c') = (t' - t) * inner ℝ c c' := by
    intro t t' c c'
    rw [hGapp, hGapp]
    simp only [map_add, LinearMap.add_apply]
    rw [hL0.1 _ (T t c).2 _ (T t' c').2, hTspec, skew hβa (T t c : V) (c' : V), hTspec,
      skew hβa (c' : V) (c : V), hinner_symm c c']
    ring
  have hiso : ∀ t, IsLagrangian β (LinearMap.range (G t)) := by
    intro t
    refine ⟨?_, ?_⟩
    · rintro x ⟨c, rfl⟩ y ⟨c', rfl⟩
      rw [hGG]; ring
    · rw [LinearMap.finrank_range_of_inj (hGinj t), hfC, hV]
  have htr0 : ∀ t, IsCompl (LinearMap.range (G t)) L0 := by
    intro t
    rw [Submodule.isCompl_iff_disjoint _ _ (by
      rw [LinearMap.finrank_range_of_inj (hGinj t), hfC, hn0, hV]; omega)]
    rw [Submodule.disjoint_def]
    rintro x ⟨c, rfl⟩ hx
    rw [hGapp] at hx ⊢
    have hmem : (c : V) ∈ L0 := by
      have := L0.sub_mem hx (T t c).2
      rwa [add_sub_cancel_right] at this
    have : (c : V) = 0 := by
      have := hC.disjoint
      rw [Submodule.disjoint_def] at this
      exact this _ hmem c.2
    have hc0 : c = 0 := Subtype.ext this
    rw [hc0]; simp
  by_contra hcon
  push Not at hcon
  have hbad : ∀ i : Fin (n + 1), ∃ c : C, c ≠ 0 ∧ G ((i : ℕ) : ℝ) c ∈ L1 := by
    intro i
    have hne : ¬ Disjoint (LinearMap.range (G ((i : ℕ) : ℝ))) L1 := by
      intro hd
      apply hcon (LinearMap.range (G ((i : ℕ) : ℝ))) (hiso _) (htr0 _)
      rw [Submodule.isCompl_iff_disjoint _ _ (by
        rw [LinearMap.finrank_range_of_inj (hGinj _), hfC, lag_finrank hV hL1, hV]; omega)]
      exact hd
    rw [Submodule.disjoint_def] at hne
    push Not at hne
    obtain ⟨x, ⟨c, rfl⟩, hx1, hx0⟩ := hne
    refine ⟨c, fun h => hx0 ?_, hx1⟩
    rw [h, map_zero]
  choose c hc0 hc1 using hbad
  have hind : LinearIndependent ℝ c := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero hc0
    intro i j hij
    have h := hGG ((i : ℕ) : ℝ) ((j : ℕ) : ℝ) (c i) (c j)
    rw [hL1.1 _ (hc1 i) _ (hc1 j)] at h
    have hij' : ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) ≠ 0 := by
      intro h0
      apply hij
      have : ((j : ℕ) : ℝ) = ((i : ℕ) : ℝ) := by linarith
      exact (Fin.ext (by exact_mod_cast this)).symm
    have := mul_eq_zero.1 h.symm
    rcases this with h1 | h1
    · exact absurd h1 hij'
    · exact h1
  have := hind.fintype_card_le_finrank
  rw [Fintype.card_fin, hfC] at this
  omega


open Topology Filter in
theorem disj_eventually {W : Submodule ℝ V} {lam : unitInterval → Submodule ℝ V}
    (hc : Continuous fun t => (lam t).starProjection) {s : unitInterval}
    (hs : Disjoint W (lam s)) : ∀ᶠ s' in 𝓝 s, Disjoint W (lam s') := by
  set K : Set V := (W : Set V) ∩ Metric.sphere 0 1 with hKdef
  have hK : IsCompact K := (isCompact_sphere 0 1).inter_left W.closed_of_finiteDimensional
  have h1 : Continuous (fun p : unitInterval × V => (lam p.1).starProjection p.2) :=
    (hc.comp continuous_fst).clm_apply continuous_snd
  have hF : Continuous (fun p : unitInterval × V => ‖p.2 - (lam p.1).starProjection p.2‖) :=
    (continuous_snd.sub h1).norm
  have hP : ∀ w ∈ K, ∀ᶠ z : unitInterval × V in 𝓝 (s, w),
      0 < ‖z.2 - (lam z.1).starProjection z.2‖ := by
    intro w hw
    have hpos : 0 < ‖w - (lam s).starProjection w‖ := by
      rcases (norm_nonneg (w - (lam s).starProjection w)).lt_or_eq with h | h
      · exact h
      · exfalso
        have h0 : w - (lam s).starProjection w = 0 := norm_eq_zero.1 h.symm
        have hwL : w ∈ lam s :=
          (Submodule.starProjection_eq_self_iff).1 (sub_eq_zero.1 h0).symm
        have hw0 : w = 0 := by
          rw [Submodule.disjoint_def] at hs
          exact hs w hw.1 hwL
        have := hw.2
        rw [hw0, mem_sphere_zero_iff_norm, norm_zero] at this
        exact zero_ne_one this
    exact (hF.tendsto (s, w)).eventually (lt_mem_nhds hpos)
  have hev := hK.eventually_forall_of_forall_eventually
    (P := fun (s' : unitInterval) (w : V) => 0 < ‖w - (lam s').starProjection w‖) hP
  filter_upwards [hev] with s' hs'
  rw [Submodule.disjoint_def]
  intro x hxW hxL
  by_contra hx0
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  set w : V := ‖x‖⁻¹ • x with hw
  have hwK : w ∈ K := ⟨W.smul_mem _ hxW, by
    rw [mem_sphere_zero_iff_norm, hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
  have h2 := hs' w hwK
  have hwL : w ∈ lam s' := (lam s').smul_mem _ hxL
  rw [(Submodule.starProjection_eq_self_iff).2 hwL, sub_self, norm_zero] at h2
  exact lt_irrefl _ h2

theorem exists_subdivision {n : ℕ} (hV : finrank ℝ V = 2 * n) (hβa : ∀ x, β x x = 0)
    (hβn : ∀ x, (∀ y, β x y = 0) → x = 0) {lam₀ lam₁ : unitInterval → Submodule ℝ V}
    (hp0 : IsLagrangianPath β lam₀) (hp1 : IsLagrangianPath β lam₁) :
    ∃ D : ChartSubdivision V, IsChartSubdivision β lam₀ lam₁ D := by
  have hW : ∀ s : unitInterval, ∃ W : Submodule ℝ V,
      IsLagrangian β W ∧ IsCompl W (lam₀ s) ∧ IsCompl W (lam₁ s) :=
    fun s => exists_transverse hV hβa hβn (hp0.1 s) (hp1.1 s)
  choose Wf hWL hW0 hW1 using hW
  set c : unitInterval → Set unitInterval :=
    fun i => {s | Disjoint (Wf i) (lam₀ s) ∧ Disjoint (Wf i) (lam₁ s)} with hc
  have hco : ∀ i, IsOpen (c i) := by
    intro i
    rw [isOpen_iff_mem_nhds]
    intro s hs
    exact (disj_eventually hp0.2 hs.1).and (disj_eventually hp1.2 hs.2)
  have hcov : (Set.univ : Set unitInterval) ⊆ ⋃ i, c i := fun s _ =>
    Set.mem_iUnion.2 ⟨s, (hW0 s).disjoint, (hW1 s).disjoint⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hco hcov
  obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt hδ
  set N : ℕ := N0 + 1 with hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by rw [hN]; positivity
  set t : ℕ → unitInterval := fun j => Set.projIcc (0 : ℝ) 1 zero_le_one ((j : ℝ) / N) with ht
  have hidx : ∀ j, ∃ i, Metric.ball (t j) δ ⊆ c i := fun j => hball (t j) (Set.mem_univ _)
  choose idx hidx using hidx
  have htval : ∀ j, j ≤ N → ((t j : unitInterval) : ℝ) = (j : ℝ) / N := by
    intro j hj
    simp only [ht]
    rw [Set.projIcc_of_mem]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hNpos]
    exact_mod_cast hj
  have hfin : ∀ s : unitInterval, finrank ℝ V ≤
      finrank ℝ (Wf s) + finrank ℝ (lam₀ s) := fun s => by
    rw [lag_finrank hV (hWL s), lag_finrank hV (hp0.1 s), hV]; omega
  refine ⟨⟨N, t, fun j => Wf (idx j)⟩, ?_, ?_, ?_⟩
  · apply Subtype.ext
    show ((t 0 : unitInterval) : ℝ) = 0
    rw [htval 0 (by omega)]; simp
  · apply Subtype.ext
    show ((t N : unitInterval) : ℝ) = 1
    rw [htval N le_rfl]; exact div_self hNpos.ne'
  · intro j hj
    have hj1 : j + 1 ≤ N := hj
    refine ⟨?_, hWL _, fun s hs1 hs2 => ?_⟩
    · show ((t j : unitInterval) : ℝ) ≤ ((t (j + 1) : unitInterval) : ℝ)
      rw [htval j hj.le, htval (j + 1) hj1]
      apply div_le_div_of_nonneg_right _ hNpos.le
      push_cast; linarith
    · have hs1' : ((t j : unitInterval) : ℝ) ≤ (s : ℝ) := hs1
      have hs2' : (s : ℝ) ≤ ((t (j + 1) : unitInterval) : ℝ) := hs2
      rw [htval j hj.le] at hs1'
      rw [htval (j + 1) hj1] at hs2'
      have hsb : s ∈ Metric.ball (t j) δ := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, htval j hj.le]
        have e : ((j + 1 : ℕ) : ℝ) / N = (j : ℝ) / N + 1 / N := by push_cast; ring
        rw [e] at hs2'
        have hlt : 1 / (N : ℝ) < δ := by rw [hN]; push_cast; exact hN0
        rw [abs_lt]; constructor <;> linarith
      have hd := hidx j hsb
      have hl0 := lag_finrank hV (hp0.1 s)
      have hl1 := lag_finrank hV (hp1.1 s)
      have hlw := lag_finrank hV (hWL (idx j))
      refine ⟨?_, ?_⟩
      · rw [Submodule.isCompl_iff_disjoint _ _ (by rw [hlw, hl0, hV]; omega)]; exact hd.1
      · rw [Submodule.isCompl_iff_disjoint _ _ (by rw [hlw, hl1, hV]; omega)]; exact hd.2

end existence

theorem aux326 : ∀ (n : ℕ) (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V], finrank ℝ V = 2 * n →
    ∀ β : LinearMap.BilinForm ℝ V, (∀ x, β x x = 0) → (∀ x, (∀ y, β x y = 0) → x = 0) →
    ∀ lam₀ lam₁ : unitInterval → Submodule ℝ V,
      IsLagrangianPath β lam₀ → IsLagrangianPath β lam₁ →
      lam₀ 0 = lam₁ 0 → IsCompl (lam₀ 1) (lam₁ 1) →
      (∃ D : ChartSubdivision V, IsChartSubdivision β lam₀ lam₁ D) ∧
      ∀ D : ChartSubdivision V, IsChartSubdivision β lam₀ lam₁ D →
        ∃ k : ℤ, (n : ℝ) / 2 - chartMaslov β lam₀ lam₁ D = k := by
  intro n V _ _ _ hV β hβa hβn lam₀ lam₁ hp0 hp1 h00 h11
  exact ⟨exists_subdivision hV hβa hβn hp0 hp1,
    fun D hD => parity hV hβa hβn hp0 hp1 h00 h11 D hD⟩

end OMA.W3016

theorem OMA.solution : type_of% @OMA.S_mo_326012.main := OMA.W3016.aux326
