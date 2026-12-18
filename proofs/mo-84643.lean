import OMAStatements.S_mo_84643
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Center

open OMA.S_mo_84643 in
theorem W44_killing_iff {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : DenselyDefinedOp H) : IsFSKillingGenerator A ↔ IsSymmetricOp A := by
  constructor
  · intro h u v
    have h1 := h u v
    have h2 := h u (Complex.I • v)
    simp only [map_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right,
      map_neg, Complex.conj_I, neg_neg] at h1 h2
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im] at h1 h2
      linarith
    · simp [Complex.mul_re, Complex.mul_im] at h1 h2
      linarith
  · intro h u v
    simp only [inner_smul_left, inner_smul_right, h u v, map_neg, Complex.conj_I, neg_neg]
    ring_nf
    try simp

open OMA.S_mo_84643 in
theorem W44_fs_zero {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : DenselyDefinedOp H) (h : IsSymmetricOp A) (ψ u v : A.dom) :
    fsMetricVariation A ψ u v = 0 := by
  simp only [fsMetricVariation, inner_smul_left, inner_smul_right, map_neg, Complex.conj_I,
    neg_neg]
  rw [← h u v, ← h u ψ, ← h ψ v]
  ring_nf
  try simp

open OMA.S_mo_84643 in
theorem W44_eigen {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : DenselyDefinedOp H) (hT : IsSymmetricOp T) (y : T.dom) (μ : ℂ)
    (hy : T.apply y = μ • (y : H)) (hμ : μ.im ≠ 0) : (y : H) = 0 := by
  have h := hT y y
  rw [hy, inner_smul_left, inner_smul_right] at h
  have h2 : (starRingEnd ℂ μ - μ) * inner ℂ (y:H) (y:H) = 0 := by rw [sub_mul, h, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exfalso
    apply hμ
    have := congrArg Complex.im h3
    simp at this
    linarith
  · exact inner_self_eq_zero.mp h3

open OMA.S_mo_84643 in
theorem W44_defic {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : DenselyDefinedOp H) (hT : IsSelfAdjointOp T) (μ : ℂ) (hμ : μ.im ≠ 0) (y : H)
    (h : ∀ x : T.dom, inner ℂ (T.apply x - μ • (x : H)) y = 0) : y = 0 := by
  have hpair : IsAdjointPair T y ((starRingEnd ℂ μ) • y) := by
    intro x
    have := h x
    rw [inner_sub_left, sub_eq_zero, inner_smul_left] at this
    rw [this, inner_smul_right]
  obtain ⟨hy, hTy⟩ := hT.2 y _ hpair
  exact W44_eigen T hT.1 ⟨y, hy⟩ _ hTy (by simp [hμ])

open OMA.S_mo_84643 in
theorem W44_pyth {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : DenselyDefinedOp H) (h : IsSymmetricOp A) (x : A.dom) (s : ℂ) (hs1 : s.re = 0)
    (hs2 : ‖s‖ = 1) :
    ‖A.apply x + s • (x:H)‖^2 = ‖A.apply x‖^2 + ‖(x:H)‖^2 := by
  have hreal : (inner ℂ (A.apply x) (x:H)).im = 0 := by
    have h1 := h x x
    have h2 := inner_conj_symm (𝕜 := ℂ) (A.apply x) (x:H)
    rw [← h1] at h2
    exact Complex.conj_eq_iff_im.mp h2
  rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, hs2, one_mul]
  simp [hs1, hreal]

open OMA.S_mo_84643 in
theorem W44_part4 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : DenselyDefinedOp H) (hdom : A.dom = ⊤) (hK : IsFSKillingGenerator A) :
    IsSelfAdjointOp A := by
  have hS := (W44_killing_iff A).mp hK
  refine ⟨hS, fun y z hyz => ?_⟩
  have htop : ∀ v : H, v ∈ A.dom := fun v => by rw [hdom]; exact Submodule.mem_top
  have hy : y ∈ A.dom := htop y
  refine ⟨hy, ?_⟩
  have hw : A.apply ⟨y, hy⟩ - z ∈ A.dom := htop _
  have h1 : inner ℂ (A.apply ⟨y, hy⟩ - z) (A.apply ⟨y, hy⟩) =
      inner ℂ (A.apply ⟨y, hy⟩ - z) z := (hS ⟨_, hw⟩ ⟨y, hy⟩).symm.trans (hyz ⟨_, hw⟩)
  have h3 : inner ℂ (A.apply ⟨y, hy⟩ - z) (A.apply ⟨y, hy⟩ - z) = 0 := by
    rw [inner_sub_right]
    exact sub_eq_zero.mpr h1
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h3)

noncomputable def W44_sf (f : ℕ → ℂ) : ℕ → ℂ := fun n => Nat.casesOn n 0 f

theorem W44_sf_mem (f : OMA.S_mo_84643.Ell2) : Memℓp (W44_sf f) 2 := by
  have hf := lp.memℓp f
  rw [memℓp_gen_iff (by norm_num)] at hf ⊢
  rw [← summable_nat_add_iff 1]
  simpa [W44_sf] using hf

noncomputable def W44_S : OMA.S_mo_84643.Ell2 →ₗ[ℂ] OMA.S_mo_84643.Ell2 where
  toFun f := ⟨W44_sf f, W44_sf_mem f⟩
  map_add' f g := by
    apply lp.ext
    funext n
    show W44_sf (⇑(f + g)) n = W44_sf ⇑f n + W44_sf ⇑g n
    cases n <;> simp [W44_sf]
  map_smul' c f := by
    apply lp.ext
    funext n
    show W44_sf (⇑(c • f)) n = c • W44_sf ⇑f n
    cases n <;> simp [W44_sf]

theorem W44_S_zero (f : OMA.S_mo_84643.Ell2) : W44_S f 0 = 0 := rfl
theorem W44_S_succ (f : OMA.S_mo_84643.Ell2) (n : ℕ) : W44_S f (n+1) = f n := rfl

theorem W44_inner_SS (f g : OMA.S_mo_84643.Ell2) :
    inner ℂ (W44_S f) (W44_S g) = inner ℂ f g := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum : Summable (fun i => inner ℂ ((W44_S f) i) ((W44_S g) i)) := lp.summable_inner _ _
  rw [hsum.tsum_eq_zero_add]
  simp [W44_S_zero, W44_S_succ]

theorem W44_S_single (n : ℕ) :
    W44_S (lp.single 2 n (1:ℂ)) = (lp.single 2 (n+1) (1:ℂ) : OMA.S_mo_84643.Ell2) := by
  apply lp.ext
  funext m
  cases m with
  | zero => simp [W44_S_zero, lp.single_apply]
  | succ m => simp [W44_S_succ, lp.single_apply, Pi.single_apply]

theorem W44_inner_S_e0 (f : OMA.S_mo_84643.Ell2) :
    inner ℂ (W44_S f) (lp.single 2 0 (1:ℂ) : OMA.S_mo_84643.Ell2) = 0 := by
  rw [lp.inner_single_right, W44_S_zero]
  simp

noncomputable def W44_J : OMA.S_mo_84643.Ell2 →ₗ[ℂ] OMA.S_mo_84643.Ell2 := LinearMap.id - W44_S

theorem W44_J_apply (w : OMA.S_mo_84643.Ell2) : W44_J w = w - W44_S w := rfl

theorem W44_J_inj : Function.Injective W44_J := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h : ∀ n, w n = 0 := by
    intro n
    induction n with
    | zero =>
      have := congrArg (fun v : OMA.S_mo_84643.Ell2 => v 0) hw
      simpa [W44_J_apply, W44_S_zero] using this
    | succ n ih =>
      have := congrArg (fun v : OMA.S_mo_84643.Ell2 => v (n+1)) hw
      simpa [W44_J_apply, W44_S_succ, ih] using this
  exact lp.ext (funext h)

theorem W44_dense : Dense ((LinearMap.range W44_J : Submodule ℂ OMA.S_mo_84643.Ell2) :
    Set OMA.S_mo_84643.Ell2) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  have h1 : ∀ n, y (n+1) = y n := by
    intro n
    have := (Submodule.mem_orthogonal _ y).mp hy (W44_J (lp.single 2 n 1))
      (LinearMap.mem_range_self _ _)
    rw [W44_J_apply, W44_S_single, inner_sub_left, lp.inner_single_left,
      lp.inner_single_left] at this
    simp at this
    linear_combination -this
  have h2 : ∀ n, y n = y 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [h1, ih]
  have hs := lp.memℓp y
  rw [memℓp_gen_iff (by norm_num)] at hs
  have ht := hs.tendsto_atTop_zero
  simp only [h2] at ht
  have h3 := tendsto_nhds_unique tendsto_const_nhds ht
  have h4 : y 0 = 0 := by
    simpa using h3
  exact lp.ext (funext fun n => by rw [h2, h4]; rfl)

noncomputable def W44_e : OMA.S_mo_84643.Ell2 ≃ₗ[ℂ] LinearMap.range W44_J :=
  LinearEquiv.ofInjective W44_J W44_J_inj

noncomputable def W44_A : OMA.S_mo_84643.DenselyDefinedOp OMA.S_mo_84643.Ell2 where
  dom := LinearMap.range W44_J
  dense := W44_dense
  apply := (Complex.I • (LinearMap.id + W44_S)) ∘ₗ
    (W44_e.symm : LinearMap.range W44_J →ₗ[ℂ] OMA.S_mo_84643.Ell2)

theorem W44_mk_val (w : OMA.S_mo_84643.Ell2) :
    ((W44_e w : LinearMap.range W44_J) : OMA.S_mo_84643.Ell2) = w - W44_S w := rfl

theorem W44_A_rep (x : W44_A.dom) : ∃ w : OMA.S_mo_84643.Ell2,
    (x : OMA.S_mo_84643.Ell2) = w - W44_S w ∧
      W44_A.apply x = Complex.I • (w + W44_S w) := by
  refine ⟨W44_e.symm x, ?_, rfl⟩
  rw [← W44_mk_val]
  exact congrArg Subtype.val (W44_e.apply_symm_apply x).symm

theorem W44_mk_apply (w : OMA.S_mo_84643.Ell2) :
    W44_A.apply (W44_e w) = Complex.I • (w + W44_S w) := by
  show Complex.I • ((LinearMap.id + W44_S : OMA.S_mo_84643.Ell2 →ₗ[ℂ] OMA.S_mo_84643.Ell2)
    (W44_e.symm (W44_e w))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem W44_A_symm : OMA.S_mo_84643.IsSymmetricOp W44_A := by
  intro x y
  obtain ⟨w, hx, hAx⟩ := W44_A_rep x
  obtain ⟨v, hy, hAy⟩ := W44_A_rep y
  rw [hAx, hAy, hx, hy]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, W44_inner_SS, Complex.conj_I]
  ring

theorem W44_e0_perp (x : W44_A.dom) :
    inner ℂ (W44_A.apply x - Complex.I • (x : OMA.S_mo_84643.Ell2))
      (lp.single 2 0 (1:ℂ) : OMA.S_mo_84643.Ell2) = 0 := by
  obtain ⟨w, hx, hAx⟩ := W44_A_rep x
  rw [hAx, hx]
  simp only [inner_sub_left, inner_smul_left, inner_add_left, W44_inner_S_e0]
  ring

theorem W44_surj (z : OMA.S_mo_84643.Ell2) :
    ∃ x : W44_A.dom, W44_A.apply x + Complex.I • (x : OMA.S_mo_84643.Ell2) = z := by
  refine ⟨W44_e ((2 * Complex.I)⁻¹ • z), ?_⟩
  rw [W44_mk_apply, W44_mk_val]
  have h2 : (2 * Complex.I) ≠ 0 := by simp
  have e : ∀ w : OMA.S_mo_84643.Ell2,
      Complex.I • (w + W44_S w) + Complex.I • (w - W44_S w) = (2 * Complex.I) • w := by
    intro w
    module
  rw [e, smul_inv_smul₀ h2]

theorem W44_e0_ne : (lp.single 2 0 (1:ℂ) : OMA.S_mo_84643.Ell2) ≠ 0 := by
  intro h
  have := congrArg (fun v : OMA.S_mo_84643.Ell2 => v 0) h
  simp [lp.single_apply] at this

theorem W44_max (T : OMA.S_mo_84643.DenselyDefinedOp OMA.S_mo_84643.Ell2)
    (hT : OMA.S_mo_84643.IsSymmetricOp T) (hext : OMA.S_mo_84643.Extends T W44_A) :
    T.dom = W44_A.dom := by
  obtain ⟨hle, hTA⟩ := hext
  apply le_antisymm _ hle
  intro y hy
  obtain ⟨x, hx⟩ := W44_surj (T.apply ⟨y, hy⟩ + Complex.I • y)
  have hw : y - (x : OMA.S_mo_84643.Ell2) ∈ T.dom := T.dom.sub_mem hy (hle x.2)
  have hTw : T.apply ⟨y - x, hw⟩ = (-Complex.I) • (y - (x : OMA.S_mo_84643.Ell2)) := by
    have e1 : (⟨y - x, hw⟩ : T.dom) = ⟨y, hy⟩ - ⟨x, hle x.2⟩ := rfl
    rw [e1, map_sub, hTA x]
    have : W44_A.apply x = T.apply ⟨y, hy⟩ + Complex.I • y -
        Complex.I • (x : OMA.S_mo_84643.Ell2) := by
      rw [← hx]
      abel
    rw [this, smul_sub, neg_smul, neg_smul]
    abel
  have := W44_eigen T hT ⟨y - x, hw⟩ (-Complex.I) hTw (by simp)
  have hyx : y = x := sub_eq_zero.mp this
  rw [hyx]
  exact x.2

theorem W44_noext (T : OMA.S_mo_84643.DenselyDefinedOp OMA.S_mo_84643.Ell2)
    (hT : OMA.S_mo_84643.IsSelfAdjointOp T) :
    ¬ ∃ h : W44_A.dom ≤ T.dom, ∀ x : W44_A.dom, ∃ c : ℂ,
      T.apply ⟨x.1, h x.2⟩ = W44_A.apply x + c • (x : OMA.S_mo_84643.Ell2) := by
  rintro ⟨hle, hc⟩
  let D0 : W44_A.dom →ₗ[ℂ] OMA.S_mo_84643.Ell2 :=
    T.apply ∘ₗ (Submodule.inclusion hle) - W44_A.apply
  have hD0 : ∀ x, D0 x ∈ W44_A.dom := by
    intro x
    obtain ⟨c, hcx⟩ := hc x
    have : D0 x = c • (x : OMA.S_mo_84643.Ell2) := by
      show T.apply ⟨x.1, hle x.2⟩ - W44_A.apply x = _
      rw [hcx]
      abel
    rw [this]
    exact W44_A.dom.smul_mem c x.2
  let D : W44_A.dom →ₗ[ℂ] W44_A.dom := D0.codRestrict W44_A.dom hD0
  have hDv : ∀ v, ¬ LinearIndependent ℂ ![v, D v] := by
    intro v hli
    obtain ⟨c, hcv⟩ := hc v
    have hDv' : D v = c • v := by
      apply Subtype.ext
      show T.apply ⟨v.1, hle v.2⟩ - W44_A.apply v = c • (v : OMA.S_mo_84643.Ell2)
      rw [hcv]
      abel
    rw [LinearIndependent.pair_iff] at hli
    have := hli c (-1) (by rw [hDv']; simp)
    simp at this
  obtain ⟨c0, hc0⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent hDv
  have hTx : ∀ x : W44_A.dom,
      T.apply ⟨x.1, hle x.2⟩ = W44_A.apply x + c0 • (x : OMA.S_mo_84643.Ell2) := by
    intro x
    have h1 : D x = c0 • x := by
      rw [hc0]
      rfl
    have h2 := congrArg Subtype.val h1
    change T.apply ⟨x.1, hle x.2⟩ - W44_A.apply x = c0 • (x : OMA.S_mo_84643.Ell2) at h2
    rw [← h2]
    abel
  have hreal : c0.im = 0 := by
    let x0 : W44_A.dom := W44_e (lp.single 2 0 1)
    have hx0 : (x0 : OMA.S_mo_84643.Ell2) ≠ 0 := by
      intro h
      apply W44_e0_ne
      apply W44_J_inj
      rw [map_zero]
      exact h
    have h1 : inner ℂ (T.apply ⟨x0.1, hle x0.2⟩) (x0 : OMA.S_mo_84643.Ell2) =
        inner ℂ (x0 : OMA.S_mo_84643.Ell2) (T.apply ⟨x0.1, hle x0.2⟩) :=
      hT.1 ⟨x0.1, hle x0.2⟩ ⟨x0.1, hle x0.2⟩
    rw [hTx x0, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      W44_A_symm x0 x0] at h1
    have h2 : (starRingEnd ℂ c0 - c0) *
        inner ℂ (x0 : OMA.S_mo_84643.Ell2) (x0 : OMA.S_mo_84643.Ell2) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · have := congrArg Complex.im h3
      simp at this
      linarith
    · exact absurd (inner_self_eq_zero.mp h3) hx0
  have hsub : ∀ y (hy : y ∈ T.dom), y ∈ W44_A.dom := by
    intro y hy
    obtain ⟨x, hx⟩ := W44_surj (T.apply ⟨y, hy⟩ - c0 • y + Complex.I • y)
    have hw : y - (x : OMA.S_mo_84643.Ell2) ∈ T.dom := T.dom.sub_mem hy (hle x.2)
    have hTw : T.apply ⟨y - x, hw⟩ = (c0 - Complex.I) • (y - (x : OMA.S_mo_84643.Ell2)) := by
      have e1 : (⟨y - x, hw⟩ : T.dom) = ⟨y, hy⟩ - ⟨x, hle x.2⟩ := rfl
      rw [e1, map_sub, hTx x]
      have : W44_A.apply x = T.apply ⟨y, hy⟩ - c0 • y + Complex.I • y -
          Complex.I • (x : OMA.S_mo_84643.Ell2) := by
        rw [← hx]
        abel
      rw [this, sub_smul, smul_sub, smul_sub]
      abel
    have := W44_eigen T hT.1 ⟨y - x, hw⟩ (c0 - Complex.I) hTw (by simp [hreal])
    rw [sub_eq_zero.mp this]
    exact x.2
  apply W44_e0_ne
  apply W44_defic T hT (c0 + Complex.I) (by simp [hreal]) _
  intro x
  have hxA := hsub x.1 x.2
  have h2 : T.apply x = W44_A.apply ⟨x.1, hxA⟩ + c0 • (x : OMA.S_mo_84643.Ell2) :=
    hTx ⟨x.1, hxA⟩
  rw [h2, add_smul]
  have h3 := W44_e0_perp ⟨x.1, hxA⟩
  rw [show W44_A.apply ⟨x.1, hxA⟩ + c0 • (x : OMA.S_mo_84643.Ell2) -
      (c0 • (x : OMA.S_mo_84643.Ell2) + Complex.I • (x : OMA.S_mo_84643.Ell2)) =
      W44_A.apply ⟨x.1, hxA⟩ - Complex.I • (x : OMA.S_mo_84643.Ell2) by abel]
  exact h3

theorem OMA.solution : type_of% @OMA.S_mo_84643.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H _ _ A
    exact ⟨W44_killing_iff A, W44_fs_zero A⟩
  · intro H _ _ A hA
    refine ⟨(W44_killing_iff A).mpr hA.1, fun x => ⟨?_, ?_⟩, ?_, ?_⟩
    · exact W44_pyth A hA.1 x Complex.I (by simp) (by simp)
    · have := W44_pyth A hA.1 x (-Complex.I) (by simp) (by simp)
      rw [neg_smul, ← sub_eq_add_neg] at this
      exact this
    · intro y hy
      exact W44_defic A hA Complex.I (by simp) y hy
    · intro y hy
      apply W44_defic A hA (-Complex.I) (by simp) y
      intro x
      rw [neg_smul, sub_neg_eq_add]
      exact hy x
  · refine ⟨W44_A, (W44_killing_iff _).mpr W44_A_symm, W44_fs_zero _ W44_A_symm, ?_,
      ⟨_, W44_e0_ne, W44_e0_perp⟩, W44_surj, W44_max, W44_noext, ?_⟩
    · intro hSA
      exact W44_e0_ne (W44_defic _ hSA Complex.I (by simp) _ W44_e0_perp)
    · intro T hT hext
      obtain ⟨hle, hTA⟩ := hext
      exact W44_noext T hT ⟨hle, fun x => ⟨0, by rw [hTA x, zero_smul, add_zero]⟩⟩
  · intro H _ _ A hdom hK
    exact W44_part4 A hdom hK
