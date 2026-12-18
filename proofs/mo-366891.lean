import OMAStatements.S_mo_366891

open Topology Set OMA.S_mo_366891
open scoped ContDiff

namespace OMA_mo_366891

universe u

/-! ### Part 2: InfiniteFiber, SameSmoothModule, ¬ FamilyMap -/

private lemma infiniteFiber_proof : InfiniteFiber := by
  intro n
  let p : Fin n → ℝ := fun i => (i.1 : ℝ) / ((n : ℝ) + 1)
  let e : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
  let f : Fin n → ℝ → ℂ := fun i x =>
    ∏ k : Fin n, if k = i then (1 : ℂ) else (e x - e (p k))
  have he_smooth : ContDiff ℝ ∞ e := by
    have h1 : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    have h2 : ContDiff ℝ ∞ (fun x : ℝ => (2 * Real.pi * Complex.I : ℂ) * (x : ℂ)) :=
      contDiff_const.mul h1
    exact Complex.contDiff_exp.comp h2
  have he_per : Function.Periodic e 1 := by
    intro x
    dsimp only [e]
    have hmul : (2 * Real.pi * Complex.I : ℂ) * ((x + 1 : ℝ) : ℂ) =
        (2 * Real.pi * Complex.I : ℂ) * (x : ℂ) + (2 * Real.pi * Complex.I : ℂ) := by
      push_cast; ring
    rw [hmul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  refine ⟨p, f, ?_, ?_⟩
  · intro i
    constructor
    · change ContDiff ℝ ∞ (fun x => ∏ k ∈ (Finset.univ : Finset (Fin n)),
          if k = i then (1 : ℂ) else (e x - e (p k)))
      refine Finset.induction_on (Finset.univ : Finset (Fin n)) ?_ ?_
      · simp only [Finset.prod_empty]; exact contDiff_const
      · intro k s hks ih
        simp only [Finset.prod_insert hks]
        refine ContDiff.mul ?_ ih
        by_cases hki : k = i
        · simp [hki, contDiff_const]
        · simp only [hki, ↓reduceIte]
          exact he_smooth.sub contDiff_const
    · intro x
      dsimp only [f]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      by_cases hki : k = i
      · simp [hki]
      · simp only [hki, ↓reduceIte, he_per x]
  · intro i j
    dsimp only [f]
    rw [Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨k, _, hk⟩
      by_cases hki : k = i
      · simp [hki] at hk
      · simp only [hki, ↓reduceIte] at hk
        have heq : e (p j) = e (p k) := sub_eq_zero.mp hk
        rw [Complex.exp_eq_exp_iff_exists_int] at heq
        rcases heq with ⟨m, hm⟩
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          have h1 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          exact mul_ne_zero (mul_ne_zero two_ne_zero h1) Complex.I_ne_zero
        have hm' : (2 * Real.pi * Complex.I : ℂ) * (p j : ℂ) =
            (2 * Real.pi * Complex.I : ℂ) * ((p k + m : ℝ) : ℂ) := by
          push_cast; linear_combination hm
        have hreal : (p j : ℂ) = ((p k + m : ℝ) : ℂ) := mul_left_cancel₀ hpi hm'
        have hdiff : p j = p k + m := Complex.ofReal_injective hreal
        have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hpj0 : 0 ≤ p j := by dsimp only [p]; positivity
        have hpj1 : p j < 1 := by
          dsimp only [p]
          rw [div_lt_one hnpos]
          have : (j.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.2
          linarith
        have hpk0 : 0 ≤ p k := by dsimp only [p]; positivity
        have hpk1 : p k < 1 := by
          dsimp only [p]
          rw [div_lt_one hnpos]
          have : (k.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.2
          linarith
        have hm0 : m = 0 := by
          have h1 : (-1 : ℝ) < (m : ℝ) := by linarith
          have h2 : (m : ℝ) < 1 := by linarith
          have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
          have h2' : m < (1 : ℤ) := by exact_mod_cast h2
          omega
        rw [hm0] at hdiff
        simp only [Int.cast_zero, add_zero] at hdiff
        have hjk : j = k := by
          dsimp only [p] at hdiff
          have hmul := (div_eq_div_iff hnpos.ne' hnpos.ne').mp hdiff
          have hcast : (j.1 : ℝ) = (k.1 : ℝ) := mul_right_cancel₀ hnpos.ne' hmul
          exact Fin.ext (Nat.cast_injective hcast)
        rw [hjk]
        exact Ne.symm hki
    · intro hij
      refine ⟨j, Finset.mem_univ j, ?_⟩
      have hji : j ≠ i := Ne.symm hij
      simp [hji]

private lemma sameSmoothModule_proof : SameSmoothModule := by
  let c : ℝ → ℂ := fun t => Complex.exp (Real.pi * Complex.I * (t : ℂ))
  let cinv : ℝ → ℂ := fun t => Complex.exp (-(Real.pi * Complex.I * (t : ℂ)))
  have hc_mul : ∀ t, c t * cinv t = 1 := fun t => by
    dsimp only [c, cinv]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hc_shift : ∀ t, c (t + 1) = -c t := fun t => by
    dsimp only [c]
    have h1 : (Real.pi * Complex.I : ℂ) * ((t + 1 : ℝ) : ℂ) =
        (Real.pi * Complex.I : ℂ) * (t : ℂ) + Real.pi * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hcinv_shift : ∀ t, cinv (t + 1) = -cinv t := fun t => by
    dsimp only [cinv]
    have h1 : -((Real.pi * Complex.I : ℂ) * ((t + 1 : ℝ) : ℂ)) =
        -((Real.pi * Complex.I : ℂ) * (t : ℂ)) + -(Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_neg (Real.pi * Complex.I), Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
  have hc_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => c p.1) := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact Complex.contDiff_exp.comp (contDiff_const.mul h1)
  have hcinv_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => cinv p.1) := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact Complex.contDiff_exp.comp (contDiff_const.mul h1).neg
  let toF : Raw → Raw := fun s i p =>
    match i with
    | false => (1 / 2 : ℂ) * ((1 + c p.1) * s false p + (1 - c p.1) * s true p)
    | true => (1 / 2 : ℂ) * ((1 - c p.1) * s false p + (1 + c p.1) * s true p)
  let invF : Raw → Raw := fun s i p =>
    match i with
    | false => (1 / 2 : ℂ) * ((1 + cinv p.1) * s false p + (1 - cinv p.1) * s true p)
    | true => (1 / 2 : ℂ) * ((1 - cinv p.1) * s false p + (1 + cinv p.1) * s true p)
  let L : Raw ≃ Raw :=
    { toFun := toF
      invFun := invF
      left_inv := fun s => by
        funext i p
        have h := hc_mul p.1
        cases i <;> dsimp only [toF, invF]
        · linear_combination ((1 / 2 : ℂ) * (s false p - s true p)) * h
        · linear_combination -((1 / 2 : ℂ) * (s false p - s true p)) * h
      right_inv := fun s => by
        funext i p
        have h := hc_mul p.1
        cases i <;> dsimp only [toF, invF]
        · linear_combination ((1 / 2 : ℂ) * (s false p - s true p)) * h
        · linear_combination -((1 / 2 : ℂ) * (s false p - s true p)) * h }
  refine ⟨L, ?_, ?_⟩
  · intro s
    constructor
    · rintro ⟨hs_sm, hs_x, hs_t⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i
        cases i <;> dsimp only [L, Equiv.coe_fn_mk, toF]
        · exact contDiff_const.mul (((contDiff_const.add hc_smooth).mul (hs_sm false)).add
            ((contDiff_const.sub hc_smooth).mul (hs_sm true)))
        · exact contDiff_const.mul (((contDiff_const.sub hc_smooth).mul (hs_sm false)).add
            ((contDiff_const.add hc_smooth).mul (hs_sm true)))
      · intro i t x
        cases i <;> dsimp only [L, Equiv.coe_fn_mk, toF] <;> rw [hs_x false, hs_x true]
      · intro i t x
        cases i <;> dsimp only [L, Equiv.coe_fn_mk, toF] <;>
        · rw [hs_t false, hs_t true, hc_shift t]
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
          ring
    · rintro ⟨hLs_sm, hLs_x, hLs_t⟩
      have hs_eq : s = invF (L s) := (L.left_inv s).symm
      rw [hs_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        cases i <;> dsimp only [invF]
        · exact contDiff_const.mul (((contDiff_const.add hcinv_smooth).mul (hLs_sm false)).add
            ((contDiff_const.sub hcinv_smooth).mul (hLs_sm true)))
        · exact contDiff_const.mul (((contDiff_const.sub hcinv_smooth).mul (hLs_sm false)).add
            ((contDiff_const.add hcinv_smooth).mul (hLs_sm true)))
      · intro i t x
        cases i <;> dsimp only [invF] <;> rw [hLs_x false, hLs_x true]
      · intro i t x
        cases i <;> dsimp only [invF] <;>
        · rw [hLs_t false, hLs_t true, hcinv_shift t]
          simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true]
          ring
  · intro a s t
    funext i p
    cases i <;> dsimp only [L, Equiv.coe_fn_mk, toF] <;> ring

private lemma not_familyMap_proof : ¬ FamilyMap := by
  rintro ⟨f, hf⟩
  let z0 : Bool × Circle := (false, 1)
  let g : ℝ → Bool := fun t => (f (t, z0)).1
  have hg_cont : Continuous g :=
    continuous_fst.comp (f.continuous.comp (continuous_id.prodMk continuous_const))
  have hg_const : g 1 = g 0 := by
    have hpre : IsPreconnected (univ : Set ℝ) := isConnected_univ.isPreconnected
    have h1 := hpre.constant (x := (0 : ℝ)) (y := (1 : ℝ)) hg_cont.continuousOn (mem_univ 0) (mem_univ 1)
    exact h1.symm
  have hshift : g (0 + 1) = !(g 0) := by
    dsimp only [g]
    rw [hf 0 z0]
  rw [zero_add, hg_const] at hshift
  cases hb : g 0 <;> simp [hb] at hshift

/-! ### Part 1: BundleIso ↔ SectionIso -/

private def zeroSec {X : TopCat.{u}} (P : BundleData X) : Sec P :=
  ⟨P.zero, P.pr_zero⟩

private lemma mix_zero_self {X : TopCat.{u}} (P : BundleData X) (hP : IsBundle P)
    (a b : ℂ) (x : X) :
    P.mix a b (P.zero x) (P.zero x) = P.zero x := by
  rcases hP with ⟨V, _, _, _, _, _, _, hchart⟩
  rcases hchart x with ⟨O, e, d, _, hxO, _, _, hd0, hpr_e, hinv, hmix⟩
  have hpr0 : P.pr (P.zero x) = x := P.pr_zero x
  have hmem : P.pr (P.zero x) ∈ O := by rw [hpr0]; exact hxO
  have he0 : e (P.zero x) = 0 := by
    rw [← hd0 x]
    exact (hpr_e x hxO 0).2
  have hpr_m : P.pr (P.mix a b (P.zero x) (P.zero x)) = x := by
    rw [P.pr_mix _ _ _ _ rfl, hpr0]
  have hmem_m : P.pr (P.mix a b (P.zero x) (P.zero x)) ∈ O := by rw [hpr_m]; exact hxO
  calc P.mix a b (P.zero x) (P.zero x)
      = d (P.pr (P.mix a b (P.zero x) (P.zero x)), e (P.mix a b (P.zero x) (P.zero x))) :=
          (hinv _ hmem_m).symm
    _ = d (x, a • e (P.zero x) + b • e (P.zero x)) := by
          rw [hpr_m, hmix _ _ hmem rfl a b]
    _ = d (x, 0) := by rw [he0, smul_zero, smul_zero, add_zero]
    _ = P.zero x := hd0 x

private lemma sectionLinear_zero {X : TopCat.{u}} {P Q : BundleData X}
    (hP : IsBundle P) (hQ : IsBundle Q)
    {f : Sec P → Sec Q} (hf : SectionLinear f) :
    f (zeroSec P) = zeroSec Q := by
  have h1 : blend P 0 0 (zeroSec P) (zeroSec P) = zeroSec P := by
    apply Subtype.ext; ext x
    exact mix_zero_self P hP 0 0 x
  have h2 : f (zeroSec P) = blend Q 0 0 (f (zeroSec P)) (f (zeroSec P)) := by
    conv_lhs => rw [← h1]
    exact hf 0 0 (zeroSec P) (zeroSec P)
  apply Subtype.ext; ext x
  have hx := congrArg (fun s : Sec Q => s.val x) h2
  change (f (zeroSec P)).val x = Q.mix 0 0 ((f (zeroSec P)).val x) ((f (zeroSec P)).val x) at hx
  rcases hQ with ⟨V, _, _, _, _, _, _, hchart⟩
  rcases hchart x with ⟨O, e, d, _, hxO, _, _, hd0, _, hinv, hmix⟩
  have hpr : Q.pr ((f (zeroSec P)).val x) = x := (f (zeroSec P)).property x
  have hmem : Q.pr ((f (zeroSec P)).val x) ∈ O := by rw [hpr]; exact hxO
  have hpr_m : Q.pr (Q.mix 0 0 ((f (zeroSec P)).val x) ((f (zeroSec P)).val x)) = x := by
    rw [Q.pr_mix _ _ _ _ rfl, hpr]
  have hmem_m : Q.pr (Q.mix 0 0 ((f (zeroSec P)).val x) ((f (zeroSec P)).val x)) ∈ O := by
    rw [hpr_m]; exact hxO
  calc (f (zeroSec P)).val x
      = Q.mix 0 0 ((f (zeroSec P)).val x) ((f (zeroSec P)).val x) := hx
    _ = d (Q.pr (Q.mix 0 0 ((f (zeroSec P)).val x) ((f (zeroSec P)).val x)),
           e (Q.mix 0 0 ((f (zeroSec P)).val x) ((f (zeroSec P)).val x))) :=
          (hinv _ hmem_m).symm
    _ = d (x, (0 : ℂ) • e ((f (zeroSec P)).val x) + (0 : ℂ) • e ((f (zeroSec P)).val x)) := by
          rw [hpr_m, hmix _ _ hmem rfl 0 0]
    _ = d (x, 0) := by rw [zero_smul, add_zero]
    _ = Q.zero x := hd0 x

private lemma sectionLinear_symm {X : TopCat.{u}} {P Q : BundleData X}
    (h : Sec P ≃ₜ Sec Q) (hf : SectionLinear (P := P) (Q := Q) h) :
    SectionLinear (P := Q) (Q := P) h.symm := by
  intro a b s t
  apply h.injective
  rw [h.apply_symm_apply, hf, h.apply_symm_apply, h.apply_symm_apply]

private lemma exists_bump_in_open {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {x : X} {O : Set X} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ (U : Set X) (φ : C(X, ℝ)),
      IsOpen U ∧ x ∈ U ∧ closure U ⊆ O ∧
      φ x = 1 ∧ (∀ y ∉ U, φ y = 0) ∧ (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) := by
  have hdisjO : Disjoint ({x} : Set X) Oᶜ := by
    rw [Set.disjoint_singleton_left, Set.mem_compl_iff, not_not]; exact hxO
  rcases normal_separation isClosed_singleton hO.isClosed_compl hdisjO with
    ⟨U, V, hU_open, hV_open, hxU_sub, hOcV, hUV⟩
  have hxU : x ∈ U := hxU_sub (mem_singleton x)
  have hclU : closure U ⊆ O := by
    have h1 : closure U ⊆ Vᶜ := closure_minimal hUV.subset_compl_right hV_open.isClosed_compl
    exact h1.trans (fun y hy => by_contra (fun hyO => hy (hOcV hyO)))
  have hdisj : Disjoint ({x} : Set X) Uᶜ := by
    rw [Set.disjoint_singleton_left, Set.mem_compl_iff, not_not]
    exact hxU
  rcases exists_continuous_zero_one_of_isClosed isClosed_singleton hU_open.isClosed_compl hdisj with
    ⟨ψ, hψ0, hψ1, hψI⟩
  refine ⟨U, ⟨fun y => 1 - ψ y, continuous_const.sub ψ.continuous⟩, hU_open, hxU, hclU, ?_, ?_, ?_⟩
  · dsimp only [ContinuousMap.coe_mk]
    have hx0 : ψ x = 0 := hψ0 (mem_singleton x)
    linarith
  · intro y hy
    dsimp only [ContinuousMap.coe_mk]
    have hy1 : ψ y = 1 := hψ1 hy
    linarith
  · intro y
    dsimp only [ContinuousMap.coe_mk]
    have ⟨h0, h1⟩ := hψI y
    exact ⟨by linarith, by linarith⟩

private lemma exists_bump_on_open {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {x : X} {O : Set X} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ (U₁ U₂ : Set X) (φ : C(X, ℝ)),
      IsOpen U₁ ∧ x ∈ U₁ ∧ IsOpen U₂ ∧ closure U₁ ⊆ U₂ ∧ closure U₂ ⊆ O ∧
      (∀ y ∈ U₁, φ y = 1) ∧ (∀ y ∉ U₂, φ y = 0) := by
  rcases exists_bump_in_open hO hxO with ⟨U₂, _, hU₂_open, hxU₂, hclU₂, _, _, _⟩
  rcases exists_bump_in_open hU₂_open hxU₂ with ⟨U₁, _, hU₁_open, hxU₁, hclU₁, _, _, _⟩
  have hdisj : Disjoint (closure U₁) U₂ᶜ := by
    rw [Set.disjoint_compl_right_iff_subset]
    exact hclU₁
  rcases exists_continuous_zero_one_of_isClosed isClosed_closure hU₂_open.isClosed_compl hdisj with
    ⟨ψ, hψ0, hψ1, _⟩
  refine ⟨U₁, U₂, ⟨fun y => 1 - ψ y, continuous_const.sub ψ.continuous⟩,
    hU₁_open, hxU₁, hU₂_open, hclU₁, hclU₂, ?_, ?_⟩
  · intro y hy
    dsimp only [ContinuousMap.coe_mk]
    have hy0 : ψ y = 0 := hψ0 (subset_closure hy)
    linarith
  · intro y hy
    dsimp only [ContinuousMap.coe_mk]
    have hy1 : ψ y = 1 := hψ1 hy
    linarith

private lemma exists_sec_through {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    (P : BundleData X) (hP : IsBundle P) (p : P.space) :
    ∃ s : Sec P, s.val (P.pr p) = p := by
  rcases hP with ⟨V, _, _, _, _, _, _, hchart⟩
  rcases hchart (P.pr p) with ⟨O, e, d, hO, hxO, _, hd_cont, hd0, hpr_e, hinv, _⟩
  rcases exists_bump_in_open hO hxO with ⟨U, φ, _, _, hclU, hφx, hφ0, _⟩
  let g : X → P.space := fun y => d (y, (φ y : ℂ) • e p)
  have hg_cont : Continuous g := by
    have hopen1 : IsOpen O := hO
    have hopen2 : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
    have hcov : O ∪ (closure U)ᶜ = univ := by
      ext y; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases hy : y ∈ closure U
      · exact Or.inl (hclU hy)
      · exact Or.inr hy
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isOpen ?_ ?_ hopen1 hopen2
    · have hpair : ContinuousOn (fun y : X => (y, (φ y : ℂ) • e p)) O :=
        continuousOn_id.prodMk
          (((Complex.continuous_ofReal.comp φ.continuous).smul continuous_const).continuousOn)
      have hmaps : MapsTo (fun y : X => (y, (φ y : ℂ) • e p)) O (O ×ˢ univ) :=
        fun y hy => ⟨hy, trivial⟩
      exact hd_cont.comp hpair hmaps
    · refine P.zero.continuous.continuousOn.congr ?_
      intro y hy
      have hyU : y ∉ U := fun h => hy (subset_closure h)
      dsimp only [g]
      rw [hφ0 y hyU, Complex.ofReal_zero, zero_smul, hd0 y]
  have hg_pr : ∀ y, P.pr (g y) = y := by
    intro y
    by_cases hy : y ∈ O
    · exact (hpr_e y hy _).1
    · have hyU : y ∉ U := fun h => hy (hclU (subset_closure h))
      dsimp only [g]
      rw [hφ0 y hyU, Complex.ofReal_zero, zero_smul, hd0 y, P.pr_zero y]
  refine ⟨⟨⟨g, hg_cont⟩, hg_pr⟩, ?_⟩
  dsimp only [g, ContinuousMap.coe_mk]
  rw [hφx, Complex.ofReal_one, one_smul]
  exact hinv p hxO

private lemma sectionLinear_local {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    {P Q : BundleData X} (hP : IsBundle P) (hQ : IsBundle Q)
    (H : Sec P ≃ₜ Sec Q) (hH : SectionLinear (P := P) (Q := Q) H)
    (s t : Sec P) (x : X) (hst : s.val x = t.val x) :
    (H s).val x = (H t).val x := by
  -- Reduce to u = s - t vanishing at x
  let u : Sec P := blend P 1 (-1) s t
  have hu_x : u.val x = P.zero x := by
    dsimp only [u, blend, ContinuousMap.coe_mk]
    rw [hst]
    rcases hP with ⟨V, _, _, _, _, _, _, hchart⟩
    rcases hchart x with ⟨O, e, d, _, hxO, _, _, hd0, _, hinv, hmix⟩
    have hpr : P.pr (t.val x) = x := t.property x
    have hmem : P.pr (t.val x) ∈ O := by rw [hpr]; exact hxO
    have hpr_m : P.pr (P.mix 1 (-1) (t.val x) (t.val x)) = x := by
      rw [P.pr_mix _ _ _ _ rfl, hpr]
    have hmem_m : P.pr (P.mix 1 (-1) (t.val x) (t.val x)) ∈ O := by rw [hpr_m]; exact hxO
    calc P.mix 1 (-1) (t.val x) (t.val x)
        = d (P.pr (P.mix 1 (-1) (t.val x) (t.val x)), e (P.mix 1 (-1) (t.val x) (t.val x))) :=
            (hinv _ hmem_m).symm
      _ = d (x, (1 : ℂ) • e (t.val x) + (-1 : ℂ) • e (t.val x)) := by
            rw [hpr_m, hmix _ _ hmem rfl 1 (-1)]
      _ = d (x, 0) := by rw [one_smul, neg_one_smul, add_neg_cancel]
      _ = P.zero x := hd0 x
  -- Show (H u).val x = Q.zero x by contradiction using T2Space Q.space
  have hHu_x : (H u).val x = Q.zero x := by
    by_contra hne
    have : T2Space Q.space := Q.haus
    rcases t2_separation hne with ⟨W₁, W₂, hW₁, hW₂, hHuW₁, hQ0W₂, hdisj⟩
    have hH0 : H (zeroSec P) = zeroSec Q := sectionLinear_zero hP hQ hH
    -- Pull back the open neighborhood {f | f x ∈ W₂} of H (zeroSec P) along H
    have hopenQ : IsOpen {f : Sec Q | f.val x ∈ W₂} :=
      hW₂.preimage ((continuous_eval_const x).comp continuous_subtype_val)
    have hopenP : IsOpen {f : Sec P | (H f).val x ∈ W₂} := hopenQ.preimage H.continuous
    have h0mem : zeroSec P ∈ {f : Sec P | (H f).val x ∈ W₂} := by
      show (H (zeroSec P)).val x ∈ W₂
      rw [hH0]
      exact hQ0W₂
    -- Extract a basic compact-open neighborhood of (zeroSec P).val in C(X, P.space)
    rw [isOpen_induced_iff] at hopenP
    rcases hopenP with ⟨V_open, hV_open, hV_eq⟩
    have h0V : (zeroSec P).val ∈ V_open := by
      have : zeroSec P ∈ Subtype.val ⁻¹' V_open := by rw [hV_eq]; exact h0mem
      exact this
    have hV_nhds : V_open ∈ 𝓝 (zeroSec P).val := hV_open.mem_nhds h0V
    -- Wait: let's use `ContinuousMap.isTopologicalBasis_compactOpen` directly?
    -- No, `isOpen_iff` gives a basic open set around `(zeroSec P).val`!
    have hbasis := TopologicalSpace.isTopologicalBasis_of_subbasis
      (rfl : (inferInstance : TopologicalSpace C(X, P.space)) = TopologicalSpace.generateFrom _)
    rcases hbasis.mem_nhds_iff.mp hV_nhds with ⟨B, hB_mem, h0B, hBV⟩
    -- B is a finite intersection of {f | MapsTo f K W}
    rcases hB_mem with ⟨S, ⟨hS_fin, hS_sub⟩, rfl⟩
    -- For each (K, W) ∈ S, find an open nhd O_KW of x such that for y ∈ O_KW and r ∈ [0,1],
    -- P.mix r 0 (u y) (P.zero y) ∈ W (if x ∈ K; else O_KW = Kᶜ).
    have h_each : ∀ kw ∈ S, ∃ U_kw : Set X, IsOpen U_kw ∧ x ∈ U_kw ∧
        ∀ (φ : C(X, ℝ)), (∀ y ∉ U_kw, φ y = 0) → (∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) →
          (blend P ⟨fun y => (φ y : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩ 0 u (zeroSec P)).val ∈ kw := by
      intro kw hkw
      rcases hS_sub hkw with ⟨K, hK_comp, W, hW_open, rfl⟩
      have h0KW : MapsTo P.zero K W := h0B _ hkw
      by_cases hxK : x ∈ K
      · have h0xW : P.zero x ∈ W := h0KW hxK
        -- Map (r, y) ↦ P.mix (r : ℂ) 0 (u y) (P.zero y) is continuous on ℝ × X
        let F : ℝ × X → P.space := fun p => P.mix (p.1 : ℂ) 0 (u.val p.2) (P.zero p.2)
        have hF_cont : Continuous F :=
          P.mix_cont (TopCat.of (ℝ × X))
            ⟨fun p => (p.1 : ℂ), Complex.continuous_ofReal.comp continuous_fst⟩
            0
            ⟨fun p => u.val p.2, u.val.continuous.comp continuous_snd⟩
            ⟨fun p => P.zero p.2, P.zero.continuous.comp continuous_snd⟩
            (fun p => (u.property p.2).trans (P.pr_zero p.2).symm)
        have hF_sub : Set.Icc (0 : ℝ) 1 ×ˢ ({x} : Set X) ⊆ F ⁻¹' W := by
          rintro ⟨r, y⟩ ⟨_, hy⟩
          rw [mem_singleton_iff] at hy
          subst hy
          show P.mix (r : ℂ) 0 (u.val y) (P.zero y) ∈ W
          rw [hu_x, mix_zero_self P hP]
          exact h0xW
        rcases generalized_tube_lemma isCompact_Icc isCompact_singleton (hW_open.preimage hF_cont) hF_sub with
          ⟨N₁, N₂, _, hN₂_open, hIccN₁, hxN₂, hNprod⟩
        refine ⟨N₂, hN₂_open, hxN₂ (mem_singleton x), ?_⟩
        intro φ hφ0 hφI y hyK
        dsimp only [blend, zeroSec, ContinuousMap.coe_mk]
        by_cases hyN : y ∈ N₂
        · exact hNprod (show (φ y, y) ∈ N₁ ×ˢ N₂ from ⟨hIccN₁ (hφI y), hyN⟩)
        · rw [hφ0 y hyN, Complex.ofReal_zero]
          -- P.mix 0 0 (u y) (P.zero y) = P.zero y
          have h00 : P.mix 0 0 (u.val y) (P.zero y) = P.zero y := by
            rcases hP with ⟨V, _, _, _, _, _, _, hchart⟩
            rcases hchart y with ⟨O, e, d, _, hyO, _, _, hd0, _, hinv, hmix⟩
            have hpr : P.pr (u.val y) = y := u.property y
            have hmem : P.pr (u.val y) ∈ O := by rw [hpr]; exact hyO
            have hpr_m : P.pr (P.mix 0 0 (u.val y) (P.zero y)) = y := by
              rw [P.pr_mix _ _ _ _ (hpr.trans (P.pr_zero y).symm), hpr]
            have hmem_m : P.pr (P.mix 0 0 (u.val y) (P.zero y)) ∈ O := by rw [hpr_m]; exact hyO
            calc P.mix 0 0 (u.val y) (P.zero y)
                = d (P.pr (P.mix 0 0 (u.val y) (P.zero y)), e (P.mix 0 0 (u.val y) (P.zero y))) :=
                    (hinv _ hmem_m).symm
              _ = d (y, (0 : ℂ) • e (u.val y) + (0 : ℂ) • e (P.zero y)) := by
                    rw [hpr_m, hmix _ _ hmem (hpr.trans (P.pr_zero y).symm) 0 0]
              _ = d (y, 0) := by rw [zero_smul, zero_smul, add_zero]
              _ = P.zero y := hd0 y
          change P.mix 0 0 (u.val y) (P.zero y) ∈ W
          rw [h00]
          exact h0KW hyK
      · refine ⟨Kᶜ, hK_comp.isClosed.isOpen_compl, hxK, ?_⟩
        intro φ hφ0 _ y hyK
        dsimp only [blend, zeroSec, ContinuousMap.coe_mk]
        have hyKc : y ∉ Kᶜ := not_not.mpr hyK
        rw [hφ0 y hyKc, Complex.ofReal_zero]
        have h00 : P.mix 0 0 (u.val y) (P.zero y) = P.zero y := by
          rcases hP with ⟨V, _, _, _, _, _, _, hchart⟩
          rcases hchart y with ⟨O, e, d, _, hyO, _, _, hd0, _, hinv, hmix⟩
          have hpr : P.pr (u.val y) = y := u.property y
          have hmem : P.pr (u.val y) ∈ O := by rw [hpr]; exact hyO
          have hpr_m : P.pr (P.mix 0 0 (u.val y) (P.zero y)) = y := by
            rw [P.pr_mix _ _ _ _ (hpr.trans (P.pr_zero y).symm), hpr]
          have hmem_m : P.pr (P.mix 0 0 (u.val y) (P.zero y)) ∈ O := by rw [hpr_m]; exact hyO
          calc P.mix 0 0 (u.val y) (P.zero y)
              = d (P.pr (P.mix 0 0 (u.val y) (P.zero y)), e (P.mix 0 0 (u.val y) (P.zero y))) :=
                  (hinv _ hmem_m).symm
            _ = d (y, (0 : ℂ) • e (u.val y) + (0 : ℂ) • e (P.zero y)) := by
                  rw [hpr_m, hmix _ _ hmem (hpr.trans (P.pr_zero y).symm) 0 0]
            _ = d (y, 0) := by rw [zero_smul, zero_smul, add_zero]
            _ = P.zero y := hd0 y
        change P.mix 0 0 (u.val y) (P.zero y) ∈ W
        rw [h00]
        exact h0KW hyK
    choose U_kw hU_open hU_mem hU_prop using h_each
    classical
    let U_fn : Set C(X, P.space) → Set X := fun kw => if h : kw ∈ S then U_kw kw h else univ
    let O_all : Set X := ⋂ kw ∈ S, U_fn kw
    have hO_all_open : IsOpen O_all := hS_fin.isOpen_biInter (fun kw hkw => by
      dsimp only [U_fn]; rw [dif_pos hkw]; exact hU_open kw hkw)
    have hxO_all : x ∈ O_all := mem_biInter (fun kw hkw => by
      dsimp only [U_fn]; rw [dif_pos hkw]; exact hU_mem kw hkw)
    rcases exists_bump_in_open hO_all_open hxO_all with ⟨U, φ, _, _, hclU, hφx, hφ0, hφI⟩
    let φC : C(X, ℂ) := ⟨fun y => (φ y : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
    let uφ : Sec P := blend P φC 0 u (zeroSec P)
    have huφ_B : uφ.val ∈ ⋂₀ S := by
      intro kw hkw
      refine hU_prop kw hkw φ ?_ hφI
      intro y hy
      exact hφ0 y (fun hyU => by
        have hmem := mem_iInter₂.mp (hclU (subset_closure hyU)) kw hkw
        dsimp only [U_fn] at hmem
        rw [dif_pos hkw] at hmem
        exact hy hmem)
    have huφ_V : uφ.val ∈ V_open := hBV huφ_B
    have hHuφ_W₂ : (H uφ).val x ∈ W₂ := by
      have : uφ ∈ Subtype.val ⁻¹' V_open := huφ_V
      rw [hV_eq] at this
      exact this
    have hHuφ_eq : (H uφ).val x = (H u).val x := by
      have hlin := congrArg (fun f : Sec Q => f.val x) (hH φC 0 u (zeroSec P))
      dsimp only [uφ, blend, ContinuousMap.coe_mk] at hlin ⊢
      rw [hlin]
      change Q.mix (φ x : ℂ) 0 ((H u).val x) ((H (zeroSec P)).val x) = (H u).val x
      rw [hφx, Complex.ofReal_one]
      exact Q.mix_left _ _ (((H u).property x).trans ((H (zeroSec P)).property x).symm)
    rw [hHuφ_eq] at hHuφ_W₂
    exact Set.disjoint_left.mp hdisj hHuW₁ hHuφ_W₂
  -- From (H u).val x = Q.zero x and H u = blend Q 1 (-1) (H s) (H t), deduce (H s).val x = (H t).val x
  have hlin := congrArg (fun f : Sec Q => f.val x) (hH 1 (-1) s t)
  dsimp only [u, blend, ContinuousMap.coe_mk] at hHu_x hlin
  rw [hlin] at hHu_x
  rcases hQ with ⟨V, _, _, _, _, _, _, hchart⟩
  rcases hchart x with ⟨O, e, d, _, hxO, _, _, hd0, hpr_e, hinv, hmix⟩
  have hprs : Q.pr ((H s).val x) = x := (H s).property x
  have hprt : Q.pr ((H t).val x) = x := (H t).property x
  have hmems : Q.pr ((H s).val x) ∈ O := by rw [hprs]; exact hxO
  have hmemt : Q.pr ((H t).val x) ∈ O := by rw [hprt]; exact hxO
  have he0 : e (Q.zero x) = 0 := by rw [← hd0 x]; exact (hpr_e x hxO 0).2
  have he_eq : e ((H s).val x) = e ((H t).val x) := by
    have h1 := congrArg e hHu_x
    change e (Q.mix 1 (-1) ((H s).val x) ((H t).val x)) = e (Q.zero x) at h1
    rw [hmix _ _ hmems (hprs.trans hprt.symm) 1 (-1), he0, one_smul, neg_one_smul] at h1
    exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
  calc (H s).val x
      = d (Q.pr ((H s).val x), e ((H s).val x)) := (hinv _ hmems).symm
    _ = d (Q.pr ((H t).val x), e ((H t).val x)) := by rw [hprs, hprt, he_eq]
    _ = (H t).val x := hinv _ hmemt

private lemma sectionIso_to_bundleIso {X : TopCat.{u}} [CompactSpace X] [T2Space X]
    {P Q : BundleData X} (hP : IsBundle P) (hQ : IsBundle Q)
    (H : Sec P ≃ₜ Sec Q) (hH : SectionLinear (P := P) (Q := Q) H) :
    BundleIso P Q := by
  -- Define pointwise map h : P.space → Q.space
  let extP : P.space → Sec P := fun p => Classical.choose (exists_sec_through P hP p)
  have hextP : ∀ p, (extP p).val (P.pr p) = p := fun p => Classical.choose_spec (exists_sec_through P hP p)
  let h : P.space → Q.space := fun p => (H (extP p)).val (P.pr p)
  have hh_sec : ∀ (s : Sec P) (x : X), h (s.val x) = (H s).val x := by
    intro s x
    dsimp only [h]
    rw [s.property x]
    have hp : (extP (s.val x)).val x = s.val x := by
      have h1 := hextP (s.val x)
      rwa [s.property x] at h1
    exact sectionLinear_local hP hQ H hH (extP (s.val x)) s x hp
  have hh_pr : ∀ p, Q.pr (h p) = P.pr p := fun p => (H (extP p)).property (P.pr p)
  have hh_mix : ∀ p q, P.pr p = P.pr q → ∀ a b, h (P.mix a b p q) = Q.mix a b (h p) (h q) := by
    intro p q hpq a b
    let s := extP p
    let t := extP q
    have hs : s.val (P.pr p) = p := hextP p
    have ht : t.val (P.pr p) = q := by rw [hpq]; exact hextP q
    have h1 := hh_sec (blend P (ContinuousMap.const X a) (ContinuousMap.const X b) s t) (P.pr p)
    have h2 : (blend P (ContinuousMap.const X a) (ContinuousMap.const X b) s t).val (P.pr p) = P.mix a b p q := by
      change P.mix a b (s.val (P.pr p)) (t.val (P.pr p)) = P.mix a b p q
      rw [hs, ht]
    rw [h2, hH (ContinuousMap.const X a) (ContinuousMap.const X b) s t] at h1
    rw [h1]
    change Q.mix a b ((H s).val (P.pr p)) ((H t).val (P.pr p)) = Q.mix a b (h p) (h q)
    rw [← hh_sec s (P.pr p), ← hh_sec t (P.pr p), hs, ht]
  -- Define inverse map hinv : Q.space → P.space
  have hHsymm : SectionLinear (P := Q) (Q := P) H.symm := sectionLinear_symm H hH
  let extQ : Q.space → Sec Q := fun q => Classical.choose (exists_sec_through Q hQ q)
  have hextQ : ∀ q, (extQ q).val (Q.pr q) = q := fun q => Classical.choose_spec (exists_sec_through Q hQ q)
  let hinv : Q.space → P.space := fun q => (H.symm (extQ q)).val (Q.pr q)
  have hhinv_sec : ∀ (t : Sec Q) (x : X), hinv (t.val x) = (H.symm t).val x := by
    intro t x
    dsimp only [hinv]
    rw [t.property x]
    have hq : (extQ (t.val x)).val x = t.val x := by
      have h1 := hextQ (t.val x)
      rwa [t.property x] at h1
    exact sectionLinear_local hQ hP H.symm hHsymm (extQ (t.val x)) t x hq
  have hleft : Function.LeftInverse hinv h := by
    intro p
    have h1 := hhinv_sec (H (extP p)) (P.pr p)
    rw [H.symm_apply_apply, hextP p] at h1
    exact h1
  have hright : Function.RightInverse hinv h := by
    intro q
    have h1 := hh_sec (H.symm (extQ q)) (Q.pr q)
    rw [H.apply_symm_apply, hextQ q] at h1
    exact h1
  -- Continuity of h (and symmetrically hinv)
  have hcont_gen : ∀ {P' Q' : BundleData X} (hP' : IsBundle P')
      (H' : Sec P' ≃ₜ Sec Q') (f : P'.space → Q'.space),
      (∀ (s : Sec P') (x : X), f (s.val x) = (H' s).val x) → Continuous f := by
    intro P' Q' hP' H' f hf_sec
    rw [continuous_iff_continuousAt]
    intro p0
    rcases hP' with ⟨V, _, _, _, _, _, _, hchart⟩
    rcases hchart (P'.pr p0) with ⟨O, e, d, hO, hxO, he_cont, hd_cont, hd0, hpr_e, hinv_d, _⟩
    rcases exists_bump_on_open hO hxO with ⟨U₁, U₂, φ, hU₁, hxU₁, _, hclU₁, hclU₂, hφ1, hφ0⟩
    let Wp : Set P'.space := P'.pr ⁻¹' U₁
    have hWp_open : IsOpen Wp := hU₁.preimage P'.pr.continuous
    have hp0Wp : p0 ∈ Wp := hxU₁
    -- Define continuous map Φ : Wp → Sec P'
    let F : Wp × X → P'.space := fun q => d (q.2, (φ q.2 : ℂ) • e q.1.val)
    have hF_cont : Continuous F := by
      have hopen1 : IsOpen (univ ×ˢ O : Set (Wp × X)) := isOpen_univ.prod hO
      have hopen2 : IsOpen (univ ×ˢ (closure U₂)ᶜ : Set (Wp × X)) :=
        isOpen_univ.prod isClosed_closure.isOpen_compl
      have hcov : (univ ×ˢ O : Set (Wp × X)) ∪ (univ ×ˢ (closure U₂)ᶜ) = univ := by
        ext ⟨q, y⟩; simp only [mem_union, mem_prod, mem_univ, true_and, mem_compl_iff, iff_true]
        by_cases hy : y ∈ closure U₂
        · exact Or.inl (hclU₂ hy)
        · exact Or.inr hy
      rw [← continuousOn_univ, ← hcov]
      refine ContinuousOn.union_of_isOpen ?_ ?_ hopen1 hopen2
      · have he_sub : Continuous (fun q : Wp => e q.val) := by
          have hmaps : MapsTo (fun q : Wp => q.val) univ (P'.pr ⁻¹' O) := fun q _ =>
            hclU₂ (subset_closure (hclU₁ (subset_closure q.property)))
          rw [← continuousOn_univ]
          exact he_cont.comp continuous_subtype_val.continuousOn hmaps
        have hpair : ContinuousOn (fun q : Wp × X => (q.2, (φ q.2 : ℂ) • e q.1.val)) (univ ×ˢ O) :=
          continuous_snd.continuousOn.prodMk
            (((Complex.continuous_ofReal.comp (φ.continuous.comp continuous_snd)).smul
              (he_sub.comp continuous_fst)).continuousOn)
        have hmaps : MapsTo (fun q : Wp × X => (q.2, (φ q.2 : ℂ) • e q.1.val))
            (univ ×ˢ O) (O ×ˢ univ) := fun q hq => ⟨hq.2, trivial⟩
        exact hd_cont.comp hpair hmaps
      · refine (P'.zero.continuous.comp continuous_snd).continuousOn.congr ?_
        intro q hq
        have hyU₂ : q.2 ∉ U₂ := fun h => hq.2 (subset_closure h)
        dsimp only [F, Function.comp_apply]
        rw [hφ0 q.2 hyU₂, Complex.ofReal_zero, zero_smul, hd0 q.2]
    let Φ_raw : Wp → C(X, P'.space) := fun q => ⟨fun y => F (q, y), hF_cont.comp (continuous_const.prodMk continuous_id)⟩
    have hΦ_raw_cont : Continuous Φ_raw := ContinuousMap.continuous_of_continuous_uncurry Φ_raw hF_cont
    let Φ : Wp → Sec P' := fun q => ⟨Φ_raw q, fun y => by
      dsimp only [Φ_raw, F, ContinuousMap.coe_mk]
      by_cases hy : y ∈ O
      · exact (hpr_e y hy _).1
      · have hyU₂ : y ∉ U₂ := fun h => hy (hclU₂ (subset_closure h))
        rw [hφ0 y hyU₂, Complex.ofReal_zero, zero_smul, hd0 y, P'.pr_zero y]⟩
    have hΦ_cont : Continuous Φ := hΦ_raw_cont.subtype_mk _
    have hcomp_cont : Continuous (fun q : Wp => (H' (Φ q)).val (P'.pr q.1)) :=
      continuous_eval.comp ((continuous_subtype_val.comp (H'.continuous.comp hΦ_cont)).prodMk
        (P'.pr.continuous.comp continuous_subtype_val))
    have hagree : ∀ q : Wp, f q.1 = (H' (Φ q)).val (P'.pr q.1) := by
      intro q
      have hval : (Φ q).val (P'.pr q.1) = q.1 := by
        dsimp only [Φ, Φ_raw, F, ContinuousMap.coe_mk]
        rw [hφ1 (P'.pr q.1) q.2, Complex.ofReal_one, one_smul]
        exact hinv_d q.1 (hclU₂ (subset_closure (hclU₁ (subset_closure q.2))))
      have hsec := hf_sec (Φ q) (P'.pr q.1)
      rwa [hval] at hsec
    have hcont_on : ContinuousOn f Wp := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hcomp_cont.congr (fun q => (hagree q).symm)
    exact hcont_on.continuousAt (hWp_open.mem_nhds hp0Wp)
  have hh_cont : Continuous h := hcont_gen hP H h hh_sec
  have hhinv_cont : Continuous hinv := hcont_gen hQ H.symm hinv hhinv_sec
  exact ⟨⟨⟨h, hinv, hleft, hright⟩, hh_cont, hhinv_cont⟩, hh_pr, hh_mix⟩

private lemma bundleIso_to_sectionIso {X : TopCat.{u}} {P Q : BundleData X}
    (hB : BundleIso P Q) : SectionIso P Q := by
  rcases hB with ⟨h, hpr, hmix⟩
  let hC : C(P.space, Q.space) := ⟨h, h.continuous⟩
  let hCinv : C(Q.space, P.space) := ⟨h.symm, h.symm.continuous⟩
  let toF : Sec P → Sec Q := fun s =>
    ⟨hC.comp s.val, fun x => (hpr (s.val x)).trans (s.property x)⟩
  let invF : Sec Q → Sec P := fun t =>
    ⟨hCinv.comp t.val, fun x => by
      have h1 := hpr (h.symm (t.val x))
      rw [h.apply_symm_apply] at h1
      exact h1.symm.trans (t.property x)⟩
  have hleft : Function.LeftInverse invF toF := fun s => by
    apply Subtype.ext; ext x
    exact h.symm_apply_apply (s.val x)
  have hright : Function.RightInverse invF toF := fun t => by
    apply Subtype.ext; ext x
    exact h.apply_symm_apply (t.val x)
  have hcont_to : Continuous toF :=
    ((ContinuousMap.continuous_postcomp hC).comp continuous_subtype_val).subtype_mk _
  have hcont_inv : Continuous invF :=
    ((ContinuousMap.continuous_postcomp hCinv).comp continuous_subtype_val).subtype_mk _
  refine ⟨⟨⟨toF, invF, hleft, hright⟩, hcont_to, hcont_inv⟩, ?_⟩
  intro a b s t
  apply Subtype.ext; ext x
  exact hmix (s.val x) (t.val x) ((s.property x).trans (t.property x).symm) (a x) (b x)

end OMA_mo_366891

theorem OMA.solution : type_of% @OMA.S_mo_366891.main := by
  refine ⟨?_, OMA_mo_366891.infiniteFiber_proof, OMA_mo_366891.sameSmoothModule_proof,
    OMA_mo_366891.not_familyMap_proof⟩
  intro X _ _ P Q hP hQ
  exact ⟨OMA_mo_366891.bundleIso_to_sectionIso,
    fun ⟨H, hH⟩ => OMA_mo_366891.sectionIso_to_bundleIso hP hQ H hH⟩
