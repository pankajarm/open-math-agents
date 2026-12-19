import OMAStatements.S_mo_357694
import Mathlib
-- Credit: @pankajarm

namespace OMA.X286w1a
open Polynomial Set Topology OMA.S_mo_357694

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)

theorem compC (p : K[X]) (a b : K) :
    (p.comp (C a * X)).comp (C b * X) = p.comp (C (a * b) * X) := by
  rw [comp_assoc]
  congr 1
  simp only [mul_comp, C_comp, X_comp, C_mul]
  ring

theorem vzpow (q : K) (n : ℤ) : v (q ^ n) = v q ^ n := map_zpow₀ v q n

noncomputable def T (q : K) (hq : q ≠ 0) (n : ℤ) (x : Torus v) : Torus v :=
  ⟨fun p => x.val (p.comp (C (q ^ n) * X)), by
    obtain ⟨h1, h2, h3, h4, h5⟩ := x.2
    refine ⟨fun p => h1 _, fun c => by simp [C_comp, h2], fun p r => by simp [mul_comp, h3],
      fun p r => by simpa [add_comp] using h4 _ _, ?_⟩
    simp only [X_comp]
    rw [h3, h2]
    have : 0 < v (q ^ n) := v.pos (zpow_ne_zero n hq)
    positivity⟩

theorem T_val (q : K) (hq : q ≠ 0) (n : ℤ) (x : Torus v) (p : K[X]) :
    (T v q hq n x).val p = x.val (p.comp (C (q ^ n) * X)) := rfl

theorem T_T (q : K) (hq : q ≠ 0) (m n : ℤ) (x : Torus v) :
    T v q hq m (T v q hq n x) = T v q hq (m + n) x := by
  apply Subtype.ext; funext p
  simp only [T_val, compC, ← zpow_add₀ hq]

theorem T_zero (q : K) (hq : q ≠ 0) (x : Torus v) : T v q hq 0 x = x := by
  apply Subtype.ext; funext p
  simp [T_val]

theorem T_cont (q : K) (hq : q ≠ 0) (n : ℤ) : Continuous (T v q hq n) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun p => (continuous_apply _).comp continuous_subtype_val

theorem T_X (q : K) (hq : q ≠ 0) (n : ℤ) (x : Torus v) :
    (T v q hq n x).val X = v q ^ n * x.val X := by
  rw [T_val, X_comp, x.2.2.2.1, x.2.2.1, vzpow]

theorem trop_T (q : K) (hq : q ≠ 0) (hq1 : v q < 1) (n : ℤ) (x : Torus v) :
    trop v q (T v q hq n x) = trop v q x + n := by
  have hv : 0 < v q := v.pos hq
  have hl : Real.log (v q) < 0 := Real.log_neg hv hq1
  have hx : 0 < x.val X := x.2.2.2.2.2
  unfold trop
  rw [T_X, Real.log_mul (zpow_ne_zero n hv.ne') hx.ne', Real.log_zpow, add_div,
    mul_div_cancel_right₀ _ hl.ne]
  ring

theorem trop_cont (q : K) : Continuous (trop v q) := by
  unfold trop
  apply Continuous.div_const
  apply Continuous.log
  · exact (continuous_apply X).comp continuous_subtype_val
  · intro x; exact x.2.2.2.2.2.ne'

theorem trop_surj (hna : IsNonarchimedean v) (q : K) (hq : q ≠ 0) (hq1 : v q < 1) :
    Function.Surjective (trop v q) := by
  intro s
  have hv : 0 < v q := v.pos hq
  have hl : Real.log (v q) < 0 := Real.log_neg hv hq1
  set c : ℝ := v q ^ s with hc
  have cpos : 0 < c := Real.rpow_pos_of_pos hv s
  let x : Torus v := ⟨fun p => p.gaussNorm v c, fun p => p.gaussNorm_nonneg v cpos.le,
    fun r => gaussNorm_C v c r, fun p r => gaussNorm_mul hna cpos p r,
    isNonarchimedean_gaussNorm v hna cpos.le, by
      show 0 < (X : K[X]).gaussNorm v c
      rw [← monomial_one_one_eq_X, gaussNorm_monomial]; simp [cpos]⟩
  refine ⟨x, ?_⟩
  show Real.log ((X : K[X]).gaussNorm v c) / Real.log (v q) = s
  rw [← monomial_one_one_eq_X, gaussNorm_monomial]
  simp only [map_one, pow_one, one_mul, hc]
  rw [Real.log_rpow hv, mul_div_cancel_right₀ _ hl.ne]


def Qs (q : K) (hq : q ≠ 0) : Setoid (Torus v) where
  r x y := ∃ n : ℤ, ∀ p, y.val p = x.val (p.comp (C (q ^ n) * X))
  iseqv := by
    have key : ∀ x y : Torus v, (∃ n : ℤ, ∀ p, y.val p = x.val (p.comp (C (q ^ n) * X))) ↔
        ∃ n : ℤ, y = T v q hq n x := fun x y =>
      ⟨fun ⟨n, h⟩ => ⟨n, Subtype.ext (funext h)⟩, fun ⟨n, h⟩ => ⟨n, fun p => by rw [h]; rfl⟩⟩
    refine ⟨fun x => (key x x).mpr ⟨0, (T_zero v q hq x).symm⟩, fun {x y} h => ?_,
      fun {x y z} h1 h2 => ?_⟩
    · obtain ⟨n, hn⟩ := (key x y).mp h
      refine (key y x).mpr ⟨-n, ?_⟩
      rw [hn, T_T, neg_add_cancel, T_zero]
    · obtain ⟨n, hn⟩ := (key x y).mp h1
      obtain ⟨m, hm⟩ := (key y z).mp h2
      refine (key x z).mpr ⟨m + n, ?_⟩
      rw [hm, hn, T_T]

theorem Qs_iff (q : K) (hq : q ≠ 0) (x y : Torus v) :
    (Qs v q hq).r x y ↔ ∃ n : ℤ, y = T v q hq n x :=
  ⟨fun ⟨n, h⟩ => ⟨n, Subtype.ext (funext h)⟩, fun ⟨n, h⟩ => ⟨n, fun p => by rw [h]; rfl⟩⟩

theorem mkT (q : K) (hq : q ≠ 0) (n : ℤ) (x : Torus v) :
    Quotient.mk (Qs v q hq) (T v q hq n x) = Quotient.mk (Qs v q hq) x := by
  apply Quotient.sound
  show (Qs v q hq).r _ _
  rw [Qs_iff]
  exact ⟨-n, by rw [T_T, neg_add_cancel, T_zero]⟩

theorem base_int (t : ℝ) (n : ℤ) : base (t + n) = base t := by
  unfold base
  rw [AddCircle.coe_add, add_eq_left]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp⟩

theorem mk_open (q : K) (hq : q ≠ 0) : IsOpenMap (Quotient.mk (Qs v q hq)) := by
  intro U hU
  have e : Quotient.mk (Qs v q hq) ⁻¹' (Quotient.mk (Qs v q hq) '' U) =
      ⋃ n : ℤ, T v q hq n ⁻¹' U := by
    ext y
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨x, hxU, hxy⟩
      obtain ⟨n, hn⟩ := (Qs_iff v q hq x y).mp (Quotient.exact hxy)
      refine ⟨-n, ?_⟩
      rw [hn, T_T, neg_add_cancel, T_zero]
      exact hxU
    · rintro ⟨n, hn⟩
      exact ⟨_, hn, mkT v q hq n y⟩
  show IsOpen (Quotient.mk (Qs v q hq) ⁻¹' (Quotient.mk (Qs v q hq) '' U))
  rw [e]
  exact isOpen_iUnion fun n => hU.preimage (T_cont v q hq n)

end OMA.X286w1a

open OMA.X286w1a Polynomial Set Topology OMA.S_mo_357694 in
theorem OMA.solution : type_of% @OMA.S_mo_357694.main := by
  intro K _ v hna q hq hq1
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  refine ⟨trop_cont v q, trop_surj v hna q hq hq1, Qs v q hq, fun x y => Iff.rfl, ?_⟩
  have hwd : ∀ x y : Torus v, (Qs v q hq).r x y → base (trop v q x) = base (trop v q y) := by
    intro x y h
    obtain ⟨n, rfl⟩ := (Qs_iff v q hq x y).mp h
    rw [trop_T v q hq hq1, base_int]
  have hbc : Continuous base := AddCircle.continuous_mk' (1 : ℝ)
  refine ⟨Quotient.lift (fun x => base (trop v q x)) (fun x y h => hwd x y h), ?_, ?_,
    fun x => rfl, ?_, ?_⟩
  · exact Continuous.quotient_lift (hbc.comp (trop_cont v q)) _
  · intro t
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨x, hx⟩ := trop_surj v hna q hq hq1 s
    exact ⟨Quotient.mk _ x, by show base (trop v q x) = _; rw [hx]; rfl⟩
  · intro t
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact ⟨s - 1/2, s, ⟨by linarith, by linarith⟩, rfl⟩
  · intro a
    have hso : IsOpen (strip v q a) := isOpen_Ioo.preimage (trop_cont v q)
    refine ⟨?_, ?_, ?_⟩
    · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (hbc.comp continuous_subtype_val) ?_
        (QuotientAddGroup.isOpenMap_coe.comp isOpen_Ioo.isOpenMap_subtype_val)
      rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self hx)
        (Ioo_subset_Ico_self hy)).mp h)
    · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_quotient_mk'.comp continuous_subtype_val) ?_
        ((mk_open v q hq).comp hso.isOpenMap_subtype_val)
      rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      obtain ⟨n, hn⟩ := (Qs_iff v q hq x y).mp (Quotient.exact h)
      have hx' : trop v q x ∈ Ioo a (a + 1) := hx
      have hy' : trop v q y ∈ Ioo a (a + 1) := hy
      rw [hn, trop_T v q hq hq1] at hy'
      have h1 : (-1 : ℝ) < n := by linarith [hx'.1, hx'.2, hy'.1, hy'.2]
      have h2 : (n : ℝ) < 1 := by linarith [hx'.1, hx'.2, hy'.1, hy'.2]
      have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < (1 : ℤ) := by exact_mod_cast h2
      have hn0 : n = 0 := by omega
      apply Subtype.ext
      show x = y
      rw [hn, hn0, T_zero]
    · ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨trop v q x, hx, rfl⟩
      · induction z using Quotient.inductionOn with
        | h x =>
        rintro ⟨s, hs, hse⟩
        have hse' : base s = base (trop v q x) := hse
        unfold base at hse'
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hse')
        simp only [zsmul_eq_mul, mul_one] at hk
        refine ⟨T v q hq (-k) x, ?_, mkT v q hq _ x⟩
        show trop v q (T v q hq (-k) x) ∈ Ioo a (a + 1)
        rw [trop_T v q hq hq1]
        have : trop v q x + ((-k : ℤ) : ℝ) = s := by push_cast; linarith
        rw [this]; exact hs
