import OMAStatements.S_mo_275930
import Mathlib

namespace OMA_H_S
open OMA.S_mo_275930 GromovHausdorff

lemma part1 (M : Set GHSpace) (hM : IsCompact (closure M)) : ∃ D : ℝ, ∀ (X : Type) [MetricSpace X] [CompactSpace X]
      [Nonempty X], toGHSpace X ∈ M → Metric.diam (Set.univ : Set X) ≤ D := by
  obtain ⟨C, hC⟩ := (hM.isBounded.subset subset_closure).subset_closedBall (toGHSpace PUnit.{1})
  refine ⟨2 * (C + 1), fun X _ _ _ hX => ?_⟩
  have h1 : ghDist X PUnit.{1} ≤ C := by
    have := hC hX
    exact this
  have h2 := hausdorffDist_optimal (X := X) (Y := PUnit.{1})
  have hfin : Metric.hausdorffEDist (Set.range (optimalGHInjl X PUnit.{1})) (Set.range (optimalGHInjr X PUnit.{1})) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.range_nonempty _) (Set.range_nonempty _)
      (isCompact_range (isometry_optimalGHInjl X PUnit.{1}).continuous).isBounded
      (isCompact_range (isometry_optimalGHInjr X PUnit.{1}).continuous).isBounded
  have h3 : ∀ x : X, dist (optimalGHInjl X PUnit.{1} x) (optimalGHInjr X PUnit.{1} PUnit.unit) < C + 1 := by
    intro x
    obtain ⟨y, ⟨u, rfl⟩, hy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (r := C + 1)
      (Set.mem_range_self (f := optimalGHInjl X PUnit.{1}) x) (by rw [h2]; linarith) hfin
    exact hy
  have hC0 : 0 ≤ C + 1 := le_trans dist_nonneg (h3 (Classical.arbitrary X)).le
  apply Metric.diam_le_of_forall_dist_le (by linarith)
  intro x _ y _
  rw [← (isometry_optimalGHInjl X PUnit.{1}).dist_eq]
  have := dist_triangle_right (optimalGHInjl X PUnit.{1} x) (optimalGHInjl X PUnit.{1} y) (optimalGHInjr X PUnit.{1} PUnit.unit)
  linarith [h3 x, h3 y]

lemma circ (a : ℝ) [Fact (0 < a)] : LocallyIsometric (AddCircle a) ℝ := by
  intro x
  have ha : 0 < a := Fact.out
  let f : AddCircle a → ℝ := fun p => (AddCircle.equivIco a (-(a/2)) (p - x) : ℝ)
  have hf : ∀ p, ((f p : ℝ) : AddCircle a) = p - x := fun p =>
    (AddCircle.equivIco a (-(a/2))).symm_apply_apply (p - x)
  have hn : ∀ t : ℝ, |t| ≤ a/2 → ‖(t : AddCircle a)‖ = |t| := by
    intro t ht
    rw [AddCircle.norm_coe_eq_abs_iff a ha.ne', abs_of_pos ha]
    exact ht
  have hfa : ∀ p, |f p| ≤ a/2 := by
    intro p
    have := (AddCircle.equivIco a (-(a/2)) (p - x)).2
    rw [abs_le]
    exact ⟨this.1, by have := this.2; simp only [f]; linarith⟩
  have hfn : ∀ p, |f p| = dist p x := by
    intro p
    rw [dist_eq_norm, ← hf p, hn _ (hfa p)]
  have hfx : f x = 0 := by
    have := hfn x
    rwa [dist_self, abs_eq_zero] at this
  refine ⟨a/4, f, by linarith, ?_, ?_⟩
  · intro p hp q hq
    rw [Metric.mem_ball, ← hfn] at hp hq
    have h : |f p - f q| ≤ a/2 := by
      have := abs_sub (f p) (f q)
      linarith
    have e : p - q = ((f p - f q : ℝ) : AddCircle a) := by
      rw [AddCircle.coe_sub, hf, hf]; abel
    rw [Real.dist_eq, dist_eq_norm p q, e, hn _ h]
  · intro y hy
    rw [hfx, Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    have hfy : f (x + (y : AddCircle a)) = y := by
      have hm : y ∈ Set.Ico (-(a/2)) (-(a/2) + a) := by
        rw [abs_lt] at hy
        constructor <;> linarith [hy.1, hy.2]
      simp only [f, add_sub_cancel_left]
      rw [AddCircle.equivIco_coe_eq hm]
    refine ⟨x + (y : AddCircle a), ?_, hfy⟩
    rw [Metric.mem_ball, ← hfn, hfy]
    exact hy

lemma pd (X Y : Type) [PseudoMetricSpace X] [PseudoMetricSpace Y] (p q : WithLp 2 (X × Y)) :
    dist p q = Real.sqrt (dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num), Real.sqrt_eq_rpow]
  norm_num

lemma prod (X Y X' Y' : Type) [MetricSpace X] [MetricSpace Y] [MetricSpace X'] [MetricSpace Y']
    (h1 : LocallyIsometric X X') (h2 : LocallyIsometric Y Y') : LocallyIsometric (RProd X Y) (RProd X' Y') := by
  intro x
  obtain ⟨r, f, hr, hf, hfs⟩ := h1 x.fst
  obtain ⟨s, g, hs, hg, hgs⟩ := h2 x.snd
  have c1 : ∀ p q : RProd X Y, dist p.fst q.fst ≤ dist p q := by
    intro p q
    rw [OMA_H_S.pd]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have c2 : ∀ p q : RProd X Y, dist p.snd q.snd ≤ dist p q := by
    intro p q
    rw [OMA_H_S.pd]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have d1 : ∀ p q : RProd X' Y', dist p.fst q.fst ≤ dist p q := by
    intro p q
    rw [OMA_H_S.pd]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have d2 : ∀ p q : RProd X' Y', dist p.snd q.snd ≤ dist p q := by
    intro p q
    rw [OMA_H_S.pd]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  let F : RProd X Y → RProd X' Y' := fun p => WithLp.toLp 2 (f p.fst, g p.snd)
  have key : ∀ p q : RProd X Y, p.fst ∈ Metric.ball x.fst r → q.fst ∈ Metric.ball x.fst r →
      p.snd ∈ Metric.ball x.snd s → q.snd ∈ Metric.ball x.snd s → dist (F p) (F q) = dist p q := by
    intro p q a b c d
    rw [OMA_H_S.pd, OMA_H_S.pd]
    show Real.sqrt (dist (f p.fst) (f q.fst) ^ 2 + dist (g p.snd) (g q.snd) ^ 2) = _
    rw [hf _ a _ b, hg _ c _ d]
  refine ⟨min r s, F, lt_min hr hs, ?_, ?_⟩
  · intro p hp q hq
    rw [Metric.mem_ball] at hp hq
    exact key p q ((c1 p x).trans_lt (hp.trans_le (min_le_left _ _)))
      ((c1 q x).trans_lt (hq.trans_le (min_le_left _ _)))
      ((c2 p x).trans_lt (hp.trans_le (min_le_right _ _)))
      ((c2 q x).trans_lt (hq.trans_le (min_le_right _ _)))
  · intro y hy
    rw [Metric.mem_ball] at hy
    obtain ⟨p1, hp1, e1⟩ := hfs (show y.fst ∈ Metric.ball (f x.fst) r from
      (d1 y (F x)).trans_lt (hy.trans_le (min_le_left _ _)))
    obtain ⟨p2, hp2, e2⟩ := hgs (show y.snd ∈ Metric.ball (g x.snd) s from
      (d2 y (F x)).trans_lt (hy.trans_le (min_le_right _ _)))
    have e : F (WithLp.toLp 2 (p1, p2)) = y := by
      show WithLp.toLp 2 (f p1, g p2) = y
      rw [e1, e2]
      rfl
    refine ⟨WithLp.toLp 2 (p1, p2), ?_, e⟩
    rw [Metric.mem_ball, ← key (WithLp.toLp 2 (p1, p2)) x hp1 (Metric.mem_ball_self hr) hp2 (Metric.mem_ball_self hs), e]
    exact hy

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_275930.main := by
  refine ⟨OMA_H_S.part1, ?_, ?_⟩
  · intro S _ _ _ hS
    constructor
    · intro a _ _
      refine ⟨OMA_H_S.prod _ _ _ _ hS (OMA_H_S.prod _ _ _ _ (OMA_H_S.circ a) (OMA_H_S.circ a⁻¹)), ?_⟩
      have ha : 0 < a := Fact.out
      rw [← Set.univ_prod_univ, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
        AddCircle.measure_univ, AddCircle.measure_univ, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
        ENNReal.ofReal_one]
    · rintro ⟨K, hK, h⟩
      obtain ⟨D, hD⟩ := OMA_H_S.part1 K (by rw [hK.isClosed.closure_eq]; exact hK)
      set a : ℝ := 2 * |D| + 2 with haD
      have ha : 0 < a := by positivity
      haveI : Fact (0 < a) := ⟨ha⟩
      haveI : Fact (0 < a⁻¹) := ⟨inv_pos.2 ha⟩
      have h1 := hD (OMA.S_mo_275930.RProd S (OMA.S_mo_275930.Torus a)) (h a)
      let s : S := Classical.arbitrary S
      let u : OMA.S_mo_275930.RProd S (OMA.S_mo_275930.Torus a) := WithLp.toLp 2 (s, WithLp.toLp 2 (((a/2 : ℝ) : AddCircle a), 0))
      let v : OMA.S_mo_275930.RProd S (OMA.S_mo_275930.Torus a) := WithLp.toLp 2 (s, WithLp.toLp 2 (0, 0))
      have h2 := Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ u) (Set.mem_univ v)
      have h3 : dist u v = a/2 := by
        have : ‖((a/2 : ℝ) : AddCircle a)‖ = a/2 := by
          rw [AddCircle.norm_half_period_eq, abs_of_pos ha]
        have e1 : dist u v = Real.sqrt (dist s s ^ 2 + dist (WithLp.toLp 2 (((a/2 : ℝ) : AddCircle a), (0 : AddCircle a⁻¹))) (WithLp.toLp 2 ((0 : AddCircle a), (0 : AddCircle a⁻¹))) ^ 2) := OMA_H_S.pd _ _ u v
        have e2 : dist (WithLp.toLp 2 (((a/2 : ℝ) : AddCircle a), (0 : AddCircle a⁻¹))) (WithLp.toLp 2 ((0 : AddCircle a), (0 : AddCircle a⁻¹))) = a/2 := by
          rw [OMA_H_S.pd]
          show Real.sqrt (dist ((a/2 : ℝ) : AddCircle a) 0 ^ 2 + dist (0 : AddCircle a⁻¹) 0 ^ 2) = a/2
          rw [dist_self, dist_zero_right, this, show (a/2)^2 + (0:ℝ)^2 = (a/2)^2 by ring, Real.sqrt_sq (by positivity)]
        rw [e1, e2, dist_self, show (0:ℝ)^2 + (a/2)^2 = (a/2)^2 by ring, Real.sqrt_sq (by positivity)]
      have := le_abs_self D
      linarith
  · set t : ℂ := ⟨1/3, 2⟩ with ht
    refine ⟨t, by norm_num [ht], AddSubgroup.closure {1, t}, rfl, ?_, ?_⟩
    · rintro ⟨c, hc, h⟩
      have mem : ∀ z, z ∈ AddSubgroup.closure {1, t} ↔ ∃ m n : ℤ, (m:ℂ) + n * t = z := by
        intro z
        rw [AddSubgroup.mem_closure_pair]
        simp [zsmul_eq_mul]
      have memc : ∀ z, z ∈ OMA.S_mo_275930.conjLattice (AddSubgroup.closure {1, t}) ↔
          ∃ m n : ℤ, (m:ℂ) + n * (starRingEnd ℂ) t = z := by
        intro z
        unfold OMA.S_mo_275930.conjLattice
        rw [AddSubgroup.mem_map]
        constructor
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨m, n, rfl⟩ := (mem w).1 hw
          exact ⟨m, n, by simp⟩
        · rintro ⟨m, n, rfl⟩
          exact ⟨_, (mem _).2 ⟨m, n, rfl⟩, by simp⟩
      have nsq : ∀ m n : ℤ, Complex.normSq ((m:ℂ) + n * t) = ((m:ℝ) + n/3)^2 + 4 * (n:ℝ)^2 := by
        intro m n
        simp [Complex.normSq_apply, ht]
        ring
      have nsqc : ∀ m n : ℤ, Complex.normSq ((m:ℂ) + n * (starRingEnd ℂ) t) = ((m:ℝ) + n/3)^2 + 4 * (n:ℝ)^2 := by
        intro m n
        simp [Complex.normSq_apply, ht]
        ring
      have low : ∀ m n : ℤ, ((m:ℂ) + n * t ≠ 0) → 1 ≤ ((m:ℝ) + n/3)^2 + 4 * (n:ℝ)^2 := by
        intro m n hne
        by_cases hn : n = 0
        · subst hn
          have hm : m ≠ 0 := by
            rintro rfl
            simp at hne
          have : (1:ℤ) ≤ m^2 := by
            have : 0 < m^2 := by positivity
            omega
          have : (1:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast this
          simpa using this
        · have : (1:ℤ) ≤ n^2 := by
            have : 0 < n^2 := by positivity
            omega
          have : (1:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast this
          nlinarith [sq_nonneg ((m:ℝ) + n/3)]
      obtain ⟨m, n, hmn⟩ := (memc (c * 1)).1 ((h 1).1 ((mem 1).2 ⟨1, 0, by simp⟩))
      rw [mul_one] at hmn
      have hinv : c⁻¹ ∈ AddSubgroup.closure {1, t} := by
        rw [h, mul_inv_cancel₀ hc]
        exact (memc 1).2 ⟨1, 0, by simp⟩
      obtain ⟨p, q, hpq⟩ := (mem _).1 hinv
      have A : 1 ≤ Complex.normSq c⁻¹ := by
        rw [← hpq, nsq]
        exact low p q (by rw [hpq]; exact inv_ne_zero hc)
      have B : Complex.normSq c = ((m:ℝ) + n/3)^2 + 4 * (n:ℝ)^2 := by rw [← hmn, nsqc]
      have C : 1 ≤ Complex.normSq c := by
        rw [B]
        apply low
        intro h0
        have : Complex.normSq ((m:ℂ) + n * t) = 0 := by rw [h0]; simp
        rw [nsq, ← B, Complex.normSq_eq_zero] at this
        exact hc this
      have E : Complex.normSq c ≤ 1 := by
        rw [map_inv₀] at A
        exact (one_le_inv₀ (lt_of_lt_of_le one_pos C)).1 A
      have hn : n = 0 := by
        by_contra hn
        have : (1:ℤ) ≤ n^2 := by
          have : 0 < n^2 := by positivity
          omega
        have : (1:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast this
        nlinarith [sq_nonneg ((m:ℝ) + n/3)]
      subst hn
      have hm2 : m^2 = 1 := by
        have : (m:ℝ)^2 = 1 := by
          have : Complex.normSq c = 1 := le_antisymm E C
          rw [this] at B
          simpa using B.symm
        exact_mod_cast this
      have hcm : c = (m:ℂ) := by simpa using hmn.symm
      obtain ⟨k, l, hkl⟩ := (memc (c * t)).1 ((h t).1 ((mem t).2 ⟨0, 1, by simp⟩))
      rw [hcm] at hkl
      have him := congrArg Complex.im hkl
      have hre := congrArg Complex.re hkl
      simp [ht] at him hre
      have hl : l = -m := by
        have : (l:ℝ) = -(m:ℝ) := by linarith
        exact_mod_cast this
      subst hl
      have : 3 * k = 2 * m := by
        have : 3 * (k:ℝ) = 2 * m := by push_cast at hre; linarith
        exact_mod_cast this
      rcases sq_eq_one_iff.1 hm2 with rfl | rfl <;> omega
    · set L := AddSubgroup.closure {1, t}
      let e : (ℂ ⧸ L) ≃+ (ℂ ⧸ OMA.S_mo_275930.conjLattice L) :=
        QuotientAddGroup.congr L (OMA.S_mo_275930.conjLattice L) (starRingAut : ℂ ≃+* ℂ).toAddEquiv rfl
      have hiso : Isometry (starRingEnd ℂ) := Complex.isometry_conj
      have hn : ∀ z : ℂ ⧸ L, ‖e z‖ = ‖z‖ := by
        intro z
        induction z using QuotientAddGroup.induction_on with
        | H z =>
          have : e (z : ℂ ⧸ L) = ((starRingEnd ℂ z : ℂ) : ℂ ⧸ OMA.S_mo_275930.conjLattice L) := rfl
          rw [this, QuotientAddGroup.norm_mk, QuotientAddGroup.norm_mk]
          exact Metric.infDist_image hiso
      let I : (ℂ ⧸ L) ≃ᵢ (ℂ ⧸ OMA.S_mo_275930.conjLattice L) :=
        { e.toEquiv with
          isometry_toFun := AddMonoidHomClass.isometry_of_norm e hn }
      refine ⟨⟨I⟩, fun S _ => ?_⟩
      let J : OMA.S_mo_275930.RProd S (ℂ ⧸ L) ≃ OMA.S_mo_275930.RProd S (ℂ ⧸ OMA.S_mo_275930.conjLattice L) :=
        (WithLp.equiv 2 _).trans (((Equiv.refl S).prodCongr I.toEquiv).trans (WithLp.equiv 2 _).symm)
      refine ⟨{ J with isometry_toFun := Isometry.of_dist_eq fun p q => ?_ }⟩
      refine (OMA_H_S.pd _ _ (J p) (J q)).trans (Eq.trans ?_ (OMA_H_S.pd _ _ p q).symm)
      show Real.sqrt (dist p.fst q.fst ^ 2 + dist (I p.snd) (I q.snd) ^ 2) = _
      rw [I.dist_eq]
