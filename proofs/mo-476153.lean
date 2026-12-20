import OMAStatements.S_mo_476153
import Mathlib

-- Credit: @pankajarm
-- Disproof: for H = l2(N) with orthonormal basis (e_i), let A be the norm closure of the operators
-- supported on finitely many of the vectors e_(2i). Then A is a closed star subalgebra, A** is
-- isometric to B(H) (proved here directly, via a gliding hump estimate on functionals of A),
-- but the compact rank-one projection onto e_1 is not in A. Idea from the comments on the source.

open scoped InnerProductSpace
open InnerProductSpace Filter Topology

namespace X476

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def Pr (c : ℕ → H) (s : Finset ℕ) : H →L[ℂ] H :=
  ∑ i ∈ s, rankOne ℂ (c i) (c i)

theorem Pr_apply (c : ℕ → H) (s : Finset ℕ) (ξ : H) :
    Pr c s ξ = ∑ i ∈ s, ⟪c i, ξ⟫_ℂ • c i := by
  simp [Pr]

theorem inner_Pr_left (c : ℕ → H) (s : Finset ℕ) (u v : H) :
    ⟪Pr c s u, v⟫_ℂ = ⟪u, Pr c s v⟫_ℂ := by
  rw [Pr_apply, Pr_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, ← inner_conj_symm (c i) u, mul_comm]
  simp

theorem inner_c_sum {c : ℕ → H} (hc : Orthonormal ℂ c) (t : Finset ℕ) (l : ℕ → ℂ) (i : ℕ) :
    ⟪c i, ∑ j ∈ t, l j • c j⟫_ℂ = if i ∈ t then l i else 0 := by
  rw [inner_sum]
  have : ∀ j ∈ t, ⟪c i, l j • c j⟫_ℂ = if i = j then l j else 0 := by
    intro j _
    rw [inner_smul_right, orthonormal_iff_ite.mp hc i j]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]

theorem Pr_Pr_apply {c : ℕ → H} (hc : Orthonormal ℂ c) (s t : Finset ℕ) (ξ : H) :
    Pr c s (Pr c t ξ) = Pr c (s ∩ t) ξ := by
  rw [Pr_apply c t, Pr_apply, Pr_apply]
  simp_rw [inner_c_sum hc]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => i ∈ t)]
  rw [Finset.filter_mem_eq_inter]
  have h2 : ∑ x ∈ s.filter (fun i => i ∉ t), (if x ∈ t then ⟪c x, ξ⟫_ℂ else 0) • c x = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_filter] at hi
    simp [hi.2]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_inter] at hi
  simp [hi.2]

theorem Pr_mul_Pr {c : ℕ → H} (hc : Orthonormal ℂ c) (s t : Finset ℕ) :
    Pr c s * Pr c t = Pr c (s ∩ t) := by
  ext ξ
  exact Pr_Pr_apply hc s t ξ

theorem norm_Pr_apply_le {c : ℕ → H} (hc : Orthonormal ℂ c) (s : Finset ℕ) (ξ : H) :
    ‖Pr c s ξ‖ ≤ ‖ξ‖ := by
  have h1 : ‖Pr c s ξ‖ ^ 2 = RCLike.re ⟪ξ, Pr c s ξ⟫_ℂ := by
    rw [@norm_sq_eq_re_inner ℂ, inner_Pr_left, Pr_Pr_apply hc, Finset.inter_self]
  have h2 : RCLike.re ⟪ξ, Pr c s ξ⟫_ℂ ≤ ‖ξ‖ * ‖Pr c s ξ‖ := re_inner_le_norm _ _
  have h3 := norm_nonneg (Pr c s ξ)
  have h4 := norm_nonneg ξ
  nlinarith

theorem norm_Pr_le {c : ℕ → H} (hc : Orthonormal ℂ c) (s : Finset ℕ) : ‖Pr c s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
    rw [one_mul]; exact norm_Pr_apply_le hc s ξ

theorem inner_Pr_Pr_disj {c : ℕ → H} (hc : Orthonormal ℂ c) {s t : Finset ℕ}
    (h : Disjoint s t) (u v : H) : ⟪Pr c s u, Pr c t v⟫_ℂ = 0 := by
  rw [inner_Pr_left, Pr_Pr_apply hc, Finset.disjoint_iff_inter_eq_empty.mp h]
  simp [Pr]

theorem star_Pr (c : ℕ → H) (s : Finset ℕ) : star (Pr c s) = Pr c s := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  exact inner_Pr_left c s u v

theorem Pr_range_mul {c : ℕ → H} (hc : Orthonormal ℂ c) {N : ℕ} {s : Finset ℕ}
    (h : s ⊆ Finset.range N) : Pr c (Finset.range N) * Pr c s = Pr c s := by
  rw [Pr_mul_Pr hc, Finset.inter_eq_right.mpr h]

theorem mul_Pr_range {c : ℕ → H} (hc : Orthonormal ℂ c) {N : ℕ} {s : Finset ℕ}
    (h : s ⊆ Finset.range N) : Pr c s * Pr c (Finset.range N) = Pr c s := by
  rw [Pr_mul_Pr hc, Finset.inter_eq_left.mpr h]

/-- the algebra of operators supported on finitely many basis vectors -/
def Sset (c : ℕ → H) : Set (H →L[ℂ] H) :=
  {x | ∃ N, Pr c (Finset.range N) * x * Pr c (Finset.range N) = x}

theorem Pr_range_absorb {c : ℕ → H} (hc : Orthonormal ℂ c) {N M : ℕ} (h : N ≤ M) :
    Pr c (Finset.range M) * Pr c (Finset.range N) = Pr c (Finset.range N) :=
  Pr_range_mul hc (Finset.range_subset_range.mpr h)

theorem Pr_range_absorb' {c : ℕ → H} (hc : Orthonormal ℂ c) {N M : ℕ} (h : N ≤ M) :
    Pr c (Finset.range N) * Pr c (Finset.range M) = Pr c (Finset.range N) :=
  mul_Pr_range hc (Finset.range_subset_range.mpr h)

theorem Sset_mono {c : ℕ → H} (hc : Orthonormal ℂ c) {x : H →L[ℂ] H} {N M : ℕ} (h : N ≤ M)
    (hx : Pr c (Finset.range N) * x * Pr c (Finset.range N) = x) :
    Pr c (Finset.range M) * x * Pr c (Finset.range M) = x := by
  rw [← hx]
  simp only [mul_assoc]
  rw [Pr_range_absorb' hc h, ← mul_assoc, Pr_range_absorb hc h]

theorem PxP_mem {c : ℕ → H} (hc : Orthonormal ℂ c) (s t : Finset ℕ) (y : H →L[ℂ] H) :
    Pr c s * y * Pr c t ∈ Sset c := by
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range (s ∪ t)
  refine ⟨N, ?_⟩
  have hs : s ⊆ Finset.range N := fun i hi => hN (Finset.mem_union_left _ hi)
  have ht : t ⊆ Finset.range N := fun i hi => hN (Finset.mem_union_right _ hi)
  rw [← mul_assoc, ← mul_assoc, Pr_range_mul hc hs, mul_assoc, mul_Pr_range hc ht]

noncomputable def Salg {c : ℕ → H} (hc : Orthonormal ℂ c) :
    NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := Sset c
  add_mem' := by
    rintro x y ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, ?_⟩
    rw [mul_add, add_mul, Sset_mono hc (le_max_left N M) hN, Sset_mono hc (le_max_right N M) hM]
  zero_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x y ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, ?_⟩
    have h1 := Sset_mono hc (le_max_left N M) hN
    have h2 := Sset_mono hc (le_max_right N M) hM
    set P := Pr c (Finset.range (max N M))
    have hPP : P * P = P := by
      simp only [P]; rw [Pr_mul_Pr hc, Finset.inter_self]
    have e1 : P * x = x := by rw [← h1]; simp only [← mul_assoc, hPP]
    have e2 : y * P = y := by rw [← h2]; simp only [mul_assoc, hPP]
    rw [← mul_assoc, e1, mul_assoc, e2]
  smul_mem' := by
    rintro a x ⟨N, hN⟩
    refine ⟨N, ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, hN]
  star_mem' := by
    rintro x ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have := congrArg star hN
    rw [star_mul, star_mul, star_Pr, ← mul_assoc] at this
    exact this

theorem mem_Salg {c : ℕ → H} (hc : Orthonormal ℂ c) (x : H →L[ℂ] H) :
    x ∈ Salg hc ↔ x ∈ Sset c := Iff.rfl

section partB

variable {c : ℕ → H} (hc : Orthonormal ℂ c)

noncomputable abbrev FF : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) := (Salg hc).topologicalClosure

theorem mem_FF_of {hc : Orthonormal ℂ c} {x : H →L[ℂ] H} (hx : x ∈ Sset c) : x ∈ FF hc :=
  NonUnitalStarSubalgebra.le_topologicalClosure _ hx

noncomputable def elem (s t : Finset ℕ) (y : H →L[ℂ] H) : FF hc :=
  ⟨Pr c s * y * Pr c t, mem_FF_of (PxP_mem hc s t y)⟩

theorem coe_elem (s t : Finset ℕ) (y : H →L[ℂ] H) :
    ((elem hc s t y : FF hc) : H →L[ℂ] H) = Pr c s * y * Pr c t := rfl

theorem norm_FF (x : FF hc) : ‖x‖ = ‖(x : H →L[ℂ] H)‖ := rfl

theorem norm_PyP_le (hc : Orthonormal ℂ c) (s t : Finset ℕ) (y : H →L[ℂ] H) : ‖Pr c s * y * Pr c t‖ ≤ ‖y‖ := by
  calc ‖Pr c s * y * Pr c t‖ ≤ ‖Pr c s * y‖ * ‖Pr c t‖ := norm_mul_le _ _
    _ ≤ (‖Pr c s‖ * ‖y‖) * ‖Pr c t‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ (1 * ‖y‖) * 1 := by
        gcongr
        · exact norm_Pr_le hc s
        · exact norm_Pr_le hc t
    _ = ‖y‖ := by ring

theorem norm_elem_le (s t : Finset ℕ) (y : H →L[ℂ] H) : ‖elem hc s t y‖ ≤ ‖y‖ :=
  norm_PyP_le hc s t y

theorem elem_smul (s t : Finset ℕ) (a : ℂ) (y : H →L[ℂ] H) :
    elem hc s t (a • y) = a • elem hc s t y := by
  apply Subtype.ext
  simp [coe_elem, mul_smul_comm, smul_mul_assoc]

theorem orth_comb_norm (hc : Orthonormal ℂ c) {N : ℕ} {s : Finset ℕ} (hdisj : Disjoint (Finset.range N) s)
    (z w : H →L[ℂ] H) (hz : Pr c (Finset.range N) * z = z) (hw : Pr c s * w = w)
    (hz1 : ‖z‖ ≤ 1) (hw1 : ‖w‖ ≤ 1) (α β : ℝ) (hαβ : α ^ 2 + β ^ 2 = 1) :
    ‖(α : ℂ) • z + (β : ℂ) • w‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  rw [one_mul]
  have e1 : z ξ = Pr c (Finset.range N) (z ξ) := by
    conv_lhs => rw [← hz]
    rfl
  have e2 : w ξ = Pr c s (w ξ) := by
    conv_lhs => rw [← hw]
    rfl
  have horth : ⟪(α : ℂ) • z ξ, (β : ℂ) • w ξ⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, e1, e2, inner_Pr_Pr_disj hc hdisj]
    simp
  have hzξ : ‖z ξ‖ ≤ ‖ξ‖ := by
    calc _ ≤ ‖z‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖ξ‖ := by gcongr
      _ = ‖ξ‖ := one_mul _
  have hwξ : ‖w ξ‖ ≤ ‖ξ‖ := by
    calc _ ≤ ‖w‖ * ‖ξ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖ξ‖ := by gcongr
      _ = ‖ξ‖ := one_mul _
  have hsum := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hval : ((α : ℂ) • z + (β : ℂ) • w) ξ = (α : ℂ) • z ξ + (β : ℂ) • w ξ := rfl
  rw [hval]
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs] at hsum
  have hX := norm_nonneg ((α : ℂ) • z ξ + (β : ℂ) • w ξ)
  have hA : |α| * |α| = α ^ 2 := by rw [abs_mul_abs_self]; ring
  have hB : |β| * |β| = β ^ 2 := by rw [abs_mul_abs_self]; ring
  have h1 : |α| * ‖z ξ‖ * (|α| * ‖z ξ‖) ≤ α ^ 2 * ‖ξ‖ ^ 2 := by
    rw [show |α| * ‖z ξ‖ * (|α| * ‖z ξ‖) = (|α| * |α|) * ‖z ξ‖ ^ 2 by ring, hA]
    gcongr
  have h2 : |β| * ‖w ξ‖ * (|β| * ‖w ξ‖) ≤ β ^ 2 * ‖ξ‖ ^ 2 := by
    rw [show |β| * ‖w ξ‖ * (|β| * ‖w ξ‖) = (|β| * |β|) * ‖w ξ‖ ^ 2 by ring, hB]
    gcongr
  have hsq : ‖(α : ℂ) • z ξ + (β : ℂ) • w ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ hX (norm_nonneg ξ) two_ne_zero).mp hsq

theorem re_step (q : ℂ) (a β r : ℝ) (ha : RCLike.re q = a) (hr : r ^ 2 = a ^ 2 + β ^ 2)
    (hr0 : 0 < r) : RCLike.re (((a / r : ℝ) : ℂ) * q + ((β / r : ℝ) : ℂ) * (β : ℂ)) = r := by
  have : RCLike.re (((a / r : ℝ) : ℂ) * q + ((β / r : ℝ) : ℂ) * (β : ℂ)) =
      a / r * a + β / r * β := by
    rw [← ha]; simp
  rw [this]
  field_simp
  exact hr.symm

theorem phase_elem (h : FF hc →L[ℂ] ℂ) (s t : Finset ℕ) (y : H →L[ℂ] H) (hy : ‖y‖ ≤ 1)
    (hpos : 0 < ‖h (elem hc s t y)‖) : ∃ w : FF hc, Pr c s * (w : H →L[ℂ] H) = w ∧
      ‖w‖ ≤ 1 ∧ h w = ((‖h (elem hc s t y)‖ : ℝ) : ℂ) := by
  set q := h (elem hc s t y) with hq
  refine ⟨elem hc s t (((starRingEnd ℂ) q / (‖q‖ : ℂ)) • y), ?_, ?_, ?_⟩
  · rw [coe_elem, ← mul_assoc, ← mul_assoc, Pr_mul_Pr hc, Finset.inter_self]
  · refine (norm_elem_le hc _ _ _).trans ?_
    rw [norm_smul, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos, div_self hpos.ne', one_mul]
    exact hy
  · rw [elem_smul, map_smul, ← hq, smul_eq_mul]
    have hq0 : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    field_simp
    push_cast
    ring

theorem hump (h : FF hc →L[ℂ] ℂ) {δ : ℝ} (hδ : 0 < δ) : ∃ m : ℕ, ∀ s t : Finset ℕ,
    (∀ i ∈ s, m ≤ i) → ∀ y : H →L[ℂ] H, ‖y‖ ≤ 1 → ‖h (elem hc s t y)‖ ≤ δ := by
  by_contra hne
  push Not at hne
  have claim : ∀ k : ℕ, ∃ N : ℕ, ∃ z : FF hc,
      Pr c (Finset.range N) * (z : H →L[ℂ] H) = z ∧ ‖z‖ ≤ 1 ∧ 0 ≤ RCLike.re (h z) ∧
      (k : ℝ) * δ ^ 2 ≤ (RCLike.re (h z)) ^ 2 := by
    intro k
    induction k with
    | zero => exact ⟨0, 0, by simp, by simp, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨N, z, hzN, hz1, hzre, hzk⟩ := ih
      obtain ⟨s, t, hs, y, hy, hδy⟩ := hne N
      have hβpos : 0 < ‖h (elem hc s t y)‖ := lt_trans hδ hδy
      obtain ⟨w, hwN, hw1, hhw⟩ := phase_elem hc h s t y hy hβpos
      generalize ‖h (elem hc s t y)‖ = β at hβpos hhw hδy
      generalize ha : RCLike.re (h z) = a at hzre hzk
      have hr2 : (Real.sqrt (a ^ 2 + β ^ 2)) ^ 2 = a ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
      have hrpos : 0 < Real.sqrt (a ^ 2 + β ^ 2) := Real.sqrt_pos.mpr (by positivity)
      generalize Real.sqrt (a ^ 2 + β ^ 2) = r at hr2 hrpos
      obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range s
      have hdisj : Disjoint (Finset.range N) s := by
        rw [Finset.disjoint_left]
        intro i hi his
        have := hs i his
        rw [Finset.mem_range] at hi
        omega
      have hre : RCLike.re (h (((a / r : ℝ) : ℂ) • z + ((β / r : ℝ) : ℂ) • w)) = r := by
        rw [map_add, map_smul, map_smul, hhw, smul_eq_mul, smul_eq_mul]
        exact re_step _ a β r ha hr2 hrpos
      refine ⟨max N M, ((a / r : ℝ) : ℂ) • z + ((β / r : ℝ) : ℂ) • w, ?_, ?_, ?_, ?_⟩
      · show Pr c (Finset.range (max N M)) * (((a / r : ℝ) : ℂ) • (z : H →L[ℂ] H) +
          ((β / r : ℝ) : ℂ) • (w : H →L[ℂ] H)) = ((a / r : ℝ) : ℂ) • (z : H →L[ℂ] H) +
          ((β / r : ℝ) : ℂ) • (w : H →L[ℂ] H)
        rw [mul_add, mul_smul_comm, mul_smul_comm]
        congr 2
        · rw [← hzN, ← mul_assoc, Pr_range_absorb hc (le_max_left N M)]
        · rw [← hwN, ← mul_assoc, Pr_range_mul hc
            (hM.trans (Finset.range_subset_range.mpr (le_max_right N M)))]
      · rw [norm_FF]
        refine orth_comb_norm hc hdisj (z : H →L[ℂ] H) (w : H →L[ℂ] H) hzN hwN hz1 hw1
          (a / r) (β / r) ?_
        field_simp
        rw [hr2]
      · rw [hre]; exact hrpos.le
      · rw [hre, hr2]
        push_cast
        have : δ ^ 2 ≤ β ^ 2 := by gcongr
        nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt (‖h‖ ^ 2 / δ ^ 2)
  obtain ⟨N, z, -, hz1, hzre, hzk⟩ := claim k
  have hb : RCLike.re (h z) ≤ ‖h‖ := by
    calc RCLike.re (h z) ≤ ‖h z‖ := RCLike.re_le_norm _
      _ ≤ ‖h‖ * ‖z‖ := h.le_opNorm z
      _ ≤ ‖h‖ * 1 := by gcongr
      _ = ‖h‖ := mul_one _
  have h1 : (RCLike.re (h z)) ^ 2 ≤ ‖h‖ ^ 2 := by gcongr
  have h2 : ‖h‖ ^ 2 < k * δ ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hk; exact hk
  linarith

theorem hump_hom (h : FF hc →L[ℂ] ℂ) {δ : ℝ} (hδ : 0 < δ) : ∃ m : ℕ, ∀ s t : Finset ℕ,
    (∀ i ∈ s, m ≤ i) → ∀ y : H →L[ℂ] H, ‖h (elem hc s t y)‖ ≤ δ * ‖y‖ := by
  obtain ⟨m, hm⟩ := hump hc h hδ
  refine ⟨m, fun s t hs y => ?_⟩
  by_cases hy : y = 0
  · subst hy
    have : elem hc s t 0 = 0 := by
      apply Subtype.ext; simp [coe_elem]
    simp [this]
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have e : y = (‖y‖ : ℂ) • (((‖y‖⁻¹ : ℝ) : ℂ) • y) := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hyn.ne', Complex.ofReal_one, one_smul]
    have h1 : ‖((‖y‖⁻¹ : ℝ) : ℂ) • y‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hyn),
        inv_mul_cancel₀ hyn.ne']
    have := hm s t hs _ h1
    conv_lhs => rw [e]
    rw [elem_smul, map_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hyn]
    nlinarith

theorem star_elem (s t : Finset ℕ) (y : H →L[ℂ] H) :
    star (elem hc s t y) = elem hc t s (star y) := by
  apply Subtype.ext
  show star (Pr c s * y * Pr c t) = Pr c t * star y * Pr c s
  rw [star_mul, star_mul, star_Pr, star_Pr, mul_assoc]

noncomputable def dag (f : FF hc →L[ℂ] ℂ) : FF hc →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => (starRingEnd ℂ) (f (star x))
      map_add' := by intro x y; simp [star_add]
      map_smul' := by intro a x; simp [star_smul] }
    ‖f‖ (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, RCLike.norm_conj]
      refine (f.le_opNorm _).trans (le_of_eq ?_)
      congr 1
      rw [norm_FF, norm_FF]
      exact norm_star (x : H →L[ℂ] H))

theorem dag_apply (f : FF hc →L[ℂ] ℂ) (x : FF hc) :
    dag hc f x = (starRingEnd ℂ) (f (star x)) := rfl

theorem hump_right (h : FF hc →L[ℂ] ℂ) {δ : ℝ} (hδ : 0 < δ) : ∃ m : ℕ, ∀ s t : Finset ℕ,
    (∀ i ∈ t, m ≤ i) → ∀ y : H →L[ℂ] H, ‖h (elem hc s t y)‖ ≤ δ * ‖y‖ := by
  obtain ⟨m, hm⟩ := hump_hom hc (dag hc h) hδ
  refine ⟨m, fun s t ht y => ?_⟩
  have := hm t s ht (star y)
  rw [dag_apply, star_elem, star_star, RCLike.norm_conj, norm_star] at this
  exact this

theorem tendsto_PxP (x : H →L[ℂ] H) (hx : x ∈ FF hc) :
    Tendsto (fun n => Pr c (Finset.range n) * x * Pr c (Finset.range n)) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hx' : x ∈ closure (Sset c) := hx
  obtain ⟨b, hb, hxb⟩ := Metric.mem_closure_iff.mp hx' (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := hb
  refine ⟨N, fun n hn => ?_⟩
  have hbn := Sset_mono hc hn hN
  rw [dist_eq_norm] at hxb ⊢
  have e : Pr c (Finset.range n) * x * Pr c (Finset.range n) - x =
      Pr c (Finset.range n) * (x - b) * Pr c (Finset.range n) + (b - x) := by
    rw [mul_sub, sub_mul, hbn]; abel
  rw [e]
  calc _ ≤ ‖Pr c (Finset.range n) * (x - b) * Pr c (Finset.range n)‖ + ‖b - x‖ :=
        norm_add_le _ _
    _ ≤ ‖x - b‖ + ‖x - b‖ := by
        gcongr
        · exact norm_PyP_le hc _ _ _
        · rw [norm_sub_rev]
    _ < ε := by linarith

theorem Pr_range_split {n N : ℕ} (h : n ≤ N) :
    Pr c (Finset.range N) = Pr c (Finset.range n) + Pr c (Finset.Ico n N) := by
  simp only [Pr, Finset.range_eq_Ico]
  rw [Finset.sum_Ico_consecutive _ (Nat.zero_le n) h]

theorem key (f : FF hc →L[ℂ] ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ m : ℕ, ∀ n, m ≤ n → ∀ x : FF hc,
    ‖f x - f (elem hc (Finset.range n) (Finset.range n) x)‖ ≤ ε * ‖x‖ := by
  obtain ⟨m1, hm1⟩ := hump_hom hc f (half_pos hε)
  obtain ⟨m2, hm2⟩ := hump_right hc f (half_pos hε)
  refine ⟨max m1 m2, fun n hn x => ?_⟩
  have hlim : Tendsto (fun N => elem hc (Finset.range N) (Finset.range N) (x : H →L[ℂ] H))
      atTop (𝓝 x) := by
    rw [tendsto_subtype_rng]
    exact tendsto_PxP hc (x : H →L[ℂ] H) x.2
  have hlim2 : Tendsto (fun N => ‖f (elem hc (Finset.range N) (Finset.range N)
      (x : H →L[ℂ] H)) - f (elem hc (Finset.range n) (Finset.range n) x)‖) atTop
      (𝓝 ‖f x - f (elem hc (Finset.range n) (Finset.range n) x)‖) :=
    ((f.continuous.tendsto x).comp hlim |>.sub tendsto_const_nhds).norm
  refine le_of_tendsto hlim2 ?_
  rw [eventually_atTop]
  refine ⟨n, fun N hN => ?_⟩
  have e : elem hc (Finset.range N) (Finset.range N) (x : H →L[ℂ] H) -
      elem hc (Finset.range n) (Finset.range n) x =
      elem hc (Finset.Ico n N) (Finset.range N) x + elem hc (Finset.range n) (Finset.Ico n N) x := by
    apply Subtype.ext
    show Pr c (Finset.range N) * (x : H →L[ℂ] H) * Pr c (Finset.range N) -
      Pr c (Finset.range n) * x * Pr c (Finset.range n) =
      Pr c (Finset.Ico n N) * x * Pr c (Finset.range N) +
        Pr c (Finset.range n) * x * Pr c (Finset.Ico n N)
    rw [Pr_range_split hN]
    noncomm_ring
  rw [← map_sub, e, map_add]
  have h1 := hm1 (Finset.Ico n N) (Finset.range N) (fun i hi => by
    rw [Finset.mem_Ico] at hi; omega) x
  have h2 := hm2 (Finset.range n) (Finset.Ico n N) (fun i hi => by
    rw [Finset.mem_Ico] at hi; omega) x
  rw [← norm_FF] at h1 h2
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ε / 2 * ‖x‖ + ε / 2 * ‖x‖ := add_le_add h1 h2
    _ = ε * ‖x‖ := by ring

theorem Pr_self (hc : Orthonormal ℂ c) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) : Pr c s (c i) = c i := by
  rw [Pr_apply]
  rw [Finset.sum_eq_single i]
  · rw [inner_self_eq_norm_sq_to_K, hc.1 i]; simp
  · intro j _ hj
    rw [orthonormal_iff_ite.mp hc j i, if_neg hj, zero_smul]
  · intro h; exact absurd hi h

theorem rankOne_eq_elem (hc : Orthonormal ℂ c) (i j : ℕ) :
    rankOne ℂ (c i) (c j) = Pr c {i} * rankOne ℂ (c i) (c j) * Pr c {j} := by
  ext ξ
  show rankOne ℂ (c i) (c j) ξ = Pr c {i} (rankOne ℂ (c i) (c j) (Pr c {j} ξ))
  rw [rankOne_apply, rankOne_apply, map_smul, Pr_self hc (Finset.mem_singleton_self i),
    ← inner_Pr_left, Pr_self hc (Finset.mem_singleton_self j)]

noncomputable def Eij (i j : ℕ) : FF hc :=
  ⟨rankOne ℂ (c i) (c j), by
    rw [rankOne_eq_elem hc]; exact mem_FF_of (PxP_mem hc _ _ _)⟩

theorem expand (s t : Finset ℕ) (x : H →L[ℂ] H) :
    Pr c s * x * Pr c t = ∑ i ∈ s, ∑ j ∈ t, ⟪c i, x (c j)⟫_ℂ • rankOne ℂ (c i) (c j) := by
  ext ξ
  show Pr c s (x (Pr c t ξ)) = _
  rw [Pr_apply c t, map_sum, Pr_apply, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_smul, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_right, ContinuousLinearMap.smul_apply, rankOne_apply, smul_smul,
    mul_comm]

theorem elem_expand (f : FF hc →L[ℂ] ℂ) (s t : Finset ℕ) (x : H →L[ℂ] H) :
    f (elem hc s t x) = ∑ i ∈ s, ∑ j ∈ t, ⟪c i, x (c j)⟫_ℂ * f (Eij hc i j) := by
  have : elem hc s t x = ∑ i ∈ s, ∑ j ∈ t, ⟪c i, x (c j)⟫_ℂ • Eij hc i j := by
    apply Subtype.ext
    rw [coe_elem, expand]
    rw [AddSubmonoidClass.coe_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AddSubmonoidClass.coe_finset_sum]
    rfl
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]

noncomputable def om (u v : H) : FF hc →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟪v, (x : H →L[ℂ] H) u⟫_ℂ
      map_add' := by
        intro x y
        show ⟪v, ((x : H →L[ℂ] H) + (y : H →L[ℂ] H)) u⟫_ℂ = _
        rw [ContinuousLinearMap.add_apply, inner_add_right]
      map_smul' := by
        intro a x
        show ⟪v, (a • (x : H →L[ℂ] H)) u⟫_ℂ = _
        rw [ContinuousLinearMap.smul_apply, inner_smul_right]
        rfl }
    (‖v‖ * ‖u‖) (fun x => by
      show ‖⟪v, (x : H →L[ℂ] H) u⟫_ℂ‖ ≤ _
      calc _ ≤ ‖v‖ * ‖(x : H →L[ℂ] H) u‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖(x : H →L[ℂ] H)‖ * ‖u‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖v‖ * ‖u‖ * ‖x‖ := by rw [norm_FF]; ring)

theorem om_apply (u v : H) (x : FF hc) : om hc u v x = ⟪v, (x : H →L[ℂ] H) u⟫_ℂ := rfl

theorem norm_om_le (u v : H) : ‖om hc u v‖ ≤ ‖v‖ * ‖u‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem om_add_left (u u' v : H) : om hc (u + u') v = om hc u v + om hc u' v := by
  ext x; simp [om_apply, inner_add_right]

theorem om_smul_left (a : ℂ) (u v : H) : om hc (a • u) v = a • om hc u v := by
  ext x; simp [om_apply, inner_smul_right]

theorem om_add_right (u v v' : H) : om hc u (v + v') = om hc u v + om hc u v' := by
  ext x; simp [om_apply, inner_add_left]

theorem om_smul_right (a : ℂ) (u v : H) :
    om hc u (a • v) = (starRingEnd ℂ) a • om hc u v := by
  ext x; simp [om_apply, inner_smul_left, mul_comm]

theorem g_apply (f : FF hc →L[ℂ] ℂ) (n : ℕ) (x : FF hc) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f (Eij hc i j) • om hc (c j) (c i)) x =
      f (elem hc (Finset.range n) (Finset.range n) x) := by
  rw [elem_expand, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.smul_apply, om_apply, smul_eq_mul, mul_comm]

end partB

section partE


noncomputable instance dualSNG (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) :
    SeminormedAddCommGroup (A →L[ℂ] ℂ) := inferInstance

noncomputable instance dualNS (A : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)) :
    NormedSpace ℂ (A →L[ℂ] ℂ) := inferInstance

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

theorem cc_orth (U : H' →ₗᵢ[ℂ] H) (d : HilbertBasis ℕ ℂ H') :
    Orthonormal ℂ (fun i => U (d i)) :=
  d.orthonormal.comp_linearIsometry U

variable (U : H' →ₗᵢ[ℂ] H) (d : HilbertBasis ℕ ℂ H')

noncomputable abbrev FA : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) := FF (cc_orth U d)

noncomputable def Bf (F : (FA U d →L[ℂ] ℂ) →L[ℂ] ℂ) : H' →L⋆[ℂ] H' →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun η ξ => F (om (cc_orth U d) (U ξ) (U η)))
      (fun η η' ξ => by simp only [map_add, om_add_right])
      (fun a η ξ => by simp only [map_smul, om_smul_right, smul_eq_mul])
      (fun η ξ ξ' => by simp only [map_add, om_add_left])
      (fun a η ξ => by simp only [map_smul, om_smul_left, RingHom.id_apply]))
    ‖F‖ (fun η ξ => by
      show ‖F (om (cc_orth U d) (U ξ) (U η))‖ ≤ _
      calc ‖F (om (cc_orth U d) (U ξ) (U η))‖ ≤ ‖F‖ * ‖om (cc_orth U d) (U ξ) (U η)‖ :=
            F.le_opNorm _
        _ ≤ ‖F‖ * (‖U η‖ * ‖U ξ‖) := by gcongr; exact norm_om_le _ _ _
        _ = ‖F‖ * ‖η‖ * ‖ξ‖ := by simp only [LinearIsometry.norm_map]; ring)

noncomputable def Psi0 (F : (FA U d →L[ℂ] ℂ) →L[ℂ] ℂ) : H' →L[ℂ] H' :=
  ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin (Bf U d F))

theorem inner_Psi0 (F : (FA U d →L[ℂ] ℂ) →L[ℂ] ℂ) (η ξ : H') :
    ⟪η, Psi0 U d F ξ⟫_ℂ = F (om (cc_orth U d) (U ξ) (U η)) := by
  rw [Psi0, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

theorem norm_Psi0_le (F : (FA U d →L[ℂ] ℂ) →L[ℂ] ℂ) : ‖Psi0 U d F‖ ≤ ‖F‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ => ?_
  set v := Psi0 U d F ξ
  have h1 : ‖v‖ ^ 2 = RCLike.re ⟪v, v⟫_ℂ := @norm_sq_eq_re_inner ℂ _ _ _ _ v
  have h2 : RCLike.re ⟪v, v⟫_ℂ ≤ ‖F‖ * ‖ξ‖ * ‖v‖ := by
    calc RCLike.re ⟪v, v⟫_ℂ ≤ ‖⟪v, v⟫_ℂ‖ := RCLike.re_le_norm _
      _ = ‖F (om (cc_orth U d) (U ξ) (U v))‖ := by rw [inner_Psi0]
      _ ≤ ‖F‖ * ‖om (cc_orth U d) (U ξ) (U v)‖ := F.le_opNorm _
      _ ≤ ‖F‖ * (‖U v‖ * ‖U ξ‖) := by gcongr; exact norm_om_le _ _ _
      _ = ‖F‖ * ‖ξ‖ * ‖v‖ := by simp only [LinearIsometry.norm_map]; ring
  have h3 := norm_nonneg v
  have h4 : 0 ≤ ‖F‖ * ‖ξ‖ := by positivity
  nlinarith

noncomputable def PsiL : ((FA U d →L[ℂ] ℂ) →L[ℂ] ℂ) →ₗ[ℂ] (H' →L[ℂ] H') where
  toFun := Psi0 U d
  map_add' F G := by
    ext ξ
    refine ext_inner_left ℂ fun η => ?_
    rw [ContinuousLinearMap.add_apply, inner_add_right, inner_Psi0, inner_Psi0, inner_Psi0]
    rfl
  map_smul' a F := by
    ext ξ
    refine ext_inner_left ℂ fun η => ?_
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, inner_Psi0, inner_Psi0]
    rfl

noncomputable def Ucl : H' →L[ℂ] H := U.toContinuousLinearMap

theorem Ut_U (v : H') : ContinuousLinearMap.adjoint (Ucl U) (U v) = v := by
  refine ext_inner_left ℂ fun η => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact U.inner_map_map η v

noncomputable def Ttil (T : H' →L[ℂ] H') : H →L[ℂ] H :=
  (Ucl U ∘L T) ∘L ContinuousLinearMap.adjoint (Ucl U)

theorem Ttil_coef (T : H' →L[ℂ] H') (i j : ℕ) :
    ⟪U (d i), Ttil U T (U (d j))⟫_ℂ = ⟪d i, T (d j)⟫_ℂ := by
  show ⟪U (d i), U (T (ContinuousLinearMap.adjoint (Ucl U) (U (d j))))⟫_ℂ = _
  rw [Ut_U, U.inner_map_map]

theorem Ttil_apply_U (T : H' →L[ℂ] H') (v : H') : Ttil U T (U v) = U (T v) := by
  show U (T (ContinuousLinearMap.adjoint (Ucl U) (U v))) = _
  rw [Ut_U]

theorem norm_Ttil_le (T : H' →L[ℂ] H') : ‖Ttil U T‖ ≤ ‖T‖ := by
  have hU : ‖Ucl U‖ ≤ 1 := U.norm_toContinuousLinearMap_le
  have hUt : ‖ContinuousLinearMap.adjoint (Ucl U)‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact hU
  calc ‖Ttil U T‖ ≤ ‖Ucl U ∘L T‖ * ‖ContinuousLinearMap.adjoint (Ucl U)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖Ucl U‖ * ‖T‖) * 1 := by
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 * ‖T‖) * 1 := by gcongr
    _ = ‖T‖ := by ring


theorem Pr_U (n : ℕ) (v : H') :
    Pr (fun i => U (d i)) (Finset.range n) (U v) =
      U (∑ i ∈ Finset.range n, ⟪d i, v⟫_ℂ • d i) := by
  rw [Pr_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, U.inner_map_map]

theorem tendsto_Pr_U (v : H') :
    Tendsto (fun n => Pr (fun i => U (d i)) (Finset.range n) (U v)) atTop (𝓝 (U v)) := by
  simp_rw [Pr_U]
  refine (U.continuous.tendsto v).comp ?_
  have := (d.hasSum_repr v).tendsto_sum_nat
  simpa [HilbertBasis.repr_apply_apply] using this

theorem F_le (F : (FA U d →L[ℂ] ℂ) →L[ℂ] ℂ) (f : FA U d →L[ℂ] ℂ) :
    ‖F f‖ ≤ ‖Psi0 U d F‖ * ‖f‖ := by
  have hg : ∀ n, F (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      f (Eij (cc_orth U d) i j) • om (cc_orth U d) (U (d j)) (U (d i))) =
      f (elem (cc_orth U d) (Finset.range n) (Finset.range n) (Ttil U (Psi0 U d F))) := by
    intro n
    rw [elem_expand, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, ← inner_Psi0]
    erw [Ttil_coef]
    rw [mul_comm]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / (‖F‖ + 1) := by positivity
  obtain ⟨m, hm⟩ := key (cc_orth U d) f hε'
  set g := ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
      f (Eij (cc_orth U d) i j) • om (cc_orth U d) (U (d j)) (U (d i)) with hgdef
  have hfg : ‖f - g‖ ≤ ε / (‖F‖ + 1) := by
    refine ContinuousLinearMap.opNorm_le_bound _ hε'.le fun x => ?_
    rw [ContinuousLinearMap.sub_apply, hgdef]
    have := g_apply (cc_orth U d) f m x
    erw [this]
    exact hm m le_rfl x
  have e : F f = F (f - g) + F g := by rw [map_sub]; ring
  rw [e]
  have h1 : ‖F (f - g)‖ ≤ ε := by
    calc ‖F (f - g)‖ ≤ ‖F‖ * ‖f - g‖ := F.le_opNorm _
      _ ≤ ‖F‖ * (ε / (‖F‖ + 1)) := by gcongr
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg F]
  have h2 : ‖F g‖ ≤ ‖Psi0 U d F‖ * ‖f‖ := by
    rw [hgdef, hg]
    calc _ ≤ ‖f‖ * ‖elem (cc_orth U d) (Finset.range m) (Finset.range m)
            (Ttil U (Psi0 U d F))‖ := f.le_opNorm _
      _ ≤ ‖f‖ * ‖Ttil U (Psi0 U d F)‖ := by gcongr; exact norm_elem_le _ _ _ _
      _ ≤ ‖f‖ * ‖Psi0 U d F‖ := by gcongr; exact norm_Ttil_le U _
      _ = _ := mul_comm _ _
  calc _ ≤ ‖F (f - g)‖ + ‖F g‖ := norm_add_le _ _
    _ ≤ _ := by linarith

theorem seq_cauchy (T : H' →L[ℂ] H') (f : FA U d →L[ℂ] ℂ) :
    CauchySeq (fun n => f (elem (cc_orth U d) (Finset.range n) (Finset.range n) (Ttil U T))) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hε' : 0 < ε / (‖T‖ + 1) := by positivity
  obtain ⟨m, hm⟩ := key (cc_orth U d) f hε'
  refine ⟨m, fun n hn => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = elem (cc_orth U d) (Finset.range n) (Finset.range n) (Ttil U T) :=
    ⟨_, rfl⟩
  have e : elem (cc_orth U d) (Finset.range m) (Finset.range m) (w : H →L[ℂ] H) =
      elem (cc_orth U d) (Finset.range m) (Finset.range m) (Ttil U T) := by
    apply Subtype.ext
    rw [hw, coe_elem, coe_elem, coe_elem]
    have hA := Pr_range_absorb' (cc_orth U d) hn
    have hB := Pr_range_absorb (cc_orth U d) hn
    calc _ = (Pr (fun i => U (d i)) (Finset.range m) * Pr (fun i => U (d i)) (Finset.range n))
          * Ttil U T * (Pr (fun i => U (d i)) (Finset.range n) *
            Pr (fun i => U (d i)) (Finset.range m)) := by noncomm_ring
      _ = _ := by rw [hA, hB]
  have := hm m le_rfl w
  rw [e] at this
  have hwn : ‖w‖ ≤ ‖T‖ := by rw [hw]; exact (norm_elem_le _ _ _ _).trans (norm_Ttil_le U T)
  rw [dist_eq_norm, ← hw]
  calc _ ≤ ε / (‖T‖ + 1) * ‖w‖ := this
    _ ≤ ε / (‖T‖ + 1) * ‖T‖ := by gcongr
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

noncomputable def Lf (T : H' →L[ℂ] H') (f : FA U d →L[ℂ] ℂ) : ℂ :=
  limUnder atTop (fun n => f (elem (cc_orth U d) (Finset.range n) (Finset.range n) (Ttil U T)))

theorem hasLim (T : H' →L[ℂ] H') (f : FA U d →L[ℂ] ℂ) :
    Tendsto (fun n => f (elem (cc_orth U d) (Finset.range n) (Finset.range n) (Ttil U T)))
      atTop (𝓝 (Lf U d T f)) :=
  (seq_cauchy U d T f).tendsto_limUnder

noncomputable def Phi (T : H' →L[ℂ] H') : (FA U d →L[ℂ] ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := Lf U d T
      map_add' := fun f g =>
        tendsto_nhds_unique (hasLim U d T (f + g)) ((hasLim U d T f).add (hasLim U d T g))
      map_smul' := fun (a : ℂ) f =>
        tendsto_nhds_unique (hasLim U d T (a • f)) ((hasLim U d T f).const_mul a) }
    ‖T‖ (fun f => by
      show ‖Lf U d T f‖ ≤ _
      refine le_of_tendsto' (hasLim U d T f).norm fun n => ?_
      calc _ ≤ ‖f‖ * ‖elem (cc_orth U d) (Finset.range n) (Finset.range n) (Ttil U T)‖ :=
            f.le_opNorm _
        _ ≤ ‖f‖ * ‖T‖ := by
            gcongr; exact (norm_elem_le _ _ _ _).trans (norm_Ttil_le U T)
        _ = _ := mul_comm _ _)

theorem Phi_apply (T : H' →L[ℂ] H') (f : FA U d →L[ℂ] ℂ) : Phi U d T f = Lf U d T f := rfl

theorem Psi_Phi (T : H' →L[ℂ] H') : Psi0 U d (Phi U d T) = T := by
  ext ξ
  refine ext_inner_left ℂ fun η => ?_
  rw [inner_Psi0, Phi_apply]
  refine tendsto_nhds_unique (hasLim U d T _) ?_
  have h1 := tendsto_Pr_U U d η
  have h2 := ((Ttil U T).continuous.tendsto _).comp (tendsto_Pr_U U d ξ)
  have h3 := Filter.Tendsto.inner (𝕜 := ℂ) h1 h2
  rw [Ttil_apply_U, U.inner_map_map] at h3
  refine h3.congr fun n => ?_
  rw [om_apply, coe_elem]
  show _ = ⟪U η, Pr (fun i => U (d i)) (Finset.range n)
    (Ttil U T (Pr (fun i => U (d i)) (Finset.range n) (U ξ)))⟫_ℂ
  rw [← inner_Pr_left]
  rfl

theorem PsiL_apply (F : (FA U d →L[ℂ] ℂ) →L[ℂ] ℂ) : PsiL U d F = Psi0 U d F := rfl

theorem norm_PsiL (F : (FA U d →L[ℂ] ℂ) →L[ℂ] ℂ) : ‖PsiL U d F‖ = ‖F‖ :=
  le_antisymm (norm_Psi0_le U d F)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => F_le U d F f)

theorem PsiL_injective : Function.Injective (PsiL U d) := by
  intro F G hFG
  have h0 : ‖F - G‖ = 0 := by
    rw [← norm_PsiL, map_sub, hFG, sub_self, norm_zero]
  ext f
  have := (F - G).le_opNorm f
  rw [h0, zero_mul, ContinuousLinearMap.sub_apply] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

theorem dual_iso : Nonempty (((FA U d →L[ℂ] ℂ) →L[ℂ] ℂ) ≃ₗᵢ[ℂ] (H' →L[ℂ] H')) :=
  ⟨{ toLinearEquiv := LinearEquiv.ofBijective (PsiL U d)
      ⟨PsiL_injective U d, fun T => ⟨Phi U d T, Psi_Phi U d T⟩⟩
     norm_map' := fun F => norm_PsiL U d F }⟩

end partE

section final

noncomputable abbrev L2 : Type := lp (fun _ : ℕ => ℂ) 2

noncomputable def bL : HilbertBasis ℕ ℂ L2 := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ L2)

theorem bL_orth2 : Orthonormal ℂ (fun i => bL (2 * i)) :=
  bL.orthonormal.comp _ (fun a b h => by simpa using h)

noncomputable def UL : L2 →ₗᵢ[ℂ] L2 :=
  (bL_orth2.orthogonalFamily.linearIsometry).comp bL.repr.toLinearIsometry

theorem UL_bL (i : ℕ) : UL (bL i) = bL (2 * i) := by
  classical
  show bL_orth2.orthogonalFamily.linearIsometry (bL.repr (bL i)) = _
  rw [bL.repr_self, OrthogonalFamily.linearIsometry_apply_single]
  simp

instance L2_sep : TopologicalSpace.SeparableSpace L2 := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have h1 : TopologicalSpace.IsSeparable
      ((Submodule.span ℂ (Set.range bL)).topologicalClosure : Set L2) := by
    rw [Submodule.topologicalClosure_coe]
    exact ((Set.countable_range bL).isSeparable.span).closure
  rw [bL.dense_span] at h1
  simpa using h1

theorem mem_A_kills (x : L2 →L[ℂ] L2) (hx : x ∈ FA UL bL) : x (bL 1) = 0 := by
  have hsub : (Sset (fun i => UL (bL i)) : Set (L2 →L[ℂ] L2)) ⊆ {y | y (bL 1) = 0} := by
    rintro y ⟨N, hN⟩
    have hP : Pr (fun i => UL (bL i)) (Finset.range N) (bL 1) = 0 := by
      rw [Pr_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [UL_bL, orthonormal_iff_ite.mp bL.orthonormal (2 * i) 1, if_neg (by omega), zero_smul]
    show y (bL 1) = 0
    rw [← hN]
    show Pr (fun i => UL (bL i)) (Finset.range N) (y (Pr (fun i => UL (bL i))
      (Finset.range N) (bL 1))) = 0
    rw [hP, map_zero, map_zero]
  have hcl : IsClosed {y : L2 →L[ℂ] L2 | y (bL 1) = 0} :=
    isClosed_eq (continuous_eval_const _) continuous_const
  exact closure_minimal hsub hcl hx

theorem rankOne_compact (x y : L2) : IsCompactOperator (rankOne ℂ x y) := by
  rw [rankOne_def']
  have h1 : IsCompactOperator (innerSL ℂ y : L2 →L[ℂ] ℂ) :=
    isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ y : L2 →L[ℂ] ℂ)
  exact h1.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ x)

end final

end X476

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476153.main) := by
  intro h
  have hA := h X476.L2 (X476.FA X476.UL X476.bL)
    (NonUnitalStarSubalgebra.isClosed_topologicalClosure _) (X476.dual_iso X476.UL X476.bL)
  have hmem : rankOne ℂ (X476.bL 1) (X476.bL 1) ∈
      ((X476.FA X476.UL X476.bL : NonUnitalStarSubalgebra ℂ _) : Set (X476.L2 →L[ℂ] X476.L2)) := by
    rw [hA]; exact X476.rankOne_compact _ _
  have := X476.mem_A_kills _ hmem
  rw [rankOne_apply, inner_self_eq_norm_sq_to_K, X476.bL.orthonormal.1 1] at this
  simp at this
  exact X476.bL.orthonormal.ne_zero 1 this
