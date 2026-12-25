import OMAStatements.S_mo_123022
import Mathlib

namespace OMA_H_S
open OMA.S_mo_123022 MeasureTheory

lemma vol (a : ℝ) (ha : 0 < a) : flatVolume a ha Set.univ = ENNReal.ofReal (a ^ 3) := by
  haveI : Fact (0 < a) := ⟨ha⟩
  unfold flatVolume
  rw [Measure.map_apply (WithLp.measurable_toLp 2 _) MeasurableSet.univ, Set.preimage_univ,
    ← Set.pi_univ Set.univ, volume_pi_pi]
  simp [AddCircle.measure_univ, ENNReal.ofReal_pow ha.le]

lemma small (a : ℝ) (ha : 0 < a) (h2 : a < 2) (u v : FlatTorus a) : dist u v < 2 := by
  rw [PiLp.dist_eq_of_L2, Real.sqrt_lt' two_pos]
  have h : ∀ i : Fin 3, dist (u i) (v i) ^ 2 ≤ (a/2)^2 := by
    intro i
    have := AddCircle.norm_le_half_period a (x := u i - v i) ha.ne'
    rw [abs_of_pos ha, ← dist_eq_norm] at this
    exact pow_le_pow_left₀ dist_nonneg this 2
  rw [Fin.sum_univ_three]
  have : (a/2)^2 < 1 := by nlinarith
  linarith [h 0, h 1, h 2]

end OMA_H_S

open OMA.S_mo_123022 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_123022.main := by
  refine ⟨?_, ?_, ?_, OMA_H_S.vol, ?_, ?_, ?_, ?_⟩
  · haveI : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
    exact (PiLp.homeomorph 2 (fun _ : Fin 3 => AddCircle (1:ℝ))).symm.compactSpace
  · intro a ha
    exact ⟨(PiLp.homeomorph 2 (fun _ : Fin 3 => AddCircle a)).trans
      ((Homeomorph.piCongrRight fun _ => AddCircle.homeomorphAddCircle a 1 ha.ne' one_ne_zero).trans
        (PiLp.homeomorph 2 (fun _ : Fin 3 => AddCircle (1:ℝ))).symm)⟩
  · intro a ha
    constructor
    · intro y
      have h : ∀ i : Fin 3, ∃ r : ℝ, (r : AddCircle a) = y i :=
        fun i => QuotientAddGroup.mk_surjective (y i)
      choose f hf using h
      refine ⟨WithLp.toLp 2 f, ?_⟩
      unfold cover
      ext i
      exact hf i
    · intro x y hxy
      rw [PiLp.dist_eq_of_L2, EuclideanSpace.dist_eq]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi : dist (x i) (y i) ≤ dist x y := by
        rw [EuclideanSpace.dist_eq]
        apply Real.le_sqrt_of_sq_le
        exact Finset.single_le_sum (f := fun j => dist (x j) (y j) ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
      have : dist (cover a x i) (cover a y i) = dist (x i) (y i) := by
        show dist ((x i : ℝ) : AddCircle a) ((y i : ℝ) : AddCircle a) = _
        rw [dist_eq_norm, ← AddCircle.coe_sub, Real.dist_eq]
        rw [AddCircle.norm_coe_eq_abs_iff a ha.ne', abs_of_pos ha, ← Real.dist_eq]
        linarith
      rw [this]
  · intro ε hε
    refine ⟨min (ε/2) (1/2), lt_min (by linarith) (by norm_num), ?_⟩
    rw [OMA_H_S.vol, ENNReal.ofReal_lt_ofReal_iff hε]
    set a := min (ε/2) (1/2) with h
    have h0 : 0 < a := lt_min (by linarith) (by norm_num)
    have h1 : a ≤ ε/2 := min_le_left _ _
    have h2 : a ≤ 1/2 := min_le_right _ _
    have : a^3 ≤ a := pow_le_of_le_one h0.le (by linarith) (by norm_num)
    linarith
  · intro C
    have h1 : (1:ℝ) ≤ max C 0 + 1 := by linarith [le_max_right C 0]
    refine ⟨max C 0 + 1, by linarith, ?_⟩
    rw [OMA_H_S.vol, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have : max C 0 + 1 ≤ (max C 0 + 1)^3 := le_self_pow₀ h1 (by norm_num)
    linarith [le_max_left C 0]
  · intro n
    have ha : (0:ℝ) < 4 * n + 4 := by positivity
    refine ⟨4 * n + 4, ha, fun i => WithLp.toLp 2 (fun _ => ((2 * (i:ℕ) : ℝ) : AddCircle (4 * (n:ℝ) + 4))), ?_⟩
    intro i j hij
    rw [PiLp.dist_eq_of_L2]
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 3)))
    apply pow_le_pow_left₀ (by norm_num)
    show (2:ℝ) ≤ dist ((2 * (i:ℕ) : ℝ) : AddCircle (4 * (n:ℝ) + 4)) ((2 * (j:ℕ) : ℝ) : AddCircle (4 * (n:ℝ) + 4))
    have hi : ((i:ℕ):ℝ) ≤ n := by exact_mod_cast i.2.le
    have hj : ((j:ℕ):ℝ) ≤ n := by exact_mod_cast j.2.le
    have hi0 : (0:ℝ) ≤ ((i:ℕ):ℝ) := Nat.cast_nonneg _
    have hj0 : (0:ℝ) ≤ ((j:ℕ):ℝ) := Nat.cast_nonneg _
    have hb : |2 * ((i:ℕ):ℝ) - 2 * ((j:ℕ):ℝ)| ≤ |4 * (n:ℝ) + 4| / 2 := by
      rw [abs_of_pos ha, abs_le]
      constructor <;> linarith
    rw [dist_eq_norm, ← AddCircle.coe_sub, (AddCircle.norm_coe_eq_abs_iff _ ha.ne').mpr hb]
    have : (i:ℕ) ≠ (j:ℕ) := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne this with h | h
    · have : ((i:ℕ):ℝ) + 1 ≤ (j:ℕ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]; linarith
    · have : ((j:ℕ):ℝ) + 1 ≤ (i:ℕ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  · intro a ha h2
    refine ⟨OMA_H_S.small a ha h2, ?_, ?_⟩
    · rintro ⟨f, hf⟩
      set e : E3 := EuclideanSpace.single (0 : Fin 3) (1:ℝ) with he
      have n1 : ‖e‖ = 1 := by simp [he]
      have m1 : e ∈ Metric.closedBall (0 : E3) 1 := by simp [n1]
      have m2 : -e ∈ Metric.closedBall (0 : E3) 1 := by simp [n1]
      have h := OMA_H_S.small a ha h2 (f ⟨e, m1⟩) (f ⟨-e, m2⟩)
      rw [hf.dist_eq, Subtype.dist_eq, dist_eq_norm] at h
      simp only [sub_neg_eq_add, ← two_smul ℝ e, norm_smul, n1] at h
      norm_num at h
    · rintro ⟨p, hp⟩
      have := OMA_H_S.small a ha h2 (p 0) (p 1)
      rw [hp 0 1 (by decide)] at this
      exact lt_irrefl _ this
