import OMAStatements.S_mo_123022_c2
import Mathlib

namespace Sol123022
open OMA.S_mo_123022_c2 MeasureTheory

theorem vol (s : ℝ) [hs : Fact (0 < s)] : volume (Set.univ : Set (Torus s)) = ENNReal.ofReal (s ^ 3) := by
  rw [← Set.pi_univ Set.univ, volume_pi_pi]
  simp [AddCircle.measure_univ, ENNReal.ofReal_pow hs.out.le]

theorem ball (s : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (hs : 0 < s) :
    Set.InjOn (proj s) (Metric.ball c 1) ↔ 2 ≤ s := by
  classical
  constructor
  · intro h
    by_contra hlt
    have hlt := not_le.1 hlt
    let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (s / 2)
    have he : ‖e‖ < 1 := by
      rw [EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
    have h1 : c + e ∈ Metric.ball c 1 := by simpa [mem_ball_iff_norm] using he
    have h2 : c - e ∈ Metric.ball c 1 := by simpa [mem_ball_iff_norm] using he
    have h3 : proj s (c + e) = proj s (c - e) := by
      funext i
      change ((c i + e i : ℝ) : AddCircle s) = ((c i - e i : ℝ) : AddCircle s)
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      by_cases hi : i = 0
      · subst hi
        refine ⟨1, ?_⟩
        simp [e]
      · refine ⟨0, ?_⟩
        simp [e, hi]
    have h4 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) (h h1 h2 h3)
    simp [e] at h4
    linarith
  · intro h2 x hx y hy hxy
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hne (PiLp.ext hall)
    have h3 : ((x i - y i : ℝ) : AddCircle s) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]; exact congrFun hxy i
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff s).1 h3
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hn
      exact hi (sub_eq_zero.1 hn.symm)
    have h4 : |x i - y i| ≤ dist x y := by
      have := PiLp.norm_apply_le (x - y) i
      rw [dist_eq_norm]; simpa using this
    have h5 : dist x y < 2 := by
      have := dist_triangle_right x y c
      have a := Metric.mem_ball.1 hx
      have b := Metric.mem_ball.1 hy
      linarith
    have h6 : s ≤ |x i - y i| := by
      rw [← hn, zsmul_eq_mul, abs_mul, abs_of_pos hs]
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      nlinarith
    linarith

end Sol123022

theorem OMA.solution : type_of% @OMA.S_mo_123022_c2.main := by
  refine ⟨fun s t hs ht => ⟨Homeomorph.piCongrRight fun _ => AddCircle.homeomorphAddCircle s t hs.ne' ht.ne'⟩,
    fun s _ => Sol123022.vol s, fun v hv => ?_, Sol123022.ball⟩
  refine ⟨v ^ (1 / 3 : ℝ), ⟨Real.rpow_pos_of_pos hv _⟩, ?_⟩
  haveI : Fact (0 < v ^ (1 / 3 : ℝ)) := ⟨Real.rpow_pos_of_pos hv _⟩
  rw [Sol123022.vol, ← Real.rpow_natCast, ← Real.rpow_mul hv.le]
  norm_num
