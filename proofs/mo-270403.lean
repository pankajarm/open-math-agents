import OMAStatements.S_mo_270403
import Mathlib

namespace OMA.W3005.B

open OMA.S_mo_270403

def jmap (t : Torus 2) : Torus 3 := ![t 0, t 1, 0]

def Llin : Coord 2 →ₗ[ℝ] Coord 3 where
  toFun x := ![x 0, x 1, 0]
  map_add' x y := by
    funext i
    fin_cases i <;> simp
  map_smul' c x := by
    funext i
    fin_cases i <;> simp

noncomputable def Lmap : Coord 2 →L[ℝ] Coord 3 := LinearMap.toContinuousLinearMap Llin

theorem Lmap_apply (x : Coord 2) : Lmap x = ![x 0, x 1, 0] := rfl

theorem jmap_cont : Continuous jmap := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_const

theorem jmap_inj : Function.Injective jmap := by
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [jmap] at h0 h1
  funext i
  fin_cases i
  · exact h0
  · exact h1

instance fact01 : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

theorem aux :
    ∃ (j : Torus 2 → Torus 3) (L : Coord 2 →L[ℝ] Coord 3),
      Topology.IsClosedEmbedding j ∧
      Topology.IsClosedEmbedding (fun t => (j t, (0 : Torus 1))) ∧
      Function.Injective L ∧
      (∀ x, j (quotientPoint x) = quotientPoint (L x)) ∧
      wedgeHalfSquare kahler (fun i => L (positiveFrame i)) =
        volume metric (fun i => L (positiveFrame i)) ∧
      cayley (fun i => (L (positiveFrame i), 0)) =
        volume (fun (u v : Coord 3 × Coord 1) => metric u.1 v.1 + metric u.2 v.2)
          (fun i => (L (positiveFrame i), 0)) := by
  refine ⟨jmap, Lmap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact jmap_cont.isClosedEmbedding jmap_inj
  · refine Continuous.isClosedEmbedding (jmap_cont.prodMk continuous_const) ?_
    intro s t h
    exact jmap_inj (congrArg Prod.fst h)
  · intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Lmap_apply] at h0 h1
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · intro x
    funext i
    fin_cases i <;> simp [jmap, quotientPoint, Lmap_apply]
    rfl
  · have hg : (fun j k : Fin 4 => metric (Lmap (positiveFrame j)) (Lmap (positiveFrame k))) =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext j k
      fin_cases j <;> fin_cases k <;>
        simp [metric, Lmap_apply, positiveFrame, Fin.sum_univ_three]
    rw [volume, hg, Matrix.det_one, Real.sqrt_one]
    simp [wedgeHalfSquare, kahler, Lmap_apply, positiveFrame, Fin.sum_univ_three]
  · have hg : (fun j k : Fin 4 => metric (Lmap (positiveFrame j), (0 : Coord 1)).1
          (Lmap (positiveFrame k), (0 : Coord 1)).1 +
          metric (Lmap (positiveFrame j), (0 : Coord 1)).2 (Lmap (positiveFrame k), (0 : Coord 1)).2) =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext j k
      fin_cases j <;> fin_cases k <;>
        simp [metric, Lmap_apply, positiveFrame, Fin.sum_univ_three]
    rw [volume, hg, Matrix.det_one, Real.sqrt_one]
    have hdet : Matrix.det (fun j k : Fin 4 =>
        let z := Fin.append (Lmap (positiveFrame j), (0 : Coord 1)).1
          (Lmap (positiveFrame j), (0 : Coord 1)).2 k
        Complex.mk z.1 z.2) = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero 3
      intro i
      apply Complex.ext <;> simp [Fin.append, Fin.addCases]
    rw [cayley, hdet]
    simp [wedgeHalfSquare, kahler, Lmap_apply, positiveFrame, Fin.sum_univ_three]

end OMA.W3005.B

theorem OMA.solution : type_of% @OMA.S_mo_270403.main := OMA.W3005.B.aux
