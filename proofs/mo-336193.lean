import OMAStatements.S_mo_336193
import Mathlib

namespace OMA.W276.P336193

open scoped ContDiff Matrix Matrix.Norms.Elementwise

theorem alg {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
    (ai aj bi bj pi pj D X Y : R)
    (hbi : bi = (1/2 : ℝ) • (ai - star ai)) (hbj : bj = (1/2 : ℝ) • (aj - star aj))
    (hpi : pi = (1/2 : ℝ) • (ai + star ai)) (hpj : pj = (1/2 : ℝ) • (aj + star aj))
    (hX : X = (1/2 : ℝ) • (D - star D) + (bi * bj - bj * bi) + (pi * pj - pj * pi))
    (hY : Y = (1/2 : ℝ) • (D + star D) + (bi * pj - pj * bi) + (pi * bj - bj * pi)) :
    (D + (ai * aj - aj * ai) = 0) ↔ (X = 0 ∧ Y = 0) := by
  have sbi : star bi = -bi := by
    rw [hbi, star_smul, star_sub, star_star, star_trivial]; rw [← smul_neg, neg_sub]
  have sbj : star bj = -bj := by
    rw [hbj, star_smul, star_sub, star_star, star_trivial]; rw [← smul_neg, neg_sub]
  have spi : star pi = pi := by
    rw [hpi, star_smul, star_add, star_star, star_trivial, add_comm]
  have spj : star pj = pj := by
    rw [hpj, star_smul, star_add, star_star, star_trivial, add_comm]
  have ei : ai = bi + pi := by
    rw [hbi, hpi, ← smul_add]
    rw [show ai - star ai + (ai + star ai) = (2 : ℝ) • ai by rw [two_smul]; abel]
    rw [smul_smul]; norm_num
  have ej : aj = bj + pj := by
    rw [hbj, hpj, ← smul_add]
    rw [show aj - star aj + (aj + star aj) = (2 : ℝ) • aj by rw [two_smul]; abel]
    rw [smul_smul]; norm_num
  have hsum : D + (ai * aj - aj * ai) = X + Y := by
    rw [hX, hY, ei, ej]
    have : (1/2 : ℝ) • (D - star D) + (1/2 : ℝ) • (D + star D) = D := by
      rw [← smul_add, show D - star D + (D + star D) = (2 : ℝ) • D by rw [two_smul]; abel,
        smul_smul]; norm_num
    generalize (1/2 : ℝ) • (D - star D) = E at this ⊢
    generalize (1/2 : ℝ) • (D + star D) = F at this ⊢
    rw [← this]; noncomm_ring
  have sX : star X = -X := by
    rw [hX]
    simp only [star_add, star_sub, star_smul, star_mul, star_star, star_trivial, sbi, sbj, spi,
      spj]
    rw [show star D - D = -(D - star D) by abel, smul_neg]
    generalize (1/2 : ℝ) • (D - star D) = E
    noncomm_ring
  have sY : star Y = Y := by
    rw [hY]
    simp only [star_add, star_sub, star_smul, star_mul, star_star, star_trivial, sbi, sbj, spi,
      spj]
    rw [add_comm (star D) D]
    generalize (1/2 : ℝ) • (D + star D) = F
    noncomm_ring
  rw [hsum]
  constructor
  · intro h
    have hXY : X = -Y := eq_neg_of_add_eq_zero_left h
    have h1 : star X = -Y := by rw [hXY, star_neg, sY]
    have h2 : X = -X := by rw [← sX, h1, hXY]
    have h3 : (2 : ℝ) • X = 0 := by rw [two_smul]; nth_rewrite 2 [h2]; abel
    have hX0 : X = 0 := by
      have := congrArg (fun z => (1/2 : ℝ) • z) h3
      simpa [smul_smul] using this
    refine ⟨hX0, ?_⟩
    rw [hX0, zero_add] at h; exact h
  · rintro ⟨h1, h2⟩; rw [h1, h2, add_zero]

theorem dU {d n : ℕ} (f : OMA.S_mo_336193.Coordinates d → Matrix (Fin n) (Fin n) ℂ)
    (U : Set (OMA.S_mo_336193.Coordinates d)) (hU : IsOpen U) (x : OMA.S_mo_336193.Coordinates d)
    (hx : x ∈ U) (hf : DifferentiableWithinAt ℝ f U x) (v : OMA.S_mo_336193.Coordinates d) :
    fderivWithin ℝ (fun y => OMA.S_mo_336193.unitaryPart (f y)) U x v =
      (1/2 : ℝ) • (fderivWithin ℝ f U x v - star (fderivWithin ℝ f U x v)) := by
  have h := hf.hasFDerivWithinAt
  have h2 := (h.sub h.star).const_smul (1/2 : ℝ)
  have he : (fun y => OMA.S_mo_336193.unitaryPart (f y)) =
      (1/2 : ℝ) • (f - fun y => star (f y)) := by
    funext y; simp [OMA.S_mo_336193.unitaryPart, Matrix.star_eq_conjTranspose]
  have h3 : fderivWithin ℝ (fun y => OMA.S_mo_336193.unitaryPart (f y)) U x =
      (1/2 : ℝ) • (fderivWithin ℝ f U x -
        ((starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ) ∘L fderivWithin ℝ f U x) := by
    rw [he]; exact h2.fderivWithin (hU.uniqueDiffWithinAt hx)
  rw [h3]
  simp

theorem dH {d n : ℕ} (f : OMA.S_mo_336193.Coordinates d → Matrix (Fin n) (Fin n) ℂ)
    (U : Set (OMA.S_mo_336193.Coordinates d)) (hU : IsOpen U) (x : OMA.S_mo_336193.Coordinates d)
    (hx : x ∈ U) (hf : DifferentiableWithinAt ℝ f U x) (v : OMA.S_mo_336193.Coordinates d) :
    fderivWithin ℝ (fun y => OMA.S_mo_336193.hermitianPart (f y)) U x v =
      (1/2 : ℝ) • (fderivWithin ℝ f U x v + star (fderivWithin ℝ f U x v)) := by
  have h := hf.hasFDerivWithinAt
  have h2 := (h.add h.star).const_smul (1/2 : ℝ)
  have he : (fun y => OMA.S_mo_336193.hermitianPart (f y)) =
      (1/2 : ℝ) • (f + fun y => star (f y)) := by
    funext y; simp [OMA.S_mo_336193.hermitianPart, Matrix.star_eq_conjTranspose]
  have h3 : fderivWithin ℝ (fun y => OMA.S_mo_336193.hermitianPart (f y)) U x =
      (1/2 : ℝ) • (fderivWithin ℝ f U x +
        ((starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ) ∘L fderivWithin ℝ f U x) := by
    rw [he]; exact h2.fderivWithin (hU.uniqueDiffWithinAt hx)
  rw [h3]
  simp

end OMA.W276.P336193

open scoped ContDiff Matrix Matrix.Norms.Elementwise in
theorem OMA.solution : type_of% @OMA.S_mo_336193.main := by
  intro d n U hU A hA
  simp only
  have hdiff : ∀ i, ∀ x ∈ U, DifferentiableWithinAt ℝ (A i) U x := fun i x hx =>
    ((hA i).differentiableOn (by simp)) x hx
  have key : ∀ x ∈ U, ∀ i j,
      (OMA.S_mo_336193.curvature U A x i j = 0) ↔
      (OMA.S_mo_336193.curvature U (fun i x => OMA.S_mo_336193.unitaryPart (A i x)) x i j +
          OMA.S_mo_336193.matrixCommutator (OMA.S_mo_336193.hermitianPart (A i x))
            (OMA.S_mo_336193.hermitianPart (A j x)) = 0 ∧
        OMA.S_mo_336193.covariantExteriorDerivative U
          (fun i x => OMA.S_mo_336193.unitaryPart (A i x))
          (fun i x => OMA.S_mo_336193.hermitianPart (A i x)) x i j = 0) := by
    intro x hx i j
    simp only [OMA.S_mo_336193.curvature, OMA.S_mo_336193.covariantExteriorDerivative,
      OMA.S_mo_336193.exteriorDerivative, OMA.S_mo_336193.matrixCommutator]
    rw [OMA.W276.P336193.dU _ U hU x hx (hdiff j x hx),
      OMA.W276.P336193.dU _ U hU x hx (hdiff i x hx),
      OMA.W276.P336193.dH _ U hU x hx (hdiff j x hx),
      OMA.W276.P336193.dH _ U hU x hx (hdiff i x hx)]
    apply OMA.W276.P336193.alg (A i x) (A j x)
      (OMA.S_mo_336193.unitaryPart (A i x)) (OMA.S_mo_336193.unitaryPart (A j x))
      (OMA.S_mo_336193.hermitianPart (A i x)) (OMA.S_mo_336193.hermitianPart (A j x))
      (fderivWithin ℝ (A j) U x (Pi.single i 1) - fderivWithin ℝ (A i) U x (Pi.single j 1))
    · simp [OMA.S_mo_336193.unitaryPart, Matrix.star_eq_conjTranspose]
    · simp [OMA.S_mo_336193.unitaryPart, Matrix.star_eq_conjTranspose]
    · simp [OMA.S_mo_336193.hermitianPart, Matrix.star_eq_conjTranspose]
    · simp [OMA.S_mo_336193.hermitianPart, Matrix.star_eq_conjTranspose]
    · rw [star_sub]; module
    · rw [star_sub]; module
  constructor
  · intro h
    exact ⟨fun x hx i j => ((key x hx i j).1 (h x hx i j)).1,
      fun x hx i j => ((key x hx i j).1 (h x hx i j)).2⟩
  · rintro ⟨h1, h2⟩ x hx i j
    exact (key x hx i j).2 ⟨h1 x hx i j, h2 x hx i j⟩

