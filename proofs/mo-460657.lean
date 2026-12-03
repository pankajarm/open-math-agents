import OMAStatements.S_mo_460657
import Mathlib

namespace OMA.W202
open OMA.S_mo_460657
open scoped InnerProductSpace

def cr (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

def dt (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def pp (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![-(x 1 * x 0), 1 - x 1 * x 1, -(x 1 * x 2)]

def qq (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![-(x 2), 0, x 0]

def Jf (x v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let u : Fin 3 → ℝ := fun i => v i - dt v (pp x) * qq x i
  let k := cr x u
  fun i => k i + dt k (pp x) * qq x i

noncomputable def Jm (x : E 2) : E 2 →L[ℝ] E 2 :=
  ∑ i : Fin 3, ∑ j : Fin 3, Jf (fun l => x l) (Pi.single j 1) i •
    ((EuclideanSpace.proj j : E 2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))

theorem Jm_apply (x v : E 2) (k : Fin 3) : Jm x v k = Jf (fun l => x l) (fun l => v l) k := by
  simp [Jm, Fin.sum_univ_three]
  fin_cases k <;> simp [Jf, cr, dt, pp, qq] <;> ring

theorem inner3 (x v : E 2) : ⟪x, v⟫_ℝ = x 0 * v 0 + x 1 * v 1 + x 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem sph (x : E 2) (h : x ∈ Metric.sphere (0 : E 2) 1) : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  have : ‖x‖ = 1 := by simpa using h
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at this
  simpa using this

theorem norm3 (x : E 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
    Fin.sum_univ_three]
  simp

theorem Jm_smooth : ContDiff ℝ (⊤ : ℕ∞) Jm := by
  unfold Jm
  refine ContDiff.sum (fun i _ => ContDiff.sum (fun j _ =>
    ContDiff.smul (f := fun x : E 2 => Jf (fun l => x l) (Pi.single j 1) i) ?_ contDiff_const))
  fin_cases i <;> fin_cases j <;> simp [Jf, cr, dt, pp, qq] <;> fun_prop

theorem Jm_acs : IsAlmostComplexOnSphere 2 Jm := by
  intro x hx v hv
  have h1 := sph x hx
  rw [inner3] at hv
  refine ⟨?_, ?_⟩
  · rw [inner3, Jm_apply, Jm_apply, Jm_apply]
    simp [Jf, cr, dt, pp, qq]
    ring
  · ext k
    rw [Jm_apply]
    simp only [Jm_apply]
    fin_cases k
    · simp [Jf, cr, dt, pp, qq]
      linear_combination (-(v 0)) * h1 + (x 0 + (x 1 - x 1 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) * (-(x 2))) * hv
    · simp [Jf, cr, dt, pp, qq]
      linear_combination (-(v 1)) * h1 + (x 1) * hv
    · simp [Jf, cr, dt, pp, qq]
      linear_combination (-(v 2)) * h1 + (x 2 + (x 1 - x 1 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) * (x 0)) * hv

theorem aux : ¬ (∀ (n : ℕ) (J : E n → (E n →L[ℝ] E n)),
    ContDiff ℝ (⊤ : ℕ∞) J → IsAlmostComplexOnSphere n J →
    ∃ c : E n →ₗ[ℝ] E n →ₗ[ℝ] E n, IsCrossProduct c ∧
      ∀ x ∈ Metric.sphere (0 : E n) 1, ∀ v : E n, ⟪x, v⟫_ℝ = 0 → c x v = J x v) := by
  intro h
  obtain ⟨c, ⟨_, _, hn⟩, hc⟩ := h 2 Jm Jm_smooth Jm_acs
  have hx : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ Metric.sphere (0 : E 2) 1 := by
    simp
  have hv : ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), EuclideanSpace.single (1 : Fin 3) (1 : ℝ)⟫_ℝ = 0 := by
    rw [inner3]; simp
  have e := hn (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  rw [hc _ hx _ hv, hv, norm3, norm3, norm3] at e
  simp only [Jm_apply] at e
  simp [Jf, cr, dt, pp, qq] at e


end OMA.W202

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460657.main) := OMA.W202.aux

