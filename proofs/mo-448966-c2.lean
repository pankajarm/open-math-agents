import OMAStatements.S_mo_448966_c2
import Mathlib

namespace P448966
open OMA.S_mo_448966_c2
open scoped ContDiff

variable {u v φ : ST → ℝ}

lemma sD (a : Fin 4) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (D a u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma dif (hu : ContDiff ℝ ∞ u) (x : ST) : DifferentiableAt ℝ u x := (hu.differentiable (by simp)) x

lemma D_add (a : Fin 4) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    D a (fun x => u x + v x) = fun x => D a u x + D a v x := by
  funext x
  unfold D
  rw [fderiv_fun_add (dif hu x) (dif hv x)]; rfl

lemma D_neg (a : Fin 4) : D a (fun x => -u x) = fun x => -D a u x := by
  funext x
  unfold D
  rw [fderiv_fun_neg]; rfl

lemma D_mul (a : Fin 4) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    D a (fun x => u x * v x) = fun x => u x * D a v x + v x * D a u x := by
  funext x
  unfold D
  rw [fderiv_fun_mul (dif hu x) (dif hv x)]; rfl

lemma D_sum (a : Fin 4) {w : Fin 3 → ST → ℝ} (hw : ∀ i, ContDiff ℝ ∞ (w i)) :
    D a (fun x => ∑ i, w i x) = fun x => ∑ i, D a (w i) x := by
  funext x
  unfold D
  rw [fderiv_fun_sum fun i _ => dif (hw i) x, sum_apply]

lemma D_comm (a b : Fin 4) (hu : ContDiff ℝ ∞ u) : D a (D b u) = D b (D a u) := by
  funext x
  have h1 : ∀ v w : ST, fderiv ℝ (fun y => fderiv ℝ u y v) x w = fderiv ℝ (fderiv ℝ u) x w v := by
    intro v w
    have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
      ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have hs : IsSymmSndFDerivAt ℝ u x := (hu.contDiffAt).isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  change fderiv ℝ (fun y => fderiv ℝ u y (Pi.single b 1)) x (Pi.single a 1) =
    fderiv ℝ (fun y => fderiv ℝ u y (Pi.single a 1)) x (Pi.single b 1)
  rw [h1, h1]
  exact hs _ _

lemma s_inv (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x, 0 < φ x) : ContDiff ℝ ∞ (fun x => (φ x)⁻¹) :=
  hφ.inv fun x => (h0 x).ne'

lemma D_inv (a : Fin 4) (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x, 0 < φ x) :
    D a (fun x => (φ x)⁻¹) = fun x => -((φ x ^ 2)⁻¹ * D a φ x) := by
  funext x
  have h1 := congrFun (D_mul a hφ (s_inv hφ h0)) x
  have h2 : (fun x => φ x * (φ x)⁻¹) = fun _ => (1 : ℝ) := by
    funext y; exact mul_inv_cancel₀ (h0 y).ne'
  rw [h2] at h1
  have h3 : D a (fun _ => (1 : ℝ)) x = 0 := by unfold D; simp
  rw [h3] at h1
  have := (h0 x).ne'
  field_simp at h1 ⊢
  linarith

lemma s_lap (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (lap u) :=
  ContDiff.sum fun i _ => sD _ (sD _ hu)

lemma D_lap (a : Fin 4) (hu : ContDiff ℝ ∞ u) : D a (lap u) = lap (D a u) := by
  unfold lap
  rw [D_sum a fun i => sD _ (sD _ hu)]
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_comm a _ (sD _ hu), D_comm a _ hu]

/-- φ² times the wave operator, without a coefficient on the second time derivative. -/
lemma wave_sq (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x, 0 < φ x) (hu : ContDiff ℝ ∞ u) (x : ST) :
    φ x ^ 2 * wave φ u x =
      (-D 0 (D 0 u) x + ((φ x)⁻¹ * D 0 φ x) * D 0 u x) + φ x ^ 2 * lap u x := by
  unfold wave
  rw [D_mul 0 (s_inv hφ h0) (sD 0 hu), D_inv 0 hφ h0]
  have := (h0 x).ne'
  field_simp
  ring

lemma lap_sum {w : Fin 3 → ST → ℝ} (hw : ∀ i, ContDiff ℝ ∞ (w i)) (x : ST) :
    lap (fun x => ∑ i, w i x) x = ∑ i, lap (w i) x := by
  unfold lap
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_sum _ hw, D_sum _ fun l => sD _ (hw l)]

lemma wave_sum (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x, 0 < φ x) {w : Fin 3 → ST → ℝ}
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (x : ST) :
    φ x ^ 2 * wave φ (fun x => ∑ i, w i x) x = ∑ i, φ x ^ 2 * wave φ (w i) x := by
  rw [wave_sq hφ h0 (ContDiff.sum fun i _ => hw i), lap_sum hw, D_sum _ hw, D_sum _ fun l => sD _ (hw l)]
  simp_rw [wave_sq hφ h0 (hw _)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]

/-- Commuting ∇_i with φ² times the wave operator produces no second time derivative. -/
lemma commute (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ x, 0 < φ x) (hu : ContDiff ℝ ∞ u) (a : Fin 4) (x : ST) :
    D a (fun y => φ y ^ 2 * wave φ u y) x = φ x ^ 2 * wave φ (D a u) x
      + D a (fun y => (φ y)⁻¹ * D 0 φ y) x * D 0 u x + D a (fun y => φ y ^ 2) x * lap u x := by
  have e : (fun y => φ y ^ 2 * wave φ u y) = fun y =>
      (-D 0 (D 0 u) y + ((φ y)⁻¹ * D 0 φ y) * D 0 u y) + φ y ^ 2 * lap u y :=
    funext fun y => wave_sq hφ h0 hu y
  have s1 : ContDiff ℝ ∞ fun y => (φ y)⁻¹ * D 0 φ y := (s_inv hφ h0).mul (sD 0 hφ)
  have s2 : ContDiff ℝ ∞ fun y => φ y ^ 2 := hφ.pow 2
  have s3 := sD 0 (sD 0 hu)
  rw [e, D_add a (s3.neg.add (s1.mul (sD 0 hu))) (s2.mul (s_lap hu)), D_add a s3.neg (s1.mul (sD 0 hu)),
    D_neg, D_mul a s1 (sD 0 hu), D_mul a s2 (s_lap hu), wave_sq hφ h0 (sD a hu),
    D_comm a 0 (sD 0 hu), D_comm a 0 hu, D_lap a hu]
  ring

end P448966

open P448966 OMA.S_mo_448966_c2 in
open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_448966_c2.main := by
  intro φ c k f hφ hc hk hf h0 hell heq j x
  constructor
  · have h1 : ∀ i, (fun y => φ y ^ 2 * wave φ (k i j) y) =
        fun y => D i.succ (D j.succ (D 0 φ)) y + φ y ^ 2 * f i j y := by
      intro i
      funext y
      rw [heq, mul_add, mul_inv_cancel_left₀ (pow_ne_zero 2 (h0 y).ne')]
    have h2 : ∀ i : Fin 3, φ x ^ 2 * wave φ (D i.succ (k i j)) x =
        D i.succ (D i.succ (D j.succ (D 0 φ))) x + (D i.succ (fun y => φ y ^ 2 * f i j y) x
            - D i.succ (fun y => (φ y)⁻¹ * D 0 φ y) x * D 0 (k i j) x
            - D i.succ (fun y => φ y ^ 2) x * lap (k i j) x) := by
      intro i
      have h3 := commute hφ h0 (hk i j) i.succ x
      rw [h1 i, D_add _ (sD _ (sD _ (sD _ hφ))) ((hφ.pow 2).mul (hf i j))] at h3
      linarith
    have h4 : lap φ = fun y => c y * φ y := funext hell
    unfold divg
    rw [wave_sum hφ h0 fun i => sD _ (hk i j), Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib]
    congr 1
    change lap (D j.succ (D 0 φ)) x = _
    rw [← D_lap _ (sD 0 hφ), ← D_lap _ hφ, h4]
  · rw [D_mul 0 hc hφ, D_add _ (hc.mul (sD 0 hφ)) (hφ.mul (sD 0 hc)), D_mul _ hc (sD 0 hφ), D_mul _ hφ (sD 0 hc)]
    ring
