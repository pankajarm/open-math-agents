import OMAStatements.S_mo_185823_c2
import Mathlib

namespace OMAW6.mo185823

open OMA.S_mo_185823_c2

theorem sr_eq {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (T : A) (z : ℂ) :
    semiResolvent T z = ∑' n : ℕ, (z • T) ^ n := by
  unfold semiResolvent
  congr 1
  funext n
  rw [smul_pow]

theorem small {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (T : A) (z : ℂ)
    (h : ‖z‖ * ‖T‖ < 1) : ‖z • T‖ < 1 :=
  lt_of_le_of_lt (norm_smul_le z T) h

theorem inv_l {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (T : A) (z : ℂ)
    (h : ‖z‖ * ‖T‖ < 1) : (1 - z • T) * semiResolvent T z = 1 := by
  rw [sr_eq]; exact mul_neg_geom_series _ (small T z h)

theorem inv_r {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (T : A) (z : ℂ)
    (h : ‖z‖ * ‖T‖ < 1) : semiResolvent T z * (1 - z • T) = 1 := by
  rw [sr_eq]; exact geom_series_mul_neg _ (small T z h)

end OMAW6.mo185823

open OMAW6.mo185823 OMA.S_mo_185823_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_185823_c2.main := by
  intro A _ _ _ T z w hz hw
  have hzl := inv_l T z hz
  have hzr := inv_r T z hz
  have hwl := inv_l T w hw
  have hwr := inv_r T w hw
  set Rz := semiResolvent T z
  set Rw := semiResolvent T w
  have hsum : Summable (fun n : ℕ => z ^ n • T ^ n) := by
    have := summable_geometric_of_norm_lt_one (small T z hz)
    refine this.congr (fun n => ?_)
    rw [smul_pow]
  have hcomm : (1 - z • T) * (1 - w • T) = (1 - w • T) * (1 - z • T) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm, mul_comm z w]
    abel
  have e1 : Rw * Rz * ((1 - z • T) * (1 - w • T)) = 1 := by
    rw [mul_assoc, ← mul_assoc Rz, hzr, one_mul, hwr]
  have e2 : ((1 - w • T) * (1 - z • T)) * (Rz * Rw) = 1 := by
    rw [mul_assoc, ← mul_assoc (1 - z • T), hzl, one_mul, hwl]
  have hRR : Rz * Rw = Rw * Rz := by
    calc Rz * Rw = (Rw * Rz * ((1 - z • T) * (1 - w • T))) * (Rz * Rw) := by rw [e1, one_mul]
      _ = Rw * Rz * (((1 - w • T) * (1 - z • T)) * (Rz * Rw)) := by rw [hcomm, mul_assoc]
      _ = Rw * Rz := by rw [e2, mul_one]
  refine ⟨hsum, hzl, hzr, hRR, ?_⟩
  have hdiff : (1 - w • T) - (1 - z • T) = (z - w) • T := by
    rw [sub_smul]; abel
  calc Rz - Rw = Rz * ((1 - w • T) - (1 - z • T)) * Rw := by
          rw [mul_sub, sub_mul, mul_assoc, hwl, mul_one, hzr, one_mul]
    _ = (z - w) • (Rz * T * Rw) := by
          rw [hdiff, mul_smul_comm, smul_mul_assoc]
