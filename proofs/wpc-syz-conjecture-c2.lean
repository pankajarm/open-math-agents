import OMAStatements.S_wpc_syz_conjecture_c2
import Mathlib.Tactic.Ring

open OMA.S_wpc_syz_conjecture_c2

private lemma phase {B : Frame} (h : 0 < det B) : special B := by
  constructor
  · intro u v
    simp [imVol,vertical,omegaForm,dot,det]
  · have eq : reVol (vertical B.1) (vertical B.2) = -(det B) := by
      simp [reVol,vertical,det]
    rw [eq]
    exact neg_neg_of_pos h

private lemma dual (B D : Frame)
    (l : ∀ x, periods D (readings B x) = x)
    (r : ∀ x, readings B (periods D x) = x) (v : V) :
    integralOn B v ↔ belongs D v := by
  constructor
  · rintro ⟨i,j,h⟩
    refine ⟨i,j,?_⟩
    rw [← h,l]
  · rintro ⟨i,j,h⟩
    refine ⟨i,j,?_⟩
    rw [← h,r]

theorem OMA.solution : type_of% @OMA.S_wpc_syz_conjecture_c2.main := by
  intro B h
  let g := (det B)⁻¹
  let D : Frame := ((B.2.2*g,-B.2.1*g),(-B.1.2*g,B.1.1*g))
  have inv : det B*g = 1 := mul_inv_cancel₀ h.ne'
  have eq : det B*det D = 1 := by
    calc
      _ = (det B*g)^2 := by simp only [det,D]; ring
      _ = 1 := by rw [inv,one_pow]
  have hd : 0 < det D := by
    apply pos_of_mul_pos_right _ h.le
    rw [eq]
    exact zero_lt_one
  have scale (x : V) : (x.1*(det B*g),x.2*(det B*g)) = x := by simp [inv]
  refine ⟨D,eq,phase h,phase hd,dual B D ?_ ?_,dual D B ?_ ?_⟩
  all_goals
    intro x
    apply Eq.trans _ (scale x)
    apply Prod.ext <;> simp only [periods,readings,dot,det,D] <;> ring
