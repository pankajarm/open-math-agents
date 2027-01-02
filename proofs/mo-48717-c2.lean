import OMAStatements.S_mo_48717_c2
import Mathlib

namespace Mo48717c2

open OMA.S_mo_48717_c2 Matrix

lemma hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma hs3 : s ^ 3 = 2 * s := by rw [pow_succ, hs]

lemma hs4 : s ^ 4 = 4 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, hs]; norm_num

lemma spos : 0 < s := Real.sqrt_pos.mpr (by norm_num)

lemma r1sq : R1 * R1 = 1 := by (ext i j; fin_cases i <;> fin_cases j <;>
    simp [G, R1, R2, R3, Matrix.mul_apply, Fin.sum_univ_three, pow_succ, Matrix.one_apply] <;>
    (try ring_nf) <;> (try simp only [hs, hs3, hs4]) <;> (try ring_nf))
lemma r2sq : R2 * R2 = 1 := by (ext i j; fin_cases i <;> fin_cases j <;>
    simp [G, R1, R2, R3, Matrix.mul_apply, Fin.sum_univ_three, pow_succ, Matrix.one_apply] <;>
    (try ring_nf) <;> (try simp only [hs, hs3, hs4]) <;> (try ring_nf))
lemma r3sq : R3 * R3 = 1 := by (ext i j; fin_cases i <;> fin_cases j <;>
    simp [G, R1, R2, R3, Matrix.mul_apply, Fin.sum_univ_three, pow_succ, Matrix.one_apply] <;>
    (try ring_nf) <;> (try simp only [hs, hs3, hs4]) <;> (try ring_nf))
lemma r1G : R1ᵀ * G * R1 = G := by (ext i j; fin_cases i <;> fin_cases j <;>
    simp [G, R1, R2, R3, Matrix.mul_apply, Fin.sum_univ_three, pow_succ, Matrix.one_apply] <;>
    (try ring_nf) <;> (try simp only [hs, hs3, hs4]) <;> (try ring_nf))
lemma r2G : R2ᵀ * G * R2 = G := by (ext i j; fin_cases i <;> fin_cases j <;>
    simp [G, R1, R2, R3, Matrix.mul_apply, Fin.sum_univ_three, pow_succ, Matrix.one_apply] <;>
    (try ring_nf) <;> (try simp only [hs, hs3, hs4]) <;> (try ring_nf))
lemma r3G : R3ᵀ * G * R3 = G := by (ext i j; fin_cases i <;> fin_cases j <;>
    simp [G, R1, R2, R3, Matrix.mul_apply, Fin.sum_univ_three, pow_succ, Matrix.one_apply] <;>
    (try ring_nf) <;> (try simp only [hs, hs3, hs4]) <;> (try ring_nf))

lemma r1det : R1.det = -1 := by simp [R1, Matrix.det_fin_three]
lemma r2det : R2.det = -1 := by simp [R2, Matrix.det_fin_three]
lemma r3det : R3.det = -1 := by simp [R3, Matrix.det_fin_three]

lemma Gdet : G.det = -s / 4 := by
  simp [G, Matrix.det_fin_three]; ring_nf; simp only [hs]; ring

lemma preserve {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * G * A = G) (hB : Bᵀ * G * B = G) :
    (A * B)ᵀ * G * (A * B) = G := by
  rw [transpose_mul]
  calc Bᵀ * Aᵀ * G * (A * B) = Bᵀ * (Aᵀ * G * A) * B := by simp only [Matrix.mul_assoc]
    _ = G := by rw [hA, hB]

lemma a2 : (R1 * R2) ^ 2 = !![-1, 0, s + 2; 0, -1, s + 2; 0, 0, 1] := by
  rw [pow_two]; (ext i j; fin_cases i <;> fin_cases j <;>
    simp [G, R1, R2, R3, Matrix.mul_apply, Fin.sum_univ_three, pow_succ, Matrix.one_apply] <;>
    (try ring_nf) <;> (try simp only [hs, hs3, hs4]) <;> (try ring_nf))

lemma b3 : (R2 * R3) ^ 3 = 1 := by
  rw [pow_succ, pow_two]; (ext i j; fin_cases i <;> fin_cases j <;>
    simp [G, R1, R2, R3, Matrix.mul_apply, Fin.sum_univ_three, pow_succ, Matrix.one_apply] <;>
    (try ring_nf) <;> (try simp only [hs, hs3, hs4]) <;> (try ring_nf))

lemma c3 : (R3 * R1) ^ 3 = 1 := by
  rw [pow_succ, pow_two]; (ext i j; fin_cases i <;> fin_cases j <;>
    simp [G, R1, R2, R3, Matrix.mul_apply, Fin.sum_univ_three, pow_succ, Matrix.one_apply] <;>
    (try ring_nf) <;> (try simp only [hs, hs3, hs4]) <;> (try ring_nf))

end Mo48717c2

open OMA.S_mo_48717_c2 Matrix Mo48717c2 in
theorem OMA.solution : type_of% @OMA.S_mo_48717_c2.main := by
  have hdet : G.det = -s / 4 := Gdet
  refine ⟨⟨by simp [G], ?_, hdet, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [G]; ring_nf; rw [hs]; norm_num
  · rw [hdet]; linarith [spos]
  · intro R hR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl
    · exact ⟨r1sq, r1G, r1det⟩
    · exact ⟨r2sq, r2G, r2det⟩
    · exact ⟨r3sq, r3G, r3det⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨preserve r1G r2G, by rw [det_mul, r1det, r2det]; norm_num⟩
    · exact ⟨preserve r2G r3G, by rw [det_mul, r2det, r3det]; norm_num⟩
    · exact ⟨preserve r3G r1G, by rw [det_mul, r3det, r1det]; norm_num⟩
  · calc R1 * R2 * (R2 * R3) * (R3 * R1) = R1 * (R2 * R2) * (R3 * R3) * R1 := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [r2sq, r3sq, Matrix.mul_one, Matrix.mul_one, r1sq]
  · rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, a2]; (ext i j; fin_cases i <;> fin_cases j <;>
    simp [G, R1, R2, R3, Matrix.mul_apply, Fin.sum_univ_three, pow_succ, Matrix.one_apply] <;>
    (try ring_nf) <;> (try simp only [hs, hs3, hs4]) <;> (try ring_nf))
  · rw [a2]; intro h
    have := congrFun (congrFun h 0) 0
    simp at this; norm_num at this
  · exact b3
  · intro h
    have := congrFun (congrFun h 1) 1
    simp [R2, R3, Matrix.mul_apply, Fin.sum_univ_three] at this
  · exact c3
  · intro h
    have := congrFun (congrFun h 2) 2
    simp [R1, R3, Matrix.mul_apply, Fin.sum_univ_three] at this
