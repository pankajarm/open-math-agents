import OMAStatements.S_mo_317544_c2
import Mathlib.Tactic.Linarith
open OMA.S_mo_317544_c2

theorem OMA.solution : type_of% @OMA.S_mo_317544_c2.main := by
  intro g _ U J P M inv scalar pos transport j
  obtain ⟨N, hn⟩ := inv j
  obtain ⟨n,m,nz,he⟩ := scalar j
  obtain ⟨i,hi⟩ := pos j
  have entry (a b : Fin (2*g)) := congrArg (fun A : Matrix (Fin (2*g)) (Fin (2*g)) ℤ => A a b) he
  simp only [Matrix.smul_apply, smul_eq_mul] at entry
  have hd : n * M j i i = m := by simpa using entry i i
  have eq : M j = M j i i • (1 : Matrix (Fin (2*g)) (Fin (2*g)) ℤ) := by
    ext a b
    rw [Matrix.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ nz
    rw [← mul_assoc, hd]
    exact entry a b
  rw [eq, Matrix.smul_mul, one_mul] at hn
  have hu : M j i i * N i i = 1 := by
    simpa [smul_eq_mul] using congrArg (fun A : Matrix (Fin (2*g)) (Fin (2*g)) ℤ => A i i) hn
  have unit : IsUnit (M j i i) := ⟨⟨_, N i i, hu, by rw [mul_comm, hu]⟩, rfl⟩
  have one : M j i i = 1 := (Int.isUnit_iff.mp unit).resolve_right (by omega)
  have e : M j = 1 := by simpa only [one, one_smul] using eq
  refine ⟨e, ⟨fun p => ?_⟩⟩
  obtain ⟨x,y,z,xy,h⟩ := transport j e p
  have H := sq_nonneg (U x y)
  have Z := sq_nonneg z
  rcases xy with hx | hy
  · linarith [sq_pos_of_ne_zero (pow_ne_zero (g+1) hx), sq_nonneg (y ^ (g+1))]
  · linarith [sq_pos_of_ne_zero (pow_ne_zero (g+1) hy), sq_nonneg (x ^ (g+1))]
