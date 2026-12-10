import OMAStatements.S_mo_225395
import Mathlib

open OMA.S_mo_225395 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225395.main) := by
  intro h
  obtain ⟨N, hN⟩ := h (1/2) (1/2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨T, -, -, -, hd⟩ := hN (2 * (N + 8)) (by omega) (by omega) ⟨N + 8, by ring⟩
  have hm : (8 : ℝ) ≤ ((2 * (N + 8) : ℕ) : ℝ) := by push_cast; linarith [(N.cast_nonneg : (0:ℝ) ≤ N)]
  set m : ℝ := ((2 * (N + 8) : ℕ) : ℝ) with hmdef
  have hmpos : (0 : ℝ) < m := by linarith
  have h0 : ⌊(1 / (4 * m)) * m⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]
    rw [show (1 / (4 * m)) * m = 1 / 4 by field_simp]
    norm_num
  have hb1 : (0 : ℝ) < 1 / (4 * m) := by positivity
  have hb2 : 1 / (4 * m) < (1 / 2 : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have key := hd (1 / (4 * m)) hb1 hb2
    (fun i => Fin.elim0 (Fin.cast h0 i)) (fun i => Fin.elim0 (Fin.cast h0 i))
    (fun a => Fin.elim0 (Fin.cast h0 a)) (fun a => Fin.elim0 (Fin.cast h0 a))
    (fun i => Fin.elim0 (Fin.cast h0 i)) (fun i => Fin.elim0 (Fin.cast h0 i))
  exact key.1 (fun i => Fin.elim0 (Fin.cast h0 i))
