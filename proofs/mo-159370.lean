import OMAStatements.S_mo_159370
import Mathlib

namespace OMA.W254

open Filter Asymptotics

def sa (n : ℕ) : ℕ := if Even n then n else n ^ 2
def sb (n : ℕ) : ℕ := if Even n then n ^ 2 else n

theorem le_sa (n : ℕ) : n ≤ sa n := by
  unfold sa; split_ifs
  · exact le_rfl
  · exact Nat.le_self_pow (by norm_num) n
theorem le_sb (n : ℕ) : n ≤ sb n := by
  unfold sb; split_ifs
  · exact Nat.le_self_pow (by norm_num) n
  · exact le_rfl

theorem notBigO (f g : ℕ → ℕ) (hf : ∀ M : ℕ, ∃ n ≥ M, 0 < g n ∧ (M + 1 : ℝ) * g n ≤ f n) :
    ¬ (fun n => (f n : ℝ)) =O[atTop] (fun n => (g n : ℝ)) := by
  intro h
  obtain ⟨c, hc, hw⟩ := h.exists_pos
  rw [IsBigOWith, eventually_atTop] at hw
  obtain ⟨N, hN⟩ := hw
  obtain ⟨n, hn, hg, hfn⟩ := hf (N + ⌈c⌉₊)
  have h1 := hN n (by omega)
  simp only [Real.norm_natCast] at h1
  have hgpos : (0 : ℝ) < g n := by exact_mod_cast hg
  have h2 : ((N + ⌈c⌉₊ : ℕ) + 1 : ℝ) ≤ c := by
    have := le_trans hfn h1
    exact le_of_mul_le_mul_right this hgpos
  have h3 : c ≤ (⌈c⌉₊ : ℝ) := Nat.le_ceil c
  push_cast at h2
  have : (0:ℝ) ≤ N := Nat.cast_nonneg N
  linarith

theorem key_ab : ∀ M : ℕ, ∃ n ≥ M, 0 < sb n ∧ (M + 1 : ℝ) * sb n ≤ sa n := by
  intro M
  refine ⟨2 * M + 1, by omega, ?_, ?_⟩
  · have : ¬ Even (2 * M + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one M
    simp [sb, this]
  · have : ¬ Even (2 * M + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one M
    simp only [sa, sb, this, if_false]
    push_cast
    nlinarith
theorem key_ba : ∀ M : ℕ, ∃ n ≥ M, 0 < sa n ∧ (M + 1 : ℝ) * sa n ≤ sb n := by
  intro M
  refine ⟨2 * M + 2, by omega, ?_, ?_⟩
  · have : Even (2 * M + 2) := ⟨M + 1, by ring⟩
    simp [sa, this]
  · have : Even (2 * M + 2) := ⟨M + 1, by ring⟩
    simp only [sa, sb, this, if_true]
    push_cast
    nlinarith

end OMA.W254

open Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159370.main) := by
  rintro ⟨ι, lo, wf, φ, _, h⟩
  let A : OMA.S_mo_159370.Seq := ⟨OMA.W254.sa, tendsto_atTop_mono OMA.W254.le_sa tendsto_id⟩
  let B : OMA.S_mo_159370.Seq := ⟨OMA.W254.sb, tendsto_atTop_mono OMA.W254.le_sb tendsto_id⟩
  rcases le_total (φ A) (φ B) with hab | hba
  · exact OMA.W254.notBigO _ _ OMA.W254.key_ab ((h A B).mpr hab)
  · exact OMA.W254.notBigO _ _ OMA.W254.key_ba ((h B A).mpr hba)
