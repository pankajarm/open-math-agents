import OMAStatements.S_oeis_a176328_c2
import Mathlib

-- Part (i) is the proof on upstream main (proofs/oeis-a176328.lean, shorter proof by
-- adamwoodland-personal, PR 108754), copied with the namespace of the statement renamed.
-- Rewrite B(2) = B(1) + n, kill the odd Bernoulli number for n > 1, and read off the numerator of an odd integer over 2.
private theorem parent_main : ∀ n : ℕ, OMA.S_oeis_a176328_c2.a (2 * n + 1) = -(2 * n + 1 : ℤ) := fun n => by
  have h := Polynomial.bernoulli_eval_one_add (2*n+1) 1
  norm_num at h
  norm_num [OMA.S_oeis_a176328_c2.a, h, pow_succ, pow_mul]
  rcases n with _ | n
  · norm_num
  norm_num [bernoulli'_eq_zero_of_odd ⟨n+1, rfl⟩]
  exact_mod_cast Rat.num_div_eq_of_coprime two_pos (Nat.coprime_two_right.2 ⟨n+1, by omega⟩)

namespace EGF176328

open PowerSeries OMA.S_oeis_a176328_c2

/-- The Bernoulli polynomial generating series at `t`. -/
private noncomputable def B (t : ℚ) : PowerSeries ℚ :=
  mk fun n => Polynomial.aeval t ((1 / n.factorial : ℚ) • Polynomial.bernoulli n)

private lemma hB (t : ℚ) : B t * (exp ℚ - 1) = X * rescale t (exp ℚ) :=
  Polynomial.bernoulli_generating_function t

private lemma E_mul : rescale (-1 : ℚ) (exp ℚ) * exp ℚ = 1 := by
  rw [mul_comm]; exact exp_mul_exp_neg_eq_one

/-- Under `x -> -x`: `B t (-x) * (exp x - 1) = x * exp((1 - t) x)`. -/
private lemma hB_neg (t : ℚ) :
    rescale (-1 : ℚ) (B t) * (exp ℚ - 1) =
      X * rescale (-1 : ℚ) (rescale t (exp ℚ)) * exp ℚ := by
  have h := congrArg (rescale (-1 : ℚ)) (hB t)
  rw [map_mul, map_mul, map_sub, map_one, rescale_neg_one_X] at h
  have hE := E_mul
  calc rescale (-1 : ℚ) (B t) * (exp ℚ - 1)
      = -(rescale (-1 : ℚ) (B t) * (rescale (-1 : ℚ) (exp ℚ) - 1)) * exp ℚ := by
        linear_combination (rescale (-1 : ℚ) (B t)) * hE
    _ = X * rescale (-1 : ℚ) (rescale t (exp ℚ)) * exp ℚ := by
        rw [h]; ring

private lemma hB1 : rescale (-1 : ℚ) (B 1) * (exp ℚ - 1) = X := by
  rw [hB_neg, rescale_one, RingHom.id_apply, mul_assoc, E_mul, mul_one]

private lemma hB2 : rescale (-1 : ℚ) (B 2) * (exp ℚ - 1) = X * rescale (-1 : ℚ) (exp ℚ) := by
  have h2 : rescale (2 : ℚ) (exp ℚ) = exp ℚ ^ 2 := by
    rw [exp_pow_eq_rescale_exp]; norm_num
  rw [hB_neg, h2, map_pow]
  linear_combination (X * rescale (-1 : ℚ) (exp ℚ)) * E_mul

/-- The e.g.f. of the name, as half the sum of the two reflected Bernoulli series. -/
private noncomputable def G0 : PowerSeries ℚ :=
  C (1 / 2 : ℚ) * (rescale (-1 : ℚ) (B 1) + rescale (-1 : ℚ) (B 2))

private lemma G0_isEGF : IsEGF G0 := by
  unfold IsEGF G0
  rw [mul_assoc, add_mul, hB1, hB2]
  ring

private lemma exp_sub_one_ne_zero : (exp ℚ - 1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg (coeff 1) h
  simp at this

private lemma isEGF_unique {G : PowerSeries ℚ} (hG : IsEGF G) : G = G0 := by
  have h0 := G0_isEGF
  unfold IsEGF at hG h0
  exact mul_right_cancel₀ exp_sub_one_ne_zero (hG.trans h0.symm)

private lemma egfNum_G0 (n : ℕ) : egfNum G0 n = a n := by
  unfold egfNum a G0 B
  congr 1
  simp only [coeff_C_mul, map_add, coeff_rescale, coeff_mk, map_smul, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id, smul_eq_mul]
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

end EGF176328

open EGF176328 in
theorem OMA.solution : type_of% @OMA.S_oeis_a176328_c2.main := by
  refine ⟨parent_main, ⟨_, G0_isEGF⟩, fun G hG => ?_⟩
  rw [isEGF_unique hG]
  exact ⟨egfNum_G0, fun n => (egfNum_G0 _).trans (parent_main n)⟩
