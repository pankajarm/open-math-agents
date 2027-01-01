import OMAStatements.S_arxiv_2506_20778_c2
import Mathlib

namespace KB1_2506

open OMA.S_arxiv_2506_20778_c2 Finset

variable {L : Type} [Field L] [StarRing L]

lemma entry {d : ℕ} {X : Type} [Fintype X] (c : L) (x : X → Fin d → L)
    (hc : ∑ i, Matrix.vecMulVec (x i) (star (x i)) = c • (1 : Matrix (Fin d) (Fin d) L))
    (k l : Fin d) : ∑ i, x i k * star (x i l) = if k = l then c else 0 := by
  have := congrArg (fun M => M k l) hc
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul] at this
  rw [this]
  split_ifs <;> simp

lemma trace_id {d : ℕ} {X : Type} [Fintype X] (a c : L) (x : X → Fin d → L)
    (hcard : Fintype.card X = d ^ 2) (ha : ∀ i, ip (x i) (x i) = a)
    (hc : ∑ i, Matrix.vecMulVec (x i) (star (x i)) = c • (1 : Matrix (Fin d) (Fin d) L)) :
    (d : L) * c = (d : L) ^ 2 * a := by
  have h := congrArg Matrix.trace hc
  rw [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at h
  have h2 : ∀ i, Matrix.trace (Matrix.vecMulVec (x i) (star (x i))) = a := by
    intro i
    rw [Matrix.trace_vecMulVec, ← ha i]
    simp only [dotProduct, ip, Pi.star_apply]
    exact sum_congr rfl fun k _ => mul_comm _ _
  simp only [h2, sum_const, card_univ, hcard, nsmul_eq_mul, smul_eq_mul] at h
  push_cast at h
  rw [mul_comm]; exact h.symm

lemma frame_id {d : ℕ} {X : Type} [Fintype X] (a c : L) (x : X → Fin d → L)
    (ha : ∀ i, ip (x i) (x i) = a)
    (hc : ∑ i, Matrix.vecMulVec (x i) (star (x i)) = c • (1 : Matrix (Fin d) (Fin d) L)) (j : X) :
    ∑ i, ip (x j) (x i) * ip (x i) (x j) = a * c := by
  have step : ∑ i, ip (x j) (x i) * ip (x i) (x j) =
      ∑ k, ∑ l, star (x j k) * x j l * ∑ i, x i k * star (x i l) := by
    simp only [ip, mul_sum, sum_mul]
    conv_lhs =>
      enter [2, i]
      rw [sum_comm]
    conv_lhs => rw [sum_comm]
    conv_lhs =>
      enter [2, k]
      rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
  rw [step]
  simp only [entry c x hc, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  rw [← ha j, ip, sum_mul]

end KB1_2506

open KB1_2506 OMA.S_arxiv_2506_20778_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_20778_c2.main := by
  intro L _ _ d X _ a b c x hd hS
  classical
  obtain ⟨-, hcard, ha, hb, hc, -⟩ := hS
  have h1 := trace_id a c x hcard ha hc
  have hX : Nonempty X := by
    rw [← Fintype.card_pos_iff, hcard]; positivity
  obtain ⟨j⟩ := hX
  have h2 := frame_id a c x ha hc j
  rw [← add_sum_erase _ _ (mem_univ j), ha j] at h2
  have h3 : ∑ i ∈ univ.erase j, ip (x j) (x i) * ip (x i) (x j) = ∑ i ∈ univ.erase j, b :=
    sum_congr rfl fun i hi => hb j i (ne_of_mem_erase hi).symm
  rw [h3, sum_const, card_erase_of_mem (mem_univ j), card_univ, hcard, nsmul_eq_mul] at h2
  have hcast : ((d ^ 2 - 1 : ℕ) : L) = (d : L) ^ 2 - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hd)]; push_cast; ring
  rw [hcast] at h2
  have h2' : a ^ 2 + ((d : L) ^ 2 - 1) * b = a * c := by rw [← h2]; ring
  refine ⟨h1, h2', fun hd0 hd1 => ?_⟩
  have hcd : c = d * a := by
    apply mul_left_cancel₀ hd0
    rw [h1]; ring
  refine ⟨hcd, ?_⟩
  have : ((d : L) - 1) * (((d : L) + 1) * b - a ^ 2) = 0 := by
    rw [hcd] at h2'
    linear_combination h2'
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) hd1
  · exact sub_eq_zero.1 h
