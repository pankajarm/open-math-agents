import OMAStatements.S_oeis_a279859_c2
import Mathlib

namespace A279859Proof
open OMA.S_oeis_a279859_c2 Finset

lemma b5 : bernoulli' 5 = 0 := by
  rw [bernoulli'_def]
  norm_num [sum_range_succ, Nat.choose]

lemma b6 : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]
  norm_num [sum_range_succ, Nat.choose, b5]

lemma b7 : bernoulli' 7 = 0 := by
  rw [bernoulli'_def]
  norm_num [sum_range_succ, Nat.choose, b5, b6]

lemma b8 : bernoulli' 8 = -1 / 30 := by
  rw [bernoulli'_def]
  norm_num [sum_range_succ, Nat.choose, b5, b6, b7]

lemma b9 : bernoulli' 9 = 0 := by
  rw [bernoulli'_def]
  norm_num [sum_range_succ, Nat.choose, b5, b6, b7, b8]

lemma b10 : bernoulli' 10 = 5 / 66 := by
  rw [bernoulli'_def]
  norm_num [sum_range_succ, Nat.choose, b5, b6, b7, b8, b9]

lemma b11 : bernoulli' 11 = 0 := by
  rw [bernoulli'_def]
  norm_num [sum_range_succ, Nat.choose, b5, b6, b7, b8, b9, b10]

lemma b12 : bernoulli' 12 = -691 / 2730 := by
  rw [bernoulli'_def]
  norm_num [sum_range_succ, Nat.choose, b5, b6, b7, b8, b9, b10, b11]

lemma b13 : bernoulli' 13 = 0 := by
  rw [bernoulli'_def]
  norm_num [sum_range_succ, Nat.choose, b5, b6, b7, b8, b9, b10, b11, b12]

lemma b14 : bernoulli' 14 = 7 / 6 := by
  rw [bernoulli'_def]
  norm_num [sum_range_succ, Nat.choose, b5, b6, b7, b8, b9, b10, b11, b12, b13]

lemma b15 : bernoulli' 15 = 0 := by
  rw [bernoulli'_def]
  norm_num [sum_range_succ, Nat.choose, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]

lemma b16 : bernoulli' 16 = -3617 / 510 := by
  rw [bernoulli'_def]
  norm_num [sum_range_succ, Nat.choose, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]

lemma b17 : bernoulli' 17 = 0 := by
  rw [bernoulli'_def]
  norm_num [sum_range_succ, Nat.choose, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16]

lemma b18 : bernoulli' 18 = 43867 / 798 := by
  rw [bernoulli'_def]
  norm_num [sum_range_succ, Nat.choose, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17]

lemma c5 : CongPow 5 3 (L1 5) (R1 5) ∧ CongPow 5 3 (L2 5) (R2 5) := by
  refine ⟨⟨425, 8064, by decide, ?_⟩, ⟨1459, 864, by decide, ?_⟩⟩ <;>
  · simp only [L1, R1, L2, R2, show Finset.Icc 1 (5 - 1) = {1, 2, 3, 4} from rfl]
    norm_num [harmonic, sum_range_succ, Nat.choose]

lemma c7 : CongPow 7 3 (L1 7) (R1 7) ∧ CongPow 7 3 (L2 7) (R2 7) := by
  have hb : bernoulli (7 - 5) = 1 / 6 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]; norm_num
  refine ⟨⟨16669, 1555200, by decide, ?_⟩, ⟨1088209, 108000, by decide, ?_⟩⟩ <;>
  · simp only [L1, R1, L2, R2, hb, show Finset.Icc 1 (7 - 1) = {1, 2, 3, 4, 5, 6} from rfl]
    norm_num [harmonic, sum_range_succ, Nat.choose]

lemma c11 : CongPow 11 3 (L1 11) (R1 11) ∧ CongPow 11 3 (L2 11) (R2 11) := by
  have hb : bernoulli (11 - 5) = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]; exact b6
  refine ⟨⟨104583370823, 38398074624000, by decide, ?_⟩, ⟨3744380113741, 8001504000, by decide, ?_⟩⟩ <;>
  · simp only [L1, R1, L2, R2, hb, show Finset.Icc 1 (11 - 1) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} from rfl]
    norm_num [harmonic, sum_range_succ, Nat.choose]

lemma c13 : CongPow 13 3 (L1 13) (R1 13) ∧ CongPow 13 3 (L2 13) (R2 13) := by
  have hb : bernoulli (13 - 5) = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]; exact b8
  refine ⟨⟨128123392948073, 115081983346176000, by decide, ?_⟩,
    ⟨41611502666640493, 10650001824000, by decide, ?_⟩⟩ <;>
  · simp only [L1, R1, L2, R2, hb,
      show Finset.Icc 1 (13 - 1) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} from rfl]
    norm_num [harmonic, sum_range_succ, Nat.choose]

lemma c17 : CongPow 17 3 (L1 17) (R1 17) ∧ CongPow 17 3 (L2 17) (R2 17) := by
  have hb : bernoulli (17 - 5) = -691 / 2730 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]; exact b12
  refine ⟨⟨-585866526787679719447, 287980342782058967040000, by decide, ?_⟩,
    ⟨65116445909752974148417, 187184432058624000, by decide, ?_⟩⟩ <;>
  · simp only [L1, R1, L2, R2, hb,
      show Finset.Icc 1 (17 - 1) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16} from rfl]
    norm_num [harmonic, sum_range_succ, Nat.choose]

lemma c19 : CongPow 19 3 (L1 19) (R1 19) ∧ CongPow 19 3 (L2 19) (R2 19) := by
  have hb : bernoulli (19 - 5) = 7 / 6 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]; exact b14
  refine ⟨⟨16957305149303293297384747, 1300958776948024595681280000, by decide, ?_⟩,
    ⟨3292274447096850496657195507, 919637114704019712000, by decide, ?_⟩⟩ <;>
  · simp only [L1, R1, L2, R2, hb,
      show Finset.Icc 1 (19 - 1) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18} from rfl]
    norm_num [harmonic, sum_range_succ, Nat.choose]

lemma c23 : CongPow 23 3 (L1 23) (R1 23) ∧ CongPow 23 3 (L2 23) (R2 23) := by
  have hb : bernoulli (23 - 5) = 43867 / 798 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]; exact b18
  refine ⟨⟨455728524272363971619892218070584647, 952364019888457258589329581158400000, by decide, ?_⟩,
    ⟨2698147069603975115996053390245701, 6307790969754871204608000, by decide, ?_⟩⟩ <;>
  · simp only [L1, R1, L2, R2, hb,
      show Finset.Icc 1 (23 - 1) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22} from rfl]
    norm_num [harmonic, sum_range_succ, Nat.choose]

end A279859Proof

open A279859Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a279859_c2.main := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c5
  · exact c7
  · exact c11
  · exact c13
  · exact c17
  · exact c19
  · exact c23
