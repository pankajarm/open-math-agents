import OMAStatements.S_arxiv_2310_10223
import Mathlib

namespace OMA.W280.S2310

open OMA.S_arxiv_2310_10223

theorem aux : type_of% @OMA.S_arxiv_2310_10223.main := by
  intro a x z ha hx hz hA hB hC
  have pa : ∀ (n : ℕ) (i : ℤ), a (i + n * 12) = a i := fun n i => (ha.nat_mul n) i
  have px : ∀ (n : ℕ) (i : ℤ), x (i + n * 12) = x i := fun n i => (hx.nat_mul n) i
  have pz : ∀ (n : ℕ) (i : ℤ), z (i + n * 3) = z i := fun n i => (hz.nat_mul n) i
  have a13 : a 13 = a 1 := by simpa using pa 1 1
  have a14 : a 14 = a 2 := by simpa using pa 1 2
  have a15 : a 15 = a 3 := by simpa using pa 1 3
  have a16 : a 16 = a 4 := by simpa using pa 1 4
  have a17 : a 17 = a 5 := by simpa using pa 1 5
  have a18 : a 18 = a 6 := by simpa using pa 1 6
  have a19 : a 19 = a 7 := by simpa using pa 1 7
  have a20 : a 20 = a 8 := by simpa using pa 1 8
  have x13 : x 13 = x 1 := by simpa using px 1 1
  have x14 : x 14 = x 2 := by simpa using px 1 2
  have x15 : x 15 = x 3 := by simpa using px 1 3
  have z4 : z 4 = z 1 := by simpa using pz 1 1
  have z5 : z 5 = z 2 := by simpa using pz 1 2
  have z9 : z 9 = z 3 := by simpa using pz 2 3
  have z10 : z 10 = z 1 := by simpa using pz 3 1
  have z11 : z 11 = z 2 := by simpa using pz 3 2
  have eA0 := hA 0
  have eA1 := hA 1
  have eA2 := hA 2
  have eA3 := hA 3
  have eA8 := hA 8
  have eA9 := hA 9
  have eB0 := hB 0
  have eB2 := hB 2
  have eB6 := hB 6
  norm_num only at eA0 eA1 eA2 eA3 eA8 eA9 eB0 eB2 eB6
  simp only [a13, a14, a15, a16, a17, a18, a19, a20, x13, x14, x15, z4, z5, z9, z10, z11]
    at eA0 eA1 eA2 eA3 eA8 eA9 eB0 eB2 eB6
  constructor
  · unfold y
    norm_num only
    linear_combination (a 12 * x 2) * eA0 + (x 1 * x 3) * eA1 + (a 9 * x 3 - x 2 * z 2) * eB0
      + (-(x 1 * x 2)) * eB2
  · unfold u
    norm_num only
    simp only [a14]
    linear_combination (-a 9) * eA2 + (a 10) * eA3 + (a 3) * eA8 + (-a 4) * eA9 + (-x 9) * eB0
      + (x 3) * eB6

end OMA.W280.S2310

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_10223.main := OMA.W280.S2310.aux
