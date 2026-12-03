import OMAStatements.S_mo_361894
import Mathlib

namespace OMA.W200
open OMA.S_mo_361894
theorem r_2 : rad 2 = 2 := by
  simp [rad, ← Nat.toFinset_factors]
theorem r_6 : rad 6 = 6 := by
  simp [rad, ← Nat.toFinset_factors]
theorem r_12 : rad 12 = 6 := by
  simp [rad, ← Nat.toFinset_factors]
theorem r_20 : rad 20 = 10 := by
  simp [rad, ← Nat.toFinset_factors]
theorem r_30 : rad 30 = 30 := by
  simp [rad, ← Nat.toFinset_factors]
theorem r_42 : rad 42 = 42 := by
  simp [rad, ← Nat.toFinset_factors]
theorem r_72 : rad 72 = 6 := by
  simp [rad, ← Nat.toFinset_factors]
theorem r_84 : rad 84 = 42 := by
  simp [rad, ← Nat.toFinset_factors]
theorem r_90 : rad 90 = 30 := by
  simp [rad, ← Nat.toFinset_factors]
theorem r_156 : rad 156 = 78 := by
  simp [rad, ← Nat.toFinset_factors]
theorem r_198 : rad 198 = 66 := by
  simp [rad, ← Nat.toFinset_factors]
theorem r_264 : rad 264 = 66 := by
  simp [rad, ← Nat.toFinset_factors]
theorem r_272 : rad 272 = 34 := by
  simp [rad, ← Nat.toFinset_factors]
theorem r_342 : rad 342 = 114 := by
  simp [rad, ← Nat.toFinset_factors]
theorem r_468 : rad 468 = 78 := by
  simp [rad, ← Nat.toFinset_factors]
theorem r_600 : rad 600 = 30 := by
  simp [rad, ← Nat.toFinset_factors]
theorem r_912 : rad 912 = 114 := by
  simp [rad, ← Nat.toFinset_factors]
theorem r_1056 : rad 1056 = 66 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_1224 : rad 1224 = 102 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_1332 : rad 1332 = 222 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_2352 : rad 2352 = 42 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_3360 : rad 3360 = 210 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_3600 : rad 3600 = 30 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_4160 : rad 4160 = 130 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_5256 : rad 5256 = 438 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_9312 : rad 9312 = 582 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_11808 : rad 11808 = 246 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_12864 : rad 12864 = 402 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_16512 : rad 16512 = 258 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_20880 : rad 20880 = 870 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_37056 : rad 37056 = 1158 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_42048 : rad 42048 = 438 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_50304 : rad 50304 = 786 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_83232 : rad 83232 = 102 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_147840 : rad 147840 = 2310 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_332352 : rad 332352 = 3462 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem r_1328256 : rad 1328256 = 6918 := by
  simp [rad, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]
theorem k_1_1 : k 1 1 = 1 / 2 := by
  have h1 : 1 * 1 * (1 + 1) / Nat.gcd 1 1 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_1_3 : k 1 3 = 1 / 6 := by
  have h1 : 1 * 3 * (1 + 3) / Nat.gcd 1 3 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_1_2 : k 1 2 = 1 / 6 := by
  have h1 : 1 * 2 * (1 + 2) / Nat.gcd 1 2 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_1_6 : k 1 6 = 1 / 42 := by
  have h1 : 1 * 6 * (1 + 6) / Nat.gcd 1 6 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_1_18 : k 1 18 = 1 / 114 := by
  have h1 : 1 * 18 * (1 + 18) / Nat.gcd 1 18 ^ 3 = 342 := by norm_num
  rw [k, h1, r_342]; norm_num
theorem k_1_4 : k 1 4 = 1 / 10 := by
  have h1 : 1 * 4 * (1 + 4) / Nat.gcd 1 4 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_1_12 : k 1 12 = 1 / 78 := by
  have h1 : 1 * 12 * (1 + 12) / Nat.gcd 1 12 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_1_36 : k 1 36 = 1 / 222 := by
  have h1 : 1 * 36 * (1 + 36) / Nat.gcd 1 36 ^ 3 = 1332 := by norm_num
  rw [k, h1, r_1332]; norm_num
theorem k_1_8 : k 1 8 = 1 / 6 := by
  have h1 : 1 * 8 * (1 + 8) / Nat.gcd 1 8 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_1_24 : k 1 24 = 1 / 30 := by
  have h1 : 1 * 24 * (1 + 24) / Nat.gcd 1 24 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_1_72 : k 1 72 = 1 / 438 := by
  have h1 : 1 * 72 * (1 + 72) / Nat.gcd 1 72 ^ 3 = 5256 := by norm_num
  rw [k, h1, r_5256]; norm_num
theorem k_1_16 : k 1 16 = 1 / 34 := by
  have h1 : 1 * 16 * (1 + 16) / Nat.gcd 1 16 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_1_48 : k 1 48 = 1 / 42 := by
  have h1 : 1 * 48 * (1 + 48) / Nat.gcd 1 48 ^ 3 = 2352 := by norm_num
  rw [k, h1, r_2352]; norm_num
theorem k_1_144 : k 1 144 = 1 / 870 := by
  have h1 : 1 * 144 * (1 + 144) / Nat.gcd 1 144 ^ 3 = 20880 := by norm_num
  rw [k, h1, r_20880]; norm_num
theorem k_1_32 : k 1 32 = 1 / 66 := by
  have h1 : 1 * 32 * (1 + 32) / Nat.gcd 1 32 ^ 3 = 1056 := by norm_num
  rw [k, h1, r_1056]; norm_num
theorem k_1_96 : k 1 96 = 1 / 582 := by
  have h1 : 1 * 96 * (1 + 96) / Nat.gcd 1 96 ^ 3 = 9312 := by norm_num
  rw [k, h1, r_9312]; norm_num
theorem k_1_288 : k 1 288 = 1 / 102 := by
  have h1 : 1 * 288 * (1 + 288) / Nat.gcd 1 288 ^ 3 = 83232 := by norm_num
  rw [k, h1, r_83232]; norm_num
theorem k_1_64 : k 1 64 = 1 / 130 := by
  have h1 : 1 * 64 * (1 + 64) / Nat.gcd 1 64 ^ 3 = 4160 := by norm_num
  rw [k, h1, r_4160]; norm_num
theorem k_1_192 : k 1 192 = 1 / 1158 := by
  have h1 : 1 * 192 * (1 + 192) / Nat.gcd 1 192 ^ 3 = 37056 := by norm_num
  rw [k, h1, r_37056]; norm_num
theorem k_1_576 : k 1 576 = 1 / 3462 := by
  have h1 : 1 * 576 * (1 + 576) / Nat.gcd 1 576 ^ 3 = 332352 := by norm_num
  rw [k, h1, r_332352]; norm_num
theorem k_1_128 : k 1 128 = 1 / 258 := by
  have h1 : 1 * 128 * (1 + 128) / Nat.gcd 1 128 ^ 3 = 16512 := by norm_num
  rw [k, h1, r_16512]; norm_num
theorem k_1_384 : k 1 384 = 1 / 2310 := by
  have h1 : 1 * 384 * (1 + 384) / Nat.gcd 1 384 ^ 3 = 147840 := by norm_num
  rw [k, h1, r_147840]; norm_num
theorem k_1_1152 : k 1 1152 = 1 / 6918 := by
  have h1 : 1 * 1152 * (1 + 1152) / Nat.gcd 1 1152 ^ 3 = 1328256 := by norm_num
  rw [k, h1, r_1328256]; norm_num
theorem k_3_1 : k 3 1 = 1 / 6 := by
  have h1 : 3 * 1 * (3 + 1) / Nat.gcd 3 1 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_3_3 : k 3 3 = 1 / 2 := by
  have h1 : 3 * 3 * (3 + 3) / Nat.gcd 3 3 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_3_2 : k 3 2 = 1 / 30 := by
  have h1 : 3 * 2 * (3 + 2) / Nat.gcd 3 2 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_3_6 : k 3 6 = 1 / 6 := by
  have h1 : 3 * 6 * (3 + 6) / Nat.gcd 3 6 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_3_18 : k 3 18 = 1 / 42 := by
  have h1 : 3 * 18 * (3 + 18) / Nat.gcd 3 18 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_3_4 : k 3 4 = 1 / 42 := by
  have h1 : 3 * 4 * (3 + 4) / Nat.gcd 3 4 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_3_12 : k 3 12 = 1 / 10 := by
  have h1 : 3 * 12 * (3 + 12) / Nat.gcd 3 12 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_3_36 : k 3 36 = 1 / 78 := by
  have h1 : 3 * 36 * (3 + 36) / Nat.gcd 3 36 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_3_8 : k 3 8 = 1 / 66 := by
  have h1 : 3 * 8 * (3 + 8) / Nat.gcd 3 8 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_3_24 : k 3 24 = 1 / 6 := by
  have h1 : 3 * 24 * (3 + 24) / Nat.gcd 3 24 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_3_72 : k 3 72 = 1 / 30 := by
  have h1 : 3 * 72 * (3 + 72) / Nat.gcd 3 72 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_3_16 : k 3 16 = 1 / 114 := by
  have h1 : 3 * 16 * (3 + 16) / Nat.gcd 3 16 ^ 3 = 912 := by norm_num
  rw [k, h1, r_912]; norm_num
theorem k_3_48 : k 3 48 = 1 / 34 := by
  have h1 : 3 * 48 * (3 + 48) / Nat.gcd 3 48 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_3_144 : k 3 144 = 1 / 42 := by
  have h1 : 3 * 144 * (3 + 144) / Nat.gcd 3 144 ^ 3 = 2352 := by norm_num
  rw [k, h1, r_2352]; norm_num
theorem k_3_32 : k 3 32 = 1 / 210 := by
  have h1 : 3 * 32 * (3 + 32) / Nat.gcd 3 32 ^ 3 = 3360 := by norm_num
  rw [k, h1, r_3360]; norm_num
theorem k_3_96 : k 3 96 = 1 / 66 := by
  have h1 : 3 * 96 * (3 + 96) / Nat.gcd 3 96 ^ 3 = 1056 := by norm_num
  rw [k, h1, r_1056]; norm_num
theorem k_3_288 : k 3 288 = 1 / 582 := by
  have h1 : 3 * 288 * (3 + 288) / Nat.gcd 3 288 ^ 3 = 9312 := by norm_num
  rw [k, h1, r_9312]; norm_num
theorem k_3_64 : k 3 64 = 1 / 402 := by
  have h1 : 3 * 64 * (3 + 64) / Nat.gcd 3 64 ^ 3 = 12864 := by norm_num
  rw [k, h1, r_12864]; norm_num
theorem k_3_192 : k 3 192 = 1 / 130 := by
  have h1 : 3 * 192 * (3 + 192) / Nat.gcd 3 192 ^ 3 = 4160 := by norm_num
  rw [k, h1, r_4160]; norm_num
theorem k_3_576 : k 3 576 = 1 / 1158 := by
  have h1 : 3 * 576 * (3 + 576) / Nat.gcd 3 576 ^ 3 = 37056 := by norm_num
  rw [k, h1, r_37056]; norm_num
theorem k_3_128 : k 3 128 = 1 / 786 := by
  have h1 : 3 * 128 * (3 + 128) / Nat.gcd 3 128 ^ 3 = 50304 := by norm_num
  rw [k, h1, r_50304]; norm_num
theorem k_3_384 : k 3 384 = 1 / 258 := by
  have h1 : 3 * 384 * (3 + 384) / Nat.gcd 3 384 ^ 3 = 16512 := by norm_num
  rw [k, h1, r_16512]; norm_num
theorem k_3_1152 : k 3 1152 = 1 / 2310 := by
  have h1 : 3 * 1152 * (3 + 1152) / Nat.gcd 3 1152 ^ 3 = 147840 := by norm_num
  rw [k, h1, r_147840]; norm_num
theorem k_2_1 : k 2 1 = 1 / 6 := by
  have h1 : 2 * 1 * (2 + 1) / Nat.gcd 2 1 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_2_3 : k 2 3 = 1 / 30 := by
  have h1 : 2 * 3 * (2 + 3) / Nat.gcd 2 3 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_2_2 : k 2 2 = 1 / 2 := by
  have h1 : 2 * 2 * (2 + 2) / Nat.gcd 2 2 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_2_6 : k 2 6 = 1 / 6 := by
  have h1 : 2 * 6 * (2 + 6) / Nat.gcd 2 6 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_2_18 : k 2 18 = 1 / 30 := by
  have h1 : 2 * 18 * (2 + 18) / Nat.gcd 2 18 ^ 3 = 90 := by norm_num
  rw [k, h1, r_90]; norm_num
theorem k_2_4 : k 2 4 = 1 / 6 := by
  have h1 : 2 * 4 * (2 + 4) / Nat.gcd 2 4 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_2_12 : k 2 12 = 1 / 42 := by
  have h1 : 2 * 12 * (2 + 12) / Nat.gcd 2 12 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_2_36 : k 2 36 = 1 / 114 := by
  have h1 : 2 * 36 * (2 + 36) / Nat.gcd 2 36 ^ 3 = 342 := by norm_num
  rw [k, h1, r_342]; norm_num
theorem k_2_8 : k 2 8 = 1 / 10 := by
  have h1 : 2 * 8 * (2 + 8) / Nat.gcd 2 8 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_2_24 : k 2 24 = 1 / 78 := by
  have h1 : 2 * 24 * (2 + 24) / Nat.gcd 2 24 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_2_72 : k 2 72 = 1 / 222 := by
  have h1 : 2 * 72 * (2 + 72) / Nat.gcd 2 72 ^ 3 = 1332 := by norm_num
  rw [k, h1, r_1332]; norm_num
theorem k_2_16 : k 2 16 = 1 / 6 := by
  have h1 : 2 * 16 * (2 + 16) / Nat.gcd 2 16 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_2_48 : k 2 48 = 1 / 30 := by
  have h1 : 2 * 48 * (2 + 48) / Nat.gcd 2 48 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_2_144 : k 2 144 = 1 / 438 := by
  have h1 : 2 * 144 * (2 + 144) / Nat.gcd 2 144 ^ 3 = 5256 := by norm_num
  rw [k, h1, r_5256]; norm_num
theorem k_2_32 : k 2 32 = 1 / 34 := by
  have h1 : 2 * 32 * (2 + 32) / Nat.gcd 2 32 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_2_96 : k 2 96 = 1 / 42 := by
  have h1 : 2 * 96 * (2 + 96) / Nat.gcd 2 96 ^ 3 = 2352 := by norm_num
  rw [k, h1, r_2352]; norm_num
theorem k_2_288 : k 2 288 = 1 / 870 := by
  have h1 : 2 * 288 * (2 + 288) / Nat.gcd 2 288 ^ 3 = 20880 := by norm_num
  rw [k, h1, r_20880]; norm_num
theorem k_2_64 : k 2 64 = 1 / 66 := by
  have h1 : 2 * 64 * (2 + 64) / Nat.gcd 2 64 ^ 3 = 1056 := by norm_num
  rw [k, h1, r_1056]; norm_num
theorem k_2_192 : k 2 192 = 1 / 582 := by
  have h1 : 2 * 192 * (2 + 192) / Nat.gcd 2 192 ^ 3 = 9312 := by norm_num
  rw [k, h1, r_9312]; norm_num
theorem k_2_576 : k 2 576 = 1 / 102 := by
  have h1 : 2 * 576 * (2 + 576) / Nat.gcd 2 576 ^ 3 = 83232 := by norm_num
  rw [k, h1, r_83232]; norm_num
theorem k_2_128 : k 2 128 = 1 / 130 := by
  have h1 : 2 * 128 * (2 + 128) / Nat.gcd 2 128 ^ 3 = 4160 := by norm_num
  rw [k, h1, r_4160]; norm_num
theorem k_2_384 : k 2 384 = 1 / 1158 := by
  have h1 : 2 * 384 * (2 + 384) / Nat.gcd 2 384 ^ 3 = 37056 := by norm_num
  rw [k, h1, r_37056]; norm_num
theorem k_2_1152 : k 2 1152 = 1 / 3462 := by
  have h1 : 2 * 1152 * (2 + 1152) / Nat.gcd 2 1152 ^ 3 = 332352 := by norm_num
  rw [k, h1, r_332352]; norm_num
theorem k_6_1 : k 6 1 = 1 / 42 := by
  have h1 : 6 * 1 * (6 + 1) / Nat.gcd 6 1 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_6_3 : k 6 3 = 1 / 6 := by
  have h1 : 6 * 3 * (6 + 3) / Nat.gcd 6 3 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_6_2 : k 6 2 = 1 / 6 := by
  have h1 : 6 * 2 * (6 + 2) / Nat.gcd 6 2 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_6_6 : k 6 6 = 1 / 2 := by
  have h1 : 6 * 6 * (6 + 6) / Nat.gcd 6 6 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_6_18 : k 6 18 = 1 / 6 := by
  have h1 : 6 * 18 * (6 + 18) / Nat.gcd 6 18 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_6_4 : k 6 4 = 1 / 30 := by
  have h1 : 6 * 4 * (6 + 4) / Nat.gcd 6 4 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_6_12 : k 6 12 = 1 / 6 := by
  have h1 : 6 * 12 * (6 + 12) / Nat.gcd 6 12 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_6_36 : k 6 36 = 1 / 42 := by
  have h1 : 6 * 36 * (6 + 36) / Nat.gcd 6 36 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_6_8 : k 6 8 = 1 / 42 := by
  have h1 : 6 * 8 * (6 + 8) / Nat.gcd 6 8 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_6_24 : k 6 24 = 1 / 10 := by
  have h1 : 6 * 24 * (6 + 24) / Nat.gcd 6 24 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_6_72 : k 6 72 = 1 / 78 := by
  have h1 : 6 * 72 * (6 + 72) / Nat.gcd 6 72 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_6_16 : k 6 16 = 1 / 66 := by
  have h1 : 6 * 16 * (6 + 16) / Nat.gcd 6 16 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_6_48 : k 6 48 = 1 / 6 := by
  have h1 : 6 * 48 * (6 + 48) / Nat.gcd 6 48 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_6_144 : k 6 144 = 1 / 30 := by
  have h1 : 6 * 144 * (6 + 144) / Nat.gcd 6 144 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_6_32 : k 6 32 = 1 / 114 := by
  have h1 : 6 * 32 * (6 + 32) / Nat.gcd 6 32 ^ 3 = 912 := by norm_num
  rw [k, h1, r_912]; norm_num
theorem k_6_96 : k 6 96 = 1 / 34 := by
  have h1 : 6 * 96 * (6 + 96) / Nat.gcd 6 96 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_6_288 : k 6 288 = 1 / 42 := by
  have h1 : 6 * 288 * (6 + 288) / Nat.gcd 6 288 ^ 3 = 2352 := by norm_num
  rw [k, h1, r_2352]; norm_num
theorem k_6_64 : k 6 64 = 1 / 210 := by
  have h1 : 6 * 64 * (6 + 64) / Nat.gcd 6 64 ^ 3 = 3360 := by norm_num
  rw [k, h1, r_3360]; norm_num
theorem k_6_192 : k 6 192 = 1 / 66 := by
  have h1 : 6 * 192 * (6 + 192) / Nat.gcd 6 192 ^ 3 = 1056 := by norm_num
  rw [k, h1, r_1056]; norm_num
theorem k_6_576 : k 6 576 = 1 / 582 := by
  have h1 : 6 * 576 * (6 + 576) / Nat.gcd 6 576 ^ 3 = 9312 := by norm_num
  rw [k, h1, r_9312]; norm_num
theorem k_6_128 : k 6 128 = 1 / 402 := by
  have h1 : 6 * 128 * (6 + 128) / Nat.gcd 6 128 ^ 3 = 12864 := by norm_num
  rw [k, h1, r_12864]; norm_num
theorem k_6_384 : k 6 384 = 1 / 130 := by
  have h1 : 6 * 384 * (6 + 384) / Nat.gcd 6 384 ^ 3 = 4160 := by norm_num
  rw [k, h1, r_4160]; norm_num
theorem k_6_1152 : k 6 1152 = 1 / 1158 := by
  have h1 : 6 * 1152 * (6 + 1152) / Nat.gcd 6 1152 ^ 3 = 37056 := by norm_num
  rw [k, h1, r_37056]; norm_num
theorem k_18_1 : k 18 1 = 1 / 114 := by
  have h1 : 18 * 1 * (18 + 1) / Nat.gcd 18 1 ^ 3 = 342 := by norm_num
  rw [k, h1, r_342]; norm_num
theorem k_18_3 : k 18 3 = 1 / 42 := by
  have h1 : 18 * 3 * (18 + 3) / Nat.gcd 18 3 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_18_2 : k 18 2 = 1 / 30 := by
  have h1 : 18 * 2 * (18 + 2) / Nat.gcd 18 2 ^ 3 = 90 := by norm_num
  rw [k, h1, r_90]; norm_num
theorem k_18_6 : k 18 6 = 1 / 6 := by
  have h1 : 18 * 6 * (18 + 6) / Nat.gcd 18 6 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_18_18 : k 18 18 = 1 / 2 := by
  have h1 : 18 * 18 * (18 + 18) / Nat.gcd 18 18 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_18_4 : k 18 4 = 1 / 66 := by
  have h1 : 18 * 4 * (18 + 4) / Nat.gcd 18 4 ^ 3 = 198 := by norm_num
  rw [k, h1, r_198]; norm_num
theorem k_18_12 : k 18 12 = 1 / 30 := by
  have h1 : 18 * 12 * (18 + 12) / Nat.gcd 18 12 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_18_36 : k 18 36 = 1 / 6 := by
  have h1 : 18 * 36 * (18 + 36) / Nat.gcd 18 36 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_18_8 : k 18 8 = 1 / 78 := by
  have h1 : 18 * 8 * (18 + 8) / Nat.gcd 18 8 ^ 3 = 468 := by norm_num
  rw [k, h1, r_468]; norm_num
theorem k_18_24 : k 18 24 = 1 / 42 := by
  have h1 : 18 * 24 * (18 + 24) / Nat.gcd 18 24 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_18_72 : k 18 72 = 1 / 10 := by
  have h1 : 18 * 72 * (18 + 72) / Nat.gcd 18 72 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_18_16 : k 18 16 = 1 / 102 := by
  have h1 : 18 * 16 * (18 + 16) / Nat.gcd 18 16 ^ 3 = 1224 := by norm_num
  rw [k, h1, r_1224]; norm_num
theorem k_18_48 : k 18 48 = 1 / 66 := by
  have h1 : 18 * 48 * (18 + 48) / Nat.gcd 18 48 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_18_144 : k 18 144 = 1 / 6 := by
  have h1 : 18 * 144 * (18 + 144) / Nat.gcd 18 144 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_18_32 : k 18 32 = 1 / 30 := by
  have h1 : 18 * 32 * (18 + 32) / Nat.gcd 18 32 ^ 3 = 3600 := by norm_num
  rw [k, h1, r_3600]; norm_num
theorem k_18_96 : k 18 96 = 1 / 114 := by
  have h1 : 18 * 96 * (18 + 96) / Nat.gcd 18 96 ^ 3 = 912 := by norm_num
  rw [k, h1, r_912]; norm_num
theorem k_18_288 : k 18 288 = 1 / 34 := by
  have h1 : 18 * 288 * (18 + 288) / Nat.gcd 18 288 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_18_64 : k 18 64 = 1 / 246 := by
  have h1 : 18 * 64 * (18 + 64) / Nat.gcd 18 64 ^ 3 = 11808 := by norm_num
  rw [k, h1, r_11808]; norm_num
theorem k_18_192 : k 18 192 = 1 / 210 := by
  have h1 : 18 * 192 * (18 + 192) / Nat.gcd 18 192 ^ 3 = 3360 := by norm_num
  rw [k, h1, r_3360]; norm_num
theorem k_18_576 : k 18 576 = 1 / 66 := by
  have h1 : 18 * 576 * (18 + 576) / Nat.gcd 18 576 ^ 3 = 1056 := by norm_num
  rw [k, h1, r_1056]; norm_num
theorem k_18_128 : k 18 128 = 1 / 438 := by
  have h1 : 18 * 128 * (18 + 128) / Nat.gcd 18 128 ^ 3 = 42048 := by norm_num
  rw [k, h1, r_42048]; norm_num
theorem k_18_384 : k 18 384 = 1 / 402 := by
  have h1 : 18 * 384 * (18 + 384) / Nat.gcd 18 384 ^ 3 = 12864 := by norm_num
  rw [k, h1, r_12864]; norm_num
theorem k_18_1152 : k 18 1152 = 1 / 130 := by
  have h1 : 18 * 1152 * (18 + 1152) / Nat.gcd 18 1152 ^ 3 = 4160 := by norm_num
  rw [k, h1, r_4160]; norm_num
theorem k_4_1 : k 4 1 = 1 / 10 := by
  have h1 : 4 * 1 * (4 + 1) / Nat.gcd 4 1 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_4_3 : k 4 3 = 1 / 42 := by
  have h1 : 4 * 3 * (4 + 3) / Nat.gcd 4 3 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_4_2 : k 4 2 = 1 / 6 := by
  have h1 : 4 * 2 * (4 + 2) / Nat.gcd 4 2 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_4_6 : k 4 6 = 1 / 30 := by
  have h1 : 4 * 6 * (4 + 6) / Nat.gcd 4 6 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_4_18 : k 4 18 = 1 / 66 := by
  have h1 : 4 * 18 * (4 + 18) / Nat.gcd 4 18 ^ 3 = 198 := by norm_num
  rw [k, h1, r_198]; norm_num
theorem k_4_4 : k 4 4 = 1 / 2 := by
  have h1 : 4 * 4 * (4 + 4) / Nat.gcd 4 4 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_4_12 : k 4 12 = 1 / 6 := by
  have h1 : 4 * 12 * (4 + 12) / Nat.gcd 4 12 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_4_36 : k 4 36 = 1 / 30 := by
  have h1 : 4 * 36 * (4 + 36) / Nat.gcd 4 36 ^ 3 = 90 := by norm_num
  rw [k, h1, r_90]; norm_num
theorem k_4_8 : k 4 8 = 1 / 6 := by
  have h1 : 4 * 8 * (4 + 8) / Nat.gcd 4 8 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_4_24 : k 4 24 = 1 / 42 := by
  have h1 : 4 * 24 * (4 + 24) / Nat.gcd 4 24 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_4_72 : k 4 72 = 1 / 114 := by
  have h1 : 4 * 72 * (4 + 72) / Nat.gcd 4 72 ^ 3 = 342 := by norm_num
  rw [k, h1, r_342]; norm_num
theorem k_4_16 : k 4 16 = 1 / 10 := by
  have h1 : 4 * 16 * (4 + 16) / Nat.gcd 4 16 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_4_48 : k 4 48 = 1 / 78 := by
  have h1 : 4 * 48 * (4 + 48) / Nat.gcd 4 48 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_4_144 : k 4 144 = 1 / 222 := by
  have h1 : 4 * 144 * (4 + 144) / Nat.gcd 4 144 ^ 3 = 1332 := by norm_num
  rw [k, h1, r_1332]; norm_num
theorem k_4_32 : k 4 32 = 1 / 6 := by
  have h1 : 4 * 32 * (4 + 32) / Nat.gcd 4 32 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_4_96 : k 4 96 = 1 / 30 := by
  have h1 : 4 * 96 * (4 + 96) / Nat.gcd 4 96 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_4_288 : k 4 288 = 1 / 438 := by
  have h1 : 4 * 288 * (4 + 288) / Nat.gcd 4 288 ^ 3 = 5256 := by norm_num
  rw [k, h1, r_5256]; norm_num
theorem k_4_64 : k 4 64 = 1 / 34 := by
  have h1 : 4 * 64 * (4 + 64) / Nat.gcd 4 64 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_4_192 : k 4 192 = 1 / 42 := by
  have h1 : 4 * 192 * (4 + 192) / Nat.gcd 4 192 ^ 3 = 2352 := by norm_num
  rw [k, h1, r_2352]; norm_num
theorem k_4_576 : k 4 576 = 1 / 870 := by
  have h1 : 4 * 576 * (4 + 576) / Nat.gcd 4 576 ^ 3 = 20880 := by norm_num
  rw [k, h1, r_20880]; norm_num
theorem k_4_128 : k 4 128 = 1 / 66 := by
  have h1 : 4 * 128 * (4 + 128) / Nat.gcd 4 128 ^ 3 = 1056 := by norm_num
  rw [k, h1, r_1056]; norm_num
theorem k_4_384 : k 4 384 = 1 / 582 := by
  have h1 : 4 * 384 * (4 + 384) / Nat.gcd 4 384 ^ 3 = 9312 := by norm_num
  rw [k, h1, r_9312]; norm_num
theorem k_4_1152 : k 4 1152 = 1 / 102 := by
  have h1 : 4 * 1152 * (4 + 1152) / Nat.gcd 4 1152 ^ 3 = 83232 := by norm_num
  rw [k, h1, r_83232]; norm_num
theorem k_12_1 : k 12 1 = 1 / 78 := by
  have h1 : 12 * 1 * (12 + 1) / Nat.gcd 12 1 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_12_3 : k 12 3 = 1 / 10 := by
  have h1 : 12 * 3 * (12 + 3) / Nat.gcd 12 3 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_12_2 : k 12 2 = 1 / 42 := by
  have h1 : 12 * 2 * (12 + 2) / Nat.gcd 12 2 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_12_6 : k 12 6 = 1 / 6 := by
  have h1 : 12 * 6 * (12 + 6) / Nat.gcd 12 6 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_12_18 : k 12 18 = 1 / 30 := by
  have h1 : 12 * 18 * (12 + 18) / Nat.gcd 12 18 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_12_4 : k 12 4 = 1 / 6 := by
  have h1 : 12 * 4 * (12 + 4) / Nat.gcd 12 4 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_12_12 : k 12 12 = 1 / 2 := by
  have h1 : 12 * 12 * (12 + 12) / Nat.gcd 12 12 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_12_36 : k 12 36 = 1 / 6 := by
  have h1 : 12 * 36 * (12 + 36) / Nat.gcd 12 36 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_12_8 : k 12 8 = 1 / 30 := by
  have h1 : 12 * 8 * (12 + 8) / Nat.gcd 12 8 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_12_24 : k 12 24 = 1 / 6 := by
  have h1 : 12 * 24 * (12 + 24) / Nat.gcd 12 24 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_12_72 : k 12 72 = 1 / 42 := by
  have h1 : 12 * 72 * (12 + 72) / Nat.gcd 12 72 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_12_16 : k 12 16 = 1 / 42 := by
  have h1 : 12 * 16 * (12 + 16) / Nat.gcd 12 16 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_12_48 : k 12 48 = 1 / 10 := by
  have h1 : 12 * 48 * (12 + 48) / Nat.gcd 12 48 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_12_144 : k 12 144 = 1 / 78 := by
  have h1 : 12 * 144 * (12 + 144) / Nat.gcd 12 144 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_12_32 : k 12 32 = 1 / 66 := by
  have h1 : 12 * 32 * (12 + 32) / Nat.gcd 12 32 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_12_96 : k 12 96 = 1 / 6 := by
  have h1 : 12 * 96 * (12 + 96) / Nat.gcd 12 96 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_12_288 : k 12 288 = 1 / 30 := by
  have h1 : 12 * 288 * (12 + 288) / Nat.gcd 12 288 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_12_64 : k 12 64 = 1 / 114 := by
  have h1 : 12 * 64 * (12 + 64) / Nat.gcd 12 64 ^ 3 = 912 := by norm_num
  rw [k, h1, r_912]; norm_num
theorem k_12_192 : k 12 192 = 1 / 34 := by
  have h1 : 12 * 192 * (12 + 192) / Nat.gcd 12 192 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_12_576 : k 12 576 = 1 / 42 := by
  have h1 : 12 * 576 * (12 + 576) / Nat.gcd 12 576 ^ 3 = 2352 := by norm_num
  rw [k, h1, r_2352]; norm_num
theorem k_12_128 : k 12 128 = 1 / 210 := by
  have h1 : 12 * 128 * (12 + 128) / Nat.gcd 12 128 ^ 3 = 3360 := by norm_num
  rw [k, h1, r_3360]; norm_num
theorem k_12_384 : k 12 384 = 1 / 66 := by
  have h1 : 12 * 384 * (12 + 384) / Nat.gcd 12 384 ^ 3 = 1056 := by norm_num
  rw [k, h1, r_1056]; norm_num
theorem k_12_1152 : k 12 1152 = 1 / 582 := by
  have h1 : 12 * 1152 * (12 + 1152) / Nat.gcd 12 1152 ^ 3 = 9312 := by norm_num
  rw [k, h1, r_9312]; norm_num
theorem k_36_1 : k 36 1 = 1 / 222 := by
  have h1 : 36 * 1 * (36 + 1) / Nat.gcd 36 1 ^ 3 = 1332 := by norm_num
  rw [k, h1, r_1332]; norm_num
theorem k_36_3 : k 36 3 = 1 / 78 := by
  have h1 : 36 * 3 * (36 + 3) / Nat.gcd 36 3 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_36_2 : k 36 2 = 1 / 114 := by
  have h1 : 36 * 2 * (36 + 2) / Nat.gcd 36 2 ^ 3 = 342 := by norm_num
  rw [k, h1, r_342]; norm_num
theorem k_36_6 : k 36 6 = 1 / 42 := by
  have h1 : 36 * 6 * (36 + 6) / Nat.gcd 36 6 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_36_18 : k 36 18 = 1 / 6 := by
  have h1 : 36 * 18 * (36 + 18) / Nat.gcd 36 18 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_36_4 : k 36 4 = 1 / 30 := by
  have h1 : 36 * 4 * (36 + 4) / Nat.gcd 36 4 ^ 3 = 90 := by norm_num
  rw [k, h1, r_90]; norm_num
theorem k_36_12 : k 36 12 = 1 / 6 := by
  have h1 : 36 * 12 * (36 + 12) / Nat.gcd 36 12 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_36_36 : k 36 36 = 1 / 2 := by
  have h1 : 36 * 36 * (36 + 36) / Nat.gcd 36 36 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_36_8 : k 36 8 = 1 / 66 := by
  have h1 : 36 * 8 * (36 + 8) / Nat.gcd 36 8 ^ 3 = 198 := by norm_num
  rw [k, h1, r_198]; norm_num
theorem k_36_24 : k 36 24 = 1 / 30 := by
  have h1 : 36 * 24 * (36 + 24) / Nat.gcd 36 24 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_36_72 : k 36 72 = 1 / 6 := by
  have h1 : 36 * 72 * (36 + 72) / Nat.gcd 36 72 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_36_16 : k 36 16 = 1 / 78 := by
  have h1 : 36 * 16 * (36 + 16) / Nat.gcd 36 16 ^ 3 = 468 := by norm_num
  rw [k, h1, r_468]; norm_num
theorem k_36_48 : k 36 48 = 1 / 42 := by
  have h1 : 36 * 48 * (36 + 48) / Nat.gcd 36 48 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_36_144 : k 36 144 = 1 / 10 := by
  have h1 : 36 * 144 * (36 + 144) / Nat.gcd 36 144 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_36_32 : k 36 32 = 1 / 102 := by
  have h1 : 36 * 32 * (36 + 32) / Nat.gcd 36 32 ^ 3 = 1224 := by norm_num
  rw [k, h1, r_1224]; norm_num
theorem k_36_96 : k 36 96 = 1 / 66 := by
  have h1 : 36 * 96 * (36 + 96) / Nat.gcd 36 96 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_36_288 : k 36 288 = 1 / 6 := by
  have h1 : 36 * 288 * (36 + 288) / Nat.gcd 36 288 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_36_64 : k 36 64 = 1 / 30 := by
  have h1 : 36 * 64 * (36 + 64) / Nat.gcd 36 64 ^ 3 = 3600 := by norm_num
  rw [k, h1, r_3600]; norm_num
theorem k_36_192 : k 36 192 = 1 / 114 := by
  have h1 : 36 * 192 * (36 + 192) / Nat.gcd 36 192 ^ 3 = 912 := by norm_num
  rw [k, h1, r_912]; norm_num
theorem k_36_576 : k 36 576 = 1 / 34 := by
  have h1 : 36 * 576 * (36 + 576) / Nat.gcd 36 576 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_36_128 : k 36 128 = 1 / 246 := by
  have h1 : 36 * 128 * (36 + 128) / Nat.gcd 36 128 ^ 3 = 11808 := by norm_num
  rw [k, h1, r_11808]; norm_num
theorem k_36_384 : k 36 384 = 1 / 210 := by
  have h1 : 36 * 384 * (36 + 384) / Nat.gcd 36 384 ^ 3 = 3360 := by norm_num
  rw [k, h1, r_3360]; norm_num
theorem k_36_1152 : k 36 1152 = 1 / 66 := by
  have h1 : 36 * 1152 * (36 + 1152) / Nat.gcd 36 1152 ^ 3 = 1056 := by norm_num
  rw [k, h1, r_1056]; norm_num
theorem k_8_1 : k 8 1 = 1 / 6 := by
  have h1 : 8 * 1 * (8 + 1) / Nat.gcd 8 1 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_8_3 : k 8 3 = 1 / 66 := by
  have h1 : 8 * 3 * (8 + 3) / Nat.gcd 8 3 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_8_2 : k 8 2 = 1 / 10 := by
  have h1 : 8 * 2 * (8 + 2) / Nat.gcd 8 2 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_8_6 : k 8 6 = 1 / 42 := by
  have h1 : 8 * 6 * (8 + 6) / Nat.gcd 8 6 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_8_18 : k 8 18 = 1 / 78 := by
  have h1 : 8 * 18 * (8 + 18) / Nat.gcd 8 18 ^ 3 = 468 := by norm_num
  rw [k, h1, r_468]; norm_num
theorem k_8_4 : k 8 4 = 1 / 6 := by
  have h1 : 8 * 4 * (8 + 4) / Nat.gcd 8 4 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_8_12 : k 8 12 = 1 / 30 := by
  have h1 : 8 * 12 * (8 + 12) / Nat.gcd 8 12 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_8_36 : k 8 36 = 1 / 66 := by
  have h1 : 8 * 36 * (8 + 36) / Nat.gcd 8 36 ^ 3 = 198 := by norm_num
  rw [k, h1, r_198]; norm_num
theorem k_8_8 : k 8 8 = 1 / 2 := by
  have h1 : 8 * 8 * (8 + 8) / Nat.gcd 8 8 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_8_24 : k 8 24 = 1 / 6 := by
  have h1 : 8 * 24 * (8 + 24) / Nat.gcd 8 24 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_8_72 : k 8 72 = 1 / 30 := by
  have h1 : 8 * 72 * (8 + 72) / Nat.gcd 8 72 ^ 3 = 90 := by norm_num
  rw [k, h1, r_90]; norm_num
theorem k_8_16 : k 8 16 = 1 / 6 := by
  have h1 : 8 * 16 * (8 + 16) / Nat.gcd 8 16 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_8_48 : k 8 48 = 1 / 42 := by
  have h1 : 8 * 48 * (8 + 48) / Nat.gcd 8 48 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_8_144 : k 8 144 = 1 / 114 := by
  have h1 : 8 * 144 * (8 + 144) / Nat.gcd 8 144 ^ 3 = 342 := by norm_num
  rw [k, h1, r_342]; norm_num
theorem k_8_32 : k 8 32 = 1 / 10 := by
  have h1 : 8 * 32 * (8 + 32) / Nat.gcd 8 32 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_8_96 : k 8 96 = 1 / 78 := by
  have h1 : 8 * 96 * (8 + 96) / Nat.gcd 8 96 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_8_288 : k 8 288 = 1 / 222 := by
  have h1 : 8 * 288 * (8 + 288) / Nat.gcd 8 288 ^ 3 = 1332 := by norm_num
  rw [k, h1, r_1332]; norm_num
theorem k_8_64 : k 8 64 = 1 / 6 := by
  have h1 : 8 * 64 * (8 + 64) / Nat.gcd 8 64 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_8_192 : k 8 192 = 1 / 30 := by
  have h1 : 8 * 192 * (8 + 192) / Nat.gcd 8 192 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_8_576 : k 8 576 = 1 / 438 := by
  have h1 : 8 * 576 * (8 + 576) / Nat.gcd 8 576 ^ 3 = 5256 := by norm_num
  rw [k, h1, r_5256]; norm_num
theorem k_8_128 : k 8 128 = 1 / 34 := by
  have h1 : 8 * 128 * (8 + 128) / Nat.gcd 8 128 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_8_384 : k 8 384 = 1 / 42 := by
  have h1 : 8 * 384 * (8 + 384) / Nat.gcd 8 384 ^ 3 = 2352 := by norm_num
  rw [k, h1, r_2352]; norm_num
theorem k_8_1152 : k 8 1152 = 1 / 870 := by
  have h1 : 8 * 1152 * (8 + 1152) / Nat.gcd 8 1152 ^ 3 = 20880 := by norm_num
  rw [k, h1, r_20880]; norm_num
theorem k_24_1 : k 24 1 = 1 / 30 := by
  have h1 : 24 * 1 * (24 + 1) / Nat.gcd 24 1 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_24_3 : k 24 3 = 1 / 6 := by
  have h1 : 24 * 3 * (24 + 3) / Nat.gcd 24 3 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_24_2 : k 24 2 = 1 / 78 := by
  have h1 : 24 * 2 * (24 + 2) / Nat.gcd 24 2 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_24_6 : k 24 6 = 1 / 10 := by
  have h1 : 24 * 6 * (24 + 6) / Nat.gcd 24 6 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_24_18 : k 24 18 = 1 / 42 := by
  have h1 : 24 * 18 * (24 + 18) / Nat.gcd 24 18 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_24_4 : k 24 4 = 1 / 42 := by
  have h1 : 24 * 4 * (24 + 4) / Nat.gcd 24 4 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_24_12 : k 24 12 = 1 / 6 := by
  have h1 : 24 * 12 * (24 + 12) / Nat.gcd 24 12 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_24_36 : k 24 36 = 1 / 30 := by
  have h1 : 24 * 36 * (24 + 36) / Nat.gcd 24 36 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_24_8 : k 24 8 = 1 / 6 := by
  have h1 : 24 * 8 * (24 + 8) / Nat.gcd 24 8 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_24_24 : k 24 24 = 1 / 2 := by
  have h1 : 24 * 24 * (24 + 24) / Nat.gcd 24 24 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_24_72 : k 24 72 = 1 / 6 := by
  have h1 : 24 * 72 * (24 + 72) / Nat.gcd 24 72 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_24_16 : k 24 16 = 1 / 30 := by
  have h1 : 24 * 16 * (24 + 16) / Nat.gcd 24 16 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_24_48 : k 24 48 = 1 / 6 := by
  have h1 : 24 * 48 * (24 + 48) / Nat.gcd 24 48 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_24_144 : k 24 144 = 1 / 42 := by
  have h1 : 24 * 144 * (24 + 144) / Nat.gcd 24 144 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_24_32 : k 24 32 = 1 / 42 := by
  have h1 : 24 * 32 * (24 + 32) / Nat.gcd 24 32 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_24_96 : k 24 96 = 1 / 10 := by
  have h1 : 24 * 96 * (24 + 96) / Nat.gcd 24 96 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_24_288 : k 24 288 = 1 / 78 := by
  have h1 : 24 * 288 * (24 + 288) / Nat.gcd 24 288 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_24_64 : k 24 64 = 1 / 66 := by
  have h1 : 24 * 64 * (24 + 64) / Nat.gcd 24 64 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_24_192 : k 24 192 = 1 / 6 := by
  have h1 : 24 * 192 * (24 + 192) / Nat.gcd 24 192 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_24_576 : k 24 576 = 1 / 30 := by
  have h1 : 24 * 576 * (24 + 576) / Nat.gcd 24 576 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_24_128 : k 24 128 = 1 / 114 := by
  have h1 : 24 * 128 * (24 + 128) / Nat.gcd 24 128 ^ 3 = 912 := by norm_num
  rw [k, h1, r_912]; norm_num
theorem k_24_384 : k 24 384 = 1 / 34 := by
  have h1 : 24 * 384 * (24 + 384) / Nat.gcd 24 384 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_24_1152 : k 24 1152 = 1 / 42 := by
  have h1 : 24 * 1152 * (24 + 1152) / Nat.gcd 24 1152 ^ 3 = 2352 := by norm_num
  rw [k, h1, r_2352]; norm_num
theorem k_72_1 : k 72 1 = 1 / 438 := by
  have h1 : 72 * 1 * (72 + 1) / Nat.gcd 72 1 ^ 3 = 5256 := by norm_num
  rw [k, h1, r_5256]; norm_num
theorem k_72_3 : k 72 3 = 1 / 30 := by
  have h1 : 72 * 3 * (72 + 3) / Nat.gcd 72 3 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_72_2 : k 72 2 = 1 / 222 := by
  have h1 : 72 * 2 * (72 + 2) / Nat.gcd 72 2 ^ 3 = 1332 := by norm_num
  rw [k, h1, r_1332]; norm_num
theorem k_72_6 : k 72 6 = 1 / 78 := by
  have h1 : 72 * 6 * (72 + 6) / Nat.gcd 72 6 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_72_18 : k 72 18 = 1 / 10 := by
  have h1 : 72 * 18 * (72 + 18) / Nat.gcd 72 18 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_72_4 : k 72 4 = 1 / 114 := by
  have h1 : 72 * 4 * (72 + 4) / Nat.gcd 72 4 ^ 3 = 342 := by norm_num
  rw [k, h1, r_342]; norm_num
theorem k_72_12 : k 72 12 = 1 / 42 := by
  have h1 : 72 * 12 * (72 + 12) / Nat.gcd 72 12 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_72_36 : k 72 36 = 1 / 6 := by
  have h1 : 72 * 36 * (72 + 36) / Nat.gcd 72 36 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_72_8 : k 72 8 = 1 / 30 := by
  have h1 : 72 * 8 * (72 + 8) / Nat.gcd 72 8 ^ 3 = 90 := by norm_num
  rw [k, h1, r_90]; norm_num
theorem k_72_24 : k 72 24 = 1 / 6 := by
  have h1 : 72 * 24 * (72 + 24) / Nat.gcd 72 24 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_72_72 : k 72 72 = 1 / 2 := by
  have h1 : 72 * 72 * (72 + 72) / Nat.gcd 72 72 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_72_16 : k 72 16 = 1 / 66 := by
  have h1 : 72 * 16 * (72 + 16) / Nat.gcd 72 16 ^ 3 = 198 := by norm_num
  rw [k, h1, r_198]; norm_num
theorem k_72_48 : k 72 48 = 1 / 30 := by
  have h1 : 72 * 48 * (72 + 48) / Nat.gcd 72 48 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_72_144 : k 72 144 = 1 / 6 := by
  have h1 : 72 * 144 * (72 + 144) / Nat.gcd 72 144 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_72_32 : k 72 32 = 1 / 78 := by
  have h1 : 72 * 32 * (72 + 32) / Nat.gcd 72 32 ^ 3 = 468 := by norm_num
  rw [k, h1, r_468]; norm_num
theorem k_72_96 : k 72 96 = 1 / 42 := by
  have h1 : 72 * 96 * (72 + 96) / Nat.gcd 72 96 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_72_288 : k 72 288 = 1 / 10 := by
  have h1 : 72 * 288 * (72 + 288) / Nat.gcd 72 288 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_72_64 : k 72 64 = 1 / 102 := by
  have h1 : 72 * 64 * (72 + 64) / Nat.gcd 72 64 ^ 3 = 1224 := by norm_num
  rw [k, h1, r_1224]; norm_num
theorem k_72_192 : k 72 192 = 1 / 66 := by
  have h1 : 72 * 192 * (72 + 192) / Nat.gcd 72 192 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_72_576 : k 72 576 = 1 / 6 := by
  have h1 : 72 * 576 * (72 + 576) / Nat.gcd 72 576 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_72_128 : k 72 128 = 1 / 30 := by
  have h1 : 72 * 128 * (72 + 128) / Nat.gcd 72 128 ^ 3 = 3600 := by norm_num
  rw [k, h1, r_3600]; norm_num
theorem k_72_384 : k 72 384 = 1 / 114 := by
  have h1 : 72 * 384 * (72 + 384) / Nat.gcd 72 384 ^ 3 = 912 := by norm_num
  rw [k, h1, r_912]; norm_num
theorem k_72_1152 : k 72 1152 = 1 / 34 := by
  have h1 : 72 * 1152 * (72 + 1152) / Nat.gcd 72 1152 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_16_1 : k 16 1 = 1 / 34 := by
  have h1 : 16 * 1 * (16 + 1) / Nat.gcd 16 1 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_16_3 : k 16 3 = 1 / 114 := by
  have h1 : 16 * 3 * (16 + 3) / Nat.gcd 16 3 ^ 3 = 912 := by norm_num
  rw [k, h1, r_912]; norm_num
theorem k_16_2 : k 16 2 = 1 / 6 := by
  have h1 : 16 * 2 * (16 + 2) / Nat.gcd 16 2 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_16_6 : k 16 6 = 1 / 66 := by
  have h1 : 16 * 6 * (16 + 6) / Nat.gcd 16 6 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_16_18 : k 16 18 = 1 / 102 := by
  have h1 : 16 * 18 * (16 + 18) / Nat.gcd 16 18 ^ 3 = 1224 := by norm_num
  rw [k, h1, r_1224]; norm_num
theorem k_16_4 : k 16 4 = 1 / 10 := by
  have h1 : 16 * 4 * (16 + 4) / Nat.gcd 16 4 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_16_12 : k 16 12 = 1 / 42 := by
  have h1 : 16 * 12 * (16 + 12) / Nat.gcd 16 12 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_16_36 : k 16 36 = 1 / 78 := by
  have h1 : 16 * 36 * (16 + 36) / Nat.gcd 16 36 ^ 3 = 468 := by norm_num
  rw [k, h1, r_468]; norm_num
theorem k_16_8 : k 16 8 = 1 / 6 := by
  have h1 : 16 * 8 * (16 + 8) / Nat.gcd 16 8 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_16_24 : k 16 24 = 1 / 30 := by
  have h1 : 16 * 24 * (16 + 24) / Nat.gcd 16 24 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_16_72 : k 16 72 = 1 / 66 := by
  have h1 : 16 * 72 * (16 + 72) / Nat.gcd 16 72 ^ 3 = 198 := by norm_num
  rw [k, h1, r_198]; norm_num
theorem k_16_16 : k 16 16 = 1 / 2 := by
  have h1 : 16 * 16 * (16 + 16) / Nat.gcd 16 16 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_16_48 : k 16 48 = 1 / 6 := by
  have h1 : 16 * 48 * (16 + 48) / Nat.gcd 16 48 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_16_144 : k 16 144 = 1 / 30 := by
  have h1 : 16 * 144 * (16 + 144) / Nat.gcd 16 144 ^ 3 = 90 := by norm_num
  rw [k, h1, r_90]; norm_num
theorem k_16_32 : k 16 32 = 1 / 6 := by
  have h1 : 16 * 32 * (16 + 32) / Nat.gcd 16 32 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_16_96 : k 16 96 = 1 / 42 := by
  have h1 : 16 * 96 * (16 + 96) / Nat.gcd 16 96 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_16_288 : k 16 288 = 1 / 114 := by
  have h1 : 16 * 288 * (16 + 288) / Nat.gcd 16 288 ^ 3 = 342 := by norm_num
  rw [k, h1, r_342]; norm_num
theorem k_16_64 : k 16 64 = 1 / 10 := by
  have h1 : 16 * 64 * (16 + 64) / Nat.gcd 16 64 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_16_192 : k 16 192 = 1 / 78 := by
  have h1 : 16 * 192 * (16 + 192) / Nat.gcd 16 192 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_16_576 : k 16 576 = 1 / 222 := by
  have h1 : 16 * 576 * (16 + 576) / Nat.gcd 16 576 ^ 3 = 1332 := by norm_num
  rw [k, h1, r_1332]; norm_num
theorem k_16_128 : k 16 128 = 1 / 6 := by
  have h1 : 16 * 128 * (16 + 128) / Nat.gcd 16 128 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_16_384 : k 16 384 = 1 / 30 := by
  have h1 : 16 * 384 * (16 + 384) / Nat.gcd 16 384 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_16_1152 : k 16 1152 = 1 / 438 := by
  have h1 : 16 * 1152 * (16 + 1152) / Nat.gcd 16 1152 ^ 3 = 5256 := by norm_num
  rw [k, h1, r_5256]; norm_num
theorem k_48_1 : k 48 1 = 1 / 42 := by
  have h1 : 48 * 1 * (48 + 1) / Nat.gcd 48 1 ^ 3 = 2352 := by norm_num
  rw [k, h1, r_2352]; norm_num
theorem k_48_3 : k 48 3 = 1 / 34 := by
  have h1 : 48 * 3 * (48 + 3) / Nat.gcd 48 3 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_48_2 : k 48 2 = 1 / 30 := by
  have h1 : 48 * 2 * (48 + 2) / Nat.gcd 48 2 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_48_6 : k 48 6 = 1 / 6 := by
  have h1 : 48 * 6 * (48 + 6) / Nat.gcd 48 6 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_48_18 : k 48 18 = 1 / 66 := by
  have h1 : 48 * 18 * (48 + 18) / Nat.gcd 48 18 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_48_4 : k 48 4 = 1 / 78 := by
  have h1 : 48 * 4 * (48 + 4) / Nat.gcd 48 4 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_48_12 : k 48 12 = 1 / 10 := by
  have h1 : 48 * 12 * (48 + 12) / Nat.gcd 48 12 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_48_36 : k 48 36 = 1 / 42 := by
  have h1 : 48 * 36 * (48 + 36) / Nat.gcd 48 36 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_48_8 : k 48 8 = 1 / 42 := by
  have h1 : 48 * 8 * (48 + 8) / Nat.gcd 48 8 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_48_24 : k 48 24 = 1 / 6 := by
  have h1 : 48 * 24 * (48 + 24) / Nat.gcd 48 24 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_48_72 : k 48 72 = 1 / 30 := by
  have h1 : 48 * 72 * (48 + 72) / Nat.gcd 48 72 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_48_16 : k 48 16 = 1 / 6 := by
  have h1 : 48 * 16 * (48 + 16) / Nat.gcd 48 16 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_48_48 : k 48 48 = 1 / 2 := by
  have h1 : 48 * 48 * (48 + 48) / Nat.gcd 48 48 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_48_144 : k 48 144 = 1 / 6 := by
  have h1 : 48 * 144 * (48 + 144) / Nat.gcd 48 144 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_48_32 : k 48 32 = 1 / 30 := by
  have h1 : 48 * 32 * (48 + 32) / Nat.gcd 48 32 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_48_96 : k 48 96 = 1 / 6 := by
  have h1 : 48 * 96 * (48 + 96) / Nat.gcd 48 96 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_48_288 : k 48 288 = 1 / 42 := by
  have h1 : 48 * 288 * (48 + 288) / Nat.gcd 48 288 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_48_64 : k 48 64 = 1 / 42 := by
  have h1 : 48 * 64 * (48 + 64) / Nat.gcd 48 64 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_48_192 : k 48 192 = 1 / 10 := by
  have h1 : 48 * 192 * (48 + 192) / Nat.gcd 48 192 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_48_576 : k 48 576 = 1 / 78 := by
  have h1 : 48 * 576 * (48 + 576) / Nat.gcd 48 576 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_48_128 : k 48 128 = 1 / 66 := by
  have h1 : 48 * 128 * (48 + 128) / Nat.gcd 48 128 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_48_384 : k 48 384 = 1 / 6 := by
  have h1 : 48 * 384 * (48 + 384) / Nat.gcd 48 384 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_48_1152 : k 48 1152 = 1 / 30 := by
  have h1 : 48 * 1152 * (48 + 1152) / Nat.gcd 48 1152 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_144_1 : k 144 1 = 1 / 870 := by
  have h1 : 144 * 1 * (144 + 1) / Nat.gcd 144 1 ^ 3 = 20880 := by norm_num
  rw [k, h1, r_20880]; norm_num
theorem k_144_3 : k 144 3 = 1 / 42 := by
  have h1 : 144 * 3 * (144 + 3) / Nat.gcd 144 3 ^ 3 = 2352 := by norm_num
  rw [k, h1, r_2352]; norm_num
theorem k_144_2 : k 144 2 = 1 / 438 := by
  have h1 : 144 * 2 * (144 + 2) / Nat.gcd 144 2 ^ 3 = 5256 := by norm_num
  rw [k, h1, r_5256]; norm_num
theorem k_144_6 : k 144 6 = 1 / 30 := by
  have h1 : 144 * 6 * (144 + 6) / Nat.gcd 144 6 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_144_18 : k 144 18 = 1 / 6 := by
  have h1 : 144 * 18 * (144 + 18) / Nat.gcd 144 18 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_144_4 : k 144 4 = 1 / 222 := by
  have h1 : 144 * 4 * (144 + 4) / Nat.gcd 144 4 ^ 3 = 1332 := by norm_num
  rw [k, h1, r_1332]; norm_num
theorem k_144_12 : k 144 12 = 1 / 78 := by
  have h1 : 144 * 12 * (144 + 12) / Nat.gcd 144 12 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_144_36 : k 144 36 = 1 / 10 := by
  have h1 : 144 * 36 * (144 + 36) / Nat.gcd 144 36 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_144_8 : k 144 8 = 1 / 114 := by
  have h1 : 144 * 8 * (144 + 8) / Nat.gcd 144 8 ^ 3 = 342 := by norm_num
  rw [k, h1, r_342]; norm_num
theorem k_144_24 : k 144 24 = 1 / 42 := by
  have h1 : 144 * 24 * (144 + 24) / Nat.gcd 144 24 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_144_72 : k 144 72 = 1 / 6 := by
  have h1 : 144 * 72 * (144 + 72) / Nat.gcd 144 72 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_144_16 : k 144 16 = 1 / 30 := by
  have h1 : 144 * 16 * (144 + 16) / Nat.gcd 144 16 ^ 3 = 90 := by norm_num
  rw [k, h1, r_90]; norm_num
theorem k_144_48 : k 144 48 = 1 / 6 := by
  have h1 : 144 * 48 * (144 + 48) / Nat.gcd 144 48 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_144_144 : k 144 144 = 1 / 2 := by
  have h1 : 144 * 144 * (144 + 144) / Nat.gcd 144 144 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_144_32 : k 144 32 = 1 / 66 := by
  have h1 : 144 * 32 * (144 + 32) / Nat.gcd 144 32 ^ 3 = 198 := by norm_num
  rw [k, h1, r_198]; norm_num
theorem k_144_96 : k 144 96 = 1 / 30 := by
  have h1 : 144 * 96 * (144 + 96) / Nat.gcd 144 96 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_144_288 : k 144 288 = 1 / 6 := by
  have h1 : 144 * 288 * (144 + 288) / Nat.gcd 144 288 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_144_64 : k 144 64 = 1 / 78 := by
  have h1 : 144 * 64 * (144 + 64) / Nat.gcd 144 64 ^ 3 = 468 := by norm_num
  rw [k, h1, r_468]; norm_num
theorem k_144_192 : k 144 192 = 1 / 42 := by
  have h1 : 144 * 192 * (144 + 192) / Nat.gcd 144 192 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_144_576 : k 144 576 = 1 / 10 := by
  have h1 : 144 * 576 * (144 + 576) / Nat.gcd 144 576 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_144_128 : k 144 128 = 1 / 102 := by
  have h1 : 144 * 128 * (144 + 128) / Nat.gcd 144 128 ^ 3 = 1224 := by norm_num
  rw [k, h1, r_1224]; norm_num
theorem k_144_384 : k 144 384 = 1 / 66 := by
  have h1 : 144 * 384 * (144 + 384) / Nat.gcd 144 384 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_144_1152 : k 144 1152 = 1 / 6 := by
  have h1 : 144 * 1152 * (144 + 1152) / Nat.gcd 144 1152 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_32_1 : k 32 1 = 1 / 66 := by
  have h1 : 32 * 1 * (32 + 1) / Nat.gcd 32 1 ^ 3 = 1056 := by norm_num
  rw [k, h1, r_1056]; norm_num
theorem k_32_3 : k 32 3 = 1 / 210 := by
  have h1 : 32 * 3 * (32 + 3) / Nat.gcd 32 3 ^ 3 = 3360 := by norm_num
  rw [k, h1, r_3360]; norm_num
theorem k_32_2 : k 32 2 = 1 / 34 := by
  have h1 : 32 * 2 * (32 + 2) / Nat.gcd 32 2 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_32_6 : k 32 6 = 1 / 114 := by
  have h1 : 32 * 6 * (32 + 6) / Nat.gcd 32 6 ^ 3 = 912 := by norm_num
  rw [k, h1, r_912]; norm_num
theorem k_32_18 : k 32 18 = 1 / 30 := by
  have h1 : 32 * 18 * (32 + 18) / Nat.gcd 32 18 ^ 3 = 3600 := by norm_num
  rw [k, h1, r_3600]; norm_num
theorem k_32_4 : k 32 4 = 1 / 6 := by
  have h1 : 32 * 4 * (32 + 4) / Nat.gcd 32 4 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_32_12 : k 32 12 = 1 / 66 := by
  have h1 : 32 * 12 * (32 + 12) / Nat.gcd 32 12 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_32_36 : k 32 36 = 1 / 102 := by
  have h1 : 32 * 36 * (32 + 36) / Nat.gcd 32 36 ^ 3 = 1224 := by norm_num
  rw [k, h1, r_1224]; norm_num
theorem k_32_8 : k 32 8 = 1 / 10 := by
  have h1 : 32 * 8 * (32 + 8) / Nat.gcd 32 8 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_32_24 : k 32 24 = 1 / 42 := by
  have h1 : 32 * 24 * (32 + 24) / Nat.gcd 32 24 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_32_72 : k 32 72 = 1 / 78 := by
  have h1 : 32 * 72 * (32 + 72) / Nat.gcd 32 72 ^ 3 = 468 := by norm_num
  rw [k, h1, r_468]; norm_num
theorem k_32_16 : k 32 16 = 1 / 6 := by
  have h1 : 32 * 16 * (32 + 16) / Nat.gcd 32 16 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_32_48 : k 32 48 = 1 / 30 := by
  have h1 : 32 * 48 * (32 + 48) / Nat.gcd 32 48 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_32_144 : k 32 144 = 1 / 66 := by
  have h1 : 32 * 144 * (32 + 144) / Nat.gcd 32 144 ^ 3 = 198 := by norm_num
  rw [k, h1, r_198]; norm_num
theorem k_32_32 : k 32 32 = 1 / 2 := by
  have h1 : 32 * 32 * (32 + 32) / Nat.gcd 32 32 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_32_96 : k 32 96 = 1 / 6 := by
  have h1 : 32 * 96 * (32 + 96) / Nat.gcd 32 96 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_32_288 : k 32 288 = 1 / 30 := by
  have h1 : 32 * 288 * (32 + 288) / Nat.gcd 32 288 ^ 3 = 90 := by norm_num
  rw [k, h1, r_90]; norm_num
theorem k_32_64 : k 32 64 = 1 / 6 := by
  have h1 : 32 * 64 * (32 + 64) / Nat.gcd 32 64 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_32_192 : k 32 192 = 1 / 42 := by
  have h1 : 32 * 192 * (32 + 192) / Nat.gcd 32 192 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_32_576 : k 32 576 = 1 / 114 := by
  have h1 : 32 * 576 * (32 + 576) / Nat.gcd 32 576 ^ 3 = 342 := by norm_num
  rw [k, h1, r_342]; norm_num
theorem k_32_128 : k 32 128 = 1 / 10 := by
  have h1 : 32 * 128 * (32 + 128) / Nat.gcd 32 128 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_32_384 : k 32 384 = 1 / 78 := by
  have h1 : 32 * 384 * (32 + 384) / Nat.gcd 32 384 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_32_1152 : k 32 1152 = 1 / 222 := by
  have h1 : 32 * 1152 * (32 + 1152) / Nat.gcd 32 1152 ^ 3 = 1332 := by norm_num
  rw [k, h1, r_1332]; norm_num
theorem k_96_1 : k 96 1 = 1 / 582 := by
  have h1 : 96 * 1 * (96 + 1) / Nat.gcd 96 1 ^ 3 = 9312 := by norm_num
  rw [k, h1, r_9312]; norm_num
theorem k_96_3 : k 96 3 = 1 / 66 := by
  have h1 : 96 * 3 * (96 + 3) / Nat.gcd 96 3 ^ 3 = 1056 := by norm_num
  rw [k, h1, r_1056]; norm_num
theorem k_96_2 : k 96 2 = 1 / 42 := by
  have h1 : 96 * 2 * (96 + 2) / Nat.gcd 96 2 ^ 3 = 2352 := by norm_num
  rw [k, h1, r_2352]; norm_num
theorem k_96_6 : k 96 6 = 1 / 34 := by
  have h1 : 96 * 6 * (96 + 6) / Nat.gcd 96 6 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_96_18 : k 96 18 = 1 / 114 := by
  have h1 : 96 * 18 * (96 + 18) / Nat.gcd 96 18 ^ 3 = 912 := by norm_num
  rw [k, h1, r_912]; norm_num
theorem k_96_4 : k 96 4 = 1 / 30 := by
  have h1 : 96 * 4 * (96 + 4) / Nat.gcd 96 4 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_96_12 : k 96 12 = 1 / 6 := by
  have h1 : 96 * 12 * (96 + 12) / Nat.gcd 96 12 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_96_36 : k 96 36 = 1 / 66 := by
  have h1 : 96 * 36 * (96 + 36) / Nat.gcd 96 36 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_96_8 : k 96 8 = 1 / 78 := by
  have h1 : 96 * 8 * (96 + 8) / Nat.gcd 96 8 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_96_24 : k 96 24 = 1 / 10 := by
  have h1 : 96 * 24 * (96 + 24) / Nat.gcd 96 24 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_96_72 : k 96 72 = 1 / 42 := by
  have h1 : 96 * 72 * (96 + 72) / Nat.gcd 96 72 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_96_16 : k 96 16 = 1 / 42 := by
  have h1 : 96 * 16 * (96 + 16) / Nat.gcd 96 16 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_96_48 : k 96 48 = 1 / 6 := by
  have h1 : 96 * 48 * (96 + 48) / Nat.gcd 96 48 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_96_144 : k 96 144 = 1 / 30 := by
  have h1 : 96 * 144 * (96 + 144) / Nat.gcd 96 144 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_96_32 : k 96 32 = 1 / 6 := by
  have h1 : 96 * 32 * (96 + 32) / Nat.gcd 96 32 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_96_96 : k 96 96 = 1 / 2 := by
  have h1 : 96 * 96 * (96 + 96) / Nat.gcd 96 96 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_96_288 : k 96 288 = 1 / 6 := by
  have h1 : 96 * 288 * (96 + 288) / Nat.gcd 96 288 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_96_64 : k 96 64 = 1 / 30 := by
  have h1 : 96 * 64 * (96 + 64) / Nat.gcd 96 64 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_96_192 : k 96 192 = 1 / 6 := by
  have h1 : 96 * 192 * (96 + 192) / Nat.gcd 96 192 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_96_576 : k 96 576 = 1 / 42 := by
  have h1 : 96 * 576 * (96 + 576) / Nat.gcd 96 576 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_96_128 : k 96 128 = 1 / 42 := by
  have h1 : 96 * 128 * (96 + 128) / Nat.gcd 96 128 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_96_384 : k 96 384 = 1 / 10 := by
  have h1 : 96 * 384 * (96 + 384) / Nat.gcd 96 384 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_96_1152 : k 96 1152 = 1 / 78 := by
  have h1 : 96 * 1152 * (96 + 1152) / Nat.gcd 96 1152 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_288_1 : k 288 1 = 1 / 102 := by
  have h1 : 288 * 1 * (288 + 1) / Nat.gcd 288 1 ^ 3 = 83232 := by norm_num
  rw [k, h1, r_83232]; norm_num
theorem k_288_3 : k 288 3 = 1 / 582 := by
  have h1 : 288 * 3 * (288 + 3) / Nat.gcd 288 3 ^ 3 = 9312 := by norm_num
  rw [k, h1, r_9312]; norm_num
theorem k_288_2 : k 288 2 = 1 / 870 := by
  have h1 : 288 * 2 * (288 + 2) / Nat.gcd 288 2 ^ 3 = 20880 := by norm_num
  rw [k, h1, r_20880]; norm_num
theorem k_288_6 : k 288 6 = 1 / 42 := by
  have h1 : 288 * 6 * (288 + 6) / Nat.gcd 288 6 ^ 3 = 2352 := by norm_num
  rw [k, h1, r_2352]; norm_num
theorem k_288_18 : k 288 18 = 1 / 34 := by
  have h1 : 288 * 18 * (288 + 18) / Nat.gcd 288 18 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_288_4 : k 288 4 = 1 / 438 := by
  have h1 : 288 * 4 * (288 + 4) / Nat.gcd 288 4 ^ 3 = 5256 := by norm_num
  rw [k, h1, r_5256]; norm_num
theorem k_288_12 : k 288 12 = 1 / 30 := by
  have h1 : 288 * 12 * (288 + 12) / Nat.gcd 288 12 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_288_36 : k 288 36 = 1 / 6 := by
  have h1 : 288 * 36 * (288 + 36) / Nat.gcd 288 36 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_288_8 : k 288 8 = 1 / 222 := by
  have h1 : 288 * 8 * (288 + 8) / Nat.gcd 288 8 ^ 3 = 1332 := by norm_num
  rw [k, h1, r_1332]; norm_num
theorem k_288_24 : k 288 24 = 1 / 78 := by
  have h1 : 288 * 24 * (288 + 24) / Nat.gcd 288 24 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_288_72 : k 288 72 = 1 / 10 := by
  have h1 : 288 * 72 * (288 + 72) / Nat.gcd 288 72 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_288_16 : k 288 16 = 1 / 114 := by
  have h1 : 288 * 16 * (288 + 16) / Nat.gcd 288 16 ^ 3 = 342 := by norm_num
  rw [k, h1, r_342]; norm_num
theorem k_288_48 : k 288 48 = 1 / 42 := by
  have h1 : 288 * 48 * (288 + 48) / Nat.gcd 288 48 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_288_144 : k 288 144 = 1 / 6 := by
  have h1 : 288 * 144 * (288 + 144) / Nat.gcd 288 144 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_288_32 : k 288 32 = 1 / 30 := by
  have h1 : 288 * 32 * (288 + 32) / Nat.gcd 288 32 ^ 3 = 90 := by norm_num
  rw [k, h1, r_90]; norm_num
theorem k_288_96 : k 288 96 = 1 / 6 := by
  have h1 : 288 * 96 * (288 + 96) / Nat.gcd 288 96 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_288_288 : k 288 288 = 1 / 2 := by
  have h1 : 288 * 288 * (288 + 288) / Nat.gcd 288 288 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_288_64 : k 288 64 = 1 / 66 := by
  have h1 : 288 * 64 * (288 + 64) / Nat.gcd 288 64 ^ 3 = 198 := by norm_num
  rw [k, h1, r_198]; norm_num
theorem k_288_192 : k 288 192 = 1 / 30 := by
  have h1 : 288 * 192 * (288 + 192) / Nat.gcd 288 192 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_288_576 : k 288 576 = 1 / 6 := by
  have h1 : 288 * 576 * (288 + 576) / Nat.gcd 288 576 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_288_128 : k 288 128 = 1 / 78 := by
  have h1 : 288 * 128 * (288 + 128) / Nat.gcd 288 128 ^ 3 = 468 := by norm_num
  rw [k, h1, r_468]; norm_num
theorem k_288_384 : k 288 384 = 1 / 42 := by
  have h1 : 288 * 384 * (288 + 384) / Nat.gcd 288 384 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_288_1152 : k 288 1152 = 1 / 10 := by
  have h1 : 288 * 1152 * (288 + 1152) / Nat.gcd 288 1152 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_64_1 : k 64 1 = 1 / 130 := by
  have h1 : 64 * 1 * (64 + 1) / Nat.gcd 64 1 ^ 3 = 4160 := by norm_num
  rw [k, h1, r_4160]; norm_num
theorem k_64_3 : k 64 3 = 1 / 402 := by
  have h1 : 64 * 3 * (64 + 3) / Nat.gcd 64 3 ^ 3 = 12864 := by norm_num
  rw [k, h1, r_12864]; norm_num
theorem k_64_2 : k 64 2 = 1 / 66 := by
  have h1 : 64 * 2 * (64 + 2) / Nat.gcd 64 2 ^ 3 = 1056 := by norm_num
  rw [k, h1, r_1056]; norm_num
theorem k_64_6 : k 64 6 = 1 / 210 := by
  have h1 : 64 * 6 * (64 + 6) / Nat.gcd 64 6 ^ 3 = 3360 := by norm_num
  rw [k, h1, r_3360]; norm_num
theorem k_64_18 : k 64 18 = 1 / 246 := by
  have h1 : 64 * 18 * (64 + 18) / Nat.gcd 64 18 ^ 3 = 11808 := by norm_num
  rw [k, h1, r_11808]; norm_num
theorem k_64_4 : k 64 4 = 1 / 34 := by
  have h1 : 64 * 4 * (64 + 4) / Nat.gcd 64 4 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_64_12 : k 64 12 = 1 / 114 := by
  have h1 : 64 * 12 * (64 + 12) / Nat.gcd 64 12 ^ 3 = 912 := by norm_num
  rw [k, h1, r_912]; norm_num
theorem k_64_36 : k 64 36 = 1 / 30 := by
  have h1 : 64 * 36 * (64 + 36) / Nat.gcd 64 36 ^ 3 = 3600 := by norm_num
  rw [k, h1, r_3600]; norm_num
theorem k_64_8 : k 64 8 = 1 / 6 := by
  have h1 : 64 * 8 * (64 + 8) / Nat.gcd 64 8 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_64_24 : k 64 24 = 1 / 66 := by
  have h1 : 64 * 24 * (64 + 24) / Nat.gcd 64 24 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_64_72 : k 64 72 = 1 / 102 := by
  have h1 : 64 * 72 * (64 + 72) / Nat.gcd 64 72 ^ 3 = 1224 := by norm_num
  rw [k, h1, r_1224]; norm_num
theorem k_64_16 : k 64 16 = 1 / 10 := by
  have h1 : 64 * 16 * (64 + 16) / Nat.gcd 64 16 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_64_48 : k 64 48 = 1 / 42 := by
  have h1 : 64 * 48 * (64 + 48) / Nat.gcd 64 48 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_64_144 : k 64 144 = 1 / 78 := by
  have h1 : 64 * 144 * (64 + 144) / Nat.gcd 64 144 ^ 3 = 468 := by norm_num
  rw [k, h1, r_468]; norm_num
theorem k_64_32 : k 64 32 = 1 / 6 := by
  have h1 : 64 * 32 * (64 + 32) / Nat.gcd 64 32 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_64_96 : k 64 96 = 1 / 30 := by
  have h1 : 64 * 96 * (64 + 96) / Nat.gcd 64 96 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_64_288 : k 64 288 = 1 / 66 := by
  have h1 : 64 * 288 * (64 + 288) / Nat.gcd 64 288 ^ 3 = 198 := by norm_num
  rw [k, h1, r_198]; norm_num
theorem k_64_64 : k 64 64 = 1 / 2 := by
  have h1 : 64 * 64 * (64 + 64) / Nat.gcd 64 64 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_64_192 : k 64 192 = 1 / 6 := by
  have h1 : 64 * 192 * (64 + 192) / Nat.gcd 64 192 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_64_576 : k 64 576 = 1 / 30 := by
  have h1 : 64 * 576 * (64 + 576) / Nat.gcd 64 576 ^ 3 = 90 := by norm_num
  rw [k, h1, r_90]; norm_num
theorem k_64_128 : k 64 128 = 1 / 6 := by
  have h1 : 64 * 128 * (64 + 128) / Nat.gcd 64 128 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_64_384 : k 64 384 = 1 / 42 := by
  have h1 : 64 * 384 * (64 + 384) / Nat.gcd 64 384 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_64_1152 : k 64 1152 = 1 / 114 := by
  have h1 : 64 * 1152 * (64 + 1152) / Nat.gcd 64 1152 ^ 3 = 342 := by norm_num
  rw [k, h1, r_342]; norm_num
theorem k_192_1 : k 192 1 = 1 / 1158 := by
  have h1 : 192 * 1 * (192 + 1) / Nat.gcd 192 1 ^ 3 = 37056 := by norm_num
  rw [k, h1, r_37056]; norm_num
theorem k_192_3 : k 192 3 = 1 / 130 := by
  have h1 : 192 * 3 * (192 + 3) / Nat.gcd 192 3 ^ 3 = 4160 := by norm_num
  rw [k, h1, r_4160]; norm_num
theorem k_192_2 : k 192 2 = 1 / 582 := by
  have h1 : 192 * 2 * (192 + 2) / Nat.gcd 192 2 ^ 3 = 9312 := by norm_num
  rw [k, h1, r_9312]; norm_num
theorem k_192_6 : k 192 6 = 1 / 66 := by
  have h1 : 192 * 6 * (192 + 6) / Nat.gcd 192 6 ^ 3 = 1056 := by norm_num
  rw [k, h1, r_1056]; norm_num
theorem k_192_18 : k 192 18 = 1 / 210 := by
  have h1 : 192 * 18 * (192 + 18) / Nat.gcd 192 18 ^ 3 = 3360 := by norm_num
  rw [k, h1, r_3360]; norm_num
theorem k_192_4 : k 192 4 = 1 / 42 := by
  have h1 : 192 * 4 * (192 + 4) / Nat.gcd 192 4 ^ 3 = 2352 := by norm_num
  rw [k, h1, r_2352]; norm_num
theorem k_192_12 : k 192 12 = 1 / 34 := by
  have h1 : 192 * 12 * (192 + 12) / Nat.gcd 192 12 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_192_36 : k 192 36 = 1 / 114 := by
  have h1 : 192 * 36 * (192 + 36) / Nat.gcd 192 36 ^ 3 = 912 := by norm_num
  rw [k, h1, r_912]; norm_num
theorem k_192_8 : k 192 8 = 1 / 30 := by
  have h1 : 192 * 8 * (192 + 8) / Nat.gcd 192 8 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_192_24 : k 192 24 = 1 / 6 := by
  have h1 : 192 * 24 * (192 + 24) / Nat.gcd 192 24 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_192_72 : k 192 72 = 1 / 66 := by
  have h1 : 192 * 72 * (192 + 72) / Nat.gcd 192 72 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_192_16 : k 192 16 = 1 / 78 := by
  have h1 : 192 * 16 * (192 + 16) / Nat.gcd 192 16 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_192_48 : k 192 48 = 1 / 10 := by
  have h1 : 192 * 48 * (192 + 48) / Nat.gcd 192 48 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_192_144 : k 192 144 = 1 / 42 := by
  have h1 : 192 * 144 * (192 + 144) / Nat.gcd 192 144 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_192_32 : k 192 32 = 1 / 42 := by
  have h1 : 192 * 32 * (192 + 32) / Nat.gcd 192 32 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_192_96 : k 192 96 = 1 / 6 := by
  have h1 : 192 * 96 * (192 + 96) / Nat.gcd 192 96 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_192_288 : k 192 288 = 1 / 30 := by
  have h1 : 192 * 288 * (192 + 288) / Nat.gcd 192 288 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_192_64 : k 192 64 = 1 / 6 := by
  have h1 : 192 * 64 * (192 + 64) / Nat.gcd 192 64 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_192_192 : k 192 192 = 1 / 2 := by
  have h1 : 192 * 192 * (192 + 192) / Nat.gcd 192 192 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_192_576 : k 192 576 = 1 / 6 := by
  have h1 : 192 * 576 * (192 + 576) / Nat.gcd 192 576 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_192_128 : k 192 128 = 1 / 30 := by
  have h1 : 192 * 128 * (192 + 128) / Nat.gcd 192 128 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_192_384 : k 192 384 = 1 / 6 := by
  have h1 : 192 * 384 * (192 + 384) / Nat.gcd 192 384 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_192_1152 : k 192 1152 = 1 / 42 := by
  have h1 : 192 * 1152 * (192 + 1152) / Nat.gcd 192 1152 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_576_1 : k 576 1 = 1 / 3462 := by
  have h1 : 576 * 1 * (576 + 1) / Nat.gcd 576 1 ^ 3 = 332352 := by norm_num
  rw [k, h1, r_332352]; norm_num
theorem k_576_3 : k 576 3 = 1 / 1158 := by
  have h1 : 576 * 3 * (576 + 3) / Nat.gcd 576 3 ^ 3 = 37056 := by norm_num
  rw [k, h1, r_37056]; norm_num
theorem k_576_2 : k 576 2 = 1 / 102 := by
  have h1 : 576 * 2 * (576 + 2) / Nat.gcd 576 2 ^ 3 = 83232 := by norm_num
  rw [k, h1, r_83232]; norm_num
theorem k_576_6 : k 576 6 = 1 / 582 := by
  have h1 : 576 * 6 * (576 + 6) / Nat.gcd 576 6 ^ 3 = 9312 := by norm_num
  rw [k, h1, r_9312]; norm_num
theorem k_576_18 : k 576 18 = 1 / 66 := by
  have h1 : 576 * 18 * (576 + 18) / Nat.gcd 576 18 ^ 3 = 1056 := by norm_num
  rw [k, h1, r_1056]; norm_num
theorem k_576_4 : k 576 4 = 1 / 870 := by
  have h1 : 576 * 4 * (576 + 4) / Nat.gcd 576 4 ^ 3 = 20880 := by norm_num
  rw [k, h1, r_20880]; norm_num
theorem k_576_12 : k 576 12 = 1 / 42 := by
  have h1 : 576 * 12 * (576 + 12) / Nat.gcd 576 12 ^ 3 = 2352 := by norm_num
  rw [k, h1, r_2352]; norm_num
theorem k_576_36 : k 576 36 = 1 / 34 := by
  have h1 : 576 * 36 * (576 + 36) / Nat.gcd 576 36 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_576_8 : k 576 8 = 1 / 438 := by
  have h1 : 576 * 8 * (576 + 8) / Nat.gcd 576 8 ^ 3 = 5256 := by norm_num
  rw [k, h1, r_5256]; norm_num
theorem k_576_24 : k 576 24 = 1 / 30 := by
  have h1 : 576 * 24 * (576 + 24) / Nat.gcd 576 24 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_576_72 : k 576 72 = 1 / 6 := by
  have h1 : 576 * 72 * (576 + 72) / Nat.gcd 576 72 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_576_16 : k 576 16 = 1 / 222 := by
  have h1 : 576 * 16 * (576 + 16) / Nat.gcd 576 16 ^ 3 = 1332 := by norm_num
  rw [k, h1, r_1332]; norm_num
theorem k_576_48 : k 576 48 = 1 / 78 := by
  have h1 : 576 * 48 * (576 + 48) / Nat.gcd 576 48 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_576_144 : k 576 144 = 1 / 10 := by
  have h1 : 576 * 144 * (576 + 144) / Nat.gcd 576 144 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_576_32 : k 576 32 = 1 / 114 := by
  have h1 : 576 * 32 * (576 + 32) / Nat.gcd 576 32 ^ 3 = 342 := by norm_num
  rw [k, h1, r_342]; norm_num
theorem k_576_96 : k 576 96 = 1 / 42 := by
  have h1 : 576 * 96 * (576 + 96) / Nat.gcd 576 96 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_576_288 : k 576 288 = 1 / 6 := by
  have h1 : 576 * 288 * (576 + 288) / Nat.gcd 576 288 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_576_64 : k 576 64 = 1 / 30 := by
  have h1 : 576 * 64 * (576 + 64) / Nat.gcd 576 64 ^ 3 = 90 := by norm_num
  rw [k, h1, r_90]; norm_num
theorem k_576_192 : k 576 192 = 1 / 6 := by
  have h1 : 576 * 192 * (576 + 192) / Nat.gcd 576 192 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_576_576 : k 576 576 = 1 / 2 := by
  have h1 : 576 * 576 * (576 + 576) / Nat.gcd 576 576 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_576_128 : k 576 128 = 1 / 66 := by
  have h1 : 576 * 128 * (576 + 128) / Nat.gcd 576 128 ^ 3 = 198 := by norm_num
  rw [k, h1, r_198]; norm_num
theorem k_576_384 : k 576 384 = 1 / 30 := by
  have h1 : 576 * 384 * (576 + 384) / Nat.gcd 576 384 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_576_1152 : k 576 1152 = 1 / 6 := by
  have h1 : 576 * 1152 * (576 + 1152) / Nat.gcd 576 1152 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_128_1 : k 128 1 = 1 / 258 := by
  have h1 : 128 * 1 * (128 + 1) / Nat.gcd 128 1 ^ 3 = 16512 := by norm_num
  rw [k, h1, r_16512]; norm_num
theorem k_128_3 : k 128 3 = 1 / 786 := by
  have h1 : 128 * 3 * (128 + 3) / Nat.gcd 128 3 ^ 3 = 50304 := by norm_num
  rw [k, h1, r_50304]; norm_num
theorem k_128_2 : k 128 2 = 1 / 130 := by
  have h1 : 128 * 2 * (128 + 2) / Nat.gcd 128 2 ^ 3 = 4160 := by norm_num
  rw [k, h1, r_4160]; norm_num
theorem k_128_6 : k 128 6 = 1 / 402 := by
  have h1 : 128 * 6 * (128 + 6) / Nat.gcd 128 6 ^ 3 = 12864 := by norm_num
  rw [k, h1, r_12864]; norm_num
theorem k_128_18 : k 128 18 = 1 / 438 := by
  have h1 : 128 * 18 * (128 + 18) / Nat.gcd 128 18 ^ 3 = 42048 := by norm_num
  rw [k, h1, r_42048]; norm_num
theorem k_128_4 : k 128 4 = 1 / 66 := by
  have h1 : 128 * 4 * (128 + 4) / Nat.gcd 128 4 ^ 3 = 1056 := by norm_num
  rw [k, h1, r_1056]; norm_num
theorem k_128_12 : k 128 12 = 1 / 210 := by
  have h1 : 128 * 12 * (128 + 12) / Nat.gcd 128 12 ^ 3 = 3360 := by norm_num
  rw [k, h1, r_3360]; norm_num
theorem k_128_36 : k 128 36 = 1 / 246 := by
  have h1 : 128 * 36 * (128 + 36) / Nat.gcd 128 36 ^ 3 = 11808 := by norm_num
  rw [k, h1, r_11808]; norm_num
theorem k_128_8 : k 128 8 = 1 / 34 := by
  have h1 : 128 * 8 * (128 + 8) / Nat.gcd 128 8 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_128_24 : k 128 24 = 1 / 114 := by
  have h1 : 128 * 24 * (128 + 24) / Nat.gcd 128 24 ^ 3 = 912 := by norm_num
  rw [k, h1, r_912]; norm_num
theorem k_128_72 : k 128 72 = 1 / 30 := by
  have h1 : 128 * 72 * (128 + 72) / Nat.gcd 128 72 ^ 3 = 3600 := by norm_num
  rw [k, h1, r_3600]; norm_num
theorem k_128_16 : k 128 16 = 1 / 6 := by
  have h1 : 128 * 16 * (128 + 16) / Nat.gcd 128 16 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_128_48 : k 128 48 = 1 / 66 := by
  have h1 : 128 * 48 * (128 + 48) / Nat.gcd 128 48 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_128_144 : k 128 144 = 1 / 102 := by
  have h1 : 128 * 144 * (128 + 144) / Nat.gcd 128 144 ^ 3 = 1224 := by norm_num
  rw [k, h1, r_1224]; norm_num
theorem k_128_32 : k 128 32 = 1 / 10 := by
  have h1 : 128 * 32 * (128 + 32) / Nat.gcd 128 32 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_128_96 : k 128 96 = 1 / 42 := by
  have h1 : 128 * 96 * (128 + 96) / Nat.gcd 128 96 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_128_288 : k 128 288 = 1 / 78 := by
  have h1 : 128 * 288 * (128 + 288) / Nat.gcd 128 288 ^ 3 = 468 := by norm_num
  rw [k, h1, r_468]; norm_num
theorem k_128_64 : k 128 64 = 1 / 6 := by
  have h1 : 128 * 64 * (128 + 64) / Nat.gcd 128 64 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_128_192 : k 128 192 = 1 / 30 := by
  have h1 : 128 * 192 * (128 + 192) / Nat.gcd 128 192 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_128_576 : k 128 576 = 1 / 66 := by
  have h1 : 128 * 576 * (128 + 576) / Nat.gcd 128 576 ^ 3 = 198 := by norm_num
  rw [k, h1, r_198]; norm_num
theorem k_128_128 : k 128 128 = 1 / 2 := by
  have h1 : 128 * 128 * (128 + 128) / Nat.gcd 128 128 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_128_384 : k 128 384 = 1 / 6 := by
  have h1 : 128 * 384 * (128 + 384) / Nat.gcd 128 384 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_128_1152 : k 128 1152 = 1 / 30 := by
  have h1 : 128 * 1152 * (128 + 1152) / Nat.gcd 128 1152 ^ 3 = 90 := by norm_num
  rw [k, h1, r_90]; norm_num
theorem k_384_1 : k 384 1 = 1 / 2310 := by
  have h1 : 384 * 1 * (384 + 1) / Nat.gcd 384 1 ^ 3 = 147840 := by norm_num
  rw [k, h1, r_147840]; norm_num
theorem k_384_3 : k 384 3 = 1 / 258 := by
  have h1 : 384 * 3 * (384 + 3) / Nat.gcd 384 3 ^ 3 = 16512 := by norm_num
  rw [k, h1, r_16512]; norm_num
theorem k_384_2 : k 384 2 = 1 / 1158 := by
  have h1 : 384 * 2 * (384 + 2) / Nat.gcd 384 2 ^ 3 = 37056 := by norm_num
  rw [k, h1, r_37056]; norm_num
theorem k_384_6 : k 384 6 = 1 / 130 := by
  have h1 : 384 * 6 * (384 + 6) / Nat.gcd 384 6 ^ 3 = 4160 := by norm_num
  rw [k, h1, r_4160]; norm_num
theorem k_384_18 : k 384 18 = 1 / 402 := by
  have h1 : 384 * 18 * (384 + 18) / Nat.gcd 384 18 ^ 3 = 12864 := by norm_num
  rw [k, h1, r_12864]; norm_num
theorem k_384_4 : k 384 4 = 1 / 582 := by
  have h1 : 384 * 4 * (384 + 4) / Nat.gcd 384 4 ^ 3 = 9312 := by norm_num
  rw [k, h1, r_9312]; norm_num
theorem k_384_12 : k 384 12 = 1 / 66 := by
  have h1 : 384 * 12 * (384 + 12) / Nat.gcd 384 12 ^ 3 = 1056 := by norm_num
  rw [k, h1, r_1056]; norm_num
theorem k_384_36 : k 384 36 = 1 / 210 := by
  have h1 : 384 * 36 * (384 + 36) / Nat.gcd 384 36 ^ 3 = 3360 := by norm_num
  rw [k, h1, r_3360]; norm_num
theorem k_384_8 : k 384 8 = 1 / 42 := by
  have h1 : 384 * 8 * (384 + 8) / Nat.gcd 384 8 ^ 3 = 2352 := by norm_num
  rw [k, h1, r_2352]; norm_num
theorem k_384_24 : k 384 24 = 1 / 34 := by
  have h1 : 384 * 24 * (384 + 24) / Nat.gcd 384 24 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_384_72 : k 384 72 = 1 / 114 := by
  have h1 : 384 * 72 * (384 + 72) / Nat.gcd 384 72 ^ 3 = 912 := by norm_num
  rw [k, h1, r_912]; norm_num
theorem k_384_16 : k 384 16 = 1 / 30 := by
  have h1 : 384 * 16 * (384 + 16) / Nat.gcd 384 16 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_384_48 : k 384 48 = 1 / 6 := by
  have h1 : 384 * 48 * (384 + 48) / Nat.gcd 384 48 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_384_144 : k 384 144 = 1 / 66 := by
  have h1 : 384 * 144 * (384 + 144) / Nat.gcd 384 144 ^ 3 = 264 := by norm_num
  rw [k, h1, r_264]; norm_num
theorem k_384_32 : k 384 32 = 1 / 78 := by
  have h1 : 384 * 32 * (384 + 32) / Nat.gcd 384 32 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_384_96 : k 384 96 = 1 / 10 := by
  have h1 : 384 * 96 * (384 + 96) / Nat.gcd 384 96 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_384_288 : k 384 288 = 1 / 42 := by
  have h1 : 384 * 288 * (384 + 288) / Nat.gcd 384 288 ^ 3 = 84 := by norm_num
  rw [k, h1, r_84]; norm_num
theorem k_384_64 : k 384 64 = 1 / 42 := by
  have h1 : 384 * 64 * (384 + 64) / Nat.gcd 384 64 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_384_192 : k 384 192 = 1 / 6 := by
  have h1 : 384 * 192 * (384 + 192) / Nat.gcd 384 192 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_384_576 : k 384 576 = 1 / 30 := by
  have h1 : 384 * 576 * (384 + 576) / Nat.gcd 384 576 ^ 3 = 30 := by norm_num
  rw [k, h1, r_30]; norm_num
theorem k_384_128 : k 384 128 = 1 / 6 := by
  have h1 : 384 * 128 * (384 + 128) / Nat.gcd 384 128 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_384_384 : k 384 384 = 1 / 2 := by
  have h1 : 384 * 384 * (384 + 384) / Nat.gcd 384 384 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
theorem k_384_1152 : k 384 1152 = 1 / 6 := by
  have h1 : 384 * 1152 * (384 + 1152) / Nat.gcd 384 1152 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_1152_1 : k 1152 1 = 1 / 6918 := by
  have h1 : 1152 * 1 * (1152 + 1) / Nat.gcd 1152 1 ^ 3 = 1328256 := by norm_num
  rw [k, h1, r_1328256]; norm_num
theorem k_1152_3 : k 1152 3 = 1 / 2310 := by
  have h1 : 1152 * 3 * (1152 + 3) / Nat.gcd 1152 3 ^ 3 = 147840 := by norm_num
  rw [k, h1, r_147840]; norm_num
theorem k_1152_2 : k 1152 2 = 1 / 3462 := by
  have h1 : 1152 * 2 * (1152 + 2) / Nat.gcd 1152 2 ^ 3 = 332352 := by norm_num
  rw [k, h1, r_332352]; norm_num
theorem k_1152_6 : k 1152 6 = 1 / 1158 := by
  have h1 : 1152 * 6 * (1152 + 6) / Nat.gcd 1152 6 ^ 3 = 37056 := by norm_num
  rw [k, h1, r_37056]; norm_num
theorem k_1152_18 : k 1152 18 = 1 / 130 := by
  have h1 : 1152 * 18 * (1152 + 18) / Nat.gcd 1152 18 ^ 3 = 4160 := by norm_num
  rw [k, h1, r_4160]; norm_num
theorem k_1152_4 : k 1152 4 = 1 / 102 := by
  have h1 : 1152 * 4 * (1152 + 4) / Nat.gcd 1152 4 ^ 3 = 83232 := by norm_num
  rw [k, h1, r_83232]; norm_num
theorem k_1152_12 : k 1152 12 = 1 / 582 := by
  have h1 : 1152 * 12 * (1152 + 12) / Nat.gcd 1152 12 ^ 3 = 9312 := by norm_num
  rw [k, h1, r_9312]; norm_num
theorem k_1152_36 : k 1152 36 = 1 / 66 := by
  have h1 : 1152 * 36 * (1152 + 36) / Nat.gcd 1152 36 ^ 3 = 1056 := by norm_num
  rw [k, h1, r_1056]; norm_num
theorem k_1152_8 : k 1152 8 = 1 / 870 := by
  have h1 : 1152 * 8 * (1152 + 8) / Nat.gcd 1152 8 ^ 3 = 20880 := by norm_num
  rw [k, h1, r_20880]; norm_num
theorem k_1152_24 : k 1152 24 = 1 / 42 := by
  have h1 : 1152 * 24 * (1152 + 24) / Nat.gcd 1152 24 ^ 3 = 2352 := by norm_num
  rw [k, h1, r_2352]; norm_num
theorem k_1152_72 : k 1152 72 = 1 / 34 := by
  have h1 : 1152 * 72 * (1152 + 72) / Nat.gcd 1152 72 ^ 3 = 272 := by norm_num
  rw [k, h1, r_272]; norm_num
theorem k_1152_16 : k 1152 16 = 1 / 438 := by
  have h1 : 1152 * 16 * (1152 + 16) / Nat.gcd 1152 16 ^ 3 = 5256 := by norm_num
  rw [k, h1, r_5256]; norm_num
theorem k_1152_48 : k 1152 48 = 1 / 30 := by
  have h1 : 1152 * 48 * (1152 + 48) / Nat.gcd 1152 48 ^ 3 = 600 := by norm_num
  rw [k, h1, r_600]; norm_num
theorem k_1152_144 : k 1152 144 = 1 / 6 := by
  have h1 : 1152 * 144 * (1152 + 144) / Nat.gcd 1152 144 ^ 3 = 72 := by norm_num
  rw [k, h1, r_72]; norm_num
theorem k_1152_32 : k 1152 32 = 1 / 222 := by
  have h1 : 1152 * 32 * (1152 + 32) / Nat.gcd 1152 32 ^ 3 = 1332 := by norm_num
  rw [k, h1, r_1332]; norm_num
theorem k_1152_96 : k 1152 96 = 1 / 78 := by
  have h1 : 1152 * 96 * (1152 + 96) / Nat.gcd 1152 96 ^ 3 = 156 := by norm_num
  rw [k, h1, r_156]; norm_num
theorem k_1152_288 : k 1152 288 = 1 / 10 := by
  have h1 : 1152 * 288 * (1152 + 288) / Nat.gcd 1152 288 ^ 3 = 20 := by norm_num
  rw [k, h1, r_20]; norm_num
theorem k_1152_64 : k 1152 64 = 1 / 114 := by
  have h1 : 1152 * 64 * (1152 + 64) / Nat.gcd 1152 64 ^ 3 = 342 := by norm_num
  rw [k, h1, r_342]; norm_num
theorem k_1152_192 : k 1152 192 = 1 / 42 := by
  have h1 : 1152 * 192 * (1152 + 192) / Nat.gcd 1152 192 ^ 3 = 42 := by norm_num
  rw [k, h1, r_42]; norm_num
theorem k_1152_576 : k 1152 576 = 1 / 6 := by
  have h1 : 1152 * 576 * (1152 + 576) / Nat.gcd 1152 576 ^ 3 = 6 := by norm_num
  rw [k, h1, r_6]; norm_num
theorem k_1152_128 : k 1152 128 = 1 / 30 := by
  have h1 : 1152 * 128 * (1152 + 128) / Nat.gcd 1152 128 ^ 3 = 90 := by norm_num
  rw [k, h1, r_90]; norm_num
theorem k_1152_384 : k 1152 384 = 1 / 6 := by
  have h1 : 1152 * 384 * (1152 + 384) / Nat.gcd 1152 384 ^ 3 = 12 := by norm_num
  rw [k, h1, r_12]; norm_num
theorem k_1152_1152 : k 1152 1152 = 1 / 2 := by
  have h1 : 1152 * 1152 * (1152 + 1152) / Nat.gcd 1152 1152 ^ 3 = 2 := by norm_num
  rw [k, h1, r_2]; norm_num
def W : Finset ℕ := {1, 3, 2, 6, 18, 4, 12, 36, 8, 24, 72, 16, 48, 144, 32, 96, 288, 64, 192, 576, 128, 384, 1152}
noncomputable def cc (a : ℕ) : ℝ := if a = 1 then 3 else if a = 3 then -3 else if a = 2 then -4 else if a = 6 then 5 else if a = 18 then -3 else if a = 4 then 3 else if a = 12 then -5 else if a = 36 then 3 else if a = 8 then -5 else if a = 24 then 6 else if a = 72 then -3 else if a = 16 then 5 else if a = 48 then -7 else if a = 144 then 4 else if a = 32 then -3 else if a = 96 then 5 else if a = 288 then -3 else if a = 64 then 4 else if a = 192 then -5 else if a = 576 then 3 else if a = 128 then -3 else if a = 384 then 4 else if a = 1152 then -3 else 0
theorem sumW (F : ℕ → ℝ) : ∑ a ∈ W, F a = F 1 + F 3 + F 2 + F 6 + F 18 + F 4 + F 12 + F 36 + F 8 + F 24 + F 72 + F 16 + F 48 + F 144 + F 32 + F 96 + F 288 + F 64 + F 192 + F 576 + F 128 + F 384 + F 1152 := by
  simp [W, Finset.sum_insert]
  ring
theorem cc_1 : cc 1 = 3 := by norm_num [cc]
theorem cc_3 : cc 3 = -3 := by norm_num [cc]
theorem cc_2 : cc 2 = -4 := by norm_num [cc]
theorem cc_6 : cc 6 = 5 := by norm_num [cc]
theorem cc_18 : cc 18 = -3 := by norm_num [cc]
theorem cc_4 : cc 4 = 3 := by norm_num [cc]
theorem cc_12 : cc 12 = -5 := by norm_num [cc]
theorem cc_36 : cc 36 = 3 := by norm_num [cc]
theorem cc_8 : cc 8 = -5 := by norm_num [cc]
theorem cc_24 : cc 24 = 6 := by norm_num [cc]
theorem cc_72 : cc 72 = -3 := by norm_num [cc]
theorem cc_16 : cc 16 = 5 := by norm_num [cc]
theorem cc_48 : cc 48 = -7 := by norm_num [cc]
theorem cc_144 : cc 144 = 4 := by norm_num [cc]
theorem cc_32 : cc 32 = -3 := by norm_num [cc]
theorem cc_96 : cc 96 = 5 := by norm_num [cc]
theorem cc_288 : cc 288 = -3 := by norm_num [cc]
theorem cc_64 : cc 64 = 4 := by norm_num [cc]
theorem cc_192 : cc 192 = -5 := by norm_num [cc]
theorem cc_576 : cc 576 = 3 := by norm_num [cc]
theorem cc_128 : cc 128 = -3 := by norm_num [cc]
theorem cc_384 : cc 384 = 4 := by norm_num [cc]
theorem cc_1152 : cc 1152 = -3 := by norm_num [cc]
theorem row_1 : ∑ b ∈ W, cc 1 * cc b * k 1 b = -453905987168155542463 / 5216611005002522156185 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_1_1, k_1_3, k_1_2, k_1_6, k_1_18, k_1_4, k_1_12, k_1_36, k_1_8, k_1_24, k_1_72, k_1_16, k_1_48, k_1_144, k_1_32, k_1_96, k_1_288, k_1_64, k_1_192, k_1_576, k_1_128, k_1_384, k_1_1152]
  norm_num
theorem row_3 : ∑ b ∈ W, cc 3 * cc b * k 3 b = -19349757707180 / 175726332313301 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_3_1, k_3_3, k_3_2, k_3_6, k_3_18, k_3_4, k_3_12, k_3_36, k_3_8, k_3_24, k_3_72, k_3_16, k_3_48, k_3_144, k_3_32, k_3_96, k_3_288, k_3_64, k_3_192, k_3_576, k_3_128, k_3_384, k_3_1152]
  norm_num
theorem row_2 : ∑ b ∈ W, cc 2 * cc b * k 2 b = 465583905921967372 / 586215446041666155 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_2_1, k_2_3, k_2_2, k_2_6, k_2_18, k_2_4, k_2_12, k_2_36, k_2_8, k_2_24, k_2_72, k_2_16, k_2_48, k_2_144, k_2_32, k_2_96, k_2_288, k_2_64, k_2_192, k_2_576, k_2_128, k_2_384, k_2_1152]
  norm_num
theorem row_6 : ∑ b ∈ W, cc 6 * cc b * k 6 b = -140329761907 / 110603536953 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_6_1, k_6_3, k_6_2, k_6_6, k_6_18, k_6_4, k_6_12, k_6_36, k_6_8, k_6_24, k_6_72, k_6_16, k_6_48, k_6_144, k_6_32, k_6_96, k_6_288, k_6_64, k_6_192, k_6_576, k_6_128, k_6_384, k_6_1152]
  norm_num
theorem row_18 : ∑ b ∈ W, cc 18 * cc b * k 18 b = 198779398606 / 324181422565 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_18_1, k_18_3, k_18_2, k_18_6, k_18_18, k_18_4, k_18_12, k_18_36, k_18_8, k_18_24, k_18_72, k_18_16, k_18_48, k_18_144, k_18_32, k_18_96, k_18_288, k_18_64, k_18_192, k_18_576, k_18_128, k_18_384, k_18_1152]
  norm_num
theorem row_4 : ∑ b ∈ W, cc 4 * cc b * k 4 b = -9022860937007 / 12282900124495 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_4_1, k_4_3, k_4_2, k_4_6, k_4_18, k_4_4, k_4_12, k_4_36, k_4_8, k_4_24, k_4_72, k_4_16, k_4_48, k_4_144, k_4_32, k_4_96, k_4_288, k_4_64, k_4_192, k_4_576, k_4_128, k_4_384, k_4_1152]
  norm_num
theorem row_12 : ∑ b ∈ W, cc 12 * cc b * k 12 b = 95360380 / 94086993 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_12_1, k_12_3, k_12_2, k_12_6, k_12_18, k_12_4, k_12_12, k_12_36, k_12_8, k_12_24, k_12_72, k_12_16, k_12_48, k_12_144, k_12_32, k_12_96, k_12_288, k_12_64, k_12_192, k_12_576, k_12_128, k_12_384, k_12_1152]
  norm_num
theorem row_36 : ∑ b ∈ W, cc 36 * cc b * k 36 b = -494334179 / 2452404955 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_36_1, k_36_3, k_36_2, k_36_6, k_36_18, k_36_4, k_36_12, k_36_36, k_36_8, k_36_24, k_36_72, k_36_16, k_36_48, k_36_144, k_36_32, k_36_96, k_36_288, k_36_64, k_36_192, k_36_576, k_36_128, k_36_384, k_36_1152]
  norm_num
theorem row_8 : ∑ b ∈ W, cc 8 * cc b * k 8 b = 1419766372 / 2302324297 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_8_1, k_8_3, k_8_2, k_8_6, k_8_18, k_8_4, k_8_12, k_8_36, k_8_8, k_8_24, k_8_72, k_8_16, k_8_48, k_8_144, k_8_32, k_8_96, k_8_288, k_8_64, k_8_192, k_8_576, k_8_128, k_8_384, k_8_1152]
  norm_num
theorem row_24 : ∑ b ∈ W, cc 24 * cc b * k 24 b = -1798568 / 1616615 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_24_1, k_24_3, k_24_2, k_24_6, k_24_18, k_24_4, k_24_12, k_24_36, k_24_8, k_24_24, k_24_72, k_24_16, k_24_48, k_24_144, k_24_32, k_24_96, k_24_288, k_24_64, k_24_192, k_24_576, k_24_128, k_24_384, k_24_1152]
  norm_num
theorem row_72 : ∑ b ∈ W, cc 72 * cc b * k 72 b = 1101902 / 56707495 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_72_1, k_72_3, k_72_2, k_72_6, k_72_18, k_72_4, k_72_12, k_72_36, k_72_8, k_72_24, k_72_72, k_72_16, k_72_48, k_72_144, k_72_32, k_72_96, k_72_288, k_72_64, k_72_192, k_72_576, k_72_128, k_72_384, k_72_1152]
  norm_num
theorem row_16 : ∑ b ∈ W, cc 16 * cc b * k 16 b = 32782550 / 374269467 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_16_1, k_16_3, k_16_2, k_16_6, k_16_18, k_16_4, k_16_12, k_16_36, k_16_8, k_16_24, k_16_72, k_16_16, k_16_48, k_16_144, k_16_32, k_16_96, k_16_288, k_16_64, k_16_192, k_16_576, k_16_128, k_16_384, k_16_1152]
  norm_num
theorem row_48 : ∑ b ∈ W, cc 48 * cc b * k 48 b = 39463 / 36465 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_48_1, k_48_3, k_48_2, k_48_6, k_48_18, k_48_4, k_48_12, k_48_36, k_48_8, k_48_24, k_48_72, k_48_16, k_48_48, k_48_144, k_48_32, k_48_96, k_48_288, k_48_64, k_48_192, k_48_576, k_48_128, k_48_384, k_48_1152]
  norm_num
theorem row_144 : ∑ b ∈ W, cc 144 * cc b * k 144 b = -53912081876 / 75976701801 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_144_1, k_144_3, k_144_2, k_144_6, k_144_18, k_144_4, k_144_12, k_144_36, k_144_8, k_144_24, k_144_72, k_144_16, k_144_48, k_144_144, k_144_32, k_144_96, k_144_288, k_144_64, k_144_192, k_144_576, k_144_128, k_144_384, k_144_1152]
  norm_num
theorem row_32 : ∑ b ∈ W, cc 32 * cc b * k 32 b = -21726032 / 59814755 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_32_1, k_32_3, k_32_2, k_32_6, k_32_18, k_32_4, k_32_12, k_32_36, k_32_8, k_32_24, k_32_72, k_32_16, k_32_48, k_32_144, k_32_32, k_32_96, k_32_288, k_32_64, k_32_192, k_32_576, k_32_128, k_32_384, k_32_1152]
  norm_num
theorem row_96 : ∑ b ∈ W, cc 96 * cc b * k 96 b = 386948 / 8553363 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_96_1, k_96_3, k_96_2, k_96_6, k_96_18, k_96_4, k_96_12, k_96_36, k_96_8, k_96_24, k_96_72, k_96_16, k_96_48, k_96_144, k_96_32, k_96_96, k_96_288, k_96_64, k_96_192, k_96_576, k_96_128, k_96_384, k_96_1152]
  norm_num
theorem row_288 : ∑ b ∈ W, cc 288 * cc b * k 288 b = -2688624346976 / 12282900124495 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_288_1, k_288_3, k_288_2, k_288_6, k_288_18, k_288_4, k_288_12, k_288_36, k_288_8, k_288_24, k_288_72, k_288_16, k_288_48, k_288_144, k_288_32, k_288_96, k_288_288, k_288_64, k_288_192, k_288_576, k_288_128, k_288_384, k_288_1152]
  norm_num
theorem row_64 : ∑ b ∈ W, cc 64 * cc b * k 64 b = 9623056088 / 13322524215 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_64_1, k_64_3, k_64_2, k_64_6, k_64_18, k_64_4, k_64_12, k_64_36, k_64_8, k_64_24, k_64_72, k_64_16, k_64_48, k_64_144, k_64_32, k_64_96, k_64_288, k_64_64, k_64_192, k_64_576, k_64_128, k_64_384, k_64_1152]
  norm_num
theorem row_192 : ∑ b ∈ W, cc 192 * cc b * k 192 b = -1689592698 / 6052929883 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_192_1, k_192_3, k_192_2, k_192_6, k_192_18, k_192_4, k_192_12, k_192_36, k_192_8, k_192_24, k_192_72, k_192_16, k_192_48, k_192_144, k_192_32, k_192_96, k_192_288, k_192_64, k_192_192, k_192_576, k_192_128, k_192_384, k_192_1152]
  norm_num
theorem row_576 : ∑ b ∈ W, cc 576 * cc b * k 576 b = -60493513912658212 / 195405148680555385 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_576_1, k_576_3, k_576_2, k_576_6, k_576_18, k_576_4, k_576_12, k_576_36, k_576_8, k_576_24, k_576_72, k_576_16, k_576_48, k_576_144, k_576_32, k_576_96, k_576_288, k_576_64, k_576_192, k_576_576, k_576_128, k_576_384, k_576_1152]
  norm_num
theorem row_128 : ∑ b ∈ W, cc 128 * cc b * k 128 b = 102779262246438 / 1826113953308645 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_128_1, k_128_3, k_128_2, k_128_6, k_128_18, k_128_4, k_128_12, k_128_36, k_128_8, k_128_24, k_128_72, k_128_16, k_128_48, k_128_144, k_128_32, k_128_96, k_128_288, k_128_64, k_128_192, k_128_576, k_128_128, k_128_384, k_128_1152]
  norm_num
theorem row_384 : ∑ b ∈ W, cc 384 * cc b * k 384 b = -5241578861696 / 6707111920355 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_384_1, k_384_3, k_384_2, k_384_6, k_384_18, k_384_4, k_384_12, k_384_36, k_384_8, k_384_24, k_384_72, k_384_16, k_384_48, k_384_144, k_384_32, k_384_96, k_384_288, k_384_64, k_384_192, k_384_576, k_384_128, k_384_384, k_384_1152]
  norm_num
theorem row_1152 : ∑ b ∈ W, cc 1152 * cc b * k 1152 b = 1076782847235059378511 / 1577114955000762512335 := by
  rw [sumW]
  simp only [cc_1, cc_3, cc_2, cc_6, cc_18, cc_4, cc_12, cc_36, cc_8, cc_24, cc_72, cc_16, cc_48, cc_144, cc_32, cc_96, cc_288, cc_64, cc_192, cc_576, cc_128, cc_384, cc_1152, k_1152_1, k_1152_3, k_1152_2, k_1152_6, k_1152_18, k_1152_4, k_1152_12, k_1152_36, k_1152_8, k_1152_24, k_1152_72, k_1152_16, k_1152_48, k_1152_144, k_1152_32, k_1152_96, k_1152_288, k_1152_64, k_1152_192, k_1152_576, k_1152_128, k_1152_384, k_1152_1152]
  norm_num
theorem sum_eq : ∑ a ∈ W, ∑ b ∈ W, cc a * cc b * k a b = -10813128323824355283055105542 / 24404041823553504002257452085 := by
  rw [sumW]
  simp only [row_1, row_3, row_2, row_6, row_18, row_4, row_12, row_36, row_8, row_24, row_72, row_16, row_48, row_144, row_32, row_96, row_288, row_64, row_192, row_576, row_128, row_384, row_1152]
  norm_num
end OMA.W200

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361894.main) := by
  intro h
  have h1 := h OMA.W200.W OMA.W200.cc (by simp [OMA.W200.W])
  rw [OMA.W200.sum_eq] at h1
  norm_num at h1
