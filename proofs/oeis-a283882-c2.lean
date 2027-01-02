import OMAStatements.S_oeis_a283882_c2
import Mathlib

open OMA.S_oeis_a283882_c2

namespace P_oeis_a283882_c2

def tbl : List ℤ := [
  3, 68, 69, 5, 70, 6, 7, 71, 73, 10, 8, 73, 77, 12, 74, 14, 79, 11, 78, 82,
  16, 13, 17, 15, 81, 20, 20, 142, 73, 24, 32, 138, 3, 32, 207, 5, 138, 3, 5, 345,
  5, 138, 3, 5, 483, 5, 138, 3, 5, 621, 5, 138, 3, 5, 759, 5, 138, 3, 5, 897,
  5, 138, 3, 5, 1035, 5, 138, 3, 5, 1173, 5, 138, 5, 8, 1311, 3, 8, 2484, 5, 1311,
  3, 5, 3795, 5, 1311, 3, 5, 5106, 5, 1311, 3, 5, 6417, 5, 1311, 3, 5, 7728, 5, 1311,
  3, 5, 9039, 5, 1311, 3, 5, 10350, 5, 1311, 3, 5, 11661, 5, 1311, 3, 5, 12972, 5, 1311,
  3, 5, 14283, 5, 1311, 3, 5, 15594, 5, 1311, 3, 5, 16905, 5, 1311, 3, 5, 18216, 5, 1311,
  3, 5, 19527, 5, 1311, 3, 5, 20838, 5, 1311, 3, 5, 22149, 5, 1311, 3, 5, 23460, 5, 1311,
  3, 5, 24771, 5, 1311, 3, 5, 26082, 5, 1311, 3, 5, 27393, 5, 1311, 3, 5, 28704, 5, 1311,
  3, 5, 30015, 5, 1311, 3, 5, 31326, 5, 1311, 3, 5, 32637, 5, 1311, 3, 5, 33948, 5, 1311,
  3, 5, 35259, 5, 1311, 3, 5, 36570, 5, 1311, 3, 5, 37881, 5, 1311, 3, 5, 39192, 5, 1311,
  3, 5, 40503, 5, 1311, 3, 5, 41814, 5, 1311, 3, 5, 43125, 5, 1311, 3, 5, 44436, 5, 1311,
  3, 5, 45747, 5, 1311, 3, 5, 47058, 5, 1311, 3, 5, 48369, 5, 1311, 3, 5, 49680, 5, 1311,
  3, 5, 50991, 5, 1311, 3, 5, 52302, 5, 1311, 3, 5, 53613, 5, 1311, 3, 5, 54924, 5, 1311,
  3, 5, 56235, 5, 1311, 3, 5, 57546, 5, 1311, 3, 5, 58857, 5, 1311, 3, 5, 60168, 5, 1311,
  3, 5, 61479, 5, 1311, 3, 5, 62790, 5, 1311, 3, 5, 64101, 5, 1311, 3, 5, 65412, 5, 1311,
  3, 5, 66723, 5, 1311, 3, 5, 68034, 5, 1311, 3, 5, 69345, 5, 1311, 3, 5, 70656, 5, 1311,
  3, 5, 71967, 5, 1311, 3, 5, 73278, 5, 1311, 3, 5, 74589, 5, 1311, 3, 5, 75900, 5, 1311,
  3, 5, 77211, 5, 1311, 3, 5, 78522, 5, 1311, 3, 5, 79833, 5, 1311, 3, 5, 81144, 5, 1311,
  3, 5, 82455, 5, 1311, 3, 5, 83766, 5, 1311, 3, 5, 85077, 5, 1311, 3, 5, 86388, 5, 1311,
  3, 5, 87699, 5, 1311, 3, 5, 89010, 5, 1311, 3, 5, 90321, 5, 1311, 3, 5, 91632, 5, 1311,
  3, 5, 92943, 5, 1311, 3, 5, 94254, 5, 1311, 3, 5, 95565, 5, 1311, 3, 5, 96876, 5, 1311,
  3, 5, 98187, 5, 1311, 3, 5, 99498, 5, 1311, 3, 5, 100809, 5, 1311, 3, 5, 102120, 5, 1311,
  3, 5, 103431, 5, 1311, 3, 5, 104742, 5, 1311, 3, 5, 106053, 5, 1311, 3, 5, 107364, 5, 1311,
  3, 5, 108675, 5, 1311, 3, 5, 109986, 5, 1311, 3, 5, 111297, 5, 1311, 3, 5, 112608, 5, 1311,
  3, 5, 113919, 5, 1311, 3, 5, 115230, 5, 1311, 3, 5, 116541, 5, 1311, 3, 5, 117852, 5, 1311,
  3, 5, 119163, 5, 1311, 3, 5, 120474, 5, 1311, 3, 5, 121785, 5, 1311, 3, 5, 123096, 5, 1311,
  3, 5, 124407, 5, 1311, 3, 5, 125718, 5, 1311, 3, 5, 127029, 5, 1311, 3, 5, 128340, 5, 1311,
  3, 5, 129651, 5, 1311, 3, 5, 130962, 5, 1311, 3, 5, 132273, 5, 1311, 3, 5, 133584, 5, 1311,
  3, 5, 134895, 5, 1311, 3, 5, 136206, 5, 1311, 3, 5, 137517, 5, 1311, 3, 5, 138828, 5, 1311,
  3, 5, 140139, 5, 1311, 3, 5, 141450, 5, 1311, 3, 5, 142761, 5, 1311, 3, 5, 144072, 5, 1311,
  3, 5, 145383, 5, 1311, 3, 5, 146694, 5, 1311, 3, 5, 148005, 5, 1311, 3, 5, 149316, 5, 1311,
  3, 5, 150627, 5, 1311, 3, 5, 151938, 5, 1311, 3, 5, 153249, 5, 1311, 3, 5, 154560, 5, 1311,
  3, 5, 155871, 5, 1311, 3, 5, 157182, 5, 1311, 3, 5, 158493, 5, 1311, 3, 5, 159804, 5, 1311,
  3, 5, 161115, 5, 1311, 3, 5, 162426, 5, 1311, 3, 5, 163737, 5, 1311, 3, 5, 165048, 5, 1311,
  3, 5, 166359, 5, 1311, 3, 5, 167670, 5, 1311, 3, 5, 168981, 5, 1311, 3, 5, 170292, 5, 1311,
  3, 5, 171603, 5, 1311, 3, 5, 172914, 5, 1311, 3, 5, 174225, 5, 1311, 3, 5, 175536, 5, 1311,
  3, 5, 176847, 5, 1311, 3, 5, 178158, 5, 1311, 3, 5, 179469, 5, 1311, 3, 5, 180780, 5, 1311,
  3, 5, 182091, 5, 1311, 3, 5, 183402, 5, 1311, 3, 5, 184713, 5, 1311, 3, 5, 186024, 5, 1311,
  3, 5, 187335, 5, 1311, 3, 5, 188646, 5, 1311, 3, 5, 189957, 5, 1311, 3, 5, 191268, 5, 1311,
  3, 5, 192579, 5, 1311, 3, 5, 193890, 5, 1311, 3, 5, 195201, 5, 1311, 3, 5, 196512, 5, 1311,
  3, 5, 197823, 5, 1311, 3, 5, 199134, 5, 1311, 3, 5, 200445, 5, 1311, 3, 5, 201756, 5, 1311,
  3, 5, 203067, 5, 1311, 3, 5, 204378, 5, 1311, 3, 5, 205689, 5, 1311, 3, 5, 207000, 5, 1311,
  3, 5, 208311, 5, 1311, 3, 5, 209622, 5, 1311, 3, 5, 210933, 5, 1311, 3, 5, 212244, 5, 1311,
  3, 5, 213555, 5, 1311, 3, 5, 214866, 5, 1311, 3, 5, 216177, 5, 1311, 3, 5, 217488, 5, 1311,
  3, 5, 218799, 5, 1311, 3, 5, 220110, 5, 1311, 3, 5, 221421, 5, 1311, 3, 5, 222732, 5, 1311,
  3, 5, 224043, 5, 1311, 3, 5, 225354, 5, 1311, 3, 5, 226665, 5, 1311, 3, 5, 227976, 5, 1311,
  3, 5, 229287, 5, 1311, 3, 5, 230598, 5, 1311, 3, 5, 231909, 5, 1311, 3, 5, 233220, 5, 1311,
  3, 5, 234531, 5, 1311, 3, 5, 235842, 5, 1311, 3, 5, 237153, 5, 1311, 3, 5, 238464, 5, 1311,
  3, 5, 239775, 5, 1311, 3, 5, 241086, 5, 1311, 3, 5, 242397, 5, 1311, 3, 5, 243708, 5, 1311,
  3, 5, 245019, 5, 1311, 3, 5, 246330, 5, 1311, 3, 5, 247641, 5, 1311, 3, 5, 248952, 5, 1311,
  3, 5, 250263, 5, 1311, 3, 5, 251574, 5, 1311, 3, 5, 252885, 5, 1311, 3, 5, 254196, 5, 1311,
  3, 5, 255507, 5, 1311, 3, 5, 256818, 5, 1311, 3, 5, 258129, 5, 1311, 3, 5, 259440, 5, 1311,
  3, 5, 260751, 5, 1311, 3, 5, 262062, 5, 1311, 3, 5, 263373, 5, 1311, 3, 5, 264684, 5, 1311,
  3, 5, 265995, 5, 1311, 3, 5, 267306, 5, 1311, 3, 5, 268617, 5, 1311, 3, 5, 269928, 5, 1311,
  3, 5, 271239, 5, 1311, 3, 5, 272550, 5, 1311, 3, 5, 273861, 5, 1311, 3, 5, 275172, 5, 1311,
  3, 5, 276483, 5, 1311, 3, 5, 277794, 5, 1311, 3, 5, 279105, 5, 1311, 3, 5, 280416, 5, 1311,
  3, 5, 281727, 5, 1311, 3, 5, 283038, 5, 1311, 3, 5, 284349, 5, 1311, 3, 5, 285660, 5, 1311,
  3, 5, 286971, 5, 1311, 3, 5, 288282, 5, 1311, 3, 5, 289593, 5, 1311, 3, 5, 290904, 5, 1311,
  3, 5, 292215, 5, 1311, 3, 5, 293526, 5, 1311, 3, 5, 294837, 5, 1311, 3, 5, 296148, 5, 1311,
  3, 5, 297459, 5, 1311, 3, 5, 298770, 5, 1311, 3, 5, 300081, 5, 1311, 3, 5, 301392, 5, 1311,
  3, 5, 302703, 5, 1311, 3, 5, 304014, 5, 1311, 3, 5, 305325, 5, 1311, 3, 5, 306636, 5, 1311,
  3, 5, 307947, 5, 1311, 5, 8, 309258, 3, 8]

def tbl2 : List ℤ := [
  309258, 6, 7, 8, 8, 10, 19047198912, 5, 8, 14,
  10, 11, 13, 309265, 15, 309268, 14, 17, 14, 17,
  19047198920, 8, 15, 309276, 22, 17, 22, 20, 19047198920, 14,
  14, 34, 19047198923, 5, 14, 22, 30, 309273, 33, 19047198938,
  5, 30, 309286, 309282, 40, 33, 19047508177, 15, 5, 54,
  36, 309273, 53, 309298, 22, 22, 28, 36, 29, 309290,
  64, 36, 19047198931, 20, 40, 50, 36, 51, 19047198940, 14,
  28, 309318, 54, 32, 19047508206, 309282, 54, 309331, 29, 44,
  309303, 309311, 70, 309297, 62, 309324, 44, 309305, 83, 19047198956,
  5, 44, 309310, 97, 49, 38094707086, 15, 70, 19047508217, 14,
  44, 309341, 50, 309320, 66, 19047198983, 5, 50, 309349, 309310,
  81, 75, 309307, 99, 309335, 54, 19047198972, 20, 19047508217, 14,
  5, 19047199022, 20, 309320, 130, 309323, 66, 100, 38094397851, 14,
  19047198972, 20, 309307, 177, 87, 19044724850, 54, 309297, 94, 240,
  19047817435, 3, 240]

def P4 (k : ℤ) : ℤ :=
  if k % 5 = 0 then 5 else if k % 5 = 1 then 19047817435 * (k / 5) - 1178393232110703 else
  if k % 5 = 2 then 5 else if k % 5 = 3 then 19047817435 else 3

def P3 (k : ℤ) : ℤ :=
  if k % 5 = 0 then 5 else if k % 5 = 1 then 309258 * (k / 5) - 76697295 else
  if k % 5 = 2 then 5 else if k % 5 = 3 then 309258 else 3

def V (m : ℤ) : ℤ :=
  if m ≤ 0 then max 0 (m + 67) else if m ≤ 1250 then tbl.getD (m.toNat - 1) 0
  else if m ≤ 309192 then P3 m else if m ≤ 309335 then tbl2.getD (m.toNat - 309193) 0
  else if m ≤ 19047817368 then P4 m else 0

theorem aux_nonpos (f : ℕ) (m : ℤ) (h : m ≤ 0) : aux f m = max 0 (m + 67) := by
  cases f with
  | zero => rfl
  | succ f => simp [aux, h]

theorem fuel (N : ℤ)
    (hC : ∀ m : ℤ, 1 ≤ m → m ≤ N → V m = V (m - V (m - 1)) + V (m - V (m - 2)))
    (hP : ∀ m : ℤ, 1 ≤ m → m ≤ N → 1 ≤ V m) :
    ∀ f : ℕ, ∀ m : ℤ, m ≤ N → m ≤ f → aux f m = V m := by
  have hV0 : ∀ m : ℤ, m ≤ 0 → V m = max 0 (m + 67) := fun m h => by simp [V, h]
  have hpos : ∀ m : ℤ, -1 ≤ m → m ≤ N → 1 ≤ V m := by
    intro m h1 h2
    rcases le_or_gt m 0 with h | h
    · rw [hV0 m h]; omega
    · exact hP m h h2
  intro f
  induction f with
  | zero =>
    intro m _ h
    rw [aux_nonpos 0 m (by exact_mod_cast h), hV0 m (by exact_mod_cast h)]
  | succ f ih =>
    intro m hN hf
    rcases le_or_gt m 0 with h | h
    · rw [aux_nonpos _ m h, hV0 m h]
    · have e1 : aux f (m - 1) = V (m - 1) := ih (m - 1) (by omega) (by push_cast at hf ⊢; omega)
      have e2 : aux f (m - 2) = V (m - 2) := ih (m - 2) (by omega) (by push_cast at hf ⊢; omega)
      have p1 := hpos (m - 1) (by omega) (by omega)
      have p2 := hpos (m - 2) (by omega) (by omega)
      have hmN : m ≤ N := hN
      simp only [aux, show ¬ m ≤ 0 by omega, if_false]
      rw [e1, e2, ih _ (by omega) (by push_cast at hf ⊢; omega),
        ih _ (by omega) (by push_cast at hf ⊢; omega)]
      exact (hC m (by omega) hmN).symm

theorem small : ∀ k : ℕ, k < 1261 → 1 ≤ k →
    V k = V (k - V (k - 1)) + V (k - V (k - 2)) ∧ 1 ≤ V k := by
  unfold V P3 tbl
  decide +kernel

theorem V3 (k : ℤ) (h1 : 1251 ≤ k) (h2 : k ≤ 309192) : V k = P3 k := by
  simp [V, show ¬ k ≤ 0 by omega, show ¬ k ≤ 1250 by omega, h2]

theorem Vneg (k : ℤ) (h : k ≤ -67) : V k = 0 := by
  simp only [V, show k ≤ 0 by omega, if_true]
  omega

theorem P3e (k n r : ℤ) (hk : k = 5 * n + r) (h0 : 0 ≤ r) (h5 : r < 5) :
    P3 k = if r = 0 then 5 else if r = 1 then 309258 * n - 76697295 else
      if r = 2 then 5 else if r = 3 then 309258 else 3 := by
  have hm : k % 5 = r := by omega
  have hd : k / 5 = n := by omega
  simp only [P3, hm, hd]

theorem big (m : ℤ) (h1 : 1261 ≤ m) (h2 : m ≤ 309192) :
    V m = V (m - V (m - 1)) + V (m - V (m - 2)) ∧ 1 ≤ V m := by
  obtain ⟨n, r, hm, hr0, hr5⟩ : ∃ n r : ℤ, m = 5 * n + r ∧ 0 ≤ r ∧ r < 5 :=
    ⟨m / 5, m % 5, by omega, by omega, by omega⟩
  have hn : 252 ≤ n := by omega
  have ev : ∀ k : ℤ, ∀ n' r' : ℤ, k = 5 * n' + r' → 0 ≤ r' → r' < 5 → 1251 ≤ k → k ≤ 309192 →
      V k = if r' = 0 then 5 else if r' = 1 then 309258 * n' - 76697295 else
        if r' = 2 then 5 else if r' = 3 then 309258 else 3 := by
    intro k n' r' hk h0 h5 hk1 hk2
    rw [V3 k hk1 hk2, P3e k n' r' hk h0 h5]
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [ev m n 0 (by omega) le_rfl (by norm_num) (by omega) h2,
      ev (m - 1) (n - 1) 4 (by omega) (by norm_num) (by norm_num) (by omega) (by omega),
      ev (m - 2) (n - 1) 3 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)]
    norm_num
    rw [ev (m - 3) (n - 1) 2 (by omega) (by norm_num) (by norm_num) (by omega) (by omega),
      Vneg _ (by omega)]
    norm_num
  · rw [ev m n 1 (by omega) (by norm_num) (by norm_num) (by omega) h2,
      ev (m - 1) n 0 (by omega) le_rfl (by norm_num) (by omega) (by omega),
      ev (m - 2) (n - 1) 4 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)]
    norm_num
    rw [ev (m - 5) (n - 1) 1 (by omega) (by norm_num) (by norm_num) (by omega) (by omega),
      ev (m - 3) (n - 1) 3 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)]
    norm_num
    constructor
    · ring
    · omega
  · rw [ev m n 2 (by omega) (by norm_num) (by norm_num) (by omega) h2,
      ev (m - 1) n 1 (by omega) (by norm_num) (by norm_num) (by omega) (by omega),
      ev (m - 2) n 0 (by omega) le_rfl (by norm_num) (by omega) (by omega)]
    norm_num
    rw [Vneg _ (by omega),
      ev (m - 5) (n - 1) 2 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)]
    norm_num
  · rw [ev m n 3 (by omega) (by norm_num) (by norm_num) (by omega) h2,
      ev (m - 1) n 2 (by omega) (by norm_num) (by norm_num) (by omega) (by omega),
      ev (m - 2) n 1 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)]
    norm_num
    rw [ev (m - 5) (n - 1) 3 (by omega) (by norm_num) (by norm_num) (by omega) (by omega),
      Vneg _ (by omega)]
    norm_num
  · rw [ev m n 4 (by omega) (by norm_num) (by norm_num) (by omega) h2,
      ev (m - 1) n 3 (by omega) (by norm_num) (by norm_num) (by omega) (by omega),
      ev (m - 2) n 2 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)]
    norm_num
    rw [Vneg _ (by omega),
      ev (m - 5) (n - 1) 4 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)]
    norm_num

theorem small2 : ∀ j : ℕ, j < 153 →
    V (309193 + j) = V ((309193 + j) - V ((309193 + j) - 1)) + V ((309193 + j) - V ((309193 + j) - 2)) ∧
      1 ≤ V (309193 + j) := by
  unfold V P3 P4 tbl tbl2
  decide +kernel

theorem V4 (k : ℤ) (h1 : 309336 ≤ k) (h2 : k ≤ 19047817368) : V k = P4 k := by
  simp [V, show ¬ k ≤ 0 by omega, show ¬ k ≤ 1250 by omega, show ¬ k ≤ 309192 by omega,
    show ¬ k ≤ 309335 by omega, h2]

theorem P4e (k n r : ℤ) (hk : k = 5 * n + r) (h0 : 0 ≤ r) (h5 : r < 5) :
    P4 k = if r = 0 then 5 else if r = 1 then 19047817435 * n - 1178393232110703 else
      if r = 2 then 5 else if r = 3 then 19047817435 else 3 := by
  have hm : k % 5 = r := by omega
  have hd : k / 5 = n := by omega
  simp only [P4, hm, hd]

theorem big4 (m : ℤ) (h1 : 309346 ≤ m) (h2 : m ≤ 19047817368) :
    V m = V (m - V (m - 1)) + V (m - V (m - 2)) ∧ 1 ≤ V m := by
  obtain ⟨n, r, hm, hr0, hr5⟩ : ∃ n r : ℤ, m = 5 * n + r ∧ 0 ≤ r ∧ r < 5 :=
    ⟨m / 5, m % 5, by omega, by omega, by omega⟩
  have hn : 61869 ≤ n := by omega
  have ev : ∀ k : ℤ, ∀ n' r' : ℤ, k = 5 * n' + r' → 0 ≤ r' → r' < 5 → 309336 ≤ k →
      k ≤ 19047817368 →
      V k = if r' = 0 then 5 else if r' = 1 then 19047817435 * n' - 1178393232110703 else
        if r' = 2 then 5 else if r' = 3 then 19047817435 else 3 := by
    intro k n' r' hk h0 h5 hk1 hk2
    rw [V4 k hk1 hk2, P4e k n' r' hk h0 h5]
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [ev m n 0 (by omega) le_rfl (by norm_num) (by omega) h2,
      ev (m - 1) (n - 1) 4 (by omega) (by norm_num) (by norm_num) (by omega) (by omega),
      ev (m - 2) (n - 1) 3 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)]
    norm_num
    rw [ev (m - 3) (n - 1) 2 (by omega) (by norm_num) (by norm_num) (by omega) (by omega),
      Vneg _ (by omega)]
    norm_num
  · rw [ev m n 1 (by omega) (by norm_num) (by norm_num) (by omega) h2,
      ev (m - 1) n 0 (by omega) le_rfl (by norm_num) (by omega) (by omega),
      ev (m - 2) (n - 1) 4 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)]
    norm_num
    rw [ev (m - 5) (n - 1) 1 (by omega) (by norm_num) (by norm_num) (by omega) (by omega),
      ev (m - 3) (n - 1) 3 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)]
    norm_num
    constructor
    · ring
    · omega
  · rw [ev m n 2 (by omega) (by norm_num) (by norm_num) (by omega) h2,
      ev (m - 1) n 1 (by omega) (by norm_num) (by norm_num) (by omega) (by omega),
      ev (m - 2) n 0 (by omega) le_rfl (by norm_num) (by omega) (by omega)]
    norm_num
    rw [Vneg _ (by omega),
      ev (m - 5) (n - 1) 2 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)]
    norm_num
  · rw [ev m n 3 (by omega) (by norm_num) (by norm_num) (by omega) h2,
      ev (m - 1) n 2 (by omega) (by norm_num) (by norm_num) (by omega) (by omega),
      ev (m - 2) n 1 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)]
    norm_num
    rw [ev (m - 5) (n - 1) 3 (by omega) (by norm_num) (by norm_num) (by omega) (by omega),
      Vneg _ (by omega)]
    norm_num
  · rw [ev m n 4 (by omega) (by norm_num) (by norm_num) (by omega) h2,
      ev (m - 1) n 3 (by omega) (by norm_num) (by norm_num) (by omega) (by omega),
      ev (m - 2) n 2 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)]
    norm_num
    rw [Vneg _ (by omega),
      ev (m - 5) (n - 1) 4 (by omega) (by norm_num) (by norm_num) (by omega) (by omega)]
    norm_num

theorem allC (m : ℤ) (h1 : 1 ≤ m) (h2 : m ≤ 19047817368) :
    V m = V (m - V (m - 1)) + V (m - V (m - 2)) ∧ 1 ≤ V m := by
  rcases le_or_gt m 1260 with h | h
  · have := small m.toNat (by omega) (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at this
    exact this
  rcases le_or_gt m 309192 with h' | h'
  · exact big m (by omega) h'
  rcases le_or_gt m 309345 with h'' | h''
  · have := small2 (m - 309193).toNat (by omega)
    have e : ((309193 + (m - 309193).toNat : ℕ) : ℤ) = m := by
      push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
    simp only [Nat.cast_add, Nat.cast_ofNat] at this e
    rw [e] at this
    exact this
  · exact big4 m (by omega) h2

theorem aV (k : ℕ) (hk : k ≤ 19047817368) : a k = V k := by
  unfold a
  exact fuel 19047817368 (fun m h1 h2 => (allC m h1 h2).1) (fun m h1 h2 => (allC m h1 h2).2)
    k k (by exact_mod_cast hk) le_rfl

theorem r12 : ∀ k : ℕ, k < 1246 →
    (35 ≤ k → k ≤ 72 → V k = if k % 5 = 0 then 138 * ((k / 5 : ℕ) : ℤ) - 759 else
      if k % 5 = 1 then 5 else if k % 5 = 2 then 138 else if k % 5 = 3 then 3 else 5) ∧
    (78 ≤ k → V k = if k % 5 = 0 then 1311 else
      if k % 5 = 1 then 3 else if k % 5 = 2 then 5 else
      if k % 5 = 3 then 1311 * ((k / 5 : ℕ) : ℤ) - 17181 else 5) := by
  unfold V tbl
  decide +kernel

end P_oeis_a283882_c2

open P_oeis_a283882_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a283882_c2.main := by
  have R1 : ∀ k : ℕ, 35 ≤ k → k ≤ 72 → a k = if k % 5 = 0 then 138 * ((k / 5 : ℕ) : ℤ) - 759 else
      if k % 5 = 1 then 5 else if k % 5 = 2 then 138 else if k % 5 = 3 then 3 else 5 :=
    fun k h1 h2 => by rw [aV k (by omega)]; exact (r12 k (by omega)).1 h1 h2
  have R2 : ∀ k : ℕ, 78 ≤ k → k ≤ 1245 → a k = if k % 5 = 0 then 1311 else
      if k % 5 = 1 then 3 else if k % 5 = 2 then 5 else
      if k % 5 = 3 then 1311 * ((k / 5 : ℕ) : ℤ) - 17181 else 5 :=
    fun k h1 h2 => by rw [aV k (by omega)]; exact (r12 k (by omega)).2 h1
  have R3 : ∀ k : ℕ, 1251 ≤ k → k ≤ 309192 → a k = P3 k :=
    fun k h1 h2 => by rw [aV k (by omega)]; exact V3 k (by omega) (by omega)
  have R4 : ∀ k : ℕ, 309336 ≤ k → k ≤ 19047817368 → a k = P4 k :=
    fun k h1 h2 => by rw [aV k h2]; exact V4 k (by omega) (by omega)
  have P4n : ∀ n r : ℕ, r < 5 → P4 ((5 * n + r : ℕ) : ℤ) = if r = 0 then 5 else
      if r = 1 then 19047817435 * (n : ℤ) - 1178393232110703 else
      if r = 2 then 5 else if r = 3 then 19047817435 else 3 := by
    intro n r hr
    rw [P4e _ n r (by push_cast; ring) (by omega) (by omega)]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
      simp
  have P3n : ∀ n r : ℕ, r < 5 → P3 ((5 * n + r : ℕ) : ℤ) = if r = 0 then 5 else
      if r = 1 then 309258 * (n : ℤ) - 76697295 else
      if r = 2 then 5 else if r = 3 then 309258 else 3 := by
    intro n r hr
    rw [P3e _ n r (by push_cast; ring) (by omega) (by omega)]
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
      simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · rw [R1 _ h1 h2]; simp
    · rw [R1 _ h1 h2]; simp [Nat.add_mod]
    · rw [R1 _ h1 h2]; simp [Nat.add_mod]
    · rw [R1 _ h1 h2]; simp [Nat.add_mod]
    · rw [R1 _ h1 h2]; simp [Nat.add_mod]
  · intro n
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · rw [R2 _ h1 h2]; simp
    · rw [R2 _ h1 h2]; simp [Nat.add_mod]
    · rw [R2 _ h1 h2]; simp [Nat.add_mod]
    · rw [R2 _ h1 h2]
      have : (5 * n + 3) / 5 = n := by omega
      simp [Nat.add_mod, this]
    · rw [R2 _ h1 h2]; simp [Nat.add_mod]
  · intro n
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · rw [R3 _ h1 h2]; have := P3n n 0 (by norm_num); simpa using this
    · rw [R3 _ h1 h2]; have := P3n n 1 (by norm_num); simpa using this
    · rw [R3 _ h1 h2]; have := P3n n 2 (by norm_num); simpa using this
    · rw [R3 _ h1 h2]; have := P3n n 3 (by norm_num); simpa using this
    · rw [R3 _ h1 h2]; have := P3n n 4 (by norm_num); simpa using this
  · intro n
    refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · rw [R4 _ h1 h2]; have := P4n n 0 (by norm_num); simpa using this
    · rw [R4 _ h1 h2]; have := P4n n 1 (by norm_num); simpa using this
    · rw [R4 _ h1 h2]; have := P4n n 2 (by norm_num); simpa using this
    · rw [R4 _ h1 h2]; have := P4n n 3 (by norm_num); simpa using this
    · rw [R4 _ h1 h2]; have := P4n n 4 (by norm_num); simpa using this
  · rw [R3 1251 (by norm_num) (by norm_num)]
    simp [P3]
  · rw [R3 1251 (by norm_num) (by norm_num)]
    simp [P3]
