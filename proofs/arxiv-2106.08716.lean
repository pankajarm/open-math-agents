import OMAStatements.S_arxiv_2106_08716
import Mathlib

namespace OMA.W243

open OMA.S_arxiv_2106_08716 in
def reach : List Triple :=
  [[[1, 0, 4, 3, 2, 5], [1, 0, 4, 3, 5, 2], [2, 4, 0, 3, 1, 5]],
  [[0, 3, 2, 1, 5, 4], [0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 5, 4]],
  [[0, 3, 2, 1, 5, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 5, 1, 4]],
  [[1, 0, 4, 3, 2, 5], [1, 4, 0, 3, 5, 2], [2, 0, 4, 3, 1, 5]],
  [[1, 0, 4, 3, 5, 2], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 1, 5]],
  [[0, 3, 2, 5, 1, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 1, 5, 4]],
  [[0, 3, 2, 1, 5, 4], [0, 3, 2, 5, 1, 4], [4, 0, 2, 1, 5, 3]],
  [[1, 0, 4, 3, 2, 5], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 5, 1]],
  [[1, 0, 4, 3, 2, 5], [1, 0, 4, 3, 2, 5], [2, 4, 0, 3, 5, 1]],
  [[0, 3, 2, 1, 5, 4], [0, 3, 2, 1, 5, 4], [4, 0, 2, 5, 1, 3]]]

open OMA.S_arxiv_2106_08716 in
theorem normalize_eq (xs : Triple) :
    OMA.S_arxiv_2106_08716.normalize xs = xs.insertionSort (· ≤ ·) := by
  unfold OMA.S_arxiv_2106_08716.normalize
  exact List.mergeSort_eq_insertionSort (r := fun a b : List ℕ => a ≤ b) xs

theorem bits_swap (x y r : ℕ) :
    (x &&& r = x ∧ y &&& (r ^^^ x) = y) ↔ (y &&& r = y ∧ x &&& (r ^^^ y) = x) := by
  have key : ∀ a b : ℕ, a &&& b = a ↔ ∀ i, (a.testBit i && b.testBit i) = a.testBit i := by
    intro a b
    constructor
    · intro h i
      rw [← Nat.testBit_land, h]
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_land, h i]
  simp only [key, Nat.testBit_xor, ← forall_and]
  apply forall_congr'
  intro i
  cases x.testBit i <;> cases y.testBit i <;> cases r.testBit i <;> simp

open OMA.S_arxiv_2106_08716 in
theorem partitions_swap (a b : List ℕ) (rest : List (List ℕ)) (r : ℕ) :
    partitions (a :: b :: rest) r = partitions (b :: a :: rest) r := by
  simp only [partitions]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨x, hx, h1, y, hy, h2, h3⟩
    have hs := (bits_swap x y r).1 ⟨h1, h2⟩
    refine ⟨y, hy, hs.1, x, hx, hs.2, ?_⟩
    rwa [Nat.xor_assoc, Nat.xor_comm y x, ← Nat.xor_assoc]
  · rintro ⟨y, hy, h1, x, hx, h2, h3⟩
    have hs := (bits_swap y x r).1 ⟨h1, h2⟩
    refine ⟨x, hx, hs.1, y, hy, hs.2, ?_⟩
    rwa [Nat.xor_assoc, Nat.xor_comm x y, ← Nat.xor_assoc]

open OMA.S_arxiv_2106_08716 in
theorem partitions_perm {l l' : List (List ℕ)} (h : l.Perm l') :
    ∀ r, partitions l r = partitions l' r := by
  induction h with
  | nil => intro r; rfl
  | cons a _ ih =>
    intro r
    simp only [partitions]
    congr 1
    funext m
    rw [ih]
  | swap a b l => intro r; exact partitions_swap b a l r
  | trans _ _ ih1 ih2 => intro r; rw [ih1, ih2]

open OMA.S_arxiv_2106_08716 in
theorem cbt_eq (fs : List Permutation) : canBeTransverse fs =
    partitions (fs.map normalMasks) (2 ^ 15 - 1) := by
  unfold canBeTransverse
  simp only
  exact partitions_perm ((List.mergeSort_perm _ _).map _) _

open OMA.S_arxiv_2106_08716 in
theorem int_eq (e : Exponents) : integrateMonomial e =
    if e.insertionSort (· ≤ ·) == identity then (if (15 - length e) % 2 = 0 then 1 else -1)
    else 0 := by
  unfold integrateMonomial
  rw [List.mergeSort_eq_insertionSort (r := fun a b : ℕ => a ≤ b) e]

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem reach_closed : ∀ t ∈ reach, ∀ b ∈ neighbors t, b ∈ reach := by
  simp only [neighbors, normalize_eq]
  decide +kernel

def tbl : List (List ℕ × List ℕ) :=
  [([1, 0, 4, 3, 2, 5],
    [5633, 10753, 7169, 11265, 5640, 10768, 7176, 11280, 1668, 1672, 2832, 2820, 4296, 8528, 4290, 1220, 1224, 2384, 8514, 2372, 4488, 8592, 4482, 8578, 1545, 2577, 1548, 2580, 202, 204, 338, 340, 4109, 8213, 1037, 2069, 4121, 8217, 4110, 8214, 4122, 8218, 142, 278]),
   ([1, 0, 4, 3, 5, 2],
    [27137, 27649, 27152, 27664, 19216, 19204, 11528, 11536, 24912, 18768, 24898, 18756, 10632, 10640, 24976, 24962, 18961, 11281, 18964, 11288, 16722, 16724, 8600, 8594, 24597, 18453, 10265, 24601, 24598, 24602, 16662, 8474]),
   ([2, 4, 0, 3, 1, 5],
    [4330, 8562, 1260, 2420, 4522, 8626, 1484, 2516, 4270, 8502, 1230, 2390, 4282, 8506, 1244, 2396]),
   ([1, 0, 2, 3, 4, 5],
    [1, 2, 4, 8, 16]),
   ([0, 1, 4, 3, 5, 2],
    [27136, 27648, 19200, 11520, 24896, 18752, 10624, 24960, 18960, 11280, 16720, 8592, 24596, 18452, 10264, 24600, 16660, 8472]),
   ([0, 1, 4, 3, 2, 5],
    [5632, 10752, 7168, 11264, 1664, 2816, 4288, 8512, 1216, 2368, 4480, 8576, 1544, 2576, 200, 336, 4108, 8212, 1036, 2068, 4120, 8216, 140, 276]),
   ([0, 3, 2, 1, 5, 4],
    [18720, 18752, 17216, 9600, 10624, 16992, 9376, 10528, 2752, 3264, 2880, 3456, 864, 1440, 960, 1472, 16688, 16484, 8360, 8496, 356, 424, 18450, 18452, 16916, 9240, 10264, 16902, 9226, 10258, 2572, 3084, 2580, 3096, 16658, 16454, 8330, 8466, 534, 1050, 540, 1052, 86, 154]),
   ([0, 4, 2, 5, 1, 3],
    [13728, 14752, 7616, 11712, 12712, 12720, 3528, 3536, 13338, 14362, 7196, 11292, 12442, 12570, 3228, 3356]),
   ([3, 0, 2, 1, 5, 4],
    [18451, 18453, 16917, 9241, 10265, 16903, 9227, 10259, 2573, 3085, 2581, 3097, 16659, 16455, 8331, 8467, 16662, 16470, 8346, 8474, 334, 398, 342, 410, 535, 1051, 541, 1053, 87, 155, 94, 158]),
   ([3, 0, 2, 1, 4, 5],
    [519, 1035, 2067, 525, 1037, 2069, 533, 1049, 2073, 71, 139, 275, 78, 142, 278, 86, 154, 282]),
   ([0, 1, 2, 3, 5, 4],
    [16384, 8192, 2048, 256, 16]),
   ([0, 3, 2, 1, 4, 5],
    [608, 1184, 2336, 704, 1216, 2368, 832, 1408, 2432, 100, 168, 304, 518, 1034, 2066, 524, 1036, 2068, 532, 1048, 2072, 70, 138, 274]),
   ([0, 4, 2, 1, 5, 3],
    [18784, 17248, 9632, 10656, 3008, 3520, 16752, 16740, 8616, 8624, 18454, 16918, 9242, 10266, 2588, 3100, 16662, 16470, 8346, 8474]),
   ([3, 0, 2, 5, 1, 4],
    [13337, 14361, 13323, 14355, 7181, 11285, 7193, 11289, 12427, 12563, 3213, 3349, 12442, 12570, 3228, 3356, 4494, 8598, 1422, 2454, 4506, 8602, 1436, 2460, 5147, 10267, 5149, 10269, 4251, 8475, 1181, 2333, 4254, 8478, 1182, 2334]),
   ([1, 4, 0, 3, 5, 2],
    [24944, 18800, 24930, 18788, 10664, 10672, 25008, 18896, 24994, 18884, 10696, 10704, 16754, 16756, 8632, 8626, 2516, 2520, 24854, 18710, 24630, 18518, 10394, 10522, 24858, 18716, 24634, 18524, 10396, 10524, 16694, 16726, 8602, 8506, 2396, 2460]),
   ([2, 0, 4, 3, 1, 5],
    [5641, 10769, 7177, 11281, 1676, 2836, 4298, 8530, 1228, 2388, 4490, 8594, 5133, 10261, 5145, 10265, 4238, 8470, 4250, 8474]),
   ([1, 4, 0, 3, 2, 5],
    [4328, 8560, 4322, 1252, 1256, 2416, 8546, 2404, 4520, 8624, 4514, 1476, 1480, 2512, 8610, 2500, 234, 236, 370, 372, 4238, 8470, 4142, 1102, 1166, 2326, 8246, 2134, 4250, 8474, 4154, 1116, 1180, 2332, 8250, 2140, 174, 206, 310, 342]),
   ([0, 3, 2, 5, 1, 4],
    [13696, 14720, 13472, 14624, 7360, 11584, 7552, 11648, 5536, 10656, 5568, 10688, 12456, 12592, 3272, 3408, 4520, 8624, 1480, 2512, 13336, 14360, 13322, 14354, 7180, 11284, 7192, 11288, 12426, 12562, 3212, 3348, 5146, 10266, 5148, 10268, 4250, 8474, 1180, 2332]),
   ([4, 0, 2, 1, 5, 3],
    [18455, 16919, 9243, 10267, 2589, 3101, 16663, 16471, 8347, 8475, 350, 414]),
   ([2, 0, 4, 3, 5, 1],
    [27153, 27665, 19220, 11544, 24914, 18772, 10648, 24978, 26645, 26649, 24854, 24858]),
   ([2, 4, 0, 3, 5, 1],
    [24946, 18804, 10680, 25010, 18900, 10712, 24886, 18774, 10650, 24890, 18780, 10652]),
   ([4, 0, 2, 5, 1, 3],
    [13339, 14363, 7197, 11293, 12443, 12571, 3229, 3357, 4510, 8606, 1438, 2462])]

def nmT (w : List ℕ) : List ℕ := (tbl.lookup w).getD []

def allP : List (List ℕ) := tbl.map Prod.fst

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm0 : ∀ m ∈ normalMasks [1, 0, 4, 3, 2, 5], m ∈ nmT [1, 0, 4, 3, 2, 5] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm1 : ∀ m ∈ normalMasks [1, 0, 4, 3, 5, 2], m ∈ nmT [1, 0, 4, 3, 5, 2] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm2 : ∀ m ∈ normalMasks [2, 4, 0, 3, 1, 5], m ∈ nmT [2, 4, 0, 3, 1, 5] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm3 : ∀ m ∈ normalMasks [1, 0, 2, 3, 4, 5], m ∈ nmT [1, 0, 2, 3, 4, 5] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm4 : ∀ m ∈ normalMasks [0, 1, 4, 3, 5, 2], m ∈ nmT [0, 1, 4, 3, 5, 2] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm5 : ∀ m ∈ normalMasks [0, 1, 4, 3, 2, 5], m ∈ nmT [0, 1, 4, 3, 2, 5] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm6 : ∀ m ∈ normalMasks [0, 3, 2, 1, 5, 4], m ∈ nmT [0, 3, 2, 1, 5, 4] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm7 : ∀ m ∈ normalMasks [0, 4, 2, 5, 1, 3], m ∈ nmT [0, 4, 2, 5, 1, 3] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm8 : ∀ m ∈ normalMasks [3, 0, 2, 1, 5, 4], m ∈ nmT [3, 0, 2, 1, 5, 4] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm9 : ∀ m ∈ normalMasks [3, 0, 2, 1, 4, 5], m ∈ nmT [3, 0, 2, 1, 4, 5] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm10 : ∀ m ∈ normalMasks [0, 1, 2, 3, 5, 4], m ∈ nmT [0, 1, 2, 3, 5, 4] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm11 : ∀ m ∈ normalMasks [0, 3, 2, 1, 4, 5], m ∈ nmT [0, 3, 2, 1, 4, 5] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm12 : ∀ m ∈ normalMasks [0, 4, 2, 1, 5, 3], m ∈ nmT [0, 4, 2, 1, 5, 3] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm13 : ∀ m ∈ normalMasks [3, 0, 2, 5, 1, 4], m ∈ nmT [3, 0, 2, 5, 1, 4] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm14 : ∀ m ∈ normalMasks [1, 4, 0, 3, 5, 2], m ∈ nmT [1, 4, 0, 3, 5, 2] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm15 : ∀ m ∈ normalMasks [2, 0, 4, 3, 1, 5], m ∈ nmT [2, 0, 4, 3, 1, 5] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm16 : ∀ m ∈ normalMasks [1, 4, 0, 3, 2, 5], m ∈ nmT [1, 4, 0, 3, 2, 5] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm17 : ∀ m ∈ normalMasks [0, 3, 2, 5, 1, 4], m ∈ nmT [0, 3, 2, 5, 1, 4] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm18 : ∀ m ∈ normalMasks [4, 0, 2, 1, 5, 3], m ∈ nmT [4, 0, 2, 1, 5, 3] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm19 : ∀ m ∈ normalMasks [2, 0, 4, 3, 5, 1], m ∈ nmT [2, 0, 4, 3, 5, 1] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm20 : ∀ m ∈ normalMasks [2, 4, 0, 3, 5, 1], m ∈ nmT [2, 4, 0, 3, 5, 1] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem nm21 : ∀ m ∈ normalMasks [4, 0, 2, 5, 1, 3], m ∈ nmT [4, 0, 2, 5, 1, 3] := by
  decide +kernel

open OMA.S_arxiv_2106_08716 in
theorem nm_sub : ∀ w ∈ allP, ∀ m ∈ normalMasks w, m ∈ nmT w := by
  intro w hw
  simp only [allP, tbl, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nm0
  · exact nm1
  · exact nm2
  · exact nm3
  · exact nm4
  · exact nm5
  · exact nm6
  · exact nm7
  · exact nm8
  · exact nm9
  · exact nm10
  · exact nm11
  · exact nm12
  · exact nm13
  · exact nm14
  · exact nm15
  · exact nm16
  · exact nm17
  · exact nm18
  · exact nm19
  · exact nm20
  · exact nm21

open OMA.S_arxiv_2106_08716 in
theorem part_mono {l l' : List (List ℕ)}
    (h : List.Forall₂ (fun a b => ∀ m ∈ a, m ∈ b) l l') :
    ∀ r, partitions l r = true → partitions l' r = true := by
  induction h with
  | nil => intro r hr; exact hr
  | cons hab _ ih =>
    intro r hr
    simp only [partitions, List.any_eq_true, Bool.and_eq_true] at hr ⊢
    obtain ⟨m, hm, h1, h2⟩ := hr
    exact ⟨m, hab m hm, h1, ih _ h2⟩

open OMA.S_arxiv_2106_08716 in
theorem fa2 (fs : List (List ℕ)) (h : ∀ w ∈ fs, w ∈ allP) :
    List.Forall₂ (fun a b => ∀ m ∈ a, m ∈ b) (fs.map normalMasks) (fs.map nmT) := by
  induction fs with
  | nil => exact List.Forall₂.nil
  | cons w ws ih =>
    exact List.Forall₂.cons (nm_sub w (h w (by simp)))
      (ih (fun x hx => h x (by simp [hx])))

open OMA.S_arxiv_2106_08716 in
def GoodW (ws : Triple) : Prop := (∀ w ∈ ws, (supportIntervals w).length ≤ 2) ∧
    ∀ fs ∈ splittings ws, (∀ w ∈ fs, w ∈ allP) ∧ partitions (fs.map nmT) (2 ^ 15 - 1) = false

instance (ws : List (List ℕ)) : Decidable (GoodW ws) := by unfold GoodW; infer_instance

set_option maxRecDepth 100000 in
theorem gw0 : GoodW [[1, 0, 4, 3, 2, 5], [1, 0, 4, 3, 5, 2], [2, 4, 0, 3, 1, 5]] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gw1 : GoodW [[0, 3, 2, 1, 5, 4], [0, 4, 2, 5, 1, 3], [3, 0, 2, 1, 5, 4]] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gw2 : GoodW [[0, 3, 2, 1, 5, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 5, 1, 4]] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gw3 : GoodW [[1, 0, 4, 3, 2, 5], [1, 4, 0, 3, 5, 2], [2, 0, 4, 3, 1, 5]] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gw4 : GoodW [[1, 0, 4, 3, 5, 2], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 1, 5]] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gw5 : GoodW [[0, 3, 2, 5, 1, 4], [0, 4, 2, 1, 5, 3], [3, 0, 2, 1, 5, 4]] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gw6 : GoodW [[0, 3, 2, 1, 5, 4], [0, 3, 2, 5, 1, 4], [4, 0, 2, 1, 5, 3]] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gw7 : GoodW [[1, 0, 4, 3, 2, 5], [1, 4, 0, 3, 2, 5], [2, 0, 4, 3, 5, 1]] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gw8 : GoodW [[1, 0, 4, 3, 2, 5], [1, 0, 4, 3, 2, 5], [2, 4, 0, 3, 5, 1]] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gw9 : GoodW [[0, 3, 2, 1, 5, 4], [0, 3, 2, 1, 5, 4], [4, 0, 2, 5, 1, 3]] := by
  decide +kernel

theorem reach_good2 : ∀ ws ∈ reach, GoodW ws := by
  intro ws hws
  simp only [reach, List.mem_cons, List.not_mem_nil, or_false] at hws
  rcases hws with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gw0
  · exact gw1
  · exact gw2
  · exact gw3
  · exact gw4
  · exact gw5
  · exact gw6
  · exact gw7
  · exact gw8
  · exact gw9

open OMA.S_arxiv_2106_08716 in
theorem reach_good : ∀ ws ∈ reach, (∀ w ∈ ws, (supportIntervals w).length ≤ 2) ∧
    ∀ fs ∈ splittings ws, canBeTransverse fs = false := by
  intro ws hws
  refine ⟨(reach_good2 ws hws).1, ?_⟩
  intro fs hfs
  obtain ⟨h1, h2⟩ := (reach_good2 ws hws).2 fs hfs
  rw [cbt_eq]
  cases hp : partitions (fs.map normalMasks) (2 ^ 15 - 1) with
  | false => rfl
  | true =>
    have := part_mono (fa2 fs h1) _ hp
    rw [h2] at this
    exact absurd this (by decide)

open OMA.S_arxiv_2106_08716 in
set_option maxRecDepth 100000 in
theorem top : length u + length u + length c = 15 ∧ topProduct u u c = 2 := by
  simp only [topProduct, int_eq]
  decide +kernel

end OMA.W243

open OMA.S_arxiv_2106_08716 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_08716.main := by
  refine ⟨OMA.W243.top.1, OMA.W243.top.2, ?_⟩
  intro ws h
  have hm : ws ∈ OMA.W243.reach := by
    induction h with
    | refl => decide +kernel
    | tail _ hb ih => exact OMA.W243.reach_closed _ ih _ hb
  exact OMA.W243.reach_good ws hm
