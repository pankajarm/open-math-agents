import OMAStatements.S_oeis_a264123_c2
import Mathlib

/-! Part 2 (the parent main): the proof now on upstream main, filed by @hafidh561 in batch pull
request 173623 (an earlier proof by @Genbox, pull request 44167, was replaced; statement by
@darylmartis, pull request 42362), copied with credit; only its namespace is changed.
Part 1 (new): the board permutations are counted by the parent automaton `completions`,
by a sliding-window correctness argument (namespace OMA.P_oeis_a264123_c2). -/

namespace OMA.Q_oeis_a264123_c2
open OMA.S_oeis_a264123_c2


def RM : List ℕ := [2062, 8206, 262158, 3078, 9222, 263174, 6150, 12294, 266246, 133126, 139270, 393222, 2186, 8330, 262282, 3202, 9346, 263298, 6274, 12418, 266370, 133250, 139394, 393346, 2570, 8714, 262666, 3586, 9730, 263682, 6658, 12802, 266754, 133634, 139778, 393730, 67594, 73738, 327690, 68610, 74754, 328706, 71682, 77826, 331778, 198658, 204802, 458754, 2124, 8268, 262220, 3140, 9284, 263236, 6212, 12356, 266308, 133188, 139332, 393284, 2248, 8392, 262344, 3264, 9408, 263360, 6336, 12480, 266432, 133312, 139456, 393408, 2632, 8776, 262728, 3648, 9792, 263744, 6720, 12864, 266816, 133696, 139840, 393792, 67656, 73800, 327752, 68672, 74816, 328768, 71744, 77888, 331840, 198720, 204864, 458816, 2316, 8460, 262412, 3332, 9476, 263428, 6404, 12548, 266500, 133380, 139524, 393476, 2440, 8584, 262536, 3456, 9600, 263552, 6528, 12672, 266624, 133504, 139648, 393600, 2824, 8968, 262920, 3840, 9984, 263936, 6912, 13056, 267008, 133888, 140032, 393984, 67848, 73992, 327944, 68864, 75008, 328960, 71936, 78080, 332032, 198912, 205056, 459008]

def Rl : List ℕ := [255, 639, 16511, 447, 831, 16703, 8383, 8767, 24639, 4319, 4703, 20575, 4511, 4895, 20767, 12447, 12831, 28703, 1997, 18253, 10125, 26381, 2021, 18277, 10149, 26405, 6085, 22341, 14213, 30469, 2009, 18265, 10137, 26393, 2033, 18289, 10161, 26417, 6097, 22353, 14225, 30481, 1017, 17273, 1271, 1655, 17527, 1463, 1847, 17719, 9399, 9783, 25655, 1743, 17999, 1767, 18023, 5831, 22087, 1755, 18011, 1779, 18035, 5843, 22099, 1525, 1909, 17781, 1247, 1631, 17503, 5335, 5719, 21591, 1501, 1885, 17757, 5589, 5973, 21845, 509, 893, 16765, 4597, 4981, 20853, 1439, 1823, 17695, 5527, 5911, 21783, 4573, 4957, 20829, 9629, 10013, 25885, 9653, 10037, 25909, 13717, 14101, 29973, 5105, 21361, 5081, 21337, 8637, 9021, 24893, 1947, 18203, 9883, 26139, 1971, 18227, 9907, 26163, 6035, 22291, 13971, 30227, 1005, 17261, 1278, 1662, 17534, 1470, 1854, 17726, 9406, 9790, 25662, 5366, 5750, 21622, 5558, 5942, 21814, 13494, 13878, 29750, 4350, 4734, 20606, 4542, 4926, 20798, 12478, 12862, 28734, 751, 17007, 763, 17019, 9957, 26213, 9969, 26225, 1774, 18030, 5862, 22118, 4846, 21102, 8941, 25197, 8953, 25209, 1959, 18215, 9895, 26151, 1786, 18042, 5874, 22130, 4858, 21114, 943, 17199, 8879, 25135, 1966, 18222, 9902, 26158, 6054, 22310, 13990, 30246, 1978, 18234, 9914, 26170, 6066, 22322, 14002, 30258, 5038, 21294, 12974, 29230, 5050, 21306, 12986, 29242, 9461, 9845, 25717, 4839, 21095, 4815, 21071, 1532, 1916, 17788, 9660, 10044, 25916, 5620, 6004, 21876, 13748, 14132, 30004, 4604, 4988, 20860, 12732, 13116, 28988, 8445, 8829, 24701, 1935, 18191, 9871, 26127, 6023, 22279, 13959, 30215, 2028, 18284, 6116, 22372, 2040, 18296, 6128, 22384, 5100, 21356, 5112, 21368, 9964, 26220, 14052, 30308, 9976, 26232, 14064, 30320, 13036, 29292, 13048, 29304, 9468, 9852, 25724, 13556, 13940, 29812, 12540, 12924, 28796, 5031, 21287, 12967, 29223, 5007, 21263, 12943, 29199, 10156, 26412, 14244, 30500, 10168, 26424, 14256, 30512, 13228, 29484, 13240, 29496, 955, 17211, 8891, 25147, 4851, 21107, 5043, 21299, 12979, 29235, 4827, 21083, 5019, 21275, 12955, 29211, 9133, 25389, 9145, 25401, 9945, 26201, 14033, 30289, 13041, 29297, 13017, 29273, 12725, 13109, 28981, 12701, 13085, 28957, 13233, 29489, 13209, 29465, 9437, 9821, 25693, 13525, 13909, 29781, 5093, 21349, 5069, 21325, 9933, 26189, 14021, 30277, 13029, 29285, 13005, 29261, 12533, 12917, 28789, 12509, 12893, 28765, 13221, 29477, 13197, 29453, 4535, 4919, 20791, 9375, 9759, 25631, 13463, 13847, 29719, 4343, 4727, 20599, 12471, 12855, 28727]

def q0 : List ℕ := [68, 69, 70, 86, 87, 88, 366, 367, 368, 44, 45, 46, 47, 48, 49, 50, 51, 52, 71, 72, 73, 89, 90, 91, 369, 370, 371]
def q1 : List ℕ := [125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142]
def q2 : List ℕ := [74, 75, 76, 335, 336, 337, 65, 66, 67, 208, 209, 210, 77, 78, 79, 338, 339, 340]
def q3 : List ℕ := [74, 75, 76, 95, 96, 97, 65, 66, 67, 98, 99, 100, 77, 78, 79, 101, 102, 103]
def q4 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 372, 373, 374, 363, 364, 365, 375, 376, 377]
def q5 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
def q6 : List ℕ := [215, 216, 217, 268, 269, 270, 221, 222, 223, 271, 272, 273]
def q7 : List ℕ := [215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226]
def q8 : List ℕ := [80, 81, 82, 233, 234, 235, 92, 93, 94, 356, 357, 358]
def q9 : List ℕ := [80, 81, 82, 233, 234, 235, 83, 84, 85, 353, 354, 355]
def q10 : List ℕ := [80, 81, 82, 108, 109, 110, 92, 93, 94, 328, 329, 330]
def q11 : List ℕ := [80, 81, 82, 108, 109, 110, 83, 84, 85, 325, 326, 327]
def q12 : List ℕ := [143, 144, 145, 146, 147, 148, 149, 150, 151]
def q13 : List ℕ := [86, 87, 88, 47, 48, 49, 89, 90, 91]
def q14 : List ℕ := [74, 75, 76, 65, 66, 67, 77, 78, 79]
def q15 : List ℕ := [68, 69, 70, 44, 45, 46, 71, 72, 73]
def q16 : List ℕ := [44, 45, 46, 47, 48, 49, 50, 51, 52]
def q17 : List ℕ := [227, 228, 229, 274, 275, 276]
def q18 : List ℕ := [227, 228, 229, 230, 231, 232]
def q19 : List ℕ := [215, 216, 217, 221, 222, 223]
def q20 : List ℕ := [128, 129, 130, 137, 138, 139]
def q21 : List ℕ := [125, 126, 127, 134, 135, 136]
def q22 : List ℕ := [80, 81, 82, 233, 234, 235]
def q23 : List ℕ := [80, 81, 82, 108, 109, 110]
def q24 : List ℕ := [65, 66, 67, 208, 209, 210]
def q25 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8]
def q26 : List ℕ := [65, 66, 67, 98, 99, 100]
def q27 : List ℕ := [80, 81, 82, 92, 93, 94]
def q28 : List ℕ := [80, 81, 82, 83, 84, 85]
def q29 : List ℕ := [3, 4, 5, 363, 364, 365]
def q30 : List ℕ := [0, 1, 2, 372, 373, 374]
def SI : List (List ℕ) := [q5, q4, q0, q5, q4, q0, [152, 153, 180, 181, 182, 183, 213, 214, 281, 282, 283, 284, 154, 155, 297, 298, 299, 300, 307, 308, 309, 310, 311, 312], [152, 153, 180, 181, 182, 183, 211, 212, 277, 278, 279, 280, 154, 155, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306], [53, 54, 236, 237, 238, 239, 55, 56, 170, 171, 172, 173, 57, 58, 240, 241, 242, 243, 59, 60, 111, 112, 113, 114, 61, 62, 115, 116, 117, 118, 63, 64, 119, 120, 121, 122], q10, q11, q3, q10, q11, q3, [123, 124, 313, 314, 343, 344, 361, 362, 42, 43, 315, 316, 106, 107, 333, 334], [123, 124, 313, 314, 341, 342, 359, 360, 42, 43, 315, 316, 104, 105, 331, 332], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], q17, q6, [254, 255, 266, 267], [248, 249, 260, 261, 250, 251, 262, 263], [143, 144, 145], q21, [178, 179], [174, 175, 176, 177], [227, 228, 229], q19, [254, 255], [248, 249, 250, 251], q22, q24, [42, 43, 168, 169], [34, 35, 158, 159], [0, 1, 2], [44, 45, 46], [154, 155], [61, 62], [80, 81, 82], [65, 66, 67], [42, 43], [34, 35], q25, q16, [0, 1, 2, 9, 10, 11], q30, q15, [0, 1, 2, 9, 10, 11], q30, q15, [152, 153, 213, 214, 154, 155, 307, 308], [152, 153, 211, 212, 154, 155, 301, 302], [53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64], q17, q6, [143, 144, 145], q21, [227, 228, 229], q19, q22, q24, [0, 1, 2], [44, 45, 46], [80, 81, 82], [65, 66, 67], [0, 1, 2, 9, 10, 11], q30, q15, q8, q9, q2, q27, q28, q14, q8, q9, q2, q27, q28, q14, q5, q4, q0, [3, 4, 5, 12, 13, 14], q29, q13, q8, q9, q2, q27, q28, q14, q10, q11, q3, [42, 43, 168, 169, 106, 107, 323, 324], [42, 43, 168, 169, 104, 105, 321, 322], [30, 31, 317, 318, 34, 35, 158, 159, 38, 39, 319, 320], [154, 155, 307, 308], [154, 155, 301, 302], [59, 60, 61, 62, 63, 64], [42, 43, 106, 107], [42, 43, 104, 105], [30, 31, 34, 35, 38, 39], [3, 4, 5], [47, 48, 49], q23, q26, [154, 155, 297, 298, 299, 300, 307, 308, 309, 310, 311, 312], [154, 155, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306], [59, 60, 111, 112, 113, 114, 61, 62, 115, 116, 117, 118, 63, 64, 119, 120, 121, 122], q22, q24, [123, 124, 166, 167, 42, 43, 168, 169], [22, 23, 156, 157, 34, 35, 158, 159], [0, 1, 2], [44, 45, 46], [152, 153, 154, 155], [55, 56, 61, 62], [80, 81, 82], [65, 66, 67], [123, 124, 42, 43], [22, 23, 34, 35], q12, q1, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], q12, q1, q25, q16, [164, 165], [160, 161, 162, 163], [152, 153], [55, 56], [], [], [], [], [], [], [164, 165, 200, 201, 202, 203], [160, 161, 184, 185, 186, 187, 162, 163, 188, 189, 190, 191], [152, 153, 180, 181, 182, 183], [55, 56, 170, 171, 172, 173], [143, 144, 145], q21, [164, 165, 178, 179], [160, 161, 162, 163, 174, 175, 176, 177], [], [], [], [], [], [], q12, q1, [164, 165, 200, 201, 202, 203, 178, 179, 204, 205, 206, 207], [160, 161, 184, 185, 186, 187, 162, 163, 188, 189, 190, 191, 174, 175, 192, 193, 194, 195, 176, 177, 196, 197, 198, 199], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [152, 153, 213, 214], [152, 153, 211, 212], [53, 54, 55, 56, 57, 58], [146, 147, 148], q20, q18, q7, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [152, 153, 180, 181, 182, 183, 213, 214, 281, 282, 283, 284], [152, 153, 180, 181, 182, 183, 211, 212, 277, 278, 279, 280], [53, 54, 236, 237, 238, 239, 55, 56, 170, 171, 172, 173, 57, 58, 240, 241, 242, 243], q17, q6, [252, 253, 264, 265, 254, 255, 266, 267], [244, 245, 256, 257, 246, 247, 258, 259, 248, 249, 260, 261, 250, 251, 262, 263], [227, 228, 229], q19, [252, 253, 254, 255], [244, 245, 246, 247, 248, 249, 250, 251], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [146, 147, 148], q20, [200, 201, 204, 205], [184, 185, 188, 189, 192, 193, 196, 197], q18, q7, [252, 253, 293, 294, 254, 255, 295, 296], [244, 245, 285, 286, 246, 247, 287, 288, 248, 249, 289, 290, 250, 251, 291, 292], [], [], [], [], [], [], [], [], [], [], [], [], q25, q16, [152, 153, 180, 181, 182, 183, 154, 155, 297, 298, 299, 300], [55, 56, 170, 171, 172, 173, 61, 62, 115, 116, 117, 118], [3, 4, 5], [47, 48, 49], [3, 4, 5], [47, 48, 49], [180, 181, 297, 298], [170, 171, 115, 116], q23, q26, q23, q26, [123, 124, 313, 314, 42, 43, 315, 316], [22, 23, 24, 25, 34, 35, 36, 37], [178, 179, 204, 205, 206, 207], [174, 175, 192, 193, 194, 195, 176, 177, 196, 197, 198, 199], [154, 155, 297, 298, 299, 300], [61, 62, 115, 116, 117, 118], [123, 124, 166, 167], [22, 23, 156, 157], [123, 124], [22, 23], [180, 181], [170, 171], [123, 124, 313, 314], [22, 23, 24, 25], [297, 298, 309, 310], [297, 298, 303, 304], [111, 112, 115, 116, 119, 120], [42, 43, 315, 316, 106, 107, 333, 334], [42, 43, 315, 316, 104, 105, 331, 332], [30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], [297, 298], [115, 116], [42, 43, 315, 316], [34, 35, 36, 37], [123, 124, 166, 167, 343, 344, 351, 352], [123, 124, 166, 167, 341, 342, 349, 350], [18, 19, 345, 346, 22, 23, 156, 157, 26, 27, 347, 348], [123, 124, 343, 344], [123, 124, 341, 342], [18, 19, 22, 23, 26, 27], [146, 147, 148], q20, q18, q7, [252, 253, 264, 265], [244, 245, 256, 257, 246, 247, 258, 259], [252, 253], [244, 245, 246, 247], [200, 201], [184, 185, 188, 189], [252, 253, 293, 294], [244, 245, 285, 286, 246, 247, 287, 288], [180, 181, 281, 282], [180, 181, 277, 278], [236, 237, 170, 171, 240, 241], [123, 124, 313, 314, 343, 344, 361, 362], [123, 124, 313, 314, 341, 342, 359, 360], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [204, 205], [192, 193, 196, 197], [254, 255, 295, 296], [248, 249, 289, 290, 250, 251, 291, 292], [3, 4, 5, 12, 13, 14], q29, q13, [123, 124, 166, 167, 343, 344, 351, 352, 42, 43, 168, 169, 106, 107, 323, 324], [123, 124, 166, 167, 341, 342, 349, 350, 42, 43, 168, 169, 104, 105, 321, 322], [18, 19, 345, 346, 22, 23, 156, 157, 26, 27, 347, 348, 30, 31, 317, 318, 34, 35, 158, 159, 38, 39, 319, 320], [123, 124, 343, 344, 42, 43, 106, 107], [123, 124, 341, 342, 42, 43, 104, 105], [18, 19, 22, 23, 26, 27, 30, 31, 34, 35, 38, 39], [3, 4, 5, 12, 13, 14], q29, q13, [180, 181, 281, 282, 297, 298, 309, 310], [180, 181, 277, 278, 297, 298, 303, 304], [236, 237, 170, 171, 240, 241, 111, 112, 115, 116, 119, 120]]

def Rg (j : ℕ) : ℕ := Rl.getD j 0

theorem hrm : rowMasks = RM := by decide +kernel

def succ' (s : ℕ) : List ℕ :=
  RM.filterMap fun r => if (s &&& r) = 0 ∧ (s ||| r) % 16 = 15 then some ((s ||| r) / 16) else none

theorem hsucc (s : ℕ) : successors s = succ' s := by
  unfold successors succ'
  rw [hrm]

theorem F3 : (List.range 378).all (fun j => decide (succ' (Rg j) = (SI.getD j []).map Rg)) = true := by
  decide +kernel

theorem F4 : (List.range 378).all (fun j => (SI.getD j []).all (fun i => decide (i < 378))) = true := by
  decide +kernel

theorem hSI : SI.length = 378 := by decide +kernel

theorem F3' (j : ℕ) (hj : j < 378) : successors (Rg j) = (SI.getD j []).map Rg := by
  rw [hsucc]
  exact of_decide_eq_true (List.all_eq_true.mp F3 j (List.mem_range.mpr hj))

theorem F4' (j : ℕ) (hj : j < 378) : ∀ i ∈ SI.getD j [], i < 378 := by
  have := List.all_eq_true.mp F4 j (List.mem_range.mpr hj)
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp this i hi)

theorem comp_step (k j : ℕ) (hj : j < 378) :
    completions (k + 1) (Rg j) = ((SI.getD j []).map (fun i => completions k (Rg i))).sum := by
  show ((successors (Rg j)).map (completions k)).sum = _
  rw [F3' j hj, List.map_map]
  rfl

theorem getD_map' (l : List (List ℕ)) (g : List ℕ → ℕ) (h0 : g [] = 0) (j : ℕ) :
    (l.map g).getD j 0 = g (l.getD j []) := by
  induction l generalizing j with
  | nil => simp [h0]
  | cons a l ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

def Tab0 : List ℕ := (List.range 378).map (fun j => if Rg j = 255 then 1 else 0)

def stepL (T : List ℕ) : List ℕ :=
  SI.map (fun L => (L.map (fun i => T.getD i 0)).sum)

def Tab : ℕ → List ℕ
  | 0 => Tab0
  | k + 1 => stepL (Tab k)

theorem comp_tab (k : ℕ) : ∀ j, j < 378 → completions k (Rg j) = (Tab k).getD j 0 := by
  induction k with
  | zero =>
    intro j hj
    simp only [Tab, Tab0, completions]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    simp
  | succ k ih =>
    intro j hj
    rw [comp_step k j hj]
    simp only [Tab, stepL]
    rw [getD_map' _ _ (by simp)]
    rw [List.map_congr_left (fun i hi => ih i (F4' j hj i hi))]

def L0 : List ℕ := 1 :: List.replicate 377 0

def L1 : List ℕ := (List.range 378).map (fun j => (254629497041810760783555711051172270131433572044205114666414027973778685136213984275333147 >>> j) &&& 1)

def L2 : List ℕ := (List.range 378).map (fun j => (33401255657718012566501472916854898414242671142711784077497476466299377053110731407003452754182172692885071421562591957763829453019519304772254691748685703518427433868473653285370034703405412736575810448806439833900881174052845634722313323439952994543599594621680314217671715478314538973734911901954367249546426226659263667327720551594215716 >>> (3 * j)) &&& 7)

def L3 : List ℕ := (List.range 378).map (fun j => (10372219308617118315719604689156326399432257176350773490908973740225090183284516423942546101992069619181884560191585709011329173284239633275644037424793151379846786039783351856808137711080274052524841324070945442460192461973112184985718575121532611675348869998100421079749336627056685334349505642819280451134456949099711737408391523875283031849392231498925670912678739684980043734750281961624406982215833900885976126909226976870599034905022649748281905026108099087248958891938681577422843273213211293219291661409929811209447655108266881261074046982495290210175560006488030163229260161708241808790839637430240955571252630080363294855832038025625207800667486107718456449054822635068269 >>> (6 * j)) &&& 63)

def L4 : List ℕ := (List.range 378).map (fun j => (413021334744162729855570814241131228531864026226984164077153149587531178522842994161631498053134855783044041420034327314793061960918154112707036172359289541575442340412165326247354129167477524305585925091967129744855074162353446295547775854577209779685775921139080266517052727904323617005521747068074504446552019961099260060850079789238126099654424811574294436407677122582854661559543836759581364685063293374648924905673456044776310556058600225533305764030590395750120263383938249300898605267946508040486168536659840055155750935196185317809717957131301685727170618781217908430219439331395910899974877870329543193618441457298095179474866033810958421351445349712951025962944116153603059811554882148976399236068168889722582501968578892146820372960453297602624578439956279306965077402023520291382969747753773542901477680438291662088063418723176834421019535713906112653626949142428827482610731179948222485944657445760407778530317111978819493046597112812048497772356187963163043555957515438609699829440907316591116706946536937525955891631994268613260615468180807103719691576204788853099012299684238150163517563239935150044214462449301322195520 >>> (10 * j)) &&& 1023)

def L5 : List ℕ := (List.range 378).map (fun j => (126373672932178108656878409586814850550560150048487386108369241866923645375959315566497733386943186643008622392062255429536693997487239477291751941939685328560440098123373488204480243397598056111676545804099531532506314316952691439775036642998902591560879071428039255446392279443928268660060204164428751279325264198878663189944328491208322245757516449245602687659694982963403341338493447884742397319345222771411500387231428770348826766288081279083269103953046009486550518986630823033836735637188213024630620729168098846117711295962950731905341701131301152128845008420386199680920541516429811550130004549852437597405297232987530696254938922021299961832704892845374286069412378718960370966477624232004227756419961506847578376175670710488585111384268124639215457744156606286744519535605020058129628712107315823677623607262847120337852427190607125455007811570713001133027795207744082692268294700500835198018220447043736159294062713040876025480944821766246682015396119359512788629768206619134803759018374793232140993660275382059693457424789311517047788969104052384552237796846531392729561260490293795793687139006136422522265735038210638198712407998097136834001041304242824046369690120483697331393952607117739637667635914563488302378859547944068052238024235332147148226266618949537976609415845700690593281469806437143880957413421104942969426555844915606221354658521710981538037459606146429016186891070158785729226568465658708990963698111885119401667131934926848541359856649570204153445 >>> (13 * j)) &&& 8191)

def L6 : List ℕ := (List.range 378).map (fun j => (40543099979952054724106116586759203301560898438447784808052153954505974322746422224686662645615545727544794347309878692684039343827403291539887584463789369554497144009632619101151929322097676213274032942776456804680892387385975304421379576387009786531440186723553611876237840540309182932993352980047476165142015890486803467625610103911750475918427424907288854793012596261427797275940660459163550889185593506644371216863549272080251976459440151023990829203009269277351684998567571769690087198601653025268168199590393375981704919482523522344147365803911822671533725629149890242958895664052453262512438785252711044850221331112475744903280224765684537954421360044059376376746200583758790579307815174165026337727890106319792333727087422725999812495848218974990460298428998588022088962861672958579657799180227188945089197689927500919791750192152585427971659841148804684855517907649779158535677183552569463672629321032966144662486786058276783496671757258236335391326372967321621774754034193215395072560299694096908858711901636837889993423714202045082344401598365019774252643111576980586656061133061875137766528210769633757750591149018491534052868375186789545054295074569721432387311131607218101001051129969826836652069280655550205042285550959744895559144192608337279447531916850262175345001842477094039304978024049603569962996636154707885230800528308725540086850821604325062866020886911181634401070494828853953130555997623583613248863718706872655912156926337006005211111108593023365744504997903011438026550285049285400827902603099418801557488200642843124886043713969641284579820069502318814558075363841492205107393456491558105200032893174674189636994206147090199607884161190413849646499309768861761791294740387383691806111700098635197480883383475337602693865266369450403864876630326261398152827332970387128309571052430411354225 >>> (16 * j)) &&& 65535)

def L7 : List ℕ := L6.map (fun x => 10 * x)

theorem e0 : Tab 0 = L0 := by decide +kernel
theorem e1 : Tab 1 = L1 := by
  show stepL (Tab 0) = L1
  rw [e0]
  decide +kernel
theorem e2 : Tab 2 = L2 := by
  show stepL (Tab 1) = L2
  rw [e1]
  decide +kernel
theorem e3 : Tab 3 = L3 := by
  show stepL (Tab 2) = L3
  rw [e2]
  decide +kernel
theorem e4 : Tab 4 = L4 := by
  show stepL (Tab 3) = L4
  rw [e3]
  decide +kernel
theorem e5 : Tab 5 = L5 := by
  show stepL (Tab 4) = L5
  rw [e4]
  decide +kernel
theorem e6 : Tab 6 = L6 := by
  show stepL (Tab 5) = L6
  rw [e5]
  decide +kernel
theorem e7 : Tab 7 = L7 := by
  show stepL (Tab 6) = L7
  rw [e6]
  decide +kernel

theorem st : (List.range 378).all
    (fun j => decide (L7.getD j 0 = 10 * L6.getD j 0)) = true := by
  decide +kernel

theorem stab : ∀ k, 6 ≤ k → ∀ j, j < 378 →
    completions (k + 1) (Rg j) = 10 * completions k (Rg j) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro j hj
    rw [comp_tab 7 j hj, comp_tab 6 j hj, e7, e6]
    exact of_decide_eq_true (List.all_eq_true.mp st j (List.mem_range.mpr hj))
  | succ k hk ih =>
    intro j hj
    rw [comp_step (k + 1) j hj, comp_step k j hj]
    rw [List.map_congr_left (fun i hi => ih i (F4' j hj i hi))]
    rw [List.sum_map_mul_left]

theorem t0 : Rg 0 = 255 := by decide +kernel
theorem v1 : completions 2 255 = 4 := by
  have := comp_tab 2 0 (by norm_num); rw [t0, e2] at this; rw [this]; decide +kernel
theorem v2 : completions 3 255 = 45 := by
  have := comp_tab 3 0 (by norm_num); rw [t0, e3] at this; rw [this]; decide +kernel
theorem v3 : completions 4 255 = 576 := by
  have := comp_tab 4 0 (by norm_num); rw [t0, e4] at this; rw [this]; decide +kernel
theorem v4 : completions 5 255 = 5733 := by
  have := comp_tab 5 0 (by norm_num); rw [t0, e5] at this; rw [this]; decide +kernel
theorem v5 : completions 6 255 = 53361 := by
  have := comp_tab 6 0 (by norm_num); rw [t0, e6] at this; rw [this]; decide +kernel
theorem a_eq (k : ℕ) : a k = completions (k + 1) 255 := rfl

theorem aform (n : ℕ) (hn : 4 < n) : a n = 53361 * 10 ^ (n - 5) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [a_eq, v5]
    norm_num
  | succ n hn ih =>
    have e : completions (n + 1 + 1) 255 = 10 * completions (n + 1) 255 := by
      have h := stab (n + 1) (by omega) 0 (by norm_num)
      rw [t0] at h
      exact h
    rw [a_eq, e, ← a_eq, ih, show n + 1 - 5 = (n - 5) + 1 by omega, pow_succ]; ring

open PowerSeries in
theorem gf_gen (b : ℕ → ℕ) (h1 : b 1 = 4) (h2 : b 2 = 45) (h3 : b 3 = 576) (h4 : b 4 = 5733)
    (hb : ∀ n, 4 < n → b n = 53361 * 10 ^ (n - 5)) :
    (mk (fun n => if n = 0 then (0 : ℤ) else (b n : ℤ)) * (1 - 10 * X) =
      X * (4 + 5 * X + 126 * X ^ 2 - 27 * X ^ 3 - 3969 * X ^ 4)) := by
  have hL : (mk (fun n => if n = 0 then (0 : ℤ) else (b n : ℤ)) * (1 - 10 * X) : ℤ⟦X⟧) =
      mk (fun n => if n = 0 then (0 : ℤ) else (b n : ℤ)) -
        C (10:ℤ) * (X ^ 1 * mk (fun n => if n = 0 then (0 : ℤ) else (b n : ℤ))) := by
    simp only [map_ofNat]; ring
  have hR : (X * (4 + 5 * X + 126 * X ^ 2 - 27 * X ^ 3 - 3969 * X ^ 4) : ℤ⟦X⟧) =
      C (4:ℤ) * X ^ 1 + C (5:ℤ) * X ^ 2 + C (126:ℤ) * X ^ 3 - C (27:ℤ) * X ^ 4 - C (3969:ℤ) * X ^ 5 := by
    simp only [map_ofNat]; ring
  rw [hL, hR]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mk, coeff_X_pow_mul', coeff_X_pow]
  have h5 := hb 5 (by norm_num)
  norm_num at h5
  rcases Nat.lt_or_ge n 7 with h | h
  · interval_cases n <;> simp [h1, h2, h3, h4, h5, hb 6 (by norm_num)]
  · have e1 := hb n (by omega)
    have e2 := hb (n - 1) (by omega)
    have e3 : 53361 * 10 ^ (n - 5) = 10 * (53361 * 10 ^ (n - 1 - 5)) := by
      rw [show n - 5 = (n - 1 - 5) + 1 by omega, pow_succ]; ring
    simp [show n ≠ 0 by omega, show 1 ≤ n by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
      show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n - 1 ≠ 0 by omega]
    have : (b n : ℤ) = 10 * (b (n - 1) : ℤ) := by
      rw [e1, e2]; push_cast; exact_mod_cast e3
    linarith

theorem gf : (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * (1 - 10 * PowerSeries.X) =
      PowerSeries.X * (4 + 5 * PowerSeries.X + 126 * PowerSeries.X ^ 2 - 27 * PowerSeries.X ^ 3 - 3969 * PowerSeries.X ^ 4)) :=
  gf_gen a (by rw [a_eq]; exact v1) (by rw [a_eq]; exact v2) (by rw [a_eq]; exact v3)
    (by rw [a_eq]; exact v4) aform


end OMA.Q_oeis_a264123_c2

namespace OMA.P_oeis_a264123_c2
open OMA.S_oeis_a264123_c2 Finset

/-! Generic bit facts for sliding-window masks -/

lemma land_eq_zero_iff (a b : ℕ) : a &&& b = 0 ↔ ∀ x, ¬ (a.testBit x = true ∧ b.testBit x = true) := by
  constructor
  · intro h x hx
    have := congrArg (fun y => y.testBit x) h
    simp [Nat.testBit_land, hx.1, hx.2] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro x
    rw [Nat.testBit_land, Nat.zero_testBit]
    cases ha : a.testBit x <;> cases hb : b.testBit x <;> simp_all

lemma mod16_eq_15_iff (a : ℕ) : a % 16 = 15 ↔ ∀ x, x < 4 → a.testBit x = true := by
  have h15 : (15 : ℕ) = 2 ^ 4 - 1 := rfl
  have h16 : (16 : ℕ) = 2 ^ 4 := rfl
  constructor
  · intro h x hx
    have := congrArg (fun y => y.testBit x) h
    simp only [h16, Nat.testBit_mod_two_pow, h15, Nat.testBit_two_pow_sub_one] at this
    simpa [hx] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro x
    rw [h16, Nat.testBit_mod_two_pow, h15, Nat.testBit_two_pow_sub_one]
    by_cases hx : x < 4
    · simp [hx, h x hx]
    · simp [hx]

lemma div16_testBit (a y : ℕ) : (a / 16).testBit y = a.testBit (y + 4) := by
  rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_div_two_pow]

lemma eq_255_iff (s : ℕ) : s = 255 ↔ ∀ x, s.testBit x = true ↔ x < 8 := by
  have h : (255 : ℕ) = 2 ^ 8 - 1 := rfl
  constructor
  · rintro rfl x
    rw [h, Nat.testBit_two_pow_sub_one]
    simp
  · intro hs
    apply Nat.eq_of_testBit_eq
    intro x
    rw [h, Nat.testBit_two_pow_sub_one]
    by_cases hx : x < 8
    · simp [hx, (hs x).2 hx]
    · have : s.testBit x = false := by
        cases hb : s.testBit x
        · rfl
        · exact absurd ((hs x).1 hb) hx
      simp [hx, this]

/-! The row assignments of the parent automaton, as tuples -/

def rowTuples : List (List ℕ) :=
  (destinations 0).flatMap fun p => (destinations 1).flatMap fun q =>
    (destinations 2).flatMap fun r =>
      ((destinations 3).filter fun t => decide [p, q, r, t].Nodup).map fun t => [p, q, r, t]

def maskL (e : List ℕ) : ℕ := (e.map (2 ^ ·)).sum

lemma rowMasks_eq : rowMasks = rowTuples.map maskL := by decide +kernel

abbrev K : ℕ := rowTuples.length

def tup (j : Fin K) : List ℕ := rowTuples.get j

def rs (j : Fin K) (c : Fin 4) : ℕ := (tup j).getD c 0

def mk (j : Fin K) : ℕ := maskL (tup j)

lemma rowTuples_nodup : rowTuples.Nodup := by decide +kernel

/-- The finite check on the row assignments. -/
lemma fin_check : ∀ j : Fin K, (tup j).length = 4 ∧
    (∀ c c' : Fin 4, rs j c = rs j c' → c = c') ∧
    (∀ x, x < 20 → (mk j).testBit x = decide (∃ c : Fin 4, rs j c = x)) ∧
    mk j < 2 ^ 20 ∧ (∀ c : Fin 4, rs j c < 20) ∧ (∀ c : Fin 4, rs j c ∈ destinations (c : ℕ)) := by
  decide +kernel

lemma fc_bit (j : Fin K) : ∀ x, x < 20 → (mk j).testBit x = decide (∃ c : Fin 4, rs j c = x) :=
  (fin_check j).2.2.1

lemma fc_lt (j : Fin K) : mk j < 2 ^ 20 := ((fin_check j).2.2.2).1

lemma fc_rs_lt (j : Fin K) : ∀ c : Fin 4, rs j c < 20 := (((fin_check j).2.2.2).2).1

lemma fc_dest (j : Fin K) : ∀ c : Fin 4, rs j c ∈ destinations (c : ℕ) :=
  (((fin_check j).2.2.2).2).2

lemma rs_inj (j : Fin K) {c c' : Fin 4} (h : rs j c = rs j c') : c = c' := (fin_check j).2.1 c c' h

lemma mk_bit (j : Fin K) (x : ℕ) : (mk j).testBit x = true ↔ ∃ c : Fin 4, rs j c = x := by
  by_cases hx : x < 20
  · rw [fc_bit j x hx]
    simp
  · have h1 : (mk j).testBit x = false := Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le (fc_lt j) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h1]
    simp only [Bool.false_eq_true, false_iff, not_exists]
    intro c hc
    have := fc_rs_lt j c
    omega

/-! Sliding-window semantics of `completions` -/

/-- Target slot (in the window frame of the first remaining row) of source cell `(i, c)`. -/
def pos {m : ℕ} (w : Fin m → Fin K) (i : Fin m) (c : Fin 4) : ℕ := 4 * (i : ℕ) + rs (w i) c

/-- Validity of the assignments `w` of the remaining `m` rows from window state `s`:
targets distinct, disjoint from the used slots of `s`, and together with them exactly the
first `m + 2` rows of slots. -/
def Valid (m s : ℕ) (w : Fin m → Fin K) : Prop :=
  (∀ i c i' c', pos w i c = pos w i' c' → i = i' ∧ c = c') ∧
  (∀ i c, s.testBit (pos w i c) = false) ∧
  (∀ x, (s.testBit x = true ∨ ∃ i c, pos w i c = x) ↔ x < 4 * m + 8)

def Cnd (s : ℕ) (e : Fin K) : Prop := s &&& mk e = 0 ∧ (s ||| mk e) % 16 = 15

instance (s : ℕ) (e : Fin K) : Decidable (Cnd s e) := by unfold Cnd; infer_instance

def nx (s : ℕ) (e : Fin K) : ℕ := (s ||| mk e) / 16

lemma pos_zero {m : ℕ} (e : Fin K) (w : Fin m → Fin K) (c : Fin 4) :
    pos (Fin.cons e w : Fin (m + 1) → Fin K) 0 c = rs e c := by
  simp [pos]

lemma pos_succ {m : ℕ} (e : Fin K) (w : Fin m → Fin K) (i : Fin m) (c : Fin 4) :
    pos (Fin.cons e w : Fin (m + 1) → Fin K) i.succ c = pos w i c + 4 := by
  simp only [pos, Fin.cons_succ, Fin.val_succ]
  ring

lemma nx_bit (s : ℕ) (e : Fin K) (y : ℕ) :
    (nx s e).testBit y = true ↔ s.testBit (y + 4) = true ∨ ∃ c, rs e c = y + 4 := by
  rw [nx, div16_testBit, Nat.testBit_lor, Bool.or_eq_true, mk_bit]

lemma step (m s : ℕ) (e : Fin K) (w : Fin m → Fin K) :
    Valid (m + 1) s (Fin.cons e w) ↔ Cnd s e ∧ Valid m (nx s e) w := by
  constructor
  · rintro ⟨V1, V2, V3⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [land_eq_zero_iff]
      rintro x ⟨hs, hm⟩
      obtain ⟨c, rfl⟩ := (mk_bit e x).1 hm
      have := V2 0 c
      rw [pos_zero] at this
      simp [this] at hs
    · rw [mod16_eq_15_iff]
      intro x hx
      rw [Nat.testBit_lor, Bool.or_eq_true, mk_bit]
      have := (V3 x).2 (by omega)
      rcases this with h | ⟨i, c, hi⟩
      · exact Or.inl h
      · refine Or.inr ⟨c, ?_⟩
        cases i using Fin.cases with
        | zero => rwa [pos_zero] at hi
        | succ i => rw [pos_succ] at hi; omega
    · intro i c i' c' h
      have := V1 i.succ c i'.succ c' (by rw [pos_succ, pos_succ, h])
      exact ⟨Fin.succ_injective _ this.1, this.2⟩
    · intro i c
      cases hb : (nx s e).testBit (pos w i c)
      · rfl
      · rcases (nx_bit s e _).1 hb with h | ⟨c', hc'⟩
        · have := V2 i.succ c
          rw [pos_succ] at this
          simp [this] at h
        · have := V1 0 c' i.succ c (by rw [pos_zero, pos_succ, hc'])
          exact absurd this.1 (Fin.succ_ne_zero i).symm
    · intro y
      have h := V3 (y + 4)
      rw [nx_bit]
      constructor
      · intro hy
        apply (show y + 4 < 4 * (m + 1) + 8 → y < 4 * m + 8 by omega)
        apply h.1
        rcases hy with (h1 | ⟨c, hc⟩) | ⟨i, c, hi⟩
        · exact Or.inl h1
        · exact Or.inr ⟨0, c, by rw [pos_zero, hc]⟩
        · exact Or.inr ⟨i.succ, c, by rw [pos_succ, hi]⟩
      · intro hy
        rcases h.2 (by omega) with h1 | ⟨i, c, hi⟩
        · exact Or.inl (Or.inl h1)
        · cases i using Fin.cases with
          | zero => rw [pos_zero] at hi; exact Or.inl (Or.inr ⟨c, hi⟩)
          | succ i => rw [pos_succ] at hi; exact Or.inr ⟨i, c, by omega⟩
  · rintro ⟨⟨C1, C2⟩, V1, V2, V3⟩
    rw [land_eq_zero_iff] at C1
    rw [mod16_eq_15_iff] at C2
    refine ⟨?_, ?_, ?_⟩
    · intro i c i' c' h
      cases i using Fin.cases with
      | zero =>
        cases i' using Fin.cases with
        | zero =>
          rw [pos_zero, pos_zero] at h
          exact ⟨rfl, rs_inj e h⟩
        | succ i' =>
          rw [pos_zero, pos_succ] at h
          have := V2 i' c'
          have hb : (nx s e).testBit (pos w i' c') = true := (nx_bit s e _).2 (Or.inr ⟨c, h⟩)
          simp [this] at hb
      | succ i =>
        cases i' using Fin.cases with
        | zero =>
          rw [pos_zero, pos_succ] at h
          have := V2 i c
          have hb : (nx s e).testBit (pos w i c) = true := (nx_bit s e _).2 (Or.inr ⟨c', h.symm⟩)
          simp [this] at hb
        | succ i' =>
          rw [pos_succ, pos_succ] at h
          have := V1 i c i' c' (by omega)
          exact ⟨by rw [this.1], this.2⟩
    · intro i c
      cases i using Fin.cases with
      | zero =>
        rw [pos_zero]
        cases hb : s.testBit (rs e c)
        · rfl
        · exact absurd ⟨hb, (mk_bit e _).2 ⟨c, rfl⟩⟩ (C1 _)
      | succ i =>
        rw [pos_succ]
        cases hb : s.testBit (pos w i c + 4)
        · rfl
        · have := V2 i c
          have h2 : (nx s e).testBit (pos w i c) = true := (nx_bit s e _).2 (Or.inl hb)
          simp [this] at h2
    · intro x
      by_cases hx : x < 4
      · refine ⟨fun _ => by omega, fun _ => ?_⟩
        have := C2 x hx
        rw [Nat.testBit_lor, Bool.or_eq_true, mk_bit] at this
        rcases this with h | ⟨c, hc⟩
        · exact Or.inl h
        · exact Or.inr ⟨0, c, by rw [pos_zero, hc]⟩
      · obtain ⟨y, rfl⟩ : ∃ y, x = y + 4 := ⟨x - 4, by omega⟩
        have h := V3 y
        rw [nx_bit] at h
        constructor
        · intro hy
          have : y < 4 * m + 8 := by
            apply h.1
            rcases hy with h1 | ⟨i, c, hi⟩
            · exact Or.inl (Or.inl h1)
            · cases i using Fin.cases with
              | zero => rw [pos_zero] at hi; exact Or.inl (Or.inr ⟨c, hi⟩)
              | succ i => rw [pos_succ] at hi; exact Or.inr ⟨i, c, by omega⟩
          omega
        · intro hy
          rcases h.2 (by omega) with (h1 | ⟨c, hc⟩) | ⟨i, c, hi⟩
          · exact Or.inl h1
          · exact Or.inr ⟨0, c, by rw [pos_zero, hc]⟩
          · exact Or.inr ⟨i.succ, c, by rw [pos_succ, hi]⟩

lemma valid_zero (s : ℕ) (w : Fin 0 → Fin K) : Valid 0 s w ↔ s = 255 := by
  rw [eq_255_iff]
  constructor
  · rintro ⟨-, -, V3⟩ x
    have := V3 x
    simp only [Nat.mul_zero, Nat.zero_add, IsEmpty.exists_iff, or_false] at this
    exact this
  · intro h
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun x => ?_⟩
    simp only [Nat.mul_zero, Nat.zero_add, IsEmpty.exists_iff, or_false]
    exact h x

lemma sum_filterMap (L : List ℕ) (P : ℕ → Prop) [DecidablePred P] (h : ℕ → ℕ) (f : ℕ → ℕ) :
    ((L.filterMap fun x => if P x then some (h x) else none).map f).sum =
      (L.map fun x => if P x then f (h x) else 0).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : P x
    · simp [List.filterMap_cons, hx, ih]
    · simp [List.filterMap_cons, hx, ih]

lemma list_sum_fin (l : List (List ℕ)) (F : List ℕ → ℕ) :
    (l.map F).sum = ∑ j : Fin l.length, F (l.get j) := by
  rw [← List.sum_ofFn]
  congr 1
  conv_lhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn]
  rfl

lemma completions_succ (m s : ℕ) : completions (m + 1) s =
    ∑ j : Fin K, if Cnd s j then completions m (nx s j) else 0 := by
  have h1 : completions (m + 1) s = ((successors s).map (completions m)).sum := rfl
  have h2 := sum_filterMap rowMasks (fun r => s &&& r = 0 ∧ (s ||| r) % 16 = 15)
    (fun r => (s ||| r) / 16) (completions m)
  have h3 : successors s = rowMasks.filterMap fun r =>
      if s &&& r = 0 ∧ (s ||| r) % 16 = 15 then some ((s ||| r) / 16) else none := rfl
  rw [h1, h3, h2, rowMasks_eq, List.map_map, list_sum_fin]
  refine sum_congr rfl fun j _ => ?_
  simp only [Function.comp, Cnd, nx, mk, tup]
  exact if_congr Iff.rfl rfl rfl

open Classical in
lemma card_valid : ∀ (m s : ℕ), (univ.filter (Valid m s)).card = completions m s
  | 0, s => by
    rw [completions]
    by_cases hs : s = 255
    · rw [if_pos hs, card_eq_one]
      refine ⟨finZeroElim, ?_⟩
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ => (valid_zero s w).2 hs⟩
    · rw [if_neg hs, card_eq_zero, filter_eq_empty_iff]
      intro w _ hw
      exact hs ((valid_zero s w).1 hw)
  | m + 1, s => by
    rw [completions_succ, card_filter,
      ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (m + 1) => Fin K)
        (fun w => if Valid (m + 1) s w then 1 else 0), Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => ?_
    have hc : ∀ y : Fin m → Fin K,
        (Fin.consEquiv fun _ : Fin (m + 1) => Fin K) (e, y) = Fin.cons e y := fun y => rfl
    simp only [hc, step]
    by_cases he : Cnd s e
    · simp only [he, true_and, if_true]
      rw [← card_valid m (nx s e), card_filter]
    · simp [he]

/-! From permutations of the board to row assignments and back -/

lemma mem_dest (c t : ℕ) : t ∈ destinations c ↔
    t < 20 ∧ (((t / 4 : ℕ) : ℤ) - 2, ((t % 4 : ℕ) : ℤ) - (c : ℤ)) ∈ moves := by
  simp only [destinations, List.mem_filter, List.mem_range, decide_eq_true_eq, moves]

lemma tup_eq (j : Fin K) : tup j = (List.finRange 4).map (rs j) := by
  have h := (fin_check j).1
  apply List.ext_getElem (by simp [h])
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_finRange, rs]
  show _ = (tup j).getD k 0
  rw [List.getD_eq_getElem _ _ h1]

lemma rs_ext {j j' : Fin K} (h : ∀ c, rs j c = rs j' c) : j = j' := by
  have : tup j = tup j' := by rw [tup_eq, tup_eq]; exact List.map_congr_left fun c _ => h c
  exact rowTuples_nodup.injective_get this

lemma exists_row (f : Fin 4 → ℕ) (hf : Function.Injective f)
    (hd : ∀ c : Fin 4, f c ∈ destinations (c : ℕ)) : ∃ j : Fin K, ∀ c, rs j c = f c := by
  have hmem : [f 0, f 1, f 2, f 3] ∈ rowTuples := by
    simp only [rowTuples, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    refine ⟨f 0, hd 0, f 1, hd 1, f 2, hd 2, f 3, ⟨hd 3, ?_⟩, rfl⟩
    exact (List.nodup_ofFn.2 hf : (List.ofFn f).Nodup)
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 hmem
  refine ⟨j, fun c => ?_⟩
  have : rs j c = (tup j).getD c 0 := rfl
  rw [this, tup]
  erw [hj]
  fin_cases c <;> rfl

/-- The slot code of a board cell: row-major index offset by two virtual rows. -/
def code {n : ℕ} (y : Fin (n + 1) × Fin 4) : ℕ := 4 * (y.1 : ℕ) + 8 + y.2

lemma code_inj {n : ℕ} {y z : Fin (n + 1) × Fin 4} (h : code y = code z) : y = z := by
  unfold code at h
  have h1 := y.2.2; have h2 := z.2.2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

lemma bit255 (x : ℕ) : (255 : ℕ).testBit x = true ↔ x < 8 := (eq_255_iff 255).1 rfl x

/-- The slot, in the window of row `i`, of the target of source cell `(i, c)`. -/
def sl {n : ℕ} (σ : Equiv.Perm (Fin (n + 1) × Fin 4)) (i : Fin (n + 1)) (c : Fin 4) : ℕ :=
  code (σ (i, c)) - 4 * (i : ℕ)

lemma disp_slot {n : ℕ} (σ : Equiv.Perm (Fin (n + 1) × Fin 4)) (hσ : σ ∈ arrangements n)
    (i : Fin (n + 1)) (c : Fin 4) :
    4 * (i : ℕ) ≤ code (σ (i, c)) ∧ sl σ i c ∈ destinations (c : ℕ) := by
  have h := (mem_filter.1 hσ).2 (i, c)
  rw [mem_dest]
  unfold sl code
  simp only [moves, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
  have h1 := (σ (i, c)).2.2
  have h2 := c.2
  omega

lemma sl_inj {n : ℕ} (σ : Equiv.Perm (Fin (n + 1) × Fin 4)) (hσ : σ ∈ arrangements n)
    (i : Fin (n + 1)) : Function.Injective (sl σ i) := by
  intro c c' h
  have h1 := (disp_slot σ hσ i c).1
  have h2 := (disp_slot σ hσ i c').1
  unfold sl at h
  have := code_inj (show code (σ (i, c)) = code (σ (i, c')) by omega)
  exact (Prod.ext_iff.1 (σ.injective this)).2

lemma exists_w {n : ℕ} (σ : Equiv.Perm (Fin (n + 1) × Fin 4)) (hσ : σ ∈ arrangements n)
    (i : Fin (n + 1)) : ∃ j : Fin K, ∀ c, rs j c = sl σ i c :=
  exists_row (sl σ i) (sl_inj σ hσ i) fun c => (disp_slot σ hσ i c).2

/-- The row assignments of a permutation. -/
noncomputable def wOf {n : ℕ} (σ : Equiv.Perm (Fin (n + 1) × Fin 4)) (hσ : σ ∈ arrangements n) :
    Fin (n + 1) → Fin K := fun i => Classical.choose (exists_w σ hσ i)

lemma pos_wOf {n : ℕ} (σ : Equiv.Perm (Fin (n + 1) × Fin 4)) (hσ : σ ∈ arrangements n)
    (i : Fin (n + 1)) (c : Fin 4) : pos (wOf σ hσ) i c = code (σ (i, c)) := by
  unfold pos wOf
  rw [Classical.choose_spec (exists_w σ hσ i) c]
  have := (disp_slot σ hσ i c).1
  unfold sl
  omega

lemma valid_wOf {n : ℕ} (σ : Equiv.Perm (Fin (n + 1) × Fin 4)) (hσ : σ ∈ arrangements n) :
    Valid (n + 1) 255 (wOf σ hσ) := by
  refine ⟨fun i c i' c' h => ?_, fun i c => ?_, fun x => ?_⟩
  · rw [pos_wOf, pos_wOf] at h
    have := σ.injective (code_inj h)
    exact ⟨(Prod.ext_iff.1 this).1, (Prod.ext_iff.1 this).2⟩
  · rw [pos_wOf]
    cases hb : (255 : ℕ).testBit (code (σ (i, c)))
    · rfl
    · have := (bit255 _).1 hb
      unfold code at this
      omega
  · rw [bit255]
    constructor
    · rintro (h | ⟨i, c, rfl⟩)
      · omega
      · rw [pos_wOf]
        unfold code
        have h1 := (σ (i, c)).1.2
        have h2 := (σ (i, c)).2.2
        omega
    · intro hx
      by_cases h8 : x < 8
      · exact Or.inl h8
      · right
        let z : Fin (n + 1) × Fin 4 := (⟨x / 4 - 2, by omega⟩, ⟨x % 4, by omega⟩)
        refine ⟨(σ.symm z).1, (σ.symm z).2, ?_⟩
        rw [pos_wOf]
        simp only [Prod.mk.eta, Equiv.apply_symm_apply]
        show 4 * (x / 4 - 2) + 8 + x % 4 = x
        omega

lemma pos_ge {n : ℕ} {w : Fin (n + 1) → Fin K} (hw : Valid (n + 1) 255 w) (i c) :
    8 ≤ pos w i c ∧ pos w i c < 4 * (n + 1) + 8 := by
  have h1 := hw.2.1 i c
  have h2 := (hw.2.2 (pos w i c)).1 (Or.inr ⟨i, c, rfl⟩)
  refine ⟨?_, h2⟩
  by_contra h
  have := (bit255 (pos w i c)).2 (by omega)
  rw [h1] at this
  exact Bool.false_ne_true this

/-- The board map of valid row assignments. -/
def tg {n : ℕ} (w : Fin (n + 1) → Fin K) (hw : Valid (n + 1) 255 w) (y : Fin (n + 1) × Fin 4) :
    Fin (n + 1) × Fin 4 :=
  (⟨pos w y.1 y.2 / 4 - 2, by have := pos_ge hw y.1 y.2; omega⟩, ⟨pos w y.1 y.2 % 4, by omega⟩)

lemma code_tg {n : ℕ} (w : Fin (n + 1) → Fin K) (hw : Valid (n + 1) 255 w) (y) :
    code (tg w hw y) = pos w y.1 y.2 := by
  have := pos_ge hw y.1 y.2
  unfold code tg
  simp only
  omega

lemma tg_inj {n : ℕ} (w : Fin (n + 1) → Fin K) (hw : Valid (n + 1) 255 w) :
    Function.Injective (tg w hw) := by
  intro y z h
  have h1 := congrArg code h
  rw [code_tg, code_tg] at h1
  have := hw.1 y.1 y.2 z.1 z.2 h1
  exact Prod.ext this.1 this.2

noncomputable def permOf {n : ℕ} (w : Fin (n + 1) → Fin K) (hw : Valid (n + 1) 255 w) :
    Equiv.Perm (Fin (n + 1) × Fin 4) :=
  Equiv.ofBijective (tg w hw) (Finite.injective_iff_bijective.1 (tg_inj w hw))

lemma permOf_mem {n : ℕ} (w : Fin (n + 1) → Fin K) (hw : Valid (n + 1) 255 w) :
    permOf w hw ∈ arrangements n := by
  rw [arrangements, mem_filter]
  refine ⟨mem_univ _, fun y => ?_⟩
  have hd := fc_dest (w y.1) y.2
  rw [mem_dest] at hd
  have hr := fc_rs_lt (w y.1) y.2
  have hp := pos_ge hw y.1 y.2
  have e : pos w y.1 y.2 = 4 * (y.1 : ℕ) + rs (w y.1) y.2 := rfl
  show (((tg w hw y).1 : ℤ) - (y.1 : ℤ), ((tg w hw y).2 : ℤ) - (y.2 : ℤ)) ∈ moves
  simp only [tg]
  generalize rs (w y.1) y.2 = r at hd hr e
  rw [e]
  have h1 : (((4 * (y.1 : ℕ) + r) / 4 - 2 : ℕ) : ℤ) - (y.1 : ℤ) = ((r / 4 : ℕ) : ℤ) - 2 := by omega
  have h2 : (((4 * (y.1 : ℕ) + r) % 4 : ℕ) : ℤ) = ((r % 4 : ℕ) : ℤ) := by omega
  rw [h1, h2]
  exact hd.2

open Classical in
lemma card_arr (n : ℕ) : (arrangements n).card = a n := by
  rw [show a n = completions (n + 1) 255 from rfl, ← card_valid]
  apply Finset.card_bij (fun σ hσ => wOf σ hσ)
  · intro σ hσ
    rw [mem_filter]
    exact ⟨mem_univ _, valid_wOf σ hσ⟩
  · intro σ hσ σ' hσ' h
    apply Equiv.ext
    intro y
    apply code_inj
    rw [← pos_wOf σ hσ, ← pos_wOf σ' hσ']
    rw [h]
  · intro w hw
    have hv : Valid (n + 1) 255 w := (mem_filter.1 hw).2
    refine ⟨permOf w hv, permOf_mem w hv, ?_⟩
    funext i
    apply rs_ext
    intro c
    have h1 := Classical.choose_spec (exists_w (permOf w hv) (permOf_mem w hv) i) c
    show rs (wOf (permOf w hv) (permOf_mem w hv) i) c = rs (w i) c
    unfold wOf
    rw [h1]
    unfold sl
    have h2 : code ((permOf w hv) (i, c)) = pos w i c := code_tg w hv (i, c)
    rw [h2]
    unfold pos
    omega

end OMA.P_oeis_a264123_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a264123_c2.main :=
  ⟨OMA.P_oeis_a264123_c2.card_arr, OMA.Q_oeis_a264123_c2.gf, OMA.Q_oeis_a264123_c2.aform⟩
