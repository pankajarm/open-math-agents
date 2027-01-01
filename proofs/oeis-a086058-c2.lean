import OMAStatements.S_oeis_a086058_c2
import Mathlib.Init

open OMA.S_oeis_a086058_c2

private theorem bounds (d g l p h : Int) (hi : inputs d g l p h) :
    enclosure d (estimate d g l p h) := by
  unfold inputs at hi
  unfold enclosure estimate
  omega

private theorem attain (d v : Int) (hv : enclosure d v) :
    ∃ g l p h, inputs (11*d) g l p h ∧ estimate (11*d) g l p h = 11*v := by
  let x := v-1822825249678847028*d
  refine ⟨577215664901532860*(11*d)+x,693147180559945309*(11*d)+x,
    1144729885849400174*(11*d)+x,1288022524698077458*(11*d)-x,?_⟩
  unfold enclosure at hv
  unfold inputs estimate x
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a086058_c2.main := by
  constructor
  · intro d v _
    refine ⟨attain d v,?_⟩
    rintro ⟨g,l,p,h,hi,he⟩
    have hs := bounds _ _ _ _ _ hi
    rw [he] at hs
    unfold enclosure at hs ⊢
    omega
  · intro d g l p h hd hi
    have hb := bounds _ _ _ _ _ hi
    refine ⟨hb,?_,?_⟩
    · unfold enclosure at hb
      have hs : 0 < 100*d := by omega
      have hl : 18228252496788470 ≤ estimate d g l p h / (100*d) :=
        (Int.le_ediv_iff_mul_le hs).mpr (by omega)
      have hu : estimate d g l p h / (100*d) < 18228252496788471 :=
        (Int.ediv_lt_iff_lt_mul hs).mpr (by omega)
      omega
    · intro δ hl hu
      unfold enclosure at hb
      omega
