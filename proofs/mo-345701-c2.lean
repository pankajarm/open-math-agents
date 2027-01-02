import OMAStatements.S_mo_345701_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_345701_c2

theorem OMA.solution : type_of% @OMA.S_mo_345701_c2.main := by
  have pos (a x d : ℝ) (ha : a < x) (hd : x < d) : 0 < odds a d x :=
    div_pos (sub_pos.mpr ha) (sub_pos.mpr hd)
  have move (a d A D k x y : ℝ) (hx : a < x) (hd : x < d) (hD : y < D) (hk : 0 < k) :
      glue a d A D k x = y ↔ odds a d x = k * odds A D y := by
    have hp := sub_pos.mpr hd
    have hq := sub_pos.mpr hD
    have h := add_pos (sub_pos.mpr hx) (mul_pos hk hp)
    rw [glue, div_eq_iff h.ne', odds, odds, ← mul_div_assoc, div_eq_div_iff hp.ne' hq.ne']
    constructor <;> intro e <;> linear_combination e
  constructor
  · intro a b c d A B C D ab bc cd hAB hBC hCD
    have bd := bc.trans cd
    have ac := ab.trans bc
    have hb := pos a b d ab bd
    have hB := pos A B D hAB (hBC.trans hCD)
    have ad := sub_pos.mpr (ab.trans bd)
    have AD := sub_pos.mpr (hAB.trans (hBC.trans hCD))
    refine ⟨?_, ?_, ?_⟩
    · rw [shape, one_lt_div hb, odds, odds, div_lt_div_iff₀ (sub_pos.mpr bd) (sub_pos.mpr cd)]
      nlinarith [mul_pos (sub_pos.mpr bc) ad]
    · intro k hk
      refine ⟨?_, ?_, by ring, mul_pos (mul_pos hk ad) AD⟩
      · simp only [glue, sub_self, mul_zero, zero_add]
        field_simp
      · simp only [glue, sub_self, mul_zero, add_zero]
        field_simp
    · rw [shape, shape, div_eq_div_iff hb.ne' hB.ne']
      constructor
      · intro h
        let k := odds a d b / odds A D B
        have hk : 0 < k := div_pos hb hB
        refine ⟨k, ⟨hk, (move a d A D k b B ab bd (hBC.trans hCD) hk).2 ?_,
            (move a d A D k c C ac cd hCD hk).2 ?_⟩, ?_⟩
        · exact (div_mul_cancel₀ _ hB.ne').symm
        · dsimp only [k]
          rw [div_mul_eq_mul_div, eq_div_iff hB.ne']
          rw [mul_comm (odds a d b)]
          exact h
        · rintro l ⟨hl, hbl, _⟩
          exact (eq_div_iff hB.ne').2 ((move a d A D l b B ab bd (hBC.trans hCD) hl).1 hbl).symm
      · rintro ⟨k, ⟨hk, h1, h2⟩, _⟩
        rw [(move a d A D k b B ab bd (hBC.trans hCD) hk).1 h1,
          (move a d A D k c C ac cd hCD hk).1 h2]
        ring
  · intro r hr
    have hp : 0 < 1+r := by linarith
    let c := 2*r/(1+r)
    have hc : 1 < c := (lt_div_iff₀ hp).mpr (by linarith)
    have hd : c < 2 := (div_lt_iff₀ hp).mpr (by linarith)
    refine ⟨c, hc, hd, ?_⟩
    rw [shape, odds, odds, sub_zero, sub_zero, show (2:ℝ)-1 = 1 by norm_num,
      div_one, div_one, div_eq_iff (sub_pos.mpr hd).ne']
    dsimp [c]
    field_simp
    ring
