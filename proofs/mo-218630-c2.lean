import OMAStatements.S_mo_218630_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_218630_c2

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem less_positive {a : K} (ha : 0 < a) : ∃ t, 0 < t ∧ t < a := by
  have ht : a / 2 * 2 = a := div_mul_cancel₀ _ (by norm_num)
  exact ⟨a/2,by linarith,by linarith⟩

private theorem antipodes (x y : K) :
    stable x y ↔ 0 ≤ x ∧ x < 1 ∧ y = x+1 := by
  constructor
  · rintro ⟨hx,hxy,hy,δ,hδ,hl⟩
    rcases lt_trichotomy (y-x) 1 with h | h | h
    · obtain ⟨t,ht,ht'⟩ := less_positive
        (lt_min hδ (lt_min (show 0 < 1-(y-x) by linarith) (show 0 < 2-y by linarith)))
      have ⟨htδ,hrest⟩ := lt_min_iff.mp ht'
      have ⟨hd,hv⟩ := lt_min_iff.mp hrest
      have hc := hl x (y+t) hx (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      have he : gap x y < gap x (y+t) := by
        unfold gap
        rw [min_eq_left (show y-x ≤ 2-(y-x) by linarith)]
        exact lt_min (by linarith) (by linarith)
      exact False.elim ((not_lt.mpr hc) he)
    · exact ⟨hx,by linarith,by linarith⟩
    · obtain ⟨t,ht,ht'⟩ := less_positive
        (lt_min hδ (show 0 < y-x-1 by linarith))
      have ⟨htδ,hd⟩ := lt_min_iff.mp ht'
      have hc := hl x (y-t) hx (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      have he : gap x y < gap x (y-t) := by
        unfold gap
        rw [min_eq_right (show 2-(y-x) ≤ y-x by linarith)]
        exact lt_min (by linarith) (by linarith)
      exact False.elim ((not_lt.mpr hc) he)
  · rintro ⟨hx,hx',rfl⟩
    refine ⟨hx,by linarith,by linarith,1,one_pos,?_⟩
    intro u v _ _ _ _ _ _ _
    unfold gap
    apply le_min <;> linarith [min_le_left (v-u) (2-(v-u)),min_le_right (v-u) (2-(v-u))]

theorem OMA.solution : type_of% @OMA.S_mo_218630_c2.main := by
  intro K _ _ _
  refine ⟨antipodes,?_⟩
  intro R F hF
  have h0 : stable (0:K) 1 := (antipodes _ _).mpr ⟨le_rfl,one_pos,by simp⟩
  refine ⟨F 0 1,?_,fun c hc => (hc 0 1 h0).symm⟩
  intro x y h
  obtain ⟨hx,hx',hy⟩ := (antipodes _ _).mp h
  symm
  apply hF _ _ _ _ h0 h
  intro t ht ht'
  rw [antipodes]
  exact ⟨by nlinarith,by nlinarith,by rw [hy]; ring⟩
