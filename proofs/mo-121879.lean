import OMAStatements.S_mo_121879
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_121879.lineM_aux {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (z : F) (hz : z ^ 2 + z + 1 = 0) (p : V × V) (h : OMA.S_mo_121879.line z p) :
    OMA.S_mo_121879.line z (OMA.S_mo_121879.M p) := by
  unfold OMA.S_mo_121879.line at *
  unfold OMA.S_mo_121879.M
  simp only
  rw [h]
  have hz' : -(z * z) = z + 1 := by linear_combination -hz
  rw [neg_neg, sub_neg_eq_add, smul_smul, ← neg_smul, hz', add_smul, one_smul, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_121879.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    simp only [OMA.S_mo_121879.M]
    ext <;> simp; ring
  · intro a b c d h1 h2 h3 h4 e1 e2 e3 e4
    subst h1
    subst h3
    have hc : c * (c + 1 - 2 * a) = 0 := by linear_combination e2
    rcases mul_eq_zero.mp hc with hc | hc
    · subst hc
      have : a * (a - 1) = 0 := by linear_combination e1
      rcases mul_eq_zero.mp this with ha | ha
      · left; refine ⟨ha, by simp, rfl, by simp [ha]⟩
      · right
        have : a = 1 := by linarith
        refine ⟨this, by simp, rfl, by simp [this]⟩
    · exfalso
      have hc' : c = 2 * a - 1 := by linarith
      subst hc'
      nlinarith [sq_nonneg (2 * a - 1)]
  · intro F V _ _ _ _ z hz
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨⟨(v, -(z • v)), rfl, ?_⟩, ⟨(0, v), ?_⟩, ?_, ?_, ?_⟩
    · intro h
      exact hv (Prod.ext_iff.mp h).1
    · intro h
      unfold OMA.S_mo_121879.line at h
      simp at h
      exact hv h
    · intro p q hp hq
      unfold OMA.S_mo_121879.line at *
      simp only [Prod.fst_add, Prod.snd_add, hp, hq, smul_add, neg_add]
    · intro r p hp
      unfold OMA.S_mo_121879.line at *
      simp only [Prod.smul_fst, Prod.smul_snd, hp, smul_neg, smul_comm r z]
    · intro T n p hp
      induction n with
      | zero =>
        unfold OMA.S_mo_121879.line at *
        simp [hp]
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact OMA.S_mo_121879.lineM_aux z hz _ ih
