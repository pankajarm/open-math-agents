import OMAStatements.S_arxiv_2011_14851_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2011_14851_c2

private theorem nearby (U : Set Path) (op : uniformOpen U) (z : ℝ)
    (hz : ray z ∈ U) : ∃ r : ℝ, 0 < r ∧ ∀ y, |y-z| < r → ray y ∈ U := by
  obtain ⟨r,hr,b⟩ := op _ hz
  refine ⟨r,hr,?_⟩
  intro y hy
  apply b
  intro t ht h
  unfold ray
  rw [←mul_sub,abs_mul,abs_of_nonneg ht]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) h) hy

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_14851_c2.main := by
  intro C mono tail localB
  constructor
  · intro F closed a c ha ac rate
    obtain ⟨δ,pos,upper⟩ := tail a c ac
    by_cases h : a = 0
    · refine ⟨δ,pos,?_⟩
      intro ε ep he bad
      apply upper ε ep he
      apply mono ε _ _ c _ bad
      intro y hy
      change 2*a ≤ y
      linarith only [hy.1,h]
    have outside : ray 0 ∈ Fᶜ := by
      intro hf
      have hh := rate 0 le_rfl hf
      exact h (by linarith)
    obtain ⟨r,rp,nb⟩ := nearby _ closed _ outside
    refine ⟨min δ r,lt_min pos rp,?_⟩
    intro ε ep he bad
    apply upper ε ep (lt_min_iff.mp he).1
    apply mono ε _ _ c _ bad
    intro y hy
    change 2*a ≤ y
    by_cases hy' : 0 ≤ y-ε^2
    · linarith only [rate _ hy' hy.2,sq_nonneg ε]
    · have close : |(y-ε^2)-0| < r := by
        rw [abs_lt]
        constructor <;> linarith only [hy.1,hy',rp,(lt_min_iff.mp he).2]
      exact False.elim (nb _ close hy.2)
  · intro U op z c hz hu hc
    obtain ⟨r,rp,nb⟩ := nearby _ op _ hu
    obtain ⟨δ,pos,lower⟩ := localB z (r/2) c hz (by linarith) hc
    refine ⟨min δ (r/2),lt_min pos (by linarith),?_⟩
    intro ε ep he
    apply mono ε _ _ c _ (lower ε ep (lt_min_iff.mp he).1)
    intro y hy
    refine ⟨hy.1,nb _ ?_⟩
    have close := abs_lt.mp hy.2
    rw [abs_lt]
    constructor <;> linarith only [close.1,close.2,(lt_min_iff.mp he).2,sq_nonneg ε,rp]
