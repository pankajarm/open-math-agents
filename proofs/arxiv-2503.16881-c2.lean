import OMAStatements.S_arxiv_2503_16881_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2503_16881_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_16881_c2.main := by
  intro F _ _ σ v c d s h hh hd hc hv0 hneg hσ hmul hadd
  have roots (z : F) (hz : z * (σ z + c) = d) : z ≠ 0 ∧ σ z + c ≠ 0 ∧
      v z + v (σ z + c) = v d := by
    have hn : z * (σ z + c) ≠ 0 := hz.symm ▸ hd
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp hn
    exact ⟨a,b,(hmul _ _ a b).symm.trans (congrArg v hz)⟩
  constructor
  · rintro ⟨det,stable⟩
    rw [hneg] at det
    refine ⟨det,fun hs => ?_⟩
    have e := stable s 1 (σ s + c) (Or.inr one_ne_zero)
      (by rw [map_one,mul_one,mul_comm,hs]) (by simp)
    simp only [mul_one,if_true] at e
    linarith [(roots s hs).2.2]
  · rintro ⟨det,test⟩
    refine ⟨(hneg d).trans det,?_⟩
    intro x y a hn hx hy
    have hy0 : y ≠ 0 := by
      intro hzero
      have xx : σ x = σ 0 := by simpa [hzero] using hy
      exact hn.elim (fun n => n (σ.injective xx)) (fun n => n hzero)
    have hσy : σ y ≠ 0 := by simpa using hy0
    let z := x/y
    have hxy : x = z*y := (div_mul_cancel₀ x hy0).symm
    have e : (σ z + c)*σ y = a*y := by
      rw [add_mul,← map_mul,← hxy,hy]
    have root : z*(σ z+c) = d := by
      apply mul_right_cancel₀ hσy
      rw [mul_assoc,e,hx,hxy]
      ring
    obtain ⟨_,hw,hwv⟩ := roots z root
    have ha : a ≠ 0 := by
      intro ha
      exact mul_ne_zero hw hσy (e.trans (by simp [ha]))
    have hev := congrArg v e
    rw [hmul _ _ hw hσy,hmul _ _ ha hy0,hσ] at hev
    split
    · next hline =>
      have hs : z = s := mul_right_cancel₀ hy0 (hxy.symm.trans hline)
      have ht : v z ≤ 0 := by subst s; exact test root
      linarith
    · by_cases hz : 0 ≤ v z
      · have hpos := hadd (σ z) c ((hσ z).symm ▸ hz) hc
        linarith
      linarith
