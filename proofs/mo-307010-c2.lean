import OMAStatements.S_mo_307010_c2
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

open OMA.S_mo_307010_c2

variable {K : Type} [Field K]
private theorem topOnly (p : Laurent K) (h : unitTransition p) : p.lo = p.hi := by
  obtain ⟨q,hq⟩ := h
  have pp := (p.support p.lo p.low).2
  have qq := (q.support q.lo q.low).2
  have test (i j : ℤ) (hi : p.a i ≠ 0) (hj : q.a j ≠ 0)
      (ht : ∀ k ∈ Finset.Icc p.lo p.hi, q.a (i+j-k) ≠ 0 → k = i) : i+j = 0 := by
    apply Classical.byContradiction
    intro hne
    have e := hq (i+j)
    rw [if_neg hne,Finset.sum_eq_single_of_mem i (Finset.mem_Icc.mpr (p.support i hi)),
      add_sub_cancel_left] at e
    · exact mul_ne_zero hi hj e
    · intro k hk ne
      have hz : q.a (i+j-k) = 0 := Classical.byContradiction fun hn => ne (ht k hk hn)
      rw [hz,mul_zero]
  have hlo := test p.lo q.lo p.low q.low (by
    intro k hk hn
    have := q.support _ hn
    rw [Finset.mem_Icc] at hk
    omega)
  have hhi := test p.hi q.hi p.high q.high (by
    intro k hk hn
    have := q.support _ hn
    rw [Finset.mem_Icc] at hk
    omega)
  omega

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_307010_c2.main := by
  intro K f ch inf s hs
  classical
  have hchg (x : Four K) : changeCoords s (chart s x) = x := by
    ext <;> simp [changeCoords,chart] <;> field_simp <;> ring
  have hdet (x : Four K) : det (changeCoords s x) = Q (s^2) x := by
    simp [det,changeCoords,Q]
    <;> ring
  have hswap : L (-s) = R s := by
    funext u
    ext <;> simp [L,R,chart] <;> field_simp <;> ring
  refine ⟨?_,hswap,?_,topOnly,?_⟩
  · intro x
    refine ⟨hchg x,?_,hdet x,?_⟩
    · ext <;> simp [changeCoords,chart] <;> field_simp <;> ring
    · intro h
      simp [Prod.ext_iff,hs] at h
      ext <;> simp <;> tauto
  · intro u
    have inc (x : Four K) : divisor s (chart s x) ↔ x.1.1 = 0 ∧ x.1.2 = 0 := by
      have e := congrArg (fun v : Four K => v.1) (hchg x)
      change ((chart s x).1.1,(chart s x).2.1 + s*(chart s x).2.2) = x.1 at e
      unfold divisor
      rw [Prod.ext_iff] at e
      dsimp only at e
      rw [e.1,e.2]
    simp [← hdet,L,R,hchg,det,inc,Prod.ext_iff]
  · rintro U d hu hv ⟨B,hB⟩ ⟨P,hP,reg⟩
    obtain ⟨B₁,h1⟩ := reg s hu _ (P s).low
    obtain ⟨B₂,h2⟩ := reg (-s) hv _ (P (-s)).low
    obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset (B ∪ B₁ ∪ B₂)
    simp only [Finset.mem_union,not_or] at hr
    have ur := hB r hr.1.1
    have il := (P r).support _ (h1 r hr.1.2 ur)
    have ir := (P r).support _ (h2 r hr.2 ur)
    have eq : d (L s) = d (R s) := by
      rw [← hswap,(hP s hu).2,(hP (-s) hv).2]
      have := topOnly (P r) (hP r ur).1
      omega
    exact ⟨eq,fun he => by omega⟩
