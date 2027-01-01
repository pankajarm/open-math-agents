import OMAStatements.S_oeis_a072780_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a072780_c2

private def gap (ps : List Nat) := prod 1 ps - prod (-1) ps

private def good (n k : Nat) (x : Int) : Prop := 0 ≤ x ∧ (x = 0 ↔ n ≤ k)

private theorem liftGood {n k : Nat} {x y a : Int} (ha : 0 ≤ a)
    (hx : good n (k+1) x) (hy : good n k y) :
    good (n+1) (k+1) (a*x + y) := by
  have hm := Int.mul_nonneg ha hx.1
  have h₀ := hy.1
  refine ⟨by omega,?_⟩
  constructor
  · intro he
    have := hy.2.mp (by omega)
    omega
  · intro he
    rw [hx.2.mpr (by omega),hy.2.mpr (by omega),Int.mul_zero,Int.add_zero]

private theorem recValue (p : Nat) (ps : List Nat) :
    value (p::ps) = OMA.S_oeis_a072780_c2.sq p * value ps + gap ps := by
  simp only [value,gap,prod]
  grind

private theorem recGap (p : Nat) (ps : List Nat) :
    gap (p::ps) = OMA.S_oeis_a072780_c2.sq p * gap ps + value ps + 2 * prod 0 ps := by
  simp only [gap,value,prod]
  grind

private theorem allBounds (ps : List Nat) (h : ∀ p ∈ ps, Nat.Prime p) :
    0 < prod 0 ps ∧ good ps.length 0 (gap ps) ∧
    good ps.length 1 (value ps) ∧
    good ps.length 2 (gap ps - 2 * omitOne ps) ∧
    good ps.length 3 (value ps - 2 * omitTwo ps) := by
  induction ps with
  | nil => unfold good; decide +kernel
  | cons p ps ih =>
    obtain ⟨ht,hg,hv,ho,hw⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := (h p (by simp)).two_le
    have hq : 0 < OMA.S_oeis_a072780_c2.sq p := Int.mul_pos (by omega) (by omega)
    have hn : 0 ≤ OMA.S_oeis_a072780_c2.sq p := by omega
    rw [List.length_cons]
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [prod,Int.add_zero]
      exact Int.mul_pos hq ht
    · rw [recGap]
      have hm := Int.mul_nonneg hn hg.1
      have := hv.1
      unfold good
      omega
    · rw [recValue]
      exact liftGood hn hv hg
    · have he : gap (p::ps) - 2 * omitOne (p::ps) =
          OMA.S_oeis_a072780_c2.sq p * (gap ps - 2 * omitOne ps) + value ps := by
        rw [recGap,omitOne]
        grind
      rw [he]
      exact liftGood hn ho hv
    · have he : value (p::ps) - 2 * omitTwo (p::ps) =
          OMA.S_oeis_a072780_c2.sq p * (value ps - 2 * omitTwo ps) + (gap ps - 2 * omitOne ps) := by
        rw [recValue,omitTwo]
        grind
      rw [he]
      exact liftGood hn hw ho

theorem OMA.solution : type_of% @OMA.S_oeis_a072780_c2.main := by
  intro ps _ h
  obtain ⟨_,_,_,_,hg⟩ := allBounds ps h
  unfold good at hg
  omega
