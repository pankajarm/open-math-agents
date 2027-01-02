import OMAStatements.S_mo_393574_c2
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.Basic

open OMA.S_mo_393574_c2

private theorem evalMod {m x y : ℤ} (P : List ℤ) (h : x ≡ y [ZMOD m]) :
    eval x P ≡ eval y P [ZMOD m] := by
  induction P with
  | nil => exact Int.ModEq.refl _
  | cons a P ih => exact (Int.ModEq.refl a).add (h.mul ih)

private theorem separate (m : ℕ → ℕ) (hm : ∀ n, n < m n)
    (x y : ℤ) (h : ∀ n, x ≡ y [ZMOD m n]) : x = y := by
  by_contra he
  let n := (y-x).natAbs
  have hp : 0 < n := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm he))
  obtain ⟨z,hz⟩ := (h n).dvd
  have hd : m n ∣ n := by
    refine ⟨z.natAbs,?_⟩
    change (y-x).natAbs = _
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hz
  exact (Nat.not_le.mpr (hm n)) (Nat.le_of_dvd hp hd)

theorem OMA.solution : type_of% @OMA.S_mo_393574_c2.main := by
  intro Q N P count G _ _ m F χ T c eC eR hm dense cls frob arch
  have trace (n : ℕ) (g : G n) : T n g ≡ eval (χ n g) P [ZMOD m n] := by
    obtain ⟨q,hq,u,hu⟩ := dense n g
    obtain ⟨hc,ht⟩ := frob n q hq
    rw [hu,count q hq] at ht
    rw [hu] at hc
    obtain ⟨hχ,hT⟩ := cls n g u
    exact (hT.symm.trans ht).trans (evalMod P (hc.symm.trans hχ))
  refine ⟨trace,separate m hm _ _ ?_,separate m hm _ _ ?_⟩
  · intro n
    obtain ⟨hc,_,ht,_⟩ := arch n
    exact ((evalMod P hc).symm.trans (trace n 1).symm).trans ht
  · intro n
    obtain ⟨_,hc,_,ht⟩ := arch n
    exact ((evalMod P hc).symm.trans (trace n (c n)).symm).trans ht
