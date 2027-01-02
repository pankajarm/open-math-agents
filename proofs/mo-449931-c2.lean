import OMAStatements.S_mo_449931_c2
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Data.Real.ConjExponents
import Mathlib.Tactic.NormNum

open OMA.S_mo_449931_c2 MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_449931_c2.main := by
  intro ν T A φ d μ ha hp hd
  let : ENNReal.HolderTriple 6 6 3 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  let : ENNReal.HolderTriple 6 3 2 := by
    apply ENNReal.HolderTriple.of_toReal
    constructor <;> norm_num
  have a (i) : MemLp (fun x => (A i x : ℂ)) 6 μ := (ha i).ofReal
  have ap (i) : MemLp (fun x => A i x * φ x) 3 μ := hp.mul' (a i)
  have hj (i) : MemLp (J A φ d i) 2 μ := by
    have cov := (hd i).add ((ap i).const_mul Complex.I)
    have pr : MemLp (φ * star (d i + fun x => Complex.I * (A i x * φ x))) 2 μ :=
      cov.star.mul hp
    exact pr.im
  refine ⟨?_, hj, ?_⟩
  · unfold M
    refine memLp_finsetSum Finset.univ (f := fun i x =>
      (if i = 0 then (-1 : ℂ) else 1) * (A i x * (2 * Complex.I * d i x + A i x * φ x))) ?_
    intro i _
    have inside := ((hd i).const_mul (2 * Complex.I)).add (ap i)
    exact (inside.mul' (r := 2) (a i)).const_mul _
  intro i j
  refine ⟨eLpNorm (J A φ d i) 2 μ + eLpNorm (J A φ d j) 2 μ,
    ENNReal.add_lt_top.mpr ⟨(hj i).2,(hj j).2⟩, ?_⟩
  intro u v hu hv
  have h₁ : MemLp (J A φ d i * v) 1 μ := hv.mul (hj i)
  have h₂ : MemLp (J A φ d j * u) 1 μ := hu.mul (hj j)
  refine ⟨h₁.sub h₂, (eLpNorm_sub_le h₁.1 h₂.1 le_rfl).trans ?_⟩
  rw [add_mul]
  apply add_le_add
  · have e := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hv.1 (hj i).1
    exact e.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le)
  · have e := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hu.1 (hj j).1
    exact e.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le)
