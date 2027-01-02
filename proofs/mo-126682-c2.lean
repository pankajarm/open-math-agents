import OMAStatements.S_mo_126682_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.GDelta.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_126682_c2

theorem OMA.solution : type_of% @OMA.S_mo_126682_c2.main := by
  intro X Y ax mx ay my p q ty toper hp hq hclosed heval hs
  obtain ⟨C,hC⟩ := hs
  let r := fun n : ℕ => 1 / (n+1 : ℝ)
  let B : ℕ × ℕ → Set (Ops p q) := fun k => {T | near T (C k.1) (r k.2)}
  have hb (k : ℕ × ℕ) : IsClosed (B k) := by
    have eq : B k = ⋂ x : X,
        (fun T : Ops p q => T.val x) ⁻¹' {y | q (y - (C k.1).val x) ≤ r k.2 * p x} := by
      ext T
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq, B, near]
    rw [eq]
    exact isClosed_iInter fun x => (hclosed _ _).preimage (heval x)
  have cover (U : Set (Ops p q)) (hU : normOpen U) : IsGδ Uᶜ := by
    let K := {k : ℕ × ℕ // B k ⊆ U}
    have eq : Uᶜ = ⋂ k : K, (B k.val)ᶜ := by
      ext T
      rw [Set.mem_iInter]
      constructor
      · intro ht k hk
        exact ht (k.property hk)
      intro hn hu
      obtain ⟨δ,hδ,hsub⟩ := hU T hu
      obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show 0 < δ / 2 by linarith)
      have hr : 0 < r m := by dsimp [r]; positivity
      obtain ⟨n,hn'⟩ := hC T _ hr
      have sub : B (n,m) ⊆ U := by
        intro S hS
        apply hsub
        intro x
        calc
          _ ≤ _ := hq (T.val x) (S.val x) ((C n).val x)
          _ ≤ r m * p x + r m * p x := add_le_add (hn' x) (hS x)
          _ = (r m + r m) * p x := (add_mul _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (show r m + r m ≤ δ by dsimp [r]; linarith) (hp x)
      exact hn ⟨(n,m),sub⟩ hn'
    rw [eq]
    exact IsGδ.iInter_of_isOpen fun k => (hb k.val).isOpen_compl
  constructor
  · intro A hA
    simpa using cover Aᶜ hA
  apply MeasurableSpace.generateFrom_le
  intro U hU
  obtain ⟨W,hW,eq⟩ := isGδ_iff_eq_iInter_nat.mp (cover U hU)
  letI : MeasurableSpace (Ops p q) := MeasurableSpace.generateFrom
    {U : Set (Ops p q) | IsOpen U}
  have meas : MeasurableSet Uᶜ := by
    rw [eq]
    exact MeasurableSet.iInter fun n => MeasurableSpace.measurableSet_generateFrom (hW n)
  simpa using meas.compl
