import OMAStatements.S_mo_216101_c2
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Semigroup
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.MeasurableSpace.Defs

open OMA.S_mo_216101_c2

theorem OMA.solution : type_of% @OMA.S_mo_216101_c2.main := by
  intro _ _ _ Ω P L E B C a b _ _ hunit hpair scalar
  obtain ⟨hB,hC,law⟩ := hpair
  have proj : Brownian L E (project a b B C) := by
    constructor
    · intro ω
      constructor
      · simp [project, (hB ω).1, (hC ω).1]
      · exact (continuousOn_const.mul (hB ω).2).add (continuousOn_const.mul (hC ω).2)
    intro n t u ht hm
    have e1 :
        (fun ω => ∑ i ∈ Finset.range n, u i * inc (project a b B C) t i ω) =
        (fun ω => ∑ i ∈ Finset.range n,
          ((a * u i) * inc B t i ω + (b * u i) * inc C t i ω)) := by
      funext ω
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold inc project
      ring
    rw [e1, law n t (fun i => a * u i) (fun i => b * u i) ht hm]
    have e2 (i : ℕ) : (a * u i) ^ 2 + (b * u i) ^ 2 = u i ^ 2 := by
      rw [mul_pow, mul_pow, ← add_mul, hunit, one_mul]
    simp only [e2]
  refine ⟨proj, ?_⟩
  intro x c m d f g
  have sums : ∀ (X : Process Ω) (t : ℝ) (n : ℕ) (ω : Ω),
      approx B C X x (step m c) f g t n ω =
        approx (project a b B C) (fun _ _ => 0) X x (step m c) (step d c) (fun _ => 0) t n ω := by
    intro X t n ω
    simp only [approx]
    refine congrArg (x + ·) (Finset.sum_congr rfl fun j _ => ?_)
    simp only [inc, project, f, g]
    ring
  refine ⟨sums, ?_⟩
  obtain ⟨X, hpaths, hadapt, hlim⟩ := scalar _ proj x c m d
  refine ⟨X, hpaths, ?_, ?_⟩
  · intro t ht F hnull hpast r
    refine hadapt t ht hnull ?_ r
    intro s hs u v w
    have e (ω : Ω) : u * project a b B C s ω + v * 0 =
        u * a * B s ω + u * b * C s ω := by
      unfold project
      ring
    simp only [e]
    exact hpast s hs (u*a) (u*b) w
  · intro t ht ε δ hε hδ
    obtain ⟨N,hN⟩ := hlim t ht ε δ hε hδ
    refine ⟨N, fun n hn => ?_⟩
    simp only [sums]
    exact hN n hn
