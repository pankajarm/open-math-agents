import OMAStatements.S_mo_333531_c2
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

open OMA.S_mo_333531_c2

open Filter Topology

section
variable [TopologicalSpace ℝ] [OrderTopology ℝ] [ContinuousMul ℝ]

private lemma build :
    ∃ q : ℝ → ℝ, ∀ x > 0, 0 < q x ∧ q x ^ 2 * x = 1 ∧ ContinuousAt q x := by
  have root : ∀ x : ℝ, ∃ y : ℝ, 0 < x → 0 < y ∧ y ^ 2 * x = 1 := by
    intro x
    by_cases hx : 0 < x
    · have hp := inv_pos.mpr hx
      have hc : Continuous (fun y : ℝ => y * y * x) :=
        (continuous_id.mul continuous_id).mul continuous_const
      have h1 : 1 ≤ (x⁻¹ + 1) * (x⁻¹ + 1) * x := by
        nlinarith [inv_mul_cancel₀ hx.ne', mul_nonneg (sq_nonneg (x⁻¹)) hx.le]
      obtain ⟨y, hy, he⟩ := intermediate_value_Icc
        (show (0:ℝ) ≤ x⁻¹ + 1 by linarith) hc.continuousOn
        (show (1:ℝ) ∈ Set.Icc (0 * 0 * x) ((x⁻¹ + 1) * (x⁻¹ + 1) * x) from
          ⟨by simp, h1⟩)
      change y * y * x = 1 at he
      refine ⟨y, fun _ => ⟨lt_of_le_of_ne hy.1 ?_, by rw [sq, he]⟩⟩
      intro e
      rw [← e] at he
      simp at he
    · exact ⟨0, fun h => False.elim (hx h)⟩
  choose q hq using root
  refine ⟨q, fun x hx => ⟨(hq x hx).1, (hq x hx).2, ?_⟩⟩
  have hp : ∀ᶠ y in 𝓝 x, 0 < y :=
    continuousAt_const.eventually_lt continuousAt_id hx
  apply tendsto_order.mpr
  obtain ⟨h, e⟩ := hq x hx
  constructor
  · intro a ha
    by_cases hneg : a < 0
    · exact hp.mono fun y hy => hneg.trans (hq y hy).1
    have hx' : a ^ 2 * x < 1 := by
      rw [← e]
      apply mul_lt_mul_of_pos_right _ hx
      nlinarith
    have ht : ∀ᶠ y in 𝓝 x, a ^ 2 * y < 1 :=
      (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const hx'
    refine (hp.and ht).mono fun y hy => ?_
    obtain ⟨h', e'⟩ := hq y hy.1
    have hlt : a ^ 2 < q y ^ 2 := lt_of_mul_lt_mul_right (hy.2.trans_eq e'.symm) hy.1.le
    nlinarith
  · intro a ha
    have hx' : 1 < a ^ 2 * x := by
      rw [← e]
      apply mul_lt_mul_of_pos_right _ hx
      nlinarith
    have ht : ∀ᶠ y in 𝓝 x, 1 < a ^ 2 * y :=
      continuousAt_const.eventually_lt (continuousAt_const.mul continuousAt_id) hx'
    refine (hp.and ht).mono fun y hy => ?_
    obtain ⟨h', e'⟩ := hq y hy.1
    have hlt : q y ^ 2 < a ^ 2 :=
      lt_of_mul_lt_mul_right (e'.trans_lt hy.2) hy.1.le
    nlinarith

private lemma radcont {n : ℕ} : Continuous (radiusSq (n := n)) := by
  have aux (s : Finset (Fin n)) :
      Continuous (fun z : Space n => ∑ i ∈ s, ((z i).1 ^ 2 + (z i).2 ^ 2)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, sq]
      simp only [sq] at ih
      have h : Continuous (fun z : Space n => z i) := continuous_apply i
      exact ((h.fst.mul h.fst).add (h.snd.mul h.snd)).add ih
  exact aux Finset.univ

end

private lemma radscale {n : ℕ} (a : ℝ) (z : Space n) :
    radiusSq (dilate a z) = a ^ 2 * radiusSq z := by
  unfold radiusSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dilate]
  ring

private lemma radrot {n : ℕ} (u v : ℝ) (e : u ^ 2 + v ^ 2 = 1) (z : Space n) :
    radiusSq (rotate u v z) = radiusSq z := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rotate]
  linear_combination ((z i).1 ^ 2 + (z i).2 ^ 2) * e

private lemma posden {x s : ℝ} (hx : 0 < x) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - s + s * x := by
  rcases hs.1.eq_or_lt with h | h
  · simp [← h]
  · linarith [hs.2, mul_pos h hx]

private lemma secant {x r s a b c : ℝ} (ea : a^2 * (1-r+r*x) = 1)
    (eb : b^2 * (1-s+s*x) = 1) (hc : c * (a+b) = 1) :
    a-b = (r-s) * ((1-x) * (a*a) * (b*b) * c) := by
  calc
    a-b = (a^2-b^2)*c := by linear_combination (b-a) * hc
    _ = _ := by linear_combination c * b^2 * ea - c * a^2 * eb

private lemma diagonal {x s b c : ℝ} (eb : b^2 * (1-s+s*x) = 1)
    (hc : c * (b+b) = 1) :
    8 * (1-s) * ((1-x) * (b*b) * (b*b) * c) = -4 * (b^2*x-1) * b := by
  linear_combination 4 * b * eb + 4 * (1-s) * (1-x) * b^3 * hc

theorem OMA.solution : type_of% @OMA.S_mo_333531_c2.main := by
  intro _ _ _ n
  obtain ⟨q, hq⟩ := build
  have h1 : q 1 = 1 := by
    obtain ⟨hp, he, _⟩ := hq 1 one_pos
    nlinarith
  have inv (x : ℝ) (hx : 0 < x) : q (x*x) * x = 1 := by
    obtain ⟨hp, he, _⟩ := hq (x*x) (mul_pos hx hx)
    have hs : (q (x*x)*x)^2 = 1 := by rw [mul_pow, sq x, he]
    nlinarith [mul_pos hp hx]
  let A := fun (s : ℝ) (z : Space n) => q (1 - s + s * radiusSq z)
  refine ⟨A, ?_⟩
  dsimp only
  intro z hz
  refine ⟨?_, ?_, ?_⟩
  · have e : A 0 z = 1 := by simp [A,h1]
    funext i
    simp [dilate, e]
  · simp only [moment, radscale, A, sub_self, zero_add, one_mul, sub_eq_zero]
    exact (hq _ hz).2.1
  intro s hs
  obtain ⟨hp, he, hc⟩ := hq _ (posden hz hs)
  have hA : ContinuousAt (fun p : ℝ × Space n => A p.1 p.2) (s,z) := by
    have hd : ContinuousAt (fun p : ℝ × Space n =>
        1 - p.1 + p.1 * radiusSq p.2) (s,z) :=
      (continuousAt_const.sub continuousAt_fst).add
        (continuousAt_fst.mul (radcont.continuousAt.comp continuousAt_snd))
    exact hc.comp (f := fun p : ℝ × Space n => 1-p.1 + p.1 * radiusSq p.2) hd
  refine ⟨hp, he, ?_, ?_, ?_, ?_⟩
  · apply continuousAt_pi.mpr
    intro i
    have hi : Continuous (fun p : ℝ × Space n => p.2 i) :=
      (continuous_apply i).comp continuous_snd
    exact (hA.mul hi.fst.continuousAt).prodMk (hA.mul hi.snd.continuousAt)
  · intro e
    have e1 : radiusSq z = 1 := sub_eq_zero.mp e
    have e2 : A s z = 1 := by dsimp [A]; rw [e1, show 1-s+s*1 = 1 by ring,h1]
    funext i
    simp [dilate,e2]
  · intro u v e
    have e1 : A s (rotate u v z) = A s z := by dsimp [A]; rw [radrot u v e]
    funext i
    simp only [dilate, rotate, e1, Prod.mk.injEq]
    constructor <;> ring
  · let D := fun r => (1-radiusSq z) * (A r z * A r z) * (A s z * A s z) *
        q ((A r z+A s z)*(A r z+A s z))
    refine ⟨D, ?_, ?_, ?_⟩
    · have h : ContinuousAt (fun r => A r z) s :=
        hA.comp (f := fun r => (r,z)) (continuousAt_id.prodMk continuousAt_const)
      have hsum : ContinuousAt (fun r => A r z + A s z) s := h.add continuousAt_const
      have hsumP : 0 < A s z + A s z := add_pos hp hp
      exact ((continuousAt_const.mul (h.mul h)).mul continuousAt_const).mul
        ((hq _ (mul_pos hsumP hsumP)).2.2.comp
          (f := fun r => (A r z+A s z)*(A r z+A s z)) (hsum.mul hsum))
    · intro r hr
      obtain ⟨hrp, hre, _⟩ := hq _ (posden hz hr)
      exact secant hre he (inv _ (add_pos hrp hp))
    · rw [moment, radscale]
      exact diagonal he (inv _ (add_pos hp hp))
