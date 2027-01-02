import OMAStatements.S_mo_407495_c2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

private lemma charAvg {G : Type} [CommGroup G] [Fintype G] (b : G →* ℂ) :
    ∃ z : ℤ, ∑ g, b g = (z : ℂ) * Fintype.card G := by
  by_cases h : ∀ g, b g = 1
  · exact ⟨1, by simp [h]⟩
  push Not at h
  obtain ⟨x, hx⟩ := h
  have reindex : b x * (∑ g, b g) = ∑ g, b g := by
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft x) b
  have hz : (b x - 1) * (∑ g, b g) = 0 := by
    rw [sub_mul, reindex, one_mul, sub_self]
  exact ⟨0, by simpa using (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hx)⟩

private lemma twistedAvg {G J : Type} [CommGroup G] [Fintype G]
    (a : J → G →* ℂ) (s : Finset J) (b : G →* ℂ) :
    ∃ z : ℤ, ∑ g, b g * ∏ j ∈ s, (1 - a j g) = (z : ℂ) * Fintype.card G := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simpa using charAvg b
  | @insert j s hj ih =>
    obtain ⟨u, hu⟩ := ih b
    obtain ⟨v, hv⟩ := ih (b * a j)
    refine ⟨u - v, ?_⟩
    rw [Int.cast_sub, sub_mul, ← hu, ← hv, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_insert hj, MonoidHom.mul_apply]
    ring

private lemma integralSum {G I J : Type} [CommGroup G] [Fintype G]
    [Fintype I] [Fintype J] (a : J → G →* ℂ)
    (b : I → G →* ℂ) (w : I → ℤ) :
    ∃ z : ℤ, ∑ g, (∑ i, (w i : ℂ) * b i g) * (∏ j, (1 - a j g)) =
      (z : ℂ) * Fintype.card G := by
  choose z hz using fun i => twistedAvg a univ (b i)
  refine ⟨∑ i, w i * z i, ?_⟩
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, hz i, Int.cast_mul, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_407495_c2.main := by
  classical
  intro G X _ _ _ p n I _ a b w F D hn hp hf hnd hd hL H hH
  let : Nontrivial H := H.nontrivial_iff_ne_bot.mpr hH
  let := Fintype.ofFinite H
  by_contra! no
  have only (g : H) (hg : g ≠ 1) : F g.val = {p} := by
    have he : g.val ≠ 1 := fun h => hg (Subtype.ext h)
    ext x
    rw [Finset.mem_singleton, hf _ he]
    constructor
    · intro hx
      by_contra hxp
      exact no g.val g.property he x hxp hx
    · rintro rfl
      exact hp _
  obtain ⟨z, hz⟩ := integralSum (fun j => (a j).comp H.subtype)
    (fun i => (b i).comp H.subtype) w
  have hterm (g : H) :
      (∑ i, (w i : ℂ) * ((b i).comp H.subtype) g) *
      (∏ j, (1 - ((a j).comp H.subtype) g)) =
      1 - (if g = 1 then (1 : ℂ) else 0) := by
    by_cases hg : g = 1
    · subst g
      simp [hn.ne']
    have he : g.val ≠ 1 := fun h => hg (Subtype.ext h)
    have hnz := hnd _ he p ((hf _ he p).mpr (hp _))
    change (∑ i, (w i : ℂ) * b i g.val) * (∏ j, (1 - a j g.val)) = _
    rw [hL _ he, only g hg, sum_singleton, ← hd _ he, inv_mul_cancel₀ hnz,
      if_neg hg, sub_zero]
  simp_rw [hterm] at hz
  rw [Finset.sum_sub_distrib] at hz
  have key : (Fintype.card H : ℂ) - 1 = z * (Fintype.card H : ℂ) := by
    simpa using hz
  have keyZ : (Fintype.card H : ℤ) - 1 = z * (Fintype.card H : ℤ) := by
    exact_mod_cast key
  have hcard : 1 < (Fintype.card H : ℤ) := by exact_mod_cast Fintype.one_lt_card (α := H)
  rcases le_or_gt z 0 with hz' | hz'
  · linarith [mul_nonpos_of_nonpos_of_nonneg hz' (show (0 : ℤ) ≤ Fintype.card H by omega)]
  · have hpos : (1:ℤ) ≤ z := by omega
    linarith [mul_le_mul_of_nonneg_right hpos (show (0:ℤ) ≤ Fintype.card H by omega)]
