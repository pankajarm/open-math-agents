import OMAStatements.S_mo_178833_c2
import Mathlib.SetTheory.Cardinal.Cofinality.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Cofinite

open OMA.S_mo_178833_c2 Filter Cardinal
open scoped Filter

namespace ScaleCapture
variable {X : ℕ → Type} [∀ n, LinearOrder (X n)]
variable {J : Type} [LinearOrder J] {S : Set ℕ} {D : Ultrafilter ℕ}

theorem capture (h : Scale X S J) (hD : (D : Filter ℕ) ≤ cofinite ⊓ 𝓟 S) :
    Height X D (Order.cof J) := by
  obtain ⟨u,hi,hc⟩ := h
  have inc (i j : J) (hij : i < j) : ∀ᶠ n in (D : Filter ℕ), u i n < u j n :=
    (hi i j hij).filter_mono hD
  have dom (f : ∀ n, X n) : ∃ i, ∀ᶠ n in (D : Filter ℕ), f n ≤ u i n := by
    obtain ⟨i,he⟩ := hc f
    exact ⟨i,he.filter_mono hD⟩
  constructor
  · obtain ⟨s,hs,e⟩ := Order.exists_cof_eq J
    refine ⟨u '' s,?_,mk_image_le.trans_eq e⟩
    intro f
    obtain ⟨i,hf⟩ := dom f
    obtain ⟨j,hj,hij⟩ := hs i
    refine ⟨u j,⟨j,hj,rfl⟩,?_⟩
    rcases hij.eq_or_lt with rfl | lt
    · exact hf
    · exact (hf.and (inc i j lt)).mono fun _ a => le_trans a.1 a.2.le
  · intro C hC
    choose k hk using fun g : C => dom g.val
    apply le_trans _ (mk_range_le (f := k))
    apply Order.cof_le
    intro i
    obtain ⟨g,hg,he⟩ := hC (u i)
    let y : C := ⟨g,hg⟩
    refine ⟨k y,⟨y,rfl⟩,le_of_not_gt fun hlt => ?_⟩
    obtain ⟨n,⟨a,b⟩,d⟩ := ((he.and (hk y)).and (inc _ _ hlt)).exists
    exact (not_lt_of_ge (le_trans a b)) d

theorem unique {a b : Cardinal.{0}} (ha : Height X D a) (hb : Height X D b) : a = b := by
  obtain ⟨A,hA,eA⟩ := ha.1
  obtain ⟨B,hB,eB⟩ := hb.1
  exact le_antisymm ((ha.2 B hB).trans eB) ((hb.2 A hA).trans eA)
end ScaleCapture

open ScaleCapture
theorem OMA.solution : type_of% @OMA.S_mo_178833_c2.main := by
  intro X _ I J _ S hi hs hj
  have found (i : I) : Order.cof (J i) ∈ pcf X := by
    have := (hi i).cofinite_inf_principal_neBot
    obtain ⟨D,hD⟩ := Ultrafilter.exists_le (cofinite ⊓ 𝓟 (S i))
    exact ⟨D,capture (hs i) hD⟩
  refine ⟨found,?_,?_⟩
  · intro i j h
    by_contra hinf
    have hS : (S i ∩ S j).Infinite := hinf
    have := hS.cofinite_inf_principal_neBot
    obtain ⟨D,hD⟩ := Ultrafilter.exists_le (cofinite ⊓ 𝓟 (S i ∩ S j))
    apply h
    apply hj
    apply ScaleCapture.unique (D := D) (X := X)
    · exact capture (hs i) (hD.trans (inf_le_inf le_rfl (principal_mono.mpr Set.inter_subset_left)))
    · exact capture (hs j) (hD.trans (inf_le_inf le_rfl (principal_mono.mpr Set.inter_subset_right)))
  · intro hI hc
    have := hc.to_subtype
    let e : I → pcf X := fun i => ⟨Order.cof (J i),found i⟩
    have he : Function.Injective e := fun i j h => hj (congrArg Subtype.val h)
    exact hI.not_countable he.countable
