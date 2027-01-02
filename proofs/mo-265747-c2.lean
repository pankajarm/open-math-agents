import OMAStatements.S_mo_265747_c2
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_265747_c2

variable {G R : Type} [Group G] [Fintype G] [CommRing R]

private theorem factor (σ : G → R →+* R) {x : R}
    (hx : fixed σ x) (y : R) : orbitSum σ (x*y) = x * orbitSum σ y := by
  unfold orbitSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [map_mul, hx g]

private theorem invariant (σ : G → R →+* R)
    (h : ∀ g k y, σ g (σ k y) = σ (g*k) y) (y : R) :
    fixed σ (orbitSum σ y) := by
  intro g
  unfold orbitSum
  rw [map_sum]
  simp_rw [h]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun k => σ k y)

private theorem gen_eq {I J : Type} : ∀ [Fintype I] [Fintype J]
    (K : Subring R) (σ : G → R →+* R),
    (∀ g h y, σ g (σ h y) = σ (g*h) y) → (∀ y ∈ K, fixed σ y) →
    (∃ d ∈ K, d * (Fintype.card G : R) = 1) →
    ∀ (x : J → R), Subring.closure ((K : Set R) ∪ Set.range x) = ⊤ →
    ∀ (m : I → R), (∃ i, m i = 1) →
    ∀ (c : J → I → I → R), (∀ j i k, fixed σ (c j i k)) →
    (∀ j i, x j * m i = ∑ k, c j i k * m k) →
    ∀ r, fixed σ r ↔ r ∈ Subring.closure (generators K σ m c) := by
  intro fi fj K σ h hK hd x hx m hm c hc hmuls r
  let S := Subring.closure (generators K σ m c)
  have kSub (a : R) (ha : a ∈ K) : a ∈ S :=
    Subring.subset_closure (Or.inl (Or.inl ha))
  have cSub (j i k) : c j i k ∈ S :=
    Subring.subset_closure (Or.inl (Or.inr ⟨(j,i,k), rfl⟩))
  constructor
  · intro hr
    let good := fun z => ∀ i, orbitSum σ (z*m i) ∈ S
    have stable (a : R) (ha : a ∈ Subring.closure ((K : Set R) ∪ Set.range x)) :
        ∀ z, good z → good (a*z) := by
      induction ha using Subring.closure_induction with
      | mem u hu =>
        intro z hz i
        rw [mul_assoc]
        rcases hu with hk | ⟨j, rfl⟩
        · rw [factor σ (hK u hk)]
          exact S.mul_mem (kSub u hk) (hz i)
        · rw [mul_left_comm, hmuls, Finset.mul_sum]
          change (∑ g, σ g (∑ k, z * (c j i k * m k))) ∈ S
          simp_rw [map_sum]
          rw [Finset.sum_comm]
          apply S.sum_mem
          intro k _
          change orbitSum σ (z * (c j i k * m k)) ∈ S
          rw [mul_left_comm, factor σ (hc j i k)]
          exact S.mul_mem (cSub _ _ _) (hz k)
      | zero =>
        intro z _ i
        simp [orbitSum]
      | one => intro z hz; simpa using hz
      | add u v _ _ iu iv =>
        intro z hz i
        simpa only [orbitSum, add_mul, map_add, Finset.sum_add_distrib]
          using S.add_mem (iu z hz i) (iv z hz i)
      | neg u _ iu =>
        intro z hz i
        simpa only [orbitSum, neg_mul, map_neg, Finset.sum_neg_distrib]
          using S.neg_mem (iu z hz i)
      | mul u v _ _ iu iv =>
        intro z hz
        rw [mul_assoc]
        exact iu _ (iv _ hz)
    obtain ⟨i, hi⟩ := hm
    have base : good 1 := by
      intro k
      rw [one_mul]
      exact Subring.subset_closure (Or.inr ⟨k, rfl⟩)
    have result := stable r (by rw [hx]; exact Subring.mem_top r) 1 base i
    rw [hi, mul_one, mul_one] at result
    have he : orbitSum σ r = Fintype.card G * r := by
      unfold fixed at hr
      simp [orbitSum, hr, nsmul_eq_mul]
    obtain ⟨d, hdk, hde⟩ := hd
    have hl := S.mul_mem (kSub d hdk) result
    rwa [he, ← mul_assoc, hde, one_mul] at hl
  · intro hr
    induction hr using Subring.closure_induction with
    | mem u hu =>
      rcases hu with (hk | ⟨⟨j,i,k⟩, rfl⟩) | ⟨i, rfl⟩
      · exact hK u hk
      · exact hc j i k
      · exact invariant σ h _
    | zero => exact fun g => map_zero (σ g)
    | one => exact fun g => map_one (σ g)
    | add u v _ _ hu hv => exact fun g => by rw [map_add, hu g, hv g]
    | neg u _ hu => exact fun g => by rw [map_neg, hu g]
    | mul u v _ _ hu hv => exact fun g => by rw [map_mul, hu g, hv g]

theorem OMA.solution : type_of% @OMA.S_mo_265747_c2.main := by
  intro G R I J grp fg cr fi fj K σ h hK hd x hx m hm c hc hmuls
  have ge := gen_eq K σ h hK hd x hx m hm c hc hmuls
  refine ⟨ge, ?_⟩
  intro D A cd ca π j hi descent Y X q e ordY ordX hq he hp hers d
  let s := generators K σ m c
  have hs : π '' (π ⁻¹' (j '' s)) = j '' s := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_, hmem, rfl⟩
      exact hmem
    · rintro _ ⟨r, hr, rfl⟩
      obtain ⟨z, hz⟩ := (descent r).mp ((ge r).mpr (Subring.subset_closure hr))
      exact ⟨z, ⟨r, hr, hz.symm⟩, hz⟩
  have test : (∀ y, 0 ≤ ordY y d) ↔ (∀ z, 0 ≤ ordX z (π d)) := by
    constructor
    · intro h z
      rw [hp]
      exact mul_nonneg (he z).le (h _)
    · intro h y
      obtain ⟨z, rfl⟩ := hq y
      have hz := h z
      rw [hp] at hz
      exact nonneg_of_mul_nonneg_right hz (he z)
  rw [test, hers]
  constructor
  · rintro ⟨r, hr⟩
    have mem : π d ∈ (Subring.closure (π ⁻¹' (j '' s))).map π := by
      rw [π.map_closure, hs, ← j.map_closure]
      exact ⟨r, (ge r).mp ((descent r).mpr ⟨d, hr.symm⟩), hr⟩
    obtain ⟨d', hd', eq⟩ := mem
    exact hi eq ▸ hd'
  · intro hd'
    have mem : π d ∈ (Subring.closure (π ⁻¹' (j '' s))).map π := ⟨d, hd', rfl⟩
    rw [π.map_closure, hs, ← j.map_closure] at mem
    obtain ⟨r, _, hr⟩ := mem
    exact ⟨r, hr⟩
