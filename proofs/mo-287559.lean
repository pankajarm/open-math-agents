import OMAStatements.S_mo_287559
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

namespace OMA.P_mo_287559

open Classical

/-- In a finite group, if `t` is an involution then `2 ≤ |C_G(t)|`. -/
lemma two_le_card_centralizer {G : Type} [Group G] [Fintype G] (t : G) (ht1 : t ≠ 1) :
    2 ≤ Fintype.card (Subgroup.centralizer ({t} : Set G)) := by
  let H := Subgroup.centralizer ({t} : Set G)
  have h1 : (1 : G) ∈ H := H.one_mem
  have ht : t ∈ H := Subgroup.mem_centralizer_iff.mpr (by intro g hg; simp [Set.mem_singleton_iff.mp hg])
  have hne : (⟨1, h1⟩ : H) ≠ ⟨t, ht⟩ := fun h => ht1 (congrArg Subtype.val h).symm
  have hsub : ({⟨1, h1⟩, ⟨t, ht⟩} : Finset H) ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne, Finset.card_univ] at hcard
  exact hcard

/-- For any `x : G`, the set of elements `v` inverting `x` has size at most `|C_G(x)|`. -/
lemma card_inverting_le_centralizer {G : Type} [Group G] [Fintype G] (x : G) :
    (Finset.univ.filter (fun v : G => v * x * v⁻¹ = x⁻¹)).card ≤
      Fintype.card (Subgroup.centralizer ({x} : Set G)) := by
  set S := Finset.univ.filter (fun v : G => v * x * v⁻¹ = x⁻¹)
  by_cases hS : S.Nonempty
  · rcases hS with ⟨v₀, hv₀⟩
    have hv₀' : v₀ * x * v₀⁻¹ = x⁻¹ := (Finset.mem_filter.mp hv₀).2
    let f : G → G := fun v => v₀⁻¹ * v
    have hmem : ∀ v ∈ S, f v ∈ Subgroup.centralizer ({x} : Set G) := by
      intro v hv
      have hv' : v * x * v⁻¹ = x⁻¹ := (Finset.mem_filter.mp hv).2
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      have h1 : v₀⁻¹ * x⁻¹ * v₀ = x := by
        calc v₀⁻¹ * x⁻¹ * v₀ = v₀⁻¹ * (v₀ * x * v₀⁻¹) * v₀ := by rw [hv₀']
          _ = x := by group
      calc x * (v₀⁻¹ * v) = (v₀⁻¹ * x⁻¹ * v₀) * (v₀⁻¹ * v) := by rw [h1]
        _ = v₀⁻¹ * (x⁻¹ * v) := by group
        _ = v₀⁻¹ * ((v * x * v⁻¹) * v) := by rw [hv']
        _ = (v₀⁻¹ * v) * x := by group
    let g : { v // v ∈ S } → Subgroup.centralizer ({x} : Set G) :=
      fun v => ⟨f v.1, hmem v.1 v.2⟩
    have hg : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      have hval : v₀⁻¹ * a.1 = v₀⁻¹ * b.1 := congrArg Subtype.val hab
      exact mul_left_cancel hval
    have hle := Fintype.card_le_of_injective g hg
    simpa [Fintype.card_coe] using hle
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [hS, Finset.card_empty]
    exact Nat.zero_le _

/-- For any `t, x : G`, the number of conjugates `y` of `x` inverted by `t` is at most `|C_G(t)|`. -/
lemma card_conj_inverted_le {G : Type} [Group G] [Fintype G] (t x : G) :
    (Finset.univ.filter (fun y : G => (∃ a : G, a * x * a⁻¹ = y) ∧ t * y * t⁻¹ = y⁻¹)).card ≤
      Fintype.card (Subgroup.centralizer ({t} : Set G)) := by
  set Y := Finset.univ.filter (fun y : G => (∃ a : G, a * x * a⁻¹ = y) ∧ t * y * t⁻¹ = y⁻¹)
  set A := Finset.univ.filter (fun a : G => t * (a * x * a⁻¹) * t⁻¹ = (a * x * a⁻¹)⁻¹)
  set N := Finset.univ.filter (fun v : G => v * x * v⁻¹ = x⁻¹)
  -- Double count `A` via `a ↦ a * x * a⁻¹ ∈ Y` and `a ↦ a⁻¹ * t * a ∈ N`.
  have h1 : A.card = Y.card * Fintype.card (Subgroup.centralizer ({x} : Set G)) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun a => a * x * a⁻¹) (t := Y)]
    · rw [← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨⟨a₀, ha₀⟩, hyinv⟩
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      have hfib : (A.filter (fun a => a * x * a⁻¹ = y)).card =
          Fintype.card (Subgroup.centralizer ({x} : Set G)) := by
        let e : { a // a ∈ A.filter (fun a => a * x * a⁻¹ = y) } ≃
            Subgroup.centralizer ({x} : Set G) :=
          { toFun := fun a =>
              ⟨a₀⁻¹ * a.1, by
                have ha : a.1 * x * a.1⁻¹ = y := (Finset.mem_filter.mp a.2).2
                rw [Subgroup.mem_centralizer_iff]
                intro z hz
                rw [Set.mem_singleton_iff.mp hz]
                have h2 : a.1 * x * a.1⁻¹ = a₀ * x * a₀⁻¹ := ha.trans ha₀.symm
                calc x * (a₀⁻¹ * a.1) = a₀⁻¹ * (a₀ * x * a₀⁻¹) * a.1 := by group
                  _ = a₀⁻¹ * (a.1 * x * a.1⁻¹) * a.1 := by rw [← h2]
                  _ = (a₀⁻¹ * a.1) * x := by group⟩
            invFun := fun c =>
              ⟨a₀ * c.1, by
                have hc : x * c.1 = c.1 * x :=
                  Subgroup.mem_centralizer_iff.mp c.2 x (Set.mem_singleton x)
                have hconj : (a₀ * c.1) * x * (a₀ * c.1)⁻¹ = y := by
                  calc (a₀ * c.1) * x * (a₀ * c.1)⁻¹ = a₀ * (c.1 * x) * c.1⁻¹ * a₀⁻¹ := by group
                    _ = a₀ * (x * c.1) * c.1⁻¹ * a₀⁻¹ := by rw [hc]
                    _ = a₀ * x * a₀⁻¹ := by group
                    _ = y := ha₀
                rw [Finset.mem_filter, Finset.mem_filter]
                exact ⟨⟨Finset.mem_univ _, by rw [hconj]; exact hyinv⟩, hconj⟩⟩
            left_inv := fun a => by apply Subtype.ext; dsimp only; group
            right_inv := fun c => by apply Subtype.ext; dsimp only; group }
        have heq := Fintype.card_congr e; rwa [Fintype.card_coe] at heq
      exact hfib
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, ⟨⟨a, rfl⟩, ha.2⟩⟩
  have h2 : A.card ≤ N.card * Fintype.card (Subgroup.centralizer ({t} : Set G)) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun a => a⁻¹ * t * a) (t := N)]
    · rw [← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro v _
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      by_cases hne : (A.filter (fun a => a⁻¹ * t * a = v)).Nonempty
      · rcases hne with ⟨a₀, ha₀⟩
        have ha₀' : a₀⁻¹ * t * a₀ = v := (Finset.mem_filter.mp ha₀).2
        let f : { a // a ∈ A.filter (fun a => a⁻¹ * t * a = v) } →
            Subgroup.centralizer ({t} : Set G) :=
          fun a =>
            ⟨a.1 * a₀⁻¹, by
              have ha : a.1⁻¹ * t * a.1 = v := (Finset.mem_filter.mp a.2).2
              rw [Subgroup.mem_centralizer_iff]
              intro z hz
              rw [Set.mem_singleton_iff.mp hz]
              have h3 : a.1⁻¹ * t * a.1 = a₀⁻¹ * t * a₀ := ha.trans ha₀'.symm
              calc t * (a.1 * a₀⁻¹) = a.1 * (a.1⁻¹ * t * a.1) * a₀⁻¹ := by group
                _ = a.1 * (a₀⁻¹ * t * a₀) * a₀⁻¹ := by rw [h3]
                _ = (a.1 * a₀⁻¹) * t := by group⟩
        have hf : Function.Injective f := by
          intro a b hab
          apply Subtype.ext
          exact mul_right_cancel (congrArg Subtype.val hab)
        have hle := Fintype.card_le_of_injective f hf
        rwa [Fintype.card_coe] at hle
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.card_empty]
        exact Nat.zero_le _
    · intro a ha
      have ha' : t * (a * x * a⁻¹) * t⁻¹ = (a * x * a⁻¹)⁻¹ := (Finset.mem_filter.mp ha).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      calc (a⁻¹ * t * a) * x * (a⁻¹ * t * a)⁻¹
          = a⁻¹ * (t * (a * x * a⁻¹) * t⁻¹) * a := by group
        _ = a⁻¹ * (a * x * a⁻¹)⁻¹ * a := by rw [ha']
        _ = x⁻¹ := by group
  have hN : N.card ≤ Fintype.card (Subgroup.centralizer ({x} : Set G)) :=
    card_inverting_le_centralizer x
  have hcx_pos : 0 < Fintype.card (Subgroup.centralizer ({x} : Set G)) := Fintype.card_pos
  have hmul : Y.card * Fintype.card (Subgroup.centralizer ({x} : Set G)) ≤
      Fintype.card (Subgroup.centralizer ({t} : Set G)) *
        Fintype.card (Subgroup.centralizer ({x} : Set G)) := by
    calc Y.card * Fintype.card (Subgroup.centralizer ({x} : Set G))
        = A.card := h1.symm
      _ ≤ N.card * Fintype.card (Subgroup.centralizer ({t} : Set G)) := h2
      _ ≤ Fintype.card (Subgroup.centralizer ({x} : Set G)) *
            Fintype.card (Subgroup.centralizer ({t} : Set G)) := Nat.mul_le_mul_right _ hN
      _ = Fintype.card (Subgroup.centralizer ({t} : Set G)) *
            Fintype.card (Subgroup.centralizer ({x} : Set G)) := mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hmul hcx_pos

/-- Cardinality of the conjugacy class of `x` equals the index of `C_G(x)`. -/
lemma card_conjClass_eq_index {G : Type} [Group G] [Fintype G] (x : G) :
    (Finset.univ.filter (fun y : G => ∃ a : G, a * x * a⁻¹ = y)).card =
      (Subgroup.centralizer ({x} : Set G)).index := by
  set C := Finset.univ.filter (fun y : G => ∃ a : G, a * x * a⁻¹ = y)
  have hlag := Subgroup.card_mul_index (Subgroup.centralizer ({x} : Set G))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlag
  have hfib : Fintype.card G = C.card * Fintype.card (Subgroup.centralizer ({x} : Set G)) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := fun a : G => a * x * a⁻¹) (t := C)]
    · rw [← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨a₀, ha₀⟩
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      let e : { a : G // a ∈ Finset.univ.filter (fun a => a * x * a⁻¹ = y) } ≃
          Subgroup.centralizer ({x} : Set G) :=
        { toFun := fun a =>
            ⟨a₀⁻¹ * a.1, by
              have ha : a.1 * x * a.1⁻¹ = y := (Finset.mem_filter.mp a.2).2
              rw [Subgroup.mem_centralizer_iff]
              intro z hz
              rw [Set.mem_singleton_iff.mp hz]
              have h2 : a.1 * x * a.1⁻¹ = a₀ * x * a₀⁻¹ := ha.trans ha₀.symm
              calc x * (a₀⁻¹ * a.1) = a₀⁻¹ * (a₀ * x * a₀⁻¹) * a.1 := by group
                _ = a₀⁻¹ * (a.1 * x * a.1⁻¹) * a.1 := by rw [← h2]
                _ = (a₀⁻¹ * a.1) * x := by group⟩
          invFun := fun c =>
            ⟨a₀ * c.1, by
              have hc : x * c.1 = c.1 * x :=
                Subgroup.mem_centralizer_iff.mp c.2 x (Set.mem_singleton x)
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              calc (a₀ * c.1) * x * (a₀ * c.1)⁻¹ = a₀ * (c.1 * x) * c.1⁻¹ * a₀⁻¹ := by group
                _ = a₀ * (x * c.1) * c.1⁻¹ * a₀⁻¹ := by rw [hc]
                _ = a₀ * x * a₀⁻¹ := by group
                _ = y := ha₀⟩
          left_inv := fun a => by apply Subtype.ext; dsimp only; group
          right_inv := fun c => by apply Subtype.ext; dsimp only; group }
      have heq := Fintype.card_congr e; rwa [Fintype.card_coe] at heq
    · intro a _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ⟨a, rfl⟩⟩
  have hpos : 0 < Fintype.card (Subgroup.centralizer ({x} : Set G)) := Fintype.card_pos
  have heq : C.card * Fintype.card (Subgroup.centralizer ({x} : Set G)) =
      (Subgroup.centralizer ({x} : Set G)).index *
        Fintype.card (Subgroup.centralizer ({x} : Set G)) := by
    rw [← hfib, mul_comm, hlag]
  exact Nat.eq_of_mul_eq_mul_right hpos heq

/-- Brauer-Fowler Part 1: if `2 * |C_G(t)| ≤ |G|`, there exists `x ≠ 1` with `[G : C_G(x)] < 2 * n^2`. -/
lemma part1 {G : Type} [Group G] [Fintype G] (t : G) (ht2 : t * t = 1) (ht1 : t ≠ 1)
    (h2n : 2 * Fintype.card (Subgroup.centralizer ({t} : Set G)) ≤ Fintype.card G) :
    ∃ x : G, x ≠ 1 ∧
      (Subgroup.centralizer ({x} : Set G)).index <
        2 * (Fintype.card (Subgroup.centralizer ({t} : Set G))) ^ 2 := by
  set n := Fintype.card (Subgroup.centralizer ({t} : Set G))
  set g := Fintype.card G
  have hn2 : 2 ≤ n := two_le_card_centralizer t ht1
  have ht_inv : t⁻¹ = t := inv_eq_of_mul_eq_one_left ht2
  by_contra hcontra
  push Not at hcontra
  -- Every `x ≠ 1` has `[G : C_G(x)] ≥ 2 * n^2`.
  have hlag_t : n * (Subgroup.centralizer ({t} : Set G)).index = g := by
    have h := Subgroup.card_mul_index (Subgroup.centralizer ({t} : Set G))
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  set K := Finset.univ.filter (fun u : G => ∃ a : G, a * t * a⁻¹ = u)
  set m := (Subgroup.centralizer ({t} : Set G)).index
  have hK_card : K.card = m := card_conjClass_eq_index t
  have hm_ge : 2 * n ^ 2 ≤ m := hcontra t ht1
  have htK : t ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ⟨1, by simp⟩⟩
  set K' := K.erase t
  have hK'_card : K'.card = m - 1 := by rw [Finset.card_erase_of_mem htK, hK_card]
  set A := K'.filter (fun u => Even (orderOf (t * u)))
  set B := K'.filter (fun u => ¬ Even (orderOf (t * u)))
  have hAB : A.card + B.card = m - 1 := by
    rw [Finset.card_filter_add_card_filter_not, hK'_card]
  -- Bound on `|A|`: each `u ∈ A` commutes with some `z ∈ C_G(t) \ {1}`.
  have hA_bound : 2 * n * A.card ≤ (n - 1) * m := by
    set Ct' := Finset.univ.filter (fun z : G => z ∈ Subgroup.centralizer ({t} : Set G) ∧ z ≠ 1)
    have hCt'_card : Ct'.card = n - 1 := by
      have h1 : (Finset.univ.filter (fun z : G => z ∈ Subgroup.centralizer ({t} : Set G))).card = n := by
        simpa [Fintype.card_coe] using
          (Fintype.card_subtype (fun z : G => z ∈ Subgroup.centralizer ({t} : Set G))).symm
      have hmem1 : (1 : G) ∈ Finset.univ.filter (fun z : G => z ∈ Subgroup.centralizer ({t} : Set G)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 1, Subgroup.one_mem _⟩
      have heq : Ct' = (Finset.univ.filter (fun z : G => z ∈ Subgroup.centralizer ({t} : Set G))).erase 1 := by
        ext z
        simp [Ct', and_comm]
      rw [heq, Finset.card_erase_of_mem hmem1, h1]
    have hcover : A ⊆ Ct'.biUnion (fun z => Finset.univ.filter (fun u : G => u ∈ Subgroup.centralizer ({z} : Set G))) := by
      intro u hu
      have huK' : u ∈ K' := (Finset.mem_filter.mp hu).1
      have heven : Even (orderOf (t * u)) := (Finset.mem_filter.mp hu).2
      have hut : u ≠ t := (Finset.mem_erase.mp huK').1
      have huK : u ∈ K := (Finset.mem_erase.mp huK').2
      rcases (Finset.mem_filter.mp huK).2 with ⟨a, ha⟩
      have hu2 : u * u = 1 := by
        rw [← ha]
        calc (a * t * a⁻¹) * (a * t * a⁻¹) = a * (t * t) * a⁻¹ := by group
          _ = 1 := by rw [ht2]; group
      have htu_ne1 : t * u ≠ 1 := by
        intro h1
        apply hut
        calc u = t * (t * u) := by rw [← mul_assoc, ht2, one_mul]
          _ = t := by rw [h1, mul_one]
      have hord_pos : 0 < orderOf (t * u) := orderOf_pos (t * u)
      rcases heven with ⟨r, hr⟩
      have hr_pos : 0 < r := by omega
      have hr_lt : r < orderOf (t * u) := by omega
      let z := (t * u) ^ r
      have hz_ne1 : z ≠ 1 := by
        intro hz1
        have hdvd := orderOf_dvd_of_pow_eq_one hz1
        have hle := Nat.le_of_dvd hr_pos hdvd
        omega
      have hz2 : z * z = 1 := by
        calc z * z = (t * u) ^ (r + r) := (pow_add (t * u) r r).symm
          _ = (t * u) ^ orderOf (t * u) := by rw [hr]
          _ = 1 := pow_orderOf_eq_one (t * u)
      have htu_inv : t * (t * u) * t⁻¹ = (t * u)⁻¹ := by
        rw [ht_inv]
        calc t * (t * u) * t = (t * t) * u * t := by group
          _ = u * t := by rw [ht2, one_mul]
          _ = u⁻¹ * t⁻¹ := by rw [ht_inv, inv_eq_of_mul_eq_one_left hu2]
          _ = (t * u)⁻¹ := (mul_inv_rev t u).symm
      have htz : t * z * t⁻¹ = z := by
        calc t * z * t⁻¹ = (t * (t * u) * t⁻¹) ^ r := conj_pow.symm
          _ = ((t * u)⁻¹) ^ r := by rw [htu_inv]
          _ = z⁻¹ := inv_pow (t * u) r
          _ = z := inv_eq_of_mul_eq_one_left hz2
      have huz : u * z * u⁻¹ = z := by
        have h1 : u * (t * u) * u⁻¹ = (t * u)⁻¹ := by
          have hu_inv : u⁻¹ = u := inv_eq_of_mul_eq_one_left hu2
          rw [hu_inv]
          calc u * (t * u) * u = u * t * (u * u) := by group
            _ = u * t := by rw [hu2, mul_one]
            _ = u⁻¹ * t⁻¹ := by rw [ht_inv, hu_inv]
            _ = (t * u)⁻¹ := (mul_inv_rev t u).symm
        calc u * z * u⁻¹ = (u * (t * u) * u⁻¹) ^ r := conj_pow.symm
          _ = ((t * u)⁻¹) ^ r := by rw [h1]
          _ = z⁻¹ := inv_pow (t * u) r
          _ = z := inv_eq_of_mul_eq_one_left hz2
      rw [Finset.mem_biUnion]
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_, hz_ne1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
      · rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        calc t * z = (t * z * t⁻¹) * t := by group
          _ = z * t := by rw [htz]
      · rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        calc z * u = (u * z * u⁻¹) * u := by rw [huz]
          _ = u * z := by group
    have hsum : A.card ≤ ∑ z ∈ Ct', Fintype.card (Subgroup.centralizer ({z} : Set G)) := by
      calc A.card
          ≤ (Ct'.biUnion (fun z => Finset.univ.filter (fun u : G => u ∈ Subgroup.centralizer ({z} : Set G)))).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ z ∈ Ct', (Finset.univ.filter (fun u : G => u ∈ Subgroup.centralizer ({z} : Set G))).card :=
            Finset.card_biUnion_le
        _ = ∑ z ∈ Ct', Fintype.card (Subgroup.centralizer ({z} : Set G)) := by
            apply Finset.sum_congr rfl
            intro z _
            simpa [Fintype.card_coe] using
              (Fintype.card_subtype (fun u : G => u ∈ Subgroup.centralizer ({z} : Set G))).symm
    have hmul_sum : 2 * n ^ 2 * A.card ≤ Ct'.card * g := by
      calc 2 * n ^ 2 * A.card
          ≤ 2 * n ^ 2 * ∑ z ∈ Ct', Fintype.card (Subgroup.centralizer ({z} : Set G)) :=
            Nat.mul_le_mul_left _ hsum
        _ = ∑ z ∈ Ct', 2 * n ^ 2 * Fintype.card (Subgroup.centralizer ({z} : Set G)) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ z ∈ Ct', g := by
            apply Finset.sum_le_sum
            intro z hz
            have hz1 : z ≠ 1 := (Finset.mem_filter.mp hz).2.2
            have hidx := hcontra z hz1
            have hlag_z : Fintype.card (Subgroup.centralizer ({z} : Set G)) *
                (Subgroup.centralizer ({z} : Set G)).index = g := by
              have h := Subgroup.card_mul_index (Subgroup.centralizer ({z} : Set G))
              rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
            calc 2 * n ^ 2 * Fintype.card (Subgroup.centralizer ({z} : Set G))
                ≤ (Subgroup.centralizer ({z} : Set G)).index *
                    Fintype.card (Subgroup.centralizer ({z} : Set G)) :=
                  Nat.mul_le_mul_right _ hidx
              _ = g := by rw [mul_comm]; exact hlag_z
        _ = Ct'.card * g := by rw [Finset.sum_const, smul_eq_mul]
    rw [hCt'_card, ← hlag_t] at hmul_sum
    have hn_pos : 0 < n := by omega
    have hmul' : (2 * n * A.card) * n ≤ ((n - 1) * m) * n := by
      calc (2 * n * A.card) * n = 2 * n ^ 2 * A.card := by ring
        _ ≤ (n - 1) * (n * m) := hmul_sum
        _ = ((n - 1) * m) * n := by ring
    exact Nat.le_of_mul_le_mul_right hmul' hn_pos
  -- Bound on `|B|`: map `u ∈ B` to `t * u`, which is inverted by `t` and ≠ 1.
  have hB_bound : 2 * n * B.card ≤ n * m - 1 := by
    -- Image `S = {t * u | u ∈ B}` has size `|B|` and lies in `G \ {1}`.
    set S := B.image (fun u => t * u)
    have hS_card : S.card = B.card := by
      apply Finset.card_image_of_injective
      intro u₁ u₂ h
      exact mul_left_cancel h
    -- Partition `S` by conjugacy classes: `cls y := {z | ∃ a, a * y * a⁻¹ = z}`.
    let cls : G → Finset G := fun y => Finset.univ.filter (fun z : G => ∃ a : G, a * y * a⁻¹ = z)
    set Cs := S.image cls
    -- Each class `c ∈ Cs` is contained in `G \ {1}` and has size ≥ `2 * n^2`.
    -- Also `|c ∩ S| ≤ n`.
    have hS_le : S.card ≤ Cs.card * n := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := cls) (t := Cs)
        (fun y hy => Finset.mem_image_of_mem cls hy)]
      rw [← smul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨y₀, hy₀S, rfl⟩
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      have hsub : S.filter (fun y => cls y = cls y₀) ⊆
          Finset.univ.filter (fun y : G => (∃ a : G, a * y₀ * a⁻¹ = y) ∧ t * y * t⁻¹ = y⁻¹) := by
        intro y hy
        have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
        have hceq : cls y = cls y₀ := (Finset.mem_filter.mp hy).2
        have hy_cls : y ∈ cls y₀ := by
          rw [← hceq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨1, by simp⟩⟩
        rcases Finset.mem_image.mp hyS with ⟨u, huB, rfl⟩
        have huK : u ∈ K := (Finset.mem_erase.mp (Finset.mem_filter.mp huB).1).2
        rcases (Finset.mem_filter.mp huK).2 with ⟨a, ha⟩
        have hu2 : u * u = 1 := by
          rw [← ha]
          calc (a * t * a⁻¹) * (a * t * a⁻¹) = a * (t * t) * a⁻¹ := by group
            _ = 1 := by rw [ht2]; group
        have hinv : t * (t * u) * t⁻¹ = (t * u)⁻¹ := by
          rw [ht_inv]
          calc t * (t * u) * t = (t * t) * u * t := by group
            _ = u * t := by rw [ht2, one_mul]
            _ = u⁻¹ * t⁻¹ := by rw [ht_inv, inv_eq_of_mul_eq_one_left hu2]
            _ = (t * u)⁻¹ := (mul_inv_rev t u).symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(Finset.mem_filter.mp hy_cls).2, hinv⟩⟩
      exact (Finset.card_le_card hsub).trans (card_conj_inverted_le t y₀)
    -- Pairwise disjointness of distinct conjugacy classes in `Cs`.
    have hdisj : (Cs : Set (Finset G)).PairwiseDisjoint id := by
      intro c₁ hc₁ c₂ hc₂ hne
      rcases Finset.mem_image.mp hc₁ with ⟨y₁, _, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨y₂, _, rfl⟩
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz₁ hz₂
      apply hne
      rcases (Finset.mem_filter.mp hz₁).2 with ⟨a₁, ha₁⟩
      rcases (Finset.mem_filter.mp hz₂).2 with ⟨a₂, ha₂⟩
      ext w
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨a * a₁⁻¹ * a₂, ?_⟩
        have h12 : a₁⁻¹ * a₂ * y₂ * (a₁⁻¹ * a₂)⁻¹ = y₁ := by
          calc a₁⁻¹ * a₂ * y₂ * (a₁⁻¹ * a₂)⁻¹ = a₁⁻¹ * (a₂ * y₂ * a₂⁻¹) * a₁ := by group
            _ = a₁⁻¹ * (a₁ * y₁ * a₁⁻¹) * a₁ := by rw [ha₂, ← ha₁]
            _ = y₁ := by group
        calc (a * a₁⁻¹ * a₂) * y₂ * (a * a₁⁻¹ * a₂)⁻¹
            = a * (a₁⁻¹ * a₂ * y₂ * (a₁⁻¹ * a₂)⁻¹) * a⁻¹ := by group
          _ = a * y₁ * a⁻¹ := by rw [h12]
      · rintro ⟨a, rfl⟩
        refine ⟨a * a₂⁻¹ * a₁, ?_⟩
        have h21 : a₂⁻¹ * a₁ * y₁ * (a₂⁻¹ * a₁)⁻¹ = y₂ := by
          calc a₂⁻¹ * a₁ * y₁ * (a₂⁻¹ * a₁)⁻¹ = a₂⁻¹ * (a₁ * y₁ * a₁⁻¹) * a₂ := by group
            _ = a₂⁻¹ * (a₂ * y₂ * a₂⁻¹) * a₂ := by rw [ha₁, ← ha₂]
            _ = y₂ := by group
        calc (a * a₂⁻¹ * a₁) * y₁ * (a * a₂⁻¹ * a₁)⁻¹
            = a * (a₂⁻¹ * a₁ * y₁ * (a₂⁻¹ * a₁)⁻¹) * a⁻¹ := by group
          _ = a * y₂ * a⁻¹ := by rw [h21]
    have h1_notmem : (1 : G) ∉ Cs.biUnion id := by
      rw [Finset.mem_biUnion]
      rintro ⟨c, hc, h1c⟩
      rcases Finset.mem_image.mp hc with ⟨y, hyS, rfl⟩
      rcases Finset.mem_image.mp hyS with ⟨u, huB, rfl⟩
      have hut : u ≠ t := (Finset.mem_erase.mp (Finset.mem_filter.mp huB).1).1
      rcases (Finset.mem_filter.mp h1c).2 with ⟨a, ha⟩
      have htu1 : t * u = 1 := by
        calc t * u = a⁻¹ * (a * (t * u) * a⁻¹) * a := by group
          _ = 1 := by rw [ha]; group
      apply hut
      calc u = t * (t * u) := by rw [← mul_assoc, ht2, one_mul]
        _ = t := by rw [htu1, mul_one]
    have hunion_le : (Cs.biUnion id).card ≤ g - 1 := by
      have hsub : Cs.biUnion id ⊆ Finset.univ.erase 1 := by
        intro z hz
        exact Finset.mem_erase.mpr ⟨fun h => h1_notmem (h ▸ hz), Finset.mem_univ z⟩
      calc (Cs.biUnion id).card ≤ (Finset.univ.erase (1 : G)).card := Finset.card_le_card hsub
        _ = g - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ]
    have hCs_mul : Cs.card * (2 * n ^ 2) ≤ g - 1 := by
      calc Cs.card * (2 * n ^ 2)
          = ∑ _c ∈ Cs, 2 * n ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ c ∈ Cs, c.card := by
            apply Finset.sum_le_sum
            intro c hc
            rcases Finset.mem_image.mp hc with ⟨y, hyS, rfl⟩
            rcases Finset.mem_image.mp hyS with ⟨u, huB, rfl⟩
            have hut : u ≠ t := (Finset.mem_erase.mp (Finset.mem_filter.mp huB).1).1
            have htu_ne1 : t * u ≠ 1 := by
              intro h1
              apply hut
              calc u = t * (t * u) := by rw [← mul_assoc, ht2, one_mul]
                _ = t := by rw [h1, mul_one]
            rw [card_conjClass_eq_index (t * u)]
            exact hcontra (t * u) htu_ne1
        _ = (Cs.biUnion id).card := (Finset.card_biUnion hdisj).symm
        _ ≤ g - 1 := hunion_le
    calc 2 * n * B.card
        = 2 * n * S.card := by rw [hS_card]
      _ ≤ 2 * n * (Cs.card * n) := Nat.mul_le_mul_left _ hS_le
      _ = Cs.card * (2 * n ^ 2) := by ring
      _ ≤ g - 1 := hCs_mul
      _ = n * m - 1 := by rw [hlag_t]
  -- Combine `hA_bound` and `hB_bound` for contradiction!
  have hcomb : 2 * n * (m - 1) ≤ (n - 1) * m + (n * m - 1) := by
    calc 2 * n * (m - 1) = 2 * n * (A.card + B.card) := by rw [hAB]
      _ = 2 * n * A.card + 2 * n * B.card := mul_add _ _ _
      _ ≤ (n - 1) * m + (n * m - 1) := add_le_add hA_bound hB_bound
  have hm_pos : 1 ≤ m := by nlinarith
  have hnm_pos : 1 ≤ n * m := by nlinarith
  zify [hm_pos, hnm_pos, (show 1 ≤ n by omega)] at hcomb
  nlinarith

/-- Brauer-Fowler Part 2: for a finite simple group `G` with involution `t`, `|G| ≤ (2 * n^2)!`. -/
lemma part2 {G : Type} [Group G] [Fintype G] [IsSimpleGroup G] (t : G) (ht2 : t * t = 1)
    (ht1 : t ≠ 1) :
    Fintype.card G ≤ (2 * (Fintype.card (Subgroup.centralizer ({t} : Set G))) ^ 2).factorial := by
  set n := Fintype.card (Subgroup.centralizer ({t} : Set G))
  have hn2 : 2 ≤ n := two_le_card_centralizer t ht1
  by_cases h2n : 2 * n ≤ Fintype.card G
  · rcases part1 t ht2 ht1 h2n with ⟨x, hx1, hidx⟩
    set H := Subgroup.centralizer ({x} : Set G)
    by_cases hHtop : H = ⊤
    · -- `x` is central, so `center G = ⊤` by simplicity, hence `G` is abelian and `n = |G|`.
      have hxZ : x ∈ Subgroup.center G := by
        rw [Subgroup.mem_center_iff]
        intro g
        have hg : g ∈ H := hHtop ▸ Subgroup.mem_top g
        exact (Subgroup.mem_centralizer_iff.mp hg x (Set.mem_singleton x)).symm
      have hZ_ne : Subgroup.center G ≠ ⊥ := by
        intro hbot
        apply hx1
        have := hbot ▸ hxZ
        exact Subgroup.mem_bot.mp this
      have hZ_top : Subgroup.center G = ⊤ :=
        (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance).resolve_left hZ_ne
      have ht_top : Subgroup.centralizer ({t} : Set G) = ⊤ := by
        rw [eq_top_iff]
        intro g _
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        have hgZ : g ∈ Subgroup.center G := hZ_top ▸ Subgroup.mem_top g
        exact Subgroup.mem_center_iff.mp hgZ t
      have hng : n = Fintype.card G := by
        have h := Subgroup.card_mul_index (Subgroup.centralizer ({t} : Set G))
        have hidx1 : (Subgroup.centralizer ({t} : Set G)).index = 1 := by
          rw [ht_top, Subgroup.index_top]
        rw [hidx1, mul_one, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
        exact h
      rw [← hng]
      exact le_trans (by nlinarith) (Nat.self_le_factorial (2 * n ^ 2))
    · -- `H ≠ ⊤`, so the left-multiplication action on `G ⧸ H` is faithful!
      let φ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
      have hker_le : φ.ker ≤ H := by
        intro g hg
        have h1 : φ g (QuotientGroup.mk (1 : G) : G ⧸ H) = (QuotientGroup.mk (1 : G) : G ⧸ H) := by
          rw [MonoidHom.mem_ker.mp hg]
          rfl
        change (QuotientGroup.mk (g * 1) : G ⧸ H) = (QuotientGroup.mk (1 : G) : G ⧸ H) at h1
        rw [mul_one, QuotientGroup.eq] at h1
        simpa using h1
      have hker_ne : φ.ker ≠ ⊤ := fun htop => hHtop (top_le_iff.mp (htop ▸ hker_le))
      have hker_bot : φ.ker = ⊥ :=
        (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne
      have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
      have hle1 : Fintype.card G ≤ Fintype.card (Equiv.Perm (G ⧸ H)) :=
        Fintype.card_le_of_injective φ hinj
      have hcard_quot : Fintype.card (G ⧸ H) = H.index := by
        rw [← Nat.card_eq_fintype_card]
        exact Subgroup.index_eq_card H
      rw [Fintype.card_perm, hcard_quot] at hle1
      exact hle1.trans (Nat.factorial_le (le_of_lt hidx))
  · have hlt : Fintype.card G < 2 * n := Nat.lt_of_not_ge h2n
    exact le_trans (by nlinarith) (Nat.self_le_factorial (2 * n ^ 2))

end OMA.P_mo_287559

theorem OMA.solution : type_of% @OMA.S_mo_287559.main := by
  classical
  constructor
  · intro G _ _ t ht2 ht1
    dsimp only
    intro h2n
    letI : Fintype G := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h2n
    rw [Nat.card_eq_fintype_card]
    exact OMA.P_mo_287559.part1 t ht2 ht1 h2n
  · intro G _ _ _ t ht2 ht1
    dsimp only
    letI : Fintype G := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact OMA.P_mo_287559.part2 t ht2 ht1
