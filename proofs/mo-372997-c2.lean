import OMAStatements.S_mo_372997_c2
import Mathlib

namespace OMA.S_mo_372997_c2

open Polynomial


theorem np2 (c : ℤ) : nonPrim 2 (X ^ 2 + C c * X + 1) = X ^ 2 + X := by
  have h0 : (X ^ 2 + C c * X + 1 : ℤ[X]).coeff 0 = 1 := by simp
  have h1 : (X ^ 2 + C c * X + 1 : ℤ[X]).coeff 1 = c := by simp [coeff_X_pow, coeff_one]
  simp only [nonPrim, show 2 / 2 + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [h0, h1, if_true, one_ne_zero, if_false, Nat.sub_self, map_sub, map_one, map_zero]
  ring

theorem np1 : nonPrim 1 (X + 1) = X := by
  have h0 : (X + 1 : ℤ[X]).coeff 0 = 1 := by simp
  simp only [nonPrim, show 1 / 2 + 1 = 1 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [h0, if_true, map_sub, map_one, map_zero]
  ring

theorem star (S S' : Surface) (A : Finset ℕ) (v : ℕ) (h : IsStar S S' A v) :
    fibre S S' = X ^ 2 + C ((A.card : ℤ) - 2) * X + 1 ∧ hPoly S' - hPoly S = X ^ 2 + X := by
  obtain ⟨hA, hv, hV, hE, hF⟩ := h
  have hvA : v ∉ A := fun h => hv (S.face_sub A hA h)
  have dE : Disjoint S.edges (A.image (fun a => ({v, a} : Finset ℕ))) := by
    rw [Finset.disjoint_right]
    intro e he hS
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 he
    exact hv (S.edge_sub _ hS (by simp))
  have cE : (A.image (fun a => ({v, a} : Finset ℕ))).card = A.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have : a ∈ ({v, b} : Finset ℕ) := by
      have h2 : ({v, a} : Finset ℕ) = {v, b} := hab
      rw [← h2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | h
    · exact absurd ha hvA
    · exact h
  have dF0 : Disjoint S.faces ((S.edges.filter (· ⊆ A)).image (insert v)) := by
    rw [Finset.disjoint_right]
    intro e he hS
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 he
    exact hv (S.face_sub _ hS (by simp))
  have dF : Disjoint (S.faces.erase A) ((S.edges.filter (· ⊆ A)).image (insert v)) :=
    Finset.disjoint_of_subset_left (Finset.erase_subset _ _) dF0
  have inj : Set.InjOn (insert v : Finset ℕ → Finset ℕ) (S.edges.filter (· ⊆ A) : Finset _) := by
    intro e he e' he' hee
    have h1 : v ∉ e := fun h => hvA ((Finset.mem_filter.1 he).2 h)
    have h2 : v ∉ e' := fun h => hvA ((Finset.mem_filter.1 he').2 h)
    rw [← Finset.erase_insert h1, ← Finset.erase_insert h2]
    exact congrArg (fun s => Finset.erase s v) hee
  have cF : ((S.edges.filter (· ⊆ A)).image (insert v)).card = A.card := by
    rw [Finset.card_image_of_injOn inj, (S.polygon A hA).2]
  constructor
  · have e1 : S'.verts \ S.verts = {v} := by
      rw [hV]; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro rfl; exact ⟨Or.inl rfl, hv⟩
    have e2 : S'.edges \ S.edges = A.image (fun a => ({v, a} : Finset ℕ)) := by
      rw [hE, Finset.union_sdiff_left]; exact sdiff_eq_left.2 dE.symm
    have e3 : S'.faces \ S.faces = (S.edges.filter (· ⊆ A)).image (insert v) := by
      rw [hF, Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.2 (Finset.erase_subset _ _),
        Finset.empty_union]
      exact sdiff_eq_left.2 dF0.symm
    rw [fibre, e1, e2, e3, cE, cF]
    simp only [Finset.card_singleton, map_sub, C_ofNat, map_natCast]
    push_cast; ring
  · have s : ∑ B ∈ S'.faces, gPoly B.card = ∑ B ∈ S.faces, gPoly B.card - gPoly A.card + A.card := by
      have t : ∑ e ∈ S.edges.filter (· ⊆ A), gPoly (insert v e).card = (A.card : ℤ[X]) := by
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ[X]))]
        · rw [Finset.sum_const, (S.polygon A hA).2]; simp
        · intro e he
          have h1 : v ∉ e := fun h => hvA ((Finset.mem_filter.1 he).2 h)
          rw [Finset.card_insert_of_notMem h1, S.edge_card e (Finset.mem_filter.1 he).1]
          simp [gPoly]
      rw [hF, Finset.sum_union dF, ← Finset.sum_erase_add _ _ hA, Finset.sum_image inj, t]
      ring
    rw [hPoly, hPoly, s, hV, hE, Finset.card_union_of_disjoint dE, cE, Finset.card_insert_of_notMem hv]
    simp only [gPoly, map_sub, C_ofNat, map_natCast]
    push_cast; ring

theorem cut (S S' : Surface) (A B D : Finset ℕ) (a b : ℕ) (h : IsCut S S' A B D a b) :
    fibre S S' = X + 1 ∧ hPoly S' - hPoly S = 0 := by
  obtain ⟨hA, hab, hU, hI, hE0, hB, hD, hV, hE, hF⟩ := h
  have hBD : B ≠ D := by
    rintro rfl
    rw [Finset.union_self] at hU; exact hB (hU ▸ hA)
  have card : B.card + D.card = A.card + 2 := by
    rw [← hU, ← Finset.card_pair hab, ← hI, Finset.card_union_add_card_inter]
  have n1 : D ∉ S.faces.erase A := fun h => hD (Finset.mem_of_mem_erase h)
  have n2 : B ∉ insert D (S.faces.erase A) := by
    rw [Finset.mem_insert]; rintro (h | h)
    · exact hBD h
    · exact hB (Finset.mem_of_mem_erase h)
  constructor
  · have e1 : S'.verts \ S.verts = ∅ := by rw [hV]; simp
    have e2 : S'.edges \ S.edges = {{a, b}} := by
      rw [hE]; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · tauto
      · rintro rfl; exact ⟨Or.inl rfl, hE0⟩
    have e3 : S'.faces \ S.faces = {B, D} := by
      rw [hF]; ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · tauto
      · rintro (rfl | rfl) <;> tauto
    rw [fibre, e1, e2, e3, Finset.card_pair hBD]
    simp only [Finset.card_singleton, Finset.card_empty]
    push_cast; ring
  · have c2 : (B.card : ℤ[X]) + D.card = A.card + 2 := by exact_mod_cast congrArg (Nat.cast : ℕ → ℤ[X]) card
    rw [hPoly, hPoly, hV, hE, hF, Finset.card_insert_of_notMem hE0, Finset.sum_insert n2,
      Finset.sum_insert n1, ← Finset.sum_erase_add _ _ hA]
    simp only [gPoly, map_sub, C_ofNat, map_natCast]
    push_cast; linear_combination X * c2

def cubeStar : Surface where
  verts := insert 8 cube.verts
  edges := cube.edges ∪ Finset.image (fun a => {8, a}) {0, 1, 2, 3}
  faces := cube.faces.erase {0, 1, 2, 3} ∪ (cube.edges.filter (· ⊆ {0, 1, 2, 3})).image (insert 8)
  edge_card := by decide
  edge_sub := by decide
  face_sub := by decide
  polygon := by decide

def cubeCut : Surface where
  verts := cube.verts
  edges := insert {0, 2} cube.edges
  faces := insert {0, 1, 2} (insert {0, 2, 3} (cube.faces.erase {0, 1, 2, 3}))
  edge_card := by decide
  edge_sub := by decide
  face_sub := by decide
  polygon := by decide

theorem sol : type_of% @OMA.S_mo_372997_c2.main := by
  refine ⟨fun S S' A v h => ?_, fun S S' A B D a b h => ?_, ⟨cubeStar, ?_⟩, ⟨cubeCut, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := star S S' A v h
    rw [h2, h1, np2]
    exact ⟨rfl, rfl, by ring⟩
  · obtain ⟨h1, h2⟩ := cut S S' A B D a b h
    rw [h2, h1, np1]
    exact ⟨rfl, rfl, rfl, by rw [mul_one]; exact X_ne_zero.symm⟩
  · exact ⟨by decide, by decide, rfl, rfl, rfl⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

end OMA.S_mo_372997_c2

theorem OMA.solution : type_of% @OMA.S_mo_372997_c2.main := OMA.S_mo_372997_c2.sol
