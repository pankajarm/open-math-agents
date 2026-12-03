import OMAStatements.S_mo_492094
import Mathlib

namespace OMA.P492094

open Set

theorem key {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ConnectedSpace Y]
    (A B : Set X) (C D : Set Y) (hCD : C ∪ D = univ) (hCD' : Disjoint C D)
    (hA : A.Nonempty) (hApc : IsPreconnected A) (hBpc : IsPreconnected B)
    (hb : (B ∩ closure A).Nonempty) (hC : Dense C) :
    IsConnected ((A ×ˢ C) ∪ (B ×ˢ D)) := by
  classical
  obtain ⟨a0, ha0⟩ := hA
  obtain ⟨b0, hb0B, hb0A⟩ := hb
  have hY : Nonempty Y := ConnectedSpace.toNonempty
  obtain ⟨c0, hc0⟩ := hC.nonempty
  refine ⟨⟨(a0, c0), Or.inl ⟨ha0, hc0⟩⟩, ?_⟩
  set S := (A ×ˢ C) ∪ (B ×ˢ D) with hS
  let row : Y → Set X := fun y => if y ∈ C then A else B
  have hD : ∀ y, y ∈ D ↔ y ∉ C := by
    intro y
    constructor
    · intro h h'
      exact Set.disjoint_left.1 hCD' h' h
    · intro h
      have : y ∈ C ∪ D := by rw [hCD]; trivial
      rcases this with h' | h'
      · exact absurd h' h
      · exact h'
  have mem : ∀ x y, (x, y) ∈ S ↔ x ∈ row y := by
    intro x y
    by_cases hy : y ∈ C
    · simp [S, row, hy, (hD y).not_left.mpr hy]
    · simp [S, row, hy, (hD y).2 hy]
  have rowne : ∀ y, (row y).Nonempty := by
    intro y
    by_cases hy : y ∈ C
    · simp only [row, hy, if_true]; exact ⟨a0, ha0⟩
    · simp only [row, hy, if_false]; exact ⟨b0, hb0B⟩
  have rowpc : ∀ y, IsPreconnected (row y) := by
    intro y
    by_cases hy : y ∈ C
    · simp only [row, hy, if_true]; exact hApc
    · simp only [row, hy, if_false]; exact hBpc
  intro U V hU hV hSUV hSU hSV
  by_contra hne
  -- generic facts for an ordered pair of opens
  have dich : ∀ W W' : Set (X × Y), IsOpen W → IsOpen W' → S ⊆ W ∪ W' →
      ¬ (S ∩ (W ∩ W')).Nonempty → ∀ y,
      (∀ x ∈ row y, (x, y) ∈ W) ∨ (∀ x ∈ row y, (x, y) ∈ W') := by
    intro W W' hW hW' hcov hdis y
    by_contra h
    push_neg at h
    obtain ⟨⟨x1, hx1, h1⟩, ⟨x2, hx2, h2⟩⟩ := h
    have hT : IsPreconnected ((fun x => (x, y)) '' row y) :=
      (rowpc y).image _ (continuous_id.prodMk continuous_const).continuousOn
    have hTS : (fun x => (x, y)) '' row y ⊆ S := by
      rintro _ ⟨x, hx, rfl⟩
      exact (mem x y).2 hx
    have hx1W' : (x1, y) ∈ W' := by
      rcases hcov ((mem x1 y).2 hx1) with h | h
      · exact absurd h h1
      · exact h
    have hx2W : (x2, y) ∈ W := by
      rcases hcov ((mem x2 y).2 hx2) with h | h
      · exact h
      · exact absurd h h2
    obtain ⟨z, hzT, hz⟩ := hT W W' hW hW' (hTS.trans hcov) ⟨_, ⟨x2, hx2, rfl⟩, hx2W⟩
      ⟨_, ⟨x1, hx1, rfl⟩, hx1W'⟩
    exact hdis ⟨z, hTS hzT, hz⟩
  have loc : ∀ W W' : Set (X × Y), IsOpen W → IsOpen W' → S ⊆ W ∪ W' →
      ¬ (S ∩ (W ∩ W')).Nonempty → ∀ y, (∀ x ∈ row y, (x, y) ∈ W) →
      ∃ N : Set Y, IsOpen N ∧ y ∈ N ∧ ∀ c ∈ N, c ∈ C → ∀ x ∈ row c, (x, c) ∈ W := by
    intro W W' hW hW' hcov hdis y hy
    have : ∃ x0 ∈ row y, ∃ u v, IsOpen u ∧ IsOpen v ∧ x0 ∈ u ∧ y ∈ v ∧ u ×ˢ v ⊆ W ∧
        (u ∩ A).Nonempty := by
      by_cases hyC : y ∈ C
      · have ha : a0 ∈ row y := by simp only [row, hyC, if_true]; exact ha0
        obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := isOpen_prod_iff.1 hW a0 y (hy a0 ha)
        exact ⟨a0, ha, u, v, hu, hv, hxu, hyv, huv, ⟨a0, hxu, ha0⟩⟩
      · have hb : b0 ∈ row y := by simp only [row, hyC, if_false]; exact hb0B
        obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := isOpen_prod_iff.1 hW b0 y (hy b0 hb)
        exact ⟨b0, hb, u, v, hu, hv, hxu, hyv, huv, mem_closure_iff.1 hb0A u hu hxu⟩
    obtain ⟨x0, -, u, v, hu, hv, hxu, hyv, huv, a, hau, haA⟩ := this
    refine ⟨v, hv, hyv, fun c hcv hcC => ?_⟩
    have haW : (a, c) ∈ W := huv ⟨hau, hcv⟩
    have hac : a ∈ row c := by simp only [row, hcC, if_true]; exact haA
    rcases dich W W' hW hW' hcov hdis c with h | h
    · exact h
    · exact absurd ⟨(a, c), (mem a c).2 hac, haW, h a hac⟩ hdis
  have hne' : ¬ (S ∩ (V ∩ U)).Nonempty := by
    rwa [Set.inter_comm V U]
  have hcov' : S ⊆ V ∪ U := by rwa [Set.union_comm V U]
  have excl : ∀ y, ¬ ((∀ x ∈ row y, (x, y) ∈ U) ∧ (∀ x ∈ row y, (x, y) ∈ V)) := by
    rintro y ⟨h1, h2⟩
    obtain ⟨x, hx⟩ := rowne y
    exact hne ⟨(x, y), (mem x y).2 hx, h1 x hx, h2 x hx⟩
  have openSide : ∀ W W' : Set (X × Y), IsOpen W → IsOpen W' → S ⊆ W ∪ W' →
      ¬ (S ∩ (W ∩ W')).Nonempty →
      IsOpen {y | ∀ x ∈ row y, (x, y) ∈ W} := by
    intro W W' hW hW' hcov hdis
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨N, hN, hyN, hNc⟩ := loc W W' hW hW' hcov hdis y hy
    refine ⟨N, fun y' hy'N => ?_, hN, hyN⟩
    rcases dich W W' hW hW' hcov hdis y' with h | h
    · exact h
    · have hdis' : ¬ (S ∩ (W' ∩ W)).Nonempty := by rwa [Set.inter_comm W' W]
      have hcov2 : S ⊆ W' ∪ W := by rwa [Set.union_comm W' W]
      obtain ⟨N', hN', hy'N', hN'c⟩ := loc W' W hW' hW hcov2 hdis' y' h
      obtain ⟨c, ⟨hcN, hcN'⟩, hcC⟩ := hC.inter_open_nonempty (N ∩ N') (hN.inter hN')
        ⟨y', hy'N, hy'N'⟩
      obtain ⟨x, hx⟩ := rowne c
      exact absurd ⟨(x, c), (mem x c).2 hx, hNc c hcN hcC x hx, hN'c c hcN' hcC x hx⟩ hdis
  have oU := openSide U V hU hV hSUV hne
  have oV := openSide V U hV hU hcov' hne'
  have hcl : IsClopen {y | ∀ x ∈ row y, (x, y) ∈ U} := by
    refine ⟨?_, oU⟩
    have : {y | ∀ x ∈ row y, (x, y) ∈ U}ᶜ = {y | ∀ x ∈ row y, (x, y) ∈ V} := by
      ext y
      simp only [mem_compl_iff, mem_setOf_eq]
      constructor
      · intro h
        rcases dich U V hU hV hSUV hne y with h' | h'
        · exact absurd h' h
        · exact h'
      · intro h h'
        exact excl y ⟨h', h⟩
    rw [← isOpen_compl_iff, this]
    exact oV
  rcases isClopen_iff.1 hcl with h | h
  · obtain ⟨⟨x, y⟩, hpS, hpU⟩ := hSU
    rcases dich U V hU hV hSUV hne y with h' | h'
    · have : y ∈ ({y | ∀ x ∈ row y, (x, y) ∈ U} : Set Y) := h'
      rw [h] at this
      exact this
    · exact hne ⟨(x, y), hpS, hpU, h' x ((mem x y).1 hpS)⟩
  · obtain ⟨⟨x, y⟩, hpS, hpV⟩ := hSV
    have : y ∈ ({y | ∀ x ∈ row y, (x, y) ∈ U} : Set Y) := by rw [h]; trivial
    exact hne ⟨(x, y), hpS, this x ((mem x y).1 hpS), hpV⟩

end OMA.P492094

theorem OMA.solution : type_of% @OMA.S_mo_492094.main := by
  intro X Y _ _ _ A B C D hAB hAB' hCD hCD' hA hApc hBpc hb hC hD
  refine ⟨OMA.P492094.key A B C D hCD hCD' hA hApc hBpc hb hC, ?_⟩
  exact OMA.P492094.key A B D C (by rw [Set.union_comm]; exact hCD) hCD'.symm hA hApc hBpc hb hD

