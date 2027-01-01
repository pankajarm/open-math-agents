import OMAStatements.S_mo_466864_c2
import Mathlib

namespace W466864
open OMA.S_mo_466864_c2 Classical

variable {G : Type} [Group G]

private noncomputable def cl (x : G × G) : Quotient (simConj G) :=
  if h : Commute x.1 x.2 then Quotient.mk (simConj G) ⟨x, h⟩ else Quotient.mk (simConj G) ⟨(1, 1), Commute.one_left 1⟩

private lemma cl_eq {x y : G × G} (hx : Commute x.1 x.2) (hy : Commute y.1 y.2) (h : cl x = cl y) :
    ∃ k : G, k * x.1 * k⁻¹ = y.1 ∧ k * x.2 * k⁻¹ = y.2 := by
  rw [cl, cl, dif_pos hx, dif_pos hy] at h
  exact Quotient.exact h

private lemma cen {z k : G} (hz : z ∈ Subgroup.center G) : k * z * k⁻¹ = z := by
  rw [Subgroup.mem_center_iff.1 hz k, mul_inv_cancel_right]

private lemma bound [Finite G] [DecidablePred fun g : G => g ∉ Subgroup.center G] (R : Finset G) (hR : ∀ g : G, ∃! a, a ∈ R ∧ IsConj g a) :
    Nat.card (Subgroup.center G) * R.card + ∑ g ∈ R.filter (· ∉ Subgroup.center G), orderOf g ≤ rank G := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (Quotient (simConj G))
  have uq : ∀ a ∈ R, ∀ b ∈ R, IsConj a b → a = b := fun a ha b hb h =>
    (hR a).unique ⟨ha, IsConj.refl a⟩ ⟨hb, h⟩
  let Z : Finset G := Finset.univ.filter (· ∈ Subgroup.center G)
  have hZ : Nat.card (Subgroup.center G) = Z.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let T : Finset ((G × G) ⊕ (Σ _ : G, ℕ)) :=
    (Z ×ˢ R).disjSum ((R.filter (· ∉ Subgroup.center G)).sigma fun g => Finset.range (orderOf g))
  have hT : T.card = Z.card * R.card + ∑ g ∈ R.filter (· ∉ Subgroup.center G), orderOf g := by
    simp [T, Finset.card_disjSum, Finset.card_sigma]
  rw [hZ]
  refine le_trans (le_of_eq hT.symm) ?_
  rw [rank, Nat.card_eq_fintype_card]
  let f : (G × G) ⊕ (Σ _ : G, ℕ) → Quotient (simConj G) := Sum.elim cl fun s => cl (s.1, s.1 ^ s.2)
  refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
  have cz : ∀ z ∈ Subgroup.center G, ∀ a, Commute z a := fun z hz a => (Subgroup.mem_center_iff.1 hz a).symm
  have cp : ∀ (g : G) (i : ℕ), Commute g (g ^ i) := fun g i => Commute.self_pow g i
  rintro (⟨z, a⟩ | ⟨g, i⟩) hx (⟨z', a'⟩ | ⟨g', i'⟩) hy h
  · simp [T, Z] at hx hy
    obtain ⟨k, h1, h2⟩ := cl_eq (x := (z, a)) (y := (z', a')) (cz z hx.1 a) (cz z' hy.1 a') h
    have h1' : z = z' := (cen hx.1).symm.trans h1
    have h2' : a = a' := uq a hx.2 a' hy.2 (isConj_iff.2 ⟨k, h2⟩)
    rw [h1', h2']
  · simp [T, Z] at hx hy
    obtain ⟨k, h1, h2⟩ := cl_eq (x := (z, a)) (y := (g', g' ^ i')) (cz z hx.1 a) (cp _ _) h
    have h1' : z = g' := (cen hx.1).symm.trans h1
    exact absurd (h1' ▸ hx.1) hy.1.2
  · simp [T, Z] at hx hy
    obtain ⟨k, h1, h2⟩ := cl_eq (x := (z', a')) (y := (g, g ^ i)) (cz z' hy.1 a') (cp _ _) h.symm
    have h1' : z' = g := (cen hy.1).symm.trans h1
    exact absurd (h1' ▸ hy.1) hx.1.2
  · simp [T, Z] at hx hy
    obtain ⟨k, h1, h2⟩ := cl_eq (x := (g, g ^ i)) (y := (g', g' ^ i')) (cp _ _) (cp _ _) h
    have hg : g = g' := uq g hx.1.1 g' hy.1.1 (isConj_iff.2 ⟨k, h1⟩)
    subst hg
    simp only at h1 h2
    have h3 : g ^ i = g ^ i' := by
      rw [← h2, ← conj_pow, h1]
    have := pow_injOn_Iio_orderOf (x := g) hx.2 hy.2 h3
    rw [this]

private lemma strict [Finite G] {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G) : p < rank G := by
  have := Fintype.ofFinite G
  have := Fact.mk hp
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
  let R : Finset G := Finset.univ.image fun x : G => Quotient.out (s := IsConj.setoid G) (Quotient.mk (IsConj.setoid G) x)
  have hmk : ∀ x : G, IsConj x (Quotient.out (s := IsConj.setoid G) (Quotient.mk (IsConj.setoid G) x)) := fun x =>
    IsConj.symm (Quotient.mk_out (s := IsConj.setoid G) x)
  have hR : ∀ x : G, ∃! a, a ∈ R ∧ IsConj x a := by
    intro x
    refine ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), hmk x⟩, ?_⟩
    rintro b ⟨hb, hx⟩
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hb
    have : Quotient.mk (IsConj.setoid G) y = Quotient.mk (IsConj.setoid G) x :=
      Quotient.sound ((hmk y).trans hx.symm)
    simp only [this]
  have hb := bound R hR
  obtain ⟨a, ⟨ha, hga⟩, -⟩ := hR g
  obtain ⟨e, ⟨he, h1e⟩, -⟩ := hR 1
  have e1 : e = 1 := by
    obtain ⟨k, hk⟩ := isConj_iff.1 h1e
    rw [← hk]; group
  obtain ⟨k, hk⟩ := isConj_iff.1 hga
  have oa : orderOf a = p := by
    rw [← hk, ← hg]
    exact (MulAut.conj k).orderOf_eq g
  have hZ0 : 0 < Nat.card (Subgroup.center G) := Nat.card_pos
  by_cases hc : a ∈ Subgroup.center G
  · have h1 : p ≤ Nat.card (Subgroup.center G) := by
      refine Nat.le_of_dvd hZ0 ?_
      have := orderOf_dvd_natCard (⟨a, hc⟩ : Subgroup.center G)
      rwa [Subgroup.orderOf_mk, oa] at this
    have h2 : 2 ≤ R.card := by
      refine Finset.one_lt_card.2 ⟨a, ha, e, he, fun h => ?_⟩
      rw [h, e1, orderOf_one] at oa
      exact hp.one_lt.ne oa
    have h4 := hp.pos
    have h3 := Nat.mul_le_mul h1 h2
    have h5 := le_trans (Nat.le_add_right _ _) hb
    have h6 := h3.trans h5
    omega
  · have h1 : orderOf a ≤ ∑ g ∈ R.filter (· ∉ Subgroup.center G), orderOf g :=
      Finset.single_le_sum (f := fun g => orderOf g) (fun _ _ => Nat.zero_le _) (Finset.mem_filter.2 ⟨ha, hc⟩)
    have h2 : 0 < Nat.card (Subgroup.center G) * R.card := Nat.mul_pos hZ0 (Finset.card_pos.2 ⟨a, ha⟩)
    omega

end W466864

open W466864 OMA.S_mo_466864_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_466864_c2.main := by
  classical
  intro G _ _
  refine ⟨fun R hR => ?_, fun p hp hd => strict hp hd⟩
  have e : {g : G | g ∈ R ∧ g ∉ Subgroup.center G} = ↑(R.filter (· ∉ Subgroup.center G)) := by ext; simp
  rw [e, finsum_mem_coe_finset]
  convert bound R hR
