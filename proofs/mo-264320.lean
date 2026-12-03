import OMAStatements.S_mo_264320
import Mathlib

namespace OMA.W212b

open OMA.S_mo_264320
open scoped Classical Pointwise

theorem mem_edgeOrbit {n : ℕ} {g : G n} {e f : Chord n} :
    f ∈ edgeOrbit g e ↔ ∃ h ∈ Subgroup.zpowers g, h • e = f := by
  unfold edgeOrbit
  rw [Set.Finite.mem_toFinset, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨h, hh⟩, he⟩
    exact ⟨h, hh, he⟩
  · rintro ⟨h, hh, he⟩
    exact ⟨⟨h, hh⟩, he⟩

theorem self_mem_edgeOrbit {n : ℕ} (g : G n) (e : Chord n) : e ∈ edgeOrbit g e :=
  mem_edgeOrbit.mpr ⟨1, Subgroup.one_mem _, one_smul _ _⟩

theorem edgeOrbit_eq {n : ℕ} {g : G n} {e f : Chord n} (hf : f ∈ edgeOrbit g e) :
    edgeOrbit g f = edgeOrbit g e := by
  have hf' : f ∈ MulAction.orbit (Subgroup.zpowers g) e := by
    unfold edgeOrbit at hf
    rwa [Set.Finite.mem_toFinset] at hf
  ext x
  simp only [edgeOrbit, Set.Finite.mem_toFinset, MulAction.orbit_eq_iff.mpr hf']

theorem orbits_disjoint {n : ℕ} (g : G n) :
    ((edgeOrbits g : Finset (Finset (Chord n))) : Set (Finset (Chord n))).PairwiseDisjoint id := by
  intro O1 h1 O2 h2 hne
  simp only [edgeOrbits, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at h1 h2
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, rfl⟩ := h2
  rw [Function.onFun, id, id, Finset.disjoint_left]
  intro x hxa hxb
  exact hne ((edgeOrbit_eq hxa).symm.trans (edgeOrbit_eq hxb))

theorem stab {n : ℕ} {g : G n} {D : Finset (Chord n)} (hD : g • D = D) {e : Chord n}
    (he : e ∈ D) : edgeOrbit g e ⊆ D := by
  have hg : g ∈ MulAction.stabilizer (G n) D := MulAction.mem_stabilizer_iff.mpr hD
  intro f hf
  obtain ⟨h, hh, rfl⟩ := mem_edgeOrbit.mp hf
  have hh' : h • D = D :=
    MulAction.mem_stabilizer_iff.mp ((Subgroup.zpowers_le.mpr hg) hh)
  rw [← hh']
  exact Finset.smul_mem_smul_finset he

theorem closed_of_union {n : ℕ} {g : G n} {t : Finset (Finset (Chord n))}
    (ht : t ⊆ edgeOrbits g) : g • t.biUnion id = t.biUnion id := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.mp hx
    obtain ⟨O, hO, hyO⟩ := Finset.mem_biUnion.mp hy
    refine Finset.mem_biUnion.mpr ⟨O, hO, ?_⟩
    have hOE := ht hO
    simp only [edgeOrbits, Finset.mem_image, Finset.mem_univ, true_and] at hOE
    obtain ⟨a, rfl⟩ := hOE
    obtain ⟨h, hh, rfl⟩ := mem_edgeOrbit.mp hyO
    exact mem_edgeOrbit.mpr ⟨g * h, Subgroup.mul_mem _ (Subgroup.mem_zpowers g) hh, mul_smul _ _ _⟩
  · rw [Finset.card_smul_finset]

theorem ends_apply {n : ℕ} (e : Chord n) (v : V n) : ends e v = if v ∈ e.val then 1 else 0 := by
  unfold ends
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem allOnce_apply (n : ℕ) (v : V n) : allOnce n v = 1 := by
  unfold allOnce
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem diag_iff {n : ℕ} (D : Finset (Chord n)) :
    D ∈ diagrams n ↔ ∑ e ∈ D, ends e = allOnce n := by
  have key : ∀ v : V n, (∑ e ∈ D, ends e) v = (D.filter (fun e => v ∈ e.val)).card := by
    intro v
    rw [Finsupp.finsetSum_apply]
    simp only [ends_apply]
    rw [Finset.sum_boole]
    simp
  change (∀ v : V n, ∃! e : Chord n, e ∈ D ∧ v ∈ e.val) ↔ _
  rw [Finsupp.ext_iff]
  simp only [key, allOnce_apply, Finset.card_eq_one_iff_existsUnique, Finset.mem_filter]

theorem coeff_eq {n : ℕ} (g : G n) : fixedCoefficient g =
    ((edgeOrbits g).powerset.filter (fun t => ∑ O ∈ t, ∑ e ∈ O, ends e = allOnce n)).card := by
  unfold fixedCoefficient
  rw [Finset.prod_one_add, MvPolynomial.coeff_sum]
  simp only [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole]
  simp

theorem fixed_count {n : ℕ} (g : G n) :
    ((edgeOrbits g).powerset.filter (fun t => ∑ O ∈ t, ∑ e ∈ O, ends e = allOnce n)).card =
    (Finset.univ.filter (fun D : Finset (Chord n) => D ∈ diagrams n ∧ g • D = D)).card := by
  have hsum : ∀ t, t ⊆ edgeOrbits g →
      ∑ O ∈ t, ∑ e ∈ O, ends e = ∑ e ∈ t.biUnion id, ends e := by
    intro t ht
    rw [Finset.sum_biUnion ((orbits_disjoint g).subset (by exact_mod_cast ht))]
    rfl
  apply Finset.card_bij (fun t _ => t.biUnion id)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_powerset] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(diag_iff _).mpr ?_, closed_of_union ht.1⟩
    rw [← hsum t ht.1]
    exact ht.2
  · intro t1 h1 t2 h2 heq
    simp only [Finset.mem_filter, Finset.mem_powerset] at h1 h2
    have aux : ∀ t1 t2 : Finset (Finset (Chord n)), t1 ⊆ edgeOrbits g → t2 ⊆ edgeOrbits g →
        t1.biUnion id = t2.biUnion id → t1 ⊆ t2 := by
      intro t1 t2 h1 h2 heq O hO
      have hOE := h1 hO
      simp only [edgeOrbits, Finset.mem_image, Finset.mem_univ, true_and] at hOE
      obtain ⟨a, rfl⟩ := hOE
      have ha : a ∈ t2.biUnion id := by
        rw [← heq]
        exact Finset.mem_biUnion.mpr ⟨_, hO, self_mem_edgeOrbit g a⟩
      obtain ⟨O', hO', haO'⟩ := Finset.mem_biUnion.mp ha
      have hO'E := h2 hO'
      simp only [edgeOrbits, Finset.mem_image, Finset.mem_univ, true_and] at hO'E
      obtain ⟨b, rfl⟩ := hO'E
      rw [← edgeOrbit_eq haO'] at hO'
      exact hO'
    exact Finset.Subset.antisymm (aux t1 t2 h1.1 h2.1 heq) (aux t2 t1 h2.1 h1.1 heq.symm)
  · intro D hD
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
    have hsub : (edgeOrbits g).filter (fun O => O ⊆ D) ⊆ edgeOrbits g := Finset.filter_subset _ _
    have hU : ((edgeOrbits g).filter (fun O => O ⊆ D)).biUnion id = D := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter, id]
      constructor
      · rintro ⟨O, ⟨_, hOD⟩, heO⟩
        exact hOD heO
      · intro he
        refine ⟨edgeOrbit g e, ⟨?_, stab hD.2 he⟩, self_mem_edgeOrbit g e⟩
        simp [edgeOrbits]
    refine ⟨(edgeOrbits g).filter (fun O => O ⊆ D), ?_, hU⟩
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hsub, ?_⟩
    rw [hsum _ hsub, hU]
    exact (diag_iff D).mp hD.1

theorem card_fixed {n : ℕ} (g : G n) :
    Fintype.card (MulAction.fixedBy (Diagram n) g) =
    (Finset.univ.filter (fun D : Finset (Chord n) => D ∈ diagrams n ∧ g • D = D)).card := by
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  exact {
    toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
    invFun := fun y => ⟨⟨y.1, y.2.1⟩, Subtype.ext y.2.2⟩
    left_inv := fun x => rfl
    right_inv := fun y => rfl }

end OMA.W212b

open OMA.S_mo_264320 in
open scoped Classical Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_264320.main := by
  intro n
  have : NeZero (size n) := ⟨by simp [size]⟩
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G n) (Diagram n)
  have hfix : ∀ g : G n, Fintype.card (MulAction.fixedBy (Diagram n) g) = fixedCoefficient g := by
    intro g
    rw [OMA.W212b.card_fixed, OMA.W212b.coeff_eq, OMA.W212b.fixed_count]
  simp only [hfix] at hB
  rw [hB, DihedralGroup.card, Nat.card_eq_fintype_card, Nat.mul_div_cancel _ (by simp [size])]
