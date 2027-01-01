import OMAStatements.S_mo_483927_c2
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Compactness.Compact

open OMA.S_mo_483927_c2

theorem OMA.solution : type_of% @OMA.S_mo_483927_c2.main := by
  intro F _ _ _ G _ hc horb
  let A := maps G
  let m : G → A := fun g => ⟨fun x => g.val x, g, rfl⟩
  have hinj : Function.Injective m := by
    intro a b h
    exact Subtype.ext (RingEquiv.ext fun x => congrArg (fun f : A => f.val x) h)
  have hsurj : Function.Surjective m := by
    rintro ⟨f, g, rfl⟩
    exact ⟨g, rfl⟩
  have hcomp : IsCompact A := by
    apply (Pi.isCompact_iff_of_isClosed hc).mpr
    intro x
    apply Set.Finite.isCompact
    apply (horb x).subset
    rintro y ⟨f, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, rfl⟩
  let : CompactSpace A := isCompact_iff_compactSpace.mp hcomp
  let : Nonempty A := ⟨m 1⟩
  have hcov : (⋃ g : G, ({m g} : Set A)) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro a
    obtain ⟨g, rfl⟩ := hsurj a
    exact Set.mem_iUnion.mpr ⟨g, rfl⟩
  obtain ⟨u, y, hy⟩ := nonempty_interior_of_iUnion_of_closed
    (fun g : G => isClosed_singleton (x := m g)) hcov
  have ho : IsOpen ({m u} : Set A) := by
    have ey : y = m u := Set.mem_singleton_iff.mp (interior_subset hy)
    rw [isOpen_iff_mem_nhds]
    rintro _ rfl
    exact mem_interior_iff_mem_nhds.mp (ey ▸ hy)
  have : DiscreteTopology A := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro a
    obtain ⟨g, rfl⟩ := hsurj a
    let b : G := g⁻¹ * u
    let T : A → A := fun f => ⟨fun x => f.val (b.val x), by
      obtain ⟨v, rfl⟩ := hsurj f
      exact ⟨v * b, rfl⟩⟩
    have ht : Continuous T := by
      apply Continuous.subtype_mk
      exact continuous_pi fun x => (continuous_apply (b.val x)).comp continuous_subtype_val
    have hpre : T ⁻¹' {m u} = {m g} := by
      ext f
      obtain ⟨v, rfl⟩ := hsurj f
      change m (v * b) = m u ↔ m v = m g
      rw [hinj.eq_iff, hinj.eq_iff]
      have he : g * b = u := mul_inv_cancel_left g u
      exact ⟨fun h => mul_right_cancel (h.trans he.symm), fun h => h.symm ▸ he⟩
    rw [← hpre]
    exact ho.preimage ht
  have : Finite A := finite_of_compact_of_discrete
  exact Finite.of_injective m hinj
