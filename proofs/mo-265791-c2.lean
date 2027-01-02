import OMAStatements.S_mo_265791_c2
import Mathlib.Topology.Continuous
import Mathlib.Algebra.Group.Subgroup.Basic

theorem OMA.solution : type_of% @OMA.S_mo_265791_c2.main := by
  intro k L _ _ _ _ ind nb mono fresh extend
  have all (N : Subgroup (L ≃ₐ[k] L)) (hn : N.Normal)
      (hop : IsOpen (N : Set (L ≃ₐ[k] L))) : N = ⊤ := by
    obtain ⟨S, hs, hfix⟩ := nb _ hop N.one_mem
    apply top_unique
    intro g _
    obtain ⟨h, hh⟩ := fresh S (S ∪ (g '' S)) hs (hs.union (hs.image g))
    obtain ⟨u, hu, ht⟩ := extend S (h '' S) g hs (hs.image h)
      (mono _ _ _ Set.subset_union_left hh) (mono _ _ _ Set.subset_union_right hh)
    have hc : h⁻¹ * u * h ∈ N := by
      apply hfix
      intro x hx
      change h.symm (u (h x)) = x
      rw [ht _ ⟨x,hx,rfl⟩, h.symm_apply_apply]
    have mem : u ∈ N := by
      have a := hn.conj_mem _ hc h
      simpa [mul_assoc] using a
    have rest : u⁻¹ * g ∈ N := by
      apply hfix
      intro x hx
      change u.symm (g x) = x
      rw [← hu x hx, u.symm_apply_apply]
    simpa using N.mul_mem mem rest
  refine ⟨all, ?_⟩
  intro A _ _ _ c hcont hc g
  have h1 : c 1 = 0 := by
    have h := hc 1 1
    simpa using h
  have hi (u : L ≃ₐ[k] L) : c u⁻¹ = -c u := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [← hc, inv_mul_cancel, h1]
  let N : Subgroup (L ≃ₐ[k] L) :=
    { carrier := {u | c u = 0}
      one_mem' := h1
      mul_mem' := fun {a b} ha hb => (hc a b).trans (by rw [show c a = 0 from ha,
        show c b = 0 from hb, add_zero])
      inv_mem' := fun {a} ha => (hi a).trans (by rw [show c a = 0 from ha, neg_zero]) }
  have hn : N.Normal := by
    constructor
    intro u hu t
    change c u = 0 at hu
    change c (t * u * t⁻¹) = 0
    rw [hc, hc, hi, hu, add_zero, add_neg_cancel]
  have hop : IsOpen (N : Set (L ≃ₐ[k] L)) :=
    (isOpen_discrete ({0} : Set A)).preimage hcont
  have mem : g ∈ N := by rw [all N hn hop]; exact Subgroup.mem_top _
  exact mem
