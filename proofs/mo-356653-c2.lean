import OMAStatements.S_mo_356653_c2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Homeomorph.Lemmas

theorem OMA.solution : type_of% @OMA.S_mo_356653_c2.main := by
  intro E X _ _ _ _ V p A cp ca ha h0 hadd hp
  let F := {x : X // x ∈ V ∧ p x = 0}
  let T (z : E × F) : V := ⟨A (z.1, z.2.val), ha _ _ z.2.property.1⟩
  let U (x : V) : E × F :=
    (p x.val, ⟨A (-p x.val, x.val), ha _ _ x.property, by
      rw [hp _ _ x.property, neg_add_cancel]⟩)
  have over (z : E × F) : p (T z).val = z.1 := by
    change p (A _) = z.1
    rw [hp _ _ z.2.property.1, z.2.property.2, add_zero]
  have back (z : E × F) : A (-p (T z).val, (T z).val) = z.2.val := by
    rw [over]
    change A (-z.1, A (z.1, z.2.val)) = _
    rw [hadd _ _ _ z.2.property.1, neg_add_cancel, h0 _ z.2.property.1]
  have cp' : Continuous (fun x : V => p x.val) :=
    cp.comp_continuous continuous_subtype_val (fun x => x.property)
  let h : (E × F) ≃ₜ V := {
    toFun := T
    invFun := U
    left_inv := fun z => Prod.ext (over z) (Subtype.ext (back z))
    right_inv := by
      intro x
      apply Subtype.ext
      change A (p x.val, A (-p x.val, x.val)) = x.val
      rw [hadd _ _ _ x.property, add_neg_cancel, h0 _ x.property]
    continuous_toFun := by
      have c : Continuous (fun z : E × F => (z.1, z.2.val)) :=
        continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
      exact (ca.comp_continuous c (fun z => ⟨trivial, z.2.property.1⟩)).subtype_mk _
    continuous_invFun := by
      have c : Continuous (fun x : V => (-p x.val, x.val)) :=
        cp'.neg.prodMk continuous_subtype_val
      exact cp'.prodMk ((ca.comp_continuous c (fun x => ⟨trivial, x.property⟩)).subtype_mk _) }
  refine ⟨h, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, over, ?_⟩
  intro S _ hs dp da
  refine ⟨?_, da.mono (fun _ hx => ⟨hx.1, hx.2.1⟩), ?_⟩
  · intro z
    constructor
    · intro hz
      exact (back z) ▸ hs (-p (T z).val) (T z).val hz
    exact hs _ _
  · exact dp.prodMk (da.comp (dp.neg.prodMk contDiffOn_id) (fun _ hx => ⟨trivial, hx⟩))
