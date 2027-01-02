import OMAStatements.S_mo_472212_c2
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Topology.Algebra.Group.Basic

theorem OMA.solution : type_of% @OMA.S_mo_472212_c2.main := by
  intro K A G _ _ _ _ _ _ B ρ hc
  let S : Set G := {g | ∀ a ∈ B, ρ g a ∈ B}
  have hS : IsClosed S := by
    have eq : S = ⋂ a ∈ (B : Set A), ⋂ L ∈ (B.toSubmodule.dualAnnihilator : Set (Module.Dual K A)),
        {g : G | L (ρ g a) = 0} := by
      ext g
      simp only [S, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
      exact forall_congr' fun a => forall_congr' fun _ =>
        (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff B.toSubmodule (ρ g a)).symm
    rw [eq]
    exact isClosed_biInter fun a _ => isClosed_biInter fun L _ => hc a L
  have mulS (g h : G) (hg : g ∈ S) (hh : h ∈ S) : g * h ∈ S := by
    intro a ha
    rw [map_mul]
    exact hg _ (hh a ha)
  let H : Subgroup G := {
    carrier := S ∩ Inv.inv ⁻¹' S
    one_mem' := by
      have ho : 1 ∈ S := by
        intro a ha
        rw [map_one]
        exact ha
      exact ⟨ho, show (1 : G)⁻¹ ∈ S by simpa using ho⟩
    mul_mem' := by
      intro g h hg hh
      refine ⟨mulS g h hg.1 hh.1, ?_⟩
      change (g*h)⁻¹ ∈ S
      rw [mul_inv_rev]
      exact mulS _ _ hh.2 hg.2
    inv_mem' := by
      intro g hg
      refine ⟨hg.2, ?_⟩
      change g⁻¹⁻¹ ∈ S
      rw [inv_inv]
      exact hg.1 }
  refine ⟨H, hS.inter (hS.preimage continuous_inv), fun g => ?_⟩
  have inv (a : A) : ρ g⁻¹ (ρ g a) = a := by
    rw [map_inv]
    exact (ρ g).symm_apply_apply a
  constructor
  · intro hg
    let e : B ≃ₐ[K] B := {
      toFun b := ⟨ρ g b.val, hg.1 _ b.property⟩
      invFun b := ⟨ρ g⁻¹ b.val, hg.2 _ b.property⟩
      left_inv := fun b => Subtype.ext (inv b.val)
      right_inv := fun b => Subtype.ext (by
        change ρ g (ρ g⁻¹ b.val) = b.val
        rw [map_inv]
        exact (ρ g).apply_symm_apply b.val)
      map_add' := fun a b => Subtype.ext (map_add (ρ g) a.val b.val)
      map_mul' := fun a b => Subtype.ext (map_mul (ρ g) a.val b.val)
      commutes' := fun r => Subtype.ext ((ρ g).commutes r) }
    refine ⟨e, fun _ => rfl, ?_⟩
    intro e' he
    exact AlgEquiv.ext fun b => Subtype.ext (he b)
  · rintro ⟨e, he, _⟩
    constructor
    · intro a ha
      rw [← show (e ⟨a, ha⟩).val = ρ g a from he _]
      exact (e _).property
    · intro a ha
      obtain ⟨b, hb⟩ := e.surjective ⟨a, ha⟩
      have eq : a = ρ g b.val := (congrArg Subtype.val hb).symm.trans (he b)
      change ρ g⁻¹ a ∈ B
      rw [eq, inv]
      exact b.property
