import OMAStatements.S_mo_291716_c2
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Lemmas

open Module LinearMap TrivSqZeroExt

theorem OMA.solution : type_of% @OMA.S_mo_291716_c2.main := by
  constructor
  · intro R M _ _ _ _ _ _
    let f := (fstHom R R M).toRingHom
    have hf : Function.Surjective f := fun x => ⟨inl x, rfl⟩
    have hn : nilradical (TrivSqZeroExt R M) = RingHom.ker f := by
      ext x
      rw [mem_nilradical, RingHom.mem_ker]
      constructor
      · exact fun h => isNilpotent_iff_eq_zero.mp (h.map f)
      · intro h
        have he : x = inr x.snd := TrivSqZeroExt.ext h rfl
        exact ⟨2, by rw [he, sq, inr_mul_inr]⟩
    rw [hn]
    exact ⟨RingHom.quotientKerEquivOfSurjective hf⟩
  · intro k X Y U V _ _ _ _ _ _ _ _ _ d l _ _ _ _ deg g D hd _ hrr
    have h0 : Nonempty (ker D ≃ₗ[k] (ker d × ker l)) := by
      unfold D
      rw [ker_prodMap]
      exact ⟨{
        toFun := fun z => (⟨z.val.1, z.property.1⟩, ⟨z.val.2, z.property.2⟩)
        invFun := fun z => ⟨(z.1.val, z.2.val), z.1.property, z.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }⟩
    have h1 : Nonempty (((Y × V) ⧸ range D) ≃ₗ[k] ((Y ⧸ range d) × (V ⧸ range l))) := by
      let q := (range d).mkQ.prodMap (range l).mkQ
      have hq : Function.Surjective q :=
        (range d).mkQ_surjective.prodMap (range l).mkQ_surjective
      have he : range D = ker q := by simp [D, q]
      rw [he]
      exact ⟨q.quotKerEquivOfSurjective hq⟩
    obtain ⟨e⟩ := h0
    obtain ⟨u⟩ := h1
    have he := e.finrank_eq
    have hu := u.finrank_eq
    rw [Module.finrank_prod, hd] at he
    rw [Module.finrank_prod] at hu
    refine ⟨he, hu, ?_⟩
    omega
