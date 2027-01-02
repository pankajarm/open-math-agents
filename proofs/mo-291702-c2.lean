import OMAStatements.S_mo_291702_c2
import Mathlib.Topology.Defs.Basic

open OMA.S_mo_291702_c2

theorem OMA.solution : type_of% @OMA.S_mo_291702_c2.main := by
  intro X _ U op x
  have trace (a b : U) : gen (onOpen U) b a ↔ gen IsOpen b.val a.val := by
    constructor
    · intro h W openW ha
      exact h {z | z.val ∈ W} ⟨W, openW, fun _ => Iff.rfl⟩ ha
    · rintro h V ⟨W, openW, hW⟩ ha
      exact (hW b).2 (h W openW ((hW a).1 ha))
  constructor
  · intro n
    constructor
    · rintro ⟨c, start, steps⟩
      refine ⟨fun i => (c i).val, congrArg Subtype.val start, ?_⟩
      intro i j ij
      obtain ⟨h, ne⟩ := steps i j ij
      exact ⟨(trace _ _).1 h, fun e => ne (Subtype.ext e)⟩
    · rintro ⟨c, start, steps⟩
      have holds (i : Fin (n+1)) : c i ∈ U := by
        have base : c 0 ∈ U := by rw [start]; exact x.property
        by_cases h : i = 0
        · rwa [h]
        · exact (steps 0 i (show 0 < i.val from Nat.pos_of_ne_zero (fun e => h (Fin.ext e)))).1 U op base
      let d : Fin (n+1) → U := fun i => ⟨c i, holds i⟩
      refine ⟨d, Subtype.ext start, ?_⟩
      intro i j ij
      obtain ⟨h, ne⟩ := steps i j ij
      exact ⟨(trace _ _).2 h, fun e => ne (congrArg Subtype.val e)⟩
  · intro Y _ y f cont start all z
    apply all z (f ⁻¹' U) (cont U op)
    change f y ∈ U
    rw [start]
    exact x.property
