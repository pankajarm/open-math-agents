import OMAStatements.S_mo_250023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250023.main := by
  constructor
  · intro K P L Q X _ _ _ _ _ f h p r i g s hf hh hi hr hp hs hg
    have b : Function.Bijective p := by
      refine ⟨Function.LeftInverse.injective hr, ?_⟩
      intro a
      obtain ⟨c, hc⟩ := hh.2 (i a)
      refine ⟨r a, hi ?_⟩
      rw [hp, ← hg, ← hc, hs]
    let e := AddEquiv.ofBijective (p.comp f) (b.comp hf)
    exact ⟨b, ⟨e, fun _ => rfl⟩, fun _ => ⟨fun x y => e.symm.injective (Subsingleton.elim _ _)⟩⟩
  · intro K D _ _ _ _ _ h
    letI : Finite D := Module.finite_of_finite K
    letI := Fintype.ofFinite D
    exact ⟨(algebraMap K D).injective, fun x => h x (mul_comm x)⟩
