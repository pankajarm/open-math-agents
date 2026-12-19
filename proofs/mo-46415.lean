import OMAStatements.S_mo_46415
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits

namespace OMA.X287w3A

theorem firstPart {C : Type*} [Category C] [Abelian C] (A M B D : C)
    (a : A ⟶ M) (π : M ⟶ B) (j : D ⟶ B) [Mono a] [Epi π] [Mono j]
    (z : a ≫ π = 0) :
    OMA.S_mo_46415.Realises a π j ↔ ∃ s : D ⟶ cokernel a, s ≫ cokernel.desc a π z = j := by
  constructor
  · rintro ⟨N, n, q, hn, hq, hc, ⟨u, hu⟩, ⟨v, hv⟩⟩
    have hk : kernel.ι q ≫ (n ≫ cokernel.π a) = 0 := by
      rw [← Category.assoc, ← hv, Category.assoc, cokernel.condition, Limits.comp_zero]
    refine ⟨Abelian.epiDesc q (n ≫ cokernel.π a) hk, ?_⟩
    rw [← cancel_epi q, ← Category.assoc, Abelian.comp_epiDesc, Category.assoc,
      cokernel.π_desc, hc]
  · rintro ⟨s, hs⟩
    have : Mono s := by
      have : Mono (s ≫ cokernel.desc a π z) := by rw [hs]; infer_instance
      exact mono_of_mono s (cokernel.desc a π z)
    refine ⟨pullback (cokernel.π a) s, pullback.fst _ _, pullback.snd _ _, inferInstance,
      inferInstance, ?_, ⟨pullback.lift a 0 (by rw [cokernel.condition, zero_comp]), pullback.lift_fst _ _ _⟩, ?_⟩
    · calc pullback.fst (cokernel.π a) s ≫ π
            = pullback.fst (cokernel.π a) s ≫ cokernel.π a ≫ cokernel.desc a π z := by
              rw [cokernel.π_desc]
          _ = pullback.snd (cokernel.π a) s ≫ s ≫ cokernel.desc a π z := by
              rw [← Category.assoc, pullback.condition, Category.assoc]
          _ = pullback.snd (cokernel.π a) s ≫ j := by rw [hs]
    · have hk : (kernel.ι (pullback.snd (cokernel.π a) s) ≫ pullback.fst _ _) ≫
          cokernel.π a = 0 := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, kernel.condition,
          zero_comp]
      exact ⟨Abelian.monoLift a _ hk, Abelian.monoLift_comp a _ hk⟩

end OMA.X287w3A

theorem OMA.solution : type_of% @OMA.S_mo_46415.main := by
  intro C _ _ A M B D a π j _ _ _ z
  refine ⟨OMA.X287w3A.firstPart A M B D a π j z, ?_⟩
  intro H _ F _ _
  rw [OMA.X287w3A.firstPart A M B D a π j z]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨F.map s, by rw [← F.map_comp, hs]⟩
  · rintro ⟨s, hs⟩
    refine ⟨F.preimage s, F.map_injective ?_⟩
    rw [F.map_comp, F.map_preimage, hs]
