import OMAStatements.S_mo_479885
import Mathlib

namespace W298A

def psi (G : Type*) [Group G] : G →* Equiv.Perm (G ⊕ G) where
  toFun g := Equiv.sumCongr (Equiv.mulLeft g) (Equiv.refl G)
  map_one' := by ext y <;> rcases y with y | y <;> simp
  map_mul' a b := by ext y <;> rcases y with y | y <;> simp [mul_assoc]

end W298A

open W298A in
theorem OMA.solution : type_of% @OMA.S_mo_479885.main := by
  intro X _ R
  constructor
  · intro hab
    set G := PresentedGroup (R : Set (FreeGroup X))
    let f : X ⊕ Unit → Equiv.Perm (G ⊕ G) :=
      Sum.elim (fun x => psi G (PresentedGroup.of x)) (fun _ => Equiv.sumComm G G)
    have hrel : ∀ r ∈ OMA.S_mo_479885.extendedRelators R, FreeGroup.lift f r = 1 := by
      intro r hr
      rcases hr with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · have : (FreeGroup.lift f).comp (FreeGroup.map Sum.inl) =
            (psi G).comp (PresentedGroup.mk (R : Set (FreeGroup X))) :=
          FreeGroup.ext_hom _ _ (fun x => rfl)
        have h2 := congrArg (fun F => F s) this
        simp only [MonoidHom.comp_apply] at h2
        rw [h2, PresentedGroup.one_of_mem hs, map_one]
      · exact absurd hs (Set.notMem_empty s)
    let T := PresentedGroup.toGroup hrel
    have hgen : ∀ x : X, (PresentedGroup.of x : G) = 1 := by
      intro x
      have h := congrArg T (hab (PresentedGroup.of (Sum.inl x)) (PresentedGroup.of (Sum.inr ())))
      simp only [map_mul, T, PresentedGroup.toGroup.of] at h
      have h3 := congrArg (fun p : Equiv.Perm (G ⊕ G) => p (Sum.inr 1)) h
      simp [f, psi] at h3
      exact h3
    refine ⟨fun a b => ?_⟩
    have ha := PresentedGroup.generated_by _ ⊥ (fun j => by rw [hgen j]; exact Subgroup.one_mem _) a
    have hb := PresentedGroup.generated_by _ ⊥ (fun j => by rw [hgen j]; exact Subgroup.one_mem _) b
    rw [Subgroup.mem_bot] at ha hb
    rw [ha, hb]
  · intro hs a b
    have hrel : ∀ r ∈ (R : Set (FreeGroup X)),
        FreeGroup.lift (fun x => (PresentedGroup.of (Sum.inl x) :
          PresentedGroup (OMA.S_mo_479885.extendedRelators R))) r = 1 := by
      intro r hr
      have : FreeGroup.lift (fun x => (PresentedGroup.of (Sum.inl x) :
          PresentedGroup (OMA.S_mo_479885.extendedRelators R))) =
          (PresentedGroup.mk _).comp (FreeGroup.map Sum.inl) :=
        FreeGroup.ext_hom _ _ (fun x => rfl)
      rw [this, MonoidHom.comp_apply]
      exact PresentedGroup.one_of_mem (Or.inl ⟨r, hr, rfl⟩)
    let ι := PresentedGroup.toGroup hrel
    have hgen : ∀ x : X, (PresentedGroup.of (Sum.inl x) :
        PresentedGroup (OMA.S_mo_479885.extendedRelators R)) = 1 := by
      intro x
      rw [← PresentedGroup.toGroup.of hrel, Subsingleton.elim (PresentedGroup.of x) 1, map_one]
    let t : PresentedGroup (OMA.S_mo_479885.extendedRelators R) := PresentedGroup.of (Sum.inr ())
    have hall : ∀ y : PresentedGroup (OMA.S_mo_479885.extendedRelators R), y ∈ Subgroup.zpowers t := by
      intro y
      refine PresentedGroup.generated_by _ _ (fun j => ?_) y
      rcases j with x | u
      · rw [hgen x]; exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers _
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hall a)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hall b)
    rw [← zpow_add, ← zpow_add, add_comm]
