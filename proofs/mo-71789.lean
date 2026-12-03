import OMAStatements.S_mo_71789
import Mathlib
open CategoryTheory Limits Filter in
theorem OMA.solution : type_of% @OMA.S_mo_71789.main := by
  intro T hT h
  letI := T
  let A : AddCommGrpCat.{0} := AddCommGrpCat.of PUnit
  let B : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)
  let X : ℕ → AddCommGrpCat.{0} := fun n => if Even n then A else B
  let F : ℕ ⥤ AddCommGrpCat.{0} := Functor.ofSequence (X := X) (fun _ => 0)
  have ht := h F (colimit.cocone F) (colimit.isColimit F)
  have key : ∀ Y, (∃ᶠ n in atTop, F.obj n = Y) → Y = (colimit.cocone F).pt := by
    intro Y hY
    by_contra hne
    have hev : ∀ᶠ n in atTop, F.obj n ∈ ({Y}ᶜ : Set _) :=
      ht (IsOpen.mem_nhds isOpen_compl_singleton (Ne.symm hne))
    obtain ⟨n, h1, h2⟩ := (hY.and_eventually hev).exists
    exact h2 h1
  have hA : A = (colimit.cocone F).pt := by
    apply key
    rw [frequently_atTop]
    intro a
    refine ⟨2 * a, by omega, ?_⟩
    show X (2 * a) = A
    simp [X]
  have hB : B = (colimit.cocone F).pt := by
    apply key
    rw [frequently_atTop]
    intro a
    refine ⟨2 * a + 1, by omega, ?_⟩
    show X (2 * a + 1) = B
    simp [X]
  have hc : PUnit = ZMod 2 := congrArg AddCommGrpCat.carrier (hA.trans hB.symm)
  have : Subsingleton (ZMod 2) := hc ▸ inferInstance
  exact zero_ne_one (Subsingleton.elim (0 : ZMod 2) 1)
