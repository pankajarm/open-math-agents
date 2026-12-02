import OMAStatements.S_mo_168967
import Mathlib

namespace OMA.W293

/-- collapse of ZMod 3 onto ZMod 2 sending 0 to 0 and units to 1 -/
def pp : ZMod 3 →* ZMod 2 where
  toFun x := if x = 0 then 0 else 1
  map_one' := by decide
  map_mul' := by decide

def ss : ZMod 2 →* ZMod 3 where
  toFun x := if x = 0 then 0 else 1
  map_one' := by decide
  map_mul' := by decide

theorem hcomp : pp.comp ss = MonoidHom.id (ZMod 2) := by
  ext x; fin_cases x <;> rfl

end OMA.W293

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168967.main) := by
  intro h
  obtain ⟨e⟩ := h (ZMod 3) (ZMod 2) OMA.W293.pp OMA.W293.ss OMA.W293.hcomp
  have h1 : (1 : ZMod 3) ∈ MonoidHom.mker OMA.W293.pp := by
    show OMA.W293.pp 1 = 1; decide
  have h2 : (2 : ZMod 3) ∈ MonoidHom.mker OMA.W293.pp := by
    show OMA.W293.pp 2 = 1; decide
  let g : Fin 4 → ZMod 3 := fun i =>
    e.symm (if i.val / 2 = 0 then ⟨1, h1⟩ else ⟨2, h2⟩, if i.val % 2 = 0 then 0 else 1)
  have hg : Function.Injective g := by
    intro i j hij
    have := e.symm.injective hij
    fin_cases i <;> fin_cases j <;> simp_all [Prod.ext_iff, Subtype.ext_iff] <;> revert this <;> decide
  have := Fintype.card_le_of_injective g hg
  simp at this
