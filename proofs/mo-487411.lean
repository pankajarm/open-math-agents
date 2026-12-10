import OMAStatements.S_mo_487411
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487411.main := by
  intro E T _ _ _ h
  refine ⟨{ toFun := fun e => e • (1 : T), map_one' := one_smul E (1 : T), map_mul' := ?_ }, fun e => rfl, ?_⟩
  · intro e f
    have := h e f 1 1
    simp only [mul_one] at this
    exact this.symm
  · rintro _ ⟨e, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro b
    have h1 := h 1 e b 1
    have h2 := h e 1 1 b
    simp only [one_smul, mul_one, one_mul] at h1 h2
    simp only [MonoidHom.coe_mk, OneHom.coe_mk]
    rw [h1, h2]
