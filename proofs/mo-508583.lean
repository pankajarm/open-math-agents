import OMAStatements.S_mo_508583
import Mathlib
-- Credit: @pankajarm

abbrev OMA.x204w5_semiring (L : Type) [DistribLattice L] [BoundedOrder L] : CommSemiring L :=
  letI : Zero L := ⟨⊥⟩
  letI : One L := ⟨⊤⟩
  letI : Add L := ⟨(· ⊔ ·)⟩
  letI : Mul L := ⟨(· ⊓ ·)⟩
  { add := (· ⊔ ·)
    zero := ⊥
    mul := (· ⊓ ·)
    one := ⊤
    nsmul := nsmulRec
    npow := npowRec
    add_assoc := sup_assoc
    zero_add := bot_sup_eq
    add_zero := sup_bot_eq
    add_comm := sup_comm
    mul_assoc := inf_assoc
    one_mul := top_inf_eq
    mul_one := inf_top_eq
    zero_mul := bot_inf_eq
    mul_zero := inf_bot_eq
    left_distrib := inf_sup_left
    right_distrib := inf_sup_right
    mul_comm := inf_comm
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    npow_zero := fun _ => rfl
    npow_succ := fun _ _ => rfl }

theorem OMA.solution : type_of% @OMA.S_mo_508583.main :=
  fun L _ _ => ⟨OMA.x204w5_semiring L, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl,
    fun a => sup_idem a, fun a => inf_idem a⟩
