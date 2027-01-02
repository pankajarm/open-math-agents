import OMAStatements.S_mo_339290_c2
open OMA.S_mo_339290_c2 MulOpposite

namespace DerivedBracket

private lemma unchanged {A E : Type} [Ring A] [AddCommGroup E] [Module A E] [Module Aᵐᵒᵖ E]
    (S : Extension A E) {z : A} (hz : Central z) {s t : E} (h : S.q s = S.q t) :
    op z • s - z • s = op z • t - z • t := by
  obtain ⟨b, hb⟩ := (S.exactAt (s - t)).mp (by rw [map_sub, h, sub_self])
  have eq : op z • (s - t) = z • (s - t) := by
    rw [← hb, ← S.ir, ← S.il, hz]
  rw [smul_sub, smul_sub] at eq
  calc
    _ = (op z • s - op z • t) + (op z • t - z • s) := by abel
    _ = _ := by rw [eq]; abel

end DerivedBracket

open DerivedBracket

theorem OMA.solution : type_of% @OMA.S_mo_339290_c2.main := by
  intro A E _ _ _ _ _ S
  refine ⟨S.surj 1, ?_⟩
  intro e he
  have lifts (a : A) : ∃ b, S.i b = op a • e - a • e :=
    (S.exactAt _).mp (by rw [map_sub, S.qr, S.ql, he, one_mul, mul_one, sub_self])
  choose d hd using lifts
  let D : A →+ A := AddMonoidHom.mk' d (by
    intro a b
    apply S.inj
    rw [hd, map_add, hd, hd, op_add, add_smul, add_smul]
    abel)
  have val (a : A) : S.i (D a) = op a • e - a • e := hd a
  have Leib (a b : A) : D (a*b) = a * D b + D a * b := by
    apply S.inj
    rw [val, map_add, S.il, S.ir, val, val, smul_sub, smul_sub, op_mul, mul_smul,
      mul_smul, smul_comm a (op b)]
    abel
  refine ⟨D, val, Leib, ?_, ?_⟩
  · intro u hu
    obtain ⟨b, hb⟩ := (S.exactAt (u-e)).mp (by rw [map_sub, hu, he, sub_self])
    refine ⟨b, fun a => ?_⟩
    rw [map_add, map_sub, S.ir, S.il, hb, val, smul_sub, smul_sub]
    abel
  · intro z hz
    refine ⟨?_, ?_, ?_⟩
    · intro a
      have eq := congrArg D (hz a)
      rw [Leib, Leib, hz (D a), add_comm (a * D z)] at eq
      exact add_left_cancel eq
    · intro y
      constructor
      · intro h
        apply S.inj
        have eq := h e
        rw [he, one_mul, ← val] at eq
        exact eq.symm
      · rintro rfl t
        have eq : S.q t = S.q (S.q t • e) := by rw [S.ql, he, mul_one]
        rw [unchanged S hz eq, S.il, val, smul_sub, smul_comm (S.q t) (op z),
          ← mul_smul, ← mul_smul, hz]
    · intro F _ _ _ _ T φ hi hq hl hr u hu
      have eq := congrArg φ (val z)
      rw [hi, map_sub, hr, hl] at eq
      exact eq.trans (unchanged T hz (by rw [hq, he, hu]))
