import OMAStatements.S_mo_18190_c2
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic

theorem OMA.solution : type_of% @OMA.S_mo_18190_c2.main := by
  classical
  intro A Ω K _ _ _ _ χ h1 hm hnontriv
  constructor
  · rintro ⟨v,⟨x,hx⟩,hv⟩
    have hker (a : A) (h : a • x = x) : χ a = 1 := by
      have e : a⁻¹ • x = x := by
        calc
          _ = a⁻¹ • (a • x) := by rw [h]
          _ = _ := inv_smul_smul a x
      apply mul_right_cancel₀ hx
      rw [← hv,e,one_mul]
    obtain ⟨g,hg⟩ := hnontriv
    exact ⟨x,hker,g,fun he => hg (hker g he)⟩
  · rintro ⟨x,hker,_⟩
    let orbit (y : Ω) := ∃ a : A, a • x = y
    let v := fun y => if h : orbit y then χ (Classical.choose h)⁻¹ else 0
    have value (a : A) : v (a • x) = χ a⁻¹ := by
      have h : orbit (a • x) := ⟨a,rfl⟩
      unfold v
      rw [dif_pos h]
      let b := Classical.choose h
      have e : b • x = a • x := Classical.choose_spec h
      have hba : χ (b⁻¹*a) = 1 := hker _ (by rw [mul_smul,← e,inv_smul_smul])
      change χ b⁻¹ = χ a⁻¹
      calc
        _ = χ (b⁻¹*a*a⁻¹) := by rw [mul_assoc,mul_inv_cancel,mul_one]
        _ = χ a⁻¹ := by rw [hm,hba,one_mul]
    have vx : v x = 1 := by simpa [h1] using value 1
    refine ⟨v,⟨x,by rw [vx]; exact one_ne_zero⟩,?_⟩
    intro a y
    by_cases hy : orbit y
    · obtain ⟨b,rfl⟩ := hy
      rw [← mul_smul,value,value,mul_inv_rev,inv_inv,hm,mul_comm]
    · have hno : ¬ orbit (a⁻¹ • y) := by
        rintro ⟨b,hb⟩
        exact hy ⟨a*b,by rw [mul_smul,hb,smul_inv_smul]⟩
      simp [v,hno,hy]
