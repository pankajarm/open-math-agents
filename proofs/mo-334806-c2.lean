import OMAStatements.S_mo_334806_c2

open OMA.S_mo_334806_c2 Finset

theorem OMA.solution : type_of% @OMA.S_mo_334806_c2.main := by
  intro n z d w hz
  have tel (i j : ℕ) (h : i < j) (k : ℕ) :
      chain i j k = basis j k - basis i k :=
    sum_Ico_sub (fun l => basis l k) h.le
  have pe (v : ℕ → ℂ) (i j : ℕ) (h : i < j) :
      period v i j = v j - v i := sum_Ico_sub v h.le
  have trans (i j : ℕ) (h : i < j) (k : ℕ) :
      w k - period w i j * chain i j k = w (Equiv.swap i j k) := by
    rw [tel i j h, pe w i j h]
    by_cases hi : k = i
    · subst k
      simp [basis, h.ne]
      <;> ring
    by_cases hj : k = j
    · subst k
      simp [basis, h.ne']
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    simp [basis,hi,hj]
  constructor
  · intro i j h hj
    refine ⟨?_, trans i j h⟩
    have sq (k : ℕ) : chain i j k * chain i j k = basis j k + basis i k := by
      rw [tel i j h]
      by_cases hi : k = i
      · subst k
        simp [basis, h.ne]
      by_cases hk : k = j <;> simp [basis, hi, hk, h.ne']
    simp_rw [sq]
    rw [sum_add_distrib]
    simp [basis, hj, h.trans hj]
    <;> ring
  · funext k
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    have a : area z i j = z j / z i := prod_Ico_div z h.le
    have ne : (z i : ℂ) - z j ≠ 0 :=
      sub_ne_zero.mpr (fun e => hz i j h (mem_range.mp hj) (Units.ext e))
    rw [← trans i j h, pe d i j h, a, Units.val_div_eq_div_val]
    have zi := (z i).ne_zero
    have eq : (1 : ℂ) - (z j : ℂ) / z i = ((z i : ℂ) - z j) / z i := by
      rw [sub_div, div_self zi]
    rw [eq]
    field_simp
    <;> ring
