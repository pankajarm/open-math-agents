import OMAStatements.S_mo_475114_c2
open OMA.S_mo_475114_c2 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_475114_c2.main := by
  intro p hp
  have pos : 0 < p-1 := by have := hp.two_le; omega
  constructor
  · rintro A _ δ ⟨_,dp,add,mul⟩ I proper h
    have pi : (p:A) ∈ I := Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0) h
    have aux (z : A) (hz : z ∈ I * I) : z ∈ I ∧ δ z ∈ I := by
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro x hx y hy
        refine ⟨I.mul_mem_left x hy, ?_⟩
        rw [mul]
        exact I.add_mem (I.add_mem (I.mul_mem_right _ (I.pow_mem_of_mem hx p hp.pos))
          (I.mul_mem_right _ (I.pow_mem_of_mem hy p hp.pos))) (I.mul_mem_right _ pi)
      · rintro x y ⟨hx,dx⟩ ⟨hy,dy⟩
        obtain ⟨c,hc⟩ := add x y
        refine ⟨I.add_mem hx hy, ?_⟩
        rw [sub_eq_iff_eq_add.mp hc]
        exact I.add_mem (I.mul_mem_right c hx) (I.add_mem dx dy)
    rw [pow_two] at h
    have hδ := (aux _ h).2
    rw [dp] at hδ
    apply proper
    rw [Ideal.eq_top_iff_one]
    simpa using I.add_mem hδ (I.pow_mem_of_mem pi _ pos)
  · rintro ⟨d,D,⟨dz,dp,_⟩,_,nat⟩
    obtain ⟨a,b⟩ := nat X
    have h := sub_dvd_eval_sub (p:ℤ) 0 (D X)
    rw [a,b,eval_X,eval_X,dz,dp,sub_zero,sub_zero] at h
    have hu : (p:ℤ) ∣ 1 := by
      simpa using dvd_add h (dvd_pow_self (p:ℤ) pos.ne')
    exact (Nat.prime_iff_prime_int.mp hp).not_unit (isUnit_of_dvd_one hu)
