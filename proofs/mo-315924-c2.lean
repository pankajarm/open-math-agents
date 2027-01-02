import OMAStatements.S_mo_315924_c2
open OMA.S_mo_315924_c2 Polynomial

private lemma test (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (F : P →+* ℤ[X]) (hx : X ∣ F x) (hy : X ∣ F y)
    (z : P) (hz : z ∈ rel m n) : (F z).coeff 2 = 0 := by
  obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hz
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  rw [map_add,map_mul,map_mul,map_pow,map_pow,hu,hv,mul_pow,mul_pow]
  rw [mul_left_comm (F a) (X^(m+1)) _] 
  rw [mul_left_comm (F b) (X^(n+1)) _]
  rw [coeff_add,coeff_X_pow_mul',coeff_X_pow_mul',if_neg (by omega),if_neg (by omega),zero_add]

theorem OMA.solution : type_of% @OMA.S_mo_315924_c2.main := by
  intro m n hm hn
  constructor
  · rintro rfl
    exact (mul_pow _ _ _).symm
  intro s a h
  let F : P →+* ℤ[X] := MvPolynomial.eval₂Hom C (fun _ => X)
  let G : P →+* ℤ[X] := MvPolynomial.eval₂Hom C (fun i => if i then 2*X-X^2 else 0)
  have fx : F x = X := MvPolynomial.eval₂Hom_X' _ _ _
  have fy : F y = X := MvPolynomial.eval₂Hom_X' _ _ _
  have gx : G x = 0 := MvPolynomial.eval₂Hom_X' _ _ _
  have gy : G y = 2*X-X^2 := MvPolynomial.eval₂Hom_X' _ _ _
  have tg : F twist = G twist := by
    simp only [twist,map_mul,map_sub,map_one,fx,fy,gx,gy]
    ring
  have a1 := test m n hm hn F (by simp [fx]) (by simp [fy]) _ h
  have a2 := test m n hm hn G (by rw [gx]; exact dvd_zero _)
    (by rw [gy]; exact ⟨2-X,by ring⟩) _ h
  have eq : (F (cotangent m n)).coeff 2 = (G (cotangent m n)).coeff 2 := by
    simp only [map_sub,map_sum,map_mul,map_intCast,map_pow,tg,coeff_sub,sub_eq_zero] at a1 a2
    exact a1.trans a2.symm
  simp only [cotangent,map_sub,map_add,map_mul,map_one,map_natCast,fx,fy,gx,gy,
    coeff_sub,coeff_add,coeff_natCast_mul,coeff_X_pow,coeff_X] at eq
  rw [show F 2 = G 2 by rw [← one_add_one_eq_two, map_add, map_add, map_one, map_one]] at eq
  simp [two_mul, coeff_one, coeff_X] at eq <;> omega
