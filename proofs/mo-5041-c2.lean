import OMAStatements.S_mo_5041_c2
import Mathlib

namespace W4_5041

open MvPolynomial OMA.S_mo_5041_c2

/-- `x_i^d - x_j^d = ∏_{ζ^d = 1} (x_i - ζ x_j)` in `ℂ[x₀,…,x₃]`. -/
lemma factor (d : ℕ) (hd : 1 ≤ d) (i j : Fin 4) :
    (X i ^ d - X j ^ d : MvPolynomial (Fin 4) ℂ) =
      ∏ ζ ∈ Polynomial.nthRootsFinset d (1 : ℂ), (X i - C ζ * X j) := by
  have hz := Complex.isPrimitiveRoot_exp d (by omega)
  apply MvPolynomial.funext
  intro v
  simp only [map_sub, map_pow, eval_X, map_prod, map_mul, eval_C]
  exact hz.pow_sub_pow_eq_prod_sub_mul (v i) (v j) (by omega)

/-- `x_i^d - x_j^d` is a product of linear forms, given as a list. -/
lemma factor_list (d : ℕ) (hd : 1 ≤ d) (i j : Fin 4) :
    ∃ L : List (MvPolynomial (Fin 4) ℂ), (∀ l ∈ L, l.IsHomogeneous 1) ∧
      (X i ^ d - X j ^ d : MvPolynomial (Fin 4) ℂ) = L.prod := by
  refine ⟨(Polynomial.nthRootsFinset d (1 : ℂ)).toList.map (fun ζ => X i - C ζ * X j), ?_, ?_⟩
  · intro l hl
    obtain ⟨ζ, -, rfl⟩ := List.mem_map.mp hl
    exact (isHomogeneous_X ℂ i).sub (isHomogeneous_C_mul_X ζ j)
  · rw [Finset.prod_map_toList, factor d hd i j]

lemma prod_two (d : ℕ) (hd : 1 ≤ d) (i j k l : Fin 4)
    (hne : ((X i ^ d - X j ^ d) * (X k ^ d - X l ^ d) : MvPolynomial (Fin 4) ℂ) ≠ 0) :
    IsProdLinear ((X i ^ d - X j ^ d) * (X k ^ d - X l ^ d)) := by
  obtain ⟨L1, h1, e1⟩ := factor_list d hd i j
  obtain ⟨L2, h2, e2⟩ := factor_list d hd k l
  refine ⟨hne, 1, L1 ++ L2, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h1 x hx
    · exact h2 x hx
  · rw [List.prod_append, ← e1, ← e2, map_one, one_mul]

lemma hom_diff (d : ℕ) (i j : Fin 4) :
    (X i ^ d - X j ^ d : MvPolynomial (Fin 4) ℂ).IsHomogeneous d :=
  (isHomogeneous_X_pow i d).sub (isHomogeneous_X_pow j d)

lemma eval_ne (d : ℕ) (i j k l : Fin 4) (v : Fin 4 → ℂ)
    (h : ((v i ^ d - v j ^ d) * (v k ^ d - v l ^ d)) ≠ 0) :
    ((X i ^ d - X j ^ d) * (X k ^ d - X l ^ d) : MvPolynomial (Fin 4) ℂ) ≠ 0 := by
  intro h0
  apply h
  have := congrArg (eval v) h0
  simpa using this

end W4_5041

open MvPolynomial OMA.S_mo_5041_c2 W4_5041 in
theorem OMA.solution : type_of% @OMA.S_mo_5041_c2.main := by
  intro d hd
  have hd0 : d ≠ 0 := by omega
  have hGH : G d - H d = (X 0 ^ d - X 3 ^ d) * (X 2 ^ d - X 1 ^ d) := by
    unfold G H; ring
  have hG0 : G d ≠ 0 := eval_ne d 0 1 2 3 ![1, 0, 1, 0] (by simp [hd0])
  have hH0 : H d ≠ 0 := eval_ne d 0 2 1 3 ![1, 1, 0, 0] (by simp [hd0])
  have hD0 : ((X 0 ^ d - X 3 ^ d) * (X 2 ^ d - X 1 ^ d) : MvPolynomial (Fin 4) ℂ) ≠ 0 :=
    eval_ne d 0 3 2 1 ![1, 0, 1, 0] (by simp [hd0])
  refine ⟨?_, ?_, ?_, hGH, prod_two d hd 0 1 2 3 hG0, prod_two d hd 0 2 1 3 hH0, ?_⟩
  · have := (hom_diff d 0 1).mul (hom_diff d 2 3)
    rw [two_mul]; exact this
  · have := (hom_diff d 0 2).mul (hom_diff d 1 3)
    rw [two_mul]; exact this
  · intro a b hab
    have hb : b = 0 := by
      have := congrArg (eval ![1, 1, 0, 0]) hab
      simpa [G, H, hd0] using this.symm
    subst hb
    refine ⟨?_, rfl⟩
    have := congrArg (eval ![1, 0, 1, 0]) hab
    simpa [G, H, hd0] using this
  · rw [hGH]; exact prod_two d hd 0 3 2 1 hD0
