import OMAStatements.S_mo_286194
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286194.main := by
  unfold OMA.S_mo_286194.Hopf
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    constructor
    · intro h
      by_cases hz : z = -1
      · subst hz
        have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        subst hx hy
        exact ⟨0, 0, 1, 0, by norm_num, by norm_num⟩
      · have hz1 : 0 < 1 + z := by
          have : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (z+1)]
          rcases lt_or_eq_of_le this with h' | h'
          · linarith
          · exact absurd h'.symm hz
        obtain ⟨a, ha, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a^2 = (1+z)/2 :=
          ⟨Real.sqrt ((1+z)/2), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
        have ha0 : a ≠ 0 := ne_of_gt ha
        have key : (x/(2*a))^2 + (-y/(2*a))^2 = (1-z)/2 := by
          field_simp
          rw [ha2]
          linear_combination h
        refine ⟨a, 0, x/(2*a), -y/(2*a), by linear_combination ha2 + key, ?_⟩
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp only; field_simp; ring
        · simp only; field_simp; ring
        · simp only; linear_combination ha2 - key
    · rintro ⟨a, b, c, d, hn, hh⟩
      simp only [Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl, rfl⟩ := hh
      linear_combination (a^2+b^2+c^2+d^2+1) * hn
  · intro a b c d e f g h n1 n2
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h1' : a*c+b*d = e*g+f*h := by linarith
      have h2' : b*c-a*d = f*g-e*h := by linarith
      obtain ⟨u, hu⟩ : ∃ u, u = a*e+b*f+c*g+d*h := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v, v = a*f-b*e+c*h-d*g := ⟨_, rfl⟩
      have He : e = u*a-v*b := by
        rw [hu, hv]
        linear_combination (-g) * h1' + h * h2' - e/2 * n1 - e/2*n2 - e/2 * h3
      have Hf : f = u*b+v*a := by
        rw [hu, hv]
        linear_combination (-g) * h2' - h * h1' - f/2 * n1 - f/2*n2 - f/2 * h3
      have Hg : g = u*c-v*d := by
        rw [hu, hv]
        linear_combination (-e) * h1' - f * h2' - g/2 * n1 - g/2*n2 + g/2 * h3
      have Hh : h = u*d+v*c := by
        rw [hu, hv]
        linear_combination e * h2' - f * h1' - h/2 * n1 - h/2*n2 + h/2 * h3
      refine ⟨u, v, ?_, He, Hf, Hg, Hh⟩
      rw [He, Hf, Hg, Hh] at n2
      linear_combination n2 - (u^2+v^2) * n1
    · rintro ⟨u, v, huv, rfl, rfl, rfl, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · linear_combination (-(2*(a*c+b*d))) * huv
      · linear_combination (-(2*(b*c-a*d))) * huv
      · linear_combination (-(a^2+b^2-c^2-d^2)) * huv
  · intro a b c d e f g h n1 _ h2
    linear_combination (4*(e^2+f^2+g^2+h^2)) * n1 - 4*(a*f-b*e+c*h-d*g) * h2
