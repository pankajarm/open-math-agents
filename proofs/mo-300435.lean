import OMAStatements.S_mo_300435
import Mathlib

namespace OMA.S_mo_300435.Aux

noncomputable def S {R : Type*} [DivisionRing R] (k : ℕ) (a : ℕ → ℚ) (z : R) : R :=
  ∑ i ∈ Finset.Icc 1 k, (a i : R) * z ^ i

theorem S_map {R R' : Type*} [DivisionRing R] [DivisionRing R'] (f : R →+* R')
    (k : ℕ) (a : ℕ → ℚ) (z : R) : f (S k a z) = S k a (f z) := by
  unfold S
  simp [map_sum, map_mul, map_pow, map_ratCast]

theorem root_exists (n : ℕ) (hn : 0 < n) (w : ℂ) (h : w ^ n = 1) :
    ∃ j < n, w = OMA.S_mo_300435.rootAt n j := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, hi, H⟩ := (Complex.isPrimitiveRoot_exp n hn.ne').eq_pow_of_pow_eq_one h
  refine ⟨i, hi, ?_⟩
  rw [← H, OMA.S_mo_300435.rootAt, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem re_S (n k j : ℕ) (a : ℕ → ℚ) :
    (S k a (OMA.S_mo_300435.rootAt n j)).re = OMA.S_mo_300435.cosineSum n k j a := by
  unfold S OMA.S_mo_300435.cosineSum
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [OMA.S_mo_300435.rootAt, ← Complex.exp_nat_mul,
    show ((a i : ℚ) : ℂ) = ((a i : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  congr 1
  rw [show (i : ℂ) * (2 * Real.pi * Complex.I * (j / (n : ℂ)))
      = ((2 * Real.pi * j * i / n : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

theorem conj_S (k : ℕ) (a : ℕ → ℚ) (w : ℂ) (hw : ‖w‖ = 1) :
    (starRingEnd ℂ) (S k a w) = S k a w⁻¹ := by
  rw [S_map, Complex.inv_eq_conj hw]

end OMA.S_mo_300435.Aux

open IntermediateField in
theorem OMA.solution : type_of% @OMA.S_mo_300435.main := by
  intro n k hn hk ζ hζ a σ
  intro α hα
  have hαS : α = OMA.S_mo_300435.Aux.S k a (OMA.S_mo_300435.generator ζ) := rfl
  clear_value α
  set φ : ℚ⟮ζ⟯ →+* ℂ := algebraMap ℚ⟮ζ⟯ ℂ with hφ
  have hφx : ∀ x : ℚ⟮ζ⟯, φ x = (x : ℂ) := fun x => rfl
  set g : ℚ⟮ζ⟯ := OMA.S_mo_300435.generator ζ with hg
  have hgζ : φ g = ζ := rfl
  have hσα : σ α = OMA.S_mo_300435.Aux.S k a (σ g) := by
    rw [hαS]
    exact OMA.S_mo_300435.Aux.S_map (σ : ℚ⟮ζ⟯ ≃+* ℚ⟮ζ⟯).toRingHom k a g
  have hg1 : g ^ n = 1 := by
    apply φ.injective
    rw [map_pow, hgζ, hζ, map_one]
  have hζ'1 : (φ (σ g)) ^ n = 1 := by
    rw [← map_pow, ← map_pow, hg1, map_one, map_one]
  have hnorm : ∀ w : ℂ, w ^ n = 1 → ‖w‖ = 1 := fun w hw =>
    Complex.norm_eq_one_of_pow_eq_one hw hn.ne'
  -- realness of α gives S g = S g⁻¹
  have hreal : OMA.S_mo_300435.Aux.S k a g = OMA.S_mo_300435.Aux.S k a g⁻¹ := by
    apply φ.injective
    rw [OMA.S_mo_300435.Aux.S_map, OMA.S_mo_300435.Aux.S_map, map_inv₀, hgζ,
      ← OMA.S_mo_300435.Aux.conj_S k a ζ (hnorm ζ hζ), ← hgζ, ← OMA.S_mo_300435.Aux.S_map,
      ← hαS, hφx]
    exact (Complex.conj_eq_iff_im.2 hα).symm
  have hreal' : OMA.S_mo_300435.Aux.S k a (σ g) = OMA.S_mo_300435.Aux.S k a (σ g)⁻¹ := by
    have := congrArg (fun x => (σ : ℚ⟮ζ⟯ ≃+* ℚ⟮ζ⟯).toRingHom x) hreal
    rw [OMA.S_mo_300435.Aux.S_map, OMA.S_mo_300435.Aux.S_map, map_inv₀] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [← hφx, hσα]
    apply Complex.conj_eq_iff_im.1
    rw [OMA.S_mo_300435.Aux.S_map, OMA.S_mo_300435.Aux.conj_S k a _ (hnorm _ hζ'1),
      ← map_inv₀, ← OMA.S_mo_300435.Aux.S_map, ← hreal', OMA.S_mo_300435.Aux.S_map]
  · obtain ⟨j, hj, hj'⟩ := OMA.S_mo_300435.Aux.root_exists n hn ζ hζ
    obtain ⟨j', hj2, hj2'⟩ := OMA.S_mo_300435.Aux.root_exists n hn _ hζ'1
    refine ⟨j, hj, j', hj2, hj', hj2', ?_, ?_⟩
    · rw [← hφx, hαS, OMA.S_mo_300435.Aux.S_map, hgζ, hj', OMA.S_mo_300435.Aux.re_S]
    · rw [← hφx, hσα, OMA.S_mo_300435.Aux.S_map, hj2', OMA.S_mo_300435.Aux.re_S]
