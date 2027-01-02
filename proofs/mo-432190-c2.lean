import OMAStatements.S_mo_432190_c2
import Mathlib

namespace P432190
open OMA.S_mo_432190_c2

theorem height {g : ℕ} {F : Type} {D Drel ell : F → ℝ} {h : F → Fin (2 ^ g) → ℝ}
    (hD : ∀ E, 1 ≤ D E) (hDr : ∀ E, 1 ≤ Drel E) (hC : AveragedColmez g Drel ell h)
    (hB : BoundedBelow g h) (hL : LogDerivBound D ell) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, ∀ E Φ, h E Φ ≤ C * D E ^ ε := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨C, hCC⟩ := hL ε he
  refine ⟨2 ^ g * C + 2 ^ g * |b|, fun E Φ => ?_⟩
  have h2 : (0:ℝ) < 2 ^ g := by positivity
  have h1 : 1 ≤ D E ^ ε := Real.one_le_rpow (hD E) he.le
  have hs : h E Φ + b ≤ ∑ Ψ, (h E Ψ + b) :=
    Finset.single_le_sum (f := fun Ψ => h E Ψ + b) (fun Ψ _ => by linarith [hb E Ψ]) (Finset.mem_univ Φ)
  rw [Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  push_cast at hs
  have h3 := hC E
  have h4 : ∑ Ψ, h E Ψ ≤ 2 ^ g * |ell E| := by
    have h5 : (1 / 2 ^ g : ℝ) * ∑ Ψ, h E Ψ ≤ |ell E| := by
      rw [h3]
      have := Real.log_nonneg (hDr E)
      have h6 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
      have h7 : 0 ≤ (g:ℝ) / 2 * Real.log (2 * Real.pi) := by positivity
      have := neg_abs_le (ell E)
      have := abs_nonneg (ell E)
      linarith
    calc ∑ Ψ, h E Ψ = 2 ^ g * ((1 / 2 ^ g : ℝ) * ∑ Ψ, h E Ψ) := by field_simp
      _ ≤ _ := by gcongr
  have h8 : 2 ^ g * |ell E| ≤ 2 ^ g * (C * D E ^ ε) := by gcongr; exact hCC E
  have h9 : 2 ^ g * |b| * 1 ≤ 2 ^ g * |b| * D E ^ ε := by gcongr
  have h10 : (1:ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
  have h11 : (2 ^ g - 1) * b ≤ 2 ^ g * |b| := by
    have := le_abs_self b
    have := abs_nonneg b
    nlinarith
  nlinarith

theorem orbit {g : ℕ} {F : Type} {D : F → ℝ} {h deg : F → Fin (2 ^ g) → ℝ}
    (hD : ∀ E, 1 ≤ D E) (hdeg : ∀ E Φ, 1 ≤ deg E Φ)
    (hh : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ E Φ, h E Φ ≤ C * D E ^ ε) (κ : ℝ) (hk : 0 < κ)
    (hI : IsogenyBound g D h deg κ) : ∃ c : ℝ, 0 < c ∧ ∀ E Φ, c * D E ^ (1 / κ) ≤ deg E Φ := by
  obtain ⟨c, hc, hI⟩ := hI
  obtain ⟨C, hC⟩ := hh (1 / (2 * κ)) (by positivity)
  -- `D^(1/κ) ≤ a * max h deg`
  set a : ℝ := c ^ (1 / κ) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hc _
  have h1 : ∀ E Φ, D E ^ (1 / κ) ≤ a * max (h E Φ) (deg E Φ) := by
    intro E Φ
    have hm : 0 ≤ max (h E Φ) (deg E Φ) := le_trans (by linarith [hdeg E Φ]) (le_max_right _ _)
    have := Real.rpow_le_rpow (by linarith [hD E]) (hI E Φ) (show 0 ≤ 1 / κ by positivity)
    rwa [Real.mul_rpow hc.le (Real.rpow_nonneg hm _), ← Real.rpow_mul hm, mul_one_div_cancel hk.ne',
      Real.rpow_one] at this
  set M : ℝ := (a * |C| + 1) ^ 2 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ a * |C| := by positivity
    nlinarith
  have hMa : 0 < M + a := by linarith
  refine ⟨1 / (M + a), by positivity, fun E Φ => ?_⟩
  have hd := hdeg E Φ
  rw [one_div, inv_mul_le_iff₀ hMa]
  rcases le_total (h E Φ) (deg E Φ) with hle | hle
  · have := h1 E Φ
    rw [max_eq_right hle] at this
    nlinarith
  · have h2 := h1 E Φ
    rw [max_eq_left hle] at h2
    have hx : D E ^ (1 / κ) = (D E ^ (1 / (2 * κ))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hD E])]
      congr 1; push_cast; field_simp
    set x := D E ^ (1 / (2 * κ)) with hxd
    have hx1 : 1 ≤ x := Real.one_le_rpow (hD E) (by positivity)
    have h3 : x ^ 2 ≤ a * |C| * x := by
      rw [← hx]
      calc _ ≤ a * h E Φ := h2
        _ ≤ a * (C * x) := by gcongr; exact hC E Φ
        _ ≤ a * (|C| * x) := by gcongr; exact le_abs_self C
        _ = _ := by ring
    have h4 : x ≤ a * |C| := by nlinarith
    rw [hx]
    have h5 : x ^ 2 ≤ M := by
      rw [hM]; gcongr; linarith
    nlinarith

theorem finiteness {g : ℕ} {F : Type} {D : F → ℝ} {deg : F → Fin (2 ^ g) → ℝ} (hD : ∀ E, 1 ≤ D E)
    (κ : ℝ) (hk : 0 < κ) (ho : ∃ c : ℝ, 0 < c ∧ ∀ E Φ, c * D E ^ (1 / κ) ≤ deg E Φ) (hH : Hermite D)
    (N : ℝ) : {p : F × Fin (2 ^ g) | deg p.1 p.2 ≤ N}.Finite := by
  obtain ⟨c, hc, ho⟩ := ho
  refine ((hH ((N / c) ^ κ)).prod (Set.finite_univ)).subset ?_
  rintro ⟨E, Φ⟩ hp
  refine ⟨?_, trivial⟩
  have h0 : 0 ≤ D E := by linarith [hD E]
  have h1 : D E ^ (1 / κ) ≤ N / c := by
    rw [le_div_iff₀ hc]; linarith [ho E Φ, show deg E Φ ≤ N from hp]
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h1 hk.le
  rwa [← Real.rpow_mul h0, one_div_mul_cancel hk.ne', Real.rpow_one] at h2

end P432190

theorem OMA.solution : type_of% @OMA.S_mo_432190_c2.main := by
  refine ⟨fun g F D Drel ell h deg hD hDr hdeg hC hB hL => ?_, ?_⟩
  · have hh := P432190.height hD hDr hC hB hL
    exact ⟨hh, fun κ hk hI => ⟨P432190.orbit hD hdeg hh κ hk hI,
      P432190.finiteness hD κ hk (P432190.orbit hD hdeg hh κ hk hI)⟩⟩
  · refine ⟨fun n => n + 1, fun _ => 0, fun n _ => n + 1, fun _ _ => 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n; simp
    · intro _ _; rfl
    · exact ⟨0, fun n _ => by simp; positivity⟩
    · intro ε _; exact ⟨0, fun n => by simp⟩
    · exact ⟨1, one_pos, fun n _ => by simp⟩
    · intro B
      refine (Set.finite_Iic ⌊B⌋₊).subset fun n hn => ?_
      have : (n:ℝ) + 1 ≤ B := hn
      exact Nat.le_floor (by linarith)
