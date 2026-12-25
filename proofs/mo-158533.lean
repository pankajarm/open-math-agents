import OMAStatements.S_mo_158533
import Mathlib

open OMA.S_mo_158533

namespace OMA_H_S

theorem fac (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    gjmsSphereEig m k = ∏ r ∈ Finset.range (2 * m), (k + r) := by
  unfold gjmsSphereEig
  rw [two_mul, Finset.prod_range_add, ← Finset.prod_range_reflect (fun x => k + (m + x)) m,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  have h1 : k + (m + m) - 1 = k + (m + (m - 1 - j)) + j := by omega
  have h2 : m + m - 1 - j = m + (m - 1 - j) := by omega
  rw [← two_mul] at h1 h2 ⊢
  rw [two_mul m] at h1 h2 ⊢
  rw [h1, h2]
  ring

end OMA_H_S

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_158533.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ _ P hP
    have hr : LinearMap.range P = (LinearMap.ker P)ᗮ := by
      rw [← hP.orthogonal_range, Submodule.orthogonal_orthogonal]
    have hPmem : ∀ u, P u ∈ (LinearMap.ker P)ᗮ := fun u => hr ▸ LinearMap.mem_range_self P u
    have zero : ∀ x, x ∈ LinearMap.ker P → x ∈ (LinearMap.ker P)ᗮ → x = 0 := by
      intro x h1 h2
      exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal h1 h2)
    have inj : ∀ x y, x ∈ (LinearMap.ker P)ᗮ → y ∈ (LinearMap.ker P)ᗮ → P x = P y → x = y := by
      intro x y hx hy h
      have : x - y = 0 := zero _ (by rw [LinearMap.mem_ker, map_sub, h, sub_self])
        (Submodule.sub_mem _ hx hy)
      exact sub_eq_zero.mp this
    refine ⟨hr, ?_, ?_⟩
    · let Q0 : E →ₗ[ℝ] E := ((LinearMap.ker P).starProjection : E →L[ℝ] E).toLinearMap
      have h0 : IsKernelProj P Q0 := by
        refine ⟨fun u => ?_, fun u hu => ?_, fun u => ?_⟩
        · exact Submodule.starProjection_apply_mem _ u
        · exact Submodule.starProjection_eq_self_iff.mpr hu
        · exact Submodule.sub_starProjection_mem_orthogonal u
      refine ⟨Q0, h0, fun Q hQ => ?_⟩
      ext u
      have : Q u - Q0 u = 0 := by
        apply zero
        · exact Submodule.sub_mem _ (hQ.1 u) (h0.1 u)
        · have := Submodule.sub_mem _ (h0.2.2 u) (hQ.2.2 u)
          rwa [sub_sub_sub_cancel_left] at this
      exact sub_eq_zero.mp this
    · intro Q hQ
      obtain ⟨hQ1, hQ2, hQ3⟩ := hQ
      have hinj : Function.Injective (P + Q) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro u hu
        rw [LinearMap.add_apply] at hu
        have hq : Q u = 0 := by
          apply zero _ (hQ1 u)
          rw [eq_neg_of_add_eq_zero_right hu]
          exact Submodule.neg_mem _ (hPmem u)
        rw [hq, add_zero] at hu
        rw [← hQ2 u hu, hq]
      let e := LinearEquiv.ofInjectiveEndo (P + Q) hinj
      let G : E →ₗ[ℝ] E := e.symm.toLinearMap ∘ₗ (LinearMap.id - Q)
      have key : ∀ u, P (G u) = u - Q u ∧ G u ∈ (LinearMap.ker P)ᗮ := by
        intro u
        have h : P (G u) + Q (G u) = u - Q u := by
          have : e (G u) = u - Q u := e.apply_symm_apply _
          exact this
        have hq : Q (G u) = 0 := by
          apply zero _ (hQ1 _)
          have : Q (G u) = (u - Q u) - P (G u) := by rw [← h]; abel
          rw [this]
          exact Submodule.sub_mem _ (hQ3 u) (hPmem _)
        refine ⟨by rw [← h, hq, add_zero], ?_⟩
        have := hQ3 (G u)
        rwa [hq, sub_zero] at this
      have hG : IsGreenOp P Q G := by
        refine ⟨fun u => (key u).1, fun u => ?_, fun u hu => ?_, fun u => (key u).2⟩
        · apply inj _ _ (key _).2 (hQ3 u)
          rw [(key _).1, map_sub, LinearMap.mem_ker.mp (hQ1 u), sub_zero]
          have : Q (P u) = 0 := zero _ (hQ1 _) (by
            have := Submodule.sub_mem _ (hPmem u) (hQ3 (P u))
            rwa [sub_sub_cancel] at this)
          rw [this, sub_zero]
        · show e.symm (u - Q u) = 0
          rw [hQ2 u hu, sub_self, map_zero]
      refine ⟨⟨G, hG, fun G' hG' => ?_⟩, fun G hG => ?_⟩
      · ext u
        exact inj _ _ (hG'.2.2.2 u) (hG.2.2.2 u) (by rw [hG'.1, hG.1])
      obtain ⟨g1, g2, g3, g4⟩ := hG
      refine ⟨?_, ?_, ?_⟩
      · intro a b
        have h1 : inner ℝ (G a) (Q b) = (0:ℝ) :=
          Submodule.inner_left_of_mem_orthogonal (hQ1 b) (g4 a)
        have h2 : inner ℝ (Q a) (G b) = (0:ℝ) :=
          Submodule.inner_right_of_mem_orthogonal (hQ1 a) (g4 b)
        calc inner ℝ (G a) b = inner ℝ (G a) (b - Q b) := by rw [inner_sub_right, h1, sub_zero]
          _ = inner ℝ (G a) (P (G b)) := by rw [g1]
          _ = inner ℝ (P (G a)) (G b) := (hP _ _).symm
          _ = inner ℝ a (G b) := by rw [g1, inner_sub_left, h2, sub_zero]
      · intro f
        change f ∈ LinearMap.range P ↔ _
        rw [hr, Submodule.mem_orthogonal']
      · intro f u hu
        have hf : G f = u - Q u := by rw [← hu, g2]
        refine ⟨by rw [hf, map_sub, LinearMap.mem_ker.mp (hQ1 u), sub_zero, hu], ?_⟩
        rw [hf]
        have h0 : inner ℝ (Q u) (u - Q u) = (0:ℝ) :=
          Submodule.inner_right_of_mem_orthogonal (hQ1 u) (hQ3 u)
        have h := norm_add_sq_real (Q u) (u - Q u)
        rw [add_sub_cancel, h0] at h
        nlinarith [norm_nonneg u, norm_nonneg (u - Q u), sq_nonneg ‖Q u‖]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_4 => simp
    all_goals
      (first | ext i j | ext i) <;> (try fin_cases i) <;> (try fin_cases j) <;>
      simp [cyclePaneitz4, cycleLaplacian4, cycleGreen4, cycleKernelProj4, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num
  · intro m hm
    have h0 : ∀ k : ℕ, gjmsSphereEig m k = 0 ↔ k = 0 := by
      intro k
      rw [OMA_H_S.fac m hm, Finset.prod_eq_zero_iff]
      constructor
      · rintro ⟨r, _, h⟩; omega
      · intro h; exact ⟨0, Finset.mem_range.mpr (by omega), by omega⟩
    refine ⟨OMA_H_S.fac m hm, h0, fun k hk => ?_⟩
    have h1 : (2 * m).factorial ≤ gjmsSphereEig m k := by
      rw [OMA_H_S.fac m hm, ← Finset.prod_range_add_one_eq_factorial]
      exact Finset.prod_le_prod' (fun r _ => by omega)
    have h2 : (0:ℝ) < ((2 * m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h3 : ((2 * m).factorial : ℝ) ≤ (gjmsSphereEig m k : ℝ) := by exact_mod_cast h1
    exact ⟨h1, div_pos one_pos (lt_of_lt_of_le h2 h3), one_div_le_one_div_of_le h2 h3⟩
