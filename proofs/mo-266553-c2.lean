import OMAStatements.S_mo_266553_c2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_266553_c2
open scoped Topology ContDiff

private lemma smallNorm (x : Plane) :
    ‖(1 / 4 : ℝ) • x‖ = (1 / 4 : ℝ) * ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/4)]

private lemma expandTest {u : Plane → ℝ} (h : Test u) : Test (expand u) := by
  obtain ⟨hu,R,hR⟩ := h
  refine ⟨hu.comp (contDiff_const_smul (1/4 : ℝ)), 4 * R, ?_⟩
  intro x hx
  apply hR
  rw [smallNorm]
  linarith

private lemma sumTest {u v : Plane → ℝ} (h : Test u) (k : Test v) : Test (u + v) := by
  obtain ⟨hu,R,hR⟩ := h
  obtain ⟨hv,S,hS⟩ := k
  refine ⟨hu.add hv, max R S, ?_⟩
  intro x hx
  rw [Pi.add_apply, hR x (lt_of_le_of_lt (le_max_left R S) hx),
    hS x (lt_of_le_of_lt (le_max_right R S) hx), add_zero]

private lemma flat {u : Plane → ℝ} {x : Plane} {a : ℝ}
    (h : ∀ᶠ y in 𝓝 x, u y = a) : fderiv ℝ u x = 0 := by
  have e : u =ᶠ[𝓝 x] (fun _ => a) := h
  rw [e.fderiv_eq, fderiv_const_apply]

theorem OMA.solution : type_of% @OMA.S_mo_266553_c2.main := by
  rintro Q ⟨h0,hscale,hadd⟩ b hb hone hout
  have family : ∀ n : ℕ, ∃ u, Test u ∧ (∀ x, ‖x‖ ≤ 1 → u x = (n : ℝ)) ∧
      Q u = n * Q b := by
    intro n
    induction n with
    | zero =>
      exact ⟨0, ⟨contDiff_const,0,fun _ _ => rfl⟩, fun _ _ => by simp, by simp [h0]⟩
    | succ n ih =>
      obtain ⟨u,hu,hin,he⟩ := ih
      have hv := expandTest hu
      have hvconst (x : Plane) (hx : ‖x‖ < 4) : expand u x = n := by
        apply hin
        rw [smallNorm]
        linarith
      refine ⟨b + expand u, sumTest hb hv, ?_, ?_⟩
      · intro x hx
        rw [Pi.add_apply, hone x hx, hvconst x (by linarith), Nat.cast_succ, add_comm]
      · have sep : ∀ x, fderiv ℝ b x = 0 ∨ fderiv ℝ (expand u) x = 0 := by
          intro x
          by_cases hx : 2 < ‖x‖
          · left
            apply flat (a := 0)
            have h : ∀ᶠ y in 𝓝 x, 2 < ‖y‖ :=
              (isOpen_lt continuous_const continuous_norm).mem_nhds hx
            exact h.mono hout
          · right
            apply flat (a := (n : ℝ))
            have h : ∀ᶠ y in 𝓝 x, ‖y‖ < 4 :=
              (isOpen_lt continuous_norm continuous_const).mem_nhds (by linarith : ‖x‖ < 4)
            exact h.mono hvconst
        rw [hadd _ _ hb hv sep, hscale u hu, he, Nat.cast_succ]
        ring
  refine ⟨family, ?_⟩
  rintro χ _ hχ E _ _ T hT hn ⟨C,hC⟩
  have hp : 0 < ‖T χ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hn) _
  obtain ⟨n,hnat⟩ := exists_nat_gt (max 0 (C * Q b / ‖T χ‖ ^ 2))
  have npos := (max_lt_iff.mp hnat).1
  have hlarge := (div_lt_iff₀ hp).mp (max_lt_iff.mp hnat).2
  obtain ⟨u,hu,hin,he⟩ := family n
  have eq : χ * u = (n : ℝ) • χ := by
    funext x
    rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · rw [hin x hx, mul_comm]
    · rw [hχ x hx, zero_mul, mul_zero]
  specialize hC u hu
  rw [eq, hT, norm_smul, Real.norm_natCast, he] at hC
  linarith only [hC, mul_lt_mul_of_pos_left hlarge npos]
