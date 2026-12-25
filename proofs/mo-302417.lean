import OMAStatements.S_mo_302417
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302417.main := by
  refine ⟨?_, ?_⟩
  · intro n W _ _ deg w J h
    have key : ∀ i, deg i ≠ ⊥ → 2 * i = n ∧ Even i := by
      intro i hi
      obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hi
      have hp := h.positive i u hu hu0
      have hJ := h.J_deg i u hu
      have h2 : i + i = n := by
        by_contra hc
        rw [h.pairing i i hc u hu _ hJ] at hp
        exact lt_irrefl _ hp
      refine ⟨by omega, ?_⟩
      rcases Int.even_or_odd i with he | ho
      · exact he
      · exfalso
        have ha := h.antisymm i i u hu _ hJ
        rw [Int.negOnePow_odd _ (ho.mul ho)] at ha
        have hb := h.J_inv u (J u)
        rw [h.J_sq, map_neg] at hb
        simp at ha
        linarith
    refine ⟨key, ?_⟩
    rintro ⟨i, hi⟩
    obtain ⟨h1, ⟨r, hr⟩⟩ := key i hi
    exact ⟨r, by omega⟩
  · intro n hn
    let w : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun u v => u.1 * v.2 - u.2 * v.1)
        (fun a b c => by simp; ring) (fun a b c => by simp; ring)
        (fun a b c => by simp; ring) (fun a b c => by simp; ring)
    let J : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      (-(LinearMap.snd ℝ ℝ ℝ)).prod (LinearMap.fst ℝ ℝ ℝ)
    have hw : ∀ u v, w u v = u.1 * v.2 - u.2 * v.1 := fun _ _ => rfl
    have hJ : ∀ u, J u = (-u.2, u.1) := fun _ => rfl
    let deg : ℤ → Submodule ℝ (ℝ × ℝ) := fun i => if i = n / 2 then ⊤ else ⊥
    have hdeg : ∀ i u, u ∈ deg i → u ≠ 0 → i = n / 2 := by
      intro i u hu hu0
      by_contra hc
      simp only [deg, if_neg hc, Submodule.mem_bot] at hu
      exact hu0 hu
    have hpos : ∀ u : ℝ × ℝ, u ≠ 0 → 0 < w u (J u) := by
      intro u hu
      rw [hw, hJ]
      have : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hu (Prod.ext hc.1 hc.2)
      rcases this with h | h
      · nlinarith [mul_self_pos.2 h, mul_self_nonneg u.2]
      · nlinarith [mul_self_pos.2 h, mul_self_nonneg u.1]
    refine ⟨deg, w, J, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i j hij u hu v hv
      by_cases hu0 : u = 0
      · simp [hu0]
      by_cases hv0 : v = 0
      · simp [hv0]
      have := hdeg i u hu hu0
      have := hdeg j v hv hv0
      omega
    · intro i j u hu v hv
      by_cases hu0 : u = 0
      · simp [hu0]
      by_cases hv0 : v = 0
      · simp [hv0]
      have hi := hdeg i u hu hu0
      have hj := hdeg j v hv hv0
      have he : Even (i * j) := by
        have : Even i := ⟨n / 4, by omega⟩
        exact this.mul_right j
      rw [Int.negOnePow_even _ he, hw, hw]
      push_cast
      ring
    · intro i u hu
      by_cases hu0 : u = 0
      · simp [hu0]
      have hi := hdeg i u hu hu0
      simp [deg, hi]
    · intro u
      simp [hJ, Prod.ext_iff]
    · intro u v
      simp only [hw, hJ]
      ring
    · intro i u _ hu0
      exact hpos u hu0
    · simp [deg]
    · intro u hu
      exact ⟨J u, (hpos u hu).ne'⟩
