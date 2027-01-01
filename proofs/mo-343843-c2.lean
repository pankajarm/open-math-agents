import OMAStatements.S_mo_343843_c2
import Mathlib.Tactic.Linarith

open OMA.S_mo_343843_c2 Finset

theorem OMA.solution : type_of% @OMA.S_mo_343843_c2.main := by
  intro I _ _ _ q pos
  have nq (i) : (q i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos i).ne'
  have iffC (t : I → ℂ) (v : I → I → ℂ) : compatible q t v ↔
        (∀ i, t i = (q i : ℂ) ∨ t i = -(q i : ℂ)) ∧
        (∀ i j, v i j = if i = j then t i / (q i : ℂ)^2 else 0) := by
    constructor
    · rintro ⟨adj,cardy⟩
      have diag (i j : I) : (q j : ℂ)^2 * v i j = t i * (if i = j then 1 else 0) := by
        have e := adj i (fun k => if k = j then 1 else 0)
        rw [sum_eq_single j] at e
        · simpa using e
        · intro k _ hk
          simp [hk]
        · simp
      constructor
      · intro i
        have e := diag i i
        have c := cardy i i
        rw [if_pos rfl, mul_one] at e
        rw [if_pos rfl] at c
        apply sq_eq_sq_iff_eq_or_eq_neg.mp
        linear_combination (q i : ℂ)^2 * c - t i * e
      · intro i j
        have e := diag i j
        by_cases h : i = j
        · subst j
          rw [if_pos rfl]
          exact (eq_div_iff (pow_ne_zero 2 (nq i))).2 (by simpa [mul_comm] using e)
        · rw [if_neg h]
          rw [if_neg h, mul_zero] at e
          exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 (nq j))
    · rintro ⟨sign,form⟩
      constructor
      · intro i x
        rw [sum_eq_single i]
        · rw [form,if_pos rfl]
          have := nq i
          field_simp
        · intro j _ ne
          rw [form,if_neg ne.symm,mul_zero]
        · simp
      · intro i j
        rw [form]
        by_cases h : i = j
        · subst j
          rw [if_pos rfl,← mul_div_assoc,← sq, sq_eq_sq_iff_eq_or_eq_neg.mpr (sign i),
            div_self (pow_ne_zero 2 (nq i)), if_pos rfl]
        · simp [h]
  refine ⟨iffC, ?_, ?_⟩
  · intro t
    constructor
    · rintro ⟨v,h,_⟩
      exact ((iffC t v).1 h).1
    · intro s
      refine ⟨fun i j => if i = j then t i / (q i : ℂ)^2 else 0,
        (iffC _ _).2 ⟨s,fun _ _ => rfl⟩, ?_⟩
      intro v hv
      exact funext fun i => funext fun j => ((iffC t v).1 hv).2 i j
  · rintro ⟨σ,h⟩
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    have e := congrArg Complex.re (h i)
    simp only [Complex.ofReal_re,Complex.neg_re] at e
    linarith [pos i,pos (σ i)]
