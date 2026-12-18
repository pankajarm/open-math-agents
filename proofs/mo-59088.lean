import OMAStatements.S_mo_59088
import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic

theorem OMA.solution : type_of% @OMA.S_mo_59088.main := by
  intro K _ _ _ _
  have hfrob : ∀ x y : K, OMA.S_mo_59088.onCurve x y →
      OMA.S_mo_59088.onCurve (x^5) (y^5) := by
    intro x y h
    unfold OMA.S_mo_59088.onCurve at h ⊢
    rw [← pow_mul, mul_comm, pow_mul, h, sub_pow_expChar]
  refine ⟨hfrob, ?_⟩
  intro J _ aj F hne hinj hF
  have hit : ∀ (m : ℕ) (x y : K), OMA.S_mo_59088.onCurve x y →
      F^[m] (aj x y) = aj (x^(5^m)) (y^(5^m)) ∧
        OMA.S_mo_59088.onCurve (x^(5^m)) (y^(5^m)) := by
    intro m
    induction m with
    | zero => intro x y h; simp [h]
    | succ m ih =>
      intro x y h
      obtain ⟨h1, h2⟩ := ih x y h
      have e : ∀ z : K, (z^(5^m))^5 = z^(5^(m+1)) := fun z => by
        rw [← pow_mul, ← pow_succ]
      have h3 := hfrob _ _ h2
      rw [e, e] at h3
      refine ⟨?_, h3⟩
      rw [Function.iterate_succ_apply', h1, hF _ _ h2, e, e]
  have h00 : OMA.S_mo_59088.onCurve (0:K) 0 := by
    unfold OMA.S_mo_59088.onCurve
    ring
  refine ⟨⟨aj 0 0, ?_⟩, fun x y h => ⟨x^5, y^5, hfrob x y h, hF x y h⟩, ?_⟩
  · rw [hF 0 0 h00]
    have : (0:K)^5 = 0 := by ring
    rw [this]
    exact hne 0 0 h00
  · intro n hn
    have hp : (Polynomial.X ^ 5 ^ n - Polynomial.X : Polynomial K) ≠ 0 :=
      FiniteField.X_pow_card_pow_sub_X_ne_zero K (by omega) (by norm_num)
    have hfin := Polynomial.finite_setOfPred_isRoot hp
    obtain ⟨x, hx⟩ := (hfin.infinite_compl).nonempty
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero] at hx
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^5 - x) (by norm_num : 0 < 2)
    have hc : OMA.S_mo_59088.onCurve x y := hy
    refine ⟨x, y, hc, fun h => hx ?_⟩
    obtain ⟨h1, h2⟩ := hit n x y hc
    rw [h1] at h
    exact hinj _ _ _ _ h2 hc h
