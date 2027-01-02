import OMAStatements.S_mo_308079_c2
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Group.Prod

open OMA.S_mo_308079_c2

theorem OMA.solution : type_of% @OMA.S_mo_308079_c2.main := by
  have h0 : symbol 0 = 0 := by simp [symbol]
  have hn (k : Mode) (hk : k ≠ 0) : symbol k ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    have hr := congrArg Complex.re he
    simp [symbol] at hi hr
    exact hk (Prod.ext hi hr)
  have ker (f : Coeff) : dbar f = 0 ↔ ∀ k ≠ 0, f k = 0 := by
    constructor
    · intro h k hk
      exact (mul_eq_zero.mp (congrFun h k)).resolve_left (hn k hk)
    · intro h
      funext k
      by_cases hk : k = 0
      · simp [dbar, hk, h0]
      · simp [dbar, h k hk]
  have ex (g : Coeff) (hg : finiteModes g) : exactForm g ↔ g 0 = 0 := by
    constructor
    · rintro ⟨u, _, rfl⟩
      simp [dbar, h0]
    · intro h
      obtain ⟨t, ht⟩ := hg
      refine ⟨fun k => g k / symbol k, ⟨t, fun k hk => by simp [ht k hk]⟩, ?_⟩
      funext k
      by_cases hk : k = 0
      · simp [dbar, hk, h]
      · exact mul_div_cancel₀ _ (hn k hk)
  refine ⟨ker, ex, ?_⟩
  intro s hs
  have pair (f g : Coeff) (hf : dbar f = 0) : traceProduct s f g = f 0 * g 0 := by
    unfold traceProduct
    rw [Finset.sum_eq_single_of_mem 0 hs]
    · simp
    · intro k _ hk
      simp [(ker f).mp hf k hk]
  let one : Coeff := fun k => if k = 0 then 1 else 0
  have fo : finiteModes one := ⟨{0}, by simp [one]⟩
  have ho : dbar one = 0 := (ker one).mpr fun k hk => by simp [one, hk]
  refine ⟨pair, ?_, ?_⟩
  · intro g hg
    rw [ex g hg]
    constructor
    · intro hall
      simpa [pair one g ho, one] using hall one ho
    · intro h f hf
      rw [pair f g hf, h, mul_zero]
  · intro f hf
    constructor
    · intro hall
      funext k
      by_cases hk : k = 0
      · subst k
        simpa [pair f one hf, one] using hall one fo
      · exact (ker f).mp hf k hk
    · rintro rfl g _
      simp [traceProduct]
