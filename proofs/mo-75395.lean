import OMAStatements.S_mo_75395
import Mathlib

namespace OMA.W257L

theorem even_split {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} (b : Module.Basis (Fin n) ℤ L) (v : L)
    (hv : ∀ i, ((b.repr v i : ℤ) : ZMod 2) = 0) : ∃ u : L, v = u + u := by
  have hk : ∀ i, ∃ k : ℤ, b.repr v i = 2 * k := by
    intro i
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (hv i)
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by simpa using hk⟩
  choose k hk using hk
  refine ⟨∑ i, k i • b i, ?_⟩
  rw [← Finset.sum_add_distrib]
  conv_lhs => rw [← b.sum_repr v]
  apply Finset.sum_congr rfl
  intro i _
  rw [hk i, ← add_smul]
  congr 1
  ring

theorem norm_double {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) :
    ‖u + u‖ = 2 * ‖u‖ := by
  rw [← two_smul ℝ u, norm_smul]
  norm_num

end OMA.W257L

theorem OMA.solution : type_of% @OMA.S_mo_75395.main := by
  classical
  intro n E _ _ L b
  simp only
  set S := {x : L // x ≠ 0 ∧ ∀ y : L, y ≠ 0 → ‖(x : E)‖ ≤ ‖(y : E)‖} with hS
  let φ : S → (Fin n → ZMod 2) := fun x i => ((b.repr x.1 i : ℤ) : ZMod 2)
  have hpos : ∀ x : S, 0 < ‖(x.1 : E)‖ := by
    intro x
    rw [norm_pos_iff]
    intro h
    apply x.2.1
    exact Subtype.ext h
  have hnz : ∀ x : S, φ x ≠ 0 := by
    intro x hx
    obtain ⟨u, hu⟩ := OMA.W257L.even_split b x.1 (fun i => congrFun hx i)
    have hu0 : u ≠ 0 := by
      intro h
      apply x.2.1
      rw [hu, h, add_zero]
    have h1 := x.2.2 u hu0
    have h2 : ‖(x.1 : E)‖ = 2 * ‖(u : E)‖ := by
      rw [hu, Submodule.coe_add, OMA.W257L.norm_double]
    have h3 := hpos x
    linarith
  have hfib : ∀ x y : S, φ x = φ y → x = y ∨ x = ⟨-y.1, by
      refine ⟨neg_ne_zero.2 y.2.1, ?_⟩
      intro z hz
      rw [Submodule.coe_neg, norm_neg]
      exact y.2.2 z hz⟩ := by
    intro x y hxy
    have hxy' : ∀ i, ((b.repr x.1 i : ℤ) : ZMod 2) = ((b.repr y.1 i : ℤ) : ZMod 2) :=
      fun i => congrFun hxy i
    obtain ⟨u, hu⟩ := OMA.W257L.even_split b (x.1 - y.1) (by
      intro i
      rw [map_sub, Finsupp.sub_apply, Int.cast_sub, hxy' i, sub_self])
    obtain ⟨w, hw⟩ := OMA.W257L.even_split b (x.1 + y.1) (by
      intro i
      rw [map_add, Finsupp.add_apply, Int.cast_add, hxy' i]
      generalize ((b.repr y.1 i : ℤ) : ZMod 2) = a
      fin_cases a <;> decide)
    by_cases hu0 : u = 0
    · left
      apply Subtype.ext
      rw [hu0, add_zero, sub_eq_zero] at hu
      exact hu
    by_cases hw0 : w = 0
    · right
      apply Subtype.ext
      rw [hw0, add_zero, add_eq_zero_iff_eq_neg] at hw
      exact hw
    exfalso
    have hxy1 := x.2.2 y.1 y.2.1
    have hyx1 := y.2.2 x.1 x.2.1
    have hxu := x.2.2 u hu0
    have hxw := x.2.2 w hw0
    have hpar := parallelogram_law_with_norm ℝ (x.1 : E) (y.1 : E)
    have e1 : ‖(x.1 : E) + (y.1 : E)‖ = 2 * ‖(w : E)‖ := by
      rw [← Submodule.coe_add, hw, Submodule.coe_add, OMA.W257L.norm_double]
    have e2 : ‖(x.1 : E) - (y.1 : E)‖ = 2 * ‖(u : E)‖ := by
      rw [← Submodule.coe_sub, hu, Submodule.coe_add, OMA.W257L.norm_double]
    rw [e1, e2] at hpar
    have hm := hpos x
    have hxyeq : ‖(y.1 : E)‖ = ‖(x.1 : E)‖ := le_antisymm hyx1 hxy1
    rw [hxyeq] at hpar
    nlinarith [mul_le_mul hxu hxu hm.le (norm_nonneg _), mul_le_mul hxw hxw hm.le (norm_nonneg _)]
  rcases isEmpty_or_nonempty S with hE | hN
  · refine ⟨inferInstance, ?_⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  let r := Function.invFun φ
  let ψ : S → {v : Fin n → ZMod 2 // v ≠ 0} × Bool := fun x => (⟨φ x, hnz x⟩, decide (x = r (φ x)))
  have hinj : Function.Injective ψ := by
    intro x y hxy
    simp only [ψ, Prod.mk.injEq, Subtype.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have hrx : φ (r (φ x)) = φ x := Function.invFun_eq ⟨x, rfl⟩
    rw [h1] at h2
    by_cases hx : x = r (φ y)
    · have hy : y = r (φ y) := by simpa [hx] using h2.symm
      rw [hx, ← hy]
    · have hy : ¬ y = r (φ y) := by simpa [hx] using h2.symm
      rw [h1] at hrx
      rcases hfib x (r (φ y)) (by rw [hrx, h1]) with h | h
      · exact absurd h hx
      rcases hfib y (r (φ y)) hrx.symm with h' | h'
      · exact absurd h' hy
      exact h.trans h'.symm
  have hfin : Finite S := Finite.of_injective ψ hinj
  refine ⟨hfin, ?_⟩
  have hle := Nat.card_le_card_of_injective ψ hinj
  refine hle.trans (le_of_eq ?_)
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_bool,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp [mul_comm]
