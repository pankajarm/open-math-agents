import OMAStatements.S_mo_282717_c2
import Mathlib

namespace P5_282717

open OMA.S_mo_282717_c2
open Polynomial

theorem fin2 {O : Type} [CommRing O] [IsDomain O] [CharZero O] (A B C c : O) (hC : C ≠ 0) :
    {t : O | C = c * (A + B * t - 432 * t ^ 2)}.Finite := by
  classical
  by_cases hc : c = 0
  · subst hc
    convert Set.finite_empty
    ext t; simp [hC]
  let P : O[X] := Polynomial.C (c * A - C) + Polynomial.C (c * B) * X + Polynomial.monomial 2 (-(432 * c))
  have hP : P ≠ 0 := by
    intro h
    have h2 : P.coeff 2 = 0 := by rw [h]; simp
    have : P.coeff 2 = -(432 * c) := by simp only [P, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_monomial]; simp
    rw [this] at h2
    have h3 : (432 : O) * c = 0 := by simpa using h2
    rcases mul_eq_zero.1 h3 with h | h
    · norm_num at h
    · exact hc h
  refine (P.roots.toFinset.finite_toSet).subset fun t ht => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
  simp only [Set.mem_setOf_eq] at ht
  simp only [P, eval_add, eval_mul, eval_C, eval_X, eval_monomial]
  linear_combination -ht

theorem step {O : Type} [CommRing O] [IsDomain O] [CharZero O] [IsLocalRing O] [Uncountable O]
    (hO : ¬ IsField O) (W : WeierstrassCurve O) (hW : W.IsElliptic) :
    ∃ W' : WeierstrassCurve O, ∃ _ : W'.IsElliptic,
      W'.map (IsLocalRing.residue O) = W.map (IsLocalRing.residue O) ∧ Transcendental ℤ W'.j := by
  obtain ⟨e, he, he0⟩ : ∃ e ∈ IsLocalRing.maximalIdeal O, e ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (fun h => hO (IsLocalRing.isField_iff_maximalIdeal_eq.2 h))
  have key : ∃ s ∈ IsLocalRing.maximalIdeal O,
      (⟨W.a₁, W.a₂, W.a₃, W.a₄ + s, W.a₆⟩ : WeierstrassCurve O).c₄ ≠ 0 := by
    by_cases h : W.c₄ = 0
    · refine ⟨e, he, ?_⟩
      have : (⟨W.a₁, W.a₂, W.a₃, W.a₄ + e, W.a₆⟩ : WeierstrassCurve O).c₄ = W.c₄ - 48 * e := by
        simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
      rw [this, h, zero_sub, neg_ne_zero]
      exact mul_ne_zero (by norm_num) he0
    · exact ⟨0, Ideal.zero_mem _, by simpa using h⟩
  obtain ⟨s, hs, hc⟩ := key
  let V : O → WeierstrassCurve O := fun t => ⟨W.a₁, W.a₂, W.a₃, W.a₄ + s, W.a₆ + t⟩
  have hres : ∀ t ∈ IsLocalRing.maximalIdeal O,
      (V t).map (IsLocalRing.residue O) = W.map (IsLocalRing.residue O) := by
    intro t ht
    have h1 : IsLocalRing.residue O s = 0 := (IsLocalRing.residue_eq_zero_iff _).2 hs
    have h2 : IsLocalRing.residue O t = 0 := (IsLocalRing.residue_eq_zero_iff _).2 ht
    simp [V, WeierstrassCurve.map, h1, h2]
  have hell : ∀ t ∈ IsLocalRing.maximalIdeal O, (V t).IsElliptic := by
    intro t ht
    refine ⟨?_⟩
    have h := congrArg WeierstrassCurve.Δ (hres t ht)
    rw [WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ] at h
    have h2 : IsUnit (IsLocalRing.residue O (V t).Δ) := by
      rw [h]; exact hW.isUnit.map _
    exact (isUnit_map_iff _ _).1 h2
  by_contra hcon
  push Not at hcon
  have hcount : {x : O | IsAlgebraic ℤ x}.Countable := Algebraic.countable ℤ O
  obtain ⟨B, hB⟩ : ∃ B : O, ∀ t, (V t).Δ = (V 0).Δ + B * t - 432 * t ^ 2 := by
    refine ⟨-(W.b₂ ^ 2 * (W.a₁ ^ 2 + 4 * W.a₂)) - 216 * (V 0).b₆ + 36 * W.b₂ * (V 0).b₄, fun t => ?_⟩
    simp only [V, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    ring
  have hc4 : ∀ t, (V t).c₄ = (V 0).c₄ := fun t => by
    simp only [V, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  have hc0 : (V 0).c₄ ^ 3 ≠ 0 := pow_ne_zero _ (by rw [← hc4 0]; exact hc)
  have hm : (IsLocalRing.maximalIdeal O : Set O).Countable := by
    refine (hcount.biUnion fun c _ =>
      (fin2 (V 0).Δ B ((V 0).c₄ ^ 3) c hc0).countable).mono fun t ht => ?_
    have := hell t ht
    have hj : IsAlgebraic ℤ (V t).j := by
      have := hcon (V t) (hell t ht) (hres t ht)
      simpa [Transcendental] using this
    simp only [Set.mem_iUnion]
    refine ⟨(V t).j, hj, ?_⟩
    change (V 0).c₄ ^ 3 = (V t).j * _
    rw [← hB t, ← hc4 t, WeierstrassCurve.j, ← WeierstrassCurve.coe_Δ', mul_right_comm,
      Units.inv_mul, one_mul]
  have : (Set.univ : Set O).Countable := by
    have hi : Function.Injective (fun x : O => x * e) := mul_left_injective₀ he0
    refine (Set.Countable.preimage_of_injOn hm (f := fun x : O => x * e) hi.injOn).mono fun x _ => ?_
    exact Ideal.mul_mem_left _ x he
  exact not_countable (α := O) (Set.countable_univ_iff.1 this)

theorem padicUnc (p : ℕ) [Fact p.Prime] : Uncountable ℤ_[p] := by
  have ho : IsOpen {x : ℚ_[p] | ‖x‖ ≤ 1} := by
    have := (IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero)
    convert this using 1
    ext x; simp
  have h := continuum_le_cardinal_of_isOpen ℚ_[p] ho ⟨0, by simp⟩
  have : Uncountable {x : ℚ_[p] | ‖x‖ ≤ 1} := by
    rw [← Cardinal.aleph0_lt_mk_iff]
    exact Cardinal.aleph0_lt_continuum.trans_le h
  exact this

theorem final : (∀ (O : Type) [CommRing O] [IsDomain O] [CharZero O] [IsLocalRing O] [Uncountable O],
      ¬ IsField O → ∀ W : WeierstrassCurve O, W.IsElliptic →
      ∃ W' : WeierstrassCurve O, ∃ _ : W'.IsElliptic,
        W'.map (IsLocalRing.residue O) = W.map (IsLocalRing.residue O) ∧ Transcendental ℤ W'.j) ∧
    (∀ (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve (ZMod p)), E.IsElliptic →
      ∃ W' : WeierstrassCurve ℤ_[p], ∃ _ : W'.IsElliptic,
        W'.map PadicInt.toZMod = E ∧ Transcendental ℤ W'.j) := by
  refine ⟨fun O _ _ _ _ _ hO W hW => step hO W hW, ?_⟩
  intro p _ E hE
  have := padicUnc p
  have hsurj : Function.Surjective (PadicInt.toZMod (p := p)) := ZMod.ringHom_surjective _
  choose g hg using hsurj
  let W : WeierstrassCurve ℤ_[p] := ⟨g E.a₁, g E.a₂, g E.a₃, g E.a₄, g E.a₆⟩
  have hWE : W.map PadicInt.toZMod = E := by
    ext <;> simp [W, hg]
  have hker : ∀ x : ℤ_[p], PadicInt.toZMod x = 0 ↔ x ∈ IsLocalRing.maximalIdeal ℤ_[p] := fun x => by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
  have hW : W.IsElliptic := by
    refine ⟨?_⟩
    by_contra h
    have h1 : PadicInt.toZMod W.Δ = 0 := (hker _).2 ((IsLocalRing.mem_maximalIdeal _).2 h)
    rw [← WeierstrassCurve.map_Δ, hWE] at h1
    exact hE.isUnit.ne_zero h1
  obtain ⟨W', h1, h2, h3⟩ := step (fun h => PadicInt.prime_p.ne_zero (by
    by_contra h0
    obtain ⟨b, hb⟩ := h.mul_inv_cancel h0
    exact (PadicInt.prime_p (p := p)).not_unit (IsUnit.of_mul_eq_one _ hb))) W hW
  refine ⟨W', h1, ?_, h3⟩
  rw [← hWE]
  have tr : ∀ x y : ℤ_[p], IsLocalRing.residue _ x = IsLocalRing.residue _ y →
      PadicInt.toZMod x = PadicInt.toZMod y := fun x y h => by
    rw [← sub_eq_zero, ← map_sub, hker, ← IsLocalRing.residue_eq_zero_iff, map_sub, h, sub_self]
  have e := h2
  simp only [WeierstrassCurve.map, WeierstrassCurve.mk.injEq] at e ⊢
  exact ⟨tr _ _ e.1, tr _ _ e.2.1, tr _ _ e.2.2.1, tr _ _ e.2.2.2.1, tr _ _ e.2.2.2.2⟩

end P5_282717

theorem OMA.solution : type_of% @OMA.S_mo_282717_c2.main := P5_282717.final
