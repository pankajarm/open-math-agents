import OMAStatements.S_mo_300513
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_300513

theorem lin_zero {U V : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    {f : U → V} (hf : IsLinearMap f) : f 0 = 0 := by
  have h := hf.1 0 0
  simp only [add_zero] at h
  have : f 0 + f 0 = f 0 + 0 := by rw [← h, add_zero]
  exact add_left_cancel this

theorem lin_sub {U V : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    {f : U → V} (hf : IsLinearMap f) (x y : U) : f (x - y) = f x - f y := by
  have h := hf.1 (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem part1 : ∀ (A0 A1 A2 B0 B1 B2 C0 C1 C2 : Type)
      [AddCommGroup A0] [Module ℝ A0] [AddCommGroup A1] [Module ℝ A1] [AddCommGroup A2] [Module ℝ A2]
      [AddCommGroup B0] [Module ℝ B0] [AddCommGroup B1] [Module ℝ B1] [AddCommGroup B2] [Module ℝ B2]
      [AddCommGroup C0] [Module ℝ C0] [AddCommGroup C1] [Module ℝ C1] [AddCommGroup C2] [Module ℝ C2]
      (dA0 : A0 → A1) (dA1 : A1 → A2)
      (dB0 : B0 → B1) (dB1 : B1 → B2)
      (dC0 : C0 → C1) (dC1 : C1 → C2)
      (i0 : A0 → B0) (i1 : A1 → B1) (i2 : A2 → B2)
      (r0 : B0 → C0) (r1 : B1 → C1),
      IsLinearMap dA0 → IsLinearMap dA1 →
      IsLinearMap dB0 → IsLinearMap dB1 →
      IsLinearMap dC0 → IsLinearMap dC1 →
      IsLinearMap i0 → IsLinearMap i1 → IsLinearMap i2 →
      IsLinearMap r0 → IsLinearMap r1 →
      IsCochainSegment dA0 dA1 → IsCochainSegment dB0 dB1 → IsCochainSegment dC0 dC1 →
      (∀ x, i1 (dA0 x) = dB0 (i0 x)) →
      (∀ x, i2 (dA1 x) = dB1 (i1 x)) →
      (∀ x, r1 (dB0 x) = dC0 (r0 x)) →
      HasTrivialKernel i2 →
      (∀ c : C0, ∃ b0 : B0, r0 b0 = c) →
      IsExactAt i1 r1 →
      (∀ b : B1, dB1 b = 0 →
        (IsCoboundary dC0 (r1 b) ↔
          ∃ a : A1, dA1 a = 0 ∧ Cohomologous dB0 b (i1 a))) ∧
      ((∀ a : A1, dA1 a = 0 → IsCoboundary dB0 (i1 a)) →
        ∀ b : B1, dB1 b = 0 → IsCoboundary dC0 (r1 b) → IsCoboundary dB0 b) := by
  intro A0 A1 A2 B0 B1 B2 C0 C1 C2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    dA0 dA1 dB0 dB1 dC0 dC1 i0 i1 i2 r0 r1 _ _ hdB0 hdB1 _ _ _ hi1 _ _ hr1
    _ hB _ _ h2 h3 hi2 hr0 hex
  have key : ∀ b : B1, dB1 b = 0 → IsCoboundary dC0 (r1 b) →
      ∃ a : A1, ∃ b0 : B0, dA1 a = 0 ∧ b - dB0 b0 = i1 a := by
    intro b hb ⟨c, hc⟩
    obtain ⟨b0, hb0⟩ := hr0 c
    have h1 : r1 (b - dB0 b0) = 0 := by
      rw [lin_sub hr1, h3, hb0, hc, sub_self]
    obtain ⟨a, ha⟩ := hex.2 _ h1
    refine ⟨a, b0, ?_, ha.symm⟩
    apply hi2
    rw [h2, ha, lin_sub hdB1, hb, hB, sub_self]
  refine ⟨fun b hb => ⟨fun h => ?_, fun h => ?_⟩, fun hall b hb h => ?_⟩
  · obtain ⟨a, b0, ha, hab⟩ := key b hb h
    refine ⟨a, ha, b0, ?_⟩
    rw [← hab]; abel
  · obtain ⟨a, _, x, hx⟩ := h
    refine ⟨r0 x, ?_⟩
    rw [← h3, ← hx, lin_sub hr1, hex.1 a, sub_zero]
  · obtain ⟨a, b0, ha, hab⟩ := key b hb h
    obtain ⟨y, hy⟩ := hall a ha
    refine ⟨y + b0, ?_⟩
    rw [hdB0.1, hy, ← hab]; abel

theorem part2 : ∀ (HA HB HC : Type) [AddCommGroup HA] [Module ℝ HA]
      [AddCommGroup HB] [Module ℝ HB] [AddCommGroup HC] [Module ℝ HC]
      (iStar : HA → HB) (rho : HB → HC),
      IsLinearMap iStar → IsLinearMap rho →
      IsExactAt iStar rho →
      ((HasTrivialKernel rho ↔ ∀ a : HA, iStar a = 0) ∧
       ((∀ a : HA, a = 0) → HasTrivialKernel rho) ∧
       (∀ dClass : HA, iStar dClass ≠ 0 →
         ∃ x : HB, x ≠ 0 ∧ rho x = 0)) := by
  intro HA HB HC _ _ _ _ _ _ iStar rho hi _ hex
  refine ⟨⟨fun h a => h _ (hex.1 a), fun h v hv => ?_⟩, fun h v hv => ?_,
    fun d hd => ⟨iStar d, hd, hex.1 d⟩⟩
  · obtain ⟨u, hu⟩ := hex.2 v hv
    rw [← hu, h]
  · obtain ⟨u, hu⟩ := hex.2 v hv
    rw [← hu, h u, lin_zero hi]

theorem part3 : ∀ (n p q : ℕ),
      (p = q ∧ p ≤ n →
        IsExactAt (cpGysinPush n p q) (cpRestrict p q) ∧
        (HasTrivialKernel (cpRestrict p q) ↔ p = 0)) ∧
      (∀ (x : ℝ), p = q ∧ 1 ≤ p ∧ p ≤ n →
        cpGysinPush n p q x = x ∧ cpRestrict p q x = 0) ∧
      (q = 0 → ∀ x : ℝ, cpGysinPush n p q x = 0) := by
  intro n p q
  refine ⟨fun ⟨hpq, hpn⟩ => ?_, fun x ⟨hpq, h1, h2⟩ => ?_, fun hq x => ?_⟩
  · subst hpq
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · subst h0
      refine ⟨⟨fun u => ?_, fun v hv => ⟨0, ?_⟩⟩, ⟨fun _ => rfl, fun _ v hv => ?_⟩⟩
      · simp [cpGysinPush, cpRestrict]
      · simp [cpGysinPush, cpRestrict] at hv ⊢; exact hv.symm
      · simpa [cpRestrict] using hv
    · have hp : p ≠ 0 := Nat.pos_iff_ne_zero.mp h0
      refine ⟨⟨fun u => ?_, fun v _ => ⟨v, ?_⟩⟩, ⟨fun h => ?_, fun h => absurd h hp⟩⟩
      · simp [cpRestrict, hp]
      · simp [cpGysinPush]; omega
      · have := h 1 (by simp [cpRestrict, hp])
        norm_num at this
  · subst hpq
    have hp : p ≠ 0 := by omega
    refine ⟨?_, ?_⟩
    · simp [cpGysinPush]; omega
    · simp [cpRestrict, hp]
  · subst hq
    simp [cpGysinPush]
    intro h1 h2; omega

theorem part4 : ∀ (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) →
      IsLinearMap (quadricGysinPush a b) ∧
      IsLinearMap (quadricRestrict a b) ∧
      IsExactAt (quadricGysinPush a b) (quadricRestrict a b) ∧
      ¬ HasTrivialKernel (quadricRestrict a b) ∧
      (a ≠ 0 → b ≠ 0 →
        quadricRestrict a b (a, -b) = 2 * a * b ∧
        quadricRestrict a b (a, -b) ≠ 0) := by
  intro a b hab
  refine ⟨⟨fun x y => ?_, fun c x => ?_⟩, ⟨fun x y => ?_, fun c x => ?_⟩,
    ⟨fun u => ?_, fun v hv => ?_⟩, fun h => ?_, fun ha hb => ?_⟩
  · simp only [quadricGysinPush, Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> ring
  · simp only [quadricGysinPush, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; constructor <;> ring
  · simp only [quadricRestrict, Prod.fst_add, Prod.snd_add]; ring
  · simp only [quadricRestrict, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · simp only [quadricRestrict, quadricGysinPush]; ring
  · simp only [quadricRestrict] at hv
    obtain ⟨v1, v2⟩ := v
    simp only at hv
    rcases hab with ha | hb
    · refine ⟨v1 / a, ?_⟩
      simp only [quadricGysinPush, Prod.mk.injEq]
      constructor
      · field_simp
      · field_simp; linarith
    · refine ⟨v2 / b, ?_⟩
      simp only [quadricGysinPush, Prod.mk.injEq]
      constructor
      · field_simp; linarith
      · field_simp
  · have := h (a, b) (by simp only [quadricRestrict]; ring)
    simp only [Prod.mk_eq_zero] at this
    rcases hab with ha | hb
    · exact ha this.1
    · exact hb this.2
  · have e : quadricRestrict a b (a, -b) = 2 * a * b := by
      simp only [quadricRestrict]; ring
    refine ⟨e, ?_⟩
    rw [e]
    exact mul_ne_zero (mul_ne_zero two_ne_zero ha) hb

end OMA.S_mo_300513

theorem OMA.solution : type_of% @OMA.S_mo_300513.main :=
  ⟨OMA.S_mo_300513.part1, OMA.S_mo_300513.part2, OMA.S_mo_300513.part3,
    OMA.S_mo_300513.part4⟩
