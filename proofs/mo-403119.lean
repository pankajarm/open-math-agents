import OMAStatements.S_mo_403119
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_403119

lemma W8q_expand {A : Type} [AddCommGroup A] (b : A → A → Circle) (q : A → Circle)
    (hq : IsQuadRefinement b q) (a₁ a₂ : A) : q (a₁ + a₂) = b a₁ a₂ * q a₂ * q a₁ := by
  rw [← hq.2.2 a₁ a₂]; group

lemma W8q_hom {A : Type} [AddCommGroup A] (b : A → A → Circle) (q₁ q₂ : A → Circle)
    (h1 : IsQuadRefinement b q₁) (h2 : IsQuadRefinement b q₂) (a₁ a₂ : A) :
    q₁ (a₁ + a₂) * (q₂ (a₁ + a₂))⁻¹ = (q₁ a₁ * (q₂ a₁)⁻¹) * (q₁ a₂ * (q₂ a₂)⁻¹) := by
  rw [W8q_expand b q₁ h1, W8q_expand b q₂ h2]
  apply Circle.ext
  push_cast
  field_simp

lemma W8q_sq {A : Type} [AddCommGroup A] (b : A → A → Circle) (q₁ q₂ : A → Circle)
    (h1 : IsQuadRefinement b q₁) (h2 : IsQuadRefinement b q₂) (a : A) :
    (q₁ a * (q₂ a)⁻¹) ^ 2 = 1 := by
  have h := W8q_hom b q₁ q₂ h1 h2 a (-a)
  rw [add_neg_cancel, h1.1, h2.1, h1.2.1 a, h2.2.1 a] at h
  rw [sq, ← h]; group

lemma W8q_chi0 {A : Type} [AddCommGroup A] (χ : A → Circle)
    (hχ : ∀ a₁ a₂ : A, χ (a₁ + a₂) = χ a₁ * χ a₂) : χ 0 = 1 := by
  have := hχ 0 0
  rw [add_zero] at this
  calc χ 0 = χ 0 * χ 0 * (χ 0)⁻¹ := by group
    _ = 1 := by rw [← this]; group

lemma W8q_pow {A : Type} [AddCommGroup A] (χ : A → Circle)
    (hχ : ∀ a₁ a₂ : A, χ (a₁ + a₂) = χ a₁ * χ a₂) (a : A) (n : ℕ) :
    χ (n • a) = (χ a) ^ n := by
  induction n with
  | zero => simp [W8q_chi0 χ hχ]
  | succ n ih => rw [succ_nsmul, hχ, ih, pow_succ]

theorem OMA.solution : type_of% @OMA.S_mo_403119.main := by
  intro A _ _ b hb
  obtain ⟨bL, hsymm⟩ := hb
  have bR : ∀ x y z : A, b x (y + z) = b x y * b x z := by
    intro x y z; rw [hsymm x, hsymm x y, hsymm x z, bL]
  have b0L : ∀ z : A, b 0 z = 1 := fun z => W8q_chi0 (fun x => b x z) (fun x y => bL x y z)
  have bnL : ∀ (n : ℕ) (x z : A), b (n • x) z = (b x z) ^ n :=
    fun n x z => W8q_pow (fun x => b x z) (fun x y => bL x y z) x n
  have bnegL : ∀ x z : A, b (-x) z = (b x z)⁻¹ := by
    intro x z
    have := bL x (-x) z
    rw [add_neg_cancel, b0L] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  refine ⟨fun q₁ q₂ h1 h2 => ⟨W8q_hom b q₁ q₂ h1 h2, W8q_sq b q₁ q₂ h1 h2⟩, ?_, ?_⟩
  · intro q χ hq hχ hχ2
    have hχ0 := W8q_chi0 χ hχ
    refine ⟨by show q 0 * χ 0 = 1; rw [hq.1, hχ0, mul_one], fun a => ?_, fun a₁ a₂ => ?_⟩
    · have hneg : χ a * χ (-a) = 1 := by rw [← hχ, add_neg_cancel, hχ0]
      have e1 : χ (-a) = (χ a)⁻¹ := eq_inv_of_mul_eq_one_right hneg
      have e2 : (χ a)⁻¹ = χ a := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hχ2 a)
      show q (-a) * χ (-a) = q a * χ a
      rw [hq.2.1 a, e1, e2]
    · show q (a₁ + a₂) * χ (a₁ + a₂) * (q a₁ * χ a₁)⁻¹ * (q a₂ * χ a₂)⁻¹ = b a₁ a₂
      rw [hχ, W8q_expand b q hq]
      apply Circle.ext
      push_cast
      field_simp
  · intro hodd
    obtain ⟨k, hk⟩ := hodd
    have hN : ∀ x : A, (Fintype.card A) • x = 0 := fun x => card_nsmul_eq_zero
    -- uniqueness helper
    have huniq : ∀ q₁ q₂ : A → Circle, IsQuadRefinement b q₁ → IsQuadRefinement b q₂ →
        q₁ = q₂ := by
      intro q₁ q₂ h1 h2
      funext a
      have hχ := W8q_hom b q₁ q₂ h1 h2
      have hpow := W8q_pow (fun x => q₁ x * (q₂ x)⁻¹) hχ a (Fintype.card A)
      rw [hN a, W8q_chi0 (fun x => q₁ x * (q₂ x)⁻¹) hχ, hk, pow_succ, pow_mul,
        W8q_sq b q₁ q₂ h1 h2 a, one_pow, one_mul] at hpow
      exact (mul_inv_eq_one.1 hpow.symm)
    have hqr : IsQuadRefinement b (fun a => b ((k + 1) • a) a) := by
      refine ⟨?_, fun a => ?_, fun a₁ a₂ => ?_⟩
      · show b ((k + 1) • (0 : A)) 0 = 1
        rw [smul_zero, b0L]
      · show b ((k + 1) • (-a)) (-a) = b ((k + 1) • a) a
        rw [smul_neg, bnegL, hsymm _ (-a), bnegL, hsymm a, inv_inv]
      · show b ((k + 1) • (a₁ + a₂)) (a₁ + a₂) * (b ((k + 1) • a₁) a₁)⁻¹ *
          (b ((k + 1) • a₂) a₂)⁻¹ = b a₁ a₂
        have key : b ((k + 1) • a₁) a₂ * b ((k + 1) • a₂) a₁ = b a₁ a₂ := by
          rw [bnL, bnL, hsymm a₂ a₁, ← pow_add]
          have e : k + 1 + (k + 1) = Fintype.card A + 1 := by omega
          rw [e, pow_succ, ← bnL, hN, b0L, one_mul]
        rw [smul_add, bL, bR, bR, ← key]
        apply Circle.ext
        push_cast
        field_simp
    exact ⟨_, hqr, fun q' hq' => huniq q' _ hq' hqr⟩
