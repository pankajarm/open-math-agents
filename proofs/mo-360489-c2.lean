import OMAStatements.S_mo_360489_c2
import Mathlib

namespace Mono360489

open Matrix OMA.S_mo_360489_c2

/-- Reduction of an integer vector. -/
def red {n : ℕ} (m : ℕ) (x : Fin n → ℤ) : Fin n → ZMod m := fun i => (x i : ZMod m)

lemma red_mulVec {n : ℕ} (m : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    (A.map (Int.cast : ℤ → ZMod m)) *ᵥ red m x = red m (A *ᵥ x) := by
  ext i
  simp [red, mulVec, dotProduct]

lemma red_surj {n : ℕ} (m : ℕ) [NeZero m] (v : Fin n → ZMod m) : ∃ x : Fin n → ℤ, red m x = v :=
  ⟨fun i => (v i).val, by ext i; simp [red]⟩

/-- The case of a prime modulus. -/
lemma prime_case {n : ℕ} (hn : 2 ≤ n) {J : Matrix (Fin n) (Fin n) ℤ} {Δ : Set (Fin n → ℤ)}
    {Γ : Subgroup (GL (Fin n) ℤ)} (h : IsLefschetz J Δ Γ) (p : ℕ) [Fact p.Prime]
    (x : Fin n → ℤ) (hx : red p x ≠ 0)
    (he : ∀ γ ∈ Γ, ∃ c : ZMod p, red p (γ.1 *ᵥ x) = c • red p x) : False := by
  -- some vanishing cycle pairs nontrivially with x
  have h1 : ∃ δ ∈ Δ, ((pairing J x δ : ℤ) : ZMod p) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ y : Fin n → ℤ, ((pairing J x y : ℤ) : ZMod p) = 0 := by
      intro y
      have hy : y ∈ AddSubgroup.closure Δ := by rw [h.generates]; trivial
      induction hy using AddSubgroup.closure_induction with
      | mem y hy => exact hcon y hy
      | zero => simp [pairing]
      | add a b _ _ ha hb =>
        have : pairing J x (a + b) = pairing J x a + pairing J x b := by
          simp [pairing, mulVec_add, dotProduct_add]
        rw [this, Int.cast_add, ha, hb, add_zero]
      | neg a _ ha =>
        have : pairing J x (-a) = - pairing J x a := by
          simp [pairing, mulVec_neg, dotProduct_neg]
        rw [this, Int.cast_neg, ha, neg_zero]
    apply hx
    ext i
    have h2 := hall (J⁻¹ *ᵥ Pi.single i 1)
    rw [pairing, mulVec_mulVec, mul_nonsing_inv _ h.unimodular, one_mulVec] at h2
    simpa [red] using h2
  obtain ⟨δ, hδ, hne⟩ := h1
  -- that cycle is a multiple of x
  have h2 : ∃ a : ZMod p, red p δ = a • red p x := by
    obtain ⟨γ, hγ, hT⟩ := h.transvection δ hδ
    obtain ⟨c, hc⟩ := he γ hγ
    refine ⟨((pairing J x δ : ℤ) : ZMod p)⁻¹ * (c - 1), ?_⟩
    rw [hT] at hc
    ext i
    have hi := congrFun hc i
    simp only [red, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul] at hi ⊢
    field_simp
    linear_combination hi
  obtain ⟨a, ha⟩ := h2
  -- hence every vanishing cycle is
  have h3 : ∀ δ' ∈ Δ, ∃ b : ZMod p, red p δ' = b • red p x := by
    intro δ' hδ'
    obtain ⟨γ, hγ, hT⟩ := h.conjugate δ hδ δ' hδ'
    obtain ⟨c, hc⟩ := he γ hγ
    have h4 : red p (γ.1 *ᵥ δ) = (a * c) • red p x := by
      rw [← red_mulVec, ha, mulVec_smul, red_mulVec, hc, smul_smul]
    rcases hT with hT | hT
    · exact ⟨a * c, by rw [← hT, h4]⟩
    · refine ⟨-(a * c), ?_⟩
      rw [neg_smul, ← h4, hT]
      ext i; simp [red]
  -- hence everything is
  have h5 : ∀ y : Fin n → ℤ, ∃ b : ZMod p, red p y = b • red p x := by
    intro y
    have hy : y ∈ AddSubgroup.closure Δ := by rw [h.generates]; trivial
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact h3 y hy
    | zero => exact ⟨0, by ext i; simp [red]⟩
    | add a b _ _ ha hb =>
      obtain ⟨s, hs⟩ := ha
      obtain ⟨t, ht⟩ := hb
      exact ⟨s + t, by rw [add_smul, ← hs, ← ht]; ext i; simp [red]⟩
    | neg a _ ha =>
      obtain ⟨s, hs⟩ := ha
      exact ⟨-s, by rw [neg_smul, ← hs]; ext i; simp [red]⟩
  -- two coordinate vectors cannot both be multiples of x
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  obtain ⟨s, hs⟩ := h5 (Pi.single i0 1)
  obtain ⟨t, ht⟩ := h5 (Pi.single i1 1)
  have e1 := congrFun hs i0
  have e2 := congrFun hs i1
  have e3 := congrFun ht i1
  simp only [red, Pi.single_eq_same, Pi.single_eq_of_ne h01.symm, Pi.smul_apply, smul_eq_mul,
    Int.cast_one, Int.cast_zero] at e1 e2 e3
  have hs0 : s ≠ 0 := by rintro rfl; simp at e1
  have : ((x i1 : ℤ) : ZMod p) = 0 := by
    rcases mul_eq_zero.1 e2.symm with h | h
    · exact absurd h hs0
    · exact h
  rw [this] at e3
  simp at e3

/-- Reduction to a prime modulus. -/
lemma to_prime {n : ℕ} (Γ : Subgroup (GL (Fin n) ℤ)) (m : ℕ) (hm : 2 ≤ m) (v : Fin n → ZMod m)
    (hv : IsCommonEigenvector Γ m v) :
    ∃ p : ℕ, p.Prime ∧ ∃ x : Fin n → ℤ, red p x ≠ 0 ∧
      ∀ γ ∈ Γ, ∃ c : ZMod p, red p (γ.1 *ᵥ x) = c • red p x := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨y, rfl⟩ := red_surj m v
  obtain ⟨hv0, hv⟩ := hv
  -- descend: as long as the vector vanishes modulo a prime factor, divide
  have key : ∀ k : ℕ, 1 ≤ k → ∀ y : Fin n → ℤ, red k y ≠ 0 →
      (∀ γ ∈ Γ, ∃ c : ℤ, ∀ i, (k : ℤ) ∣ (γ.1 *ᵥ y) i - c * y i) →
      ∃ p : ℕ, p.Prime ∧ ∃ x : Fin n → ℤ, red p x ≠ 0 ∧
        ∀ γ ∈ Γ, ∃ c : ZMod p, red p (γ.1 *ᵥ x) = c • red p x := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk y hy he
      have hk1 : k ≠ 1 := by
        rintro rfl
        exact hy (Subsingleton.elim _ _)
      obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd hk1
      by_cases h0 : red p y = 0
      · have hdiv : ∀ i, ∃ z : ℤ, y i = p * z := fun i =>
          (ZMod.intCast_zmod_eq_zero_iff_dvd (y i) p).1 (congrFun h0 i)
        choose z hz using hdiv
        have hyz : y = (p : ℤ) • z := by ext i; simp [hz i]
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hq : 1 ≤ q := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
        refine ih q (by nlinarith [hp.two_le]) hq z ?_ ?_
        · intro hz0
          apply hy
          ext i
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) q).1 (congrFun hz0 i)
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd (y i) (p * q)).2 ?_
          rw [hz i, Nat.cast_mul]
          exact mul_dvd_mul_left _ this
        · intro γ hγ
          obtain ⟨c, hc⟩ := he γ hγ
          refine ⟨c, fun i => ?_⟩
          have h1 := hc i
          rw [hyz, mulVec_smul] at h1
          simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul] at h1
          have h2 : (p : ℤ) * (γ.1 *ᵥ z) i - c * (p * z i) = p * ((γ.1 *ᵥ z) i - c * z i) := by ring
          rw [h2] at h1
          exact Int.dvd_of_mul_dvd_mul_left hp0 h1
      · refine ⟨p, hp, y, h0, fun γ hγ => ?_⟩
        obtain ⟨c, hc⟩ := he γ hγ
        refine ⟨(c : ZMod p), ?_⟩
        ext i
        have h1 : (p : ℤ) ∣ (γ.1 *ᵥ y) i - c * y i :=
          (Dvd.intro (q : ℤ) (by push_cast; ring)).trans (hc i)
        have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h1
        push_cast at h2
        simpa [red, sub_eq_zero] using h2
  refine key m (by omega) y hv0 fun γ hγ => ?_
  obtain ⟨c, hc⟩ := hv γ hγ
  rw [red_mulVec] at hc
  refine ⟨c.val, fun i => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have := congrFun hc i
  simp only [red, Pi.smul_apply, smul_eq_mul] at this
  push_cast
  rw [this]
  simp

end Mono360489

theorem OMA.solution : type_of% @OMA.S_mo_360489_c2.main := by
  rintro n hn J Δ Γ h m hm ⟨v, hv⟩
  obtain ⟨p, hp, x, hx, he⟩ := Mono360489.to_prime Γ m hm v hv
  have : Fact p.Prime := ⟨hp⟩
  exact Mono360489.prime_case hn h p x hx he
