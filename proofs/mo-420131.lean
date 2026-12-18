import OMAStatements.S_mo_420131

namespace OMA.S_mo_420131

-- ============================================================================
-- Part 1: Explicit 2I_0 elliptic fibration from E : y² = x³ - x
-- ============================================================================

private lemma tauP_invol {K : Type*} [Field K] [DecidableEq K] (Q : EPoint K) :
    tauP (tauP Q) = Q := by
  have h := (eOrbSetoid K).iseqv.symm (Or.inr rfl : (eOrbSetoid K).r Q (tauP Q))
  rcases h with h1 | h2
  · rw [h1, h1]
  · exact h2.symm

private lemma tauP_ne_self {K : Type*} [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0)
    (Q : EPoint K) : tauP Q ≠ Q := by
  cases Q with
  | infty =>
    intro h; cases h
  | affine x y hy =>
    by_cases hx : x = 0
    · simp only [tauP, hx, ↓reduceDIte]
      intro h; cases h
    · simp only [tauP, hx, ↓reduceDIte]
      intro h
      injection h with hx_eq hy_eq
      have hx2 : x ^ 2 = -1 := by
        have hmul := congrArg (fun a => a * x) hx_eq
        rw [neg_mul, inv_mul_cancel₀ hx] at hmul
        simpa [sq] using hmul.symm
      have hy0 : y = 0 := by
        have hinv2 : x⁻¹ ^ 2 = -1 := by
          rw [inv_pow, hx2, inv_neg, inv_one]
        rw [hinv2, mul_neg_one] at hy_eq
        have h2y : (2 : K) * y = 0 := by
          calc (2 : K) * y = y + y := by ring
            _ = (-y) + y := by conv_lhs => arg 1; rw [← hy_eq]
            _ = 0 := by ring
        exact (mul_eq_zero.mp h2y).resolve_left h2
      rw [hy0] at hy
      have h2x : (-2 : K) * x = 0 := by
        calc (-2 : K) * x = x * (x ^ 2 - 1) := by rw [hx2]; ring
          _ = x ^ 3 - x := by ring
          _ = 0 ^ 2 := hy.symm
          _ = 0 := by ring
      have hx0 : x = 0 := (mul_eq_zero.mp h2x).resolve_left (neg_ne_zero.mpr h2)
      exact hx hx0

private lemma part1_proof (K : Type) [Field K] [DecidableEq K] (h2 : (2 : K) ≠ 0) :
    (∀ x y : K, y ^ 2 = x ^ 3 - x → 3 * x ^ 2 - 1 ≠ 0 ∨ -(2 * y) ≠ 0) ∧
    (∀ X Y : K, Y ^ 2 = X ^ 3 + 4 * X → 3 * X ^ 2 + 4 ≠ 0 ∨ -(2 * Y) ≠ 0) ∧
    (∀ p : EPoint K × K, involution (involution p) = p ∧ involution p ≠ p) ∧
    (∀ t₀ : K, t₀ ≠ 0 → Function.Bijective (generalFiberMap2I0 t₀)) ∧
    Function.Bijective (centralFiberMap2I0 (K := K)) ∧
    (∀ x y t : K, x ≠ 0 → y ^ 2 = x ^ 3 - x →
      let X := x - x⁻¹
      let Y := y * (1 + x⁻¹ ^ 2)
      let w := t * (x + x⁻¹)
      let u := t ^ 2
      (-x⁻¹) - (-x⁻¹)⁻¹ = X ∧
      (y * x⁻¹ ^ 2) * (1 + (-x⁻¹)⁻¹ ^ 2) = Y ∧
      Y ^ 2 = X ^ 3 + 4 * X ∧
      (-t) * ((-x⁻¹) + (-x⁻¹)⁻¹) = w ∧
      w ^ 2 = u * (X ^ 2 + 4)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hy
    by_cases hdy : -(2 * y) = 0
    · left
      intro hdx
      have hy0 : y = 0 := by
        have h2y : 2 * y = 0 := neg_eq_zero.mp hdy
        exact (mul_eq_zero.mp h2y).resolve_left h2
      have hfac : x * (x ^ 2 - 1) = 0 := by
        calc x * (x ^ 2 - 1) = x ^ 3 - x := by ring
          _ = y ^ 2 := hy.symm
          _ = 0 := by rw [hy0]; ring
      rcases mul_eq_zero.mp hfac with hx0 | hx2
      · rw [hx0] at hdx
        have h10 : (-1 : K) = 0 := by
          calc (-1 : K) = 3 * 0 ^ 2 - 1 := by ring
            _ = 0 := hdx
        exact one_ne_zero (neg_eq_zero.mp h10)
      · have hx2' : x ^ 2 = 1 := sub_eq_zero.mp hx2
        rw [hx2'] at hdx
        have h20 : (2 : K) = 0 := by
          calc (2 : K) = 3 * 1 - 1 := by ring
            _ = 0 := hdx
        exact h2 h20
    · exact Or.inr hdy
  · intro X Y hY
    by_cases hdY : -(2 * Y) = 0
    · left
      intro hdX
      have hY0 : Y = 0 := by
        have h2Y : 2 * Y = 0 := neg_eq_zero.mp hdY
        exact (mul_eq_zero.mp h2Y).resolve_left h2
      have hfac : X * (X ^ 2 + 4) = 0 := by
        calc X * (X ^ 2 + 4) = X ^ 3 + 4 * X := by ring
          _ = Y ^ 2 := hY.symm
          _ = 0 := by rw [hY0]; ring
      rcases mul_eq_zero.mp hfac with hX0 | hX2
      · rw [hX0] at hdX
        have h40 : (2 : K) * 2 = 0 := by
          calc (2 : K) * 2 = 3 * 0 ^ 2 + 4 := by ring
            _ = 0 := hdX
        exact mul_ne_zero h2 h2 h40
      · have h80 : (2 : K) * (2 * 2) = 0 := by
          calc (2 : K) * (2 * 2) = 3 * (X ^ 2 + 4) - (3 * X ^ 2 + 4) := by ring
            _ = 3 * 0 - 0 := by rw [hX2, hdX]
            _ = 0 := by ring
        exact mul_ne_zero h2 (mul_ne_zero h2 h2) h80
    · exact Or.inr hdY
  · intro ⟨Q, t⟩
    refine ⟨?_, ?_⟩
    · simp only [involution, tauP_invol, neg_neg]
    · intro h
      have hQ : tauP Q = Q := congrArg Prod.fst h
      exact tauP_ne_self h2 Q hQ
  · intro t₀ ht₀
    constructor
    · intro Q₁ Q₂ hEq
      have hmk := congrArg Subtype.val hEq
      rcases Quotient.exact hmk with h1 | h2'
      · exact congrArg Prod.fst h1
      · have ht : t₀ = -t₀ := congrArg Prod.snd h2'
        have h2t : (2 : K) * t₀ = 0 := by
          calc (2 : K) * t₀ = t₀ + t₀ := by ring
            _ = (-t₀) + t₀ := by conv_lhs => arg 1; rw [ht]
            _ = 0 := by ring
        exact False.elim (mul_ne_zero h2 ht₀ h2t)
    · rintro ⟨s, hs⟩
      refine Quotient.inductionOn s (fun ⟨Q, t⟩ hs => ?_) hs
      have hsq : (t - t₀) * (t + t₀) = 0 := by
        have h1 : t ^ 2 = t₀ ^ 2 := hs
        calc (t - t₀) * (t + t₀) = t ^ 2 - t₀ ^ 2 := by ring
          _ = 0 := sub_eq_zero.mpr h1
      rcases mul_eq_zero.mp hsq with hpos | hneg
      · have ht : t = t₀ := sub_eq_zero.mp hpos
        subst ht
        exact ⟨Q, rfl⟩
      · have ht : t = -t₀ := eq_neg_of_add_eq_zero_left hneg
        subst ht
        refine ⟨tauP Q, ?_⟩
        apply Subtype.ext
        apply Quotient.sound
        right
        simp only [involution, tauP_invol]
  · constructor
    · intro q₁ q₂ hEq
      refine Quotient.inductionOn₂ q₁ q₂ (fun Q₁ Q₂ hEq => ?_) hEq
      have hmk := congrArg Subtype.val hEq
      rcases Quotient.exact hmk with h1 | h2'
      · exact Quotient.sound (Or.inl (congrArg Prod.fst h1))
      · exact Quotient.sound (Or.inr (congrArg Prod.fst h2'))
    · rintro ⟨s, hs⟩
      refine Quotient.inductionOn s (fun ⟨Q, t⟩ hs => ?_) hs
      have ht : t = 0 := by
        have h1 : t * t = 0 := by simpa [pi2I0, sq] using hs
        exact if h0 : t = 0 then h0 else False.elim (mul_ne_zero h0 h0 h1)
      subst ht
      exact ⟨Quotient.mk (eOrbSetoid K) Q, rfl⟩
  · intro x y t hx hy
    have hinv_neg : (-x⁻¹)⁻¹ = -x := by rw [inv_neg, inv_inv]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hinv_neg]; ring
    · rw [hinv_neg]
      have h1 : x⁻¹ ^ 2 * (-x) ^ 2 = 1 := by
        calc x⁻¹ ^ 2 * (-x) ^ 2 = (x⁻¹ * x) ^ 2 := by ring
          _ = 1 ^ 2 := by rw [inv_mul_cancel₀ hx]
          _ = 1 := by ring
      calc y * x⁻¹ ^ 2 * (1 + (-x) ^ 2) = y * x⁻¹ ^ 2 + y * (x⁻¹ ^ 2 * (-x) ^ 2) := by ring
        _ = y * x⁻¹ ^ 2 + y * 1 := by rw [h1]
        _ = y * (1 + x⁻¹ ^ 2) := by ring
    · have hxinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
      have h1 : (y * (1 + x⁻¹ ^ 2)) ^ 2 = (x ^ 3 - x) * (1 + x⁻¹ ^ 2) ^ 2 := by
        rw [mul_pow, hy]
      rw [h1]
      have h2 : x ^ 3 * x⁻¹ ^ 2 = x := by
        calc x ^ 3 * x⁻¹ ^ 2 = x * (x * x⁻¹) ^ 2 := by ring
          _ = x * 1 ^ 2 := by rw [hxinv]
          _ = x := by ring
      have h3 : x ^ 3 * x⁻¹ ^ 4 = x⁻¹ := by
        calc x ^ 3 * x⁻¹ ^ 4 = x⁻¹ * (x * x⁻¹) ^ 3 := by ring
          _ = x⁻¹ * 1 ^ 3 := by rw [hxinv]
          _ = x⁻¹ := by ring
      have h4 : x * x⁻¹ ^ 2 = x⁻¹ := by
        calc x * x⁻¹ ^ 2 = x⁻¹ * (x * x⁻¹) := by ring
          _ = x⁻¹ * 1 := by rw [hxinv]
          _ = x⁻¹ := by ring
      have h5 : x ^ 2 * x⁻¹ = x := by
        calc x ^ 2 * x⁻¹ = x * (x * x⁻¹) := by ring
          _ = x * 1 := by rw [hxinv]
          _ = x := by ring
      calc (x ^ 3 - x) * (1 + x⁻¹ ^ 2) ^ 2
          = x ^ 3 + 2 * (x ^ 3 * x⁻¹ ^ 2) + (x ^ 3 * x⁻¹ ^ 4) - x - 2 * (x * x⁻¹ ^ 2) - (x * x⁻¹ ^ 2) * x⁻¹ ^ 2 := by ring
        _ = x ^ 3 + 2 * x + x⁻¹ - x - 2 * x⁻¹ - x⁻¹ * x⁻¹ ^ 2 := by rw [h2, h3, h4]
        _ = x ^ 3 + x - x⁻¹ - x⁻¹ ^ 3 := by ring
        _ = x ^ 3 - 3 * (x ^ 2 * x⁻¹) + 3 * (x * x⁻¹ ^ 2) - x⁻¹ ^ 3 + 4 * x - 4 * x⁻¹ := by rw [h5, h4]; ring
        _ = (x - x⁻¹) ^ 3 + 4 * (x - x⁻¹) := by ring
    · rw [hinv_neg]; ring
    · have hxinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
      calc (t * (x + x⁻¹)) ^ 2 = t ^ 2 * (x ^ 2 + 2 * (x * x⁻¹) + x⁻¹ ^ 2) := by ring
        _ = t ^ 2 * (x ^ 2 + 2 * 1 + x⁻¹ ^ 2) := by rw [hxinv]
        _ = t ^ 2 * (x ^ 2 - 2 * (x * x⁻¹) + x⁻¹ ^ 2 + 4) := by rw [hxinv]; ring
        _ = t ^ 2 * ((x - x⁻¹) ^ 2 + 4) := by ring

-- ============================================================================
-- Part 2a: General mI_0 multiple fiber for every m ≥ 2
-- ============================================================================

private lemma part2a_proof (K : Type) [Field K] (m : ℕ) (hm : 2 ≤ m) (E : Type)
    (A : FreeCyclicAction m E) (ζ : K) (hζ : IsPrimitiveRootGen m ζ) :
    let hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm
    (∀ k : ℕ, ∀ p : E × K, (A.act k p.1, ζ ^ k * p.2) = p → m ∣ k) ∧
    (∀ t₀ : K, t₀ ≠ 0 →
      Function.Bijective (fun Q : E =>
        (⟨Quotient.mk (prodCyclicSetoid hm0 A ζ hζ.1) (Q, t₀), rfl⟩ :
          {s : Quotient (prodCyclicSetoid hm0 A ζ hζ.1) // piGeneral hm0 A ζ hζ.1 s = t₀ ^ m}))) ∧
    Function.Bijective
      (Quotient.lift
        (fun Q : E =>
          (⟨Quotient.mk (prodCyclicSetoid hm0 A ζ hζ.1) (Q, 0), by
            simp [piGeneral, zero_pow (Nat.ne_of_gt hm0)]⟩ :
            {s : Quotient (prodCyclicSetoid hm0 A ζ hζ.1) // piGeneral hm0 A ζ hζ.1 s = 0}))
        (by
          intro a b ⟨k, hk, hab⟩
          apply Subtype.ext
          apply Quotient.sound
          exact ⟨k, hk, by simp [hab]⟩) :
        Quotient (cyclicOrbSetoid hm0 A) →
          {s : Quotient (prodCyclicSetoid hm0 A ζ hζ.1) // piGeneral hm0 A ζ hζ.1 s = 0}) := by
  intro hm0
  refine ⟨?_, ?_, ?_⟩
  · intro k p hp
    exact A.act_free k p.1 (congrArg Prod.fst hp)
  · intro t₀ ht₀
    constructor
    · intro Q₁ Q₂ hEq
      have hmk := congrArg Subtype.val hEq
      obtain ⟨k, hk, hpair⟩ := Quotient.exact hmk
      have ht : t₀ = ζ ^ k * t₀ := congrArg Prod.snd hpair
      have hzk : ζ ^ k = 1 := by
        have h1 := congrArg (fun a => a * t₀⁻¹) ht
        rw [mul_inv_cancel₀ ht₀, mul_assoc, mul_inv_cancel₀ ht₀, mul_one] at h1
        exact h1.symm
      have hk0 : k = 0 := by
        by_contra hne
        exact hζ.2.1 k (Nat.pos_of_ne_zero hne) hk hzk
      subst hk0
      have hQ := congrArg Prod.fst hpair
      rw [A.act_zero] at hQ
      exact hQ.symm
    · rintro ⟨s, hs⟩
      refine Quotient.inductionOn s (fun ⟨Q, t⟩ hs => ?_) hs
      have hpow : (t * t₀⁻¹) ^ m = 1 := by
        rw [mul_pow, inv_pow, show t ^ m = t₀ ^ m from hs, mul_inv_cancel₀ (pow_ne_zero m ht₀)]
      obtain ⟨k, hk, htk⟩ := hζ.2.2 (t * t₀⁻¹) hpow
      have ht : t = ζ ^ k * t₀ := by
        have h1 := congrArg (fun a => a * t₀) htk
        rw [mul_assoc, inv_mul_cancel₀ ht₀, mul_one] at h1
        exact h1
      let k' : ℕ := (m - k) % m
      refine ⟨A.act k' Q, ?_⟩
      apply Subtype.ext
      apply Quotient.sound
      refine ⟨k, hk, ?_⟩
      ext
      · dsimp only
        rw [A.act_add]
        by_cases hk0 : k = 0
        · subst hk0; simp [k', A.act_zero]
        · have hmk : m - k < m := Nat.sub_lt hm0 (Nat.pos_of_ne_zero hk0)
          dsimp [k']
          rw [Nat.mod_eq_of_lt hmk, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_lt hk), A.act_period]
      · exact ht
  · constructor
    · intro q₁ q₂ hEq
      refine Quotient.inductionOn₂ q₁ q₂ (fun Q₁ Q₂ hEq => ?_) hEq
      have hmk := congrArg Subtype.val hEq
      obtain ⟨k, hk, hpair⟩ := Quotient.exact hmk
      exact Quotient.sound ⟨k, hk, congrArg Prod.fst hpair⟩
    · rintro ⟨s, hs⟩
      refine Quotient.inductionOn s (fun ⟨Q, t⟩ hs => ?_) hs
      have ht : t = 0 := by
        by_contra ht0
        have hpow_ne : ∀ k : ℕ, t ^ k ≠ 0 := by
          intro k
          induction k with
          | zero => rw [pow_zero]; exact one_ne_zero
          | succ k ih => rw [pow_succ]; exact mul_ne_zero ih ht0
        exact hpow_ne m hs
      subst ht
      exact ⟨Quotient.mk (cyclicOrbSetoid hm0 A) Q, rfl⟩

-- ============================================================================
-- Part 2b: General mI_v (m ≥ 2, v ≥ 1) Néron mv-gon quotient & minimality
-- ============================================================================

private lemma finSum_congr {n : ℕ} (f g : Fin n → ℤ) (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h]

private lemma finSum_zero (n : ℕ) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [finSum]
    rw [ih, add_zero]

private lemma finSum_single {n : ℕ} (a : Fin n) (c : ℤ) :
    finSum n (fun j => if j = a then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    dsimp [finSum]
    by_cases hlast : a = ⟨n, Nat.lt_succ_self n⟩
    · subst hlast
      rw [if_pos rfl]
      have h0 : finSum n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then c else 0) = 0 := by
        rw [finSum_congr _ (fun _ => 0)]
        · exact finSum_zero n
        · intro i
          rw [if_neg]
          intro h
          have hv : i.val = n := congrArg Fin.val h
          exact Nat.ne_of_lt i.isLt hv
      rw [h0, zero_add]
    · have haLt : a.val < n := by
        have hne : a.val ≠ n := fun h => hlast (Fin.ext h)
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) hne
      let a' : Fin n := ⟨a.val, haLt⟩
      have hne' : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ a := fun h => hlast h.symm
      rw [if_neg hne', add_zero]
      rw [finSum_congr (fun i : Fin n => if i.castSucc = a then c else 0)
        (fun i : Fin n => if i = a' then c else 0)]
      · exact ih a'
      · intro i
        by_cases hi : i = a'
        · subst hi
          have h1 : a'.castSucc = a := Fin.ext rfl
          rw [if_pos h1, if_pos rfl]
        · have h1 : i.castSucc ≠ a := fun h => hi (Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) h))
          rw [if_neg h1, if_neg hi]

private lemma finSum_add {n : ℕ} (f g : Fin n → ℤ) :
    finSum n (fun j => f j + g j) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    ring

private lemma kodairaInter_sum_zero (v : ℕ) (hv : 1 ≤ v) (i : Fin v) :
    finSum v (fun j => kodairaInter v i j) = 0 := by
  by_cases hv1 : v = 1
  · subst hv1
    dsimp [kodairaInter, finSum]
  · by_cases hv2 : v = 2
    · subst hv2
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · have hv3 : 3 ≤ v := by omega
      let j1 : Fin v := ⟨(i.val + 1) % v, Nat.mod_lt _ (by omega)⟩
      let j2 : Fin v := ⟨(i.val + v - 1) % v, Nat.mod_lt _ (by omega)⟩
      have hj1_ne : j1 ≠ i := by
        intro h
        have hv' : (i.val + 1) % v = i.val := congrArg Fin.val h
        by_cases hlt : i.val + 1 < v
        · rw [Nat.mod_eq_of_lt hlt] at hv'; omega
        · have heq : i.val + 1 = v := by omega
          rw [heq, Nat.mod_self] at hv'; omega
      have hj2_ne : j2 ≠ i := by
        intro h
        have hv' : (i.val + v - 1) % v = i.val := congrArg Fin.val h
        by_cases hi0 : i.val = 0
        · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv'; omega
        · have heq : i.val + v - 1 = (i.val - 1) + v := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv'; omega
      have hj12_ne : j1 ≠ j2 := by
        intro h
        have hv' : (i.val + 1) % v = (i.val + v - 1) % v := congrArg Fin.val h
        by_cases hi0 : i.val = 0
        · rw [hi0, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at hv'
          omega
        · have heq2 : i.val + v - 1 = (i.val - 1) + v := by omega
          rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < v)] at hv'
          by_cases hlt : i.val + 1 < v
          · rw [Nat.mod_eq_of_lt hlt] at hv'; omega
          · have heq1 : i.val + 1 = v := by omega
            rw [heq1, Nat.mod_self] at hv'; omega
      have hpoint : ∀ j : Fin v,
          kodairaInter v i j =
            (if j = i then (-2 : ℤ) else 0) +
            ((if j = j1 then (1 : ℤ) else 0) + (if j = j2 then (1 : ℤ) else 0)) := by
        intro j
        unfold kodairaInter
        rw [if_neg hv1, if_neg hv2]
        by_cases hji : j = i
        · subst hji
          rw [if_pos rfl, if_pos rfl, if_neg hj1_ne.symm, if_neg hj2_ne.symm]
          ring
        · rw [if_neg (Ne.symm hji), if_neg hji]
          have hadj_iff : neronAdj v i j ↔ j = j1 ∨ j = j2 := by
            unfold neronAdj
            constructor
            · rintro (h | h)
              · left; exact Fin.ext h.symm
              · right
                apply Fin.ext
                dsimp [j2]
                by_cases hjlt : j.val + 1 < v
                · rw [Nat.mod_eq_of_lt hjlt] at h
                  have heq : i.val + v - 1 = j.val + v := by omega
                  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
                · have hjeq : j.val + 1 = v := by omega
                  rw [hjeq, Nat.mod_self] at h
                  rw [← h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
                  omega
            · rintro (rfl | rfl)
              · exact Or.inl rfl
              · right
                dsimp [j2]
                by_cases hi0 : i.val = 0
                · have hmod : (i.val + v - 1) % v = v - 1 := by
                    rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
                  rw [hmod]
                  have heq : v - 1 + 1 = v := by omega
                  rw [heq, Nat.mod_self, hi0]
                · have hmod : (i.val + v - 1) % v = i.val - 1 := by
                    have heq : i.val + v - 1 = (i.val - 1) + v := by omega
                    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hmod]
                  have heq2 : i.val - 1 + 1 = i.val := by omega
                  rw [heq2, Nat.mod_eq_of_lt i.isLt]
          by_cases hj1 : j = j1
          · subst hj1
            rw [if_pos (hadj_iff.mpr (Or.inl rfl)), if_pos rfl, if_neg hj12_ne]; ring
          · by_cases hj2 : j = j2
            · subst hj2
              rw [if_pos (hadj_iff.mpr (Or.inr rfl)), if_neg hj1, if_pos rfl]; ring
            · rw [if_neg (fun h => (hadj_iff.mp h).elim hj1 hj2), if_neg hj1, if_neg hj2]; ring
      rw [finSum_congr _ _ hpoint, finSum_add, finSum_add, finSum_single, finSum_single, finSum_single]
      ring

private lemma part2b_proof (m v : ℕ) (hm : 2 ≤ m) (hv : 1 ≤ v) :
    (∃ A : FreeCyclicAction m (Fin (m * v)),
      (∀ k i, (A.act k i).val % v = i.val % v) ∧
      (∀ k i j, neronAdj (m * v) i j → neronAdj (m * v) (A.act k i) (A.act k j)) ∧
      (∀ i j : Fin (m * v), i.val % v = j.val % v → ∃ k < m, j = A.act k i)) ∧
    (∀ i : Fin v,
      (m : ℤ) * finSum v (fun j => kodairaInter v i j) = 0 ∧
      kodairaInter v i i ≠ -1) ∧
    (m : ℤ) * (m : ℤ) * finSum v (fun i => finSum v (fun j => kodairaInter v i j)) = 0 := by
  have hmv : 0 < m * v := Nat.mul_pos (by omega) (by omega)
  let A : FreeCyclicAction m (Fin (m * v)) :=
    { act := fun k i => ⟨(i.val + k * v) % (m * v), Nat.mod_lt _ hmv⟩
      act_zero := fun i => Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
      act_add := fun a b i => Fin.ext (by
        dsimp only
        rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mul, Nat.add_comm b a])
      act_period := fun i => Fin.ext (by
        dsimp only
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      act_free := fun k i h => by
        have hv' : (i.val + k * v) % (m * v) = i.val := congrArg Fin.val h
        have hdiv : m * v ∣ k * v := by
          have h1 : (i.val + k * v) % (m * v) = (i.val + 0) % (m * v) := by
            rw [hv', Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
          have h2 : (k * v) % (m * v) = 0 := by
            by_contra hne
            have hlt := Nat.mod_lt (k * v) hmv
            have hadd : (i.val + (k * v) % (m * v)) % (m * v) = i.val := by
              rw [Nat.add_mod_mod, hv']
            by_cases hsum : i.val + (k * v) % (m * v) < m * v
            · rw [Nat.mod_eq_of_lt hsum] at hadd; omega
            · have hsum2 : i.val + (k * v) % (m * v) - m * v < m * v := by omega
              have hmod : (i.val + (k * v) % (m * v)) % (m * v) = i.val + (k * v) % (m * v) - m * v := by
                have heq : i.val + (k * v) % (m * v) = (i.val + (k * v) % (m * v) - m * v) + m * v := by omega
                conv_lhs => rw [heq]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsum2]
              rw [hmod] at hadd; omega
          exact Nat.dvd_of_mod_eq_zero h2
        obtain ⟨q, hq⟩ := hdiv
        refine ⟨q, ?_⟩
        have hv0 : 0 < v := by omega
        have hq' : k * v = (m * q) * v := by
          calc k * v = m * v * q := hq
            _ = (m * q) * v := by ring
        exact Nat.eq_of_mul_eq_mul_right hv0 hq' }
  refine ⟨⟨A, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k i
    dsimp [A]
    have hdv : v ∣ m * v := ⟨m, Nat.mul_comm m v⟩
    rw [Nat.mod_mod_of_dvd _ hdv, Nat.add_mul_mod_self_right]
  · intro k i j hadj
    have hstep : ∀ a b : Fin (m * v),
        (a.val + 1) % (m * v) = b.val → ((A.act k a).val + 1) % (m * v) = (A.act k b).val := by
      intro a b hab
      dsimp [A]
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm (k * v) 1, ← Nat.add_assoc,
        ← Nat.mod_add_mod (a.val + 1) (m * v) (k * v), hab]
    rcases hadj with h | h
    · exact Or.inl (hstep i j h)
    · exact Or.inr (hstep j i h)
  · intro i j hij
    have hqi : i.val = v * (i.val / v) + i.val % v := (Nat.div_add_mod i.val v).symm
    have hqj : j.val = v * (j.val / v) + j.val % v := (Nat.div_add_mod j.val v).symm
    have hi_lt : i.val < v * m := by
      calc i.val < m * v := i.isLt
        _ = v * m := Nat.mul_comm m v
    have hj_lt : j.val < v * m := by
      calc j.val < m * v := j.isLt
        _ = v * m := Nat.mul_comm m v
    have hlt_i : i.val / v < m := Nat.div_lt_of_lt_mul hi_lt
    have hlt_j : j.val / v < m := Nat.div_lt_of_lt_mul hj_lt
    let k : ℕ := (j.val / v + m - i.val / v) % m
    refine ⟨k, Nat.mod_lt _ (by omega), Fin.ext ?_⟩
    dsimp [A, k]
    have hmod_k : (i.val / v + (j.val / v + m - i.val / v) % m) % m = j.val / v := by
      rw [Nat.add_mod_mod]
      have hle : i.val / v ≤ j.val / v + m :=
        Nat.le_trans (Nat.le_of_lt hlt_i) (Nat.le_add_left m (j.val / v))
      have heq : i.val / v + (j.val / v + m - i.val / v) = j.val / v + m :=
        Nat.add_sub_of_le hle
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_j]
    have hdiv_m : ∃ q : ℕ, i.val / v + (j.val / v + m - i.val / v) % m = j.val / v + m * q := by
      refine ⟨(i.val / v + (j.val / v + m - i.val / v) % m) / m, ?_⟩
      have h := (Nat.div_add_mod (i.val / v + (j.val / v + m - i.val / v) % m) m).symm
      rw [hmod_k] at h
      omega
    obtain ⟨q, hq⟩ := hdiv_m
    have hval : i.val + (j.val / v + m - i.val / v) % m * v = j.val + m * v * q := by
      calc i.val + (j.val / v + m - i.val / v) % m * v
          = v * (i.val / v) + i.val % v + (j.val / v + m - i.val / v) % m * v := by rw [← hqi]
        _ = (i.val / v + (j.val / v + m - i.val / v) % m) * v + j.val % v := by rw [hij]; ring
        _ = (j.val / v + m * q) * v + j.val % v := by rw [hq]
        _ = (v * (j.val / v) + j.val % v) + m * v * q := by ring
        _ = j.val + m * v * q := by rw [← hqj]
    rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  · intro i
    refine ⟨?_, ?_⟩
    · rw [kodairaInter_sum_zero v hv i, mul_zero]
    · unfold kodairaInter
      by_cases hv1 : v = 1
      · rw [if_pos hv1]; decide
      · rw [if_neg hv1]
        by_cases hv2 : v = 2
        · rw [if_pos hv2, if_pos rfl]; decide
        · rw [if_neg hv2, if_pos rfl]; decide
  · rw [finSum_congr _ (fun _ => 0) (fun i => kodairaInter_sum_zero v hv i), finSum_zero, mul_zero]

-- ============================================================================
-- Part 3: No-section obstruction
-- ============================================================================

private lemma part3_proof (B R : Type) [CommRing B] [CommRing R] (V : BaseValuation B)
    (piStar : B →+* R) (sigmaStar : R →+* B)
    (hsec : ∀ b : B, sigmaStar (piStar b) = b)
    (m : ℕ) (w : R) (e : Rˣ) (hmult : piStar V.u = w ^ m * (e : R)) : m = 1 := by
  have h1ne0 : (1 : B) ≠ 0 := by
    intro h10
    have hu0 : V.u = 0 := by rw [← mul_one V.u, h10, mul_zero]
    exact V.u_ne_zero hu0
  have hord1 : V.ord 1 = 0 := by
    have h := V.ord_mul 1 1 h1ne0 h1ne0
    rw [one_mul] at h
    omega
  have he_inv : sigmaStar (e : R) * sigmaStar (e⁻¹ : Rˣ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have he_ne0 : sigmaStar (e : R) ≠ 0 := fun h => by
    rw [h, zero_mul] at he_inv
    exact h1ne0 he_inv.symm
  have heinv_ne0 : sigmaStar (e⁻¹ : Rˣ) ≠ 0 := fun h => by
    rw [h, mul_zero] at he_inv
    exact h1ne0 he_inv.symm
  have hord_e : V.ord (sigmaStar (e : R)) = 0 := by
    have h := V.ord_mul (sigmaStar (e : R)) (sigmaStar (e⁻¹ : Rˣ)) he_ne0 heinv_ne0
    rw [he_inv, hord1] at h
    omega
  have hu_eq : V.u = (sigmaStar w) ^ m * sigmaStar (e : R) := by
    have h := congrArg sigmaStar hmult
    rw [hsec V.u, map_mul, map_pow] at h
    exact h
  have hord_pow : ∀ k : ℕ, ∀ a : B, a ^ k ≠ 0 → V.ord (a ^ k) = k * V.ord a := by
    intro k
    induction k with
    | zero => intro a _; rw [pow_zero, hord1, zero_mul]
    | succ k ih =>
      intro a hak
      have ha0 : a ≠ 0 := fun h => hak (by rw [h, zero_pow (Nat.succ_ne_zero k)])
      have hak' : a ^ k ≠ 0 := fun h => hak (by rw [pow_succ, h, zero_mul])
      rw [pow_succ, V.ord_mul _ _ hak' ha0, ih a hak', Nat.succ_mul]
  have hwm_ne0 : (sigmaStar w) ^ m ≠ 0 := fun h => by
    rw [h, zero_mul] at hu_eq
    exact V.u_ne_zero hu_eq
  have hord_u := V.ord_mul ((sigmaStar w) ^ m) (sigmaStar (e : R)) hwm_ne0 he_ne0
  rw [← hu_eq, V.ord_u, hord_e, add_zero, hord_pow m (sigmaStar w) hwm_ne0] at hord_u
  have hm1 : m * V.ord (sigmaStar w) = 1 := hord_u.symm
  cases m with
  | zero => simp at hm1
  | succ m' =>
    cases m' with
    | zero => rfl
    | succ m'' =>
      cases hord : V.ord (sigmaStar w) with
      | zero => rw [hord, mul_zero] at hm1; omega
      | succ k => rw [hord, Nat.mul_succ, Nat.succ_mul] at hm1; omega

end OMA.S_mo_420131

theorem OMA.solution : type_of% @OMA.S_mo_420131.main :=
  ⟨OMA.S_mo_420131.part1_proof,
   OMA.S_mo_420131.part2a_proof,
   OMA.S_mo_420131.part2b_proof,
   OMA.S_mo_420131.part3_proof⟩
