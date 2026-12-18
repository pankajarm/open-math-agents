import OMAStatements.S_mo_413074

open scoped BigOperators
open OMA.S_mo_413074

namespace OMA.P_mo_413074

/-! ### 1. Properties of `addChar` on `ZMod p` -/

private lemma addChar_zero (p : ℕ) [Fact p.Prime] : addChar (0 : ZMod p) = 1 := by
  unfold addChar
  simp

private lemma addChar_add (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    addChar (a + b) = addChar a * addChar b := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold addChar
  rw [← Complex.exp_add]
  have hval : ((a + b).val : ℤ) ≡ (a.val : ℤ) + (b.val : ℤ) [ZMOD p] := by
    rw [ZMod.val_add]
    exact_mod_cast Nat.mod_modEq (a.val + b.val) p
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hval.symm
  have hcast : ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) + (p : ℂ) * (k : ℂ) := by
    have hk' : ((a + b).val : ℤ) = (a.val : ℤ) + (b.val : ℤ) + (p : ℤ) * k := by linarith
    exact_mod_cast hk'
  have hexp : 2 * ↑Real.pi * Complex.I * ↑(a + b).val / ↑p =
      2 * ↑Real.pi * Complex.I * ↑a.val / ↑p + 2 * ↑Real.pi * Complex.I * ↑b.val / ↑p +
        (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    rw [hcast]
    field_simp [hp]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma addChar_neg (p : ℕ) [Fact p.Prime] (a : ZMod p) :
    addChar (-a) = star (addChar a) := by
  have hmul : addChar a * addChar (-a) = 1 := by
    rw [← addChar_add, add_neg_cancel, addChar_zero]
  have hnorm : star (addChar a) * addChar a = 1 := by
    unfold addChar
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have hconj : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * ↑a.val / ↑p) =
        -(2 * ↑Real.pi * Complex.I * ↑a.val / ↑p) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      ring
    rw [hconj, neg_add_cancel, Complex.exp_zero]
  calc addChar (-a) = 1 * addChar (-a) := (one_mul _).symm
    _ = (star (addChar a) * addChar a) * addChar (-a) := by rw [hnorm]
    _ = star (addChar a) * (addChar a * addChar (-a)) := mul_assoc _ _ _
    _ = star (addChar a) := by rw [hmul, mul_one]

private lemma addChar_one_ne_one (p : ℕ) [Fact p.Prime] : addChar (1 : ZMod p) ≠ 1 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  unfold addChar
  rw [hval1, Nat.cast_one, mul_one]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hk' : (k : ℂ) * (p : ℂ) = 1 := by
    have h1 : (2 * ↑Real.pi * Complex.I) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) * (p : ℂ) :=
      (div_eq_iff hp0).mp hk
    have h2 : (2 * ↑Real.pi * Complex.I) * ((k : ℂ) * (p : ℂ)) = (2 * ↑Real.pi * Complex.I) * 1 := by
      rw [mul_one]
      linear_combination -h1
    exact mul_left_cancel₀ hpi h2
  have hkZ : k * (p : ℤ) = 1 := by exact_mod_cast hk'
  have hdvd : (p : ℤ) ∣ 1 := ⟨k, by linarith⟩
  have hle : p ≤ 1 := Nat.le_of_dvd zero_lt_one (Int.ofNat_dvd.mp hdvd)
  omega

private lemma sum_addChar_mul (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    ∑ k : ZMod p, addChar (c * k) = if c = 0 then (p : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [addChar_zero, ZMod.card]
  · rw [if_neg hc]
    have hshift : addChar c * ∑ k : ZMod p, addChar (c * k) = ∑ k : ZMod p, addChar (c * k) := by
      rw [Finset.mul_sum]
      have hterm : ∀ k : ZMod p, addChar c * addChar (c * k) = addChar (c * (k + 1)) := fun k => by
        rw [← addChar_add, mul_add, mul_one, add_comm]
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun k : ZMod p => addChar (c * k))
    have hne : addChar c ≠ 1 := by
      intro h1
      have hpow : ∀ n : ℕ, addChar ((n : ZMod p) * c) = 1 := fun n => by
        induction n with
        | zero => simp [addChar_zero]
        | succ m ih =>
          rw [Nat.cast_succ, add_mul, one_mul, addChar_add, ih, h1, mul_one]
      have hinv := hpow (c⁻¹).val
      rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hc] at hinv
      exact addChar_one_ne_one p hinv
    have hmul0 : (addChar c - 1) * ∑ k : ZMod p, addChar (c * k) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne)

/-! ### 2. Part 1 & Part 2: Convolution homomorphisms -/

private lemma char1D_hMul (p : ℕ) [Fact p.Prime] (a b : ZMod p) (u v : Heis p) :
    char1D a b (hMul u v) = char1D a b u * char1D a b v := by
  unfold char1D hMul
  rw [← addChar_add]
  congr 1
  ring

private lemma fourier1D_conv (p : ℕ) [Fact p.Prime] (f g : Heis p → ℂ) (a b : ZMod p) :
    fourier1D (conv f g) a b = fourier1D f a b * fourier1D g a b := by
  unfold fourier1D conv
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ u : Heis p,
      ∑ x : Heis p, ∑ v : Heis p, (if hMul u v = x then f u * g v else 0) * char1D a b x =
      ∑ v : Heis p, (f u * char1D a b u) * (g v * char1D a b v) := fun u => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, char1D_hMul]
    ring
  simp_rw [h1, ← Finset.mul_sum]

private lemma schrod_hMul (p : ℕ) [Fact p.Prime] (l : ZMod p) (u v : Heis p) :
    schrod l (hMul u v) = schrod l u * schrod l v := by
  ext i k
  simp only [schrod, hMul, Matrix.of_apply, Matrix.mul_apply]
  have hsum : ∑ j : ZMod p,
      (if j = i + u.1 then addChar (l * (u.2.2 + i * u.2.1)) else 0) *
      (if k = j + v.1 then addChar (l * (v.2.2 + j * v.2.1)) else 0) =
      if k = i + u.1 + v.1 then
        addChar (l * (u.2.2 + i * u.2.1)) * addChar (l * (v.2.2 + (i + u.1) * v.2.1))
      else 0 := by
    rw [Finset.sum_eq_single (i + u.1)]
    · simp only [↓reduceIte, mul_ite, mul_zero]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, ← addChar_add]
  have heq : (l * (u.2.2 + v.2.2 + u.1 * v.2.1 + i * (u.2.1 + v.2.1))) =
      l * (u.2.2 + i * u.2.1) + l * (v.2.2 + (i + u.1) * v.2.1) := by ring
  rw [heq]
  simp only [add_assoc]
  rfl

private lemma fourierSchrod_conv (p : ℕ) [Fact p.Prime] (f g : Heis p → ℂ) (l : ZMod p) :
    fourierSchrod (conv f g) l = fourierSchrod f l * fourierSchrod g l := by
  unfold fourierSchrod conv
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  have h1 : ∀ u : Heis p,
      ∑ x : Heis p, ∑ v : Heis p, (if hMul u v = x then f u * g v else 0) • schrod l x =
      ∑ v : Heis p, (f u • schrod l u) * (g v • schrod l v) := fun u => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, schrod_hMul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (f u) (g v)]
  simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]

/-! ### 3. Part 3: Exact Plancherel identity -/

private lemma plancherel (p : ℕ) [Fact p.Prime] (f g : Heis p → ℂ) :
    ∑ x : Heis p, star (f x) * g x =
      (1 / (p : ℂ) ^ 3) * (∑ a : ZMod p, ∑ b : ZMod p,
        star (fourier1D f a b) * fourier1D g a b) +
      (1 / (p : ℂ) ^ 2) * (∑ l ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        Matrix.trace ((fourierSchrod f l).conjTranspose * fourierSchrod g l)) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  -- Expand 1D term
  have h1D : ∑ a : ZMod p, ∑ b : ZMod p, star (fourier1D f a b) * fourier1D g a b =
      ∑ u : Heis p, ∑ v : Heis p, star (f u) * g v *
        (if v.1 - u.1 = 0 then (p : ℂ) else 0) * (if v.2.1 - u.2.1 = 0 then (p : ℂ) else 0) := by
    have hexp : ∀ a b : ZMod p, star (fourier1D f a b) * fourier1D g a b =
        ∑ u : Heis p, ∑ v : Heis p, star (f u) * g v *
          addChar (a * (v.1 - u.1)) * addChar (b * (v.2.1 - u.2.1)) := fun a b => by
      unfold fourier1D
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [star_mul', char1D, char1D, ← addChar_neg]
      have hadd : addChar (-(a * u.1 + b * u.2.1)) * addChar (a * v.1 + b * v.2.1) =
          addChar (a * (v.1 - u.1)) * addChar (b * (v.2.1 - u.2.1)) := by
        rw [← addChar_add, ← addChar_add]
        congr 1
        ring
      calc star (f u) * addChar (-(a * u.1 + b * u.2.1)) * (g v * addChar (a * v.1 + b * v.2.1))
          = star (f u) * g v * (addChar (-(a * u.1 + b * u.2.1)) * addChar (a * v.1 + b * v.2.1)) := by
              ring
        _ = star (f u) * g v * addChar (a * (v.1 - u.1)) * addChar (b * (v.2.1 - u.2.1)) := by
              rw [hadd]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod p))) (t := (Finset.univ : Finset (Heis p)))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod p))) (t := (Finset.univ : Finset (Heis p)))]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hmul_comm1 : ∀ a : ZMod p, a * (v.1 - u.1) = (v.1 - u.1) * a := fun a => mul_comm _ _
    have hmul_comm2 : ∀ b : ZMod p, b * (v.2.1 - u.2.1) = (v.2.1 - u.2.1) * b := fun b => mul_comm _ _
    simp_rw [hmul_comm1, hmul_comm2, ← Finset.sum_mul, ← Finset.mul_sum, sum_addChar_mul]
  -- Expand Schrödinger term
  have hSch : ∑ l ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        Matrix.trace ((fourierSchrod f l).conjTranspose * fourierSchrod g l) =
      ∑ u : Heis p, ∑ v : Heis p, star (f u) * g v *
        (if v.1 = u.1 then
          (if v.2.1 - u.2.1 = 0 then (p : ℂ) else 0) *
            ((if v.2.2 - u.2.2 = 0 then (p : ℂ) else 0) - 1)
        else 0) := by
    have htrace : ∀ l : ZMod p, l ≠ 0 →
        Matrix.trace ((fourierSchrod f l).conjTranspose * fourierSchrod g l) =
        ∑ u : Heis p, ∑ v : Heis p, star (f u) * g v *
          (if v.1 = u.1 then
            addChar (l * (v.2.2 - u.2.2)) * (if v.2.1 - u.2.1 = 0 then (p : ℂ) else 0)
          else 0) := fun l hl => by
      unfold fourierSchrod
      rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      congr 1
      rw [Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, schrod, Matrix.of_apply]
      have hinner : ∀ i : ZMod p,
          ∑ j : ZMod p,
            star (if i = j + u.1 then addChar (l * (u.2.2 + j * u.2.1)) else 0) *
            (if i = j + v.1 then addChar (l * (v.2.2 + j * v.2.1)) else 0) =
          if v.1 = u.1 then
            addChar (l * (v.2.2 - u.2.2)) * addChar ((l * (v.2.1 - u.2.1)) * (i - u.1))
          else 0 := fun i => by
        have hcond : ∀ j : ZMod p, (i = j + u.1) ↔ (j = i - u.1) := fun j =>
          ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
        simp only [hcond, apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        have hcond2 : (i = i - u.1 + v.1) ↔ (v.1 = u.1) :=
          ⟨fun h => by
            have h1 : i - u.1 + u.1 = i - u.1 + v.1 := by rw [sub_add_cancel]; exact h
            exact (add_left_cancel h1).symm,
           fun h => by rw [h, sub_add_cancel]⟩
        rw [if_congr hcond2 rfl rfl]
        by_cases hvu : v.1 = u.1
        · simp only [hvu, ↓reduceIte, ← addChar_neg, ← addChar_add]
          congr 1
          ring
        · simp only [hvu, ↓reduceIte, mul_zero]
      simp_rw [hinner]
      by_cases hvu : v.1 = u.1
      · simp only [if_pos hvu, ← Finset.mul_sum]
        congr 1
        have hbij : ∑ i : ZMod p, addChar (l * (v.2.1 - u.2.1) * (i - u.1)) =
            ∑ i : ZMod p, addChar (l * (v.2.1 - u.2.1) * i) :=
          Equiv.sum_comp (Equiv.subRight u.1) (fun i : ZMod p => addChar (l * (v.2.1 - u.2.1) * i))
        rw [hbij, sum_addChar_mul]
        have hiff : (l * (v.2.1 - u.2.1) = 0) ↔ (v.2.1 - u.2.1 = 0) :=
          ⟨fun h => (mul_eq_zero.mp h).resolve_left hl, fun h => by rw [h, mul_zero]⟩
        rw [if_congr hiff rfl rfl]
      · simp [if_neg hvu]
    rw [Finset.sum_congr rfl fun l hl => htrace l (Finset.mem_filter.mp hl).2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    by_cases hvu : v.1 = u.1
    · simp only [if_pos hvu, ← Finset.sum_mul]
      rw [mul_comm]
      congr 1
      have hsum_all := sum_addChar_mul p (v.2.2 - u.2.2)
      have hsplit : ∑ l : ZMod p, addChar ((v.2.2 - u.2.2) * l) =
          addChar ((v.2.2 - u.2.2) * 0) +
            ∑ l ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
              addChar ((v.2.2 - u.2.2) * l) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)), add_comm]
        congr 1
        apply Finset.sum_congr
        · ext l; simp [Finset.mem_erase, Finset.mem_filter]
        · intro _ _; rfl
      rw [mul_zero, addChar_zero] at hsplit
      have hcomm : ∀ l : ZMod p, addChar (l * (v.2.2 - u.2.2)) = addChar ((v.2.2 - u.2.2) * l) :=
        fun l => by rw [mul_comm]
      simp_rw [hcomm]
      linear_combination hsplit.symm + hsum_all
    · simp [if_neg hvu]
  rw [h1D, hSch, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ v : Heis p,
      1 / (p : ℂ) ^ 3 * (star (f u) * g v * (if v.1 - u.1 = 0 then (p : ℂ) else 0) *
        (if v.2.1 - u.2.1 = 0 then (p : ℂ) else 0)) +
      1 / (p : ℂ) ^ 2 * (star (f u) * g v * (if v.1 = u.1 then
        (if v.2.1 - u.2.1 = 0 then (p : ℂ) else 0) *
          ((if v.2.2 - u.2.2 = 0 then (p : ℂ) else 0) - 1) else 0)) =
      if v = u then star (f u) * g u else 0 := fun v => by
    by_cases h1 : v.1 = u.1
    · by_cases h2 : v.2.1 = u.2.1
      · by_cases h3 : v.2.2 = u.2.2
        · have hvu : v = u := by rcases u with ⟨u1, u2, u3⟩; rcases v with ⟨v1, v2, v3⟩; simp_all
          rw [if_pos hvu, hvu, sub_self, sub_self, sub_self]
          simp only [↓reduceIte]
          field_simp [hp0]
          ring
        · have hvu : v ≠ u := fun h => h3 (by rw [h])
          simp only [if_neg hvu, h1, h2, sub_self, ↓reduceIte, if_neg (sub_ne_zero.mpr h3)]
          field_simp [hp0]
          ring
      · have hvu : v ≠ u := fun h => h2 (by rw [h])
        simp only [if_neg hvu, h1, sub_self, ↓reduceIte, if_neg (sub_ne_zero.mpr h2)]
        ring
    · have hvu : v ≠ u := fun h => h1 (by rw [h])
      simp only [if_neg hvu, if_neg (sub_ne_zero.mpr h1), if_neg h1]
      ring
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-! ### 4. Part 4: Non-commutativity of `conv` -/

private lemma conv_not_comm (p : ℕ) [Fact p.Prime]
    (R : Type) [CommRing R] (Φ : (Heis p → ℂ) → R) (hΦ : Function.Injective Φ) :
    ¬ (∀ f g, Φ (conv f g) = Φ f * Φ g) := by
  intro hhom
  let a : Heis p := (1, 0, 0)
  let b : Heis p := (0, 1, 0)
  let f : Heis p → ℂ := fun x => if x = a then 1 else 0
  let g : Heis p → ℂ := fun x => if x = b then 1 else 0
  have hcomm : conv f g = conv g f := by
    apply hΦ
    rw [hhom f g, hhom g f, mul_comm]
  have hval := congr_fun hcomm (1, 1, 1)
  have h1 : conv f g (1, 1, 1) = 1 := by
    unfold conv
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [f, g, a, b, hMul]
      · intro v _ hvb; simp [g, hvb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro u _ hua
      apply Finset.sum_eq_zero
      intro v _
      simp [f, hua]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have h2 : conv g f (1, 1, 1) = 0 := by
    unfold conv
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · have hne : hMul b a ≠ ((1, 1, 1) : Heis p) := by
          intro h
          have h3 : (0 : ZMod p) = 1 := by
            have := congr_arg (fun x : Heis p => x.2.2) h
            simpa [a, b, hMul] using this
          exact zero_ne_one h3
        simp [hne]
      · intro v _ hva; simp [f, hva]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro u _ hub
      apply Finset.sum_eq_zero
      intro v _
      simp [g, hub]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [h1, h2] at hval
  exact one_ne_zero hval

end OMA.P_mo_413074

theorem OMA.solution : type_of% @OMA.S_mo_413074.main := by
  intro p _
  exact ⟨OMA.P_mo_413074.fourier1D_conv p,
         OMA.P_mo_413074.fourierSchrod_conv p,
         OMA.P_mo_413074.plancherel p,
         OMA.P_mo_413074.conv_not_comm p⟩
