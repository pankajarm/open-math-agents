import OMAStatements.S_mo_397393
import Mathlib

theorem OMA.cube397 {K : Type} [Field K] (a b c d : K) (hdet : a * d - b * c = 1) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) K) ^ 3 = 1 ↔
      (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ a + d = -1 := by
  have hM : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) K) ^ 3 =
      !![a ^ 3 + 2 * a * b * c + b * c * d, a ^ 2 * b + b ^ 2 * c + a * b * d + b * d ^ 2;
         a ^ 2 * c + a * c * d + b * c ^ 2 + c * d ^ 2, a * b * c + 2 * b * c * d + d ^ 3] := by
    rw [pow_succ, pow_two]
    simp only [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hM, Matrix.one_fin_two]
  constructor
  · intro h
    have E11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) h
    have E12 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) h
    have E21 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 0) h
    have E22 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 1) h
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at E11 E12 E21 E22
    by_cases ht : a + d = -1
    · exact Or.inr ht
    left
    have ht' : a + d + 1 ≠ 0 := fun h0 => ht (by linear_combination h0)
    have G12 : (a + d - 1) * b = 0 :=
      mul_left_cancel₀ ht' (by linear_combination E12 + b * hdet)
    have G21 : (a + d - 1) * c = 0 :=
      mul_left_cancel₀ ht' (by linear_combination E21 + c * hdet)
    have G11 : (a + d - 1) * a = 1 :=
      mul_left_cancel₀ ht' (by linear_combination E11 + (a + (a + d)) * hdet)
    have G22 : (a + d - 1) * d = 1 :=
      mul_left_cancel₀ ht' (by linear_combination E22 + (d + (a + d)) * hdet)
    have ht1 : a + d - 1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at G11; exact zero_ne_one G11
    have hb : b = 0 := (mul_eq_zero.mp G12).resolve_left ht1
    have hc : c = 0 := (mul_eq_zero.mp G21).resolve_left ht1
    have had : a = d := by
      have : (a + d - 1) * (a - d) = 0 := by linear_combination G11 - G22
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ht1)
    subst had hb hc
    have ha : a = 1 := by linear_combination 2 * hdet - G11
    exact ⟨ha, rfl, rfl, ha⟩
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ht)
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
      · linear_combination (-(a + (a + d))) * hdet + ((a + d - 1) * a - 1) * ht
      · linear_combination (-b) * hdet + ((a + d - 1) * b) * ht
      · linear_combination (-c) * hdet + ((a + d - 1) * c) * ht
      · linear_combination (-(d + (a + d))) * hdet + ((a + d - 1) * d - 1) * ht

theorem OMA.fib397 {K : Type} [Field K] [Fintype K] (m : K) :
    Fintype.card K - 1 ≤ Nat.card {p : K × K // p.1 * p.2 = m} ∧
    (m ≠ 0 → Nat.card {p : K × K // p.1 * p.2 = m} = Fintype.card K - 1) ∧
    (m = 0 → Fintype.card K ≤ Nat.card {p : K × K // p.1 * p.2 = m}) := by
  classical
  have hu : Nat.card Kˣ = Fintype.card K - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  let f : Kˣ → {p : K × K // p.1 * p.2 = m} := fun u =>
    ⟨((u : K), m * (u : K)⁻¹), by
      change (u : K) * (m * (u : K)⁻¹) = m
      rw [mul_comm m, ← mul_assoc, mul_inv_cancel₀ u.ne_zero, one_mul]⟩
  have hf : Function.Injective f := by
    intro u v h
    have := congrArg (fun x => x.1.1) h
    exact Units.ext this
  refine ⟨?_, ?_, ?_⟩
  · rw [← hu]; exact Nat.card_le_card_of_injective f hf
  · intro hm
    apply le_antisymm
    · rw [← hu]
      let g : {p : K × K // p.1 * p.2 = m} → Kˣ := fun p =>
        Units.mk0 p.1.1 (fun h0 => hm (by rw [← p.2, h0, zero_mul]))
      refine Nat.card_le_card_of_injective g ?_
      intro p q h
      have h1 : p.1.1 = q.1.1 := congrArg (fun u : Kˣ => (u : K)) h
      have hp0 : p.1.1 ≠ 0 := fun h0 => hm (by rw [← p.2, h0, zero_mul])
      apply Subtype.ext
      apply Prod.ext h1
      have e : p.1.1 * p.1.2 = q.1.1 * q.1.2 := by rw [p.2, q.2]
      rw [h1] at e hp0
      exact mul_left_cancel₀ hp0 e
    · rw [← hu]; exact Nat.card_le_card_of_injective f hf
  · intro hm
    subst hm
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun b : K => (⟨(b, 0), mul_zero b⟩ : {p : K × K // p.1 * p.2 = 0})) ?_
    intro a b h
    exact congrArg (fun x : {p : K × K // p.1 * p.2 = 0} => x.1.1) h

theorem OMA.count397 {K : Type} [Field K] [Fintype K] (h3 : (3 : K) ≠ 0) :
    Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} =
      (∑ a : K, Nat.card {p : K × K // p.1 * p.2 = -(a ^ 2 + a + 1)}) + 1 := by
  classical
  let T := {x : K × (K × K) // x.2.1 * x.2.2 = -(x.1 ^ 2 + x.1 + 1)}
  have hT : Nat.card T = ∑ a : K, Nat.card {p : K × K // p.1 * p.2 = -(a ^ 2 + a + 1)} := by
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun (a : K) (p : K × K) => p.1 * p.2 = -(a ^ 2 + a + 1))), Nat.card_sigma]
  rw [← hT]
  have hdet : ∀ x : T, (!![x.1.1, x.1.2.1; x.1.2.2, -1 - x.1.1] : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    intro x
    rw [Matrix.det_fin_two_of]
    linear_combination (-1 : K) * x.2
  let φ : T → Matrix.SpecialLinearGroup (Fin 2) K := fun x => ⟨_, hdet x⟩
  have hφ3 : ∀ x : T, φ x ^ 3 = 1 := by
    intro x
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow]
    change (!![x.1.1, x.1.2.1; x.1.2.2, -1 - x.1.1] : Matrix (Fin 2) (Fin 2) K) ^ 3 = 1
    rw [OMA.cube397 _ _ _ _ (by have := hdet x; rwa [Matrix.det_fin_two_of] at this)]
    right; ring
  let F : Option T → {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} := fun o =>
    match o with
    | none => ⟨1, one_pow 3⟩
    | some x => ⟨φ x, hφ3 x⟩
  have hF : Function.Bijective F := by
    constructor
    · have hne : ∀ x : T, φ x ≠ 1 := by
        intro x h
        have h00 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) K => (A : Matrix (Fin 2) (Fin 2) K) 0 0) h
        have h11 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) K => (A : Matrix (Fin 2) (Fin 2) K) 1 1) h
        simp [φ] at h00 h11
        apply h3
        linear_combination -h00 - h11
      have hinj : Function.Injective φ := by
        intro x y h
        have h00 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) K => (A : Matrix (Fin 2) (Fin 2) K) 0 0) h
        have h01 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) K => (A : Matrix (Fin 2) (Fin 2) K) 0 1) h
        have h10 := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) K => (A : Matrix (Fin 2) (Fin 2) K) 1 0) h
        simp [φ] at h00 h01 h10
        exact Subtype.ext (Prod.ext h00 (Prod.ext h01 h10))
      rintro (_ | x) (_ | y) h
      · rfl
      · exact absurd (congrArg Subtype.val h).symm (hne y)
      · exact absurd (congrArg Subtype.val h) (hne x)
      · exact congrArg some (hinj (congrArg Subtype.val h))
    · rintro ⟨A, hA⟩
      by_cases h1 : A = 1
      · exact ⟨none, Subtype.ext h1.symm⟩
      · have hAeta : (A : Matrix (Fin 2) (Fin 2) K) =
            !![(A : Matrix (Fin 2) (Fin 2) K) 0 0, (A : Matrix (Fin 2) (Fin 2) K) 0 1;
               (A : Matrix (Fin 2) (Fin 2) K) 1 0, (A : Matrix (Fin 2) (Fin 2) K) 1 1] :=
          Matrix.eta_fin_two _
        have hd : (A : Matrix (Fin 2) (Fin 2) K) 0 0 * (A : Matrix (Fin 2) (Fin 2) K) 1 1 -
            (A : Matrix (Fin 2) (Fin 2) K) 0 1 * (A : Matrix (Fin 2) (Fin 2) K) 1 0 = 1 := by
          have := A.2
          rw [Matrix.det_fin_two] at this
          exact this
        have hA3 : (A : Matrix (Fin 2) (Fin 2) K) ^ 3 = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_pow, hA]; rfl
        rw [hAeta, OMA.cube397 _ _ _ _ hd] at hA3
        rcases hA3 with ⟨e1, e2, e3, e4⟩ | ht
        · exfalso; apply h1
          ext i j
          fin_cases i <;> fin_cases j <;> simp [e1, e2, e3, e4]
        · refine ⟨some ⟨((A : Matrix (Fin 2) (Fin 2) K) 0 0,
              ((A : Matrix (Fin 2) (Fin 2) K) 0 1, (A : Matrix (Fin 2) (Fin 2) K) 1 0)), ?_⟩, ?_⟩
          ·
            linear_combination (-1 : K) * hd + (A : Matrix (Fin 2) (Fin 2) K) 0 0 * ht
          · apply Subtype.ext
            change φ _ = A
            ext i j
            fin_cases i <;> fin_cases j <;> simp [φ]
            linear_combination -ht
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_option]


theorem OMA.three397 (p : ℕ) [Fact p.Prime] (hp3 : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h0
  have h1 : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at h1
  exact hp3 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp h1)

theorem OMA.fam2_397 (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) :
    Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // A ^ 3 = 1} = p * (p - 1) + 1 := by
  have h3 : (3 : ZMod p) ≠ 0 := OMA.three397 p (by omega)
  have hr : ∀ a : ZMod p, -(a ^ 2 + a + 1) ≠ 0 := by
    intro a ha
    have ha' : a ^ 2 + a + 1 = 0 := by linear_combination -ha
    have a3 : a ^ 3 = 1 := by linear_combination (a - 1) * ha'
    have a0 : a ≠ 0 := by
      intro h; rw [h] at ha'; norm_num at ha'
    have hf := ZMod.pow_card_sub_one_eq_one a0
    have hk : p - 1 = 3 * (p / 3) + 1 := by omega
    rw [hk, pow_succ, pow_mul, a3, one_pow, one_mul] at hf
    rw [hf] at ha'
    apply h3
    linear_combination ha'
  rw [OMA.count397 h3]
  rw [Finset.sum_congr rfl (fun a _ => (OMA.fib397 (K := ZMod p) _).2.1 (hr a)), Finset.sum_const,
    Finset.card_univ, ZMod.card, smul_eq_mul]

theorem OMA.fam1_397 (p : ℕ) [Fact p.Prime] (hp : p ≡ 1 [MOD 3]) :
    p * (p - 1) + 2 ≤ Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // A ^ 3 = 1} := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpm : p % 3 = 1 := hp
  have h3 : (3 : ZMod p) ≠ 0 := OMA.three397 p (by omega)
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]; omega
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  have hg3 : (g : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hg, pow_orderOf_eq_one, Units.val_one]
  have hg1 : (g : ZMod p) - 1 ≠ 0 := by
    intro h
    have : g = 1 := Units.ext (by rw [Units.val_one]; linear_combination h)
    rw [this, orderOf_one] at hg
    norm_num at hg
  have ha0 : -((g : ZMod p) ^ 2 + (g : ZMod p) + 1) = 0 := by
    have : ((g : ZMod p) - 1) * ((g : ZMod p) ^ 2 + (g : ZMod p) + 1) = 0 := by
      linear_combination hg3
    rw [(mul_eq_zero.mp this).resolve_left hg1, neg_zero]
  rw [OMA.count397 h3]
  have hlt : ∑ _a : ZMod p, (p - 1) <
      ∑ a : ZMod p, Nat.card {q : ZMod p × ZMod p // q.1 * q.2 = -(a ^ 2 + a + 1)} := by
    apply Finset.sum_lt_sum
    · intro a _
      have := (OMA.fib397 (K := ZMod p) (-(a ^ 2 + a + 1))).1
      rwa [ZMod.card] at this
    · refine ⟨(g : ZMod p), Finset.mem_univ _, ?_⟩
      have := (OMA.fib397 (K := ZMod p) (-((g : ZMod p) ^ 2 + (g : ZMod p) + 1))).2.2 ha0
      rw [ZMod.card] at this
      omega
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hlt
  omega

theorem OMA.solution : type_of% @OMA.S_mo_397393.main := by
  rintro ⟨P, N, hP⟩
  have hval : ∀ p : ℕ, p.Prime → N < p →
      P.eval (p : ℝ) = (Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // A ^ 3 = 1} : ℝ) := by
    intro p hp hNp
    haveI := Fact.mk hp
    have := hP (ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hNp)
    rw [this, ZMod.card]
  have hunit : IsUnit (2 : ZMod 3) := IsUnit.of_mul_eq_one (a := (2 : ZMod 3)) 2 (by decide)
  have hinf : Set.Infinite {x : ℝ | P.eval x = (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial ℝ).eval x} := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨p, hpgt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit (max N ⌈a⌉₊)
    have hp3 : p % 3 = 2 := by
      have := ZMod.val_natCast 3 p
      rw [hmod] at this
      rw [← this]; rfl
    haveI := Fact.mk hp
    refine ⟨(p : ℝ), ?_, ?_⟩
    · change P.eval (p : ℝ) = _
      rw [hval p hp (lt_of_le_of_lt (le_max_left _ _) hpgt), OMA.fam2_397 p hp3]
      have : 1 ≤ p := hp.one_le
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      push_cast [Nat.cast_sub this]
      ring
    · have h1 : ⌈a⌉₊ < p := lt_of_le_of_lt (le_max_right _ _) hpgt
      have h2 : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
      have h3 : ((⌈a⌉₊ : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast h1
      linarith
  have hPeq := Polynomial.eq_of_infinite_eval_eq P _ hinf
  obtain ⟨p, hp, hNp, hmod⟩ := Nat.exists_prime_gt_modEq_one N (by norm_num : (3 : ℕ) ≠ 0)
  haveI := Fact.mk hp
  have hc := OMA.fam1_397 p hmod
  have hv := hval p hp hNp
  rw [hPeq] at hv
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hv
  have hp1 : 1 ≤ p := hp.one_le
  have hc' : ((p * (p - 1) + 2 : ℕ) : ℝ) ≤
      (Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // A ^ 3 = 1} : ℝ) := by
    exact_mod_cast hc
  push_cast [Nat.cast_sub hp1] at hc'
  linarith

