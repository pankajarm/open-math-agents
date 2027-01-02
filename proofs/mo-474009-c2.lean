import OMAStatements.S_mo_474009_c2

/-!
# Proof of `mo-474009-c2` (Extracting the highest base-p digit by an integer polynomial)

Credit: @pankajarm; reusing the mod-`p` disproof of @cclyles4 (PR 25547) and @V16-git (PR 166824)
for the first conjunct.
-/

section Helpers

private lemma part1 : ∀ (p n : ℕ), p.Prime → Odd p → 1 < n →
    ¬ ∃ f : Polynomial ℤ, ∀ x : ℕ, x < p ^ n →
      f.eval (x : ℤ) ≡ ((x / p ^ (n - 1) : ℕ) : ℤ) [ZMOD (p : ℤ)] :=
  fun p n hp _ hn ⟨f, hf⟩ => by
    have := hp.two_le
    have h1 : p ≤ p ^ (n - 1) := Nat.le_self_pow (by omega) p
    have h2 : p ^ (n - 1) < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hx := hf (p ^ (n - 1) - p) (by omega)
    have hy := hf _ h2
    have hd := Polynomial.sub_dvd_eval_sub ((p ^ (n - 1) : ℕ) : ℤ) ((p ^ (n - 1) - p : ℕ) : ℤ) f
    rw [Nat.div_eq_of_lt (by omega), Nat.cast_sub h1] at hx
    rw [Nat.div_self (by omega)] at hy
    rw [Nat.cast_sub h1, sub_sub_cancel] at hd
    have := Int.modEq_iff_dvd.1 ((hx.symm.trans (Int.modEq_iff_dvd.2 hd)).trans hy)
    norm_num at this
    exact hp.ne_one (Nat.dvd_one.1 (by exact_mod_cast this))

private lemma sq_dvd_eval_sub_linear (f : Polynomial ℤ) (m : ℤ) :
    m ^ 2 ∣ f.eval m - (f.coeff 0 + f.coeff 1 * m) := by
  let N := max 2 (f.natDegree + 1)
  have hN : f.natDegree < N := by omega
  have hev : f.eval m = ∑ k ∈ Finset.range N, f.coeff k * m ^ k :=
    Polynomial.eval_eq_sum_range' hN m
  have hN2 : N = (N - 2) + 2 := by omega
  rw [hev, hN2, Finset.sum_range_succ', Finset.sum_range_succ']
  have hdiff :
      (∑ k ∈ Finset.range (N - 2), f.coeff (k + 2) * m ^ (k + 2)) +
        f.coeff 1 * m ^ 1 + f.coeff 0 * m ^ 0 - (f.coeff 0 + f.coeff 1 * m) =
      ∑ k ∈ Finset.range (N - 2), f.coeff (k + 2) * m ^ (k + 2) := by
    simp only [pow_zero, mul_one, pow_one]
    ring
  rw [hdiff]
  refine Finset.dvd_sum fun k _ => ?_
  refine ⟨f.coeff (k + 2) * m ^ k, ?_⟩
  rw [pow_add]
  ring

private lemma add_mul_pow_mod_sq {p : ℕ} (_hp : p.Prime) (a b : ℤ) :
    ((p : ℤ) ^ 2) ∣ ((p : ℤ) * b + a) ^ p - a ^ p := by
  have hbin : ((p : ℤ) * b + a) ^ p - a ^ p =
      ∑ k ∈ Finset.range p,
        ((p : ℤ) * b) ^ (k + 1) * a ^ (p - (k + 1)) * (p.choose (k + 1) : ℤ) := by
    rw [add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
  rw [hbin]
  refine Finset.dvd_sum fun k _ => ?_
  cases k with
  | zero =>
    simp only [Nat.reduceAdd, pow_one, Nat.choose_one_right]
    refine ⟨b * a ^ (p - 1), ?_⟩
    ring
  | succ k =>
    have hpow : ((p : ℤ) * b) ^ (k + 1 + 1) = (p : ℤ) ^ 2 * ((p : ℤ) ^ k * b ^ (k + 2)) := by
      rw [mul_pow, pow_add, pow_add]
      ring
    rw [hpow]
    refine ⟨(p : ℤ) ^ k * b ^ (k + 2) * a ^ (p - (k + 1 + 1)) * (p.choose (k + 1 + 1) : ℤ), ?_⟩
    ring

private lemma exists_mod_p_sq {p : ℕ} (hp : p.Prime) :
    ∃ f : Polynomial ℤ, ∀ x : ℕ, x < p ^ 2 →
      f.eval (x : ℤ) ≡ ((x - x % p : ℕ) : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
  have := Fact.mk hp
  have hfermat : ∀ a : ℤ, (p : ℤ) ∣ a - a ^ p := by
    intro a
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card, sub_self]
  let c : ℕ → ℤ := fun a => ((a : ℤ) - (a : ℤ) ^ p) / (p : ℤ)
  have hc_mul : ∀ a : ℕ, (p : ℤ) * c a = (a : ℤ) - (a : ℤ) ^ p := fun a =>
    Int.mul_ediv_cancel' (hfermat (a : ℤ))
  let h : Polynomial ℤ :=
    ∑ a ∈ Finset.range p,
      Polynomial.C (c a) * (1 - (Polynomial.X - Polynomial.C (a : ℤ)) ^ (p - 1))
  let f : Polynomial ℤ := Polynomial.X - Polynomial.X ^ p - Polynomial.C (p : ℤ) * h
  refine ⟨f, fun x _ => ?_⟩
  have hh_mod : (p : ℤ) ∣ h.eval (x : ℤ) - c (x % p) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    have hev : ((h.eval (x : ℤ) : ℤ) : ZMod p) =
        ∑ a ∈ Finset.range p,
          ((c a : ℤ) : ZMod p) * (1 - ((x : ZMod p) - (a : ZMod p)) ^ (p - 1)) := by
      simp only [h, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
      push_cast
      rfl
    rw [hev]
    rw [Finset.sum_eq_single (x % p)]
    · have hmod : ((x : ZMod p) - ((x % p : ℕ) : ZMod p)) = 0 := by
        rw [ZMod.natCast_mod, sub_self]
      rw [hmod, zero_pow (by have := hp.two_le; omega), sub_zero, mul_one]
    · intro a ha hne
      have hneZ : (x : ZMod p) - (a : ZMod p) ≠ 0 := by
        rw [sub_ne_zero]
        intro heq
        apply hne
        have ha_lt : a < p := Finset.mem_range.mp ha
        have hx_lt : x % p < p := Nat.mod_lt x hp.pos
        have h1 : ((x % p : ℕ) : ZMod p) = (a : ZMod p) := by
          rw [ZMod.natCast_mod]; exact heq
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt ha_lt] at h2
        exact h2.symm
      rw [ZMod.pow_card_sub_one_eq_one hneZ, sub_self, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.mod_lt x hp.pos)))
  have hph_dvd : ((p : ℤ) ^ 2) ∣ (p : ℤ) * h.eval (x : ℤ) - ((x % p : ℕ) : ℤ) +
      ((x % p : ℕ) : ℤ) ^ p := by
    obtain ⟨k, hk⟩ := hh_mod
    refine ⟨k, ?_⟩
    have h1 := hc_mul (x % p)
    calc
      (p : ℤ) * h.eval (x : ℤ) - ((x % p : ℕ) : ℤ) + ((x % p : ℕ) : ℤ) ^ p =
          (p : ℤ) * (h.eval (x : ℤ) - c (x % p)) := by linarith
      _ = (p : ℤ) * ((p : ℤ) * k) := by rw [hk]
      _ = (p : ℤ) ^ 2 * k := by ring
  have hx_split : (x : ℤ) = (p : ℤ) * ((x / p : ℕ) : ℤ) + ((x % p : ℕ) : ℤ) := by
    have := Nat.div_add_mod x p
    omega
  have hpow_dvd : ((p : ℤ) ^ 2) ∣ (x : ℤ) ^ p - ((x % p : ℕ) : ℤ) ^ p := by
    rw [hx_split]
    exact add_mul_pow_mod_sq hp ((x % p : ℕ) : ℤ) ((x / p : ℕ) : ℤ)
  have hf_eval : f.eval (x : ℤ) = (x : ℤ) - (x : ℤ) ^ p - (p : ℤ) * h.eval (x : ℤ) := by
    simp [f]
  rw [Int.modEq_iff_dvd]
  have hsub_nat : ((x - x % p : ℕ) : ℤ) = (x : ℤ) - ((x % p : ℕ) : ℤ) :=
    Nat.cast_sub (Nat.mod_le x p)
  rw [hf_eval, hsub_nat, Nat.cast_pow]
  have hcomb : ((x : ℤ) - ((x % p : ℕ) : ℤ)) -
      ((x : ℤ) - (x : ℤ) ^ p - (p : ℤ) * h.eval (x : ℤ)) =
      ((x : ℤ) ^ p - ((x % p : ℕ) : ℤ) ^ p) +
      ((p : ℤ) * h.eval (x : ℤ) - ((x % p : ℕ) : ℤ) + ((x % p : ℕ) : ℤ) ^ p) := by
    ring
  rw [hcomb]
  exact dvd_add hpow_dvd hph_dvd

private lemma not_exists_mod_p_pow_ge_three {p n : ℕ} (hp : p.Prime) (hn3 : 3 ≤ n) :
    ¬ ∃ f : Polynomial ℤ, ∀ x : ℕ, x < p ^ n →
      f.eval (x : ℤ) ≡ ((x - x % p ^ (n - 1) : ℕ) : ℤ) [ZMOD ((p ^ n : ℕ) : ℤ)] := by
  rintro ⟨f, hf⟩
  have hp2 : 2 ≤ p := hp.two_le
  have h0_lt : 0 < p ^ n := pow_pos hp.pos n
  have hp_lt_prev : p < p ^ (n - 1) := by
    calc
      p = p ^ 1 := (pow_one p).symm
      _ < p ^ (n - 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hprev_lt : p ^ (n - 1) < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
  have hp_lt : p < p ^ n := hp_lt_prev.trans hprev_lt
  have hpn_dvd_a0 : (p : ℤ) ^ n ∣ f.coeff 0 := by
    have h0 := hf 0 h0_lt
    simp only [Nat.cast_zero, Nat.zero_mod, tsub_zero] at h0
    have hd := Int.modEq_iff_dvd.mp h0.symm
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa [Nat.cast_pow] using hd
  have hp2_dvd_a0 : (p : ℤ) ^ 2 ∣ f.coeff 0 :=
    (pow_dvd_pow (p : ℤ) (by omega : 2 ≤ n)).trans hpn_dvd_a0
  have hp_dvd_a1 : (p : ℤ) ∣ f.coeff 1 := by
    have h1 := hf p hp_lt
    rw [Nat.mod_eq_of_lt hp_lt_prev, Nat.sub_self, Nat.cast_zero] at h1
    have hpn_fp : (p : ℤ) ^ n ∣ f.eval (p : ℤ) := by
      have hd := Int.modEq_iff_dvd.mp h1.symm
      simpa [Nat.cast_pow] using hd
    have hp2_fp : (p : ℤ) ^ 2 ∣ f.eval (p : ℤ) :=
      (pow_dvd_pow (p : ℤ) (by omega : 2 ≤ n)).trans hpn_fp
    have htay := sq_dvd_eval_sub_linear f (p : ℤ)
    have hlin : (p : ℤ) ^ 2 ∣ f.coeff 0 + f.coeff 1 * (p : ℤ) := by
      have heq : f.coeff 0 + f.coeff 1 * (p : ℤ) =
          f.eval (p : ℤ) - (f.eval (p : ℤ) - (f.coeff 0 + f.coeff 1 * (p : ℤ))) := by ring
      rw [heq]
      exact dvd_sub hp2_fp htay
    have hp2_a1p : (p : ℤ) ^ 2 ∣ f.coeff 1 * (p : ℤ) := by
      have heq : f.coeff 1 * (p : ℤ) = (f.coeff 0 + f.coeff 1 * (p : ℤ)) - f.coeff 0 := by ring
      rw [heq]
      exact dvd_sub hlin hp2_dvd_a0
    obtain ⟨k, hk⟩ := hp2_a1p
    refine ⟨k, ?_⟩
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hk' : f.coeff 1 * (p : ℤ) = (p : ℤ) * k * (p : ℤ) := by
      calc
        f.coeff 1 * (p : ℤ) = (p : ℤ) ^ 2 * k := hk
        _ = (p : ℤ) * k * (p : ℤ) := by ring
    exact mul_right_cancel₀ hpz hk'
  have hprev := hf (p ^ (n - 1)) hprev_lt
  rw [Nat.mod_self, Nat.sub_zero] at hprev
  have hpn_dvd_prev_eval : (p : ℤ) ^ n ∣ f.eval ((p ^ (n - 1) : ℕ) : ℤ) := by
    have htay := sq_dvd_eval_sub_linear f ((p ^ (n - 1) : ℕ) : ℤ)
    have hsq : (p : ℤ) ^ n ∣ (((p ^ (n - 1) : ℕ) : ℤ)) ^ 2 := by
      rw [Nat.cast_pow, ← pow_mul]
      exact pow_dvd_pow (p : ℤ) (by omega : n ≤ (n - 1) * 2)
    have hrem : (p : ℤ) ^ n ∣
        f.eval ((p ^ (n - 1) : ℕ) : ℤ) -
          (f.coeff 0 + f.coeff 1 * ((p ^ (n - 1) : ℕ) : ℤ)) :=
      hsq.trans htay
    have ha1_term : (p : ℤ) ^ n ∣ f.coeff 1 * ((p ^ (n - 1) : ℕ) : ℤ) := by
      obtain ⟨k, hk⟩ := hp_dvd_a1
      refine ⟨k, ?_⟩
      rw [hk, Nat.cast_pow]
      have hpow : (p : ℤ) * (p : ℤ) ^ (n - 1) = (p : ℤ) ^ n := by
        rw [← pow_succ']
        congr 1
        omega
      calc
        (p : ℤ) * k * (p : ℤ) ^ (n - 1) = ((p : ℤ) * (p : ℤ) ^ (n - 1)) * k := by ring
        _ = (p : ℤ) ^ n * k := by rw [hpow]
    have hsum : (p : ℤ) ^ n ∣
        (f.eval ((p ^ (n - 1) : ℕ) : ℤ) -
          (f.coeff 0 + f.coeff 1 * ((p ^ (n - 1) : ℕ) : ℤ))) +
        (f.coeff 0 + f.coeff 1 * ((p ^ (n - 1) : ℕ) : ℤ)) :=
      dvd_add hrem (dvd_add hpn_dvd_a0 ha1_term)
    simpa [sub_add_cancel] using hsum
  have hdiff : (p : ℤ) ^ n ∣ ((p ^ (n - 1) : ℕ) : ℤ) - f.eval ((p ^ (n - 1) : ℕ) : ℤ) := by
    simpa [Nat.cast_pow] using Int.modEq_iff_dvd.mp hprev
  have hpn_dvd_prev : (p : ℤ) ^ n ∣ ((p ^ (n - 1) : ℕ) : ℤ) := by
    have heq : ((p ^ (n - 1) : ℕ) : ℤ) =
        (((p ^ (n - 1) : ℕ) : ℤ) - f.eval ((p ^ (n - 1) : ℕ) : ℤ)) +
        f.eval ((p ^ (n - 1) : ℕ) : ℤ) := by ring
    rw [heq]
    exact dvd_add hdiff hpn_dvd_prev_eval
  have hnat_dvd : p ^ n ∣ p ^ (n - 1) := by
    have h1 : ((p ^ n : ℕ) : ℤ) ∣ ((p ^ (n - 1) : ℕ) : ℤ) := by simpa [Nat.cast_pow] using hpn_dvd_prev
    exact Int.ofNat_dvd.mp h1
  exact Nat.not_le_of_gt hprev_lt (Nat.le_of_dvd (pow_pos hp.pos _) hnat_dvd)

private lemma part2 :
    ∀ (p n : ℕ), p.Prime → 1 < n →
      ((∃ f : Polynomial ℤ, ∀ x : ℕ, x < p ^ n →
        f.eval (x : ℤ) ≡ ((x - x % p ^ (n - 1) : ℕ) : ℤ) [ZMOD ((p ^ n : ℕ) : ℤ)]) ↔ n = 2) ∧
      ((∃ g : Polynomial ℤ, ∀ x : ℕ, x < p ^ n →
        g.eval (x : ℤ) ≡ ((x % p ^ (n - 1) : ℕ) : ℤ) [ZMOD ((p ^ n : ℕ) : ℤ)]) ↔ n = 2) := by
  intro p n hp hn
  have hiff_f :
      (∃ f : Polynomial ℤ, ∀ x : ℕ, x < p ^ n →
        f.eval (x : ℤ) ≡ ((x - x % p ^ (n - 1) : ℕ) : ℤ) [ZMOD ((p ^ n : ℕ) : ℤ)]) ↔ n = 2 := by
    constructor
    · intro hex
      by_contra hne
      exact not_exists_mod_p_pow_ge_three hp (by omega) hex
    · rintro rfl
      simpa using exists_mod_p_sq hp
  refine ⟨hiff_f, ?_⟩
  rw [← hiff_f]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨Polynomial.X - g, fun x hx => ?_⟩
    have hgx := hg x hx
    rw [Polynomial.eval_sub, Polynomial.eval_X, Nat.cast_sub (Nat.mod_le x _)]
    exact Int.ModEq.sub rfl hgx
  · rintro ⟨f, hf⟩
    refine ⟨Polynomial.X - f, fun x hx => ?_⟩
    have hfx := hf x hx
    rw [Polynomial.eval_sub, Polynomial.eval_X]
    have hsub : ((x : ℤ) - ((x - x % p ^ (n - 1) : ℕ) : ℤ)) = ((x % p ^ (n - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub (Nat.mod_le x _)]
      ring
    rw [← hsub]
    exact Int.ModEq.sub rfl hfx

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_474009_c2.main :=
  ⟨part1, part2⟩
