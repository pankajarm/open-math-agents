import OMAStatements.S_oeis_a228012_c2
import Mathlib

-- Part (i) is the proof on upstream main, proofs/oeis-a228012.lean, by @broniu155 (PR 224534),
-- copied with its namespaces renamed. Part (ii) is new.

namespace A228012C2.Parent

open OMA.S_oeis_a228012_c2 PowerSeries

-- Peel off a multiple of four before performing the two ceiling divisions.
private theorem value (q r : ℕ) (h : 5 ≤ 4*q+r) :
    a (4*q+r) = 4*q*q + q*(r+2*((r+1)/2)) + (((r+1)/2)*r+1)/2 := by
  unfold a
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [show (4*q+r+1)/2 = 2*q+(r+1)/2 by omega]
  rw [show (2*q+(r+1)/2)*(4*q+r)+1 =
    2*(4*q*q + q*(r+2*((r+1)/2))) + (((r+1)/2)*r+1) by ring,
    Nat.mul_add_div (by decide)]

private theorem period_four (z : ℂ) (hz : z^4 = 1) (q r : ℕ) :
    z^(4*q+r) = z^r := by rw [pow_add, pow_mul, hz, one_pow, one_mul]

private theorem closed (n : ℕ) (hn : 5 ≤ n) : (a n : ℂ) =
    (1 - (-1)^n + Complex.I * (-Complex.I)^n - Complex.I * Complex.I^n +
      n - (-1)^n*n + 2*(n : ℂ)^2) / 8 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 4 ∧ n = 4*q+r :=
    ⟨n/4, n%4, by omega, by omega⟩
  rw [value q r hn, period_four (-1) (by norm_num), period_four Complex.I Complex.I_pow_four,
    period_four (-Complex.I) (by rw [neg_pow, Complex.I_pow_four]; norm_num)]
  interval_cases r <;> push_cast <;> norm_num [pow_succ] <;> ring_nf

private theorem recurrence (m : ℕ) : -(a (m+12) : ℤ) + a (m+11) + a (m+10) - a (m+9) +
    a (m+8) - a (m+7) - a (m+6) + a (m+5) = 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 4 ∧ m = 4*q+r :=
    ⟨m/4, m%4, by omega, by omega⟩
  simp (disch := omega) only [Nat.add_assoc, value]
  interval_cases r <;> norm_num <;> ring

/-- The former edition's statement, with the proof on upstream main. -/
theorem parent_main :
    (∀ n : ℕ, 5 ≤ n → (a n : ℂ) = (1 - (-1) ^ n + Complex.I * (-Complex.I) ^ n -
      Complex.I * Complex.I ^ n + n - (-1) ^ n * n + 2 * (n : ℂ) ^ 2) / 8) ∧
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X + 1) ^ 2 * (X ^ 2 + 1)) =
      X ^ 2 * (X ^ 9 - 2 * X ^ 7 - X ^ 6 + X ^ 5 + X ^ 4 - 3 * X - 1) := by
  refine ⟨closed, ?_⟩
  have den : ((X : ℤ⟦X⟧) - 1)^3 * (X+1)^2 * (X^2+1) =
      C (-1)*X^0+C 1*X^1+C 1*X^2+C (-1)*X^3+C 1*X^4+C (-1)*X^5+C (-1)*X^6+C 1*X^7 := by
    simp only [map_one, map_neg]; ring
  have num : (X^2 * (X^9-2*X^7-X^6+X^5+X^4-3*X-1) : ℤ⟦X⟧) =
      C (-1)*X^2+C (-3)*X^3+C 1*X^6+C 1*X^7+C (-1)*X^8+C (-2)*X^9+C 1*X^11 := by
    simp only [map_one, map_neg, map_ofNat]; ring
  rw [den, num]
  ext n
  simp only [map_add, coeff_C_mul_X_pow]
  simp only [mul_add, map_add, ← mul_assoc, coeff_mul_C, coeff_mul_X_pow', coeff_mk]
  by_cases hn : n < 12
  · interval_cases n <;> norm_num [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m+12 := ⟨n-12, by omega⟩
    have h := recurrence m
    simp
    linarith

end A228012C2.Parent

namespace A228012C2.Rado

open OMA.S_oeis_a228012_c2

theorem mono {n N N' : ℕ} {χ : ℕ → Bool} (h : HasMonoSol n N χ) (hN : N ≤ N') :
    HasMonoSol n N' χ := by
  obtain ⟨x₀, x, h1, h2, h3, h4⟩ := h
  exact ⟨x₀, x, h1, by omega, fun i => ⟨(h3 i).1, by have := (h3 i).2.1; omega, (h3 i).2.2⟩, h4⟩

theorem rado_eq {n V : ℕ} (hV : 1 ≤ V) (hup : ∀ χ, HasMonoSol n V χ)
    (hlow : ∃ χ, ¬ HasMonoSol n (V - 1) χ) : radoNumber n = V := by
  have hmem : V ∈ {N : ℕ | 1 ≤ N ∧ ∀ χ : ℕ → Bool, HasMonoSol n N χ} := ⟨hV, hup⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨V, hmem⟩
  rintro b ⟨hb1, hb⟩
  by_contra hlt
  obtain ⟨χ, hχ⟩ := hlow
  exact hχ (mono (hb χ) (by omega))

theorem symm {n N : ℕ} {χ : ℕ → Bool} (h : HasMonoSol n N (fun x => !χ x)) :
    HasMonoSol n N χ := by
  obtain ⟨x₀, x, h1, h2, h3, h4⟩ := h
  refine ⟨x₀, x, h1, h2, fun i => ⟨(h3 i).1, (h3 i).2.1, ?_⟩, h4⟩
  have := (h3 i).2.2
  simpa using this

/-- Every s in [k, k c] is a sum of k numbers from [1, c]. -/
theorem sumcover (c : ℕ) (hc : 1 ≤ c) : ∀ k s : ℕ, k ≤ s → s ≤ k * c →
    ∃ f : Fin k → ℕ, (∀ i, 1 ≤ f i ∧ f i ≤ c) ∧ ∑ i, f i = s := by
  intro k
  induction k with
  | zero => intro s _ hs; exact ⟨Fin.elim0, fun i => i.elim0, by simp at hs; simp [hs]⟩
  | succ k ih =>
    intro s h1 h2
    have hmul : (k + 1) * c = k * c + c := by ring
    obtain ⟨g, hg, hgs⟩ := ih (s - min c (s - k)) (by omega)
      (by rcases le_total c (s - k) with h | h
          · rw [min_eq_left h]; omega
          · rw [min_eq_right h]
            have : k ≤ k * c := Nat.le_mul_of_pos_right k hc
            omega)
    refine ⟨Fin.cons (min c (s - k)) g, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]; omega
      · simp only [Fin.cons_succ]; exact hg j
    · rw [Fin.sum_cons, hgs]; omega

theorem sum_const' (n v : ℕ) : ∑ _i : Fin n, v = n * v := by simp

theorem sum_ge {n c : ℕ} (x : Fin n → ℕ) (h : ∀ i, c ≤ x i) : n * c ≤ ∑ i, x i := by
  have := Finset.card_nsmul_le_sum Finset.univ x c (fun i _ => h i)
  simpa using this

/-- The two-colouring that shows `radoNumber n > V - 1`. -/
theorem lower (n : ℕ) :
    ¬ HasMonoSol n (((n + 1) / 2 * n + 1) / 2 - 1) (fun x => decide (x < (n + 1) / 2)) := by
  rintro ⟨x₀, x, h1, h2, h3, h4⟩
  set h := (n + 1) / 2 with hh
  by_cases hx : x₀ < h
  · have hall : ∀ i, 1 ≤ x i := fun i => (h3 i).1
    have := sum_ge x hall
    omega
  · have hall : ∀ i, h ≤ x i := by
      intro i
      have := (h3 i).2.2
      simp only [hx, decide_false, decide_eq_false_iff_not, not_lt] at this
      exact this
    have := sum_ge x hall
    have : n * h = h * n := by ring
    omega


theorem of_fun {n V : ℕ} {χ : ℕ → Bool} (x₀ : ℕ) (f : Fin n → ℕ) (h0 : 1 ≤ x₀) (h0' : x₀ ≤ V)
    (hf : ∀ i, 1 ≤ f i ∧ f i ≤ V ∧ χ (f i) = χ x₀) (hs : ∑ i, f i = 2 * x₀) :
    HasMonoSol n V χ := ⟨x₀, f, h0, h0', hf, hs⟩

theorem mk_const {n V : ℕ} {χ : ℕ → Bool} (x₀ v : ℕ) (h0 : 1 ≤ x₀) (h0' : x₀ ≤ V)
    (hv : 1 ≤ v) (hv' : v ≤ V) (hc : χ v = χ x₀) (hs : n * v = 2 * x₀) : HasMonoSol n V χ :=
  of_fun x₀ (fun _ => v) h0 h0' (fun _ => ⟨hv, hv', hc⟩) (by simpa using hs)

theorem mk_cons {k V : ℕ} {χ : ℕ → Bool} (x₀ y : ℕ) (f : Fin k → ℕ) (h0 : 1 ≤ x₀) (h0' : x₀ ≤ V)
    (hy : 1 ≤ y ∧ y ≤ V ∧ χ y = χ x₀) (hf : ∀ i, 1 ≤ f i ∧ f i ≤ V ∧ χ (f i) = χ x₀)
    (hs : y + ∑ i, f i = 2 * x₀) : HasMonoSol (k + 1) V χ := by
  refine of_fun x₀ (Fin.cons y f) h0 h0' (fun i => ?_) (by rw [Fin.sum_cons]; exact hs)
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hy
  · simpa using hf j

theorem two_block (a b u v : ℕ) : ∃ f : Fin (a + b) → ℕ, (∀ i, f i = u ∨ f i = v) ∧
    ∑ i, f i = a * u + b * v := by
  refine ⟨Fin.append (fun _ : Fin a => u) (fun _ : Fin b => v), fun i => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · left; simp
    · right; simp
  · rw [Fin.sum_univ_add]; simp

/-- Schaal and Vestal's upper bound, with 1 coloured `true`. -/
theorem upper_one (n V h : ℕ) (hn : 5 ≤ n) (hh : h = (n + 1) / 2) (hV : V = (h * n + 1) / 2)
    (χ : ℕ → Bool) (h1 : χ 1 = true) : HasMonoSol n V χ := by
  by_contra H
  have hh1 : 2 * h ≤ n + 1 := by omega
  have hh2 : n ≤ 2 * h := by omega
  have hh3 : 3 ≤ h := by omega
  have hP1 : 5 * h ≤ h * n := by nlinarith
  have hP2 : 3 * n ≤ h * n := by nlinarith
  have hP3 : 2 * n + 2 * h ≤ h * n + 1 := by nlinarith
  have hB : (n - 1) * (h - 1) + n + h = h * n + 1 := by
    obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, h = b + 1 := ⟨h - 1, by omega⟩
    rw [hb]; simp only [Nat.add_sub_cancel]; ring
  have hV1 : h * n ≤ 2 * V := by omega
  have hV2 : 2 * V ≤ h * n + 1 := by omega
  cases h2 : χ 2 with
  | false =>
    -- 1 true, 2 false
    have hA : χ n = true := by
      by_contra hc
      exact H (mk_const n 2 (by omega) (by omega) (by omega) (by omega) (by simpa [h2] using hc)
        (by ring))
    have hB' : χ (n + 1) = false := by
      by_contra hc
      simp only [Bool.not_eq_false] at hc
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact H (mk_cons (k + 1) (k + 1 + 1) (fun _ => 1) (by omega) (by omega)
        ⟨by omega, by omega, by rw [hc, hA]⟩ (fun _ => ⟨le_rfl, by omega, by rw [h1, hA]⟩)
        (by simp; ring))
    have hC : χ 3 = true := by
      by_contra hc
      simp only [Bool.not_eq_true] at hc
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + 1 := ⟨n - 2, by omega⟩
      exact H (mk_cons (k + 1 + 1 + 1) 3 (Fin.cons 3 (fun _ : Fin k => 2)) (by omega) (by omega)
        ⟨by omega, by omega, by rw [hc, hB']⟩
        (fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.cons_zero]; exact ⟨by omega, by omega, by rw [hc, hB']⟩
          · simp only [Fin.cons_succ]; exact ⟨by omega, by omega, by rw [h2, hB']⟩)
        (by rw [Fin.sum_cons]; simp; ring))
    have hD : χ 4 = true := by
      by_contra hc
      simp only [Bool.not_eq_true] at hc
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact H (mk_cons (k + 1 + 1) 4 (fun _ => 2) (by omega) (by omega)
        ⟨by omega, by omega, by rw [hc, hB']⟩ (fun _ => ⟨by omega, by omega, by rw [h2, hB']⟩)
        (by simp; ring))
    rcases Nat.even_or_odd n with ⟨b, hb⟩ | ⟨b, hb⟩
    · subst hb
      obtain ⟨f, hf, hs⟩ := two_block b b 1 3
      exact H (of_fun (b + b) f (by omega) (by omega)
        (fun i => by rcases hf i with e | e <;> rw [e] <;> exact ⟨by omega, by omega, by simp [h1, hC, hA]⟩)
        (by rw [hs]; ring))
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      have e : n = (c + 2 + c) + 1 := by omega
      subst e
      obtain ⟨f, hf, hs⟩ := two_block (c + 2) c 1 3
      exact H (mk_cons (c + 2 + c + 1) 4 f (by omega) (by omega) ⟨by omega, by omega, by rw [hD, hA]⟩
        (fun i => by rcases hf i with e | e <;> rw [e] <;> exact ⟨by omega, by omega, by simp [h1, hC, hA]⟩)
        (by rw [hs]; ring))
  | true =>
    by_cases hex : ∃ j, 1 ≤ j ∧ j ≤ h ∧ χ j = false
    · classical
      let m := Nat.find hex
      have hm : 1 ≤ m ∧ m ≤ h ∧ χ m = false := Nat.find_spec hex
      have hmin : ∀ j, 1 ≤ j → j < m → χ j = true := by
        intro j hj1 hj2
        have := Nat.find_min hex hj2
        simp only [not_and, Bool.not_eq_false] at this
        exact this hj1 (by omega)
      have hm3 : 3 ≤ m := by
        by_contra hlt
        interval_cases hmv : m
        · omega
        · rw [h1] at hm; simp at hm
        · rw [h2] at hm; simp at hm
      have hred : ∀ k s, k ≤ s → s ≤ k * (m - 1) → ∃ f : Fin k → ℕ,
          (∀ i, 1 ≤ f i ∧ f i ≤ V ∧ χ (f i) = true) ∧ ∑ i, f i = s := by
        intro k s hk hs
        obtain ⟨f, hf, hfs⟩ := sumcover (m - 1) (by omega) k s hk hs
        exact ⟨f, fun i => ⟨(hf i).1, by have := (hf i).2; omega,
          hmin _ (hf i).1 (by have := (hf i).2; omega)⟩, hfs⟩
      rcases Nat.lt_or_ge m h with hmh | hmh
      · -- 3 ≤ m < h
        have hA2 : 2 * (n - 1) ≤ (n - 1) * (m - 1) := by
          have : 2 ≤ m - 1 := by omega
          nlinarith
        have hnm : n * (m - 1) = (n - 1) * (m - 1) + (m - 1) := by
          obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; ring
        have hF1 : (n - 1) * (m - 1) + (n - 1) + n + h ≤ h * n + 1 := by
          have : (n - 1) * (m - 1) + (n - 1) ≤ (n - 1) * (h - 1) := by
            have : (n - 1) * (m - 1) + (n - 1) = (n - 1) * m := by
              obtain ⟨b, hb⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
              rw [hb]; simp only [Nat.add_sub_cancel]; ring
            rw [this]; exact Nat.mul_le_mul_left _ (by omega)
          omega
        have hC : ∀ x, h ≤ x → x ≤ V → x ≤ (n - 1) * (m - 1) → χ x = false := by
          intro x hx1 hx2 hx3
          by_contra hc
          simp only [Bool.not_eq_false] at hc
          by_cases hx : 2 * x ≤ n * (m - 1)
          · obtain ⟨f, hf, hfs⟩ := hred n (2 * x) (by omega) hx
            exact H (of_fun x f (by omega) hx2 (fun i => ⟨(hf i).1, (hf i).2.1, by rw [(hf i).2.2, hc]⟩) hfs)
          · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
            simp only [Nat.add_sub_cancel] at hx3 hA2 hnm
            obtain ⟨f, hf, hfs⟩ := hred k x (by omega) hx3
            exact H (mk_cons x x f (by omega) hx2 ⟨by omega, hx2, rfl⟩
              (fun i => ⟨(hf i).1, (hf i).2.1, by rw [(hf i).2.2, hc]⟩) (by rw [hfs]; ring))
        have hnm2 : (n - 1) * m = (n - 1) * (m - 1) + (n - 1) := by
          obtain ⟨b, hb⟩ : ∃ b, m = b + 1 := ⟨m - 1, by omega⟩
          rw [hb]; simp only [Nat.add_sub_cancel]; ring
        obtain ⟨y, hy1, hy2, hyp⟩ : ∃ y, h ≤ y ∧ y ≤ h + 1 ∧ ((n - 1) * m + y) % 2 = 0 :=
          if hp : ((n - 1) * m + h) % 2 = 0 then ⟨h, le_rfl, by omega, hp⟩
          else ⟨h + 1, by omega, le_rfl, by omega⟩
        have hyc := hC y hy1 (by omega) (by omega)
        have hxc := hC (((n - 1) * m + y) / 2) (by omega) (by omega) (by omega)
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at hnm2 hyp hxc hF1
        exact H (mk_cons (((k) * m + y) / 2) y (fun _ => m) (by omega) (by omega)
          ⟨by omega, by omega, by rw [hyc, hxc]⟩
          (fun _ => ⟨by omega, by omega, by rw [hm.2.2, hxc]⟩) (by simp; omega))
      · -- m = h
        have hmh' : m = h := by omega
        have hred2 : ∀ x, x ≤ 2 → 1 ≤ x → χ x = true := by
          intro x hx1 hx2
          interval_cases x
          · exact h1
          · exact h2
        have hE : χ (h + 1) = false := by
          by_contra hc
          simp only [Bool.not_eq_false] at hc
          obtain ⟨f, hf, hfs⟩ := sumcover 2 (by omega) n (2 * (h + 1)) (by omega) (by omega)
          exact H (of_fun (h + 1) f (by omega) (by omega)
            (fun i => ⟨(hf i).1, by have := (hf i).2; omega,
              by rw [hred2 _ (hf i).2 (hf i).1, hc]⟩) hfs)
        have hhf : χ h = false := by rw [← hmh']; exact hm.2.2
        cases hVc : χ V with
        | false =>
          rcases Nat.even_or_odd (h * n) with ⟨b, hb⟩ | ⟨b, hb⟩
          · exact H (mk_const V h (by omega) le_rfl (by omega) (by omega) (by rw [hhf, hVc])
              (by rw [mul_comm]; omega))
          · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
            exact H (mk_cons V (h + 1) (fun _ => h) (by omega) le_rfl
              ⟨by omega, by omega, by rw [hE, hVc]⟩ (fun _ => ⟨by omega, by omega, by rw [hhf, hVc]⟩)
              (by simp; have : h * (k + 1) = k * h + h := by ring
                  omega))
        | true =>
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel] at hB
          obtain ⟨f, hf, hfs⟩ := hred k V (by omega) (by rw [hmh']; omega)
          exact H (mk_cons V V f (by omega) le_rfl ⟨by omega, le_rfl, rfl⟩
            (fun i => ⟨(hf i).1, (hf i).2.1, by rw [(hf i).2.2, hVc]⟩) (by rw [hfs]; ring))
    · push Not at hex
      have hall : ∀ x, x ≤ 2 → 1 ≤ x → χ x = true := by
        intro x hx1 hx2
        interval_cases x
        · exact h1
        · exact h2
      have hht : χ h = true := by
        have := hex h (by omega) le_rfl
        simpa using this
      obtain ⟨f, hf, hfs⟩ := sumcover 2 (by omega) n (2 * h) (by omega) (by omega)
      exact H (of_fun h f (by omega) (by omega)
        (fun i => ⟨(hf i).1, by have := (hf i).2; omega, by rw [hall _ (hf i).2 (hf i).1, hht]⟩) hfs)

theorem upper (n : ℕ) (hn : 5 ≤ n) (χ : ℕ → Bool) :
    HasMonoSol n (((n + 1) / 2 * n + 1) / 2) χ := by
  cases h1 : χ 1 with
  | true => exact upper_one n _ _ hn rfl rfl χ h1
  | false =>
    apply symm
    exact upper_one n _ _ hn rfl rfl _ (by simp [h1])

theorem rado_big (n : ℕ) (hn : 5 ≤ n) : radoNumber n = ((n + 1) / 2 * n + 1) / 2 := by
  apply rado_eq _ (upper n hn) ⟨_, lower n⟩
  have : 3 * 5 ≤ (n + 1) / 2 * n := Nat.mul_le_mul (by omega) hn
  omega

theorem rado_two : radoNumber 2 = 1 := by
  apply rado_eq le_rfl
  · intro χ
    exact mk_const 1 1 le_rfl le_rfl le_rfl le_rfl rfl rfl
  · exact ⟨fun _ => true, by rintro ⟨x₀, x, h0, h0', _⟩; omega⟩

theorem rado_three : radoNumber 3 = 4 := by
  apply rado_eq (by norm_num)
  · intro χ
    cases h1 : χ 1 <;> cases h2 : χ 2 <;> cases h3 : χ 3 <;> cases h4 : χ 4 <;>
    first
    | (refine of_fun 2 ![1, 1, 2] (by norm_num) (by norm_num) ?_ (by simp [Fin.sum_univ_three])
       intro i; fin_cases i <;> simp [h1, h2, h3, h4] <;> done)
    | (refine of_fun 3 ![1, 1, 4] (by norm_num) (by norm_num) ?_ (by simp [Fin.sum_univ_three])
       intro i; fin_cases i <;> simp [h1, h2, h3, h4] <;> done)
    | (refine of_fun 3 ![2, 2, 2] (by norm_num) (by norm_num) ?_ (by simp [Fin.sum_univ_three])
       intro i; fin_cases i <;> simp [h1, h2, h3, h4] <;> done)
    | (refine of_fun 4 ![2, 2, 4] (by norm_num) (by norm_num) ?_ (by simp [Fin.sum_univ_three])
       intro i; fin_cases i <;> simp [h1, h2, h3, h4] <;> done)
  · refine ⟨fun x => decide (x = 2), ?_⟩
    rintro ⟨x₀, x, h0, h0', hx, hs⟩
    rw [Fin.sum_univ_three] at hs
    have a := hx 0
    have b := hx 1
    have c := hx 2
    simp only [decide_eq_decide] at a b c
    norm_num at h0'
    interval_cases x₀ <;> simp at a b c <;> omega

theorem rado_four : radoNumber 4 = 5 := by
  apply rado_eq (by norm_num)
  · intro χ
    cases h1 : χ 1 <;> cases h2 : χ 2 <;> cases h3 : χ 3 <;> cases h4 : χ 4 <;> cases h5 : χ 5 <;>
    first
    | (refine of_fun 2 ![1, 1, 1, 1] (by norm_num) (by norm_num) ?_ (by simp [Fin.sum_univ_four])
       intro i; fin_cases i <;> simp [h1, h2, h3, h4, h5] <;> done)
    | (refine of_fun 3 ![1, 1, 1, 3] (by norm_num) (by norm_num) ?_ (by simp [Fin.sum_univ_four])
       intro i; fin_cases i <;> simp [h1, h2, h3, h4, h5] <;> done)
    | (refine of_fun 4 ![1, 1, 1, 5] (by norm_num) (by norm_num) ?_ (by simp [Fin.sum_univ_four])
       intro i; fin_cases i <;> simp [h1, h2, h3, h4, h5] <;> done)
    | (refine of_fun 4 ![2, 2, 2, 2] (by norm_num) (by norm_num) ?_ (by simp [Fin.sum_univ_four])
       intro i; fin_cases i <;> simp [h1, h2, h3, h4, h5] <;> done)
    | (refine of_fun 5 ![2, 2, 3, 3] (by norm_num) (by norm_num) ?_ (by simp [Fin.sum_univ_four])
       intro i; fin_cases i <;> simp [h1, h2, h3, h4, h5] <;> done)
  · refine ⟨fun x => decide (x = 2 ∨ x = 3), ?_⟩
    rintro ⟨x₀, x, h0, h0', hx, hs⟩
    rw [Fin.sum_univ_four] at hs
    have a := hx 0
    have b := hx 1
    have c := hx 2
    have d := hx 3
    simp only [decide_eq_decide] at a b c d
    norm_num at h0'
    interval_cases x₀ <;> simp at a b c d <;> omega

end A228012C2.Rado

open OMA.S_oeis_a228012_c2 A228012C2.Rado in
theorem OMA.solution : type_of% @OMA.S_oeis_a228012_c2.main := by
  have hra : ∀ n, rado n = a n := by
    intro n
    unfold rado
    by_cases h2 : n < 2
    · rw [if_pos h2]; unfold a; rw [if_pos h2]
    · rw [if_neg h2]
      by_cases h5 : 5 ≤ n
      · rw [rado_big n h5]; unfold a; rw [if_neg h2, if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
      · interval_cases n
        · rw [rado_two]; rfl
        · rw [rado_three]; rfl
        · rw [rado_four]; rfl
  refine ⟨A228012C2.Parent.parent_main, hra, ?_⟩
  simp only [hra]
  exact A228012C2.Parent.parent_main
