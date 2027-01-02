import OMAStatements.S_oeis_a213648_c2
import Mathlib

/-! Proof of DuPre conjecture a(n) = A001177(n) - 1 for A213648 (Euclid-reversal of the continued fraction plus Cassini). -/

namespace OMA.P213648c2
open OMA.S_oeis_a213648_c2

structure M2 where
  p : ℕ
  p' : ℕ
  q : ℕ
  q' : ℕ

def mat : List ℕ → M2
  | [] => ⟨1, 0, 0, 1⟩
  | t :: l => ⟨t * (mat l).p + (mat l).q, t * (mat l).p' + (mat l).q', (mat l).p, (mat l).p'⟩

theorem cfList_succ (a b : ℕ) (hb : b ≠ 0) : cfList a b = (a / b) :: cfList b (a % b) := by
  rw [cfList]; simp [hb]

theorem cfList_zero (a : ℕ) : cfList a 0 = [] := by
  rw [cfList]; simp

theorem mat_cf : ∀ b a : ℕ, 0 < b → Nat.Coprime a b → (mat (cfList a b)).p = a ∧ (mat (cfList a b)).q = b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hc
    rw [cfList_succ a b hb.ne']
    by_cases hr : a % b = 0
    · have hdv : b ∣ a := Nat.dvd_of_mod_eq_zero hr
      have hb1 : b = 1 := Nat.Coprime.eq_one_of_dvd hc.symm hdv
      subst hb1
      simp [hr, cfList_zero, mat]
    · have hr' : 0 < a % b := Nat.pos_of_ne_zero hr
      have hc' : Nat.Coprime b (a % b) := by
        rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]; exact hc.symm
      obtain ⟨h1, h2⟩ := ih (a % b) (Nat.mod_lt _ hb) b hr' hc'
      simp only [mat, h1, h2, and_true]
      rw [mul_comm]; exact Nat.div_add_mod a b

theorem mat_concat (t : ℕ) : ∀ l : List ℕ, mat (l ++ [t]) =
    ⟨t * (mat l).p + (mat l).p', (mat l).p, t * (mat l).q + (mat l).q', (mat l).q⟩
  | [] => by simp [mat]
  | s :: l => by
    have ih := mat_concat t l
    simp only [List.cons_append, mat, ih, M2.mk.injEq, and_true]
    ring

theorem mat_det : ∀ l : List ℕ, ((mat l).p * (mat l).q' : ℤ) - (mat l).p' * (mat l).q = 1 ∨
    ((mat l).p * (mat l).q' : ℤ) - (mat l).p' * (mat l).q = -1
  | [] => by simp [mat]
  | s :: l => by
    have ih := mat_det l
    simp only [mat]; push_cast
    rcases ih with h | h
    · right; linear_combination -h
    · left; linear_combination -h

theorem mat_inv : ∀ l : List ℕ, (∀ t ∈ l, 1 ≤ t) → (mat l).p' ≤ (mat l).p ∧
    (mat l).p' + (mat l).q' ≤ (mat l).p + (mat l).q ∧ 1 ≤ (mat l).p
  | [] => by simp [mat]
  | s :: l => by
    intro h
    obtain ⟨h1, h2, h3⟩ := mat_inv l (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have hs : 1 ≤ s := h s List.mem_cons_self
    simp only [mat]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem cf_pos : ∀ b a : ℕ, 0 < b → b ≤ a → ∀ t ∈ cfList a b, 1 ≤ t := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hba t ht
    rw [cfList_succ a b hb.ne'] at ht
    rcases List.mem_cons.1 ht with h | h
    · subst h; exact (Nat.one_le_div_iff hb).2 hba
    · by_cases hr : a % b = 0
      · rw [hr, cfList_zero] at h; simp at h
      · exact ih (a % b) (Nat.mod_lt _ hb) b (Nat.pos_of_ne_zero hr) (Nat.mod_lt _ hb).le t h

theorem cf_last : ∀ b a : ℕ, 0 < b → b < a → ∀ t ∈ (cfList a b).getLast?, 2 ≤ t := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hba t ht
    rw [cfList_succ a b hb.ne'] at ht
    by_cases hr : a % b = 0
    · rw [hr, cfList_zero] at ht
      simp at ht; subst ht
      obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hr
      rw [Nat.mul_div_cancel_left _ hb]
      by_contra hk; push Not at hk
      interval_cases k <;> simp_all
    · have hne : cfList b (a % b) ≠ [] := by
        rw [cfList_succ b _ hr]; simp
      rw [List.getLast?_cons, List.getLast?_eq_some_getLast hne] at ht
      simp at ht
      apply ih (a % b) (Nat.mod_lt _ hb) b (Nat.pos_of_ne_zero hr) (Nat.mod_lt _ hb)
      rw [List.getLast?_eq_some_getLast hne]; simp [ht]

end OMA.P213648c2

namespace OMA.P213648c2
open OMA.S_oeis_a213648_c2

theorem cf_main (A B : ℕ) (hc : Nat.Coprime A B) (hB : 2 ≤ B) (hAB : 2 * B ≤ A) :
    ∃ x : ℕ, 0 < x ∧ x < A ∧ ((A : ℤ) ∣ (x : ℤ) * B - 1 ∨ (A : ℤ) ∣ (x : ℤ) * B + 1) ∧
      (cfList A B).head? = some (A / B) ∧ (cfList A B).getLast? = some (A / x) ∧ 2 ≤ A / x := by
  have hB0 : B ≠ 0 := by omega
  have hc1 : cfList A B = (A / B) :: cfList B (A % B) := cfList_succ A B hB0
  have hr : A % B ≠ 0 := by
    intro h
    have := Nat.Coprime.eq_one_of_dvd hc.symm (Nat.dvd_of_mod_eq_zero h)
    omega
  have hd : cfList B (A % B) ≠ [] := by rw [cfList_succ B _ hr]; simp
  have hne : cfList A B ≠ [] := by rw [hc1]; simp
  set c := cfList A B with hcdef
  set l := c.dropLast with hl
  set t := c.getLast hne with ht
  have hct : c = l ++ [t] := (List.dropLast_append_getLast hne).symm
  have hl1 : l = (A / B) :: (cfList B (A % B)).dropLast := by
    rw [hl, hc1, List.dropLast_cons_of_ne_nil hd]
  set l1 := (cfList B (A % B)).dropLast
  have hmc := mat_cf B A (by omega) hc
  rw [← hcdef, hct, mat_concat] at hmc
  simp only at hmc
  obtain ⟨hA, hBq⟩ := hmc
  have hdet := mat_det c
  rw [hct, mat_concat] at hdet
  simp only at hdet
  have hpos : ∀ s ∈ c, 1 ≤ s := cf_pos B A (by omega) (by omega)
  have hinv := mat_inv l (fun s hs => hpos s (List.mem_of_mem_dropLast hs))
  have hinv1 := mat_inv l1 (fun s hs => hpos s (by
    rw [hc1]; exact List.mem_cons_of_mem _ (List.mem_of_mem_dropLast hs)))
  have hP2 : 2 ≤ (mat l).p := by
    have h2 : 2 ≤ A / B := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    rw [hl1]; simp only [mat]; nlinarith [hinv1.2.2]
  set P := (mat l).p
  set P' := (mat l).p'
  set Q := (mat l).q
  set Q' := (mat l).q'
  have hPP : P' < P := by
    rcases Nat.lt_or_ge P' P with h | h
    · exact h
    · exfalso
      have he : P' = P := le_antisymm hinv.1 h
      rw [he] at hA
      have hdv : (P : ℤ) ∣ 1 := by
        rw [he] at hdet; push_cast at hdet
        rcases hdet with h1 | h1
        · exact ⟨Q - Q', by linear_combination -h1⟩
        · exact ⟨Q' - Q, by linear_combination h1⟩
      have := Int.eq_one_of_dvd_one (by positivity) hdv
      omega
  have hlast : (cfList A B).getLast? = some t := by
    rw [← hcdef, hct]; simp
  have ht2 : 2 ≤ t := cf_last B A (by omega) (by omega) t (by rw [hlast]; rfl)
  have hdivt : A / P = t := by
    apply Nat.div_eq_of_lt_le
    · rw [← hA]; nlinarith
    · rw [← hA]; nlinarith
  refine ⟨P, by omega, by rw [← hA]; nlinarith, ?_, by rw [hc1]; rfl, by rw [hdivt]; exact hlast,
    by rw [hdivt]; exact ht2⟩
  rw [hA, hBq] at hdet
  rcases hdet with h1 | h1
  · right; exact ⟨Q, by linear_combination -h1⟩
  · left; exact ⟨Q, by linear_combination -h1⟩

end OMA.P213648c2

namespace OMA.P213648c2
open OMA.S_oeis_a213648_c2

theorem cfValue_cons (a : ℕ) (l : List ℕ) (hl : l ≠ []) : cfValue (a :: l) = a + 1 / cfValue l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rfl

theorem val_ones (n : ℕ) (hn : 1 ≤ n) : ∀ k : ℕ, cfValue (List.replicate (k + 1) 1 ++ [n]) =
    ((n * Nat.fib (k + 2) + Nat.fib (k + 1) : ℕ) : ℚ) / ((n * Nat.fib (k + 1) + Nat.fib k : ℕ) : ℚ)
  | 0 => by
    simp [cfValue]
    have : (n : ℚ) ≠ 0 := by positivity
    field_simp
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, cfValue_cons _ _ (by simp), val_ones n hn k]
    have h1 : (0 : ℚ) < ((n * Nat.fib (k + 2) + Nat.fib (k + 1) : ℕ) : ℚ) := by
      have : 0 < Nat.fib (k + 2) := Nat.fib_pos.2 (by omega)
      positivity
    have h2 : (0 : ℚ) < ((n * Nat.fib (k + 1) + Nat.fib k : ℕ) : ℚ) := by
      have : 0 < Nat.fib (k + 1) := Nat.fib_pos.2 (by omega)
      positivity
    rw [Nat.fib_add_two (n := k + 1), Nat.fib_add_two (n := k)] at *
    field_simp
    push_cast
    ring

theorem cassini : ∀ j : ℕ, (Nat.fib j : ℤ) * Nat.fib (j + 2) - (Nat.fib (j + 1) : ℤ) ^ 2 = (-1) ^ (j + 1)
  | 0 => by simp
  | j + 1 => by
    have ih := cassini j
    rw [Nat.fib_add_two (n := j + 1), Nat.fib_add_two (n := j)] at *
    push_cast at *
    have h : (-1 : ℤ) ^ (j + 1 + 1) = -(-1) ^ (j + 1) := by ring
    rw [h, ← ih]; ring

theorem value_eq (n j : ℕ) (hn : 1 ≤ n) :
    (n : ℚ) * cfValue ([n] ++ List.replicate (j + 1) 1 ++ [n]) =
      ((n * (n * (n * Nat.fib (j + 2) + Nat.fib (j + 1)) + (n * Nat.fib (j + 1) + Nat.fib j)) : ℕ) : ℚ) /
      ((n * Nat.fib (j + 2) + Nat.fib (j + 1) : ℕ) : ℚ) := by
  rw [List.singleton_append, List.cons_append, cfValue_cons _ _ (by simp), val_ones n hn j]
  have h1 : (0 : ℚ) < ((n * Nat.fib (j + 2) + Nat.fib (j + 1) : ℕ) : ℚ) := by
    have : 0 < Nat.fib (j + 2) := Nat.fib_pos.2 (by omega)
    positivity
  have h2 : (0 : ℚ) < ((n * Nat.fib (j + 1) + Nat.fib j : ℕ) : ℚ) := by
    have : 0 < Nat.fib (j + 1) := Nat.fib_pos.2 (by omega)
    positivity
  field_simp
  push_cast
  ring

end OMA.P213648c2

namespace OMA.P213648c2
open OMA.S_oeis_a213648_c2

theorem cond_iff_aux (n j P Q A B g : ℕ)
    (hval : (n : ℚ) * cfValue ([n] ++ List.replicate (j + 1) 1 ++ [n]) = ((n * P : ℕ) : ℚ) / ((Q : ℕ) : ℚ))
    (hA : A * g = n * P) (hB : B * g = Q) (hg : 1 ≤ g) (hB0 : 0 < B) (hcop : Nat.Coprime A B) :
    S_oeis_a213648_c2.cond n (j + 1) ↔ (cfList A B).head? = (cfList A B).getLast? := by
  have hx : (n : ℚ) * cfValue ([n] ++ List.replicate (j + 1) 1 ++ [n]) = ((A : ℤ) : ℚ) / ((B : ℤ) : ℚ) := by
    rw [hval, ← hA, ← hB]
    have : (g : ℚ) ≠ 0 := by have : (0 : ℚ) < g := by exact_mod_cast hg
                             exact this.ne'
    have : (B : ℚ) ≠ 0 := by have : (0 : ℚ) < B := by exact_mod_cast hB0
                             exact this.ne'
    push_cast
    field_simp
  have hc' : Nat.Coprime (A : ℤ).natAbs (B : ℤ).natAbs := by simpa using hcop
  have hnum := Rat.num_div_eq_of_coprime (a := (A : ℤ)) (b := (B : ℤ)) (by exact_mod_cast hB0) hc'
  have hden := Rat.den_div_eq_of_coprime (a := (A : ℤ)) (b := (B : ℤ)) (by exact_mod_cast hB0) hc'
  have hden' : (((A : ℤ) : ℚ) / ((B : ℤ) : ℚ)).den = B := by exact_mod_cast hden
  dsimp only [S_oeis_a213648_c2.cond]
  rw [hx, hnum, hden', Int.toNat_natCast]

theorem setup (n j : ℕ) (hn : 2 ≤ n) : ∃ F G H Q R P g A B : ℕ,
    F = Nat.fib (j + 2) ∧ F = G + H ∧ 1 ≤ G ∧ H ≤ G ∧ Nat.Coprime F G ∧
    Q = n * F + G ∧ R = n * G + H ∧ P = n * Q + R ∧
    (∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (P : ℤ) * F - (Q : ℤ) ^ 2 = s) ∧
    g ∣ n ∧ 1 ≤ g ∧ A * g = n * P ∧ B * g = Q ∧ Nat.Coprime A B ∧
    (S_oeis_a213648_c2.cond n (j + 1) ↔ (cfList A B).head? = (cfList A B).getLast?) := by
  have hF : Nat.fib (j + 2) = Nat.fib (j + 1) + Nat.fib j := Nat.fib_add_two.trans (add_comm _ _)
  have hG1 : 1 ≤ Nat.fib (j + 1) := Nat.fib_pos.2 (by omega)
  have hHG : Nat.fib j ≤ Nat.fib (j + 1) := Nat.fib_mono (by omega)
  have hcop : Nat.Coprime (Nat.fib (j + 2)) (Nat.fib (j + 1)) := (Nat.fib_coprime_fib_succ (j + 1)).symm
  have hcasF := cassini j
  set F := Nat.fib (j + 2)
  set G := Nat.fib (j + 1)
  set H := Nat.fib j
  set Q := n * F + G with hQ
  set R := n * G + H with hR
  set P := n * Q + R with hP
  have hcas : (P : ℤ) * F - (Q : ℤ) ^ 2 = (-1) ^ (j + 1) := by
    rw [hP, hQ, hR]; push_cast; linear_combination hcasF
  have hs : ((-1 : ℤ) ^ (j + 1) = 1 ∨ (-1 : ℤ) ^ (j + 1) = -1) := by
    rcases neg_one_pow_eq_or ℤ (j + 1) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hPQ : Nat.Coprime P Q := by
    rw [← Nat.isCoprime_iff_coprime]
    rcases hs with h | h
    · exact ⟨F, -Q, by linear_combination hcas + h⟩
    · exact ⟨-F, Q, by linear_combination -hcas - h⟩
  set g := Nat.gcd n Q with hg
  have hgnP : Nat.gcd (n * P) Q = g := Nat.Coprime.gcd_mul_right_cancel n hPQ
  have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (by
    rw [hg]; intro h; rw [Nat.gcd_eq_zero_iff] at h; omega)
  refine ⟨F, G, H, Q, R, P, g, n * P / g, Q / g, rfl, hF, hG1, hHG, hcop, rfl, rfl, rfl,
    ⟨_, hs, hcas⟩, Nat.gcd_dvd_left _ _, hg1, ?_, ?_, ?_, ?_⟩
  · exact Nat.div_mul_cancel (hgnP ▸ Nat.gcd_dvd_left _ _)
  · exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  · have := Nat.coprime_div_gcd_div_gcd (m := n * P) (n := Q) (by omega)
    rwa [hgnP] at this
  · have hval : (n : ℚ) * cfValue ([n] ++ List.replicate (j + 1) 1 ++ [n]) =
        ((n * P : ℕ) : ℚ) / ((Q : ℕ) : ℚ) := value_eq n j (by omega)
    have hQg : g ∣ Q := Nat.gcd_dvd_right _ _
    have hgQ : g ≤ n := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    have hB0 : 0 < Q / g := Nat.div_pos (by rw [hQ]; nlinarith [Nat.fib_pos.2 (show 0 < j + 2 by omega)]) (by omega)
    exact cond_iff_aux n j P Q _ _ g hval (Nat.div_mul_cancel (hgnP ▸ Nat.gcd_dvd_left _ _))
      (Nat.div_mul_cancel hQg) hg1 hB0 (by
        have := Nat.coprime_div_gcd_div_gcd (m := n * P) (n := Q) (by omega)
        rwa [hgnP] at this)

end OMA.P213648c2

namespace OMA.P213648c2

theorem dvd_pm (M x Q e s c : ℤ) (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    (h1 : M ∣ x * Q - e * c) (h2 : M ∣ Q ^ 2 + s) : M ∣ x - c * Q ∨ M ∣ x + c * Q := by
  have h3 := (h2.mul_left (s * x)).sub (h1.mul_left (s * Q))
  rcases hs with rfl | rfl <;> rcases he with rfl | rfl
  · right; have : 1 * x * (Q ^ 2 + 1) - 1 * Q * (x * Q - 1 * c) = x + c * Q := by ring
    rwa [this] at h3
  · left; have : 1 * x * (Q ^ 2 + 1) - 1 * Q * (x * Q - -1 * c) = x - c * Q := by ring
    rwa [this] at h3
  · left; have : -1 * x * (Q ^ 2 + -1) - -1 * Q * (x * Q - 1 * c) = x - c * Q := by ring
    rwa [this] at h3
  · right; have : -1 * x * (Q ^ 2 + -1) - -1 * Q * (x * Q - -1 * c) = x + c * Q := by ring
    rwa [this] at h3


theorem eq_one_of_window (M y : ℤ) (c : ℤ) (hc : y = M * c) (h0 : 0 < y) (h2 : y < M * 2) : c = 1 := by
  have hM : 0 < M := by nlinarith
  have hc0 : 0 < c := by
    by_contra hh; push Not at hh
    nlinarith
  have : c < 2 := by
    by_contra hh; push Not at hh
    nlinarith
  omega

theorem bwd_aux (A Q x : ℕ) (e s : ℤ) (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    (hA2 : (A : ℤ) ∣ (Q : ℤ) ^ 2 + s) (hdv : (A : ℤ) ∣ (x : ℤ) * Q - e * 1) (hx0 : 0 < x)
    (hxA : x < A) (hQ5 : 5 * Q ≤ A) (hQ : 1 ≤ Q) (hlast2 : 2 ≤ A / x) : x = Q := by
  rcases dvd_pm A x Q e s 1 hs he hdv hA2 with h | h
  · have h0 : (x : ℤ) - 1 * Q = 0 := Int.eq_zero_of_abs_lt_dvd h (by
      rw [abs_lt]; constructor <;> push_cast <;> omega)
    omega
  · exfalso
    obtain ⟨c, hc⟩ := h
    have hc1 := eq_one_of_window A _ c hc (by push_cast; omega) (by push_cast; omega)
    rw [hc1] at hc
    have hxA' : x + Q = A := by omega
    have : A / x = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega

theorem fwd_far (n g Q R G H F h x : ℕ) (hn : 2 ≤ n) (hg1 : 1 ≤ g) (hgle : g ≤ n)
    (hF : F = G + H) (hFG : F ≤ 2 * G) (hG1 : 1 ≤ G) (hQ : Q = n * F + G) (hR : R = n * G + H)
    (hhn : n * n + 1 ≤ h) (hxP' : x + g * Q = n * Q + R) (hlt : h * x * g < (h + 1) * Q) : False := by
  have hQ3 : Q ≤ 3 * R := by rw [hQ, hR]; nlinarith
  rcases Nat.lt_or_ge g n with hgn | hgn
  · have hxQR : Q + R ≤ x := by
      have : (g + 1) * Q ≤ n * Q := Nat.mul_le_mul_right Q hgn
      nlinarith
    have b1 : h * (Q + R) ≤ h * x := Nat.mul_le_mul_left h hxQR
    have b2 : h * x ≤ h * x * g := Nat.le_mul_of_pos_right _ (by omega)
    have b3 : 5 * R ≤ h * R := Nat.mul_le_mul_right R (by nlinarith)
    nlinarith
  · have hgn' : g = n := le_antisymm hgle hgn
    subst hgn'
    have hxR : x = R := by omega
    subst hxR
    have c1 : (h : ℤ) * (x * g) - h * Q - Q = h * (G * (g * g - g - 1)) - Q := by
      rw [hR, hQ, hF]; push_cast; ring
    have c2 : (1 : ℤ) ≤ g * g - g - 1 := by nlinarith
    have c3 : (h : ℤ) * G ≤ h * (G * (g * g - g - 1)) := by
      have : (G : ℤ) ≤ G * (g * g - g - 1) := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have c4 : ((g * g + 1 : ℕ) : ℤ) * G ≤ h * G := by
      exact_mod_cast Nat.mul_le_mul_right G hhn
    have c5 : (Q : ℤ) ≤ (2 * g + 1) * G := by
      rw [hQ]; push_cast; have : (F : ℤ) ≤ 2 * G := by exact_mod_cast hFG
      nlinarith
    have c6 : ((2 * g + 1 : ℕ) : ℤ) * G ≤ ((g * g + 1 : ℕ) : ℤ) * G := by
      exact_mod_cast Nat.mul_le_mul_right G (by nlinarith)
    have : ((h * x * g : ℕ) : ℤ) < (((h + 1) * Q : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at this c4 c6
    nlinarith

theorem fwd_g1 (n P Q F : ℕ) (s e : ℤ) (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1)
    (hcas : (P : ℤ) * F - (Q : ℤ) ^ 2 = s) (hP6 : 6 ≤ P)
    (hdv : (n : ℤ) * P ∣ Q * Q - e) : n ∣ F := by
  have hQ2 : (P : ℤ) ∣ (Q : ℤ) ^ 2 + s := ⟨F, by linear_combination -hcas⟩
  rcases hs with rfl | rfl <;> rcases he with rfl | rfl
  · exfalso
    have : (P : ℤ) ∣ 2 := by
      have h3 := (dvd_trans (Dvd.intro_left _ rfl) hdv).sub hQ2
      have : ((Q : ℤ) * Q - 1) - (Q ^ 2 + 1) = -2 := by ring
      rw [this] at h3; exact (dvd_neg).1 h3
    have := Int.le_of_dvd (by norm_num) this
    omega
  · have : (n : ℤ) * P ∣ F * P := by
      have : ((Q : ℤ) * Q - -1) = F * P := by linear_combination -hcas
      rwa [this] at hdv
    rw [mul_dvd_mul_iff_right (show (P : ℤ) ≠ 0 by positivity)] at this
    exact_mod_cast this
  · have : (n : ℤ) * P ∣ F * P := by
      have : ((Q : ℤ) * Q - 1) = F * P := by linear_combination -hcas
      rwa [this] at hdv
    rw [mul_dvd_mul_iff_right (show (P : ℤ) ≠ 0 by positivity)] at this
    exact_mod_cast this
  · exfalso
    have : (P : ℤ) ∣ 2 := by
      have h3 := (dvd_trans (Dvd.intro_left _ rfl) hdv).sub hQ2
      have : ((Q : ℤ) * Q - -1) - (Q ^ 2 + -1) = 2 := by ring
      rwa [this] at h3
    have := Int.le_of_dvd (by norm_num) this
    omega

end OMA.P213648c2

namespace OMA.P213648c2
open OMA.S_oeis_a213648_c2

theorem fwd (n F G H Q R P g A B n' x h : ℕ) (s e : ℤ) (hn : 2 ≤ n) (hF : F = G + H) (hG1 : 1 ≤ G)
    (hQ : Q = n * F + G) (hR : R = n * G + H) (hP : P = n * Q + R) (hs : s = 1 ∨ s = -1)
    (hcas : (P : ℤ) * F - (Q : ℤ) ^ 2 = s) (hg1 : 1 ≤ g) (hgle : g ≤ n) (hA : A * g = n * P)
    (hB : B * g = Q) (hn' : n = g * n') (hA' : A = n' * P) (hP6 : 6 ≤ P) (hFG : F ≤ 2 * G)
    (hR1 : 1 ≤ R) (hx0 : 0 < x) (he : e = 1 ∨ e = -1) (hdv : (A : ℤ) ∣ (x : ℤ) * B - e)
    (hhB' : A < (h + 1) * B) (hhn : n * n + 1 ≤ h) (hxl : h * x ≤ A)
    (hQ2 : (P : ℤ) ∣ (Q : ℤ) ^ 2 + s) : n ∣ F := by
  have hn'n : n' ≤ n := by rw [hn']; exact Nat.le_mul_of_pos_left n' (by omega)
  have hxP : x < P := by
    have e1 : (n + 1) * x ≤ h * x := Nat.mul_le_mul_right x (by nlinarith)
    have e2 : n' * P ≤ n * P := Nat.mul_le_mul_right P hn'n
    have e3 : (n + 1) * x ≤ n * P := by omega
    by_contra hh; push Not at hh
    have : (n + 1) * P ≤ (n + 1) * x := Nat.mul_le_mul_left _ hh
    have : (n + 1) * P = n * P + P := by ring
    omega
  have hgQP : g * Q < P := by
    have := Nat.mul_le_mul_right Q hgle
    omega
  have hPA : (P : ℤ) ∣ A := ⟨n', by rw [hA']; push_cast; ring⟩
  have h1 : (P : ℤ) ∣ (x : ℤ) * Q - e * g := by
    have := (dvd_trans hPA hdv).mul_left (g : ℤ)
    rw [← hB]; push_cast
    have h' : (g : ℤ) * (x * B - e) = x * (B * g) - e * g := by ring
    rwa [h'] at this
  rcases dvd_pm P x Q e s g hs he h1 hQ2 with hd | hd
  · have h0 : (x : ℤ) - g * Q = 0 := Int.eq_zero_of_abs_lt_dvd hd (by
      have : ((g * Q : ℕ) : ℤ) < P := by exact_mod_cast hgQP
      push_cast at this
      rw [abs_lt]; constructor <;> omega)
    have hxg : x = g * Q := by
      have : (x : ℤ) = g * Q := by linarith
      exact_mod_cast this
    have hg1' : g = 1 := by
      by_contra hne
      have hg2 : 2 ≤ g := by omega
      have hx4 : 4 * B ≤ x := by
        rw [hxg, ← hB]
        have := Nat.mul_le_mul hg2 hg2
        calc 4 * B = (2 * 2) * B := by ring
          _ ≤ (g * g) * B := Nat.mul_le_mul_right B this
          _ = g * (B * g) := by ring
      have h4 : h * (4 * B) ≤ h * x := Nat.mul_le_mul_left h hx4
      have h5 : h * (4 * B) = 4 * (h * B) := by ring
      have h6 : (h + 1) * B = h * B + B := by ring
      have h7 : B ≤ h * B := Nat.le_mul_of_pos_left B (by omega)
      omega
    subst hg1'
    have hBQ : B = Q := by simpa using hB
    have hAn : A = n * P := by simpa using hA
    rw [hAn, hBQ, hxg] at hdv
    push_cast at hdv
    exact fwd_g1 n P Q F s e hs he hcas hP6 (by simpa using hdv)
  · exfalso
    obtain ⟨c, hc⟩ := hd
    have hc1 := eq_one_of_window P _ c hc (by push_cast; omega) (by
      have : ((g * Q : ℕ) : ℤ) < P := by exact_mod_cast hgQP
      push_cast at this ⊢; omega)
    rw [hc1] at hc
    have hxP' : x + g * Q = n * Q + R := by
      rw [← hP]
      have : ((x + g * Q : ℕ) : ℤ) = (P : ℤ) := by push_cast; rw [hc, mul_one]
      exact_mod_cast this
    have hlt : h * x * g < (h + 1) * Q := by
      have a1 : h * x * g ≤ A * g := Nat.mul_le_mul_right g hxl
      have a2 : A * g < (h + 1) * B * g := Nat.mul_lt_mul_of_pos_right hhB' (by omega)
      rw [mul_assoc, hB] at a2
      omega
    exact fwd_far n g Q R G H F h x hn hg1 hgle hF hFG hG1 hQ hR hhn hxP' hlt

theorem core (n j : ℕ) (hn : 2 ≤ n) : S_oeis_a213648_c2.cond n (j + 1) ↔ n ∣ Nat.fib (j + 2) := by
  obtain ⟨F, G, H, Q, R, P, g, A, B, hFdef, hF, hG1, hHG, hcop, hQ, hR, hP, ⟨s, hs, hcas⟩, hgn, hg1,
    hA, hB, hAB, hiff⟩ := setup n j hn
  rw [hiff, ← hFdef]
  clear hiff hFdef
  have hnn : n + 1 ≤ n * n := by nlinarith
  have hQR : Q ≤ n * R := by
    rw [hQ, hR, hF]; nlinarith [Nat.mul_le_mul_right G hnn]
  have hnP : (n * n + 1) * Q ≤ n * P := by rw [hP]; nlinarith
  have hQn : n < Q := by rw [hQ, hF]; nlinarith
  have hgle : g ≤ n := Nat.le_of_dvd (by omega) hgn
  have hB2 : 2 ≤ B := by
    by_contra hc; push Not at hc
    have : B * g ≤ 1 * g := Nat.mul_le_mul_right g (by omega)
    omega
  have hAB5 : (n * n + 1) * B ≤ A := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < g by omega)
    rw [hA, mul_assoc, hB]; exact hnP
  obtain ⟨n', hn'⟩ := hgn
  have hA' : A = n' * P := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < g by omega)
    rw [hA, hn']; ring
  have hR1 : 1 ≤ R := by rw [hR]; nlinarith
  have hP6 : 6 ≤ P := by rw [hP]; nlinarith
  have hA5 : 5 * B ≤ A := le_trans (Nat.mul_le_mul_right B (show 5 ≤ n * n + 1 by nlinarith)) hAB5
  have hFG : F ≤ 2 * G := by omega
  obtain ⟨x, hx0, hxA, hcong, hhead, hlast, hlast2⟩ := cf_main A B hAB hB2 (by omega)
  rw [hhead, hlast]
  simp only [Option.some.injEq]
  obtain ⟨e, he, hdv⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (A : ℤ) ∣ (x : ℤ) * B - e := by
    rcases hcong with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  clear hcong
  have hQ2 : (P : ℤ) ∣ (Q : ℤ) ^ 2 + s := ⟨F, by linear_combination -hcas⟩
  have hhB := Nat.div_mul_le_self A B
  have hhB' : A < (A / B + 1) * B := by
    have h1 := Nat.div_add_mod A B
    have h2 := Nat.mod_lt A (show 0 < B by omega)
    have h3 : (A / B + 1) * B = B * (A / B) + B := by ring
    omega
  have hhn : n * n + 1 ≤ A / B := (Nat.le_div_iff_mul_le (by omega)).2 hAB5
  constructor
  · intro heq
    have hxl : A / B * x ≤ A := by rw [heq]; exact Nat.div_mul_le_self A x
    exact fwd n F G H Q R P g A B n' x (A / B) s e hn hF hG1 hQ hR hP hs hcas hg1 hgle hA hB hn' hA'
      hP6 hFG hR1 hx0 he hdv hhB' hhn hxl hQ2
  · intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hg1' : g = 1 := by
      have hgF : g ∣ F := dvd_trans ⟨n', hn'⟩ ⟨k, hk⟩
      have hgQ : g ∣ Q := ⟨B, by rw [← hB]; ring⟩
      have hgG : g ∣ G := by
        have : g ∣ n * F := dvd_mul_of_dvd_right hgF n
        rw [hQ] at hgQ; exact (Nat.dvd_add_right this).1 hgQ
      have := Nat.dvd_gcd hgF hgG
      rw [Nat.Coprime.gcd_eq_one hcop] at this
      exact Nat.dvd_one.1 this
    subst hg1'
    have hBQ : B = Q := by simpa using hB
    have hAn : A = n * P := by simpa using hA
    have hA2 : (A : ℤ) ∣ (Q : ℤ) ^ 2 + s := ⟨k, by
      rw [hAn]; push_cast; rw [hk] at hcas; push_cast at hcas; linear_combination -hcas⟩
    have h1 : (A : ℤ) ∣ (x : ℤ) * Q - e * 1 := by rw [← hBQ, mul_one]; exact hdv
    have hxQ := bwd_aux A Q x e s hs he hA2 h1 hx0 hxA (hBQ ▸ hA5) (by omega) hlast2
    rw [hxQ, hBQ]

end OMA.P213648c2

namespace OMA.P213648c2
open OMA.S_oeis_a213648_c2

theorem final (n : ℕ) (hn : 2 ≤ n) : S_oeis_a213648_c2.a n = S_oeis_a213648_c2.A001177 n - 1 := by
  have hset : {m : ℕ | 1 ≤ m ∧ S_oeis_a213648_c2.cond n m} = {m : ℕ | 1 ≤ m ∧ n ∣ Nat.fib (m + 1)} := by
    ext m
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hm, hc⟩
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      exact ⟨hm, (core n j hn).1 hc⟩
    · rintro ⟨hm, hc⟩
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      exact ⟨hm, (core n j hn).2 hc⟩
  unfold S_oeis_a213648_c2.a S_oeis_a213648_c2.A001177
  rw [hset]
  by_cases hne : {k : ℕ | 1 ≤ k ∧ n ∣ Nat.fib k}.Nonempty
  · have hmem := Nat.sInf_mem hne
    set k0 := sInf {k : ℕ | 1 ≤ k ∧ n ∣ Nat.fib k} with hk0
    have hk2 : 2 ≤ k0 := by
      rcases hmem with ⟨h1, h2⟩
      by_contra hh
      have : k0 = 1 := by omega
      rw [this, Nat.fib_one] at h2
      have := Nat.le_of_dvd one_pos h2
      omega
    apply le_antisymm
    · apply Nat.sInf_le
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel (by omega)]; exact hmem.2
    · have hne1 : ({m : ℕ | 1 ≤ m ∧ n ∣ Nat.fib (m + 1)}).Nonempty :=
        ⟨k0 - 1, by omega, by rw [Nat.sub_add_cancel (by omega)]; exact hmem.2⟩
      apply le_csInf hne1
      intro m hm
      have : k0 ≤ m + 1 := Nat.sInf_le ⟨by omega, hm.2⟩
      omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h1 : {m : ℕ | 1 ≤ m ∧ n ∣ Nat.fib (m + 1)} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hm
      have : m + 1 ∈ {k : ℕ | 1 ≤ k ∧ n ∣ Nat.fib k} := ⟨by omega, hm.2⟩
      rw [hne] at this
      exact this
    rw [h1, hne, Nat.sInf_empty]

end OMA.P213648c2


namespace OMA.P213648c2.T

lemma fibM {R : Type*} [CommRing R] : ∀ n : ℕ, (!![1,1;1,0] : Matrix (Fin 2) (Fin 2) R) ^ (n+1) =
    !![(Nat.fib (n+2) : R), Nat.fib (n+1); Nat.fib (n+1), Nat.fib n] := by
  intro n
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Nat.fib_add_two] <;> ring

lemma quad (p : ℕ) [hp : Fact p.Prime] (h2 : p ≠ 2) (h5 : p ≠ 5) :
    p ∣ Nat.fib (p-1) ∨ p ∣ Nat.fib (p+1) := by
  set M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1,1;1,0] with hM
  set N : Matrix (Fin 2) (Fin 2) (ZMod p) := (2 : ZMod p) • M - 1 with hN
  have hN2 : N ^ 2 = (5 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    rw [hN, hM]; ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply] <;> ring
  have hodd : p = 2 * ((p-1)/2) + 1 := by
    have := hp.out.eq_one_or_self_of_dvd 2
    rcases hp.out.eq_two_or_odd' with h | h
    · exact absurd h h2
    · obtain ⟨k, hk⟩ := h; omega
  set s : ZMod p := (5 : ZMod p) ^ ((p-1)/2) with hs
  have hNp : N ^ p = s • N := by
    have e : N ^ p = N ^ (2 * ((p-1)/2) + 1) := congrArg (N ^ ·) hodd
    rw [e, pow_succ, pow_mul, hN2, smul_pow, one_pow, hs, smul_mul_assoc, one_mul]
  have h2M : ((2 : ZMod p) • M) = 1 + N := by rw [hN]; abel
  have hkey : ((2 : ZMod p) • M) ^ p = 1 + s • N := by
    rw [h2M, add_pow_char_of_commute p (Commute.one_left N), one_pow, hNp]
  have hpow2 : (2 : ZMod p) ^ p = 2 := ZMod.pow_card 2
  have hMp : M ^ p = !![(Nat.fib (p+1) : ZMod p), Nat.fib p; Nat.fib p, Nat.fib (p-1)] := by
    have h1 : p = (p - 1) + 1 := by have := hp.out.one_lt; omega
    have e : M ^ p = M ^ ((p-1)+1) := congrArg (M ^ ·) h1
    rw [e, hM, fibM]
    have e1 : p - 1 + 2 = p + 1 := by omega
    have e2 : p - 1 + 1 = p := by omega
    rw [e1, e2]
  have hs2 : s ^ 2 = 1 := by
    rw [hs, ← pow_mul]
    have : (p-1)/2 * 2 = p - 1 := by omega
    rw [this]; apply ZMod.pow_card_sub_one_eq_one
    intro h0
    have : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp this
    exact h5 this
  rw [smul_pow, hMp, hpow2] at hkey
  have e00 := congrFun (congrFun hkey 0) 0
  have e11 := congrFun (congrFun hkey 1) 1
  simp [hN, hM] at e00 e11
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
  have hprod : (2 * (Nat.fib (p+1) : ZMod p)) * (2 * (Nat.fib (p-1) : ZMod p)) = 0 := by
    rw [e00, e11]; linear_combination (-1 : ZMod p) * hs2
  rcases mul_eq_zero.mp hprod with h | h
  · right; rw [← ZMod.natCast_eq_zero_iff]; exact (mul_eq_zero.mp h).resolve_left h20
  · left; rw [← ZMod.natCast_eq_zero_iff]; exact (mul_eq_zero.mp h).resolve_left h20


lemma fib_mul_cong (m : ℕ) : ∀ k : ℕ,
    ((Nat.fib m : ℤ) ^ 2 ∣ (Nat.fib ((k+1)*m) : ℤ) - (k+1) * Nat.fib m * (Nat.fib (m+1)) ^ k) ∧
    ((Nat.fib m : ℤ) ∣ (Nat.fib ((k+1)*m+1) : ℤ) - (Nat.fib (m+1)) ^ (k+1)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih
    cases m with
    | zero => simp
    | succ m' =>
    have hm : m' + 1 = m' + 1 := rfl
    generalize hmm : m' + 1 = m at *
    have e1 : (k+1+1)*m = (k+1)*m + m' + 1 := by rw [← hmm]; ring
    have e2 : (k+1+1)*m + 1 = (k+1)*m + m + 1 := by ring
    have f1 := Nat.fib_add ((k+1)*m) m'
    have f2 := Nat.fib_add ((k+1)*m) m
    have f3 : Nat.fib (m'+2) = Nat.fib m' + Nat.fib (m'+1) := Nat.fib_add_two
    rw [← e1] at f1
    rw [← e2] at f2
    have hm1 : m' + 1 = m := hmm
    rw [hm1] at f1 f3
    have hm2 : m' + 2 = m + 1 := by omega
    rw [hm2] at f3
    constructor
    · refine ⟨a * Nat.fib (m+1) - (k+1) * (Nat.fib (m+1))^k - Nat.fib m * a + b, ?_⟩
      have hf1 : (Nat.fib ((k+1+1)*m) : ℤ) = Nat.fib ((k+1)*m) * Nat.fib m' + Nat.fib ((k+1)*m+1) * Nat.fib m := by
        exact_mod_cast f1
      have hf3 : (Nat.fib (m+1) : ℤ) = Nat.fib m' + Nat.fib m := by exact_mod_cast f3
      rw [hf1]; push_cast
      have hX : (Nat.fib ((k+1)*m) : ℤ) = (k+1) * Nat.fib m * (Nat.fib (m+1))^k + Nat.fib m ^ 2 * a := by linarith
      have hY : (Nat.fib ((k+1)*m+1) : ℤ) = (Nat.fib (m+1))^(k+1) + Nat.fib m * b := by linarith
      have hm' : (Nat.fib m' : ℤ) = Nat.fib (m+1) - Nat.fib m := by linarith
      rw [hX, hY, hm']; ring
    · refine ⟨Nat.fib ((k+1)*m) + b * Nat.fib (m+1), ?_⟩
      have hf2 : (Nat.fib ((k+1+1)*m+1) : ℤ) = Nat.fib ((k+1)*m) * Nat.fib m + Nat.fib ((k+1)*m+1) * Nat.fib (m+1) := by
        exact_mod_cast f2
      rw [hf2]
      have hY : (Nat.fib ((k+1)*m+1) : ℤ) = (Nat.fib (m+1))^(k+1) + Nat.fib m * b := by linarith
      rw [hY]; ring

lemma lift_step (p m i : ℕ) (hp : p.Prime) (hi : 1 ≤ i) (h : p ^ i ∣ Nat.fib m) :
    p ^ (i+1) ∣ Nat.fib (p * m) := by
  obtain ⟨hc, -⟩ := fib_mul_cong m (p-1)
  have hp1 : p - 1 + 1 = p := by have := hp.one_lt; omega
  rw [hp1] at hc
  push_cast [hp.one_lt.le] at hc
  have h1 : ((p ^ (i+1) : ℕ) : ℤ) ∣ (p : ℤ) * Nat.fib m * (Nat.fib (m+1)) ^ (p-1) := by
    have : ((p ^ (i+1) : ℕ) : ℤ) ∣ (p : ℤ) * Nat.fib m := by
      rw [pow_succ, mul_comm]; push_cast
      exact mul_dvd_mul_left _ (by exact_mod_cast h)
    exact Dvd.dvd.mul_right this _
  have h2 : ((p ^ (i+1) : ℕ) : ℤ) ∣ (Nat.fib m : ℤ) ^ 2 := by
    have : p ^ (i+1) ∣ Nat.fib m ^ 2 := by
      have : p ^ (i+1) ∣ (p^i)^2 := by rw [← pow_mul]; exact pow_dvd_pow p (by omega)
      exact this.trans (pow_dvd_pow_of_dvd h 2)
    exact_mod_cast this
  have h3 := (h2.trans hc)
  have h4 : ((p ^ (i+1) : ℕ) : ℤ) ∣ (Nat.fib (p * m) : ℤ) := by
    have := dvd_add h3 h1
    simpa using this
  exact_mod_cast h4

lemma lift (p m : ℕ) (hp : p.Prime) (h : p ∣ Nat.fib m) : ∀ j : ℕ, p ^ (j+1) ∣ Nat.fib (p ^ j * m) := by
  intro j
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have := lift_step p (p ^ j * m) (j+1) hp (by omega) ih
    have e : p ^ (j+1) * m = p * (p^j * m) := by ring
    rw [e]; exact this

noncomputable def z (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ n ∣ Nat.fib k}

lemma z_dvd (n k : ℕ) (h1 : 1 ≤ z n) (hk : n ∣ Nat.fib k) : z n ∣ k := by
  have hne : {k : ℕ | 1 ≤ k ∧ n ∣ Nat.fib k}.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    unfold z at h1; rw [hc, Nat.sInf_empty] at h1; omega
  have hmem := Nat.sInf_mem hne
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0; exact dvd_zero _
  have hg : n ∣ Nat.fib (Nat.gcd k (z n)) := by
    rw [Nat.fib_gcd]; exact Nat.dvd_gcd hk hmem.2
  have hgpos : 1 ≤ Nat.gcd k (z n) := Nat.gcd_pos_of_pos_left _ hk0
  have hle : z n ≤ Nat.gcd k (z n) := Nat.sInf_le ⟨hgpos, hg⟩
  have hle2 : Nat.gcd k (z n) ≤ z n := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  have : Nat.gcd k (z n) = z n := le_antisymm hle2 hle
  rw [← this]; exact Nat.gcd_dvd_left _ _

lemma z_mem (n : ℕ) (h1 : 1 ≤ z n) : 1 ≤ z n ∧ n ∣ Nat.fib (z n) := by
  have hne : {k : ℕ | 1 ≤ k ∧ n ∣ Nat.fib k}.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    unfold z at h1; rw [hc, Nat.sInf_empty] at h1; omega
  exact Nat.sInf_mem hne

lemma z_le (n k : ℕ) (hk : 1 ≤ k) (h : n ∣ Nat.fib k) : z n ≤ k := Nat.sInf_le ⟨hk, h⟩

def e (p : ℕ) : ℕ := if p ∣ Nat.fib (p-1) then p-1 else p+1

lemma e_spec (p : ℕ) (hp : p.Prime) (h5 : p ≠ 5) : p ∣ Nat.fib (e p) ∧ (e p = p - 1 ∨ e p = p + 1) := by
  unfold e
  split_ifs with h
  · exact ⟨h, Or.inl rfl⟩
  · refine ⟨?_, Or.inr rfl⟩
    by_cases h2 : p = 2
    · subst h2; decide
    · have := Fact.mk hp
      exact (quad p h2 h5).resolve_left h

lemma e_two : e 2 = 3 := by unfold e; decide

lemma ppow (n D p : ℕ) (hD : n ∣ Nat.fib D) (hcop : Nat.Coprime D n) (hp : p.Prime) (hpn : p ∣ n)
    (h5 : p ≠ 5) (hn : n ≠ 0) : p ^ (n.factorization p) ∣ Nat.fib (e p) := by
  obtain ⟨he, -⟩ := e_spec p hp h5
  set a := n.factorization p
  have ha : 1 ≤ a := (hp.dvd_iff_one_le_factorization hn).mp hpn
  have h1 : p ^ a ∣ Nat.fib (p ^ (a-1) * e p) := by
    have := lift p (e p) hp he (a-1); rwa [Nat.sub_add_cancel ha] at this
  have h2 : p ^ a ∣ Nat.fib D := (Nat.ordProj_dvd n p).trans hD
  have h3 : p ^ a ∣ Nat.fib (Nat.gcd (p ^ (a-1) * e p) D) := by
    rw [Nat.fib_gcd]; exact Nat.dvd_gcd h1 h2
  have hcp : Nat.Coprime (p ^ (a-1)) D := by
    apply Nat.Coprime.pow_left
    exact Nat.Coprime.coprime_dvd_left hpn hcop.symm
  rw [Nat.Coprime.gcd_mul_left_cancel _ hcp] at h3
  exact h3.trans (Nat.fib_dvd _ _ (Nat.gcd_dvd_left _ _))

lemma no5 (n D : ℕ) (hD : n ∣ Nat.fib D) (hcop : Nat.Coprime D n) : ¬ 5 ∣ n := by
  intro h5
  have h5D : ¬ 5 ∣ D := fun h => by
    have := Nat.dvd_gcd h h5
    rw [hcop] at this; norm_num at this
  have hg : Nat.gcd D 5 = 1 := by
    have := (Nat.Prime.coprime_iff_not_dvd (by norm_num : (5:ℕ).Prime)).mpr h5D
    exact Nat.Coprime.symm this
  have : 5 ∣ Nat.fib (Nat.gcd D 5) := by
    rw [Nat.fib_gcd]; exact Nat.dvd_gcd (h5.trans hD) (by decide)
  rw [hg] at this; norm_num at this

lemma assemble (n x : ℕ) (hn : n ≠ 0) (hx : x ≠ 0)
    (h : ∀ p, p.Prime → p ∣ n → p ^ (n.factorization p) ∣ x) : n ∣ x := by
  rw [← Nat.factorization_prime_le_iff_dvd hn hx]
  intro p hp
  by_cases hpn : p ∣ n
  · exact (hp.pow_dvd_iff_le_factorization hx).mp (h p hp hpn)
  · simp [Nat.factorization_eq_zero_of_not_dvd hpn]

lemma prodbound (S : Finset ℕ) (hS : ∀ p ∈ S, 3 ≤ p) :
    (∏ p ∈ S, (p+1)/2 ≤ ∏ p ∈ S, p) ∧ (S.Nonempty → 3 * ∏ p ∈ S, (p+1)/2 ≤ 2 * ∏ p ∈ S, p) ∧
    (2 ≤ S.card → 9 * ∏ p ∈ S, (p+1)/2 ≤ 4 * ∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
    have ha3 : 3 ≤ a := hS a (Finset.mem_insert_self a S)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have f1 : (a+1)/2 ≤ a := by omega
    have f2 : 3 * ((a+1)/2) ≤ 2 * a := by omega
    refine ⟨Nat.mul_le_mul f1 i1, fun _ => ?_, fun hc => ?_⟩
    · calc 3 * ((a+1)/2 * ∏ p ∈ S, (p+1)/2) = (3 * ((a+1)/2)) * ∏ p ∈ S, (p+1)/2 := by ring
        _ ≤ (2 * a) * ∏ p ∈ S, p := Nat.mul_le_mul f2 i1
        _ = 2 * (a * ∏ p ∈ S, p) := by ring
    · have hne : S.Nonempty := by
        rw [← Finset.card_pos]; omega
      calc 9 * ((a+1)/2 * ∏ p ∈ S, (p+1)/2) = (3 * ((a+1)/2)) * (3 * ∏ p ∈ S, (p+1)/2) := by ring
        _ ≤ (2 * a) * (2 * ∏ p ∈ S, p) := Nat.mul_le_mul f2 (i2 hne)
        _ = 4 * (a * ∏ p ∈ S, p) := by ring

theorem prime_of_z (n : ℕ) (hn : 2 ≤ n) (hz : z n = n + 1) : n.Prime := by
  obtain ⟨-, hD⟩ := z_mem n (by omega)
  rw [hz] at hD
  have hcop : Nat.Coprime (n+1) n := by simp
  have h5 := no5 n (n+1) hD hcop
  have hpe : ∀ p, p.Prime → p ∣ n → p ^ (n.factorization p) ∣ Nat.fib (e p) := fun p hp hpn =>
    ppow n (n+1) p hD hcop hp hpn (by rintro rfl; exact h5 hpn) (by omega)
  set S := n.primeFactors.erase 2 with hS
  have hS3 : ∀ p ∈ S, 3 ≤ p := by
    intro p hp
    rw [hS, Finset.mem_erase, Nat.mem_primeFactors] at hp
    have := hp.2.1.two_le; omega
  have hSe : ∀ p ∈ S, Even (e p) ∧ e p ≤ p + 1 ∧ 2 ≤ e p := by
    intro p hp
    have hp' := hp
    rw [hS, Finset.mem_erase, Nat.mem_primeFactors] at hp'
    have h3 := hS3 p hp
    have hodd : Odd p := hp'.2.1.odd_of_ne_two hp'.1
    have h5' : p ≠ 5 := by rintro rfl; exact h5 hp'.2.2.1
    rcases (e_spec p hp'.2.1 h5').2 with h | h
    · rw [h]; refine ⟨?_, by omega, by omega⟩
      obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
    · rw [h]; refine ⟨?_, by omega, by omega⟩
      obtain ⟨k, hk⟩ := hodd; exact ⟨k+1, by omega⟩
  set c := if 2 ∣ n then 3 else 1 with hc
  set E := 2 * (c * ∏ p ∈ S, (e p / 2)) with hE
  have hE0 : E ≠ 0 := by
    have : ∏ p ∈ S, (e p / 2) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro p hp; have := (hSe p hp).2.2; omega
    have hc0 : c ≠ 0 := by rw [hc]; split_ifs <;> norm_num
    rw [hE]; positivity
  have hEe : ∀ p, p.Prime → p ∣ n → e p ∣ E := by
    intro p hp hpn
    by_cases h2 : p = 2
    · subst h2
      rw [e_two, hE, hc, if_pos hpn]
      exact ⟨2 * ∏ p ∈ S, (e p / 2), by ring⟩
    · have hpS : p ∈ S := by
        rw [hS, Finset.mem_erase, Nat.mem_primeFactors]; exact ⟨h2, hp, hpn, by omega⟩
      have h2e : e p = 2 * (e p / 2) := (Nat.two_mul_div_two_of_even (hSe p hpS).1).symm
      rw [h2e, hE]
      apply Nat.mul_dvd_mul_left
      exact (Finset.dvd_prod_of_mem (fun p => e p / 2) hpS).trans (dvd_mul_left _ _)
  have hnE : n ∣ Nat.fib E := assemble n _ (by omega) (Nat.fib_pos.mpr (Nat.pos_of_ne_zero hE0)).ne'
    (fun p hp hpn => (hpe p hp hpn).trans (Nat.fib_dvd _ _ (hEe p hp hpn)))
  have hDE : n + 1 ∣ E := hz ▸ z_dvd n E (by omega) hnE
  have hprodle : ∏ p ∈ S, (e p / 2) ≤ ∏ p ∈ S, (p+1)/2 := by
    apply Finset.prod_le_prod' ; intro p hp; exact Nat.div_le_div_right (hSe p hp).2.1
  obtain ⟨b1, b2, b3⟩ := prodbound S hS3
  have hPn : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  by_cases h2n : 2 ∣ n
  · -- even case
    have hc3 : c = 3 := by rw [hc, if_pos h2n]
    have hodd : Nat.Coprime (n+1) 2 := by
      rw [Nat.coprime_two_right]; obtain ⟨k, hk⟩ := h2n; exact ⟨k, by omega⟩
    have hD2 : n + 1 ∣ 3 * ∏ p ∈ S, (e p / 2) := by
      rw [hE, hc3] at hDE; exact Nat.Coprime.dvd_of_dvd_mul_left hodd hDE
    have hle : n + 1 ≤ 3 * ∏ p ∈ S, (e p / 2) := Nat.le_of_dvd (by
      have : ∏ p ∈ S, (e p / 2) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro p hp; have := (hSe p hp).2.2; omega
      positivity) hD2
    have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, by omega⟩
    have hsplit : ∏ p ∈ n.primeFactors, p = 2 * ∏ p ∈ S, p := (Finset.mul_prod_erase _ _ h2mem).symm
    by_cases hSne : S.Nonempty
    · have := b2 hSne; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      rw [hSne] at hle; simp at hle
      have : n = 2 := by omega
      rw [this]; exact Nat.prime_two
  · have hc1 : c = 1 := by rw [hc, if_neg h2n]
    have hSeq : S = n.primeFactors := by
      rw [hS]; apply Finset.erase_eq_of_notMem; rw [Nat.mem_primeFactors]; tauto
    have hle : n + 1 ≤ 2 * ∏ p ∈ S, (e p / 2) := by
      rw [hE, hc1, one_mul] at hDE hE0; exact Nat.le_of_dvd (Nat.pos_of_ne_zero hE0) hDE
    by_cases hcard : 2 ≤ S.card
    · have := b3 hcard; rw [hSeq] at this hle hprodle; linarith
    · have hne : S.Nonempty := by
        rw [hSeq]; exact Nat.nonempty_primeFactors.mpr (by omega)
      have hc1' : S.card = 1 := by
        have := Finset.card_pos.mpr hne; omega
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc1'
      have hqS : q ∈ S := by rw [hq]; exact Finset.mem_singleton_self q
      have hqn : q ∣ n := by rw [hSeq, Nat.mem_primeFactors] at hqS; exact hqS.2.1
      have hqp : q.Prime := by rw [hSeq, Nat.mem_primeFactors] at hqS; exact hqS.1
      rw [hq, Finset.prod_singleton] at hle hprodle
      have hq1 := (hSe q hqS).2.1
      have hle' : n ≤ q := by omega
      have : n = q := le_antisymm hle' (Nat.le_of_dvd (by omega) hqn)
      rw [this]; exact hqp

lemma dOc (d : ℕ) : ∀ i : ℕ, ((Nat.fib (i+1) : ℤ) * Nat.fib (i+d) - Nat.fib i * Nat.fib (i+d+1)) =
    (-1) ^ i * Nat.fib d := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : (Nat.fib (i+1+1) : ℤ) = Nat.fib i + Nat.fib (i+1) := by exact_mod_cast Nat.fib_add_two
    have h2 : (Nat.fib (i+1+d+1) : ℤ) = Nat.fib (i+d) + Nat.fib (i+d+1) := by
      have : i+1+d+1 = (i+d) + 2 := by ring
      rw [this]; exact_mod_cast Nat.fib_add_two
    have h3 : i + 1 + d = i + d + 1 := by ring
    rw [h1, h2, h3, pow_succ]; linear_combination (-1 : ℤ) * ih

lemma gform (g : ℕ → ℤ) (hg : ∀ k, g (k+2) = g (k+1) + g k) :
    ∀ k, g (k+1) = g 0 * Nat.fib k + g 1 * Nat.fib (k+1) := by
  have : ∀ k, g (k+1) = g 0 * Nat.fib k + g 1 * Nat.fib (k+1) ∧
      g (k+2) = g 0 * Nat.fib (k+1) + g 1 * Nat.fib (k+2) := by
    intro k
    induction k with
    | zero => simp [hg 0]; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hg (k+1), ih.1, ih.2]
      have t2 : (Nat.fib (k+1+2) : ℤ) = Nat.fib (k+1) + Nat.fib (k+2) := by exact_mod_cast Nat.fib_add_two
      have t1 : (Nat.fib (k+2) : ℤ) = Nat.fib k + Nat.fib (k+1) := by exact_mod_cast Nat.fib_add_two
      linear_combination (-(g 0)) * t1 - (g 1) * t2
  exact fun k => (this k).1

lemma z_bound (p : ℕ) (hp : p.Prime) : 1 ≤ z p ∧ z p ≤ p + 1 := by
  have key : ∃ k, 1 ≤ k ∧ k ≤ p + 1 ∧ p ∣ Nat.fib k := by
    by_cases h2 : p = 2
    · subst h2; exact ⟨3, by norm_num, by norm_num, by decide⟩
    by_cases h5 : p = 5
    · subst h5; exact ⟨5, by norm_num, by norm_num, by decide⟩
    have := Fact.mk hp
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    rcases quad p h2 h5 with h | h
    · exact ⟨p-1, by omega, by omega, h⟩
    · exact ⟨p+1, by omega, le_refl _, h⟩
  obtain ⟨k, hk1, hk2, hk⟩ := key
  have hne : {k : ℕ | 1 ≤ k ∧ p ∣ Nat.fib k}.Nonempty := ⟨k, hk1, hk⟩
  exact ⟨(Nat.sInf_mem hne).1, (z_le p k hk1 hk).trans hk2⟩

lemma fib_ne_zero_lt (p k : ℕ) (hk1 : 1 ≤ k) (hk : k < z p) : (Nat.fib k : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have := z_le p k hk1 h; omega

theorem fwd (p : ℕ) (hp : p.Prime) (hz : z p = p + 1) (g : ℕ → ℤ) (hg : ∀ k, g (k+2) = g (k+1) + g k) :
    ∃ k, (p : ℤ) ∣ g k := by
  have := Fact.mk hp
  by_cases hG1 : ((g 1 : ℤ) : ZMod p) = 0
  · exact ⟨1, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hG1⟩
  have hF : ∀ i : Fin p, (Nat.fib (i.val+1) : ZMod p) ≠ 0 := fun i =>
    fib_ne_zero_lt p (i.val+1) (by omega) (by have := i.isLt; omega)
  let φ : Fin p → ZMod p := fun i => (Nat.fib (i.val+2) : ZMod p) / Nat.fib (i.val+1)
  have hinj : Function.Injective φ := by
    have key : ∀ i j : Fin p, i.val < j.val → φ i ≠ φ j := by
      intro i j hij heq
      simp only [φ] at heq
      rw [div_eq_div_iff (hF i) (hF j)] at heq
      have hd := dOc (j.val - i.val) (i.val+1)
      have e1 : i.val + 1 + (j.val - i.val) = j.val + 1 := by omega
      have e2 : i.val + 1 + 1 = i.val + 2 := by omega
      rw [e1, e2] at hd
      have hd' := congrArg (fun x : ℤ => (x : ZMod p)) hd
      push_cast at hd'
      have e3 : j.val + 1 + 1 = j.val + 2 := by omega
      rw [e3, heq, mul_comm (Nat.fib (i.val+1) : ZMod p), sub_self] at hd'
      have hz0 : (Nat.fib (j.val - i.val) : ZMod p) = 0 := by
        have := hd'.symm
        rcases neg_one_pow_eq_or (ZMod p) (i.val+1) with h | h <;> rw [h] at this <;> simpa using this
      exact fib_ne_zero_lt p (j.val - i.val) (by omega) (by have := j.isLt; omega) hz0
    intro i j h
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hl | hl
    · exact key i j hl h
    · exact key j i hl h.symm
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]; exact ⟨hinj, by simp⟩
  obtain ⟨i, hi⟩ := hbij.2 (-((g 0 : ℤ) : ZMod p) / ((g 1 : ℤ) : ZMod p))
  refine ⟨i.val + 1 + 1, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, gform g hg (i.val+1)]
  push_cast
  simp only [φ] at hi
  rw [div_eq_div_iff (hF i) hG1] at hi
  have e2 : i.val + 1 + 1 = i.val + 2 := by omega
  rw [e2]
  linear_combination hi

theorem bwd (p : ℕ) (hp : p.Prime)
    (h : ∀ g : ℕ → ℤ, (∀ k, g (k+2) = g (k+1) + g k) → ∃ k, (p : ℤ) ∣ g k) : z p = p + 1 := by
  have := Fact.mk hp
  obtain ⟨hz1, hzle⟩ := z_bound p hp
  by_contra hne
  have hzp : z p ≤ p := by omega
  set Z := z p with hZ
  set T : Finset (ZMod p) := (Finset.range (Z-1)).image (fun k => -(Nat.fib k : ZMod p) / Nat.fib (k+1))
  have hT : T.card < (Finset.univ : Finset (ZMod p)).card := by
    have := Finset.card_image_le (s := Finset.range (Z-1))
      (f := fun k => -(Nat.fib k : ZMod p) / Nat.fib (k+1))
    rw [Finset.card_range] at this
    rw [Finset.card_univ, ZMod.card]
    have : T.card ≤ Z - 1 := this
    omega
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hT
  let g : ℕ → ℤ := fun k => (c.val : ℤ) * Nat.fib k + ((Nat.fib (k+1) : ℤ) - Nat.fib k)
  have hg : ∀ k, g (k+2) = g (k+1) + g k := by
    intro k
    simp only [g]
    have t1 : (Nat.fib (k+2) : ℤ) = Nat.fib k + Nat.fib (k+1) := by exact_mod_cast Nat.fib_add_two
    have t2 : (Nat.fib (k+2+1) : ℤ) = Nat.fib (k+1) + Nat.fib (k+2) := by exact_mod_cast Nat.fib_add_two
    rw [t2, t1]; ring
  obtain ⟨k0, hk0⟩ := h g hg
  let G : ℕ → ZMod p := fun k => c * Nat.fib k + ((Nat.fib (k+1) : ZMod p) - Nat.fib k)
  have hgG : ∀ k, ((g k : ℤ) : ZMod p) = G k := by
    intro k; simp only [g, G]; push_cast; rw [ZMod.natCast_zmod_val]
  have hFZ : (Nat.fib Z : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact (z_mem p hz1).2
  set u : ZMod p := ((Nat.fib (Z-1) : ℕ) : ZMod p) with hu
  have hu0 : u ≠ 0 := by
    intro h0
    rw [hu, ZMod.natCast_eq_zero_iff] at h0
    have hcop := Nat.fib_coprime_fib_succ (Z-1)
    rw [Nat.sub_add_cancel hz1] at hcop
    have := Nat.dvd_gcd h0 (z_mem p hz1).2
    rw [hcop] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hper : ∀ k, (Nat.fib (k + Z) : ZMod p) = u * Nat.fib k := by
    intro k
    have := Nat.fib_add k (Z-1)
    have e : k + (Z-1) + 1 = k + Z := by omega
    rw [e, Nat.sub_add_cancel hz1] at this
    rw [this]; push_cast; rw [hFZ]; ring
  have hGper : ∀ k, G (k + Z) = u * G k := by
    intro k
    simp only [G]
    have e : k + Z + 1 = (k+1) + Z := by omega
    rw [e, hper k, hper (k+1)]; ring
  have hGne : ∀ k, G k ≠ 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hkZ : Z ≤ k
      · have e : k = (k - Z) + Z := by omega
        rw [e, hGper]
        exact mul_ne_zero hu0 (ih (k - Z) (by omega))
      · rcases Nat.eq_zero_or_pos k with h0 | hpos
        · subst h0; simp [G]
        · intro hG
          have hF : (Nat.fib k : ZMod p) ≠ 0 := fib_ne_zero_lt p k hpos (by omega)
          apply hc
          rw [Finset.mem_image]
          refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
          have e : k - 1 + 1 = k := by omega
          rw [e]
          have t : (Nat.fib (k+1) : ZMod p) = Nat.fib (k-1) + Nat.fib k := by
            have := Nat.fib_add_two (n := k - 1)
            have e2 : k - 1 + 2 = k + 1 := by omega
            rw [e2, e] at this
            rw [this, Nat.cast_add]
          simp only [G] at hG
          rw [t] at hG
          field_simp
          linear_combination (-1 : ZMod p) * hG
  exact hGne k0 (by rw [← hgG]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hk0)

end OMA.P213648c2.T

namespace OMA.P213648c2

theorem fixed_iff (n : ℕ) (hn : 2 ≤ n) :
    S_oeis_a213648_c2.a n = n ↔ n ∈ S_oeis_a213648_c2.A000057 := by
  have ha := final n hn
  have hz : S_oeis_a213648_c2.A001177 n = T.z n := rfl
  rw [ha, hz]
  constructor
  · intro h
    have hz1 : T.z n = n + 1 := by
      have := (T.z_bound 2 Nat.prime_two).1
      rcases Nat.eq_zero_or_pos (T.z n) with h0 | h0
      · rw [h0] at h; omega
      · omega
    have hp := T.prime_of_z n hn hz1
    exact ⟨hp, fun s hs => T.fwd n hp hz1 s hs⟩
  · rintro ⟨hp, hs⟩
    have := T.bwd n hp hs
    omega

theorem solution_main : (∀ n : ℕ, 2 ≤ n → S_oeis_a213648_c2.a n = S_oeis_a213648_c2.A001177 n - 1) ∧
    (∀ n : ℕ, 2 ≤ n → (S_oeis_a213648_c2.a n = n ↔ n ∈ S_oeis_a213648_c2.A000057)) :=
  ⟨final, fixed_iff⟩

end OMA.P213648c2

theorem OMA.solution : type_of% @OMA.S_oeis_a213648_c2.main := OMA.P213648c2.solution_main
