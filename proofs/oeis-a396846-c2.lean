import OMAStatements.S_oeis_a396846_c2
import Mathlib

-- Proof of the A396846 edition (oeis-a396846-c2).
-- Part (i), the mod 8 conjecture: the argument in `A396846c2Proof` below, up to `parent_main`, is
-- reused unchanged (apart from the namespace and the final theorem's name) from @Volkopat's merged
-- proof of oeis-a396846 (PR #31860); that file has no header comment.
-- Parts (ii) (the mod 3 conjecture) and (iii) (the l.g.f. of the name) are proved in
-- `A396846c2New` from Mathlib (`PowerSeries.expand`, `ZMod.expand_card`, `PowerSeries.logOf`,
-- `PowerSeries.derivative_subst`); they use no lemma of the parent proof.

namespace A396846c2Proof

open Finset

-- Modulo eight the four target residues are one cubic polynomial.
abbrev R := ZMod 8
def p (x : R) : R := 7+2*x^3

-- Keep a common denominator whose square is one in R. This gives
-- a simultaneous interpretation of each sum in ℚ and in R.
def lift8 (x : ℚ) (y : R) : Prop :=
  ∃ d c : ℤ, (d:R)^2=1 ∧ x*d=c ∧ y*d=c

lemma total (s : Finset ℕ) (f : ℕ → ℚ) (g : ℕ → R)
    (h : ∀ i ∈ s,lift8 (f i) (g i)) : lift8 (∑ i ∈ s,f i) (∑ i ∈ s,g i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨d,c,u,a,b⟩ := h i (mem_insert_self ..)
    obtain ⟨e,z,v,j,k⟩ := ih fun l hl => h l (mem_insert_of_mem hl)
    rw [sum_insert hi,sum_insert hi]
    refine ⟨d*e,c*e+z*d,?_,?_,?_⟩ <;> push_cast
    · rw [mul_pow,u,v,one_mul]
    · linear_combination (e:ℚ)*a + (d:ℚ)*j
    · linear_combination (e:R)*b + (d:R)*k

lemma triangular (m : ℕ) (hm : 2 ≤ m) :
    ∑ k ∈ Icc 2 (m-1),(4:R)*k = 2*(m:R)*((m:R)-1)-4 := by
  obtain ⟨t,rfl⟩ : ∃ t,m=t+2 := ⟨m-2,by omega⟩
  clear hm
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show Icc 2 (t+1+2-1) = insert (t+2) (Icc 2 (t+2-1)) by
      ext x; simp only [mem_insert,mem_Icc];omega,
      sum_insert (by simp only [mem_Icc];omega),ih]
    push_cast
    ring

theorem parent_main :
    ∀ a : ℕ → ℤ, a 1 = 1 →
      (∀ n : ℕ, 2 ≤ n →
        (a n : ℚ) = ((4 * n ^ 2 - 1 : ℕ) : ℚ) *
          ((a (n - 1) : ℚ) +
            ∑ k ∈ Finset.Icc 2 (n - 1),
              (a (n - k) : ℚ) * (a k : ℚ) * (4 * (k : ℚ)) / ((4 * k ^ 2 - 1 : ℕ) : ℚ))) →
      ∀ n : ℕ, 1 ≤ n →
        a n ≡ (if n % 4 = 1 then 1 else if n % 4 = 3 then 5 else 7) [ZMOD 8] := by
  intro a first recA n hn
  have formula (m : ℕ) (hm : 1 ≤ m) : (a m:R) = p m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases h : m=1
      · subst m;rw [first];decide
      have hm2 : 2 ≤ m := by omega
      let f (k : ℕ) := (a (m-k):ℚ)*(a k:ℚ)*(4*(k:ℚ))/((4*k^2-1:ℕ):ℚ)
      have terms (k) (hk : k ∈ Icc 2 (m-1)) : lift8 (f k) (4*(k:R)) := by
        rw [mem_Icc] at hk
        have z : 1 < 4*k^2 := by nlinarith [hk.1]
        refine ⟨(4*k^2-1:ℕ),a (m-k)*a k*(4*(k:ℤ)),?_,?_,?_⟩
        · rw [Int.cast_natCast,Nat.cast_sub z.le]
          push_cast
          exact (show ∀ x : R,(4*x^2-1)^2=1 by decide) k
        · unfold f
          rw [Int.cast_natCast,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
          push_cast
          rfl
        · rw [Int.cast_natCast,Nat.cast_sub z.le]
          push_cast
          rw [ih (m-k) (by omega) (by omega),ih k (by omega) (by omega)]
          exact (show ∀ x y : R,4*x*(4*x^2-1)=p y*p x*(4*x) by decide) k (m-k:ℕ)
      obtain ⟨d,c,u,w,v⟩ := total _ _ _ terms
      rw [triangular m hm2] at v
      have e : a m * d = ((4*m^2-1:ℕ):ℤ)*(a (m-1)*d+c) := by
        apply Int.cast_injective (α:=ℚ)
        push_cast
        rw [recA m hm2,mul_assoc,add_mul]
        exact congrArg (fun t : ℚ => ((4*m^2-1:ℕ):ℚ)*((a (m-1):ℚ)*d+t)) w
      have q := congrArg (Int.cast (R:=R)) e
      push_cast at q
      rw [← v,← add_mul,← mul_assoc,ih (m-1) (by omega) (by omega),
        Nat.cast_sub (show 1≤4*m^2 by nlinarith),Nat.cast_sub hm] at q
      push_cast at q
      rw [show ∀ x : R,(4*x^2-1)*(p (x-1)+(2*x*(x-1)-4))=p x by decide] at q
      simpa only [mul_assoc,← pow_two,u,mul_one] using congrArg (· * (d:R)) q
  apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
  rw [formula n hn,← ZMod.natCast_mod n 8]
  have c : ∀ x : Fin 8,p x.val = ((if x.val%4=1 then 1 else if x.val%4=3 then 5 else 7 : ℤ):R) := by decide
  simpa only [show (n%8)%4=n%4 by omega] using c ⟨n%8,by omega⟩

end A396846c2Proof

namespace A396846c2New

open PowerSeries Finset


theorem frob3 (f : PowerSeries (ZMod 3)) : f ^ 3 = expand 3 (by norm_num) f := by
  ext n
  have h1 : coeff n (f ^ 3) = coeff n (((trunc (n+1) f : Polynomial (ZMod 3)) : PowerSeries (ZMod 3)) ^ 3) := by
    have := congrArg (fun p : Polynomial (ZMod 3) => p.coeff n) (trunc_trunc_pow f (n+1) 3)
    simp only [coeff_trunc, lt_add_iff_pos_right, if_true, Nat.lt_succ_self] at this
    simpa using this.symm
  rw [h1, ← Polynomial.coe_pow, ← ZMod.expand_card, Polynomial.coeff_coe, Polynomial.coeff_expand (by norm_num),
    coeff_expand]
  split_ifs with h
  · rw [coeff_trunc, if_pos (by omega)]
  · rfl


theorem three_ne : (3 : ℕ) ≠ 0 := by norm_num

theorem cE (f : PowerSeries (ZMod 3)) (n : ℕ) :
    coeff n (expand 3 three_ne f) = if 3 ∣ n then coeff (n / 3) f else 0 := coeff_expand _ _ _

theorem cX1 (f : PowerSeries (ZMod 3)) (n : ℕ) :
    coeff n (X * f) = if n = 0 then 0 else coeff (n - 1) f := by
  rcases n with _ | n
  · simp
  · simp [coeff_succ_X_mul]

theorem cX2 (f : PowerSeries (ZMod 3)) (n : ℕ) :
    coeff n (X ^ 2 * f) = if n < 2 then 0 else coeff (n - 2) f := by
  rw [coeff_X_pow_mul']
  split_ifs <;> first | rfl | omega

theorem split3 (f0 f1 f2 : PowerSeries (ZMod 3)) (h : expand 3 three_ne f0 + X * expand 3 three_ne f1 + X ^ 2 * expand 3 three_ne f2 = 0) :
    f0 = 0 ∧ f1 = 0 ∧ f2 = 0 := by
  have c := fun n => congrArg (coeff n) h
  simp only [map_add, cX1, cX2, cE, map_zero] at c
  refine ⟨?_, ?_, ?_⟩ <;> ext m
  · have := c (3 * m)
    rcases m with _ | m
    · simpa using this
    · simp only [show ¬ 3 * (m+1) = 0 by omega, show ¬ 3 * (m+1) < 2 by omega, if_false,
        show ¬ 3 ∣ 3 * (m+1) - 1 by omega, show ¬ 3 ∣ 3 * (m+1) - 2 by omega,
        show 3 ∣ 3 * (m+1) from dvd_mul_right _ _, if_true, add_zero] at this
      simpa [Nat.mul_div_cancel_left] using this
  · have := c (3 * m + 1)
    simp only [show ¬ 3 * m + 1 = 0 by omega, if_false, show ¬ 3 ∣ 3 * m + 1 by omega,
        show 3 * m + 1 - 1 = 3 * m by omega, show 3 ∣ 3 * m from dvd_mul_right _ _, if_true, zero_add] at this
    rcases m with _ | m
    · simpa using this
    · simp only [show ¬ 3 * (m+1) + 1 < 2 by omega, if_false, show ¬ 3 ∣ 3 * (m+1) + 1 - 2 by omega,
        add_zero] at this
      simpa [Nat.mul_div_cancel_left] using this
  · have := c (3 * m + 2)
    simp only [show ¬ 3 * m + 2 = 0 by omega, show ¬ 3 * m + 2 < 2 by omega, if_false,
      show ¬ 3 ∣ 3 * m + 2 by omega, show ¬ 3 ∣ 3 * m + 2 - 1 by omega,
      show 3 * m + 2 - 2 = 3 * m by omega, show 3 ∣ 3 * m from dvd_mul_right _ _, if_true, zero_add] at this
    simpa [Nat.mul_div_cancel_left] using this

theorem pow3_iff (t : ℕ) : (∃ j, 3 * t = 3 ^ j) ↔ (∃ j, t = 3 ^ j) := by
  constructor
  · rintro ⟨j, hj⟩
    rcases j with _ | j
    · omega
    · exact ⟨j, by rw [pow_succ] at hj; omega⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j + 1, by ring⟩

theorem pow3_ndvd (n : ℕ) (h : ¬ 3 ∣ n) : (∃ j, n = 3 ^ j) ↔ n = 1 := by
  constructor
  · rintro ⟨j, rfl⟩
    rcases j with _ | j
    · rfl
    · exact absurd (dvd_pow_self 3 (Nat.succ_ne_zero j)) h
  · rintro rfl; exact ⟨0, rfl⟩

open Classical in
/-- The mod-3 core: from the residue pattern and the log-derivative relation over `ZMod 3`. -/
theorem core (α β : ℕ → ZMod 3) (α0 : α 0 = 0) (α1 : α 1 = 1) (β0 : β 0 = 1)
    (F1 : ∀ n, 2 ≤ n → ¬ 3 ∣ n → α n = 0) (F2 : ∀ n, 3 ≤ n → 3 ∣ n → β n = 0)
    (R : ∀ n, ∑ p ∈ antidiagonal n, α p.1 * β p.2 = n * β n) :
    ∀ n, α n = if ∃ j, n = 3 ^ j then 1 else 0 := by
  set G0 : PowerSeries (ZMod 3) := mk fun m => α (3 * m)
  set G1 : PowerSeries (ZMod 3) := mk fun m => β (3 * m + 1)
  set G2 : PowerSeries (ZMod 3) := mk fun m => β (3 * m + 2)
  have hA : mk α = X + expand 3 three_ne G0 := by
    ext n
    simp only [map_add, coeff_mk, cE, coeff_X, G0]
    by_cases h3 : 3 ∣ n
    · obtain ⟨t, rfl⟩ := h3
      rw [if_neg (by omega), if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by norm_num), zero_add]
    · rw [if_neg h3, add_zero]
      by_cases h1 : n = 1
      · subst h1; simp [α1]
      · rw [if_neg h1, F1 n (by omega) h3]
  have hB : mk β = 1 + X * expand 3 three_ne G1 + X ^ 2 * expand 3 three_ne G2 := by
    ext n
    simp only [map_add, coeff_mk, cE, cX1, cX2, coeff_one, G1, G2]
    rcases Nat.lt_or_ge n 3 with hn | hn
    · interval_cases n <;> simp [β0]
    · split_ifs <;> simp only [zero_add, add_zero] <;>
        first | omega | (congr 1; omega) | exact F2 n hn (by omega)
  have hD : mk (fun n => (n : ZMod 3) * β n) = X * expand 3 three_ne G1 - X ^ 2 * expand 3 three_ne G2 := by
    ext n
    simp only [map_sub, coeff_mk, cE, cX1, cX2, G1, G2]
    have hc : (n : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod n 3).symm
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h | h | h
    · rw [hc, h]
      rcases Nat.lt_or_ge n 3 with hn | hn
      · interval_cases n <;> simp_all
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
    · rw [hc, h, if_neg (by omega), if_pos (by omega)]
      rcases Nat.lt_or_ge n 2 with hn | hn
      · interval_cases n <;> simp_all
      · rw [if_neg (by omega), if_neg (by omega)]; simp only [Nat.cast_one, one_mul, sub_zero]; congr 1; omega
    · rw [hc, h, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp only [zero_sub]
      have : ((2 : ℕ) : ZMod 3) = -1 := by decide
      rw [this, neg_one_mul]; congr 2; omega
  have hR : mk (fun n => (n : ZMod 3) * β n) = mk α * mk β := by
    ext n; rw [coeff_mul, coeff_mk, ← R n]; simp [coeff_mk]
  have key : expand 3 three_ne (G0 + X * G2) + X * expand 3 three_ne (1 + G0 * G1 - G1) + X ^ 2 * expand 3 three_ne (G1 + G0 * G2 + G2) = 0 := by
    have hE := hR
    rw [hD, hA, hB] at hE
    simp only [map_add, map_mul, map_sub, map_one, expand_X]
    linear_combination -hE
  obtain ⟨eA, eB, eC⟩ := split3 _ _ _ key
  have hG : G0 = X + expand 3 three_ne G0 := by
    rw [← frob3]
    linear_combination (1 - G0 ^ 2) * eA - X * (1 - G0) * eC - X * eB
  have hc : ∀ m, coeff m G0 = if ∃ j, m = 3 ^ j then 1 else 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp only [G0, coeff_mk, mul_zero, α0]
        rw [if_neg]; rintro ⟨j, hj⟩; exact absurd hj.symm (by positivity)
      rw [hG, map_add, coeff_X, cE]
      by_cases h3 : 3 ∣ m
      · obtain ⟨t, rfl⟩ := h3
        rw [if_neg (by omega), if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by norm_num), zero_add,
          ih t (by omega)]
        simp only [pow3_iff]
      · rw [if_neg h3, add_zero]
        simp only [pow3_ndvd m h3]
  intro n
  by_cases h3 : 3 ∣ n
  · obtain ⟨t, rfl⟩ := h3
    have := hc t
    simp only [G0, coeff_mk] at this
    rw [this]; simp only [pow3_iff]
  · rw [pow3_ndvd n h3]
    by_cases h1 : n = 1
    · subst h1; simp [α1]
    · rw [if_neg h1, F1 n (by omega) h3]


theorem prelim (a : ℕ → ℤ) (h1 : a 1 = 1)
    (hrec : ∀ n : ℕ, 2 ≤ n →
        (a n : ℚ) = ((4 * n ^ 2 - 1 : ℕ) : ℚ) *
          ((a (n - 1) : ℚ) +
            ∑ k ∈ Finset.Icc 2 (n - 1),
              (a (n - k) : ℚ) * (a k : ℚ) * (4 * (k : ℚ)) / ((4 * k ^ 2 - 1 : ℕ) : ℚ))) :
    ∃ s b : ℕ → ℤ, (∀ k, 2 ≤ k → a k = ((4 * k ^ 2 - 1 : ℕ) : ℤ) * s k) ∧
      (b = fun k => if k = 0 then 1 else if k = 1 then 1 else 4 * k * s k) ∧
      (∀ n : ℕ, 1 ≤ n → (n : ℤ) * b n = ∑ k ∈ Finset.range n, a (n - k) * b k) ∧
      (∀ k, 1 ≤ k → 0 < 4 * k ^ 2 - 1) := by
  set s : ℕ → ℤ := fun k => a k / ((4 * k ^ 2 - 1 : ℕ) : ℤ) with hs_def
  have Dpos : ∀ k : ℕ, 1 ≤ k → 0 < 4 * k ^ 2 - 1 := fun k hk => by
    have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
    omega
  -- integrality: every term of the recurrence is an integer
  have hint : ∀ n, 2 ≤ n → a n = ((4 * n ^ 2 - 1 : ℕ) : ℤ) *
      (a (n - 1) + ∑ k ∈ Finset.Icc 2 (n - 1), a (n - k) * (4 * (k : ℤ)) * s k) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have hk : ∀ k ∈ Finset.Icc 2 (n - 1), a k = ((4 * k ^ 2 - 1 : ℕ) : ℤ) * s k := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have e := ih k (by omega) hk.1
        have hD : ((4 * k ^ 2 - 1 : ℕ) : ℤ) ≠ 0 := by
          have := Dpos k (by omega); omega
        simp only [hs_def]
        rw [e, Int.mul_ediv_cancel_left _ hD]
      have hq := hrec n hn
      apply Int.cast_injective (α := ℚ)
      rw [hq]
      push_cast
      congr 2
      apply Finset.sum_congr rfl
      intro k hkm
      rw [hk k hkm]
      have hD : ((4 * k ^ 2 - 1 : ℕ) : ℚ) ≠ 0 := by
        have := Dpos k (by rw [Finset.mem_Icc] at hkm; omega)
        exact_mod_cast this.ne'
      push_cast
      field_simp
  have hs : ∀ k, 2 ≤ k → a k = ((4 * k ^ 2 - 1 : ℕ) : ℤ) * s k := by
    intro k hk
    have e := hint k hk
    have hD : ((4 * k ^ 2 - 1 : ℕ) : ℤ) ≠ 0 := by
      have := Dpos k (by omega); omega
    have : s k = a (k - 1) + ∑ j ∈ Finset.Icc 2 (k - 1), a (k - j) * (4 * (j : ℤ)) * s j := by
      simp only [hs_def]; rw [e, Int.mul_ediv_cancel_left _ hD]
    rw [this]; exact e
  set b : ℕ → ℤ := fun k => if k = 0 then 1 else if k = 1 then 1 else 4 * k * s k with hb_def
  -- the logarithmic-derivative relation n b(n) = ∑_{k<n} a(n-k) b(k)
  have hrel : ∀ n : ℕ, 1 ≤ n → (n : ℤ) * b n = ∑ k ∈ Finset.range n, a (n - k) * b k := by
    intro n hn
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n; simp [hb_def, h1]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have e := hint (m + 2) h
    have es := hs (m + 2) h
    have hD : ((4 * (m + 2) ^ 2 - 1 : ℕ) : ℤ) ≠ 0 := by
      have := Dpos (m + 2) (by omega); omega
    have hsT : s (m + 2) = a (m + 2 - 1) +
        ∑ j ∈ Finset.Icc 2 (m + 2 - 1), a (m + 2 - j) * (4 * (j : ℤ)) * s j := by
      simp only [hs_def]; rw [e, Int.mul_ediv_cancel_left _ hD]
    have hIcc : ∑ j ∈ Finset.Icc 2 (m + 2 - 1), a (m + 2 - j) * (4 * (j : ℤ)) * s j =
        ∑ k ∈ Finset.range m, a (m + 2 - (k + 2)) * b (k + 2) := by
      rw [show Finset.Icc 2 (m + 2 - 1) = Finset.Ico 2 (m + 2) by ext; simp; omega,
        Finset.sum_Ico_eq_sum_range, show m + 2 - 2 = m by omega]
      apply Finset.sum_congr rfl
      intro k _
      simp only [hb_def, show k + 2 ≠ 0 by omega, show k + 2 ≠ 1 by omega, if_false]
      rw [show 2 + k = k + 2 by omega]; push_cast; ring
    have hDc : ((4 * (m + 2) ^ 2 - 1 : ℕ) : ℤ) = 4 * ((m : ℤ) + 2) ^ 2 - 1 := by
      have : 1 ≤ 4 * (m + 2) ^ 2 := by have := Dpos (m + 2) (by omega); omega
      push_cast [Nat.cast_sub this]; ring
    simp only [hb_def, show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, if_false, if_true,
      show (0 : ℕ) + 1 ≠ 0 by omega, show (0 : ℕ) + 1 = 1 by omega] at hIcc ⊢
    rw [← hIcc, Nat.sub_zero, es, hDc]
    push_cast
    rw [show m + 2 - 1 = m + 1 by omega] at hsT
    linear_combination hsT
  exact ⟨s, b, hs, hb_def, hrel, Dpos⟩

open Classical in
theorem mod3 (a : ℕ → ℤ) (h1 : a 1 = 1)
    (hrec : ∀ n : ℕ, 2 ≤ n →
        (a n : ℚ) = ((4 * n ^ 2 - 1 : ℕ) : ℚ) *
          ((a (n - 1) : ℚ) +
            ∑ k ∈ Finset.Icc 2 (n - 1),
              (a (n - k) : ℚ) * (a k : ℚ) * (4 * (k : ℚ)) / ((4 * k ^ 2 - 1 : ℕ) : ℚ))) :
    ∀ n : ℕ, 1 ≤ n →
      (a n ≡ 1 [ZMOD 3] ↔ ∃ j : ℕ, n = 3 ^ j) ∧ ((¬ ∃ j : ℕ, n = 3 ^ j) → (3 : ℤ) ∣ a n) := by
  obtain ⟨s, b, hs, hb_def, hrel, Dpos⟩ := prelim a h1 hrec
  have z3 : ∀ n : ℕ, ¬ 3 ∣ n → (n : ZMod 3) ≠ 0 := fun n h hz =>
    h ((ZMod.natCast_eq_zero_iff n 3).mp hz)
  set α : ℕ → ZMod 3 := fun n => if n = 0 then 0 else (a n : ZMod 3) with hα
  set β : ℕ → ZMod 3 := fun n => (b n : ZMod 3) with hβ
  have F1 : ∀ n, 2 ≤ n → ¬ 3 ∣ n → α n = 0 := by
    intro n hn h3
    have hz := z3 n h3
    have h1' : 1 ≤ 4 * n ^ 2 := by have := Dpos n (by omega); omega
    simp only [hα, show n ≠ 0 by omega, if_false]
    rw [hs n hn]
    push_cast [Nat.cast_sub h1']
    have : ∀ x : ZMod 3, x ≠ 0 → 4 * x ^ 2 - 1 = 0 := by decide
    rw [this _ hz, zero_mul]
  have F2 : ∀ n, 3 ≤ n → 3 ∣ n → β n = 0 := by
    intro n hn h3
    have hz : (n : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff n 3).mpr h3
    simp only [hβ, hb_def, show n ≠ 0 by omega, show n ≠ 1 by omega, if_false]
    push_cast
    rw [hz]; ring
  have R : ∀ n, ∑ p ∈ antidiagonal n, α p.1 * β p.2 = n * β n := by
    intro n
    rw [← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => α j * β i) n, Finset.sum_range_succ]
    simp only [Nat.sub_self, hα, if_true, zero_mul, add_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have := congrArg (Int.cast (R := ZMod 3)) (hrel n hn)
    push_cast at this
    rw [hβ, this]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [show n - k ≠ 0 by omega, if_false]
  have hcore := core α β (by simp [hα]) (by simp [hα, h1]) (by simp [hβ, hb_def]) F1 F2 R
  intro n hn
  have hv : (a n : ZMod 3) = if ∃ j : ℕ, n = 3 ^ j then 1 else 0 := by
    have := hcore n
    simp only [hα, show n ≠ 0 by omega, if_false] at this
    exact this
  have e1 : a n ≡ 1 [ZMOD 3] ↔ (a n : ZMod 3) = 1 := by
    have := ZMod.intCast_eq_intCast_iff (a n) 1 3
    rw [Int.cast_one] at this
    exact_mod_cast this.symm
  have e0 : (3 : ℤ) ∣ a n ↔ (a n : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).symm
  rw [e1, e0, hv]
  by_cases hp : ∃ j : ℕ, n = 3 ^ j
  · simp [hp]
  · simp only [hp, if_false, not_false_eq_true, true_implies, iff_false, and_true]
    decide


theorem lgf (a : ℕ → ℤ) (h1 : a 1 = 1)
    (hrec : ∀ n : ℕ, 2 ≤ n →
        (a n : ℚ) = ((4 * n ^ 2 - 1 : ℕ) : ℚ) *
          ((a (n - 1) : ℚ) +
            ∑ k ∈ Finset.Icc 2 (n - 1),
              (a (n - k) : ℚ) * (a k : ℚ) * (4 * (k : ℚ)) / ((4 * k ^ 2 - 1 : ℕ) : ℚ))) :
    PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ) / n) =
      PowerSeries.logOf (1 + PowerSeries.X + PowerSeries.mk fun n =>
        if 2 ≤ n then 4 * (n : ℚ) / (4 * (n : ℚ) ^ 2 - 1) * a n else 0) := by
  obtain ⟨s, b, hs, hb_def, hrel, Dpos⟩ := prelim a h1 hrec
  set B : PowerSeries ℚ := 1 + X + PowerSeries.mk fun n =>
    if 2 ≤ n then 4 * (n : ℚ) / (4 * (n : ℚ) ^ 2 - 1) * a n else 0 with hB
  have hBb : B = PowerSeries.mk fun n => (b n : ℚ) := by
    ext n
    simp only [hB, map_add, coeff_one, coeff_X, coeff_mk, hb_def]
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · rw [if_neg (by omega), if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega), hs n h]
      have hD : (4 * (n : ℚ) ^ 2 - 1) ≠ 0 := by
        have := Dpos n (by omega)
        have h' : ((4 * n ^ 2 - 1 : ℕ) : ℚ) = 4 * (n : ℚ) ^ 2 - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [← h']; exact_mod_cast this.ne'
      have h' : ((4 * n ^ 2 - 1 : ℕ) : ℚ) = 4 * (n : ℚ) ^ 2 - 1 := by
        rw [Nat.cast_sub (by have := Dpos n (by omega); omega)]; push_cast; ring
      push_cast [h']
      field_simp
      ring
  have hBc : constantCoeff B = 1 := by
    rw [hBb, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, hb_def]; simp
  have hsub : HasSubst (B - 1) := HasSubst.of_constantCoeff_zero' (by simp [hBc])
  -- the geometric series times (1 + X) is one, so after substitution it inverts B
  have hgeo : (PowerSeries.mk fun n => algebraMap ℚ ℚ ((-1 : ℚ) ^ n)) * (1 + X) = 1 := by
    ext n
    rw [mul_add, mul_one, map_add, coeff_mk, coeff_one]
    rcases n with _ | n
    · simp
    · rw [mul_comm, coeff_succ_X_mul, coeff_mk]; simp [pow_succ]
  have hG : ((PowerSeries.mk fun n => algebraMap ℚ ℚ ((-1 : ℚ) ^ n)).subst (B - 1)) * B = 1 := by
    have := congrArg (fun f => f.subst (B - 1)) hgeo
    rw [← coe_substAlgHom hsub, map_mul, map_add, map_one, coe_substAlgHom hsub, subst_X hsub] at this
    simpa using this
  -- the relation L' * B = B'
  have hLB : d⁄dX ℚ (PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ) / n)) * B = d⁄dX ℚ B := by
    ext n
    rw [coeff_mul, coeff_derivative, hBb, coeff_mk]
    have hr := congrArg (Int.cast (R := ℚ)) (hrel (n + 1) (by omega))
    push_cast at hr
    rw [mul_comm, hr, ← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff j (d⁄dX ℚ (PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ) / n))) *
        coeff i (PowerSeries.mk fun n => (b n : ℚ))) n]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [coeff_derivative, coeff_mk, coeff_mk, if_neg (by omega)]
    have : (n - k + 1 : ℕ) = n + 1 - k := by omega
    rw [this]
    have hne : ((n + 1 - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show n + 1 - k ≠ 0 by omega)
    rw [show ((n - k : ℕ) : ℚ) + 1 = ((n + 1 - k : ℕ) : ℚ) by rw [← this]; push_cast; ring]
    field_simp
  apply derivative.ext
  · rw [logOf_eq, derivative_subst hsub, deriv_log, map_sub, Derivation.map_one_eq_zero, sub_zero, ← hLB]
    linear_combination (-(d⁄dX ℚ (PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ) / n)))) * hG
  · rw [constantCoeff_logOf hBc, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp


theorem lgf_conv (a : ℕ → ℤ)
    (hL : PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ) / n) =
      PowerSeries.logOf (1 + PowerSeries.X + PowerSeries.mk fun n =>
        if 2 ≤ n then 4 * (n : ℚ) / (4 * (n : ℚ) ^ 2 - 1) * a n else 0)) :
    a 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n →
        (a n : ℚ) = ((4 * n ^ 2 - 1 : ℕ) : ℚ) *
          ((a (n - 1) : ℚ) +
            ∑ k ∈ Finset.Icc 2 (n - 1),
              (a (n - k) : ℚ) * (a k : ℚ) * (4 * (k : ℚ)) / ((4 * k ^ 2 - 1 : ℕ) : ℚ)) := by
  set Bf : ℕ → ℚ := fun n => if n = 0 then 1 else if n = 1 then 1 else
    4 * (n : ℚ) / (4 * (n : ℚ) ^ 2 - 1) * a n with hBf
  set B : PowerSeries ℚ := 1 + X + PowerSeries.mk fun n =>
    if 2 ≤ n then 4 * (n : ℚ) / (4 * (n : ℚ) ^ 2 - 1) * a n else 0 with hB
  have hBb : B = PowerSeries.mk Bf := by
    ext n
    simp only [hB, hBf, map_add, coeff_one, coeff_X, coeff_mk]
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · rw [if_neg (by omega), if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega)]; ring
  have hBc : constantCoeff B = 1 := by
    rw [hBb, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, hBf]; simp
  have hsub : HasSubst (B - 1) := HasSubst.of_constantCoeff_zero' (by simp [hBc])
  have hgeo : (PowerSeries.mk fun n => algebraMap ℚ ℚ ((-1 : ℚ) ^ n)) * (1 + X) = 1 := by
    ext n
    rw [mul_add, mul_one, map_add, coeff_mk, coeff_one]
    rcases n with _ | n
    · simp
    · rw [mul_comm, coeff_succ_X_mul, coeff_mk]; simp [pow_succ]
  have hG : ((PowerSeries.mk fun n => algebraMap ℚ ℚ ((-1 : ℚ) ^ n)).subst (B - 1)) * B = 1 := by
    have := congrArg (fun f => f.subst (B - 1)) hgeo
    rw [← coe_substAlgHom hsub, map_mul, map_add, map_one, coe_substAlgHom hsub, subst_X hsub] at this
    simpa using this
  set L : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ) / n) with hLdef
  have hd : d⁄dX ℚ L = ((PowerSeries.mk fun n => algebraMap ℚ ℚ ((-1 : ℚ) ^ n)).subst (B - 1)) *
      d⁄dX ℚ B := by
    rw [hL, logOf_eq, derivative_subst hsub, deriv_log, map_sub, Derivation.map_one_eq_zero, sub_zero]
  have hLB : d⁄dX ℚ L * B = d⁄dX ℚ B := by
    rw [hd]; linear_combination (d⁄dX ℚ B) * hG
  -- coefficient form: ∑_{k ≤ n} a(n+1-k) B_k = (n+1) B_{n+1}
  have hc : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (a (n + 1 - k) : ℚ) * Bf k = ((n : ℚ) + 1) * Bf (n + 1) := by
    intro n
    have := congrArg (coeff n) hLB
    rw [coeff_mul, coeff_derivative, hBb, coeff_mk, ← Finset.Nat.sum_antidiagonal_swap] at this
    simp only [Prod.fst_swap, Prod.snd_swap] at this
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff j (d⁄dX ℚ L) * coeff i (PowerSeries.mk Bf)) n] at this
    rw [mul_comm, ← this]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [coeff_derivative, hLdef, coeff_mk, coeff_mk, if_neg (by omega)]
    have e : (n - k + 1 : ℕ) = n + 1 - k := by omega
    rw [e]
    have hne : ((n + 1 - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show n + 1 - k ≠ 0 by omega)
    rw [show ((n - k : ℕ) : ℚ) + 1 = ((n + 1 - k : ℕ) : ℚ) by rw [← e]; push_cast; ring]
    field_simp
  refine ⟨?_, ?_⟩
  · have := hc 0
    simp [hBf] at this
    exact_mod_cast this
  · intro N hN
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    have h := hc (m + 1)
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
    have hD : (4 * ((m + 2 : ℕ) : ℚ) ^ 2 - 1) ≠ 0 := by
      have : (1 : ℚ) ≤ ((m + 2 : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ m + 2 by omega)
      nlinarith
    have hDc : ((4 * (m + 2) ^ 2 - 1 : ℕ) : ℚ) = 4 * ((m + 2 : ℕ) : ℚ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
    have hIcc : ∑ k ∈ Finset.Icc 2 (m + 2 - 1),
        (a (m + 2 - k) : ℚ) * (a k : ℚ) * (4 * (k : ℚ)) / ((4 * k ^ 2 - 1 : ℕ) : ℚ) =
        ∑ k ∈ Finset.range m, (a (m + 1 + 1 - (k + 1 + 1)) : ℚ) * Bf (k + 1 + 1) := by
      rw [show Finset.Icc 2 (m + 2 - 1) = Finset.Ico 2 (m + 2) by ext; simp; omega,
        Finset.sum_Ico_eq_sum_range, show m + 2 - 2 = m by omega]
      apply Finset.sum_congr rfl
      intro k _
      simp only [hBf, show k + 1 + 1 ≠ 0 by omega, show k + 1 + 1 ≠ 1 by omega, if_false]
      have hk1 : 1 ≤ 4 * (2 + k) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [Nat.cast_sub hk1, show m + 1 + 1 - (k + 1 + 1) = m + 2 - (2 + k) by omega,
        show k + 1 + 1 = 2 + k by omega]
      have hD' : (4 * ((2 + k : ℕ) : ℚ) ^ 2 - 1) ≠ 0 := by
        have : (1 : ℚ) ≤ ((2 + k : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ 2 + k by omega)
        nlinarith
      push_cast at hD' ⊢
      field_simp
    rw [hDc, hIcc]
    generalize hS : ∑ k ∈ Finset.range m, (a (m + 1 + 1 - (k + 1 + 1)) : ℚ) * Bf (k + 1 + 1) = S at h ⊢
    have b0 : Bf 0 = 1 := by simp [hBf]
    have b1 : Bf (0 + 1) = 1 := by simp [hBf]
    have b2 : Bf (m + 1 + 1) = 4 * ((m + 2 : ℕ) : ℚ) / (4 * ((m + 2 : ℕ) : ℚ) ^ 2 - 1) * a (m + 2) := by
      simp only [hBf, show m + 1 + 1 ≠ 0 by omega, show m + 1 + 1 ≠ 1 by omega, if_false]
    rw [b0, b1, b2, show m + 1 + 1 - (0 + 1) = m + 2 - 1 by omega, show m + 1 + 1 - 0 = m + 2 by omega] at h
    have hx : ((m + 1 : ℕ) : ℚ) + 1 = ((m + 2 : ℕ) : ℚ) := by push_cast; ring
    rw [hx] at h
    set x : ℚ := ((m + 2 : ℕ) : ℚ)
    have key : x * (4 * x / (4 * x ^ 2 - 1) * a (m + 2)) * (4 * x ^ 2 - 1) = 4 * x ^ 2 * a (m + 2) := by
      have e : 4 * x / (4 * x ^ 2 - 1) * (4 * x ^ 2 - 1) = 4 * x := div_mul_cancel₀ _ hD
      linear_combination (x * a (m + 2)) * e
    linear_combination (-(4 * x ^ 2 - 1)) * h - key


end A396846c2New

theorem OMA.solution : type_of% @OMA.S_oeis_a396846_c2.main :=
  ⟨A396846c2Proof.parent_main, A396846c2New.mod3,
    fun a => ⟨fun h => A396846c2New.lgf a h.1 h.2, A396846c2New.lgf_conv a⟩⟩
