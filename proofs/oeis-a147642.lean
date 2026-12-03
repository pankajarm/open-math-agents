import OMAStatements.S_oeis_a147642
import Mathlib

namespace OMA.W226

open OMA.S_oeis_a147642

def PL : ℕ := 8709668761379269784034173446876636639594408083936553641753483991897255703964943107588335040121154680170867105541177741204814011615930342030904704147856733048115934632145172739949220591246493529224396454328521288726490

theorem hPL : primorial 529 = PL := by decide +kernel

def Dv (n : ℕ) : ℕ := Nat.gcd n PL * (n / Nat.gcd n (PL ^ 18))

def chkR (C T lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (Nat.gcd (lo + k) (C - (lo + k)) != 1 || T ≤ Dv (lo + k) * Dv (C - (lo + k))) &&
      chkR C T lo k

def chkB (C T lo s : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => chkR C T (lo + j * s) s && chkB C T lo s j

theorem chkR_spec (C T lo : ℕ) : ∀ k, chkR C T lo k = true → ∀ A, lo ≤ A → A < lo + k →
    Nat.gcd A (C - A) = 1 → T ≤ Dv A * Dv (C - A) := by
  intro k
  induction k with
  | zero => intro _ A h1 h2; omega
  | succ k ih =>
    intro h A h1 h2 hg
    simp only [chkR, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    rcases Nat.lt_or_ge A (lo + k) with h3 | h3
    · exact ih h.2 A h1 h3 hg
    · have : A = lo + k := by omega
      subst this
      rcases h.1 with h4 | h4
      · exact absurd hg h4
      · exact h4

theorem chkB_spec (C T lo s : ℕ) : ∀ n, chkB C T lo s n = true → ∀ A, lo ≤ A → A < lo + n * s →
    Nat.gcd A (C - A) = 1 → T ≤ Dv A * Dv (C - A) := by
  intro n
  induction n with
  | zero => intro _ A h1 h2; simp at h2; omega
  | succ j ih =>
    intro h A h1 h2 hg
    simp only [chkB, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge A (lo + j * s) with h3 | h3
    · exact ih h.2 A h1 h3 hg
    · exact chkR_spec C T (lo + j * s) s h.1 A h3 (by rw [Nat.succ_mul] at h2; omega) hg

theorem sqf_le_rad {d n : ℕ} (hn : n ≠ 0) (hd : Squarefree d) (hdn : d ∣ n) : d ≤ rad n := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  unfold rad
  apply Finset.prod_le_prod_of_subset_of_one_le' (Nat.primeFactors_mono hdn hn)
  intro i hi _
  exact (Nat.prime_of_mem_primeFactors hi).one_lt.le

theorem D_le (n : ℕ) (h0 : 0 < n) (h1 : n < 279841) : Dv n ≤ rad n := by
  have hPLsq : Squarefree PL := hPL ▸ squarefree_primorial 529
  set g := Nat.gcd n (PL ^ 18) with hgdef
  set a := Nat.gcd n PL with hadef
  have hg : g ∣ n := Nat.gcd_dvd_left _ _
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ h0
  set h := n / g with hhdef
  have hn : g * h = n := Nat.mul_div_cancel' hg
  have K : ∀ p, p.Prime → p ∣ h → ¬ p ∣ PL := by
    intro p hp hph hpP
    set e := n.factorization p
    have he1 : p ^ e ∣ n := Nat.ordProj_dvd n p
    have he2 : p ^ e ≤ n := Nat.le_of_dvd h0 he1
    have he3 : e ≤ 18 := by
      by_contra hc
      have : p ^ 19 ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
      have : 2 ^ 19 ≤ p ^ 19 := Nat.pow_le_pow_left hp.two_le 19
      omega
    have he4 : p ^ e ∣ g := Nat.dvd_gcd he1
      (dvd_trans (pow_dvd_pow p he3) (pow_dvd_pow_of_dvd hpP 18))
    have : p ^ (e + 1) ∣ n := by
      rw [← hn, pow_succ]; exact mul_dvd_mul he4 hph
    exact Nat.pow_succ_factorization_not_dvd h0.ne' hp this
  have hsqh : Squarefree h := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hph : p ∣ h := dvd_trans (dvd_mul_right p p) hpp
    have h529 : ¬ p ≤ 529 := fun hle => K p hp hph (hPL ▸ (hp.dvd_primorial_iff).2 hle)
    have hhpos : 0 < h := by
      rcases Nat.eq_zero_or_pos h with h' | h'
      · rw [h', mul_zero] at hn; omega
      · exact h'
    have : p * p ≤ h := Nat.le_of_dvd hhpos hpp
    have : h ≤ n := by rw [← hn]; exact Nat.le_mul_of_pos_left h hgpos
    nlinarith
  have hsqa : Squarefree a := hPLsq.squarefree_of_dvd (Nat.gcd_dvd_right _ _)
  have hcop : Nat.Coprime a h := Nat.coprime_of_dvd fun k hk hka hkh =>
    K k hk hkh (dvd_trans hka (Nat.gcd_dvd_right _ _))
  have hag : a ∣ g := Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_pow_self PL (by norm_num)))
  have hdiv : a * h ∣ n := by rw [← hn]; exact mul_dvd_mul_right hag h
  exact sqf_le_rad h0.ne' (Nat.squarefree_mul_iff.2 ⟨hcop, hsqa, hsqh⟩) hdiv

theorem rad_mul {a b : ℕ} (hc : Nat.Coprime a b) : rad (a * b) = rad a * rad b := by
  unfold rad
  rw [Nat.Coprime.primeFactors_mul hc, Finset.prod_union hc.disjoint_primeFactors]

theorem rad_pp {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) : rad (p ^ k) = p := by
  unfold rad
  rw [Nat.primeFactors_prime_pow hk hp, Finset.prod_singleton]

theorem rad_pair {A B k : ℕ} (hk : 1 ≤ k) (hp : IsPair A B (23 ^ k)) :
    rad (A * B * (A + B)) = rad A * rad B * 23 := by
  obtain ⟨hA, hB, hs, hc⟩ := hp
  have h1 : Nat.Coprime A (A + B) := by
    rw [add_comm]; exact Nat.coprime_add_self_right.2 hc
  have h2 : Nat.Coprime B (A + B) := Nat.coprime_add_self_right.2 hc.symm
  have h3 : Nat.Coprime (A * B) (A + B) := Nat.Coprime.mul_left h1 h2
  rw [rad_mul h3, rad_mul hc, hs, rad_pp (by norm_num) (by omega)]

theorem bnd {A B C T : ℕ} (hC : C ≤ 279841)
    (hchk : ∀ A, 1 ≤ A → A < C → Nat.gcd A (C - A) = 1 → T ≤ Dv A * Dv (C - A))
    (hp : IsPair A B C) : T ≤ rad A * rad B := by
  obtain ⟨hA, hB, hs, hc⟩ := hp
  have hBC : B = C - A := by omega
  have := hchk A hA (by omega) (by rw [← hBC]; exact hc)
  rw [← hBC] at this
  exact this.trans (Nat.mul_le_mul (D_le A hA (by omega)) (D_le B hB (by omega)))

theorem merit_eq {A B x : ℕ} (h : A + B = 23 ^ x) :
    merit A B = (x : ℝ) * Real.log 23 / Real.log (rad (A * B * (A + B)) : ℝ) := by
  unfold merit
  rw [h]
  push_cast
  rw [Real.log_pow]

theorem merit_cmp {A B A' B' x y R R' : ℕ} (h : A + B = 23 ^ x) (h' : A' + B' = 23 ^ y)
    (hR : rad (A * B * (A + B)) = R) (hR' : rad (A' * B' * (A' + B')) = R')
    (h2 : 2 ≤ R) (h2' : 2 ≤ R') :
    (R ^ y < R' ^ x → merit A' B' < merit A B) ∧ (R ^ y ≤ R' ^ x → merit A' B' ≤ merit A B) := by
  rw [merit_eq h, merit_eq h', hR, hR']
  have l23 : 0 < Real.log 23 := Real.log_pos (by norm_num)
  have lR : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast h2)
  have lR' : 0 < Real.log (R' : ℝ) := Real.log_pos (by exact_mod_cast h2')
  have pR : (0 : ℝ) < (R : ℝ) ^ y := by positivity
  rw [div_lt_div_iff₀ lR' lR, div_le_div_iff₀ lR' lR]
  constructor
  · intro hlt
    have hc : (R : ℝ) ^ y < (R' : ℝ) ^ x := by exact_mod_cast hlt
    have := Real.log_lt_log pR hc
    rw [Real.log_pow, Real.log_pow] at this
    nlinarith
  · intro hle
    have hc : (R : ℝ) ^ y ≤ (R' : ℝ) ^ x := by exact_mod_cast hle
    have := Real.log_le_log pR hc
    rw [Real.log_pow, Real.log_pow] at this
    nlinarith

theorem c1 : ∀ A, 1 ≤ A → A < 23 → Nat.gcd A (23 - A) = 1 → 2 ≤ Dv A * Dv (23 - A) :=
  chkB_spec 23 2 1 22 1 (by decide +kernel)
theorem c2 : ∀ A, 1 ≤ A → A < 529 → Nat.gcd A (529 - A) = 1 → 13 ≤ Dv A * Dv (529 - A) :=
  chkB_spec 529 13 1 528 1 (by decide +kernel)
theorem c3 : ∀ A, 1 ≤ A → A < 12167 → Nat.gcd A (12167 - A) = 1 →
    14 ≤ Dv A * Dv (12167 - A) :=
  chkB_spec 12167 14 1 12166 1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
theorem c4b : chkB 279841 3558 1 9995 28 = true := by decide +kernel

theorem c4 : ∀ A, 1 ≤ A → A < 279841 → Nat.gcd A (279841 - A) = 1 →
    3558 ≤ Dv A * Dv (279841 - A) :=
  fun A h1 h2 => chkB_spec 279841 3558 1 9995 28 c4b A h1 (by omega)

theorem lowR {A B k T : ℕ} (hk : 1 ≤ k) (hp : IsPair A B (23 ^ k))
    (hT : T ≤ rad A * rad B) : T * 23 ≤ rad (A * B * (A + B)) := by
  rw [rad_pair hk hp]; exact Nat.mul_le_mul_right 23 hT

theorem low (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 4) {A B : ℕ} (hp : IsPair A B (23 ^ y)) :
    (y = 1 → 46 ≤ rad (A * B * (A + B))) ∧ (y = 2 → 299 ≤ rad (A * B * (A + B))) ∧
    (y = 3 → 322 ≤ rad (A * B * (A + B))) ∧ (y = 4 → 81834 ≤ rad (A * B * (A + B))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hy <;> subst hy
  · exact lowR h1 hp (bnd (by norm_num) c1 hp)
  · exact lowR h1 hp (bnd (by norm_num) c2 hp)
  · exact lowR h1 hp (bnd (by norm_num) c3 hp)
  · exact lowR h1 hp (bnd (by norm_num) c4 hp)

theorem r2 : rad (17 * 512 * (17 + 512)) = 782 := by
  rw [show 17 * 512 * (17 + 512) = (17 * 2 ^ 9) * 23 ^ 2 by norm_num,
    rad_mul (by norm_num), rad_mul (by norm_num), rad_pp (by norm_num) (by norm_num),
    rad_pp (by norm_num) (by norm_num), show (17 : ℕ) = 17 ^ 1 by norm_num,
    rad_pp (by norm_num) (by norm_num)]

theorem r3 : rad (162 * 12005 * (162 + 12005)) = 4830 := by
  rw [show 162 * 12005 * (162 + 12005) = ((2 ^ 1 * 3 ^ 4) * (5 ^ 1 * 7 ^ 4)) * 23 ^ 3 by norm_num,
    rad_mul (by norm_num), rad_mul (by norm_num), rad_mul (by norm_num), rad_mul (by norm_num),
    rad_pp (by norm_num) (by norm_num), rad_pp (by norm_num) (by norm_num),
    rad_pp (by norm_num) (by norm_num), rad_pp (by norm_num) (by norm_num),
    rad_pp (by norm_num) (by norm_num)]

theorem r5 : rad (2 * 6436341 * (2 + 6436341)) = 15042 := by
  rw [show 2 * 6436341 * (2 + 6436341) = ((2 ^ 1 * 3 ^ 10) * 109 ^ 1) * 23 ^ 5 by norm_num,
    rad_mul (by norm_num), rad_mul (by norm_num), rad_mul (by norm_num),
    rad_pp (by norm_num) (by norm_num), rad_pp (by norm_num) (by norm_num),
    rad_pp (by norm_num) (by norm_num), rad_pp (by norm_num) (by norm_num)]

theorem rec1 : IsRecord 1 :=
  ⟨le_refl 1, 1, 22, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    fun y h1 h2 => by omega⟩

theorem rec2 : IsRecord 2 := by
  refine ⟨by norm_num, 17, 512, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro y h1 h2 A B hp
  have hy : y = 1 := by omega
  subst hy
  have hl := (low 1 le_rfl (by norm_num) hp).1 rfl
  exact (merit_cmp (x := 2) (by norm_num) hp.2.2.1 r2 rfl (by norm_num) (by omega)).1
    (by calc 782 ^ 1 < 46 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left hl 2)

theorem rec3 : IsRecord 3 := by
  refine ⟨by norm_num, 162, 12005, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro y h1 h2 A B hp
  have hl := low y h1 (by omega) hp
  interval_cases y
  · exact (merit_cmp (x := 3) (by norm_num) hp.2.2.1 r3 rfl (by norm_num) (by omega)).1
      (by calc 4830 ^ 1 < 46 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left (hl.1 rfl) 3)
  · exact (merit_cmp (x := 3) (by norm_num) hp.2.2.1 r3 rfl (by norm_num) (by omega)).1
      (by calc 4830 ^ 2 < 299 ^ 3 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left (hl.2.1 rfl) 3)

theorem rec5 : IsRecord 5 := by
  refine ⟨by norm_num, 2, 6436341, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro y h1 h2 A B hp
  have hl := low y h1 (by omega) hp
  interval_cases y
  · exact (merit_cmp (x := 5) (by norm_num) hp.2.2.1 r5 rfl (by norm_num) (by omega)).1
      (by calc 15042 ^ 1 < 46 ^ 5 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left (hl.1 rfl) 5)
  · exact (merit_cmp (x := 5) (by norm_num) hp.2.2.1 r5 rfl (by norm_num) (by omega)).1
      (by calc 15042 ^ 2 < 299 ^ 5 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left (hl.2.1 rfl) 5)
  · exact (merit_cmp (x := 5) (by norm_num) hp.2.2.1 r5 rfl (by norm_num) (by omega)).1
      (by calc 15042 ^ 3 < 322 ^ 5 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left (hl.2.2.1 rfl) 5)
  · exact (merit_cmp (x := 5) (by norm_num) hp.2.2.1 r5 rfl (by norm_num) (by omega)).1
      (by calc 15042 ^ 4 < 81834 ^ 5 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left (hl.2.2.2 rfl) 5)

theorem nrec4 : ¬ IsRecord 4 := by
  rintro ⟨-, A, B, hp, h⟩
  have hl := (low 4 (by norm_num) le_rfl hp).2.2.2 rfl
  have h3 := h 3 (by norm_num) (by norm_num) 162 12005
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have := (merit_cmp (x := 3) (by norm_num) hp.2.2.1 r3 rfl (by norm_num) (by omega)).2
    (by calc 4830 ^ 4 ≤ 81834 ^ 3 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left hl 3)
  linarith

theorem aux : {C : ℕ | (∃ x : ℕ, IsRecord x ∧ C = 23 ^ x) ∧ C ≤ 6436343} =
      ({23, 529, 12167, 6436343} : Set ℕ) := by
  ext C
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hle⟩
    have h1 := hx.1
    have h5 : x ≤ 5 := by
      by_contra hc
      have : 23 ^ 6 ≤ 23 ^ x := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this; omega
    interval_cases x
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · exact absurd hx nrec4
    · right; right; right; rfl
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨1, rec1, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨2, rec2, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨3, rec3, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨5, rec5, by norm_num⟩, by norm_num⟩

end OMA.W226

theorem OMA.solution : type_of% @OMA.S_oeis_a147642.main := OMA.W226.aux
