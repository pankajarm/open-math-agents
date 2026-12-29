import OMAStatements.S_mo_448610_c2

/-!
Proof. Write psi N k = exp(2 pi i k / N) and G N a for the sum of psi N (a x^2) over x < N, so
that the sum of the source is G n (2 j).

1. Odd n, a = 1 (the sign, after Gauss 1811). With Gaussian binomials qb q m k, defined by the
   q-Pascal rule, the alternating sum fq q m of qb q m k over k satisfies
   fq q (m + 2) = (1 - q^(m+1)) fq q m, so fq q (2h) is the product of 1 - q^(2i+1), i < h.
   At q = psi n (-2), n = 2h + 1, the binomials are (-1)^k qb q (2h) k = psi n (k (k + 1)).
   Completing the square turns the sum of psi n (k (k + 1)) into G n 1, and the product becomes
   the product over i < h of psi n (2i+1) - psi n (-(2i+1)) = 2 i sin(2 pi (2i+1) / n).
   The modulus is sqrt n, from G n 1 times its conjugate being n, and the sign comes from
   counting the negative sines. Result: G n 1 = sqrt n for n = 1 mod 4 and i sqrt n for 3 mod 4.
2. Prime p: G p a = (a | p) G p 1, by counting square roots with the quadratic character.
3. G (p p m) a = p G m a when 2a is coprime to p, and G (16 c) a = 2 G (4 c) a for odd a
   (split x = y + (N / d) t and sum over t).
4. G (m n) a = G m (a n) G n (a m) for coprime m, n.
5. Odd n, any a coprime to n: strong induction on n with 2, 3, 4 and quadratic reciprocity for
   the Jacobi symbol give G n a = (a | n) eps n sqrt n, eps n = 1 or i.
6. Even n = 2m: G (2m) (2j) = 2 G m j. For m odd use 5. For m = 2r, r odd, G 2 (odd) = 0. For
   4 | m induct with 3 down to m = 4r or 8r, r odd, and use the values of G 4 and G 8, step 5
   and reciprocity.
-/

namespace OMA.P_mo_448610_c2
open Finset Complex
noncomputable section

def psi (N : ℕ) (k : ℤ) : ℂ := cexp (2 * Real.pi * I * k / N)

lemma psi_std (N : ℕ) [NeZero N] (k : ℤ) : psi N k = ZMod.stdAddChar (k : ZMod N) :=
  (ZMod.stdAddChar_coe k).symm

lemma psi_add (N : ℕ) (k l : ℤ) : psi N (k + l) = psi N k * psi N l := by
  unfold psi; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma psi_zero (N : ℕ) : psi N 0 = 1 := by simp [psi]

lemma psi_scale (d e : ℕ) [NeZero d] [NeZero e] (k : ℤ) : psi (d * e) (e * k) = psi d k := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have he : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne e)
  unfold psi; congr 1; push_cast; field_simp

lemma psi_congr (N : ℕ) [NeZero N] {k l : ℤ} (h : (k : ZMod N) = l) : psi N k = psi N l := by
  rw [psi_std, psi_std, h]

lemma psi_self_mul (N : ℕ) [NeZero N] (k : ℤ) : psi N (N * k) = 1 := by
  rw [psi_std]; simp

lemma psi_pow (N : ℕ) (b : ℤ) (t : ℕ) : psi N (b * t) = psi N b ^ t := by
  unfold psi; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma psi_ne_zero (N : ℕ) (k : ℤ) : psi N k ≠ 0 := Complex.exp_ne_zero _

lemma psi_eq_one_iff (N : ℕ) [NeZero N] (b : ℤ) : psi N b = 1 ↔ (N : ℤ) ∣ b := by
  rw [psi_std, ← (ZMod.stdAddChar (N := N)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

def G (N : ℕ) (a : ℤ) : ℂ := ∑ x ∈ range N, psi N (a * (x : ℤ) ^ 2)

lemma sum_blocks (F : ℕ → ℂ) (e d : ℕ) :
    ∑ x ∈ range (e * d), F x = ∑ t ∈ range d, ∑ y ∈ range e, F (e * t + y) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

lemma orth (N : ℕ) [NeZero N] (b : ℤ) :
    ∑ t ∈ range N, psi N (b * t) = if (N : ℤ) ∣ b then (N : ℂ) else 0 := by
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    rw [sum_congr rfl (fun t _ => by rw [mul_assoc]; exact psi_self_mul N _ :
      ∀ t ∈ range N, psi N (N * c * t) = 1)]
    simp
  · have h1 : psi N b ≠ 1 := fun h1 => h ((psi_eq_one_iff N b).mp h1)
    have h2 : psi N b ^ N = 1 := by rw [← psi_pow, mul_comm]; exact psi_self_mul N b
    have h4 := geom_sum_mul (psi N b) N
    simp_rw [psi_pow]
    have h3 : psi N b - 1 ≠ 0 := sub_ne_zero.mpr h1
    rw [h2, sub_self] at h4
    exact (mul_eq_zero.mp h4).resolve_right h3

lemma sum_range_zmod (N : ℕ) [NeZero N] (F : ZMod N → ℂ) :
    ∑ k ∈ range N, F (k : ZMod N) = ∑ x, F x := by
  refine Finset.sum_nbij' (fun k => (k : ZMod N)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro k _; exact mem_univ _
  · intro x _; exact mem_range.mpr (ZMod.val_lt x)
  · intro k hk; exact ZMod.val_natCast_of_lt (mem_range.mp hk)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro k _; rfl

/-- shift invariance of a full-period sum -/
lemma sum_shift (N : ℕ) (F : ℕ → ℂ) (hF : ∀ k, F (k + N) = F k) (c : ℕ) :
    ∑ x ∈ range N, F (x + c) = ∑ x ∈ range N, F x := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← ih]
    have h1 := sum_range_succ (fun x => F (x + c)) N
    have h2 := sum_range_succ' (fun x => F (x + c)) N
    have h3 : F (N + c) = F (0 + c) := by rw [zero_add, add_comm, hF]
    rw [h3] at h1
    have h5 : ∀ x, F (x + 1 + c) = F (x + (c + 1)) := fun x => by ring_nf
    simp_rw [h5] at h2
    exact add_right_cancel (h2.symm.trans h1)

/-- multiplicativity -/
lemma G_mul (m n : ℕ) [NeZero m] [NeZero n] (h : Nat.Coprime m n) (a : ℤ) :
    G (m * n) a = G m (a * n) * G n (a * m) := by
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  let H : ZMod (m * n) → ℂ := fun x => ZMod.stdAddChar ((a : ZMod (m * n)) * x ^ 2)
  have hG : G (m * n) a = ∑ x, H x := by
    rw [← sum_range_zmod]; unfold G; refine sum_congr rfl fun x _ => ?_
    rw [psi_std]; simp [H]
  let φ : ZMod m × ZMod n → ZMod (m * n) := fun uv => ((n * uv.1.val + m * uv.2.val : ℕ) : ZMod (m * n))
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [ZMod.card]⟩
    rintro ⟨u, v⟩ ⟨u', v'⟩ huv
    simp only [φ] at huv
    have e1 := congrArg (ZMod.castHom (dvd_mul_right m n) (ZMod m)) huv
    have e2 := congrArg (ZMod.castHom (dvd_mul_left n m) (ZMod n)) huv
    simp only [map_add, map_mul, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, zero_add,
      ZMod.natCast_zmod_val] at e1 e2
    have un : IsUnit (n : ZMod m) := (ZMod.isUnit_iff_coprime n m).mpr h.symm
    have um : IsUnit (m : ZMod n) := (ZMod.isUnit_iff_coprime m n).mpr h
    rw [Prod.mk.injEq]
    exact ⟨un.mul_left_cancel e1, um.mul_left_cancel e2⟩
  rw [hG, ← Function.Bijective.sum_comp hφ, Fintype.sum_prod_type]
  unfold G
  rw [sum_mul_sum, ← sum_range_zmod m]
  refine sum_congr rfl fun u hu => ?_
  rw [← sum_range_zmod n]
  refine sum_congr rfl fun v hv => ?_
  have hu' := mem_range.mp hu
  have hv' := mem_range.mp hv
  simp only [H, φ, ZMod.val_natCast_of_lt hu', ZMod.val_natCast_of_lt hv']
  rw [← psi_scale m n, ← psi_scale n m, mul_comm n m, ← psi_add]
  rw [psi_std]
  congr 1
  have : ((m * n : ℕ) : ZMod (m * n)) = 0 := ZMod.natCast_self _
  push_cast at this ⊢
  linear_combination (2 * a * u * v) * this

/-! ### Gaussian binomials and Gauss's alternating sum -/

def qb (q : ℂ) : ℕ → ℕ → ℂ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qb q n k + q ^ (k + 1) * qb q n (k + 1)

lemma qb_zero (q : ℂ) (n : ℕ) : qb q n 0 = 1 := by cases n <;> simp [qb]

lemma qb_succ (q : ℂ) (n k : ℕ) :
    qb q (n + 1) (k + 1) = qb q n k + q ^ (k + 1) * qb q n (k + 1) := by simp [qb]

lemma qb_zero_succ (q : ℂ) (k : ℕ) : qb q 0 (k + 1) = 0 := by simp [qb]

lemma qb_eq_zero (q : ℂ) : ∀ n k, n < k → qb q n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact qb_zero_succ q k
  | succ n ih =>
    intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [qb_succ, ih k (by omega), ih (k + 1) (by omega)]; simp

lemma qb_ratio (q : ℂ) :
    ∀ n k, (1 - q ^ (k + 1)) * qb q n (k + 1) = (1 - q ^ (n - k)) * qb q n k := by
  intro n
  induction n with
  | zero =>
    intro k
    rw [qb_zero_succ]
    cases k with
    | zero => simp
    | succ k => rw [qb_zero_succ]; simp
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      rw [qb_succ, qb_zero, qb_zero]
      have h0 := ih 0
      rw [qb_zero] at h0
      simp only [Nat.sub_zero, zero_add, pow_one, mul_one] at h0 ⊢
      linear_combination q * h0
    | succ k =>
      rcases Nat.lt_or_ge n (k + 1) with hlt | hge
      · rw [qb_eq_zero q (n + 1) (k + 1 + 1) (by omega)]
        have : n + 1 - (k + 1) = 0 := by omega
        rw [this]; simp
      · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hge
        have h1 := ih (k + 1)
        have h0 := ih k
        have e1 : k + 1 + e - (k + 1) = e := by omega
        have e0 : k + 1 + e - k = e + 1 := by omega
        have e2 : k + 1 + e + 1 - (k + 1) = e + 1 := by omega
        rw [e1] at h1; rw [e0] at h0; rw [e2, qb_succ, qb_succ]
        linear_combination q ^ (k + 1 + 1) * h1 + h0

lemma qb_absorb (q : ℂ) (n k : ℕ) :
    (1 - q ^ (k + 1)) * qb q (n + 1) (k + 1) = (1 - q ^ (n + 1)) * qb q n k := by
  rw [qb_succ]
  rcases Nat.lt_or_ge n k with h | h
  · rw [qb_eq_zero q n k h, qb_eq_zero q n (k + 1) (by omega)]; simp
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    have h0 := qb_ratio q (k + e) k
    rw [show k + e - k = e by omega] at h0
    linear_combination q ^ (k + 1) * h0

def fq (q : ℂ) (m : ℕ) : ℂ := ∑ j ∈ range (m + 1), (-1) ^ j * qb q m j

lemma fq_step (q : ℂ) (m : ℕ) : fq q (m + 2) = (1 - q ^ (m + 1)) * fq q m := by
  have hT : ∑ j ∈ range (m + 2), (-1 : ℂ) ^ (j + 1) * (q ^ (j + 1) * qb q (m + 1) (j + 1))
      = ∑ j ∈ range (m + 1), (-1 : ℂ) ^ (j + 1) * (q ^ (j + 1) * qb q (m + 1) (j + 1)) := by
    rw [sum_range_succ, qb_eq_zero q (m + 1) (m + 1 + 1) (by omega)]; simp
  have hA : fq q (m + 2) = ∑ j ∈ range (m + 2), (-1 : ℂ) ^ j * q ^ j * qb q (m + 1) j
      - ∑ j ∈ range (m + 2), (-1 : ℂ) ^ j * qb q (m + 1) j := by
    unfold fq
    rw [sum_range_succ', sum_range_succ' (fun j => (-1 : ℂ) ^ j * q ^ j * qb q (m + 1) j)]
    simp only [qb_zero, pow_zero, mul_one]
    have : ∀ j, (-1 : ℂ) ^ (j + 1) * qb q (m + 2) (j + 1)
        = (-1 : ℂ) ^ (j + 1) * (q ^ (j + 1) * qb q (m + 1) (j + 1)) - (-1 : ℂ) ^ j * qb q (m + 1) j := by
      intro j; rw [qb_succ]; ring
    rw [sum_congr rfl (fun j _ => this j), sum_sub_distrib, hT]
    simp only [mul_assoc]
    ring
  rw [hA, ← sum_sub_distrib, sum_range_succ']
  unfold fq
  rw [mul_sum]
  simp only [pow_zero, mul_one, sub_self, add_zero]
  refine sum_congr rfl fun j _ => ?_
  have h := qb_absorb q m j
  linear_combination (-(-1 : ℂ) ^ (j + 1)) * h

lemma fq_even (q : ℂ) (h : ℕ) : fq q (2 * h) = ∏ i ∈ range h, (1 - q ^ (2 * i + 1)) := by
  induction h with
  | zero => simp [fq, qb]
  | succ h ih => rw [show 2 * (h + 1) = 2 * h + 2 by ring, fq_step, ih, prod_range_succ]; ring

/-! ### Gauss's product and the sign for odd modulus -/

lemma psi_pow_self (N : ℕ) [NeZero N] (b : ℤ) : psi N b ^ N = 1 := by
  rw [← psi_pow, mul_comm]; exact psi_self_mul N b

lemma qb_root (h : ℕ) (j : ℕ) (hj : j ≤ 2 * h) :
    (-1 : ℂ) ^ j * qb (psi (2 * h + 1) (-2)) (2 * h) j = psi (2 * h + 1) ((j : ℤ) * (j + 1)) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  induction j with
  | zero => simp [qb_zero, psi_zero]
  | succ j ih =>
    have ih' := ih (by omega)
    set q := psi (2 * h + 1) (-2) with hq
    have hqj : q ^ (j + 1) = psi (2 * h + 1) (-2 * ((j + 1 : ℕ) : ℤ)) := (psi_pow _ _ _).symm
    have hne : q ^ (j + 1) ≠ 1 := by
      rw [hqj]; intro h1; rw [psi_eq_one_iff] at h1
      have h2 : ((2 * h + 1 : ℕ) : ℤ) ∣ ((2 * (j + 1) : ℕ) : ℤ) := by
        have := dvd_neg.mpr h1
        rwa [show -(-2 * ((j + 1 : ℕ) : ℤ)) = ((2 * (j + 1) : ℕ) : ℤ) by push_cast; ring] at this
      have h3 := Int.natCast_dvd_natCast.mp h2
      have h4 := Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.mpr ⟨h, rfl⟩) h3
      have := Nat.le_of_dvd (by omega) h4
      omega
    have hq1 : q ^ (2 * h + 1) = 1 := psi_pow_self (2 * h + 1) (-2)
    have ha := qb_absorb q (2 * h) j
    rw [hq1, sub_self, zero_mul] at ha
    have hz : qb q (2 * h + 1) (j + 1) = 0 :=
      (mul_eq_zero.mp ha).resolve_left (sub_ne_zero.mpr hne.symm)
    rw [qb_succ] at hz
    have hP : q ^ (j + 1) * psi (2 * h + 1) (2 * ((j : ℤ) + 1)) = 1 := by
      rw [hqj, ← psi_add]; convert psi_zero _ using 2; push_cast; ring
    have hsplit : psi (2 * h + 1) (((j + 1 : ℕ) : ℤ) * (((j + 1 : ℕ) : ℤ) + 1))
        = psi (2 * h + 1) ((j : ℤ) * (j + 1)) * psi (2 * h + 1) (2 * ((j : ℤ) + 1)) := by
      rw [← psi_add]; congr 1; push_cast; ring
    rw [hsplit, ← ih']
    linear_combination (-(-1 : ℂ) ^ j * psi (2 * h + 1) (2 * ((j : ℤ) + 1))) * hz
      + ((-1 : ℂ) ^ j * qb q (2 * h) (j + 1)) * hP

lemma tri_sum (h : ℕ) :
    ∑ j ∈ range (2 * h + 1), psi (2 * h + 1) ((j : ℤ) * (j + 1))
      = ∏ i ∈ range h, (1 - psi (2 * h + 1) (-2 * ((2 * i + 1 : ℕ) : ℤ))) := by
  rw [← sum_congr rfl (fun j hj => qb_root h j (by have := mem_range.mp hj; omega))]
  have := fq_even (psi (2 * h + 1) (-2)) h
  unfold fq at this
  rw [this]
  refine prod_congr rfl fun i _ => ?_
  rw [psi_pow]

lemma G_tri (h : ℕ) :
    G (2 * h + 1) 1 = psi (2 * h + 1) (((h : ℤ) + 1) ^ 2)
      * ∑ j ∈ range (2 * h + 1), psi (2 * h + 1) ((j : ℤ) * (j + 1)) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have h0 : ((2 * h + 1 : ℕ) : ZMod (2 * h + 1)) = 0 := ZMod.natCast_self _
  unfold G
  rw [← sum_shift (2 * h + 1) (fun x => psi (2 * h + 1) (1 * (x : ℤ) ^ 2)) ?_ (h + 1), mul_sum]
  · refine sum_congr rfl fun x _ => ?_
    rw [← psi_add]
    apply psi_congr
    push_cast at h0 ⊢
    linear_combination (x : ZMod (2 * h + 1)) * h0
  · intro k
    apply psi_congr
    push_cast at h0 ⊢
    linear_combination (2 * (k : ZMod (2 * h + 1)) + 2 * h + 1) * h0

lemma prod_psi_odd (N h : ℕ) : ∏ i ∈ range h, psi N (2 * (i : ℤ) + 1) = psi N ((h : ℤ) ^ 2) := by
  induction h with
  | zero => simp [psi_zero]
  | succ h ih => rw [prod_range_succ, ih, ← psi_add]; congr 1; push_cast; ring

lemma G_prod (h : ℕ) :
    G (2 * h + 1) 1
      = ∏ i ∈ range h, (psi (2 * h + 1) (2 * (i : ℤ) + 1) - psi (2 * h + 1) (-(2 * (i : ℤ) + 1))) := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have h0 : ((2 * h + 1 : ℕ) : ZMod (2 * h + 1)) = 0 := ZMod.natCast_self _
  rw [G_tri, tri_sum]
  have e : psi (2 * h + 1) (((h : ℤ) + 1) ^ 2) = psi (2 * h + 1) ((h : ℤ) ^ 2) := by
    apply psi_congr
    push_cast at h0 ⊢
    linear_combination h0
  rw [e, ← prod_psi_odd, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_sub, mul_one, ← psi_add]
  congr 2; push_cast; ring

lemma psi_sub_neg (N : ℕ) (k : ℤ) :
    psi N k - psi N (-k) = 2 * I * ((Real.sin (2 * Real.pi * k / N) : ℝ) : ℂ) := by
  have key : ∀ θ : ℂ, cexp (θ * I) - cexp (-θ * I) = 2 * I * Complex.sin θ := by
    intro θ; rw [Complex.sin]
    linear_combination (cexp (θ * I) - cexp (-θ * I)) * Complex.I_mul_I
  rw [show psi N k = cexp ((((2 * Real.pi * k / N : ℝ)) : ℂ) * I) by
        unfold psi; congr 1; push_cast; ring,
      show psi N (-k) = cexp (-(((2 * Real.pi * k / N : ℝ)) : ℂ) * I) by
        unfold psi; congr 1; push_cast; ring,
      key, Complex.ofReal_sin]

lemma conj_psi (N : ℕ) (k : ℤ) : (starRingEnd ℂ) (psi N k) = psi N (-k) := by
  unfold psi
  rw [← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_intCast,
    map_ofNat]
  push_cast; ring

lemma G_norm (N : ℕ) [NeZero N] (hN : Odd N) : G N 1 * (starRingEnd ℂ) (G N 1) = N := by
  have h0 : ((N : ℕ) : ZMod N) = 0 := ZMod.natCast_self _
  have hper : ∀ (y : ℕ) (k : ℕ),
      psi N ((((k + N : ℕ) : ℤ)) ^ 2 - (y : ℤ) ^ 2) = psi N ((k : ℤ) ^ 2 - (y : ℤ) ^ 2) := by
    intro y k; apply psi_congr; push_cast
    linear_combination (2 * (k : ZMod N) + N) * h0
  have h1 : ∀ y ∈ range N, (∑ x ∈ range N, psi N (1 * (x : ℤ) ^ 2)) * psi N (-(1 * (y : ℤ) ^ 2))
      = ∑ x ∈ range N, psi N ((x : ℤ) ^ 2) * psi N (((2 * x : ℕ) : ℤ) * y) := by
    intro y _
    rw [sum_mul]
    have s1 : ∑ x ∈ range N, psi N (1 * (x : ℤ) ^ 2) * psi N (-(1 * (y : ℤ) ^ 2))
        = ∑ x ∈ range N, psi N ((x : ℤ) ^ 2 - (y : ℤ) ^ 2) := by
      refine sum_congr rfl fun x _ => ?_
      rw [← psi_add]; congr 1; ring
    rw [s1, ← sum_shift N (fun x => psi N ((x : ℤ) ^ 2 - (y : ℤ) ^ 2)) (hper y) y]
    refine sum_congr rfl fun x _ => ?_
    rw [← psi_add]; congr 1; push_cast; ring
  unfold G
  rw [map_sum, mul_sum]
  simp_rw [conj_psi]
  rw [sum_congr rfl h1, sum_comm]
  simp_rw [← mul_sum, orth]
  rw [sum_eq_single 0]
  · simp [psi_zero]
  · intro x hx hx0
    rw [if_neg, mul_zero]
    intro hd
    have h3 := Int.natCast_dvd_natCast.mp hd
    have h4 := Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.mpr hN) h3
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) h4
    have := mem_range.mp hx
    omega
  · intro h; exact absurd (mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne N))) h

def eps (n : ℕ) : ℂ := if n % 4 = 1 then 1 else I

lemma sin_pos' (n i : ℕ) (hi : 2 * (2 * i + 1) < n) :
    0 < Real.sin (2 * Real.pi * ((2 * (i : ℤ) + 1 : ℤ) : ℝ) / (n : ℝ)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (2 * (2 * (i : ℝ) + 1)) < n := by exact_mod_cast hi
  push_cast
  apply Real.sin_pos_of_pos_of_lt_pi
  · apply div_pos _ hn; positivity
  · rw [div_lt_iff₀ hn]; nlinarith [Real.pi_pos]

lemma sin_neg' (n i : ℕ) (hi : n < 2 * (2 * i + 1)) (hi2 : 2 * i + 1 < n) :
    Real.sin (2 * Real.pi * ((2 * (i : ℤ) + 1 : ℤ) : ℝ) / (n : ℝ)) < 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : (n : ℝ) < (2 * (2 * (i : ℝ) + 1)) := by exact_mod_cast hi
  have h2 : 2 * (i : ℝ) + 1 < n := by exact_mod_cast hi2
  push_cast
  rw [← Real.sin_sub_two_pi]
  apply Real.sin_neg_of_neg_of_neg_pi_lt
  · rw [sub_neg, div_lt_iff₀ hn]; nlinarith [Real.pi_pos]
  · have : Real.pi < 2 * Real.pi * (2 * (i : ℝ) + 1) / n := by
      rw [lt_div_iff₀ hn]; nlinarith [Real.pi_pos]
    linarith

lemma sin_prod_pos (h t u : ℕ) (hu : h = u + t) (h1 : 4 * u ≤ 2 * h + 2) (h2 : 2 * h ≤ 4 * u) :
    0 < (-1 : ℝ) ^ t * ∏ i ∈ range h,
      Real.sin (2 * Real.pi * ((2 * (i : ℤ) + 1 : ℤ) : ℝ) / ((2 * h + 1 : ℕ) : ℝ)) := by
  subst hu
  have hneg : ∀ f : ℕ → ℝ, (-1 : ℝ) ^ t * ∏ x ∈ range t, f x = ∏ x ∈ range t, -f x := by
    intro f; rw [Finset.prod_neg, card_range]
  rw [prod_range_add, mul_left_comm, hneg]
  apply mul_pos
  · apply prod_pos; intro i hi; have := mem_range.mp hi
    exact sin_pos' _ i (by omega)
  · apply prod_pos; intro i hi; have := mem_range.mp hi
    rw [neg_pos]
    exact sin_neg' _ (u + i) (by omega) (by omega)

lemma two_I_pow (t : ℕ) : (2 * I) ^ (2 * t) = (-1) ^ t * 2 ^ (2 * t) := by
  rw [pow_mul, pow_mul, show (2 * I) ^ 2 = (-1) * 2 ^ 2 by rw [mul_pow, I_sq]; ring, mul_pow]

lemma gauss_odd_one (n : ℕ) (hn : Odd n) : G n 1 = eps n * ((Real.sqrt n : ℝ) : ℂ) := by
  obtain ⟨h, rfl⟩ := hn
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∏ i ∈ range h,
      Real.sin (2 * Real.pi * ((2 * (i : ℤ) + 1 : ℤ) : ℝ) / ((2 * h + 1 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hG : G (2 * h + 1) 1 = (2 * I) ^ h * (P : ℂ) := by
    rw [G_prod]; simp_rw [psi_sub_neg]
    rw [prod_mul_distrib, prod_const, card_range, hP, Complex.ofReal_prod]
  have hnorm := G_norm (2 * h + 1) ⟨h, rfl⟩
  rw [hG, Complex.mul_conj] at hnorm
  have hns : Complex.normSq ((2 * I) ^ h * (P : ℂ)) = 4 ^ h * P ^ 2 := by
    rw [map_mul, map_pow, map_mul, Complex.normSq_I, Complex.normSq_ofReal]
    simp; ring
  rw [hns] at hnorm
  have hreal : 4 ^ h * P ^ 2 = ((2 * h + 1 : ℕ) : ℝ) := by exact_mod_cast hnorm
  have hm1 : ∀ t : ℕ, ((-1 : ℝ) ^ t) ^ 2 = 1 := fun t => by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hm1c : ∀ t : ℕ, ((-1 : ℂ) ^ t) ^ 2 = 1 := fun t => by rw [← pow_mul, mul_comm, pow_mul]; simp
  have h4 : (4 : ℝ) ^ h = (2 ^ h) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  obtain ⟨t, ht | ht⟩ : ∃ t, h = 2 * t ∨ h = 2 * t + 1 := ⟨h / 2, by omega⟩
  · have hpos := sin_prod_pos h t t (by omega) (by omega) (by omega)
    rw [← hP] at hpos
    have hQ : 0 < (-1 : ℝ) ^ t * P * 2 ^ h := by positivity
    have hQ2 : ((-1 : ℝ) ^ t * P * 2 ^ h) ^ 2 = ((2 * h + 1 : ℕ) : ℝ) := by
      rw [← hreal, h4]; linear_combination (P ^ 2 * (2 ^ h) ^ 2) * hm1 t
    have hsqrt : Real.sqrt ((2 * h + 1 : ℕ) : ℝ) = (-1 : ℝ) ^ t * P * 2 ^ h := by
      rw [← hQ2, Real.sqrt_sq hQ.le]
    have he : eps (2 * h + 1) = 1 := by
      unfold eps; rw [if_pos (by omega)]
    rw [hG, hsqrt, he, ht, two_I_pow]
    push_cast
    ring
  · have hpos := sin_prod_pos h t (t + 1) (by omega) (by omega) (by omega)
    rw [← hP] at hpos
    have hQ : 0 < (-1 : ℝ) ^ t * P * 2 ^ h := by positivity
    have hQ2 : ((-1 : ℝ) ^ t * P * 2 ^ h) ^ 2 = ((2 * h + 1 : ℕ) : ℝ) := by
      rw [← hreal, h4]; linear_combination (P ^ 2 * (2 ^ h) ^ 2) * hm1 t
    have hsqrt : Real.sqrt ((2 * h + 1 : ℕ) : ℝ) = (-1 : ℝ) ^ t * P * 2 ^ h := by
      rw [← hQ2, Real.sqrt_sq hQ.le]
    have he : eps (2 * h + 1) = I := by
      unfold eps; rw [if_neg (by omega)]
    rw [hG, hsqrt, he, ht, pow_succ, two_I_pow]
    push_cast
    ring

/-! ### Prime modulus: the Legendre symbol -/

lemma G_zmod (N : ℕ) [NeZero N] (a : ℤ) :
    G N a = ∑ x : ZMod N, ZMod.stdAddChar ((a : ZMod N) * x ^ 2) := by
  rw [← sum_range_zmod]; unfold G; refine sum_congr rfl fun x _ => ?_
  rw [psi_std]; push_cast; rfl

lemma G_prime_aux (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) :
    ∑ x : ZMod p, ZMod.stdAddChar (a * x ^ 2)
      = ((quadraticChar (ZMod p) a : ℤ) : ℂ)
        * ∑ s : ZMod p, ((quadraticChar (ZMod p) s : ℤ) : ℂ) * ZMod.stdAddChar s := by
  classical
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h1 : ∑ x : ZMod p, ZMod.stdAddChar (a * x ^ 2)
      = ∑ t : ZMod p, (((quadraticChar (ZMod p) t : ℤ) : ℂ) + 1) * ZMod.stdAddChar (a * t) := by
    rw [← Finset.sum_fiberwise univ (fun x : ZMod p => x ^ 2)
      (fun x => (ZMod.stdAddChar (a * x ^ 2) : ℂ))]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2] :
      ∀ x ∈ univ.filter (fun x : ZMod p => x ^ 2 = t),
        (ZMod.stdAddChar (a * x ^ 2) : ℂ) = ZMod.stdAddChar (a * t))]
    rw [sum_const, nsmul_eq_mul]
    congr 1
    have h3 := quadraticChar_card_sqrts hchar t
    have h2 : ((univ.filter (fun x : ZMod p => x ^ 2 = t)).card : ℤ)
        = quadraticChar (ZMod p) t + 1 := by
      rw [← h3]; congr 2; ext x; simp
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h2
  rw [h1]
  simp_rw [add_mul, one_mul]
  rw [sum_add_distrib]
  have h0 : ∑ t : ZMod p, (ZMod.stdAddChar (a * t) : ℂ) = 0 := by
    have h4 := AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar p)
    simp_rw [mul_comm a]; rw [h4, if_neg ha]; simp
  rw [h0, add_zero, mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ a ha) (fun s => ((quadraticChar (ZMod p) a : ℤ) : ℂ)
    * (((quadraticChar (ZMod p) s : ℤ) : ℂ) * ZMod.stdAddChar s))]
  refine sum_congr rfl fun t _ => ?_
  change _ = ((quadraticChar (ZMod p) a : ℤ) : ℂ)
    * (((quadraticChar (ZMod p) (a * t) : ℤ) : ℂ) * ZMod.stdAddChar (a * t))
  rw [map_mul (quadraticChar (ZMod p)) a t, Int.cast_mul]
  have hsq : ((quadraticChar (ZMod p) a : ℤ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (quadraticChar_sq_one ha)
  linear_combination
    (-((quadraticChar (ZMod p) t : ℤ) : ℂ) * ZMod.stdAddChar (a * t)) * hsq

lemma G_prime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a : ℤ) (ha : (a : ZMod p) ≠ 0) :
    G p a = ((jacobiSym a p : ℤ) : ℂ) * G p 1 := by
  rw [G_zmod, G_zmod, G_prime_aux p hp _ ha]
  have h1 := G_prime_aux p hp (((1 : ℤ)) : ZMod p) (by simp)
  rw [h1, ← jacobiSym.legendreSym.to_jacobiSym]
  simp [legendreSym]

/-! ### Reduction lemmas for non-squarefree modulus -/

lemma G_core (d e : ℕ) [NeZero d] [NeZero e] (hde : d * e ∣ e * e) (a : ℤ) :
    G (d * e) a = ∑ y ∈ range e, psi (d * e) (a * (y : ℤ) ^ 2)
      * (if (d : ℤ) ∣ 2 * a * y then (d : ℂ) else 0) := by
  have : NeZero (d * e) := ⟨Nat.mul_ne_zero (NeZero.ne d) (NeZero.ne e)⟩
  have he2 : ((e : ℕ) : ZMod (d * e)) * e = 0 := by
    rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hde
  unfold G
  rw [show range (d * e) = range (e * d) by rw [mul_comm], sum_blocks, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← orth d (2 * a * y), mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← psi_scale d e, ← psi_add]
  apply psi_congr
  push_cast
  linear_combination ((a : ZMod (d * e)) * t ^ 2) * he2

lemma G_sq (p m : ℕ) [NeZero p] [NeZero m] (a : ℤ) (hp : IsCoprime (2 * a) (p : ℤ)) :
    G (p * (p * m)) a = p * G m a := by
  have : NeZero (p * m) := ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne m)⟩
  have : NeZero (p * p) := ⟨Nat.mul_ne_zero (NeZero.ne p) (NeZero.ne p)⟩
  rw [G_core p (p * m) ⟨m, by ring⟩, sum_blocks]
  unfold G
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single 0]
  · rw [if_pos (by simp; exact Dvd.dvd.mul_left (Dvd.intro _ rfl) _)]
    rw [mul_comm]; congr 1
    rw [← psi_scale m (p * p), show m * (p * p) = p * (p * m) by ring]
    congr 1; push_cast; ring
  · intro s hs hs0
    rw [if_neg, mul_zero]
    intro hd
    have h1 : (p : ℤ) ∣ ((p * z + s : ℕ) : ℤ) := by
      have := hp.symm.dvd_of_dvd_mul_left (by rwa [mul_comm] at hd)
      exact this
    have h2 := Int.natCast_dvd_natCast.mp h1
    have h3 : p ∣ s := (Nat.dvd_add_right (Dvd.intro _ rfl)).mp h2
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) h3
    have := mem_range.mp hs
    omega
  · intro h; exact absurd (mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne p))) h

lemma G_half (c : ℕ) [NeZero c] (a : ℤ) :
    G (2 * (2 * c)) a = 2 * ∑ y ∈ range (2 * c), psi (2 * (2 * c)) (a * (y : ℤ) ^ 2) := by
  have : NeZero (2 * c) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne c)⟩
  have : NeZero (2 * (2 * c)) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne _)⟩
  have h0 : ((2 * (2 * c) : ℕ) : ZMod (2 * (2 * c))) = 0 := ZMod.natCast_self _
  unfold G
  rw [show range (2 * (2 * c)) = range (2 * c * 2) by rw [mul_comm], sum_blocks, sum_comm,
    mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_range_succ, sum_range_one]
  have e1 : psi (2 * (2 * c)) (a * ((2 * c * 0 + y : ℕ) : ℤ) ^ 2)
      = psi (2 * (2 * c)) (a * (y : ℤ) ^ 2) := by
    congr 1; push_cast; ring
  have e2 : psi (2 * (2 * c)) (a * ((2 * c * 1 + y : ℕ) : ℤ) ^ 2)
      = psi (2 * (2 * c)) (a * (y : ℤ) ^ 2) := by
    apply psi_congr
    push_cast at h0 ⊢
    linear_combination ((a : ZMod (2 * (2 * c))) * (c + y)) * h0
  rw [e1, e2]; ring

lemma G_four (c : ℕ) [NeZero c] (a : ℤ) (ha : Odd a) :
    G (4 * (4 * c)) a = 2 * G (4 * c) a := by
  have : NeZero (4 * c) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne c)⟩
  have : NeZero (2 * c) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne c)⟩
  rw [G_core 4 (4 * c) ⟨c, by ring⟩, show 4 * c = 2 * (2 * c) by ring, sum_blocks, G_half c a]
  have hR : (2 : ℂ) * (2 * ∑ y ∈ range (2 * c), psi (2 * (2 * c)) (a * (y : ℤ) ^ 2))
      = ∑ y ∈ range (2 * c), 4 * psi (2 * (2 * c)) (a * (y : ℤ) ^ 2) := by
    rw [← mul_assoc, Finset.mul_sum]; norm_num
  rw [hR]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_range_succ, sum_range_one]
  have ha2 : ¬ (2 : ℤ) ∣ a := by
    intro h; exact (Int.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr h)
  have c0 : ((4 : ℕ) : ℤ) ∣ 2 * a * ((2 * z + 0 : ℕ) : ℤ) := by
    push_cast; exact ⟨a * z, by ring⟩
  have c1 : ¬ ((4 : ℕ) : ℤ) ∣ 2 * a * ((2 * z + 1 : ℕ) : ℤ) := by
    intro hd; apply ha2
    push_cast at hd
    have h := Int.dvd_sub hd (Dvd.intro (a * z) rfl : (4 : ℤ) ∣ 4 * (a * z))
    have h' : (4 : ℤ) ∣ 2 * a := by convert h using 1; ring
    obtain ⟨k, hk⟩ := h'
    exact ⟨k, by omega⟩
  have key : psi (4 * (2 * (2 * c))) (a * ((2 * z + 0 : ℕ) : ℤ) ^ 2)
      = psi (2 * (2 * c)) (a * (z : ℤ) ^ 2) := by
    rw [← psi_scale (2 * (2 * c)) 4, mul_comm 4 (2 * (2 * c))]; congr 1; push_cast; ring
  rw [if_pos c0, if_neg c1, mul_zero, add_zero, key]
  push_cast; ring

/-! ### Odd modulus: the closed formula -/

lemma eps_congr {a b : ℕ} (h : a % 4 = b % 4) : eps a = eps b := by unfold eps; rw [h]

lemma qr_eps (p m : ℕ) (hp : Odd p) (hm : Odd m) (hpm : Nat.Coprime p m) :
    ((jacobiSym m p : ℤ) : ℂ) * ((jacobiSym p m : ℤ) : ℂ) * eps p * eps m = eps (p * m) := by
  have hsq : ((jacobiSym m p : ℤ) : ℂ) ^ 2 = 1 := by
    have := jacobiSym.sq_one (a := (m : ℤ)) (b := p)
      (by rw [Int.gcd_natCast_natCast]; exact hpm.symm)
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, rfl⟩ := hp; omega
  have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by obtain ⟨k, rfl⟩ := hm; omega
  rcases hp4 with hp4 | hp4
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four hp4 hm]
    have e1 : eps p = 1 := by unfold eps; rw [if_pos hp4]
    have e2 : eps (p * m) = eps m := eps_congr (by rw [Nat.mul_mod, hp4]; simp)
    rw [e1, e2]; linear_combination (eps m) * hsq
  · rcases hm4 with hm4 | hm4
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four' hp hm4]
      have e1 : eps m = 1 := by unfold eps; rw [if_pos hm4]
      have e2 : eps (p * m) = eps p := eps_congr (by rw [Nat.mul_mod, hm4]; simp)
      rw [e1, e2]; linear_combination (eps p) * hsq
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four hp4 hm4]
      have e1 : eps p = I := by unfold eps; rw [if_neg (by omega)]
      have e2 : eps m = I := by unfold eps; rw [if_neg (by omega)]
      have e3 : eps (p * m) = 1 := by unfold eps; rw [if_pos (by rw [Nat.mul_mod, hp4, hm4])]
      rw [e1, e2, e3]; push_cast
      linear_combination (-((jacobiSym m p : ℤ) : ℂ) ^ 2) * Complex.I_mul_I + hsq

theorem G_odd (n : ℕ) (hn : Odd n) (a : ℤ) (ha : IsCoprime a (n : ℤ)) :
    G n a = ((jacobiSym a n : ℤ) : ℂ) * eps n * ((Real.sqrt n : ℝ) : ℂ) := by
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · have hn1 : n = 1 := by obtain ⟨k, rfl⟩ := hn; omega
    subst hn1
    simp [G, psi_zero, eps, jacobiSym.one_right]
  · have hne : n ≠ 1 := by omega
    have hpp : (n.minFac).Prime := Nat.minFac_prime hne
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    set p := n.minFac with hpdef
    have hpm_odd := Nat.odd_mul.mp (hm ▸ hn)
    have hpodd : Odd p := hpm_odd.1
    have hmodd : Odd m := hpm_odd.2
    have hp2 : 2 ≤ p := hpp.two_le
    have : NeZero p := ⟨by omega⟩
    have : Fact p.Prime := ⟨hpp⟩
    have hmpos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hm; omega
      · exact h
    have : NeZero m := ⟨by omega⟩
    have h2p : IsCoprime (2 : ℤ) (p : ℤ) := by
      have : Nat.Coprime 2 p := (Nat.coprime_two_left).mpr hpodd
      exact_mod_cast Nat.isCoprime_iff_coprime.mpr this
    rw [hm] at ha ⊢
    push_cast at ha
    have hap : IsCoprime a (p : ℤ) := ha.of_mul_right_left
    have ham : IsCoprime a (m : ℤ) := ha.of_mul_right_right
    by_cases hdiv : p ∣ m
    · obtain ⟨m', rfl⟩ := hdiv
      have hm'odd : Odd m' := (Nat.odd_mul.mp hmodd).2
      have hm'pos : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with h | h
        · rw [h] at hmpos; omega
        · exact h
      have : NeZero m' := ⟨by omega⟩
      push_cast at ham
      have ham' : IsCoprime a (m' : ℤ) := ham.of_mul_right_right
      have hlt : m' < n := by
        rw [hm]; nlinarith
      rw [G_sq p m' a (h2p.mul_left hap), ih m' hlt hm'odd a ham']
      have hJ : jacobiSym a (p * (p * m')) = jacobiSym a m' := by
        have : NeZero (p * m') := ⟨by positivity⟩
        rw [jacobiSym.mul_right, jacobiSym.mul_right, ← mul_assoc, ← sq,
          jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.mp hap), one_mul]
      have he : eps (p * (p * m')) = eps m' := by
        apply eps_congr
        obtain ⟨k, hk⟩ := hpodd
        rw [hk, show (2 * k + 1) * ((2 * k + 1) * m') = m' + 4 * ((k * k + k) * m') by ring,
          Nat.add_mul_mod_self_left]
      have hs : Real.sqrt ((p * (p * m') : ℕ) : ℝ) = p * Real.sqrt (m' : ℝ) := by
        push_cast
        rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
      rw [hJ, he, hs]; push_cast; ring
    · have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hpp).mpr hdiv
      have hpmZ : IsCoprime (p : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have hlt : m < n := by rw [hm]; nlinarith
      have hne0 : ((a * m : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
        have hu := (hap.mul_left hpmZ.symm).isUnit_of_dvd' h0 dvd_rfl
        rw [Int.ofNat_isUnit, Nat.isUnit_iff] at hu
        omega
      rw [G_mul p m hcop, G_prime p (by obtain ⟨k, hk⟩ := hpodd; omega) _ hne0, gauss_odd_one p hpodd,
        ih m hlt hmodd (a * p) (ham.mul_left hpmZ)]
      have hJ1 : jacobiSym (a * m) p = jacobiSym a p * jacobiSym m p := jacobiSym.mul_left _ _ _
      have hJ2 : jacobiSym (a * p) m = jacobiSym a m * jacobiSym p m := jacobiSym.mul_left _ _ _
      have hJ3 : jacobiSym a (p * m) = jacobiSym a p * jacobiSym a m := jacobiSym.mul_right _ _ _
      have hs : Real.sqrt ((p * m : ℕ) : ℝ) = Real.sqrt (p : ℝ) * Real.sqrt (m : ℝ) := by
        push_cast; rw [Real.sqrt_mul (by positivity)]
      have hq := qr_eps p m hpodd hmodd hcop
      rw [hJ1, hJ2, hJ3, hs, ← hq]; push_cast; ring

/-! ### Moduli 2, 4, 8 -/

lemma psi2_odd (b : ℤ) (hb : Odd b) : psi 2 b = -1 := by
  have h1 : psi 2 b = psi 2 1 := by
    apply psi_congr
    obtain ⟨k, rfl⟩ := hb
    have h2 : (2 : ZMod 2) = 0 := by decide
    push_cast; linear_combination (k : ZMod 2) * h2
  rw [h1]; unfold psi
  rw [show (2 * (Real.pi : ℂ) * I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ)) = Real.pi * I by
    push_cast; ring, Complex.exp_pi_mul_I]

lemma psi4_one : psi 4 1 = I := by
  unfold psi
  rw [show (2 * (Real.pi : ℂ) * I * ((1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ))
      = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

lemma psi4_nat (b : ℕ) : psi 4 (b : ℤ) = I ^ b := by
  rw [← psi4_one, ← psi_pow, one_mul]

lemma G2_odd (b : ℤ) (hb : Odd b) : G 2 b = 0 := by
  unfold G
  rw [sum_range_succ, sum_range_one]
  have e0 : psi 2 (b * ((0 : ℕ) : ℤ) ^ 2) = 1 := by
    rw [← psi_zero 2]; congr 1; push_cast; ring
  have e1 : psi 2 (b * ((1 : ℕ) : ℤ) ^ 2) = -1 := by
    rw [← psi2_odd b hb]; congr 1; push_cast; ring
  rw [e0, e1]; ring

lemma G4 (b : ℤ) : G 4 b = 2 + 2 * psi 4 b := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  unfold G
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
  have e0 : psi 4 (b * ((0 : ℕ) : ℤ) ^ 2) = 1 := by
    rw [← psi_zero 4]; congr 1; push_cast; ring
  have e1 : psi 4 (b * ((1 : ℕ) : ℤ) ^ 2) = psi 4 b := by congr 1; push_cast; ring
  have e2 : psi 4 (b * ((2 : ℕ) : ℤ) ^ 2) = 1 := by
    rw [← psi_zero 4]; apply psi_congr; push_cast; linear_combination (b : ZMod 4) * h4
  have e3 : psi 4 (b * ((3 : ℕ) : ℤ) ^ 2) = psi 4 b := by
    apply psi_congr; push_cast; linear_combination (2 * (b : ZMod 4)) * h4
  rw [e0, e1, e2, e3]; ring

lemma G8_odd (b : ℤ) (hb : Odd b) : G 8 b = 4 * psi 8 b := by
  have h8 : (8 : ZMod 8) = 0 := by decide
  have hneg : psi 8 (4 * b) = -1 := by
    rw [← psi2_odd b hb]; simpa using psi_scale 2 4 b
  unfold G
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_succ, sum_range_succ, sum_range_one]
  have e0 : psi 8 (b * ((0 : ℕ) : ℤ) ^ 2) = 1 := by
    rw [← psi_zero 8]; congr 1; push_cast; ring
  have e1 : psi 8 (b * ((1 : ℕ) : ℤ) ^ 2) = psi 8 b := by congr 1; push_cast; ring
  have e2 : psi 8 (b * ((2 : ℕ) : ℤ) ^ 2) = -1 := by
    rw [← hneg]; congr 1; push_cast; ring
  have e3 : psi 8 (b * ((3 : ℕ) : ℤ) ^ 2) = psi 8 b := by
    apply psi_congr; push_cast; linear_combination (b : ZMod 8) * h8
  have e4 : psi 8 (b * ((4 : ℕ) : ℤ) ^ 2) = 1 := by
    rw [← psi_zero 8]; apply psi_congr; push_cast; linear_combination (2 * (b : ZMod 8)) * h8
  have e5 : psi 8 (b * ((5 : ℕ) : ℤ) ^ 2) = psi 8 b := by
    apply psi_congr; push_cast; linear_combination (3 * (b : ZMod 8)) * h8
  have e6 : psi 8 (b * ((6 : ℕ) : ℤ) ^ 2) = -1 := by
    rw [← hneg]; apply psi_congr; push_cast; linear_combination (4 * (b : ZMod 8)) * h8
  have e7 : psi 8 (b * ((7 : ℕ) : ℤ) ^ 2) = psi 8 b := by
    apply psi_congr; push_cast; linear_combination (6 * (b : ZMod 8)) * h8
  rw [e0, e1, e2, e3, e4, e5, e6, e7]; ring

lemma I_pow_mod (k : ℕ) : I ^ k = I ^ (k % 4) := pow_eq_pow_mod k Complex.I_pow_four

lemma flip (j r : ℕ) (hj : Odd j) (hr : Odd r) :
    (1 + I ^ (j * r)) * ((jacobiSym j r : ℤ) : ℂ) * eps r
      = (1 + I ^ j) * ((jacobiSym r j : ℤ) : ℂ) := by
  have hj4 : j % 4 = 1 ∨ j % 4 = 3 := by obtain ⟨k, rfl⟩ := hj; omega
  have hr4 : r % 4 = 1 ∨ r % 4 = 3 := by obtain ⟨k, rfl⟩ := hr; omega
  have i3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  rw [I_pow_mod (j * r), I_pow_mod j, Nat.mul_mod]
  rcases hj4 with hj4 | hj4 <;> rcases hr4 with hr4 | hr4
  · have e : eps r = 1 := by unfold eps; rw [if_pos hr4]
    rw [jacobiSym.quadratic_reciprocity_one_mod_four hj4 hr, hj4, hr4, e]
    simp only [Nat.reduceMul, Nat.reduceMod, pow_one]; ring
  · have e : eps r = I := by unfold eps; rw [if_neg (by omega)]
    rw [jacobiSym.quadratic_reciprocity_one_mod_four hj4 hr, hj4, hr4, e]
    simp only [Nat.reduceMul, Nat.reduceMod, pow_one, i3]
    linear_combination (-((jacobiSym r j : ℤ) : ℂ)) * Complex.I_mul_I
  · have e : eps r = 1 := by unfold eps; rw [if_pos hr4]
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hj hr4, hj4, hr4, e]
    simp only [Nat.reduceMul, Nat.reduceMod]; ring
  · have e : eps r = I := by unfold eps; rw [if_neg (by omega)]
    rw [jacobiSym.quadratic_reciprocity_three_mod_four hj4 hr4, hj4, hr4, e]
    simp only [Nat.reduceMul, Nat.reduceMod, pow_one, i3]
    push_cast
    linear_combination (-((jacobiSym r j : ℤ) : ℂ)) * Complex.I_mul_I

lemma psi8_one_sq : psi 8 1 ^ 2 = I := by
  rw [← psi_pow, ← psi4_one, ← psi_scale 4 2 1]; congr 1

lemma psi8_sqrt2 : psi 8 1 * ((Real.sqrt 2 : ℝ) : ℂ) = 1 + I := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  unfold psi
  rw [show (2 * (Real.pi : ℂ) * I * ((1 : ℤ) : ℂ) / ((8 : ℕ) : ℂ))
      = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast; linear_combination ((1 + I) / 2) * h2

lemma omega8 (b : ℕ) (hb : Odd b) :
    2 * psi 8 (b : ℤ) = ((ZMod.χ₈ (b : ZMod 8) : ℤ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * (1 + I ^ b) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω = psi 8 1 := ⟨_, rfl⟩
  have hw2 : ω ^ 2 = I := by rw [hω]; exact psi8_one_sq
  have hw : ω * ((Real.sqrt 2 : ℝ) : ℂ) = 1 + I := by rw [hω]; exact psi8_sqrt2
  have hw8 : ω ^ 8 = 1 := by
    rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, hw2, Complex.I_pow_four]
  have hb8 : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by obtain ⟨k, rfl⟩ := hb; omega
  have hpsi : psi 8 (b : ℤ) = ω ^ (b % 8) := by
    rw [← pow_eq_pow_mod b hw8, hω, ← psi_pow, one_mul]
  have i3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have w3 : ω ^ 3 = I * ω := by rw [pow_succ, hw2]
  have w5 : ω ^ 5 = -ω := by
    rw [show (5 : ℕ) = 2 * 2 + 1 by norm_num, pow_succ, pow_mul, hw2, I_sq]; ring
  have w7 : ω ^ 7 = -I * ω := by
    rw [show (7 : ℕ) = 2 * 3 + 1 by norm_num, pow_succ, pow_mul, hw2, i3]
  have hb4 : b % 4 = (b % 8) % 4 := by omega
  rw [hpsi, I_pow_mod b, ZMod.χ₈_nat_eq_if_mod_eight, hb4]
  rcases hb8 with h | h | h | h
  · rw [if_neg (by omega), if_pos (by omega), h]
    simp only [Nat.reduceMod, pow_one, Int.cast_one, one_mul]
    linear_combination ((Real.sqrt 2 : ℝ) : ℂ) * hw - ω * h2
  · rw [if_neg (by omega), if_neg (by omega), h, w3]
    simp only [Nat.reduceMod, i3]; push_cast
    linear_combination I * (((Real.sqrt 2 : ℝ) : ℂ) * hw - ω * h2)
      + ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I_mul_I
  · rw [if_neg (by omega), if_neg (by omega), h, w5]
    simp only [Nat.reduceMod, pow_one]; push_cast
    linear_combination (-1) * (((Real.sqrt 2 : ℝ) : ℂ) * hw - ω * h2)
  · rw [if_neg (by omega), if_pos (by omega), h, w7]
    simp only [Nat.reduceMod, i3, Int.cast_one, one_mul]
    linear_combination (-1) * (I * (((Real.sqrt 2 : ℝ) : ℂ) * hw - ω * h2)
      + ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I_mul_I)

/-! ### Even modulus -/

lemma G_double (m : ℕ) [NeZero m] (a : ℤ) : G (2 * m) (2 * a) = 2 * G m a := by
  have h0 : ((m : ℕ) : ZMod m) = 0 := ZMod.natCast_self _
  unfold G
  rw [show range (2 * m) = range (m * 2) by rw [mul_comm], sum_blocks, sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_range_succ, sum_range_one]
  have e : ∀ t : ℕ, psi (2 * m) (2 * a * ((m * t + y : ℕ) : ℤ) ^ 2) = psi m (a * (y : ℤ) ^ 2) := by
    intro t
    have h1 := psi_scale m 2 (a * ((m * t + y : ℕ) : ℤ) ^ 2)
    rw [mul_comm 2 m, mul_assoc]
    push_cast at h1 ⊢
    rw [h1]
    apply psi_congr; push_cast at h0 ⊢
    linear_combination ((a : ZMod m) * (m * t ^ 2 + 2 * t * y)) * h0
  rw [e, e]; ring

lemma odd_int_of_nat {j : ℕ} (h : Odd j) : Odd (j : ℤ) := by
  obtain ⟨u, hu⟩ := h; exact ⟨u, by rw [hu]; push_cast; ring⟩

lemma sqrt_four_mul (x : ℝ) : Real.sqrt (4 * x) = 2 * Real.sqrt x := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_mul_self (by norm_num)]

theorem G_four_dvd (m : ℕ) (hm0 : 0 < m) (hm : 4 ∣ m) (j : ℕ) (hj : Nat.Coprime j m) :
    G m (j : ℤ) = (1 + I ^ j) * ((jacobiSym m j : ℤ) : ℂ) * ((Real.sqrt m : ℝ) : ℂ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  obtain ⟨c, rfl⟩ := hm
  have hjodd : Odd j :=
    Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right ⟨2 * c, by ring⟩ hj)
  have hjZ : Odd (j : ℤ) := odd_int_of_nat hjodd
  have hc0 : 0 < c := by omega
  have hJ4 : jacobiSym 4 j = 1 := jacobiSym.at_four hjodd
  have hcases : c % 4 = 0 ∨ c % 2 = 1 ∨ c % 4 = 2 := by omega
  rcases hcases with h | h | h
  · obtain ⟨c', rfl⟩ : ∃ c', c = 4 * c' := ⟨c / 4, by omega⟩
    have : NeZero c' := ⟨by omega⟩
    have hj' : Nat.Coprime j (4 * c') := Nat.Coprime.coprime_dvd_right ⟨4, by ring⟩ hj
    rw [G_four c' _ hjZ, ih (4 * c') (by omega) (by omega) ⟨c', rfl⟩ hj']
    have hJ : jacobiSym ((4 * (4 * c') : ℕ) : ℤ) j = jacobiSym ((4 * c' : ℕ) : ℤ) j := by
      rw [show ((4 * (4 * c') : ℕ) : ℤ) = 4 * ((4 * c' : ℕ) : ℤ) by push_cast; ring,
        jacobiSym.mul_left, hJ4, one_mul]
    have hs : Real.sqrt ((4 * (4 * c') : ℕ) : ℝ) = 2 * Real.sqrt ((4 * c' : ℕ) : ℝ) := by
      rw [show ((4 * (4 * c') : ℕ) : ℝ) = 4 * ((4 * c' : ℕ) : ℝ) by push_cast; ring,
        sqrt_four_mul]
    rw [hJ, hs]; push_cast; ring
  · -- m = 4 * c with c odd
    have hcodd : Odd c := Nat.odd_iff.mpr h
    have : NeZero c := ⟨by omega⟩
    have h4c : Nat.Coprime 4 c := by
      have := (Nat.coprime_two_left.mpr hcodd).pow_left 2
      simpa using this
    have hjc : Nat.Coprime j c := Nat.Coprime.coprime_dvd_right ⟨4, by ring⟩ hj
    have hcZ : IsCoprime ((j : ℤ) * (4 : ℕ)) (c : ℤ) := by
      have := Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.mul_left hjc h4c)
      push_cast at this ⊢; exact this
    rw [G_mul 4 c h4c, G4, G_odd c hcodd _ hcZ, ← Nat.cast_mul, psi4_nat]
    have hJ1 : jacobiSym ((j : ℤ) * (4 : ℕ)) c = jacobiSym j c := by
      rw [jacobiSym.mul_left]; push_cast; rw [jacobiSym.at_four hcodd, mul_one]
    have hJ2 : jacobiSym ((4 * c : ℕ) : ℤ) j = jacobiSym c j := by
      push_cast; rw [jacobiSym.mul_left, hJ4, one_mul]
    have hs : Real.sqrt ((4 * c : ℕ) : ℝ) = 2 * Real.sqrt (c : ℝ) := by
      push_cast; rw [sqrt_four_mul]
    have hF := flip j c hjodd hcodd
    rw [hJ1, hJ2, hs]; push_cast
    linear_combination (2 * ((Real.sqrt (c : ℝ) : ℝ) : ℂ)) * hF
  · -- m = 8 * r with r odd
    obtain ⟨r, rfl⟩ : ∃ r, c = 2 * r := ⟨c / 2, by omega⟩
    have hrodd : Odd r := Nat.odd_iff.mpr (by omega)
    have : NeZero r := ⟨by omega⟩
    have : NeZero j := ⟨by obtain ⟨u, hu⟩ := hjodd; omega⟩
    rw [show 4 * (2 * r) = 8 * r by ring] at hj ⊢
    have h8r : Nat.Coprime 8 r := by
      have := (Nat.coprime_two_left.mpr hrodd).pow_left 3
      simpa using this
    have hjr : Nat.Coprime j r := Nat.Coprime.coprime_dvd_right ⟨8, by ring⟩ hj
    have hcZ : IsCoprime ((j : ℤ) * (8 : ℕ)) (r : ℤ) := by
      have := Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.mul_left hjr h8r)
      push_cast at this ⊢; exact this
    have hjrZ : Odd ((j : ℤ) * (r : ℤ)) := (odd_int_of_nat hjodd).mul (odd_int_of_nat hrodd)
    rw [G_mul 8 r h8r, G8_odd _ hjrZ, G_odd r hrodd _ hcZ]
    have hJ8 : ∀ b : ℕ, Odd b → jacobiSym 8 b = jacobiSym 2 b := by
      intro b hb
      rw [show (8 : ℤ) = 2 * 4 by norm_num, jacobiSym.mul_left, jacobiSym.at_four hb, mul_one]
    have hJ1 : jacobiSym ((j : ℤ) * (8 : ℕ)) r = jacobiSym j r * jacobiSym 2 r := by
      rw [jacobiSym.mul_left]; push_cast; rw [hJ8 r hrodd]
    have hJ2 : jacobiSym ((8 * r : ℕ) : ℤ) j = jacobiSym 2 j * jacobiSym r j := by
      push_cast; rw [jacobiSym.mul_left, hJ8 j hjodd]
    have hs : Real.sqrt ((8 * r : ℕ) : ℝ) = 2 * (Real.sqrt 2 * Real.sqrt (r : ℝ)) := by
      rw [show ((8 * r : ℕ) : ℝ) = 4 * (2 * (r : ℝ)) by push_cast; ring, sqrt_four_mul,
        Real.sqrt_mul (by norm_num)]
    have hO := omega8 (j * r) (hjodd.mul hrodd)
    rw [← jacobiSym.at_two (hjodd.mul hrodd), jacobiSym.mul_right] at hO
    have hχ : ((jacobiSym 2 r : ℤ) : ℂ) ^ 2 = 1 := by
      have := jacobiSym.sq_one (a := 2) (b := r)
        (Int.isCoprime_iff_gcd_eq_one.mp
          (by exact_mod_cast Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hrodd)))
      exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
    have hF := flip j r hjodd hrodd
    rw [hJ1, hJ2, hs]
    push_cast at hO ⊢
    linear_combination ((Real.sqrt (r : ℝ) : ℝ) : ℂ) *
      ((2 * ((jacobiSym 2 r : ℤ) : ℂ) * ((jacobiSym j r : ℤ) : ℂ) * eps r) * hO
        + (2 * ((Real.sqrt 2 : ℝ) : ℂ) * ((jacobiSym 2 j : ℤ) : ℂ) * (1 + I ^ (j * r))
            * ((jacobiSym j r : ℤ) : ℂ) * eps r) * hχ
        + (2 * ((Real.sqrt 2 : ℝ) : ℂ) * ((jacobiSym 2 j : ℤ) : ℂ)) * hF)

/-! ### The sum of the source -/

lemma S_eq (n j : ℕ) : OMA.S_mo_448610_c2.S n j = G n (2 * (j : ℤ)) := by
  unfold OMA.S_mo_448610_c2.S G psi
  refine sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma S_odd (n j : ℕ) (hn : Odd n) (hj : Nat.Coprime j n) :
    OMA.S_mo_448610_c2.S n j
      = ((jacobiSym (2 * j) n : ℤ) : ℂ) * eps n * ((Real.sqrt n : ℝ) : ℂ) := by
  have hc : IsCoprime (2 * (j : ℤ)) (n : ℤ) := by
    have := Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.mul_left (Nat.coprime_two_left.mpr hn) hj)
    push_cast at this ⊢; exact this
  rw [S_eq, G_odd n hn _ hc]

lemma S_even (m j : ℕ) (hm : 0 < m) : OMA.S_mo_448610_c2.S (2 * m) j = 2 * G m (j : ℤ) := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [S_eq, G_double]

end
end OMA.P_mo_448610_c2

open OMA.P_mo_448610_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_448610_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n ε hn hε
    obtain ⟨i, hi, hc, he⟩ := (Complex.isPrimitiveRoot_iff ε n hn.ne').mp hε
    exact ⟨i, hi, hc, by rw [← he]; congr 1; ring⟩
  · intro n j hn hj
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := Complex.isPrimitiveRoot_exp_of_coprime j n hn.ne' hj
      convert h using 2; ring
    · intro h4
      rw [S_odd n j (Nat.odd_iff.mpr (by omega)) hj]
      have : eps n = 1 := by unfold eps; rw [if_pos h4]
      rw [this, mul_one]
    · intro h4
      rw [S_odd n j (Nat.odd_iff.mpr (by omega)) hj]
      have : eps n = Complex.I := by unfold eps; rw [if_neg (by omega)]
      rw [this]
    · intro h8
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hjm : Nat.Coprime j m := Nat.Coprime.coprime_dvd_right ⟨2, by ring⟩ hj
      have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
      rw [S_even m j (by omega), Nat.mul_div_cancel_left m (by norm_num),
        G_odd m hmodd _ (Nat.isCoprime_iff_coprime.mpr hjm)]
      have : eps m = 1 := by unfold eps; rw [if_pos (by omega)]
      rw [this]; ring
    · intro h8
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hjm : Nat.Coprime j m := Nat.Coprime.coprime_dvd_right ⟨2, by ring⟩ hj
      have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
      rw [S_even m j (by omega), Nat.mul_div_cancel_left m (by norm_num),
        G_odd m hmodd _ (Nat.isCoprime_iff_coprime.mpr hjm)]
      have : eps m = Complex.I := by unfold eps; rw [if_neg (by omega)]
      rw [this]; ring
    · intro h8
      obtain ⟨r, rfl⟩ : ∃ r, n = 2 * (2 * r) := ⟨n / 4, by omega⟩
      have hrodd : Odd r := Nat.odd_iff.mpr (by omega)
      have hjodd : Odd j :=
        Nat.coprime_two_right.mp (Nat.Coprime.coprime_dvd_right ⟨2 * r, by ring⟩ hj)
      have : NeZero r := ⟨by omega⟩
      rw [S_even (2 * r) j (by omega), G_mul 2 r (Nat.coprime_two_left.mpr hrodd),
        G2_odd _ ((odd_int_of_nat hjodd).mul (odd_int_of_nat hrodd))]
      ring
    · intro h8
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hjm : Nat.Coprime j m := Nat.Coprime.coprime_dvd_right ⟨2, by ring⟩ hj
      rw [S_even m j (by omega), Nat.mul_div_cancel_left m (by norm_num),
        G_four_dvd m (by omega) ⟨m / 4, by omega⟩ j hjm]
      ring
