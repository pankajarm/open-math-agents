import OMAStatements.S_oeis_a087412_c2
import Mathlib

/-!
# Proof of `oeis-a087412-c2` (All prime-power formulas for `x^3 + y^3 ≡ 1 (mod n)`)

- Part 1 (`R087412`): `a(3^e) = 2 * 3^e` for `e > 1`, preserved from the current proof of
  `oeis-a087412` on `main` by `@keeperxy` (PR 249693, extending `@Volkopat` PR 13093,
  `@Solfanbtc` PR 17179, and `@Pascallisch` PR 159440).
- Part 2 (`A087412PrimePowers`):
  - Hensel lifting for every prime `p ≠ 3` and every `M` with `p ∣ M`: `a (p * M) = p * a M`,
    hence `a (p ^ e) = p ^ (e - 1) * a p` for `1 ≤ e`.
  - For `p ≡ 2 (mod 3)`: `y ↦ y^3` is a bijection on `ZMod p`, giving `a p = p` and
    `a (p ^ e) = p ^ e` for all `e : ℕ`.
  - For `p ≠ 3`: substituting `b = x + y` yields the quadratic `(6x - 3b)^2 = 12 b⁻¹ - 3 b^2`
    over `ZMod p` for each nonzero `b` (and `p = 2` directly), giving the exact Legendre sum
    formula for `a (p ^ e)`.

Credit: `@pankajarm`; extending `oeis-a087412` by `@Volkopat` (PR 13093), `@Solfanbtc`
(PR 17179), `@Pascallisch` (PR 159440), and `@keeperxy` (PR 249693, current proof on `main`).
-/

namespace R087412
open Finset Nat OMA.S_oeis_a087412_c2

private def S : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => S n f + f n

private theorem S_zero (f : ℕ → ℕ) : S 0 f = 0 := rfl

private theorem S_succ (n : ℕ) (f : ℕ → ℕ) : S (n + 1) f = S n f + f n := rfl

private theorem S_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ x, x < n → f x = g x) : S n f = S n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [S_succ, S_succ, ih (fun x hx => h x (by omega)), h n (by omega)]

private theorem S_add (n k : ℕ) (f : ℕ → ℕ) : S (n + k) f = S n f + S k (fun x => f (n + x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, S_succ (n + k), ih, S_succ k]
    omega

private theorem S_add_distrib (n : ℕ) (f g : ℕ → ℕ) :
    S n (fun x => f x + g x) = S n f + S n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [S_succ n (fun x => f x + g x), S_succ n f, S_succ n g, ih]
    omega

private theorem S_mul (n c : ℕ) (f : ℕ → ℕ) : S n (fun x => c * f x) = c * S n f := by
  induction n with
  | zero => rw [S_zero, S_zero, mul_zero]
  | succ n ih => rw [S_succ n (fun x => c * f x), S_succ n f, ih, mul_add]

private theorem S_const (n c : ℕ) : S n (fun _ => c) = n * c := by
  induction n with
  | zero => rw [S_zero, zero_mul]
  | succ n ih => rw [S_succ, ih, succ_mul]

private theorem S_comm (n k : ℕ) (F : ℕ → ℕ → ℕ) :
    S n (fun x => S k (fun y => F x y)) = S k (fun y => S n (fun x => F x y)) := by
  induction n with
  | zero => exact ((S_const k 0).trans (mul_zero k)).symm
  | succ n ih =>
    rw [S_succ n (fun x => S k (fun y => F x y)), ih]
    rw [← S_add_distrib]
    rfl

private theorem S_three (L : ℕ) (f : ℕ → ℕ) :
    S (3 * L) f = S L (fun x => S 3 (fun i => f (i * L + x))) := by
  have h3 : ∀ x, S 3 (fun i => f (i * L + x)) = f x + f (L + x) + f (L + L + x) := by
    intro x
    show 0 + f (0 * L + x) + f (1 * L + x) + f (2 * L + x) = _
    grind
  rw [S_congr (fun x _ => h3 x), S_add_distrib, S_add_distrib,
    show 3 * L = L + L + L by omega, S_add (L + L) L f, S_add L L f]

private theorem split2 (L n : ℕ) (hn : n = 3 * L) (F : ℕ → ℕ → ℕ) :
    S n (fun x => S n (fun y => F x y)) =
      S L (fun x => S L (fun y => S 3 (fun i => S 3 (fun j => F (i * L + x) (j * L + y))))) := by
  subst hn
  rw [S_three L (fun x => S (3 * L) (fun y => F x y))]
  refine S_congr fun x _ => ?_
  calc S 3 (fun i => S (3 * L) (fun y => F (i * L + x) y))
      = S 3 (fun i => S L (fun y => S 3 (fun j => F (i * L + x) (j * L + y)))) :=
        S_congr fun i _ => S_three L (fun y => F (i * L + x) y)
    _ = S L (fun y => S 3 (fun i => S 3 (fun j => F (i * L + x) (j * L + y)))) :=
        S_comm 3 L (fun i y => S 3 (fun j => F (i * L + x) (j * L + y)))

private theorem card_range_filter (k : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((range k).filter p).card = S k (fun y => if p y then 1 else 0) := by
  induction k with
  | zero => rw [range_zero, filter_empty, card_empty, S_zero]
  | succ k ih =>
    rw [range_add_one, filter_insert, S_succ, ← ih]
    by_cases hk : p k
    · grind
    · rw [if_neg hk, if_neg hk, add_zero]

private theorem card_prod_filter (n k : ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] :
    ((range n ×ˢ range k).filter (fun p => R p.1 p.2)).card =
      S n (fun x => S k (fun y => if R x y then 1 else 0)) := by
  induction n with
  | zero =>
    rw [S_zero, range_zero, empty_product, filter_empty, card_empty]
  | succ n ih =>
    have hsplit : (range (n + 1) ×ˢ range k).filter (fun p => R p.1 p.2) =
        (range n ×ˢ range k).filter (fun p => R p.1 p.2) ∪
          ((range k).filter (R n)).image (fun y => (n, y)) := by
      ext ⟨a, b⟩
      simp only [mem_union, mem_filter, mem_product, mem_range,
        mem_image, Prod.mk.injEq]
      constructor
      · grind
      · grind
    have hdisj : Disjoint ((range n ×ˢ range k).filter (fun p => R p.1 p.2))
        (((range k).filter (R n)).image (fun y => (n, y))) := by
      rw [disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [mem_filter, mem_product, mem_range, mem_image,
        Prod.mk.injEq] at h1 h2
      obtain ⟨y, -, rfl, -⟩ := h2
      omega
    rw [hsplit, card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun y1 y2 h => (Prod.mk.inj h).2), ih,
      card_range_filter, S_succ]

private def G (M m : ℕ) : ℕ :=
  S m (fun x => S m (fun y => if x ^ 3 + y ^ 3 ≡ 1 [MOD M] then 1 else 0))

private theorem a_eq (n : ℕ) : a n = G n n := by
  unfold G
  refine Eq.trans ?_ (card_prod_filter n n (fun x y => x ^ 3 + y ^ 3 ≡ 1 [MOD n]))
  unfold a
  apply card_bij (fun p _ => ((p.1 : ℕ), (p.2 : ℕ)))
  · simp
  · grind
  · intro b hb
    simp only [mem_filter, mem_product, mem_range] at hb
    refine ⟨(⟨b.1, hb.1.1⟩, ⟨b.2, hb.1.2⟩), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact hb.2

private theorem cube_expand (i m x : ℕ) :
    (i * (3 * m) + x) ^ 3 = x ^ 3 + 9 * m * (i * x ^ 2 + 3 * (i ^ 2 * m * x + i ^ 3 * m ^ 2)) := by
  grind

private theorem shift_mod (i m x : ℕ) : (i * (3 * m) + x) ^ 3 ≡ x ^ 3 [MOD 9 * m] := by
  unfold Nat.ModEq
  rw [cube_expand, add_mul_mod_self_left]

private theorem lift9 (m : ℕ) : G (9 * m) (9 * m) = 9 * G (9 * m) (3 * m) := by
  unfold G
  rw [split2 (3 * m) (9 * m) (by omega), ← S_mul]
  refine S_congr fun x _ => ?_
  rw [← S_mul]
  refine S_congr fun y _ => ?_
  have h : ∀ i j, (i * (3 * m) + x) ^ 3 + (j * (3 * m) + y) ^ 3 ≡ 1 [MOD 9 * m] ↔
      x ^ 3 + y ^ 3 ≡ 1 [MOD 9 * m] := fun i j =>
    ⟨fun h => ((shift_mod i m x).add (shift_mod j m y)).symm.trans h,
     fun h => ((shift_mod i m x).add (shift_mod j m y)).trans h⟩
  simp only [h]
  rw [S_const, S_const]
  omega

private theorem fin_check : ∀ Q < 3, ∀ X < 3, ∀ Y < 3, ¬ (X = 0 ∧ Y = 0) →
    S 3 (fun i => S 3 (fun j => if (Q + i * X ^ 2 + j * Y ^ 2) % 3 = 0 then 1 else 0)) = 3 := by
  decide

private theorem local_count (m x y : ℕ) (hm : 0 < m) :
    S 3 (fun i => S 3 (fun j =>
      if (i * (3 * m) + x) ^ 3 + (j * (3 * m) + y) ^ 3 ≡ 1 [MOD 27 * m] then 1 else 0)) =
      3 * (if x ^ 3 + y ^ 3 ≡ 1 [MOD 9 * m] then 1 else 0) := by
  by_cases hP : x ^ 3 + y ^ 3 ≡ 1 [MOD 9 * m]
  · rw [if_pos hP, mul_one]
    have hA : (x ^ 3 + y ^ 3) % (9 * m) = 1 := by
      have h1 : 1 % (9 * m) = 1 := mod_eq_of_lt (by omega)
      have := hP
      unfold Nat.ModEq at this
      rw [this, h1]
    have hnot : ¬ (x % 3 = 0 ∧ y % 3 = 0) := by
      rintro ⟨hx, hy⟩
      have h9 : (x ^ 3 + y ^ 3) % 9 = 1 := by
        rw [← mod_mod_of_dvd (x ^ 3 + y ^ 3) (dvd_mul_right 9 m), hA]
      obtain ⟨u, rfl⟩ : 3 ∣ x := dvd_of_mod_eq_zero hx
      obtain ⟨v, rfl⟩ : 3 ∣ y := dvd_of_mod_eq_zero hy
      have e : (3 * u) ^ 3 + (3 * v) ^ 3 = 9 * (3 * (u ^ 3 + v ^ 3)) := by grind
      rw [e, mul_mod_right] at h9
      omega
    obtain ⟨q, hq⟩ : ∃ q, (x ^ 3 + y ^ 3) / (9 * m) = q := ⟨_, rfl⟩
    have key : ∀ i j, ((i * (3 * m) + x) ^ 3 + (j * (3 * m) + y) ^ 3 ≡ 1 [MOD 27 * m] ↔
        (q % 3 + i * (x % 3) ^ 2 + j * (y % 3) ^ 2) % 3 = 0) := by
      intro i j
      obtain ⟨N, hN⟩ : ∃ N, N = i * x ^ 2 + j * y ^ 2 +
          3 * (i ^ 2 * m * x + i ^ 3 * m ^ 2 + (j ^ 2 * m * y + j ^ 3 * m ^ 2)) := ⟨_, rfl⟩
      have e : (i * (3 * m) + x) ^ 3 + (j * (3 * m) + y) ^ 3 = (x ^ 3 + y ^ 3) + 9 * m * N := by
        grind
      have h27 : 1 % (27 * m) = 1 := mod_eq_of_lt (by omega)
      have hmod : ((x ^ 3 + y ^ 3) + 9 * m * N) % (27 * m) = 1 + 9 * m * ((q + N) % 3) := by
        rw [show 27 * m = 9 * m * 3 by omega, mod_mul, add_mul_mod_self_left, hA,
          add_mul_div_left (x ^ 3 + y ^ 3) N (show 0 < 9 * m by omega), hq]
      have h1 : q + N ≡ q + i * x ^ 2 + j * y ^ 2 [MOD 3] := by
        unfold Nat.ModEq
        omega
      have h2 : q + i * x ^ 2 + j * y ^ 2 ≡ q % 3 + i * (x % 3) ^ 2 + j * (y % 3) ^ 2 [MOD 3] :=
        ((mod_modEq q 3).symm.add (((mod_modEq x 3).symm.pow 2).mul_left i)).add
          (((mod_modEq y 3).symm.pow 2).mul_left j)
      have h3 : (q + N) % 3 = (q % 3 + i * (x % 3) ^ 2 + j * (y % 3) ^ 2) % 3 := h1.trans h2
      unfold Nat.ModEq
      rw [e, hmod, h27, ← h3]
      constructor
      · aesop
      · intro h
        rw [h, mul_zero, add_zero]
    simp only [key]
    exact fin_check (q % 3) (mod_lt _ (by omega)) (x % 3) (mod_lt _ (by omega))
      (y % 3) (mod_lt _ (by omega)) hnot
  · rw [if_neg hP, Nat.mul_zero]
    have h0 : ∀ i j, ¬ ((i * (3 * m) + x) ^ 3 + (j * (3 * m) + y) ^ 3 ≡ 1 [MOD 27 * m]) := by
      intro i j h
      apply hP
      have h' : (i * (3 * m) + x) ^ 3 + (j * (3 * m) + y) ^ 3 ≡ 1 [MOD 9 * m] :=
        Nat.ModEq.of_mul_right 3 (by rw [show 9 * m * 3 = 27 * m by omega]; exact h)
      exact ((shift_mod i m x).add (shift_mod j m y)).symm.trans h'
    simp only [h0, ↓reduceIte]
    rw [S_const, S_const]

private theorem lift27 (m : ℕ) (hm : 0 < m) : G (27 * m) (9 * m) = 3 * G (9 * m) (3 * m) := by
  unfold G
  rw [split2 (3 * m) (9 * m) (by omega), ← S_mul]
  refine S_congr fun x _ => ?_
  rw [← S_mul]
  refine S_congr fun y _ => ?_
  exact local_count m x y hm

private theorem step (m : ℕ) (hm : 0 < m) : a (27 * m) = 3 * a (9 * m) := by
  rw [a_eq, a_eq]
  have h1 := lift9 (3 * m)
  rw [show 9 * (3 * m) = 27 * m by omega, show 3 * (3 * m) = 9 * m by omega] at h1
  rw [h1, lift27 m hm, lift9 m]
  omega

private theorem base : a 9 = 18 := by
  decide +kernel

theorem part1 : ∀ e : ℕ, 1 < e → a (3 ^ e) = 2 * 3 ^ e := by
  intro e he
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  clear he
  induction k with
  | zero => exact base
  | succ k ih =>
    have h1 : (3 : ℕ) ^ (k + 1 + 2) = 27 * 3 ^ k := by grind
    have h2 : (3 : ℕ) ^ (k + 2) = 9 * 3 ^ k := by
      rw [pow_add, pow_two]
      omega
    have hpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
    rw [h2] at ih
    rw [h1, step (3 ^ k) hpos, ih]
    omega

end R087412

namespace A087412PrimePowers

open Finset OMA.S_oeis_a087412_c2

/-- Rewrite `a n` as the cardinality of solutions in `ZMod n × ZMod n` for `n > 0`. -/
private lemma a_eq_zmod_card (n : ℕ) [NeZero n] :
    a n = ((Finset.univ : Finset (ZMod n × ZMod n)).filter fun q => q.1 ^ 3 + q.2 ^ 3 = 1).card := by
  unfold a
  apply Finset.card_bij (fun q _ => ((q.1.val : ZMod n), (q.2.val : ZMod n)))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    have hcast : ((q.1.val ^ 3 + q.2.val ^ 3 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff _ _ n).mpr hq
    simpa [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hcast
  · intro q₁ _ q₂ _ h
    simp only [Prod.mk.injEq] at h
    have h1 : q₁.1.val = q₂.1.val := by
      have := congrArg ZMod.val h.1
      rwa [ZMod.val_natCast_of_lt q₁.1.isLt, ZMod.val_natCast_of_lt q₂.1.isLt] at this
    have h2 : q₁.2.val = q₂.2.val := by
      have := congrArg ZMod.val h.2
      rwa [ZMod.val_natCast_of_lt q₁.2.isLt, ZMod.val_natCast_of_lt q₂.2.isLt] at this
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(⟨q.1.val, ZMod.val_lt q.1⟩, ⟨q.2.val, ZMod.val_lt q.2⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hq
    · simp

private lemma val_castHom_eq_mod {a b : ℕ} [NeZero a] [NeZero b] (h : b ∣ a) (x : ZMod a) :
    (ZMod.castHom h (ZMod b) x).val = x.val % b := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast, ZMod.val_natCast]

/-- Hensel lifting: for prime `p ≠ 3` and `M` divisible by `p` (`M > 0`), `a (p * M) = p * a M`. -/
private lemma a_hensel_step {p M : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3)
    (hM0 : 0 < M) (hpM : p ∣ M) : a (p * M) = p * a M := by
  have hp_pos : 0 < p := hp.out.pos
  have : NeZero (p * M) := ⟨by positivity⟩
  have : NeZero M := ⟨by positivity⟩
  have hdvd : M ∣ p * M := dvd_mul_left M p
  let proj : ZMod (p * M) × ZMod (p * M) → ZMod M × ZMod M :=
    fun q => (ZMod.castHom hdvd (ZMod M) q.1, ZMod.castHom hdvd (ZMod M) q.2)
  let S_hi := (Finset.univ : Finset (ZMod (p * M) × ZMod (p * M))).filter
    fun q => q.1 ^ 3 + q.2 ^ 3 = 1
  let S_lo := (Finset.univ : Finset (ZMod M × ZMod M)).filter
    fun q => q.1 ^ 3 + q.2 ^ 3 = 1
  rw [a_eq_zmod_card (p * M), a_eq_zmod_card M]
  change S_hi.card = p * S_lo.card
  rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := S_lo)]
  · rw [Finset.sum_const_nat (m := p)]
    · ring
    · intro q hq
      simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      let x0 : ℕ := q.1.val
      let y0 : ℕ := q.2.val
      have hx0 : x0 < M := ZMod.val_lt q.1
      have hy0 : y0 < M := ZMod.val_lt q.2
      have hmodM : x0 ^ 3 + y0 ^ 3 ≡ 1 [MOD M] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simpa [x0, y0, Nat.cast_add, Nat.cast_pow, Nat.cast_one, ZMod.natCast_zmod_val] using hq
      have hM_ge2 : 2 ≤ M := by
        obtain ⟨k, rfl⟩ := hpM
        have hk : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · omega
          · exact hk
        have := hp.out.two_le
        nlinarith
      have h1M : 1 % M = 1 := Nat.mod_eq_of_lt (by omega)
      have hrem : (x0 ^ 3 + y0 ^ 3) % M = 1 := by
        unfold Nat.ModEq at hmodM
        rw [hmodM, h1M]
      set K : ℕ := (x0 ^ 3 + y0 ^ 3) / M
      have hsum_eq : x0 ^ 3 + y0 ^ 3 = 1 + M * K := by
        have := Nat.div_add_mod (x0 ^ 3 + y0 ^ 3) M
        rw [← this, hrem]; ring
      have hnot0 : ¬ ((x0 : ZMod p) = 0 ∧ (y0 : ZMod p) = 0) := by
        rintro ⟨hx, hy⟩
        have hmodp : x0 ^ 3 + y0 ^ 3 ≡ 1 [MOD p] := hmodM.of_dvd hpM
        have hzp : ((x0 : ZMod p) ^ 3 + (y0 : ZMod p) ^ 3) = 1 := by
          have := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmodp
          simpa [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using this
        rw [hx, hy] at hzp
        norm_num at hzp
      have h3ne : (3 : ZMod p) ≠ 0 := by
        intro h3
        have hd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
        have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hd3
        have h2 : 2 ≤ p := hp.out.two_le
        interval_cases p
        · norm_num at hd3
        · exact hp3 rfl
      -- Solutions in the fiber correspond bijectively to `(i, j) ∈ ZMod p × ZMod p` with
      -- `K + 3 * i * x0^2 + 3 * j * y0^2 = 0` in `ZMod p`.
      let T := (Finset.univ : Finset (ZMod p × ZMod p)).filter fun ij =>
        (K : ZMod p) + 3 * ij.1 * (x0 : ZMod p) ^ 2 + 3 * ij.2 * (y0 : ZMod p) ^ 2 = 0
      have hcard_eq : (S_hi.filter fun r => proj r = q).card = T.card := by
        apply Finset.card_bij (fun r _ =>
          ((((r.1.val - x0) / M : ℕ) : ZMod p), (((r.2.val - y0) / M : ℕ) : ZMod p)))
        · intro r hr
          simp only [Finset.mem_filter, S_hi, Finset.mem_univ, true_and, T] at hr ⊢
          rcases hr with ⟨hr_sol, hr_proj⟩
          have hr1_eq : r.1.val % M = x0 := by
            have := congrArg ZMod.val (Prod.mk.inj hr_proj).1
            rwa [val_castHom_eq_mod hdvd r.1] at this
          have hr2_eq : r.2.val % M = y0 := by
            have := congrArg ZMod.val (Prod.mk.inj hr_proj).2
            rwa [val_castHom_eq_mod hdvd r.2] at this
          set i : ℕ := r.1.val / M
          set j : ℕ := r.2.val / M
          have hr1_val : r.1.val = x0 + M * i := by
            have := Nat.div_add_mod r.1.val M
            rw [← this, hr1_eq]; ring
          have hr2_val : r.2.val = y0 + M * j := by
            have := Nat.div_add_mod r.2.val M
            rw [← this, hr2_eq]; ring
          have hi_eq : (r.1.val - x0) / M = i := by
            rw [hr1_val, Nat.add_sub_cancel_left, Nat.mul_div_right _ hM0]
          have hj_eq : (r.2.val - y0) / M = j := by
            rw [hr2_val, Nat.add_sub_cancel_left, Nat.mul_div_right _ hM0]
          rw [hi_eq, hj_eq]
          have hmod_pM : r.1.val ^ 3 + r.2.val ^ 3 ≡ 1 [MOD p * M] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            simpa [Nat.cast_add, Nat.cast_pow, Nat.cast_one, ZMod.natCast_zmod_val] using hr_sol
          obtain ⟨t, ht⟩ := hpM
          have hexp : r.1.val ^ 3 + r.2.val ^ 3 =
              1 + M * (K + 3 * i * x0 ^ 2 + 3 * j * y0 ^ 2) +
                (p * M) * (t * (3 * i ^ 2 * x0 + 3 * j ^ 2 * y0 + M * (i ^ 3 + j ^ 3))) := by
            rw [hr1_val, hr2_val]
            have hcube : (x0 + M * i) ^ 3 + (y0 + M * j) ^ 3 =
                (x0 ^ 3 + y0 ^ 3) + M * (3 * i * x0 ^ 2 + 3 * j * y0 ^ 2) +
                  M * M * (3 * i ^ 2 * x0 + 3 * j ^ 2 * y0 + M * (i ^ 3 + j ^ 3)) := by ring
            rw [hcube, hsum_eq]
            conv_lhs => rhs; lhs; lhs; rw [ht]
            ring
          have h1pM : 1 % (p * M) = 1 := Nat.mod_eq_of_lt (by nlinarith)
          have hdiv_p : p ∣ K + 3 * i * x0 ^ 2 + 3 * j * y0 ^ 2 := by
            unfold Nat.ModEq at hmod_pM
            rw [hexp, h1pM, Nat.add_mul_mod_self_left] at hmod_pM
            have hsub : M * (K + 3 * i * x0 ^ 2 + 3 * j * y0 ^ 2) % (p * M) = 0 := by
              have hlt : 1 < p * M := by nlinarith
              have h1 : (1 + M * (K + 3 * i * x0 ^ 2 + 3 * j * y0 ^ 2)) % (p * M) =
                  (1 + M * (K + 3 * i * x0 ^ 2 + 3 * j * y0 ^ 2) % (p * M)) % (p * M) := by
                rw [Nat.add_mod, h1pM]
              rw [h1] at hmod_pM
              have hlt2 := Nat.mod_lt (M * (K + 3 * i * x0 ^ 2 + 3 * j * y0 ^ 2)) (by positivity : 0 < p * M)
              by_cases hc : 1 + M * (K + 3 * i * x0 ^ 2 + 3 * j * y0 ^ 2) % (p * M) < p * M
              · rw [Nat.mod_eq_of_lt hc] at hmod_pM; omega
              · have heq : 1 + M * (K + 3 * i * x0 ^ 2 + 3 * j * y0 ^ 2) % (p * M) = p * M := by omega
                rw [heq, Nat.mod_self] at hmod_pM; omega
            have hdvd_pM : p * M ∣ M * (K + 3 * i * x0 ^ 2 + 3 * j * y0 ^ 2) :=
              Nat.dvd_of_mod_eq_zero hsub
            rw [mul_comm p M] at hdvd_pM
            exact (Nat.mul_dvd_mul_iff_left hM0).mp hdvd_pM
          have hzp := (ZMod.natCast_eq_zero_iff _ p).mpr hdiv_p
          simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hzp
        · intro r₁ hr₁ r₂ hr₂ heq
          simp only [Finset.mem_filter, S_hi, Finset.mem_univ, true_and] at hr₁ hr₂
          simp only [Prod.mk.injEq] at heq
          have hr1a : r₁.1.val % M = x0 := by
            have := congrArg ZMod.val (Prod.mk.inj hr₁.2).1
            rwa [val_castHom_eq_mod hdvd r₁.1] at this
          have hr1b : r₁.2.val % M = y0 := by
            have := congrArg ZMod.val (Prod.mk.inj hr₁.2).2
            rwa [val_castHom_eq_mod hdvd r₁.2] at this
          have hr2a : r₂.1.val % M = x0 := by
            have := congrArg ZMod.val (Prod.mk.inj hr₂.2).1
            rwa [val_castHom_eq_mod hdvd r₂.1] at this
          have hr2b : r₂.2.val % M = y0 := by
            have := congrArg ZMod.val (Prod.mk.inj hr₂.2).2
            rwa [val_castHom_eq_mod hdvd r₂.2] at this
          have hlt1a : (r₁.1.val - x0) / M < p := by
            have := ZMod.val_lt r₁.1
            rw [Nat.div_lt_iff_lt_mul hM0]; omega
          have hlt2a : (r₂.1.val - x0) / M < p := by
            have := ZMod.val_lt r₂.1
            rw [Nat.div_lt_iff_lt_mul hM0]; omega
          have hlt1b : (r₁.2.val - y0) / M < p := by
            have := ZMod.val_lt r₁.2
            rw [Nat.div_lt_iff_lt_mul hM0]; omega
          have hlt2b : (r₂.2.val - y0) / M < p := by
            have := ZMod.val_lt r₂.2
            rw [Nat.div_lt_iff_lt_mul hM0]; omega
          have hqa : (r₁.1.val - x0) / M = (r₂.1.val - x0) / M := by
            have := congrArg ZMod.val heq.1
            rwa [ZMod.val_natCast_of_lt hlt1a, ZMod.val_natCast_of_lt hlt2a] at this
          have hqb : (r₁.2.val - y0) / M = (r₂.2.val - y0) / M := by
            have := congrArg ZMod.val heq.2
            rwa [ZMod.val_natCast_of_lt hlt1b, ZMod.val_natCast_of_lt hlt2b] at this
          have hv1 : r₁.1.val = r₂.1.val := by
            have h1 := Nat.div_add_mod r₁.1.val M
            have h2 := Nat.div_add_mod r₂.1.val M
            have hd1 : (r₁.1.val - x0) / M = r₁.1.val / M := by
              rw [show r₁.1.val - x0 = M * (r₁.1.val / M) by omega, Nat.mul_div_right _ hM0]
            have hd2 : (r₂.1.val - x0) / M = r₂.1.val / M := by
              rw [show r₂.1.val - x0 = M * (r₂.1.val / M) by omega, Nat.mul_div_right _ hM0]
            have hdiv : r₁.1.val / M = r₂.1.val / M := by omega
            rw [← h1, ← h2, hr1a, hr2a, hdiv]
          have hv2 : r₁.2.val = r₂.2.val := by
            have h1 := Nat.div_add_mod r₁.2.val M
            have h2 := Nat.div_add_mod r₂.2.val M
            have hd1 : (r₁.2.val - y0) / M = r₁.2.val / M := by
              rw [show r₁.2.val - y0 = M * (r₁.2.val / M) by omega, Nat.mul_div_right _ hM0]
            have hd2 : (r₂.2.val - y0) / M = r₂.2.val / M := by
              rw [show r₂.2.val - y0 = M * (r₂.2.val / M) by omega, Nat.mul_div_right _ hM0]
            have hdiv : r₁.2.val / M = r₂.2.val / M := by omega
            rw [← h1, ← h2, hr1b, hr2b, hdiv]
          exact Prod.ext ((ZMod.val_injective (p * M)) hv1) ((ZMod.val_injective (p * M)) hv2)
        · intro ij hij
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hij
          set i : ℕ := ij.1.val
          set j : ℕ := ij.2.val
          have hi : i < p := ZMod.val_lt ij.1
          have hj : j < p := ZMod.val_lt ij.2
          have hlt1 : x0 + M * i < p * M := by nlinarith
          have hlt2 : y0 + M * j < p * M := by nlinarith
          refine ⟨(((x0 + M * i : ℕ) : ZMod (p * M)), ((y0 + M * j : ℕ) : ZMod (p * M))), ?_, ?_⟩
          · simp only [Finset.mem_filter, S_hi, Finset.mem_univ, true_and]
            constructor
            · obtain ⟨t, ht⟩ := hpM
              have hdiv_p : p ∣ K + 3 * i * x0 ^ 2 + 3 * j * y0 ^ 2 := by
                rw [← ZMod.natCast_eq_zero_iff]
                simpa [i, j, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val] using hij
              obtain ⟨c, hc⟩ := hdiv_p
              have hexp : (x0 + M * i) ^ 3 + (y0 + M * j) ^ 3 =
                  1 + (p * M) * (c + t * (3 * i ^ 2 * x0 + 3 * j ^ 2 * y0 + M * (i ^ 3 + j ^ 3))) := by
                have hcube : (x0 + M * i) ^ 3 + (y0 + M * j) ^ 3 =
                    (x0 ^ 3 + y0 ^ 3) + M * (3 * i * x0 ^ 2 + 3 * j * y0 ^ 2) +
                      M * M * (3 * i ^ 2 * x0 + 3 * j ^ 2 * y0 + M * (i ^ 3 + j ^ 3)) := by ring
                rw [hcube, hsum_eq]
                have hlin : 1 + M * K + M * (3 * i * x0 ^ 2 + 3 * j * y0 ^ 2) =
                    1 + M * (K + 3 * i * x0 ^ 2 + 3 * j * y0 ^ 2) := by ring
                rw [hlin, hc]
                conv_lhs => rhs; lhs; lhs; rw [ht]
                ring
              have hmod : (x0 + M * i) ^ 3 + (y0 + M * j) ^ 3 ≡ 1 [MOD p * M] := by
                unfold Nat.ModEq
                rw [hexp, Nat.add_mul_mod_self_left]
              have hcast := (ZMod.natCast_eq_natCast_iff _ _ (p * M)).mpr hmod
              simpa [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hcast
            · apply Prod.ext
              · change ZMod.castHom hdvd (ZMod M) ((x0 + M * i : ℕ) : ZMod (p * M)) = q.1
                rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
                exact ZMod.natCast_zmod_val q.1
              · change ZMod.castHom hdvd (ZMod M) ((y0 + M * j : ℕ) : ZMod (p * M)) = q.2
                rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
                exact ZMod.natCast_zmod_val q.2
          · apply Prod.ext
            · rw [ZMod.val_natCast_of_lt hlt1, Nat.add_sub_cancel_left, Nat.mul_div_right _ hM0]
              exact ZMod.natCast_zmod_val ij.1
            · rw [ZMod.val_natCast_of_lt hlt2, Nat.add_sub_cancel_left, Nat.mul_div_right _ hM0]
              exact ZMod.natCast_zmod_val ij.2
      rw [hcard_eq]
      -- Now show `T.card = p`.
      by_cases hx : (x0 : ZMod p) = 0
      · have hy : (y0 : ZMod p) ≠ 0 := fun h => hnot0 ⟨hx, h⟩
        have hc : (3 : ZMod p) * (y0 : ZMod p) ^ 2 ≠ 0 := mul_ne_zero h3ne (pow_ne_zero 2 hy)
        have hbij : T.card = (Finset.univ : Finset (ZMod p)).card := by
          apply Finset.card_bij (fun ij _ => ij.1)
          · intro _ _; exact Finset.mem_univ _
          · intro ij₁ h₁ ij₂ h₂ hfst
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hx] at h₁ h₂
            apply Prod.ext hfst
            have : (3 : ZMod p) * (y0 : ZMod p) ^ 2 * ij₁.2 =
                (3 : ZMod p) * (y0 : ZMod p) ^ 2 * ij₂.2 := by
              linear_combination h₁ - h₂
            exact mul_left_cancel₀ hc this
          · intro i _
            refine ⟨(i, -((K : ZMod p) * ((3 : ZMod p) * (y0 : ZMod p) ^ 2)⁻¹)), ?_, rfl⟩
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hx]
            have hlin : (K : ZMod p) + 3 * i * 0 ^ 2 +
                3 * -((K : ZMod p) * ((3 : ZMod p) * (y0 : ZMod p) ^ 2)⁻¹) * (y0 : ZMod p) ^ 2 =
                (K : ZMod p) *
                  (1 - ((3 : ZMod p) * (y0 : ZMod p) ^ 2)⁻¹ * ((3 : ZMod p) * (y0 : ZMod p) ^ 2)) := by
              ring
            rw [hlin, inv_mul_cancel₀ hc, sub_self, mul_zero]
        rw [hbij, Finset.card_univ, ZMod.card]
      · have hc : (3 : ZMod p) * (x0 : ZMod p) ^ 2 ≠ 0 := mul_ne_zero h3ne (pow_ne_zero 2 hx)
        have hbij : T.card = (Finset.univ : Finset (ZMod p)).card := by
          apply Finset.card_bij (fun ij _ => ij.2)
          · intro _ _; exact Finset.mem_univ _
          · intro ij₁ h₁ ij₂ h₂ hsnd
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
            apply Prod.ext _ hsnd
            have : (3 : ZMod p) * (x0 : ZMod p) ^ 2 * ij₁.1 =
                (3 : ZMod p) * (x0 : ZMod p) ^ 2 * ij₂.1 := by
              rw [hsnd] at h₁
              linear_combination h₁ - h₂
            exact mul_left_cancel₀ hc this
          · intro j _
            refine ⟨(-(((K : ZMod p) + 3 * j * (y0 : ZMod p) ^ 2) *
                ((3 : ZMod p) * (x0 : ZMod p) ^ 2)⁻¹), j), ?_, rfl⟩
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
            have hlin : (K : ZMod p) +
                3 * (-(((K : ZMod p) + 3 * j * (y0 : ZMod p) ^ 2) *
                  ((3 : ZMod p) * (x0 : ZMod p) ^ 2)⁻¹)) * (x0 : ZMod p) ^ 2 +
                3 * j * (y0 : ZMod p) ^ 2 =
                ((K : ZMod p) + 3 * j * (y0 : ZMod p) ^ 2) *
                  (1 - ((3 : ZMod p) * (x0 : ZMod p) ^ 2)⁻¹ * ((3 : ZMod p) * (x0 : ZMod p) ^ 2)) := by
              ring
            rw [hlin, inv_mul_cancel₀ hc, sub_self, mul_zero]
        rw [hbij, Finset.card_univ, ZMod.card]
  · intro q hq
    simp only [Finset.mem_coe, S_hi, S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    have h1 := congrArg (ZMod.castHom hdvd (ZMod M)) hq
    simpa [proj, map_add, map_pow, map_one] using h1

private lemma a_prime_pow {p : ℕ} [hp : Fact p.Prime] (hp3 : p ≠ 3) (e : ℕ) (he : 1 ≤ e) :
    a (p ^ e) = p ^ (e - 1) * a p := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  clear he
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', a_hensel_step hp3 (pow_pos hp.out.pos _) (dvd_pow_self p (by omega)), ih,
      pow_succ', mul_assoc]

private lemma a_prime_mod3_eq2 {p : ℕ} [hp : Fact p.Prime] (hmod : p % 3 = 2) :
    a p = p := by
  rw [a_eq_zmod_card p]
  have hcube_inj : Function.Injective (fun y : ZMod p => y ^ 3) := by
    intro y₁ y₂ h
    by_cases h1 : y₁ = 0
    · subst h1
      have h2 : y₂ ^ 3 = 0 := by simpa using h.symm
      exact (eq_zero_of_pow_eq_zero h2).symm
    · have h2 : y₂ ≠ 0 := by
        rintro rfl
        have : y₁ ^ 3 = 0 := by simpa using h
        exact h1 (eq_zero_of_pow_eq_zero this)
      set u : ZMod p := y₁ * y₂⁻¹
      have hu0 : u ≠ 0 := mul_ne_zero h1 (inv_ne_zero h2)
      have hu3 : u ^ 3 = 1 := by
        simp only [u, mul_pow, inv_pow, h, mul_inv_cancel₀ (pow_ne_zero 3 h2)]
      have hflt : u ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu0
      have hp1 : p - 1 = 3 * (p / 3) + 1 := by omega
      rw [hp1, pow_succ, pow_mul, hu3, one_pow, one_mul] at hflt
      have : y₁ * y₂⁻¹ * y₂ = 1 * y₂ := congrArg (· * y₂) hflt
      rwa [inv_mul_cancel_right₀ h2, one_mul] at this
  have hcube_bij : Function.Bijective (fun y : ZMod p => y ^ 3) :=
    (Finite.injective_iff_bijective).mp hcube_inj
  have hbij : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        fun q => q.1 ^ 3 + q.2 ^ 3 = 1).card = (Finset.univ : Finset (ZMod p)).card := by
    apply Finset.card_bij (fun q _ => q.1)
    · intro _ _; exact Finset.mem_univ _
    · intro q₁ h₁ q₂ h₂ hfst
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      apply Prod.ext hfst
      apply hcube_inj
      rw [hfst] at h₁
      linear_combination h₁ - h₂
    · intro x _
      obtain ⟨y, hy⟩ := hcube_bij.2 (1 - x ^ 3)
      refine ⟨(x, y), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      linear_combination hy
  rw [hbij, Finset.card_univ, ZMod.card]

theorem part2 : ∀ p e : ℕ, p.Prime → p % 3 = 2 → a (p ^ e) = p ^ e := by
  intro p e hp hmod
  have : Fact p.Prime := ⟨hp⟩
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [pow_zero]; decide
  · have hp3 : p ≠ 3 := by omega
    rw [a_prime_pow hp3 e he, a_prime_mod3_eq2 hmod, ← pow_succ, Nat.sub_add_cancel he]

private lemma card_sq_eq (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) :
    (((Finset.univ : Finset (ZMod p)).filter fun u => u ^ 2 = c).card : ℤ) =
      1 + quadraticChar (ZMod p) c := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd2
    have := hp.out.two_le
    omega
  by_cases hc : c = 0
  · subst hc
    have hfilt : ((Finset.univ : Finset (ZMod p)).filter fun u => u ^ 2 = 0) = {0} := by
      ext u
      simp [pow_eq_zero_iff]
    rw [hfilt, Finset.card_singleton, quadraticChar_zero]
    norm_num
  · by_cases hsq : IsSquare c
    · obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := by
        rintro rfl; simp at hr; exact hc hr
      have hne : r ≠ -r := by
        intro heq
        have : (2 : ZMod p) * r = 0 := by linear_combination heq
        exact mul_ne_zero h2ne hr0 this
      have hfilt : ((Finset.univ : Finset (ZMod p)).filter fun u => u ^ 2 = c) = {r, -r} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [hr, ← pow_two, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hfilt, Finset.card_pair hne, quadraticChar_apply, quadraticCharFun, if_neg hc,
        if_pos ⟨r, hr⟩]
      norm_num
    · have hfilt : ((Finset.univ : Finset (ZMod p)).filter fun u => u ^ 2 = c) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hu
        exact hsq ⟨u, by rw [← pow_two, hu]⟩
      rw [hfilt, Finset.card_empty, quadraticChar_apply, quadraticCharFun, if_neg hc, if_neg hsq]
      norm_num

private lemma a_prime_legendre (p : ℕ) [hp : Fact p.Prime] (hp3 : p ≠ 3) :
    (a p : ℤ) =
      (p : ℤ) - 1 +
        ∑ b ∈ Finset.Ico 1 p,
          legendreSym p (((12 * (b : ZMod p)⁻¹ - 3 * (b : ZMod p) ^ 2).val : ℕ) : ℤ) := by
  by_cases hp2 : p = 2
  · subst hp2
    have ha2 : a 2 = 2 := by decide
    rw [ha2]
    have hico : Finset.Ico 1 2 = {1} := by decide
    rw [hico, Finset.sum_singleton]
    have h1 : (12 * ((1 : ℕ) : ZMod 2)⁻¹ - 3 * ((1 : ℕ) : ZMod 2) ^ 2 : ZMod 2) = 1 := by
      have h9 : ((9 : ℕ) : ZMod 2) = ((1 : ℕ) : ZMod 2) :=
        (ZMod.natCast_eq_natCast_iff 9 1 2).mpr (by decide)
      norm_num
      simpa using h9
    rw [h1, ZMod.val_one, Nat.cast_one, legendreSym.at_one]
    norm_num
  · have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd2
      have := hp.out.two_le
      omega
    have h3ne : (3 : ZMod p) ≠ 0 := by
      intro h3
      have hd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
      have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hd3
      have := hp.out.two_le
      interval_cases p
      · exact hp2 rfl
      · exact hp3 rfl
    have h6ne : (6 : ZMod p) ≠ 0 := by
      rw [show (6 : ZMod p) = 2 * 3 by norm_num]
      exact mul_ne_zero h2ne h3ne
    rw [a_eq_zmod_card p]
    let S := (Finset.univ : Finset (ZMod p × ZMod p)).filter fun q => q.1 ^ 3 + q.2 ^ 3 = 1
    change (S.card : ℤ) = _
    have hfiber : S.card = ∑ b ∈ Finset.Ico 1 p,
        (S.filter fun q => (q.1 + q.2).val = b).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun q : ZMod p × ZMod p => (q.1 + q.2).val)
        (t := Finset.Ico 1 p)]
      intro q hq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Finset.mem_coe, Finset.mem_Ico]
      refine ⟨?_, ZMod.val_lt _⟩
      by_contra h0
      have hz : (q.1 + q.2).val = 0 := by omega
      have hsum0 : q.1 + q.2 = 0 := (ZMod.val_eq_zero _).mp hz
      have hq2 : q.2 = -q.1 := eq_neg_of_add_eq_zero_right hsum0
      rw [hq2] at hq
      have : q.1 ^ 3 + (-q.1) ^ 3 = 0 := by ring
      rw [this] at hq
      exact zero_ne_one hq
    rw [hfiber, Nat.cast_sum]
    have hterm : ∀ b ∈ Finset.Ico 1 p,
        ((S.filter fun q => (q.1 + q.2).val = b).card : ℤ) =
          1 + legendreSym p (((12 * (b : ZMod p)⁻¹ - 3 * (b : ZMod p) ^ 2).val : ℕ) : ℤ) := by
      intro b hb
      simp only [Finset.mem_Ico] at hb
      have hbne : (b : ZMod p) ≠ 0 := by
        intro h0
        have := (ZMod.natCast_eq_zero_iff b p).mp h0
        have := Nat.le_of_dvd (by omega) this
        omega
      let c : ZMod p := 12 * (b : ZMod p)⁻¹ - 3 * (b : ZMod p) ^ 2
      have hbij : (S.filter fun q => (q.1 + q.2).val = b).card =
          ((Finset.univ : Finset (ZMod p)).filter fun u => u ^ 2 = c).card := by
        apply Finset.card_bij (fun q _ => 6 * q.1 - 3 * (b : ZMod p))
        · intro q hq
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          rcases hq with ⟨hsol, hval⟩
          have hsum : q.1 + q.2 = (b : ZMod p) := by
            rw [← hval, ZMod.natCast_zmod_val]
          have hq2 : q.2 = (b : ZMod p) - q.1 := eq_sub_of_add_eq' hsum
          rw [hq2] at hsol
          have hfact : q.1 ^ 3 + ((b : ZMod p) - q.1) ^ 3 =
              (b : ZMod p) * (3 * q.1 ^ 2 - 3 * (b : ZMod p) * q.1 + (b : ZMod p) ^ 2) := by ring
          rw [hfact] at hsol
          have hquad : 3 * q.1 ^ 2 - 3 * (b : ZMod p) * q.1 + (b : ZMod p) ^ 2 = (b : ZMod p)⁻¹ := by
            have := congrArg ((b : ZMod p)⁻¹ * ·) hsol
            rwa [← mul_assoc, inv_mul_cancel₀ hbne, one_mul, mul_one] at this
          calc (6 * q.1 - 3 * (b : ZMod p)) ^ 2
              = 12 * (3 * q.1 ^ 2 - 3 * (b : ZMod p) * q.1 + (b : ZMod p) ^ 2) -
                  3 * (b : ZMod p) ^ 2 := by ring
            _ = c := by rw [hquad]
        · intro q₁ h₁ q₂ h₂ heq
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          have hsum1 : q₁.1 + q₁.2 = (b : ZMod p) := by rw [← h₁.2, ZMod.natCast_zmod_val]
          have hsum2 : q₂.1 + q₂.2 = (b : ZMod p) := by rw [← h₂.2, ZMod.natCast_zmod_val]
          have h1eq : q₁.1 = q₂.1 := by
            have : (6 : ZMod p) * q₁.1 = 6 * q₂.1 := by linear_combination heq
            exact mul_left_cancel₀ h6ne this
          have h2eq : q₁.2 = q₂.2 := by linear_combination hsum1 - hsum2 - h1eq
          exact Prod.ext h1eq h2eq
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          let x : ZMod p := (u + 3 * (b : ZMod p)) * (6 : ZMod p)⁻¹
          refine ⟨(x, (b : ZMod p) - x), ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · have h6x : 6 * x - 3 * (b : ZMod p) = u := by
                simp only [x]
                rw [mul_comm (6 : ZMod p), mul_assoc, inv_mul_cancel₀ h6ne, mul_one]
                ring
              have h12 : (12 : ZMod p) * (3 * x ^ 2 - 3 * (b : ZMod p) * x + (b : ZMod p) ^ 2) =
                  12 * (b : ZMod p)⁻¹ := by
                have hsq := congrArg (· ^ 2) h6x
                rw [hu] at hsq
                linear_combination hsq
              have h12ne : (12 : ZMod p) ≠ 0 := by
                rw [show (12 : ZMod p) = 2 * 6 by norm_num]
                exact mul_ne_zero h2ne h6ne
              have hquad : 3 * x ^ 2 - 3 * (b : ZMod p) * x + (b : ZMod p) ^ 2 = (b : ZMod p)⁻¹ :=
                mul_left_cancel₀ h12ne h12
              calc x ^ 3 + ((b : ZMod p) - x) ^ 3
                  = (b : ZMod p) * (3 * x ^ 2 - 3 * (b : ZMod p) * x + (b : ZMod p) ^ 2) := by ring
                _ = (b : ZMod p) * (b : ZMod p)⁻¹ := by rw [hquad]
                _ = 1 := mul_inv_cancel₀ hbne
            · rw [add_sub_cancel, ZMod.val_natCast_of_lt hb.2]
          · simp only [x]
            rw [mul_comm (6 : ZMod p), mul_assoc, inv_mul_cancel₀ h6ne, mul_one]
            ring
      rw [hbij, card_sq_eq p hp2 c]
      have hleg : legendreSym p ((c.val : ℕ) : ℤ) = quadraticChar (ZMod p) c := by
        rw [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hleg]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, mul_one]
    have hp1 : 1 ≤ p := hp.out.one_le
    omega

theorem part3 :
    ∀ (p : ℕ) [Fact p.Prime] (e : ℕ), p ≠ 3 → 1 ≤ e →
      (a (p ^ e) : ℤ) =
        (p ^ (e - 1) : ℤ) *
          ((p : ℤ) - 1 +
            ∑ b ∈ Finset.Ico 1 p,
              legendreSym p (((12 * (b : ZMod p)⁻¹ - 3 * (b : ZMod p) ^ 2).val : ℕ) : ℤ)) := by
  intro p _ e hp3 he
  rw [a_prime_pow hp3 e he, Nat.cast_mul, Nat.cast_pow, a_prime_legendre p hp3]

end A087412PrimePowers

theorem OMA.solution : type_of% @OMA.S_oeis_a087412_c2.main :=
  ⟨R087412.part1, A087412PrimePowers.part2, A087412PrimePowers.part3⟩
