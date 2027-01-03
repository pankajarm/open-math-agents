import OMAStatements.S_oeis_a296516_c2
import Mathlib

/-!
# Proof of `oeis-a296516-c2`

Credit: `@pankajarm`; extending the parent statement and proof of `oeis-a296516` by `@ivillar`
(PR 27135, PR 30725), `@nigelcarreiro-blip` (PR 40269), and `@jacksundaynature` (PR 40415).

1. Barker's g.f. and order-7 recurrence for the parent closed form `a` are adapted from
   `@jacksundaynature` (PR 40415, building on `@ivillar` and `@nigelcarreiro-blip`).
2. Since `MvPolynomial (Fin 2) ℕ` has nonnegative coefficients, there is no cancellation under
   addition or multiplication, so the Newton supports `(suppP n, suppQ n)` in `ℕ × ℕ` evolve by
   `suppP (n + 1) = suppP n ∪ suppQ n` and `suppQ (n + 1) = suppP n + suppQ n` (Minkowski sum).
3. Defining the Fibonacci staircase defect `D n x = ∑ k ∈ Ico 3 n, (Nat.fib k - x)`, we prove
   by induction that for every `n ≥ 1`, `suppQ n` is the exact lattice polygon
   `Qpred n = {(x, y) ∈ [1, F(n+1)]^2 | n + 1 ≤ x + y ≤ F(n+2), y + D n x ≤ F(n+1), x + D n y ≤ F(n+1)}`.
4. The four missing corners of `[1, F(n+1)]^2` are pairwise disjoint with sizes `n(n-1)/2`,
   `F(n-1)(F(n-1)+1)/2`, and twice `∑_{k=3}^{n-1} F(k)(F(k)-1)/2`, yielding Zabolotskii's
   exact cardinality formula `(F(2n+1) + F(n+2) - n^2 + n - 2) / 2` and transferring Barker's
   g.f. and recurrence directly to `aPoly`.
-/

namespace OMA_A296516_C2

open OMA.S_oeis_a296516_c2 PowerSeries Finset

/-! ### Part 1: Parent Barker g.f. and recurrence for `a` -/

private lemma part1 :
    (PowerSeries.mk a * ((1 - X) ^ 3 * (1 - 3 * X + X ^ 2) * (1 - X - X ^ 2)) =
      (1 - X) ^ 3 * (1 - 3 * X + X ^ 2) * (1 - X - X ^ 2) +
        X * (1 - 5 * X + 9 * X ^ 2 - 5 * X ^ 3 - 2 * X ^ 4 + X ^ 5)) ∧
    (∀ n : ℕ, 8 ≤ n → a n = 7 * a (n - 1) - 18 * a (n - 2) + 20 * a (n - 3) - 6 * a (n - 4) -
      6 * a (n - 5) + 5 * a (n - 6) - a (n - 7)) := by
  have c (n m : ℕ) : ((Nat.fib (2 * n + (m + 4)) : ℕ) : ℚ) =
      3 * Nat.fib (2 * n + (m + 2)) - Nat.fib (2 * n + m) := by
    simp only [← add_assoc, Nat.fib_add_two]
    push_cast
    ring
  have d (n m : ℕ) : ((Nat.fib (n + (m + 2)) : ℕ) : ℚ) = Nat.fib (n + (m + 1)) + Nat.fib (n + m) := by
    simp only [← add_assoc, Nat.fib_add_two]
    push_cast
    ring
  constructor
  · rw [show ((1 - X) ^ 3 * (1 - 3 * X + X ^ 2) * (1 - X - X ^ 2) : ℚ⟦X⟧) =
      X ^ 7 - 5 * X ^ 6 + 6 * X ^ 5 + 6 * X ^ 4 - 20 * X ^ 3 + 18 * X ^ 2 - 7 * X + 1 by ring]
    ext (_ | _ | _ | _ | _ | _ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
      ← map_ofNat (C : ℚ →+* _), a, add_assoc, c, d] <;> ring
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [a, mul_add, add_assoc, c, d]
    ring

/-! ### Part 2: Newton supports of `(P_n, Q_n)` in `ℕ × ℕ` -/

private def toPair (d : Fin 2 →₀ ℕ) : ℕ × ℕ := (d 0, d 1)

private lemma toPair_injective : Function.Injective toPair := by
  intro d1 d2 h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private lemma toPair_add (d1 d2 : Fin 2 →₀ ℕ) :
    toPair (d1 + d2) = (d1 0 + d2 0, d1 1 + d2 1) := by
  simp [toPair]

private def minkowski (A B : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (A ×ˢ B).image fun uv => (uv.1.1 + uv.2.1, uv.1.2 + uv.2.2)

private lemma mem_minkowski {A B : Finset (ℕ × ℕ)} {p : ℕ × ℕ} :
    p ∈ minkowski A B ↔ ∃ u ∈ A, ∃ v ∈ B, (u.1 + v.1, u.2 + v.2) = p := by
  rw [minkowski, Finset.mem_image]
  constructor
  · rintro ⟨⟨u, v⟩, huv, rfl⟩
    rw [Finset.mem_product] at huv
    exact ⟨u, huv.1, v, huv.2, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩

private def suppP : ℕ → Finset (ℕ × ℕ)
  | 0 => {(1, 0)}
  | n + 1 => suppP n ∪ suppQ n
where
  suppQ : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0, 1)}
  | n + 1 => minkowski (suppP n) (suppQ n)

private abbrev suppQ := suppP.suppQ

private lemma support_add_nat (f g : MvPolynomial (Fin 2) ℕ) :
    (f + g).support = f.support ∪ g.support := by
  ext d
  simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, Finset.mem_union]
  omega

private lemma support_mul_nat (f g : MvPolynomial (Fin 2) ℕ) :
    (f * g).support = (f.support ×ˢ g.support).image fun uv => uv.1 + uv.2 := by
  ext d
  simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul, Finset.mem_image,
    Finset.mem_product, Prod.exists]
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hfa : MvPolynomial.coeff a f ≠ 0 := left_ne_zero_of_mul hnz
    have hgb : MvPolynomial.coeff b g ≠ 0 := right_ne_zero_of_mul hnz
    have hab' : a + b = d := by simpa using hab
    exact ⟨a, b, ⟨hfa, hgb⟩, hab'⟩
  · rintro ⟨a, b, ⟨hfa, hgb⟩, rfl⟩
    have hpos : 0 < MvPolynomial.coeff a f * MvPolynomial.coeff b g :=
      Nat.mul_pos (Nat.pos_of_ne_zero hfa) (Nat.pos_of_ne_zero hgb)
    have hmem : (a, b) ∈ Finset.HasAntidiagonal.antidiagonal (a + b) := by simp
    have hle : MvPolynomial.coeff a f * MvPolynomial.coeff b g ≤
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (a + b),
          MvPolynomial.coeff x.1 f * MvPolynomial.coeff x.2 g :=
      Finset.single_le_sum (f := fun x => MvPolynomial.coeff x.1 f * MvPolynomial.coeff x.2 g)
        (fun _ _ => Nat.zero_le _) hmem
    omega

private lemma PQ_support_eq (n : ℕ) :
    (PQ n).1.support.image toPair = suppP n ∧ (PQ n).2.support.image toPair = suppQ n := by
  induction n with
  | zero =>
    constructor
    · ext p
      simp [PQ, suppP, toPair, MvPolynomial.support_X]
    · ext p
      simp [PQ, suppQ, suppP.suppQ, toPair, MvPolynomial.support_X]
  | succ n ih =>
    rcases ih with ⟨ihP, ihQ⟩
    constructor
    · change ((PQ n).1 + (PQ n).2).support.image toPair = suppP n ∪ suppQ n
      rw [support_add_nat, Finset.image_union, ihP, ihQ]
    · change ((PQ n).1 * (PQ n).2).support.image toPair = minkowski (suppP n) (suppQ n)
      rw [support_mul_nat, ← ihP, ← ihQ]
      ext p
      rw [Finset.mem_image, mem_minkowski]
      constructor
      · rintro ⟨d, hd, rfl⟩
        rw [Finset.mem_image] at hd
        rcases hd with ⟨⟨a, b⟩, hab, rfl⟩
        rw [Finset.mem_product] at hab
        exact ⟨toPair a, Finset.mem_image_of_mem _ hab.1, toPair b, Finset.mem_image_of_mem _ hab.2,
          (toPair_add a b).symm⟩
      · rintro ⟨u, hu, v, hv, rfl⟩
        rw [Finset.mem_image] at hu hv
        rcases hu with ⟨a, ha, rfl⟩
        rcases hv with ⟨b, hb, rfl⟩
        refine ⟨a + b, ?_, toPair_add a b⟩
        exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

private lemma aPoly_eq_suppQ_card (n : ℕ) : aPoly n = (suppQ n).card := by
  unfold aPoly
  rw [← (PQ_support_eq n).2, Finset.card_image_of_injective _ toPair_injective]

private lemma suppP_mem_iff (n : ℕ) (p : ℕ × ℕ) :
    p ∈ suppP n ↔ p = (1, 0) ∨ (n ≥ 1 ∧ p = (0, 1)) ∨ ∃ j, 1 ≤ j ∧ j < n ∧ p ∈ suppQ j := by
  induction n with
  | zero =>
    simp [suppP]
  | succ n ih =>
    change p ∈ suppP n ∪ suppQ n ↔ _
    rw [Finset.mem_union, ih]
    rcases n with _ | m
    · simp [suppQ, suppP.suppQ]
    · constructor
      · rintro ((h | ⟨_, h⟩ | ⟨j, hj1, hj2, hj⟩) | hQ)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨by omega, h⟩)
        · exact Or.inr (Or.inr ⟨j, hj1, by omega, hj⟩)
        · exact Or.inr (Or.inr ⟨m + 1, by omega, by omega, hQ⟩)
      · rintro (h | ⟨_, h⟩ | ⟨j, hj1, hj2, hj⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl ⟨by omega, h⟩))
        · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj2) with rfl | hlt
          · exact Or.inr hj
          · exact Or.inl (Or.inr (Or.inr ⟨j, hj1, hlt, hj⟩))

/-! ### Part 3: Fibonacci helpers and the staircase defect `D n x` -/

private lemma fib_mono {a b : ℕ} (h : a ≤ b) : Nat.fib a ≤ Nat.fib b :=
  Nat.fib_mono h

private lemma fib_pos_of_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ Nat.fib k := by
  cases k with
  | zero => omega
  | succ m =>
    have := Nat.fib_pos.mpr (show 0 < m + 1 by omega)
    omega

private lemma fib_ge_self_sub_one (n : ℕ) : n ≤ Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | k
    · decide
    · decide
    · have h1 := ih (k + 1) (by omega)
      have h2 := fib_pos_of_pos (k := k + 1) (by omega)
      rw [show k + 1 + 1 + 1 = (k + 1) + 2 by omega, Nat.fib_add_two]
      omega

private lemma fib_sum_Ico (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, Nat.fib k + Nat.fib (a + 1) = Nat.fib (b + 1) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), show b + 1 + 1 = b + 2 by rfl, Nat.fib_add_two]
      have := ih (by omega)
      omega

private lemma fib_two_mul_add_one (n : ℕ) :
    Nat.fib (2 * n + 1) = Nat.fib n ^ 2 + Nat.fib (n + 1) ^ 2 := by
  have h : ∀ m, Nat.fib (2 * m + 1) = Nat.fib m ^ 2 + Nat.fib (m + 1) ^ 2 ∧
      Nat.fib (2 * m + 2) = Nat.fib (m + 1) * (2 * Nat.fib m + Nat.fib (m + 1)) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rcases ih with ⟨h1, h2⟩
      have ha : Nat.fib (2 * (m + 1) + 1) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.fib_add_two]
      have hb : Nat.fib (2 * (m + 1) + 2) = Nat.fib (2 * m + 2) + Nat.fib (2 * (m + 1) + 1) := by
        rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega, Nat.fib_add_two,
          show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega]
      have hf : Nat.fib (m + 1 + 1) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
      constructor
      · rw [ha, h1, h2, hf]; ring
      · rw [hb, ha, h1, h2, hf]; ring
  exact (h n).1

private def D (n x : ℕ) : ℕ :=
  ∑ k ∈ Finset.Ico 3 n, (Nat.fib k - x)

private lemma D_antitone (n : ℕ) {x y : ℕ} (h : x ≤ y) : D n y ≤ D n x :=
  Finset.sum_le_sum fun _ _ => Nat.sub_le_sub_left h _

private lemma D_succ (n x : ℕ) (hn : 3 ≤ n) : D (n + 1) x = D n x + (Nat.fib n - x) := by
  unfold D
  rw [Finset.sum_Ico_succ_top hn]

private lemma D_zero_of_ge (n x : ℕ) (hx : Nat.fib (n - 1) ≤ x) : D n x = 0 := by
  unfold D
  refine Finset.sum_eq_zero fun k hk => ?_
  have hlt : k < n := (Finset.mem_Ico.mp hk).2
  have hle : Nat.fib k ≤ Nat.fib (n - 1) := fib_mono (by omega)
  omega

private lemma D_one (n : ℕ) (hn : 1 ≤ n) : D n 1 + n = Nat.fib (n + 1) := by
  rcases n with _ | _ | _ | m
  · omega
  · decide
  · decide
  · have h : ∀ m, D (m + 3) 1 + (m + 3) = Nat.fib (m + 4) := by
      intro m
      induction m with
      | zero => decide
      | succ m ih =>
        rw [show m + 1 + 3 = (m + 3) + 1 by omega, D_succ (m + 3) 1 (by omega),
          show m + 1 + 4 = (m + 3) + 2 by omega, Nat.fib_add_two (n := m + 3),
          show m + 3 + 1 = m + 4 by omega]
        have hpos : 1 ≤ Nat.fib (m + 3) := fib_pos_of_pos (by omega)
        omega
    exact h m

private lemma D_two (n : ℕ) (hn : 3 ≤ n) : D n 2 + 2 * n = Nat.fib (n + 1) + 3 := by
  rcases n with _ | _ | _ | m
  · omega
  · omega
  · omega
  · have h : ∀ m, D (m + 3) 2 + 2 * (m + 3) = Nat.fib (m + 4) + 3 := by
      intro m
      induction m with
      | zero => decide
      | succ m ih =>
        rw [show m + 1 + 3 = (m + 3) + 1 by omega, D_succ (m + 3) 2 (by omega),
          show m + 1 + 4 = (m + 3) + 2 by omega, Nat.fib_add_two (n := m + 3),
          show m + 3 + 1 = m + 4 by omega]
        have hge2 : 2 ≤ Nat.fib (m + 3) := by
          have := fib_mono (a := 3) (b := m + 3) (by omega)
          simpa [show Nat.fib 3 = 2 by decide] using this
        omega
    exact h m

private lemma add_D_le_of_le (n x : ℕ) (hn : 1 ≤ n) (hx1 : 1 ≤ x) (hx2 : x ≤ Nat.fib (n - 1)) :
    x + D n x + n ≤ Nat.fib (n + 1) + 1 := by
  induction x with
  | zero => omega
  | succ x ih =>
    rcases x with _ | x
    · have := D_one n hn; simp only [Nat.zero_add]; omega
    · have hih := ih (by omega) (by omega)
      have hstep : D n (x + 2) + 1 ≤ D n (x + 1) := by
        rcases le_or_gt n 3 with hle3 | hgt3
        · interval_cases n <;> simp at hx2
        · have hmem : n - 1 ∈ Finset.Ico 3 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have h1 : D n (x + 2) + (Nat.fib (n - 1) - (x + 1)) =
              (∑ k ∈ (Finset.Ico 3 n).erase (n - 1), (Nat.fib k - (x + 2))) +
                (Nat.fib (n - 1) - (x + 2)) + (Nat.fib (n - 1) - (x + 1)) := by
            unfold D; rw [Finset.sum_erase_add _ _ hmem]
          have h2 : D n (x + 1) =
              (∑ k ∈ (Finset.Ico 3 n).erase (n - 1), (Nat.fib k - (x + 1))) +
                (Nat.fib (n - 1) - (x + 1)) := by
            unfold D; rw [← Finset.sum_erase_add _ _ hmem]
          have hle : ∑ k ∈ (Finset.Ico 3 n).erase (n - 1), (Nat.fib k - (x + 2)) ≤
              ∑ k ∈ (Finset.Ico 3 n).erase (n - 1), (Nat.fib k - (x + 1)) :=
            Finset.sum_le_sum fun _ _ => Nat.sub_le_sub_left (by omega) _
          omega
      simp only [show x + 1 + 1 = x + 2 by omega] at hih ⊢
      omega

private lemma add_D_le (n x : ℕ) (hn : 1 ≤ n) (hx1 : 1 ≤ x) (hx2 : x ≤ Nat.fib (n + 1)) :
    x + D n x ≤ Nat.fib (n + 1) := by
  by_cases hle : x ≤ Nat.fib (n - 1)
  · have := add_D_le_of_le n x hn hx1 hle; omega
  · rw [D_zero_of_ge n x (by omega)]; omega

private lemma D_le_of_ge_two (n x : ℕ) (hn : 2 ≤ n) (hx : 2 ≤ x) :
    D n x + 2 * n ≤ Nat.fib (n + 1) + x + 1 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have hF3 : Nat.fib 3 = 2 := by decide
    simp [D, hF3]; omega
  · have h1 := D_antitone n hx
    have h2 := D_two n hgt
    omega

private lemma D_mono_index {j m x : ℕ} (hjm : j ≤ m) :
    D m x ≤ D j x + (Nat.fib (m + 1) - Nat.fib (j + 1)) := by
  by_cases hj3 : 3 ≤ j
  · have hsplit : Finset.Ico 3 m = Finset.Ico 3 j ∪ Finset.Ico j m := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico 3 j) (Finset.Ico j m) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
    have hD : D m x = D j x + ∑ k ∈ Finset.Ico j m, (Nat.fib k - x) := by
      unfold D; rw [hsplit, Finset.sum_union hdisj]
    have hle : ∑ k ∈ Finset.Ico j m, (Nat.fib k - x) ≤ ∑ k ∈ Finset.Ico j m, Nat.fib k :=
      Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    have hsum := fib_sum_Ico j m hjm
    omega
  · have hDj : D j x = 0 := by unfold D; rw [Finset.Ico_eq_empty (by omega)]; simp
    by_cases hm3 : 3 ≤ m
    · have hle : D m x ≤ ∑ k ∈ Finset.Ico 3 m, Nat.fib k :=
        Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
      have hsum := fib_sum_Ico 3 m hm3
      have h4 : 3 + 1 = 4 := rfl
      rw [h4] at hsum
      have hfibj : Nat.fib (j + 1) ≤ Nat.fib 4 := fib_mono (by omega)
      omega
    · have hDm : D m x = 0 := by unfold D; rw [Finset.Ico_eq_empty (by omega)]; simp
      omega

private lemma D_subadd (n x1 x2 : ℕ) (hn : 2 ≤ n) (hx1 : 1 ≤ x1) (hx2 : 1 ≤ x2) :
    D (n + 1) (x1 + x2) ≤ D (n - 1) x1 + D n x2 := by
  rcases n with _ | _ | m
  · omega
  · omega
  · have h : ∀ m, D (m + 3) (x1 + x2) ≤ D (m + 1) x1 + D (m + 2) x2 := by
      intro m
      induction m with
      | zero =>
        simp [D]
      | succ m ih =>
        have h1 : D (m + 1 + 3) (x1 + x2) =
            D (m + 3) (x1 + x2) + (Nat.fib (m + 3) - (x1 + x2)) :=
          D_succ (m + 3) (x1 + x2) (by omega)
        have h2 : D (m + 1 + 2) x2 = D (m + 2) x2 + (Nat.fib (m + 2) - x2) := by
          rcases m with _ | r
          · simp [D]; omega
          · exact D_succ (r + 3) x2 (by omega)
        have h3 : D (m + 1 + 1) x1 = D (m + 1) x1 + (Nat.fib (m + 1) - x1) := by
          rcases m with _ | _ | r
          · simp [D]; omega
          · simp [D]; omega
          · exact D_succ (r + 3) x1 (by omega)
        have hfib : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
        omega
    exact h m

private lemma D_fib_split (n x : ℕ) (hn : 2 ≤ n) (hxlo : 2 ≤ x) (hxhi : x ≤ Nat.fib (n + 2)) :
    ∃ x1 x2 : ℕ,
      x1 + x2 = x ∧ 1 ≤ x1 ∧ x1 ≤ Nat.fib n ∧ 1 ≤ x2 ∧ x2 ≤ Nat.fib (n + 1) ∧ x1 ≤ x2 ∧
      D (n + 1) x = D (n - 1) x1 + D n x2 ∧
      ((x ≤ Nat.fib (n + 1) → x1 ≤ Nat.fib (n - 1) ∧ x2 ≤ Nat.fib n) ∧
       (Nat.fib (n + 1) < x → Nat.fib (n - 1) ≤ x1 ∧ Nat.fib n ≤ x2)) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hF4 : Nat.fib 4 = 3 := by decide
    have hx3 : x ≤ 3 := by simpa [hF4] using hxhi
    interval_cases x
    · exact ⟨1, 1, by decide⟩
    · exact ⟨1, 2, by decide⟩
  have hex_m : ∃ m : ℕ, 3 ≤ m ∧ m ≤ n + 1 ∧ Nat.fib m ≤ x ∧ x ≤ Nat.fib (m + 1) ∧
      (x ≤ Nat.fib (n + 1) → m ≤ n) ∧ (Nat.fib (n + 1) < x → m = n + 1) := by
    by_cases hle : x ≤ Nat.fib (n + 1)
    · have : ∃ m, 3 ≤ m ∧ m ≤ n ∧ Nat.fib m ≤ x ∧ x ≤ Nat.fib (m + 1) := by
        clear hxhi hn
        induction n with
        | zero => omega
        | succ k ih =>
          by_cases hk : k = 2
          · subst hk
            have hF3 : Nat.fib 3 = 2 := by decide
            have hF4 : Nat.fib 4 = 3 := by decide
            exact ⟨3, by omega, by omega, by omega, by simpa [hF4] using hle⟩
          · by_cases hlek : x ≤ Nat.fib (k + 1)
            · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := ih (by omega) hlek
              exact ⟨m, hm1, by omega, hm3, hm4⟩
            · exact ⟨k + 1, by omega, by omega, by omega, hle⟩
      obtain ⟨m, hm1, hm2, hm3, hm4⟩ := this
      exact ⟨m, hm1, by omega, hm3, hm4, fun _ => hm2, fun h => by omega⟩
    · exact ⟨n + 1, by omega, le_rfl, by omega, hxhi, fun h => by omega, fun _ => rfl⟩
  obtain ⟨m, hm3, hmn1, hxm_lo, hxm_hi, hle_m, hgt_m⟩ := hex_m
  have hfm : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := by
    rw [show m = (m - 2) + 2 by omega, Nat.fib_add_two]
    simp [show m - 2 + 1 = m - 1 by omega]
  have hfm1 : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
    rw [show m + 1 = (m - 1) + 2 by omega, Nat.fib_add_two]
    simp [show m - 1 + 1 = m by omega]
  set x1 := max (Nat.fib (m - 2)) (x - Nat.fib m)
  set x2 := x - x1
  have hx1_lo : Nat.fib (m - 2) ≤ x1 := le_max_left _ _
  have hx1_hi : x1 ≤ Nat.fib (m - 1) := by
    apply max_le
    · exact fib_mono (by omega)
    · omega
  have hx12 : x1 + x2 = x := by omega
  have hx2_lo : Nat.fib (m - 1) ≤ x2 := by omega
  have hx2_hi : x2 ≤ Nat.fib m := by omega
  have h1_x1 : 1 ≤ x1 := le_trans (fib_pos_of_pos (by omega)) hx1_lo
  have h1_x2 : 1 ≤ x2 := le_trans (fib_pos_of_pos (by omega)) hx2_lo
  have hx1_le_Fn : x1 ≤ Nat.fib n := le_trans hx1_hi (fib_mono (by omega))
  have hx2_le_Fn1 : x2 ≤ Nat.fib (n + 1) := le_trans hx2_hi (fib_mono (by omega))
  have hx1_le_x2 : x1 ≤ x2 := le_trans hx1_hi hx2_lo
  have hDeq : D (n + 1) x = D (n - 1) x1 + D n x2 := by
    have hle := D_subadd n x1 x2 hn h1_x1 h1_x2
    rw [hx12] at hle
    suffices hge : D (n - 1) x1 + D n x2 ≤ D (n + 1) x by omega
    have hshift1 : D (n - 1) x1 = ∑ k ∈ Finset.Ico 5 (n + 1), (Nat.fib (k - 2) - x1) := by
      unfold D
      refine Finset.sum_nbij (fun k => k + 2) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
      · intro a _ b _ h; dsimp at h; omega
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨k - 2, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp; omega⟩
      · intro k _; simp
    have hshift2 : D n x2 = ∑ k ∈ Finset.Ico 4 (n + 1), (Nat.fib (k - 1) - x2) := by
      unfold D
      refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
      · intro a _ b _ h; dsimp at h; omega
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨k - 1, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp; omega⟩
      · intro k _; simp
    have hterm : ∀ k ∈ Finset.Ico 3 (n + 1),
        (if 5 ≤ k then Nat.fib (k - 2) - x1 else 0) +
          (if 4 ≤ k then Nat.fib (k - 1) - x2 else 0) ≤ Nat.fib k - x := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      by_cases hkm : k ≤ m
      · have h1 : 5 ≤ k → Nat.fib (k - 2) ≤ x1 := fun _ =>
          le_trans (fib_mono (by omega)) hx1_lo
        have h2 : 4 ≤ k → Nat.fib (k - 1) ≤ x2 := fun _ =>
          le_trans (fib_mono (by omega)) hx2_lo
        by_cases c1 : 5 ≤ k
        · have := h1 c1; have := h2 (by omega)
          simp only [c1, show 4 ≤ k by omega, ↓reduceIte]; omega
        · by_cases c2 : 4 ≤ k
          · have := h2 c2
            simp only [c1, c2, ↓reduceIte]; omega
          · simp only [c1, c2, ↓reduceIte]; omega
      · have hgt : m + 1 ≤ k := by omega
        have h1 : x1 ≤ Nat.fib (k - 2) := le_trans hx1_hi (fib_mono (by omega))
        have h2 : x2 ≤ Nat.fib (k - 1) := le_trans hx2_hi (fib_mono (by omega))
        have hfk : Nat.fib k = Nat.fib (k - 2) + Nat.fib (k - 1) := by
          rw [show k = (k - 2) + 2 by omega, Nat.fib_add_two]
          simp [show k - 2 + 1 = k - 1 by omega]
        by_cases c1 : 5 ≤ k <;> by_cases c2 : 4 ≤ k <;> simp only [c1, c2, ↓reduceIte] <;> omega
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib] at hsum_le
    have hs1 : ∑ k ∈ Finset.Ico 3 (n + 1), (if 5 ≤ k then Nat.fib (k - 2) - x1 else 0) =
        ∑ k ∈ Finset.Ico 5 (n + 1), (Nat.fib (k - 2) - x1) := by
      rw [← Finset.sum_filter]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    have hs2 : ∑ k ∈ Finset.Ico 3 (n + 1), (if 4 ≤ k then Nat.fib (k - 1) - x2 else 0) =
        ∑ k ∈ Finset.Ico 4 (n + 1), (Nat.fib (k - 1) - x2) := by
      rw [← Finset.sum_filter]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hs1, hs2, ← hshift1, ← hshift2] at hsum_le
    exact hsum_le
  refine ⟨x1, x2, hx12, h1_x1, hx1_le_Fn, h1_x2, hx2_le_Fn1, hx1_le_x2, hDeq, ?_, ?_⟩
  · intro hle
    have hmn := hle_m hle
    exact ⟨le_trans hx1_hi (fib_mono (by omega)), le_trans hx2_hi (fib_mono (by omega))⟩
  · intro hgt
    have hm_eq := hgt_m hgt
    subst hm_eq
    simpa using ⟨hx1_lo, hx2_lo⟩

/-! ### Part 4: Exact polygon characterization `suppQ n = Qpred n` -/

private def Qpred (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (Nat.fib (n + 1)) ×ˢ Finset.Icc 1 (Nat.fib (n + 1))).filter fun p =>
    n + 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ Nat.fib (n + 2) ∧
      p.2 + D n p.1 ≤ Nat.fib (n + 1) ∧ p.1 + D n p.2 ≤ Nat.fib (n + 1)

private lemma mem_Qpred {n x y : ℕ} :
    (x, y) ∈ Qpred n ↔
      1 ≤ x ∧ x ≤ Nat.fib (n + 1) ∧ 1 ≤ y ∧ y ≤ Nat.fib (n + 1) ∧
      n + 1 ≤ x + y ∧ x + y ≤ Nat.fib (n + 2) ∧
      y + D n x ≤ Nat.fib (n + 1) ∧ x + D n y ≤ Nat.fib (n + 1) := by
  simp only [Qpred, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

private lemma Qpred_symm {n : ℕ} {x y : ℕ} (h : (x, y) ∈ Qpred n) : (y, x) ∈ Qpred n := by
  rw [mem_Qpred] at h ⊢
  omega

private lemma Qpred_shift_y {n : ℕ} (hn : 2 ≤ n) {x y : ℕ} (h : (x, y) ∈ Qpred n) :
    (x, y + 1) ∈ Qpred (n + 1) := by
  rw [mem_Qpred] at h ⊢
  simp only [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega]
  rcases h with ⟨hx1, hx2, hy1, hy2, hsum_lo, hsum_hi, hDy, hDx⟩
  have hFn : 1 ≤ Nat.fib n := fib_pos_of_pos (by omega)
  have hFn1 : 1 ≤ Nat.fib (n + 1) := fib_pos_of_pos (by omega)
  have hF2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have hF3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have hD1 : D (n + 1) x = D n x + (Nat.fib n - x) := by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp [D]; omega
    · exact D_succ n x hgt
  have hD2 : D (n + 1) (y + 1) ≤ D n y + Nat.fib n := by
    have hanti := D_antitone n (show y ≤ y + 1 by omega)
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp [D]
    · rw [D_succ n (y + 1) hgt]; omega
  refine ⟨hx1, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma Qpred_shift_x {n : ℕ} (hn : 2 ≤ n) {x y : ℕ} (h : (x, y) ∈ Qpred n) :
    (x + 1, y) ∈ Qpred (n + 1) :=
  Qpred_symm (Qpred_shift_y hn (Qpred_symm h))

private lemma Qpred_add {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j < n)
    {x1 y1 x2 y2 : ℕ} (h1 : (x1, y1) ∈ Qpred j) (h2 : (x2, y2) ∈ Qpred n) :
    (x1 + x2, y1 + y2) ∈ Qpred (n + 1) := by
  rw [mem_Qpred] at h1 h2 ⊢
  simp only [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega]
  rcases h1 with ⟨hx1, hx1', hy1, hy1', hsum1, hsum1', hDy1, hDx1⟩
  rcases h2 with ⟨hx2, hx2', hy2, hy2', hsum2, hsum2', hDy2, hDx2⟩
  have hF2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have hF3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have hFj1 : Nat.fib (j + 1) ≤ Nat.fib n := fib_mono (by omega)
  have hFj2 : Nat.fib (j + 2) ≤ Nat.fib (n + 1) := fib_mono (by omega)
  have hD1y := D_mono_index (x := x1) (show j ≤ n - 1 by omega)
  have hD1x := D_mono_index (x := y1) (show j ≤ n - 1 by omega)
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1] at hD1y hD1x
  have hsub1 := D_subadd n x1 x2 hn hx1 hx2
  have hsub2 := D_subadd n y1 y2 hn hy1 hy2
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma Qpred_caseA {n : ℕ} (hn : 2 ≤ n) {x y : ℕ}
    (h : (x, y) ∈ Qpred (n + 1)) (hxy : x ≤ y) (hsum : x + y ≤ 2 * n) :
    (x, y - 1) ∈ Qpred n := by
  rw [mem_Qpred] at h ⊢
  simp only [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega] at h
  rcases h with ⟨hx1, hx2, hy1, hy2, hsum_lo, hsum_hi, hDy, hDx⟩
  have hFn : 1 ≤ Nat.fib n := fib_pos_of_pos (by omega)
  have hFn1 : n ≤ Nat.fib (n + 1) := fib_ge_self_sub_one n
  have hFn2 : 2 * n ≤ Nat.fib (n + 2) + 1 := by
    have := fib_ge_self_sub_one (n + 1)
    have hF : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    rcases eq_or_lt_of_le hn with rfl | hgt
    · decide
    · have : n - 1 ≤ Nat.fib n := by
        simpa [show n - 1 + 1 = n by omega] using fib_ge_self_sub_one (n - 1)
      omega
  have hy2_ge : 2 ≤ y := by omega
  have hDy_new : y - 1 + D n x ≤ Nat.fib (n + 1) := by
    by_cases hx1' : x = 1
    · subst hx1'
      have hD1n1 := D_one (n + 1) (by omega)
      simp only [show n + 1 + 1 = n + 2 by omega] at hD1n1
      have hD1n := D_one n (by omega)
      omega
    · have := D_le_of_ge_two n x hn (by omega)
      omega
  have hDx_new : x + D n (y - 1) ≤ Nat.fib (n + 1) := by
    by_cases hy2' : y - 1 = 1
    · have hD1n := D_one n (by omega)
      rw [hy2']; omega
    · have := D_le_of_ge_two n (y - 1) hn (by omega)
      omega
  refine ⟨hx1, by omega, by omega, by omega, by omega, by omega, hDy_new, hDx_new⟩

private def Lbound (n x : ℕ) : ℕ :=
  if x ≤ n then n + 1 - x else min (x - n + 1) (Nat.fib (n - 1))

private def Rbound (n x : ℕ) : ℕ :=
  min (Nat.fib (n + 1) - D n x) (Nat.fib (n + 2) - x)

private lemma Qpred_of_LR {n x y : ℕ} (hn : 1 ≤ n)
    (hx1 : 1 ≤ x) (hx2 : x ≤ Nat.fib (n + 1))
    (hlo : Lbound n x ≤ y) (hhi : y ≤ Rbound n x) :
    (x, y) ∈ Qpred n := by
  rw [mem_Qpred]
  have hR1 : y ≤ Nat.fib (n + 1) - D n x := le_trans hhi (min_le_left _ _)
  have hR2 : y ≤ Nat.fib (n + 2) - x := le_trans hhi (min_le_right _ _)
  have hDx_le : D n x ≤ Nat.fib (n + 1) := by
    have := add_D_le n x hn hx1 hx2; omega
  have hDy : y + D n x ≤ Nat.fib (n + 1) := by omega
  have hy_le : y ≤ Nat.fib (n + 1) := by omega
  have hsum_hi : x + y ≤ Nat.fib (n + 2) := by
    have : x ≤ Nat.fib (n + 2) := le_trans hx2 (fib_mono (by omega))
    omega
  have h1_y : 1 ≤ y := by
    unfold Lbound at hlo
    split_ifs at hlo with hxn
    · omega
    · have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by omega
        subst hn1; simp at hx2; omega
      have hfib : 1 ≤ Nat.fib (n - 1) := fib_pos_of_pos (by omega)
      have : 1 ≤ min (x - n + 1) (Nat.fib (n - 1)) := le_min (by omega) hfib
      omega
  have hsum_lo : n + 1 ≤ x + y := by
    unfold Lbound at hlo
    split_ifs at hlo <;> omega
  have hDx : x + D n y ≤ Nat.fib (n + 1) := by
    unfold Lbound at hlo
    split_ifs at hlo with hxn
    · have hD1 := D_one n hn
      have hanti := D_antitone n h1_y
      omega
    · by_cases hle : x - n + 1 ≤ Nat.fib (n - 1)
      · rw [min_eq_left hle] at hlo
        have hanti := D_antitone n hlo
        have := add_D_le_of_le n (x - n + 1) hn (by omega) hle
        omega
      · rw [min_eq_right (by omega)] at hlo
        have hanti := D_antitone n hlo
        rw [D_zero_of_ge n (Nat.fib (n - 1)) le_rfl] at hanti
        omega
  exact ⟨hx1, hx2, h1_y, hy_le, hsum_lo, hsum_hi, hDy, hDx⟩

private lemma Lbound_le_Rbound {m x : ℕ} (hm : 1 ≤ m) (hx1 : 1 ≤ x) (hx2 : x ≤ Nat.fib (m + 1)) :
    Lbound m x ≤ Rbound m x := by
  unfold Lbound Rbound
  have hD1 := D_one m hm
  have hD_le := add_D_le m x hm hx1 hx2
  split_ifs with hxm
  · apply le_min
    · have := D_antitone m hx1; omega
    · have : m + 1 ≤ Nat.fib (m + 2) := fib_ge_self_sub_one (m + 1); omega
  · apply le_min
    · by_cases hle : x ≤ Nat.fib (m - 1)
      · have := add_D_le_of_le m x hm hx1 hle
        have : min (x - m + 1) (Nat.fib (m - 1)) ≤ x - m + 1 := min_le_left _ _
        omega
      · rw [D_zero_of_ge m x (by omega)]
        have : min (x - m + 1) (Nat.fib (m - 1)) ≤ x - m + 1 := min_le_left _ _
        omega
    · have hF2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
      have hFle : Nat.fib (m - 1) ≤ Nat.fib m := fib_mono (by omega)
      have : min (x - m + 1) (Nat.fib (m - 1)) ≤ Nat.fib (m - 1) := min_le_right _ _
      omega

private lemma Qpred_caseB {n : ℕ} (hn : 2 ≤ n) {x y : ℕ}
    (h : (x, y) ∈ Qpred (n + 1)) (hxy : x ≤ y) (hsum : 2 * n + 1 ≤ x + y) :
    ∃ x1 y1 x2 y2 : ℕ, (x1, y1) ∈ Qpred (n - 1) ∧ (x2, y2) ∈ Qpred n ∧
      x1 + x2 = x ∧ y1 + y2 = y := by
  rw [mem_Qpred] at h
  simp only [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega] at h
  rcases h with ⟨hx1, hx2, hy1, hy2, hsum_lo, hsum_hi, hDy, hDx⟩
  have hx_ge2 : 2 ≤ x := by
    by_contra hlt
    have hx_eq : x = 1 := by omega
    subst hx_eq
    have hD1 := D_one (n + 1) (by omega)
    simp only [show n + 1 + 1 = n + 2 by omega] at hD1
    omega
  obtain ⟨x1, x2, hx12, hx1_1, hx1_hi, hx2_1, hx2_hi, hx1_le_x2, hDeq, hbranch_le, hbranch_gt⟩ :=
    D_fib_split n x hn hx_ge2 hx2
  have hn1 : n - 1 + 1 = n := by omega
  have hn2 : n - 1 + 2 = n + 1 := by omega
  have hF2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have hF3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have hL_sum : Lbound (n - 1) x1 + Lbound n x2 ≤ y := by
    have hL1 : Lbound (n - 1) x1 ≤ if x1 ≤ n - 1 then n - x1 else x1 - (n - 1) + 1 := by
      unfold Lbound
      split_ifs
      · omega
      · exact min_le_left _ _
    have hL2 : Lbound n x2 ≤ if x2 ≤ n then n + 1 - x2 else x2 - n + 1 := by
      unfold Lbound
      split_ifs
      · rfl
      · exact min_le_left _ _
    split_ifs at hL1 hL2 <;> omega
  have hR_sum : y ≤ Rbound (n - 1) x1 + Rbound n x2 := by
    unfold Rbound
    rw [hn1, hn2]
    have hDx1_le : D (n - 1) x1 ≤ Nat.fib n := by
      have := add_D_le (n - 1) x1 (by omega) hx1_1 (by rwa [hn1])
      rw [hn1] at this; omega
    have hDx2_le : D n x2 ≤ Nat.fib (n + 1) := by
      have := add_D_le n x2 (by omega) hx2_1 hx2_hi; omega
    by_cases hle : x ≤ Nat.fib (n + 1)
    · obtain ⟨h1, h2⟩ := hbranch_le hle
      have hmin1 : min (Nat.fib n - D (n - 1) x1) (Nat.fib (n + 1) - x1) =
          Nat.fib n - D (n - 1) x1 := by
        apply min_eq_left
        have : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := by
          rw [show n + 1 = (n - 1) + 2 by omega, Nat.fib_add_two, hn1]
        omega
      have hmin2 : min (Nat.fib (n + 1) - D n x2) (Nat.fib (n + 2) - x2) =
          Nat.fib (n + 1) - D n x2 := by
        apply min_eq_left; omega
      rw [hmin1, hmin2]
      omega
    · obtain ⟨h1, h2⟩ := hbranch_gt (by omega)
      have hD1z : D (n - 1) x1 = 0 := D_zero_of_ge (n - 1) x1 (le_trans (fib_mono (by omega)) h1)
      have hD2z : D n x2 = 0 := D_zero_of_ge n x2 (le_trans (fib_mono (by omega)) h2)
      rw [hD1z, hD2z, Nat.sub_zero, Nat.sub_zero]
      have hmin1 : min (Nat.fib n) (Nat.fib (n + 1) - x1) = Nat.fib (n + 1) - x1 := by
        apply min_eq_right
        have : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := by
          rw [show n + 1 = (n - 1) + 2 by omega, Nat.fib_add_two, hn1]
        omega
      have hmin2 : min (Nat.fib (n + 1)) (Nat.fib (n + 2) - x2) = Nat.fib (n + 2) - x2 := by
        apply min_eq_right; omega
      rw [hmin1, hmin2]
      have hx1_le_Fn1 : x1 ≤ Nat.fib (n + 1) := le_trans hx1_hi (fib_mono (by omega))
      have hx2_le_Fn2 : x2 ≤ Nat.fib (n + 2) := le_trans hx2_hi (fib_mono (by omega))
      omega
  have hLR1 : Lbound (n - 1) x1 ≤ Rbound (n - 1) x1 :=
    Lbound_le_Rbound (by omega) hx1_1 (by rwa [hn1])
  have hLR2 : Lbound n x2 ≤ Rbound n x2 :=
    Lbound_le_Rbound (by omega) hx2_1 hx2_hi
  set y1 := max (Lbound (n - 1) x1) (y - Rbound n x2)
  set y2 := y - y1
  have hy1_lo : Lbound (n - 1) x1 ≤ y1 := le_max_left _ _
  have hy1_hi : y1 ≤ Rbound (n - 1) x1 := max_le hLR1 (by omega)
  have hy12 : y1 + y2 = y := by omega
  have hy2_lo : Lbound n x2 ≤ y2 := by omega
  have hy2_hi : y2 ≤ Rbound n x2 := by omega
  exact ⟨x1, y1, x2, y2,
    Qpred_of_LR (by omega) hx1_1 (by rwa [hn1]) hy1_lo hy1_hi,
    Qpred_of_LR (by omega) hx2_1 hx2_hi hy2_lo hy2_hi,
    hx12, hy12⟩

private lemma suppQ_eq_Qpred (n : ℕ) (hn : 1 ≤ n) : suppQ n = Qpred n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | m
    · omega
    · decide
    · decide
    · set k := m + 2
      have hk2 : 2 ≤ k := by omega
      have hQ_eq : suppQ (k + 1) = minkowski (suppP k) (suppQ k) := rfl
      rw [hQ_eq]
      ext ⟨x, y⟩
      constructor
      · intro hmem
        rw [mem_minkowski] at hmem
        obtain ⟨u, hu, v, hv, huv⟩ := hmem
        have hvQ : v ∈ Qpred k := by rwa [← ih k (by omega) (by omega)]
        rw [suppP_mem_iff] at hu
        rcases hu with rfl | ⟨_, rfl⟩ | ⟨j, hj1, hjk, hjQ⟩
        · cases huv
          simpa [Nat.add_comm] using Qpred_shift_x hk2 hvQ
        · cases huv
          simpa [Nat.add_comm] using Qpred_shift_y hk2 hvQ
        · have hjQ' : u ∈ Qpred j := by rwa [← ih j (by omega) hj1]
          cases huv
          exact Qpred_add hk2 hj1 hjk hjQ' hvQ
      · intro hmem
        have haux : ∀ a b, (a, b) ∈ Qpred (k + 1) → a ≤ b →
            (a, b) ∈ minkowski (suppP k) (suppQ k) := by
          intro a b hab hle
          by_cases hsum : a + b ≤ 2 * k
          · have hprev : (a, b - 1) ∈ Qpred k := Qpred_caseA hk2 hab hle hsum
            have hb1 : 1 ≤ b := (mem_Qpred.mp hab).2.2.1
            rw [mem_minkowski]
            refine ⟨(0, 1), ?_, (a, b - 1), ?_, ?_⟩
            · rw [suppP_mem_iff]; exact Or.inr (Or.inl ⟨by omega, rfl⟩)
            · rwa [ih k (by omega) (by omega)]
            · ext <;> dsimp <;> omega
          · obtain ⟨x1, y1, x2, y2, h1, h2, hx, hy⟩ := Qpred_caseB hk2 hab hle (by omega)
            rw [mem_minkowski]
            refine ⟨(x1, y1), ?_, (x2, y2), ?_, ?_⟩
            · rw [suppP_mem_iff]
              exact Or.inr (Or.inr ⟨k - 1, by omega, by omega, by rwa [ih (k - 1) (by omega) (by omega)]⟩)
            · rwa [ih k (by omega) (by omega)]
            · ext <;> dsimp <;> omega
        by_cases hle : x ≤ y
        · exact haux x y hmem hle
        · have hsym := haux y x (Qpred_symm hmem) (by omega)
          rw [mem_minkowski] at hsym ⊢
          obtain ⟨u, hu, v, hv, huv⟩ := hsym
          have hvQ : (v.2, v.1) ∈ suppQ k := by
            rw [ih k (by omega) (by omega)] at hv ⊢
            exact Qpred_symm hv
          have huP : (u.2, u.1) ∈ suppP k := by
            rw [suppP_mem_iff] at hu ⊢
            rcases hu with rfl | ⟨_, rfl⟩ | ⟨j, hj1, hjk, hjQ⟩
            · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
            · exact Or.inl rfl
            · rw [ih j (by omega) hj1] at hjQ
              exact Or.inr (Or.inr ⟨j, hj1, hjk, by rw [ih j (by omega) hj1]; exact Qpred_symm hjQ⟩)
          refine ⟨(u.2, u.1), huP, (v.2, v.1), hvQ, ?_⟩
          have h1 := congrArg Prod.fst huv
          have h2 := congrArg Prod.snd huv
          ext <;> dsimp at h1 h2 ⊢ <;> omega

/-! ### Part 5: Counting `(Qpred n).card` via four disjoint corners -/

private lemma card_corner_bl (n : ℕ) (hn : 1 ≤ n) :
    2 * ((Finset.Icc 1 (Nat.fib (n + 1)) ×ˢ Finset.Icc 1 (Nat.fib (n + 1))).filter
      fun p => p.1 + p.2 < n + 1).card = n * (n - 1) := by
  have hFn1 : n ≤ Nat.fib (n + 1) := fib_ge_self_sub_one n
  have hcard :
      ((Finset.Icc 1 (Nat.fib (n + 1)) ×ˢ Finset.Icc 1 (Nat.fib (n + 1))).filter
        fun p => p.1 + p.2 < n + 1).card = ∑ x ∈ Finset.Icc 1 n, (n - x) := by
    rw [Finset.card_filter, Finset.sum_product]
    dsimp only
    have hsplit : Finset.Icc 1 (Nat.fib (n + 1)) = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (Nat.fib (n + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (Nat.fib (n + 1))) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    conv_lhs => arg 1; rw [hsplit]
    rw [Finset.sum_union hdisj]
    have htail : ∑ x ∈ Finset.Icc (n + 1) (Nat.fib (n + 1)),
        ∑ y ∈ Finset.Icc 1 (Nat.fib (n + 1)), (if x + y < n + 1 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
      simp only [Finset.mem_Icc] at hx hy
      rw [if_neg (by omega)]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_Icc] at hx
    rw [← Finset.card_filter]
    have heq : (Finset.Icc 1 (Nat.fib (n + 1))).filter (fun y => x + y < n + 1) = Finset.Icc 1 (n - x) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [heq, Nat.card_Icc]; omega
  rw [hcard]
  clear hcard hFn1
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have hih := ih (by omega)
      rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, add_zero]
      have hshift : ∑ x ∈ Finset.Icc 1 (m + 1), (m + 2 - x) =
          ∑ x ∈ Finset.Icc 1 (m + 1), ((m + 1 - x) + 1) :=
        Finset.sum_congr rfl fun x hx => by simp only [Finset.mem_Icc] at hx; omega
      rw [hshift, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one, Nat.add_sub_cancel] at hih ⊢
      nlinarith

private lemma card_corner_tr (n : ℕ) (hn : 1 ≤ n) :
    2 * ((Finset.Icc 1 (Nat.fib (n + 1)) ×ˢ Finset.Icc 1 (Nat.fib (n + 1))).filter
      fun p => Nat.fib (n + 2) < p.1 + p.2).card = Nat.fib (n - 1) * (Nat.fib (n - 1) + 1) := by
  have hF2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have hF1 : Nat.fib (n + 1) = Nat.fib (n - 1) + Nat.fib n := by
    rw [show n + 1 = (n - 1) + 2 by omega, Nat.fib_add_two, show n - 1 + 1 = n by omega]
  have hcard :
      ((Finset.Icc 1 (Nat.fib (n + 1)) ×ˢ Finset.Icc 1 (Nat.fib (n + 1))).filter
        fun p => Nat.fib (n + 2) < p.1 + p.2).card =
        ∑ k ∈ Finset.Icc 1 (Nat.fib (n - 1)), k := by
    rw [Finset.card_filter, Finset.sum_product]
    dsimp only
    have hsplit : Finset.Icc 1 (Nat.fib (n + 1)) =
        Finset.Icc 1 (Nat.fib n) ∪ Finset.Icc (Nat.fib n + 1) (Nat.fib (n + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (Nat.fib n)) (Finset.Icc (Nat.fib n + 1) (Nat.fib (n + 1))) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    conv_lhs => arg 1; rw [hsplit]
    rw [Finset.sum_union hdisj]
    have hhead : ∑ x ∈ Finset.Icc 1 (Nat.fib n),
        ∑ y ∈ Finset.Icc 1 (Nat.fib (n + 1)), (if Nat.fib (n + 2) < x + y then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
      simp only [Finset.mem_Icc] at hx hy
      rw [if_neg (by omega)]
    rw [hhead, zero_add]
    refine Finset.sum_nbij (fun x => x - Nat.fib n) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp at h; omega
    · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨k + Nat.fib n, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp; omega⟩
    · intro x hx
      simp only [Finset.mem_Icc] at hx
      rw [← Finset.card_filter]
      have heq : (Finset.Icc 1 (Nat.fib (n + 1))).filter (fun y => Nat.fib (n + 2) < x + y) =
          Finset.Icc (Nat.fib (n + 2) + 1 - x) (Nat.fib (n + 1)) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [heq, Nat.card_Icc]; omega
  rw [hcard]
  have hsum : ∀ M : ℕ, 2 * ∑ k ∈ Finset.Icc 1 M, k = M * (M + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      ring
  exact hsum (Nat.fib (n - 1))

private lemma card_corner_tl (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.Icc 1 (Nat.fib (n + 1)) ×ˢ Finset.Icc 1 (Nat.fib (n + 1))).filter
      fun p => Nat.fib (n + 1) < p.2 + D n p.1).card =
      ∑ x ∈ Finset.Icc 1 (Nat.fib (n + 1)), D n x := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [Finset.mem_Icc] at hx
  have hDx : D n x ≤ Nat.fib (n + 1) := by
    have := add_D_le n x hn hx.1 hx.2; omega
  rw [← Finset.card_filter]
  have heq : (Finset.Icc 1 (Nat.fib (n + 1))).filter (fun y => Nat.fib (n + 1) < y + D n x) =
      Finset.Icc (Nat.fib (n + 1) + 1 - D n x) (Nat.fib (n + 1)) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [heq, Nat.card_Icc]; omega

private lemma sum_D_eq (n : ℕ) (hn : 1 ≤ n) :
    4 * (∑ x ∈ Finset.Icc 1 (Nat.fib (n + 1)), D n x) +
      Nat.fib (n - 1) ^ 2 + Nat.fib (n - 1) + Nat.fib (2 * n + 1) + Nat.fib (n + 2) =
      2 * Nat.fib (n + 1) ^ 2 + 2 := by
  have hstep : ∀ m : ℕ, 3 ≤ m →
      2 * (∑ x ∈ Finset.Icc 1 (Nat.fib (m + 2)), D (m + 1) x) =
        2 * (∑ x ∈ Finset.Icc 1 (Nat.fib (m + 1)), D m x) + Nat.fib m * (Nat.fib m - 1) := by
    intro m hm
    have hsplit : Finset.Icc 1 (Nat.fib (m + 2)) =
        Finset.Icc 1 (Nat.fib (m + 1)) ∪ Finset.Icc (Nat.fib (m + 1) + 1) (Nat.fib (m + 2)) := by
      have : Nat.fib (m + 1) ≤ Nat.fib (m + 2) := fib_mono (by omega)
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (Nat.fib (m + 1)))
        (Finset.Icc (Nat.fib (m + 1) + 1) (Nat.fib (m + 2))) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have htail : ∑ x ∈ Finset.Icc (Nat.fib (m + 1) + 1) (Nat.fib (m + 2)), D (m + 1) x = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_Icc] at hx
      have : Nat.fib m ≤ Nat.fib (m + 1) := fib_mono (by omega)
      exact D_zero_of_ge (m + 1) x (by simp; omega)
    rw [hsplit, Finset.sum_union hdisj, htail, add_zero]
    have hDsum : ∑ x ∈ Finset.Icc 1 (Nat.fib (m + 1)), D (m + 1) x =
        (∑ x ∈ Finset.Icc 1 (Nat.fib (m + 1)), D m x) +
          ∑ x ∈ Finset.Icc 1 (Nat.fib (m + 1)), (Nat.fib m - x) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => D_succ m x hm
    rw [hDsum, mul_add]
    congr 1
    have hsplit2 : Finset.Icc 1 (Nat.fib (m + 1)) =
        Finset.Icc 1 (Nat.fib m) ∪ Finset.Icc (Nat.fib m + 1) (Nat.fib (m + 1)) := by
      have : Nat.fib m ≤ Nat.fib (m + 1) := fib_mono (by omega)
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj2 : Disjoint (Finset.Icc 1 (Nat.fib m))
        (Finset.Icc (Nat.fib m + 1) (Nat.fib (m + 1))) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have htail2 : ∑ x ∈ Finset.Icc (Nat.fib m + 1) (Nat.fib (m + 1)), (Nat.fib m - x) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_Icc] at hx; omega
    rw [hsplit2, Finset.sum_union hdisj2, htail2, add_zero]
    have htri : ∀ M : ℕ, 2 * ∑ x ∈ Finset.Icc 1 M, (M - x) = M * (M - 1) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, add_zero]
        have hs : ∑ x ∈ Finset.Icc 1 M, (M + 1 - x) = ∑ x ∈ Finset.Icc 1 M, ((M - x) + 1) :=
          Finset.sum_congr rfl fun x hx => by simp only [Finset.mem_Icc] at hx; omega
        rw [hs, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one, Nat.add_sub_cancel] at ih ⊢
        rcases M with _ | M
        · simp
        · simp only [Nat.add_sub_cancel] at ih ⊢; nlinarith
    exact htri (Nat.fib m)
  rcases n with _ | _ | _ | m
  · omega
  · decide
  · decide
  · induction m with
    | zero => decide
    | succ m ih =>
      have hih := ih (by omega)
      have hst := hstep (m + 3) (by omega)
      have h2n1 := fib_two_mul_add_one (m + 3)
      have h2n2 := fib_two_mul_add_one (m + 4)
      have hf1 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
      have hf2 : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := Nat.fib_add_two
      have hf3 : Nat.fib (m + 6) = Nat.fib (m + 4) + Nat.fib (m + 5) := Nat.fib_add_two
      have hpos : 1 ≤ Nat.fib (m + 3) := fib_pos_of_pos (by omega)
      have hsq : Nat.fib (m + 3) * (Nat.fib (m + 3) - 1) + Nat.fib (m + 3) = Nat.fib (m + 3) ^ 2 := by
        zify [hpos]; ring
      simp only [show m + 1 + 3 = m + 4 by omega, show m + 4 - 1 = m + 3 by omega,
        show m + 3 - 1 = m + 2 by omega] at hih hst h2n1 h2n2 ⊢
      nlinarith

private lemma card_Qpred (n : ℕ) (hn : 1 ≤ n) :
    2 * (Qpred n).card + n ^ 2 + 2 = Nat.fib (2 * n + 1) + Nat.fib (n + 2) + n := by
  set Box := Finset.Icc 1 (Nat.fib (n + 1)) ×ˢ Finset.Icc 1 (Nat.fib (n + 1))
  set Cbl := Box.filter fun p => p.1 + p.2 < n + 1
  set Ctr := Box.filter fun p => Nat.fib (n + 2) < p.1 + p.2
  set Ctl := Box.filter fun p => Nat.fib (n + 1) < p.2 + D n p.1
  set Cbr := Box.filter fun p => Nat.fib (n + 1) < p.1 + D n p.2
  have hQ : Qpred n = Box \ (Cbl ∪ Ctr ∪ Ctl ∪ Cbr) := by
    ext p
    simp only [Qpred, Box, Cbl, Ctr, Ctl, Cbr, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_union]
    by_cases hp : p ∈ Finset.Icc 1 (Nat.fib (n + 1)) ×ˢ Finset.Icc 1 (Nat.fib (n + 1))
    · simp only [hp, true_and]; omega
    · simp only [hp, false_and, or_self]
  have hsub : Cbl ∪ Ctr ∪ Ctl ∪ Cbr ⊆ Box := by
    intro p hp
    simp only [Cbl, Ctr, Ctl, Cbr, Finset.mem_union, Finset.mem_filter] at hp
    tauto
  have hD_bl_tr : Disjoint Cbl Ctr := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Cbl, Ctr, Finset.mem_filter] at h1 h2
    have : n + 1 ≤ Nat.fib (n + 2) := fib_ge_self_sub_one (n + 1)
    omega
  have hD_bl_tl : Disjoint Cbl Ctl := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Cbl, Ctl, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
    have hD1 := D_one n hn
    have hanti := D_antitone n h1.1.1.1
    omega
  have hD_bl_br : Disjoint Cbl Cbr := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Cbl, Cbr, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
    have hD1 := D_one n hn
    have hanti := D_antitone n h1.1.2.1
    omega
  have hD_tr_tl : Disjoint Ctr Ctl := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Ctr, Ctl, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
    have hF2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have hFle : Nat.fib (n - 1) ≤ Nat.fib n := fib_mono (by omega)
    have hlt : p.1 < Nat.fib (n - 1) := by
      by_contra hge
      have := D_zero_of_ge n p.1 (by omega)
      omega
    omega
  have hD_tr_br : Disjoint Ctr Cbr := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Ctr, Cbr, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
    have hF2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have hFle : Nat.fib (n - 1) ≤ Nat.fib n := fib_mono (by omega)
    have hlt : p.2 < Nat.fib (n - 1) := by
      by_contra hge
      have := D_zero_of_ge n p.2 (by omega)
      omega
    omega
  have hD_tl_br : Disjoint Ctl Cbr := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Ctl, Cbr, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
    have hlt1 : p.1 < Nat.fib (n - 1) := by
      by_contra hge; have := D_zero_of_ge n p.1 (by omega); omega
    have hlt2 : p.2 < Nat.fib (n - 1) := by
      by_contra hge; have := D_zero_of_ge n p.2 (by omega); omega
    have h1' := add_D_le n p.1 hn h1.1.1.1 h1.1.1.2
    have h2' := add_D_le n p.2 hn h1.1.2.1 h1.1.2.2
    by_cases hxy : p.1 ≤ p.2
    · have := D_antitone n hxy; omega
    · have := D_antitone n (show p.2 ≤ p.1 by omega); omega
  have hCbr_eq : Cbr.card = Ctl.card := by
    refine Finset.card_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Cbr, Ctl, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      tauto
    · intro p1 _ p2 _ h
      ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
    · intro p hp
      simp only [Finset.mem_coe, Ctl, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_coe, Cbr, Box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      tauto
  have hcard_union : (Cbl ∪ Ctr ∪ Ctl ∪ Cbr).card = Cbl.card + Ctr.card + Ctl.card + Cbr.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact hD_bl_tr
    · exact Finset.disjoint_union_left.mpr ⟨hD_bl_tl, hD_tr_tl⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hD_bl_br, hD_tr_br⟩, hD_tl_br⟩
  have hcard_Q : (Qpred n).card + (Cbl ∪ Ctr ∪ Ctl ∪ Cbr).card = Box.card := by
    rw [hQ, Finset.card_sdiff_add_card_eq_card hsub]
  have hBox : Box.card = Nat.fib (n + 1) ^ 2 := by
    simp [Box, Nat.card_Icc, sq]
  have hbl : 2 * Cbl.card = n * (n - 1) := card_corner_bl n hn
  have htr : 2 * Ctr.card = Nat.fib (n - 1) * (Nat.fib (n - 1) + 1) := card_corner_tr n hn
  have htl : Ctl.card = ∑ x ∈ Finset.Icc 1 (Nat.fib (n + 1)), D n x := card_corner_tl n hn
  have hsumD := sum_D_eq n hn
  have hnn : n * (n - 1) + n = n ^ 2 := by zify [hn]; ring
  rw [hcard_union, hCbr_eq, hBox] at hcard_Q
  nlinarith

private lemma part2 :
    aPoly 0 = 1 ∧
    (∀ n : ℕ, 1 ≤ n →
      2 * aPoly n + n ^ 2 + 2 = Nat.fib (2 * n + 1) + Nat.fib (n + 2) + n) ∧
    (∀ n : ℕ, (aPoly n : ℚ) = a n) := by
  have h0 : aPoly 0 = 1 := by
    rw [aPoly_eq_suppQ_card]
    decide
  have hpos : ∀ n : ℕ, 1 ≤ n →
      2 * aPoly n + n ^ 2 + 2 = Nat.fib (2 * n + 1) + Nat.fib (n + 2) + n := by
    intro n hn
    rw [aPoly_eq_suppQ_card, suppQ_eq_Qpred n hn]
    exact card_Qpred n hn
  refine ⟨h0, hpos, ?_⟩
  intro n
  rcases n with _ | m
  · simp [h0, a]
  · have h := hpos (m + 1) (by omega)
    have hq : ((2 * aPoly (m + 1) + (m + 1) ^ 2 + 2 : ℕ) : ℚ) =
        ((Nat.fib (2 * (m + 1) + 1) + Nat.fib (m + 1 + 2) + (m + 1) : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    unfold a
    rw [if_neg (Nat.succ_ne_zero m)]
    push_cast
    linarith

private lemma part3 :
    (PowerSeries.mk (fun n => (aPoly n : ℚ)) *
        ((1 - X) ^ 3 * (1 - 3 * X + X ^ 2) * (1 - X - X ^ 2)) =
      (1 - X) ^ 3 * (1 - 3 * X + X ^ 2) * (1 - X - X ^ 2) +
        X * (1 - 5 * X + 9 * X ^ 2 - 5 * X ^ 3 - 2 * X ^ 4 + X ^ 5)) ∧
    (∀ n : ℕ, 8 ≤ n →
      (aPoly n : ℤ) =
        7 * (aPoly (n - 1) : ℤ) - 18 * (aPoly (n - 2) : ℤ) + 20 * (aPoly (n - 3) : ℤ) -
          6 * (aPoly (n - 4) : ℤ) - 6 * (aPoly (n - 5) : ℤ) + 5 * (aPoly (n - 6) : ℤ) -
          (aPoly (n - 7) : ℤ)) := by
  have heq : (fun n => (aPoly n : ℚ)) = a := funext part2.2.2
  refine ⟨by rw [heq]; exact part1.1, ?_⟩
  intro n hn
  have h := part1.2 n hn
  simp only [← part2.2.2] at h
  exact_mod_cast h

end OMA_A296516_C2

theorem OMA.solution : type_of% @OMA.S_oeis_a296516_c2.main :=
  ⟨OMA_A296516_C2.part1, OMA_A296516_C2.part2, OMA_A296516_C2.part3⟩
