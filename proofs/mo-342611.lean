import OMAStatements.S_mo_342611

namespace OMA_mo_342611

open OMA.S_mo_342611

private lemma part1 :
    (∀ a b : Int, ∀ x y z : Quat,
      qMul a b (qMul a b x y) z = qMul a b x (qMul a b y z)) ∧
    (∀ a b : Int, ∀ x y : Quat,
      qConj (qConj x) = x ∧ qConj (qMul a b x y) = qMul a b (qConj y) (qConj x)) ∧
    (∀ a b : Int, ∀ x y : Quat,
      qNrd a b (qMul a b x y) = qNrd a b x * qNrd a b y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩ ⟨z0, z1, z2, z3⟩
    simp only [qMul, Prod.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind⟩
  · intro a b ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩
    refine ⟨by simp [qConj], ?_⟩
    simp only [qConj, qMul, Prod.mk.injEq]
    refine ⟨by grind, by grind, by grind, by grind⟩
  · intro a b ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩
    simp only [qNrd, qMul]
    grind

private lemma prime_mod12 {p : Nat} (hp : isPrimeNat p) :
    p = 2 ∨ p = 3 ∨ p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  obtain ⟨h2, hdiv⟩ := hp
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · by_cases hp3 : p = 3
    · exact Or.inr (Or.inl hp3)
    · have hne2 : p % 2 ≠ 0 := hdiv 2 (by omega) (by omega)
      have hne3 : p % 3 ≠ 0 := hdiv 3 (by omega) (by omega)
      omega

private lemma e2_le_4 (p q : Nat) : e2Pair p q ≤ 4 := by
  unfold e2Pair kronNeg4
  by_cases h1 : p % 2 = 0 <;> by_cases h2 : p % 4 = 1 <;>
    by_cases h3 : q % 2 = 0 <;> by_cases h4 : q % 4 = 1 <;> simp [h1, h2, h3, h4]

private lemma e3_le_4 (p q : Nat) : e3Pair p q ≤ 4 := by
  unfold e3Pair kronNeg3
  by_cases h1 : p % 3 = 0 <;> by_cases h2 : p % 3 = 1 <;>
    by_cases h3 : q % 3 = 0 <;> by_cases h4 : q % 3 = 1 <;> simp [h1, h2, h3, h4]

private lemma genusNum_mod12 {p q : Nat} (hp : isPrimeNat p) (hq : isPrimeNat q) (hlt : p < q) :
    genusNum p q % 12 = 0 := by
  have hp12 := prime_mod12 hp
  have hq12 := prime_mod12 hq
  have hred : genusNum p q % 12 = genusNum (p % 12) (q % 12) % 12 := by
    have hk4 : ∀ n : Nat, kronNeg4 n = kronNeg4 (n % 12) := by
      intro n; unfold kronNeg4
      have h2 : (n % 2 = 0) ↔ ((n % 12) % 2 = 0) := by omega
      have h4 : (n % 4 = 1) ↔ ((n % 12) % 4 = 1) := by omega
      simp only [h2, h4]
    have hk3 : ∀ n : Nat, kronNeg3 n = kronNeg3 (n % 12) := by
      intro n; unfold kronNeg3
      have h30 : (n % 3 = 0) ↔ ((n % 12) % 3 = 0) := by omega
      have h31 : (n % 3 = 1) ↔ ((n % 12) % 3 = 1) := by omega
      simp only [h30, h31]
    have he2 : e2Pair p q = e2Pair (p % 12) (q % 12) := by unfold e2Pair; rw [hk4 p, hk4 q]
    have he3 : e3Pair p q = e3Pair (p % 12) (q % 12) := by unfold e3Pair; rw [hk3 p, hk3 q]
    unfold genusNum
    rw [he2, he3]
    have hp' : (p : Int) = 12 * (p / 12 : Nat) + (p % 12 : Nat) := by omega
    have hq' : (q : Int) = 12 * (q / 12 : Nat) + (q % 12 : Nat) := by omega
    have hdiff : ((p : Int) - 1) * ((q : Int) - 1) =
        (((p % 12 : Nat) : Int) - 1) * (((q % 12 : Nat) : Int) - 1) +
        12 * ((p / 12 : Nat) * ((q : Int) - 1) + (((p % 12 : Nat) : Int) - 1) * (q / 12 : Nat)) := by
      rw [hp', hq']; grind
    rw [hdiff]
    omega
  rw [hred]
  have hp2 : 2 ≤ p := hp.1
  have hqne2 : q ≠ 2 := by omega
  have hp12' : p % 12 = 2 ∨ p % 12 = 3 ∨ p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
    rcases hp12 with rfl | rfl | h | h | h | h <;> omega
  have hq12' : (q = 3 ∧ p = 2) ∨ q % 12 = 1 ∨ q % 12 = 5 ∨ q % 12 = 7 ∨ q % 12 = 11 := by
    rcases hq12 with rfl | rfl | h | h | h | h <;> omega
  rcases hq12' with ⟨rfl, rfl⟩ | h2 | h2 | h2 | h2
  · decide
  all_goals
    rcases hp12' with h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1, h2] <;> decide

private lemma part2 :
    (∀ p q : Nat, isPrimeNat p → isPrimeNat q → p < q → genusNum p q % 12 = 0) ∧
    (∀ p q : Nat, isPrimeNat p → isPrimeNat q → p < q →
      (genusNum p q = 0 ↔ (p = 2 ∧ q = 3) ∨ (p = 2 ∧ q = 5) ∨ (p = 2 ∧ q = 11))) ∧
    genusNum 2 7 = 12 ∧ genusNum 3 5 = 12 ∧ genusNum 2 13 = 24 := by
  refine ⟨fun p q hp hq hlt => genusNum_mod12 hp hq hlt, ?_, rfl, rfl, rfl⟩
  intro p q hp hq hlt
  constructor
  · intro hg0
    have he2 := e2_le_4 p q
    have he3 := e3_le_4 p q
    have hprod_le : ((p : Int) - 1) * ((q : Int) - 1) ≤ 16 := by
      unfold genusNum at hg0; omega
    have hp2 : 2 ≤ p := hp.1
    have hq3 : 3 ≤ q := by omega
    by_cases hp5 : 5 ≤ p
    · have hq6 : 6 ≤ q := by omega
      have : 4 * 5 ≤ ((p : Int) - 1) * ((q : Int) - 1) := by
        have h1 : (4 : Int) ≤ (p : Int) - 1 := by omega
        have h2 : (5 : Int) ≤ (q : Int) - 1 := by omega
        have h3 : 4 * 5 ≤ 4 * ((q : Int) - 1) := by omega
        have h4 : 4 * ((q : Int) - 1) ≤ ((p : Int) - 1) * ((q : Int) - 1) := by
          have := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (q : Int) - 1)
          exact this
        omega
      omega
    · have hp_cases : p = 2 ∨ p = 3 := by
        have := prime_mod12 hp; omega
      rcases hp_cases with rfl | rfl
      · have hq_le : q ≤ 17 := by omega
        have hq_cases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 := by
          have h12 := prime_mod12 hq
          have hne9 : q ≠ 9 := fun h => by subst h; exact hq.2 3 (by omega) (by omega) rfl
          have hne15 : q ≠ 15 := fun h => by subst h; exact hq.2 3 (by omega) (by omega) rfl
          omega
        rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact absurd hg0 (by decide)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact absurd hg0 (by decide)
        · exact absurd hg0 (by decide)
      · have hq_le : q ≤ 9 := by omega
        have hq_cases : q = 5 ∨ q = 7 := by
          have h12 := prime_mod12 hq; omega
        rcases hq_cases with rfl | rfl
        · exact absurd hg0 (by decide)
        · exact absurd hg0 (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl

private lemma sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg _
  | negSucc n =>
    change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int)
    exact Int.natCast_nonneg _

private lemma sq_eq_zero_of_nonneg {x : Int} (h : x * x = 0) : x = 0 :=
  (Int.mul_eq_zero.mp h).elim id id

private lemma part3 :
    (∀ x y z : Int, x * x + y * y + 3 * z * z = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ x y z : Int, x * x + 2 * y * y + 5 * z * z = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ x y z : Int, x * x + y * y + 11 * z * z = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ a b c x0 y0 z0 s t : Int,
      a * x0 * x0 + b * y0 * y0 = c * z0 * z0 →
      let P := stereoConic a b x0 y0 z0 s t
      a * P.1 * P.1 + b * P.2.1 * P.2.1 = c * P.2.2 * P.2.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z h
    rw [Int.mul_assoc 3 z z] at h
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    have hz := sq_nonneg z
    exact ⟨sq_eq_zero_of_nonneg (by omega), sq_eq_zero_of_nonneg (by omega), sq_eq_zero_of_nonneg (by omega)⟩
  · intro x y z h
    rw [Int.mul_assoc 2 y y, Int.mul_assoc 5 z z] at h
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    have hz := sq_nonneg z
    exact ⟨sq_eq_zero_of_nonneg (by omega), sq_eq_zero_of_nonneg (by omega), sq_eq_zero_of_nonneg (by omega)⟩
  · intro x y z h
    rw [Int.mul_assoc 11 z z] at h
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    have hz := sq_nonneg z
    exact ⟨sq_eq_zero_of_nonneg (by omega), sq_eq_zero_of_nonneg (by omega), sq_eq_zero_of_nonneg (by omega)⟩
  · intro a b c x0 y0 z0 s t h
    simp only [stereoConic]
    grind

private lemma part4 :
    (∀ p : Int × Int, hypInv (hypInv p) = p ∧ alInv (alInv p) = p ∧ hypInv (alInv p) = alInv (hypInv p)) ∧
    (∀ c6 c4 c2 c0 x y : Int, onBielliptic c6 c4 c2 c0 x y →
      onBielliptic c6 c4 c2 c0 (hypInv (x, y)).1 (hypInv (x, y)).2 ∧
      onBielliptic c6 c4 c2 c0 (alInv (x, y)).1 (alInv (x, y)).2 ∧
      let u := x * x
      y * y = c6 * (u * u * u) + c4 * (u * u) + c2 * u + c0 ∧
      (x * y) * (x * y) = c6 * (u * u * u * u) + c4 * (u * u * u) + c2 * (u * u) + c0 * u) := by
  refine ⟨?_, ?_⟩
  · intro ⟨x, y⟩
    simp [hypInv, alInv]
  · intro c6 c4 c2 c0 x y h
    simp only [onBielliptic, hypInv, alInv] at h ⊢
    refine ⟨by grind, by grind, by grind, by grind⟩

end OMA_mo_342611

theorem OMA.solution : type_of% @OMA.S_mo_342611.main :=
  ⟨OMA_mo_342611.part1, OMA_mo_342611.part2, OMA_mo_342611.part3, OMA_mo_342611.part4⟩
