import OMAStatements.S_mo_60700
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace OMA_mo_60700

open OMA.S_mo_60700

private lemma part1 (n : Nat) (hn : 4 ≤ n) (D : SymDivisor n)
    (hzero : ∀ a1 a2 a3 a4 : Nat,
      1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
      fCurveInt n D a1 a2 a3 a4 = 0)
    (k : Nat) (hk : k ≤ n) : D.coeff k = 0 := by
  have hrec : ∀ m : Nat, 1 ≤ m → m ≤ n - 1 →
      2 * D.coeff m = (m : Int) * ((m : Int) - 1) * D.coeff 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm1 hm2
      by_cases h1 : m = 1
      · subst h1; simp [D.coeff_one]
      · by_cases h2 : m = 2
        · subst h2; ring
        · have hm3 : 3 ≤ m := by omega
          have hf := hzero 1 1 (m - 2) (n - m) (by omega) (by omega) (by omega) (by omega) (by omega)
          simp only [fCurveInt, D.coeff_one] at hf
          have he1 : 1 + 1 = 2 := rfl
          have he2 : 1 + (m - 2) = m - 1 := by omega
          have he3 : 1 + (n - m) = n - (m - 1) := by omega
          rw [he1, he2, he3, D.coeff_symm (m - 1) (by omega), D.coeff_symm m (by omega)] at hf
          have ihm1 := ih (m - 1) (by omega) (by omega) (by omega)
          have ihm2 := ih (m - 2) (by omega) (by omega) (by omega)
          have hcm1 : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
          have hcm2 : ((m - 2 : Nat) : Int) = (m : Int) - 2 := by omega
          rw [hcm1] at ihm1
          rw [hcm2] at ihm2
          linarith
  have hd2 : D.coeff 2 = 0 := by
    have hlast := hrec (n - 1) (by omega) (by omega)
    have hsym : D.coeff (n - 1) = 0 := by
      rw [D.coeff_symm 1 (by omega), D.coeff_one]
    rw [hsym] at hlast
    have hcn : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    rw [hcn] at hlast
    have hpos : ((n : Int) - 1) * (((n : Int) - 1) - 1) > 0 := by nlinarith
    nlinarith
  by_cases hk0 : k = 0
  · subst hk0; exact D.coeff_zero
  · by_cases hkn : k = n
    · subst hkn
      have := D.coeff_symm 0 (by omega)
      simpa [D.coeff_zero] using this
    · have := hrec k (by omega) (by omega)
      rw [hd2] at this
      linarith

-- Symmetry of fCurveInt, min4, max4 in (a1, a2, a3, a4)
private lemma fCurveInt_swap12 (n : Nat) (D : SymDivisor n) (a1 a2 a3 a4 : Nat)
    (hsum : a1 + a2 + a3 + a4 = n) :
    fCurveInt n D a1 a2 a3 a4 = fCurveInt n D a2 a1 a3 a4 := by
  simp only [fCurveInt]
  have h1 : a1 + a2 = a2 + a1 := Nat.add_comm a1 a2
  have h2 : a2 + a3 = n - (a1 + a4) := by omega
  have h3 : a2 + a4 = n - (a1 + a3) := by omega
  rw [h1, h2, h3, D.coeff_symm (a1 + a4) (by omega), D.coeff_symm (a1 + a3) (by omega)]
  ring

private lemma fCurveInt_swap23 (n : Nat) (D : SymDivisor n) (a1 a2 a3 a4 : Nat) :
    fCurveInt n D a1 a2 a3 a4 = fCurveInt n D a1 a3 a2 a4 := by
  simp only [fCurveInt]; ring

private lemma fCurveInt_swap34 (n : Nat) (D : SymDivisor n) (a1 a2 a3 a4 : Nat) :
    fCurveInt n D a1 a2 a3 a4 = fCurveInt n D a1 a2 a4 a3 := by
  simp only [fCurveInt]; ring

private lemma git_sorted (n a1 a2 a3 a4 : Nat)
    (h1 : 1 ≤ a1) (h2 : a1 ≤ a2) (h3 : a2 ≤ a3) (h4 : a3 ≤ a4)
    (hsum : a1 + a2 + a3 + a4 = n) :
    (n ≤ 2 * max4 a1 a2 a3 a4 → fCurveInt n (kapranovGIT n) a1 a2 a3 a4 = 0) ∧
    (2 * max4 a1 a2 a3 a4 < n →
      fCurveInt n (kapranovGIT n) a1 a2 a3 a4 =
        ((n : Int) - 1) *
          ((min (2 * min4 a1 a2 a3 a4) (n - 2 * max4 a1 a2 a3 a4) : Nat) : Int)) := by
  have hmin4 : min4 a1 a2 a3 a4 = a1 := by simp only [min4]; omega
  have hmax4 : max4 a1 a2 a3 a4 = a4 := by simp only [max4]; omega
  rw [hmin4, hmax4]
  have hm1 : min a1 (n - a1) = a1 := by omega
  have hm2 : min a2 (n - a2) = a2 := by omega
  have hm3 : min a3 (n - a3) = a3 := by omega
  have hm12 : min (a1 + a2) (n - (a1 + a2)) = a1 + a2 := by omega
  have hm13 : min (a1 + a3) (n - (a1 + a3)) = a1 + a3 := by omega
  have hn_cast : (n : Int) = (a1 : Int) + (a2 : Int) + (a3 : Int) + (a4 : Int) := by omega
  constructor
  · intro hge
    have hm4 : min a4 (n - a4) = a1 + a2 + a3 := by omega
    have hm14 : min (a1 + a4) (n - (a1 + a4)) = a2 + a3 := by omega
    simp only [fCurveInt, kapranovGIT,
      show a1 ≤ n by omega, show a2 ≤ n by omega, show a3 ≤ n by omega, show a4 ≤ n by omega,
      show a1 + a2 ≤ n by omega, show a1 + a3 ≤ n by omega, show a1 + a4 ≤ n by omega,
      ↓reduceIte, hm1, hm2, hm3, hm4, hm12, hm13, hm14]
    push_cast
    ring
  · intro hlt
    have hm4 : min a4 (n - a4) = a4 := by omega
    by_cases h14 : a1 + a4 ≤ a2 + a3
    · have hm14 : min (a1 + a4) (n - (a1 + a4)) = a1 + a4 := by omega
      have hmin_eq : min (2 * a1) (n - 2 * a4) = 2 * a1 := by omega
      rw [hmin_eq]
      simp only [fCurveInt, kapranovGIT,
        show a1 ≤ n by omega, show a2 ≤ n by omega, show a3 ≤ n by omega, show a4 ≤ n by omega,
        show a1 + a2 ≤ n by omega, show a1 + a3 ≤ n by omega, show a1 + a4 ≤ n by omega,
        ↓reduceIte, hm1, hm2, hm3, hm4, hm12, hm13, hm14]
      rw [hn_cast]; push_cast; ring
    · have hm14 : min (a1 + a4) (n - (a1 + a4)) = a2 + a3 := by omega
      have hmin_eq : min (2 * a1) (n - 2 * a4) = n - 2 * a4 := by omega
      rw [hmin_eq]
      have hsub : ((n - 2 * a4 : Nat) : Int) = (a1 : Int) + (a2 : Int) + (a3 : Int) - (a4 : Int) := by
        omega
      rw [hsub]
      simp only [fCurveInt, kapranovGIT,
        show a1 ≤ n by omega, show a2 ≤ n by omega, show a3 ≤ n by omega, show a4 ≤ n by omega,
        show a1 + a2 ≤ n by omega, show a1 + a3 ≤ n by omega, show a1 + a4 ≤ n by omega,
        ↓reduceIte, hm1, hm2, hm3, hm4, hm12, hm13, hm14]
      rw [hn_cast]; push_cast; ring

private lemma git_formula (n a1 a2 a3 a4 : Nat)
    (h1 : 1 ≤ a1) (h2 : 1 ≤ a2) (h3 : 1 ≤ a3) (h4 : 1 ≤ a4)
    (hsum : a1 + a2 + a3 + a4 = n) :
    (n ≤ 2 * max4 a1 a2 a3 a4 → fCurveInt n (kapranovGIT n) a1 a2 a3 a4 = 0) ∧
    (2 * max4 a1 a2 a3 a4 < n →
      fCurveInt n (kapranovGIT n) a1 a2 a3 a4 =
        ((n : Int) - 1) *
          ((min (2 * min4 a1 a2 a3 a4) (n - 2 * max4 a1 a2 a3 a4) : Nat) : Int)) := by
  have hswap12 : ∀ x1 x2 x3 x4, x1 + x2 + x3 + x4 = n →
      (fCurveInt n (kapranovGIT n) x1 x2 x3 x4 = fCurveInt n (kapranovGIT n) x2 x1 x3 x4 ∧
       min4 x1 x2 x3 x4 = min4 x2 x1 x3 x4 ∧ max4 x1 x2 x3 x4 = max4 x2 x1 x3 x4) :=
    fun x1 x2 x3 x4 hs => ⟨fCurveInt_swap12 n _ x1 x2 x3 x4 hs,
      by simp only [min4]; omega, by simp only [max4]; omega⟩
  have hswap23 : ∀ x1 x2 x3 x4,
      (fCurveInt n (kapranovGIT n) x1 x2 x3 x4 = fCurveInt n (kapranovGIT n) x1 x3 x2 x4 ∧
       min4 x1 x2 x3 x4 = min4 x1 x3 x2 x4 ∧ max4 x1 x2 x3 x4 = max4 x1 x3 x2 x4) :=
    fun x1 x2 x3 x4 => ⟨fCurveInt_swap23 n _ x1 x2 x3 x4,
      by simp only [min4]; omega, by simp only [max4]; omega⟩
  have hswap34 : ∀ x1 x2 x3 x4,
      (fCurveInt n (kapranovGIT n) x1 x2 x3 x4 = fCurveInt n (kapranovGIT n) x1 x2 x4 x3 ∧
       min4 x1 x2 x3 x4 = min4 x1 x2 x4 x3 ∧ max4 x1 x2 x3 x4 = max4 x1 x2 x4 x3) :=
    fun x1 x2 x3 x4 => ⟨fCurveInt_swap34 n _ x1 x2 x3 x4,
      by simp only [min4]; omega, by simp only [max4]; omega⟩
  -- Sort (a1, a2, a3, a4) by 5-step bubble sort
  -- Step 1: sort (a1, a2)
  suffices h12 : ∀ b1 b2 b3 b4, 1 ≤ b1 → b1 ≤ b2 → 1 ≤ b3 → 1 ≤ b4 → b1 + b2 + b3 + b4 = n →
      (n ≤ 2 * max4 b1 b2 b3 b4 → fCurveInt n (kapranovGIT n) b1 b2 b3 b4 = 0) ∧
      (2 * max4 b1 b2 b3 b4 < n →
        fCurveInt n (kapranovGIT n) b1 b2 b3 b4 =
          ((n : Int) - 1) *
            ((min (2 * min4 b1 b2 b3 b4) (n - 2 * max4 b1 b2 b3 b4) : Nat) : Int)) by
    by_cases h : a1 ≤ a2
    · exact h12 a1 a2 a3 a4 h1 h h3 h4 hsum
    · obtain ⟨hf, hmin, hmax⟩ := hswap12 a1 a2 a3 a4 hsum
      rw [hf, hmin, hmax]
      exact h12 a2 a1 a3 a4 h2 (by omega) h3 h4 (by omega)
  intro b1 b2 b3 b4 hb1 hb12 hb3 hb4 hsum1
  -- Step 2: sort (b3, b4)
  suffices h34 : ∀ c1 c2 c3 c4, 1 ≤ c1 → c1 ≤ c2 → 1 ≤ c3 → c3 ≤ c4 → c1 + c2 + c3 + c4 = n →
      (n ≤ 2 * max4 c1 c2 c3 c4 → fCurveInt n (kapranovGIT n) c1 c2 c3 c4 = 0) ∧
      (2 * max4 c1 c2 c3 c4 < n →
        fCurveInt n (kapranovGIT n) c1 c2 c3 c4 =
          ((n : Int) - 1) *
            ((min (2 * min4 c1 c2 c3 c4) (n - 2 * max4 c1 c2 c3 c4) : Nat) : Int)) by
    by_cases h : b3 ≤ b4
    · exact h34 b1 b2 b3 b4 hb1 hb12 hb3 h hsum1
    · obtain ⟨hf, hmin, hmax⟩ := hswap34 b1 b2 b3 b4
      rw [hf, hmin, hmax]
      exact h34 b1 b2 b4 b3 hb1 hb12 hb4 (by omega) (by omega)
  intro c1 c2 c3 c4 hc1 hc12 hc3 hc34 hsum2
  -- Now c1 ≤ c2 and c3 ≤ c4. Ensure c1 ≤ c3 by swapping pairs (c1,c2) ↔ (c3,c4) if needed,
  -- or just case-split on the 6 interleavings of (c1≤c2) and (c3≤c4)!
  by_cases h23 : c2 ≤ c3
  · exact git_sorted n c1 c2 c3 c4 hc1 hc12 h23 hc34 hsum2
  · -- c3 < c2. Swap c2 and c3
    obtain ⟨hf1, hmin1, hmax1⟩ := hswap23 c1 c2 c3 c4
    rw [hf1, hmin1, hmax1]
    -- Now (c1, c3, c2, c4) with c3 ≤ c2 and c3 ≤ c4.
    by_cases h13 : c1 ≤ c3
    · by_cases h24 : c2 ≤ c4
      · exact git_sorted n c1 c3 c2 c4 hc1 h13 (by omega) h24 (by omega)
      · obtain ⟨hf2, hmin2, hmax2⟩ := hswap34 c1 c3 c2 c4
        rw [hf2, hmin2, hmax2]
        exact git_sorted n c1 c3 c4 c2 hc1 h13 hc34 (by omega) (by omega)
    · obtain ⟨hf2, hmin2, hmax2⟩ := hswap12 c1 c3 c2 c4 (by omega)
      rw [hf2, hmin2, hmax2]
      -- Now (c3, c1, c2, c4) with c3 ≤ c1 ≤ c2
      by_cases h24 : c2 ≤ c4
      · exact git_sorted n c3 c1 c2 c4 hc3 (by omega) hc12 h24 (by omega)
      · obtain ⟨hf3, hmin3, hmax3⟩ := hswap34 c3 c1 c2 c4
        rw [hf3, hmin3, hmax3]
        -- Now (c3, c1, c4, c2) with c3 ≤ c1, c3 ≤ c4 ≤ c2
        by_cases h14 : c1 ≤ c4
        · exact git_sorted n c3 c1 c4 c2 hc3 (by omega) h14 (by omega) (by omega)
        · obtain ⟨hf4, hmin4, hmax4⟩ := hswap23 c3 c1 c4 c2
          rw [hf4, hmin4, hmax4]
          exact git_sorted n c3 c4 c1 c2 hc3 hc34 (by omega) hc12 (by omega)

private lemma part2 (n : Nat) (hn : 4 ≤ n) :
    (∀ a1 a2 a3 a4 : Nat,
      1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
      (n ≤ 2 * max4 a1 a2 a3 a4 → fCurveInt n (kapranovGIT n) a1 a2 a3 a4 = 0) ∧
      (2 * max4 a1 a2 a3 a4 < n →
        fCurveInt n (kapranovGIT n) a1 a2 a3 a4 =
          ((n : Int) - 1) *
            ((min (2 * min4 a1 a2 a3 a4) (n - 2 * max4 a1 a2 a3 a4) : Nat) : Int))) ∧
    isFNef n (kapranovGIT n) ∧
    (isFAmple n (kapranovGIT n) ↔ n = 4 ∨ n = 5) := by
  refine ⟨fun a1 a2 a3 a4 h1 h2 h3 h4 hs => git_formula n a1 a2 a3 a4 h1 h2 h3 h4 hs, ?_, ?_⟩
  · intro a1 a2 a3 a4 h1 h2 h3 h4 hs
    have hf := git_formula n a1 a2 a3 a4 h1 h2 h3 h4 hs
    by_cases h : n ≤ 2 * max4 a1 a2 a3 a4
    · rw [hf.1 h]
    · rw [hf.2 (by omega)]
      have hn1 : (0 : Int) ≤ (n : Int) - 1 := by omega
      have hmin : (0 : Int) ≤ ((min (2 * min4 a1 a2 a3 a4) (n - 2 * max4 a1 a2 a3 a4) : Nat) : Int) :=
        Int.natCast_nonneg _
      nlinarith
  · constructor
    · intro hample
      by_contra hne
      have hn6 : 6 ≤ n := by omega
      have hpos := hample 1 1 1 (n - 3) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hf := (git_formula n 1 1 1 (n - 3) (by omega) (by omega) (by omega) (by omega) (by omega)).1
      have hmax : n ≤ 2 * max4 1 1 1 (n - 3) := by simp only [max4]; omega
      rw [hf hmax] at hpos
      omega
    · rintro (rfl | rfl) a1 a2 a3 a4 h1 h2 h3 h4 hs
      · have hlt : 2 * max4 a1 a2 a3 a4 < 4 := by simp only [max4]; omega
        rw [(git_formula 4 a1 a2 a3 a4 h1 h2 h3 h4 hs).2 hlt]
        have hmin : 0 < min (2 * min4 a1 a2 a3 a4) (4 - 2 * max4 a1 a2 a3 a4) := by
          simp only [min4, max4]; omega
        have hminI : (0 : Int) < ((min (2 * min4 a1 a2 a3 a4) (4 - 2 * max4 a1 a2 a3 a4) : Nat) : Int) :=
          by omega
        exact mul_pos (by decide) hminI
      · have hlt : 2 * max4 a1 a2 a3 a4 < 5 := by simp only [max4]; omega
        rw [(git_formula 5 a1 a2 a3 a4 h1 h2 h3 h4 hs).2 hlt]
        have hmin : 0 < min (2 * min4 a1 a2 a3 a4) (5 - 2 * max4 a1 a2 a3 a4) := by
          simp only [min4, max4]; omega
        have hminI : (0 : Int) < ((min (2 * min4 a1 a2 a3 a4) (5 - 2 * max4 a1 a2 a3 a4) : Nat) : Int) :=
          by omega
        exact mul_pos (by decide) hminI

private lemma psi_coeff_diff (n a : Nat) (hn : 4 ≤ n) (ha1 : 1 ≤ a) (ha2 : a + 3 ≤ n) :
    (a : Int) * ((n - a : Nat) : Int) - (kapranovPsi n).coeff a =
      ((n : Int) - 1) * (if a = 1 then 1 else 0) := by
  simp only [kapranovPsi]
  by_cases ha : a = 1
  · subst ha
    have hcond : ¬ (2 ≤ 1 ∧ 1 + 2 ≤ n) := by omega
    rw [if_neg hcond, if_pos rfl]
    have hsub : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
    rw [hsub]; ring
  · have hcond : 2 ≤ a ∧ a + 2 ≤ n := by omega
    rw [if_pos hcond, if_neg ha]; ring

private lemma part3 (n : Nat) (hn : 4 ≤ n) :
    (∀ a1 a2 a3 a4 : Nat,
      1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
      fCurveInt n (kapranovPsi n) a1 a2 a3 a4 =
        ((n : Int) - 1) * countOnes a1 a2 a3 a4) ∧
    isFNef n (kapranovPsi n) ∧
    (isFAmple n (kapranovPsi n) ↔ n ≤ 7) := by
  have hform : ∀ a1 a2 a3 a4 : Nat,
      1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
      fCurveInt n (kapranovPsi n) a1 a2 a3 a4 =
        ((n : Int) - 1) * countOnes a1 a2 a3 a4 := by
    intro a1 a2 a3 a4 h1 h2 h3 h4 hs
    have hd1 := psi_coeff_diff n a1 hn h1 (by omega)
    have hd2 := psi_coeff_diff n a2 hn h2 (by omega)
    have hd3 := psi_coeff_diff n a3 hn h3 (by omega)
    have hd4 := psi_coeff_diff n a4 hn h4 (by omega)
    have hp12 : (kapranovPsi n).coeff (a1 + a2) = ((a1 + a2 : Nat) : Int) * ((n - (a1 + a2) : Nat) : Int) := by
      simp only [kapranovPsi, show 2 ≤ a1 + a2 ∧ a1 + a2 + 2 ≤ n by omega, and_self, ↓reduceIte]
    have hp13 : (kapranovPsi n).coeff (a1 + a3) = ((a1 + a3 : Nat) : Int) * ((n - (a1 + a3) : Nat) : Int) := by
      simp only [kapranovPsi, show 2 ≤ a1 + a3 ∧ a1 + a3 + 2 ≤ n by omega, and_self, ↓reduceIte]
    have hp14 : (kapranovPsi n).coeff (a1 + a4) = ((a1 + a4 : Nat) : Int) * ((n - (a1 + a4) : Nat) : Int) := by
      simp only [kapranovPsi, show 2 ≤ a1 + a4 ∧ a1 + a4 + 2 ≤ n by omega, and_self, ↓reduceIte]
    have hsub1 : ((n - a1 : Nat) : Int) = (a2 : Int) + (a3 : Int) + (a4 : Int) := by omega
    have hsub2 : ((n - a2 : Nat) : Int) = (a1 : Int) + (a3 : Int) + (a4 : Int) := by omega
    have hsub3 : ((n - a3 : Nat) : Int) = (a1 : Int) + (a2 : Int) + (a4 : Int) := by omega
    have hsub4 : ((n - a4 : Nat) : Int) = (a1 : Int) + (a2 : Int) + (a3 : Int) := by omega
    have hsub12 : ((n - (a1 + a2) : Nat) : Int) = (a3 : Int) + (a4 : Int) := by omega
    have hsub13 : ((n - (a1 + a3) : Nat) : Int) = (a2 : Int) + (a4 : Int) := by omega
    have hsub14 : ((n - (a1 + a4) : Nat) : Int) = (a2 : Int) + (a3 : Int) := by omega
    simp only [fCurveInt, countOnes, hp12, hp13, hp14, hsub12, hsub13, hsub14]
    rw [hsub1] at hd1; rw [hsub2] at hd2; rw [hsub3] at hd3; rw [hsub4] at hd4
    push_cast
    linarith
  refine ⟨hform, ?_, ?_⟩
  · intro a1 a2 a3 a4 h1 h2 h3 h4 hs
    rw [hform a1 a2 a3 a4 h1 h2 h3 h4 hs]
    have hc : 0 ≤ countOnes a1 a2 a3 a4 := by simp only [countOnes]; split_ifs <;> omega
    have hn1 : (0 : Int) ≤ (n : Int) - 1 := by omega
    nlinarith
  · constructor
    · intro hample
      by_contra hgt
      have hn8 : 8 ≤ n := by omega
      have hpos := hample 2 2 2 (n - 6) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hform 2 2 2 (n - 6) (by omega) (by omega) (by omega) (by omega) (by omega)] at hpos
      have hc0 : countOnes 2 2 2 (n - 6) = 0 := by
        simp only [countOnes]; split_ifs <;> omega
      rw [hc0, mul_zero] at hpos
      omega
    · intro hle a1 a2 a3 a4 h1 h2 h3 h4 hs
      rw [hform a1 a2 a3 a4 h1 h2 h3 h4 hs]
      have hc : 1 ≤ countOnes a1 a2 a3 a4 := by
        simp only [countOnes]; split_ifs <;> omega
      have hn1 : (1 : Int) ≤ (n : Int) - 1 := by omega
      nlinarith

private lemma part4 (n : Nat) (hn : 4 ≤ n) :
    (∀ a1 a2 a3 a4 : Nat,
      1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
      fCurveInt n (kapranovChow n) a1 a2 a3 a4 =
        12 * (a1 : Int) * (a2 : Int) * (a3 : Int) * (a4 : Int)) ∧
    (∀ k, 2 ≤ k → k + 2 ≤ n → 0 < (kapranovChow n).coeff k) ∧
    isFAmple n (kapranovChow n) := by
  have hform : ∀ a1 a2 a3 a4 : Nat,
      1 ≤ a1 → 1 ≤ a2 → 1 ≤ a3 → 1 ≤ a4 → a1 + a2 + a3 + a4 = n →
      fCurveInt n (kapranovChow n) a1 a2 a3 a4 =
        12 * (a1 : Int) * (a2 : Int) * (a3 : Int) * (a4 : Int) := by
    intro a1 a2 a3 a4 h1 h2 h3 h4 hs
    simp only [fCurveInt, kapranovChow,
      show 1 ≤ a1 ∧ a1 + 1 ≤ n by omega, show 1 ≤ a2 ∧ a2 + 1 ≤ n by omega,
      show 1 ≤ a3 ∧ a3 + 1 ≤ n by omega, show 1 ≤ a4 ∧ a4 + 1 ≤ n by omega,
      show 1 ≤ a1 + a2 ∧ a1 + a2 + 1 ≤ n by omega,
      show 1 ≤ a1 + a3 ∧ a1 + a3 + 1 ≤ n by omega,
      show 1 ≤ a1 + a4 ∧ a1 + a4 + 1 ≤ n by omega,
      and_self, ↓reduceIte]
    have hsub1 : ((n - a1 : Nat) : Int) = (a2 : Int) + (a3 : Int) + (a4 : Int) := by omega
    have hsub2 : ((n - a2 : Nat) : Int) = (a1 : Int) + (a3 : Int) + (a4 : Int) := by omega
    have hsub3 : ((n - a3 : Nat) : Int) = (a1 : Int) + (a2 : Int) + (a4 : Int) := by omega
    have hsub4 : ((n - a4 : Nat) : Int) = (a1 : Int) + (a2 : Int) + (a3 : Int) := by omega
    have hsub12 : ((n - (a1 + a2) : Nat) : Int) = (a3 : Int) + (a4 : Int) := by omega
    have hsub13 : ((n - (a1 + a3) : Nat) : Int) = (a2 : Int) + (a4 : Int) := by omega
    have hsub14 : ((n - (a1 + a4) : Nat) : Int) = (a2 : Int) + (a3 : Int) := by omega
    have hn_cast : (n : Int) = (a1 : Int) + (a2 : Int) + (a3 : Int) + (a4 : Int) := by omega
    rw [hsub1, hsub2, hsub3, hsub4, hsub12, hsub13, hsub14, hn_cast]
    push_cast
    ring
  refine ⟨hform, ?_, ?_⟩
  · intro k hk1 hk2
    simp only [kapranovChow, show 1 ≤ k ∧ k + 1 ≤ n by omega, and_self, ↓reduceIte]
    have hsub : ((n - k : Nat) : Int) = (n : Int) - (k : Int) := by omega
    rw [hsub]
    have h1 : (0 : Int) < (k : Int) * ((n : Int) - (k : Int)) := by nlinarith
    have h2 : (0 : Int) < (k : Int) * ((n : Int) - (k : Int)) - ((n : Int) - 1) := by nlinarith
    nlinarith
  · intro a1 a2 a3 a4 h1 h2 h3 h4 hs
    rw [hform a1 a2 a3 a4 h1 h2 h3 h4 hs]
    have ha1 : (1 : Int) ≤ (a1 : Int) := by omega
    have ha2 : (1 : Int) ≤ (a2 : Int) := by omega
    have ha3 : (1 : Int) ≤ (a3 : Int) := by omega
    have ha4 : (1 : Int) ≤ (a4 : Int) := by omega
    have h12 : (1 : Int) ≤ (a1 : Int) * (a2 : Int) := by nlinarith
    have h34 : (1 : Int) ≤ (a3 : Int) * (a4 : Int) := by nlinarith
    nlinarith

private lemma part5 (n : Nat) (hn : 4 ≤ n) (c1 c2 c3 : Int)
    (hc1 : 0 < c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) :
    isFAmple n (linCombDiv n c1 c2 c3 (kapranovChow n) (kapranovPsi n) (kapranovGIT n)) := by
  intro a1 a2 a3 a4 h1 h2 h3 h4 hs
  have hlin : fCurveInt n (linCombDiv n c1 c2 c3 (kapranovChow n) (kapranovPsi n) (kapranovGIT n))
      a1 a2 a3 a4 =
      c1 * fCurveInt n (kapranovChow n) a1 a2 a3 a4 +
      c2 * fCurveInt n (kapranovPsi n) a1 a2 a3 a4 +
      c3 * fCurveInt n (kapranovGIT n) a1 a2 a3 a4 := by
    simp only [fCurveInt, linCombDiv]; ring
  rw [hlin]
  have hchow : 0 < fCurveInt n (kapranovChow n) a1 a2 a3 a4 :=
    (part4 n hn).2.2 a1 a2 a3 a4 h1 h2 h3 h4 hs
  have hpsi : 0 ≤ fCurveInt n (kapranovPsi n) a1 a2 a3 a4 :=
    (part3 n hn).2.1 a1 a2 a3 a4 h1 h2 h3 h4 hs
  have hgit : 0 ≤ fCurveInt n (kapranovGIT n) a1 a2 a3 a4 :=
    (part2 n hn).2.1 a1 a2 a3 a4 h1 h2 h3 h4 hs
  nlinarith

end OMA_mo_60700

theorem OMA.solution : type_of% @OMA.S_mo_60700.main := by
  exact ⟨OMA_mo_60700.part1, OMA_mo_60700.part2, OMA_mo_60700.part3,
    OMA_mo_60700.part4, OMA_mo_60700.part5⟩
