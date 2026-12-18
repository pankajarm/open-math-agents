import OMAStatements.S_mo_468894

namespace OMA.P_mo_468894

open OMA.S_mo_468894

-- ============================================================================
-- Part 1: Imaginary Quadratic Orders, Units, and Level-N Rigidity
-- ============================================================================

private lemma four_mul_qNorm (D : Int) (hD : IsNegDisc D) (u : Int × Int) :
    4 * qNorm D u = (2 * u.1 + discTrace D * u.2) * (2 * u.1 + discTrace D * u.2) + (-D) * (u.2 * u.2) := by
  unfold qNorm discTrace discNorm
  rcases hD with ⟨_, hmod | hmod⟩
  · simp only [hmod, ↓reduceIte]
    have h4 : 4 * ((-D) / 4) = -D := by omega
    have h1 : 4 * (u.1 * u.1 + 0 * u.1 * u.2 + (-D) / 4 * u.2 * u.2) =
        4 * (u.1 * u.1) + (4 * ((-D) / 4)) * (u.2 * u.2) := by
      have : 0 * u.1 * u.2 = 0 := by omega
      rw [this, Int.add_zero, Int.mul_add, Int.mul_assoc, Int.mul_assoc]
    rw [h1, h4]
    have h2 : (2 * u.1 + 0 * u.2) * (2 * u.1 + 0 * u.2) = 4 * (u.1 * u.1) := by
      have : 0 * u.2 = 0 := by omega
      rw [this, Int.add_zero]
      calc (2 * u.1) * (2 * u.1)
          = 2 * (u.1 * (2 * u.1)) := Int.mul_assoc _ _ _
        _ = 2 * ((2 * u.1) * u.1) := by rw [Int.mul_comm u.1 (2 * u.1)]
        _ = 2 * (2 * (u.1 * u.1)) := by rw [Int.mul_assoc]
        _ = (2 * 2) * (u.1 * u.1) := (Int.mul_assoc _ _ _).symm
        _ = 4 * (u.1 * u.1) := rfl
    rw [h2]
  · have hne : D % 4 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have h4 : 4 * ((1 - D) / 4) = 1 - D := by omega
    have h1 : 4 * (u.1 * u.1 + 1 * u.1 * u.2 + (1 - D) / 4 * u.2 * u.2) =
        4 * (u.1 * u.1) + 4 * (u.1 * u.2) + (4 * ((1 - D) / 4)) * (u.2 * u.2) := by
      rw [Int.one_mul, Int.mul_add, Int.mul_add, Int.mul_assoc, Int.mul_assoc]
    rw [h1, h4]
    have h2 : (2 * u.1 + 1 * u.2) * (2 * u.1 + 1 * u.2) =
        4 * (u.1 * u.1) + 4 * (u.1 * u.2) + u.2 * u.2 := by
      rw [Int.one_mul, Int.add_mul, Int.mul_add, Int.mul_add]
      have ha : (2 * u.1) * (2 * u.1) = 4 * (u.1 * u.1) := by
        calc (2 * u.1) * (2 * u.1)
            = 2 * (u.1 * (2 * u.1)) := Int.mul_assoc _ _ _
          _ = 2 * ((2 * u.1) * u.1) := by rw [Int.mul_comm u.1 (2 * u.1)]
          _ = 2 * (2 * (u.1 * u.1)) := by rw [Int.mul_assoc]
          _ = (2 * 2) * (u.1 * u.1) := (Int.mul_assoc _ _ _).symm
          _ = 4 * (u.1 * u.1) := rfl
      have hb : (2 * u.1) * u.2 + u.2 * (2 * u.1) = 4 * (u.1 * u.2) := by
        rw [Int.mul_comm u.2 (2 * u.1), Int.mul_assoc 2 u.1 u.2]
        omega
      rw [ha, Int.add_assoc, ← Int.add_assoc ((2 * u.1) * u.2), hb, ← Int.add_assoc]
    rw [h2, Int.sub_mul, Int.one_mul, Int.neg_mul]
    omega

private lemma qNorm_mul (D : Int) (u v : Int × Int) :
    qNorm D (qMul D u v) = qNorm D u * qNorm D v := by
  unfold qNorm qMul
  dsimp only
  generalize discTrace D = t
  generalize discNorm D = n
  rcases u with ⟨a, b⟩
  rcases v with ⟨c, d⟩
  -- Pure polynomial identity over Int
  have h1 : (a * c - n * b * d) * (a * c - n * b * d) =
      a * a * c * c - 2 * n * a * b * c * d + n * n * b * b * d * d := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have p1 : (a * c) * (a * c) = a * a * c * c := by
      rw [Int.mul_assoc a c (a * c), ← Int.mul_assoc c a c, Int.mul_comm c a,
          Int.mul_assoc a c c, ← Int.mul_assoc a a, ← Int.mul_assoc]
    have p2 : (a * c) * (n * b * d) = n * a * b * c * d := by
      rw [Int.mul_comm (a * c) (n * b * d)]
      calc (n * b * d) * (a * c)
          = n * b * (d * (a * c)) := Int.mul_assoc _ _ _
        _ = n * b * (a * (c * d)) := by rw [Int.mul_comm d (a * c), Int.mul_assoc a c d]
        _ = n * (b * (a * (c * d))) := Int.mul_assoc _ _ _
        _ = n * (a * (b * (c * d))) := by rw [← Int.mul_assoc b a, Int.mul_comm b a, Int.mul_assoc]
        _ = n * a * b * c * d := by simp only [Int.mul_assoc]
    have p3 : (n * b * d) * (a * c) = n * a * b * c * d := by
      rw [Int.mul_comm (n * b * d) (a * c), p2]
    have p4 : (n * b * d) * (n * b * d) = n * n * b * b * d * d := by
      calc (n * b * d) * (n * b * d)
          = n * b * (d * (n * b * d)) := Int.mul_assoc _ _ _
        _ = n * b * (n * b * (d * d)) := by rw [Int.mul_comm d (n * b * d), Int.mul_assoc (n * b) d d]
        _ = n * (b * (n * (b * (d * d)))) := by simp only [Int.mul_assoc]
        _ = n * (n * (b * (b * (d * d)))) := by
            rw [← Int.mul_assoc b n, Int.mul_comm b n, Int.mul_assoc]
        _ = n * n * b * b * d * d := by simp only [Int.mul_assoc]
    rw [p1, p2, p3, p4]
    have p5 : 2 * n * a * b * c * d = n * a * b * c * d + n * a * b * c * d := by
      have : 2 * n = n + n := by omega
      rw [this, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    rw [p5]; omega
  -- Even simpler: use Int.mul_add / Int.add_mul and `omega` after normalizing products!
  -- Actually let's check both sides directly by expanding to monomials in (a,b,c,d,t,n).
  let X := a * c - n * b * d
  let Y := a * d + b * c + t * b * d
  -- X^2 + t*X*Y + n*Y^2 - (a^2 + t*a*b + n*b^2)*(c^2 + t*c*d + n*d^2) = 0
  -- Notice:
  -- t*X*Y = t*(ac - nbd)*(ad + bc + tbd)
  --       = t*a^2*cd + t*ab*c^2 + t^2*ab*cd - t*n*ab*d^2 - t*n*b^2*cd - t^2*n*b^2*d^2
  -- n*Y^2 = n*(ad + bc + tbd)^2
  --       = n*a^2*d^2 + n*b^2*c^2 + t^2*n*b^2*d^2 + 2*n*abcd + 2*t*n*ab*d^2 + 2*t*n*b^2*cd
  -- Sum = a^2*c^2 + t*a^2*cd + n*a^2*d^2
  --     + t*ab*c^2 + t^2*ab*cd + t*n*ab*d^2
  --     + n*b^2*c^2 + t*n*b^2*cd + n^2*b^2*d^2
  --     = (a^2 + t*ab + n*b^2)*(c^2 + t*cd + n*d^2)
  have h2 : t * X * Y =
      t * (a * a * c * d) + t * (a * b * c * c) + t * t * (a * b * c * d)
      - t * n * (a * b * d * d) - t * n * (b * b * c * d) - t * t * n * (b * b * d * d) := by
    dsimp only [X, Y]
    rw [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have q1 : t * (a * c) * (a * d) = t * (a * a * c * d) := by
      calc t * (a * c) * (a * d)
          = t * ((a * c) * (a * d)) := Int.mul_assoc _ _ _
        _ = t * (a * (c * (a * d))) := by rw [Int.mul_assoc]
        _ = t * (a * (a * (c * d))) := by rw [← Int.mul_assoc c a d, Int.mul_comm c a, Int.mul_assoc]
        _ = t * (a * a * c * d) := by simp only [Int.mul_assoc]
    have q2 : t * (a * c) * (b * c) = t * (a * b * c * c) := by
      calc t * (a * c) * (b * c)
          = t * (a * (c * (b * c))) := by simp only [Int.mul_assoc]
        _ = t * (a * (b * (c * c))) := by rw [← Int.mul_assoc c b c, Int.mul_comm c b, Int.mul_assoc]
        _ = t * (a * b * c * c) := by simp only [Int.mul_assoc]
    have q3 : t * (a * c) * (t * b * d) = t * t * (a * b * c * d) := by
      calc t * (a * c) * (t * b * d)
          = t * (a * (c * (t * (b * d)))) := by simp only [Int.mul_assoc]
        _ = t * (t * (a * (b * (c * d)))) := by
            rw [← Int.mul_assoc c t, Int.mul_comm c t, Int.mul_assoc t c,
                ← Int.mul_assoc a t, Int.mul_comm a t, Int.mul_assoc t a,
                ← Int.mul_assoc c b d, Int.mul_comm c b, Int.mul_assoc b c d]
        _ = t * t * (a * b * c * d) := by simp only [Int.mul_assoc]
    have q4 : t * (n * b * d) * (a * d) = t * n * (a * b * d * d) := by
      calc t * (n * b * d) * (a * d)
          = t * n * (b * (d * (a * d))) := by simp only [Int.mul_assoc]
        _ = t * n * (a * (b * (d * d))) := by
            rw [← Int.mul_assoc d a d, Int.mul_comm d a, Int.mul_assoc a d d,
                ← Int.mul_assoc b a, Int.mul_comm b a, Int.mul_assoc a b]
        _ = t * n * (a * b * d * d) := by simp only [Int.mul_assoc]
    have q5 : t * (n * b * d) * (b * c) = t * n * (b * b * c * d) := by
      calc t * (n * b * d) * (b * c)
          = t * n * (b * (d * (b * c))) := by simp only [Int.mul_assoc]
        _ = t * n * (b * (b * (c * d))) := by
            rw [Int.mul_comm d (b * c), Int.mul_assoc b c d]
        _ = t * n * (b * b * c * d) := by simp only [Int.mul_assoc]
    have q6 : t * (n * b * d) * (t * b * d) = t * t * n * (b * b * d * d) := by
      calc t * (n * b * d) * (t * b * d)
          = t * (n * (b * (d * (t * (b * d))))) := by simp only [Int.mul_assoc]
        _ = t * (t * (n * (b * (b * (d * d))))) := by
            rw [← Int.mul_assoc d t, Int.mul_comm d t, Int.mul_assoc t d,
                ← Int.mul_assoc b t, Int.mul_comm b t, Int.mul_assoc t b,
                ← Int.mul_assoc n t, Int.mul_comm n t, Int.mul_assoc t n,
                ← Int.mul_assoc d b d, Int.mul_comm d b, Int.mul_assoc b d d]
        _ = t * t * n * (b * b * d * d) := by simp only [Int.mul_assoc]
    rw [q1, q2, q3, q4, q5, q6]; omega
  have h3 : n * Y * Y =
      n * (a * a * d * d) + n * (b * b * c * c) + t * t * n * (b * b * d * d)
      + 2 * n * a * b * c * d + 2 * (t * n * (a * b * d * d)) + 2 * (t * n * (b * b * c * d)) := by
    dsimp only [Y]
    rw [Int.mul_add n, Int.mul_add n, Int.add_mul, Int.add_mul,
        Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have r1 : n * (a * d) * (a * d) = n * (a * a * d * d) := by
      calc n * (a * d) * (a * d)
          = n * (a * (d * (a * d))) := by simp only [Int.mul_assoc]
        _ = n * (a * (a * (d * d))) := by rw [← Int.mul_assoc d a d, Int.mul_comm d a, Int.mul_assoc]
        _ = n * (a * a * d * d) := by simp only [Int.mul_assoc]
    have r2 : n * (a * d) * (b * c) = n * a * b * c * d := by
      calc n * (a * d) * (b * c)
          = n * a * (d * (b * c)) := by simp only [Int.mul_assoc]
        _ = n * a * (b * (c * d)) := by rw [Int.mul_comm d (b * c), Int.mul_assoc b c d]
        _ = n * a * b * c * d := by simp only [Int.mul_assoc]
    have r3 : n * (a * d) * (t * b * d) = t * n * (a * b * d * d) := by
      calc n * (a * d) * (t * b * d)
          = n * (a * (d * (t * (b * d)))) := by simp only [Int.mul_assoc]
        _ = t * (n * (a * (b * (d * d)))) := by
            rw [← Int.mul_assoc d t, Int.mul_comm d t, Int.mul_assoc t d,
                ← Int.mul_assoc a t, Int.mul_comm a t, Int.mul_assoc t a,
                ← Int.mul_assoc n t, Int.mul_comm n t, Int.mul_assoc t n,
                ← Int.mul_assoc d b d, Int.mul_comm d b, Int.mul_assoc b d d]
        _ = t * n * (a * b * d * d) := by simp only [Int.mul_assoc]
    have r4 : n * (b * c) * (a * d) = n * a * b * c * d := by
      rw [Int.mul_assoc n (b * c), Int.mul_comm (b * c) (a * d), ← Int.mul_assoc, r2]
    have r5 : n * (b * c) * (b * c) = n * (b * b * c * c) := by
      calc n * (b * c) * (b * c)
          = n * (b * (c * (b * c))) := by simp only [Int.mul_assoc]
        _ = n * (b * (b * (c * c))) := by rw [← Int.mul_assoc c b c, Int.mul_comm c b, Int.mul_assoc]
        _ = n * (b * b * c * c) := by simp only [Int.mul_assoc]
    have r6 : n * (b * c) * (t * b * d) = t * n * (b * b * c * d) := by
      calc n * (b * c) * (t * b * d)
          = n * (b * (c * (t * (b * d)))) := by simp only [Int.mul_assoc]
        _ = t * (n * (b * (b * (c * d)))) := by
            rw [← Int.mul_assoc c t, Int.mul_comm c t, Int.mul_assoc t c,
                ← Int.mul_assoc b t, Int.mul_comm b t, Int.mul_assoc t b,
                ← Int.mul_assoc n t, Int.mul_comm n t, Int.mul_assoc t n,
                ← Int.mul_assoc c b d, Int.mul_comm c b, Int.mul_assoc b c d]
        _ = t * n * (b * b * c * d) := by simp only [Int.mul_assoc]
    have r7 : n * (t * b * d) * (a * d) = t * n * (a * b * d * d) := by
      rw [Int.mul_assoc n (t * b * d), Int.mul_comm (t * b * d) (a * d), ← Int.mul_assoc, r3]
    have r8 : n * (t * b * d) * (b * c) = t * n * (b * b * c * d) := by
      rw [Int.mul_assoc n (t * b * d), Int.mul_comm (t * b * d) (b * c), ← Int.mul_assoc, r6]
    have r9 : n * (t * b * d) * (t * b * d) = t * t * n * (b * b * d * d) := by
      calc n * (t * b * d) * (t * b * d)
          = n * (t * (b * (d * (t * (b * d))))) := by simp only [Int.mul_assoc]
        _ = t * (t * (n * (b * (b * (d * d))))) := by
            rw [← Int.mul_assoc d t, Int.mul_comm d t, Int.mul_assoc t d,
                ← Int.mul_assoc b t, Int.mul_comm b t, Int.mul_assoc t b,
                ← Int.mul_assoc n t, Int.mul_comm n t, Int.mul_assoc t n,
                ← Int.mul_assoc n t, Int.mul_comm n t, Int.mul_assoc t n,
                ← Int.mul_assoc d b d, Int.mul_comm d b, Int.mul_assoc b d d]
        _ = t * t * n * (b * b * d * d) := by simp only [Int.mul_assoc]
    have r24 : 2 * n * a * b * c * d = n * a * b * c * d + n * a * b * c * d := by
      have : 2 * n = n + n := by omega
      rw [this, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    rw [r1, r2, r3, r4, r5, r6, r7, r8, r9, r24]; omega
  have hrhs : (a * a + t * a * b + n * b * b) * (c * c + t * c * d + n * d * d) =
      a * a * c * c + t * (a * a * c * d) + n * (a * a * d * d)
      + t * (a * b * c * c) + t * t * (a * b * c * d) + t * n * (a * b * d * d)
      + n * (b * b * c * c) + t * n * (b * b * c * d) + n * n * b * b * d * d := by
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have s1 : (a * a) * (c * c) = a * a * c * c := by simp only [Int.mul_assoc]
    have s2 : (a * a) * (t * c * d) = t * (a * a * c * d) := by
      rw [Int.mul_comm (a * a) (t * c * d)]; simp only [Int.mul_assoc]
      rw [← Int.mul_assoc c d, Int.mul_comm (c * d) (a * a)]; simp only [Int.mul_assoc]
    have s3 : (a * a) * (n * d * d) = n * (a * a * d * d) := by
      rw [Int.mul_comm (a * a) (n * d * d)]; simp only [Int.mul_assoc]
      rw [← Int.mul_assoc d d, Int.mul_comm (d * d) (a * a)]; simp only [Int.mul_assoc]
    have s4 : (t * a * b) * (c * c) = t * (a * b * c * c) := by simp only [Int.mul_assoc]
    have s5 : (t * a * b) * (t * c * d) = t * t * (a * b * c * d) := by
      calc (t * a * b) * (t * c * d)
          = t * (a * (b * (t * (c * d)))) := by simp only [Int.mul_assoc]
        _ = t * (t * (a * (b * (c * d)))) := by
            rw [← Int.mul_assoc b t, Int.mul_comm b t, Int.mul_assoc t b,
                ← Int.mul_assoc a t, Int.mul_comm a t, Int.mul_assoc t a]
        _ = t * t * (a * b * c * d) := by simp only [Int.mul_assoc]
    have s6 : (t * a * b) * (n * d * d) = t * n * (a * b * d * d) := by
      calc (t * a * b) * (n * d * d)
          = t * (a * (b * (n * (d * d)))) := by simp only [Int.mul_assoc]
        _ = t * (n * (a * (b * (d * d)))) := by
            rw [← Int.mul_assoc b n, Int.mul_comm b n, Int.mul_assoc n b,
                ← Int.mul_assoc a n, Int.mul_comm a n, Int.mul_assoc n a]
        _ = t * n * (a * b * d * d) := by simp only [Int.mul_assoc]
    have s7 : (n * b * b) * (c * c) = n * (b * b * c * c) := by simp only [Int.mul_assoc]
    have s8 : (n * b * b) * (t * c * d) = t * n * (b * b * c * d) := by
      calc (n * b * b) * (t * c * d)
          = n * (b * (b * (t * (c * d)))) := by simp only [Int.mul_assoc]
        _ = t * (n * (b * (b * (c * d)))) := by
            rw [← Int.mul_assoc b t, Int.mul_comm b t, Int.mul_assoc t b,
                ← Int.mul_assoc b t, Int.mul_comm b t, Int.mul_assoc t b,
                ← Int.mul_assoc n t, Int.mul_comm n t, Int.mul_assoc t n]
        _ = t * n * (b * b * c * d) := by simp only [Int.mul_assoc]
    have s9 : (n * b * b) * (n * d * d) = n * n * b * b * d * d := by
      calc (n * b * b) * (n * d * d)
          = n * (b * (b * (n * (d * d)))) := by simp only [Int.mul_assoc]
        _ = n * (n * (b * (b * (d * d)))) := by
            rw [← Int.mul_assoc b n, Int.mul_comm b n, Int.mul_assoc n b,
                ← Int.mul_assoc b n, Int.mul_comm b n, Int.mul_assoc n b]
        _ = n * n * b * b * d * d := by simp only [Int.mul_assoc]
    rw [s1, s2, s3, s4, s5, s6, s7, s8, s9]; omega
  rw [h1, h2, h3, hrhs]; omega

private lemma qMul_conj_eq_one (D : Int) (u : Int × Int) (hu : IsQuadUnit D u) :
    qMul D u (qConj D u) = (1, 0) := by
  unfold IsQuadUnit qNorm at hu
  unfold qMul qConj
  dsimp only
  ext
  · dsimp only
    rw [Int.mul_add, Int.mul_neg, Int.sub_eq_add_neg, Int.neg_neg,
        ← Int.mul_assoc u.1 (discTrace D) u.2, Int.mul_comm u.1 (discTrace D)]
    exact hu
  · dsimp only
    rw [Int.mul_neg, Int.mul_add, Int.mul_neg]
    have h1 : u.2 * (discTrace D * u.2) = discTrace D * u.2 * u.2 := by
      rw [← Int.mul_assoc, Int.mul_comm u.2 (discTrace D)]
    rw [Int.mul_comm u.2 u.1, h1]
    omega

private lemma sq_nonneg_int (z : Int) : 0 ≤ z * z := by
  rcases Int.le_total 0 z with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -z := by omega
    have : (-z) * (-z) = z * z := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← this]
    exact Int.mul_nonneg h' h'

private lemma sq_eq_one_iff (z : Int) : z * z = 1 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    by_cases h1 : z ≥ 2
    · have : z * z ≥ 4 := by
        have := Int.mul_le_mul h1 h1 (by omega) (by omega)
        omega
      omega
    · by_cases h2 : z ≤ -2
      · have h3 : -z ≥ 2 := by omega
        have : (-z) * (-z) ≥ 4 := by
          have := Int.mul_le_mul h3 h3 (by omega) (by omega)
          omega
        have : (-z) * (-z) = z * z := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
        omega
      · have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
        rcases this with rfl | rfl | rfl <;> omega
  · rintro (rfl | rfl) <;> rfl

private lemma sq_le_one_iff (z : Int) : z * z ≤ 1 ↔ z = -1 ∨ z = 0 ∨ z = 1 := by
  constructor
  · intro h
    by_cases h1 : z ≥ 2
    · have := Int.mul_le_mul h1 h1 (by omega) (by omega); omega
    · by_cases h2 : z ≤ -2
      · have h3 : -z ≥ 2 := by omega
        have := Int.mul_le_mul h3 h3 (by omega) (by omega)
        have : (-z) * (-z) = z * z := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
        omega
      · omega
  · rintro (rfl | rfl | rfl) <;> decide

private lemma units_lt_neg4 (D : Int) (hD : IsNegDisc D) (hlt : D < -4) (u : Int × Int) :
    IsQuadUnit D u ↔ (u = (1, 0) ∨ u = (-1, 0)) := by
  constructor
  · intro hu
    have h4 := four_mul_qNorm D hD u
    unfold IsQuadUnit at hu
    rw [hu] at h4
    have hsq1 := sq_nonneg_int (2 * u.1 + discTrace D * u.2)
    have hsq2 := sq_nonneg_int u.2
    have hy0 : u.2 = 0 := by
      by_cases hne : u.2 = 0
      · exact hne
      · exfalso
        have hge1 : 1 ≤ u.2 * u.2 := by
          rcases Int.le_total 0 u.2 with h | h
          · have h1 : 1 ≤ u.2 := by omega
            have := Int.mul_le_mul h1 h1 (by omega) (by omega); omega
          · have h' : 1 ≤ -u.2 := by omega
            have := Int.mul_le_mul h' h' (by omega) (by omega)
            have : (-u.2) * (-u.2) = u.2 * u.2 := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
            omega
        have h5 : 5 * 1 ≤ (-D) * (u.2 * u.2) := Int.mul_le_mul (by omega) hge1 (by omega) (by omega)
        omega
    rcases u with ⟨x, y⟩
    dsimp only at hy0 hu
    subst hy0
    unfold qNorm at hu
    dsimp only at hu
    have hx : x * x = 1 := by
      have : discTrace D * x * 0 = 0 := by omega
      have : discNorm D * 0 * 0 = 0 := by omega
      omega
    rcases (sq_eq_one_iff x).mp hx with rfl | rfl
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl) <;> unfold IsQuadUnit qNorm <;> simp

private lemma units_neg4 (u : Int × Int) :
    IsQuadUnit (-4) u ↔ (u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1)) := by
  constructor
  · intro hu
    rcases u with ⟨x, y⟩
    unfold IsQuadUnit qNorm discTrace discNorm at hu
    dsimp only at hu
    have hxy : x * x + y * y = 1 := by
      have : (-4 : Int) % 4 = 0 := rfl
      simp only [this, ↓reduceIte] at hu
      have h1 : 0 * x * y = 0 := by omega
      have h2 : (-(-4 : Int)) / 4 = 1 := rfl
      rw [h1, h2, Int.one_mul] at hu
      omega
    have hx := (sq_le_one_iff x).mp (by have := sq_nonneg_int y; omega)
    have hy := (sq_le_one_iff y).mp (by have := sq_nonneg_int x; omega)
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp at hxy ⊢
  · rintro (rfl | rfl | rfl | rfl) <;> rfl

private lemma units_neg3 (u : Int × Int) :
    IsQuadUnit (-3) u ↔
      (u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1) ∨ u = (-1, 1) ∨ u = (1, -1)) := by
  constructor
  · intro hu
    have h4 := four_mul_qNorm (-3) ⟨by omega, Or.inr rfl⟩ u
    unfold IsQuadUnit at hu
    rw [hu] at h4
    rcases u with ⟨x, y⟩
    dsimp only [discTrace] at h4
    have hmod : ¬ ((-3 : Int) % 4 = 0) := by decide
    simp only [hmod, ↓reduceIte, Int.one_mul] at h4
    have hy : y * y ≤ 1 := by
      have := sq_nonneg_int (2 * x + y)
      omega
    rcases (sq_le_one_iff y).mp hy with rfl | rfl | rfl
    · have : (2 * x + -1) * (2 * x + -1) = 1 := by omega
      rcases (sq_eq_one_iff (2 * x + -1)).mp this with h | h
      · have hx1 : x = 1 := by omega
        subst hx1; simp
      · have hx0 : x = 0 := by omega
        subst hx0; simp
    · have : (2 * x + 0) * (2 * x + 0) = 4 := by omega
      have : x * x = 1 := by
        have h1 : (2 * x + 0) * (2 * x + 0) = 4 * (x * x) := by
          rw [Int.add_zero]
          calc (2 * x) * (2 * x)
              = 2 * (x * (2 * x)) := Int.mul_assoc _ _ _
            _ = 2 * ((2 * x) * x) := by rw [Int.mul_comm x (2 * x)]
            _ = 2 * (2 * (x * x)) := by rw [Int.mul_assoc]
            _ = 4 * (x * x) := (Int.mul_assoc _ _ _).symm
        omega
      rcases (sq_eq_one_iff x).mp this with rfl | rfl <;> simp
    · have : (2 * x + 1) * (2 * x + 1) = 1 := by omega
      rcases (sq_eq_one_iff (2 * x + 1)).mp this with h | h
      · have hx0 : x = 0 := by omega
        subst hx0; simp
      · have hx1 : x = -1 := by omega
        subst hx1; simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

private lemma not_dvd_of_small {N : Nat} {a : Int} (hN : 3 ≤ N) (h1 : a = -2 ∨ a = -1 ∨ a = 1) :
    ¬ ((N : Int) ∣ a) := by
  rintro ⟨k, hk⟩
  rcases h1 with rfl | rfl | rfl
  · have : k ≤ -1 ∨ k = 0 ∨ k ≥ 1 := by omega
    rcases this with h | rfl | h
    · have := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ N by omega); omega
    · omega
    · have := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ N by omega); omega
  · have : k ≤ -1 ∨ k = 0 ∨ k ≥ 1 := by omega
    rcases this with h | rfl | h
    · have := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ N by omega); omega
    · omega
    · have := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ N by omega); omega
  · have : k ≤ -1 ∨ k = 0 ∨ k ≥ 1 := by omega
    rcases this with h | rfl | h
    · have := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ N by omega); omega
    · omega
    · have := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ N by omega); omega

private lemma serre_rigidity (D : Int) (hD : IsNegDisc D) (N : Nat) (hN : 3 ≤ N)
    (u : Int × Int) (hu : IsQuadUnit D u) (hcong : qCongrMod N u (1, 0)) : u = (1, 0) := by
  have hcases : D < -4 ∨ D = -4 ∨ D = -3 := by
    rcases hD with ⟨hneg, hmod | hmod⟩ <;> omega
  have hu_list : u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1) ∨ u = (-1, 1) ∨ u = (1, -1) := by
    rcases hcases with hlt | rfl | rfl
    · rcases (units_lt_neg4 D hD hlt u).mp hu with h | h <;> simp [h]
    · rcases (units_neg4 u).mp hu with h | h | h | h <;> simp [h]
    · exact (units_neg3 u).mp hu
  rcases hu_list with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exfalso; exact not_dvd_of_small hN (Or.inl rfl) hcong.1
  · exfalso; exact not_dvd_of_small hN (Or.inr (Or.inl rfl)) hcong.1
  · exfalso; exact not_dvd_of_small hN (Or.inr (Or.inl rfl)) hcong.1
  · exfalso; exact not_dvd_of_small hN (Or.inl rfl) hcong.1
  · exfalso; exact not_dvd_of_small hN (Or.inr (Or.inl rfl)) hcong.2

private lemma gamma1_rigidity (D : Int) (hD : IsNegDisc D) (N : Nat) (hN : 4 ≤ N)
    (u v : Int × Int) (hu : IsQuadUnit D u) (hne : u ≠ (1, 0))
    (hcong : qCongrMod N (qMul D u v) v) : ¬ HasExactOrderMod N v := by
  intro hex
  have hcases : D < -4 ∨ D = -4 ∨ D = -3 := by
    rcases hD with ⟨hneg, hmod | hmod⟩ <;> omega
  -- Helper: if N ∣ a and N ∣ b then N ∣ c*a + d*b
  have dvd_lin : ∀ (a b c d : Int), (N : Int) ∣ a → (N : Int) ∣ b → (N : Int) ∣ (c * a + d * b) := by
    rintro a b c d ⟨k1, rfl⟩ ⟨k2, rfl⟩
    refine ⟨c * k1 + d * k2, ?_⟩
    rw [Int.mul_add, ← Int.mul_assoc c, Int.mul_comm c (N : Int), Int.mul_assoc,
        ← Int.mul_assoc d, Int.mul_comm d (N : Int), Int.mul_assoc]
  rcases hcases with hlt | rfl | rfl
  · rcases (units_lt_neg4 D hD hlt u).mp hu with rfl | rfl
    · exact hne rfl
    · -- u = (-1, 0) -> qMul D (-1, 0) v = (-v.1, -v.2) -> N ∣ -2 v.1, N ∣ -2 v.2
      unfold qCongrMod qMul at hcong
      dsimp only at hcong
      have h1 : (N : Int) ∣ (2 * v.1 - 0) := by
        have := dvd_lin _ _ (-1) 0 hcong.1 hcong.2
        have heq : (-1) * (-1 * v.1 - discNorm D * 0 * v.2 - v.1) +
            0 * (-1 * v.2 + 0 * v.1 + discTrace D * 0 * v.2 - v.2) = 2 * v.1 - 0 := by omega
        rwa [heq] at this
      have h2 : (N : Int) ∣ (2 * v.2 - 0) := by
        have := dvd_lin _ _ 0 (-1) hcong.1 hcong.2
        have heq : 0 * (-1 * v.1 - discNorm D * 0 * v.2 - v.1) +
            (-1) * (-1 * v.2 + 0 * v.1 + discTrace D * 0 * v.2 - v.2) = 2 * v.2 - 0 := by omega
        rwa [heq] at this
      exact hex.2 2 (by omega) (by omega) ⟨h1, h2⟩
  · rcases (units_neg4 u).mp hu with rfl | rfl | rfl | rfl
    · exact hne rfl
    · unfold qCongrMod qMul discTrace discNorm at hcong
      have h4m : (-4 : Int) % 4 = 0 := rfl
      have h4d : (-(-4 : Int)) / 4 = 1 := rfl
      simp only [h4m, h4d, ↓reduceIte] at hcong
      have h1 : (N : Int) ∣ (2 * v.1 - 0) := by
        rcases hcong.1 with ⟨k, hk⟩; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
      have h2 : (N : Int) ∣ (2 * v.2 - 0) := by
        rcases hcong.2 with ⟨k, hk⟩; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
      exact hex.2 2 (by omega) (by omega) ⟨h1, h2⟩
    · -- D = -4, u = (0, 1): qMul = (-v.2, v.1), so N ∣ (-v.2 - v.1) and N ∣ (v.1 - v.2) -> N ∣ 2 v.1, N ∣ 2 v.2
      unfold qCongrMod qMul discTrace discNorm at hcong
      have h4m : (-4 : Int) % 4 = 0 := rfl
      have h4d : (-(-4 : Int)) / 4 = 1 := rfl
      simp only [h4m, h4d, ↓reduceIte] at hcong
      have h1 : (N : Int) ∣ (2 * v.1 - 0) := by
        rcases hcong.1 with ⟨k1, hk1⟩; rcases hcong.2 with ⟨k2, hk2⟩
        exact ⟨k2 - k1, by rw [Int.mul_sub]; omega⟩
      have h2 : (N : Int) ∣ (2 * v.2 - 0) := by
        rcases hcong.1 with ⟨k1, hk1⟩; rcases hcong.2 with ⟨k2, hk2⟩
        exact ⟨-(k1 + k2), by rw [Int.mul_neg, Int.mul_add]; omega⟩
      exact hex.2 2 (by omega) (by omega) ⟨h1, h2⟩
    · -- D = -4, u = (0, -1): qMul = (v.2, -v.1), so N ∣ (v.2 - v.1) and N ∣ (-v.1 - v.2)
      unfold qCongrMod qMul discTrace discNorm at hcong
      have h4m : (-4 : Int) % 4 = 0 := rfl
      have h4d : (-(-4 : Int)) / 4 = 1 := rfl
      simp only [h4m, h4d, ↓reduceIte] at hcong
      have h1 : (N : Int) ∣ (2 * v.1 - 0) := by
        rcases hcong.1 with ⟨k1, hk1⟩; rcases hcong.2 with ⟨k2, hk2⟩
        exact ⟨-(k1 + k2), by rw [Int.mul_neg, Int.mul_add]; omega⟩
      have h2 : (N : Int) ∣ (2 * v.2 - 0) := by
        rcases hcong.1 with ⟨k1, hk1⟩; rcases hcong.2 with ⟨k2, hk2⟩
        exact ⟨k1 - k2, by rw [Int.mul_sub]; omega⟩
      exact hex.2 2 (by omega) (by omega) ⟨h1, h2⟩
  · have h3m : ¬ ((-3 : Int) % 4 = 0) := by decide
    have h3d : (1 - (-3 : Int)) / 4 = 1 := rfl
    rcases (units_neg3 u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne rfl
    · unfold qCongrMod qMul discTrace discNorm at hcong
      simp only [h3m, h3d, ↓reduceIte] at hcong
      have h1 : (N : Int) ∣ (2 * v.1 - 0) := by
        rcases hcong.1 with ⟨k, hk⟩; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
      have h2 : (N : Int) ∣ (2 * v.2 - 0) := by
        rcases hcong.2 with ⟨k, hk⟩; exact ⟨-k, by rw [Int.mul_neg]; omega⟩
      exact hex.2 2 (by omega) (by omega) ⟨h1, h2⟩
    · -- D = -3, u = (0, 1): qMul = (-v.2, v.1 + v.2), diff = (-v.2 - v.1, v.1) -> N ∣ v.1, N ∣ v.2
      unfold qCongrMod qMul discTrace discNorm at hcong
      simp only [h3m, h3d, ↓reduceIte] at hcong
      have h1 : (N : Int) ∣ (1 * v.1 - 0) := by
        rcases hcong.2 with ⟨k2, hk2⟩; exact ⟨k2, by omega⟩
      have h2 : (N : Int) ∣ (1 * v.2 - 0) := by
        rcases hcong.1 with ⟨k1, hk1⟩; rcases hcong.2 with ⟨k2, hk2⟩
        exact ⟨-(k1 + k2), by rw [Int.mul_neg, Int.mul_add]; omega⟩
      exact hex.2 1 (by omega) (by omega) ⟨h1, h2⟩
    · -- D = -3, u = (0, -1): qMul = (v.2, -v.1 - v.2), diff = (v.2 - v.1, -v.1 - 2*v.2) -> N ∣ 3 v.1, N ∣ 3 v.2
      unfold qCongrMod qMul discTrace discNorm at hcong
      simp only [h3m, h3d, ↓reduceIte] at hcong
      have h1 : (N : Int) ∣ (3 * v.1 - 0) := by
        rcases hcong.1 with ⟨k1, hk1⟩; rcases hcong.2 with ⟨k2, hk2⟩
        exact ⟨-(2 * k1 + k2), by rw [Int.mul_neg, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (N : Int) 2, Int.mul_assoc]; omega⟩
      have h2 : (N : Int) ∣ (3 * v.2 - 0) := by
        rcases hcong.1 with ⟨k1, hk1⟩; rcases hcong.2 with ⟨k2, hk2⟩
        exact ⟨k1 - k2, by rw [Int.mul_sub]; omega⟩
      exact hex.2 3 (by omega) (by omega) ⟨h1, h2⟩
    · -- D = -3, u = (-1, 1): qMul = (-v.1 - v.2, v.1), diff = (-2 v.1 - v.2, v.1 - v.2) -> N ∣ 3 v.1, N ∣ 3 v.2
      unfold qCongrMod qMul discTrace discNorm at hcong
      simp only [h3m, h3d, ↓reduceIte] at hcong
      have h1 : (N : Int) ∣ (3 * v.1 - 0) := by
        rcases hcong.1 with ⟨k1, hk1⟩; rcases hcong.2 with ⟨k2, hk2⟩
        exact ⟨k2 - k1, by rw [Int.mul_sub]; omega⟩
      have h2 : (N : Int) ∣ (3 * v.2 - 0) := by
        rcases hcong.1 with ⟨k1, hk1⟩; rcases hcong.2 with ⟨k2, hk2⟩
        exact ⟨-(k1 + 2 * k2), by rw [Int.mul_neg, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (N : Int) 2, Int.mul_assoc]; omega⟩
      exact hex.2 3 (by omega) (by omega) ⟨h1, h2⟩
    · -- D = -3, u = (1, -1): qMul = (v.1 + v.2, -v.1), diff = (v.2, -v.1 - v.2) -> N ∣ v.1, N ∣ v.2
      unfold qCongrMod qMul discTrace discNorm at hcong
      simp only [h3m, h3d, ↓reduceIte] at hcong
      have h1 : (N : Int) ∣ (1 * v.1 - 0) := by
        rcases hcong.1 with ⟨k1, hk1⟩; rcases hcong.2 with ⟨k2, hk2⟩
        exact ⟨-(k1 + k2), by rw [Int.mul_neg, Int.mul_add]; omega⟩
      have h2 : (N : Int) ∣ (1 * v.2 - 0) := by
        rcases hcong.1 with ⟨k1, hk1⟩; exact ⟨k1, by omega⟩
      exact hex.2 1 (by omega) (by omega) ⟨h1, h2⟩

-- ============================================================================
-- Part 2: Universal Gauss Reduction Bound
-- ============================================================================

private lemma gauss_reduction_bound (D a b c : Int) (h : IsReducedForm D a b c) :
    3 * a * a ≤ -D := by
  rcases h with ⟨ha, hac, hb1, hb2, _, hdisc, _⟩
  have hbb : b * b ≤ a * a := by
    rcases Int.le_total 0 b with hb0 | hb0
    · exact Int.mul_le_mul hb2 hb2 hb0 (by omega)
    · have h1 : -b ≤ a := by omega
      have h2 : 0 ≤ -b := by omega
      have h3 := Int.mul_le_mul h1 h1 h2 (by omega)
      have h4 : (-b) * (-b) = b * b := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
  have h4ac : 4 * a * a ≤ 4 * a * c := by
    rw [Int.mul_assoc, Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hac (by omega)) (by omega)
  have h3aa : 3 * a * a + a * a = 4 * a * a := by
    rw [← Int.add_mul]
    have : 3 * a + a = 4 * a := by omega
    rw [this]
  omega

-- ============================================================================
-- Part 3: Explicit Universal CM Elliptic Curves over CommRingData
-- ============================================================================

private lemma cr_add_zero (R : CommRingData) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma cr_neg_add (R : CommRingData) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private lemma cr_mul_one (R : CommRingData) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private lemma cr_add_mul (R : CommRingData) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

private lemma cr_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.mul_add, R.zero_add, cr_add_zero]
  have h2 := congrArg (fun t => R.add t (R.neg (R.mul a R.zero))) h
  rw [R.add_assoc, R.add_neg, cr_add_zero, R.add_neg] at h2
  exact h2

private lemma cr_zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, cr_mul_zero]

private lemma cr_neg_unique (R : CommRingData) {a b : R.Carrier} (h : R.add a b = R.zero) :
    b = R.neg a := by
  calc b = R.add R.zero b := (R.zero_add b).symm
    _ = R.add (R.add (R.neg a) a) b := by rw [cr_neg_add]
    _ = R.add (R.neg a) (R.add a b) := R.add_assoc _ _ _
    _ = R.add (R.neg a) R.zero := by rw [h]
    _ = R.neg a := cr_add_zero R _

private lemma cr_neg_neg (R : CommRingData) (a : R.Carrier) : R.neg (R.neg a) = a :=
  (cr_neg_unique R (cr_neg_add R a)).symm

private lemma cr_mul_neg (R : CommRingData) (a b : R.Carrier) :
    R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply cr_neg_unique R
  rw [← R.mul_add, R.add_neg, cr_mul_zero]

private lemma cr_neg_mul (R : CommRingData) (a b : R.Carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, cr_mul_neg, R.mul_comm]

private lemma cr_neg_add_distrib (R : CommRingData) (a b : R.Carrier) :
    R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm; apply cr_neg_unique R
  rw [R.add_assoc, ← R.add_assoc b (R.neg a), R.add_comm b (R.neg a),
      R.add_assoc (R.neg a) b (R.neg b), R.add_neg, cr_add_zero, R.add_neg]

private lemma part3_E4 (R : CommRingData) (i : R.Carrier) (hi : R.mul i i = R.neg R.one) :
    let E4 : ShortWeierstrass R := ⟨R.neg R.one, R.zero⟩
    let phi : R.Carrier × R.Carrier → R.Carrier × R.Carrier := fun p => (R.neg p.1, R.mul i p.2)
    ∀ x y : R.Carrier, OnShortWeierstrass R E4 x y →
      OnShortWeierstrass R E4 (phi (x, y)).1 (phi (x, y)).2 ∧
      phi (phi (x, y)) = (x, R.neg y) := by
  intro E4 phi x y hon
  unfold OnShortWeierstrass at hon ⊢
  dsimp only [E4, phi] at hon ⊢
  constructor
  · -- (i*y)^2 = (-x)^3 + (-1)*(-x) + 0
    have hlhs : R.mul (R.mul i y) (R.mul i y) = R.neg (R.mul y y) := by
      calc R.mul (R.mul i y) (R.mul i y)
          = R.mul i (R.mul y (R.mul i y)) := R.mul_assoc _ _ _
        _ = R.mul i (R.mul i (R.mul y y)) := by rw [← R.mul_assoc y i y, R.mul_comm y i, R.mul_assoc]
        _ = R.mul (R.mul i i) (R.mul y y) := (R.mul_assoc _ _ _).symm
        _ = R.mul (R.neg R.one) (R.mul y y) := by rw [hi]
        _ = R.neg (R.mul y y) := by rw [cr_neg_mul, R.one_mul]
    rw [hlhs, hon, cr_add_zero, cr_add_zero, cr_neg_add_distrib]
    congr 1
    · rw [cr_neg_mul, cr_mul_neg, cr_neg_mul, cr_neg_neg, cr_mul_neg, cr_neg_mul]
    · rw [cr_mul_neg]
  · ext
    · exact cr_neg_neg R x
    · dsimp only
      rw [← R.mul_assoc, hi, cr_neg_mul, R.one_mul]

private lemma part3_E3 (R : CommRingData) (z : R.Carrier)
    (hz : R.add (R.add (R.mul z z) z) R.one = R.zero) :
    let E3 : ShortWeierstrass R := ⟨R.zero, R.one⟩
    let psi : R.Carrier × R.Carrier → R.Carrier × R.Carrier := fun p => (R.mul z p.1, p.2)
    (∀ x y : R.Carrier, OnShortWeierstrass R E3 x y →
      OnShortWeierstrass R E3 (psi (x, y)).1 (psi (x, y)).2 ∧
      psi (psi (psi (x, y))) = (x, y)) ∧
    (OnShortWeierstrass R E3 R.zero R.one ∧ psi (R.zero, R.one) = (R.zero, R.one)) := by
  have hz3 : R.mul (R.mul z z) z = R.one := by
    -- (z - 1) * (z^2 + z + 1) = z^3 - 1 = 0
    have hmul : R.mul (R.add z (R.neg R.one)) (R.add (R.add (R.mul z z) z) R.one) = R.zero := by
      rw [hz, cr_mul_zero]
    rw [cr_add_mul, R.mul_add, R.mul_add, R.mul_add, R.mul_add,
        cr_neg_mul, cr_neg_mul, cr_neg_mul, R.one_mul, R.one_mul, R.one_mul,
        cr_mul_one, R.mul_comm z (R.mul z z)] at hmul
    -- hmul : ((z^3 + z^2) + z) + ((-(z^2) + (-z)) + (-1)) = 0
    have hsimp : R.add (R.add (R.add (R.mul (R.mul z z) z) (R.mul z z)) z)
        (R.add (R.add (R.neg (R.mul z z)) (R.neg z)) (R.neg R.one)) =
        R.add (R.mul (R.mul z z) z) (R.neg R.one) := by
      rw [R.add_assoc (R.add (R.mul (R.mul z z) z) (R.mul z z)) z,
          ← R.add_assoc z (R.add (R.neg (R.mul z z)) (R.neg z)) (R.neg R.one),
          R.add_comm (R.neg (R.mul z z)) (R.neg z), ← R.add_assoc z (R.neg z),
          R.add_neg, R.zero_add,
          ← R.add_assoc (R.add (R.mul (R.mul z z) z) (R.mul z z)) (R.neg (R.mul z z)),
          R.add_assoc (R.mul (R.mul z z) z) (R.mul z z) (R.neg (R.mul z z)),
          R.add_neg, cr_add_zero]
    rw [hsimp] at hmul
    have h1 := cr_neg_unique R hmul
    exact (cr_neg_neg R _).symm.trans ((congrArg R.neg h1).symm.trans (cr_neg_neg R _))
  intro E3 psi
  constructor
  · intro x y hon
    unfold OnShortWeierstrass at hon ⊢
    dsimp only [E3, psi] at hon ⊢
    constructor
    · rw [hon, cr_zero_mul, cr_zero_mul, cr_add_zero, cr_add_zero]
      congr 1
      symm
      calc R.mul (R.mul (R.mul z x) (R.mul z x)) (R.mul z x)
          = R.mul (R.mul (R.mul z z) (R.mul x x)) (R.mul z x) := by
              congr 1
              calc R.mul (R.mul z x) (R.mul z x)
                  = R.mul z (R.mul x (R.mul z x)) := R.mul_assoc _ _ _
                _ = R.mul z (R.mul z (R.mul x x)) := by rw [← R.mul_assoc x z x, R.mul_comm x z, R.mul_assoc]
                _ = R.mul (R.mul z z) (R.mul x x) := (R.mul_assoc _ _ _).symm
        _ = R.mul (R.mul (R.mul z z) z) (R.mul (R.mul x x) x) := by
              calc R.mul (R.mul (R.mul z z) (R.mul x x)) (R.mul z x)
                  = R.mul (R.mul z z) (R.mul (R.mul x x) (R.mul z x)) := R.mul_assoc _ _ _
                _ = R.mul (R.mul z z) (R.mul z (R.mul (R.mul x x) x)) := by
                    rw [← R.mul_assoc (R.mul x x) z x, R.mul_comm (R.mul x x) z, R.mul_assoc z (R.mul x x) x]
                _ = R.mul (R.mul (R.mul z z) z) (R.mul (R.mul x x) x) := (R.mul_assoc _ _ _).symm
        _ = R.mul (R.mul x x) x := by rw [hz3, R.one_mul]
    · ext
      · dsimp only
        rw [← R.mul_assoc, ← R.mul_assoc, hz3, R.one_mul]
      · rfl
  · unfold OnShortWeierstrass
    dsimp only [E3, psi]
    constructor
    · rw [R.one_mul, cr_zero_mul, cr_zero_mul, cr_add_zero, R.zero_add]
    · ext
      · exact cr_mul_zero R z
      · rfl

-- ============================================================================
-- Part 4: Free Action Divisibility
-- ============================================================================

private lemma nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
    subst this
    exact hnd.1 hb

private lemma length_eq_add_filter_not_mem {β : Type} [DecidableEq β]
    (X orb : List β) (hX : X.Nodup) (horb : orb.Nodup) (hsub : ∀ y ∈ orb, y ∈ X) :
    X.length = orb.length + (X.filter (fun y => decide (y ∉ orb))).length := by
  induction X generalizing orb with
  | nil =>
    cases orb with
    | nil => rfl
    | cons a t => exact absurd (hsub a (List.mem_cons_self ..)) (by simp)
  | cons x t ih =>
    rw [List.nodup_cons] at hX
    by_cases hx : x ∈ orb
    · have hfilter : (x :: t).filter (fun y => decide (y ∉ orb)) =
          t.filter (fun y => decide (y ∉ orb.erase x)) := by
        simp only [List.filter_cons, decide_eq_true_eq, hx, not_true_eq_false, ↓reduceIte]
        apply List.filter_congr
        intro y hy
        have hne : y ≠ x := fun h => hX.1 (h ▸ hy)
        simp only [decide_eq_decide]
        constructor
        · intro h1 h2; exact h1 (List.mem_of_mem_erase h2)
        · intro h1 h2; exact h1 ((List.mem_erase_of_ne hne).mpr h2)
      rw [List.length_cons, hfilter]
      have hnd_er : (orb.erase x).Nodup := horb.erase x
      have hsub_er : ∀ y ∈ orb.erase x, y ∈ t := by
        intro y hy
        have hne : y ≠ x := fun h => by
          subst h
          exact (List.Nodup.not_mem_erase horb) hy
        rcases List.mem_cons.mp (hsub y (List.mem_of_mem_erase hy)) with rfl | ht
        · exact absurd rfl hne
        · exact ht
      have hlen_er : (orb.erase x).length + 1 = orb.length := by
        rw [List.length_erase_of_mem hx]
        have : 1 ≤ orb.length := List.length_pos_of_mem hx
        omega
      have rec_eq := ih (orb.erase x) hX.2 hnd_er hsub_er
      omega
    · have hfilter : (x :: t).filter (fun y => decide (y ∉ orb)) =
          x :: t.filter (fun y => decide (y ∉ orb)) := by
        simp [hx]
      rw [hfilter, List.length_cons, List.length_cons]
      have hsub_t : ∀ y ∈ orb, y ∈ t := by
        intro y hy
        rcases List.mem_cons.mp (hsub y hy) with rfl | ht
        · exact absurd hy hx
        · exact ht
      have rec_eq := ih orb hX.2 horb hsub_t
      omega

private lemma free_action_dvd {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : List α) (e : α) (mul : α → α → α) (inv : α → α)
    (hGnd : G.Nodup) (heG : e ∈ G)
    (hmulG : ∀ g ∈ G, ∀ h ∈ G, mul g h ∈ G)
    (hinvG : ∀ g ∈ G, inv g ∈ G)
    (hassoc : ∀ g ∈ G, ∀ h ∈ G, ∀ k ∈ G, mul (mul g h) k = mul g (mul h k))
    (he_mul : ∀ g ∈ G, mul e g = g)
    (hinv_mul : ∀ g ∈ G, mul (inv g) g = e) :
    ∀ (n : Nat) (X : List β) (act : α → β → β),
      X.length = n →
      X.Nodup →
      (∀ g ∈ G, ∀ x ∈ X, act g x ∈ X) →
      (∀ x ∈ X, act e x = x) →
      (∀ g ∈ G, ∀ h ∈ G, ∀ x ∈ X, act (mul g h) x = act g (act h x)) →
      (∀ g ∈ G, ∀ x ∈ X, act g x = x → g = e) →
      G.length ∣ X.length := by
  intro n
  refine Nat.strongRecOn (motive := fun n => ∀ (X : List β) (act : α → β → β),
      X.length = n →
      X.Nodup →
      (∀ g ∈ G, ∀ x ∈ X, act g x ∈ X) →
      (∀ x ∈ X, act e x = x) →
      (∀ g ∈ G, ∀ h ∈ G, ∀ x ∈ X, act (mul g h) x = act g (act h x)) →
      (∀ g ∈ G, ∀ x ∈ X, act g x = x → g = e) →
      G.length ∣ X.length) n ?_
  intro n ih X act hlen hXnd hclosed hact_e hact_mul hfree
  cases X with
  | nil => exact Nat.dvd_zero G.length
  | cons x0 t =>
    let orb := G.map (fun g => act g x0)
    have hx0 : x0 ∈ x0 :: t := List.mem_cons_self ..
    have horb_sub : ∀ y ∈ orb, y ∈ x0 :: t := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨g, hg, rfl⟩
      exact hclosed g hg x0 hx0
    have horb_nd : orb.Nodup := by
      apply nodup_map_of_inj hGnd
      intro g1 hg1 g2 hg2 heq
      have h1 : act (mul (inv g2) g1) x0 = x0 := by
        rw [hact_mul (inv g2) (hinvG g2 hg2) g1 hg1 x0 hx0, heq,
            ← hact_mul (inv g2) (hinvG g2 hg2) g2 hg2 x0 hx0,
            hinv_mul g2 hg2, hact_e x0 hx0]
      have h2 : mul (inv g2) g1 = e := hfree _ (hmulG _ (hinvG g2 hg2) g1 hg1) x0 hx0 h1
      have h3 : mul (inv (inv g2)) (mul (inv g2) g1) = mul (inv (inv g2)) e := congrArg (mul (inv (inv g2))) h2
      rw [← hassoc _ (hinvG _ (hinvG g2 hg2)) _ (hinvG g2 hg2) g1 hg1,
          hinv_mul _ (hinvG g2 hg2), he_mul g1 hg1] at h3
      have h4 : mul (inv (inv g2)) (mul (inv g2) g2) = mul (inv (inv g2)) e :=
        congrArg (mul (inv (inv g2))) (hinv_mul g2 hg2)
      rw [← hassoc _ (hinvG _ (hinvG g2 hg2)) _ (hinvG g2 hg2) g2 hg2,
          hinv_mul _ (hinvG g2 hg2), he_mul g2 hg2] at h4
      exact h3.trans h4.symm
    let rest := (x0 :: t).filter (fun y => decide (y ∉ orb))
    have hlen_split : (x0 :: t).length = orb.length + rest.length :=
      length_eq_add_filter_not_mem (x0 :: t) orb hXnd horb_nd horb_sub
    have horb_len : orb.length = G.length := List.length_map ..
    have hGpos : 0 < G.length := List.length_pos_of_mem heG
    have hrest_lt : rest.length < n := by omega
    have hrest_nd : rest.Nodup := hXnd.filter _
    have hrest_closed : ∀ g ∈ G, ∀ x ∈ rest, act g x ∈ rest := by
      intro g hg x hx
      rw [List.mem_filter] at hx ⊢
      refine ⟨hclosed g hg x hx.1, ?_⟩
      simp only [decide_eq_true_eq] at hx ⊢
      intro hmem
      rcases List.mem_map.mp hmem with ⟨h, hh, hact_eq⟩
      apply hx.2
      rw [List.mem_map]
      refine ⟨mul (inv g) h, hmulG _ (hinvG g hg) h hh, ?_⟩
      rw [hact_mul (inv g) (hinvG g hg) h hh x0 hx0, hact_eq,
          ← hact_mul (inv g) (hinvG g hg) g hg x hx.1, hinv_mul g hg, hact_e x hx.1]
    have hdvd_rest : G.length ∣ rest.length :=
      ih rest.length hrest_lt rest act rfl hrest_nd hrest_closed
        (fun x hx => hact_e x (List.mem_filter.mp hx).1)
        (fun g hg h hh x hx => hact_mul g hg h hh x (List.mem_filter.mp hx).1)
        (fun g hg x hx => hfree g hg x (List.mem_filter.mp hx).1)
    rw [hlen_split, horb_len]
    exact Nat.dvd_add (Nat.dvd_refl G.length) hdvd_rest

end OMA.P_mo_468894

-- ============================================================================
-- Main Solution
-- ============================================================================

open OMA.S_mo_468894 OMA.P_mo_468894 in
theorem OMA.solution : type_of% @OMA.S_mo_468894.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D hD
    refine ⟨qNorm_mul D, qMul_conj_eq_one D, units_lt_neg4 D hD, ?_, ?_,
            serre_rigidity D hD, ?_, gamma1_rigidity D hD⟩
    · intro h4; subst h4; exact units_neg4
    · intro h3; subst h3; exact units_neg3
    · refine ⟨(-1, 0), ?_, by decide, ?_⟩
      · unfold IsQuadUnit qNorm; simp
      · unfold qCongrMod; exact ⟨⟨-1, rfl⟩, ⟨0, rfl⟩⟩
  · -- Sharp Γ_1(3) non-rigidity witness at D = -3
    refine ⟨(-1, 1), (1, 1), show qNorm (-3) (-1, 1) = 1 from rfl, by decide, ?_, ?_⟩
    · unfold qCongrMod qMul discTrace discNorm
      exact ⟨⟨-1, by decide⟩, ⟨0, by decide⟩⟩
    · refine ⟨by omega, ?_⟩
      intro k hk1 hk3 hcong
      have : k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl
      · rcases hcong.1 with ⟨m, hm⟩; unfold qScale at hm; dsimp only at hm; omega
      · rcases hcong.1 with ⟨m, hm⟩; unfold qScale at hm; dsimp only at hm; omega
  · exact gauss_reduction_bound
  · decide
  · decide
  · exact part3_E4
  · exact part3_E3
  · intro α β _ _ G e mul inv X act hGnd heG hmulG hinvG hassoc he_mul hinv_mul hXnd hclosed hact_e hact_mul hfree
    exact free_action_dvd G e mul inv hGnd heG hmulG hinvG hassoc he_mul hinv_mul X.length X act rfl hXnd hclosed hact_e hact_mul hfree
  · decide
