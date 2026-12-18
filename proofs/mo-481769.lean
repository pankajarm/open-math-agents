import OMAStatements.S_mo_481769

open OMA.S_mo_481769

private lemma gpow_add (G : GroupData) (a : G.carrier) (m n : Nat) :
    gpow G a (m + n) = G.mul (gpow G a m) (gpow G a n) := by
  induction n with
  | zero => simp [gpow, G.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, gpow, ih, gpow, G.mul_assoc]

private lemma gpow_mul (G : GroupData) (a : G.carrier) (m n : Nat) :
    gpow G a (m * n) = gpow G (gpow G a m) n := by
  induction n with
  | zero => simp [gpow]
  | succ n ih =>
    rw [Nat.mul_succ, gpow_add, ih, gpow]

private lemma gpow_one (G : GroupData) (n : Nat) : gpow G G.one n = G.one := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gpow, ih, G.mul_one]

private lemma crt_exists (m1 m2 r1 r2 : Nat) (hm1 : m1 > 0) (hm2 : m2 > 0) (hcop : Coprime m1 m2) :
    ∃ x : Nat, x < m1 * m2 ∧ x % m1 = r1 % m1 ∧ x % m2 = r2 % m2 := by
  rcases hcop with ⟨u, v, huv⟩
  let M : Nat := m1 * m2
  have hM : 0 < M := Nat.mul_pos hm1 hm2
  let z : Int := (r2 : Int) * (m1 : Int) * u + (r1 : Int) * (m2 : Int) * v
  let x : Nat := (z % (M : Int)).toNat
  have hmod_nn : 0 ≤ z % (M : Int) := Int.emod_nonneg z (by omega)
  have hmod_lt : z % (M : Int) < (M : Int) := Int.emod_lt_of_pos z (by omega)
  have hx_cast : (x : Int) = z % (M : Int) := Int.toNat_of_nonneg hmod_nn
  have hx_lt : x < M := by omega
  have hdivM : (M : Int) ∣ ((x : Int) - z) := by
    refine ⟨-(z / (M : Int)), ?_⟩
    have hdm := Int.mul_ediv_add_emod z (M : Int)
    rw [hx_cast]
    have : (M : Int) * -(z / (M : Int)) = -((M : Int) * (z / (M : Int))) := Int.mul_neg _ _
    omega
  refine ⟨x, hx_lt, ?_, ?_⟩
  · -- x % m1 = r1 % m1
    rcases hdivM with ⟨q, hq⟩
    have hdiff : (x : Int) - (r1 : Int) = (m1 : Int) * ((m2 : Int) * q + ((r2 : Int) - (r1 : Int)) * u) := by
      have h1 : (r1 : Int) * (m2 : Int) * v = (r1 : Int) * (1 - (m1 : Int) * u) := by
        have : (m2 : Int) * v = 1 - (m1 : Int) * u := by omega
        rw [Int.mul_assoc, this]
      have hM_eq : (M : Int) = (m1 : Int) * (m2 : Int) := by
        change Int.ofNat (m1 * m2) = Int.ofNat m1 * Int.ofNat m2
        rfl
      rw [hM_eq] at hq
      have hxz : (x : Int) = (m1 : Int) * (m2 : Int) * q + z := by omega
      rw [hxz]
      dsimp only [z]
      rw [h1, Int.mul_sub, Int.mul_one, Int.mul_add, Int.mul_assoc, Int.sub_mul]
      have hcomm1 : (r2 : Int) * (m1 : Int) * u = (m1 : Int) * ((r2 : Int) * u) := by
        rw [Int.mul_comm (r2 : Int) (m1 : Int), Int.mul_assoc]
      have hcomm2 : (r1 : Int) * ((m1 : Int) * u) = (m1 : Int) * ((r1 : Int) * u) := by
        rw [← Int.mul_assoc, Int.mul_comm (r1 : Int) (m1 : Int), Int.mul_assoc]
      rw [hcomm1, hcomm2, Int.mul_sub]
      omega
    have hmod_eq : (x : Int) % (m1 : Int) = (r1 : Int) % (m1 : Int) := by
      have h : (x : Int) = (r1 : Int) + (m1 : Int) * ((m2 : Int) * q + ((r2 : Int) - (r1 : Int)) * u) := by omega
      rw [h, Int.add_mul_emod_self_left]
    have h1 : ((x % m1 : Nat) : Int) = (x : Int) % (m1 : Int) := rfl
    have h2 : ((r1 % m1 : Nat) : Int) = (r1 : Int) % (m1 : Int) := rfl
    omega
  · -- x % m2 = r2 % m2
    rcases hdivM with ⟨q, hq⟩
    have hdiff : (x : Int) - (r2 : Int) = (m2 : Int) * ((m1 : Int) * q + ((r1 : Int) - (r2 : Int)) * v) := by
      have h1 : (r2 : Int) * (m1 : Int) * u = (r2 : Int) * (1 - (m2 : Int) * v) := by
        have : (m1 : Int) * u = 1 - (m2 : Int) * v := by omega
        rw [Int.mul_assoc, this]
      have hM_eq : (M : Int) = (m1 : Int) * (m2 : Int) := by
        change Int.ofNat (m1 * m2) = Int.ofNat m1 * Int.ofNat m2
        rfl
      rw [hM_eq] at hq
      have hxz : (x : Int) = (m1 : Int) * (m2 : Int) * q + z := by omega
      rw [hxz]
      dsimp only [z]
      rw [h1, Int.mul_sub, Int.mul_one, Int.mul_add, Int.mul_assoc, Int.sub_mul]
      have hcomm0 : (m1 : Int) * ((m2 : Int) * q) = (m2 : Int) * ((m1 : Int) * q) :=
        Int.mul_left_comm _ _ _
      have hcomm1 : (r1 : Int) * (m2 : Int) * v = (m2 : Int) * ((r1 : Int) * v) := by
        rw [Int.mul_comm (r1 : Int) (m2 : Int), Int.mul_assoc]
      have hcomm2 : (r2 : Int) * ((m2 : Int) * v) = (m2 : Int) * ((r2 : Int) * v) := by
        rw [← Int.mul_assoc, Int.mul_comm (r2 : Int) (m2 : Int), Int.mul_assoc]
      rw [hcomm0, hcomm1, hcomm2, Int.mul_sub]
      omega
    have hmod_eq : (x : Int) % (m2 : Int) = (r2 : Int) % (m2 : Int) := by
      have h : (x : Int) = (r2 : Int) + (m2 : Int) * ((m1 : Int) * q + ((r1 : Int) - (r2 : Int)) * v) := by omega
      rw [h, Int.add_mul_emod_self_left]
    have h1 : ((x % m2 : Nat) : Int) = (x : Int) % (m2 : Int) := rfl
    have h2 : ((r2 % m2 : Nat) : Int) = (r2 : Int) % (m2 : Int) := rfl
    omega

private lemma crt_unique (m1 m2 : Nat) (hm1 : m1 > 0) (hm2 : m2 > 0) (hcop : Coprime m1 m2)
    (x y : Nat) (hx : x < m1 * m2) (hy : y < m1 * m2)
    (h1 : x % m1 = y % m1) (h2 : x % m2 = y % m2) : x = y := by
  rcases hcop with ⟨u, v, huv⟩
  have hd1 : ∃ a : Int, (x : Int) - (y : Int) = (m1 : Int) * a := by
    refine ⟨(x / m1 : Nat) - (y / m1 : Nat), ?_⟩
    have hx1 := Nat.div_add_mod x m1
    have hy1 := Nat.div_add_mod y m1
    rw [Int.mul_sub]
    have hx1' : (m1 : Int) * ((x / m1 : Nat) : Int) + ((x % m1 : Nat) : Int) = (x : Int) := by omega
    have hy1' : (m1 : Int) * ((y / m1 : Nat) : Int) + ((y % m1 : Nat) : Int) = (y : Int) := by omega
    omega
  have hd2 : ∃ b : Int, (x : Int) - (y : Int) = (m2 : Int) * b := by
    refine ⟨(x / m2 : Nat) - (y / m2 : Nat), ?_⟩
    have hx2 := Nat.div_add_mod x m2
    have hy2 := Nat.div_add_mod y m2
    rw [Int.mul_sub]
    have hx2' : (m2 : Int) * ((x / m2 : Nat) : Int) + ((x % m2 : Nat) : Int) = (x : Int) := by omega
    have hy2' : (m2 : Int) * ((y / m2 : Nat) : Int) + ((y % m2 : Nat) : Int) = (y : Int) := by omega
    omega
  rcases hd1 with ⟨a, ha⟩
  rcases hd2 with ⟨b, hb⟩
  have hmul : (x : Int) - (y : Int) = ((m1 * m2 : Nat) : Int) * (b * u + a * v) := by
    have hM : ((m1 * m2 : Nat) : Int) = (m1 : Int) * (m2 : Int) := rfl
    rw [hM, Int.mul_add]
    have h1' : (m1 : Int) * (m2 : Int) * (b * u) = ((x : Int) - (y : Int)) * ((m1 : Int) * u) := by
      rw [hb]
      calc (m1 : Int) * (m2 : Int) * (b * u)
          = (m2 : Int) * b * ((m1 : Int) * u) := by
            rw [Int.mul_comm (m1 : Int) (m2 : Int), Int.mul_assoc, Int.mul_left_comm (m1 : Int) b u,
              ← Int.mul_assoc]
        _ = (m2 : Int) * b * ((m1 : Int) * u) := rfl
    have h2' : (m1 : Int) * (m2 : Int) * (a * v) = ((x : Int) - (y : Int)) * ((m2 : Int) * v) := by
      rw [ha]
      calc (m1 : Int) * (m2 : Int) * (a * v)
          = (m1 : Int) * a * ((m2 : Int) * v) := by
            rw [Int.mul_assoc, Int.mul_left_comm (m2 : Int) a v, ← Int.mul_assoc]
        _ = (m1 : Int) * a * ((m2 : Int) * v) := rfl
    rw [h1', h2', ← Int.mul_add, huv, Int.mul_one]
  let q : Int := b * u + a * v
  change (x : Int) - (y : Int) = ((m1 * m2 : Nat) : Int) * q at hmul
  have hM_pos : (0 : Int) < ((m1 * m2 : Nat) : Int) := by
    have := Nat.mul_pos hm1 hm2
    omega
  have hq0 : q = 0 := by
    by_cases hpos : 1 ≤ q
    · have : ((m1 * m2 : Nat) : Int) * 1 ≤ ((m1 * m2 : Nat) : Int) * q :=
        Int.mul_le_mul_of_nonneg_left hpos (by omega)
      omega
    · by_cases hneg : q ≤ -1
      · have : ((m1 * m2 : Nat) : Int) * q ≤ ((m1 * m2 : Nat) : Int) * (-1) :=
          Int.mul_le_mul_of_nonneg_left hneg (by omega)
        have hmn : ((m1 * m2 : Nat) : Int) * (-1) = -((m1 * m2 : Nat) : Int) := by
          rw [Int.mul_neg, Int.mul_one]
        omega
      · omega
  rw [hq0, Int.mul_zero] at hmul
  omega

theorem OMA.solution : type_of% @OMA.S_mo_481769.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: CRT existence & uniqueness
    intro m1 m2 r1 r2 hm1 hm2 hcop
    exact ⟨crt_exists m1 m2 r1 r2 hm1 hm2 hcop, crt_unique m1 m2 hm1 hm2 hcop⟩
  · -- Part 2: Pohlig-Hellman reduction
    intro G g h m1 m2 x0 hm1 hm2 hcop hord hx0 hh
    have hpow_proj : ∀ (k : Nat),
        gpow G (gpow G g m2) (k % m1) = gpow G (gpow G g k) m2 ∧
        gpow G (gpow G g m1) (k % m2) = gpow G (gpow G g k) m1 := by
      intro k
      constructor
      · rw [← gpow_mul, ← gpow_mul, Nat.mul_comm k m2]
        have hdiv : m2 * k = (m1 * m2) * (k / m1) + m2 * (k % m1) := by
          have hk := Nat.div_add_mod k m1
          calc m2 * k = m2 * (m1 * (k / m1) + k % m1) := by rw [hk]
            _ = m2 * (m1 * (k / m1)) + m2 * (k % m1) := Nat.mul_add _ _ _
            _ = (m1 * m2) * (k / m1) + m2 * (k % m1) := by
              rw [← Nat.mul_assoc, Nat.mul_comm m2 m1]
        rw [hdiv, gpow_add, gpow_mul G g (m1 * m2), hord.2.1, gpow_one, G.one_mul]
      · rw [← gpow_mul, ← gpow_mul, Nat.mul_comm k m1]
        have hdiv : m1 * k = (m1 * m2) * (k / m2) + m1 * (k % m2) := by
          have hk := Nat.div_add_mod k m2
          calc m1 * k = m1 * (m2 * (k / m2) + k % m2) := by rw [hk]
            _ = m1 * (m2 * (k / m2)) + m1 * (k % m2) := Nat.mul_add _ _ _
            _ = (m1 * m2) * (k / m2) + m1 * (k % m2) := by rw [← Nat.mul_assoc]
        rw [hdiv, gpow_add, gpow_mul G g (m1 * m2), hord.2.1, gpow_one, G.one_mul]
    rw [hh]
    refine ⟨hpow_proj x0, ?_⟩
    intro y hy hy1 hy2
    have h1 : gpow G g (m2 * (y % m1)) = gpow G g (m2 * (x0 % m1)) := by
      rw [gpow_mul, hy1, ← (hpow_proj x0).1, ← gpow_mul]
    have h2 : gpow G g (m1 * (y % m2)) = gpow G g (m1 * (x0 % m2)) := by
      rw [gpow_mul, hy2, ← (hpow_proj x0).2, ← gpow_mul]
    have hlt_y1 : m2 * (y % m1) < m1 * m2 := by
      rw [Nat.mul_comm m1 m2]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt y hm1) hm2
    have hlt_x1 : m2 * (x0 % m1) < m1 * m2 := by
      rw [Nat.mul_comm m1 m2]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt x0 hm1) hm2
    have hlt_y2 : m1 * (y % m2) < m1 * m2 := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt y hm2) hm1
    have hlt_x2 : m1 * (x0 % m2) < m1 * m2 := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt x0 hm2) hm1
    have hmod1 : y % m1 = x0 % m1 :=
      Nat.eq_of_mul_eq_mul_left hm2 (hord.2.2 _ _ hlt_y1 hlt_x1 h1)
    have hmod2 : y % m2 = x0 % m2 :=
      Nat.eq_of_mul_eq_mul_left hm1 (hord.2.2 _ _ hlt_y2 hlt_x2 h2)
    exact crt_unique m1 m2 hm1 hm2 hcop y x0 hy hx0 hmod1 hmod2
  · -- Part 3: Cheon subgroup projection
    intro H ζ d m hd hm hord
    refine ⟨?_, ?_, ?_⟩
    · intro k
      constructor
      · rw [← gpow_mul, ← gpow_mul, Nat.mul_comm]
      · rw [← gpow_mul, ← gpow_mul, Nat.mul_comm k (d * m), gpow_mul, hord.2.1, gpow_one]
    · intro k1 k2 heq
      have hred : ∀ k : Nat, gpow H (gpow H ζ d) k = gpow H ζ (d * (k % m)) := by
        intro k
        rw [← gpow_mul]
        have hdiv : d * k = (d * m) * (k / m) + d * (k % m) := by
          have hk := Nat.div_add_mod k m
          calc d * k = d * (m * (k / m) + k % m) := by rw [hk]
            _ = d * (m * (k / m)) + d * (k % m) := Nat.mul_add _ _ _
            _ = (d * m) * (k / m) + d * (k % m) := by rw [← Nat.mul_assoc]
        rw [hdiv, gpow_add, gpow_mul, hord.2.1, gpow_one, H.one_mul]
      rw [hred k1, hred k2] at heq
      have hlt1 : d * (k1 % m) < d * m := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt k1 hm) hd
      have hlt2 : d * (k2 % m) < d * m := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt k2 hm) hd
      exact Nat.eq_of_mul_eq_mul_left hd (hord.2.2 _ _ hlt1 hlt2 heq)
    · intro k
      refine ⟨(k % (d * m)) / m, ?_, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm m d]; exact Nat.mod_lt k (Nat.mul_pos hd hm))
      · have h1 := Nat.div_add_mod (k % (d * m)) m
        have hmod : (k % (d * m)) % m = k % m := Nat.mod_mod_of_dvd k (Nat.dvd_mul_left m d)
        rw [hmod, Nat.mul_comm m] at h1
        omega
  · -- Part 4: Norm-1 torus (p + 1) projection
    intro F α p d m _ hpm hord
    constructor
    · rw [← gpow_mul, hord]
    · rw [← gpow_mul, ← hpm, ← gpow_mul, hord]
