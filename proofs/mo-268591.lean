import OMAStatements.S_mo_268591

open OMA.S_mo_268591

private lemma nat_bezout :
    ∀ b a : Nat, ∃ x y : Int, (Nat.gcd a b : Int) = (a : Int) * x + (b : Int) * y := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a
    by_cases hb : b = 0
    · subst hb
      refine ⟨1, 0, ?_⟩
      simp
    · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      rcases ih (a % b) hlt b with ⟨x, y, hxy⟩
      have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      refine ⟨y, x - ((a / b : Nat) : Int) * y, ?_⟩
      have hdiv : ((a % b : Nat) : Int) = (a : Int) - (b : Int) * ((a / b : Nat) : Int) := by
        have h := Nat.div_add_mod a b
        have h' : (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) = (a : Int) := by
          exact_mod_cast h
        omega
      rw [hgcd, hxy, hdiv]
      rw [Int.sub_mul, Int.mul_sub]
      have h1 : (b : Int) * (((a / b : Nat) : Int) * y) = (b : Int) * ((a / b : Nat) : Int) * y :=
        (Int.mul_assoc ..).symm
      rw [h1]
      omega

private lemma prime_dvd_mul {p : Nat} (hp : IsPrimeNat p) {a b : Int}
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  by_cases ha : (p : Int) ∣ a
  · exact Or.inl ha
  · right
    have hgcd_dvd : Nat.gcd p a.natAbs ∣ p := Nat.gcd_dvd_left p a.natAbs
    have hgcd_eq : Nat.gcd p a.natAbs = 1 := by
      rcases hp.2 _ hgcd_dvd with h1 | hp'
      · exact h1
      · exfalso
        apply ha
        have hdvd_nat : p ∣ a.natAbs := hp' ▸ Nat.gcd_dvd_right p a.natAbs
        exact Int.ofNat_dvd_left.mpr hdvd_nat
    rcases nat_bezout a.natAbs p with ⟨x, y, hxy⟩
    rw [hgcd_eq] at hxy
    have hbez : ∃ u v : Int, (1 : Int) = (p : Int) * u + a * v := by
      by_cases ha0 : 0 ≤ a
      · have : (a.natAbs : Int) = a := Int.natAbs_of_nonneg ha0
        rw [this] at hxy
        exact ⟨x, y, hxy⟩
      · have : (a.natAbs : Int) = -a := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [this] at hxy
        refine ⟨x, -y, ?_⟩
        rw [Int.mul_neg, ← Int.neg_mul]
        exact hxy
    rcases hbez with ⟨u, v, huv⟩
    rcases h with ⟨k, hk⟩
    refine ⟨b * u + k * v, ?_⟩
    calc
      b = 1 * b := (Int.one_mul b).symm
      _ = ((p : Int) * u + a * v) * b := by rw [huv]
      _ = (p : Int) * u * b + a * v * b := Int.add_mul ..
      _ = (p : Int) * (b * u) + (a * b) * v := by congr 1 <;> ac_rfl
      _ = (p : Int) * (b * u) + ((p : Int) * k) * v := by rw [hk]
      _ = (p : Int) * (b * u) + (p : Int) * (k * v) := by rw [Int.mul_assoc]
      _ = (p : Int) * (b * u + k * v) := (Int.mul_add ..).symm

private lemma prime_not_dvd_27 {l : Nat} (hl : IsPrimeNat l) (hl5 : 5 ≤ l) :
    ¬ ((l : Int) ∣ 27) := by
  intro h
  rcases prime_dvd_mul hl (show (l : Int) ∣ 3 * 9 from h) with h3 | h9
  · have : l ≤ 3 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h3)
    omega
  · rcases prime_dvd_mul hl (show (l : Int) ∣ 3 * 3 from h9) with h3 | h3
    · have : l ≤ 3 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h3)
      omega
    · have : l ≤ 3 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h3)
      omega

private lemma prime_pow_dvd_of_coprime {l : Nat} (hl : IsPrimeNat l) {c x : Int}
    (hc : ¬ ((l : Int) ∣ c)) :
    ∀ v : Nat, (l : Int) ^ v ∣ c * x → (l : Int) ^ v ∣ x := by
  intro v
  induction v generalizing x with
  | zero =>
    intro _
    exact Int.one_dvd x
  | succ v ih =>
    intro h
    have hdvd1 : (l : Int) ∣ c * x := by
      rcases h with ⟨k, hk⟩
      refine ⟨(l : Int) ^ v * k, ?_⟩
      rw [hk, Int.pow_succ]
      ac_rfl
    rcases prime_dvd_mul hl hdvd1 with hlc | hlx
    · exact absurd hlc hc
    · rcases hlx with ⟨x', rfl⟩
      have h' : (l : Int) ^ v ∣ c * x' := by
        rcases h with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hl0 : (l : Int) ≠ 0 := by have := hl.1; omega
        have : (l : Int) * (c * x') = (l : Int) * ((l : Int) ^ v * k) := by
          calc
            (l : Int) * (c * x') = c * ((l : Int) * x') := by ac_rfl
            _ = (l : Int) ^ (v + 1) * k := hk
            _ = (l : Int) * ((l : Int) ^ v * k) := by rw [Int.pow_succ]; ac_rfl
        exact Int.eq_of_mul_eq_mul_left hl0 this
      rcases ih h' with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      calc
        (l : Int) * x' = (l : Int) * ((l : Int) ^ v * m) := by rw [hm]
        _ = (l : Int) ^ (v + 1) * m := by rw [Int.pow_succ]; ac_rfl

private lemma prime_dvd_cube {l : Nat} (hl : IsPrimeNat l) {x : Int}
    (h : (l : Int) ∣ x * x * x) : (l : Int) ∣ x := by
  rcases prime_dvd_mul hl h with h2 | hx
  · rcases prime_dvd_mul hl h2 with hx | hx <;> exact hx
  · exact hx

private lemma prime_dvd_sq {l : Nat} (hl : IsPrimeNat l) {x : Int}
    (h : (l : Int) ∣ x * x) : (l : Int) ∣ x := by
  rcases prime_dvd_mul hl h with hx | hx <;> exact hx

private lemma prime_pow_cube_upgrade {l : Nat} (hl : IsPrimeNat l) :
    ∀ v : Nat, ∀ x : Int, ¬ (3 ∣ v) → (l : Int) ^ v ∣ x * x * x → (l : Int) ^ (v + 1) ∣ x * x * x := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro x h3 h
    match v with
    | 0 => exact absurd (Nat.dvd_zero 3) h3
    | 1 =>
      have hlx : (l : Int) ∣ x := prime_dvd_cube hl (by simpa [Int.pow_succ, Int.pow_zero] using h)
      rcases hlx with ⟨x', rfl⟩
      refine ⟨(l : Int) * (x' * x' * x'), ?_⟩
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      ac_rfl
    | 2 =>
      have h1 : (l : Int) ∣ x * x * x := by
        rcases h with ⟨k, hk⟩
        refine ⟨(l : Int) * k, ?_⟩
        rw [hk]
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
        ac_rfl
      rcases prime_dvd_cube hl h1 with ⟨x', rfl⟩
      refine ⟨x' * x' * x', ?_⟩
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      ac_rfl
    | v + 3 =>
      have h1 : (l : Int) ∣ x * x * x := by
        rcases h with ⟨k, hk⟩
        refine ⟨(l : Int) ^ (v + 2) * k, ?_⟩
        rw [hk, Int.pow_succ]
        ac_rfl
      rcases prime_dvd_cube hl h1 with ⟨x', rfl⟩
      have hl0 : (l : Int) ≠ 0 := by have := hl.1; omega
      have hsub : (l : Int) ^ v ∣ x' * x' * x' := by
        rcases h with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have h3ne : (l : Int) ^ 3 ≠ 0 := by
          intro hz
          have : (l : Int) * (l : Int) * (l : Int) = 0 := by
            simpa [Int.pow_succ, Int.pow_zero, Int.one_mul] using hz
          rcases Int.mul_eq_zero.mp this with h0 | h0
          · rcases Int.mul_eq_zero.mp h0 with h0' | h0' <;> exact hl0 h0'
          · exact hl0 h0
        have heq : (l : Int) ^ 3 * (x' * x' * x') = (l : Int) ^ 3 * ((l : Int) ^ v * k) := by
          calc
            (l : Int) ^ 3 * (x' * x' * x') = ((l : Int) * x') * ((l : Int) * x') * ((l : Int) * x') := by
              simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
            _ = (l : Int) ^ (v + 3) * k := hk
            _ = (l : Int) ^ 3 * ((l : Int) ^ v * k) := by
              rw [Int.pow_add]; ac_rfl
        exact Int.eq_of_mul_eq_mul_left h3ne heq
      have h3' : ¬ (3 ∣ v) := by
        intro hv
        apply h3
        rcases hv with ⟨m, rfl⟩
        exact ⟨m + 1, by omega⟩
      rcases ih v (by omega) x' h3' hsub with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      calc
        ((l : Int) * x') * ((l : Int) * x') * ((l : Int) * x')
            = (l : Int) ^ 3 * (x' * x' * x') := by
              simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
        _ = (l : Int) ^ 3 * ((l : Int) ^ (v + 1) * m) := by rw [hm]
        _ = ((l : Int) ^ 3 * (l : Int) ^ (v + 1)) * m := (Int.mul_assoc ..).symm
        _ = (l : Int) ^ (3 + (v + 1)) * m := by rw [← Int.pow_add]
        _ = (l : Int) ^ (v + 3 + 1) * m := by
          have : 3 + (v + 1) = v + 3 + 1 := by omega
          rw [this]

private lemma prime_pow_sq_upgrade {l : Nat} (hl : IsPrimeNat l) :
    ∀ v : Nat, ∀ y : Int, ¬ (2 ∣ v) → (l : Int) ^ v ∣ y * y → (l : Int) ^ (v + 1) ∣ y * y := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro y h2 h
    match v with
    | 0 => exact absurd (Nat.dvd_zero 2) h2
    | 1 =>
      have hly : (l : Int) ∣ y := prime_dvd_sq hl (by simpa [Int.pow_succ, Int.pow_zero] using h)
      rcases hly with ⟨y', rfl⟩
      refine ⟨y' * y', ?_⟩
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      ac_rfl
    | v + 2 =>
      have h1 : (l : Int) ∣ y * y := by
        rcases h with ⟨k, hk⟩
        refine ⟨(l : Int) ^ (v + 1) * k, ?_⟩
        rw [hk, Int.pow_succ]
        ac_rfl
      rcases prime_dvd_sq hl h1 with ⟨y', rfl⟩
      have hl0 : (l : Int) ≠ 0 := by have := hl.1; omega
      have hsub : (l : Int) ^ v ∣ y' * y' := by
        rcases h with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have h2ne : (l : Int) ^ 2 ≠ 0 := by
          intro hz
          have : (l : Int) * (l : Int) = 0 := by
            simpa [Int.pow_succ, Int.pow_zero, Int.one_mul] using hz
          rcases Int.mul_eq_zero.mp this with h0 | h0 <;> exact hl0 h0
        have heq : (l : Int) ^ 2 * (y' * y') = (l : Int) ^ 2 * ((l : Int) ^ v * k) := by
          calc
            (l : Int) ^ 2 * (y' * y') = ((l : Int) * y') * ((l : Int) * y') := by
              simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
            _ = (l : Int) ^ (v + 2) * k := hk
            _ = (l : Int) ^ 2 * ((l : Int) ^ v * k) := by
              rw [Int.pow_add]; ac_rfl
        exact Int.eq_of_mul_eq_mul_left h2ne heq
      have h2' : ¬ (2 ∣ v) := by
        intro hv
        apply h2
        rcases hv with ⟨m, rfl⟩
        exact ⟨m + 1, by omega⟩
      rcases ih v (by omega) y' h2' hsub with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      calc
        ((l : Int) * y') * ((l : Int) * y')
            = (l : Int) ^ 2 * (y' * y') := by
              simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]; ac_rfl
        _ = (l : Int) ^ 2 * ((l : Int) ^ (v + 1) * m) := by rw [hm]
        _ = ((l : Int) ^ 2 * (l : Int) ^ (v + 1)) * m := (Int.mul_assoc ..).symm
        _ = (l : Int) ^ (2 + (v + 1)) * m := by rw [← Int.pow_add]
        _ = (l : Int) ^ (v + 2 + 1) * m := by
          have : 2 + (v + 1) = v + 2 + 1 := by omega
          rw [this]

private lemma mat2Mul_mod (p : Nat) (a b c d e f g h : Int) :
    mat2Mul p (mat2Mod p (a, b, c, d)) (mat2Mod p (e, f, g, h)) =
      mat2Mod p (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h) := by
  unfold mat2Mul mat2Mod
  simp only [Int.add_emod, Int.mul_emod, Int.emod_emod]

private lemma mat2Det_mod (p : Nat) (a b c d : Int) :
    mat2Det p (mat2Mod p (a, b, c, d)) = (a * d - b * c) % (p : Int) := by
  unfold mat2Det mat2Mod
  simp only [Int.sub_emod, Int.mul_emod, Int.emod_emod]

private lemma one_emod_of_ge_two {p : Nat} (hp : 2 ≤ p) : (1 : Int) % (p : Int) = 1 :=
  Int.emod_eq_of_lt (by omega) (by omega)

private lemma neg_one_emod_ne_one {p : Nat} (hp : 3 ≤ p) :
    (-1 : Int) % (p : Int) ≠ (1 : Int) % (p : Int) := by
  rw [one_emod_of_ge_two (by omega)]
  have h : (-1 : Int) % (p : Int) = (p : Int) - 1 := by
    have h1 : ((-1 : Int) + (p : Int)) % (p : Int) = (-1 : Int) % (p : Int) := by
      rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
    rw [← h1]
    have h2 : (-1 : Int) + (p : Int) = (p : Int) - 1 := by omega
    rw [h2]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [h]
  omega

private lemma zero_emod_ne_one {p : Nat} (hp : 2 ≤ p) :
    (0 : Int) % (p : Int) ≠ (1 : Int) % (p : Int) := by
  rw [Int.zero_emod, one_emod_of_ge_two hp]
  omega

private lemma unip_pow (p : Nat) (n : Int) :
    ∀ k : Nat, mat2Pow p (unipMat p n) k = unipMat p ((k : Int) * n) := by
  intro k
  induction k with
  | zero =>
    simp [mat2Pow, mat2Id, unipMat]
  | succ k ih =>
    rw [mat2Pow, ih, unipMat, unipMat, mat2Mul_mod]
    unfold unipMat mat2Mod
    have hadd : (1 : Int) * ((k : Int) * n) + n * 1 = ((k + 1 : Nat) : Int) * n := by
      rw [Int.one_mul, Int.mul_one, Int.natCast_add, Int.add_mul]
      simp
    rw [hadd]
    simp only [Int.mul_zero, Int.add_zero, Int.zero_mul, Int.zero_add, Int.mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_268591.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro p n hp
    have hp2 : 2 ≤ p := hp.1
    refine ⟨?_, unip_pow p n, ?_, ?_⟩
    · rw [unipMat, mat2Det_mod]
      have : (1 : Int) * 1 - n * 0 = 1 := by omega
      rw [this]
      exact one_emod_of_ge_two hp2
    · intro hdvd
      refine ⟨by omega, ?_, fun k hk1 hk2 => by omega⟩
      rw [unip_pow, unipMat, mat2Id, mat2Mod, mat2Mod]
      have hmod : n % (p : Int) = 0 := Int.emod_eq_zero_of_dvd hdvd
      simp [hmod]
    · intro hndvd
      refine ⟨by omega, ?_, ?_⟩
      · rw [unip_pow, unipMat, mat2Id, mat2Mod, mat2Mod]
        simp [Int.mul_emod_right]
      · intro k hk1 hk2 heq
        rw [unip_pow, unipMat, mat2Id, mat2Mod, mat2Mod] at heq
        have h2 : ((k : Int) * n) % (p : Int) = 0 := by
          have := congrArg (fun M : Mat2 => M.2.1) heq
          simpa using this
        have hdvd : (p : Int) ∣ (k : Int) * n := Int.dvd_of_emod_eq_zero h2
        rcases prime_dvd_mul hp hdvd with hpk | hpn
        · have : p ∣ k := Int.ofNat_dvd.mp hpk
          have : p ≤ k := Nat.le_of_dvd hk1 this
          omega
        · exact hndvd hpn
  · -- Part 2
    intro v e
    unfold minGoodRedIndex
    have hgcd : Nat.gcd 12 v = Nat.gcd 12 (v % 12) := by
      rw [Nat.gcd_rec, Nat.gcd_comm]
    rw [hgcd]
    have hmod : v = 12 * (v / 12) + v % 12 := (Nat.div_add_mod v 12).symm
    have hdvd_eq : 12 ∣ e * v ↔ 12 ∣ e * (v % 12) := by
      have hmul : e * v = 12 * (e * (v / 12)) + e * (v % 12) := by
        calc
          e * v = e * (12 * (v / 12) + v % 12) := by rw [← hmod]
          _ = e * (12 * (v / 12)) + e * (v % 12) := Nat.mul_add ..
          _ = 12 * (e * (v / 12)) + e * (v % 12) := by congr 1; ac_rfl
      rw [hmul]
      constructor
      · intro ⟨k, hk⟩
        refine ⟨k - e * (v / 12), ?_⟩
        rw [Nat.mul_sub]
        omega
      · intro ⟨k, hk⟩
        refine ⟨e * (v / 12) + k, ?_⟩
        rw [Nat.mul_add]
        omega
    rw [hdvd_eq]
    have hr : v % 12 < 12 := Nat.mod_lt v (by decide)
    have hcases : v % 12 = 0 ∨ v % 12 = 1 ∨ v % 12 = 2 ∨ v % 12 = 3 ∨ v % 12 = 4 ∨ v % 12 = 5 ∨
                  v % 12 = 6 ∨ v % 12 = 7 ∨ v % 12 = 8 ∨ v % 12 = 9 ∨ v % 12 = 10 ∨ v % 12 = 11 := by
      omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; change 12 ∣ e * 0 ↔ 1 ∣ e; omega
    · rw [h]; change 12 ∣ e * 1 ↔ 12 ∣ e; omega
    · rw [h]; change 12 ∣ e * 2 ↔ 6 ∣ e; omega
    · rw [h]; change 12 ∣ e * 3 ↔ 4 ∣ e; omega
    · rw [h]; change 12 ∣ e * 4 ↔ 3 ∣ e; omega
    · rw [h]; change 12 ∣ e * 5 ↔ 12 ∣ e; omega
    · rw [h]; change 12 ∣ e * 6 ↔ 2 ∣ e; omega
    · rw [h]; change 12 ∣ e * 7 ↔ 12 ∣ e; omega
    · rw [h]; change 12 ∣ e * 8 ↔ 3 ∣ e; omega
    · rw [h]; change 12 ∣ e * 9 ↔ 4 ∣ e; omega
    · rw [h]; change 12 ∣ e * 10 ↔ 6 ∣ e; omega
    · rw [h]; change 12 ∣ e * 11 ↔ 12 ∣ e; omega
  · -- Part 3
    intro l v A B hl hl5 hval hA
    have h23 : 2 ∣ v ∨ 3 ∣ v := by
      by_cases h2 : 2 ∣ v
      · exact Or.inl h2
      · by_cases h3 : 3 ∣ v
        · exact Or.inr h3
        · exfalso
          have h27B : (l : Int) ^ v ∣ 27 * (B * B) := by
            rcases hval.2.1 with ⟨k1, hk1⟩
            rcases hA with ⟨k2, hk2⟩
            refine ⟨k1 - 4 * k2, ?_⟩
            unfold weierstrassD at hk1
            have hmul : (l : Int) ^ v * (k1 - 4 * k2) = (l : Int) ^ v * k1 - 4 * ((l : Int) ^ v * k2) := by
              rw [Int.mul_sub]
              congr 1
              ac_rfl
            have hA4 : 4 * A * A * A = 4 * (A * A * A) := by ac_rfl
            have hB27 : 27 * B * B = 27 * (B * B) := by ac_rfl
            rw [hmul, ← hk1, ← hk2, hA4, hB27]
            omega
          have hB : (l : Int) ^ v ∣ B * B :=
            prime_pow_dvd_of_coprime hl (prime_not_dvd_27 hl hl5) v h27B
          have hA1 : (l : Int) ^ (v + 1) ∣ A * A * A := prime_pow_cube_upgrade hl v A h3 hA
          have hB1 : (l : Int) ^ (v + 1) ∣ B * B := prime_pow_sq_upgrade hl v B h2 hB
          apply hval.2.2
          rcases hA1 with ⟨k1, hk1⟩
          rcases hB1 with ⟨k2, hk2⟩
          refine ⟨4 * k1 + 27 * k2, ?_⟩
          unfold weierstrassD
          have hmul : (l : Int) ^ (v + 1) * (4 * k1 + 27 * k2) =
              4 * ((l : Int) ^ (v + 1) * k1) + 27 * ((l : Int) ^ (v + 1) * k2) := by
            rw [Int.mul_add]
            congr 1 <;> ac_rfl
          have hA4 : 4 * A * A * A = 4 * (A * A * A) := by ac_rfl
          have hB27 : 27 * B * B = 27 * (B * B) := by ac_rfl
          rw [hmul, ← hk1, ← hk2, hA4, hB27]
    refine ⟨h23, ?_⟩
    unfold minGoodRedIndex
    have hgcd : Nat.gcd 12 v = Nat.gcd 12 (v % 12) := by
      rw [Nat.gcd_rec, Nat.gcd_comm]
    rw [hgcd]
    have hcases : v % 12 = 0 ∨ v % 12 = 2 ∨ v % 12 = 3 ∨ v % 12 = 4 ∨
                  v % 12 = 6 ∨ v % 12 = 8 ∨ v % 12 = 9 ∨ v % 12 = 10 := by
      omega
    rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  · -- Part 4
    intro p hp hp3
    have hp2 : 2 ≤ p := hp.1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · -- tameMat2 det
      rw [tameMat2, mat2Det_mod]
      exact one_emod_of_ge_two hp2
    · -- tameMat2 order 2
      refine ⟨by omega, ?_, ?_⟩
      · simp only [mat2Pow, mat2Id, tameMat2, mat2Mul_mod]
        unfold mat2Mod; rfl
      · intro k hk1 hk2 heq
        have hk : k = 1 := by omega
        subst hk
        simp only [mat2Pow, mat2Id, tameMat2, mat2Mul_mod] at heq
        unfold mat2Mod at heq
        have h1 := congrArg (fun M : Mat2 => M.1) heq
        exact neg_one_emod_ne_one hp3 (by simpa using h1)
    · -- tameMat3 det
      rw [tameMat3, mat2Det_mod]
      exact one_emod_of_ge_two hp2
    · -- tameMat3 order 3
      refine ⟨by omega, ?_, ?_⟩
      · simp only [mat2Pow, mat2Id, tameMat3, mat2Mul_mod]
        unfold mat2Mod; rfl
      · intro k hk1 hk2 heq
        have hk : k = 1 ∨ k = 2 := by omega
        rcases hk with rfl | rfl
        · simp only [mat2Pow, mat2Id, tameMat3, mat2Mul_mod] at heq
          unfold mat2Mod at heq
          have h1 := congrArg (fun M : Mat2 => M.1) heq
          exact zero_emod_ne_one hp2 (by simpa using h1)
        · simp only [mat2Pow, mat2Id, tameMat3, mat2Mul_mod] at heq
          unfold mat2Mod at heq
          have h4 := congrArg (fun M : Mat2 => M.2.2.2) heq
          exact zero_emod_ne_one hp2 (by simpa using h4)
    · -- tameMat4 det
      rw [tameMat4, mat2Det_mod]
      exact one_emod_of_ge_two hp2
    · -- tameMat4 order 4
      refine ⟨by omega, ?_, ?_⟩
      · simp only [mat2Pow, mat2Id, tameMat4, mat2Mul_mod]
        unfold mat2Mod; rfl
      · intro k hk1 hk2 heq
        have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk with rfl | rfl | rfl
        · simp only [mat2Pow, mat2Id, tameMat4, mat2Mul_mod] at heq
          unfold mat2Mod at heq
          have h1 := congrArg (fun M : Mat2 => M.1) heq
          exact zero_emod_ne_one hp2 (by simpa using h1)
        · simp only [mat2Pow, mat2Id, tameMat4, mat2Mul_mod] at heq
          unfold mat2Mod at heq
          have h1 := congrArg (fun M : Mat2 => M.1) heq
          exact neg_one_emod_ne_one hp3 (by simpa using h1)
        · simp only [mat2Pow, mat2Id, tameMat4, mat2Mul_mod] at heq
          unfold mat2Mod at heq
          have h1 := congrArg (fun M : Mat2 => M.1) heq
          exact zero_emod_ne_one hp2 (by simpa using h1)
    · -- tameMat6 det
      rw [tameMat6, mat2Det_mod]
      exact one_emod_of_ge_two hp2
    · -- tameMat6 order 6
      refine ⟨by omega, ?_, ?_⟩
      · simp only [mat2Pow, mat2Id, tameMat6, mat2Mul_mod]
        unfold mat2Mod; rfl
      · intro k hk1 hk2 heq
        have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
        rcases hk with rfl | rfl | rfl | rfl | rfl
        · simp only [mat2Pow, mat2Id, tameMat6, mat2Mul_mod] at heq
          unfold mat2Mod at heq
          have h1 := congrArg (fun M : Mat2 => M.1) heq
          exact zero_emod_ne_one hp2 (by simpa using h1)
        · simp only [mat2Pow, mat2Id, tameMat6, mat2Mul_mod] at heq
          unfold mat2Mod at heq
          have h4 := congrArg (fun M : Mat2 => M.2.2.2) heq
          exact zero_emod_ne_one hp2 (by simpa using h4)
        · simp only [mat2Pow, mat2Id, tameMat6, mat2Mul_mod] at heq
          unfold mat2Mod at heq
          have h1 := congrArg (fun M : Mat2 => M.1) heq
          exact neg_one_emod_ne_one hp3 (by simpa using h1)
        · simp only [mat2Pow, mat2Id, tameMat6, mat2Mul_mod] at heq
          unfold mat2Mod at heq
          have h1 := congrArg (fun M : Mat2 => M.1) heq
          exact zero_emod_ne_one hp2 (by simpa using h1)
        · simp only [mat2Pow, mat2Id, tameMat6, mat2Mul_mod] at heq
          unfold mat2Mod at heq
          have h4 := congrArg (fun M : Mat2 => M.2.2.2) heq
          exact zero_emod_ne_one hp2 (by simpa using h4)
  · -- Part 5
    refine ⟨?_, by decide, ?_, ?_, ?_, by decide, ?_, by decide, ?_, by decide, ?_, by decide⟩
    · refine ⟨by decide, by decide, by decide⟩
    · refine ⟨by decide, by decide, fun k hk1 hk2 => by omega⟩
    · refine ⟨by decide, by decide, fun k hk1 hk2 => ?_⟩
      have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · refine ⟨by decide, by decide, by decide⟩
    · refine ⟨by decide, by decide, by decide⟩
    · refine ⟨by decide, by decide, by decide⟩
    · refine ⟨by decide, by decide, by decide⟩
