import OMAStatements.S_mo_319756

namespace OMA_mo_319756_Proof

open OMA.S_mo_319756

/-! ### Ring Helpers -/

private theorem ring_add_zero (R : CommRingData) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_mul_one (R : CommRingData) (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem ring_mul_zero (R : CommRingData) (a : R.carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, ring_add_zero]
  have h2 := congrArg (fun t => R.add t (R.neg (R.mul a R.zero))) h
  rw [R.add_assoc, R.add_neg, ring_add_zero, R.add_neg] at h2
  exact h2

private theorem ring_zero_mul (R : CommRingData) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private theorem powR_one (R : CommRingData) : ∀ n : Nat, powR R R.one n = R.one
  | 0 => rfl
  | n + 1 => by dsimp only [powR]; rw [R.one_mul, powR_one R n]

private theorem powR_zero_succ (R : CommRingData) (n : Nat) : powR R R.zero (n + 1) = R.zero := by
  dsimp only [powR]
  exact ring_zero_mul R _

private theorem powR_zero_of_pos (R : CommRingData) {n : Nat} (hn : 0 < n) : powR R R.zero n = R.zero := by
  cases n with
  | zero => omega
  | succ k => exact powR_zero_succ R k

/-! ### Part 1: Normality, Exact Duality, Isolatedness, Singularity -/

private theorem part1_sat (k : Nat) (m : Vec3) (hk : 0 < k) (_hm : inDualLatticeM m)
    (h : inOctant (Vec3.smul (k : Int) m)) : inOctant m := by
  rcases h with ⟨hx, hy, hz⟩
  dsimp only [Vec3.smul] at hx hy hz
  refine ⟨?_, ?_, ?_⟩
  · by_cases h1 : 0 ≤ m.x
    · exact h1
    · have : (k : Int) * m.x < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega)
      omega
  · by_cases h1 : 0 ≤ m.y
    · exact h1
    · have : (k : Int) * m.y < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega)
      omega
  · by_cases h1 : 0 ≤ m.z
    · exact h1
    · have : (k : Int) * m.z < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega)
      omega

private theorem part1_duality (m u : Vec3) (hm : inDualLatticeM m) (hu : inLattice9N u) :
    dot3 m u = 9 * latticePairing m u := by
  rcases hm with ⟨k3, hk3⟩
  rcases hu with ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
  have hdiv : dot3 m u = 9 * (k3 * u.x + m.y * k1 + m.z * k2) := by
    dsimp only [dot3]
    have hy : u.y = 2 * u.x + 9 * k1 := by omega
    have hz : u.z = 4 * u.x + 9 * k2 := by omega
    rw [hy, hz]
    have hlin : m.x * u.x + m.y * (2 * u.x + 9 * k1) + m.z * (4 * u.x + 9 * k2) =
        (m.x + 2 * m.y + 4 * m.z) * u.x + 9 * (m.y * k1 + m.z * k2) := by
      rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_add]
      have h1 : m.y * (2 * u.x) = 2 * m.y * u.x := by rw [← Int.mul_assoc, Int.mul_comm m.y 2]
      have h2 : m.z * (4 * u.x) = 4 * m.z * u.x := by rw [← Int.mul_assoc, Int.mul_comm m.z 4]
      have h3 : m.y * (9 * k1) = 9 * (m.y * k1) := by rw [← Int.mul_assoc, Int.mul_comm m.y 9, Int.mul_assoc]
      have h4 : m.z * (9 * k2) = 9 * (m.z * k2) := by rw [← Int.mul_assoc, Int.mul_comm m.z 9, Int.mul_assoc]
      omega
    rw [hlin, hk3]
    have h5 : 9 * k3 * u.x = 9 * (k3 * u.x) := Int.mul_assoc 9 k3 u.x
    rw [h5, ← Int.mul_add, Int.add_assoc]
  dsimp only [latticePairing]
  rw [hdiv]
  have hq : 9 * (k3 * u.x + m.y * k1 + m.z * k2) / 9 = k3 * u.x + m.y * k1 + m.z * k2 := by omega
  rw [hq]

/-! ### Part 2: Explicit 13-Cone Smooth Toric Resolution -/

private theorem int_mul_le_cancel_right {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have : b * c < a * c := Int.mul_lt_mul_of_pos_right (by omega) hc
    omega

private theorem vec3_smul_add (k : Int) (u v : Vec3) :
    Vec3.smul k (Vec3.add u v) = Vec3.add (Vec3.smul k u) (Vec3.smul k v) := by
  dsimp only [Vec3.smul, Vec3.add]
  congr 1 <;> exact Int.mul_add _ _ _

private theorem vec3_smul_smul (a b : Int) (u : Vec3) :
    Vec3.smul a (Vec3.smul b u) = Vec3.smul (a * b) u := by
  dsimp only [Vec3.smul]
  congr 1 <;> exact (Int.mul_assoc _ _ _).symm

private theorem stellarStep_preserves_cover (st : StellarStep) (hst : st.valid)
    (cones : List Cone3) (hcov : FanCoversOctant cones) :
    FanCoversOctant (applyStellarStep st cones) := by
  intro x hx
  obtain ⟨c, hc_mem, hc_cont⟩ := hcov x hx
  by_cases hceq : (c == st.target) = true
  · have hc_eq : c = st.target := eq_of_beq hceq
    rcases hst with ⟨hα, hβ, hγ, hden, hray⟩
    rw [← hc_eq] at hray
    rcases hc_cont with ⟨D, p, q, s, hD, hp, hq, hs, hx_eq⟩
    have hmem_sub : ∀ c', c' ∈ [⟨c.r1, c.r2, st.ray⟩, ⟨c.r1, c.r3, st.ray⟩, ⟨c.r2, c.r3, st.ray⟩] →
        c' ∈ applyStellarStep st cones := by
      intro c' hc'
      exact List.mem_flatMap.mpr ⟨c, hc_mem, by rw [if_pos hceq]; exact hc'⟩
    by_cases h1 : p * st.beta * st.gamma ≤ q * st.alpha * st.gamma ∧
        p * st.beta * st.gamma ≤ s * st.alpha * st.beta
    · refine ⟨⟨c.r2, c.r3, st.ray⟩, hmem_sub _ (by simp),
        st.alpha * D, st.alpha * q - p * st.beta, st.alpha * s - p * st.gamma, p * st.denom,
        Int.mul_pos hα hD, ?_, ?_, Int.mul_nonneg hp (by omega), ?_⟩
      · have := int_mul_le_cancel_right hγ h1.1
        have hcomm : q * st.alpha = st.alpha * q := Int.mul_comm _ _
        omega
      · have h12 : p * st.gamma * st.beta ≤ s * st.alpha * st.beta := by
          have : p * st.gamma * st.beta = p * st.beta * st.gamma := by
            rw [Int.mul_assoc, Int.mul_comm st.gamma st.beta, ← Int.mul_assoc]
          rw [this]; exact h1.2
        have := int_mul_le_cancel_right hβ h12
        have hcomm : s * st.alpha = st.alpha * s := Int.mul_comm _ _
        omega
      · have hmul := congrArg (Vec3.smul st.alpha) hx_eq
        have hray_p := congrArg (Vec3.smul p) hray
        dsimp only [Vec3.smul, Vec3.add] at hmul hray_p ⊢
        have hmx := congrArg Vec3.x hmul
        have hmy := congrArg Vec3.y hmul
        have hmz := congrArg Vec3.z hmul
        have hrx := congrArg Vec3.x hray_p
        have hry := congrArg Vec3.y hray_p
        have hrz := congrArg Vec3.z hray_p
        dsimp only at hmx hmy hmz hrx hry hrz
        congr 1
        · rw [Int.mul_assoc, hmx]; rw [Int.mul_add, Int.mul_add] at *; rw [Int.sub_mul, Int.sub_mul]
          have a1 : st.alpha * (p * c.r1.x) = p * (st.alpha * c.r1.x) := by
            rw [← Int.mul_assoc, Int.mul_comm st.alpha p, Int.mul_assoc]
          have a2 : st.alpha * (q * c.r2.x) = st.alpha * q * c.r2.x := (Int.mul_assoc _ _ _).symm
          have a3 : st.alpha * (s * c.r3.x) = st.alpha * s * c.r3.x := (Int.mul_assoc _ _ _).symm
          have a4 : p * (st.beta * c.r2.x) = p * st.beta * c.r2.x := (Int.mul_assoc _ _ _).symm
          have a5 : p * (st.gamma * c.r3.x) = p * st.gamma * c.r3.x := (Int.mul_assoc _ _ _).symm
          have a6 : p * (st.denom * st.ray.x) = p * st.denom * st.ray.x := (Int.mul_assoc _ _ _).symm
          omega
        · rw [Int.mul_assoc, hmy]; rw [Int.mul_add, Int.mul_add] at *; rw [Int.sub_mul, Int.sub_mul]
          have a1 : st.alpha * (p * c.r1.y) = p * (st.alpha * c.r1.y) := by
            rw [← Int.mul_assoc, Int.mul_comm st.alpha p, Int.mul_assoc]
          have a2 : st.alpha * (q * c.r2.y) = st.alpha * q * c.r2.y := (Int.mul_assoc _ _ _).symm
          have a3 : st.alpha * (s * c.r3.y) = st.alpha * s * c.r3.y := (Int.mul_assoc _ _ _).symm
          have a4 : p * (st.beta * c.r2.y) = p * st.beta * c.r2.y := (Int.mul_assoc _ _ _).symm
          have a5 : p * (st.gamma * c.r3.y) = p * st.gamma * c.r3.y := (Int.mul_assoc _ _ _).symm
          have a6 : p * (st.denom * st.ray.y) = p * st.denom * st.ray.y := (Int.mul_assoc _ _ _).symm
          omega
        · rw [Int.mul_assoc, hmz]; rw [Int.mul_add, Int.mul_add] at *; rw [Int.sub_mul, Int.sub_mul]
          have a1 : st.alpha * (p * c.r1.z) = p * (st.alpha * c.r1.z) := by
            rw [← Int.mul_assoc, Int.mul_comm st.alpha p, Int.mul_assoc]
          have a2 : st.alpha * (q * c.r2.z) = st.alpha * q * c.r2.z := (Int.mul_assoc _ _ _).symm
          have a3 : st.alpha * (s * c.r3.z) = st.alpha * s * c.r3.z := (Int.mul_assoc _ _ _).symm
          have a4 : p * (st.beta * c.r2.z) = p * st.beta * c.r2.z := (Int.mul_assoc _ _ _).symm
          have a5 : p * (st.gamma * c.r3.z) = p * st.gamma * c.r3.z := (Int.mul_assoc _ _ _).symm
          have a6 : p * (st.denom * st.ray.z) = p * st.denom * st.ray.z := (Int.mul_assoc _ _ _).symm
          omega
    · by_cases h2 : q * st.alpha * st.gamma ≤ p * st.beta * st.gamma ∧
          q * st.alpha * st.gamma ≤ s * st.alpha * st.beta
      · refine ⟨⟨c.r1, c.r3, st.ray⟩, hmem_sub _ (by simp),
          st.beta * D, st.beta * p - q * st.alpha, st.beta * s - q * st.gamma, q * st.denom,
          Int.mul_pos hβ hD, ?_, ?_, Int.mul_nonneg hq (by omega), ?_⟩
        · have := int_mul_le_cancel_right hγ h2.1
          have hcomm : p * st.beta = st.beta * p := Int.mul_comm _ _
          omega
        · have h22 : q * st.gamma * st.alpha ≤ s * st.beta * st.alpha := by
            have ha : q * st.gamma * st.alpha = q * st.alpha * st.gamma := by
              rw [Int.mul_assoc, Int.mul_comm st.gamma st.alpha, ← Int.mul_assoc]
            have hb : s * st.beta * st.alpha = s * st.alpha * st.beta := by
              rw [Int.mul_assoc, Int.mul_comm st.beta st.alpha, ← Int.mul_assoc]
            rw [ha, hb]; exact h2.2
          have := int_mul_le_cancel_right hα h22
          have hcomm : s * st.beta = st.beta * s := Int.mul_comm _ _
          omega
        · have hmul := congrArg (Vec3.smul st.beta) hx_eq
          have hray_q := congrArg (Vec3.smul q) hray
          dsimp only [Vec3.smul, Vec3.add] at hmul hray_q ⊢
          have hmx := congrArg Vec3.x hmul
          have hmy := congrArg Vec3.y hmul
          have hmz := congrArg Vec3.z hmul
          have hrx := congrArg Vec3.x hray_q
          have hry := congrArg Vec3.y hray_q
          have hrz := congrArg Vec3.z hray_q
          dsimp only at hmx hmy hmz hrx hry hrz
          congr 1
          · rw [Int.mul_assoc, hmx]; rw [Int.mul_add, Int.mul_add] at *; rw [Int.sub_mul, Int.sub_mul]
            have a1 : st.beta * (q * c.r2.x) = q * (st.beta * c.r2.x) := by
              rw [← Int.mul_assoc, Int.mul_comm st.beta q, Int.mul_assoc]
            have a2 : st.beta * (p * c.r1.x) = st.beta * p * c.r1.x := (Int.mul_assoc _ _ _).symm
            have a3 : st.beta * (s * c.r3.x) = st.beta * s * c.r3.x := (Int.mul_assoc _ _ _).symm
            have a4 : q * (st.alpha * c.r1.x) = q * st.alpha * c.r1.x := (Int.mul_assoc _ _ _).symm
            have a5 : q * (st.gamma * c.r3.x) = q * st.gamma * c.r3.x := (Int.mul_assoc _ _ _).symm
            have a6 : q * (st.denom * st.ray.x) = q * st.denom * st.ray.x := (Int.mul_assoc _ _ _).symm
            omega
          · rw [Int.mul_assoc, hmy]; rw [Int.mul_add, Int.mul_add] at *; rw [Int.sub_mul, Int.sub_mul]
            have a1 : st.beta * (q * c.r2.y) = q * (st.beta * c.r2.y) := by
              rw [← Int.mul_assoc, Int.mul_comm st.beta q, Int.mul_assoc]
            have a2 : st.beta * (p * c.r1.y) = st.beta * p * c.r1.y := (Int.mul_assoc _ _ _).symm
            have a3 : st.beta * (s * c.r3.y) = st.beta * s * c.r3.y := (Int.mul_assoc _ _ _).symm
            have a4 : q * (st.alpha * c.r1.y) = q * st.alpha * c.r1.y := (Int.mul_assoc _ _ _).symm
            have a5 : q * (st.gamma * c.r3.y) = q * st.gamma * c.r3.y := (Int.mul_assoc _ _ _).symm
            have a6 : q * (st.denom * st.ray.y) = q * st.denom * st.ray.y := (Int.mul_assoc _ _ _).symm
            omega
          · rw [Int.mul_assoc, hmz]; rw [Int.mul_add, Int.mul_add] at *; rw [Int.sub_mul, Int.sub_mul]
            have a1 : st.beta * (q * c.r2.z) = q * (st.beta * c.r2.z) := by
              rw [← Int.mul_assoc, Int.mul_comm st.beta q, Int.mul_assoc]
            have a2 : st.beta * (p * c.r1.z) = st.beta * p * c.r1.z := (Int.mul_assoc _ _ _).symm
            have a3 : st.beta * (s * c.r3.z) = st.beta * s * c.r3.z := (Int.mul_assoc _ _ _).symm
            have a4 : q * (st.alpha * c.r1.z) = q * st.alpha * c.r1.z := (Int.mul_assoc _ _ _).symm
            have a5 : q * (st.gamma * c.r3.z) = q * st.gamma * c.r3.z := (Int.mul_assoc _ _ _).symm
            have a6 : q * (st.denom * st.ray.z) = q * st.denom * st.ray.z := (Int.mul_assoc _ _ _).symm
            omega
      · have h3 : s * st.alpha * st.beta ≤ p * st.beta * st.gamma ∧
            s * st.alpha * st.beta ≤ q * st.alpha * st.gamma := by omega
        refine ⟨⟨c.r1, c.r2, st.ray⟩, hmem_sub _ (by simp),
          st.gamma * D, st.gamma * p - s * st.alpha, st.gamma * q - s * st.beta, s * st.denom,
          Int.mul_pos hγ hD, ?_, ?_, Int.mul_nonneg hs (by omega), ?_⟩
        · have h31 : s * st.alpha * st.beta ≤ p * st.gamma * st.beta := by
            have : p * st.gamma * st.beta = p * st.beta * st.gamma := by
              rw [Int.mul_assoc, Int.mul_comm st.gamma st.beta, ← Int.mul_assoc]
            rw [this]; exact h3.1
          have := int_mul_le_cancel_right hβ h31
          have hcomm : p * st.gamma = st.gamma * p := Int.mul_comm _ _
          omega
        · have h32 : s * st.beta * st.alpha ≤ q * st.gamma * st.alpha := by
            have ha : s * st.beta * st.alpha = s * st.alpha * st.beta := by
              rw [Int.mul_assoc, Int.mul_comm st.beta st.alpha, ← Int.mul_assoc]
            have hb : q * st.gamma * st.alpha = q * st.alpha * st.gamma := by
              rw [Int.mul_assoc, Int.mul_comm st.gamma st.alpha, ← Int.mul_assoc]
            rw [ha, hb]; exact h3.2
          have := int_mul_le_cancel_right hα h32
          have hcomm : q * st.gamma = st.gamma * q := Int.mul_comm _ _
          omega
        · have hmul := congrArg (Vec3.smul st.gamma) hx_eq
          have hray_s := congrArg (Vec3.smul s) hray
          dsimp only [Vec3.smul, Vec3.add] at hmul hray_s ⊢
          have hmx := congrArg Vec3.x hmul
          have hmy := congrArg Vec3.y hmul
          have hmz := congrArg Vec3.z hmul
          have hrx := congrArg Vec3.x hray_s
          have hry := congrArg Vec3.y hray_s
          have hrz := congrArg Vec3.z hray_s
          dsimp only at hmx hmy hmz hrx hry hrz
          congr 1
          · rw [Int.mul_assoc, hmx]; rw [Int.mul_add, Int.mul_add] at *; rw [Int.sub_mul, Int.sub_mul]
            have a1 : st.gamma * (s * c.r3.x) = s * (st.gamma * c.r3.x) := by
              rw [← Int.mul_assoc, Int.mul_comm st.gamma s, Int.mul_assoc]
            have a2 : st.gamma * (p * c.r1.x) = st.gamma * p * c.r1.x := (Int.mul_assoc _ _ _).symm
            have a3 : st.gamma * (q * c.r2.x) = st.gamma * q * c.r2.x := (Int.mul_assoc _ _ _).symm
            have a4 : s * (st.alpha * c.r1.x) = s * st.alpha * c.r1.x := (Int.mul_assoc _ _ _).symm
            have a5 : s * (st.beta * c.r2.x) = s * st.beta * c.r2.x := (Int.mul_assoc _ _ _).symm
            have a6 : s * (st.denom * st.ray.x) = s * st.denom * st.ray.x := (Int.mul_assoc _ _ _).symm
            omega
          · rw [Int.mul_assoc, hmy]; rw [Int.mul_add, Int.mul_add] at *; rw [Int.sub_mul, Int.sub_mul]
            have a1 : st.gamma * (s * c.r3.y) = s * (st.gamma * c.r3.y) := by
              rw [← Int.mul_assoc, Int.mul_comm st.gamma s, Int.mul_assoc]
            have a2 : st.gamma * (p * c.r1.y) = st.gamma * p * c.r1.y := (Int.mul_assoc _ _ _).symm
            have a3 : st.gamma * (q * c.r2.y) = st.gamma * q * c.r2.y := (Int.mul_assoc _ _ _).symm
            have a4 : s * (st.alpha * c.r1.y) = s * st.alpha * c.r1.y := (Int.mul_assoc _ _ _).symm
            have a5 : s * (st.beta * c.r2.y) = s * st.beta * c.r2.y := (Int.mul_assoc _ _ _).symm
            have a6 : s * (st.denom * st.ray.y) = s * st.denom * st.ray.y := (Int.mul_assoc _ _ _).symm
            omega
          · rw [Int.mul_assoc, hmz]; rw [Int.mul_add, Int.mul_add] at *; rw [Int.sub_mul, Int.sub_mul]
            have a1 : st.gamma * (s * c.r3.z) = s * (st.gamma * c.r3.z) := by
              rw [← Int.mul_assoc, Int.mul_comm st.gamma s, Int.mul_assoc]
            have a2 : st.gamma * (p * c.r1.z) = st.gamma * p * c.r1.z := (Int.mul_assoc _ _ _).symm
            have a3 : st.gamma * (q * c.r2.z) = st.gamma * q * c.r2.z := (Int.mul_assoc _ _ _).symm
            have a4 : s * (st.alpha * c.r1.z) = s * st.alpha * c.r1.z := (Int.mul_assoc _ _ _).symm
            have a5 : s * (st.beta * c.r2.z) = s * st.beta * c.r2.z := (Int.mul_assoc _ _ _).symm
            have a6 : s * (st.denom * st.ray.z) = s * st.denom * st.ray.z := (Int.mul_assoc _ _ _).symm
            omega
  · refine ⟨c, List.mem_flatMap.mpr ⟨c, hc_mem, by rw [if_neg hceq]; simp⟩, hc_cont⟩

private theorem stellarSteps_preserves_cover :
    ∀ (steps : List StellarStep) (cones : List Cone3),
      (∀ st ∈ steps, st.valid) → FanCoversOctant cones → FanCoversOctant (applyStellarSteps steps cones)
  | [], _, _, hcov => hcov
  | st :: rest, cones, hval, hcov =>
    stellarSteps_preserves_cover rest (applyStellarStep st cones)
      (fun s hs => hval s (List.mem_cons_of_mem st hs))
      (stellarStep_preserves_cover st (hval st (List.mem_cons_self ..)) cones hcov)

private theorem sigmaCone_covers : FanCoversOctant [sigmaCone] := by
  intro x ⟨hx, hy, hz⟩
  refine ⟨sigmaCone, by simp, 9, x.x, x.y, x.z, by omega, hx, hy, hz, ?_⟩
  dsimp only [sigmaCone, rayE1, rayE2, rayE3, Vec3.smul, Vec3.add]
  congr 1 <;> omega

/-! ### Part 3: Valuations and Universal Degree >= 2 on `tauCone` -/

private theorem part3_monomial (m : InvariantMonomial) :
    (tauVal1 m : Int) = latticePairing m.toVec3 tauCone.r1 ∧
    (tauVal2 m : Int) = latticePairing m.toVec3 tauCone.r2 ∧
    (tauVal3 m : Int) = latticePairing m.toVec3 tauCone.r3 ∧
    1 ≤ tauVal2 m ∧ 1 ≤ tauVal3 m ∧
    (tauStrictExp m).1 + (tauStrictExp m).2.1 + (tauStrictExp m).2.2 ≥ 2 := by
  rcases m with ⟨a, b, c, ⟨k, hk⟩, hnz⟩
  dsimp only [tauVal1, tauVal2, tauVal3, tauStrictExp, InvariantMonomial.toVec3,
    tauCone, rayE3, rayV3, rayV2, latticePairing, dot3]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  have h1 : (7 * a + 5 * b + c) % 9 = 0 := by omega
  have h2 : (a + 2 * b + 4 * c) % 9 = 0 := by omega
  have hsum : 2 * (8 * a + 7 * b + 14 * c) = 7 * (a + 2 * b + 4 * c) + 9 * a := by omega
  omega

/-! ### Part 4 & 5: Factorization, Principal Open, Jacobian, Contrast -/

private theorem part4_factor (R : CommRingData) (h : HypersurfaceInMaxIdeal R) :
    tauPullback R h = timesExceptional R (residualOnTau R h) := by
  induction h with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨coeff, m⟩
    dsimp only [tauPullback, timesExceptional, residualOnTau, List.map, tauStrictExp]
    have hm := part3_monomial m
    have h2 : tauVal2 m = tauVal2 m - 1 + 1 := by have := hm.2.2.2.1; omega
    have h3 : tauVal3 m = tauVal3 m - 1 + 1 := by have := hm.2.2.2.2.1; omega
    rw [← h2, ← h3]
    exact congrArg (List.cons _) ih

private theorem part4_test (R : CommRingData) (h : HypersurfaceInMaxIdeal R) (t : R.carrier) :
    tauTest R ((t, mon102) :: h) = R.add t (tauTest R h) ∧
    (tauTest R ((t, mon102) :: h) = R.zero ↔ t = R.neg (tauTest R h)) := by
  have h102 : tauStrictExp mon102 = (2, 0, 0) := rfl
  have heq : tauTest R ((t, mon102) :: h) = R.add t (tauTest R h) := by
    change R.add (R.mul t (R.mul (powR R R.one (tauStrictExp mon102).1)
      (R.mul (powR R R.zero (tauStrictExp mon102).2.1) (powR R R.zero (tauStrictExp mon102).2.2))))
      (tauTest R h) = R.add t (tauTest R h)
    rw [h102]
    dsimp only [powR]
    rw [R.one_mul, R.one_mul, R.one_mul, ring_mul_one]
  refine ⟨heq, ?_⟩
  rw [heq]
  constructor
  · intro h0
    have h1 := congrArg (fun x => R.add x (R.neg (tauTest R h))) h0
    rw [R.add_assoc, R.add_neg, ring_add_zero, R.zero_add] at h1
    exact h1
  · intro ht
    rw [ht, R.add_comm, R.add_neg]

private theorem part4_no_exceptional (R : CommRingData) (h : HypersurfaceInMaxIdeal R)
    (ht : tauTest R h ≠ R.zero) :
    let p := residualOnTau R h
    (¬ ∃ q : Poly3 R, ∀ x y z, evalPoly3 R p x y z = R.mul y (evalPoly3 R q x y z)) ∧
    (¬ ∃ q : Poly3 R, ∀ x y z, evalPoly3 R p x y z = R.mul z (evalPoly3 R q x y z)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    have h1 := hq R.one R.zero R.zero
    rw [ring_zero_mul] at h1
    exact ht h1
  · rintro ⟨q, hq⟩
    have h1 := hq R.one R.zero R.zero
    rw [ring_zero_mul] at h1
    exact ht h1

private theorem evalPoly3_zero_of_deg_pos (R : CommRingData) :
    ∀ p : Poly3 R,
      (∀ term ∈ p, term.1 = R.zero ∨ 0 < term.2.1 + term.2.2.1 + term.2.2.2) →
      evalPoly3 R p R.zero R.zero R.zero = R.zero
  | [], _ => rfl
  | (c, (e1, e2, e3)) :: tl, hp => by
    change R.add (R.mul c (R.mul (powR R R.zero e1) (R.mul (powR R R.zero e2) (powR R R.zero e3))))
      (evalPoly3 R tl R.zero R.zero R.zero) = R.zero
    rw [evalPoly3_zero_of_deg_pos R tl (fun t ht => hp t (List.mem_cons_of_mem _ ht)), ring_add_zero]
    rcases hp (c, (e1, e2, e3)) (List.mem_cons_self ..) with hc | hdeg
    · dsimp only at hc
      rw [hc, ring_zero_mul]
    · dsimp only at hdeg
      by_cases h1 : 0 < e1
      · rw [powR_zero_of_pos R h1, ring_zero_mul, ring_mul_zero]
      · by_cases h2 : 0 < e2
        · rw [powR_zero_of_pos R h2, ring_zero_mul, ring_mul_zero, ring_mul_zero]
        · have h3 : 0 < e3 := by omega
          rw [powR_zero_of_pos R h3, ring_mul_zero, ring_mul_zero, ring_mul_zero]

private theorem part4_jacobian (R : CommRingData) (h : HypersurfaceInMaxIdeal R) :
    let p := residualOnTau R h
    evalPoly3 R p R.zero R.zero R.zero = R.zero ∧
    evalPoly3 R (partial1 R p) R.zero R.zero R.zero = R.zero ∧
    evalPoly3 R (partial2 R p) R.zero R.zero R.zero = R.zero ∧
    evalPoly3 R (partial3 R p) R.zero R.zero R.zero = R.zero := by
  have hdeg2 : ∀ term ∈ residualOnTau R h, 2 ≤ term.2.1 + term.2.2.1 + term.2.2.2 := by
    intro term hterm
    obtain ⟨⟨coeff, m⟩, _, rfl⟩ := List.mem_map.mp hterm
    exact (part3_monomial m).2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply evalPoly3_zero_of_deg_pos
    intro term hterm; right; have := hdeg2 term hterm; omega
  · apply evalPoly3_zero_of_deg_pos
    intro term hterm
    obtain ⟨⟨c, e1, e2, e3⟩, hmem, rfl⟩ := List.mem_map.mp hterm
    have hd := hdeg2 (c, e1, e2, e3) hmem
    cases e1 with
    | zero => left; rfl
    | succ k => right; dsimp only at hd ⊢; omega
  · apply evalPoly3_zero_of_deg_pos
    intro term hterm
    obtain ⟨⟨c, e1, e2, e3⟩, hmem, rfl⟩ := List.mem_map.mp hterm
    have hd := hdeg2 (c, e1, e2, e3) hmem
    cases e2 with
    | zero => left; rfl
    | succ k => right; dsimp only at hd ⊢; omega
  · apply evalPoly3_zero_of_deg_pos
    intro term hterm
    obtain ⟨⟨c, e1, e2, e3⟩, hmem, rfl⟩ := List.mem_map.mp hterm
    have hd := hdeg2 (c, e1, e2, e3) hmem
    cases e3 with
    | zero => left; rfl
    | succ k => right; dsimp only at hd ⊢; omega

private theorem resolutionSteps_valid : ∀ st ∈ resolutionSteps, st.valid := by
  intro st hst
  simp only [resolutionSteps, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, rfl⟩

private def checkIn9N (u : Vec3) : Bool :=
  (u.y - 2 * u.x) % 9 == 0 && (u.z - 4 * u.x) % 9 == 0

private def checkOctant (u : Vec3) : Bool :=
  decide (0 ≤ u.x) && decide (0 ≤ u.y) && decide (0 ≤ u.z)

private def checkSmooth (c : Cone3) : Bool :=
  checkIn9N c.r1 && checkIn9N c.r2 && checkIn9N c.r3 &&
  checkOctant c.r1 && checkOctant c.r2 && checkOctant c.r3 &&
  (det3 c.r1 c.r2 c.r3 == 81 || det3 c.r1 c.r2 c.r3 == -81)

private theorem checkIn9N_sound (u : Vec3) (h : checkIn9N u = true) : inLattice9N u := by
  dsimp only [checkIn9N] at h
  rw [Bool.and_eq_true] at h
  exact ⟨Int.dvd_of_emod_eq_zero (eq_of_beq h.1), Int.dvd_of_emod_eq_zero (eq_of_beq h.2)⟩

private theorem checkOctant_sound (u : Vec3) (h : checkOctant u = true) : inOctant u := by
  dsimp only [checkOctant] at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1, of_decide_eq_true h.1.2, of_decide_eq_true h.2⟩

private theorem checkSmooth_sound (c : Cone3) (h : checkSmooth c = true) : c.isSmoothInN := by
  dsimp only [checkSmooth] at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at h
  exact ⟨checkIn9N_sound _ h.1.1.1.1.1.1, checkIn9N_sound _ h.1.1.1.1.1.2,
    checkIn9N_sound _ h.1.1.1.1.2, checkOctant_sound _ h.1.1.1.2,
    checkOctant_sound _ h.1.1.2, checkOctant_sound _ h.1.2,
    h.2.elim (fun h1 => Or.inl (eq_of_beq h1)) (fun h2 => Or.inr (eq_of_beq h2))⟩

private theorem sigmaFan_smooth : ∀ c ∈ sigmaFan, c.isSmoothInN := by
  have hall : sigmaFan.all checkSmooth = true := by decide
  intro c hc
  exact checkSmooth_sound c (List.all_eq_true.mp hall c hc)

private theorem interiorRays_strict : ∀ r ∈ interiorRays, inStrictInterior r := by
  intro r hr
  simp only [interiorRays, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩

end OMA_mo_319756_Proof

theorem OMA.solution : type_of% @OMA.S_mo_319756.main :=
  ⟨OMA_mo_319756_Proof.part1_sat,
   OMA_mo_319756_Proof.part1_duality,
   ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
      ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by decide⟩, by decide⟩⟩,
   rfl,
   OMA_mo_319756_Proof.resolutionSteps_valid,
   rfl,
   OMA_mo_319756_Proof.stellarSteps_preserves_cover OMA.S_mo_319756.resolutionSteps
     [OMA.S_mo_319756.sigmaCone] OMA_mo_319756_Proof.resolutionSteps_valid OMA_mo_319756_Proof.sigmaCone_covers,
   OMA_mo_319756_Proof.sigmaFan_smooth,
   OMA_mo_319756_Proof.interiorRays_strict,
   ⟨by decide, by decide⟩,
   ⟨by decide, by decide, by decide⟩,
   OMA_mo_319756_Proof.part3_monomial,
   OMA_mo_319756_Proof.part4_factor,
   OMA_mo_319756_Proof.part4_test,
   OMA_mo_319756_Proof.part4_no_exceptional,
   OMA_mo_319756_Proof.part4_jacobian,
   fun R => by
     have h102 : OMA.S_mo_319756.tauStrictExp OMA.S_mo_319756.mon102 = (2, 0, 0) := rfl
     change R.add (R.mul R.one (R.mul (OMA.S_mo_319756.powR R R.one (OMA.S_mo_319756.tauStrictExp OMA.S_mo_319756.mon102).1)
       (R.mul (OMA.S_mo_319756.powR R R.zero (OMA.S_mo_319756.tauStrictExp OMA.S_mo_319756.mon102).2.1)
         (OMA.S_mo_319756.powR R R.zero (OMA.S_mo_319756.tauStrictExp OMA.S_mo_319756.mon102).2.2)))) R.zero = R.one
     rw [h102]
     dsimp only [OMA.S_mo_319756.powR]
     rw [R.one_mul, R.one_mul, R.one_mul, R.one_mul, OMA_mo_319756_Proof.ring_add_zero],
   fun R => by
     have h900 : OMA.S_mo_319756.chart1StrictExp OMA.S_mo_319756.mon900 = (0, 0, 0) := rfl
     change R.add (R.mul R.one (R.mul (OMA.S_mo_319756.powR R R.zero (OMA.S_mo_319756.chart1StrictExp OMA.S_mo_319756.mon900).1)
       (R.mul (OMA.S_mo_319756.powR R R.zero (OMA.S_mo_319756.chart1StrictExp OMA.S_mo_319756.mon900).2.1)
         (OMA.S_mo_319756.powR R R.zero (OMA.S_mo_319756.chart1StrictExp OMA.S_mo_319756.mon900).2.2)))) R.zero = R.one
     rw [h900]
     dsimp only [OMA.S_mo_319756.powR]
     rw [R.one_mul, R.one_mul, R.one_mul, OMA_mo_319756_Proof.ring_add_zero]⟩
