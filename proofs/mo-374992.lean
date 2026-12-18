import OMAStatements.S_mo_374992
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace OMA.S_mo_374992

/-! ### Prime and `Fin p` arithmetic helpers -/

private lemma isPrime_to_natPrime {p : Nat} (hp : IsPrime p) : Nat.Prime p :=
  Nat.prime_def.mpr ⟨hp.1, hp.2⟩

private lemma fpPow_val (p : Nat) (hp : p ≥ 2) (a k : Nat) :
    (fpPow p hp a k).val = a ^ k % p := by
  induction k with
  | zero => simp [fpPow]
  | succ k ih =>
    simp only [fpPow, ih, pow_succ']
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma fermat_mod {p a : Nat} (hp : IsPrime p) (ha1 : 1 ≤ a) (hap : a < p) :
    a ^ (p - 1) % p = 1 := by
  have hprime : Nat.Prime p := isPrime_to_natPrime hp
  have : Fact (Nat.Prime p) := ⟨hprime⟩
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  have hpow : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hval := congr_arg ZMod.val hpow
  rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at hval
  exact hval

private lemma fpMul_comm (p : Nat) (hp : p ≥ 2) (x y : Fin p) :
    fpMul p hp x y = fpMul p hp y x := by
  ext; simp [fpMul, Nat.mul_comm]

private lemma fpMul_assoc (p : Nat) (hp : p ≥ 2) (x y z : Fin p) :
    fpMul p hp (fpMul p hp x y) z = fpMul p hp x (fpMul p hp y z) := by
  ext
  simp only [fpMul]
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

private lemma fpMul_one_left (p : Nat) (hp : p ≥ 2) (x : Fin p) :
    fpMul p hp ⟨1, by omega⟩ x = x := by
  ext; simp [fpMul, Nat.mod_eq_of_lt x.isLt]

private lemma fpMul_add (p : Nat) (hp : p ≥ 2) (c x y : Fin p) :
    fpMul p hp c (fpAdd p hp x y) = fpAdd p hp (fpMul p hp c x) (fpMul p hp c y) := by
  ext
  simp only [fpMul, fpAdd]
  rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]

private lemma fpAdd_zero_left (p : Nat) (hp : p ≥ 2) (x : Fin p) :
    fpAdd p hp ⟨0, by omega⟩ x = x := by
  ext; simp [fpAdd, Nat.mod_eq_of_lt x.isLt]

private lemma fpMul_zero_right (p : Nat) (hp : p ≥ 2) (c : Fin p) :
    fpMul p hp c ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  ext; simp [fpMul]

private lemma fpPow_s_add_r {p a r : Nat} (hp : IsPrime p) (ha1 : 1 ≤ a) (hap : a < p) :
    fpMul p hp.1 (fpPow p hp.1 a ((p - 1) - r % (p - 1))) (fpPow p hp.1 a r) =
    ⟨1, by have := hp.1; omega⟩ := by
  have hp1 : 0 < p - 1 := by have := hp.1; omega
  have hmod_lt : r % (p - 1) < p - 1 := Nat.mod_lt r hp1
  have hdiv : (p - 1) - r % (p - 1) + r = (p - 1) * (r / (p - 1) + 1) := by
    have hdm := Nat.div_add_mod r (p - 1)
    rw [Nat.mul_add, mul_one]
    omega
  ext
  simp only [fpMul, fpPow_val]
  rw [← Nat.mul_mod, ← pow_add, hdiv, pow_mul, Nat.pow_mod, fermat_mod hp ha1 hap, one_pow]
  exact Nat.mod_eq_of_lt (by have := hp.1; omega)

private lemma negOne_mul_negOne (p : Nat) (hp : p ≥ 2) :
    fpMul p hp ⟨p - 1, by omega⟩ ⟨p - 1, by omega⟩ = ⟨1, by omega⟩ := by
  ext
  simp only [fpMul]
  have h : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
    zify [show 1 ≤ p by omega, show 2 ≤ p by omega]
    ring
  rw [h, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

private lemma fp_exists_inv {p : Nat} (hp : IsPrime p) (x : Fin p) (hx : x.val ≠ 0) :
    ∀ y : Fin p, ∃ c : Fin p, fpMul p hp.1 c x = y := by
  have hprime : Nat.Prime p := isPrime_to_natPrime hp
  have : Fact (Nat.Prime p) := ⟨hprime⟩
  intro y
  have hx0 : (x.val : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) h0
    omega
  let cZ : ZMod p := (y.val : ZMod p) * (x.val : ZMod p)⁻¹
  refine ⟨⟨cZ.val, cZ.val_lt⟩, ?_⟩
  ext
  simp only [fpMul]
  have hmul : ((cZ.val * x.val : ℕ) : ZMod p) = (y.val : ZMod p) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp only [cZ]
    rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]
  have hval := congr_arg ZMod.val hmul
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt y.isLt] at hval
  exact hval

/-! ### Vector and `vecSum` helpers -/

private lemma vecSmul_assoc (p : Nat) (hp : p ≥ 2) {n : Nat} (c₁ c₂ : Fin p) (v : Fin n → Fin p) :
    vecSmul p hp c₁ (vecSmul p hp c₂ v) = vecSmul p hp (fpMul p hp c₁ c₂) v := by
  funext i
  exact (fpMul_assoc p hp c₁ c₂ (v i)).symm

private lemma vecSmul_one (p : Nat) (hp : p ≥ 2) {n : Nat} (v : Fin n → Fin p) :
    vecSmul p hp ⟨1, by omega⟩ v = v := by
  funext i
  exact fpMul_one_left p hp (v i)

private lemma vecSmul_add (p : Nat) (hp : p ≥ 2) {n : Nat} (c : Fin p) (v w : Fin n → Fin p) :
    vecSmul p hp c (vecAdd p hp v w) = vecAdd p hp (vecSmul p hp c v) (vecSmul p hp c w) := by
  funext i
  exact fpMul_add p hp c (v i) (w i)

private lemma vecSum_val (p : Nat) (hp : p ≥ 2) {n : Nat} (k : Nat) (f : Nat → Fin n → Fin p)
    (i : Fin n) :
    (vecSum p hp k f i).val = (∑ j ∈ Finset.range k, (f j i).val) % p := by
  induction k with
  | zero => simp [vecSum, vecZero]
  | succ k ih =>
    simp only [vecSum, vecAdd, fpAdd, Finset.sum_range_succ, ih]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma vecSum_const (p : Nat) (hp : p ≥ 2) {n : Nat} (k : Nat) (v : Fin n → Fin p) :
    vecSum p hp k (fun _ => v) = vecSmul p hp ⟨k % p, Nat.mod_lt _ (by omega)⟩ v := by
  funext i
  ext
  rw [vecSum_val]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, vecSmul, fpMul]
  rw [Nat.mod_mul_mod]

private lemma vecSum_congr (p : Nat) (hp : p ≥ 2) {n : Nat} (k : Nat)
    (f g : Nat → Fin n → Fin p) (h : ∀ j < k, f j = g j) :
    vecSum p hp k f = vecSum p hp k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [vecSum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

private lemma vecSmul_vecSum (p : Nat) (hp : p ≥ 2) {n : Nat} (c : Fin p) (k : Nat)
    (f : Nat → Fin n → Fin p) :
    vecSmul p hp c (vecSum p hp k f) = vecSum p hp k (fun j => vecSmul p hp c (f j)) := by
  induction k with
  | zero =>
    funext i; ext; simp [vecSum, vecZero, vecSmul, fpMul]
  | succ k ih =>
    simp only [vecSum, vecSmul_add, ih]

private lemma act_vecZero {p n : Nat} {hp : IsPrime p} (M : DeltaModule p n hp)
    (a : Nat) (ha1 : 1 ≤ a) (hap : a < p) :
    M.act a ha1 hap (vecZero n p hp.1) = vecZero n p hp.1 := by
  have h0 : vecZero n p hp.1 = vecSmul p hp.1 ⟨0, by have := hp.1; omega⟩ (vecZero n p hp.1) := by
    funext i; ext; simp [vecZero, vecSmul, fpMul]
  rw [h0, M.act_smul]
  funext i; ext; simp [vecZero, vecSmul, fpMul]

private lemma act_vecSum {p n : Nat} {hp : IsPrime p} (M : DeltaModule p n hp)
    (a : Nat) (ha1 : 1 ≤ a) (hap : a < p) (k : Nat) (f : Nat → Fin n → Fin p) :
    M.act a ha1 hap (vecSum p hp.1 k f) = vecSum p hp.1 k (fun j => M.act a ha1 hap (f j)) := by
  induction k with
  | zero => exact act_vecZero M a ha1 hap
  | succ k ih => simp only [vecSum, M.act_add, ih]

/-! ### Part 1: Properties of `charProj` -/

private lemma charProj_inEigenspace {p n : Nat} {hp : IsPrime p}
    (M : DeltaModule p n hp) (r : Nat) (v : Fin n → Fin p) :
    InEigenspace M r (charProj M r v) := by
  intro a ha1 hap
  have hprime : Nat.Prime p := isPrime_to_natPrime hp
  have hp2 : p ≥ 2 := hp.1
  let s := (p - 1) - r % (p - 1)
  let negOne : Fin p := ⟨p - 1, by omega⟩
  unfold charProj
  dsimp only
  rw [M.act_smul, act_vecSum, vecSmul_assoc, fpMul_comm, ← vecSmul_assoc]
  congr 1
  rw [vecSmul_vecSum]
  funext i
  ext
  rw [vecSum_val, vecSum_val]
  -- Bijection on Finset.range (p - 1): j ↦ (a * (j + 1)) % p - 1
  have hbij :
      ∑ j ∈ Finset.range (p - 1),
        (M.act a ha1 hap (if hj : j < p - 1 then
          vecSmul p hp2 (fpPow p hp2 (j + 1) s) (M.act (j + 1) (Nat.succ_pos j) (by omega) v)
        else vecZero n p hp2) i).val =
      ∑ j ∈ Finset.range (p - 1),
        (vecSmul p hp2 (fpPow p hp2 a r) (if hj : j < p - 1 then
          vecSmul p hp2 (fpPow p hp2 (j + 1) s) (M.act (j + 1) (Nat.succ_pos j) (by omega) v)
        else vecZero n p hp2) i).val := by
    refine Finset.sum_bij (fun j _ => (a * (j + 1)) % p - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      have hpos : 0 < (a * (j + 1)) % p := by
        by_contra h0
        have hmod : (a * (j + 1)) % p = 0 := by omega
        have hdvd : p ∣ a * (j + 1) := Nat.dvd_of_mod_eq_zero hmod
        rcases hprime.dvd_mul.mp hdvd with h1 | h1
        · have := Nat.le_of_dvd (by omega) h1; omega
        · have := Nat.le_of_dvd (Nat.succ_pos j) h1; omega
      have hlt : (a * (j + 1)) % p < p := Nat.mod_lt _ (by omega)
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_range] at hj₁ hj₂
      have hpos1 : 0 < (a * (j₁ + 1)) % p := by
        by_contra h0
        have hmod : (a * (j₁ + 1)) % p = 0 := by omega
        rcases hprime.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
        · have := Nat.le_of_dvd (by omega) h1; omega
        · have := Nat.le_of_dvd (Nat.succ_pos j₁) h1; omega
      have hpos2 : 0 < (a * (j₂ + 1)) % p := by
        by_contra h0
        have hmod : (a * (j₂ + 1)) % p = 0 := by omega
        rcases hprime.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
        · have := Nat.le_of_dvd (by omega) h1; omega
        · have := Nat.le_of_dvd (Nat.succ_pos j₂) h1; omega
      have hmod_eq : (a * (j₁ + 1)) % p = (a * (j₂ + 1)) % p := by omega
      have : Fact (Nat.Prime p) := ⟨hprime⟩
      have ha0 : (a : ZMod p) ≠ 0 := by
        intro h0
        rw [ZMod.natCast_eq_zero_iff] at h0
        have := Nat.le_of_dvd (by omega) h0; omega
      have hzeq : ((a * (j₁ + 1) : ℕ) : ZMod p) = ((a * (j₂ + 1) : ℕ) : ZMod p) := by
        rw [← ZMod.natCast_mod, hmod_eq, ZMod.natCast_mod]
      push_cast at hzeq
      have hjz : ((j₁ + 1 : ℕ) : ZMod p) = ((j₂ + 1 : ℕ) : ZMod p) := by
        push_cast; exact mul_left_cancel₀ ha0 hzeq
      have hval := congr_arg ZMod.val hjz
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · intro b hb
      rw [Finset.mem_range] at hb
      have : Fact (Nat.Prime p) := ⟨hprime⟩
      have ha0 : (a : ZMod p) ≠ 0 := by
        intro h0
        rw [ZMod.natCast_eq_zero_iff] at h0
        have := Nat.le_of_dvd (by omega) h0; omega
      let xZ : ZMod p := ((b + 1 : ℕ) : ZMod p) * (a : ZMod p)⁻¹
      have hxZ0 : xZ ≠ 0 := by
        apply mul_ne_zero
        · intro h0
          rw [ZMod.natCast_eq_zero_iff] at h0
          have := Nat.le_of_dvd (Nat.succ_pos b) h0; omega
        · exact inv_ne_zero ha0
      have hxpos : 0 < xZ.val := Nat.pos_of_ne_zero (fun h => hxZ0 ((ZMod.val_eq_zero xZ).mp h))
      refine ⟨xZ.val - 1, Finset.mem_range.mpr (by have := xZ.val_lt; omega), ?_⟩
      have hmul : ((a * (xZ.val - 1 + 1) : ℕ) : ZMod p) = ((b + 1 : ℕ) : ZMod p) := by
        rw [Nat.sub_add_cancel hxpos, Nat.cast_mul, ZMod.natCast_zmod_val]
        dsimp only [xZ]
        rw [mul_comm, mul_assoc, inv_mul_cancel₀ ha0, mul_one]
      have hval := congr_arg ZMod.val hmul
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (show b + 1 < p by omega)] at hval
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      have hpos : 0 < (a * (j + 1)) % p := by
        by_contra h0
        have hmod : (a * (j + 1)) % p = 0 := by omega
        rcases hprime.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
        · have := Nat.le_of_dvd (by omega) h1; omega
        · have := Nat.le_of_dvd (Nat.succ_pos j) h1; omega
      have hlt : (a * (j + 1)) % p < p := Nat.mod_lt _ (by omega)
      have hj' : (a * (j + 1)) % p - 1 < p - 1 := by omega
      rw [dif_pos hj, dif_pos hj', M.act_smul, ← M.act_mul a (j + 1) ha1 hap (Nat.succ_pos j) (by omega) hpos hlt v]
      have hsub_add : (a * (j + 1)) % p - 1 + 1 = (a * (j + 1)) % p := by omega
      have hact_eq : M.act ((a * (j + 1)) % p - 1 + 1) (Nat.succ_pos _) (by omega) v =
          M.act ((a * (j + 1)) % p) hpos hlt v := by
        congr 1
      rw [hact_eq, vecSmul_assoc]
      have hcoeff : fpMul p hp2 (fpPow p hp2 a r) (fpPow p hp2 ((a * (j + 1)) % p - 1 + 1) s) =
          fpPow p hp2 (j + 1) s := by
        rw [hsub_add]
        ext
        simp only [fpMul, fpPow_val]
        have hmod_pow : ((a * (j + 1)) % p) ^ s % p = (a * (j + 1)) ^ s % p := by
          rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
        rw [hmod_pow, ← Nat.mul_mod, mul_pow, ← mul_assoc]
        have hsr : (a ^ r * a ^ s) % p = 1 := by
          have := congr_arg Fin.val (fpPow_s_add_r hp ha1 hap (r := r))
          simp only [fpMul, fpPow_val] at this
          rw [← Nat.mul_mod, mul_comm] at this
          exact this
        rw [Nat.mul_mod, hsr, one_mul, Nat.mod_mod]
      rw [hcoeff]
  rw [hbij]

private lemma charProj_fix {p n : Nat} {hp : IsPrime p}
    (M : DeltaModule p n hp) (r : Nat) (v : Fin n → Fin p)
    (hv : InEigenspace M r v) :
    charProj M r v = v := by
  have hp2 : p ≥ 2 := hp.1
  unfold charProj
  dsimp only
  have hsum : vecSum p hp2 (p - 1) (fun j =>
      if hj : j < p - 1 then
        vecSmul p hp2 (fpPow p hp2 (j + 1) ((p - 1) - r % (p - 1)))
          (M.act (j + 1) (Nat.succ_pos j) (by omega) v)
      else vecZero n p hp2) =
      vecSum p hp2 (p - 1) (fun _ => v) := by
    refine vecSum_congr p hp2 (p - 1) _ _ (fun j hj => ?_)
    rw [dif_pos hj, hv (j + 1) (Nat.succ_pos j) (by omega), vecSmul_assoc,
      fpPow_s_add_r hp (Nat.succ_pos j) (by omega), vecSmul_one]
  rw [hsum, vecSum_const, vecSmul_assoc]
  have hmod : (⟨(p - 1) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = ⟨p - 1, by omega⟩ := by
    ext; exact Nat.mod_eq_of_lt (by omega)
  rw [hmod, negOne_mul_negOne p hp2, vecSmul_one]

/-! ### Part 2: Equivalence of Theorem 1.1 and Theorem 1.2 -/

private lemma charProj_add {p n : Nat} {hp : IsPrime p}
    (M : DeltaModule p n hp) (r : Nat) (v w : Fin n → Fin p) :
    charProj M r (vecAdd p hp.1 v w) = vecAdd p hp.1 (charProj M r v) (charProj M r w) := by
  have hp2 : p ≥ 2 := hp.1
  unfold charProj
  dsimp only
  rw [← vecSmul_add]
  congr 1
  have hsum_add : ∀ (k : Nat) (f g : Nat → Fin n → Fin p),
      vecSum p hp2 k (fun j => vecAdd p hp2 (f j) (g j)) =
      vecAdd p hp2 (vecSum p hp2 k f) (vecSum p hp2 k g) := by
    intro k f g
    funext i; ext
    rw [vecSum_val]
    simp only [vecAdd, fpAdd, vecSum_val]
    rw [← Nat.add_mod, ← Finset.sum_add_distrib]
    have hmod_sum : ∀ (s : Finset ℕ) (a b : ℕ → ℕ),
        (∑ j ∈ s, (a j + b j) % p) % p = (∑ j ∈ s, (a j + b j)) % p := by
      intro s a b
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, Nat.add_mod, Nat.mod_mod, ih, ← Nat.add_mod]
    exact hmod_sum _ _ _
  rw [← hsum_add]
  refine vecSum_congr p hp2 (p - 1) _ _ (fun j hj => ?_)
  rw [dif_pos hj, dif_pos hj, dif_pos hj, M.act_add, vecSmul_add]

private lemma charProj_smul {p n : Nat} {hp : IsPrime p}
    (M : DeltaModule p n hp) (r : Nat) (c : Fin p) (v : Fin n → Fin p) :
    charProj M r (vecSmul p hp.1 c v) = vecSmul p hp.1 c (charProj M r v) := by
  have hp2 : p ≥ 2 := hp.1
  unfold charProj
  dsimp only
  rw [vecSmul_assoc, fpMul_comm, ← vecSmul_assoc]
  congr 1
  rw [vecSmul_vecSum]
  refine vecSum_congr p hp2 (p - 1) _ _ (fun j hj => ?_)
  rw [dif_pos hj, dif_pos hj, M.act_smul, vecSmul_assoc, fpMul_comm, ← vecSmul_assoc]

private lemma charProj_act {p n : Nat} {hp : IsPrime p}
    (M : DeltaModule p n hp) (r : Nat) (a : Nat) (ha1 : 1 ≤ a) (hap : a < p)
    (v : Fin n → Fin p) :
    charProj M r (M.act a ha1 hap v) = M.act a ha1 hap (charProj M r v) := by
  have hp2 : p ≥ 2 := hp.1
  have hprime : Nat.Prime p := isPrime_to_natPrime hp
  unfold charProj
  dsimp only
  rw [M.act_smul, act_vecSum]
  congr 1
  refine vecSum_congr p hp2 (p - 1) _ _ (fun j hj => ?_)
  rw [dif_pos hj, dif_pos hj, M.act_smul]
  congr 1
  have hpos : 0 < (a * (j + 1)) % p := by
    by_contra h0
    have hmod : (a * (j + 1)) % p = 0 := by omega
    rcases hprime.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
    · have := Nat.le_of_dvd (by omega) h1; omega
    · have := Nat.le_of_dvd (Nat.succ_pos j) h1; omega
  have hlt : (a * (j + 1)) % p < p := Nat.mod_lt _ (by omega)
  have hpos' : 0 < ((j + 1) * a) % p := by rwa [Nat.mul_comm]
  have hlt' : ((j + 1) * a) % p < p := by rwa [Nat.mul_comm]
  rw [← M.act_mul (j + 1) a (Nat.succ_pos j) (by omega) ha1 hap hpos' hlt' v,
    ← M.act_mul a (j + 1) ha1 hap (Nat.succ_pos j) (by omega) hpos hlt v]
  congr 1
  rw [Nat.mul_comm]

private lemma artinIso_eigenspace_iff {p m n : Nat} {hp : IsPrime p}
    {A : DeltaModule p m hp} {G : DeltaModule p n hp} (r : Nat)
    (θ : ArtinIso A G) :
    HasNonzeroEigenspace A r ↔ HasNonzeroEigenspace G r := by
  have hp2 : p ≥ 2 := hp.1
  have htoZero : θ.toFun (vecZero m p hp2) = vecZero n p hp2 := by
    have h0 : vecZero m p hp2 = vecSmul p hp2 ⟨0, by omega⟩ (vecZero m p hp2) := by
      funext i; ext; simp [vecZero, vecSmul, fpMul]
    rw [h0, θ.map_smul]
    funext i; ext; simp [vecZero, vecSmul, fpMul]
  constructor
  · rintro ⟨v, hv0, hve⟩
    refine ⟨θ.toFun v, ?_, ?_⟩
    · intro h0
      apply hv0
      have := congr_arg θ.invFun h0
      rw [θ.left_inv, ← htoZero, θ.left_inv] at this
      exact this
    · intro a ha1 hap
      rw [← θ.map_act, hve a ha1 hap, θ.map_smul]
  · rintro ⟨w, hw0, hwe⟩
    refine ⟨θ.invFun w, ?_, ?_⟩
    · intro h0
      apply hw0
      have := congr_arg θ.toFun h0
      rw [θ.right_inv, htoZero] at this
      exact this
    · intro a ha1 hap
      have h1 : θ.toFun (A.act a ha1 hap (θ.invFun w)) =
          θ.toFun (vecSmul p hp2 (fpPow p hp2 a r) (θ.invFun w)) := by
        rw [θ.map_act, θ.right_inv, hwe a ha1 hap, θ.map_smul, θ.right_inv]
      have := congr_arg θ.invFun h1
      rwa [θ.left_inv, θ.left_inv] at this

private lemma eigenspace_iff_quotient {p n : Nat} {hp : IsPrime p}
    (G : DeltaModule p n hp) (r : Nat) :
    HasNonzeroEigenspace G r ↔ HasDegreePQuotient G r := by
  have hp2 : p ≥ 2 := hp.1
  constructor
  · rintro ⟨v, hv0, hve⟩
    have hex : ∃ i₀ : Fin n, (v i₀).val ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv0
      funext i
      ext
      exact hall i
    rcases hex with ⟨i₀, hi₀⟩
    refine ⟨fun w => charProj G r w i₀, ?_, ?_, ?_, ?_⟩
    · intro w₁ w₂
      dsimp only
      rw [charProj_add]; rfl
    · intro c w
      dsimp only
      rw [charProj_smul]; rfl
    · intro y
      rcases fp_exists_inv hp (v i₀) hi₀ y with ⟨c, hc⟩
      refine ⟨vecSmul p hp2 c v, ?_⟩
      dsimp only
      rw [charProj_smul, charProj_fix G r v hve]
      exact hc
    · intro a ha1 hap w
      dsimp only
      rw [charProj_act, charProj_inEigenspace G r w a ha1 hap]
      rfl
  · rintro ⟨ψ, hadd, hsmul, hsurj, hact⟩
    rcases hsurj ⟨1, by omega⟩ with ⟨w, hw⟩
    refine ⟨charProj G r w, ?_, charProj_inEigenspace G r w⟩
    have hψ0 : ψ (vecZero n p hp2) = ⟨0, by omega⟩ := by
      have h0 : vecZero n p hp2 = vecSmul p hp2 ⟨0, by omega⟩ (vecZero n p hp2) := by
        funext i; ext; simp [vecZero, vecSmul, fpMul]
      rw [h0, hsmul]
      ext; simp [fpMul]
    have hψsum : ∀ (k : Nat) (f : Nat → Fin n → Fin p),
        (ψ (vecSum p hp2 k f)).val = (∑ j ∈ Finset.range k, (ψ (f j)).val) % p := by
      intro k f
      induction k with
      | zero => simp [vecSum, hψ0]
      | succ k ih =>
        simp only [vecSum, hadd, fpAdd, Finset.sum_range_succ, ih]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hψv : ψ (charProj G r w) = ⟨1, by omega⟩ := by
      unfold charProj
      rw [hsmul]
      have hinner : ψ (vecSum p hp2 (p - 1) (fun j =>
          if hj : j < p - 1 then
            vecSmul p hp2 (fpPow p hp2 (j + 1) ((p - 1) - r % (p - 1)))
              (G.act (j + 1) (Nat.succ_pos j) (by omega) w)
          else vecZero n p hp2)) = ⟨p - 1, by omega⟩ := by
        ext
        rw [hψsum]
        have hterm : ∀ j ∈ Finset.range (p - 1),
            (ψ (if hj : j < p - 1 then
              vecSmul p hp2 (fpPow p hp2 (j + 1) ((p - 1) - r % (p - 1)))
                (G.act (j + 1) (Nat.succ_pos j) (by omega) w)
            else vecZero n p hp2)).val = 1 := by
          intro j hj
          rw [Finset.mem_range] at hj
          rw [dif_pos hj, hsmul, hact, ← fpMul_assoc,
            fpPow_s_add_r hp (Nat.succ_pos j) (by omega), fpMul_one_left, hw]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hinner, negOne_mul_negOne p hp2]
    intro hzero
    rw [hzero, hψ0] at hψv
    have h10 := congr_arg Fin.val hψv
    simp at h10

end OMA.S_mo_374992

theorem OMA.solution : type_of% @OMA.S_mo_374992.main :=
  ⟨fun _ _ _ M r v => ⟨OMA.S_mo_374992.charProj_inEigenspace M r v,
      OMA.S_mo_374992.charProj_fix M r v⟩,
   fun _ _ _ _ _ G r θ =>
     (OMA.S_mo_374992.artinIso_eigenspace_iff r θ).trans
       (OMA.S_mo_374992.eigenspace_iff_quotient G r)⟩
