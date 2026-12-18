import OMAStatements.S_mo_369136
import Mathlib.Tactic.Ring

open OMA.S_mo_369136

private lemma natFact_dvd_of_le {a b : ℕ} (h : a ≤ b) : natFact a ∣ natFact b := by
  induction h with
  | refl => exact dvd_refl _
  | @step m _ ih =>
    exact dvd_trans ih (dvd_mul_left (natFact m) (m + 1))

private lemma pow_mul_natFact_dvd_natFact_mul (p m : ℕ) (hp : 2 ≤ p) :
    p ^ m * natFact m ∣ natFact (p * m) := by
  induction m with
  | zero => simp [natFact]
  | succ m ih =>
    have hpos : 1 ≤ p * (m + 1) := Nat.mul_pos (by omega) (Nat.succ_pos m)
    have hpm : p * m ≤ p * (m + 1) - 1 := by
      have : p * (m + 1) = p * m + p := by ring
      omega
    have hfact_step : natFact (p * (m + 1)) = (p * (m + 1)) * natFact (p * (m + 1) - 1) := by
      cases h : p * (m + 1) with
      | zero => omega
      | succ k => simp [natFact]
    have hdvd1 : natFact (p * m) ∣ natFact (p * (m + 1) - 1) := natFact_dvd_of_le hpm
    have hdvd2 : p ^ m * natFact m ∣ natFact (p * (m + 1) - 1) := dvd_trans ih hdvd1
    have hmul : (p * (m + 1)) * (p ^ m * natFact m) ∣ (p * (m + 1)) * natFact (p * (m + 1) - 1) :=
      mul_dvd_mul_left (p * (m + 1)) hdvd2
    rw [← hfact_step] at hmul
    have heq : p ^ (m + 1) * natFact (m + 1) = (p * (m + 1)) * (p ^ m * natFact m) := by
      simp [natFact, pow_succ]
      ring
    rwa [heq]

private lemma legendre_parts (p : ℕ) (hp : 2 ≤ p) :
    ∀ k : ℕ,
      (p - 1) * legVal p k + digitSum p k = k ∧
      p ^ legVal p k ∣ natFact k ∧
      (0 < k → 1 ≤ digitSum p k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k = 0
    · subst hk
      rw [legVal, digitSum]
      simp [natFact]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hdiv_lt : k / p < k := Nat.div_lt_self hkpos (by omega)
      rcases ih (k / p) hdiv_lt with ⟨hsum, hdvd, hpos_ds⟩
      have hleg : legVal p k = k / p + legVal p (k / p) := by
        rw [legVal, if_pos ⟨hp, hkpos⟩]
      have hds : digitSum p k = k % p + digitSum p (k / p) := by
        rw [digitSum, if_pos ⟨hp, hkpos⟩]
      refine ⟨?_, ?_, ?_⟩
      · rw [hleg, hds]
        have hdm : p * (k / p) + k % p = k := Nat.div_add_mod k p
        have hp1 : p - 1 + 1 = p := by omega
        calc
          (p - 1) * (k / p + legVal p (k / p)) + (k % p + digitSum p (k / p))
              = (p - 1) * (k / p) + k % p + ((p - 1) * legVal p (k / p) + digitSum p (k / p)) := by ring
          _ = (p - 1) * (k / p) + k % p + k / p := by rw [hsum]
          _ = (p - 1 + 1) * (k / p) + k % p := by ring
          _ = p * (k / p) + k % p := by rw [hp1]
          _ = k := hdm
      · rw [hleg, pow_add]
        have h1 : p ^ (k / p) * p ^ legVal p (k / p) ∣ p ^ (k / p) * natFact (k / p) :=
          mul_dvd_mul_left _ hdvd
        have h2 : p ^ (k / p) * natFact (k / p) ∣ natFact (p * (k / p)) :=
          pow_mul_natFact_dvd_natFact_mul p (k / p) hp
        have h3 : natFact (p * (k / p)) ∣ natFact k :=
          natFact_dvd_of_le (Nat.mul_div_le k p)
        exact dvd_trans h1 (dvd_trans h2 h3)
      · intro _
        rw [hds]
        by_cases hmod : k % p = 0
        · have hdiv_pos : 0 < k / p := by
            have hle : p ≤ k := by
              by_contra hlt
              have : k % p = k := Nat.mod_eq_of_lt (by omega)
              omega
            exact Nat.div_pos hle (by omega)
          have := hpos_ds hdiv_pos
          omega
        · omega

private lemma legVal_two_pow (r : ℕ) : legVal 2 (2 ^ r) = 2 ^ r - 1 := by
  induction r with
  | zero =>
    rw [legVal]
    simp [legVal]
  | succ r ih =>
    have hpos : 0 < 2 ^ (r + 1) := Nat.pow_pos (by decide)
    rw [legVal, if_pos ⟨by decide, hpos⟩]
    have hdiv : 2 ^ (r + 1) / 2 = 2 ^ r := by
      rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
    rw [hdiv, ih]
    have hge : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
    omega

private lemma matMul_go_dvd {m k n : ℕ} (d : ℤ) (A : Fin m → Fin k → ℤ) (B : Fin k → Fin n → ℤ)
    (i : Fin m) (j : Fin n) (h : ∀ t : Fin k, d ∣ A i t * B t j) :
    ∀ t : ℕ, d ∣ matMul.go A B i j t := by
  intro t
  induction t with
  | zero => exact dvd_zero d
  | succ t ih =>
    simp only [matMul.go]
    split
    · next ht => exact Int.dvd_add ih (h ⟨t, ht⟩)
    · exact ih

private lemma matMul_dvd_of_inIdeal {m k n : ℕ} {M d0 : ℤ}
    (hM : M ∣ d0 * d0) {A : Fin m → Fin k → ℤ} {B : Fin k → Fin n → ℤ}
    (hA : matInIdeal d0 A) (hB : matInIdeal d0 B) (i : Fin m) (j : Fin n) :
    M ∣ matMul A B i j := by
  apply matMul_go_dvd
  intro t
  exact dvd_trans hM (mul_dvd_mul (hA i t) (hB t j))

private lemma matVec_sub_add_dvd {d c : ℕ} {M d0 : ℤ}
    (hM : M ∣ d0 * d0) {A : Fin c → Fin d → ℤ} {Y : Fin d → Fin c → ℤ}
    (hA : matInIdeal d0 A) (hY : matInIdeal d0 Y)
    (u : Fin d → ℤ) (v : Fin c → ℤ) (i : Fin c) :
    M ∣ (matVec A u i - matVec A (fun j => u j + matVec Y v j) i) := by
  have hYvec : ∀ j : Fin d, d0 ∣ matVec Y v j := by
    intro j
    apply matMul_go_dvd
    intro t
    exact dvd_mul_of_dvd_left (hY j t) _
  have hgo : ∀ t : ℕ,
      M ∣ (matMul.go A (fun s (_ : Fin 1) => u s) i ⟨0, by decide⟩ t -
           matMul.go A (fun s (_ : Fin 1) => u s + matVec Y v s) i ⟨0, by decide⟩ t) := by
    intro t
    induction t with
    | zero => exact dvd_zero M
    | succ t ih =>
      simp only [matMul.go]
      split
      · next ht =>
        have hterm : M ∣ A i ⟨t, ht⟩ * matVec Y v ⟨t, ht⟩ :=
          dvd_trans hM (mul_dvd_mul (hA i ⟨t, ht⟩) (hYvec ⟨t, ht⟩))
        have heq :
            (matMul.go A (fun s (_ : Fin 1) => u s) i ⟨0, by decide⟩ t + A i ⟨t, ht⟩ * u ⟨t, ht⟩) -
            (matMul.go A (fun s (_ : Fin 1) => u s + matVec Y v s) i ⟨0, by decide⟩ t +
              A i ⟨t, ht⟩ * (u ⟨t, ht⟩ + matVec Y v ⟨t, ht⟩))
            = (matMul.go A (fun s (_ : Fin 1) => u s) i ⟨0, by decide⟩ t -
               matMul.go A (fun s (_ : Fin 1) => u s + matVec Y v s) i ⟨0, by decide⟩ t)
              - A i ⟨t, ht⟩ * matVec Y v ⟨t, ht⟩ := by ring
        rw [heq]
        exact Int.dvd_sub ih hterm
      · exact ih
  exact hgo d

private lemma matVec_basis {d c : ℕ} (A : Fin c → Fin d → ℤ) (i : Fin c) (j : Fin d) :
    matVec A (fun s => if s = j then 1 else 0) i = A i j := by
  have hgo : ∀ t : ℕ,
      matMul.go A (fun s (_ : Fin 1) => if s = j then 1 else 0) i ⟨0, by decide⟩ t =
        if j.1 < t then A i j else 0 := by
    intro t
    induction t with
    | zero => simp [matMul.go]
    | succ t ih =>
      simp only [matMul.go]
      split
      · next ht =>
        rw [ih]
        by_cases hjt : j.1 = t
        · have heq : (⟨t, ht⟩ : Fin d) = j := Fin.ext hjt.symm
          rw [if_pos heq, if_neg (by omega), if_pos (by omega), heq]
          ring
        · have hne : (⟨t, ht⟩ : Fin d) ≠ j := fun h => hjt (congrArg Fin.val h).symm
          rw [if_neg hne]
          by_cases hlt : j.1 < t
          · rw [if_pos hlt, if_pos (by omega)]; ring
          · rw [if_neg hlt, if_neg (by omega)]; ring
      · next ht =>
        rw [ih]
        have hlt1 : j.1 < t := Nat.lt_of_lt_of_le j.2 (Nat.le_of_not_lt ht)
        rw [if_pos hlt1, if_pos (by omega)]
  simpa [matVec, matMul, j.2] using hgo d

private lemma matVec_sub_dvd_of_matModEq {d c : ℕ} {M : ℤ} {A B : Fin c → Fin d → ℤ}
    (hAB : matModEq M A B) (u : Fin d → ℤ) (i : Fin c) :
    M ∣ (matVec A u i - matVec B u i) := by
  have hgo : ∀ t : ℕ,
      M ∣ (matMul.go A (fun s (_ : Fin 1) => u s) i ⟨0, by decide⟩ t -
           matMul.go B (fun s (_ : Fin 1) => u s) i ⟨0, by decide⟩ t) := by
    intro t
    induction t with
    | zero => exact dvd_zero M
    | succ t ih =>
      simp only [matMul.go]
      split
      · next ht =>
        have hterm : M ∣ (A i ⟨t, ht⟩ - B i ⟨t, ht⟩) * u ⟨t, ht⟩ :=
          dvd_mul_of_dvd_left (hAB i ⟨t, ht⟩) _
        have heq :
            (matMul.go A (fun s (_ : Fin 1) => u s) i ⟨0, by decide⟩ t + A i ⟨t, ht⟩ * u ⟨t, ht⟩) -
            (matMul.go B (fun s (_ : Fin 1) => u s) i ⟨0, by decide⟩ t + B i ⟨t, ht⟩ * u ⟨t, ht⟩)
            = (matMul.go A (fun s (_ : Fin 1) => u s) i ⟨0, by decide⟩ t -
               matMul.go B (fun s (_ : Fin 1) => u s) i ⟨0, by decide⟩ t)
              + (A i ⟨t, ht⟩ - B i ⟨t, ht⟩) * u ⟨t, ht⟩ := by ring
        rw [heq]
        exact Int.dvd_add ih hterm
      · exact ih
  exact hgo d

theorem OMA.solution : type_of% @OMA.S_mo_369136.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p k hp
    exact legendre_parts p hp k
  · intro p n hpn
    rcases hpn with ⟨hp, hn⟩ | ⟨rfl, hn⟩
    · have hle : ∀ k : ℕ, 2 * legVal p k ≤ k := by
        intro k
        have h1 := (legendre_parts p (by omega) k).1
        have h2 : 2 * legVal p k ≤ (p - 1) * legVal p k :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      refine ⟨fun k => ?_, fun m => ⟨2 * m, fun k hk => ?_⟩⟩
      · have := hle k
        have : k ≤ n * k := Nat.le_mul_of_pos_left k (by omega)
        omega
      · have := hle k
        have : k ≤ n * k := Nat.le_mul_of_pos_left k (by omega)
        omega
    · have hle : ∀ k : ℕ, legVal 2 k ≤ k := by
        intro k
        have h1 := (legendre_parts 2 (by decide) k).1
        omega
      refine ⟨fun k => ?_, fun m => ⟨m, fun k hk => ?_⟩⟩
      · have := hle k
        have : 2 * k ≤ n * k := Nat.mul_le_mul_right k hn
        omega
      · have := hle k
        have : 2 * k ≤ n * k := Nat.mul_le_mul_right k hn
        omega
  · refine ⟨legVal_two_pow, ?_⟩
    intro m hm ⟨K, hK⟩
    have hle : K ≤ 2 ^ K := le_of_lt (Nat.lt_two_pow_self)
    have h1 := hK (2 ^ K) hle
    rw [legVal_two_pow K] at h1
    have hpos : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by decide)
    omega
  · intro d c M d0 E hM ⟨hX, hY, hA, hZ⟩
    have hXX : ∀ i j, M ∣ matMul E.X E.X i j := matMul_dvd_of_inIdeal hM hX hX
    have hYA : ∀ i j, M ∣ matMul E.Y E.A i j := matMul_dvd_of_inIdeal hM hY hA
    have hXY : ∀ i j, M ∣ matMul E.X E.Y i j := matMul_dvd_of_inIdeal hM hX hY
    have hYZ : ∀ i j, M ∣ matMul E.Y E.Z i j := matMul_dvd_of_inIdeal hM hY hZ
    have hAX : ∀ i j, M ∣ matMul E.A E.X i j := matMul_dvd_of_inIdeal hM hA hX
    have hZA : ∀ i j, M ∣ matMul E.Z E.A i j := matMul_dvd_of_inIdeal hM hZ hA
    have hAY : ∀ i j, M ∣ matMul E.A E.Y i j := matMul_dvd_of_inIdeal hM hA hY
    have hZZ : ∀ i j, M ∣ matMul E.Z E.Z i j := matMul_dvd_of_inIdeal hM hZ hZ
    constructor
    · rintro ⟨h1, _, _, h4⟩
      refine ⟨fun i j => ?_, fun i j => ?_⟩
      · have hsub := Int.dvd_sub (Int.dvd_sub (h1 i j) (hXX i j)) (hYA i j)
        have heq : 2 * E.X i j + matMul E.X E.X i j + matMul E.Y E.A i j - E.X i j -
            matMul E.X E.X i j - matMul E.Y E.A i j = E.X i j - 0 := by ring
        rwa [heq] at hsub
      · have hsub := Int.dvd_sub (Int.dvd_add (hAY i j) (hZZ i j)) (h4 i j)
        have heq : matMul E.A E.Y i j + matMul E.Z E.Z i j -
            (matMul E.A E.Y i j + matMul E.Z E.Z i j - E.Z i j) = E.Z i j - 0 := by ring
        rwa [heq] at hsub
    · rintro ⟨hX0, hZ0⟩
      refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
      · have hadd := Int.dvd_add (Int.dvd_add (hX0 i j) (hXX i j)) (hYA i j)
        have heq : E.X i j - 0 + matMul E.X E.X i j + matMul E.Y E.A i j =
            2 * E.X i j + matMul E.X E.X i j + matMul E.Y E.A i j - E.X i j := by ring
        rwa [heq] at hadd
      · have hadd := Int.dvd_add (hXY i j) (hYZ i j)
        have heq : matMul E.X E.Y i j + matMul E.Y E.Z i j =
            E.Y i j + matMul E.X E.Y i j + matMul E.Y E.Z i j - E.Y i j := by ring
        rwa [heq] at hadd
      · have hadd := Int.dvd_add (hAX i j) (hZA i j)
        have heq : matMul E.A E.X i j + matMul E.Z E.A i j =
            E.A i j + matMul E.A E.X i j + matMul E.Z E.A i j - E.A i j := by ring
        rwa [heq] at hadd
      · have hsub := Int.dvd_sub (Int.dvd_add (hAY i j) (hZZ i j)) (hZ0 i j)
        have heq : matMul E.A E.Y i j + matMul E.Z E.Z i j - (E.Z i j - 0) =
            matMul E.A E.Y i j + matMul E.Z E.Z i j - E.Z i j := by ring
        rwa [heq] at hsub
  · intro d c M d0 A B Y hM hA hY
    refine ⟨fun u v i => matVec_sub_add_dvd hM hA hY u v i, ?_⟩
    constructor
    · intro h i j
      have h1 := h (fun s => if s = j then 1 else 0) i
      rwa [matVec_basis A i j, matVec_basis B i j] at h1
    · intro h u i
      exact matVec_sub_dvd_of_matModEq h u i
  · intro c A B
    funext i j
    exact Fin.elim0 j
  · intro d A B
    funext i
    exact Fin.elim0 i
