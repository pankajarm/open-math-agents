import OMAStatements.S_mo_459834
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OMA.S_mo_459834

private lemma sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

private lemma sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private lemma sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    ring

private lemma sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    ring

private lemma sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    ring

private lemma sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    ring

private lemma sumFin_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    symm
    exact sumFin_zero n
  | succ m ih =>
    simp only [sumFin]
    rw [ih, ← sumFin_add]

private lemma sumFin_single {n : Nat} (a : Fin n) (f : Fin n → Int) :
    sumFin n (fun i => if i = a then f i else 0) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [sumFin]
    by_cases ha : a = ⟨n, Nat.lt_succ_self n⟩
    · subst ha
      have h0 : sumFin n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then f i.castSucc else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero n
        · intro i
          have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro h
            have := congrArg Fin.val h
            simp at this
            omega
          simp [hne]
      rw [h0]
      simp
    · have ha_lt : a.val < n := by
        have := a.isLt
        have hne : a.val ≠ n := fun h => ha (Fin.ext h)
        omega
      let a' : Fin n := ⟨a.val, ha_lt⟩
      have ha_eq : a = a'.castSucc := Fin.ext rfl
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ a := fun h => ha h.symm
      rw [if_neg hne_last, add_zero]
      rw [sumFin_congr (g := fun i : Fin n => if i = a' then f i.castSucc else 0)]
      · exact ih a' (fun i => f i.castSucc)
      · intro i
        have : (i.castSucc = a) ↔ (i = a') := by
          rw [ha_eq]
          constructor
          · intro h; exact Fin.castSucc_inj.mp h
          · intro h; subst h; rfl
        simp [this]

private lemma sumFin_eq_single_of_zero {n : Nat} (a : Fin n) (f : Fin n → Int)
    (h : ∀ i, i ≠ a → f i = 0) : sumFin n f = f a := by
  rw [sumFin_congr (g := fun i => if i = a then f i else 0)]
  · exact sumFin_single a f
  · intro i
    by_cases hi : i = a
    · simp [hi]
    · simp [hi, h i hi]

private lemma matMul_assoc {n : Nat} (A B C : Mat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc
    sumFin n (fun k => sumFin n (fun r => A i r * B r k) * C k j)
        = sumFin n (fun k => sumFin n (fun r => (A i r * B r k) * C k j)) := by
          apply sumFin_congr; intro k; rw [← sumFin_mul_right]
    _ = sumFin n (fun r => sumFin n (fun k => A i r * (B r k * C k j))) := by
          rw [sumFin_comm]; apply sumFin_congr; intro r; apply sumFin_congr; intro k; ring
    _ = sumFin n (fun r => A i r * sumFin n (fun k => B r k * C k j)) := by
          apply sumFin_congr; intro r; rw [sumFin_mul_left]

private lemma matTrace_mul_comm {n : Nat} (A B : Mat n) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  simp only [matTrace, matMul]
  rw [sumFin_comm]
  apply sumFin_congr; intro i; apply sumFin_congr; intro j; ring

private lemma matTrace_sub {n : Nat} (A B : Mat n) :
    matTrace (fun i j => A i j - B i j) = matTrace A - matTrace B :=
  sumFin_sub _ _

private lemma part1a :
    ∀ (n : Nat) (x Y Z : Mat n),
      IsStrictlyUpper x → IsStrictlyLower Y → IsUpper Z →
      matTrace (matMul Z (springerDiff x Y)) = matTrace (matMul (matBracket Z x) Y) := by
  intro n x Y Z _ _ hZ
  have hproj : matTrace (matMul Z (springerDiff x Y)) = matTrace (matMul Z (matBracket x Y)) := by
    simp only [matTrace, matMul, springerDiff, projLowerWeak]
    apply sumFin_congr; intro i
    apply sumFin_congr; intro k
    by_cases hik : i.val ≤ k.val
    · simp [hik]
    · have hki : k.val < i.val := by omega
      simp [hik, hZ i k hki]
  rw [hproj]
  have h1 : matTrace (matMul Z (matBracket x Y)) =
      matTrace (matMul Z (matMul x Y)) - matTrace (matMul Z (matMul Y x)) := by
    simp only [matTrace, matMul, matBracket]
    rw [← sumFin_sub]
    apply sumFin_congr; intro i
    rw [← sumFin_sub]
    apply sumFin_congr; intro k
    ring
  have h2 : matTrace (matMul (matBracket Z x) Y) =
      matTrace (matMul (matMul Z x) Y) - matTrace (matMul (matMul x Z) Y) := by
    simp only [matTrace, matMul, matBracket]
    rw [← sumFin_sub]
    apply sumFin_congr; intro i
    rw [← sumFin_sub]
    apply sumFin_congr; intro k
    ring
  rw [h1, h2, matMul_assoc Z x Y]
  have h3 : matTrace (matMul Z (matMul Y x)) = matTrace (matMul (matMul x Z) Y) := by
    rw [← matMul_assoc Z Y x, matTrace_mul_comm (matMul Z Y) x, ← matMul_assoc x Z Y]
  rw [h3]

private lemma part1b :
    ∀ (n : Nat) (x Y : Mat n),
      IsStrictlyUpper x → IsStrictlyLower Y →
      (InSpringerTangent x Y ↔
        ∀ Z : Mat n, IsUpper Z → matTrace (matMul (matBracket Z x) Y) = 0) := by
  intro n x Y hx hY
  constructor
  · rintro ⟨_, hdiff⟩ Z hZ
    rw [← part1a n x Y Z hx hY hZ, hdiff]
    simp only [matTrace, matMul, matZero, mul_zero, sumFin_zero]
  · intro hall
    refine ⟨hY, ?_⟩
    funext i j
    by_cases hji : j.val ≤ i.val
    · have hZ : IsUpper (elemMat j i) := by
        intro a b hba
        simp only [elemMat]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; omega
        · rfl
      have htr := hall (elemMat j i) hZ
      rw [← part1a n x Y (elemMat j i) hx hY hZ] at htr
      have heval : matTrace (matMul (elemMat j i) (springerDiff x Y)) = springerDiff x Y i j := by
        simp only [matTrace, matMul, elemMat]
        rw [sumFin_eq_single_of_zero j]
        · rw [sumFin_eq_single_of_zero i]
          · simp
          · intro k hk; simp [hk]
        · intro a ha
          rw [sumFin_congr (g := fun _ => 0)]
          · exact sumFin_zero n
          · intro k; simp [ha]
      rw [heval] at htr
      exact htr
    · simp [springerDiff, projLowerWeak, hji, matZero]

private lemma part2 :
    ∀ (n : Nat) (x y : Mat n),
      IsStrictlyUpper x → IsBorelConjugate x y →
      ∀ (i : Fin n) (hi : i.val + 1 < n),
        (y i ⟨i.val + 1, hi⟩ = 0 ↔ x i ⟨i.val + 1, hi⟩ = 0) := by
  intro n x y hx ⟨b, bInv, hb, hbInv, hbbInv, _, hconj⟩ i hi
  have hdiag : ∀ a : Fin n, b a a * bInv a a = 1 := by
    intro a
    have h := congrFun (congrFun hbbInv a) a
    simp only [matMul, matId, ite_true] at h
    rw [sumFin_eq_single_of_zero a] at h
    · exact h
    · intro k hk
      by_cases hka : k.val < a.val
      · rw [hb a k hka, zero_mul]
      · have hak : a.val < k.val := by
          have : k.val ≠ a.val := fun heq => hk (Fin.ext heq)
          omega
        rw [hbInv k a hak, mul_zero]
  have hb_ne : b i i ≠ 0 := by
    intro h0; have := hdiag i; rw [h0, zero_mul] at this; omega
  let i1 : Fin n := ⟨i.val + 1, hi⟩
  have hbInv_ne : bInv i1 i1 ≠ 0 := by
    intro h0; have := hdiag i1; rw [h0, mul_zero] at this; omega
  have hy_eq : y i i1 = b i i * x i i1 * bInv i1 i1 := by
    rw [← hconj]
    simp only [matMul]
    rw [sumFin_eq_single_of_zero i1]
    · congr 1
      rw [sumFin_eq_single_of_zero i]
      · intro k hk
        by_cases hki : k.val < i.val
        · rw [hb i k hki, zero_mul]
        · have hik : i1.val ≤ k.val := by
            have : k.val ≠ i.val := fun heq => hk (Fin.ext heq)
            show i.val + 1 ≤ k.val; omega
          rw [hx k i1 hik, mul_zero]
    · intro r hr
      by_cases hri1 : i1.val < r.val
      · rw [hbInv r i1 hri1, mul_zero]
      · have hri : r.val ≤ i.val := by
          have : r.val ≠ i1.val := fun heq => hr (Fin.ext heq)
          have : i1.val = i.val + 1 := rfl
          omega
        have hzero : sumFin n (fun k => b i k * x k r) = 0 := by
          rw [sumFin_congr (g := fun _ => 0)]
          · exact sumFin_zero n
          · intro k
            by_cases hki : k.val < i.val
            · rw [hb i k hki, zero_mul]
            · rw [hx k r (by omega), mul_zero]
        rw [hzero, zero_mul]
  rw [hy_eq]
  constructor
  · intro h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with h3 | h4
      · exact absurd h3 hb_ne
      · exact h4
    · exact absurd h2 hbInv_ne
  · intro h0; rw [h0, mul_zero, zero_mul]

private lemma regularNilp_pow (n m : Nat) (i j : Fin n) :
    matPow (regularNilp n) m i j = if i.val + m = j.val then 1 else 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [matPow, matId, add_zero]
    by_cases h : i = j
    · subst h; simp
    · have : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, this]
  | succ m ih =>
    simp only [matPow, matMul, regularNilp]
    by_cases hi : i.val + 1 < n
    · let i1 : Fin n := ⟨i.val + 1, hi⟩
      rw [sumFin_eq_single_of_zero i1]
      · simp only [i1, ite_true, one_mul, ih]
        have : (i.val + 1 + m = j.val) ↔ (i.val + (m + 1) = j.val) := by omega
        simp [this]
      · intro k hk
        have : i.val + 1 ≠ k.val := fun hv => hk (Fin.ext hv.symm)
        simp [this]
    · rw [sumFin_congr (g := fun _ => 0)]
      · rw [sumFin_zero]
        have : i.val + (m + 1) ≠ j.val := by omega
        simp [this]
      · intro k
        have : i.val + 1 ≠ k.val := by omega
        simp [this]

private lemma part3 :
    (∀ (n : Nat) (Y : Mat n), IsStrictlyLower Y → InSpringerTangent (matZero n) Y) ∧
    (∀ (n : Nat),
      IsStrictlyUpper (regularNilp n) ∧
      matPow (regularNilp n) n = matZero n ∧
      ∀ Y : Mat n, InSpringerTangent (regularNilp n) Y → Y = matZero n) := by
  refine ⟨?_, ?_⟩
  · intro n Y hY
    refine ⟨hY, ?_⟩
    funext i j
    simp [springerDiff, projLowerWeak, matBracket, matMul, matZero, sumFin_zero]
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · intro i j hji; simp [regularNilp]; omega
    · funext i j
      rw [regularNilp_pow]
      have : i.val + n ≠ j.val := by omega
      simp [this, matZero]
    · intro Y ⟨hY, hdiff⟩
      have hzero_lt : ∀ (jv : Nat) (hj : jv < n) (i : Fin n), jv < i.val → Y i ⟨jv, hj⟩ = 0 := by
        intro jv
        induction jv with
        | zero =>
          intro hj i hi
          let a : Fin n := ⟨i.val - 1, by omega⟩
          let b : Fin n := ⟨0, hj⟩
          have ha_val : a.val = i.val - 1 := rfl
          have hb_val : b.val = 0 := rfl
          have hba : b.val ≤ a.val := by omega
          have heq := congrFun (congrFun hdiff a) b
          simp only [springerDiff, projLowerWeak, hba, ite_true, matBracket, matMul, matZero] at heq
          have h1 : sumFin n (fun k => regularNilp n a k * Y k b) = Y i b := by
            rw [sumFin_eq_single_of_zero i]
            · simp only [regularNilp]; rw [if_pos (by omega), one_mul]
            · intro k hk
              have : a.val + 1 ≠ k.val := by
                have : k.val ≠ i.val := fun hv => hk (Fin.ext hv)
                omega
              simp [regularNilp, this]
          have h2 : sumFin n (fun k => Y a k * regularNilp n k b) = 0 := by
            rw [sumFin_congr (g := fun _ => 0)]
            · exact sumFin_zero n
            · intro k; simp only [regularNilp]; rw [if_neg (by omega), mul_zero]
          rw [h1, h2] at heq
          exact sub_eq_zero.mp heq
        | succ jv ih =>
          intro hj i hi
          let a : Fin n := ⟨i.val - 1, by omega⟩
          let b : Fin n := ⟨jv + 1, hj⟩
          have ha_val : a.val = i.val - 1 := rfl
          have hb_val : b.val = jv + 1 := rfl
          have hba : b.val ≤ a.val := by omega
          have heq := congrFun (congrFun hdiff a) b
          simp only [springerDiff, projLowerWeak, hba, ite_true, matBracket, matMul, matZero] at heq
          have h1 : sumFin n (fun k => regularNilp n a k * Y k b) = Y i b := by
            rw [sumFin_eq_single_of_zero i]
            · simp only [regularNilp]; rw [if_pos (by omega), one_mul]
            · intro k hk
              have : a.val + 1 ≠ k.val := by
                have : k.val ≠ i.val := fun hv => hk (Fin.ext hv)
                omega
              simp [regularNilp, this]
          have h2 : sumFin n (fun k => Y a k * regularNilp n k b) = Y a ⟨jv, by omega⟩ := by
            rw [sumFin_eq_single_of_zero ⟨jv, by omega⟩]
            · simp only [regularNilp]; rw [if_pos (by omega), mul_one]
            · intro k hk
              have : k.val + 1 ≠ b.val := by
                have : k.val ≠ jv := fun hv => hk (Fin.ext hv)
                omega
              simp [regularNilp, this]
          rw [h1, h2] at heq
          have hprev : Y a ⟨jv, by omega⟩ = 0 := ih (by omega) a (by omega)
          rw [hprev] at heq
          exact sub_eq_zero.mp heq
      funext i j
      by_cases hji : j.val < i.val
      · exact hzero_lt j.val j.isLt i hji
      · exact hY i j (by omega)

private def subregHeight (n : Nat) (k : Fin (n - 1)) (i : Fin n) : Nat :=
  if k.val = 0 then i.val
  else if i.val ≤ k.val then i.val
  else i.val - 1

private lemma subregNilp_pow_height (n : Nat) (hn : 2 ≤ n) (k : Fin (n - 1)) (m : Nat) (i j : Fin n)
    (h : subregHeight n k j ≠ subregHeight n k i + m) :
    matPow (subregNilp n k) m i j = 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [matPow, matId]
    have hij : i ≠ j := by rintro rfl; exact h (by simp)
    simp [hij]
  | succ m ih =>
    simp only [matPow, matMul]
    rw [sumFin_congr (g := fun _ => 0)]
    · exact sumFin_zero n
    · intro r
      by_cases hxr : subregNilp n k i r = 0
      · rw [hxr, zero_mul]
      · have hstep : subregHeight n k r = subregHeight n k i + 1 := by
          unfold subregNilp at hxr
          unfold subregHeight
          split_ifs at hxr ⊢ <;> omega
        rw [ih r j (by omega), mul_zero]

private lemma subregNilp_pow_zero_case0 (n : Nat) (hn : 2 ≤ n) (k : Fin (n - 1)) (hk0 : k.val = 0)
    (m : Nat) (i j : Fin n) (hm : 1 ≤ m) (hi0 : i.val = 0) :
    matPow (subregNilp n k) m i j = 0 := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [matPow, matMul]
    rw [sumFin_congr (g := fun _ => 0)]
    · exact sumFin_zero n
    · intro r
      have : subregNilp n k i r = 0 := by
        simp [subregNilp, hk0, hi0]
      rw [this, zero_mul]

private lemma subregNilp_pow_zero_last (n : Nat) (hn : 2 ≤ n) (k : Fin (n - 1))
    (hklast : k.val + 2 = n) (m : Nat) (i j : Fin n) (hm : 1 ≤ m) (hj : j.val = n - 1) :
    matPow (subregNilp n k) m i j = 0 := by
  induction m generalizing i j with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [matPow, matMul, matId]
      rw [sumFin_eq_single_of_zero j]
      · simp only [ite_true, mul_one]
        simp only [subregNilp]
        split_ifs with h
        · omega
        · rfl
      · intro r hr; simp [hr]
    | succ m =>
      change matMul (subregNilp n k) (matPow (subregNilp n k) (m + 1)) i j = 0
      simp only [matMul]
      rw [sumFin_congr (g := fun _ => 0)]
      · exact sumFin_zero n
      · intro r
        rw [ih r j (by omega) hj, mul_zero]

private lemma subregNilp_pow_n_sub_1 (n : Nat) (hn : 2 ≤ n) (k : Fin (n - 1)) :
    matPow (subregNilp n k) (n - 1) = matZero n := by
  funext i j
  by_cases hk0 : k.val = 0
  · by_cases hi0 : i.val = 0
    · exact subregNilp_pow_zero_case0 n hn k hk0 (n - 1) i j (by omega) hi0
    · apply subregNilp_pow_height n hn k (n - 1) i j
      simp only [subregHeight, hk0, ite_true]
      omega
  · by_cases hklast : k.val + 2 = n
    · by_cases hj : j.val = n - 1
      · exact subregNilp_pow_zero_last n hn k hklast (n - 1) i j (by omega) hj
      · apply subregNilp_pow_height n hn k (n - 1) i j
        unfold subregHeight
        split_ifs <;> omega
    · apply subregNilp_pow_height n hn k (n - 1) i j
      unfold subregHeight
      split_ifs <;> omega

private lemma subregNilp_pow_path (n : Nat) (hn : 2 ≤ n) (k : Fin (n - 1)) :
    matPow (subregNilp n k) (n - 2) ≠ matZero n := by
  by_cases hn2 : n = 2
  · subst hn2
    intro h
    have := congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩
    simp [matPow, matId, matZero] at this
  · have hn3 : 3 ≤ n := by omega
    -- Build the explicit path of length n - 2
    by_cases hk0 : k.val = 0
    · -- Path: 1 -> 2 -> ... -> n-1
      have hpath : ∀ (m : Nat) (hm : m ≤ n - 2),
          matPow (subregNilp n k) m ⟨n - 1 - m, by omega⟩ ⟨n - 1, by omega⟩ = 1 := by
        intro m
        induction m with
        | zero =>
          intro _; simp [matPow, matId]
        | succ m ih =>
          intro hm
          simp only [matPow, matMul]
          let r : Fin n := ⟨n - 1 - m, by omega⟩
          rw [sumFin_eq_single_of_zero r]
          · have h1 : subregNilp n k ⟨n - 1 - (m + 1), by omega⟩ r = 1 := by
              simp only [subregNilp, r, hk0]
              rw [if_pos]; omega
            rw [h1, one_mul]
            exact ih (by omega)
          · intro s hs
            have : subregNilp n k ⟨n - 1 - (m + 1), by omega⟩ s = 0 := by
              have hne : s.val ≠ n - 1 - m := fun hv => hs (Fin.ext hv)
              simp only [subregNilp, hk0]
              rw [if_neg]; omega
            rw [this, zero_mul]
      intro h0
      have h1 := hpath (n - 2) (le_refl _)
      have h2 := congrFun (congrFun h0 ⟨n - 1 - (n - 2), by omega⟩) ⟨n - 1, by omega⟩
      simp only [matZero] at h2
      omega
    · by_cases hklast : k.val + 2 = n
      · -- Path: 0 -> 1 -> ... -> n-2
        have hpath : ∀ (m : Nat) (hm : m ≤ n - 2),
            matPow (subregNilp n k) m ⟨n - 2 - m, by omega⟩ ⟨n - 2, by omega⟩ = 1 := by
          intro m
          induction m with
          | zero => intro _; simp [matPow, matId]
          | succ m ih =>
            intro hm
            simp only [matPow, matMul]
            let r : Fin n := ⟨n - 2 - m, by omega⟩
            rw [sumFin_eq_single_of_zero r]
            · have h1 : subregNilp n k ⟨n - 2 - (m + 1), by omega⟩ r = 1 := by
                simp only [subregNilp, r]
                rw [if_pos]; omega
              rw [h1, one_mul]
              exact ih (by omega)
            · intro s hs
              have : subregNilp n k ⟨n - 2 - (m + 1), by omega⟩ s = 0 := by
                have hne : s.val ≠ n - 2 - m := fun hv => hs (Fin.ext hv)
                simp only [subregNilp]
                rw [if_neg]; omega
              rw [this, zero_mul]
        intro h0
        have h1 := hpath (n - 2) (le_refl _)
        have h2 := congrFun (congrFun h0 ⟨n - 2 - (n - 2), by omega⟩) ⟨n - 2, by omega⟩
        simp only [matZero] at h2
        omega
      · -- Path: 0 -> 1 -> ... -> k -> k+2 -> ... -> n-1
        have hk_mid : 0 < k.val ∧ k.val + 2 < n := by omega
        let stepNode : (m : Nat) → m ≤ n - 2 → Fin n := fun m hm =>
          if h : m ≤ n - 3 - k.val then ⟨n - 1 - m, by omega⟩
          else ⟨n - 2 - m, by omega⟩
        have hpath : ∀ (m : Nat) (hm : m ≤ n - 2),
            matPow (subregNilp n k) m (stepNode m hm) ⟨n - 1, by omega⟩ = 1 := by
          intro m
          induction m with
          | zero =>
            intro hm
            simp only [matPow, matId, stepNode]
            have : 0 ≤ n - 3 - k.val := Nat.zero_le _
            simp [this]
          | succ m ih =>
            intro hm
            simp only [matPow, matMul]
            let r : Fin n := stepNode m (by omega)
            rw [sumFin_eq_single_of_zero r]
            · have h1 : subregNilp n k (stepNode (m + 1) hm) r = 1 := by
                simp only [subregNilp, r, stepNode]
                by_cases hm1 : m + 1 ≤ n - 3 - k.val
                · have hm0 : m ≤ n - 3 - k.val := by omega
                  simp only [dif_pos hm1, dif_pos hm0]
                  exact if_pos (Or.inl ⟨by omega, by omega⟩)
                · by_cases hm0 : m ≤ n - 3 - k.val
                  · simp only [dif_neg hm1, dif_pos hm0]
                    exact if_pos (Or.inr ⟨hk_mid.1, hk_mid.2, by omega, by omega⟩)
                  · simp only [dif_neg hm1, dif_neg hm0]
                    exact if_pos (Or.inl ⟨by omega, by omega⟩)
              rw [h1, one_mul]
              exact ih (by omega)
            · intro s hs
              have hne : s.val ≠ (stepNode m (by omega)).val := fun hv => hs (Fin.ext hv)
              have : subregNilp n k (stepNode (m + 1) hm) s = 0 := by
                simp only [subregNilp]
                rw [if_neg]
                simp only [stepNode] at hne ⊢
                by_cases hm1 : m + 1 ≤ n - 3 - k.val
                · have hm0 : m ≤ n - 3 - k.val := by omega
                  simp only [dif_pos hm1, dif_pos hm0] at hne ⊢
                  omega
                · by_cases hm0 : m ≤ n - 3 - k.val
                  · simp only [dif_neg hm1, dif_pos hm0] at hne ⊢
                    omega
                  · simp only [dif_neg hm1, dif_neg hm0] at hne ⊢
                    omega
              rw [this, zero_mul]
        intro h0
        have h1 := hpath (n - 2) (le_refl _)
        have h2 := congrFun (congrFun h0 (stepNode (n - 2) (le_refl _))) ⟨n - 1, by omega⟩
        simp only [matZero] at h2
        omega

private lemma subregNilp_tangent (n : Nat) (hn : 2 ≤ n) (k : Fin (n - 1)) (Y : Mat n) :
    InSpringerTangent (subregNilp n k) Y ↔
    ∃ c : Int, Y = matSmul c (elemMat ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩) := by
  let x := subregNilp n k
  let k1 : Fin n := ⟨k.val + 1, by omega⟩
  let k0 : Fin n := ⟨k.val, by omega⟩
  have hk1_val : k1.val = k.val + 1 := rfl
  have hk0_val : k0.val = k.val := rfl
  constructor
  · rintro ⟨hY, hdiff⟩
    -- Helper: evaluate (x * Y) a b and (Y * x) a b
    have hxy_ne_k : ∀ (a b : Fin n), a.val ≠ k.val →
        matMul x Y a b = if ha : a.val + 1 < n then Y ⟨a.val + 1, ha⟩ b else 0 := by
      intro a b hak
      simp only [matMul]
      split_ifs with ha
      · rw [sumFin_eq_single_of_zero ⟨a.val + 1, ha⟩]
        · have : x a ⟨a.val + 1, ha⟩ = 1 := by simp [x, subregNilp, hak]
          rw [this, one_mul]
        · intro r hr
          have hne : r.val ≠ a.val + 1 := fun hv => hr (Fin.ext hv)
          have : x a r = 0 := by simp only [x, subregNilp]; rw [if_neg]; omega
          rw [this, zero_mul]
      · rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero n
        · intro r
          have : x a r = 0 := by simp only [x, subregNilp]; rw [if_neg]; omega
          rw [this, zero_mul]
    have hxy_k : ∀ (b : Fin n),
        matMul x Y k0 b = if hk : 0 < k.val ∧ k.val + 2 < n then Y ⟨k.val + 2, hk.2⟩ b else 0 := by
      intro b
      simp only [matMul]
      split_ifs with hk
      · rw [sumFin_eq_single_of_zero ⟨k.val + 2, hk.2⟩]
        · have : x k0 ⟨k.val + 2, hk.2⟩ = 1 := by simp [x, subregNilp, k0, hk.1, hk.2]
          rw [this, one_mul]
        · intro r hr
          have hne : r.val ≠ k.val + 2 := fun hv => hr (Fin.ext hv)
          have : x k0 r = 0 := by simp only [x, subregNilp, k0]; rw [if_neg]; omega
          rw [this, zero_mul]
      · rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero n
        · intro r
          have : x k0 r = 0 := by simp only [x, subregNilp, k0]; rw [if_neg]; omega
          rw [this, zero_mul]
    have hyx_eq : ∀ (a b : Fin n),
        matMul Y x a b =
          (if hb : 0 < b.val ∧ b.val ≠ k.val + 1 then Y a ⟨b.val - 1, by omega⟩ else 0) +
          (if hb2 : 0 < k.val ∧ k.val + 2 < n ∧ b.val = k.val + 2 then Y a k0 else 0) := by
      intro a b
      simp only [matMul]
      by_cases hb0 : b.val = 0
      · have h0 : sumFin n (fun r => Y a r * x r b) = 0 := by
          rw [sumFin_congr (g := fun _ => 0)]
          · exact sumFin_zero n
          · intro r; have : x r b = 0 := by simp only [x, subregNilp]; rw [if_neg]; omega
            rw [this, mul_zero]
        rw [h0]; split_ifs <;> omega
      · by_cases hbk1 : b.val = k.val + 1
        · have h0 : sumFin n (fun r => Y a r * x r b) = 0 := by
            rw [sumFin_congr (g := fun _ => 0)]
            · exact sumFin_zero n
            · intro r; have : x r b = 0 := by simp only [x, subregNilp]; rw [if_neg]; omega
              rw [this, mul_zero]
          rw [h0]; split_ifs <;> omega
        · by_cases hbk2 : 0 < k.val ∧ k.val + 2 < n ∧ b.val = k.val + 2
          · -- Two contributing terms: r = k0 and r = k1
            let b1 : Fin n := ⟨b.val - 1, by omega⟩
            have hb1_eq : b1 = k1 := Fin.ext (by simp [b1, k1]; omega)
            have hne01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
            have hsum : sumFin n (fun r => Y a r * x r b) =
                sumFin n (fun r => (if r = k1 then Y a k1 else 0) + (if r = k0 then Y a k0 else 0)) := by
              apply sumFin_congr; intro r
              by_cases hr1 : r = k1
              · subst hr1
                have hr0 : k1 ≠ k0 := hne01.symm
                have hx1 : x k1 b = 1 := by simp only [x, subregNilp]; rw [if_pos]; omega
                simp [hr0, hx1]
              · by_cases hr0 : r = k0
                · subst hr0
                  have hx0 : x k0 b = 1 := by simp only [x, subregNilp]; rw [if_pos]; omega
                  simp [hr1, hx0]
                · have hne1 : r.val ≠ k.val + 1 := fun hv => hr1 (Fin.ext hv)
                  have hne0 : r.val ≠ k.val := fun hv => hr0 (Fin.ext hv)
                  have hx0 : x r b = 0 := by simp only [x, subregNilp]; rw [if_neg]; omega
                  simp [hr1, hr0, hx0]
            rw [hsum, sumFin_add, sumFin_single, sumFin_single]
            have hcond1 : 0 < b.val ∧ b.val ≠ k.val + 1 := ⟨by omega, hbk1⟩
            rw [dif_pos hcond1, dif_pos hbk2, ← hb1_eq]
          · -- Single contributing term: r = b - 1
            let b1 : Fin n := ⟨b.val - 1, by omega⟩
            rw [sumFin_eq_single_of_zero b1]
            · have hx1 : x b1 b = 1 := by simp only [x, subregNilp, b1]; rw [if_pos]; omega
              rw [hx1, mul_one]
              have hcond1 : 0 < b.val ∧ b.val ≠ k.val + 1 := ⟨by omega, hbk1⟩
              simp [hcond1, hbk2, b1]
            · intro r hr
              have hne : r.val ≠ b.val - 1 := fun hv => hr (Fin.ext hv)
              have hx0 : x r b = 0 := by simp only [x, subregNilp]; rw [if_neg]; omega
              rw [hx0, mul_zero]
    have hdiff_eq : ∀ a b : Fin n, b.val ≤ a.val → matMul x Y a b = matMul Y x a b := by
      intro a b hba
      have h := congrFun (congrFun hdiff a) b
      simp only [springerDiff, projLowerWeak, hba, ite_true, matBracket, matZero] at h
      exact sub_eq_zero.mp h
    -- Step 1: Y i j = 0 for all j < i ≤ k
    have hstep1 : ∀ (jv : Nat) (hj : jv < n) (i : Fin n), jv < i.val → i.val ≤ k.val →
        Y i ⟨jv, hj⟩ = 0 := by
      intro jv
      induction jv with
      | zero =>
        intro hj i hi hik
        let a : Fin n := ⟨i.val - 1, by omega⟩
        let b : Fin n := ⟨0, hj⟩
        have ha_val : a.val = i.val - 1 := rfl
        have hb_val : b.val = 0 := rfl
        have heq := hdiff_eq a b (by omega)
        rw [hxy_ne_k a b (by omega), hyx_eq a b] at heq
        have ha1 : a.val + 1 < n := by omega
        have hi_eq : (⟨a.val + 1, ha1⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rw [dif_pos ha1, hi_eq] at heq
        have hb1 : ¬ (0 < b.val ∧ b.val ≠ k.val + 1) := by omega
        have hb2 : ¬ (0 < k.val ∧ k.val + 2 < n ∧ b.val = k.val + 2) := by omega
        rw [dif_neg hb1, dif_neg hb2, add_zero] at heq
        exact heq
      | succ jv ih =>
        intro hj i hi hik
        let a : Fin n := ⟨i.val - 1, by omega⟩
        let b : Fin n := ⟨jv + 1, hj⟩
        have ha_val : a.val = i.val - 1 := rfl
        have hb_val : b.val = jv + 1 := rfl
        have heq := hdiff_eq a b (by omega)
        rw [hxy_ne_k a b (by omega), hyx_eq a b] at heq
        have ha1 : a.val + 1 < n := by omega
        have hi_eq : (⟨a.val + 1, ha1⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rw [dif_pos ha1, hi_eq] at heq
        have hb1 : 0 < b.val ∧ b.val ≠ k.val + 1 := by omega
        have hb2 : ¬ (0 < k.val ∧ k.val + 2 < n ∧ b.val = k.val + 2) := by omega
        rw [dif_pos hb1, dif_neg hb2, add_zero] at heq
        have hprev : Y a ⟨b.val - 1, by omega⟩ = 0 := ih (by omega) a (by omega) (by omega)
        rw [hprev] at heq
        exact heq
    -- Step 2: if 0 < k ∧ k + 2 < n, then Y (k + 2) b = 0 for all b ≤ k
    have hstep2 : ∀ (hk : 0 < k.val ∧ k.val + 2 < n) (b : Fin n), b.val ≤ k.val →
        Y ⟨k.val + 2, hk.2⟩ b = 0 := by
      intro hk b hbk
      have heq := hdiff_eq k0 b hbk
      rw [hxy_k b, hyx_eq k0 b] at heq
      rw [dif_pos hk] at heq
      by_cases hb0 : b.val = 0
      · have hb1 : ¬ (0 < b.val ∧ b.val ≠ k.val + 1) := by omega
        have hb2 : ¬ (0 < k.val ∧ k.val + 2 < n ∧ b.val = k.val + 2) := by omega
        rw [dif_neg hb1, dif_neg hb2, add_zero] at heq
        exact heq
      · have hb1 : 0 < b.val ∧ b.val ≠ k.val + 1 := by omega
        have hb2 : ¬ (0 < k.val ∧ k.val + 2 < n ∧ b.val = k.val + 2) := by omega
        rw [dif_pos hb1, dif_neg hb2, add_zero] at heq
        have hprev : Y k0 ⟨b.val - 1, by omega⟩ = 0 := hstep1 (b.val - 1) (by omega) k0 (by simp [k0]; omega) (by simp [k0])
        rw [hprev] at heq
        exact heq
    -- Step 3: Y (k + 1) b = 0 for all b < k
    have hstep3 : ∀ (b : Fin n), b.val < k.val → Y k1 b = 0 := by
      intro b hbk
      let b1 : Fin n := ⟨b.val + 1, by omega⟩
      have hb1_val : b1.val = b.val + 1 := rfl
      have hk1_val : k1.val = k.val + 1 := rfl
      have heq := hdiff_eq k1 b1 (by omega)
      rw [hxy_ne_k k1 b1 (by omega), hyx_eq k1 b1] at heq
      have hb1_cond : 0 < b1.val ∧ b1.val ≠ k.val + 1 := by omega
      have hb2_cond : ¬ (0 < k.val ∧ k.val + 2 < n ∧ b1.val = k.val + 2) := by omega
      rw [dif_pos hb1_cond, dif_neg hb2_cond, add_zero] at heq
      have hb_eq : (⟨b1.val - 1, by omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
      rw [hb_eq] at heq
      by_cases hk2 : k.val + 2 < n
      · have hcond : k1.val + 1 < n := by omega
        rw [dif_pos hcond] at heq
        have h2 := hstep2 ⟨by omega, hk2⟩ b1 (by omega)
        have hidx : (⟨k1.val + 1, hcond⟩ : Fin n) = ⟨k.val + 2, hk2⟩ := Fin.ext (by show k1.val + 1 = k.val + 2; omega)
        rw [hidx, h2] at heq
        exact heq.symm
      · have hcond : ¬ (k1.val + 1 < n) := by omega
        rw [dif_neg hcond] at heq
        exact heq.symm
    -- Step 4: Y i j = 0 for all i ≥ k + 2 and j < i
    have hstep4 : ∀ (jv : Nat) (hj : jv < n) (i : Fin n), k.val + 2 ≤ i.val → jv < i.val →
        Y i ⟨jv, hj⟩ = 0 := by
      intro jv
      induction jv using Nat.strong_induction_on with
      | _ jv ih =>
        intro hj i hi hji
        let a : Fin n := ⟨i.val - 1, by omega⟩
        let b : Fin n := ⟨jv, hj⟩
        have ha_val : a.val = i.val - 1 := rfl
        have hb_val : b.val = jv := rfl
        have heq := hdiff_eq a b (by omega)
        rw [hxy_ne_k a b (by omega), hyx_eq a b] at heq
        have ha1 : a.val + 1 < n := by omega
        have hi_eq : (⟨a.val + 1, ha1⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rw [dif_pos ha1, hi_eq] at heq
        have hterm1 : (if hb : 0 < b.val ∧ b.val ≠ k.val + 1 then Y a ⟨b.val - 1, by omega⟩ else 0) = 0 := by
          split_ifs with hb
          · by_cases ha_k1 : a.val = k.val + 1
            · have ha_eq : a = k1 := Fin.ext ha_k1
              rw [ha_eq]
              by_cases hblt : b.val - 1 < k.val
              · exact hstep3 ⟨b.val - 1, by omega⟩ hblt
              · have hge : k1.val ≤ b.val - 1 := by omega
                exact hY k1 ⟨b.val - 1, by omega⟩ hge
            · exact ih (b.val - 1) (by omega) (by omega) a (by omega) (by omega)
          · rfl
        have hterm2 : (if hb2 : 0 < k.val ∧ k.val + 2 < n ∧ b.val = k.val + 2 then Y a k0 else 0) = 0 := by
          split_ifs with hb2
          · exact ih k.val (by omega) (by omega) a (by omega) (by omega)
          · rfl
        rw [hterm1, hterm2, add_zero] at heq
        exact heq
    -- Combine all steps: Y = Y k1 k0 * E_{k1, k0}
    refine ⟨Y k1 k0, ?_⟩
    funext i j
    simp only [matSmul, elemMat]
    split_ifs with hij
    · rcases hij with ⟨rfl, rfl⟩; ring
    · rw [mul_zero]
      by_cases hji : i.val ≤ j.val
      · exact hY i j hji
      · by_cases hik : i.val ≤ k.val
        · exact hstep1 j.val j.isLt i (by omega) hik
        · by_cases hik1 : i.val = k.val + 1
          · have hi_eq : i = k1 := Fin.ext hik1
            subst hi_eq
            have hjne : j.val ≠ k.val := fun hv => hij ⟨rfl, Fin.ext hv⟩
            exact hstep3 j (by omega)
          · exact hstep4 j.val j.isLt i (by omega) (by omega)
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ?_⟩
    · intro i j hij
      simp only [matSmul, elemMat]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; dsimp [k1, k0] at hij; omega
      · ring
    · funext a b
      simp only [springerDiff, projLowerWeak, matBracket, matMul, matSmul, elemMat, matZero]
      split_ifs with hba
      · have h1 : sumFin n (fun r => x a r * (c * if r = k1 ∧ b = k0 then 1 else 0)) = 0 := by
          rw [sumFin_congr (g := fun _ => 0)]
          · exact sumFin_zero n
          · intro r
            split_ifs with h
            · rcases h with ⟨rfl, rfl⟩
              have hk1_val : k1.val = k.val + 1 := rfl
              have hx0 : x a k1 = 0 := by simp only [x, subregNilp]; rw [if_neg]; omega
              rw [hx0, zero_mul]
            · ring
        have h2 : sumFin n (fun r => (c * if a = k1 ∧ r = k0 then 1 else 0) * x r b) = 0 := by
          rw [sumFin_congr (g := fun _ => 0)]
          · exact sumFin_zero n
          · intro r
            split_ifs with h
            · rcases h with ⟨rfl, rfl⟩
              have hx0 : x k0 b = 0 := by simp only [x, subregNilp, k0]; rw [if_neg]; omega
              rw [hx0, mul_zero]
            · ring
        rw [h1, h2, sub_self]
      · rfl

private lemma part4 :
    ∀ (n : Nat), 2 ≤ n →
      (∀ k : Fin (n - 1),
        IsStrictlyUpper (subregNilp n k) ∧
        matPow (subregNilp n k) (n - 1) = matZero n ∧
        matPow (subregNilp n k) (n - 2) ≠ matZero n ∧
        ∀ Y : Mat n,
          InSpringerTangent (subregNilp n k) Y ↔
          ∃ c : Int, Y = matSmul c
            (elemMat ⟨k.val + 1, by omega⟩ ⟨k.val, by omega⟩)) ∧
      (∀ k₁ k₂ : Fin (n - 1), k₁ ≠ k₂ →
        ¬ IsBorelConjugate (subregNilp n k₁) (subregNilp n k₂)) := by
  intro n hn
  have hsu : ∀ k : Fin (n - 1), IsStrictlyUpper (subregNilp n k) := by
    intro k i j hji
    simp only [subregNilp]
    rw [if_neg]; omega
  refine ⟨?_, ?_⟩
  · intro k
    exact ⟨hsu k, subregNilp_pow_n_sub_1 n hn k, subregNilp_pow_path n hn k, subregNilp_tangent n hn k⟩
  · intro k₁ k₂ hne hconj
    have hk1 := k₁.isLt
    have hsup := part2 n (subregNilp n k₁) (subregNilp n k₂) (hsu k₁) hconj ⟨k₁.val, by omega⟩ (by show k₁.val + 1 < n; omega)
    have h1 : subregNilp n k₁ ⟨k₁.val, by omega⟩ ⟨k₁.val + 1, by omega⟩ = 0 := by
      simp only [subregNilp]; rw [if_neg]; omega
    have h2 : subregNilp n k₂ ⟨k₁.val, by omega⟩ ⟨k₁.val + 1, by omega⟩ = 1 := by
      have : k₁.val ≠ k₂.val := fun hv => hne (Fin.ext hv)
      simp [subregNilp, this]
    rw [h1, h2] at hsup
    omega

private lemma part5 :
    IsStrictlyUpper twoRowC1 ∧ matPow twoRowC1 2 = matZero 4 ∧ twoRowC1 ≠ matZero 4 ∧
    IsStrictlyUpper twoRowC2 ∧ matPow twoRowC2 2 = matZero 4 ∧ twoRowC2 ≠ matZero 4 ∧
    IsStrictlyUpper twoRowSing ∧ matPow twoRowSing 2 = matZero 4 ∧ twoRowSing ≠ matZero 4 ∧
    ¬ IsBorelConjugate twoRowC1 twoRowC2 ∧
    (∀ Y : Mat 4, InSpringerTangent twoRowC1 Y ↔
      ∃ a b : Int, Y = matAdd
        (matSmul a (elemMat ⟨2, by decide⟩ ⟨1, by decide⟩))
        (matSmul b (matAdd (elemMat ⟨2, by decide⟩ ⟨0, by decide⟩)
                           (elemMat ⟨3, by decide⟩ ⟨1, by decide⟩)))) ∧
    (∀ Y : Mat 4, InSpringerTangent twoRowC2 Y ↔
      ∃ a b : Int, Y = matAdd
        (matSmul a (elemMat ⟨1, by decide⟩ ⟨0, by decide⟩))
        (matSmul b (elemMat ⟨3, by decide⟩ ⟨2, by decide⟩))) ∧
    (∀ Y : Mat 4, InSpringerTangent twoRowSing Y ↔
      ∃ a b c : Int, Y = matAdd
        (matAdd (matSmul a (elemMat ⟨1, by decide⟩ ⟨0, by decide⟩))
                (matSmul b (elemMat ⟨2, by decide⟩ ⟨1, by decide⟩)))
        (matSmul c (elemMat ⟨3, by decide⟩ ⟨2, by decide⟩))) := by
  have hsu1 : IsStrictlyUpper twoRowC1 := by
    intro i j hji; fin_cases i <;> fin_cases j <;> simp [twoRowC1, matAdd, elemMat] at hji ⊢
  have hsu2 : IsStrictlyUpper twoRowC2 := by
    intro i j hji; fin_cases i <;> fin_cases j <;> simp [twoRowC2, matAdd, elemMat] at hji ⊢
  have hsuS : IsStrictlyUpper twoRowSing := by
    intro i j hji; fin_cases i <;> fin_cases j <;> simp [twoRowSing, matAdd, elemMat] at hji ⊢
  refine ⟨hsu1, ?_, ?_, hsu2, ?_, ?_, hsuS, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; fin_cases i <;> fin_cases j <;> decide
  · intro h; have := congrFun (congrFun h 0) 1; revert this; decide
  · funext i j; fin_cases i <;> fin_cases j <;> decide
  · intro h; have := congrFun (congrFun h 0) 3; revert this; decide
  · funext i j; fin_cases i <;> fin_cases j <;> decide
  · intro h; have := congrFun (congrFun h 0) 2; revert this; decide
  · intro hconj
    have hsup := part2 4 twoRowC1 twoRowC2 hsu1 hconj ⟨0, by decide⟩ (by decide)
    have h1 : twoRowC1 ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := by decide
    have h2 : twoRowC2 ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 := by decide
    rw [h1, h2] at hsup
    omega
  · intro Y
    constructor
    · rintro ⟨hY, hdiff⟩
      have h00 := congrFun (congrFun hdiff 0) 0
      have h20 := congrFun (congrFun hdiff 2) 0
      have h21 := congrFun (congrFun hdiff 2) 1
      have h22 := congrFun (congrFun hdiff 2) 2
      have h31 := congrFun (congrFun hdiff 3) 1
      have h32 := congrFun (congrFun hdiff 3) 2
      simp [springerDiff, projLowerWeak, matBracket, matMul, sumFin, twoRowC1, matAdd, elemMat, matZero] at h00 h20 h21 h22 h31 h32
      refine ⟨Y 2 1, Y 2 0, ?_⟩
      funext i j
      fin_cases i <;> fin_cases j <;> simp [matAdd, matSmul, elemMat] <;>
        first | exact hY _ _ (by decide) | omega
    · rintro ⟨a, b, rfl⟩
      refine ⟨?_, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp [matAdd, matSmul, elemMat] at hij ⊢
      · funext i j
        fin_cases i <;> fin_cases j <;>
          simp [springerDiff, projLowerWeak, matBracket, matMul, sumFin, twoRowC1, matAdd, matSmul, elemMat, matZero]
  · intro Y
    constructor
    · rintro ⟨hY, hdiff⟩
      have h00 := congrFun (congrFun hdiff 0) 0
      have h10 := congrFun (congrFun hdiff 1) 0
      have h11 := congrFun (congrFun hdiff 1) 1
      have h32 := congrFun (congrFun hdiff 3) 2
      simp [springerDiff, projLowerWeak, matBracket, matMul, sumFin, twoRowC2, matAdd, elemMat, matZero] at h00 h10 h11 h32
      refine ⟨Y 1 0, Y 3 2, ?_⟩
      funext i j
      fin_cases i <;> fin_cases j <;> simp [matAdd, matSmul, elemMat] <;>
        first | exact hY _ _ (by decide) | omega
    · rintro ⟨a, b, rfl⟩
      refine ⟨?_, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp [matAdd, matSmul, elemMat] at hij ⊢
      · funext i j
        fin_cases i <;> fin_cases j <;>
          simp [springerDiff, projLowerWeak, matBracket, matMul, sumFin, twoRowC2, matAdd, matSmul, elemMat, matZero]
  · intro Y
    constructor
    · rintro ⟨hY, hdiff⟩
      have h00 := congrFun (congrFun hdiff 0) 0
      have h10 := congrFun (congrFun hdiff 1) 0
      have h11 := congrFun (congrFun hdiff 1) 1
      simp [springerDiff, projLowerWeak, matBracket, matMul, sumFin, twoRowSing, matAdd, elemMat, matZero] at h00 h10 h11
      refine ⟨Y 1 0, Y 2 1, Y 3 2, ?_⟩
      funext i j
      fin_cases i <;> fin_cases j <;> simp [matAdd, matSmul, elemMat] <;>
        first | exact hY _ _ (by decide) | omega
    · rintro ⟨a, b, c, rfl⟩
      refine ⟨?_, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp [matAdd, matSmul, elemMat] at hij ⊢
      · funext i j
        fin_cases i <;> fin_cases j <;>
          simp [springerDiff, projLowerWeak, matBracket, matMul, sumFin, twoRowSing, matAdd, matSmul, elemMat, matZero]

end OMA.S_mo_459834

theorem OMA.solution : type_of% @OMA.S_mo_459834.main :=
  ⟨OMA.S_mo_459834.part1a,
   OMA.S_mo_459834.part1b,
   OMA.S_mo_459834.part2,
   OMA.S_mo_459834.part3.1,
   OMA.S_mo_459834.part3.2,
   OMA.S_mo_459834.part4,
   OMA.S_mo_459834.part5⟩
