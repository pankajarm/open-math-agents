import OMAStatements.S_oeis_a280172_c2


open OMA.S_oeis_a280172_c2

namespace OMA.A280172C2Proof

def xorTable (i j : ℕ) : ℕ := (i ^^^ j) + 1

lemma xorTable_available (i j : ℕ) : Available xorTable i j (xorTable i j) := by
  refine ⟨by unfold xorTable; omega, ?_, ?_⟩
  · intro k hk heq
    have hkj : k = j := by
      simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using
        congrArg (fun x => i ^^^ x) (Nat.add_right_cancel heq)
    omega
  · intro k hk heq
    have hki : k = i := by
      simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using
        congrArg (fun x => x ^^^ j) (Nat.add_right_cancel heq)
    omega

lemma xorTable_greedy : Greedy xorTable := by
  intro i j
  refine ⟨xorTable_available i j, ?_⟩
  intro v hv
  have hvpos := hv.1
  by_contra h
  have hlt : v - 1 < i ^^^ j := by unfold xorTable at h; omega
  rcases Nat.lt_xor_cases hlt with hc | hr
  · have hne := hv.2.2 ((v - 1) ^^^ j) hc
    apply hne
    unfold xorTable
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    omega
  · have hne := hv.2.1 ((v - 1) ^^^ i) hr
    apply hne
    unfold xorTable
    rw [Nat.xor_comm (v - 1) i]
    simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    omega

lemma greedy_eq (G : ℕ → ℕ → ℕ) (hG : Greedy G) (i j : ℕ) :
    G i j = xorTable i j := by
  generalize hs : i + j = s
  induction s using Nat.strong_induction_on generalizing i j with
  | h s ih =>
    have hrow (k) (hk : k < j) :=
      ih (i + k) (by omega) i k rfl
    have hcol (k) (hk : k < i) :=
      ih (k + j) (by omega) k j rfl
    have hset : {v : ℕ | Available G i j v} =
        {v : ℕ | Available xorTable i j v} := by
      ext v
      change Available G i j v ↔ Available xorTable i j v
      constructor
      · intro hv
        refine ⟨hv.1, ?_, ?_⟩
        · intro k hk
          rw [← hrow k hk]
          exact hv.2.1 k hk
        · intro k hk
          rw [← hcol k hk]
          exact hv.2.2 k hk
      · intro hv
        refine ⟨hv.1, ?_, ?_⟩
        · intro k hk
          rw [hrow k hk]
          exact hv.2.1 k hk
        · intro k hk
          rw [hcol k hk]
          exact hv.2.2 k hk
    have hleast := hG i j
    rw [hset] at hleast
    exact hleast.unique (xorTable_greedy i j)

lemma xor_of_odd_sum (i j : ℕ) (h : (i + j) % 2 = 1) :
    i ^^^ j = 2 * (i / 2 ^^^ j / 2) + 1 := by
  have hmod : (i ^^^ j) % 2 = 1 := Nat.xor_mod_two_eq_one.mpr (by omega)
  have hdiv := Nat.xor_div_two (a := i) (b := j)
  omega

lemma xor_of_sum_pow (e i j : ℕ) (h : i + j = 2 ^ e - 1) :
    i ^^^ j = 2 ^ e - 1 := by
  induction e generalizing i j with
  | zero =>
    have : i = 0 ∧ j = 0 := by simpa using h
    obtain ⟨rfl, rfl⟩ := this
    rfl
  | succ e ih =>
    have := Nat.two_pow_pos e
    rw [pow_succ] at h ⊢
    have hodd : (i + j) % 2 = 1 := by omega
    have hhalf : i / 2 + j / 2 = 2 ^ e - 1 := by omega
    rw [xor_of_odd_sum i j hodd, ih (i / 2) (j / 2) hhalf]
    omega

lemma xorTable_double (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ 2 * n) :
    T xorTable (2 * n) k = 2 * T xorTable n ((k + 1) / 2) := by
  unfold T xorTable
  have hodd : ((k - 1) + (2 * n - k)) % 2 = 1 := by omega
  have hi : (k - 1) / 2 = (k + 1) / 2 - 1 := by omega
  have hj : (2 * n - k) / 2 = n - (k + 1) / 2 := by omega
  rw [xor_of_odd_sum (k - 1) (2 * n - k) hodd, hi, hj]
  omega

end OMA.A280172C2Proof

open OMA.A280172C2Proof
theorem OMA.A280172C2Proof.part1 : type_of% @OMA.S_oeis_a280172_c2.main.1 := by
  refine ⟨⟨xorTable, xorTable_greedy⟩, ?_⟩
  intro G hG
  have hEq : G = xorTable := by ext i j; apply greedy_eq G hG
  subst G
  constructor
  · intro e i j h
    unfold xorTable
    rw [xor_of_sum_pow e i j h]
    have := Nat.two_pow_pos e
    omega
  · exact xorTable_double

namespace OMA.A280172C2Proof

/-! Part (ii) and (iii): Forgues' doubling algorithm. -/

lemma xor_two_pow_add (e a b : ℕ) (ha : a < 2 ^ e) (hb : b < 2 ^ e) :
    a ^^^ (2 ^ e + b) = 2 ^ e + (a ^^^ b) := by
  have h1 := Nat.div_add_mod (a ^^^ (2 ^ e + b)) (2 ^ e)
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow] at h1
  have e1 : a / 2 ^ e = 0 := Nat.div_eq_of_lt ha
  have e2 : (2 ^ e + b) / 2 ^ e = 1 := by
    rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos e), Nat.div_eq_of_lt hb]
  have e3 : a % 2 ^ e = a := Nat.mod_eq_of_lt ha
  have e4 : (2 ^ e + b) % 2 ^ e = b := by
    rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  rw [e1, e2, e3, e4] at h1
  simp at h1
  omega

lemma sub_eq_xor (e v : ℕ) (hv : v < 2 ^ e) : 2 ^ e - 1 - v = (2 ^ e - 1) ^^^ v := by
  induction e generalizing v with
  | zero => simp at hv; subst hv; rfl
  | succ e ih =>
    have hp := Nat.two_pow_pos e
    rw [pow_succ] at hv ⊢
    have h2 : (2 ^ e * 2 - 1) / 2 = 2 ^ e - 1 := by omega
    have hd : ((2 ^ e * 2 - 1) ^^^ v) / 2 = 2 ^ e - 1 - v / 2 := by
      rw [Nat.xor_div_two, h2, ih (v / 2) (by omega)]
    have hm : ((2 ^ e * 2 - 1) ^^^ v) % 2 = (2 ^ e * 2 - 1 + v) % 2 := Nat.xor_mod_two_eq
    omega

lemma compl_xor (e u v : ℕ) (hu : u < 2 ^ e) (hv : v < 2 ^ e) :
    (2 ^ e - 1 - v) ^^^ (2 ^ e - 1 - u) = u ^^^ v := by
  rw [sub_eq_xor e v hv, sub_eq_xor e u hu]
  rw [Nat.xor_comm (2 ^ e - 1) v, Nat.xor_assoc, ← Nat.xor_assoc (2 ^ e - 1) (2 ^ e - 1) u,
    Nat.xor_self, Nat.zero_xor, Nat.xor_comm]

lemma rules_xor : Rules (T xorTable) := by
  refine ⟨rfl, fun e => ⟨?_, ?_⟩⟩
  · intro i j hi hie hj hji
    constructor
    · unfold T xorTable
      rw [show 2 ^ e + i - j = 2 ^ e + (i - j) by omega,
        xor_two_pow_add e (j - 1) (i - j) (by omega) (by omega)]
      omega
    · unfold T xorTable
      rw [show 2 ^ e + i + 1 - j - 1 = 2 ^ e + (i - j) by omega,
        show 2 ^ e + i - (2 ^ e + i + 1 - j) = j - 1 by omega, Nat.xor_comm,
        xor_two_pow_add e (j - 1) (i - j) (by omega) (by omega)]
      omega
  · intro i j hi hie hj hji
    have hp := Nat.two_pow_pos e
    unfold T xorTable
    rw [show 2 ^ e - i + j - 1 = 2 ^ e - 1 - (i - j) by omega,
      show 2 ^ (e + 1) - i - (2 ^ e - i + j) = 2 ^ e - 1 - (j - 1) by rw [pow_succ]; omega,
      compl_xor e (j - 1) (i - j) (by omega) (by omega)]

lemma rules_unique (S : ℕ → ℕ → ℕ) (hS : Rules S) :
    ∀ n k : ℕ, 1 ≤ k → k ≤ n → S n k = T xorTable n k := by
  have hT := rules_xor
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hk hkn
    by_cases h1 : n = 1
    · subst h1
      have : k = 1 := by omega
      subst this
      rw [hS.1, hT.1]
    · set e := Nat.log 2 (n - 1) with he
      have he1 : 2 ^ e ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
      have he2 : n - 1 < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      rw [pow_succ] at he2
      have hp := Nat.two_pow_pos e
      by_cases c1 : k ≤ n - 2 ^ e
      · have h := ((hS.2 e).1 (n - 2 ^ e) k (by omega) (by omega) hk c1).1
        have h' := ((hT.2 e).1 (n - 2 ^ e) k (by omega) (by omega) hk c1).1
        rw [show 2 ^ e + (n - 2 ^ e) = n by omega] at h h'
        rw [h, h', ih (n - 2 ^ e) (by omega) k hk c1]
      · by_cases c2 : 2 ^ e + 1 ≤ k
        · have h := ((hS.2 e).1 (n - 2 ^ e) (n + 1 - k) (by omega) (by omega) (by omega)
            (by omega)).2
          have h' := ((hT.2 e).1 (n - 2 ^ e) (n + 1 - k) (by omega) (by omega) (by omega)
            (by omega)).2
          rw [show 2 ^ e + (n - 2 ^ e) + 1 - (n + 1 - k) = k by omega,
            show 2 ^ e + (n - 2 ^ e) = n by omega] at h h'
          rw [h, h', ih (n - 2 ^ e) (by omega) (n + 1 - k) (by omega) (by omega)]
        · have h := (hS.2 e).2 (2 ^ e - (n - 2 ^ e)) (k - (n - 2 ^ e)) (by omega) (by omega)
            (by omega) (by omega)
          have h' := (hT.2 e).2 (2 ^ e - (n - 2 ^ e)) (k - (n - 2 ^ e)) (by omega) (by omega)
            (by omega) (by omega)
          rw [show 2 ^ e - (2 ^ e - (n - 2 ^ e)) + (k - (n - 2 ^ e)) = k by omega,
            show 2 ^ (e + 1) - (2 ^ e - (n - 2 ^ e)) = n by rw [pow_succ]; omega] at h h'
          rw [h, h', ih (2 ^ e - (n - 2 ^ e)) (by omega) (k - (n - 2 ^ e)) (by omega)
            (by omega)]

end OMA.A280172C2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a280172_c2.main := by
  refine ⟨OMA.A280172C2Proof.part1, ?_, ?_⟩
  · intro G hG
    have hEq : G = OMA.A280172C2Proof.xorTable := by
      ext i j; exact OMA.A280172C2Proof.greedy_eq G hG i j
    subst hEq
    exact OMA.A280172C2Proof.rules_xor
  · intro G hG S hS
    have hEq : G = OMA.A280172C2Proof.xorTable := by
      ext i j; exact OMA.A280172C2Proof.greedy_eq G hG i j
    subst hEq
    exact OMA.A280172C2Proof.rules_unique S hS
