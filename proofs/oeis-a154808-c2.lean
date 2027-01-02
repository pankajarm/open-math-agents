import OMAStatements.S_oeis_a154808_c2
import Mathlib

/- Part (i): the proof on upstream main, proofs/oeis-a154808.lean, copied with namespaces renamed.
   Its header: Uses the even-parity form of powers of -1 to simplify the induction in
   https://github.com/lefttosolve2/open-math-agents/blob/cf99bea2301236d80efa2033e2e8246cffbb5274/proofs/oeis-a154808.lean -/

namespace KD3A154808

open OMA.S_oeis_a154808_c2 PowerSeries

theorem partOne : type_of% @OMA.S_oeis_a154808_c2.main.1 := by
  have z : a 5 0 = 0 := by simp [a, digits]
  have st (n : ℕ) : a 5 (n+1) = 32 * a 5 n + if n % 2 = 0 then 31 else 0 := by
    rw [a, digits, Nat.ofDigits_append]
    split_ifs <;> simp [a, Nat.ofDigits, List.replicate] <;> ring
  have c (n : ℕ) : 66*a 5 n = 2^(6+5*n)-31*(-1)^n-33 := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      rw [st, pow_succ (-1 : ℤ)]
      by_cases even : n % 2 = 0 <;>
        simp [Nat.mul_succ, pow_add, neg_one_pow_eq_ite, Nat.even_iff, even] at ih ⊢ <;> linarith
  refine ⟨fun n _ => c n, ?_⟩
  rw [mul_comm]
  ext (_ | _ | _ | n) <;>
    simp [pow_succ, mul_sub, sub_mul, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_C, coeff_mul_C,
      -eq_intCast, st, z] <;> (try split_ifs) <;> omega

def bit (k : ℕ) : ℕ := if k % 2 = 0 then 1 else 0

def blocks : ℕ → List (List ℕ)
  | 0 => []
  | k + 1 => List.replicate 5 (bit k) :: blocks k

theorem digits_eq (k : ℕ) : digits 5 k = (blocks k).flatten := by
  induction k with
  | zero => rfl
  | succ k ih => simp [digits, blocks, bit, ih]

theorem mem_blocks {k : ℕ} {r : List ℕ} (h : r ∈ blocks k) : ∃ c < 2, r = List.replicate 5 c := by
  induction k with
  | zero => simp [blocks] at h
  | succ k ih =>
    simp only [blocks, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨bit k, by unfold bit; split <;> omega, rfl⟩
    · exact ih h

theorem bit_succ (k : ℕ) : bit (k + 1) ≠ bit k := by
  unfold bit; split <;> split <;> omega

theorem chain_blocks (k : ℕ) :
    (blocks k).IsChain fun a b => ∃ ha hb, (a.getLast ha == b.head hb) = false := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    cases k with
    | zero => simp [blocks]
    | succ k =>
      simp only [blocks] at ih ⊢
      refine List.IsChain.cons_cons ?_ ih
      refine ⟨by simp, by simp, ?_⟩
      simpa using bit_succ k

theorem splitBy_blocks (k : ℕ) : (blocks k).flatten.splitBy (· == ·) = blocks k := by
  apply List.splitBy_flatten
  · intro h
    obtain ⟨c, -, hc⟩ := mem_blocks h
    simp at hc
  · intro m hm
    obtain ⟨c, -, rfl⟩ := mem_blocks hm
    simp [List.replicate, List.isChain_cons_cons]
  · exact chain_blocks k

theorem general (R : List (List ℕ)) (hR : R ≠ [])
    (hrep : ∀ r ∈ R, ∃ c < 2, r = List.replicate 5 c)
    (hch : R.IsChain fun a b => ∃ ha hb, (a.getLast ha == b.head hb) = false)
    (hlast : R.getLast hR = List.replicate 5 1) : R = blocks R.length := by
  induction R with
  | nil => exact absurd rfl hR
  | cons r R ih =>
    cases R with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      simp [blocks, bit, hlast]
    | cons s t =>
      have ih' := ih (by simp) (fun x hx => hrep x (List.mem_cons_of_mem _ hx)) hch.tail
        (by rw [List.getLast_cons (by simp)] at hlast; exact hlast)
      simp only [List.length_cons] at ih' ⊢
      rw [ih'] at hch ⊢
      obtain ⟨c, hc, rfl⟩ := hrep r (by simp)
      simp only [blocks] at hch ⊢
      have h1 := (List.isChain_cons_cons.1 hch).1
      obtain ⟨_, _, h1⟩ := h1
      simp at h1
      have : c = bit (t.length + 1) := by
        have := bit_succ t.length
        unfold bit at this h1 ⊢; split <;> split at this <;> split at h1 <;> omega
      rw [this]

theorem last_digits (k : ℕ) (h : digits 5 (k + 1) ≠ []) : (digits 5 (k + 1)).getLast h = 1 := by
  induction k with
  | zero => simp [digits]
  | succ k ih =>
    have hne : digits 5 (k + 1) ≠ [] := by simp [digits]
    simp only [digits] at h ⊢
    rw [List.getLast_append_of_ne_nil (by simp)]
    exact ih hne

def v (k : ℕ) : ℕ := Nat.ofDigits 2 (digits 5 k)

theorem digits_lt (k : ℕ) : ∀ x ∈ digits 5 k, x < 2 := by
  intro x hx
  rw [digits_eq, List.mem_flatten] at hx
  obtain ⟨r, hr, hx⟩ := hx
  obtain ⟨c, hc, rfl⟩ := mem_blocks hr
  rw [List.eq_of_mem_replicate hx]; exact hc

theorem natDigits_v (k : ℕ) : Nat.digits 2 (v (k + 1)) = digits 5 (k + 1) :=
  Nat.digits_ofDigits 2 (by norm_num) _ (digits_lt _) (fun h => by rw [last_digits k h]; norm_num)

theorem v_pos (k : ℕ) : 0 < v (k + 1) := by
  rcases Nat.eq_zero_or_pos (v (k + 1)) with h | h
  · have := natDigits_v k
    rw [h] at this
    simp [digits] at this
  · exact h

theorem v_succ (k : ℕ) : v (k + 1) = 31 * bit k + 32 * v k := by
  simp only [v, digits, Nat.ofDigits_append]
  unfold bit
  split <;> simp [Nat.ofDigits, List.replicate]

theorem f_mono : StrictMono fun k => v (k + 1) := by
  apply strictMono_nat_of_lt_succ
  intro k
  show v (k + 1) < v (k + 1 + 1)
  rw [v_succ (k + 1)]
  have := v_pos k
  omega

theorem char (m : ℕ) : (0 < m ∧ AllRuns5 m) ↔ ∃ k, v (k + 1) = m := by
  constructor
  · rintro ⟨hm, hruns⟩
    set L := Nat.digits 2 m with hL
    have hLne : L ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 (by omega)
    set R := L.splitBy (· == ·) with hRdef
    have hRne : R ≠ [] := List.splitBy_ne_nil.2 hLne
    have hrep : ∀ r ∈ R, ∃ c < 2, r = List.replicate 5 c := by
      intro r hr
      have hlen := hruns r hr
      have hc := List.isChain_of_mem_splitBy hr
      have hsub : ∀ x ∈ r, x ∈ L := by
        intro x hx
        rw [← List.flatten_splitBy (· == ·) L]
        exact List.mem_flatten.2 ⟨r, hr, hx⟩
      match r, hlen, hc, hsub with
      | [a1, a2, a3, a4, a5], _, hc, hsub =>
        simp [List.isChain_cons_cons] at hc
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
        refine ⟨a1, Nat.digits_lt_base (by norm_num) (hsub a1 (by simp)), by simp [List.replicate]⟩
    have hlast : R.getLast hRne = List.replicate 5 1 := by
      obtain ⟨c, hc, hce⟩ := hrep _ (List.getLast_mem hRne)
      have h1 := List.getLast_getLast_splitBy (· == ·) hLne
      have h2 : L.getLast hLne ≠ 0 := Nat.getLast_digit_ne_zero 2 (by omega)
      have h3 : L.getLast hLne < 2 := Nat.digits_lt_base (by norm_num) (List.getLast_mem _)
      have : c = 1 := by
        simp only [← hRdef] at h1
        rw [← h1] at h2 h3
        simp only [hce, List.getLast_replicate] at h2 h3
        omega
      rw [hce, this]
    have hRb := general R hRne hrep (List.isChain_getLast_head_splitBy _ _) hlast
    have hlen : R.length ≠ 0 := by simpa using hRne
    obtain ⟨k, hk⟩ : ∃ k, R.length = k + 1 := ⟨R.length - 1, by omega⟩
    refine ⟨k, ?_⟩
    have : L = digits 5 (k + 1) := by
      rw [digits_eq, ← hk, ← hRb, hRdef, List.flatten_splitBy]
    rw [v, ← this, hL, Nat.ofDigits_digits]
  · rintro ⟨k, rfl⟩
    refine ⟨v_pos k, ?_⟩
    intro r hr
    rw [natDigits_v, digits_eq, splitBy_blocks] at hr
    obtain ⟨c, -, rfl⟩ := mem_blocks hr
    simp

theorem A_eq (n : ℕ) (hn : 1 ≤ n) : A154808 n = v n := by
  set p : ℕ → Prop := fun m => 0 < m ∧ AllRuns5 m
  have hinf : (Set.ofPred p).Infinite := by
    refine Set.infinite_of_injective_forall_mem f_mono.injective (fun k => ?_)
    exact (char _).2 ⟨k, rfl⟩
  have key := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := p) (fun k => v (k + 1))
    (by
      intro m hm
      obtain ⟨k, hk⟩ := (char m).1 hm
      exact ⟨k, fun hf => absurd hf hinf, hk⟩)
    (fun k _ => (char _).2 ⟨k, rfl⟩)
    (f_mono.strictMonoOn _)
  have := key (x := n - 1) (fun hf => absurd hf hinf)
  simp only at this
  rw [A154808, ← this]
  congr 1; omega

end KD3A154808

open OMA.S_oeis_a154808_c2 PowerSeries KD3A154808 in
theorem OMA.solution : type_of% @OMA.S_oeis_a154808_c2.main := by
  have h1 := partOne
  have hA : ∀ n : ℕ, 1 ≤ n → (A154808 n : ℤ) = a 5 n := by
    intro n hn; rw [A_eq n hn]; rfl
  refine ⟨h1, fun n hn => by rw [hA n hn]; exact h1.1 n hn, ?_, hA⟩
  have hfun : (fun n => if n = 0 then (0:ℤ) else (A154808 n : ℤ)) = a 5 := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [a, digits]
    · rw [if_neg (by omega), hA n hn]
  rw [hfun, h1.2, pow_one]
