import OMAStatements.S_mo_485549_c2
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

open OMA.S_mo_485549_c2

private theorem ten {m : ℕ} (hm : 0 < m) :
    ∀ n b : ℕ, 0 < n → b^m = 10^n → tenPower b := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b hn e
    have dv : 10 ∣ b^m := e.symm ▸ (dvd_pow_self 10 hn.ne')
    have d2 := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (show 2 ∣ 10 by decide) dv)
    have d5 := (show Nat.Prime 5 by decide).dvd_of_dvd_pow
      (dvd_trans (show 5 ∣ 10 by decide) dv)
    obtain ⟨c,rfl⟩ : 10 ∣ b := by omega
    rw [mul_pow] at e
    have le : m ≤ n := (Nat.pow_dvd_pow_iff_le_right (show 1 < 10 by decide)).mp
      ⟨c^m,e.symm⟩
    rcases le.eq_or_lt with he|hlt
    · subst n
      have hc : c^m = 1^m := Nat.mul_left_cancel (n := 10^m) (Nat.pow_pos (by decide)) (by rw [e,one_pow,mul_one])
      have := Nat.pow_left_injective hm.ne' hc
      exact ⟨1, by decide, by simp [this]⟩
    · have hc : c^m = 10^(n-m) := by
        apply Nat.mul_left_cancel (n := 10^m) (pow_pos (by decide) _)
        rw [e, ← pow_add, Nat.add_sub_of_le le]
      obtain ⟨k,hk,h⟩ := ih (n-m) (by omega) c (by omega) hc
      exact ⟨k+1, by omega, by rw [h,pow_succ,mul_comm]⟩

private theorem missing {x : ℝ} (h : ∀ i, digit x 10 i ≠ 0) {k : ℕ} (hk : 0 < k) :
    ¬simple x (10^k) := by
  have absent : ∀ i, digit x (10^k) i ≠ 0 := by
    intro i hi
    unfold digit at hi
    rw [Nat.cast_pow, ← pow_mul] at hi
    have d := dvd_trans (dvd_pow_self 10 hk.ne') (Nat.dvd_of_mod_eq_zero hi)
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hk (Nat.succ_pos i)).ne'
    rw [hj] at d
    exact h j (Nat.mod_eq_zero_of_dvd d)
  intro hs
  have hp : 0 < 10^k := Nat.pow_pos (by decide)
  have hε : 0 < 1 / ((10^k:ℕ) : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hp)
  obtain ⟨N,hN⟩ := hs 0 hp _ hε
  have e := hN N le_rfl
  have empty : ((Finset.range N).filter fun i => digit x (10^k) i = 0) = ∅ := by
    ext i
    simp [absent i]
  rw [empty, Finset.card_empty, Nat.cast_zero, zero_div, zero_sub, abs_neg,
      abs_of_pos hε] at e
  exact (lt_irrefl _ e)

theorem OMA.solution : type_of% @OMA.S_mo_485549_c2.main := by
  have eqv : ∀ b : ℕ, 1 < b → (indep b ↔ ¬tenPower b) := by
    intro b _
    constructor
    · rintro h ⟨k,hk,rfl⟩
      exact h 1 k (by decide) hk (pow_one _)
    · intro h m n hm hn e
      exact h (ten hm n b hn e)
  refine ⟨eqv, ?_⟩
  intro Full hex mono inter h₀ hs
  let P : ℕ → ℝ → Prop := fun b x =>
    if b=0 then 0 ≤ x ∧ x < 1 ∧ ∀ i, digit x 10 i ≠ 0
    else (1 < b → indep b → simple x b)
  have allP : ∀ b, Full (P b) := by
    intro b
    by_cases hb : b = 0
    · subst b
      simpa [P] using h₀
    by_cases ha : 1 < b ∧ indep b
    · apply mono _ _ (hs b ha.1 ha.2)
      intro x hx
      simp [P,hb,hx]
    · apply mono _ _ h₀
      intro x _
      simp only [P,if_neg hb]
      exact fun u v => (ha ⟨u,v⟩).elim
  obtain ⟨x,hx⟩ := hex _ (inter P allP)
  have h := hx 0
  simp only [P,if_pos rfl] at h
  refine ⟨x,h.1,h.2.1,?_⟩
  intro b hb
  constructor
  · intro hnon
    by_contra hpow
    have hi := (eqv b hb).mpr hpow
    apply hnon
    intro k hk
    have hbk := Nat.one_lt_pow hk.ne' hb
    have hxk := hx (b^k)
    simp only [P,if_neg (show b^k ≠ 0 by omega)] at hxk
    apply hxk hbk
    intro m n hm hn e
    rw [← pow_mul] at e
    exact hi _ _ (Nat.mul_pos hk hm) hn e
  · rintro ⟨k,hk,rfl⟩ hn
    exact missing h.2.2 hk (by simpa using hn 1 (by decide))
