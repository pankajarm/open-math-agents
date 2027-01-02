import OMAStatements.S_oeis_a360923_c2
import Mathlib


/-!
Proof of the edition oeis-a360923-c2. The first block is the parent's proof of Sloane's
Conjecture 2 (by @xor2k, pull request 55932, the proof on upstream main), copied with credit; only
the namespace names are changed. Its summary: Lower bound: by induction on the number of moves,
a flight of k moves from (v,a) to (0,0) has |v| ≤ k and 4a + 2v(v-1) ≤ (k-v)^2. Upper bound:
from (i,j) slow down to velocity 0 in i moves, reaching (0, j + t_{i-1}); from (0,J) a flight
of k moves exists whenever 4J ≤ k^2 (induction k -> k+2: dip to velocity -1, follow a shorter
flight shifted by velocity -1, climb back). So T(i,j) = i + g(j + t_{i-1}) with g(J) the least k
with 4J ≤ k^2, which is 1 + floor(sqrt(4J-3)) for J > 0 since squares are 0 or 1 mod 4.
-/

namespace OMA.P_oeis_a360923_c2
open OMA.S_oeis_a360923_c2

theorem reach_succ_right : ∀ (n : ℕ) (p q r : ℤ × ℤ), Reach n p q → Move q r → Reach (n + 1) p r
  | 0, p, q, r, h, hm => ⟨r, by simp only [Reach] at h; subst h; exact hm, rfl⟩
  | n + 1, p, q, r, h, hm => by
      obtain ⟨s, hs, hr⟩ := h
      exact ⟨s, hs, reach_succ_right n s q r hr hm⟩

theorem reach_trans : ∀ (m n : ℕ) (p q r : ℤ × ℤ), Reach m p q → Reach n q r → Reach (n + m) p r
  | 0, n, p, q, r, h, h' => by simp only [Reach] at h; subst h; simpa using h'
  | m + 1, n, p, q, r, h, h' => by
      obtain ⟨s, hs, hr⟩ := h
      exact ⟨s, hs, reach_trans m n s q r hr h'⟩

theorem pad : ∀ n : ℕ, Reach n (0, 0) (0, 0)
  | 0 => rfl
  | n + 1 => ⟨(0, 0), Or.inr (Or.inl (by simp)), pad n⟩

theorem shift : ∀ (k : ℕ) (p q : ℤ × ℤ), Reach k p q → ∀ c a' : ℤ,
    Reach k (p.1 + c, a') (q.1 + c, a' + (q.2 - p.2) + k * c)
  | 0, p, q, h, c, a' => by simp only [Reach] at h ⊢; subst h; simp
  | k + 1, p, q, h, c, a' => by
      obtain ⟨r, hm, hr⟩ := h
      have hr2 : r.2 = p.2 + r.1 := by
        rcases hm with h | h | h <;> rw [h]
      have ih := shift k r q hr c (a' + (r.1 + c))
      refine ⟨(r.1 + c, a' + (r.1 + c)), ?_, ?_⟩
      · rcases hm with h | h | h <;> rw [h] <;> simp [Move] <;> ring_nf <;> simp
      · convert ih using 2
        push_cast
        rw [hr2]; ring

theorem lower : ∀ (k : ℕ) (p : ℤ × ℤ), Reach k p (0, 0) →
    |p.1| ≤ k ∧ 4 * p.2 + 2 * p.1 * (p.1 - 1) ≤ ((k : ℤ) - p.1) ^ 2
  | 0, p, h => by simp only [Reach] at h; subst h; simp
  | k + 1, p, h => by
      obtain ⟨r, hm, hr⟩ := h
      obtain ⟨h1, h2⟩ := lower k r hr
      rw [abs_le] at h1 ⊢
      push_cast
      rcases hm with h | h | h <;> rw [h] at h1 h2 <;> simp only at h1 h2 <;>
        refine ⟨⟨by linarith, by linarith⟩, by nlinarith⟩

theorem descend : ∀ (i : ℕ) (a : ℤ), Reach i ((i : ℤ), a) (0, a + (((i - 1) * i / 2 : ℕ) : ℤ))
  | 0, a => by simp [Reach]
  | i + 1, a => by
      refine ⟨((i : ℤ), a + i), Or.inr (Or.inr (by push_cast; simp)), ?_⟩
      have h := descend i (a + i)
      have hn : (i + 1 - 1) * (i + 1) = (i - 1) * i + 2 * i := by
        rcases i with _ | i
        · simp
        · simp only [Nat.add_sub_cancel]; ring
      have h1 : (i + 1 - 1) * (i + 1) / 2 = i + (i - 1) * i / 2 := by
        rw [hn]; omega
      have e : a + (i : ℤ) + (((i - 1) * i / 2 : ℕ) : ℤ) = a + (((i + 1 - 1) * (i + 1) / 2 : ℕ) : ℤ) := by
        rw [h1]; push_cast; ring
      rw [e] at h
      exact h

theorem up0 : ∀ k : ℕ, (∀ J : ℕ, 4 * J ≤ k ^ 2 → Reach k (0, (J : ℤ)) (0, 0)) ∧
    (∀ J : ℕ, 4 * J ≤ (k + 1) ^ 2 → Reach (k + 1) (0, (J : ℤ)) (0, 0))
  | 0 => by
      refine ⟨fun J hJ => ?_, fun J hJ => ?_⟩
      · have : J = 0 := by omega
        subst this; rfl
      · have : J = 0 := by omega
        subst this; exact pad 1
  | k + 1 => by
      obtain ⟨hk, hk1⟩ := up0 k
      refine ⟨hk1, fun J hJ => ?_⟩
      by_cases hs : 4 * J ≤ (k + 1) ^ 2
      · exact reach_succ_right _ _ _ _ (hk1 J hs) (Or.inr (Or.inl (by simp)))
      · have hsq : 4 * k ≤ (k + 1) ^ 2 := by nlinarith [sq_nonneg ((k : ℤ) - 1)]
        have hJ0 : 4 * (J - k - 1) ≤ k ^ 2 := by
          have : (k + 1 + 1) ^ 2 = k ^ 2 + 4 * k + 4 := by ring
          omega
        have hP := hk (J - k - 1) hJ0
        have hS := shift k _ _ hP (-1) ((J : ℤ) - 1)
        have hJk : ((J - k - 1 : ℕ) : ℤ) = (J : ℤ) - k - 1 := by
          have : k + 1 ≤ J := by
            by_contra hc; push Not at hc; nlinarith
          push_cast [Nat.sub_sub, this]; ring
        rw [hJk] at hS
        have hS' : Reach k (-1, (J : ℤ) - 1) (-1, 0) := by
          convert hS using 2 <;> simp <;> ring
        refine ⟨(-1, (J : ℤ) - 1), Or.inr (Or.inr (by simp; ring)), ?_⟩
        exact reach_succ_right _ _ _ _ hS' (Or.inl (by simp))

/-- The least k with 4J ≤ k^2. -/
def g (J : ℕ) : ℕ := if J = 0 then 0 else 1 + Nat.sqrt (4 * J - 3)

theorem sq_mod (m : ℕ) : m ^ 2 % 4 = 0 ∨ m ^ 2 % 4 = 1 := by
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · have : m ^ 2 = 4 * (r * r) := by subst hr; ring
    omega
  · have : m ^ 2 = 4 * (r * r + r) + 1 := by subst hr; ring
    omega

theorem g_spec (J : ℕ) : 4 * J ≤ g J ^ 2 := by
  unfold g
  split_ifs with h
  · omega
  · have h1 := Nat.lt_succ_sqrt' (4 * J - 3)
    have h2 := sq_mod (Nat.sqrt (4 * J - 3) + 1)
    rw [show 1 + Nat.sqrt (4 * J - 3) = Nat.sqrt (4 * J - 3) + 1 by ring]
    simp only [Nat.succ_eq_add_one] at h1
    omega

theorem g_min (J k : ℕ) (h : 4 * J ≤ k ^ 2) : g J ≤ k := by
  unfold g
  split_ifs with hJ
  · omega
  · have : Nat.sqrt (4 * J - 3) < k := by
      rw [Nat.sqrt_lt']; omega
    omega

theorem key (i j : ℕ) : T i j = i + g (j + (i - 1) * i / 2) := by
  set J := j + (i - 1) * i / 2 with hJdef
  have hmem : Reach (i + g J) ((i : ℤ), (j : ℤ)) (0, 0) := by
    have h1 := descend i (j : ℤ)
    have h2 := up0 (g J)
    have h3 := h2.1 J (g_spec J)
    have h4 : ((j : ℤ) + (((i - 1) * i / 2 : ℕ) : ℤ)) = ((J : ℕ) : ℤ) := by
      rw [hJdef]; push_cast; ring
    rw [h4] at h1
    have := reach_trans _ _ _ _ _ h1 h3
    simpa [add_comm] using this
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · unfold T
    apply le_csInf (⟨i + g J, hmem⟩ : Set.Nonempty {n : ℕ | Reach n ((i : ℤ), (j : ℤ)) (0, 0)})
    intro n hn
    obtain ⟨h1, h2⟩ := lower n _ hn
    simp only at h1 h2
    rw [abs_le] at h1
    have hin : i ≤ n := by exact_mod_cast h1.2
    have he : 2 * ((i - 1) * i / 2) = (i - 1) * i :=
      Nat.two_mul_div_two_of_even (by
        have := Nat.even_mul_pred_self i
        rw [mul_comm]; exact this)
    have hc : (((i - 1) * i : ℕ) : ℤ) = (i : ℤ) * ((i : ℤ) - 1) := by
      rcases i with _ | i
      · simp
      · push_cast; simp; ring
    obtain ⟨x, hx⟩ : ∃ x, x = (i - 1) * i / 2 := ⟨_, rfl⟩
    rw [← hx] at he
    have he' : (2 : ℤ) * (x : ℤ) = (i : ℤ) * ((i : ℤ) - 1) := by
      rw [← hc]; exact_mod_cast he
    have h5 : 4 * J ≤ (n - i) ^ 2 := by
      have : ((4 * J : ℕ) : ℤ) ≤ (((n - i) ^ 2 : ℕ) : ℤ) := by
        rw [hJdef, ← hx]
        push_cast [hin]
        nlinarith
      exact_mod_cast this
    have := g_min J (n - i) h5
    omega

theorem solution_main :
    (∀ j : ℕ, 0 < j → T 0 j = 1 + Nat.sqrt (4 * j - 3)) ∧
    (∀ i j : ℕ, 0 < i → T i j = T 0 (j + (i - 1) * i / 2) + i) ∧
    (∀ i : ℕ, 2 ≤ i → T i 0 = i + 1 + Nat.sqrt (2 * i ^ 2 - 2 * i - 3)) := by
  refine ⟨fun j hj => ?_, fun i j _ => ?_, fun i hi => ?_⟩
  · rw [key]; simp [g]; omega
  · rw [key, key]; simp; ring
  · rw [key]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    have he : 2 * ((m + 2 - 1) * (m + 2) / 2) = (m + 2 - 1) * (m + 2) :=
      Nat.two_mul_div_two_of_even (by
        have := Nat.even_mul_pred_self (m + 2)
        rw [mul_comm]; exact this)
    have hx : (m + 2 - 1) * (m + 2) = m * m + 3 * m + 2 := by
      simp only [show m + 2 - 1 = m + 1 by omega]; ring
    have hy : 2 * (m + 2) ^ 2 = 2 * (m * m) + 8 * m + 8 := by ring
    simp only [g, Nat.zero_add]
    rw [if_neg (by omega)]
    have : 4 * ((m + 2 - 1) * (m + 2) / 2) - 3 = 2 * (m + 2) ^ 2 - 2 * (m + 2) - 3 := by omega
    rw [this]; ring

end OMA.P_oeis_a360923_c2

namespace OMA.P_oeis_a360923_c2
open OMA.S_oeis_a360923_c2

/-! New part (Hasler's form of Conjecture 1). With t(i) = (i - 1) i / 2 the parent gives
T(i, j) = i + g(j + t(i)), g(J) the least k with 4J <= k^2. g is monotone, and
g(u + d) <= g(u) + 2 whenever d <= g(u) + 1 (g_step). Along a row this bounds the steps by 2.
Between rows i and i + 1 the index moves from u = j + t(i) to at most u + i + 1, and
u >= t(i) gives g(u) >= i for i >= 2 (as 2 i^2 - 2 i >= i^2), g(u) >= 1 for u >= 1; the one
case left, i = 1 and u = 0, is the pair (2, 1), (1, 0). -/

theorem g_mono {u v : ℕ} (h : u ≤ v) : g u ≤ g v :=
  g_min u (g v) (le_trans (by omega) (g_spec v))

theorem g_step (u d : ℕ) (hd : d ≤ g u + 1) : g (u + d) ≤ g u + 2 := by
  apply g_min
  have h1 := g_spec u
  nlinarith

theorem t_succ (i : ℕ) : (i + 1 - 1) * (i + 1) / 2 = (i - 1) * i / 2 + i := by
  rcases i with _ | i
  · rfl
  · rw [show i + 1 + 1 - 1 = i + 1 by omega, show i + 1 - 1 = i by omega]
    have : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by norm_num)]

theorem g_ge (i u : ℕ) (hi : 2 ≤ i) (hu : (i - 1) * i / 2 ≤ u) : i ≤ g u := by
  have he : 2 * ((i - 1) * i / 2) = (i - 1) * i :=
    Nat.two_mul_div_two_of_even (by
      have := Nat.even_mul_pred_self i
      rw [mul_comm]; exact this)
  have h1 := g_spec u
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega] at he hu
  have h3 : (m + 1) * (m + 2) ≤ 2 * u := by omega
  by_contra hlt
  have h2 : g u ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

theorem up_row (i j j' : ℕ) (hj : j ≤ j' + 1) (hex : ¬ (i = 1 ∧ j = 1 ∧ j' = 0)) :
    T (i + 1) j ≤ T i j' + 3 := by
  rw [key, key, t_succ]
  set u := j' + (i - 1) * i / 2
  have hle : j + ((i - 1) * i / 2 + i) ≤ u + (i + 1) := by simp only [u]; omega
  have hg : g (j + ((i - 1) * i / 2 + i)) ≤ g u + 2 := by
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i
      · exact (g_mono (by omega)).trans (g_step u 1 (by omega))
      · by_cases hu : 1 ≤ u
        · have : 1 ≤ g u := by
            have h := g_spec u
            rcases Nat.eq_zero_or_pos (g u) with h0 | h0
            · rw [h0] at h; omega
            · exact h0
          exact (g_mono hle).trans (g_step u 2 (by omega))
        · have hu0 : u = 0 := by omega
          have hj' : j' = 0 := by simp only [u] at hu0; omega
          have hj0 : j = 0 := by subst hj'; omega
          subst hj0
          rw [hu0]
          have : g 1 ≤ 2 := g_min 1 2 (by norm_num)
          have h0 : g 0 = 0 := by simp [g]
          rw [h0]; simpa using this
    · exact (g_mono hle).trans (g_step u (i + 1) (by have := g_ge i u hi (by simp only [u]; omega); omega))
  omega

theorem down_row (i j j' : ℕ) (hj : j ≤ j' + 1) : T i j ≤ T (i + 1) j' + 3 := by
  rw [key, key, t_succ]
  have h1 : g (j + (i - 1) * i / 2) ≤ g (j' + (i - 1) * i / 2) + 2 :=
    (g_mono (by omega)).trans (g_step _ 1 (by omega))
  have h2 : g (j' + (i - 1) * i / 2) ≤ g (j' + ((i - 1) * i / 2 + i)) := g_mono (by omega)
  omega

theorem same_row (i j j' : ℕ) (hj : j ≤ j' + 1) : T i j ≤ T i j' + 3 := by
  rw [key, key]
  have h1 : g (j + (i - 1) * i / 2) ≤ g (j' + (i - 1) * i / 2) + 2 :=
    (g_mono (by omega)).trans (g_step _ 1 (by omega))
  omega

theorem neighbours : ∀ i j i' j' : ℕ, i ≤ i' + 1 → i' ≤ i + 1 → j ≤ j' + 1 → j' ≤ j + 1 →
    ¬ (i = 2 ∧ j = 1 ∧ i' = 1 ∧ j' = 0) → T i j ≤ T i' j' + 3 := by
  intro i j i' j' h1 h2 h3 _ hex
  rcases Nat.lt_trichotomy i i' with h | rfl | h
  · obtain rfl : i' = i + 1 := by omega
    exact down_row i j j' h3
  · exact same_row i j j' h3
  · obtain rfl : i = i' + 1 := by omega
    exact up_row i' j j' h3 (by rintro ⟨rfl, rfl, rfl⟩; exact hex ⟨rfl, rfl, rfl, rfl⟩)

theorem exception : T 2 1 = T 1 0 + 4 := by
  rw [key, key]
  have h2 : g 2 = 3 := by
    apply le_antisymm (g_min 2 3 (by norm_num))
    have := g_spec 2
    by_contra h
    have h' : g 2 ≤ 2 := by omega
    have : g 2 ^ 2 ≤ 4 := by nlinarith
    omega
  have h0 : g 0 = 0 := by simp [g]
  norm_num [h0, h2]

end OMA.P_oeis_a360923_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a360923_c2.main :=
  ⟨OMA.P_oeis_a360923_c2.neighbours, OMA.P_oeis_a360923_c2.exception,
    OMA.P_oeis_a360923_c2.solution_main⟩
