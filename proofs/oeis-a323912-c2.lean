import OMAStatements.S_oeis_a323912_c2
import Mathlib

/-
Route. Work in the ring of arithmetic functions over ℤ, as in the earlier proof of oeis-a323912
(pull request 29235): with E = 2 - ζ the hypotheses say a * (2φ - id) = 1, c * φ = 1, H * E = 1,
B * E = ζ, R * E = id, G * E = σ; also s * σ = 1, P * (id * φ) = 1 (Pillai's gcd-sum identity, whose
proof is adapted from the merged proof of oeis-a101035) and Q * (id * id) = 1, as n τ(n) = (id * id)(n).
A nonempty chain of divisors of n is sorted by its largest element m, and the chains with largest
element m are counted by A067824(m) (remove m), so chains = ζ * B. Then every formula reduces to
a = (id·μ) * ζ * H.
-/

namespace OMA.P_oeis_a323912_c2

open OMA.S_oeis_a323912_c2 ArithmeticFunction

def af (u : ℕ → ℤ) : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else u n, by simp⟩

lemma af_apply (u : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) : af u n = u n := by
  show (if n = 0 then 0 else u n) = u n
  rw [if_neg hn]

lemma conv (u v : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) :
    (af u * af v) n = ∑ d ∈ n.divisors, u d * v (n / d) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => af u x * af v y)]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hq : n / d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_ne_zero hd0)).ne'
  rw [af_apply u hd0, af_apply v hq]

lemma split (n : ℕ) (_hn : 2 ≤ n) (f : ℕ → ℤ) :
    ∑ d ∈ n.divisors, f d = ∑ d ∈ n.properDivisors, f d + f n := by
  rw [← Nat.cons_self_properDivisors (by omega), Finset.sum_cons]; ring

def E : ℕ → ℤ := fun n => if n = 1 then 1 else -1

lemma E_proper {n d : ℕ} (hd : d ∈ n.properDivisors) : E (n / d) = -1 := by
  rw [Nat.mem_properDivisors] at hd
  obtain ⟨⟨k, rfl⟩, hlt⟩ := hd
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hlt
    · exact h
  rw [Nat.mul_div_cancel_left _ hd0, E, if_neg]
  rintro rfl; simp at hlt

lemma ext_pos (f g : ArithmeticFunction ℤ) (h : ∀ n, n ≠ 0 → f n = g n) : f = g := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact h n hn.ne'

/-- `u * E = v` for a sequence with `u n = v n + ∑ proper u d` for `n ≥ 1`. -/
lemma rec_E (u v : ℕ → ℤ) (h : ∀ n, 1 ≤ n → u n = v n + ∑ d ∈ n.properDivisors, u d) :
    af u * af E = af v := by
  apply ext_pos
  intro n hn
  rw [conv _ _ hn, af_apply _ hn]
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    have := h 1 le_rfl
    simp [E] at this ⊢
    exact this
  · rw [split n h2, Finset.sum_congr rfl (fun d hd => by rw [E_proper hd]),
      Nat.div_self (by omega), E, if_pos rfl, h n (by omega)]
    simp [Finset.sum_neg_distrib]

lemma inv_of (u w : ℕ → ℤ) (h : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, u d * w (n / d) = if n = 1 then 1 else 0) :
    af u * af w = 1 := by
  apply ext_pos; intro n hn
  rw [conv _ _ hn, one_apply, h n (Nat.pos_of_ne_zero hn)]

/-- Pillai's identity `Sum_{k=1}^n gcd(k, n) = Sum_{d|n} d φ(n/d)` (adapted from the merged proof of
oeis-a101035). -/
lemma pillai (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((Nat.gcd k n : ℕ) : ℤ) = ∑ d ∈ n.divisors, (d : ℤ) * ((n / d).totient : ℤ) := by
  open Finset Nat in
  have h : ∑ k ∈ Icc 1 n, (k.gcd n : ℤ) = ∑ k ∈ range n, (n.gcd k : ℤ) := by
    have h₁ : ∑ k ∈ range (n + 1), (n.gcd k : ℤ) = ∑ k ∈ range n, (n.gcd k : ℤ) + n := by
      rw [sum_range_succ]; simp
    have h₂ : ∑ k ∈ range (n + 1), (n.gcd k : ℤ) = ∑ k ∈ Icc 1 n, (k.gcd n : ℤ) + n := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
      simp only [Nat.gcd_zero_right]
      rw [add_comm]
      congr 1
      exact sum_congr (by ext k; simp) (fun k _ => by rw [Nat.gcd_comm])
    linarith
  open Finset Nat in
  rw [h, ← sum_fiberwise_of_maps_to (g := fun k => n.gcd k) (t := n.divisors)]
  · refine sum_congr rfl fun d hd => ?_
    rw [sum_congr rfl (g := fun _ => (d : ℤ)), sum_const, totient_div_of_dvd (dvd_of_mem_divisors hd)]
    · simp [mul_comm]
    · intro k hk
      rw [(mem_filter.mp hk).2]
  · intro k hk
    have hn : n ≠ 0 := by have := Finset.mem_range.mp hk; omega
    simp [Nat.gcd_dvd_left, hn]

open Classical in
noncomputable def NC (D : Finset ℕ) : Finset (Finset ℕ) :=
  D.powerset.filter (fun S : Finset ℕ => S.Nonempty ∧ IsChain (· ∣ ·) (S : Set ℕ))

open Classical in
noncomputable def topCh (m : ℕ) : Finset (Finset ℕ) :=
  m.divisors.powerset.filter (fun S : Finset ℕ => m ∈ S ∧ IsChain (· ∣ ·) (S : Set ℕ))

theorem chains_eq (n : ℕ) : chains n = (NC n.divisors).card := by
  unfold chains NC
  rfl

theorem NC_card (D : Finset ℕ) (hD : ∀ x ∈ D, 0 < x ∧ ∀ y, y ∣ x → y ∈ D) :
    (NC D).card = ∑ m ∈ D, (topCh m).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun S => S.sup id) (t := D)]
  · apply Finset.sum_congr rfl
    intro m hm
    congr 1
    ext S
    simp only [NC, topCh, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hSD, hne, hch⟩, hsup⟩
      obtain ⟨x0, hx0, hx0e⟩ := Finset.exists_mem_eq_sup S hne id
      have hmS : m ∈ S := by rw [← hsup, hx0e]; exact hx0
      refine ⟨?_, hmS, hch⟩
      intro x hx
      have hxm : x ≤ m := by rw [← hsup]; exact Finset.le_sup (f := id) hx
      have hx0' : 0 < x := (hD x (hSD hx)).1
      have hm0 : 0 < m := (hD m hm).1
      rw [Nat.mem_divisors]
      refine ⟨?_, hm0.ne'⟩
      by_cases hxe : x = m
      · rw [hxe]
      · rcases hch hx hmS hxe with h | h
        · exact h
        · exact absurd (Nat.le_of_dvd hx0' h) (by omega)
    · rintro ⟨hSm, hmS, hch⟩
      have hm0 : m ≠ 0 := by
        have := hSm hmS
        exact (Nat.mem_divisors.1 this).2
      refine ⟨⟨fun x hx => ?_, ⟨m, hmS⟩, hch⟩, ?_⟩
      · exact (hD m hm).2 x (Nat.dvd_of_mem_divisors (hSm hx))
      · apply le_antisymm
        · apply Finset.sup_le
          intro x hx
          exact Nat.divisor_le (hSm hx)
        · exact Finset.le_sup (f := id) hmS
  · intro S hS
    simp only [Finset.mem_coe, NC, Finset.mem_filter, Finset.mem_powerset] at hS
    show S.sup id ∈ D
    obtain ⟨x0, hx0, hx0e⟩ := Finset.exists_mem_eq_sup S hS.2.1 id
    rw [hx0e]
    exact hS.1 hx0

theorem topCh_card (m : ℕ) (hm : 0 < m) :
    (topCh m).card = 1 + (NC m.properDivisors).card := by
  classical
  have hset : topCh m = insert {m} ((NC m.properDivisors).image (insert m)) := by
    ext S
    simp only [topCh, NC, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · rintro ⟨hSm, hmS, hch⟩
      by_cases h1 : S = {m}
      · exact Or.inl h1
      · right
        refine ⟨S.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmS⟩
        · intro x hx
          rw [Finset.mem_erase] at hx
          have hd := hSm hx.2
          rw [Nat.mem_divisors] at hd
          rw [Nat.mem_properDivisors]
          exact ⟨hd.1, lt_of_le_of_ne (Nat.le_of_dvd hm hd.1) hx.1⟩
        · rw [Finset.nonempty_iff_ne_empty]
          intro he
          apply h1
          rw [← Finset.insert_erase hmS, he]
          rfl
        · exact hch.mono (by simp)
    · rintro (rfl | ⟨S', ⟨hS'p, _, hch⟩, rfl⟩)
      · refine ⟨by simp [hm.ne'], by simp, ?_⟩
        simp
      · refine ⟨?_, Finset.mem_insert_self _ _, ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · simp [hm.ne']
          · have := hS'p hx
            rw [Nat.mem_properDivisors] at this
            rw [Nat.mem_divisors]
            exact ⟨this.1, hm.ne'⟩
        · rw [Finset.coe_insert]
          apply hch.insert
          intro b hb _
          have := hS'p hb
          rw [Nat.mem_properDivisors] at this
          exact Or.inr this.1
  have hnot : {m} ∉ (NC m.properDivisors).image (insert m) := by
    simp only [Finset.mem_image, NC, Finset.mem_filter, Finset.mem_powerset, not_exists, not_and]
    intro S' hS' heq
    obtain ⟨x, hx⟩ := hS'.2.1
    have hxm : x ∈ insert m S' := Finset.mem_insert_of_mem hx
    rw [heq, Finset.mem_singleton] at hxm
    have := hS'.1 hx
    rw [hxm, Nat.mem_properDivisors] at this
    omega
  rw [hset, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn]
  · ring
  · intro A hA B hB hAB
    have hmA : m ∉ A := by
      intro h
      simp only [Finset.mem_coe, NC, Finset.mem_filter, Finset.mem_powerset] at hA
      have := hA.1 h
      rw [Nat.mem_properDivisors] at this
      omega
    have hmB : m ∉ B := by
      intro h
      simp only [Finset.mem_coe, NC, Finset.mem_filter, Finset.mem_powerset] at hB
      have := hB.1 h
      rw [Nat.mem_properDivisors] at this
      omega
    have := congrArg (fun S => Finset.erase S m) hAB
    simp only [Finset.erase_insert hmA, Finset.erase_insert hmB] at this
    exact this

theorem topCh_rec (m : ℕ) (hm : 0 < m) :
    (topCh m).card = 1 + ∑ d ∈ m.properDivisors, (topCh d).card := by
  rw [topCh_card m hm, NC_card]
  intro x hx
  rw [Nat.mem_properDivisors] at hx
  refine ⟨Nat.pos_of_dvd_of_pos hx.1 hm, fun y hy => ?_⟩
  rw [Nat.mem_properDivisors]
  exact ⟨hy.trans hx.1, lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hx.1 hm) hy) hx.2⟩

theorem chains_sum (n : ℕ) (hn : 0 < n) :
    chains n = ∑ m ∈ n.divisors, (topCh m).card := by
  rw [chains_eq, NC_card]
  intro x hx
  rw [Nat.mem_divisors] at hx
  refine ⟨Nat.pos_of_dvd_of_pos hx.1 hn, fun y hy => ?_⟩
  rw [Nat.mem_divisors]
  exact ⟨hy.trans hx.1, hx.2⟩

theorem topCh_B (B : ℕ → ℤ) (hB1 : B 1 = 1) (hB : ∀ n : ℕ, 2 ≤ n → B n = 1 + ∑ d ∈ n.properDivisors, B d) :
    ∀ m, 0 < m → ((topCh m).card : ℤ) = B m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rw [topCh_rec m hm]
    push_cast
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · obtain rfl : m = 1 := by omega
      simp [hB1]
    · rw [hB m h2]
      congr 1
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.mem_properDivisors] at hd
      exact ih d hd.2 (Nat.pos_of_dvd_of_pos hd.1 hm)


theorem chains_conv (B : ℕ → ℤ) (hB1 : B 1 = 1)
    (hB : ∀ n : ℕ, 2 ≤ n → B n = 1 + ∑ d ∈ n.properDivisors, B d) :
    af (fun n => (chains n : ℤ)) = af B * af (fun _ => 1) := by
  apply ext_pos; intro n hn
  rw [af_apply _ hn, conv _ _ hn, chains_sum n (Nat.pos_of_ne_zero hn)]
  push_cast
  apply Finset.sum_congr rfl
  intro m hm
  rw [topCh_B B hB1 hB m (Nat.pos_of_mem_divisors hm), mul_one]

theorem solve (a c H B s P R G Q : ℕ → ℤ)
    (hah : a 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n →
        a n = -∑ d ∈ n.properDivisors,
          (2 * (Nat.totient (n / d) : ℤ) - ((n / d : ℕ) : ℤ)) * a d)
    (hc : ∀ n : ℕ, 1 ≤ n →
        ∑ d ∈ n.divisors, c d * (Nat.totient (n / d) : ℤ) = if n = 1 then 1 else 0)
    (hHh : H 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → H n = ∑ d ∈ n.properDivisors, H d)
    (hBh : B 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n → B n = 1 + ∑ d ∈ n.properDivisors, B d)
    (hs : ∀ n : ℕ, 1 ≤ n →
        ∑ d ∈ n.divisors, s d * (ArithmeticFunction.sigma 1 (n / d) : ℤ) =
          if n = 1 then 1 else 0)
    (hP : ∀ n : ℕ, 1 ≤ n →
        ∑ d ∈ n.divisors, P d * ∑ k ∈ Finset.Icc 1 (n / d), ((Nat.gcd k (n / d) : ℕ) : ℤ) =
          if n = 1 then 1 else 0)
    (hR : ∀ n : ℕ, 1 ≤ n → R n = (n : ℤ) + ∑ d ∈ n.properDivisors, R d)
    (hG : ∀ n : ℕ, 1 ≤ n →
        G n = (ArithmeticFunction.sigma 1 n : ℤ) + ∑ d ∈ n.properDivisors, G d)
    (hQ : ∀ n : ℕ, 1 ≤ n →
        ∑ d ∈ n.divisors, Q d * (((n / d : ℕ) : ℤ) * ((n / d).divisors.card : ℤ)) =
          if n = 1 then 1 else 0)
    (n : ℕ) (hn : 1 ≤ n) :
    (a n = ∑ d ∈ n.divisors, c d * H (n / d) ∧
          a n = ∑ d ∈ n.divisors, H d * c (n / d)) ∧
        a n = ∑ d ∈ n.divisors, ((d : ℤ) * ArithmeticFunction.moebius d) * B (n / d) ∧
        a n = ∑ d ∈ n.divisors, s d * (chains (n / d) : ℤ) ∧
        (a n : ℚ) = ∑ d ∈ n.divisors, (∑ e ∈ d.divisors, (c e : ℚ)) *
          (((H (n / d) : ℚ) + (ArithmeticFunction.moebius (n / d) : ℚ)) / 2) ∧
        a n = ∑ d ∈ n.divisors, P d * R (n / d) ∧
        a n = ∑ d ∈ n.divisors, G d * Q (n / d) := by
  obtain ⟨ha1, ha⟩ := hah
  obtain ⟨hH1, hH⟩ := hHh
  obtain ⟨hB1, hB⟩ := hBh
  set Φ := af (fun n => (Nat.totient n : ℤ))
  set Z := af (fun _ => 1)
  set I := af (fun n => (n : ℤ))
  set F := af (fun n => 2 * (Nat.totient n : ℤ) - (n : ℤ))
  set M := af (fun d => (d : ℤ) * moebius d)
  set Mu := af (fun d => (moebius d : ℤ))
  set S := af (fun n => (ArithmeticFunction.sigma 1 n : ℤ))
  set Γ := af (fun n => ∑ k ∈ Finset.Icc 1 n, ((Nat.gcd k n : ℕ) : ℤ))
  set T := af (fun n => (n : ℤ) * (n.divisors.card : ℤ))
  have hA : af a * F = 1 := by
    apply ext_pos; intro n hn
    rw [conv _ _ hn, one_apply]
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl : n = 1 := by omega
      simp [ha1]
    · rw [split n h2, if_neg (by omega), ha n h2, Nat.div_self (by omega)]
      simp only [Nat.totient_one, Nat.cast_one]
      rw [← Finset.sum_congr rfl (fun d _ => mul_comm _ _)]
      ring
  have hC : af c * Φ = 1 := inv_of _ _ hc
  have hHE : af H * af E = 1 := by
    have := rec_E H (fun n => if n = 1 then 1 else 0) (fun n h1 => by
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · obtain rfl : n = 1 := by omega
        simp [hH1]
      · rw [if_neg (by omega), hH n h2]; ring)
    rw [this]
    apply ext_pos; intro n hn
    rw [af_apply _ hn, one_apply]
  have hBE : af B * af E = Z := rec_E B (fun _ => 1) (fun n h1 => by
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · obtain rfl : n = 1 := by omega
        simp [hB1]
      · exact hB n h2)
  have hZΦ : Z * Φ = I := by
    apply ext_pos; intro n hn
    rw [conv _ _ hn, af_apply _ hn]
    simp only [one_mul]
    rw [Nat.sum_div_divisors n (fun d => (Nat.totient d : ℤ))]
    exact_mod_cast Nat.sum_totient n
  have hΦE : Φ * af E = F := by
    apply ext_pos; intro n hn
    rw [conv _ _ hn, af_apply _ hn]
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl : n = 1 := by omega
      simp [E]
    · rw [split n h2, Finset.sum_congr rfl (fun d hd => by rw [E_proper hd]),
        Nat.div_self (by omega), E, if_pos rfl]
      have hs := Nat.sum_totient n
      have : (∑ d ∈ n.divisors, (Nat.totient d : ℤ)) = n := by exact_mod_cast hs
      rw [split n h2] at this
      simp only [mul_neg, mul_one, Finset.sum_neg_distrib]
      linarith
  have hMuZ : Mu * Z = 1 := by
    apply ext_pos; intro n hn
    rw [conv _ _ hn, one_apply]
    have hm := DFunLike.congr_fun moebius_mul_coe_zeta n
    rw [coe_mul_zeta_apply, one_apply] at hm
    simp only [mul_one]
    exact hm
  have hMI : M * I = 1 := by
    apply ext_pos; intro n hn
    rw [conv _ _ hn, one_apply]
    have : ∑ d ∈ n.divisors, (d : ℤ) * moebius d * ((n / d : ℕ) : ℤ) =
        (n : ℤ) * ∑ d ∈ n.divisors, moebius d := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
      have h' : ((n / d : ℕ) : ℤ) * d = n := by exact_mod_cast this
      linear_combination moebius d * h'
    rw [this]
    have hm := DFunLike.congr_fun moebius_mul_coe_zeta n
    rw [coe_mul_zeta_apply, one_apply] at hm
    rw [hm]
    split_ifs with h1 <;> simp [h1]
  have hEZ : af E + Z = 1 + 1 := by
    apply ext_pos; intro n hn
    rw [ArithmeticFunction.add_apply, ArithmeticFunction.add_apply, af_apply _ hn, af_apply _ hn,
      one_apply, E]
    split_ifs <;> norm_num
  have hSZ : S = I * Z := by
    apply ext_pos; intro n hn
    rw [conv _ _ hn, af_apply _ hn, ArithmeticFunction.sigma_one_apply]
    push_cast
    simp
  have hΓ : Γ = I * Φ := by
    apply ext_pos; intro n hn
    rw [conv _ _ hn, af_apply _ hn, pillai]
  have hT : T = I * I := by
    apply ext_pos; intro n hn
    rw [conv _ _ hn, af_apply _ hn]
    have : ∀ d ∈ n.divisors, (d : ℤ) * ((n / d : ℕ) : ℤ) = n := by
      intro d hd
      have := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      exact_mod_cast this
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsS : af s * S = 1 := inv_of _ _ hs
  have hPΓ : af P * Γ = 1 := inv_of _ _ hP
  have hQT : af Q * T = 1 := inv_of _ _ (fun n h1 => by
    rw [← hQ n h1])
  have hRE : af R * af E = I := rec_E R (fun n => (n : ℤ)) hR
  have hGE : af G * af E = S := rec_E G (fun n => (ArithmeticFunction.sigma 1 n : ℤ)) hG
  -- algebra
  have key1 : af a = af c * af H := by
    calc af a = af a * (af c * Φ * (af H * af E)) := by rw [hC, hHE]; ring
      _ = (af a * F) * (af c * af H) := by rw [← hΦE]; ring
      _ = af c * af H := by rw [hA]; ring
  have hMZ : M * Z = af c := by
    calc M * Z = M * Z * (af c * Φ) := by rw [hC]; ring
      _ = (M * (Z * Φ)) * af c := by ring
      _ = af c := by rw [hZΦ, hMI]; ring
  have hBZ : af B = Z * af H := by
    calc af B = af B * (af H * af E) := by rw [hHE]; ring
      _ = (af B * af E) * af H := by ring
      _ = Z * af H := by rw [hBE]
  have key2 : af a = M * af B := by
    rw [key1, hBZ, ← hMZ]; ring
  have hsZ : af s * Z = M := by
    calc af s * Z = af s * Z * (I * M) := by rw [mul_comm I M, hMI]; ring
      _ = (af s * (I * Z)) * M := by ring
      _ = M := by rw [← hSZ, hsS]; ring
  have key3 : af a = af s * af (fun n => (chains n : ℤ)) := by
    rw [chains_conv B hB1 hB, hBZ, key1, ← hMZ]
    calc M * Z * af H = (af s * Z) * Z * af H := by rw [hsZ]
      _ = af s * (Z * af H * Z) := by ring
  have hH2 : af H + af H - af H * Z = 1 := by
    linear_combination hHE - (af H) * hEZ
  have key4 : af a + af a = (af c * Z) * (af H + Mu) := by
    rw [key1]
    linear_combination (af c) * hH2 - (af c) * hMuZ
  have hPI : af P * I = af c := by
    calc af P * I = af P * I * (af c * Φ) := by rw [hC]; ring
      _ = (af P * (I * Φ)) * af c := by ring
      _ = af c := by rw [← hΓ, hPΓ]; ring
  have hRH : af R = I * af H := by
    calc af R = af R * (af H * af E) := by rw [hHE]; ring
      _ = (af R * af E) * af H := by ring
      _ = I * af H := by rw [hRE]
  have key5 : af a = af P * af R := by
    rw [key1, hRH, ← hPI]; ring
  have hQI : af Q * I = M := by
    calc af Q * I = af Q * I * (I * M) := by rw [mul_comm I M, hMI]; ring
      _ = (af Q * (I * I)) * M := by ring
      _ = M := by rw [← hT, hQT]; ring
  have hGH : af G = S * af H := by
    calc af G = af G * (af H * af E) := by rw [hHE]; ring
      _ = (af G * af E) * af H := by ring
      _ = S * af H := by rw [hGE]
  have key6 : af a = af G * af Q := by
    rw [hGH, hSZ, key1, ← hMZ]
    calc M * Z * af H = (af Q * I) * Z * af H := by rw [hQI]
      _ = I * Z * af H * af Q := by ring
  have hn0 : n ≠ 0 := by omega
  have ev : ∀ f : ℕ → ℤ, ∀ x y : ArithmeticFunction ℤ, af f = x * y → f n = (x * y) n := by
    intro f x y h
    rw [← h, af_apply _ hn0]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ev a _ _ key1, conv _ _ hn0]
  · rw [ev a _ _ (key1.trans (mul_comm _ _)), conv _ _ hn0]
  · rw [ev a _ _ key2, conv _ _ hn0]
  · rw [ev a _ _ key3, conv _ _ hn0]
  · have hcZ : af c * Z = af (fun d => ∑ e ∈ d.divisors, c e) := by
      apply ext_pos; intro m hm
      rw [conv _ _ hm, af_apply _ hm, ← Nat.sum_div_divisors m c]
      simp
    have hHM : af H + Mu = af (fun m => H m + moebius m) := by
      apply ext_pos; intro m hm
      rw [ArithmeticFunction.add_apply, af_apply _ hm, af_apply _ hm, af_apply _ hm]
    rw [hcZ, hHM] at key4
    have h4 := DFunLike.congr_fun key4 n
    rw [ArithmeticFunction.add_apply, af_apply _ hn0, conv _ _ hn0] at h4
    have h4q : ((a n + a n : ℤ) : ℚ) =
        ((∑ d ∈ n.divisors, (∑ e ∈ d.divisors, c e) * (H (n / d) + moebius (n / d)) : ℤ) : ℚ) := by
      rw [h4]
    push_cast at h4q
    have : ∑ d ∈ n.divisors, (∑ e ∈ d.divisors, (c e : ℚ)) *
          (((H (n / d) : ℚ) + (ArithmeticFunction.moebius (n / d) : ℚ)) / 2) =
        (∑ d ∈ n.divisors, (∑ e ∈ d.divisors, (c e : ℚ)) *
          ((H (n / d) : ℚ) + (ArithmeticFunction.moebius (n / d) : ℚ))) / 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [this, ← h4q]
    ring
  · rw [ev a _ _ key5, conv _ _ hn0]
  · rw [ev a _ _ key6, conv _ _ hn0]

end OMA.P_oeis_a323912_c2

open OMA.P_oeis_a323912_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a323912_c2.main :=
  fun a c H B s P R G Q ha hc hH hB hs hP hR hG hQ n hn =>
    solve a c H B s P R G Q ha hc hH hB hs hP hR hG hQ n hn
