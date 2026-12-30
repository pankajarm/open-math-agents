import OMAStatements.S_oeis_a160850_c2
import Mathlib

/-!
Proof of Barker's generating function and recurrence for the number of lines
through a 10 X n grid, from the definition of the count.

Plan. A line of the grid with primitive direction (u, v) is recorded by any
grid point p with p + (u, v) in the grid, and exactly one such point per line
has no predecessor on the line. So the number of lines with direction (u, v),
u ≥ 1, is (n-u)(10-|v|) - (n-2u)(10-2|v|) with truncated subtractions, and
there are n vertical lines. Summing over the coprime directions and taking
second differences in n gives a(n+2) - 2 a(n+1) + a(n) = p(n+1), where p is
a sum of coprimality indicators; from 3 on, p is a sum of four functions of
periods 4, 5, 6 and 7. Barker's operator is (1-E)^2 times a factor divisible
by each 1 - E^P, which gives the recurrence. The first 22 values follow from
the second differences, and with the recurrence they give the generating
function coefficient by coefficient.
-/

namespace OMA.P_oeis_a160850_c2

open Finset
open OMA.S_oeis_a160850_c2

/-- base points: p and p + (u, v) lie in the grid -/
def R (n u : ℕ) (v : ℤ) : Finset (ℕ × ℕ) :=
  (grid n).filter fun p => p.1 + u < n ∧ 0 ≤ (p.2 : ℤ) + v ∧ (p.2 : ℤ) + v < 10

def phi (u : ℕ) (v : ℤ) (p : ℕ × ℕ) : Line :=
  ((u : ℤ), v, (u : ℤ) * (p.2 : ℤ) - v * (p.1 : ℤ))

def ok (u : ℕ) (v : ℤ) : Prop := (u = 0 → v = 1) ∧ Nat.gcd u v.natAbs = 1

instance (u : ℕ) (v : ℤ) : Decidable (ok u v) := by unfold ok; infer_instance

lemma mem_grid (n : ℕ) (p : ℕ × ℕ) : p ∈ grid n ↔ p.1 < n ∧ p.2 < 10 := by
  unfold grid
  rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range, Finset.mem_range]

lemma mem_R (n u : ℕ) (v : ℤ) (p : ℕ × ℕ) :
    p ∈ R n u v ↔ (p.1 < n ∧ p.2 < 10) ∧ p.1 + u < n ∧ 0 ≤ (p.2 : ℤ) + v ∧ (p.2 : ℤ) + v < 10 := by
  unfold R
  rw [Finset.mem_filter, mem_grid]

lemma mem_lines (n : ℕ) (L : Line) :
    L ∈ lines n ↔ ∃ u : ℕ, ∃ v : ℤ, ok u v ∧ ∃ p ∈ R n u v, phi u v p = L := by
  constructor
  · intro h
    unfold lines at h
    rw [Finset.mem_image] at h
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := h
    rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, mem_grid, mem_grid] at hpq
    obtain ⟨⟨⟨hp1, hp2⟩, hq1, hq2⟩, hlex⟩ := hpq
    simp only at hp1 hp2 hq1 hq2 hlex
    obtain ⟨dx, hdx⟩ : ∃ dx : ℤ, dx = (q.1 : ℤ) - p.1 := ⟨_, rfl⟩
    obtain ⟨dy, hdy⟩ : ∃ dy : ℤ, dy = (q.2 : ℤ) - p.2 := ⟨_, rfl⟩
    have hne : dx ≠ 0 ∨ dy ≠ 0 := by omega
    have hgpos : 0 < Int.gcd dx dy := Int.gcd_pos_iff.mpr hne
    have hd1 : ((Int.gcd dx dy : ℕ) : ℤ) ∣ dx := Int.gcd_dvd_left dx dy
    have hd2 : ((Int.gcd dx dy : ℕ) : ℤ) ∣ dy := Int.gcd_dvd_right dx dy
    have hco : Int.gcd (dx / (Int.gcd dx dy : ℕ)) (dy / (Int.gcd dx dy : ℕ)) = 1 :=
      Int.gcd_div_gcd_div_gcd hgpos
    obtain ⟨g, hg⟩ : ∃ g : ℤ, g = ((Int.gcd dx dy : ℕ) : ℤ) := ⟨_, rfl⟩
    have hg1 : 1 ≤ g := by rw [hg]; exact_mod_cast hgpos
    rw [← hg] at hd1 hd2 hco
    obtain ⟨u', hu'⟩ : ∃ u' : ℤ, u' = dx / g := ⟨_, rfl⟩
    obtain ⟨v', hv'⟩ : ∃ v' : ℤ, v' = dy / g := ⟨_, rfl⟩
    have hxu : u' * g = dx := by rw [hu']; exact Int.ediv_mul_cancel hd1
    have hyv : v' * g = dy := by rw [hv']; exact Int.ediv_mul_cancel hd2
    rw [← hu', ← hv'] at hco
    have hdx0 : 0 ≤ dx := by omega
    have hu0 : 0 ≤ u' := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have hule : u' ≤ dx := by nlinarith
    have hline : line p q = (u', v', u' * (p.2 : ℤ) - v' * (p.1 : ℤ)) := by
      unfold line
      simp only
      rw [← hdx, ← hdy]
      have : ((Nat.gcd dx.natAbs dy.natAbs : ℕ) : ℤ) = g := by rw [hg]; rfl
      rw [this, ← hu', ← hv']
    refine ⟨u'.toNat, v', ⟨?_, ?_⟩, p, ?_, ?_⟩
    · intro h0
      have hu'0 : u' = 0 := by omega
      rw [hu'0, Int.gcd_zero_left] at hco
      have hdx00 : dx = 0 := by rw [← hxu, hu'0]; ring
      have hdypos : 0 < dy := by omega
      have hv'pos : 0 < v' := by
        by_contra hneg
        push Not at hneg
        nlinarith
      omega
    · have : Int.gcd u' v' = Nat.gcd u'.natAbs v'.natAbs := rfl
      rw [this] at hco
      have h2 : u'.natAbs = u'.toNat := by omega
      rw [← h2]; exact hco
    · rw [mem_R]
      have hv1 : (0 ≤ v' ∧ v' ≤ dy) ∨ (v' < 0 ∧ dy ≤ v') := by
        rcases le_or_gt 0 v' with h | h
        · left; exact ⟨h, by nlinarith⟩
        · right; exact ⟨h, by nlinarith⟩
      refine ⟨⟨hp1, hp2⟩, ?_, ?_, ?_⟩ <;> omega
    · rw [hline]
      unfold phi
      have : ((u'.toNat : ℕ) : ℤ) = u' := Int.toNat_of_nonneg hu0
      rw [this]
  · rintro ⟨u, v, ⟨hok1, hok2⟩, p, hp, rfl⟩
    rw [mem_R] at hp
    obtain ⟨⟨hp1, hp2⟩, hp3, hp4, hp5⟩ := hp
    unfold lines
    rw [Finset.mem_image]
    have hcast : ((((p.2 : ℤ) + v).toNat : ℕ) : ℤ) = (p.2 : ℤ) + v := Int.toNat_of_nonneg hp4
    refine ⟨(p, (p.1 + u, ((p.2 : ℤ) + v).toNat)), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, mem_grid, mem_grid]
      refine ⟨⟨⟨hp1, hp2⟩, hp3, by simp only; omega⟩, ?_⟩
      simp only
      by_cases h0 : u = 0
      · right
        have := hok1 h0
        omega
      · left; omega
    · simp only
      unfold line phi
      simp only
      have hdx : (((p.1 + u : ℕ) : ℤ)) - (p.1 : ℤ) = (u : ℤ) := by push_cast; ring
      have hdy : ((((p.2 : ℤ) + v).toNat : ℕ) : ℤ) - (p.2 : ℤ) = v := by rw [hcast]; ring
      rw [hdx, hdy, Int.natAbs_natCast, hok2]
      simp

/-! ### Counting the lines of one direction -/

lemma card_vertical (n : ℕ) : ((R n 0 1).image (phi 0 1)).card = n := by
  have : (R n 0 1).image (phi 0 1) = (range n).image (fun x : ℕ => ((0 : ℤ), (1 : ℤ), -(x : ℤ))) := by
    ext L
    simp only [Finset.mem_image, mem_R, Finset.mem_range, phi]
    constructor
    · rintro ⟨p, ⟨⟨h1, _⟩, _⟩, rfl⟩
      exact ⟨p.1, h1, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x, 0), ⟨⟨hx, by norm_num⟩, by simpa using hx, by norm_num, by norm_num⟩, by simp⟩
  rw [this, Finset.card_image_of_injective, Finset.card_range]
  intro x y h
  simp only [Prod.mk.injEq, neg_inj, Nat.cast_inj, true_and] at h
  exact h

/-- first points: base points whose predecessor is not a base point -/
def F (n u : ℕ) (v : ℤ) : Finset (ℕ × ℕ) :=
  (R n u v).filter fun p => ¬ (u ≤ p.1 ∧ 0 ≤ (p.2 : ℤ) - v ∧ (p.2 : ℤ) - v < 10)

lemma descend (n u : ℕ) (v : ℤ) (hu : 1 ≤ u) :
    ∀ m : ℕ, ∀ p ∈ R n u v, p.1 = m → ∃ p0 ∈ F n u v, phi u v p0 = phi u v p := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p hp hm
    by_cases hF : (u ≤ p.1 ∧ 0 ≤ (p.2 : ℤ) - v ∧ (p.2 : ℤ) - v < 10)
    · obtain ⟨h1, h2, h3⟩ := hF
      have hpR := hp
      rw [mem_R] at hp
      obtain ⟨⟨hp1, hp2⟩, hp3, hp4, hp5⟩ := hp
      have hcast : ((((p.2 : ℤ) - v).toNat : ℕ) : ℤ) = (p.2 : ℤ) - v := Int.toNat_of_nonneg h2
      have hq : (p.1 - u, ((p.2 : ℤ) - v).toNat) ∈ R n u v := by
        rw [mem_R]
        simp only
        refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
      obtain ⟨p0, hp0, he⟩ := ih (p.1 - u) (by omega) _ hq rfl
      refine ⟨p0, hp0, ?_⟩
      rw [he]
      unfold phi
      simp only [hcast]
      have : ((p.1 - u : ℕ) : ℤ) = (p.1 : ℤ) - u := by omega
      rw [this]
      congr 2
      ring
    · exact ⟨p, by unfold F; rw [Finset.mem_filter]; exact ⟨hp, hF⟩, rfl⟩

lemma inj_aux (n u : ℕ) (v : ℤ) (hu : 1 ≤ u) (hc : Nat.gcd u v.natAbs = 1)
    (p q : ℕ × ℕ) (hp : p ∈ R n u v) (hq : q ∈ F n u v) (hle : p.1 ≤ q.1)
    (he : phi u v p = phi u v q) : p = q := by
  unfold F at hq
  rw [Finset.mem_filter, mem_R] at hq
  rw [mem_R] at hp
  obtain ⟨⟨⟨hq1, hq2⟩, hq3, hq4, hq5⟩, hq6⟩ := hq
  obtain ⟨⟨hp1, hp2⟩, hp3, hp4, hp5⟩ := hp
  unfold phi at he
  simp only [Prod.mk.injEq, true_and] at he
  -- u (q.2 - p.2) = v (q.1 - p.1)
  have h1 : (u : ℤ) * ((q.2 : ℤ) - p.2) = v * ((q.1 : ℤ) - p.1) := by linarith
  have hcop : IsCoprime (u : ℤ) v := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Int.gcd (u : ℤ) v = Nat.gcd u v.natAbs := by
      show Nat.gcd (u : ℤ).natAbs v.natAbs = _
      rw [Int.natAbs_natCast]
    rw [this]; exact hc
  have hdvd : (u : ℤ) ∣ (q.1 : ℤ) - p.1 := by
    have : (u : ℤ) ∣ v * ((q.1 : ℤ) - p.1) := ⟨_, h1.symm⟩
    exact hcop.dvd_of_dvd_mul_left this
  obtain ⟨k, hk⟩ := hdvd
  have hupos : (0 : ℤ) < u := by exact_mod_cast hu
  have hk0 : 0 ≤ k := by
    by_contra hneg
    push Not at hneg
    have : (u : ℤ) * k < 0 := mul_neg_of_pos_of_neg hupos hneg
    omega
  have h2 : (q.2 : ℤ) - p.2 = v * k := by
    have : (u : ℤ) * ((q.2 : ℤ) - p.2) = (u : ℤ) * (v * k) := by rw [h1, hk]; ring
    exact mul_left_cancel₀ (ne_of_gt hupos) this
  rcases eq_or_lt_of_le hk0 with hk00 | hkpos
  · rw [← hk00] at hk h2
    apply Prod.ext <;> omega
  · exfalso
    apply hq6
    -- q - d = p + (k-1) d
    obtain ⟨z, hz⟩ : ∃ z : ℤ, z = v * (k - 1) := ⟨_, rfl⟩
    have hz1 : (q.2 : ℤ) - v = p.2 + z := by rw [hz]; linarith
    have hz2 : (0 ≤ z ∧ z ≤ v * k) ∨ (z ≤ 0 ∧ v * k ≤ z) := by
      rcases le_or_gt 0 v with h | h
      · left; rw [hz]; exact ⟨mul_nonneg h (by omega), by nlinarith⟩
      · right; rw [hz]; exact ⟨by nlinarith, by nlinarith⟩
    have hu1 : (u : ℤ) ≤ (u : ℤ) * k := by nlinarith
    refine ⟨by omega, by omega, by omega⟩

lemma card_dir (n u : ℕ) (v : ℤ) (hu : 1 ≤ u) (hv1 : -9 ≤ v) (hv2 : v ≤ 9)
    (hc : Nat.gcd u v.natAbs = 1) :
    ((R n u v).image (phi u v)).card
      = (n - u) * (10 - v.natAbs) - (n - 2 * u) * (10 - 2 * v.natAbs) := by
  have him : (R n u v).image (phi u v) = (F n u v).image (phi u v) := by
    apply Finset.Subset.antisymm
    · intro L hL
      rw [Finset.mem_image] at hL ⊢
      obtain ⟨p, hp, rfl⟩ := hL
      exact descend n u v hu p.1 p hp rfl
    · exact Finset.image_subset_image (Finset.filter_subset _ _)
  have hFR : ∀ p ∈ F n u v, p ∈ R n u v := fun p hp => (Finset.mem_filter.mp hp).1
  have hinj : Set.InjOn (phi u v) (F n u v : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    rcases le_total p.1 q.1 with h | h
    · exact inj_aux n u v hu hc p q (hFR p hp) hq h he
    · exact (inj_aux n u v hu hc q p (hFR q hq) hp h he.symm).symm
  rw [him, Finset.card_image_of_injOn hinj]
  -- the cardinality of F
  have hsplit : (F n u v).card + ((R n u v).filter
      fun p => (u ≤ p.1 ∧ 0 ≤ (p.2 : ℤ) - v ∧ (p.2 : ℤ) - v < 10)).card = (R n u v).card := by
    unfold F
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have hR : R n u v = (range (n - u)) ×ˢ ((range 10).filter
      fun y : ℕ => 0 ≤ (y : ℤ) + v ∧ (y : ℤ) + v < 10) := by
    ext p
    rw [mem_R, Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    omega
  have hR2 : ((R n u v).filter
      fun p => (u ≤ p.1 ∧ 0 ≤ (p.2 : ℤ) - v ∧ (p.2 : ℤ) - v < 10))
      = (Ico u (n - u)) ×ˢ ((range 10).filter
      fun y : ℕ => (0 ≤ (y : ℤ) + v ∧ (y : ℤ) + v < 10) ∧ 0 ≤ (y : ℤ) - v ∧ (y : ℤ) - v < 10) := by
    ext p
    rw [Finset.mem_filter, mem_R, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ico]
    omega
  rw [hR2, hR, Finset.card_product, Finset.card_product, Finset.card_range, Nat.card_Ico] at hsplit
  have hA : ((range 10).filter fun y : ℕ => 0 ≤ (y : ℤ) + v ∧ (y : ℤ) + v < 10).card
      = 10 - v.natAbs := by
    interval_cases v <;> decide
  have hB : ((range 10).filter fun y : ℕ =>
      (0 ≤ (y : ℤ) + v ∧ (y : ℤ) + v < 10) ∧ 0 ≤ (y : ℤ) - v ∧ (y : ℤ) - v < 10).card
      = 10 - 2 * v.natAbs := by
    interval_cases v <;> decide
  rw [hA, hB] at hsplit
  have : n - u - u = n - 2 * u := by omega
  rw [this] at hsplit
  omega

/-! ### Summing over the directions -/

noncomputable def D (n : ℕ) : Finset (ℕ × ℤ) :=
  ((range n) ×ˢ (Icc (-9 : ℤ) 9)).filter fun d => ok d.1 d.2

lemma lines_eq (n : ℕ) :
    lines n = (D n).biUnion fun d => (R n d.1 d.2).image (phi d.1 d.2) := by
  ext L
  rw [mem_lines, Finset.mem_biUnion]
  constructor
  · rintro ⟨u, v, hok, p, hp, rfl⟩
    refine ⟨(u, v), ?_, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    unfold D
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    rw [mem_R] at hp
    exact ⟨⟨by omega, by omega, by omega⟩, hok⟩
  · rintro ⟨⟨u, v⟩, hd, hL⟩
    rw [Finset.mem_image] at hL
    obtain ⟨p, hp, rfl⟩ := hL
    unfold D at hd
    rw [Finset.mem_filter] at hd
    exact ⟨u, v, hd.2, p, hp, rfl⟩

def cnt (n u : ℕ) (v : ℤ) : ℕ :=
  if u = 0 then n else (n - u) * (10 - v.natAbs) - (n - 2 * u) * (10 - 2 * v.natAbs)

lemma card_lines (n : ℕ) : (lines n).card = ∑ d ∈ D n, cnt n d.1 d.2 := by
  rw [lines_eq, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    rintro ⟨u, v⟩ hd
    unfold D at hd
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hd
    obtain ⟨⟨_, hv1, hv2⟩, hok1, hok2⟩ := hd
    simp only at hv1 hv2 hok1 hok2 ⊢
    unfold cnt
    by_cases h0 : u = 0
    · subst h0
      rw [hok1 rfl, if_pos rfl]
      exact card_vertical n
    · rw [if_neg h0]
      exact card_dir n u v (by omega) hv1 hv2 hok2
  · rintro ⟨u, v⟩ _ ⟨u', v'⟩ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro L h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨p, _, rfl⟩ := h1
    obtain ⟨q, _, hq⟩ := h2
    unfold phi at hq
    simp only [Prod.mk.injEq] at hq
    apply hne
    apply Prod.ext
    · simp only
      exact_mod_cast hq.1.symm
    · simp only
      exact hq.2.1.symm

/-- indicator of gcd (u, y) = 1 -/
def gy (y u : ℕ) : ℤ := if Nat.gcd u y = 1 then 1 else 0

/-- indicator of: t is even and gcd (t/2, y) = 1 -/
def hy (y t : ℕ) : ℤ := if t % 2 = 0 then gy y (t / 2) else 0

def TA (y n N : ℕ) : ℤ := ∑ u ∈ Ico 1 N, gy y u * ((n - u : ℕ) : ℤ)

def TB (y n N : ℕ) : ℤ := ∑ u ∈ Ico 1 N, gy y u * ((n - 2 * u : ℕ) : ℤ)

lemma seq_eq (n N : ℕ) (h : n ≤ N) (hN : 1 ≤ N) :
    S_oeis_a160850_c2.sequence n = (n : ℤ) + ∑ v ∈ Icc (-9 : ℤ) 9,
      (((10 - v.natAbs : ℕ) : ℤ) * TA v.natAbs n N
        - ((10 - 2 * v.natAbs : ℕ) : ℤ) * TB v.natAbs n N) := by
  unfold S_oeis_a160850_c2.sequence
  rw [card_lines]
  push_cast
  unfold D
  rw [Finset.sum_filter, Finset.sum_product]
  simp only
  have hext : ∑ u ∈ range n, ∑ v ∈ Icc (-9 : ℤ) 9, (if ok u v then (cnt n u v : ℤ) else 0)
      = ∑ u ∈ range N, ∑ v ∈ Icc (-9 : ℤ) 9, (if ok u v then (cnt n u v : ℤ) else 0) := by
    apply Finset.sum_subset
    · intro u hu
      rw [Finset.mem_range] at hu ⊢
      omega
    · intro u _ hu
      rw [Finset.mem_range] at hu
      apply Finset.sum_eq_zero
      intro v _
      have hc0 : cnt n u v = 0 := by
        unfold cnt
        split_ifs with h0
        · omega
        · have h1 : n - u = 0 := by omega
          have h2 : n - 2 * u = 0 := by omega
          rw [h1, h2]
          simp
      rw [hc0]
      simp
  rw [hext, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
  simp only [zero_add]
  congr 1
  · rw [Finset.sum_eq_single (1 : ℤ)]
    · have hok : ok 0 1 := ⟨fun _ => rfl, by decide⟩
      rw [if_pos hok]
      unfold cnt
      simp
    · intro v _ hv
      rw [if_neg]
      intro hok
      exact hv (hok.1 rfl)
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_Icc]
      omega
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    unfold TA TB
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mem_Ico] at hu
    rw [Finset.mem_Icc] at hv
    have hu0 : u ≠ 0 := by omega
    unfold gy
    by_cases hg : Nat.gcd u v.natAbs = 1
    · have hok : ok u v := ⟨fun h0 => absurd h0 hu0, hg⟩
      rw [if_pos hok, if_pos hg]
      unfold cnt
      rw [if_neg hu0]
      have hle : (n - 2 * u) * (10 - 2 * v.natAbs) ≤ (n - u) * (10 - v.natAbs) :=
        Nat.mul_le_mul (by omega) (by omega)
      rw [Nat.cast_sub hle]
      push_cast
      ring
    · have hok : ¬ ok u v := fun h => hg h.2
      rw [if_neg hok, if_neg hg]
      ring

/-! ### Second differences -/

lemma TA_d2 (y n N : ℕ) (h : n + 2 ≤ N) :
    TA y (n + 2) N - 2 * TA y (n + 1) N + TA y n N = gy y (n + 1) := by
  unfold TA
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.sum_eq_single (n + 1)]
  · have a1 : ((n + 2 - (n + 1) : ℕ) : ℤ) = 1 := by omega
    have a2 : ((n + 1 - (n + 1) : ℕ) : ℤ) = 0 := by omega
    have a3 : ((n - (n + 1) : ℕ) : ℤ) = 0 := by omega
    rw [a1, a2, a3]
    ring
  · intro u hu hne
    rw [Finset.mem_Ico] at hu
    have h0 : ((n + 2 - u : ℕ) : ℤ) - 2 * ((n + 1 - u : ℕ) : ℤ) + ((n - u : ℕ) : ℤ) = 0 := by
      omega
    linear_combination (gy y u) * h0
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_Ico]
    omega

lemma TB_d2 (y n N : ℕ) (h : n + 2 ≤ N) :
    TB y (n + 2) N - 2 * TB y (n + 1) N + TB y n N = hy y (n + 1) := by
  unfold TB hy
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  by_cases hp : (n + 1) % 2 = 0
  · rw [if_pos hp, Finset.sum_eq_single ((n + 1) / 2)]
    · have a1 : ((n + 2 - 2 * ((n + 1) / 2) : ℕ) : ℤ) = 1 := by omega
      have a2 : ((n + 1 - 2 * ((n + 1) / 2) : ℕ) : ℤ) = 0 := by omega
      have a3 : ((n - 2 * ((n + 1) / 2) : ℕ) : ℤ) = 0 := by omega
      rw [a1, a2, a3]
      ring
    · intro u hu hne
      have h0 : ((n + 2 - 2 * u : ℕ) : ℤ) - 2 * ((n + 1 - 2 * u : ℕ) : ℤ)
          + ((n - 2 * u : ℕ) : ℤ) = 0 := by omega
      linear_combination (gy y u) * h0
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_Ico]
      omega
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro u hu
    have h0 : ((n + 2 - 2 * u : ℕ) : ℤ) - 2 * ((n + 1 - 2 * u : ℕ) : ℤ)
        + ((n - 2 * u : ℕ) : ℤ) = 0 := by omega
    linear_combination (gy y u) * h0

/-- the second difference of the count -/
noncomputable def p (t : ℕ) : ℤ := ∑ v ∈ Icc (-9 : ℤ) 9,
  (((10 - v.natAbs : ℕ) : ℤ) * gy v.natAbs t - ((10 - 2 * v.natAbs : ℕ) : ℤ) * hy v.natAbs t)

lemma seq_d2 (n : ℕ) : S_oeis_a160850_c2.sequence (n + 2) - 2 * S_oeis_a160850_c2.sequence (n + 1) + S_oeis_a160850_c2.sequence n = p (n + 1) := by
  rw [seq_eq (n + 2) (n + 2) le_rfl (by omega), seq_eq (n + 1) (n + 2) (by omega) (by omega),
    seq_eq n (n + 2) (by omega) (by omega)]
  have key : ∀ v : ℤ,
      (((10 - v.natAbs : ℕ) : ℤ) * TA v.natAbs (n + 2) (n + 2)
        - ((10 - 2 * v.natAbs : ℕ) : ℤ) * TB v.natAbs (n + 2) (n + 2))
      - 2 * (((10 - v.natAbs : ℕ) : ℤ) * TA v.natAbs (n + 1) (n + 2)
        - ((10 - 2 * v.natAbs : ℕ) : ℤ) * TB v.natAbs (n + 1) (n + 2))
      + (((10 - v.natAbs : ℕ) : ℤ) * TA v.natAbs n (n + 2)
        - ((10 - 2 * v.natAbs : ℕ) : ℤ) * TB v.natAbs n (n + 2))
      = ((10 - v.natAbs : ℕ) : ℤ) * gy v.natAbs (n + 1)
        - ((10 - 2 * v.natAbs : ℕ) : ℤ) * hy v.natAbs (n + 1) := by
    intro v
    linear_combination ((10 - v.natAbs : ℕ) : ℤ) * TA_d2 v.natAbs n (n + 2) le_rfl
      - ((10 - 2 * v.natAbs : ℕ) : ℤ) * TB_d2 v.natAbs n (n + 2) le_rfl
  have key2 := Finset.sum_congr (rfl : Icc (-9 : ℤ) 9 = Icc (-9 : ℤ) 9) (fun v _ => key v)
  unfold p
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at key2 ⊢
  push_cast
  linarith

/-! ### The second difference is a sum of periodic functions -/

lemma icc_eq : Icc (-9 : ℤ) 9 = {-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by
  ext v
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

lemma gy0 (t : ℕ) (ht : 3 ≤ t) : gy 0 t = 0 := by
  unfold gy
  simp only [Nat.gcd_zero_right]
  rw [if_neg (by omega)]

lemma hy0 (t : ℕ) (ht : 3 ≤ t) : hy 0 t = 0 := by
  unfold hy gy
  simp only [Nat.gcd_zero_right]
  split_ifs <;> omega

lemma gy_pow (q e : ℕ) (he : 0 < e) (u : ℕ) : gy (q ^ e) u = gy q u := by
  unfold gy
  have h := Nat.coprime_pow_right_iff he u q
  unfold Nat.Coprime at h
  simp only [h]

lemma gy4 (u : ℕ) : gy 4 u = gy 2 u := gy_pow 2 2 (by norm_num) u

lemma hy4 (t : ℕ) : hy 4 t = hy 2 t := by
  unfold hy; rw [gy4]

lemma gy8 (u : ℕ) : gy 8 u = gy 2 u := gy_pow 2 3 (by norm_num) u

lemma gy9 (u : ℕ) : gy 9 u = gy 3 u := gy_pow 3 2 (by norm_num) u

lemma gy_per (y c u : ℕ) : gy y (u + c * y) = gy y u := by
  unfold gy
  simp only [Nat.gcd_add_mul_right_left]

lemma hy_per (y c t : ℕ) : hy y (t + 2 * (c * y)) = hy y t := by
  unfold hy
  have h1 : (t + 2 * (c * y)) % 2 = t % 2 := by omega
  have h2 : (t + 2 * (c * y)) / 2 = t / 2 + c * y := by omega
  rw [h1, h2, gy_per]

def p4 (t : ℕ) : ℤ := 18 * gy 1 t + 32 * gy 2 t - 16 * hy 1 t - 16 * hy 2 t
def p5 (t : ℕ) : ℤ := 10 * gy 5 t
def p6 (t : ℕ) : ℤ := 16 * gy 3 t + 8 * gy 6 t - 8 * hy 3 t
def p7 (t : ℕ) : ℤ := 6 * gy 7 t

lemma p_split (t : ℕ) (ht : 3 ≤ t) : p t = p4 t + p5 t + p6 t + p7 t := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy0 t ht, hy0 t ht, gy4, hy4, gy8, gy9]
  unfold p4 p5 p6 p7
  ring

lemma p4_per (t : ℕ) : p4 (t + 4) = p4 t := by
  unfold p4
  rw [show gy 1 (t + 4) = gy 1 t from gy_per 1 4 t,
    show gy 2 (t + 4) = gy 2 t from gy_per 2 2 t,
    show hy 1 (t + 4) = hy 1 t from hy_per 1 2 t,
    show hy 2 (t + 4) = hy 2 t from hy_per 2 1 t]

lemma p5_per (t : ℕ) : p5 (t + 5) = p5 t := by
  unfold p5
  rw [show gy 5 (t + 5) = gy 5 t from gy_per 5 1 t]

lemma p6_per (t : ℕ) : p6 (t + 6) = p6 t := by
  unfold p6
  rw [show gy 3 (t + 6) = gy 3 t from gy_per 3 2 t,
    show gy 6 (t + 6) = gy 6 t from gy_per 6 1 t,
    show hy 3 (t + 6) = hy 3 t from hy_per 3 1 t]

lemma p7_per (t : ℕ) : p7 (t + 7) = p7 t := by
  unfold p7
  rw [show gy 7 (t + 7) = gy 7 t from gy_per 7 1 t]

/-! ### The recurrence -/

lemma recur (k : ℕ) : S_oeis_a160850_c2.sequence (k + 22) = - S_oeis_a160850_c2.sequence (k + 20) + S_oeis_a160850_c2.sequence (k + 17) + S_oeis_a160850_c2.sequence (k + 16) + 2*S_oeis_a160850_c2.sequence (k + 15) + S_oeis_a160850_c2.sequence (k + 14) + S_oeis_a160850_c2.sequence (k + 13) - S_oeis_a160850_c2.sequence (k + 11) - S_oeis_a160850_c2.sequence (k + 10) - 2*S_oeis_a160850_c2.sequence (k + 9) - S_oeis_a160850_c2.sequence (k + 8) - S_oeis_a160850_c2.sequence (k + 7) + S_oeis_a160850_c2.sequence (k + 4) + S_oeis_a160850_c2.sequence (k + 2) := by
  have d2 : S_oeis_a160850_c2.sequence (k + 4) - 2 * S_oeis_a160850_c2.sequence (k + 3) + S_oeis_a160850_c2.sequence (k + 2) = p (k + 3) := seq_d2 (k + 2)
  have d3 : S_oeis_a160850_c2.sequence (k + 5) - 2 * S_oeis_a160850_c2.sequence (k + 4) + S_oeis_a160850_c2.sequence (k + 3) = p (k + 4) := seq_d2 (k + 3)
  have d4 : S_oeis_a160850_c2.sequence (k + 6) - 2 * S_oeis_a160850_c2.sequence (k + 5) + S_oeis_a160850_c2.sequence (k + 4) = p (k + 5) := seq_d2 (k + 4)
  have d5 : S_oeis_a160850_c2.sequence (k + 7) - 2 * S_oeis_a160850_c2.sequence (k + 6) + S_oeis_a160850_c2.sequence (k + 5) = p (k + 6) := seq_d2 (k + 5)
  have d6 : S_oeis_a160850_c2.sequence (k + 8) - 2 * S_oeis_a160850_c2.sequence (k + 7) + S_oeis_a160850_c2.sequence (k + 6) = p (k + 7) := seq_d2 (k + 6)
  have d7 : S_oeis_a160850_c2.sequence (k + 9) - 2 * S_oeis_a160850_c2.sequence (k + 8) + S_oeis_a160850_c2.sequence (k + 7) = p (k + 8) := seq_d2 (k + 7)
  have d8 : S_oeis_a160850_c2.sequence (k + 10) - 2 * S_oeis_a160850_c2.sequence (k + 9) + S_oeis_a160850_c2.sequence (k + 8) = p (k + 9) := seq_d2 (k + 8)
  have d9 : S_oeis_a160850_c2.sequence (k + 11) - 2 * S_oeis_a160850_c2.sequence (k + 10) + S_oeis_a160850_c2.sequence (k + 9) = p (k + 10) := seq_d2 (k + 9)
  have d10 : S_oeis_a160850_c2.sequence (k + 12) - 2 * S_oeis_a160850_c2.sequence (k + 11) + S_oeis_a160850_c2.sequence (k + 10) = p (k + 11) := seq_d2 (k + 10)
  have d11 : S_oeis_a160850_c2.sequence (k + 13) - 2 * S_oeis_a160850_c2.sequence (k + 12) + S_oeis_a160850_c2.sequence (k + 11) = p (k + 12) := seq_d2 (k + 11)
  have d12 : S_oeis_a160850_c2.sequence (k + 14) - 2 * S_oeis_a160850_c2.sequence (k + 13) + S_oeis_a160850_c2.sequence (k + 12) = p (k + 13) := seq_d2 (k + 12)
  have d13 : S_oeis_a160850_c2.sequence (k + 15) - 2 * S_oeis_a160850_c2.sequence (k + 14) + S_oeis_a160850_c2.sequence (k + 13) = p (k + 14) := seq_d2 (k + 13)
  have d14 : S_oeis_a160850_c2.sequence (k + 16) - 2 * S_oeis_a160850_c2.sequence (k + 15) + S_oeis_a160850_c2.sequence (k + 14) = p (k + 15) := seq_d2 (k + 14)
  have d15 : S_oeis_a160850_c2.sequence (k + 17) - 2 * S_oeis_a160850_c2.sequence (k + 16) + S_oeis_a160850_c2.sequence (k + 15) = p (k + 16) := seq_d2 (k + 15)
  have d16 : S_oeis_a160850_c2.sequence (k + 18) - 2 * S_oeis_a160850_c2.sequence (k + 17) + S_oeis_a160850_c2.sequence (k + 16) = p (k + 17) := seq_d2 (k + 16)
  have d17 : S_oeis_a160850_c2.sequence (k + 19) - 2 * S_oeis_a160850_c2.sequence (k + 18) + S_oeis_a160850_c2.sequence (k + 17) = p (k + 18) := seq_d2 (k + 17)
  have d18 : S_oeis_a160850_c2.sequence (k + 20) - 2 * S_oeis_a160850_c2.sequence (k + 19) + S_oeis_a160850_c2.sequence (k + 18) = p (k + 19) := seq_d2 (k + 18)
  have d19 : S_oeis_a160850_c2.sequence (k + 21) - 2 * S_oeis_a160850_c2.sequence (k + 20) + S_oeis_a160850_c2.sequence (k + 19) = p (k + 20) := seq_d2 (k + 19)
  have d20 : S_oeis_a160850_c2.sequence (k + 22) - 2 * S_oeis_a160850_c2.sequence (k + 21) + S_oeis_a160850_c2.sequence (k + 20) = p (k + 21) := seq_d2 (k + 20)
  have s3 : p (k + 3) = p4 (k + 3) + p5 (k + 3) + p6 (k + 3) + p7 (k + 3) := p_split (k + 3) (by omega)
  have s4 : p (k + 4) = p4 (k + 4) + p5 (k + 4) + p6 (k + 4) + p7 (k + 4) := p_split (k + 4) (by omega)
  have s5 : p (k + 5) = p4 (k + 5) + p5 (k + 5) + p6 (k + 5) + p7 (k + 5) := p_split (k + 5) (by omega)
  have s6 : p (k + 6) = p4 (k + 6) + p5 (k + 6) + p6 (k + 6) + p7 (k + 6) := p_split (k + 6) (by omega)
  have s7 : p (k + 7) = p4 (k + 7) + p5 (k + 7) + p6 (k + 7) + p7 (k + 7) := p_split (k + 7) (by omega)
  have s8 : p (k + 8) = p4 (k + 8) + p5 (k + 8) + p6 (k + 8) + p7 (k + 8) := p_split (k + 8) (by omega)
  have s9 : p (k + 9) = p4 (k + 9) + p5 (k + 9) + p6 (k + 9) + p7 (k + 9) := p_split (k + 9) (by omega)
  have s10 : p (k + 10) = p4 (k + 10) + p5 (k + 10) + p6 (k + 10) + p7 (k + 10) := p_split (k + 10) (by omega)
  have s11 : p (k + 11) = p4 (k + 11) + p5 (k + 11) + p6 (k + 11) + p7 (k + 11) := p_split (k + 11) (by omega)
  have s12 : p (k + 12) = p4 (k + 12) + p5 (k + 12) + p6 (k + 12) + p7 (k + 12) := p_split (k + 12) (by omega)
  have s13 : p (k + 13) = p4 (k + 13) + p5 (k + 13) + p6 (k + 13) + p7 (k + 13) := p_split (k + 13) (by omega)
  have s14 : p (k + 14) = p4 (k + 14) + p5 (k + 14) + p6 (k + 14) + p7 (k + 14) := p_split (k + 14) (by omega)
  have s15 : p (k + 15) = p4 (k + 15) + p5 (k + 15) + p6 (k + 15) + p7 (k + 15) := p_split (k + 15) (by omega)
  have s16 : p (k + 16) = p4 (k + 16) + p5 (k + 16) + p6 (k + 16) + p7 (k + 16) := p_split (k + 16) (by omega)
  have s17 : p (k + 17) = p4 (k + 17) + p5 (k + 17) + p6 (k + 17) + p7 (k + 17) := p_split (k + 17) (by omega)
  have s18 : p (k + 18) = p4 (k + 18) + p5 (k + 18) + p6 (k + 18) + p7 (k + 18) := p_split (k + 18) (by omega)
  have s19 : p (k + 19) = p4 (k + 19) + p5 (k + 19) + p6 (k + 19) + p7 (k + 19) := p_split (k + 19) (by omega)
  have s20 : p (k + 20) = p4 (k + 20) + p5 (k + 20) + p6 (k + 20) + p7 (k + 20) := p_split (k + 20) (by omega)
  have s21 : p (k + 21) = p4 (k + 21) + p5 (k + 21) + p6 (k + 21) + p7 (k + 21) := p_split (k + 21) (by omega)
  have r4_21 : p4 (k + 21) = p4 (k + 17) := p4_per (k + 17)
  have r4_20 : p4 (k + 20) = p4 (k + 16) := p4_per (k + 16)
  have r4_19 : p4 (k + 19) = p4 (k + 15) := p4_per (k + 15)
  have r4_18 : p4 (k + 18) = p4 (k + 14) := p4_per (k + 14)
  have r4_17 : p4 (k + 17) = p4 (k + 13) := p4_per (k + 13)
  have r4_16 : p4 (k + 16) = p4 (k + 12) := p4_per (k + 12)
  have r4_15 : p4 (k + 15) = p4 (k + 11) := p4_per (k + 11)
  have r4_14 : p4 (k + 14) = p4 (k + 10) := p4_per (k + 10)
  have r4_13 : p4 (k + 13) = p4 (k + 9) := p4_per (k + 9)
  have r4_12 : p4 (k + 12) = p4 (k + 8) := p4_per (k + 8)
  have r4_11 : p4 (k + 11) = p4 (k + 7) := p4_per (k + 7)
  have r4_10 : p4 (k + 10) = p4 (k + 6) := p4_per (k + 6)
  have r4_9 : p4 (k + 9) = p4 (k + 5) := p4_per (k + 5)
  have r4_8 : p4 (k + 8) = p4 (k + 4) := p4_per (k + 4)
  have r4_7 : p4 (k + 7) = p4 (k + 3) := p4_per (k + 3)
  have r5_21 : p5 (k + 21) = p5 (k + 16) := p5_per (k + 16)
  have r5_20 : p5 (k + 20) = p5 (k + 15) := p5_per (k + 15)
  have r5_19 : p5 (k + 19) = p5 (k + 14) := p5_per (k + 14)
  have r5_18 : p5 (k + 18) = p5 (k + 13) := p5_per (k + 13)
  have r5_17 : p5 (k + 17) = p5 (k + 12) := p5_per (k + 12)
  have r5_16 : p5 (k + 16) = p5 (k + 11) := p5_per (k + 11)
  have r5_15 : p5 (k + 15) = p5 (k + 10) := p5_per (k + 10)
  have r5_14 : p5 (k + 14) = p5 (k + 9) := p5_per (k + 9)
  have r5_13 : p5 (k + 13) = p5 (k + 8) := p5_per (k + 8)
  have r5_12 : p5 (k + 12) = p5 (k + 7) := p5_per (k + 7)
  have r5_11 : p5 (k + 11) = p5 (k + 6) := p5_per (k + 6)
  have r5_10 : p5 (k + 10) = p5 (k + 5) := p5_per (k + 5)
  have r5_9 : p5 (k + 9) = p5 (k + 4) := p5_per (k + 4)
  have r5_8 : p5 (k + 8) = p5 (k + 3) := p5_per (k + 3)
  have r6_21 : p6 (k + 21) = p6 (k + 15) := p6_per (k + 15)
  have r6_20 : p6 (k + 20) = p6 (k + 14) := p6_per (k + 14)
  have r6_19 : p6 (k + 19) = p6 (k + 13) := p6_per (k + 13)
  have r6_18 : p6 (k + 18) = p6 (k + 12) := p6_per (k + 12)
  have r6_17 : p6 (k + 17) = p6 (k + 11) := p6_per (k + 11)
  have r6_16 : p6 (k + 16) = p6 (k + 10) := p6_per (k + 10)
  have r6_15 : p6 (k + 15) = p6 (k + 9) := p6_per (k + 9)
  have r6_14 : p6 (k + 14) = p6 (k + 8) := p6_per (k + 8)
  have r6_13 : p6 (k + 13) = p6 (k + 7) := p6_per (k + 7)
  have r6_12 : p6 (k + 12) = p6 (k + 6) := p6_per (k + 6)
  have r6_11 : p6 (k + 11) = p6 (k + 5) := p6_per (k + 5)
  have r6_10 : p6 (k + 10) = p6 (k + 4) := p6_per (k + 4)
  have r6_9 : p6 (k + 9) = p6 (k + 3) := p6_per (k + 3)
  have r7_21 : p7 (k + 21) = p7 (k + 14) := p7_per (k + 14)
  have r7_20 : p7 (k + 20) = p7 (k + 13) := p7_per (k + 13)
  have r7_19 : p7 (k + 19) = p7 (k + 12) := p7_per (k + 12)
  have r7_18 : p7 (k + 18) = p7 (k + 11) := p7_per (k + 11)
  have r7_17 : p7 (k + 17) = p7 (k + 10) := p7_per (k + 10)
  have r7_16 : p7 (k + 16) = p7 (k + 9) := p7_per (k + 9)
  have r7_15 : p7 (k + 15) = p7 (k + 8) := p7_per (k + 8)
  have r7_14 : p7 (k + 14) = p7 (k + 7) := p7_per (k + 7)
  have r7_13 : p7 (k + 13) = p7 (k + 6) := p7_per (k + 6)
  have r7_12 : p7 (k + 12) = p7 (k + 5) := p7_per (k + 5)
  have r7_11 : p7 (k + 11) = p7 (k + 4) := p7_per (k + 4)
  have r7_10 : p7 (k + 10) = p7 (k + 3) := p7_per (k + 3)
  linear_combination (1) * d20 + (1) * s21 + (2) * d19 + (2) * s20 + (4) * d18 + (4) * s19 +
    (6) * d17 + (6) * s18 + (8) * d16 + (8) * s17 + (9) * d15 + (9) * s16 +
    (9) * d14 + (9) * s15 + (7) * d13 + (7) * s14 + (4) * d12 + (4) * s13 +
    (-4) * d10 + (-4) * s11 + (-7) * d9 + (-7) * s10 + (-9) * d8 + (-9) * s9 +
    (-9) * d7 + (-9) * s8 + (-8) * d6 + (-8) * s7 + (-6) * d5 + (-6) * s6 +
    (-4) * d4 + (-4) * s5 + (-2) * d3 + (-2) * s4 + (-1) * d2 + (-1) * s3 +
    (1) * r4_21 + (2) * r4_20 + (4) * r4_19 + (6) * r4_18 + (9) * r4_17 + (11) * r4_16 +
    (13) * r4_15 + (13) * r4_14 + (13) * r4_13 + (11) * r4_12 + (9) * r4_11 + (6) * r4_10 +
    (4) * r4_9 + (2) * r4_8 + (1) * r4_7 + (1) * r5_21 + (2) * r5_20 + (4) * r5_19 +
    (6) * r5_18 + (8) * r5_17 + (10) * r5_16 + (11) * r5_15 + (11) * r5_14 + (10) * r5_13 +
    (8) * r5_12 + (6) * r5_11 + (4) * r5_10 + (2) * r5_9 + (1) * r5_8 + (1) * r6_21 +
    (2) * r6_20 + (4) * r6_19 + (6) * r6_18 + (8) * r6_17 + (9) * r6_16 + (10) * r6_15 +
    (9) * r6_14 + (8) * r6_13 + (6) * r6_12 + (4) * r6_11 + (2) * r6_10 + (1) * r6_9 +
    (1) * r7_21 + (2) * r7_20 + (4) * r7_19 + (6) * r7_18 + (8) * r7_17 + (9) * r7_16 +
    (9) * r7_15 + (8) * r7_14 + (6) * r7_13 + (4) * r7_12 + (2) * r7_11 + (1) * r7_10

/-! ### The first values -/

lemma pv1 : p 1 = 100 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv2 : p 2 = 0 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv3 : p 3 = 66 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv4 : p 4 = 26 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv5 : p 5 = 80 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv6 : p 6 = 2 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv7 : p 7 = 84 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv8 : p 8 = 26 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv9 : p 9 = 66 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv10 : p 10 = 0 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv11 : p 11 = 90 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv12 : p 12 = 18 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv13 : p 13 = 90 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv14 : p 14 = 4 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv15 : p 15 = 56 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv16 : p 16 = 26 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv17 : p 17 = 90 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv18 : p 18 = 2 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv19 : p 19 = 90 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma pv20 : p 20 = 16 := by
  unfold p
  rw [icc_eq]
  simp [Finset.sum_insert, gy, hy, Nat.odd_iff]

lemma v0 : S_oeis_a160850_c2.sequence 0 = 0 := by
  rw [seq_eq 0 1 (by omega) le_rfl]
  simp [TA, TB]

lemma v1 : S_oeis_a160850_c2.sequence 1 = 1 := by
  rw [seq_eq 1 1 le_rfl le_rfl]
  simp [TA, TB]

lemma v2 : S_oeis_a160850_c2.sequence 2 = 102 := by
  have h := seq_d2 0
  simp only [Nat.zero_add] at h
  rw [pv1, v1, v0] at h
  linarith

lemma v3 : S_oeis_a160850_c2.sequence 3 = 203 := by
  have h := seq_d2 1
  simp only [Nat.reduceAdd] at h
  rw [pv2, v2, v1] at h
  linarith

lemma v4 : S_oeis_a160850_c2.sequence 4 = 370 := by
  have h := seq_d2 2
  simp only [Nat.reduceAdd] at h
  rw [pv3, v3, v2] at h
  linarith

lemma v5 : S_oeis_a160850_c2.sequence 5 = 563 := by
  have h := seq_d2 3
  simp only [Nat.reduceAdd] at h
  rw [pv4, v4, v3] at h
  linarith

lemma v6 : S_oeis_a160850_c2.sequence 6 = 836 := by
  have h := seq_d2 4
  simp only [Nat.reduceAdd] at h
  rw [pv5, v5, v4] at h
  linarith

lemma v7 : S_oeis_a160850_c2.sequence 7 = 1111 := by
  have h := seq_d2 5
  simp only [Nat.reduceAdd] at h
  rw [pv6, v6, v5] at h
  linarith

lemma v8 : S_oeis_a160850_c2.sequence 8 = 1470 := by
  have h := seq_d2 6
  simp only [Nat.reduceAdd] at h
  rw [pv7, v7, v6] at h
  linarith

lemma v9 : S_oeis_a160850_c2.sequence 9 = 1855 := by
  have h := seq_d2 7
  simp only [Nat.reduceAdd] at h
  rw [pv8, v8, v7] at h
  linarith

lemma v10 : S_oeis_a160850_c2.sequence 10 = 2306 := by
  have h := seq_d2 8
  simp only [Nat.reduceAdd] at h
  rw [pv9, v9, v8] at h
  linarith

lemma v11 : S_oeis_a160850_c2.sequence 11 = 2757 := by
  have h := seq_d2 9
  simp only [Nat.reduceAdd] at h
  rw [pv10, v10, v9] at h
  linarith

lemma v12 : S_oeis_a160850_c2.sequence 12 = 3298 := by
  have h := seq_d2 10
  simp only [Nat.reduceAdd] at h
  rw [pv11, v11, v10] at h
  linarith

lemma v13 : S_oeis_a160850_c2.sequence 13 = 3857 := by
  have h := seq_d2 11
  simp only [Nat.reduceAdd] at h
  rw [pv12, v12, v11] at h
  linarith

lemma v14 : S_oeis_a160850_c2.sequence 14 = 4506 := by
  have h := seq_d2 12
  simp only [Nat.reduceAdd] at h
  rw [pv13, v13, v12] at h
  linarith

lemma v15 : S_oeis_a160850_c2.sequence 15 = 5159 := by
  have h := seq_d2 13
  simp only [Nat.reduceAdd] at h
  rw [pv14, v14, v13] at h
  linarith

lemma v16 : S_oeis_a160850_c2.sequence 16 = 5868 := by
  have h := seq_d2 14
  simp only [Nat.reduceAdd] at h
  rw [pv15, v15, v14] at h
  linarith

lemma v17 : S_oeis_a160850_c2.sequence 17 = 6603 := by
  have h := seq_d2 15
  simp only [Nat.reduceAdd] at h
  rw [pv16, v16, v15] at h
  linarith

lemma v18 : S_oeis_a160850_c2.sequence 18 = 7428 := by
  have h := seq_d2 16
  simp only [Nat.reduceAdd] at h
  rw [pv17, v17, v16] at h
  linarith

lemma v19 : S_oeis_a160850_c2.sequence 19 = 8255 := by
  have h := seq_d2 17
  simp only [Nat.reduceAdd] at h
  rw [pv18, v18, v17] at h
  linarith

lemma v20 : S_oeis_a160850_c2.sequence 20 = 9172 := by
  have h := seq_d2 18
  simp only [Nat.reduceAdd] at h
  rw [pv19, v19, v18] at h
  linarith

lemma v21 : S_oeis_a160850_c2.sequence 21 = 10105 := by
  have h := seq_d2 19
  simp only [Nat.reduceAdd] at h
  rw [pv20, v20, v19] at h
  linarith

/-! ### The generating function -/

lemma coeff_term (c : ℤ) (d n : ℕ) :
    PowerSeries.coeff n (((c : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ d) = if n = d then c else 0 := by
  have h : ((c : ℤ) : PowerSeries ℤ) = PowerSeries.C c := (map_intCast (PowerSeries.C (R := ℤ)) c).symm
  rw [h, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp

lemma recur_n : ∀ n : ℕ, 21 < n → S_oeis_a160850_c2.sequence n = - S_oeis_a160850_c2.sequence (n-2) + S_oeis_a160850_c2.sequence (n-5) + S_oeis_a160850_c2.sequence (n-6) + 2*S_oeis_a160850_c2.sequence (n-7) + S_oeis_a160850_c2.sequence (n-8) + S_oeis_a160850_c2.sequence (n-9) - S_oeis_a160850_c2.sequence (n-11) - S_oeis_a160850_c2.sequence (n-12) - 2*S_oeis_a160850_c2.sequence (n-13) - S_oeis_a160850_c2.sequence (n-14) - S_oeis_a160850_c2.sequence (n-15) + S_oeis_a160850_c2.sequence (n-18) + S_oeis_a160850_c2.sequence (n-20) := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 22 := ⟨n - 22, by omega⟩
  simp only [Nat.reduceSubDiff]
  exact recur j

open PowerSeries in
set_option maxHeartbeats 4000000 in
lemma gf : PowerSeries.mk S_oeis_a160850_c2.sequence * (((1-X)^3*(1+X)*(1-X+X^2)*(1+X^2)*(1+X+X^2)*(1+X+X^2+X^3+X^4)*(1+X+X^2+X^3+X^4+X^5+X^6)) : PowerSeries ℤ) = X*(1 + 102*X + 204*X^2 + 472*X^3 + 766*X^4 + 1205*X^5 + 1571*X^6 + 1999*X^7 + 2188*X^8 + 2334*X^9 + 2168*X^10 + 1959*X^11 + 1531*X^12 + 1165*X^13 + 746*X^14 + 462*X^15 + 214*X^16 + 112*X^17 + 21*X^18 + 10*X^19 + 10*X^20) := by
  have hden : (((1-X)^3*(1+X)*(1-X+X^2)*(1+X^2)*(1+X+X^2)*(1+X+X^2+X^3+X^4)*(1+X+X^2+X^3+X^4+X^5+X^6)) : PowerSeries ℤ) = 1 + X^2 - X^5 - X^6 - X^7 - X^7 - X^8 - X^9 + X^11 + X^12 + X^13 + X^13 + X^14 + X^15 - X^18 - X^20 := by ring
  have hnum : ((X*(1 + 102*X + 204*X^2 + 472*X^3 + 766*X^4 + 1205*X^5 + 1571*X^6 + 1999*X^7 + 2188*X^8 + 2334*X^9 + 2168*X^10 + 1959*X^11 + 1531*X^12 + 1165*X^13 + 746*X^14 + 462*X^15 + 214*X^16 + 112*X^17 + 21*X^18 + 10*X^19 + 10*X^20)) : PowerSeries ℤ) = ((1 : ℤ) : PowerSeries ℤ) * X^1 + ((102 : ℤ) : PowerSeries ℤ) * X^2 + ((204 : ℤ) : PowerSeries ℤ) * X^3 + ((472 : ℤ) : PowerSeries ℤ) * X^4 + ((766 : ℤ) : PowerSeries ℤ) * X^5 + ((1205 : ℤ) : PowerSeries ℤ) * X^6 + ((1571 : ℤ) : PowerSeries ℤ) * X^7 + ((1999 : ℤ) : PowerSeries ℤ) * X^8 + ((2188 : ℤ) : PowerSeries ℤ) * X^9 + ((2334 : ℤ) : PowerSeries ℤ) * X^10 + ((2168 : ℤ) : PowerSeries ℤ) * X^11 + ((1959 : ℤ) : PowerSeries ℤ) * X^12 + ((1531 : ℤ) : PowerSeries ℤ) * X^13 + ((1165 : ℤ) : PowerSeries ℤ) * X^14 + ((746 : ℤ) : PowerSeries ℤ) * X^15 + ((462 : ℤ) : PowerSeries ℤ) * X^16 + ((214 : ℤ) : PowerSeries ℤ) * X^17 + ((112 : ℤ) : PowerSeries ℤ) * X^18 + ((21 : ℤ) : PowerSeries ℤ) * X^19 + ((10 : ℤ) : PowerSeries ℤ) * X^20 + ((10 : ℤ) : PowerSeries ℤ) * X^21 := by
    push_cast
    ring
  rw [hden, hnum]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_term]
  simp only [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  rcases lt_or_ge n 22 with h | h
  · interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 22 := ⟨n - 22, by omega⟩
    have r := recur j
    rw [if_pos (show 2 ≤ j + 22 by omega), show j + 22 - 2 = j + 20 by omega, if_pos (show 5 ≤ j + 22 by omega), show j + 22 - 5 = j + 17 by omega, if_pos (show 6 ≤ j + 22 by omega), show j + 22 - 6 = j + 16 by omega, if_pos (show 7 ≤ j + 22 by omega), show j + 22 - 7 = j + 15 by omega, if_pos (show 8 ≤ j + 22 by omega), show j + 22 - 8 = j + 14 by omega, if_pos (show 9 ≤ j + 22 by omega), show j + 22 - 9 = j + 13 by omega, if_pos (show 11 ≤ j + 22 by omega), show j + 22 - 11 = j + 11 by omega, if_pos (show 12 ≤ j + 22 by omega), show j + 22 - 12 = j + 10 by omega, if_pos (show 13 ≤ j + 22 by omega), show j + 22 - 13 = j + 9 by omega, if_pos (show 14 ≤ j + 22 by omega), show j + 22 - 14 = j + 8 by omega, if_pos (show 15 ≤ j + 22 by omega), show j + 22 - 15 = j + 7 by omega, if_pos (show 18 ≤ j + 22 by omega), show j + 22 - 18 = j + 4 by omega, if_pos (show 20 ≤ j + 22 by omega), show j + 22 - 20 = j + 2 by omega]
    rw [if_neg (show ¬ j + 22 = 1 by omega), if_neg (show ¬ j + 22 = 2 by omega), if_neg (show ¬ j + 22 = 3 by omega), if_neg (show ¬ j + 22 = 4 by omega), if_neg (show ¬ j + 22 = 5 by omega), if_neg (show ¬ j + 22 = 6 by omega), if_neg (show ¬ j + 22 = 7 by omega), if_neg (show ¬ j + 22 = 8 by omega), if_neg (show ¬ j + 22 = 9 by omega), if_neg (show ¬ j + 22 = 10 by omega), if_neg (show ¬ j + 22 = 11 by omega), if_neg (show ¬ j + 22 = 12 by omega), if_neg (show ¬ j + 22 = 13 by omega), if_neg (show ¬ j + 22 = 14 by omega), if_neg (show ¬ j + 22 = 15 by omega), if_neg (show ¬ j + 22 = 16 by omega), if_neg (show ¬ j + 22 = 17 by omega), if_neg (show ¬ j + 22 = 18 by omega), if_neg (show ¬ j + 22 = 19 by omega), if_neg (show ¬ j + 22 = 20 by omega), if_neg (show ¬ j + 22 = 21 by omega)]
    linarith

theorem main_proof : type_of% @OMA.S_oeis_a160850_c2.main := ⟨gf, recur_n⟩

end OMA.P_oeis_a160850_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a160850_c2.main := OMA.P_oeis_a160850_c2.main_proof
