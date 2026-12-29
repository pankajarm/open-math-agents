import OMAStatements.S_oeis_a160845_c2
import Mathlib

/-!
Proof of the corrected Barker recurrence for A160845.

Plan. A line of the grid with primitive direction (u, v) is recorded once for
every pair of its grid points; it is also recorded by any grid point p with
p + (u, v) in the grid. Among those base points exactly one per line has
p - (u, v) outside the base set, so the number of lines with direction (u, v),
u ≥ 1, is (n-u)(5-|v|) - (n-2u)(5-2|v|) with truncated subtractions, and there
are n vertical lines. Summing over the coprime directions gives
a(n) = sum over u < N of e n u for any N ≥ n. Barker's operator applied to
m ↦ (m - u) and m ↦ (m - 2u) (truncated) is supported on a window of seven
values, which turns the recurrence into identities between the coprimality
indicators at shifted arguments.
-/

namespace OMA.P_oeis_a160845_c2

open Finset
open OMA.S_oeis_a160845_c2

/-- base points: p and p + (u, v) lie in the grid -/
def R (n u : ℕ) (v : ℤ) : Finset (ℕ × ℕ) :=
  (grid n).filter fun p => p.1 + u < n ∧ 0 ≤ (p.2 : ℤ) + v ∧ (p.2 : ℤ) + v < 5

def phi (u : ℕ) (v : ℤ) (p : ℕ × ℕ) : Line :=
  ((u : ℤ), v, (u : ℤ) * (p.2 : ℤ) - v * (p.1 : ℤ))

def ok (u : ℕ) (v : ℤ) : Prop := (u = 0 → v = 1) ∧ Nat.gcd u v.natAbs = 1

instance (u : ℕ) (v : ℤ) : Decidable (ok u v) := by unfold ok; infer_instance

lemma mem_grid (n : ℕ) (p : ℕ × ℕ) : p ∈ grid n ↔ p.1 < n ∧ p.2 < 5 := by
  unfold grid
  rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range, Finset.mem_range]

lemma mem_R (n u : ℕ) (v : ℤ) (p : ℕ × ℕ) :
    p ∈ R n u v ↔ (p.1 < n ∧ p.2 < 5) ∧ p.1 + u < n ∧ 0 ≤ (p.2 : ℤ) + v ∧ (p.2 : ℤ) + v < 5 := by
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
  (R n u v).filter fun p => ¬ (u ≤ p.1 ∧ 0 ≤ (p.2 : ℤ) - v ∧ (p.2 : ℤ) - v < 5)

lemma descend (n u : ℕ) (v : ℤ) (hu : 1 ≤ u) :
    ∀ m : ℕ, ∀ p ∈ R n u v, p.1 = m → ∃ p0 ∈ F n u v, phi u v p0 = phi u v p := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p hp hm
    by_cases hF : (u ≤ p.1 ∧ 0 ≤ (p.2 : ℤ) - v ∧ (p.2 : ℤ) - v < 5)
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

lemma card_dir (n u : ℕ) (v : ℤ) (hu : 1 ≤ u) (hv1 : -4 ≤ v) (hv2 : v ≤ 4)
    (hc : Nat.gcd u v.natAbs = 1) :
    ((R n u v).image (phi u v)).card
      = (n - u) * (5 - v.natAbs) - (n - 2 * u) * (5 - 2 * v.natAbs) := by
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
      fun p => (u ≤ p.1 ∧ 0 ≤ (p.2 : ℤ) - v ∧ (p.2 : ℤ) - v < 5)).card = (R n u v).card := by
    unfold F
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have hR : R n u v = (range (n - u)) ×ˢ ((range 5).filter
      fun y : ℕ => 0 ≤ (y : ℤ) + v ∧ (y : ℤ) + v < 5) := by
    ext p
    rw [mem_R, Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    omega
  have hR2 : ((R n u v).filter
      fun p => (u ≤ p.1 ∧ 0 ≤ (p.2 : ℤ) - v ∧ (p.2 : ℤ) - v < 5))
      = (Ico u (n - u)) ×ˢ ((range 5).filter
      fun y : ℕ => (0 ≤ (y : ℤ) + v ∧ (y : ℤ) + v < 5) ∧ 0 ≤ (y : ℤ) - v ∧ (y : ℤ) - v < 5) := by
    ext p
    rw [Finset.mem_filter, mem_R, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ico]
    omega
  rw [hR2, hR, Finset.card_product, Finset.card_product, Finset.card_range, Nat.card_Ico] at hsplit
  have hA : ((range 5).filter fun y : ℕ => 0 ≤ (y : ℤ) + v ∧ (y : ℤ) + v < 5).card
      = 5 - v.natAbs := by
    interval_cases v <;> decide
  have hB : ((range 5).filter fun y : ℕ =>
      (0 ≤ (y : ℤ) + v ∧ (y : ℤ) + v < 5) ∧ 0 ≤ (y : ℤ) - v ∧ (y : ℤ) - v < 5).card
      = 5 - 2 * v.natAbs := by
    interval_cases v <;> decide
  rw [hA, hB] at hsplit
  have : n - u - u = n - 2 * u := by omega
  rw [this] at hsplit
  omega

/-! ### Summing over the directions -/

noncomputable def D (n : ℕ) : Finset (ℕ × ℤ) :=
  ((range n) ×ˢ (Icc (-4 : ℤ) 4)).filter fun d => ok d.1 d.2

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
  if u = 0 then n else (n - u) * (5 - v.natAbs) - (n - 2 * u) * (5 - 2 * v.natAbs)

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

/-- the number of lines whose direction has first component u -/
def e (n u : ℕ) : ℤ :=
  if u = 0 then (n : ℤ) else
    2 * (4 * ((n - u : ℕ) : ℤ) - 3 * ((n - 2 * u : ℕ) : ℤ))
      + (if u = 1 then 5 * ((n - u : ℕ) : ℤ) - 5 * ((n - 2 * u : ℕ) : ℤ) else 0)
      + (if u % 2 = 1 then 8 * ((n - u : ℕ) : ℤ) - 2 * ((n - 2 * u : ℕ) : ℤ) else 0)
      + (if u % 3 = 0 then 0 else 4 * ((n - u : ℕ) : ℤ))

lemma gcd_two (u : ℕ) : Nat.gcd u 2 = 1 ↔ u % 2 = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]
  have : u % 2 < 2 := Nat.mod_lt _ (by norm_num)
  generalize u % 2 = r at *
  interval_cases r <;> simp

lemma gcd_three (u : ℕ) : Nat.gcd u 3 = 1 ↔ ¬ u % 3 = 0 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]
  have : u % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize u % 3 = r at *
  interval_cases r <;> simp

lemma gcd_four (u : ℕ) : Nat.gcd u 4 = 1 ↔ u % 2 = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]
  have h : u % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h2 : u % 2 = (u % 4) % 2 := by omega
  rw [h2]
  generalize u % 4 = r at *
  interval_cases r <;> simp

lemma icc_eq : Icc (-4 : ℤ) 4 = {-4, -3, -2, -1, 0, 1, 2, 3, 4} := by
  ext v
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

lemma inner (n u : ℕ) :
    (∑ v ∈ Icc (-4 : ℤ) 4, if ok u v then (cnt n u v : ℤ) else 0) = e n u := by
  rw [icc_eq]
  unfold e
  by_cases h0 : u = 0
  · subst h0
    simp [ok, cnt]
  · rw [if_neg h0]
    simp only [ok, cnt, h0, if_false, false_imp_iff, true_and]
    simp [Finset.sum_insert, gcd_three, gcd_four, Nat.odd_iff]
    split_ifs <;> omega

lemma seq_eq (n N : ℕ) (h : n ≤ N) : S_oeis_a160845_c2.sequence n = ∑ u ∈ range N, e n u := by
  unfold S_oeis_a160845_c2.sequence
  rw [card_lines]
  push_cast
  unfold D
  rw [Finset.sum_filter, Finset.sum_product]
  simp only
  rw [Finset.sum_congr rfl (fun u _ => inner n u)]
  apply Finset.sum_subset
  · intro u hu
    rw [Finset.mem_range] at hu ⊢
    omega
  · intro u _ hu
    rw [Finset.mem_range] at hu
    unfold e
    split_ifs <;> omega

/-! ### The recurrence -/

/-- Barker's operator applied to m ↦ m - u (truncated), at m = k + 10 -/
def W (k u : ℕ) : ℤ :=
  ((k + 10 - u : ℕ) : ℤ) - ((k + 9 - u : ℕ) : ℤ) - ((k + 7 - u : ℕ) : ℤ)
    + ((k + 5 - u : ℕ) : ℤ) + ((k + 3 - u : ℕ) : ℤ) - ((k + 2 - u : ℕ) : ℤ)

/-- Barker's operator applied to m ↦ m - 2u (truncated), at m = k + 10 -/
def W2 (k u : ℕ) : ℤ :=
  ((k + 10 - 2 * u : ℕ) : ℤ) - ((k + 9 - 2 * u : ℕ) : ℤ) - ((k + 7 - 2 * u : ℕ) : ℤ)
    + ((k + 5 - 2 * u : ℕ) : ℤ) + ((k + 3 - 2 * u : ℕ) : ℤ) - ((k + 2 - 2 * u : ℕ) : ℤ)

def codd (u : ℕ) : ℤ := if u % 2 = 1 then 1 else 0
def c3 (u : ℕ) : ℤ := if u % 3 = 0 then 0 else 1
def fA (u : ℕ) : ℤ := 8 + 8 * codd u + 4 * c3 u
def fB (u : ℕ) : ℤ := -6 - 2 * codd u

lemma pt (k u : ℕ) :
    e (k + 10) u - e (k + 9) u - e (k + 7) u + e (k + 5) u + e (k + 3) u - e (k + 2) u
      = fA u * W k u + fB u * W2 k u := by
  unfold e W W2 fA fB codd c3
  by_cases h0 : u = 0
  · subst h0
    simp
    ring
  · by_cases h1 : u = 1
    · subst h1
      simp
      omega
    · simp only [h0, h1, if_false]
      split_ifs <;> ring

lemma win1 (f : ℕ → ℤ) (k N : ℕ) (h : k + 10 ≤ N) :
    ∑ u ∈ range N, f u * W k u
      = f (k + 9) + f (k + 8) + f (k + 7) - f (k + 5) - f (k + 4) - f (k + 3) := by
  have hs : ∑ u ∈ ({k + 3, k + 4, k + 5, k + 7, k + 8, k + 9} : Finset ℕ), f u * W k u
      = ∑ u ∈ range N, f u * W k u := by
    apply Finset.sum_subset
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_range]
      omega
    · intro u _ hu
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      have : W k u = 0 := by unfold W; omega
      rw [this, mul_zero]
  rw [← hs]
  have e3 : W k (k + 3) = -1 := by unfold W; omega
  have e4 : W k (k + 4) = -1 := by unfold W; omega
  have e5 : W k (k + 5) = -1 := by unfold W; omega
  have e7 : W k (k + 7) = 1 := by unfold W; omega
  have e8 : W k (k + 8) = 1 := by unfold W; omega
  have e9 : W k (k + 9) = 1 := by unfold W; omega
  simp [Finset.sum_insert, e3, e4, e5, e7, e8, e9]
  ring

lemma win2e (f : ℕ → ℤ) (t N : ℕ) (h : 2 * t + 10 ≤ N) :
    ∑ u ∈ range N, f u * W2 (2 * t) u = f (t + 4) - f (t + 2) := by
  have hs : ∑ u ∈ ({t + 2, t + 4} : Finset ℕ), f u * W2 (2 * t) u
      = ∑ u ∈ range N, f u * W2 (2 * t) u := by
    apply Finset.sum_subset
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_range]
      omega
    · intro u _ hu
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      have : W2 (2 * t) u = 0 := by unfold W2; omega
      rw [this, mul_zero]
  rw [← hs]
  have e2 : W2 (2 * t) (t + 2) = -1 := by unfold W2; omega
  have e4 : W2 (2 * t) (t + 4) = 1 := by unfold W2; omega
  simp [Finset.sum_insert, e2, e4]
  ring

lemma win2o (f : ℕ → ℤ) (t N : ℕ) (h : 2 * t + 11 ≤ N) :
    ∑ u ∈ range N, f u * W2 (2 * t + 1) u = f (t + 5) + f (t + 4) - f (t + 3) - f (t + 2) := by
  have hs : ∑ u ∈ ({t + 2, t + 3, t + 4, t + 5} : Finset ℕ), f u * W2 (2 * t + 1) u
      = ∑ u ∈ range N, f u * W2 (2 * t + 1) u := by
    apply Finset.sum_subset
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_range]
      omega
    · intro u _ hu
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      have : W2 (2 * t + 1) u = 0 := by unfold W2; omega
      rw [this, mul_zero]
  rw [← hs]
  have e2 : W2 (2 * t + 1) (t + 2) = -1 := by unfold W2; omega
  have e3 : W2 (2 * t + 1) (t + 3) = -1 := by unfold W2; omega
  have e4 : W2 (2 * t + 1) (t + 4) = 1 := by unfold W2; omega
  have e5 : W2 (2 * t + 1) (t + 5) = 1 := by unfold W2; omega
  simp [Finset.sum_insert, e2, e3, e4, e5]
  ring

lemma codd_two (u : ℕ) : codd (u + 2) = codd u := by
  unfold codd; split_ifs <;> omega

lemma c3_three (u : ℕ) : c3 u + c3 (u + 1) + c3 (u + 2) = 2 := by
  unfold c3; split_ifs <;> omega

lemma recur (k : ℕ) :
    S_oeis_a160845_c2.sequence (k + 10) = S_oeis_a160845_c2.sequence (k + 9) + S_oeis_a160845_c2.sequence (k + 7) - S_oeis_a160845_c2.sequence (k + 5)
      - S_oeis_a160845_c2.sequence (k + 3) + S_oeis_a160845_c2.sequence (k + 2) := by
  have key : ∑ u ∈ range (k + 10), (e (k + 10) u - e (k + 9) u - e (k + 7) u + e (k + 5) u
      + e (k + 3) u - e (k + 2) u) = 0 := by
    rw [Finset.sum_congr rfl (fun u _ => pt k u), Finset.sum_add_distrib,
      win1 fA k (k + 10) le_rfl]
    have hA : fA (k + 9) + fA (k + 8) + fA (k + 7) - fA (k + 5) - fA (k + 4) - fA (k + 3) = 0 := by
      have a1 := codd_two (k + 7)
      have a2 := codd_two (k + 5)
      have a3 := codd_two (k + 6)
      have a4 := codd_two (k + 4)
      have a5 := codd_two (k + 5)
      have a6 := codd_two (k + 3)
      have b1 := c3_three (k + 7)
      have b2 := c3_three (k + 3)
      simp only [Nat.add_assoc, Nat.reduceAdd] at a1 a2 a3 a4 a5 a6 b1 b2
      unfold fA
      linarith
    rw [hA, zero_add]
    rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · rw [win2e fB t _ le_rfl]
      have a1 := codd_two (t + 2)
      simp only [Nat.add_assoc, Nat.reduceAdd] at a1
      unfold fB
      linarith
    · rw [win2o fB t _ (by omega)]
      have a1 := codd_two (t + 2)
      have a2 := codd_two (t + 3)
      simp only [Nat.add_assoc, Nat.reduceAdd] at a1 a2
      unfold fB
      linarith
  rw [seq_eq (k + 10) (k + 10) le_rfl, seq_eq (k + 9) (k + 10) (by omega),
    seq_eq (k + 7) (k + 10) (by omega), seq_eq (k + 5) (k + 10) (by omega),
    seq_eq (k + 3) (k + 10) (by omega), seq_eq (k + 2) (k + 10) (by omega)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at key
  linarith

lemma vals : S_oeis_a160845_c2.sequence 0 = 0 ∧ S_oeis_a160845_c2.sequence 1 = 1 ∧ S_oeis_a160845_c2.sequence 2 = 27 ∧ S_oeis_a160845_c2.sequence 3 = 52 ∧
    S_oeis_a160845_c2.sequence 4 = 93 ∧ S_oeis_a160845_c2.sequence 5 = 140 ∧ S_oeis_a160845_c2.sequence 6 = 207 ∧ S_oeis_a160845_c2.sequence 7 = 274 ∧
    S_oeis_a160845_c2.sequence 8 = 361 ∧ S_oeis_a160845_c2.sequence 9 = 454 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [seq_eq _ _ le_rfl]; decide)

theorem main_proof : type_of% @OMA.S_oeis_a160845_c2.main := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := vals
  refine ⟨?_, ?_, ?_⟩
  · intro n
    rcases lt_or_ge n 10 with h | h
    · interval_cases n <;> simp [lag, numerator, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 10 := ⟨n - 10, by omega⟩
      have r := recur j
      have h0 : j + 10 - 0 = j + 10 := by omega
      have h1 : j + 10 - 1 = j + 9 := by omega
      have h3 : j + 10 - 3 = j + 7 := by omega
      have h5 : j + 10 - 5 = j + 5 := by omega
      have h7 : j + 10 - 7 = j + 3 := by omega
      have h8 : j + 10 - 8 = j + 2 := by omega
      unfold lag numerator
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
        if_pos (by omega), if_pos (by omega), h0, h1, h3, h5, h7, h8,
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      linarith
  · intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · norm_num [v0, v1, v3, v5, v7, v8]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      have r := recur j
      have h8 : j + 2 + 8 = j + 10 := by omega
      have h7 : j + 2 + 7 = j + 9 := by omega
      have h5 : j + 2 + 5 = j + 7 := by omega
      have h3 : j + 2 + 3 = j + 5 := by omega
      have h1 : j + 2 + 1 = j + 3 := by omega
      have h0 : j + 2 + 0 = j + 2 := by omega
      rw [h8, h7, h5, h3, h1, h0]
      exact r
  · rw [v9, v8, v6, v4, v2, v1]
    norm_num

end OMA.P_oeis_a160845_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a160845_c2.main := OMA.P_oeis_a160845_c2.main_proof
