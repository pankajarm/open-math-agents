import OMAStatements.S_oeis_a078522_c2
import Mathlib

/-
Route. Conjecture 1: if (k+1)(2k+1) is a square then, as gcd(k+1, 2k+1) = 1, k+1 = w^2 and 2k+1 = u^2,
and x = u - 1, z = 2w give the triple (x, x+2, z) of area k; conversely a triple (x, x+2, z) has x even,
z = 2w, and its area k = x(x+2)/2 has k+1 = w^2, 2k+1 = (x+1)^2. The area is strictly increasing in x,
so the n-th area is the n-th term. Conjecture 2: the Pell step (x, z) to (3x+2z+2m, 4x+3z+4m), carrying
the next area in the induction, as in the earlier proof (PRs 17600 and 263606).
-/

namespace OMA.P_oeis_a078522_c2

open OMA.S_oeis_a078522_c2

/-- The area `x (x + 2) / 2`. -/
def g (x : ℕ) : ℕ := x * (x + 2) / 2

theorem g_strictMono : StrictMono g := by
  apply strictMono_nat_of_lt_succ
  intro x
  unfold g
  have h : (x + 1) * (x + 1 + 2) = x * (x + 2) + 2 * x + 3 := by ring
  rw [h]
  omega

theorem leg_area (x : ℕ) (h : IsLeg x) : A078522 (g x) := by
  obtain ⟨z, hz⟩ := h
  have hze : Even (z ^ 2) := by
    rw [← hz]; exact ⟨x ^ 2 + 2 * x + 2, by ring⟩
  obtain ⟨w, rfl⟩ := (Nat.even_pow.1 hze).1
  have hxe : Even (x * (x + 2)) := by
    rcases Nat.even_or_odd x with hx | hx
    · exact hx.mul_right _
    · exfalso
      obtain ⟨t, rfl⟩ := hx
      have : (2 * t + 1) ^ 2 + (2 * t + 1 + 2) ^ 2 = 2 * (2 * (2 * t ^ 2 + 4 * t + 2) + 1) := by ring
      have h2 : (w + w) ^ 2 = 4 * w ^ 2 := by ring
      rw [this, h2] at hz
      generalize t ^ 2 = A at hz
      generalize w ^ 2 = B at hz
      omega
  obtain ⟨r, hr⟩ := hxe
  have hg : g x = r := by unfold g; omega
  rw [hg]
  refine ⟨w * (x + 1), ?_⟩
  have e1 : 2 * r + 1 = (x + 1) ^ 2 := by nlinarith
  have e2 : r + 1 = w ^ 2 := by nlinarith
  rw [show 2 * r + 1 = (x + 1) ^ 2 from e1, e2]
  ring

theorem area_leg (k : ℕ) (h : A078522 k) : ∃ x, IsLeg x ∧ g x = k := by
  obtain ⟨r, hr⟩ := h
  have hcop : Nat.gcd (k + 1) (2 * k + 1) = 1 := by
    have h1 := Nat.gcd_dvd_left (k + 1) (2 * k + 1)
    have h2 := Nat.gcd_dvd_right (k + 1) (2 * k + 1)
    have h3 := Nat.dvd_sub (dvd_mul_of_dvd_right h1 2) h2
    rw [show 2 * (k + 1) - (2 * k + 1) = 1 by omega] at h3
    exact Nat.dvd_one.1 h3
  have hr2 : (k + 1) * (2 * k + 1) = r ^ 2 := by rw [hr]; ring
  have hu1 : IsUnit (gcd (k + 1) (2 * k + 1)) := by
    rw [Nat.isUnit_iff]; exact hcop
  have hu2 : IsUnit (gcd (2 * k + 1) (k + 1)) := by
    rw [Nat.isUnit_iff]; rw [Nat.gcd_comm] at hcop; exact hcop
  obtain ⟨w, hw⟩ := exists_eq_pow_of_mul_eq_pow hu1 hr2
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow hu2 (by rw [mul_comm]; exact hr2)
  obtain ⟨x, rfl⟩ : ∃ x, u = x + 1 := ⟨u - 1, by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · subst h0; simp at hu
    · omega⟩
  refine ⟨x, ⟨2 * w, ?_⟩, ?_⟩
  · nlinarith
  · unfold g
    apply Nat.div_eq_of_eq_mul_left (by norm_num)
    nlinarith

theorem legs_infinite : (Set.ofPred IsLeg).Infinite := by
  have key : ∀ N : ℕ, ∃ x, N ≤ x ∧ IsLeg x := by
    intro N
    induction N with
    | zero => exact ⟨0, le_refl _, 2, by norm_num⟩
    | succ N ih =>
      obtain ⟨x, hx, z, hz⟩ := ih
      refine ⟨3 * x + 2 * z + 2, by omega, 4 * x + 3 * z + 4, ?_⟩
      nlinarith
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨x, hx, hl⟩ := key (a + 1)
  exact ⟨x, hl, by omega⟩

theorem item1 (n : ℕ) :
    Nat.nth A078522 n = Nat.nth IsLeg n * (Nat.nth IsLeg n + 2) / 2 := by
  classical
  have hmono : StrictMono (fun i => g (Nat.nth IsLeg i)) :=
    g_strictMono.comp (Nat.nth_strictMono legs_infinite)
  have hmaps : ∀ i, A078522 (g (Nat.nth IsLeg i)) := fun i =>
    leg_area _ (Nat.nth_mem_of_infinite legs_infinite i)
  have hinf : (Set.ofPred A078522).Infinite := by
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hmono.injective)
    rintro _ ⟨i, rfl⟩
    exact hmaps i
  have hsurj : ∀ k, A078522 k → ∃ i, g (Nat.nth IsLeg i) = k := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := area_leg k hk
    exact ⟨Nat.count IsLeg x, by rw [Nat.nth_count hx]⟩
  have hle := Nat.nth_le_of_strictMonoOn_of_mapsTo (p := A078522)
    (fun i => g (Nat.nth IsLeg i)) (fun i _ => hmaps i) (fun i _ j _ hij => hmono hij) (n := n)
  have hge := Nat.le_nth_of_monotoneOn_of_surjOn (p := A078522)
    (fun i => g (Nat.nth IsLeg i))
    (fun k hk => by
      obtain ⟨i, hi⟩ := hsurj k hk
      exact ⟨i, fun hf => absurd hf hinf, hi⟩)
    (fun i _ j _ hij => hmono.monotone hij) (n := n) (fun hf => absurd hf hinf)
  exact le_antisymm hle hge


theorem item2 (m i : ℕ) : ∃ x z : ℕ,
    x ^ 2 + (x + 2 * m) ^ 2 = z ^ 2 ∧ ((x * (x + 2 * m) : ℕ) : ℤ) = 2 * p m i := by
  let f (x z : ℕ) := 3 * x + 2 * z + 2 * m
  let A (x : ℕ) : ℤ := ((x * (x + 2 * m) : ℕ) : ℤ)
  suffices ∃ x z : ℕ, x ^ 2 + (x + 2 * m) ^ 2 = z ^ 2 ∧
      A x = 2 * p m i ∧ A (f x z) = 2 * p m (i + 1) by
    obtain ⟨x, z, h, a, _⟩ := this
    exact ⟨x, z, h, a⟩
  induction i with
  | zero =>
    refine ⟨0, 2 * m, by simp, by simp [A, p], ?_⟩
    simp [A, f, p]
    ring
  | succ i ih =>
    obtain ⟨x, z, h, a, b⟩ := ih
    refine ⟨f x z, 4 * x + 3 * z + 4 * m, ?_, b, ?_⟩
    · dsimp [f]
      nlinarith only [h]
    · rw [show i.succ + 1 = i + 2 from rfl, p]
      zify at h
      dsimp [A, f] at a b ⊢
      linear_combination 34 * b - a - 8 * h

end OMA.P_oeis_a078522_c2

open OMA.P_oeis_a078522_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a078522_c2.main :=
  ⟨item1, item2⟩
