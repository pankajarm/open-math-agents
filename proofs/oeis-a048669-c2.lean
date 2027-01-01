import OMAStatements.S_oeis_a048669_c2
import Mathlib


namespace A48669
open OMA.S_oeis_a048669_c2

lemma cop_iff (n : ℕ) (hn : 1 ≤ n) (x : ℤ) :
    Int.gcd x n = 1 ↔ ∀ p ∈ n.primeFactors, ¬ (p : ℤ) ∣ x := by
  constructor
  · intro h p hp hd
    have h1 : (p : ℤ) ∣ n := by exact_mod_cast Nat.dvd_of_mem_primeFactors hp
    have h2 := Int.dvd_coe_gcd hd h1
    rw [h] at h2
    have h3 : p ∣ 1 := by exact_mod_cast h2
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.dvd_one.1 h3)
  · intro h
    by_contra hc
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hc
    have hd' : (p : ℤ) ∣ (Int.gcd x n : ℤ) := by exact_mod_cast hd
    have h1 : (p : ℤ) ∣ n := hd'.trans (Int.gcd_dvd_right _ _)
    exact h p (Nat.mem_primeFactors.2 ⟨hp, by exact_mod_cast h1, by omega⟩)
      (hd'.trans (Int.gcd_dvd_left _ _))

lemma expo {ι : Type} [DecidableEq ι] (s : Finset ι) (z : ι → ℂ) (hz : ∀ j, z j ≠ 0) :
    ∀ (c : ι → ℂ) (m : ℤ),
      (∀ x : ℤ, m ≤ x → x < m + s.card → ∑ j ∈ s, c j * z j ^ x = 0) →
      ∀ x : ℤ, ∑ j ∈ s, c j * z j ^ x = 0 := by
  induction s using Finset.induction_on with
  | empty => intro c m _ x; simp
  | insert i s hi ih =>
    intro c m h x
    rw [Finset.card_insert_of_notMem hi] at h
    push_cast at h
    have step : ∀ x : ℤ, ∑ j ∈ s, (c j * (z j - z i)) * z j ^ x =
        (∑ j ∈ insert i s, c j * z j ^ (x + 1)) - z i * ∑ j ∈ insert i s, c j * z j ^ x := by
      intro x
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hi, zpow_add_one₀ (hz i)]
      have : c i * (z i ^ x * z i) - z i * (c i * z i ^ x) = 0 := by ring
      rw [this, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [zpow_add_one₀ (hz j)]; ring
    have h0 := ih (fun j => c j * (z j - z i)) m (fun x h1 h2 => by
      rw [step, h (x + 1) (by omega) (by omega), h x h1 (by omega)]; ring)
    have rec1 : ∀ x : ℤ, ∑ j ∈ insert i s, c j * z j ^ (x + 1) =
        z i * ∑ j ∈ insert i s, c j * z j ^ x := by
      intro x
      have := h0 x
      rw [step] at this
      exact sub_eq_zero.1 this
    have hm := h m le_rfl (by omega)
    refine Int.inductionOn' x m hm ?_ ?_
    · intro k _ hk
      rw [rec1, hk, mul_zero]
    · intro k _ hk
      have := rec1 (k - 1)
      rw [sub_add_cancel, hk] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (hz i)

lemma kanold (n : ℕ) (hn : 1 ≤ n) : Hits n (2 ^ n.primeFactors.card) := by
  intro m
  by_contra hcon
  push Not at hcon
  let ζ : ℕ → ℂ := fun p => Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : ∀ p ∈ n.primeFactors, ∀ x : ℤ, ζ p ^ x = 1 ↔ (p : ℤ) ∣ x := by
    intro p hp x
    exact (Complex.isPrimitiveRoot_exp p
      (Nat.prime_of_mem_primeFactors hp).ne_zero).zpow_eq_one_iff_dvd x
  let Z : Finset ℕ → ℂ := fun S => ∏ p ∈ S, ζ p
  have hf : ∀ x : ℤ, ∑ S ∈ n.primeFactors.powerset, (-1) ^ S.card * Z S ^ x =
      ∏ p ∈ n.primeFactors, (1 - ζ p ^ x) := by
    intro x
    simp only [sub_eq_add_neg]
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_neg, Finset.prod_zpow]
  have hz : ∀ S, Z S ≠ 0 := fun S => Finset.prod_ne_zero_iff.2 fun p _ => Complex.exp_ne_zero _
  have h := expo n.primeFactors.powerset Z hz (fun S => (-1) ^ S.card) m (by
    intro x h1 h2
    rw [Finset.card_powerset] at h2
    rw [hf]
    have h3 := hcon x h1 (by exact_mod_cast h2)
    rw [Ne, cop_iff n hn] at h3
    push Not at h3
    obtain ⟨p, hp, hd⟩ := h3
    exact Finset.prod_eq_zero hp (sub_eq_zero.2 ((hζ p hp x).2 hd).symm)) 1
  rw [hf, Finset.prod_eq_zero_iff] at h
  obtain ⟨p, hp, h⟩ := h
  have h1 := (hζ p hp 1).1 (sub_eq_zero.1 h).symm
  have h2 : p ∣ 1 := by exact_mod_cast h1
  exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.dvd_one.1 h2)

lemma gaps (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest {d : ℕ | IsGap n d} (g n) ∧ IsLeast {L : ℕ | Hits n L} (g n) := by
  have hmem := Nat.sInf_mem (s := {L : ℕ | Hits n L}) ⟨_, kanold n hn⟩
  set L := sInf {L : ℕ | Hits n L} with hL
  have hleast : IsLeast {L : ℕ | Hits n L} L := ⟨hmem, fun k hk => Nat.sInf_le hk⟩
  have hgr : IsGreatest {d : ℕ | IsGap n d} L := by
    constructor
    · have hpos : 1 ≤ L := by
        by_contra h0
        obtain ⟨j, h1, h2, _⟩ := hmem 0
        omega
      have hnot : ¬ Hits n (L - 1) := fun h => by
        have := hleast.2 h
        omega
      unfold Hits at hnot
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      obtain ⟨y, hy1, hy2, hy⟩ := hmem i
      obtain ⟨x, hx1, hx2, hx⟩ := hmem (i - 1)
      have hy' : y = i + L - 1 := by
        by_contra hne
        exact hi y hy1 (by omega) hy
      have hx' : x = i - 1 := by
        by_contra hne
        exact hi x (by omega) (by omega) hx
      exact ⟨x, y, by omega, hx, hy, fun z h1 h2 => hi z (by omega) (by omega), by omega⟩
    · rintro d ⟨x, y, hxy, hx, hy, hz, hd⟩
      by_contra hlt
      obtain ⟨j, h1, h2, h3⟩ := hmem (x + 1)
      exact hz j (by omega) (by omega) h3
  have : g n = L := hgr.csSup_eq
  rw [this]
  exact ⟨hgr, hleast⟩

lemma rad (n : ℕ) (hn : 1 ≤ n) : g n = g (∏ p ∈ n.primeFactors, p) := by
  have h1 : 1 ≤ ∏ p ∈ n.primeFactors, p :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have : ∀ x : ℤ, Int.gcd x n = 1 ↔ Int.gcd x (∏ p ∈ n.primeFactors, p : ℕ) = 1 := by
    intro x
    rw [cop_iff n hn, cop_iff _ h1, Nat.primeFactors_prod_primeFactors]
  unfold g IsGap
  simp only [this, Ne]

lemma upper (n : ℕ) (hn : 1 ≤ n) : g n ≤ 2 ^ n.primeFactors.card :=
  (gaps n hn).2.2 (kanold n hn)

lemma lower (n : ℕ) (hn : 1 ≤ n) : n.primeFactors.card + 1 ≤ g n := by
  by_contra hlt
  let e := n.primeFactors.equivFin
  let r : ℕ → ℕ := fun p => if h : p ∈ n.primeFactors then (e ⟨p, h⟩ : ℕ) else 0
  have hp : Set.Pairwise (n.primeFactors : Set ℕ) (Function.onFun Nat.Coprime (fun p : ℕ => p)) := by
    intro p hp q hq h
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).2 h
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset r (fun p : ℕ => p) n.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero) hp
  obtain ⟨j, h1, h2, h3⟩ := (gaps n hn).2.1 (-c)
  have hj : (j + c).toNat < n.primeFactors.card := by omega
  have hk := (e.symm ⟨(j + c).toNat, hj⟩).2
  have hr : r (e.symm ⟨(j + c).toNat, hj⟩ : ℕ) = (j + c).toNat := by
    simp only [r, hk, dif_pos, Subtype.coe_eta, Equiv.apply_symm_apply]
  have h4 := hc _ hk
  rw [hr] at h4
  have h5 := (Int.natCast_modEq_iff.2 h4).dvd
  rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at h5
  exact (cop_iff n hn j).1 h3 _ hk h5

lemma pr (p : ℕ) (hp : p.Prime) : g p = 2 := by
  have h1 := upper p hp.one_le
  have h2 := lower p hp.one_le
  rw [hp.primeFactors, Finset.card_singleton] at h1 h2
  omega

lemma six : g 1 = 1 ∧ g 6 = 4 ∧ g 15 = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := upper 1 le_rfl
    have h2 := lower 1 le_rfl
    simp at h1 h2
    omega
  · have h1 := upper 6 (by norm_num)
    have e : Nat.primeFactors 6 = {2, 3} := by decide +kernel
    rw [e] at h1
    have h2 : ¬ g 6 < 4 := fun h => by
      obtain ⟨j, a, b, c⟩ := (gaps 6 (by norm_num)).2.1 2
      have : j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl <;> revert c <;> decide
    have : ({2, 3} : Finset ℕ).card = 2 := by decide
    rw [this] at h1
    omega
  · have h2 := lower 15 (by norm_num)
    have e : Nat.primeFactors 15 = {3, 5} := by decide +kernel
    have : ({3, 5} : Finset ℕ).card = 2 := by decide
    rw [e, this] at h2
    refine le_antisymm ((gaps 15 (by norm_num)).2.2 ?_) h2
    intro i
    by_contra hcon
    push Not at hcon
    have a0 := hcon i (by omega) (by push_cast; omega)
    have a1 := hcon (i + 1) (by omega) (by push_cast; omega)
    have a2 := hcon (i + 2) (by omega) (by push_cast; omega)
    rw [Ne, cop_iff 15 (by norm_num), e] at a0 a1 a2
    simp at a0 a1 a2
    omega
end A48669

theorem OMA.solution : type_of% @OMA.S_oeis_a048669_c2.main :=
  ⟨A48669.gaps, A48669.rad, A48669.upper, A48669.lower, A48669.pr, A48669.six⟩
