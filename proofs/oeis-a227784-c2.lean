import OMAStatements.S_oeis_a227784_c2
import Mathlib

namespace OMA.P_oeis_a227784_c2

open Finset
open scoped Pointwise

/-- -1 is a sum of k fourth powers mod n. -/
def S (n k : ℕ) : Prop := ∃ x : Fin k → ZMod n, ∑ i, (x i) ^ 4 = -1

lemma S_add {n k : ℕ} (h : S n k) (j : ℕ) : S n (k + j) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨Fin.append x (fun _ => 0), ?_⟩
  rw [Fin.sum_univ_add]
  simp [hx]

lemma S_mono {n k k' : ℕ} (h : S n k) (hk : k ≤ k') : S n k' := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact S_add h j

lemma S_mul {m n k : ℕ} (hmn : Nat.Coprime m n) (hm : S m k) (hn : S n k) : S (m * n) k := by
  obtain ⟨x, hx⟩ := hm
  obtain ⟨y, hy⟩ := hn
  refine ⟨fun i => (ZMod.chineseRemainder hmn).symm (x i, y i), ?_⟩
  apply (ZMod.chineseRemainder hmn).injective
  rw [map_sum, map_neg, map_one]
  simp only [map_pow, RingEquiv.apply_symm_apply]
  ext
  · simp [Prod.fst_sum, hx]
  · simp [Prod.snd_sum, hy]

lemma S_one (k : ℕ) : S 1 k := ⟨fun _ => 0, Subsingleton.elim _ _⟩

/-- Lower bound by reduction: if d divides n then a solution mod n gives one mod d. -/
lemma S_of_dvd {d n k : ℕ} (hd : d ∣ n) (h : S n k) : S d k := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fun i => ZMod.castHom hd (ZMod d) (x i), ?_⟩
  have := congrArg (ZMod.castHom hd (ZMod d)) hx
  rw [map_sum, map_neg, map_one] at this
  simp only [map_pow] at this
  exact this

lemma lb16 {k : ℕ} (h : S 16 k) : 15 ≤ k := by
  obtain ⟨y, hy⟩ := h
  have h01 : ∀ z : ZMod 16, z ^ 4 = if z ^ 4 = 1 then 1 else 0 := by decide
  have hsum : ∑ i, (y i) ^ 4 = (((univ.filter fun i => (y i) ^ 4 = 1).card : ℕ) : ZMod 16) := by
    rw [Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun i _ => h01 (y i)
  rw [hsum] at hy
  have h15 : (-1 : ZMod 16) = ((15 : ℕ) : ZMod 16) := by decide
  rw [h15, ZMod.natCast_eq_natCast_iff'] at hy
  have hle : (univ.filter fun i => (y i) ^ 4 = 1).card ≤ k := by
    simpa using Finset.card_filter_le (univ : Finset (Fin k)) (fun i => (y i) ^ 4 = 1)
  omega

lemma lb8 {k : ℕ} (h : S 8 k) : 7 ≤ k := by
  obtain ⟨y, hy⟩ := h
  have h01 : ∀ z : ZMod 8, z ^ 4 = if z ^ 4 = 1 then 1 else 0 := by decide
  have hsum : ∑ i, (y i) ^ 4 = (((univ.filter fun i => (y i) ^ 4 = 1).card : ℕ) : ZMod 8) := by
    rw [Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun i _ => h01 (y i)
  rw [hsum] at hy
  have h7 : (-1 : ZMod 8) = ((7 : ℕ) : ZMod 8) := by decide
  rw [h7, ZMod.natCast_eq_natCast_iff'] at hy
  have hle : (univ.filter fun i => (y i) ^ 4 = 1).card ≤ k := by
    simpa using Finset.card_filter_le (univ : Finset (Fin k)) (fun i => (y i) ^ 4 = 1)
  omega

/-- Small powers of 2. -/
lemma S_two : S 2 4 := ⟨![1, 0, 0, 0], by decide⟩
lemma S_four : S 4 4 := ⟨![1, 1, 1, 0], by decide⟩
lemma S_eight : S 8 7 := ⟨fun _ => 1, by decide⟩

/-- Mod 2^(k+4), -15 is a fourth power of an odd number. -/
lemma fourth_root_two (k : ℕ) : ∃ y : ℤ, Odd y ∧ (2 : ℤ) ^ (k + 4) ∣ y ^ 4 + 15 := by
  induction k with
  | zero => exact ⟨1, odd_one, by norm_num⟩
  | succ k ih =>
    obtain ⟨y, hy, m, hm⟩ := ih
    rcases Int.even_or_odd m with ⟨c, hc⟩ | ⟨c, hc⟩
    · refine ⟨y, hy, c, ?_⟩
      rw [hm, hc]; ring
    · obtain ⟨b, hb⟩ := hy
      refine ⟨y + 2 ^ (k + 2), ?_, ?_⟩
      · rw [hb]
        refine ⟨b + 2 ^ (k + 1), ?_⟩
        ring
      · have e : (y + 2 ^ (k + 2)) ^ 4 + 15 = (y ^ 4 + 15) + 2 ^ (k + 4) * y ^ 3 +
            2 ^ (k + 1 + 4) * (3 * 2 ^ k * y ^ 2 + 2 ^ (2 * k + 3) * y + 2 ^ (3 * k + 3)) := by
          ring
        rw [e, hm, hc, hb]
        refine ⟨(c + 1 + (4 * b ^ 3 + 6 * b ^ 2 + 3 * b)) +
          (3 * 2 ^ k * (2 * b + 1) ^ 2 + 2 ^ (2 * k + 3) * (2 * b + 1) + 2 ^ (3 * k + 3)), ?_⟩
        ring

lemma S_two_pow (k : ℕ) : S (2 ^ (k + 4)) 15 := by
  obtain ⟨y, -, hy⟩ := fourth_root_two k
  refine ⟨Fin.cons (y : ZMod (2 ^ (k + 4))) (fun _ => 1), ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have h : ((y ^ 4 + 15 : ℤ) : ZMod (2 ^ (k + 4))) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hy
  push_cast at h
  linear_combination h

/-- For a prime p, every residue is a sum of four fourth powers (Cauchy-Davenport). -/
lemma four_fourth_powers (p : ℕ) [hp : Fact p.Prime] (c : ZMod p) :
    ∃ x y z w : ZMod p, x ^ 4 + y ^ 4 + z ^ 4 + w ^ 4 = c := by
  classical
  set A : Finset (ZMod p) := univ.image (fun x : ZMod p => x ^ 4) with hA
  have hfib : ∀ b ∈ (univ.erase (0 : ZMod p)).image (fun x : ZMod p => x ^ 4),
      ((univ.erase (0 : ZMod p)).filter fun x => x ^ 4 = b).card ≤ 4 := by
    intro b _
    have hsub : ((univ.erase (0 : ZMod p)).filter fun x => x ^ 4 = b) ⊆
        (Polynomial.nthRoots 4 b).toFinset := by
      intro x hx
      rw [mem_filter] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num)]
      exact hx.2
    exact le_trans (card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_nthRoots 4 b))
  have hB := Finset.card_le_mul_card_image (univ.erase (0 : ZMod p)) 4 hfib
  have hcard0 : (univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have hsubA : insert (0 : ZMod p) ((univ.erase (0 : ZMod p)).image (fun x : ZMod p => x ^ 4)) ⊆ A := by
    intro b hb
    rw [mem_insert] at hb
    rcases hb with rfl | hb
    · exact mem_image.mpr ⟨0, mem_univ _, by simp⟩
    · obtain ⟨x, -, rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨x, mem_univ _, rfl⟩
  have h0not : (0 : ZMod p) ∉ (univ.erase (0 : ZMod p)).image (fun x : ZMod p => x ^ 4) := by
    intro h
    obtain ⟨x, hx, hx0⟩ := mem_image.mp h
    exact (mem_erase.mp hx).1 (pow_eq_zero_iff (by norm_num) |>.mp hx0)
  have hAcard : p + 3 ≤ 4 * A.card := by
    have h1 := card_le_card hsubA
    rw [card_insert_of_notMem h0not] at h1
    have := hp.out.pos
    omega
  have hAne : A.Nonempty := ⟨0, mem_image.mpr ⟨0, mem_univ _, by simp⟩⟩
  have hAA := ZMod.cauchy_davenport (p := p) hp.out hAne hAne
  have hAAne : (A + A).Nonempty := hAne.add hAne
  have h4 := ZMod.cauchy_davenport (p := p) hp.out hAAne hAAne
  have hle : ((A + A) + (A + A)).card ≤ p := by
    have := card_le_univ ((A + A) + (A + A))
    rwa [ZMod.card] at this
  have hfull : ((A + A) + (A + A)).card = p := by
    have h5 : p ≤ ((A + A) + (A + A)).card := by
      refine le_trans ?_ h4
      rw [le_min_iff]
      refine ⟨le_rfl, ?_⟩
      have h6 : min p (A.card + A.card - 1) ≤ (A + A).card := hAA
      rcases le_total p (A.card + A.card - 1) with h7 | h7
      · rw [min_eq_left h7] at h6
        omega
      · rw [min_eq_right h7] at h6
        omega
    omega
  have huniv : (A + A) + (A + A) = univ := by
    apply eq_univ_of_card
    rw [hfull, ZMod.card]
  have hc : c ∈ (A + A) + (A + A) := by rw [huniv]; exact mem_univ _
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_add.mp hc
  obtain ⟨a1, ha1, a2, ha2, rfl⟩ := mem_add.mp hs
  obtain ⟨a3, ha3, a4, ha4, rfl⟩ := mem_add.mp ht
  obtain ⟨x, -, rfl⟩ := mem_image.mp ha1
  obtain ⟨y, -, rfl⟩ := mem_image.mp ha2
  obtain ⟨z, -, rfl⟩ := mem_image.mp ha3
  obtain ⟨w, -, rfl⟩ := mem_image.mp ha4
  exact ⟨x, y, z, w, by ring⟩

/-- A representation of -1 mod p^e with a distinguished term prime to p. -/
def U (p e : ℕ) : Prop :=
  ∃ x y z w : ℤ, ¬ ((p : ℤ) ∣ x) ∧ (p : ℤ) ^ e ∣ x ^ 4 + y ^ 4 + z ^ 4 + w ^ 4 + 1

lemma U_one (p : ℕ) [hp : Fact p.Prime] : U p 1 := by
  obtain ⟨x, y, z, w, h⟩ := four_fourth_powers p (-1)
  have key : ∀ a b c d : ZMod p, a ≠ 0 → a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 = -1 → U p 1 := by
    intro a b c d ha habcd
    refine ⟨a.val, b.val, c.val, d.val, ?_, ?_⟩
    · intro hdiv
      apply ha
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a.val : ℤ) p).mpr hdiv
      simpa using this
    · rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
      rw [habcd]
      ring
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · by_cases hz : z = 0
      · have hw : w ≠ 0 := by
          rintro rfl
          rw [hx, hy, hz] at h
          have h1 : (1 : ZMod p) = 0 := by
            have : (0 : ZMod p) = -1 := by simpa using h
            linear_combination this
          exact one_ne_zero h1
        exact key w x y z hw (by rw [← h]; ring)
      · exact key z x y w hz (by rw [← h]; ring)
    · exact key y x z w hy (by rw [← h]; ring)
  · exact key x y z w hx h

lemma U_succ (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (e : ℕ) (he : 1 ≤ e) (h : U p e) :
    U p (e + 1) := by
  obtain ⟨x, y, z, w, hx, m, hm⟩ := h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnd : ¬ ((p : ℤ) ∣ 4 * x ^ 3) := by
    intro hd
    rcases hpZ.dvd_or_dvd hd with h4 | h3
    · have h4' : p ∣ 4 := by exact_mod_cast h4
      have h22 : p ∣ 2 * 2 := by simpa using h4'
      rcases (Nat.Prime.dvd_mul hp).mp h22 with h2 | h2
      · exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    · exact hx (hpZ.dvd_of_dvd_pow h3)
  have hcop : IsCoprime (p : ℤ) (4 * x ^ 3) := (hpZ.irreducible.coprime_iff_not_dvd).mpr hnd
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le he
  refine ⟨x + (-m * v) * (p : ℤ) ^ (1 + e'), y, z, w, ?_, ?_⟩
  · intro hd
    apply hx
    have h1 : (p : ℤ) ∣ (-m * v) * (p : ℤ) ^ (1 + e') :=
      Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    exact (Int.dvd_add_left h1).mp hd
  · refine ⟨m * u + (-m * v) ^ 2 * (p : ℤ) ^ e' *
      (6 * x ^ 2 + 4 * x * ((-m * v) * (p : ℤ) ^ (1 + e')) + ((-m * v) * (p : ℤ) ^ (1 + e')) ^ 2), ?_⟩
    have e1 : (x + (-m * v) * (p : ℤ) ^ (1 + e')) ^ 4 + y ^ 4 + z ^ 4 + w ^ 4 + 1 =
        (x ^ 4 + y ^ 4 + z ^ 4 + w ^ 4 + 1) + (p : ℤ) ^ (1 + e') * (-m * v) * (4 * x ^ 3) +
        (p : ℤ) ^ (1 + e' + 1) * ((-m * v) ^ 2 * (p : ℤ) ^ e' *
          (6 * x ^ 2 + 4 * x * ((-m * v) * (p : ℤ) ^ (1 + e')) +
            ((-m * v) * (p : ℤ) ^ (1 + e')) ^ 2)) := by
      ring
    rw [e1, hm]
    have e2 : v * (4 * x ^ 3) = 1 - u * (p : ℤ) := by linear_combination huv
    have e3 : (p : ℤ) ^ (1 + e') * m + (p : ℤ) ^ (1 + e') * (-m * v) * (4 * x ^ 3) =
        (p : ℤ) ^ (1 + e' + 1) * (m * u) := by
      have : (p : ℤ) ^ (1 + e') * (-m * v) * (4 * x ^ 3) =
          (p : ℤ) ^ (1 + e') * (-m) * (v * (4 * x ^ 3)) := by ring
      rw [this, e2]
      ring
    rw [e3]
    ring

lemma U_all (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (e : ℕ) : U p (e + 1) := by
  induction e with
  | zero => have : Fact p.Prime := ⟨hp⟩; exact U_one p
  | succ e ih => exact U_succ p hp hodd (e + 1) (by omega) ih

lemma S_prime_pow (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (e : ℕ) : S (p ^ (e + 1)) 4 := by
  obtain ⟨x, y, z, w, -, h⟩ := U_all p hp hodd e
  refine ⟨![(x : ZMod (p ^ (e + 1))), y, z, w], ?_⟩
  have h0 : ((x ^ 4 + y ^ 4 + z ^ 4 + w ^ 4 + 1 : ℤ) : ZMod (p ^ (e + 1))) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h
  push_cast at h0
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  linear_combination h0

/-- Odd moduli. -/
lemma S_odd (m : ℕ) (hm : Odd m) : S m 4 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hodd : p ≠ 2 := by
      rintro rfl
      have : ¬ Odd (2 ^ (e + 1)) := by
        rw [Nat.not_odd_iff_even]
        exact (Nat.even_pow.mpr ⟨even_two, by omega⟩)
      exact this hm
    exact S_prime_pow p hp hodd e
  | zero => exact absurd hm (by decide)
  | one => exact S_one 4
  | coprime a b ha hb hab iha ihb =>
    have hoa : Odd a := (Nat.odd_mul.mp hm).1
    have hob : Odd b := (Nat.odd_mul.mp hm).2
    exact S_mul hab (iha hoa) (ihb hob)

end OMA.P_oeis_a227784_c2

open OMA.S_oeis_a227784_c2 OMA.P_oeis_a227784_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227784_c2.main := by
  intro n hn
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hcop : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hm)
  have hSm := S_odd m hm
  obtain ⟨j, hj⟩ := hm
  have hle : ∀ t : ℕ, S (2 ^ k * m) t → a (2 ^ k * m) ≤ t := fun t ht => Nat.sInf_le ht
  have hmem : S (2 ^ k * m) (a (2 ^ k * m)) := by
    have hne : {t : ℕ | ∃ x : Fin t → ZMod (2 ^ k * m), ∑ i, (x i) ^ 4 = -1}.Nonempty := by
      rcases Nat.lt_or_ge k 4 with hk | hk
      · have h7 : S (2 ^ k) 7 := by
          interval_cases k
          · exact S_one 7
          · exact S_mono S_two (by norm_num)
          · exact S_mono S_four (by norm_num)
          · exact S_eight
        exact ⟨7, S_mul hcop h7 (S_mono hSm (by norm_num))⟩
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 4 := ⟨k - 4, by omega⟩
        exact ⟨15, S_mul hcop (S_two_pow k') (S_mono hSm (by norm_num))⟩
    exact Nat.sInf_mem hne
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · refine ⟨fun h => by omega, fun h => by omega, fun _ _ => ?_⟩
      exact hle 4 (S_mul hcop (S_one 4) hSm)
    · refine ⟨fun h => by omega, fun h => by omega, fun _ _ => ?_⟩
      exact hle 4 (S_mul hcop S_two hSm)
    · refine ⟨fun h => by omega, fun h => by omega, fun _ _ => ?_⟩
      exact hle 4 (S_mul hcop S_four hSm)
    · refine ⟨fun h => by omega, fun _ => ?_, fun _ h => by omega⟩
      apply le_antisymm
      · exact hle 7 (S_mul hcop S_eight (S_mono hSm (by norm_num)))
      · exact lb8 (S_of_dvd (Dvd.intro _ rfl) hmem)
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 4 := ⟨k - 4, by omega⟩
    have h16 : 16 ∣ 2 ^ (k' + 4) * m := by
      refine Dvd.dvd.mul_right ?_ m
      exact ⟨2 ^ k', by rw [pow_add]; ring⟩
    refine ⟨fun _ => ?_, fun h => by omega, fun h => by omega⟩
    apply le_antisymm
    · exact hle 15 (S_mul hcop (S_two_pow k') (S_mono hSm (by norm_num)))
    · exact lb16 (S_of_dvd h16 hmem)
