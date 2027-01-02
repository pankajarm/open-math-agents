import OMAStatements.S_oeis_a071284_c2

-- Part (i) is the proof of oeis-a071284 now on upstream main, copied with renamed names.
-- Its header comments follow, unchanged.
-- Original proof: @senamakel and Medulla (PR #7844).
-- Preceding shorter proof: @jrflga (bd432882dcfd9becf0632cc98c574ab8f8cd01c7).
-- Direct verification of the ten residue classes for order four.
-- Parts (ii) to (vi) list the sorted fractions explicitly and are written for this edition.

open OMA.S_oeis_a071284_c2
open PowerSeries

namespace A071284c2Proof

theorem parent_main :
    ∀ i : ℕ, denominatorAt 4 i = ([2, 4, 3, 1, 4, 3, 4, 2, 3, 4] : List ℕ)[i % 10]! := by
  intro i
  have hr : i % 10 < 10 := Nat.mod_lt _ (by decide)
  generalize he : i % 10 = r at *
  interval_cases r
  all_goals
    simp only [denominatorAt]
    repeat'
      rw [OMA.S_oeis_a071284_c2.peirce]
      simp (disch := omega) only [expandStream, if_pos, if_neg]
    norm_num

/-- The fraction at position `10k + r` of the sorted list. -/
def g (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2 * k, 2)
  | 1 => (4 * k, 4)
  | 2 => (3 * k, 3)
  | 3 => (k, 1)
  | 4 => (4 * k + 1, 4)
  | 5 => (3 * k + 1, 3)
  | 6 => (4 * k + 2, 4)
  | 7 => (2 * k + 1, 2)
  | 8 => (3 * k + 2, 3)
  | _ => (4 * k + 3, 4)

/-- The explicit listing of the fractions. -/
def f (n : ℕ) : ℕ × ℕ := g (n / 10) (n % 10)

lemma gcd_eq (p q c : ℕ) (h : p % q = c) : Nat.gcd p q = Nat.gcd c q := by
  rw [Nat.gcd_comm, Nat.gcd_rec, h]

lemma mult_g (k : ℕ) : ∀ r, r < 10 →
    mult (g k r) = ([2, 4, 3, 1, 1, 1, 2, 1, 1, 1] : List ℕ)[r]! := by
  intro r hr
  interval_cases r <;> simp only [mult, g]
  · exact Nat.gcd_eq_right (Dvd.intro k rfl)
  · exact Nat.gcd_eq_right (Dvd.intro k rfl)
  · exact Nat.gcd_eq_right (Dvd.intro k rfl)
  · simp
  · rw [gcd_eq _ _ 1 (by omega)]; decide
  · rw [gcd_eq _ _ 1 (by omega)]; decide
  · rw [gcd_eq _ _ 2 (by omega)]; decide
  · rw [gcd_eq _ _ 1 (by omega)]; decide
  · rw [gcd_eq _ _ 2 (by omega)]; decide
  · rw [gcd_eq _ _ 3 (by omega)]; decide

/-- The order of the listing is the order of the indices. -/
lemma before_f (m n : ℕ) : Before (f m) (f n) ↔ m < n := by
  have hm := Nat.div_add_mod m 10
  have hn := Nat.div_add_mod n 10
  have hr : m % 10 < 10 := Nat.mod_lt _ (by decide)
  have hs : n % 10 < 10 := Nat.mod_lt _ (by decide)
  unfold f
  rw [Before, mult_g _ _ hr, mult_g _ _ hs]
  generalize m / 10 = a at *
  generalize n / 10 = b at *
  generalize m % 10 = r at *
  generalize n % 10 = s at *
  subst hm hn
  interval_cases r <;> interval_cases s <;>
    simp only [g, MultBefore, Nat.even_iff, Nat.odd_iff] <;> norm_num <;> omega

lemma f_snd (n : ℕ) : (f n).2 = ([2, 4, 3, 1, 4, 3, 4, 2, 3, 4] : List ℕ)[n % 10]! := by
  have hs : n % 10 < 10 := Nat.mod_lt _ (by decide)
  unfold f
  generalize n % 10 = s at *
  interval_cases s <;> rfl

lemma f_mem (n : ℕ) : f n ∈ Frac := by
  have h := f_snd n
  have hs : n % 10 < 10 := Nat.mod_lt _ (by decide)
  simp only [Frac, Set.mem_ofPred_eq, h]
  generalize n % 10 = s at *
  interval_cases s <;> decide

lemma f_surj (x : ℕ × ℕ) (hx : x ∈ Frac) : ∃ n, f n = x := by
  obtain ⟨p, q⟩ := x
  simp only [Frac, Set.mem_ofPred_eq] at hx
  obtain ⟨h1, h4⟩ := hx
  have key : ∀ k r, r < 10 → f (10 * k + r) = g k r := by
    intro k r hr
    unfold f
    rw [show (10 * k + r) / 10 = k by omega, show (10 * k + r) % 10 = r by omega]
  interval_cases q
  · exact ⟨10 * p + 3, by rw [key _ _ (by decide)]; rfl⟩
  · obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' p
    · exact ⟨10 * k + 0, by rw [key _ _ (by decide)]; simp [g, hk]⟩
    · exact ⟨10 * k + 7, by rw [key _ _ (by decide)]; simp [g, hk]⟩
  · have h := Nat.div_add_mod p 3
    have hr : p % 3 < 3 := Nat.mod_lt _ (by decide)
    generalize p / 3 = k at *
    generalize p % 3 = r at *
    subst h
    interval_cases r
    · exact ⟨10 * k + 2, by rw [key _ _ (by decide)]; simp [g]⟩
    · exact ⟨10 * k + 5, by rw [key _ _ (by decide)]; simp [g]⟩
    · exact ⟨10 * k + 8, by rw [key _ _ (by decide)]; simp [g]⟩
  · have h := Nat.div_add_mod p 4
    have hr : p % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize p / 4 = k at *
    generalize p % 4 = r at *
    subst h
    interval_cases r
    · exact ⟨10 * k + 1, by rw [key _ _ (by decide)]; simp [g]⟩
    · exact ⟨10 * k + 4, by rw [key _ _ (by decide)]; simp [g]⟩
    · exact ⟨10 * k + 6, by rw [key _ _ (by decide)]; simp [g]⟩
    · exact ⟨10 * k + 9, by rw [key _ _ (by decide)]; simp [g]⟩

lemma f_inj : Function.Injective f := by
  intro m n h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hmn | hmn
  · have hb := (before_f m n).2 hmn
    rw [h] at hb
    exact lt_irrefl n ((before_f n n).1 hb)
  · have hb := (before_f n m).2 hmn
    rw [h] at hb
    exact lt_irrefl n ((before_f n n).1 hb)

lemma below_f (n : ℕ) : {y | y ∈ Frac ∧ Before y (f n)} = f '' Set.Iio n := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨hy, hb⟩
    obtain ⟨m, rfl⟩ := f_surj y hy
    exact ⟨m, (before_f m n).1 hb, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨f_mem m, (before_f m n).2 hm⟩

lemma isNth_f (n : ℕ) : IsNth n (f n) := by
  refine ⟨f_mem n, ?_⟩
  rw [below_f, f_inj.injOn.encard_image]
  rw [show (Set.Iio n : Set ℕ) = ((Finset.range n : Finset ℕ) : Set ℕ) by ext; simp,
    Set.encard_coe_eq_coe_finsetCard]
  simp

lemma isNth_unique (n : ℕ) (x : ℕ × ℕ) (h : IsNth n x) : x = f n := by
  obtain ⟨hx, hc⟩ := h
  obtain ⟨m, rfl⟩ := f_surj x hx
  have := (isNth_f m).2
  rw [hc] at this
  rw [Nat.cast_inj.mp this]

lemma siteDen_eq (n : ℕ) : siteDen n = ([2, 4, 3, 1, 4, 3, 4, 2, 3, 4] : List ℕ)[n % 10]! := by
  have hex : ∃ x, IsNth n x := ⟨f n, isNth_f n⟩
  unfold siteDen
  rw [dif_pos hex, isNth_unique n _ (Classical.choose_spec hex), f_snd]

lemma gf (A : ℕ → ℤ) (hA : ∀ n, A n = ([2, 4, 3, 1, 4, 3, 4, 2, 3, 4] : List ℤ)[n % 10]!) :
    (1 - X ^ 10 : PowerSeries ℤ) * PowerSeries.mk A =
      4 * X ^ 9 + 3 * X ^ 8 + 2 * X ^ 7 + 4 * X ^ 6 + 3 * X ^ 5 + 4 * X ^ 4 + X ^ 3 + 3 * X ^ 2
        + 4 * X + 2 := by
  have e4 : (4 : ℤ⟦X⟧) = C (4 : ℤ) := (map_ofNat C 4).symm
  have e3 : (3 : ℤ⟦X⟧) = C (3 : ℤ) := (map_ofNat C 3).symm
  have e2 : (2 : ℤ⟦X⟧) = C (2 : ℤ) := (map_ofNat C 2).symm
  rw [e4, e3, e2]
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_mk]
  simp only [map_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_mk, hA]
  by_cases h : n < 10
  · interval_cases n <;> decide
  · have h1 : (n - 10) % 10 = n % 10 := by omega
    simp only [if_pos (show 10 ≤ n by omega), h1, sub_self]
    simp [show n ≠ 9 by omega, show n ≠ 8 by omega, show n ≠ 7 by omega, show n ≠ 6 by omega,
      show n ≠ 5 by omega, show n ≠ 4 by omega, show n ≠ 3 by omega, show n ≠ 2 by omega,
      show n ≠ 1 by omega, show n ≠ 0 by omega]

end A071284c2Proof

open A071284c2Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a071284_c2.main := by
  refine ⟨parent_main, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx hb
    obtain ⟨m, rfl⟩ := f_surj x hx
    exact lt_irrefl m ((before_f m m).1 hb)
  · intro x hx y hy z hz hxy hyz
    obtain ⟨a, rfl⟩ := f_surj x hx
    obtain ⟨b, rfl⟩ := f_surj y hy
    obtain ⟨c, rfl⟩ := f_surj z hz
    exact (before_f a c).2 (((before_f a b).1 hxy).trans ((before_f b c).1 hyz))
  · intro x hx y hy hne
    obtain ⟨a, rfl⟩ := f_surj x hx
    obtain ⟨b, rfl⟩ := f_surj y hy
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inl ((before_f a b).2 h)
    · exact absurd (congrArg f h) hne
    · exact Or.inr ((before_f b a).2 h)
  · intro n
    exact ⟨f n, isNth_f n, fun x hx => isNth_unique n x hx⟩
  · intro n hn
    rw [siteDen_eq, siteDen_eq, show (n - 10) % 10 = n % 10 by omega]
  · apply gf
    intro n
    rw [siteDen_eq]
    have hs : n % 10 < 10 := Nat.mod_lt _ (by decide)
    generalize n % 10 = s at *
    interval_cases s <;> rfl
  · intro n
    rw [parent_main, siteDen_eq]
