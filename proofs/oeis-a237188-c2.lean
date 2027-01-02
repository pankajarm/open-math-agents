import OMAStatements.S_oeis_a237188_c2
import Mathlib

/-! Proof of oeis-a237188-c2. Part (i) is the proof on upstream main by @adamwoodland-personal
(PR #78406), copied with renamed namespaces. Part (ii) applies the Dickson hypothesis to the six
forms 210k+29, 210k+31, 210k+37, 420k+59, 420k+61, 420k+67. Admissibility: at k = 0 the product
is 29*31*37*59*61*67, so k = 0 works for every prime other than these six, and for those k = 1
or k = 2 works. Each admissible k gives the term 210k+29, and distinct k give distinct terms. -/

namespace A237188C2

open OMA.S_oeis_a237188_c2

theorem part_i : ∀ p : ℕ, InSeq p → p ≠ 5 → p % 210 = 29 ∨ p % 210 = 179 := by
  rintro p ⟨a, b, c, d, e, f⟩ h
  have k := @Nat.Prime.eq_one_or_self_of_dvd
  have := k a 2
  have := k a 3
  have := k a 5
  have := k a 7
  have := k b 7
  have := k c 3
  have := k c 5
  have := k c 7
  have := k d 7
  have := k e 5
  have := k e 7
  have := k f 5
  have := p.mod_lt (by decide : 210 > 0)
  interval_cases h : p % 210 <;> omega

def slope : Fin 6 → ℤ := ![210, 210, 210, 420, 420, 420]
def shift : Fin 6 → ℤ := ![29, 31, 37, 59, 61, 67]

theorem prod_eq (k : ℤ) : ∏ i, (slope i * k + shift i) =
    (210 * k + 29) * ((210 * k + 31) * ((210 * k + 37) *
      ((420 * k + 59) * ((420 * k + 61) * (420 * k + 67))))) := by
  simp [Fin.prod_univ_succ, slope, shift]

theorem admissible (r : ℕ) (hr : r.Prime) :
    ∃ k : ℤ, ¬ (r : ℤ) ∣ ∏ i, (slope i * k + shift i) := by
  by_cases hC : r ∣ 29 * (31 * (37 * (59 * (61 * 67))))
  · have hr' : r = 29 ∨ r = 31 ∨ r = 37 ∨ r = 59 ∨ r = 61 ∨ r = 67 := by
      have q := fun (n : ℕ) (hn : n.Prime) => (Nat.prime_dvd_prime_iff_eq hr hn)
      simp only [hr.dvd_mul] at hC
      rcases hC with h | h | h | h | h | h
      · exact Or.inl ((q 29 (by norm_num)).mp h)
      · exact Or.inr (Or.inl ((q 31 (by norm_num)).mp h))
      · exact Or.inr (Or.inr (Or.inl ((q 37 (by norm_num)).mp h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((q 59 (by norm_num)).mp h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((q 61 (by norm_num)).mp h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((q 67 (by norm_num)).mp h)))))
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by rw [prod_eq]; norm_num⟩
    · exact ⟨1, by rw [prod_eq]; norm_num⟩
    · exact ⟨2, by rw [prod_eq]; norm_num⟩
    · exact ⟨1, by rw [prod_eq]; norm_num⟩
    · exact ⟨1, by rw [prod_eq]; norm_num⟩
    · exact ⟨1, by rw [prod_eq]; norm_num⟩
  · refine ⟨0, ?_⟩
    rw [prod_eq]
    intro h
    apply hC
    have h' : (r : ℤ) ∣ ((29 * (31 * (37 * (59 * (61 * 67)))) : ℕ) : ℤ) := by
      simpa using h
    exact_mod_cast h'

theorem part_ii : dickson → Set.Infinite {p : ℕ | InSeq p} := by
  intro hD
  have hK := hD 6 slope shift (by intro i; fin_cases i <;> simp [slope]) admissible
  have hinj : Set.InjOn (fun k : ℤ => (210 * k + 29).toNat)
      {k : ℤ | 0 < k ∧ ∀ i, positivePrime (slope i * k + shift i)} := by
    intro x hx y hy hxy
    simp only at hxy
    have := hx.1
    have := hy.1
    omega
  refine Set.Infinite.mono ?_ (hK.image hinj)
  rintro _ ⟨k, ⟨hk, hall⟩, rfl⟩
  obtain ⟨r0, p0, e0⟩ := hall 0
  obtain ⟨r1, p1, e1⟩ := hall 1
  obtain ⟨r2, p2, e2⟩ := hall 2
  obtain ⟨r3, p3, e3⟩ := hall 3
  obtain ⟨r4, p4, e4⟩ := hall 4
  obtain ⟨r5, p5, e5⟩ := hall 5
  simp [slope, shift] at e0 e1 e2 e3 e4 e5
  have h0 : (210 * k + 29).toNat = r0 := by omega
  simp only [Set.mem_ofPred_eq, h0]
  have h1 : r1 = r0 + 2 := by omega
  have h2 : r2 = r0 + 8 := by omega
  have h3 : r3 = 2 * r0 + 1 := by omega
  have h4 : r4 = 2 * r0 + 3 := by omega
  have h5 : r5 = 2 * r0 + 9 := by omega
  subst h1 h2 h3 h4 h5
  exact ⟨p0, p1, p2, p3, p4, p5⟩

end A237188C2

theorem OMA.solution : type_of% @OMA.S_oeis_a237188_c2.main :=
  ⟨A237188C2.part_i, A237188C2.part_ii⟩
