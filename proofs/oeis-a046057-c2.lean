import OMAStatements.S_oeis_a046057_c2
import Mathlib

namespace A046057c2
open OMA.S_oeis_a046057_c2

lemma fin_group (m : ℕ) : Finite (Group (Fin m)) := by
  apply Finite.of_injective (fun G : Group (Fin m) => (G.toMul.mul : Fin m → Fin m → Fin m))
  intro G H h
  apply Group.ext
  exact h

lemma fin_quot (m : ℕ) : Finite (Quot (IsoRel m)) := by
  have := fin_group m
  exact Quot.finite _

/-- Transport of a group structure to `Fin m`. -/
def tr {X : Type} [Group X] {m : ℕ} (e : Fin m ≃ X) : Group (Fin m) := e.group

noncomputable def ex {m : ℕ} (G : Group (Fin m)) : ℕ := @Monoid.exponent (Fin m) G.toMonoid

lemma ex_tr {X : Type} [Group X] {m : ℕ} (e : Fin m ≃ X) : ex (tr e) = Monoid.exponent X := by
  let _ : Group (Fin m) := tr e
  exact Monoid.exponent_eq_of_mulEquiv (e.mulEquiv)

lemma ex_gen {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) : Monoid.exponent X = Monoid.exponent Y :=
  Monoid.exponent_eq_of_mulEquiv e

lemma ex_iso {m : ℕ} {G H : Group (Fin m)} (h : IsoRel m G H) : ex G = ex H := by
  obtain ⟨e⟩ := h
  exact @ex_gen _ _ G H e

noncomputable def qex (m : ℕ) : Quot (IsoRel m) → ℕ := Quot.lift ex fun _ _ h => ex_iso h

abbrev X (p k i : ℕ) : Type := Multiplicative (ZMod (p ^ i)) × Multiplicative (ZMod (p ^ (k - i)))

lemma lower (p k : ℕ) (hp : p.Prime) : k / 2 + 1 ≤ gnu (p ^ k) := by
  have hcard : ∀ i : Fin (k / 2 + 1), Nonempty (Fin (p ^ k) ≃ X p k i) := by
    intro i
    have h0 : ∀ j, NeZero (p ^ j) := fun j => ⟨pow_ne_zero _ hp.ne_zero⟩
    have := h0 i
    have := h0 (k - i)
    have hc : Nat.card (X p k i) = p ^ k := by
      rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod, ← pow_add]
      congr 1; omega
    exact ⟨(Finite.equivFinOfCardEq hc).symm⟩
  have e := fun i => (hcard i).some
  have hf := fin_quot (p ^ k)
  have hinj : Function.Injective (fun i : Fin (k / 2 + 1) => (Quot.mk _ (tr (e i)) : Quot (IsoRel (p ^ k)))) := by
    intro i j h
    have h1 := congrArg (qex _) h
    have h2 : ∀ i : Fin (k / 2 + 1), qex _ (Quot.mk _ (tr (e i))) = p ^ (k - i) := by
      intro i
      change ex (tr (e i)) = _
      rw [ex_tr, Monoid.exponent_prod, Monoid.exponent_multiplicative, Monoid.exponent_multiplicative, ZMod.exponent, ZMod.exponent]
      exact Nat.lcm_eq_right (pow_dvd_pow _ (by omega))
    simp only [h2] at h1
    have := Nat.pow_right_injective hp.two_le h1
    ext; omega
  have := Nat.card_le_card_of_injective _ hinj
  simpa [gnu] using this

lemma gnu_le_one {m : ℕ} (h : ∀ G H : Group (Fin m), IsoRel m G H) : gnu m ≤ 1 := by
  have : Subsingleton (Quot (IsoRel m)) :=
    ⟨by rintro ⟨G⟩ ⟨H⟩; exact Quot.sound (h G H)⟩
  exact Finite.card_le_one_iff_subsingleton.2 this

lemma gnu_one : gnu 1 = 1 := by
  apply le_antisymm
  · apply gnu_le_one
    intro G H
    exact ⟨@MulEquiv.mk _ _ G.toMul H.toMul (Equiv.refl _) fun _ _ => Subsingleton.elim _ _⟩
  · simpa using lower 2 0 Nat.prime_two

lemma gnu_prime (p : ℕ) (hp : p.Prime) : gnu p = 1 := by
  apply le_antisymm
  · apply gnu_le_one
    intro G H
    have := Fact.mk hp
    exact ⟨@mulEquivOfPrimeCardEq _ _ p G H _ (by simp) (by simp)⟩
  · simpa using lower p 1 hp

lemma iso4' {X Y : Type} [Group X] [Group Y] (hX : Nat.card X = 4) (hY : Nat.card Y = 4)
    (h : Monoid.exponent X = 2 ↔ Monoid.exponent Y = 2) : Nonempty (X ≃* Y) := by
  have k1 := not_isCyclic_iff_exponent_eq_prime (α := X) Nat.prime_two (by simpa using hX)
  have k2 := not_isCyclic_iff_exponent_eq_prime (α := Y) Nat.prime_two (by simpa using hY)
  by_cases h2 : Monoid.exponent X = 2
  · have i1 : IsKleinFour X := ⟨hX, h2⟩
    have i2 : IsKleinFour Y := ⟨hY, h.1 h2⟩
    exact IsKleinFour.nonempty_mulEquiv
  · have c1 : IsCyclic X := not_not.1 (mt k1.1 h2)
    have c2 : IsCyclic Y := not_not.1 (mt k2.1 (mt h.2 h2))
    exact ⟨mulEquivOfCyclicCardEq (hX.trans hY.symm)⟩

lemma iso4 (G H : Group (Fin 4)) (h : ex G = 2 ↔ ex H = 2) : IsoRel 4 G H :=
  @iso4' _ _ G H (by simp) (by simp) h

lemma gnu_four : gnu 4 = 2 := by
  apply le_antisymm
  · have hinj : Function.Injective (fun q : Quot (IsoRel 4) => decide (qex 4 q = 2)) := by
      rintro ⟨G⟩ ⟨H⟩ h
      refine Quot.sound (iso4 G H ?_)
      have h1 : decide (ex G = 2) = decide (ex H = 2) := h
      simpa using h1
    have := Nat.card_le_card_of_injective _ hinj
    simpa [gnu] using this
  · simpa using lower 2 2 Nat.prime_two

lemma a_ne {m : ℕ} (hm : 0 < m) : a (gnu m) ≠ 0 := by
  have h : ({k : ℕ | 0 < k ∧ gnu k = gnu m}).Nonempty := ⟨m, hm, rfl⟩
  exact (Nat.sInf_mem h).1.ne'

lemma a_eq {n m : ℕ} (hm : 0 < m) (h : gnu m = n) (h' : ∀ k, 0 < k → k < m → gnu k ≠ n) : a n = m := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨hm, h⟩
  · refine le_csInf ⟨m, hm, h⟩ fun k hk => ?_
    by_contra hlt
    exact h' k hk.1 (by omega) hk.2

end A046057c2

theorem OMA.solution : type_of% @OMA.S_oeis_a046057_c2.main := by
  refine ⟨?_, ⟨?_, ?_⟩, A046057c2.lower⟩
  · rw [Set.infinite_iff_exists_gt]
    intro N
    have h := A046057c2.lower 2 (2 * N) Nat.prime_two
    exact ⟨_, ⟨by omega, A046057c2.a_ne (m := 2 ^ (2 * N)) (by positivity)⟩, by omega⟩
  · exact A046057c2.a_eq one_pos A046057c2.gnu_one (by omega)
  · refine A046057c2.a_eq (by norm_num) A046057c2.gnu_four fun k h1 h2 => ?_
    have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl
    · rw [A046057c2.gnu_one]; norm_num
    · rw [A046057c2.gnu_prime 2 Nat.prime_two]; norm_num
    · rw [A046057c2.gnu_prime 3 Nat.prime_three]; norm_num
