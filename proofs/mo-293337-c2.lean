import OMAStatements.S_mo_293337_c2
import Mathlib

namespace Aux293337

open Classical

lemma cmin (a b : ℕ) : ((min a b : ℕ) : ℕ∞) = min (a : ℕ∞) (b : ℕ∞) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
  · rw [min_eq_right h, min_eq_right (by exact_mod_cast h)]

open OMA.S_mo_293337_c2

lemma le_f_iff {p M : ℕ} (x : ZMod (p ^ M)) {k : ℕ} (hk : k ≤ M) :
    (p : ZMod (p ^ M)) ^ k ∣ x ↔ k ≤ f p M x := by
  constructor
  · intro h; exact Nat.le_findGreatest hk h
  · intro h
    have hs : (p : ZMod (p ^ M)) ^ (f p M x) ∣ x :=
      Nat.findGreatest_spec (P := fun k => (p : ZMod (p ^ M)) ^ k ∣ x) (Nat.zero_le M) (by simp)
    exact (pow_dvd_pow _ h).trans hs

lemma f_le (p M : ℕ) (x : ZMod (p ^ M)) : f p M x ≤ M := Nat.findGreatest_le M

lemma dvd_cast_iff {p M : ℕ} (hp : p.Prime) (y : ℤ) {k : ℕ} (hk : k ≤ M) :
    (p : ZMod (p ^ M)) ^ k ∣ (y : ZMod (p ^ M)) ↔ (p : ℤ) ^ k ∣ y := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero _ hp.ne_zero⟩
  constructor
  · rintro ⟨c, hc⟩
    have h1 : ((y : ℤ) : ZMod (p ^ M)) = (((p : ℤ) ^ k * (c.val : ℤ) : ℤ) : ZMod (p ^ M)) := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact hc
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    have h2 : (p : ℤ) ^ k ∣ ((p ^ M : ℕ) : ℤ) := by
      push_cast; exact pow_dvd_pow _ hk
    have h3 := h2.trans h1
    have h4 : (p : ℤ) ^ k ∣ (p : ℤ) ^ k * (c.val : ℤ) := dvd_mul_right _ _
    have := dvd_sub h4 h3
    simpa using this
  · rintro ⟨c, rfl⟩
    exact ⟨(c : ZMod (p ^ M)), by push_cast; ring⟩

lemma f_intCast {p M : ℕ} (hp : p.Prime) (y : ℤ) :
    ((f p M (y : ZMod (p ^ M)) : ℕ∞)) = min (M : ℕ∞) (emultiplicity (p : ℤ) y) := by
  have key : ∀ k, k ≤ M → (k ≤ f p M (y : ZMod (p ^ M)) ↔ (k : ℕ∞) ≤ emultiplicity (p : ℤ) y) := by
    intro k hk
    rw [← le_f_iff _ hk, dvd_cast_iff hp y hk, pow_dvd_iff_le_emultiplicity]
  have hfM := f_le p M (y : ZMod (p ^ M))
  apply le_antisymm
  · refine le_min (by exact_mod_cast hfM) ?_
    exact (key _ hfM).1 le_rfl
  · by_cases h : (M : ℕ∞) ≤ emultiplicity (p : ℤ) y
    · rw [min_eq_left h]
      exact_mod_cast (key M le_rfl).2 h
    · push Not at h
      obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt h)
      rw [← hj] at h ⊢
      have hjM : j ≤ M := by exact_mod_cast h.le
      rw [min_eq_right h.le]
      exact_mod_cast (key j hjM).2 (by rw [hj])

lemma pM_zero (p M : ℕ) : (p : ZMod (p ^ M)) ^ M = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

lemma f_eq_M {p M : ℕ} (x : ZMod (p ^ M)) : f p M x = M ↔ x = 0 := by
  have := le_f_iff x (le_refl M)
  rw [pM_zero, zero_dvd_iff] at this
  constructor
  · intro h; exact this.2 h.ge
  · intro h; exact le_antisymm (f_le p M x) (this.1 h)

lemma enat_min (M : ℕ) (a b : ℕ∞) :
    min ((min (M : ℕ∞) a) + (min (M : ℕ∞) b)) (M : ℕ∞) = min (M : ℕ∞) (a + b) := by
  cases a using ENat.recTopCoe <;> cases b using ENat.recTopCoe
  · simp
  · simp
  · simp
  · rename_i a b
    rw [← cmin, ← cmin, ← ENat.natCast_add, ← cmin, ← ENat.natCast_add, ← cmin]
    congr 1
    omega

end Aux293337

open Aux293337 OMA.S_mo_293337_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_293337_c2.main := by
  intro p M hp
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : NeZero (p ^ M) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨?_, fun y => f_intCast hp y, fun x => f_eq_M x, ?_, ?_⟩
  · intro x m hm
    constructor
    · rintro ⟨u, rfl⟩
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM
        have := f_le p 0 ((p : ZMod (p ^ 0)) ^ m * u)
        omega
      have hcop := ZMod.val_coe_unit_coprime u
      have hnd : ¬ p ∣ (u : ZMod (p ^ M)).val := by
        intro hd
        have h1 : Nat.Coprime (u : ZMod (p ^ M)).val p :=
          Nat.Coprime.coprime_dvd_right (dvd_pow_self p hM.ne') hcop
        have h2 : p ∣ Nat.gcd (u : ZMod (p ^ M)).val p := Nat.dvd_gcd hd dvd_rfl
        rw [h1] at h2
        exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
      have hx : (p : ZMod (p ^ M)) ^ m * (u : ZMod (p ^ M)) =
          (((p : ℤ) ^ m * ((u : ZMod (p ^ M)).val : ℤ) : ℤ) : ZMod (p ^ M)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hx]
      have h := f_intCast (M := M) hp ((p : ℤ) ^ m * ((u : ZMod (p ^ M)).val : ℤ))
      rw [emultiplicity_mul hpi, emultiplicity_pow_self_of_prime hpi,
        emultiplicity_eq_zero.mpr (by exact_mod_cast hnd), add_zero,
        min_eq_right (by exact_mod_cast hm)] at h
      exact_mod_cast h
    · intro hf
      rcases lt_or_eq_of_le hm with hlt | heq
      · have hx : x = (((x.val : ℕ) : ℤ) : ZMod (p ^ M)) := by simp
        have h1 : (p : ℤ) ^ m ∣ ((x.val : ℕ) : ℤ) := by
          rw [← dvd_cast_iff hp _ hm, ← hx, le_f_iff x hm]; exact hf.ge
        have h2 : ¬ (p : ℤ) ^ (m + 1) ∣ ((x.val : ℕ) : ℤ) := by
          rw [← dvd_cast_iff hp _ hlt, ← hx, le_f_iff x hlt]; omega
        have h1' : p ^ m ∣ x.val := by exact_mod_cast h1
        obtain ⟨b, hb⟩ := h1'
        have hnd : ¬ p ∣ b := by
          rintro ⟨c, rfl⟩
          apply h2
          refine ⟨(c : ℤ), ?_⟩
          rw [hb]; push_cast; ring
        have hcop : Nat.Coprime b (p ^ M) :=
          Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)))
        refine ⟨ZMod.unitOfCoprime b hcop, ?_⟩
        rw [ZMod.coe_unitOfCoprime]
        conv_lhs => rw [← ZMod.natCast_zmod_val x, hb]
        push_cast; ring
      · subst heq
        refine ⟨1, ?_⟩
        rw [pM_zero, zero_mul]
        exact (f_eq_M x).1 hf
  · intro x y
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
    have : ((a : ZMod (p ^ M)) * (b : ZMod (p ^ M))) = ((a * b : ℤ) : ZMod (p ^ M)) := by push_cast; rfl
    rw [this]
    have e1 := f_intCast (M := M) hp (a * b)
    have e2 := f_intCast (M := M) hp a
    have e3 := f_intCast (M := M) hp b
    rw [emultiplicity_mul hpi] at e1
    apply Nat.cast_injective (R := ℕ∞)
    rw [e1]
    rw [cmin, ENat.natCast_add, e2, e3, enat_min]
  · intro x y
    have hk : min (f p M x) (f p M y) ≤ M := (min_le_left _ _).trans (f_le p M x)
    rw [← le_f_iff _ hk]
    exact dvd_add ((le_f_iff x hk).2 (min_le_left _ _)) ((le_f_iff y hk).2 (min_le_right _ _))
