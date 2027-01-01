import OMAStatements.S_mo_402168_c2
import Mathlib

namespace W12e
open OMA.S_mo_402168_c2

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {F : M →+ M} {φ : N →+ N} {sp : M →+ N}
  {ℓ n : ℕ} {P Q : M}

lemma crit (h : Setup F φ sp ℓ n P Q) {m : ℕ} (hm : m ≤ n) :
    (∃ y, φ y = y ∧ ℓ ^ m • y = sp P) ↔ ℓ ^ (n - m) • (F Q - Q) = 0 := by
  have hpow : ℓ ^ m * ℓ ^ (n - m) = ℓ ^ n := by rw [← pow_add]; congr 1; omega
  have hpow' : ℓ ^ (n - m) * ℓ ^ m = ℓ ^ n := by rw [mul_comm, hpow]
  have hT : ℓ ^ n • (F Q - Q) = 0 := by rw [smul_sub, ← map_nsmul, h.div, h.fixP, sub_self]
  constructor
  · rintro ⟨y, hy, hyP⟩
    have ht : ℓ ^ n • (ℓ ^ (n - m) • sp Q - y) = 0 := by
      rw [← hpow', mul_smul, smul_sub, ← mul_smul (ℓ ^ m), hpow, ← map_nsmul, h.div, hyP, sub_self, smul_zero]
    obtain ⟨t, ht0, hts⟩ := h.bij.surjOn ht
    have hfix : φ (ℓ ^ (n - m) • sp Q - y) = ℓ ^ (n - m) • sp Q - y := by
      rw [← hts, ← h.comm, h.fixTorsion t ht0]
    have hz : sp (ℓ ^ (n - m) • (F Q - Q)) = 0 := by
      rw [map_sub, map_nsmul, hy, ← h.comm, sub_left_inj] at hfix
      rw [map_nsmul, map_sub, smul_sub, hfix, sub_self]
    refine h.bij.injOn ?_ ?_ (hz.trans (map_zero sp).symm)
    · change ℓ ^ n • ℓ ^ (n - m) • (F Q - Q) = 0
      rw [smul_comm, hT, smul_zero]
    · exact smul_zero _
  · intro hz
    refine ⟨sp (ℓ ^ (n - m) • Q), ?_, ?_⟩
    · rw [← h.comm, map_nsmul]
      rw [smul_sub, sub_eq_zero] at hz
      rw [hz]
    · rw [← map_nsmul, ← mul_smul, hpow, h.div]

lemma order (hl : ℓ.Prime) (h : Setup F φ sp ℓ n P Q) (hQ : F Q ≠ Q) : ℓ ∣ addOrderOf (sp P) := by
  by_contra hnd
  apply hQ
  have hc : (ℓ ^ n).Coprime (addOrderOf (sp P)) := Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hl).2 hnd)
  have hP : φ (sp P) = sp P := by rw [← h.comm, h.fixP]
  obtain ⟨c, hc⟩ := exists_nsmul_eq_self_of_coprime hc
  have := (crit h le_rfl).1 ⟨c • sp P, by rw [map_nsmul, hP], by rw [smul_comm]; exact hc⟩
  simpa [sub_eq_zero] using this

end W12e

open OMA.S_mo_402168_c2 W12e in
theorem OMA.solution : type_of% @OMA.S_mo_402168_c2.main := by
  refine ⟨fun M N _ _ F φ sp ℓ n P Q hl h => ⟨fun m hm => crit h hm, fun hQ _ => order hl h hQ⟩, ?_⟩
  intro ℓ n hl hn
  have hne : ((ℓ ^ n : ℕ) : ZMod (ℓ ^ (2 * n))) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right hl.one_lt]; omega
  have hz : ((ℓ ^ n : ℕ) : ZMod (ℓ ^ (2 * n))) * ((ℓ ^ n : ℕ) : ZMod (ℓ ^ (2 * n))) = 0 := by
    rw [← Nat.cast_mul, ← pow_add, ← two_mul, ZMod.natCast_self]
  have : NeZero (ℓ ^ (2 * n)) := ⟨pow_ne_zero _ hl.ne_zero⟩
  let F : ZMod (ℓ ^ (2 * n)) →+ ZMod (ℓ ^ (2 * n)) := AddMonoidHom.mulLeft (1 + ((ℓ ^ n : ℕ) : ZMod (ℓ ^ (2 * n))))
  have hF : ∀ x, F x = x + ((ℓ ^ n : ℕ) : ZMod (ℓ ^ (2 * n))) * x := fun x => by
    simp only [F, AddMonoidHom.coe_mulLeft]; ring
  refine ⟨ZMod (ℓ ^ (2 * n)), ZMod (ℓ ^ (2 * n)), inferInstance, inferInstance, F, F, AddMonoidHom.id _,
    ((ℓ ^ n : ℕ) : ZMod (ℓ ^ (2 * n))), 1, ⟨fun _ => rfl, Set.bijOn_id _, fun x hx => ?_, ?_, ?_⟩, ?_, isOfFinAddOrder_of_finite _⟩
  · rw [nsmul_eq_mul] at hx; rw [hF, hx, add_zero]
  · rw [hF, hz, add_zero]
  · rw [nsmul_eq_mul, mul_one]
  · rw [hF, mul_one]; simpa using hne
