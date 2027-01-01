import OMAStatements.S_mo_246955_c2
import Mathlib.Data.Nat.Pairing

open OMA.S_mo_246955_c2

theorem OMA.solution : type_of% @OMA.S_mo_246955_c2.main := by
  intro P A inst decideReal code inj D down uniq dense p
  let U := fun k r => ∃ a, D (Nat.unpair k).1 r a ∧ (Nat.unpair k).2 ∈ code a
  have hd : ∀ k r s, s ≤ r → U k r → U k s := by
    rintro k r s h ⟨a, ha, hb⟩
    exact ⟨a, down _ _ _ _ h ha, hb⟩
  obtain ⟨q,hq,bits⟩ := decideReal U hd p
  have transfer (n : ℕ) (a b : A) (ha : Possible D q n a) (hb : Possible D q n b) :
      code a ⊆ code b := by
    obtain ⟨r, hr, hra⟩ := ha
    obtain ⟨s, hs, hsb⟩ := hb
    intro j hj
    have bit := bits (Nat.pair n j)
    simp only [U, Nat.unpair_pair] at bit
    rcases bit with yes | no
    · obtain ⟨t, ht, c, htc, hjc⟩ := yes s hs
      exact (uniq n t c b htc (down n s t b ht hsb)) ▸ hjc
    · exact (no r hr ⟨a, hra, hj⟩).elim
  have single (n : ℕ) (a b : A) (ha : Possible D q n a) (hb : Possible D q n b) :
      a = b :=
    inj (Set.Subset.antisymm (transfer n a b ha hb) (transfer n b a hb ha))
  refine ⟨q, hq, ?_, {a | ∃ n, Possible D q n a}, ?_⟩
  · intro n
    obtain ⟨r, hr, a, ha⟩ := dense n q
    exact ⟨a, ⟨r,hr,ha⟩, fun b hb => single n b a hb ⟨r,hr,ha⟩⟩
  · intro s hs a
    constructor
    · rintro ⟨n, ha⟩
      obtain ⟨r, hr, b, hb⟩ := dense n s
      have e := single n a b ha ⟨r, hr.trans hs, hb⟩
      exact ⟨n, r, hr, e.symm ▸ hb⟩
    · rintro ⟨n, r, hr, ha⟩
      exact ⟨n, r, hr.trans hs, ha⟩
