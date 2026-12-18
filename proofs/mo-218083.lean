import OMAStatements.S_mo_218083
import Mathlib
-- Credit: @pankajarm

theorem OMA.x245w2_tf {X : Type} (n : ℕ) (hn : n ≠ 0) (K : X →₀ ℤ) (h : n • K = 0) : K = 0 := by
  ext x
  have hx := congrArg (fun F => F x) h
  simp only [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, nsmul_eq_mul] at hx
  rcases mul_eq_zero.mp hx with h1 | h1
  · exact absurd (by exact_mod_cast h1) hn
  · simpa using h1

theorem OMA.solution : type_of% @OMA.S_mo_218083.main := by
  intro X Y K A B _ _ l hl dx dy px py s push pull f hpx hpy hkx hky hpush hpull hdxs hpulld hf
  -- push (dx r) = dy r
  have hpd : ∀ r, push (dx r) = dy r := by
    intro r; ext y; rw [hpush]; exact hdxs r y
  -- f injective
  have finj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨D, rfl⟩ := hpy b
    rw [hf] at hb
    obtain ⟨r, hr⟩ := (hkx _).mp hb
    have : D = dy r := by
      ext y; rw [← hdxs, ← hr, hpull]
    exact (hky D).mpr ⟨r, this⟩
  refine ⟨fun u v huv => ?_, fun u => ?_⟩
  · apply Subtype.ext
    funext j
    apply finj
    exact congrArg (fun w : OMA.S_mo_218083.Tower l A => w.val j) huv
  · choose E hE using fun j => hpx (u.val j)
    have key : ∀ j, f (py (push (E j))) = u.val j := by
      intro j
      rw [hf]
      have h1 : px ((l ^ j) • E j) = 0 := by rw [map_nsmul, hE, u.property.1 j]
      obtain ⟨r, hr⟩ := (hkx _).mp h1
      have h2 : (l ^ j) • (E j - pull (push (E j))) = 0 := by
        rw [nsmul_sub, ← map_nsmul, ← map_nsmul, hr, hpd, hpulld, sub_self]
      have h3 := OMA.x245w2_tf _ (pow_ne_zero _ (Nat.pos_iff_ne_zero.mp hl)) _ h2
      rw [sub_eq_zero] at h3
      rw [← h3, hE]
    refine ⟨⟨fun j => py (push (E j)), fun j => ?_, fun j => ?_⟩, ?_⟩
    · apply finj
      rw [map_nsmul, key, u.property.1 j, map_zero]
    · apply finj
      rw [map_nsmul, key, key, u.property.2 j]
    · apply Subtype.ext
      funext j
      exact key j
