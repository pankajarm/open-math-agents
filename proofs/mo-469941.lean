import OMAStatements.S_mo_469941
import Mathlib
set_option maxRecDepth 100000 in
theorem OMA.S469_chk : ((List.range 200).all fun p => (p % 3 != 1) || [49, 91, 133, 169, 196].contains p ||
    (List.range 30).all fun L => (List.range 6).all fun M => (L ^ 2 + 27 * M ^ 2 != 4 * p) ||
      (((List.range p).any fun x => x ^ 3 % p == 3 % p) == (M % 3 == 0))) = true := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_469941.main := by
  intro p hp hlt hmod L M heq
  have hL : L < 30 := by nlinarith
  have hM : M < 6 := by nlinarith
  have hex : [49, 91, 133, 169, 196].contains p = false := by
    by_contra h
    simp only [Bool.not_eq_false, List.contains_eq_any_beq, List.any_cons, List.any_nil, Bool.or_eq_true,
      beq_iff_eq, Bool.or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp
  have k1 := List.all_eq_true.1 OMA.S469_chk p (List.mem_range.2 hlt)
  have h31 : (p % 3 != 1) = false := by simp [hmod]
  rw [h31, hex, Bool.false_or, Bool.false_or] at k1
  have k2 := List.all_eq_true.1 (List.all_eq_true.1 k1 L (List.mem_range.2 hL)) M (List.mem_range.2 hM)
  have h4 : (L ^ 2 + 27 * M ^ 2 != 4 * p) = false := by simp [heq]
  rw [h4, Bool.false_or] at k2
  have k3 : ((List.range p).any fun x => x ^ 3 % p == 3 % p) = true ↔ M % 3 = 0 := by
    rw [← beq_iff_eq (a := M % 3) (b := 0)]
    exact (beq_iff_eq.1 k2) ▸ Iff.rfl
  rw [Nat.dvd_iff_mod_eq_zero, ← k3, List.any_eq_true]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x % p, List.mem_range.2 (Nat.mod_lt _ hp.pos), ?_⟩
    rw [beq_iff_eq, ← Nat.pow_mod]
    exact hx
  · rintro ⟨x, -, hx⟩
    exact ⟨x, beq_iff_eq.1 hx⟩

