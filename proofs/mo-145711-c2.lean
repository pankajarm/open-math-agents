import OMAStatements.S_mo_145711_c2
open OMA.S_mo_145711_c2

variable {p d : ℕ} [Fact p.Prime]

private lemma reflLab (x : Label p d) : Same x x :=
  ⟨1, one_ne_zero, by simp, by simp, fun i => by simp⟩

private lemma negFixed (a : ZMod p) : -a = a ↔ p ∣ 2 ∨ a = 0 := by
  rw [← ZMod.natCast_eq_zero_iff, ← mul_eq_zero, Nat.cast_ofNat, two_mul]
  exact ⟨fun h => by calc
    a + a = -a + a := congrArg (· + a) h.symm
    _ = 0 := neg_add_cancel a,
    fun h => add_left_cancel ((add_neg_cancel a).trans h.symm)⟩

private lemma sameInv (x : Label p d) :
    Same (tailInv x) x ↔ p ∣ 2 ∨ (x.1 = 0 ∧ x.2.1 = 0) ∨ x.2.2 = 0 := by
  constructor
  · rintro ⟨u, _, ha, hb, hz⟩
    by_cases hn : x.2.2 = 0
    · exact Or.inr (Or.inr hn)
    have hu : u = 1 := by
      by_contra h
      apply hn
      funext i
      by_contra h'
      exact h (mul_right_cancel₀ h' ((hz i).symm.trans (one_mul _).symm))
    rw [hu, one_mul] at ha hb
    have a := (negFixed x.1).mp ha
    have b := (negFixed x.2.1).mp hb
    exact a.elim Or.inl fun h => b.elim Or.inl fun k => Or.inr (Or.inl ⟨h,k⟩)
  · rintro (h | ⟨a,b⟩ | h)
    · exact ⟨1, one_ne_zero, ((negFixed _).mpr (.inl h)).trans (one_mul _).symm,
        ((negFixed _).mpr (.inl h)).trans (one_mul _).symm, fun _ => (one_mul _).symm⟩
    · exact ⟨1, one_ne_zero, by simp [tailInv, a], by simp [tailInv, b],
        fun _ => (one_mul _).symm⟩
    · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by simp [tailInv],
        by simp [tailInv], fun _ => by simp [tailInv, h]⟩

private lemma sameTwist (x : Label p d) (n : ℕ) :
    Same (twist^[n] x) x ↔ x.2.1 = 0 ∨ p ∣ n := by
  have he : twist^[n] x = (x.1 + n * x.2.1, x.2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [twist, add_mul, add_assoc]
  rw [he, ← ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨u, _, ha, hb, _⟩
    by_cases hz : x.2.1 = 0
    · exact .inl hz
    have hu : u = 1 := mul_right_cancel₀ hz (hb.symm.trans (one_mul _).symm)
    rw [hu, one_mul] at ha
    have h : x.1 + n * x.2.1 = x.1 := ha
    exact .inr ((mul_eq_zero.mp (add_eq_left.mp h)).resolve_right hz)
  · rintro (h|h) <;> simpa [h] using reflLab x

theorem OMA.solution : type_of% @OMA.S_mo_145711_c2.main := by
  intro p d hp hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x n
    refine ⟨sameTwist x n, by rw [Function.iterate_id]; exact reflLab x, ?_⟩
    have ht : (tailInv : Label p d → Label p d)^[2] = id := by
      funext y
      change tailInv (tailInv y) = y
      simp [tailInv]
    by_cases h : 2 ∣ n
    · obtain ⟨k,rfl⟩ := h
      rw [Function.iterate_mul, ht, Function.iterate_id]
      exact iff_of_true (reflLab x) (.inl (dvd_mul_right 2 k))
    · rw [show n = 2 * (n/2) + 1 by omega, Function.iterate_succ_apply,
        Function.iterate_mul, ht, Function.iterate_id, id_eq, sameInv,
        or_iff_right (show ¬ 2 ∣ 2 * (n/2) + 1 by omega)]
  · let x : Label p d := (0,1,0)
    refine ⟨x, ?_, ?_⟩
    · intro h
      exact one_ne_zero (α := ZMod p) (congrArg (fun z : Label p d => z.2.1) h)
    · rintro ⟨u,_,h,_⟩
      simp [x,twist] at h
  · rintro ⟨x,_,h⟩
    exact h (reflLab x)
  · constructor
    · rintro ⟨x,_,h⟩ hp'
      exact h ((sameInv x).mpr (.inl hp'))
    · intro hn
      let x : Label p d := (1,0,fun _ => 1)
      refine ⟨x, ?_, ?_⟩
      · intro h
        exact one_ne_zero (α := ZMod p) (congrArg (fun z : Label p d => z.1) h)
      · rw [sameInv]
        rintro (h|h|h)
        · exact hn h
        · exact one_ne_zero (α := ZMod p) h.1
        · exact one_ne_zero (α := ZMod p) (congrFun h 0)
