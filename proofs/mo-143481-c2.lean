import OMAStatements.S_mo_143481_c2

open OMA.S_mo_143481_c2

theorem OMA.solution : type_of% @OMA.S_mo_143481_c2.main := by
  intro B hbase htail
  have nat_mem (n : ℕ) : (n : ℝ) ∈ Next B := by
    intro S hS hz hs
    induction n with
    | zero => simpa using hz
    | succ n ih => simpa using hs _ ih
  have recognize (x : ℝ) : x ∈ Next B ↔ ∃ n : ℕ, (n : ℝ) = x := by
    refine ⟨fun hx => ?_, ?_⟩
    · by_contra bad
      obtain ⟨N, hN⟩ := exists_nat_gt x
      let D : Set ℝ := (fun n : ℕ => x - (n : ℝ)) '' Set.Iic N
      have fin : D.Finite := (Set.finite_Iic N).image _
      have hz : (0 : ℝ) ∈ Set.Ici 0 \ D := by
        refine ⟨Set.mem_Ici.mpr le_rfl, ?_⟩
        rintro ⟨n, _, h⟩
        exact bad ⟨n, (sub_eq_zero.mp h).symm⟩
      have hs : ∀ t ∈ Set.Ici 0 \ D, t + 1 ∈ Set.Ici 0 \ D := by
        rintro t ⟨ht, hne⟩
        change 0 ≤ t at ht
        refine ⟨add_nonneg ht zero_le_one, ?_⟩
        rintro ⟨n, _, hn⟩
        change x - n = t + 1 at hn
        apply hne
        refine ⟨n+1, ?_, ?_⟩
        · apply Nat.cast_le (α := ℝ) |>.mp
          rw [Nat.cast_add, Nat.cast_one]
          linarith
        · simp only [Nat.cast_add, Nat.cast_one]
          linarith
      exact (hx _ (hbase D fin) hz hs).2 ⟨0, Nat.zero_le _, by simp⟩
    · rintro ⟨n,rfl⟩
      exact nat_mem n
  refine ⟨recognize, ?_, ?_⟩
  · intro h
    obtain ⟨b,hb⟩ := htail _ h
    obtain ⟨n,hn⟩ := exists_nat_gt b
    have hh := (hb n (n+1/2) hn (by linarith)).mp (nat_mem n)
    obtain ⟨m,hm⟩ := (recognize _).mp hh
    have hlt : n < m := (Nat.cast_lt (α := ℝ)).mp (by linarith)
    have hle : ((n+1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr hlt
    rw [Nat.cast_add, Nat.cast_one] at hle
    linarith
  · let f : ℕ → ↥(Next B) := fun n => ⟨n, nat_mem n⟩
    have hmono : StrictMono f := fun _ _ h => (Nat.cast_lt (α := ℝ)).mpr h
    have hon : Function.Surjective f := by
      intro t
      obtain ⟨n, hn⟩ := (recognize t).mp t.property
      exact ⟨n, Subtype.ext hn⟩
    obtain ⟨g,hg⟩ := hon.hasRightInverse
    exact ⟨StrictMono.orderIsoOfRightInverse f hmono g hg⟩
