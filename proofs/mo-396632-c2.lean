import OMAStatements.S_mo_396632_c2
open OMA.S_mo_396632_c2

theorem OMA.solution : type_of% @OMA.S_mo_396632_c2.main := by
  intro K _ n
  have classify (u v : ℤ →₀ K) (hu : forms n u) (hv : forms n v) :
      equivalent n u v ↔ ∀ j : ℤ, j ≤ 0 → (j : K) = 0 → u j = v j := by
    constructor
    · rintro ⟨f,_,h⟩ j hj hz
      exact sub_eq_zero.mp ((h j hj).trans (by rw [hz, zero_mul]))
    intro h
    let f : ℤ →₀ K := Finsupp.onFinset (u.support ∪ v.support)
      (fun j => (u j - v j) / (j : K)) (by
        intro j hj
        by_contra hn
        simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hn
        exact hj (by rw [hn.1, hn.2, sub_self, zero_div]))
    refine ⟨f, ?_, ?_⟩
    · intro h0 j
      simp [f,hu h0,hv h0]
    intro j hj
    rw [show f j = (u j - v j) / (j : K) from Finsupp.onFinset_apply]
    by_cases hz : (j : K) = 0
    · rw [h j hj hz, sub_self, hz, zero_mul]
    exact (mul_div_cancel₀ _ hz).symm
  refine ⟨?_,classify,?_⟩
  · intro f hf
    constructor
    · intro hc j hj hn
      exact (mul_eq_zero.mp (hc.2 j hj.le)).resolve_left hn
    intro h
    refine ⟨hf, fun j hj => ?_⟩
    by_cases hz : (j : K) = 0
    · rw [hz, zero_mul]
    have hl : j < 0 := lt_of_le_of_ne hj (fun e => hz (by rw [e, Int.cast_zero]))
    rw [h j hl hz, mul_zero]
  intro hc
  constructor
  · intro f hf j hj
    exact (mul_eq_zero.mp (hf.2 j hj.le)).resolve_left (Int.cast_ne_zero.mpr hj.ne)
  intro u hu
  have allowed (r : K) (hr : n = 0 → r = 0) : forms n (Finsupp.single 0 r : ℤ →₀ K) :=
    fun h => by simp [hr h]
  have hr : n = 0 → u 0 = 0 := fun h => by simp [hu h]
  refine ⟨u 0, ⟨hr,(classify _ _ hu (allowed _ hr)).mpr ?_⟩, ?_⟩
  · intro j _ hz
    rw [Int.cast_eq_zero.mp hz, Finsupp.single_eq_same]
  rintro r ⟨h0,he⟩
  simpa using ((classify _ _ hu (allowed _ h0)).mp he 0 le_rfl Int.cast_zero).symm
