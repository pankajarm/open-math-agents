import OMAStatements.S_mo_370876
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370876.main := by
  intro p hp k _ _
  have hp' : p.Prime := hp.out
  have hp0 : p ≠ 0 := hp'.ne_zero
  have hp2 : 2 ≤ p := hp'.two_le
  refine ⟨?_, ?_⟩
  · intro c d h
    have hm : (fun x : k × k => x + (1, c)) ∈ OMA.S_mo_370876.translations (k := k) p c := by
      refine ⟨(1, c), ?_, fun x => rfl⟩
      simp [OMA.S_mo_370876.graph]
    rw [h] at hm
    obtain ⟨v, hv, hf⟩ := hm
    have h0 := hf 0
    simp only [zero_add] at h0
    subst h0
    simpa [OMA.S_mo_370876.graph] using hv
  · intro c
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨{ carrier := OMA.S_mo_370876.graph p c
                zero_mem' := ?_
                add_mem' := ?_
                neg_mem' := ?_ }, rfl⟩
      · intro a b ha hb
        simp only [OMA.S_mo_370876.graph, Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add] at ha hb ⊢
        rw [ha, hb, add_pow_char]
        ring
      · simp [OMA.S_mo_370876.graph, zero_pow hp0]
      · intro a ha
        simp only [OMA.S_mo_370876.graph, Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg] at ha ⊢
        have : (-a.1) ^ p = -(a.1 ^ p) := by
          apply eq_neg_of_add_eq_zero_left
          rw [← add_pow_char, neg_add_cancel, zero_pow hp0]
        rw [ha, this]
        ring
    · constructor
      · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
        simp only at h
        apply Subtype.ext
        refine Prod.ext h ?_
        simp only [OMA.S_mo_370876.graph, Set.mem_setOf_eq] at ha hb
        rw [ha, hb, h]
      · intro x
        exact ⟨⟨(x, c * x ^ p), rfl⟩, rfl⟩
    · intro R _ ι t ht hinj a b
      have htp : t ^ p = 0 := pow_eq_zero_of_le hp2 ht
      rw [mul_pow, htp, zero_mul, mul_zero]
      constructor
      · intro h
        apply hinj
        simpa using h
      · rintro rfl
        simp
