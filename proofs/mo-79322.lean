import OMAStatements.S_mo_79322
import Mathlib

theorem OMA.mo79322_mem_pd (n : ℕ) (hn : 0 < n) (d : ℕ) :
    d ∈ OMA.S_mo_79322.pairedDivisors n ↔ d ∣ n := by
  unfold OMA.S_mo_79322.pairedDivisors
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro (⟨_, h⟩ | ⟨e, ⟨_, he⟩, rfl⟩)
    · exact h
    · exact Nat.div_dvd_of_dvd he
  · intro hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    by_cases hs : d ≤ n.sqrt
    · exact Or.inl ⟨⟨hd0, hs⟩, hd⟩
    · right
      obtain ⟨e, rfl⟩ := hd
      have he0 : 0 < e := Nat.pos_of_mul_pos_left hn
      refine ⟨e, ⟨⟨he0, ?_⟩, Dvd.intro_left d rfl⟩, Nat.mul_div_cancel _ he0⟩
      by_contra hc
      rw [not_le] at hs hc
      have h1 := Nat.lt_succ_sqrt (d * e)
      have : (d * e).sqrt.succ * (d * e).sqrt.succ ≤ d * e :=
        Nat.mul_le_mul hs hc
      omega

theorem OMA.solution : type_of% @OMA.S_mo_79322.main := by
  intro n m hn
  refine ⟨OMA.mo79322_mem_pd n hn, ?_, ?_⟩
  · intro h
    have hm := Finset.max'_mem _ h
    rw [Finset.mem_filter, OMA.mo79322_mem_pd n hn] at hm
    refine ⟨hm, ?_⟩
    rintro d ⟨hd, hdm⟩
    apply Finset.le_max'
    rw [Finset.mem_filter, OMA.mo79322_mem_pd n hn]
    exact ⟨hd, hdm⟩
  · intro h
    have hm := Finset.min'_mem _ h
    rw [Finset.mem_filter, OMA.mo79322_mem_pd n hn] at hm
    refine ⟨hm, ?_⟩
    rintro d ⟨hd, hdm⟩
    apply Finset.min'_le
    rw [Finset.mem_filter, OMA.mo79322_mem_pd n hn]
    exact ⟨hd, hdm⟩

