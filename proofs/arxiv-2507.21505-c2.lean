import OMAStatements.S_arxiv_2507_21505_c2

open OMA.S_arxiv_2507_21505_c2

private lemma short (n : Nat) (u v : K) (h : size u + size v ≤ n)
    (hc : ∃ w : K, mul w u = mul v w) :
    ∃ w : K, size w ≤ cl n ∧ mul w u = mul v w := by
  obtain ⟨⟨a,b⟩,hw⟩ := hc
  rcases u with ⟨c,d⟩
  rcases v with ⟨e,f⟩
  simp only [mul, Prod.mk.injEq] at hw
  have hdf : d = f := by omega
  subst f
  simp only [size] at h
  by_cases hd : d % 2 = 0
  · by_cases hce : c = e
    · subst e
      exact ⟨(0,0), by simp [size], by simp [mul]⟩
    · refine ⟨(0,1), ?_, ?_⟩
      · simp only [size, cl]
        split <;> omega
      · simp only [mul, Prod.mk.injEq]
        split at hw <;> omega
  · by_cases hb : b % 2 = 0
    · rw [if_pos hb, if_neg hd] at hw
      refine ⟨(a,0), ?_, ?_⟩
      · simp only [size, cl]
        split <;> omega
      · simp [mul, hd]
        omega
    · rw [if_neg hb, if_neg hd] at hw
      refine ⟨(a-c,0), ?_, ?_⟩
      · simp only [size, cl]
        split <;> omega
      · simp [mul, hd]
        omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_21505_c2.main := by
  intro n
  refine ⟨by unfold cl; split <;> omega, ?_⟩
  intro t
  constructor
  · intro ht u v h hc
    obtain ⟨w, hw, he⟩ := short n u v h hc
    exact ⟨w, Nat.le_trans hw ht, he⟩
  intro h
  unfold cl
  split
  · omega
  · obtain ⟨⟨a,b⟩,hab,he⟩ := h (1,0) (-1,0) (by simp [size]; omega)
      ⟨(0,1), by decide⟩
    simp only [mul, Prod.mk.injEq, size] at hab he
    have ht : 1 ≤ t := by split at he <;> omega
    let k : Int := ↑(n / 2 - 1 : Nat)
    obtain ⟨⟨x,y⟩,hxy,hc⟩ := h (0,1) (2*k,1) (by simp only [size]; omega)
      ⟨(k,0), by simp [mul]; omega⟩
    simp [size, mul] at hxy hc
    omega
