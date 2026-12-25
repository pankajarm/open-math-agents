import OMAStatements.S_arxiv_2607_05592
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_05592.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    exact congrArg Prod.snd h
  · rintro ⟨a, b⟩
    constructor
    · intro h
      have h' : a + b = 0 := h
      refine ⟨b, ?_⟩
      change ((-b, b) : ℤ × ℤ) = (a, b)
      rw [show -b = a by omega]
    · rintro ⟨n, h⟩
      have h' : ((-n, n) : ℤ × ℤ) = (a, b) := h
      rw [Prod.mk.injEq] at h'
      change a + b = 0
      omega
  · intro n
    refine ⟨(n, 0), ?_⟩
    change n + 0 = n
    omega
