import OMAStatements.S_mo_249090
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_249090.main := by
  intro X _ _ f g hf hg h0 h
  have hc : Continuous (fun z => f z / g z) := hf.div hg h0
  have hs : ∀ z, f z / g z = 1 ∨ f z / g z = -1 := by
    intro z
    have : (f z / g z)^2 = 1 := by
      rw [div_pow, h z, div_self (pow_ne_zero 2 (h0 z))]
    exact sq_eq_one_iff.mp this
  have key : (∀ z, f z / g z = 1) ∨ (∀ z, f z / g z = -1) := by
    have hcl : IsClopen {z | f z / g z = 1} := by
      refine ⟨isClosed_eq hc continuous_const, ?_⟩
      have : {z | f z / g z = 1} = {z | f z / g z = -1}ᶜ := by
        ext z
        constructor
        · intro h1 h2
          have : (1:ℂ) = -1 := h1.symm.trans h2
          norm_num at this
        · intro h1
          exact (hs z).resolve_right h1
      rw [this]
      exact (isClosed_eq hc continuous_const).isOpen_compl
    rcases isClopen_iff.mp hcl with he | hu
    · right
      intro z
      refine (hs z).resolve_left (fun h1 => ?_)
      have : z ∈ {z | f z / g z = 1} := h1
      rw [he] at this
      exact this
    · left
      intro z
      have : z ∈ {z | f z / g z = 1} := by rw [hu]; trivial
      exact this
  rcases key with k | k
  · left
    intro z
    have := (div_eq_iff (h0 z)).mp (k z)
    simpa using this
  · right
    intro z
    have := (div_eq_iff (h0 z)).mp (k z)
    simpa using this
