import OMAStatements.S_mo_290333
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_290333.main := by
  intro k _ mulL actL d aug HomL
  refine ⟨fun x => rfl, ?_, fun x => rfl, ?_, fun v => ⟨(v, 0), rfl⟩, ?_, ?_⟩
  · intro x
    constructor
    · intro h
      refine ⟨(x.2, 0), ?_⟩
      have h1 : x.1 = 0 := congrArg Prod.snd h
      exact Prod.ext h1.symm rfl
    · rintro ⟨y, rfl⟩
      rfl
  · intro x
    constructor
    · intro h
      refine ⟨(x.2, 0), ?_⟩
      exact Prod.ext h.symm rfl
    · rintro ⟨y, rfl⟩
      rfl
  · intro f x
    have hx : d x = mulL (0, 1) (x.1, 0) := by
      simp only [d, mulL]
      ext <;> simp
    rw [hx, f.2.2]
    simp [actL]
  · intro phi
    constructor
    · intro p q h
      ext n
      have h1 := congrArg (fun F => (F n).1 (1, 0)) h
      simpa [phi] using h1
    · intro hs
      obtain ⟨p, hp⟩ := hs (fun _ => ⟨fun x => x.1, fun x y => rfl, fun r x => rfl⟩)
      have h1 := congrArg (fun F => (F (p.natDegree + 1)).1 (1, 0)) hp
      simp only [phi, one_mul] at h1
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)] at h1
      exact zero_ne_one h1
