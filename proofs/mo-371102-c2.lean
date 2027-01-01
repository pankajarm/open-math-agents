import OMAStatements.S_mo_371102_c2
import Mathlib.Init

open OMA.S_mo_371102_c2

private theorem criterion (s : Stream) :
    conjugateId (toggle s) ↔ ∀ n, s n = false := by
  constructor
  · rintro ⟨h, g, _, _, left, _, comm⟩ n
    let z : Stream := fun _ => false
    have e : toggle s z = z := by
      calc
        toggle s z = g (h (toggle s z)) := (left _).symm
        _ = g (h z) := congrArg g (comm z)
        _ = z := left z
    have hn := congrFun e n
    cases hs : s n
    · rfl
    · simp [toggle, z, hs] at hn
  · intro h
    have cid : continuousBits id := fun _ k => ⟨k, fun _ a => a⟩
    refine ⟨id, id, cid, cid, fun _ => rfl, fun _ => rfl, ?_⟩
    intro x
    change toggle s x = x
    funext i
    simp [toggle, h]

theorem OMA.solution : type_of% @OMA.S_mo_371102_c2.main := by
  constructor
  · intro s
    refine ⟨?_, ?_, criterion s⟩
    · intro x
      funext i
      cases hs : s i <;> simp [toggle, hs]
    · intro k x y h i hi
      simp only [toggle, h i hi]
  · intro k
    let s : Stream := fun _ => false
    let t : Stream := fun i => decide (i = k)
    refine ⟨s, t, ?_, (criterion s).2 (fun _ => rfl), ?_⟩
    · intro i hi
      simp [s, t, Nat.ne_of_lt hi]
    · intro h
      have bad := (criterion t).1 h k
      simp [t] at bad
