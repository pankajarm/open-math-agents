import OMAStatements.S_mo_409654_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_409654_c2

private theorem cover {K : Type} [Field K] (a b c d : K) (h : a*d - b*c = 1)
    (hc : c ≠ 0) : ∃ w : List (Bool × K), frame 1 w = (a,b,c,d) := by
  let k := (a-1)/c
  let j := (d-1)/c
  have hk : k*c = a-1 := div_mul_cancel₀ _ hc
  have hj : c*j = d-1 := mul_div_cancel₀ _ hc
  refine ⟨[(true,k), (false,c), (true,j)], ?_⟩
  have hb : j+k*d = b := by
    apply mul_right_cancel₀ hc
    calc
      (j+k*d)*c = c*j + k*c*d := by ring
      _ = a*d - 1 := by rw [hj, hk]; ring
      _ = b*c := by rw [← h]; ring
  have ha : 1 + k*c = a := by rw [hk]; ring
  have hd : 1 + c*j = d := by rw [hj]; ring
  simp [frame, ha, hd, hb]

private theorem reach {K : Type} [Field K] (m : K × K × K × K)
    (h : area m = 1) : ∃ w : List (Bool × K), frame 1 w = m := by
  obtain ⟨a,b,c,d⟩ := m
  change a*d - b*c = 1 at h
  by_cases hc : c = 0
  · subst c
    have ha : a ≠ 0 := by intro hx; simp [hx] at h
    have he : a*(d+b) - b*a = 1 := by
      calc
        _ = a*d - b*0 := by ring
        _ = 1 := h
    obtain ⟨w, hw⟩ := cover a b a (d+b) he ha
    exact ⟨(false,-1) :: w, by simp [frame, hw]⟩
  · exact cover a b c d h hc

private theorem frameFacts {K : Type} [Field K] (w : List (Bool × K)) :
    frame 0 w = (1,0,0,1) ∧ ∀ t, area (frame t w) = 1 := by
  induction w with
  | nil => simp [frame, area]
  | cons p w ih =>
    obtain ⟨s,k⟩ := p
    constructor
    · cases s <;> simp [frame, ih.1]
    · intro t
      apply Eq.trans _ (ih.2 t)
      cases s <;> simp only [area, frame] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_409654_c2.main := by
  intro K I _ A h
  have hw := fun i => reach (A i) (h i)
  let w := fun i => Classical.choose (hw i)
  exact ⟨w, fun i => ⟨(frameFacts (w i)).1, Classical.choose_spec (hw i),
    (frameFacts (w i)).2⟩⟩
