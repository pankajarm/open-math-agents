import OMAStatements.S_arxiv_2109_09215_c2
import Mathlib.Init

open OMA.S_arxiv_2109_09215_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09215_c2.main := by
  intro D I le d keep s b cyc
  constructor
  · rintro ⟨t, a, frame, gates, bottom⟩
    refine ⟨t, a, frame, ?_, ?_, ?_⟩
    · intro i j h w hi hj
      exact gates (some i) (some j) (fun e => h (Option.some.inj e)) w hi hj none
    · intro i w h hi
      exact gates none (some i) (by simp) w h hi (some (s i))
    · cases keep with
      | false =>
        simp only [Bool.false_eq_true, if_false] at bottom
        exact ⟨fun h => (bottom none (some b) (by simp) h).elim, fun h => by cases h⟩
      | true =>
        simp only [if_true] at bottom
        obtain ⟨m, hm⟩ := bottom
        exact ⟨fun _ => rfl, fun _ => ⟨m, hm none (some b) (by simp)⟩⟩
  · rintro ⟨t, a, frame, pair, follow, test⟩
    have expand (w : D) (i : I) (h : le w (a none)) (hi : le w (a (some i))) :
        ∀ z, le w (a z) := by
      intro z
      cases z with
      | none => exact h
      | some j =>
        exact cyc (fun k => le w (a (some k))) (fun k => follow k w h) i hi j
    have gates (u v : Option I) (ne : u ≠ v) (w : D)
        (hu : le w (a u)) (hv : le w (a v)) : ∀ z, le w (a z) := by
      cases u with
      | none =>
        cases v with
        | none => exact (ne rfl).elim
        | some j => exact expand w j hu hv
      | some i =>
        cases v with
        | none => exact expand w i hv hu
        | some j =>
          exact expand w i (pair i j (fun e => ne (congrArg some e)) w hu hv) hu
    have compare (u v : Option I) (ne : u ≠ v) (w : D) :
        le w (a none) ∧ le w (a (some b)) ↔ le w (a u) ∧ le w (a v) := by
      constructor
      · rintro ⟨h, hb⟩
        exact ⟨expand w b h hb u, expand w b h hb v⟩
      · rintro ⟨hu, hv⟩
        exact ⟨gates u v ne w hu hv none, gates u v ne w hu hv (some b)⟩
    refine ⟨t, a, frame, gates, ?_⟩
    cases keep with
    | true =>
      simp only [if_true]
      obtain ⟨m, hm⟩ := test.mpr rfl
      exact ⟨m, fun u v ne w => (hm w).trans (compare u v ne w)⟩
    | false =>
      simp only [Bool.false_eq_true, if_false]
      rintro u v ne ⟨m, hm⟩
      have bad := test.mp ⟨m, fun w => (hm w).trans (compare u v ne w).symm⟩
      cases bad
