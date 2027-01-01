import OMAStatements.S_oeis_a135255_c2
import Mathlib.Init

open OMA.S_oeis_a135255_c2

private theorem finalDigit (w : List Nat) (hw : digits w) :
    ∃ u d, w = u ++ [d] ∧ (d = 1 ∨ d = 2) ∧ decimal w = 10*decimal u+d := by
  cases h : w.reverse with
  | nil =>
    have := congrArg List.reverse h
    simp at this
    exact False.elim (hw.1 this)
  | cons d xs =>
    have he : w = xs.reverse ++ [d] := by
      simpa using congrArg List.reverse h
    refine ⟨xs.reverse,d,he,hw.2 d (by rw [he]; simp),?_⟩
    rw [he]
    simp [decimal,List.foldl_append]

private theorem lastTwo (w : List Nat) (hw : lyndon w) (hne : w ≠ [1]) :
    decimal w % 10 = 2 := by
  obtain ⟨u,d,he,hd,hv⟩ := finalDigit w hw.1
  rcases hd with h | h
  · subst d
    have hu : u ≠ [] := by
      rintro rfl
      exact hne he
    have hl := hw.2 u [1] hu (by simp) he
    cases w with
    | nil => exact False.elim (hw.1.1 rfl)
    | cons x xs =>
      have hx := hw.1.2 x (by simp)
      cases hl with
      | rel ht => omega
      | cons ht => cases ht
  · omega

private theorem tens (u : List Nat) (d : Nat) (h : digits (u ++ [d])) (hne : u ≠ []) :
    decimal u % 10 = 1 ∨ decimal u % 10 = 2 := by
  have hd : digits u := ⟨hne,fun x hx => h.2 x (List.mem_append.mpr (Or.inl hx))⟩
  obtain ⟨v,r,_,hr,he⟩ := finalDigit u hd
  omega

private theorem ending (w : List Nat) (h : lyndon w) (hl : 2 ≤ w.length) :
    decimal w % 100 = 12 ∨ decimal w % 100 = 22 := by
  have he := lastTwo w h (by rintro rfl; simp at hl)
  obtain ⟨u,d,rfl,hd,hv⟩ := finalDigit w h.1
  have := tens u d h.1 (by rintro rfl; simp at hl)
  omega

private theorem residue (ws : List (List Nat)) (h : ∀ w ∈ ws, lyndon w ∧ 2 ≤ w.length) :
    1 ≤ total ws ∧ total ws % 100 = (1+12*ws.length+10*count22 ws)%100 := by
  induction ws with
  | nil => decide
  | cons w ws ih =>
    obtain ⟨h₁,h₂⟩ := h w (by simp)
    have ht := ending w h₁ h₂
    have h' := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rw [total,List.length_cons,count22]
    split <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a135255_c2.main := by
  intro ws h v hv he
  change decimal v = 2 + total ws at he
  have hr := residue ws h
  obtain ⟨u,d,rfl,hd,hv'⟩ := finalDigit v hv
  have hu : u ≠ [] := by
    intro e
    subst u
    rw [show decimal [] = 0 by rfl] at hv'
    omega
  have hh := tens u d hv hu
  have hodd : total ws % 2 = 1 := by omega
  have hd1 : d = 1 := by omega
  have hs : (3+12*ws.length+10*count22 ws)%100 = decimal (u ++ [d])%100 := by omega
  constructor
  · omega
  · rw [hs]
    omega
