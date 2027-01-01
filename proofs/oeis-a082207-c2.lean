import OMAStatements.S_oeis_a082207_c2
import Mathlib.Init

open OMA.S_oeis_a082207_c2

private theorem mulRight (w : List Nat) (d : Nat) :
    prodD (w ++ [d]) = prodD w * d := by
  induction w with
  | nil => simp [prodD]
  | cons x w ih => simp [prodD,ih,Nat.mul_assoc]

private theorem classify (n : Nat) (w : List Nat) (hl : w.length ≤ n) (h : word w) :
    (prodD w = 7 → ∃ b, w = pad b [7]) ∧
    (prodD w = 343 → ∃ a b, w = pattern a b) := by
  induction n generalizing w with
  | zero =>
    have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [he,prodD]
  | succ n ih =>
    cases w with
    | nil => simp [prodD]
    | cons d t =>
      have hd := h.2 d (by simp)
      rcases List.eq_nil_or_concat t with rfl | ⟨s,e,he⟩
      · simp [prodD]
        constructor
        · intro h7
          subst d
          exact ⟨0,rfl⟩
        · intro h7
          omega
      rw [List.concat_eq_append] at he
      subst t
      have hr := h.1
      simp [List.reverse_append] at hr
      obtain ⟨heq,hs⟩ := hr
      subst e
      have hs' : s.reverse = s := hs.1
      have hw : word s :=
        ⟨hs',fun x hx => h.2 x (by simp [hx])⟩
      obtain ⟨short,long⟩ := ih s (by simp at hl; omega) hw
      simp only [prodD,mulRight]
      constructor
      · intro hx
        have factors : ∀ i : Fin 10, i.val ∣ 7 → i.val = 1 ∨ i.val = 7 := by decide
        have hdiv : d ∣ 7 := ⟨prodD s*d,hx.symm⟩
        have he : d = 1 ∨ d = 7 := factors ⟨d,hd.2⟩ hdiv
        rcases he with rfl|rfl
        · obtain ⟨b,rfl⟩ := short (by omega)
          exact ⟨b+1,rfl⟩
        · omega
      · intro hx
        have factors : ∀ i : Fin 10, i.val ∣ 343 → i.val = 1 ∨ i.val = 7 := by decide
        have hdiv : d ∣ 343 := ⟨prodD s*d,hx.symm⟩
        have he : d = 1 ∨ d = 7 := factors ⟨d,hd.2⟩ hdiv
        rcases he with rfl|rfl
        · obtain ⟨a,b,rfl⟩ := long (by omega)
          exact ⟨a+1,b,rfl⟩
        · obtain ⟨b,rfl⟩ := short (by omega)
          exact ⟨0,b,rfl⟩

private theorem wrapWord (d : Nat) (w : List Nat) (hd : 0 < d ∧ d < 10)
    (hw : word w) : word (wrap d w) := by
  refine ⟨by simp [wrap,hw.1],?_⟩
  intro x hx
  simp [wrap] at hx
  rcases hx with rfl|h|rfl
  · exact hd
  · exact hw.2 x h
  · exact hd

private theorem padSpec (n : Nat) (w : List Nat) (hw : word w) :
    word (pad n w) ∧ prodD (pad n w) = prodD w ∧
      (pad n w).length = w.length + 2*n := by
  induction n with
  | zero => simpa [pad] using hw
  | succ n ih =>
    refine ⟨wrapWord 1 _ (by decide) ih.1,?_,?_⟩
    · simp [pad,wrap,prodD,mulRight,ih.2.1]
    · simp [pad,wrap,ih.2.2]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a082207_c2.main := by
  refine ⟨fun w h => (classify _ w (Nat.le_refl _) h).2,?_⟩
  intro a b
  obtain ⟨hw,hp,hl⟩ := padSpec b [7] (by simp [word])
  obtain ⟨hw',hp',hl'⟩ := padSpec a _ (wrapWord 7 _ (by decide) hw)
  refine ⟨hw',?_,?_⟩
  · unfold pattern
    rw [hp']
    simp [wrap,mulRight,hp,prodD]
  · unfold pattern
    rw [hl']
    simp [wrap,hl]
    omega
