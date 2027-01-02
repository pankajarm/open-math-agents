import OMAStatements.S_mo_417966_c2
open OMA.S_mo_417966_c2

namespace Laurent417966

private lemma atZero {m : ℤ} {f : Coeff} (h : Forms m f) {i : ℤ}
    (hi : ¬(0 ≤ i ∧ i ≤ m)) : f i = 0 := by
  by_contra hne
  exact hi (h i hne)

private lemma support {f : Coeff} {b : ℤ} (hf : ∀ i, f i ≠ 0 → -b ≤ i ∧ i ≤ b)
    {g : Coeff} (d : ℤ) (hd : -1 ≤ d ∧ d ≤ 1) (h : ∀ i, f (i+d) = 0 → g i = 0) :
    Laurent g := by
  refine ⟨b+1, fun i hi => ?_⟩
  have := hf (i+d) (fun hz => hi (h i hz))
  omega

end Laurent417966
open Laurent417966

theorem OMA.solution : type_of% @OMA.S_mo_417966_c2.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f
    constructor
    · rintro ⟨⟨_, a⟩, _, b⟩ i hi
      exact ⟨le_of_not_gt (fun h => hi (a i h)), le_of_not_gt (fun h => hi (b i h))⟩
    · intro h
      have l : Laurent f := by
        refine ⟨n, fun i hi => ?_⟩
        have := h i hi
        omega
      exact ⟨⟨l, fun _ hi => atZero h (by omega)⟩, l, fun _ hi => atZero h (by omega)⟩
  · intro f h
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      by_cases he : i = -1
      · simp [he, E] at hi
      have := h (i+1) (fun hz => hi (by simp [E, hz]))
      omega
    · intro i hi
      by_cases he : i = n+1
      · simp [he, F] at hi
      have := h (i-1) (fun hz => hi (by simp [F, hz]))
      omega
    · intro i hi
      exact h i (fun hz => hi (by simp [H, hz]))
  · rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    constructor
    · rintro ⟨u,v,⟨_,hu⟩,⟨_,hv⟩,h⟩
      funext i
      unfold res
      split
      · have e := h (-1-i)
        rw [hu _ (by omega), hv _ (by omega), sub_self] at e
        exact sub_eq_zero.mp e
      · rfl
    · intro eq
      let d : Coeff := fun j => f j - g j
      have h : ∀ j, d j ≠ 0 → -max a b ≤ j ∧ j ≤ max a b := by
        intro j hj
        try dsimp only
        by_cases hz : f j = 0
        · have := hb j (fun h => hj (by simp [d,hz,h]))
          omega
        · have := ha j hz
          omega
      refine ⟨fun j => if 0 ≤ j then d j else 0, fun j => if 0 ≤ j then 0 else -d j,
        ⟨support h 0 (by omega) (by intro j hj; simp at hj; simp [hj]),
         fun j hj => if_neg (by omega)⟩,
        ⟨support h 0 (by omega) (by intro j hj; simp at hj; simp [hj]), ?_⟩, ?_⟩
      · intro j hj
        try dsimp only
        split
        · rfl
        · have e := congrFun eq (-1-j)
          have hw : 0 ≤ -1-j ∧ -1-j ≤ -n-2 := by omega
          simp only [res, if_pos hw, sub_sub_cancel] at e
          simp [d,e]
      · intro j
        dsimp
        split <;> simp [d]
  · intro c
    constructor
    · rintro ⟨f, _, rfl⟩ i hi
      by_contra hn
      exact hi (if_neg hn)
    · intro h
      refine ⟨fun j => c (-1-j), ⟨-n, ?_⟩, ?_⟩
      · intro j hj
        try dsimp only
        have := h (-1-j) hj
        omega
      · funext i
        unfold res
        split
        · simp only [sub_sub_cancel]
        · exact (atZero h (by assumption)).symm
  · rintro f ⟨b,h⟩
    refine ⟨support h 1 (by omega) (by intro i hi; simp [E, hi]),
      support h (-1) (by omega) (by intro i hi; simp [F, sub_eq_add_neg, hi]),
      support h 0 (by omega) (by intro i hi; simp at hi; simp [H, hi]), ?_⟩
    intro i hi hi'
    have e : -1-i+1 = -1-(i-1) := by omega
    have d : -1-i-1 = -1-(i+1) := by omega
    have hw : 0 ≤ i ∧ i ≤ -n-2 := ⟨hi,hi'⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [res, if_pos hw, E, e]
      by_cases he : i = 0
      · subst i
        push_cast
        ring
      · rw [if_pos (show 0 ≤ i-1 ∧ i-1 ≤ -n-2 by omega)]
        push_cast
        ring
    · simp only [res, if_pos hw, F, d]
      by_cases he : i = -n-2
      · subst i
        push_cast
        ring
      · rw [if_pos (show 0 ≤ i+1 ∧ i+1 ≤ -n-2 by omega)]
        push_cast
        ring
    · simp only [res, if_pos hw, H]
      push_cast
      ring
