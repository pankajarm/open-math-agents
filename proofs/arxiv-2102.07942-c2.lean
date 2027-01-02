import OMAStatements.S_arxiv_2102_07942_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_2102_07942_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_07942_c2.main := by
  intro S a conn edge comm
  have up : ∀ i, topWt S i → a i = 0 := by
    intro i h
    by_contra b
    have e := h.2 _ ((edge i).mp b).2
    omega
  have down : ∀ i, bottomWt S i → a (i-2) = 0 := by
    intro i h
    by_contra b
    have e := h.2 _ ((edge (i-2)).mp b).1
    omega
  have ker : ∀ u v, spin S u v → (cycle a u v ↔
      ∀ i, (u i ≠ 0 → topWt S i) ∧ (v i ≠ 0 → bottomWt S i)) := by
    rintro u v ⟨l,h,m⟩
    constructor
    · intro c i
      constructor
      · intro nz
        have s := (m i (Or.inl nz)).1
        refine ⟨s, ?_⟩
        intro j sj
        by_contra! e
        have ne := (edge i).mpr ⟨s,(conn i j s sj e).1⟩
        apply mul_ne_zero ne nz
        simpa using (c (i+2)).2
      · intro nz
        have s := (m i (Or.inr nz)).1
        refine ⟨s, ?_⟩
        intro j sj
        by_contra! e
        have ne := (edge (i-2)).mpr ⟨(conn j i sj s e).2, by simpa using s⟩
        apply mul_ne_zero ne nz
        simpa using (c (i-2)).1
    · intro top i
      constructor
      · by_cases h : v (i+2) = 0
        · simp [h]
        · have b : a i = 0 := by simpa using down _ ((top _).2 h)
          simp [b]
      · by_cases h : u (i-2) = 0
        · simp [h]
        · rw [up _ ((top _).1 h), zero_mul]
  have ht : ∀ i, topWt S i → i ≤ 0 := by
    intro i hi
    have e := comm i hi.1
    rw [up _ hi] at e
    have r : (i : ℝ) ≤ 0 := by nlinarith [sq_nonneg (a (i-2))]
    exact_mod_cast r
  have hb : ∀ i, bottomWt S i → 0 ≤ i := by
    intro i hi
    have e := comm i hi.1
    rw [down _ hi] at e
    have r : 0 ≤ (i : ℝ) := by nlinarith [sq_nonneg (a i)]
    exact_mod_cast r
  refine ⟨ker,?_,ht,hb,?_⟩
  · constructor
    · rintro ⟨u,v,m,c,d⟩
      have k := (ker _ _ m).mp c
      by_contra e
      apply d
      refine ⟨fun _ => 0, fun _ => 0, ⟨0,0,by simp⟩,?_⟩
      intro i
      have hu : u i = 0 := by
        by_contra n
        exact e ⟨i,Or.inl ((k i).1 n)⟩
      have hv : v i = 0 := by
        by_contra n
        exact e ⟨i,Or.inr ((k i).2 n)⟩
      simp [hu,hv]
    · rintro ⟨i,h⟩
      let d := fun j : ℤ => if j = i then (1 : ℝ) else 0
      have supp : ∀ j, d j ≠ 0 → j = i := by
        intro j n
        by_contra a
        simp [d,a] at n
      rcases h with h | h
      · have m : spin S d (fun _ => 0) := by
          refine ⟨i,i,?_⟩
          intro j a
          have f := supp j (a.resolve_right (fun b => b rfl))
          subst j
          exact ⟨h.1,le_rfl,le_rfl⟩
        refine ⟨_,_,m,(ker _ _ m).mpr ?_,?_⟩
        · intro j
          exact ⟨fun n => (supp j n).symm ▸ h, fun n => False.elim (n rfl)⟩
        · rintro ⟨f,g,_,e⟩
          have p := (e i).1
          simp [d,up _ h] at p
      · have m : spin S (fun _ => 0) d := by
          refine ⟨i,i,?_⟩
          intro j a
          have f := supp j (a.resolve_left (fun b => b rfl))
          subst j
          exact ⟨h.1,le_rfl,le_rfl⟩
        refine ⟨_,_,m,(ker _ _ m).mpr ?_,?_⟩
        · intro j
          exact ⟨fun n => False.elim (n rfl), fun n => (supp j n).symm ▸ h⟩
        · rintro ⟨f,g,_,e⟩
          have p := (e i).2
          simp [d,down _ h] at p
  · intro i j hi hj k
    have e := ht _ hi
    have f := hb _ hj
    constructor
    · intro s
      have p := hi.2 k s
      have q := hj.2 k s
      omega
    · intro h
      have p := hj.2 i hi.1
      have q : k = i := by omega
      exact q.symm ▸ hi.1
