import OMAStatements.S_arxiv_2601_11376_c2

open OMA.S_arxiv_2601_11376_c2

private lemma unitFactors {x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (h : x*y < 2) : x = 1 ∧ y = 1 := by
  have := Nat.le_mul_of_pos_left y hx
  have := Nat.le_mul_of_pos_right x hy
  omega

private lemma powerUnit {d k n v : Nat} (hf : fourthFree n) (hd : 4 ≤ d)
    (hk : 0 < k) (h : n = k^d*v) : k = 1 := by
  apply Classical.byContradiction
  intro hne
  apply hf k (by omega)
  refine ⟨k^(d-4)*v, ?_⟩
  rw [h, ← Nat.mul_assoc, ← Nat.pow_add, show 4+(d-4) = d by omega]

private lemma cubeGap {B C : Nat} (h : 0 < B) (he : 1 + B^3 = C^3) : False := by
  have lt : B < C := by
    apply Classical.byContradiction
    intro hn
    have := Nat.pow_le_pow_left (show C ≤ B by omega) 3
    omega
  have h1 := Nat.pow_le_pow_left (show B+1 ≤ C by omega) 3
  have h2 : (B+1)^3 = B^3 + 3*B^2 + 3*B + 1 := by grind
  omega

private lemma suffice {b c r m : Nat} (hc : 0 < c) (h : c < 2*b)
    (hr : 2 ≤ r) (he : m^3 = c*b*r) : c^2 < m^3 := by
  have h' := Nat.mul_le_mul_right b hr
  rw [he, Nat.pow_two, Nat.mul_assoc, Nat.mul_comm b r]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le h h') hc

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_11376_c2.main := by
  intro a b c d B C u v ha hab he hd hB hC hu hv hb hc h
  have hc2 : 2 < c := by omega
  have hcv : 2 ≤ C*v := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨h1,h2⟩ := unitFactors hC hv (by omega)
    rw [h1,h2,Nat.one_pow,Nat.mul_one] at hc
    omega
  have hprod : 0 < a*u*v := Nat.mul_pos (Nat.mul_pos ha hu) hv
  by_cases h2 : d = 2
  · subst d
    apply suffice (by omega : 0 < c) (by omega : c < 2*b) (r := (a*u*v)^2*a*B*C)
    · have hlow : v ≤ (a*u*v)^2 :=
        Nat.le_trans (Nat.le_mul_of_pos_left v (Nat.mul_pos ha hu))
          (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hprod)
      have hl := Nat.le_trans (Nat.le_trans hlow (Nat.le_mul_of_pos_right _ ha))
        (Nat.le_mul_of_pos_right _ hB)
      rw [Nat.mul_comm C] at hcv
      exact Nat.le_trans hcv (Nat.mul_le_mul_right C hl)
    · rw [hb,hc]
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
  by_cases h3 : d = 3
  · subst d
    apply suffice (by omega : 0 < c) (by omega : c < 2*b) (r := (a*u*v)^2*a)
    · have hl : 2 ≤ a*u*v := by
        apply Classical.byContradiction
        intro hn
        obtain ⟨h1,h2'⟩ := unitFactors (Nat.mul_pos ha hu) hv (by omega)
        obtain ⟨h3',h4⟩ := unitFactors ha hu (by omega)
        rw [h3', hb, hc, h4, h2', Nat.mul_one, Nat.mul_one] at he
        exact cubeGap hB he
      rw [Nat.pow_two]
      exact Nat.le_trans (Nat.le_trans hl (Nat.le_mul_of_pos_right _ hprod))
        (Nat.le_mul_of_pos_right _ ha)
    · rw [hb,hc]
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
  have h4 : 4 ≤ d := by omega
  have hle : c ≤ a*B*u*C*v := by
    rcases h with hd'|hf|hf
    · omega
    · have h1 := powerUnit hf h4 hB hb
      subst B
      rw [Nat.one_pow,Nat.one_mul] at hb
      rw [Nat.mul_one,Nat.mul_assoc (a*u)]
      have ht : 2*b ≤ a*u*(C*v) := by
        rw [Nat.mul_comm 2, hb]
        exact Nat.mul_le_mul (Nat.le_mul_of_pos_left u ha) hcv
      omega
    · have h1 := powerUnit hf h4 hC hc
      subst C
      rw [Nat.one_pow,Nat.one_mul] at hc
      rw [Nat.mul_one,hc]
      exact Nat.le_mul_of_pos_left v (Nat.mul_pos (Nat.mul_pos ha hB) hu)
  exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega : 1 < c) (by decide : 2 < 3))
    (Nat.pow_le_pow_left hle 3)
