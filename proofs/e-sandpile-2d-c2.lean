import OMAStatements.S_e_sandpile_2d_c2
open OMA.S_e_sandpile_2d_c2

private def walk (D : Finset Cell) (x : Cell) : ℕ → Cell → Prop
  | 0, y => x = y ∧ y ∈ D
  | m+1, y => ∃ z ∈ D, walk D x m z ∧ y ∈ D ∧ (z = y ∨ nbr y z)

variable {D : Finset Cell} {x y p : Cell} {m : ℕ}

private theorem dest (a : walk D x m y) : y ∈ D := by
  cases m with
  | zero => exact a.2
  | succ m => obtain ⟨_,_,_,h,_⟩ := a; exact h

private theorem stay (a : x ∈ D) (m : ℕ) : walk D x m x := by
  induction m with
  | zero => exact ⟨rfl,a⟩
  | succ _ ih => exact ⟨x,a,ih,a,.inl rfl⟩

private theorem bisect (a b : ℕ) (r : walk D x (a+b) y) :
    ∃ z ∈ D, walk D x a z ∧ walk D z b y := by
  induction b generalizing y with
  | zero => exact ⟨y,dest r,r,rfl,dest r⟩
  | succ b ih =>
    obtain ⟨v,hv,rv,hy,l⟩ := r
    obtain ⟨z,hz,h₁,h₂⟩ := ih rv
    exact ⟨z,hz,h₁,v,hv,h₂,hy,l⟩

private theorem predict (k : ℕ) (r : walk D x m y) (limit : m ≤ 2^k) :
    square D k x y := by
  induction k generalizing x m y with
  | zero =>
    have : m = 0 ∨ m = 1 := by simp only [Nat.pow_zero] at limit; omega
    rcases this with rfl | rfl
    · obtain ⟨rfl,h⟩ := r; exact ⟨h,h,.inl rfl⟩
    · obtain ⟨z,hz,⟨rfl,_⟩,hy,l⟩ := r; exact ⟨hz,hy,l⟩
  | succ k ih =>
    rw [Nat.pow_succ] at limit
    let b := min m (2^k)
    have h : m = b + (m-b) := by unfold b;omega
    rw [h] at r
    obtain ⟨z,hz,l,r⟩ := bisect _ _ r
    exact ⟨z,hz,ih l (by unfold b;omega),ih r (by unfold b;omega)⟩

private theorem neighborFired {s : List Cell} {h : Board} (h₃ : h x = 3)
    (hne : x ≠ p) (he : enabled h p s x) : ∃ y ∈ s, nbr x y := by
  unfold enabled available at he
  simp only [h₃,if_neg hne] at he
  have : 0 < s.count (east x) ∨ 0 < s.count (west x) ∨
      0 < s.count (north x) ∨ 0 < s.count (south x) := by omega
  rcases this with a | a | a | a
  · exact ⟨_,List.count_pos_iff.mp a,.inl rfl⟩
  · exact ⟨_,List.count_pos_iff.mp a,.inr (.inl rfl)⟩
  · exact ⟨_,List.count_pos_iff.mp a,.inr (.inr (.inl rfl))⟩
  · exact ⟨_,List.count_pos_iff.mp a,.inr (.inr (.inr rfl))⟩

private theorem spread {s : List Cell} {h : Board}
    (hs : terminal h p s) (h₃ : ∀ i, i ∈ D ↔ h i = 3)
    (a : x ∈ s) (k : ℕ) (r : square D k x y) : y ∈ s := by
  induction k generalizing x y with
  | zero =>
    obtain ⟨_,hy,l⟩ := r
    rcases l with e | l
    · exact e ▸ a
    by_contra hn
    apply hs.2 y
    unfold enabled; simp only [available]
    rw [List.count_eq_zero_of_not_mem hn, (h₃ y).mp hy]
    have hpos := List.count_pos_iff.mpr a
    rcases l with rfl | rfl | rfl | rfl <;> omega
  | succ k ih =>
    obtain ⟨z,_,l,r⟩ := r
    exact ih (ih a l) r

theorem OMA.solution : type_of% @OMA.S_e_sandpile_2d_c2.main := by
  intro h p D _ hh hp hp₈ hout
  have invariant (s : List Cell) (hs : legal h p s) :
      s.Nodup ∧ ∀ x ∈ s, walk D p s.length x := by
    induction hs with
    | start => simp
    | @step s x hs he ih =>
      have lim (y : Cell) : s.count y ≤ mark D y := by
        unfold mark
        split
        · exact List.nodup_iff_count_le_one.mp ih.1 y
        · rename_i hn
          have hy : y ∉ s := fun h => hn (dest (ih.2 y h))
          rw [List.count_eq_zero_of_not_mem hy]
      have hlim : 4 * (s.count x + 1) ≤ available h p (mark D) x := by
        apply le_trans he
        simp only [available]
        have h₁ := lim (east x)
        have h₂ := lim (west x)
        have h₃ := lim (north x)
        have h₄ := lim (south x)
        omega
      have hx : x ∈ D := by
        by_contra hn
        have := hout x hn
        omega
      have hmax : available h p (mark D) x < 8 := by
        by_cases hxp : x = p
        · simpa only [hxp] using hp₈
        have h₁ (y) : mark D y ≤ 1 := by unfold mark;split <;> omega
        simp only [available]
        rw [(hh x).mp hx,if_neg hxp]
        have := h₁ (east x)
        have := h₁ (west x)
        have := h₁ (north x)
        have := h₁ (south x)
        omega
      have hx' : x ∉ s := by
        intro ha
        have := List.count_pos_iff.mpr ha
        omega
      refine ⟨List.nodup_cons.mpr ⟨hx',ih.1⟩, ?_⟩
      intro y hy
      rw [List.length_cons]
      rcases List.mem_cons.mp hy with rfl | hy
      · by_cases hxp : y = p
        · subst y; exact stay hp _
        obtain ⟨z,hz,link⟩ := neighborFired ((hh y).mp hx) hxp he
        have r := ih.2 z hz
        exact ⟨z,dest r,r,hx,.inr link⟩
      · have r := ih.2 y hy
        exact ⟨y,dest r,r,dest r,.inl rfl⟩
  have bound (s) (hs : legal h p s) : s.Nodup ∧ s.length ≤ D.card := by
    obtain ⟨nd,hm⟩ := invariant s hs
    refine ⟨nd,?_⟩
    rw [← List.toFinset_card_of_nodup nd]
    exact Finset.card_le_card (fun x hx => dest (hm x (List.mem_toFinset.mp hx)))
  refine ⟨bound,?_,?_⟩
  · have more (k : ℕ) (s : List Cell) (hs : legal h p s) (hk : D.card < s.length+k) :
        ∃ t, terminal h p t := by
      induction k generalizing s with
      | zero => have := (bound s hs).2;omega
      | succ k ih =>
        by_cases hb : ∃ x, enabled h p s x
        · obtain ⟨x,hx⟩ := hb
          exact ih (x::s) (.step hs hx) (by rw [List.length_cons];omega)
        · exact ⟨s,hs,fun x hx => hb ⟨x,hx⟩⟩
    exact more (D.card+1) [] .start (by simp)
  · intro s hs k hk q
    have he : p ∈ s := by
      by_contra hn
      apply hs.2 p
      unfold enabled; simp only [available]
      rw [List.count_eq_zero_of_not_mem hn, (hh p).mp hp, if_true]
      omega
    exact ⟨fun hq => predict k ((invariant s hs.1).2 q hq) ((bound s hs.1).2.trans hk),
      fun r => spread hs hh he k r⟩
