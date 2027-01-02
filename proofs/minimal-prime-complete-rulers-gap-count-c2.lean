import OMAStatements.S_minimal_prime_complete_rulers_gap_count_c2

open OMA.S_minimal_prime_complete_rulers_gap_count_c2 Finset

private def units : List ℕ → Finset ℕ
  | [] => ∅
  | a :: g => if a = 1 then insert g.sum (units g) else units g

private theorem data (g : List ℕ) (hg : ∀ a ∈ g, 0 < a) :
    (∀ x ∈ marks g, x ≤ g.sum) ∧
    (∀ x ∈ units g, x ∈ marks g ∧ x+1 ∈ marks g) ∧
    (marks g).toFinset.card = g.length+1 ∧
    g.sum = (essential g).sum + (units g).card ∧
    g.length = (essential g).length + (units g).card ∧ g.sum ∈ marks g := by
  induction g with
  | nil => simp [units,marks,essential]
  | cons a g ih =>
    obtain ⟨small,ok,hcard,hs,hl,hm⟩ := ih (fun x h => hg x (by simp [h]))
    have hp := hg a (by simp)
    have fresh : a+g.sum ∉ (marks g).toFinset := by
      intro h
      have := small _ (List.mem_toFinset.mp h)
      omega
    have hu : g.sum ∉ units g := by
      intro h
      have := small _ (ok _ h).2
      omega
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro x h
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact le_rfl
      · exact (small x h).trans (Nat.le_add_left _ _)
    · intro x h
      rw [units] at h
      have old (h : x ∈ units g) : x ∈ marks (a::g) ∧ x+1 ∈ marks (a::g) :=
        ⟨List.mem_cons_of_mem _ (ok _ h).1, List.mem_cons_of_mem _ (ok _ h).2⟩
      split at h
      · rename_i ha
        rcases mem_insert.mp h with rfl | h
        · simp [marks,ha,hm,Nat.add_comm]
        · exact old h
      · exact old h
    · simp [marks,card_insert_of_notMem fresh,hcard]
    · unfold essential at *
      by_cases h : a = 1
      · simp [h,units,card_insert_of_notMem hu]; omega
      · simp [h,units]; omega
    · unfold essential at *
      by_cases h : a = 1
      · simp [h,units,card_insert_of_notMem hu]; omega
      · simp [h,units]; omega
    · simp [marks]

private def encode (p : ℕ × ℕ) :=
  if p.1 < p.2 then 2*(p.2-p.1-1) else 2*(p.1-p.2-1)+1

private theorem count (S U : Finset ℕ) (L : ℕ)
    (unit : ∀ t ∈ U, t ∈ S ∧ t+1 ∈ S)
    (full : ∀ d : ℕ, 0 < d → d ≤ L → ∃ t ∈ S, t+d ∈ S) :
    2*L + U.card*U.card + S.card ≤ S.card*S.card + U.card := by
  have sub : U.offDiag ⊆ S.offDiag := by
    intro p hp
    obtain ⟨a,b,c⟩ := mem_offDiag.mp hp
    exact mem_offDiag.mpr ⟨(unit _ a).1,(unit _ b).1,c⟩
  have cover : range (2*L) ⊆ (S.offDiag \ U.offDiag).image encode := by
    intro k hk
    rw [mem_range] at hk
    let d := k / 2 + 1
    have hd : 0 < d := by unfold d; omega
    have hc : d ≤ L := by unfold d; omega
    let V := S.filter (fun x => x+d ∈ S)
    obtain ⟨t,ht,ht'⟩ := full d hd hc
    obtain ⟨x,hx,hmax⟩ := V.exists_max_image id ⟨t,mem_filter.mpr ⟨ht,ht'⟩⟩
    obtain ⟨a,b⟩ := mem_filter.mp hx
    have bad (p : x ∈ U) (q : x+d ∈ U) : False := by
      have hm : x+1 ∈ V := mem_filter.mpr ⟨(unit _ p).2,by
        rw [show x+1+d = x+d+1 by omega]; exact (unit _ q).2⟩
      have hh : x+1 ≤ x := hmax _ hm
      omega
    apply mem_image.mpr
    by_cases he : k%2 = 0
    · refine ⟨(x,x+d),mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨a,b,by simp⟩,
        fun h => bad (mem_offDiag.mp h).1 (mem_offDiag.mp h).2.1⟩,?_⟩
      simp only [encode,d]
      split <;> omega
    · refine ⟨(x+d,x),mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨b,a,by simp⟩,
        fun h => bad (mem_offDiag.mp h).2.1 (mem_offDiag.mp h).1⟩,?_⟩
      simp only [encode,d]
      split <;> omega
  have h := (card_le_card cover).trans card_image_le
  have h' := card_le_card sub
  rw [card_range, card_sdiff_of_subset sub, offDiag_card, offDiag_card] at h
  rw [offDiag_card, offDiag_card] at h'
  have s : S.card ≤ S.card * S.card := by nlinarith
  have u : U.card ≤ U.card * U.card := by nlinarith
  omega

private theorem estimate (p g) (h : Ruler p g) :
    2 * p.sum + p.length^2 ≤ (2*g.length+1) * p.length := by
  obtain ⟨hg,rfl,hc⟩ := h
  obtain ⟨_,hu,hcard,hs,hl,_⟩ := data g hg
  have h := count (marks g).toFinset (units g) g.sum
    (by simpa only [List.mem_toFinset] using hu)
    (by simpa only [List.mem_toFinset] using hc)
  have hp := List.perm_insertionSort (· ≤ ·) (essential g)
  rw [hp.sum_eq, hp.length_eq,hl]
  rw [hcard,hs,hl] at h
  nlinarith

private def check (s : List ℕ) : ℕ → List ℕ → Bool
  | 0,_ => true
  | _+1,[] => false
  | n+1,x::xs => s.contains x && s.contains (x+(n+1)) && check s n xs

private theorem checked (s : List ℕ) (m : ℕ) (w : List ℕ) (ok : check s m w = true) :
    ∀ d : ℕ, 0 < d → d ≤ m → ∃ x ∈ s, x+d ∈ s := by
  induction m generalizing w with
  | zero => intro d hd h;omega
  | succ n ih =>
    cases w with
    | nil => simp [check] at ok
    | cons x xs =>
      simp only [check,Bool.and_eq_true,List.contains_iff_mem] at ok
      intro d hd he
      by_cases h : d = n+1
      · subst d;exact ⟨x,ok.1.1,ok.1.2⟩
      · exact ih _ ok.2 d hd (by omega)

theorem OMA.solution : type_of% @OMA.S_minimal_prime_complete_rulers_gap_count_c2.main := by
  refine ⟨estimate,?_,?_,?_,?_,?_,?_⟩
  all_goals try
    intro g hg
    have h := estimate _ g hg
    norm_num [primes] at h
    omega
  let g : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 31, 1, 17, 5, 7, 23, 3, 29, 19, 1, 1, 11, 13, 1, 1, 1, 1]
  let w : List ℕ := [0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 28, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 29, 30, 0, 1, 2, 3, 4, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 17, 49, 1, 2, 3, 4, 0, 1, 2, 3, 4, 28, 29, 30, 30, 2, 3, 78, 78, 78, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 81, 49, 81, 28, 29, 30, 1, 2, 3, 4, 28, 29, 104, 104, 104, 104, 104, 104, 104, 111, 111, 111, 111, 111, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 116, 28, 116, 30, 2, 3, 133, 134, 134, 134, 134, 134, 134, 134, 134, 134, 134, 134, 134, 133, 134, 104, 104, 2, 3, 78, 4, 4, 111, 111, 28, 29, 30, 116, 116, 1, 2, 3, 165, 165, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177]
  exact ⟨g,⟨by decide,by decide,checked (marks g) g.sum w (by decide)⟩,by decide⟩
