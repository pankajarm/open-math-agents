import OMAStatements.S_mix_not_well_nested_c2

open OMA.S_mix_not_well_nested_c2 OMA.S_mix_not_well_nested_c2.Letter

private theorem uniform {m : Nat} (f : Fin m → Nat) : ∃ B : Nat, 1 ≤ B ∧ ∀ i, f i ≤ B := by
  induction m with
  | zero => exact ⟨1,by decide,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨B,hB,h⟩ := ih (fun i => f i.succ)
    refine ⟨B + f 0,by omega,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => omega
    | succ j => exact Nat.le_trans (h j) (Nat.le_add_right _ _)

private theorem cut {m} {g : Grammar m} {i w} {B : Nat} (hB : 1 ≤ B)
    (D : Derive g i w) (big : B < w.length) :
    ∃ j l s r, w = l ++ s ++ r ∧ Derive g j s ∧ B < s.length ∧ s.length ≤ 2 * B ∧
      ∀ t, Derive g j t → Derive g i (l ++ t ++ r) := by
  induction D with
  | leaf _ h => omega
  | @node i j k u v h du dv ilu ilv =>
    by_cases hu : B < u.length
    · obtain ⟨q,l,s,r,eq,d,x,y,z⟩ := ilu hu
      refine ⟨q,l,s,r ++ v,by simp [eq],d,x,y,?_⟩
      intro t ht
      simpa using Derive.node h (z t ht) dv
    by_cases hv : B < v.length
    · obtain ⟨q,l,s,r,eq,d,x,y,z⟩ := ilv hv
      refine ⟨q,u ++ l,s,r,by simp [eq],d,x,y,?_⟩
      intro t ht
      simpa using Derive.node h du (z t ht)
    exact ⟨i,[],u ++ v,[],by simp,Derive.node h du dv,big,
      by rw [List.length_append];omega,by intro t ht;simpa using ht⟩

private theorem total (w : Word) :
    w.length = w.count a + w.count b + w.count c := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp <;> omega

private theorem firstRun (x : Letter) (n : Nat) (l s r t : Word)
    (eq : List.replicate n x ++ t = l ++ s ++ r)
    (ht : t.count x = 0) (hs : 0 < s.count x) : l.length < n := by
  apply Classical.byContradiction
  intro hn
  have h : n ≤ l.length := Nat.le_of_not_lt hn
  rw [List.append_assoc] at eq
  have take := congrArg (List.take n) eq
  rw [List.take_append_of_le_length (show n ≤ (List.replicate n x).length by simp),List.take_append_of_le_length h] at take
  have he : l.take n = List.replicate n x := by simpa using take.symm
  have hc := congrArg (List.count x) (List.take_append_drop n l)
  rw [he,List.count_append,List.count_replicate_self] at hc
  have hw := congrArg (List.count x) eq
  simp only [List.count_append,List.count_replicate_self] at hw
  omega

theorem OMA.solution : type_of% @OMA.S_mix_not_well_nested_c2.main := by
  intro m g sound
  classical
  have finite : ∀ i, ∃ t : Word, (∃ w, Derive g i w) → Derive g i t := by
    intro i
    by_cases h : ∃ w, Derive g i w
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨[],fun h' => (h h').elim⟩
  let rep := fun i => (finite i).choose
  obtain ⟨B,hB,h⟩ := uniform (fun i => (rep i).length)
  have window (w : Word) (D : Derive g g.start w) (big : B < w.length) :
      ∃ l s r : Word, w = l ++ s ++ r ∧ s.length ≤ 2*B ∧
        0 < s.count a ∧ 0 < s.count b ∧ 0 < s.count c := by
    obtain ⟨j,l,s,r,eq,d,x,y,z⟩ := cut hB D big
    have hr : Derive g j (rep j) := (finite j).choose_spec ⟨s,d⟩
    have short : (rep j).length ≤ B := h j
    have o := sound w D
    have p := sound _ (z _ hr)
    have t := total s
    have u := total (rep j)
    simp only [eq,Mix,List.count_append] at o p
    exact ⟨l,s,r,eq,y,by omega,by omega,by omega⟩
  refine ⟨B,hB,window,?_⟩
  intro n hn
  refine ⟨by simp [Mix,blocks,List.count_replicate,beq_iff_eq],?_⟩
  intro D
  have len : (blocks n).length = n+n+n := by simp [blocks,Nat.add_assoc]
  obtain ⟨l,s,r,eq,le,ha,_,hc⟩ := window _ D (by omega)
  have hl := firstRun a n l s r (List.replicate n b ++ List.replicate n c)
    (by simpa [blocks] using eq) (by simp [List.count_replicate,beq_iff_eq]) ha
  have hr := firstRun c n r.reverse s.reverse l.reverse (List.replicate n b ++ List.replicate n a)
    (by simpa [blocks] using congrArg List.reverse eq)
    (by simp [List.count_replicate,beq_iff_eq]) (by simpa using hc)
  rw [List.length_reverse] at hr
  rw [eq,List.length_append,List.length_append] at len
  omega
