import OMAStatements.S_arxiv_2310_20245_c2
open OMA.S_arxiv_2310_20245_c2
private theorem kept (D H : Edges) (K : List Edges) :
    H ∈ keep D K ↔ H ∈ K ∧ H ⊆ D := by
  simp [keep]
  intro _
  exact ⟨fun h _ he => h _ he, fun h _ he => h he⟩

private theorem count (G : Edges) (n : Nat) : (guesses G n).length = (G.length+1)^n := by
  induction n with
  | zero => simp [guesses]
  | succ n ih =>
    have size (D : Edges) : (D.flatMap fun e => (guesses G n).map (e :: ·)).length =
        D.length * (G.length+1)^n := by
      induction D with
      | nil => simp
      | cons a D ind => simp only [List.flatMap_cons, List.length_append, List.length_map,
          List.length_cons, ind, ih, Nat.succ_mul, Nat.add_comm]
    rw [guesses, List.length_append, size, ih, Nat.pow_succ, Nat.mul_comm, Nat.mul_succ,
        Nat.add_comm]

private theorem enumerate (G W : Edges) (n : Nat) (hs : W ⊆ G) (hb : W.length ≤ n) :
    W ∈ guesses G n := by
  induction n generalizing W with
  | zero => simp only [Nat.le_zero, List.length_eq_zero_iff] at hb; simp [hb,guesses]
  | succ n ih =>
    rw [guesses, List.mem_append]
    cases W with
    | nil => exact .inl (ih [] hs (Nat.zero_le _))
    | cons e W =>
       exact .inr (List.mem_flatMap.mpr ⟨e, hs (by simp), List.mem_map.mpr
         ⟨W,ih W (fun _ a => hs (List.mem_cons_of_mem _ a)) (Nat.le_of_succ_le_succ hb),rfl⟩⟩)

private theorem clip {f : Ends} {G W : Edges} {v e : Nat} :
    e ∈ cut f v G W ↔ e ∈ G ∧ (near f v W e = true → e ∈ W) := by
  cases h : near f v W e <;> simp [cut,h]

private theorem caught {f : Ends} {G W H : Edges} {t v : Nat}
    (b : block f t H) (hub : ∃ h ∈ H, atV f h v) (s : H ⊆ cut f v G W) : H ⊆ W := by
  obtain ⟨_,V,c,_,inside,full,_⟩ := b
  obtain ⟨h,hh,hv⟩ := hub
  have vin : v ∈ V := by
    have z := inside h hh
    simp [atV] at hv
    rcases hv with rfl|rfl
    · exact z.1
    · exact z.2.1
  intro e he
  obtain ⟨a,b,diff⟩ := inside e he
  have link : ∃ k ∈ H, atV f k v ∧ (atV f k (f e).1 ∨ atV f k (f e).2) := by
    by_cases eq : c v = c (f e).1
    · obtain ⟨k,m,p,q⟩ := full v vin _ b (by rw [eq]; exact diff)
      exact ⟨k,m,p,.inr q⟩
    · obtain ⟨k,m,p,q⟩ := full v vin _ a eq
      exact ⟨k,m,p,.inl q⟩
  obtain ⟨k,m,p,q⟩ := link
  have kw := (clip.mp (s m)).2 (by simp [near,p])
  apply (clip.mp (s he)).2
  unfold near
  refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨k,kw,?_⟩))
  simp only [p, Bool.true_and]
  simp [atV] at q ⊢
  grind

private theorem localGuess {f : Ends} {M G : Edges} {v t : Nat}
    (sub : M ⊆ G) (deg : ∀ w, degree f M w ≤ t) :
    ∃ W ∈ guesses G (t+t*(t+t)), W ⊆ M ∧ M ⊆ cut f v G W := by
  let S := star f M v
  let around := fun h => star f M (f h).1 ++ star f M (f h).2
  let W := S ++ S.flatMap around
  have small (D : Edges) : (D.flatMap around).length ≤ D.length * (t+t) := by
    induction D with
    | nil => simp
    | cons h D ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih (by
        unfold around
        rw [List.length_append]
        exact Nat.add_le_add (deg _) (deg _))
  have ss : S.length ≤ t := deg v
  have bound : W.length ≤ t + t*(t+t) := by
    rw [show W = S ++ S.flatMap around from rfl, List.length_append]
    exact Nat.add_le_add ss (Nat.le_trans (small S) (Nat.mul_le_mul_right _ ss))
  have sw : W ⊆ M := by
    intro e he
    rcases List.mem_append.mp he with a|a
    · exact (List.mem_filter.mp a).1
    obtain ⟨h,_,h'⟩ := List.mem_flatMap.mp a
    rcases List.mem_append.mp h' with z|z <;> exact (List.mem_filter.mp z).1
  refine ⟨W,enumerate G W _ (fun _ a => sub (sw a)) bound,sw,?_⟩
  intro e he
  refine clip.mpr ⟨sub he,?_⟩
  intro hn
  rcases Bool.or_eq_true_iff.mp hn with a|a
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨he,a⟩)
  obtain ⟨h,hw,p⟩ := List.any_eq_true.mp a
  obtain ⟨hv,adj⟩ := Bool.and_eq_true_iff.mp p
  refine List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨h,List.mem_filter.mpr ⟨sw hw,hv⟩,List.mem_append.mpr ?_⟩)
  rcases Bool.or_eq_true_iff.mp adj with z|z
  · exact .inl (List.mem_filter.mpr ⟨he,z⟩)
  · exact .inr (List.mem_filter.mpr ⟨he,z⟩)

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20245_c2.main := by
  intro f G K X v t r _ _ _ base hub
  have validD : ∀ D ∈ trials f v t G, D ⊆ G ∧ valid f t D (keep D K) := by
    intro D hd
    obtain ⟨W,_,rfl⟩ := List.mem_map.mp hd
    refine ⟨fun _ he => (clip.mp he).1,List.Pairwise.filter _ base.1,?_⟩
    intro H hh
    obtain ⟨hk,hs⟩ := (kept _ _ _).mp hh
    exact ⟨hs,(base.2 H hk).2⟩
  refine ⟨by rw [trials, List.length_map, count],validD,?_⟩
  constructor
  · rintro ⟨M,nd,sub,sz,deg,avoid⟩
    obtain ⟨W,hw,sw,mc⟩ := localGuess (v := v) sub deg
    refine ⟨cut f v G W,List.mem_map.mpr ⟨W,hw,rfl⟩,?_,M,nd,mc,sz,deg,?_⟩
    · intro H hh hs
      obtain ⟨_,b,p⟩ := hub H hh
      exact avoid H (List.mem_append_right _ hh) (fun _ a => sw (caught b p hs a))
    · exact fun H hh => avoid H (List.mem_append_left _ ((kept _ _ _).mp hh).1)
  · rintro ⟨D,hd,hx,M,nd,sm,sz,deg,avoid⟩
    refine ⟨M,nd,fun _ a => (validD D hd).1 (sm a),sz,deg,?_⟩
    intro H hh hs
    rcases List.mem_append.mp hh with hk | he
    · exact avoid H ((kept D H K).mpr ⟨hk,fun _ h => sm (hs h)⟩) hs
    · exact hx H he (fun _ h => sm (hs h))
