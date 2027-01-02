import OMAStatements.S_arxiv_2611_06983_c2

open OMA.S_arxiv_2611_06983_c2

variable {k R : Type} [Field k] [CommRing R]

private lemma count (G : List (R × ℕ)) : (box G).length = volume G := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    obtain ⟨x,d⟩ := g
    have blocks (l : List ℕ) :
        (l.flatMap fun i => (box G).map fun y => x^i*y).length = l.length * volume G := by
      induction l with
      | nil => simp
      | cons i l h => rw [List.flatMap_cons, List.length_append, List.length_map, ih, h,
          List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [box, volume, blocks, List.length_range]

private lemma inside {x y : R} {i d : ℕ} {G : List (R × ℕ)}
    (hi : i < d) (hy : y ∈ box G) : x^i*y ∈ box ((x,d)::G) := by
  rw [box]
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

private lemma stable (G : List (R × ℕ)) (hn : ∀ g ∈ G, 0 < g.2 ∧ g.1^g.2 = 0) :
    1 ∈ box G ∧ ∀ g ∈ G, ∀ y ∈ box G, g.1*y = 0 ∨ g.1*y ∈ box G := by
  induction G with
  | nil => simp [box]
  | cons g G ih =>
    rcases g with ⟨x,d⟩
    obtain ⟨hd,hx⟩ := hn (x,d) (List.mem_cons_self ..)
    change 0 < d at hd
    change x^d = 0 at hx
    obtain ⟨ho, mul⟩ := ih fun g hg => hn g (List.mem_cons_of_mem _ hg)
    constructor
    · simpa only [pow_zero, one_mul] using (inside (x := x) hd ho)
    intro g hg y hy
    rw [box] at hy
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    have hlt := List.mem_range.mp hi
    rcases List.mem_cons.mp hg with rfl|hg
    · change x*(x^i*z) = 0 ∨ x*(x^i*z) ∈ _
      rw [← mul_assoc, ← pow_succ']
      by_cases he : i+1 = d
      · exact Or.inl (by rw [he, hx, zero_mul])
      exact Or.inr (inside (by omega) hz)
    rw [mul_left_comm]
    rcases mul g hg z hz with he|hm
    · exact Or.inl (by rw [he,mul_zero])
    exact Or.inr (inside hlt hm)

variable {V : Type} [AddCommGroup V]

private lemma action (m : V → V → V) (q : V →+ R)
    (hm : ∀ x y, q (m x y) = q x * q y) (x : V) (i : ℕ) (y : V) :
    q (iter m x i y) = (q x)^i * q y := by
  induction i with
  | zero => rw [iter,pow_zero,one_mul]
  | succ i ih => rw [iter,hm,ih,pow_succ',mul_assoc]

private lemma image (m : V → V → V) (vac : V) (G : List (V × ℕ)) (q : V →+ R)
    (hv : q vac = 1) (hm : ∀ x y, q (m x y) = q x * q y) :
    (words m vac G).map q = box (G.map fun g => (q g.1,g.2)) ∧
      volume (G.map fun g => (q g.1,g.2)) = volume G := by
  induction G with
  | nil => simp [words,box,hv,volume]
  | cons g G ih =>
    rcases g with ⟨x,d⟩
    simp only [words,List.map_flatMap,List.map_cons,box,volume,ih.2,← ih.1]
    simp only [List.map_map,Function.comp_def,action m q hm,and_true]

private lemma transport (s : k → V → V) (L : List V) (q : V →+ R) (c : k →+* R)
    (hs : ∀ a x, q (s a x) = c a * q x) {r : R}
    (h : Lin (fun a y => c a * y) (fun y => y ∈ L.map q) r) :
    ∃ z, Lin s (fun y => y ∈ L) z ∧ q z = r := by
  induction h with
  | zero => exact ⟨0,.zero,map_zero q⟩
  | term hy =>
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨x,.term hx,rfl⟩
  | add _ _ ih ik =>
    obtain ⟨x,hx,rfl⟩ := ih
    obtain ⟨y,hy,rfl⟩ := ik
    exact ⟨x+y,.add hx hy,map_add q _ _⟩
  | scale a _ ih =>
    obtain ⟨x,hx,rfl⟩ := ih
    exact ⟨s a x,.scale a hx,hs _ _⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_06983_c2.main := by
  intro k V R _ _ _ s mode vac G c q gen hv hs ker hm hi hn L
  let H := G.map fun g => (q g.1,g.2)
  have nilp : ∀ g ∈ H, 0 < g.2 ∧ g.1^g.2 = 0 := by
    intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    obtain ⟨hp,hc⟩ := hn a ha
    have hq := (ker _).mpr hc
    rw [action _ q hm, hv, mul_one] at hq
    exact ⟨hp,hq⟩
  obtain ⟨ho,ht⟩ := stable H nilp
  obtain ⟨hL,hvG⟩ := image (mode 0) vac G q hv hm
  change L.map q = box H at hL
  change volume H = volume G at hvG
  let P := Lin (fun a y => c a * y) (fun y => y ∈ box H)
  have closed (g : R × ℕ) (h : g ∈ H) (y : R) (hy : P y) : P (g.1*y) := by
    induction hy with
    | zero => rw [mul_zero]; exact .zero
    | @term z hz =>
      rcases ht g h z hz with he|hmem
      · rw [he]; exact .zero
      exact .term hmem
    | add _ _ ih ik => rw [mul_add]; exact .add ih ik
    | scale a _ ih => rw [mul_left_comm]; exact .scale a ih
  have all : ∀ y, P (q y) := by
    apply gen (fun y => P (q y))
    · rw [map_zero]; exact .zero
    · rw [hv]; exact .term ho
    · intro x y hx hy
      rw [map_add]
      exact .add hx hy
    · intro a x hx
      rw [hs]
      exact .scale a hx
    · intro g hg n x hx
      cases n with
      | zero =>
        rw [hm]
        exact closed (q g.1,g.2) (List.mem_map.mpr ⟨g,hg,rfl⟩) _ hx
      | succ n => rw [hi]; exact .zero
  constructor
  · rw [← List.length_map (f := q), hL, count, hvG]
  · intro y
    have hy := all y
    unfold P at hy
    rw [← hL] at hy
    obtain ⟨z,hz,he⟩ := transport s L q c hs hy
    exact ⟨z,hz,(ker _).mp (by rw [map_sub,he,sub_self])⟩
