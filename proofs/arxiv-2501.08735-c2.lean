import OMAStatements.S_arxiv_2501_08735_c2

open OMA.S_arxiv_2501_08735_c2

namespace RadiusThree

variable {V : Type} {G : V → V → Bool}

private theorem flatCount {α β : Type} (l : List α) (g : α → List β)
    (k : Nat) (h : ∀ a, (g a).length = k) : (l.flatMap g).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, h, ih, List.length_cons, Nat.succ_mul]
    omega

private theorem count [DecidableEq V] (vs S : List V) :
    (patterns G vs S).length = (2 * vs.length) ^ S.length := by
  induction S with
  | nil => simp [patterns]
  | cons a S ih =>
    rw [patterns, flatCount _ _ (2 * vs.length) (by intro f; simp; omega), ih,
      List.length_cons, Nat.pow_succ]

private theorem opp {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private theorem parity {a b c : Bool} (h : a ≠ b) (h' : b ≠ c) : a = c := by
  rw [opp h', opp h, Bool.not_not]

private theorem enumerate [DecidableEq V] (vs : List V) (allV : ∀ x, x ∈ vs)
    (c : V → Bool) (m : V → V)
    (forced : ∀ x y, G x y = true → c x ≠ c y → m x = y) (S : List V) :
    ∃ f ∈ patterns G vs S, ∀ x, Near G S x → c x = f x := by
  induction S with
  | nil => exact ⟨_,List.mem_cons_self,fun x h => by simp [Near] at h⟩
  | cons a S ih =>
    obtain ⟨f,hf,agree⟩ := ih
    let w := if c a = c (m a) then a else m a
    refine ⟨paint G a w (c a) f, ?_, ?_⟩
    · rw [patterns]
      apply List.mem_flatMap.mpr
      refine ⟨f,hf,?_⟩
      cases c a
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨w,allV w,rfl⟩)
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨w,allV w,rfl⟩)
    · intro x hx
      unfold paint
      by_cases hxa : x = a
      · subst x; simp
      rw [if_neg hxa]
      by_cases hadj : G a x = true
      · rw [if_pos hadj]
        by_cases h : c a = c x
        · have ne : x ≠ w := by
            unfold w
            split
            · exact hxa
            · intro he; rw [he] at h; contradiction
          rw [if_neg ne, h]
        · have he := forced a x hadj h
          have eq : x = w := by simp [w,he,h]
          rw [if_pos eq]
          exact opp h
      · rw [if_neg hadj]
        obtain ⟨b,hb,key⟩ := hx
        rcases List.mem_cons.mp hb with rfl | hb
        · exact False.elim (key.elim hxa hadj)
        · exact agree x ⟨b,hb,key⟩

private theorem nearEdge (r : V) (N : List V) (side : V → Bool)
    (nbr : ∀ x, x ∈ N ↔ G r x = true)
    (bip : ∀ x y, G x y = true → side x ≠ side y)
    (rad : ∀ x, x = r ∨ G r x = true ∨ (∃ a, G r a = true ∧ G a x = true) ∨
      ∃ a b, G r a = true ∧ G a b = true ∧ G b x = true)
    (x y : V) (h : G x y = true) : Near G (r :: N) x ∨ Near G (r :: N) y := by
  have layer (z : V) : Near G (r :: N) z ∨ side z ≠ side r := by
    rcases rad z with hz | hz | ⟨a,ha,hz⟩ | ⟨a,b,ha,hb,hz⟩
    · exact .inl ⟨r,List.mem_cons_self,.inl hz⟩
    · exact .inl ⟨r,List.mem_cons_self,.inr hz⟩
    · exact .inl ⟨a,List.mem_cons_of_mem _ ((nbr a).mpr ha),.inr hz⟩
    · have h1 := bip r a ha
      have h2 := bip a b hb
      have h3 := bip b z hz
      right
      rw [parity h1 h2]
      exact Ne.symm h3
  rcases layer x with a | a
  · exact .inl a
  rcases layer y with b | b
  · exact .inr b
  have := bip x y h
  exact False.elim (this (parity a (Ne.symm b)))

private theorem toPerfect {S : List V} {c f : V → Bool} {u v : V} {m : V → V}
    (agree : ∀ x, Near G S x → c x = f x)
    (hu : c u = true) (hv : c v = false)
    (hm : ∀ x, m (m x) = x ∧ G x (m x) = true ∧
      ∀ y, G x y = true → c x ≠ c y → m x = y) :
    Perfect (allowed G S f u v) := by
  have pin (x : V) : FixedAt G S f u v x (c x) :=
    ⟨agree x,fun h => by rw [h,hu],fun h => by rw [h,hv]⟩
  have ok (x : V) : fits G S f u v x (m x) := by
    refine ⟨c x,pin x,?_⟩
    intro z edge h
    have eq : c x = c z := Classical.byContradiction fun ne => h ((hm x).2.2 z edge ne)
    rw [eq]
    exact pin z
  refine ⟨m,fun x => ⟨(hm x).1,(hm x).2.1,ok x,?_⟩⟩
  have h := ok (m x)
  rw [(hm x).1] at h
  exact h

private theorem fromPerfect {S : List V} {f : V → Bool} {u v : V}
    (sym : ∀ x y, G x y = true → G y x = true)
    (cover : ∀ x y, G x y = true → Near G S x ∨ Near G S y)
    (pm : Perfect (allowed G S f u v)) : HasCut G := by
  obtain ⟨m,hm⟩ := pm
  have ok (x : V) := (hm x).2.2.1
  let c (x : V) := Classical.choose (ok x)
  have spec (x : V) : FixedAt G S f u v x (c x) ∧
      ∀ y, G x y = true → m x ≠ y → FixedAt G S f u v y (c x) :=
    Classical.choose_spec (ok x)
  refine ⟨c,⟨u,(spec u).1.2.1 rfl⟩,⟨v,(spec v).1.2.2 rfl⟩,m,?_⟩
  intro x
  refine ⟨(hm x).1,(hm x).2.1,?_⟩
  intro y h ne
  apply Classical.byContradiction
  intro skip
  apply ne
  rcases cover x y h with hx | hy
  · have skip' : m y ≠ x := by
      intro eq
      exact skip ((congrArg m eq.symm).trans (hm y).1)
    exact ((spec x).1.1 hx).trans (((spec y).2 x (sym x y h) skip').1 hx).symm
  · exact (((spec x).2 y h skip).1 hy).trans ((spec y).1.1 hy).symm

end RadiusThree

open RadiusThree

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_08735_c2.main := by
  intro V dec G vs r N side _ allV _ nbr _ sym bip rad
  refine ⟨count vs (r :: N),?_⟩
  constructor
  · rintro ⟨c,⟨u,hu⟩,⟨v,hv⟩,m,hm⟩
    obtain ⟨f,hf,agree⟩ := enumerate (G := G) vs allV c m (fun x => (hm x).2.2) (r :: N)
    exact ⟨f,hf,u,allV u,v,allV v,toPerfect agree hu hv hm⟩
  · rintro ⟨f,_,u,_,v,_,pm⟩
    exact fromPerfect sym (nearEdge r N side nbr bip rad) pm
