import OMAStatements.S_mo_118125_c2

open OMA.S_mo_118125_c2

private lemma zero_layers {α : Type} (S : Catalog α) (f : ℕ) :
    (generate S f 0).Nodup ∧
      ∀ l, l ∈ generate S f 0 ↔ stack S l ∧ mass S l = 0 := by
  rw [generate]
  refine ⟨by simp, ?_⟩
  intro l
  cases l with
  | nil => simp [stack, mass]
  | cons x xs =>
    constructor
    · simp
    · rintro ⟨h,hm⟩
      rw [stack] at h
      rw [mass] at hm
      have := h.2.1
      omega

private lemma list_layers {α : Type} {S : Catalog α} (hs : Exact S)
    (f n : ℕ) (le : n ≤ f) :
    (generate S f n).Nodup ∧
      ∀ l, l ∈ generate S f n ↔ stack S l ∧ mass S l = n := by
  induction f generalizing n with
  | zero =>
    have hz : n = 0 := by omega
    subst n
    exact zero_layers S 0
  | succ f ih =>
    cases n with
    | zero => exact zero_layers S (f+1)
    | succ n =>
      have recOK (k : ℕ) := ih (n-k) (by omega)
      rw [generate]
      constructor
      · apply List.nodup_flatMap.mpr
        constructor
        · intro k _
          apply List.nodup_flatMap.mpr
          constructor
          · intro x _
            exact List.Nodup.map (fun _ _ e => (List.cons.inj e).2)
              ((recOK k).1.filter (below S x))
          · apply (hs (k+1)).1.imp
            intro a b neq z ha hb
            obtain ⟨l,_,rfl⟩ := List.mem_map.mp ha
            obtain ⟨m,_,e⟩ := List.mem_map.mp hb
            exact neq (List.cons.inj e).1.symm
        · apply List.nodup_range.imp
          intro a b neq z ha hb
          obtain ⟨x,hx,tx⟩ := List.mem_flatMap.mp ha
          obtain ⟨y,hy,ty⟩ := List.mem_flatMap.mp hb
          obtain ⟨l,_,rfl⟩ := List.mem_map.mp tx
          obtain ⟨m,_,e⟩ := List.mem_map.mp ty
          have e' := (List.cons.inj e).1
          have ex := (((hs (a+1)).2 x).mp hx).2
          have ey := (((hs (b+1)).2 y).mp hy).2
          rw [e'] at ey
          omega
      · intro l
        constructor
        · intro h
          obtain ⟨k,hk,hk'⟩ := List.mem_flatMap.mp h
          have kn := List.mem_range.mp hk
          obtain ⟨x,hx,hx'⟩ := List.mem_flatMap.mp hk'
          obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hx'
          obtain ⟨headOK,headSize⟩ := ((hs (k+1)).2 x).mp hx
          obtain ⟨gen,fit⟩ := List.mem_filter.mp hxs
          obtain ⟨tailOK,tailSize⟩ := ((recOK k).2 xs).mp gen
          rw [stack,mass]
          exact ⟨⟨headOK,by omega,fit,tailOK⟩,by omega⟩
        · rintro ⟨ok,sz⟩
          cases l with
          | nil => simp [mass] at sz
          | cons x xs =>
            rw [stack] at ok
            rw [mass] at sz
            obtain ⟨headOK,pos,fit,tailOK⟩ := ok
            let k := S.size x - 1
            have ek : S.size x = k+1 := by unfold k; omega
            refine List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),?_⟩
            refine List.mem_flatMap.mpr ⟨x,((hs (k+1)).2 x).mpr ⟨headOK,ek⟩,?_⟩
            exact List.mem_map.mpr ⟨xs,List.mem_filter.mpr
              ⟨((recOK k).2 xs).mpr ⟨tailOK,by omega⟩,fit⟩,rfl⟩

private lemma exact_lift {α : Type} {S : Catalog α} (hs : Exact S) :
    Exact (lift S) := fun n => list_layers hs n n le_rfl

theorem OMA.solution : type_of% @OMA.S_mo_118125_c2.main := by
  have first : Exact interval := by
    intro n
    simp [interval]
  exact ⟨exact_lift (exact_lift (exact_lift first)), by decide +kernel, by decide +kernel⟩
