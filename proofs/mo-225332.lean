import OMAStatements.S_mo_225332

open OMA.S_mo_225332

namespace OMA_mo_225332

/-! ### 1. Helper lemmas on `strictlySorted`, `dedupAdj`, `Cocycle`, and `SimplicialMap` -/

private def allSorted : (n : Nat) → List (List (Fin n))
  | 0 => [[]]
  | n + 1 =>
    let prev := (allSorted n).map (fun l => l.map (fun i => ⟨i.val, by omega⟩))
    prev ++ prev.map (fun l => l ++ [⟨n, by omega⟩])

private lemma simplicialComplex_ext {n : Nat} {K₁ K₂ : SimplicialComplex n}
    (h : ∀ s, K₁.mem s = true ↔ K₂.mem s = true) : K₁ = K₂ := by
  cases K₁; cases K₂
  congr 1; funext s
  exact Bool.eq_iff_iff.mpr (h s)

private lemma cocycle_ext {G : Type} [Group G] {n : Nat} {K : SimplicialComplex n}
    {c₁ c₂ : Cocycle G K}
    (h : ∀ u v huv hmem, c₁.val u v huv hmem = c₂.val u v huv hmem) : c₁ = c₂ := by
  cases c₁; cases c₂
  congr 1
  funext u v huv hmem
  exact h u v huv hmem

private lemma map_eq_of_id {F : SimplicialData} (hF : IsGroupSheaf F) {n : Nat}
    {K : SimplicialComplex n} (f : SimplicialMap K K)
    (hf : ∀ x : Fin n, K.mem [x] = true → f.toFun x = x) (s : F.sec K) :
    F.map f s = s :=
  (hF.map_congr f (SimplicialMap.id K) hf s).trans (hF.map_id s)

private lemma stdSimplex_map_mem {n d : Nat} {K : SimplicialComplex n}
    (g : Fin n → Fin (d + 1)) (hmono : ∀ i j : Fin n, i.val ≤ j.val → (g i).val ≤ (g j).val)
    (s : List (Fin n)) (hs : K.mem s = true) :
    (stdSimplex d).mem (dedupAdj (s.map g)) = true := by
  have hvalid := K.valid s hs
  have hne : dedupAdj (s.map g) ≠ [] := by
    have hgo : ∀ l : List (Fin (d + 1)), l ≠ [] → dedupAdj l ≠ [] := by
      intro l; induction l with
      | nil => intro h; exact absurd rfl h
      | cons a tl ih =>
        cases tl with
        | nil => intro _; simp [dedupAdj]
        | cons b rest =>
          intro _; simp only [dedupAdj]
          by_cases hab : a = b
          · rw [if_pos hab]; exact ih (by simp)
          · rw [if_neg hab]; simp
    exact hgo (s.map g) (by cases s with | nil => exact absurd rfl hvalid.1 | cons _ _ => simp)
  have hweak : weaklySorted (s.map g) = true := by
    have hgo : ∀ l : List (Fin n), strictlySorted l = true → weaklySorted (l.map g) = true := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        cases tl with
        | nil => intro _; rfl
        | cons b rest =>
          intro h; simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
          simp only [List.map, weaklySorted, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hmono a b (Nat.le_of_lt h.1), ih h.2⟩
    exact hgo s hvalid.2
  have hsort : strictlySorted (dedupAdj (s.map g)) = true := by
    have hgo : ∀ l : List (Fin (d + 1)), weaklySorted l = true → strictlySorted (dedupAdj l) = true := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        cases tl with
        | nil => intro _; rfl
        | cons b rest =>
          intro hw; simp only [weaklySorted, Bool.and_eq_true, decide_eq_true_eq] at hw
          simp only [dedupAdj]
          by_cases hab : a = b
          · rw [if_pos hab]; exact ih hw.2
          · rw [if_neg hab]
            have hhd : ∀ (x : Fin (d + 1)) (xs : List (Fin (d + 1))), ∃ ys, dedupAdj (x :: xs) = x :: ys := by
              intro x xs; induction xs generalizing x with
              | nil => exact ⟨[], rfl⟩
              | cons y ys ihxs =>
                simp only [dedupAdj]; by_cases hxy : x = y
                · rw [if_pos hxy, hxy]; exact ihxs y
                · rw [if_neg hxy]; exact ⟨dedupAdj (y :: ys), rfl⟩
            rcases hhd b rest with ⟨ys, hys⟩
            have hrec := ih hw.2; rw [hys] at hrec ⊢
            simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨Nat.lt_of_le_of_ne hw.1 (fun e => hab (Fin.ext e)), hrec⟩
    exact hgo (s.map g) hweak
  simp only [stdSimplex, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  exact ⟨hne, hsort⟩

private lemma mem_pair_of_mem_triple_01 {n : Nat} {K : SimplicialComplex n}
    {u v w : Fin n} (huv : u.val < v.val) (h : K.mem [u, v, w] = true) :
    K.mem [u, v] = true :=
  K.downward [u, v] [u, v, w] h (by simp) (by simp [strictlySorted, huv])
    (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp)

private lemma mem_pair_of_mem_triple_12 {n : Nat} {K : SimplicialComplex n}
    {u v w : Fin n} (hvw : v.val < w.val) (h : K.mem [u, v, w] = true) :
    K.mem [v, w] = true :=
  K.downward [v, w] [u, v, w] h (by simp) (by simp [strictlySorted, hvw])
    (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp)

private lemma mem_pair_of_mem_triple_02 {n : Nat} {K : SimplicialComplex n}
    {u v w : Fin n} (huv : u.val < v.val) (hvw : v.val < w.val) (h : K.mem [u, v, w] = true) :
    K.mem [u, w] = true :=
  K.downward [u, w] [u, v, w] h (by simp) (by simp [strictlySorted, Nat.lt_trans huv hvw])
    (by intro x hx; simp at hx ⊢; rcases hx with rfl | rfl <;> simp)

private lemma mem_stdSimplex_pair {d : Nat} (u v : Fin (d + 1)) (huv : u.val < v.val) :
    (stdSimplex d).mem [u, v] = true := by
  simp [stdSimplex, strictlySorted, huv]

private lemma mem_stdSimplex_triple {d : Nat} (u v w : Fin (d + 1))
    (huv : u.val < v.val) (hvw : v.val < w.val) :
    (stdSimplex d).mem [u, v, w] = true := by
  simp [stdSimplex, strictlySorted, huv, hvw]

private lemma mem_horn_pair_of_ge3 {d : Nat} (hd : 3 ≤ d) (k u v : Fin (d + 1)) (huv : u.val < v.val) :
    (horn d k).mem [u, v] = true := by
  simp only [horn, List.isEmpty_cons, Bool.not_false, Bool.true_and, strictlySorted,
    Bool.and_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil,
    Bool.not_eq_true', beq_eq_false_iff_ne, Bool.and_eq_false_iff]
  refine ⟨⟨⟨huv, trivial⟩, by omega⟩, Or.inl (by omega)⟩

private lemma mem_horn_triple_of_ge4 {d : Nat} (hd : 4 ≤ d) (k u v w : Fin (d + 1))
    (huv : u.val < v.val) (hvw : v.val < w.val) :
    (horn d k).mem [u, v, w] = true := by
  simp only [horn, List.isEmpty_cons, Bool.not_false, Bool.true_and, strictlySorted,
    Bool.and_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil,
    Bool.not_eq_true', beq_eq_false_iff_ne, Bool.and_eq_false_iff]
  refine ⟨⟨⟨huv, hvw, trivial⟩, by omega⟩, Or.inl (by omega)⟩

private lemma mem_horn3_triple_of_contains {k u v w : Fin 4}
    (huv : u.val < v.val) (hvw : v.val < w.val) (hk : k = u ∨ k = v ∨ k = w) :
    (horn 3 k).mem [u, v, w] = true := by
  simp only [horn, List.isEmpty_cons, Bool.not_false, Bool.true_and, strictlySorted,
    Bool.and_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil,
    Bool.not_eq_true', beq_eq_false_iff_ne, Bool.and_eq_false_iff, Bool.not_eq_false']
  refine ⟨⟨⟨huv, hvw, trivial⟩, by decide⟩, Or.inr ?_⟩
  rcases hk with rfl | rfl | rfl <;> simp

private lemma mem_horn2_pair {k u v : Fin 3} (huv : u.val < v.val) (hk : k = u ∨ k = v) :
    (horn 2 k).mem [u, v] = true := by
  simp only [horn, List.isEmpty_cons, Bool.not_false, Bool.true_and, strictlySorted,
    Bool.and_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil,
    Bool.not_eq_true', beq_eq_false_iff_ne, Bool.and_eq_false_iff, Bool.not_eq_false']
  refine ⟨⟨⟨huv, trivial⟩, by decide⟩, Or.inr ?_⟩
  rcases hk with rfl | rfl <;> simp

/-! ### 2. Part 1: Nerve sheaf `nerveData G` -/

private lemma nerveData_isGroupSheaf (G : Type) [Group G] : IsGroupSheaf (nerveData G) where
  map_id := fun c => by
    apply cocycle_ext; intro u v huv hmem
    dsimp [nerveData, cocyclePullback, SimplicialMap.id]
    rw [dif_pos huv]
  map_comp := fun g f c => by
    apply cocycle_ext; intro u v huv hmem
    dsimp [nerveData, cocyclePullback, SimplicialMap.comp]
    by_cases h1 : (f.toFun u).val < (f.toFun v).val
    · rw [dif_pos h1]
    · have hfu : f.toFun u = f.toFun v :=
        Fin.ext (Nat.le_antisymm (f.mono u v (Nat.le_of_lt huv)) (Nat.not_lt.mp h1))
      have h2 : ¬ (g.toFun (f.toFun u)).val < (g.toFun (f.toFun v)).val := by rw [hfu]; exact Nat.lt_irrefl _
      rw [dif_neg h1, dif_neg h2]
  map_congr := fun {_ _} {K _} f g hfg c => by
    apply cocycle_ext; intro u v huv hmem
    have hu : f.toFun u = g.toFun u := hfg u (by
      exact (K.downward [u] [u, v] hmem (by simp) (by simp [strictlySorted]) (by simp)))
    have hv : f.toFun v = g.toFun v := hfg v (by
      exact (K.downward [v] [u, v] hmem (by simp) (by simp [strictlySorted]) (by simp)))
    dsimp [nerveData, cocyclePullback]
    simp only [hu, hv]
  empty_unique := fun n =>
    ⟨⟨{ val := fun _ _ _ h => Bool.noConfusion h
        cocycle := fun _ _ _ _ _ h => Bool.noConfusion h }⟩,
     fun a b => cocycle_ext (fun _ _ _ h => Bool.noConfusion h)⟩
  point_unique :=
    ⟨⟨{ val := fun u v huv _ => absurd huv (by omega)
        cocycle := fun u v _ huv _ _ => absurd huv (by omega) }⟩,
     fun a b => cocycle_ext (fun u v huv _ => absurd huv (by omega))⟩
  glue := fun K₁ K₂ => by
    constructor
    · intro c₁ c₂ h
      have h1 : cocyclePullback (unionInl K₁ K₂) c₁ = cocyclePullback (unionInl K₁ K₂) c₂ :=
        congrArg (fun p => p.1.1) h
      have h2 : cocyclePullback (unionInr K₁ K₂) c₁ = cocyclePullback (unionInr K₁ K₂) c₂ :=
        congrArg (fun p => p.1.2) h
      apply cocycle_ext; intro u v huv hmem
      simp only [union, Bool.or_eq_true] at hmem
      rcases hmem with hm1 | hm2
      · have := congrFun (congrFun (congrFun (congrFun (congrArg Cocycle.val h1) u) v) huv) hm1
        dsimp [cocyclePullback, unionInl, subIncl] at this
        rw [dif_pos huv, dif_pos huv] at this
        exact this
      · have := congrFun (congrFun (congrFun (congrFun (congrArg Cocycle.val h2) u) v) huv) hm2
        dsimp [cocyclePullback, unionInr, subIncl] at this
        rw [dif_pos huv, dif_pos huv] at this
        exact this
    · rintro ⟨⟨c₁, c₂⟩, hcompat⟩
      have hagree : ∀ u v huv hm1 hm2, c₁.val u v huv hm1 = c₂.val u v huv hm2 := by
        intro u v huv hm1 hm2
        have hmi : (inter K₁ K₂).mem [u, v] = true := by simp [inter, hm1, hm2]
        have := congrFun (congrFun (congrFun (congrFun (congrArg Cocycle.val hcompat) u) v) huv) hmi
        dsimp [nerveData, cocyclePullback, interLeft, interRight, subIncl] at this
        rw [dif_pos huv, dif_pos huv] at this
        exact this
      let c : Cocycle G (union K₁ K₂) :=
        { val := fun u v huv hmem =>
            if hm1 : K₁.mem [u, v] = true then c₁.val u v huv hm1
            else c₂.val u v huv (by
              simp only [union, Bool.or_eq_true] at hmem
              exact hmem.resolve_left hm1)
          cocycle := fun u v w huv hvw hmem => by
            simp only [union, Bool.or_eq_true] at hmem
            rcases hmem with hm1 | hm2
            · have h12 := mem_pair_of_mem_triple_01 huv hm1
              have h23 := mem_pair_of_mem_triple_12 hvw hm1
              have h13 := mem_pair_of_mem_triple_02 huv hvw hm1
              simp only [dif_pos h12, dif_pos h23, dif_pos h13]
              exact c₁.cocycle u v w huv hvw hm1
            · have h12 := mem_pair_of_mem_triple_01 huv hm2
              have h23 := mem_pair_of_mem_triple_12 hvw hm2
              have h13 := mem_pair_of_mem_triple_02 huv hvw hm2
              have e12 : (if hm : K₁.mem [u, v] = true then c₁.val u v huv hm else c₂.val u v huv h12) =
                  c₂.val u v huv h12 := by
                split
                · exact hagree u v huv _ h12
                · rfl
              have e23 : (if hm : K₁.mem [v, w] = true then c₁.val v w hvw hm else c₂.val v w hvw h23) =
                  c₂.val v w hvw h23 := by
                split
                · exact hagree v w hvw _ h23
                · rfl
              have e13 : (if hm : K₁.mem [u, w] = true then c₁.val u w (Nat.lt_trans huv hvw) hm
                  else c₂.val u w (Nat.lt_trans huv hvw) h13) =
                  c₂.val u w (Nat.lt_trans huv hvw) h13 := by
                split
                · exact hagree u w (Nat.lt_trans huv hvw) _ h13
                · rfl
              rw [e12, e23, e13]
              exact c₂.cocycle u v w huv hvw hm2 }
      refine ⟨c, Subtype.ext (Prod.ext ?_ ?_)⟩
      · apply cocycle_ext; intro u v huv hm1
        dsimp [nerveData, cocyclePullback, unionInl, subIncl, c]
        rw [dif_pos huv, dif_pos hm1]
      · apply cocycle_ext; intro u v huv hm2
        dsimp [nerveData, cocyclePullback, unionInr, subIncl, c]
        rw [dif_pos huv]
        split
        · exact hagree u v huv _ hm2
        · rfl
  collapse_bij := fun d hd k => by
    constructor
    · -- Injective
      intro c₁ c₂ h
      have hval : ∀ u v huv (hm : (horn d k).mem [u, v] = true),
          c₁.val u v huv (mem_stdSimplex_pair u v huv) =
          c₂.val u v huv (mem_stdSimplex_pair u v huv) := by
        intro u v huv hm
        have := congrFun (congrFun (congrFun (congrFun (congrArg Cocycle.val h) u) v) huv) hm
        dsimp [nerveData, cocyclePullback, hornIncl, subIncl] at this
        rw [dif_pos huv, dif_pos huv] at this
        exact this
      apply cocycle_ext; intro u v huv hmem
      by_cases hd3 : 3 ≤ d
      · exact hval u v huv (mem_horn_pair_of_ge3 hd3 k u v huv)
      · have hd2 : d = 2 := by omega
        subst hd2
        by_cases hkuv : k = u ∨ k = v
        · exact hval u v huv (mem_horn2_pair huv hkuv)
        · -- u, v, k are the 3 distinct elements of Fin 3
          have h0 : (⟨0, by omega⟩ : Fin 3).val < (⟨1, by omega⟩ : Fin 3).val := Nat.zero_lt_one
          have h1 : (⟨1, by omega⟩ : Fin 3).val < (⟨2, by omega⟩ : Fin 3).val := Nat.one_lt_two
          have hc1 := c₁.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ h0 h1 (mem_stdSimplex_triple _ _ _ h0 h1)
          have hc2 := c₂.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ h0 h1 (mem_stdSimplex_triple _ _ _ h0 h1)
          have hk_cases : k = ⟨0, by omega⟩ ∨ k = ⟨1, by omega⟩ ∨ k = ⟨2, by omega⟩ := by
            have := k.isLt; rcases k with ⟨kv, _⟩; (rcases (show kv = 0 ∨ kv = 1 ∨ kv = 2 by omega) with rfl | rfl | rfl) <;> simp
          rcases u with ⟨uv, huvlt⟩; rcases v with ⟨vv, hvvlt⟩
          dsimp only at huv
          rcases hk_cases with rfl | rfl | rfl
          · have hu : uv = 1 := by
              have hne : uv ≠ 0 := fun h0 => hkuv (Or.inl (Fin.ext h0.symm))
              omega
            have hv : vv = 2 := by omega
            subst hu; subst hv
            have e01 := hval ⟨0, by omega⟩ ⟨1, by omega⟩ h0 (mem_horn2_pair h0 (Or.inl rfl))
            have e02 := hval ⟨0, by omega⟩ ⟨2, by omega⟩ Nat.zero_lt_two (mem_horn2_pair Nat.zero_lt_two (Or.inl rfl))
            rw [e01, e02] at hc1
            exact mul_left_cancel (hc1.trans hc2.symm)
          · have hu : uv = 0 := by
              have hne : uv ≠ 1 := fun h1 => hkuv (Or.inl (Fin.ext h1.symm))
              omega
            have hv : vv = 2 := by
              have hne : vv ≠ 1 := fun h1 => hkuv (Or.inr (Fin.ext h1.symm))
              omega
            subst hu; subst hv
            have e01 := hval ⟨0, by omega⟩ ⟨1, by omega⟩ h0 (mem_horn2_pair h0 (Or.inr rfl))
            have e12 := hval ⟨1, by omega⟩ ⟨2, by omega⟩ h1 (mem_horn2_pair h1 (Or.inl rfl))
            rw [← hc1, ← hc2, e01, e12]
          · have hv : vv = 1 := by
              have hne : vv ≠ 2 := fun h2 => hkuv (Or.inr (Fin.ext h2.symm))
              omega
            have hu : uv = 0 := by omega
            subst hu; subst hv
            have e12 := hval ⟨1, by omega⟩ ⟨2, by omega⟩ h1 (mem_horn2_pair h1 (Or.inr rfl))
            have e02 := hval ⟨0, by omega⟩ ⟨2, by omega⟩ Nat.zero_lt_two (mem_horn2_pair Nat.zero_lt_two (Or.inr rfl))
            rw [e12, e02] at hc1
            exact mul_right_cancel (hc1.trans hc2.symm)
    · -- Surjective
      intro c
      by_cases hd3 : 3 ≤ d
      · let c' : Cocycle G (stdSimplex d) :=
          { val := fun u v huv _ => c.val u v huv (mem_horn_pair_of_ge3 hd3 k u v huv)
            cocycle := fun u v w huv hvw _ => by
              by_cases hd4 : 4 ≤ d
              · exact c.cocycle u v w huv hvw (mem_horn_triple_of_ge4 hd4 k u v w huv hvw)
              · have hd3eq : d = 3 := by omega
                subst hd3eq
                by_cases hk : k = u ∨ k = v ∨ k = w
                · exact c.cocycle u v w huv hvw (mem_horn3_triple_of_contains huv hvw hk)
                · -- k is the 4th vertex of Fin 4; use the 3 triangles containing k
                  have hne_u : k.val ≠ u.val := fun h => hk (Or.inl (Fin.ext h))
                  have hne_v : k.val ≠ v.val := fun h => hk (Or.inr (Or.inl (Fin.ext h)))
                  have hne_w : k.val ≠ w.val := fun h => hk (Or.inr (Or.inr (Fin.ext h)))
                  by_cases hku : k.val < u.val
                  · have t1 := c.cocycle k u v hku huv (mem_horn3_triple_of_contains hku huv (Or.inl rfl))
                    have t2 := c.cocycle k v w (Nat.lt_trans hku huv) hvw (mem_horn3_triple_of_contains (Nat.lt_trans hku huv) hvw (Or.inl rfl))
                    have t3 := c.cocycle k u w hku (Nat.lt_trans huv hvw) (mem_horn3_triple_of_contains hku (Nat.lt_trans huv hvw) (Or.inl rfl))
                    apply mul_left_cancel (a := c.val k u hku (mem_horn_pair_of_ge3 (Nat.le_refl 3) k k u hku))
                    rw [← mul_assoc, t1, t2, t3]
                  · by_cases hkv : k.val < v.val
                    · have huk : u.val < k.val := by omega
                      have t1 := c.cocycle u k v huk hkv (mem_horn3_triple_of_contains huk hkv (Or.inr (Or.inl rfl)))
                      have t2 := c.cocycle k v w hkv hvw (mem_horn3_triple_of_contains hkv hvw (Or.inl rfl))
                      have t3 := c.cocycle u k w huk (Nat.lt_trans hkv hvw) (mem_horn3_triple_of_contains huk (Nat.lt_trans hkv hvw) (Or.inr (Or.inl rfl)))
                      rw [← t1, mul_assoc, t2, t3]
                    · by_cases hkw : k.val < w.val
                      · have hvk : v.val < k.val := by omega
                        have t1 := c.cocycle u v k huv hvk (mem_horn3_triple_of_contains huv hvk (Or.inr (Or.inr rfl)))
                        have t2 := c.cocycle v k w hvk hkw (mem_horn3_triple_of_contains hvk hkw (Or.inr (Or.inl rfl)))
                        have t3 := c.cocycle u k w (Nat.lt_trans huv hvk) hkw (mem_horn3_triple_of_contains (Nat.lt_trans huv hvk) hkw (Or.inr (Or.inl rfl)))
                        rw [← t2, ← mul_assoc, t1, t3]
                      · have hwk : w.val < k.val := by omega
                        have t1 := c.cocycle u v k huv (Nat.lt_trans hvw hwk) (mem_horn3_triple_of_contains huv (Nat.lt_trans hvw hwk) (Or.inr (Or.inr rfl)))
                        have t2 := c.cocycle v w k hvw hwk (mem_horn3_triple_of_contains hvw hwk (Or.inr (Or.inr rfl)))
                        have t3 := c.cocycle u w k (Nat.lt_trans huv hvw) hwk (mem_horn3_triple_of_contains (Nat.lt_trans huv hvw) hwk (Or.inr (Or.inr rfl)))
                        apply mul_right_cancel (b := c.val w k hwk (mem_horn_pair_of_ge3 (Nat.le_refl 3) k w k hwk))
                        rw [mul_assoc, t2, t1, t3] }
        refine ⟨c', cocycle_ext (fun u v huv hmem => ?_)⟩
        dsimp [nerveData, cocyclePullback, hornIncl, subIncl, c']
        rw [dif_pos huv]
      · have hd2 : d = 2 := by omega
        subst hd2
        let e01 : G :=
          if hm : (horn 2 k).mem [⟨0, by omega⟩, ⟨1, by omega⟩] = true then
            c.val ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) hm
          else
            c.val ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) (by
              have hk2 : k = ⟨2, by omega⟩ := by
                rcases k with ⟨kv, hkv⟩
                rcases (show kv = 0 ∨ kv = 1 ∨ kv = 2 by omega) with rfl | rfl | rfl
                · exact absurd (mem_horn2_pair (k := ⟨0, by omega⟩) (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩) Nat.zero_lt_one (Or.inl rfl)) hm
                · exact absurd (mem_horn2_pair (k := ⟨1, by omega⟩) (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩) Nat.zero_lt_one (Or.inr rfl)) hm
                · rfl
              rw [hk2]; exact mem_horn2_pair (by decide) (Or.inr rfl)) *
            (c.val ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) (by
              have hk2 : k = ⟨2, by omega⟩ := by
                rcases k with ⟨kv, hkv⟩
                rcases (show kv = 0 ∨ kv = 1 ∨ kv = 2 by omega) with rfl | rfl | rfl
                · exact absurd (mem_horn2_pair (k := ⟨0, by omega⟩) (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩) Nat.zero_lt_one (Or.inl rfl)) hm
                · exact absurd (mem_horn2_pair (k := ⟨1, by omega⟩) (u := ⟨0, by omega⟩) (v := ⟨1, by omega⟩) Nat.zero_lt_one (Or.inr rfl)) hm
                · rfl
              rw [hk2]; exact mem_horn2_pair (by decide) (Or.inr rfl)))⁻¹
        let e12 : G :=
          if hm : (horn 2 k).mem [⟨1, by omega⟩, ⟨2, by omega⟩] = true then
            c.val ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) hm
          else
            (c.val ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide) (by
              have hk0 : k = ⟨0, by omega⟩ := by
                rcases k with ⟨kv, hkv⟩
                rcases (show kv = 0 ∨ kv = 1 ∨ kv = 2 by omega) with rfl | rfl | rfl
                · rfl
                · exact absurd (mem_horn2_pair (k := ⟨1, by omega⟩) (u := ⟨1, by omega⟩) (v := ⟨2, by omega⟩) Nat.one_lt_two (Or.inl rfl)) hm
                · exact absurd (mem_horn2_pair (k := ⟨2, by omega⟩) (u := ⟨1, by omega⟩) (v := ⟨2, by omega⟩) Nat.one_lt_two (Or.inr rfl)) hm
              rw [hk0]; exact mem_horn2_pair (by decide) (Or.inl rfl)))⁻¹ *
            c.val ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) (by
              have hk0 : k = ⟨0, by omega⟩ := by
                rcases k with ⟨kv, hkv⟩
                rcases (show kv = 0 ∨ kv = 1 ∨ kv = 2 by omega) with rfl | rfl | rfl
                · rfl
                · exact absurd (mem_horn2_pair (k := ⟨1, by omega⟩) (u := ⟨1, by omega⟩) (v := ⟨2, by omega⟩) Nat.one_lt_two (Or.inl rfl)) hm
                · exact absurd (mem_horn2_pair (k := ⟨2, by omega⟩) (u := ⟨1, by omega⟩) (v := ⟨2, by omega⟩) Nat.one_lt_two (Or.inr rfl)) hm
              rw [hk0]; exact mem_horn2_pair (by decide) (Or.inl rfl))
        let e02 : G :=
          if hm : (horn 2 k).mem [⟨0, by omega⟩, ⟨2, by omega⟩] = true then
            c.val ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) hm
          else e01 * e12
        have hcoc : e01 * e12 = e02 := by
          rcases k with ⟨kv, hkv⟩
          rcases (show kv = 0 ∨ kv = 1 ∨ kv = 2 by omega) with rfl | rfl | rfl
          · have hm01 : (horn 2 ⟨0, by omega⟩).mem [⟨0, by omega⟩, ⟨1, by omega⟩] = true := rfl
            have hm02 : (horn 2 ⟨0, by omega⟩).mem [⟨0, by omega⟩, ⟨2, by omega⟩] = true := rfl
            have hm12 : (horn 2 ⟨0, by omega⟩).mem [⟨1, by omega⟩, ⟨2, by omega⟩] = false := rfl
            dsimp only [e01, e12, e02]
            simp only [dif_pos hm01, dif_pos hm02, hm12, Bool.false_eq_true, ↓reduceDIte]
            rw [mul_inv_cancel_left]
          · have hm01 : (horn 2 ⟨1, by omega⟩).mem [⟨0, by omega⟩, ⟨1, by omega⟩] = true := rfl
            have hm12 : (horn 2 ⟨1, by omega⟩).mem [⟨1, by omega⟩, ⟨2, by omega⟩] = true := rfl
            have hm02 : (horn 2 ⟨1, by omega⟩).mem [⟨0, by omega⟩, ⟨2, by omega⟩] = false := rfl
            dsimp only [e01, e12, e02]
            simp only [dif_pos hm01, dif_pos hm12, hm02, Bool.false_eq_true, ↓reduceDIte]
          · have hm12 : (horn 2 ⟨2, by omega⟩).mem [⟨1, by omega⟩, ⟨2, by omega⟩] = true := rfl
            have hm02 : (horn 2 ⟨2, by omega⟩).mem [⟨0, by omega⟩, ⟨2, by omega⟩] = true := rfl
            have hm01 : (horn 2 ⟨2, by omega⟩).mem [⟨0, by omega⟩, ⟨1, by omega⟩] = false := rfl
            dsimp only [e01, e12, e02]
            simp only [dif_pos hm12, dif_pos hm02, hm01, Bool.false_eq_true, ↓reduceDIte]
            rw [inv_mul_cancel_right]
        let c' : Cocycle G (stdSimplex 2) :=
          { val := fun u v huv _ =>
              if u.val = 0 ∧ v.val = 1 then e01
              else if u.val = 1 ∧ v.val = 2 then e12
              else e02
            cocycle := fun u v w huv hvw _ => by
              have hu : u.val = 0 := by omega
              have hv : v.val = 1 := by omega
              have hw : w.val = 2 := by omega
              simp only [hu, hv, hw, true_and, and_true, Nat.zero_ne_one, false_and, ↓reduceIte,
                Nat.reduceEqDiff]
              exact hcoc }
        refine ⟨c', cocycle_ext (fun u v huv hmem => ?_)⟩
        dsimp [nerveData, cocyclePullback, hornIncl, subIncl, c']
        rw [if_pos huv]
        rcases u with ⟨uv, huvlt⟩; rcases v with ⟨vv, hvvlt⟩
        dsimp only at huv
        (rcases (show uv = 0 ∨ uv = 1 ∨ uv = 2 by omega) with rfl | rfl | rfl) <;>
          (rcases (show vv = 0 ∨ vv = 1 ∨ vv = 2 by omega) with rfl | rfl | rfl) <;>
          try omega
        · simp only [Nat.zero_lt_one, ↓reduceIte, true_and, e01, dif_pos hmem]
        · simp only [Nat.zero_lt_two, ↓reduceIte, true_and, Nat.reduceEqDiff, Nat.zero_ne_one, false_and, e02, dif_pos hmem]
        · simp only [Nat.one_lt_two, ↓reduceIte, Nat.one_ne_zero, false_and, true_and, e12, dif_pos hmem]

private lemma nerveEdgeEval_bijective (G : Type) [Group G] :
    Function.Bijective (nerveEdgeEval G) := by
  constructor
  · intro c₁ c₂ h
    apply cocycle_ext; intro u v huv hmem
    rcases u with ⟨uv, _⟩; rcases v with ⟨vv, _⟩
    dsimp only at huv
    have hu : uv = 0 := by omega
    have hv : vv = 1 := by omega
    subst hu; subst hv
    exact h
  · intro g
    refine ⟨{ val := fun _ _ _ _ => g
              cocycle := fun u v w huv hvw _ => by omega }, rfl⟩

private lemma nerve_collapse_surj_le1 (G : Type) [Group G] (d : Nat) (hd : d ≤ 1) (k : Fin (d + 1)) :
    Function.Surjective ((nerveData G).map (hornIncl d k)) := by
  intro c
  refine ⟨{ val := fun _ _ _ _ => 1
            cocycle := fun u v w huv hvw _ => by omega }, ?_⟩
  apply cocycle_ext; intro u v huv hmem
  exfalso
  simp only [horn, List.isEmpty_cons, Bool.not_false, Bool.true_and, List.length_cons,
    List.length_nil, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hmem
  omega

/-! ### 3. Part 2: Elementary collapse invariance -/

private def imgComplex {n d : Nat} {K : SimplicialComplex n}
    (f : SimplicialMap (stdSimplex d) K) (hstrict : ∀ i j : Fin (d + 1), i.val < j.val → (f.toFun i).val < (f.toFun j).val) :
    SimplicialComplex n where
  mem := fun s => !s.isEmpty && strictlySorted s && s.all (fun x => (List.finRange (d + 1)).any (fun i => f.toFun i == x))
  valid := fun s h => by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    exact h.1
  downward := fun s t ht hne hsort hsub => by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true] at ht ⊢
    exact ⟨⟨hne, hsort⟩, fun x hx => ht.2 x (hsub x hx)⟩

private lemma strictlySorted_map_strict {n d : Nat} {g : Fin (d + 1) → Fin n}
    (hstrict : ∀ i j : Fin (d + 1), i.val < j.val → (g i).val < (g j).val) :
    ∀ l : List (Fin (d + 1)), strictlySorted l = true → strictlySorted (l.map g) = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a tl ih =>
    cases tl with
    | nil => intro _; rfl
    | cons b rest =>
      intro h
      simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.map, strictlySorted, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hstrict a b h.1, ih h.2⟩

private lemma dedupAdj_map_strict {n d : Nat} {g : Fin (d + 1) → Fin n}
    (hstrict : ∀ i j : Fin (d + 1), i.val < j.val → (g i).val < (g j).val) :
    ∀ l : List (Fin (d + 1)), strictlySorted l = true → dedupAdj (l.map g) = l.map g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a tl ih =>
    cases tl with
    | nil => intro _; rfl
    | cons b rest =>
      intro h
      simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hne : g a ≠ g b := fun heq => Nat.lt_irrefl _ (heq ▸ hstrict a b h.1)
      simp only [List.map, dedupAdj, if_neg hne]
      exact congrArg (g a :: ·) (ih h.2)

private lemma mem_imgComplex_iff {n d : Nat} {K : SimplicialComplex n}
    (f : SimplicialMap (stdSimplex d) K)
    (hstrict : ∀ i j : Fin (d + 1), i.val < j.val → (f.toFun i).val < (f.toFun j).val)
    (s : List (Fin n)) :
    (imgComplex f hstrict).mem s = true ↔
      ∃ t, (stdSimplex d).mem t = true ∧ t.map f.toFun = s := by
  constructor
  · intro hs
    simp only [imgComplex, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, List.any_eq_true, beq_iff_eq] at hs
    have hlift : ∀ l : List (Fin n), strictlySorted l = true →
        (∀ x ∈ l, ∃ i : Fin (d + 1), f.toFun i = x) →
        ∃ t : List (Fin (d + 1)), strictlySorted t = true ∧ t.map f.toFun = l := by
      intro l
      induction l with
      | nil => intro _ _; exact ⟨[], rfl, rfl⟩
      | cons x xs ih =>
        intro hxs hex
        rcases hex x (List.mem_cons_self ..) with ⟨i, hi⟩
        have hxs_sort : strictlySorted xs = true := by
          cases xs with | nil => rfl | cons _ _ => simp only [strictlySorted, Bool.and_eq_true] at hxs; exact hxs.2
        rcases ih hxs_sort (fun y hy => hex y (List.mem_cons_of_mem x hy)) with ⟨ts, hts_sort, hts_map⟩
        refine ⟨i :: ts, ?_, by simp [hi, hts_map]⟩
        cases ts with
        | nil => rfl
        | cons j js =>
          simp only [List.map_cons] at hts_map
          have hxj : x.val < (f.toFun j).val := by
            cases xs with
            | nil => simp at hts_map
            | cons y ys =>
              have hy : f.toFun j = y := (List.cons.inj hts_map).1
              simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hxs
              rw [hy]; exact hxs.1
          have hij : i.val < j.val := by
            by_contra hle
            have hji : j.val ≤ i.val := Nat.not_lt.mp hle
            rcases Nat.eq_or_lt_of_le hji with heq | hlt
            · have : j = i := Fin.ext heq
              rw [this, hi] at hxj; exact Nat.lt_irrefl _ hxj
            · have := hstrict j i hlt
              rw [hi] at this; omega
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hij, hts_sort⟩
    rcases hlift s hs.1.2 (fun x hx => by
      rcases hs.2 x hx with ⟨i, _, hi⟩; exact ⟨i, hi⟩) with ⟨t, hts, htm⟩
    refine ⟨t, ?_, htm⟩
    simp only [stdSimplex, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    exact ⟨fun ht0 => hs.1.1 (by rw [← htm, ht0]; rfl), hts⟩
  · rintro ⟨t, ht, rfl⟩
    have hvalid := (stdSimplex d).valid t ht
    simp only [imgComplex, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, List.any_eq_true, beq_iff_eq]
    refine ⟨⟨by cases t with | nil => exact absurd rfl hvalid.1 | cons _ _ => simp,
      strictlySorted_map_strict hstrict t hvalid.2⟩, fun x hx => ?_⟩
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact ⟨i, List.mem_finRange i, rfl⟩

private lemma elementary_collapse_bij (F : SimplicialData) (hF : IsGroupSheaf F)
    (n d : Nat) (hd : 2 ≤ d) (k : Fin (d + 1)) (K L : SimplicialComplex n)
    (f : SimplicialMap (stdSimplex d) K) (h : IsElementaryCollapse d k K L f) :
    Function.Bijective (F.map (subIncl L K h.1)) := by
  rcases h with ⟨hsubLK, hstrict, hKunion, hLinter⟩
  let Img := imgComplex f hstrict
  have hK_eq : K = union L Img := by
    cases K with
    | mk memK validK downK =>
      dsimp only [union]
      congr 1; funext s
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Img, mem_imgComplex_iff f hstrict]
      exact hKunion s
  -- Build isomorphism stdSimplex d ≃ Img and horn d k ≃ inter L Img
  have hfinj : Function.Injective f.toFun := fun i j hij => by
    by_contra hne
    have hne' : i.val ≠ j.val := fun heq => hne (Fin.ext heq)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · exact Nat.lt_irrefl _ (hij ▸ hstrict i j hlt)
    · exact Nat.lt_irrefl _ (hij ▸ hstrict j i hgt)
  let fImg : SimplicialMap (stdSimplex d) Img :=
    { toFun := f.toFun
      mono := f.mono
      map_mem := fun s hs => by
        rw [dedupAdj_map_strict hstrict s ((stdSimplex d).valid s hs).2,
            mem_imgComplex_iff f hstrict]
        exact ⟨s, hs, rfl⟩ }
  -- Inverse map Img → stdSimplex d: sends x to the largest i with f(i) ≤ x (or 0)
  let go : (m : Nat) → m ≤ d + 1 → Fin n → Fin (d + 1) := fun m =>
    Nat.rec (motive := fun k => k ≤ d + 1 → Fin n → Fin (d + 1))
      (fun _ _ => ⟨0, Nat.zero_lt_succ d⟩)
      (fun m ih hm x => if (f.toFun ⟨m, hm⟩).val ≤ x.val then ⟨m, hm⟩ else ih (Nat.le_of_succ_le hm) x)
      m
  let invFun : Fin n → Fin (d + 1) := go (d + 1) (Nat.le_refl _)
  have hinv_le : ∀ (m : Nat) (hm : m ≤ d + 1) (x y : Fin n), x.val ≤ y.val →
      (go m hm x).val ≤ (go m hm y).val := by
    intro m
    induction m with
    | zero => intro _ _ _ _; exact Nat.le_refl 0
    | succ m ih =>
      intro hm x y hxy
      dsimp only [go]
      by_cases hx : (f.toFun ⟨m, hm⟩).val ≤ x.val
      · have hy : (f.toFun ⟨m, hm⟩).val ≤ y.val := Nat.le_trans hx hxy
        rw [if_pos hx, if_pos hy]; exact Nat.le_refl _
      · rw [if_neg hx]
        by_cases hy : (f.toFun ⟨m, hm⟩).val ≤ y.val
        · rw [if_pos hy]
          have hbound : ∀ (r : Nat) (hr : r ≤ d + 1), (go r hr x).val ≤ r := by
            intro r
            induction r with
            | zero => intro _; exact Nat.zero_le 0
            | succ r ihr =>
              intro hr; dsimp only [go]
              split
              · exact Nat.le_succ r
              · exact Nat.le_trans (ihr _) (Nat.le_succ r)
          exact hbound m (Nat.le_of_succ_le hm)
        · rw [if_neg hy]
          exact ih (Nat.le_of_succ_le hm) x y hxy
  have hinv_f : ∀ i : Fin (d + 1), invFun (f.toFun i) = i := by
    intro i
    have hgo : ∀ (m : Nat) (hm : m ≤ d + 1), i.val < m → go m hm (f.toFun i) = i := by
      intro m
      induction m with
      | zero => intro _ hi; omega
      | succ m ih =>
        intro hm hi
        dsimp only [go]
        by_cases heq : m = i.val
        · have hfi : (⟨m, hm⟩ : Fin (d + 1)) = i := Fin.ext heq
          rw [hfi, if_pos (Nat.le_refl _)]
        · have hlt : i.val < m := by omega
          have hnot : ¬ (f.toFun ⟨m, hm⟩).val ≤ (f.toFun i).val :=
            Nat.not_le_of_gt (hstrict i ⟨m, hm⟩ (by dsimp only; omega))
          rw [if_neg hnot]
          exact ih (Nat.le_of_succ_le hm) hlt
    exact hgo (d + 1) (Nat.le_refl _) i.isLt
  have hinv_map : ∀ t : List (Fin (d + 1)), (t.map f.toFun).map invFun = t := by
    intro t
    induction t with
    | nil => rfl
    | cons a tl ih => simp [hinv_f a, ih]
  let gImg : SimplicialMap Img (stdSimplex d) :=
    { toFun := invFun
      mono := fun x y hxy => hinv_le (d + 1) (Nat.le_refl _) x y hxy
      map_mem := fun s hs => by
        rcases (mem_imgComplex_iff f hstrict s).mp hs with ⟨t, ht, rfl⟩
        rw [hinv_map t]
        have hdedup : dedupAdj t = t := by
          have := (SimplicialMap.id (stdSimplex d)).map_mem t ht
          have hmapid : ∀ l : List (Fin (d + 1)), l.map (fun x => x) = l := List.map_id
          rw [SimplicialMap.id, hmapid] at this
          have hstrict_id : ∀ l : List (Fin (d + 1)), strictlySorted l = true → dedupAdj l = l := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons a tl ih =>
              cases tl with
              | nil => intro _; rfl
              | cons b rest =>
                intro h; simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
                have hne : a ≠ b := fun heq => Nat.lt_irrefl _ (heq ▸ h.1)
                simp only [dedupAdj, if_neg hne]; exact congrArg (a :: ·) (ih h.2)
          exact hstrict_id t ((stdSimplex d).valid t ht).2
        rw [hdedup]
        exact ht }
  let fHorn : SimplicialMap (horn d k) (inter L Img) :=
    { toFun := f.toFun
      mono := f.mono
      map_mem := fun s hs => by
        rw [dedupAdj_map_strict hstrict s ((horn d k).valid s hs).2]
        simp only [inter, Bool.and_eq_true, Img, mem_imgComplex_iff f hstrict]
        exact (hLinter _).mpr ⟨s, hs, rfl⟩ }
  let gHorn : SimplicialMap (inter L Img) (horn d k) :=
    { toFun := invFun
      mono := fun x y hxy => hinv_le (d + 1) (Nat.le_refl _) x y hxy
      map_mem := fun s hs => by
        simp only [inter, Bool.and_eq_true, Img, mem_imgComplex_iff f hstrict] at hs
        rcases (hLinter s).mp hs with ⟨t, ht, rfl⟩
        rw [hinv_map t]
        have hstrict_id : ∀ l : List (Fin (d + 1)), strictlySorted l = true → dedupAdj l = l := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons a tl ih =>
            cases tl with
            | nil => intro _; rfl
            | cons b rest =>
              intro h; simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
              have hne : a ≠ b := fun heq => Nat.lt_irrefl _ (heq ▸ h.1)
              simp only [dedupAdj, if_neg hne]; exact congrArg (a :: ·) (ih h.2)
        rw [hstrict_id t ((horn d k).valid t ht).2]
        exact ht }
  -- F.map (interRight L Img) is bijective!
  have hcomp_right : ∀ s : F.sec Img,
      F.map fHorn (F.map (interRight L Img) s) = F.map (hornIncl d k) (F.map fImg s) := by
    intro s
    rw [← hF.map_comp, ← hF.map_comp]
    apply hF.map_congr; intro _ _; rfl
  have hfImg_bij : Function.Bijective (F.map fImg) := by
    refine ⟨fun s₁ s₂ heq => ?_, fun t => ⟨F.map gImg t, ?_⟩⟩
    · have h1 := congrArg (F.map gImg) heq
      rw [← hF.map_comp, ← hF.map_comp] at h1
      have hid : ∀ s : F.sec Img, F.map (SimplicialMap.comp fImg gImg) s = s := fun s => by
        apply map_eq_of_id hF; intro x hx
        rcases (mem_imgComplex_iff f hstrict [x]).mp hx with ⟨t, ht, htm⟩
        cases t with
        | nil => simp at htm
        | cons i tl =>
          cases tl with
          | nil =>
            have hxi : f.toFun i = x := (List.cons.inj htm).1
            dsimp [SimplicialMap.comp, fImg, gImg, SimplicialMap.id]
            rw [← hxi, hinv_f i]
          | cons _ _ => simp at htm
      rw [hid, hid] at h1; exact h1
    · rw [← hF.map_comp]
      apply map_eq_of_id hF; intro i _; exact hinv_f i
  have hfHorn_bij : Function.Bijective (F.map fHorn) := by
    refine ⟨fun s₁ s₂ heq => ?_, fun t => ⟨F.map gHorn t, ?_⟩⟩
    · have h1 := congrArg (F.map gHorn) heq
      rw [← hF.map_comp, ← hF.map_comp] at h1
      have hid : ∀ s : F.sec (inter L Img), F.map (SimplicialMap.comp fHorn gHorn) s = s := fun s => by
        apply map_eq_of_id hF; intro x hx
        simp only [inter, Bool.and_eq_true, Img, mem_imgComplex_iff f hstrict] at hx
        rcases hx.2 with ⟨t, ht, htm⟩
        cases t with
        | nil => simp at htm
        | cons i tl =>
          cases tl with
          | nil =>
            have hxi : f.toFun i = x := (List.cons.inj htm).1
            dsimp [SimplicialMap.comp, fHorn, gHorn, SimplicialMap.id]
            rw [← hxi, hinv_f i]
          | cons _ _ => simp at htm
      rw [hid, hid] at h1; exact h1
    · rw [← hF.map_comp]
      apply map_eq_of_id hF; intro i _; exact hinv_f i
  have hright_bij : Function.Bijective (F.map (interRight L Img)) := by
    have hbij_comp : Function.Bijective (fun s => F.map fHorn (F.map (interRight L Img) s)) := by
      have : (fun s => F.map fHorn (F.map (interRight L Img) s)) =
          (fun s => F.map (hornIncl d k) (F.map fImg s)) := funext hcomp_right
      rw [this]
      exact (hF.collapse_bij d hd k).comp hfImg_bij
    exact ⟨fun s₁ s₂ heq => hbij_comp.1 (congrArg (F.map fHorn) heq),
      fun t => by
        rcases hbij_comp.2 (F.map fHorn t) with ⟨s, hs⟩
        exact ⟨s, hfHorn_bij.1 hs⟩⟩
  -- Now use F.glue L Img and hK_eq via castK : union L Img ≃ K
  let castK : SimplicialMap (union L Img) K := subIncl _ _ (fun s hs => by rw [hK_eq]; exact hs)
  let castKInv : SimplicialMap K (union L Img) := subIncl _ _ (fun s hs => by rw [← hK_eq]; exact hs)
  have hcast_bij : Function.Bijective (F.map castK) :=
    ⟨fun s₁ s₂ h => by
        have h1 := congrArg (F.map castKInv) h
        rw [← hF.map_comp, ← hF.map_comp, map_eq_of_id hF _ (fun _ _ => rfl), map_eq_of_id hF _ (fun _ _ => rfl)] at h1
        exact h1,
      fun t => ⟨F.map castKInv t, by rw [← hF.map_comp]; exact map_eq_of_id hF _ (fun _ _ => rfl) t⟩⟩
  have hsub_eq : F.map (subIncl L K hsubLK) = (F.map (unionInl L Img)) ∘ (F.map castK) := by
    funext s; dsimp only [Function.comp_def]; rw [← hF.map_comp]; apply hF.map_congr; intro _ _; rfl
  rw [hsub_eq]
  refine Function.Bijective.comp ?_ hcast_bij
  have hglue := hF.glue L Img
  constructor
  · intro s₁ s₂ heq
    apply hglue.1
    apply Subtype.ext; apply Prod.ext
    · exact heq
    · apply hright_bij.1
      have h1 : F.map (interRight L Img) (F.map (unionInr L Img) s₁) =
          F.map (interLeft L Img) (F.map (unionInl L Img) s₁) := by
        rw [← hF.map_comp, ← hF.map_comp]; apply hF.map_congr; intro _ _; rfl
      have h2 : F.map (interRight L Img) (F.map (unionInr L Img) s₂) =
          F.map (interLeft L Img) (F.map (unionInl L Img) s₂) := by
        rw [← hF.map_comp, ← hF.map_comp]; apply hF.map_congr; intro _ _; rfl
      rw [h1, h2, heq]
  · intro sL
    rcases hright_bij.2 (F.map (interLeft L Img) sL) with ⟨sImg, hsImg⟩
    rcases hglue.2 ⟨(sL, sImg), hsImg.symm⟩ with ⟨s, hs⟩
    exact ⟨s, congrArg (fun p => p.1.1) hs⟩

/-! ### 4. Part 3: Reconstruction & Natural Equivalence -/

private def edgeMap {n : Nat} (K : SimplicialComplex n) (u v : Fin n)
    (huv : u.val < v.val) (hmem : K.mem [u, v] = true) : SimplicialMap (stdSimplex 1) K where
  toFun := fun i => if i.val = 0 then u else v
  mono := fun i j hij => by
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    dsimp only at hij
    (rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl) <;>
      (rcases (show jv = 0 ∨ jv = 1 by omega) with rfl | rfl) <;>
      first | omega | (simp; omega)
  map_mem := fun s hs => by
    have hvalid := (stdSimplex 1).valid s hs
    cases s with
    | nil => exact absurd rfl hvalid.1
    | cons a tl =>
      cases tl with
      | nil =>
        rcases a with ⟨av, hav⟩
        rcases (show av = 0 ∨ av = 1 by omega) with rfl | rfl
        · exact K.downward [u] [u, v] hmem (by simp) (by simp [strictlySorted]) (by simp)
        · exact K.downward [v] [u, v] hmem (by simp) (by simp [strictlySorted]) (by simp)
      | cons b rest =>
        cases rest with
        | nil =>
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hvalid
          have ha : a.val = 0 := by omega
          have hb : b.val = 1 := by omega
          have hne : u ≠ v := fun heq => Nat.lt_irrefl _ (heq ▸ huv)
          simp [List.map, ha, hb, dedupAdj, hne, hmem]
        | cons c _ =>
          have hsort := hvalid.2
          simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
          omega

private def triMap {n : Nat} (K : SimplicialComplex n) (u v w : Fin n)
    (huv : u.val < v.val) (hvw : v.val < w.val) (hmem : K.mem [u, v, w] = true) :
    SimplicialMap (stdSimplex 2) K where
  toFun := fun i => if i.val = 0 then u else if i.val = 1 then v else w
  mono := fun i j hij => by
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    dsimp only at hij
    (rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl) <;>
      (rcases (show jv = 0 ∨ jv = 1 ∨ jv = 2 by omega) with rfl | rfl | rfl) <;>
      first | omega | (simp; omega)
  map_mem := fun s hs => by
    have hvalid := (stdSimplex 2).valid s hs
    have hstrict : ∀ i j : Fin 3, i.val < j.val →
        ((if i.val = 0 then u else if i.val = 1 then v else w) : Fin n).val <
        ((if j.val = 0 then u else if j.val = 1 then v else w) : Fin n).val := by
      intro i j hij
      rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
      dsimp only at hij
      (rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl) <;>
        (rcases (show jv = 0 ∨ jv = 1 ∨ jv = 2 by omega) with rfl | rfl | rfl) <;>
        first | omega | (simp; omega)
    rw [dedupAdj_map_strict hstrict s hvalid.2]
    apply K.downward _ [u, v, w] hmem
      (by cases s with | nil => exact absurd rfl hvalid.1 | cons _ _ => simp)
      (strictlySorted_map_strict hstrict s hvalid.2)
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    rcases i with ⟨iv, hiv⟩
    (rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl) <;> simp

private lemma reconstruction_and_equiv (F : SimplicialData) (hF : IsGroupSheaf F) :
    ∃ (inst : Group (F.sec (stdSimplex 1))),
      (∀ (pt : F.sec (stdSimplex 0)),
        @One.one _ inst.toOne = F.map constToPoint pt) ∧
      (∀ (σ : F.sec (stdSimplex 2)),
        F.map edge02 σ = @HMul.hMul _ _ _ (@instHMul _ inst.toMul)
          (F.map edge01 σ) (F.map edge12 σ)) ∧
      (∃ (η : SheafHom F (@nerveData (F.sec (stdSimplex 1)) inst)),
        ∀ {n : Nat} (K : SimplicialComplex n), Function.Bijective (η.app K)) := by
  let G := F.sec (stdSimplex 1)
  have hpt : Nonempty (F.sec (stdSimplex 0)) := hF.point_unique.1
  let pt0 : F.sec (stdSimplex 0) := Classical.choice hpt
  let oneG : G := F.map constToPoint pt0
  have honeG : ∀ pt : F.sec (stdSimplex 0), oneG = F.map constToPoint pt := fun pt =>
    congrArg (F.map constToPoint) (hF.point_unique.2 pt0 pt)
  -- Helper: any two edges in Δ² sharing a vertex give a unique section of the corresponding horn
  -- Specifically, for k = 0, 1, 2:
  -- horn 2 1 = union (Im edge01) (Im edge12), so F.sec (stdSimplex 2) ≃ G × G via (edge01, edge12)
  have hpair_bij : ∀ (f₁ f₂ : SimplicialMap (stdSimplex 1) (stdSimplex 2)) (k : Fin 3),
      (∀ i j : Fin 2, i.val < j.val → (f₁.toFun i).val < (f₁.toFun j).val) →
      (∀ i j : Fin 2, i.val < j.val → (f₂.toFun i).val < (f₂.toFun j).val) →
      (∀ s, (horn 2 k).mem s = true ↔
        (∃ t, (stdSimplex 1).mem t = true ∧ t.map f₁.toFun = s) ∨
        (∃ t, (stdSimplex 1).mem t = true ∧ t.map f₂.toFun = s)) →
      (∃ v : Fin 3, ∀ s,
        ((∃ t, (stdSimplex 1).mem t = true ∧ t.map f₁.toFun = s) ∧
         (∃ t, (stdSimplex 1).mem t = true ∧ t.map f₂.toFun = s)) ↔ s = [v]) →
      Function.Bijective (fun σ : F.sec (stdSimplex 2) => (F.map f₁ σ, F.map f₂ σ)) := by
    intro f₁ f₂ k hs1 hs2 hunion hinter
    let K₁ := imgComplex f₁ hs1
    let K₂ := imgComplex f₂ hs2
    have hhorn_eq : horn 2 k = union K₁ K₂ := by
      cases hh : horn 2 k with
      | mk memH validH downH =>
        dsimp only [union]
        congr 1; funext s
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, K₁, K₂, mem_imgComplex_iff f₁ hs1, mem_imgComplex_iff f₂ hs2]
        have := hunion s
        rw [hh] at this
        exact this
    -- F.sec (inter K₁ K₂) is a singleton (isomorphic to stdSimplex 0)
    rcases hinter with ⟨v, hv⟩
    let ptToInter : SimplicialMap (stdSimplex 0) (inter K₁ K₂) :=
      { toFun := fun _ => v
        mono := fun _ _ _ => Nat.le_refl _
        map_mem := fun s hs => by
          have hvalid := (stdSimplex 0).valid s hs
          cases s with
          | nil => exact absurd rfl hvalid.1
          | cons a tl =>
            cases tl with
            | nil =>
              simp only [List.map, dedupAdj, inter, Bool.and_eq_true, K₁, K₂,
                mem_imgComplex_iff f₁ hs1, mem_imgComplex_iff f₂ hs2]
              exact (hv [v]).mpr rfl
            | cons b _ =>
              have hsort := hvalid.2
              simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
              omega }
    let interToPt : SimplicialMap (inter K₁ K₂) (stdSimplex 0) :=
      { toFun := fun _ => ⟨0, by omega⟩
        mono := fun _ _ _ => Nat.le_refl 0
        map_mem := fun s hs => by
          simp only [inter, Bool.and_eq_true, K₁, K₂, mem_imgComplex_iff f₁ hs1, mem_imgComplex_iff f₂ hs2] at hs
          rw [(hv s).mp hs]
          rfl }
    have hinter_sub : ∀ x y : F.sec (inter K₁ K₂), x = y := by
      intro x y
      have hid : ∀ z : F.sec (inter K₁ K₂), F.map (SimplicialMap.comp ptToInter interToPt) z = z := fun z => by
        apply map_eq_of_id hF; intro u hu
        simp only [inter, Bool.and_eq_true, K₁, K₂, mem_imgComplex_iff f₁ hs1, mem_imgComplex_iff f₂ hs2] at hu
        have huv : [u] = [v] := (hv [u]).mp hu
        exact ((List.cons.inj huv).1).symm
      rw [← hid x, ← hid y, hF.map_comp, hF.map_comp, hF.point_unique.2 (F.map ptToInter x) (F.map ptToInter y)]
    -- F.sec K₁ ≃ G and F.sec K₂ ≃ G
    have hK_iso : ∀ (f : SimplicialMap (stdSimplex 1) (stdSimplex 2))
        (hs : ∀ i j : Fin 2, i.val < j.val → (f.toFun i).val < (f.toFun j).val),
        let Kf := imgComplex f hs
        let fK : SimplicialMap (stdSimplex 1) Kf :=
          { toFun := f.toFun, mono := f.mono
            map_mem := fun s hm => by
              rw [dedupAdj_map_strict hs s ((stdSimplex 1).valid s hm).2, mem_imgComplex_iff f hs]
              exact ⟨s, hm, rfl⟩ }
        Function.Bijective (F.map fK) := by
      intro f hs Kf fK
      let invF : Fin 3 → Fin 2 := fun x =>
        if (f.toFun ⟨1, by omega⟩).val ≤ x.val then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hinv_mono : ∀ x y : Fin 3, x.val ≤ y.val → (invF x).val ≤ (invF y).val := by
        intro x y hxy; dsimp only [invF]
        by_cases hx : (f.toFun ⟨1, by omega⟩).val ≤ x.val
        · rw [if_pos hx, if_pos (Nat.le_trans hx hxy)]; exact Nat.le_refl _
        · rw [if_neg hx]; split <;> dsimp only <;> omega
      have hinv_f : ∀ i : Fin 2, invF (f.toFun i) = i := by
        intro i; rcases i with ⟨iv, hiv⟩; dsimp only [invF]
        rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl
        · rw [if_neg (Nat.not_le_of_gt (hs ⟨0, by omega⟩ ⟨1, by omega⟩ (by dsimp only; omega)))]
        · rw [if_pos (Nat.le_refl _)]
      let gK : SimplicialMap Kf (stdSimplex 1) :=
        { toFun := invF, mono := hinv_mono
          map_mem := fun s hm => by
            rcases (mem_imgComplex_iff f hs s).mp hm with ⟨t, ht, rfl⟩
            have htm : (t.map f.toFun).map invF = t := by
              simp [List.map_map, Function.comp_def, hinv_f]
            rw [htm]
            have hvalid := (stdSimplex 1).valid t ht
            cases t with
            | nil => exact absurd rfl hvalid.1
            | cons a tl =>
              cases tl with
              | nil => exact ht
              | cons b rest =>
                cases rest with
                | nil =>
                  simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hvalid
                  have hne : a ≠ b := fun heq => Nat.lt_irrefl _ (heq ▸ hvalid.2.1)
                  simp only [dedupAdj, if_neg hne]; exact ht
                | cons c _ =>
                  have hsort := hvalid.2
                  simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
                  omega }
      refine ⟨fun s₁ s₂ heq => ?_, fun t => ⟨F.map gK t, ?_⟩⟩
      · have h1 := congrArg (F.map gK) heq
        rw [← hF.map_comp, ← hF.map_comp] at h1
        have hid : ∀ s : F.sec Kf, F.map (SimplicialMap.comp fK gK) s = s := fun s => by
          apply map_eq_of_id hF; intro x hx
          rcases (mem_imgComplex_iff f hs [x]).mp hx with ⟨t, _, htm⟩
          cases t with
          | nil => simp at htm
          | cons i tl =>
            cases tl with
            | nil =>
              have hxi : f.toFun i = x := (List.cons.inj htm).1
              dsimp [SimplicialMap.comp, fK, gK, SimplicialMap.id]
              rw [← hxi, hinv_f i]
            | cons _ _ => simp at htm
        rw [hid, hid] at h1; exact h1
      · rw [← hF.map_comp]
        apply map_eq_of_id hF; intro i _; exact hinv_f i
    let f₁K : SimplicialMap (stdSimplex 1) K₁ :=
      { toFun := f₁.toFun, mono := f₁.mono
        map_mem := fun s hm => by
          rw [dedupAdj_map_strict hs1 s ((stdSimplex 1).valid s hm).2, mem_imgComplex_iff f₁ hs1]
          exact ⟨s, hm, rfl⟩ }
    let f₂K : SimplicialMap (stdSimplex 1) K₂ :=
      { toFun := f₂.toFun, mono := f₂.mono
        map_mem := fun s hm => by
          rw [dedupAdj_map_strict hs2 s ((stdSimplex 1).valid s hm).2, mem_imgComplex_iff f₂ hs2]
          exact ⟨s, hm, rfl⟩ }
    have hb1 := hK_iso f₁ hs1
    have hb2 := hK_iso f₂ hs2
    have hglue := hF.glue K₁ K₂
    have hcol := hF.collapse_bij 2 (Nat.le_refl 2) k
    -- Compose: F.sec Δ² ≃ F.sec (horn 2 k) = F.sec (union K₁ K₂) ≃ F.sec K₁ × F.sec K₂ ≃ G × G
    have hfactor : ∀ σ : F.sec (stdSimplex 2),
        (F.map f₁ σ, F.map f₂ σ) =
        (F.map f₁K (F.map (unionInl K₁ K₂) (hhorn_eq ▸ F.map (hornIncl 2 k) σ)),
         F.map f₂K (F.map (unionInr K₁ K₂) (hhorn_eq ▸ F.map (hornIncl 2 k) σ))) := by
      intro σ
      let inclU : SimplicialMap (union K₁ K₂) (stdSimplex 2) :=
        subIncl (union K₁ K₂) (stdSimplex 2) (fun s hs => by
          rw [← hhorn_eq] at hs; exact (hornIncl 2 k).map_mem s hs |> fun hm => by
            have := (SimplicialMap.id (horn 2 k)).map_mem s hs
            have hvalid := (horn 2 k).valid s hs
            simp only [stdSimplex, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
            exact hvalid)
      have htr : hhorn_eq ▸ F.map (hornIncl 2 k) σ = F.map inclU σ :=
        (fun {A B : SimplicialComplex 3} (h : A = B) (f1 : SimplicialMap A (stdSimplex 2)) (f2 : SimplicialMap B (stdSimplex 2))
            (hf : ∀ x, B.mem [x] = true → f1.toFun x = f2.toFun x) =>
          (by cases h; exact hF.map_congr f1 f2 hf σ : h ▸ F.map f1 σ = F.map f2 σ)) hhorn_eq (hornIncl 2 k) inclU (fun _ _ => rfl)
      rw [htr, ← hF.map_comp, ← hF.map_comp, ← hF.map_comp, ← hF.map_comp]
      exact Prod.ext (hF.map_congr _ _ (fun _ _ => rfl) σ).symm (hF.map_congr _ _ (fun _ _ => rfl) σ).symm
    have hcast_bij : Function.Bijective (fun σ : F.sec (stdSimplex 2) => hhorn_eq ▸ F.map (hornIncl 2 k) σ) :=
      (fun {A B : SimplicialComplex 3} (h : A = B) (g : F.sec (stdSimplex 2) → F.sec A) (hg : Function.Bijective g) =>
        (by cases h; exact hg : Function.Bijective (fun σ => h ▸ g σ))) hhorn_eq (F.map (hornIncl 2 k)) hcol
    constructor
    · intro σ₁ σ₂ heq
      dsimp only at heq
      rw [hfactor σ₁, hfactor σ₂] at heq
      have h1 := hb1.1 (congrArg Prod.fst heq)
      have h2 := hb2.1 (congrArg Prod.snd heq)
      apply hcast_bij.1
      apply hglue.1
      exact Subtype.ext (Prod.ext h1 h2)
    · rintro ⟨a, b⟩
      rcases hb1.2 a with ⟨s₁, hs₁⟩
      rcases hb2.2 b with ⟨s₂, hs₂⟩
      rcases hglue.2 ⟨(s₁, s₂), hinter_sub _ _⟩ with ⟨sU, hsU⟩
      rcases hcast_bij.2 sU with ⟨σ, hσ⟩
      refine ⟨σ, ?_⟩
      dsimp only at hσ ⊢
      rw [hfactor σ, hσ]
      have hsU1 : F.map (unionInl K₁ K₂) sU = s₁ := congrArg (fun p => p.1.1) hsU
      have hsU2 : F.map (unionInr K₁ K₂) sU = s₂ := congrArg (fun p => p.1.2) hsU
      exact Prod.ext (by rw [hsU1, hs₁]) (by rw [hsU2, hs₂])
  -- Apply hpair_bij to the three horns of Δ²
  have hbij_01_12 : Function.Bijective (fun σ : F.sec (stdSimplex 2) => (F.map edge01 σ, F.map edge12 σ)) :=
    hpair_bij edge01 edge12 ⟨1, by omega⟩ (fun _ _ h => h) (fun _ _ h => by dsimp only [edge12]; omega)
      (fun s => by
        constructor
        · intro hs
          have hv := (horn 2 ⟨1, by omega⟩).valid s hs
          cases s with
          | nil => exact absurd rfl hv.1
          | cons a tl =>
            cases tl with
            | nil =>
              rcases a with ⟨av, hav⟩; rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl
              · exact Or.inl ⟨[⟨0, by omega⟩], by decide, rfl⟩
              · exact Or.inl ⟨[⟨1, by omega⟩], by decide, rfl⟩
              · exact Or.inr ⟨[⟨1, by omega⟩], by decide, rfl⟩
            | cons b rest =>
              cases rest with
              | nil =>
                simp only [horn, List.isEmpty_cons, Bool.not_false, Bool.true_and,
                  strictlySorted, Bool.and_eq_true, decide_eq_true_eq, List.length_cons,
                  List.length_nil, Bool.not_eq_true', beq_eq_false_iff_ne,
                  Bool.and_eq_false_iff, Bool.not_eq_false'] at hs
                rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩
                dsimp only at hs
                (rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl) <;>
                  (rcases (show bv = 0 ∨ bv = 1 ∨ bv = 2 by omega) with rfl | rfl | rfl) <;>
                  try omega
                · exact Or.inl ⟨[⟨0, by omega⟩, ⟨1, by omega⟩], rfl, rfl⟩
                · simp at hs
                · exact Or.inr ⟨[⟨0, by omega⟩, ⟨1, by omega⟩], rfl, rfl⟩
              | cons c rest2 =>
                cases rest2 with
                | nil =>
                  simp only [horn, List.isEmpty_cons, Bool.not_false, Bool.true_and,
                    List.length_cons, List.length_nil, Bool.and_eq_true, Bool.not_eq_true',
                    beq_eq_false_iff_ne] at hs
                  omega
                | cons d _ =>
                  have := (horn 2 ⟨1, by omega⟩).valid _ hs
                  simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at this
                  omega
        · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
          · have hv := (stdSimplex 1).valid t ht
            cases t with
            | nil => exact absurd rfl hv.1
            | cons a tl =>
              cases tl with
              | nil => rcases a with ⟨av, hav⟩; (rcases (show av = 0 ∨ av = 1 by omega) with rfl | rfl) <;> rfl
              | cons b rest =>
                cases rest with
                | nil =>
                  simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hv
                  rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩
                  dsimp only at hv
                  have hav0 : av = 0 := by omega
                  have hbv1 : bv = 1 := by omega
                  subst hav0; subst hbv1
                  rfl
                | cons c _ =>
                  have hs := hv.2; simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs; omega
          · have hv := (stdSimplex 1).valid t ht
            cases t with
            | nil => exact absurd rfl hv.1
            | cons a tl =>
              cases tl with
              | nil => rcases a with ⟨av, hav⟩; (rcases (show av = 0 ∨ av = 1 by omega) with rfl | rfl) <;> rfl
              | cons b rest =>
                cases rest with
                | nil =>
                  simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hv
                  rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩
                  dsimp only at hv
                  have hav0 : av = 0 := by omega
                  have hbv1 : bv = 1 := by omega
                  subst hav0; subst hbv1
                  rfl
                | cons c _ =>
                  have hs := hv.2; simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs; omega)
      ⟨⟨1, by omega⟩, fun s => by
        constructor
        · rintro ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, h2⟩⟩
          have hv1 := (stdSimplex 1).valid t₁ ht₁
          have hv2 := (stdSimplex 1).valid t₂ ht₂
          cases t₁ with
          | nil => exact absurd rfl hv1.1
          | cons a₁ tl₁ =>
            cases tl₁ with
            | nil =>
              cases t₂ with
              | nil => exact absurd rfl hv2.1
              | cons a₂ tl₂ =>
                cases tl₂ with
                | nil =>
                  rcases a₁ with ⟨av1, _⟩; rcases a₂ with ⟨av2, _⟩
                  (rcases (show av1 = 0 ∨ av1 = 1 by omega) with rfl | rfl) <;>
                    (rcases (show av2 = 0 ∨ av2 = 1 by omega) with rfl | rfl) <;>
                    simp [edge01, edge12] at h2 ⊢
                | cons _ _ => simp at h2
            | cons b₁ rest₁ =>
              cases rest₁ with
              | nil =>
                simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hv1
                cases t₂ with
                | nil => simp at h2
                | cons a₂ tl₂ =>
                  cases tl₂ with
                  | nil => simp at h2
                  | cons b₂ rest₂ =>
                    cases rest₂ with
                    | nil =>
                      simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hv2
                      rcases a₁ with ⟨av1, _⟩; rcases b₁ with ⟨bv1, _⟩
                      rcases a₂ with ⟨av2, _⟩; rcases b₂ with ⟨bv2, _⟩
                      dsimp only at hv1 hv2
                      have hav1 : av1 = 0 := by omega
                      have hbv1 : bv1 = 1 := by omega
                      have hav2 : av2 = 0 := by omega
                      have hbv2 : bv2 = 1 := by omega
                      subst hav1; subst hbv1; subst hav2; subst hbv2
                      simp [edge01, edge12] at h2
                    | cons _ _ => simp at h2
              | cons c₁ _ =>
                have hs := hv1.2; simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs; omega
        · rintro rfl
          exact ⟨⟨[⟨1, by omega⟩], by decide, rfl⟩, ⟨[⟨0, by omega⟩], by decide, rfl⟩⟩⟩
  have hbij_01_02 : Function.Bijective (fun σ : F.sec (stdSimplex 2) => (F.map edge01 σ, F.map edge02 σ)) :=
    hpair_bij edge01 edge02 ⟨0, by omega⟩ (fun _ _ h => h) (fun _ _ h => by dsimp only [edge02]; omega)
      (fun s => by
        constructor
        · intro hs
          have hv := (horn 2 ⟨0, by omega⟩).valid s hs
          cases s with
          | nil => exact absurd rfl hv.1
          | cons a tl =>
            cases tl with
            | nil =>
              rcases a with ⟨av, hav⟩; rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl
              · exact Or.inl ⟨[⟨0, by omega⟩], by decide, rfl⟩
              · exact Or.inl ⟨[⟨1, by omega⟩], by decide, rfl⟩
              · exact Or.inr ⟨[⟨1, by omega⟩], by decide, rfl⟩
            | cons b rest =>
              cases rest with
              | nil =>
                simp only [horn, List.isEmpty_cons, Bool.not_false, Bool.true_and,
                  strictlySorted, Bool.and_eq_true, decide_eq_true_eq, List.length_cons,
                  List.length_nil, Bool.not_eq_true', beq_eq_false_iff_ne,
                  Bool.and_eq_false_iff, Bool.not_eq_false'] at hs
                rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩
                dsimp only at hs
                (rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl) <;>
                  (rcases (show bv = 0 ∨ bv = 1 ∨ bv = 2 by omega) with rfl | rfl | rfl) <;>
                  try omega
                · exact Or.inl ⟨[⟨0, by omega⟩, ⟨1, by omega⟩], by decide, rfl⟩
                · exact Or.inr ⟨[⟨0, by omega⟩, ⟨1, by omega⟩], by decide, rfl⟩
                · simp at hs
              | cons c rest2 =>
                cases rest2 with
                | nil =>
                  simp only [horn, List.isEmpty_cons, Bool.not_false, Bool.true_and,
                    List.length_cons, List.length_nil, Bool.and_eq_true, Bool.not_eq_true',
                    beq_eq_false_iff_ne] at hs
                  omega
                | cons d _ =>
                  have := (horn 2 ⟨0, by omega⟩).valid _ hs
                  simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at this
                  omega
        · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
          · have hv := (stdSimplex 1).valid t ht
            cases t with
            | nil => exact absurd rfl hv.1
            | cons a tl =>
              cases tl with
              | nil => rcases a with ⟨av, hav⟩; (rcases (show av = 0 ∨ av = 1 by omega) with rfl | rfl) <;> rfl
              | cons b rest =>
                cases rest with
                | nil =>
                  simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hv
                  rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩
                  dsimp only at hv
                  have hav0 : av = 0 := by omega
                  have hbv1 : bv = 1 := by omega
                  subst hav0; subst hbv1
                  rfl
                | cons c _ =>
                  have hs := hv.2; simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs; omega
          · have hv := (stdSimplex 1).valid t ht
            cases t with
            | nil => exact absurd rfl hv.1
            | cons a tl =>
              cases tl with
              | nil => rcases a with ⟨av, hav⟩; (rcases (show av = 0 ∨ av = 1 by omega) with rfl | rfl) <;> rfl
              | cons b rest =>
                cases rest with
                | nil =>
                  simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hv
                  rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩
                  dsimp only at hv
                  have hav0 : av = 0 := by omega
                  have hbv1 : bv = 1 := by omega
                  subst hav0; subst hbv1
                  rfl
                | cons c _ =>
                  have hs := hv.2; simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs; omega)
      ⟨⟨0, by omega⟩, fun s => by
        constructor
        · rintro ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, h2⟩⟩
          have hv1 := (stdSimplex 1).valid t₁ ht₁
          have hv2 := (stdSimplex 1).valid t₂ ht₂
          cases t₁ with
          | nil => exact absurd rfl hv1.1
          | cons a₁ tl₁ =>
            cases tl₁ with
            | nil =>
              cases t₂ with
              | nil => exact absurd rfl hv2.1
              | cons a₂ tl₂ =>
                cases tl₂ with
                | nil =>
                  rcases a₁ with ⟨av1, _⟩; rcases a₂ with ⟨av2, _⟩
                  (rcases (show av1 = 0 ∨ av1 = 1 by omega) with rfl | rfl) <;>
                    (rcases (show av2 = 0 ∨ av2 = 1 by omega) with rfl | rfl) <;>
                    simp [edge01, edge02] at h2 ⊢
                | cons _ _ => simp at h2
            | cons b₁ rest₁ =>
              cases rest₁ with
              | nil =>
                simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hv1
                cases t₂ with
                | nil => simp at h2
                | cons a₂ tl₂ =>
                  cases tl₂ with
                  | nil => simp at h2
                  | cons b₂ rest₂ =>
                    cases rest₂ with
                    | nil =>
                      simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hv2
                      rcases a₁ with ⟨av1, _⟩; rcases b₁ with ⟨bv1, _⟩
                      rcases a₂ with ⟨av2, _⟩; rcases b₂ with ⟨bv2, _⟩
                      dsimp only at hv1 hv2
                      have hav1 : av1 = 0 := by omega
                      have hbv1 : bv1 = 1 := by omega
                      have hav2 : av2 = 0 := by omega
                      have hbv2 : bv2 = 1 := by omega
                      subst hav1; subst hbv1; subst hav2; subst hbv2
                      simp [edge01, edge02] at h2
                    | cons _ _ => simp at h2
              | cons c₁ _ =>
                have hs := hv1.2; simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs; omega
        · rintro rfl
          exact ⟨⟨[⟨0, by omega⟩], by decide, rfl⟩, ⟨[⟨0, by omega⟩], by decide, rfl⟩⟩⟩
  -- Define multiplication and inverse
  let mulG : G → G → G := fun a b =>
    F.map edge02 (Classical.choose (hbij_01_12.2 (a, b)))
  have hmul_tri : ∀ σ : F.sec (stdSimplex 2),
      F.map edge02 σ = mulG (F.map edge01 σ) (F.map edge12 σ) := by
    intro σ
    have heq : Classical.choose (hbij_01_12.2 (F.map edge01 σ, F.map edge12 σ)) = σ :=
      hbij_01_12.1 (Classical.choose_spec (hbij_01_12.2 (F.map edge01 σ, F.map edge12 σ)))
    exact (congrArg (F.map edge02) heq).symm
  -- Left and right identity via degeneracies Δ² → Δ¹
  let deg0 : SimplicialMap (stdSimplex 2) (stdSimplex 1) :=
    { toFun := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
      mono := fun i j hij => by split <;> split <;> dsimp only <;> omega
      map_mem := stdSimplex_map_mem _ (fun i j hij => by split <;> split <;> dsimp only <;> omega) }
  let deg1 : SimplicialMap (stdSimplex 2) (stdSimplex 1) :=
    { toFun := fun i => if i.val = 2 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      mono := fun i j hij => by split <;> split <;> dsimp only <;> omega
      map_mem := stdSimplex_map_mem _ (fun i j hij => by split <;> split <;> dsimp only <;> omega) }
  have hone_mul : ∀ a : G, mulG oneG a = a := by
    intro a
    let σ := F.map deg1 a
    have h01 : F.map edge01 σ = oneG := by
      rw [← hF.map_comp]
      let ptIn1 : SimplicialMap (stdSimplex 0) (stdSimplex 1) :=
        { toFun := fun _ => ⟨0, by omega⟩, mono := fun _ _ _ => Nat.le_refl 0
          map_mem := stdSimplex_map_mem _ (fun _ _ _ => Nat.le_refl 0) }
      have hfac : F.map (SimplicialMap.comp deg1 edge01) a =
          F.map (SimplicialMap.comp ptIn1 constToPoint) a :=
        hF.map_congr _ _ (fun i _ => by rcases i with ⟨iv, _⟩; rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl <;> rfl) a
      rw [hfac, hF.map_comp]
      exact (honeG (F.map ptIn1 a)).symm
    have h12 : F.map edge12 σ = a := by
      rw [← hF.map_comp]
      exact map_eq_of_id hF _ (fun i _ => by rcases i with ⟨iv, _⟩; rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl <;> rfl) a
    have h02 : F.map edge02 σ = a := by
      rw [← hF.map_comp]
      exact map_eq_of_id hF _ (fun i _ => by rcases i with ⟨iv, _⟩; rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl <;> rfl) a
    have ht := hmul_tri σ
    rw [h01, h12, h02] at ht
    exact ht.symm
  have hmul_one : ∀ a : G, mulG a oneG = a := by
    intro a
    let σ := F.map deg0 a
    have h01 : F.map edge01 σ = a := by
      rw [← hF.map_comp]
      exact map_eq_of_id hF _ (fun i _ => by rcases i with ⟨iv, _⟩; rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl <;> rfl) a
    have h12 : F.map edge12 σ = oneG := by
      rw [← hF.map_comp]
      let ptIn1 : SimplicialMap (stdSimplex 0) (stdSimplex 1) :=
        { toFun := fun _ => ⟨1, by omega⟩, mono := fun _ _ _ => Nat.le_refl 1
          map_mem := stdSimplex_map_mem _ (fun _ _ _ => Nat.le_refl 1) }
      have hfac : F.map (SimplicialMap.comp deg0 edge12) a =
          F.map (SimplicialMap.comp ptIn1 constToPoint) a :=
        hF.map_congr _ _ (fun i _ => by rcases i with ⟨iv, _⟩; rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl <;> rfl) a
      rw [hfac, hF.map_comp]
      exact (honeG (F.map ptIn1 a)).symm
    have h02 : F.map edge02 σ = a := by
      rw [← hF.map_comp]
      exact map_eq_of_id hF _ (fun i _ => by rcases i with ⟨iv, _⟩; rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl <;> rfl) a
    have ht := hmul_tri σ
    rw [h01, h12, h02] at ht
    exact ht.symm
  -- Associativity via tetrahedron Δ³ and horn 3 2
  have hmul_assoc : ∀ a b c : G, mulG (mulG a b) c = mulG a (mulG b c) := by
    intro a b c
    let f012 : SimplicialMap (stdSimplex 2) (stdSimplex 3) :=
      triMap (stdSimplex 3) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide) (by decide)
    let f123 : SimplicialMap (stdSimplex 2) (stdSimplex 3) :=
      triMap (stdSimplex 3) ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) (by decide)
    let f023 : SimplicialMap (stdSimplex 2) (stdSimplex 3) :=
      triMap (stdSimplex 3) ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) (by decide)
    let f013 : SimplicialMap (stdSimplex 2) (stdSimplex 3) :=
      triMap (stdSimplex 3) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) (by decide)
    let σ012 := Classical.choose (hbij_01_12.2 (a, b))
    have hσ012 := Classical.choose_spec (hbij_01_12.2 (a, b))
    have hσ012_1 : F.map edge01 σ012 = a := congrArg Prod.fst hσ012
    have hσ012_2 : F.map edge12 σ012 = b := congrArg Prod.snd hσ012
    let σ123 := Classical.choose (hbij_01_12.2 (b, c))
    have hσ123 := Classical.choose_spec (hbij_01_12.2 (b, c))
    have hσ123_1 : F.map edge01 σ123 = b := congrArg Prod.fst hσ123
    have hσ123_2 : F.map edge12 σ123 = c := congrArg Prod.snd hσ123
    let σ023 := Classical.choose (hbij_01_12.2 (mulG a b, c))
    have hσ023 := Classical.choose_spec (hbij_01_12.2 (mulG a b, c))
    have hσ023_1 : F.map edge01 σ023 = mulG a b := congrArg Prod.fst hσ023
    have hσ023_2 : F.map edge12 σ023 = c := congrArg Prod.snd hσ023
    -- Glue σ012 and σ123 along edge 12, then glue with σ023 along edges 02 ∪ 23 to get a section of horn 3 2
    -- Use elementary_collapse_bij? Even simpler: build the 3 subcomplexes of Δ³!
    have hstrict_tri : ∀ (u v w : Fin 4) (huv : u.val < v.val) (hvw : v.val < w.val),
        ∀ i j : Fin 3, i.val < j.val →
          ((triMap (stdSimplex 3) u v w huv hvw (mem_stdSimplex_triple u v w huv hvw)).toFun i).val <
          ((triMap (stdSimplex 3) u v w huv hvw (mem_stdSimplex_triple u v w huv hvw)).toFun j).val := by
      intro u v w huv hvw i j hij
      rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩
      dsimp only at hij
      (rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl) <;>
        (rcases (show jv = 0 ∨ jv = 1 ∨ jv = 2 by omega) with rfl | rfl | rfl) <;>
        first | omega | (simp [triMap]; omega)
    let K012 := imgComplex f012 (hstrict_tri _ _ _ (by decide) (by decide))
    let K123 := imgComplex f123 (hstrict_tri _ _ _ (by decide) (by decide))
    let K023 := imgComplex f023 (hstrict_tri _ _ _ (by decide) (by decide))
    -- Lift σ012, σ123, σ023 to K012, K123, K023 via inverse maps
    let liftTri : ∀ (u v w : Fin 4) (huv : u.val < v.val) (hvw : v.val < w.val)
        (σ : F.sec (stdSimplex 2)),
        F.sec (imgComplex (triMap (stdSimplex 3) u v w huv hvw (mem_stdSimplex_triple u v w huv hvw))
          (hstrict_tri u v w huv hvw)) := fun u v w huv hvw σ =>
      let fT := triMap (stdSimplex 3) u v w huv hvw (mem_stdSimplex_triple u v w huv hvw)
      let invT : Fin 4 → Fin 3 := fun x =>
        if w.val ≤ x.val then ⟨2, by omega⟩
        else if v.val ≤ x.val then ⟨1, by omega⟩
        else ⟨0, by omega⟩
      let gT : SimplicialMap (imgComplex fT (hstrict_tri u v w huv hvw)) (stdSimplex 2) :=
        { toFun := invT
          mono := fun x y hxy => by
            dsimp only [invT]
            by_cases hwx : w.val ≤ x.val
            · rw [if_pos hwx, if_pos (Nat.le_trans hwx hxy)]; exact Nat.le_refl _
            · rw [if_neg hwx]
              by_cases hwy : w.val ≤ y.val
              · rw [if_pos hwy]; split <;> dsimp only <;> omega
              · rw [if_neg hwy]
                by_cases hvx : v.val ≤ x.val
                · rw [if_pos hvx, if_pos (Nat.le_trans hvx hxy)]; exact Nat.le_refl _
                · rw [if_neg hvx]; split <;> dsimp only <;> omega
          map_mem := stdSimplex_map_mem _ (fun x y hxy => by
            dsimp only [invT]
            by_cases hwx : w.val ≤ x.val
            · rw [if_pos hwx, if_pos (Nat.le_trans hwx hxy)]; exact Nat.le_refl _
            · rw [if_neg hwx]
              by_cases hwy : w.val ≤ y.val
              · rw [if_pos hwy]; split <;> dsimp only <;> omega
              · rw [if_neg hwy]
                by_cases hvx : v.val ≤ x.val
                · rw [if_pos hvx, if_pos (Nat.le_trans hvx hxy)]; exact Nat.le_refl _
                · rw [if_neg hvx]; split <;> dsimp only <;> omega) }
      F.map gT σ
    let s012 : F.sec K012 := liftTri ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide) σ012
    let s123 : F.sec K123 := liftTri ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) σ123
    let s023 : F.sec K023 := liftTri ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) σ023
    -- s012 and s123 agree on inter K012 K123 (which is the edge [1, 2])
    have hcompat1 : F.map (interLeft K012 K123) s012 = F.map (interRight K012 K123) s123 := by
      -- Map both to stdSimplex 1 via edge12_3, or factor through stdSimplex 1 directly
      let i12 : SimplicialMap (inter K012 K123) (stdSimplex 1) :=
        { toFun := fun x => if x.val ≤ 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩
          mono := fun x y hxy => by split <;> split <;> dsimp only <;> omega
          map_mem := stdSimplex_map_mem _ (fun x y hxy => by split <;> split <;> dsimp only <;> omega) }
      have h1 : F.map (interLeft K012 K123) s012 = F.map i12 (F.map edge12 σ012) := by
        dsimp only [s012, liftTri]
        rw [← hF.map_comp, ← hF.map_comp]
        apply hF.map_congr; intro x hx
        simp only [inter, Bool.and_eq_true, K012, K123, imgComplex, List.all_eq_true,
          List.any_eq_true, beq_iff_eq] at hx
        rcases x with ⟨xv, hxv⟩
        (rcases (show xv = 0 ∨ xv = 1 ∨ xv = 2 ∨ xv = 3 by omega) with rfl | rfl | rfl | rfl)
        · exfalso; rcases hx.2.2 _ (List.mem_cons_self ..) with ⟨⟨bv, hbv⟩, _, hb⟩
          (rcases (show bv = 0 ∨ bv = 1 ∨ bv = 2 by omega) with rfl | rfl | rfl) <;> simp [f123, triMap] at hb
        · simp [SimplicialMap.comp, interLeft, subIncl, i12, edge12]
        · simp [SimplicialMap.comp, interLeft, subIncl, i12, edge12]
        · exfalso; rcases hx.1.2 _ (List.mem_cons_self ..) with ⟨⟨av, hav⟩, _, ha⟩
          (rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl) <;> simp [f012, triMap] at ha
      have h2 : F.map (interRight K012 K123) s123 = F.map i12 (F.map edge01 σ123) := by
        dsimp only [s123, liftTri]
        rw [← hF.map_comp, ← hF.map_comp]
        apply hF.map_congr; intro x hx
        simp only [inter, Bool.and_eq_true, K012, K123, imgComplex, List.all_eq_true,
          List.any_eq_true, beq_iff_eq] at hx
        rcases x with ⟨xv, hxv⟩
        (rcases (show xv = 0 ∨ xv = 1 ∨ xv = 2 ∨ xv = 3 by omega) with rfl | rfl | rfl | rfl)
        · exfalso; rcases hx.2.2 _ (List.mem_cons_self ..) with ⟨⟨bv, hbv⟩, _, hb⟩
          (rcases (show bv = 0 ∨ bv = 1 ∨ bv = 2 by omega) with rfl | rfl | rfl) <;> simp [f123, triMap] at hb
        · simp [SimplicialMap.comp, interRight, subIncl, i12, edge01]
        · simp [SimplicialMap.comp, interRight, subIncl, i12, edge01]
        · exfalso; rcases hx.1.2 _ (List.mem_cons_self ..) with ⟨⟨av, hav⟩, _, ha⟩
          (rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl) <;> simp [f012, triMap] at ha
      rw [h1, h2, hσ012_2, hσ123_1]
    rcases (hF.glue K012 K123).2 ⟨(s012, s123), hcompat1⟩ with ⟨sU, hsU⟩
    have hsU1 : F.map (unionInl K012 K123) sU = s012 := congrArg (fun p => p.1.1) hsU
    have hsU2 : F.map (unionInr K012 K123) sU = s123 := congrArg (fun p => p.1.2) hsU
    -- Now glue sU (on K012 ∪ K123) with s023 (on K023) along inter (union K012 K123) K023 = edges 02 ∪ 23
    have hcompat2 : F.map (interLeft (union K012 K123) K023) sU =
        F.map (interRight (union K012 K123) K023) s023 := by
      -- inter (union K012 K123) K023 = union (inter K012 K023) (inter K123 K023)
      have hinter_eq : inter (union K012 K123) K023 = union (inter K012 K023) (inter K123 K023) := by
        apply simplicialComplex_ext; intro s
        simp only [inter, union]
        cases K012.mem s <;> cases K123.mem s <;> cases K023.mem s <;> decide
      -- Use glue on union (inter K012 K023) (inter K123 K023)
      have hsub_eq : ∀ x y : F.sec (inter (union K012 K123) K023),
          F.map (subIncl (inter K012 K023) (inter (union K012 K123) K023) (fun s hs => by
            simp only [inter, union, Bool.and_eq_true, Bool.or_eq_true] at hs ⊢; exact ⟨Or.inl hs.1, hs.2⟩)) x =
          F.map (subIncl (inter K012 K023) (inter (union K012 K123) K023) (fun s hs => by
            simp only [inter, union, Bool.and_eq_true, Bool.or_eq_true] at hs ⊢; exact ⟨Or.inl hs.1, hs.2⟩)) y →
          F.map (subIncl (inter K123 K023) (inter (union K012 K123) K023) (fun s hs => by
            simp only [inter, union, Bool.and_eq_true, Bool.or_eq_true] at hs ⊢; exact ⟨Or.inr hs.1, hs.2⟩)) x =
          F.map (subIncl (inter K123 K023) (inter (union K012 K123) K023) (fun s hs => by
            simp only [inter, union, Bool.and_eq_true, Bool.or_eq_true] at hs ⊢; exact ⟨Or.inr hs.1, hs.2⟩)) y →
          x = y := by
        intro x y h1 h2
        have hgl := (hF.glue (inter K012 K023) (inter K123 K023)).1
        let castMap : SimplicialMap (union (inter K012 K023) (inter K123 K023)) (inter (union K012 K123) K023) :=
          subIncl _ _ (fun s hs => by rw [hinter_eq]; exact hs)
        let castInv : SimplicialMap (inter (union K012 K123) K023) (union (inter K012 K023) (inter K123 K023)) :=
          subIncl _ _ (fun s hs => by rw [← hinter_eq]; exact hs)
        have hcast_eq : F.map castMap x = F.map castMap y := by
          apply hgl
          apply Subtype.ext; apply Prod.ext
          · dsimp only
            rw [← hF.map_comp, ← hF.map_comp]
            calc F.map (SimplicialMap.comp castMap (unionInl _ _)) x
                = F.map (subIncl (inter K012 K023) (inter (union K012 K123) K023)
                    (fun s hs => by simp only [inter, union, Bool.and_eq_true, Bool.or_eq_true] at hs ⊢; exact ⟨Or.inl hs.1, hs.2⟩)) x :=
                  hF.map_congr _ _ (fun _ _ => rfl) x
              _ = F.map (subIncl (inter K012 K023) (inter (union K012 K123) K023)
                    (fun s hs => by simp only [inter, union, Bool.and_eq_true, Bool.or_eq_true] at hs ⊢; exact ⟨Or.inl hs.1, hs.2⟩)) y := h1
              _ = F.map (SimplicialMap.comp castMap (unionInl _ _)) y :=
                  (hF.map_congr _ _ (fun _ _ => rfl) y).symm
          · dsimp only
            rw [← hF.map_comp, ← hF.map_comp]
            calc F.map (SimplicialMap.comp castMap (unionInr _ _)) x
                = F.map (subIncl (inter K123 K023) (inter (union K012 K123) K023)
                    (fun s hs => by simp only [inter, union, Bool.and_eq_true, Bool.or_eq_true] at hs ⊢; exact ⟨Or.inr hs.1, hs.2⟩)) x :=
                  hF.map_congr _ _ (fun _ _ => rfl) x
              _ = F.map (subIncl (inter K123 K023) (inter (union K012 K123) K023)
                    (fun s hs => by simp only [inter, union, Bool.and_eq_true, Bool.or_eq_true] at hs ⊢; exact ⟨Or.inr hs.1, hs.2⟩)) y := h2
              _ = F.map (SimplicialMap.comp castMap (unionInr _ _)) y :=
                  (hF.map_congr _ _ (fun _ _ => rfl) y).symm
        have hid : ∀ z, F.map castInv (F.map castMap z) = z := fun z => by
          rw [← hF.map_comp]; apply map_eq_of_id hF; intro _ _; rfl
        rw [← hid x, ← hid y, hcast_eq]
      apply hsub_eq
      · -- Agree on inter K012 K023 (edge [0, 2])
        let i02 : SimplicialMap (inter K012 K023) (stdSimplex 1) :=
          { toFun := fun x => if x.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
            mono := fun x y hxy => by split <;> split <;> dsimp only <;> omega
            map_mem := stdSimplex_map_mem _ (fun x y hxy => by split <;> split <;> dsimp only <;> omega) }
        let sub02 : SimplicialMap (inter K012 K023) (inter (union K012 K123) K023) :=
          subIncl (inter K012 K023) (inter (union K012 K123) K023)
            (fun s hs => by simp only [inter, union, Bool.and_eq_true, Bool.or_eq_true] at hs ⊢; exact ⟨Or.inl hs.1, hs.2⟩)
        have hL : F.map sub02
            (F.map (interLeft (union K012 K123) K023) sU) = F.map i02 (F.map edge02 σ012) := by
          have hs012_eq : F.map (unionInl K012 K123) sU = s012 := congrArg (fun p => p.1.1) hsU
          have hfac : F.map sub02
              (F.map (interLeft (union K012 K123) K023) sU) =
              F.map (interLeft K012 K023) (F.map (unionInl K012 K123) sU) := by
            rw [← hF.map_comp, ← hF.map_comp]; apply hF.map_congr; intro _ _; rfl
          rw [hfac, hs012_eq]
          dsimp only [s012, liftTri]
          rw [← hF.map_comp, ← hF.map_comp]
          apply hF.map_congr; intro x hx
          simp only [inter, Bool.and_eq_true, K012, K023, imgComplex, List.all_eq_true,
            List.any_eq_true, beq_iff_eq] at hx
          rcases x with ⟨xv, hxv⟩
          (rcases (show xv = 0 ∨ xv = 1 ∨ xv = 2 ∨ xv = 3 by omega) with rfl | rfl | rfl | rfl)
          · simp [SimplicialMap.comp, interLeft, subIncl, i02, edge02]
          · exfalso; rcases hx.2.2 _ (List.mem_cons_self ..) with ⟨⟨bv, hbv⟩, _, hb⟩
            (rcases (show bv = 0 ∨ bv = 1 ∨ bv = 2 by omega) with rfl | rfl | rfl) <;> simp [f023, triMap] at hb
          · simp [SimplicialMap.comp, interLeft, subIncl, i02, edge02]
          · exfalso; rcases hx.1.2 _ (List.mem_cons_self ..) with ⟨⟨av, hav⟩, _, ha⟩
            (rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl) <;> simp [f012, triMap] at ha
        have hR : F.map sub02
            (F.map (interRight (union K012 K123) K023) s023) = F.map i02 (F.map edge01 σ023) := by
          dsimp only [s023, liftTri]
          rw [← hF.map_comp, ← hF.map_comp, ← hF.map_comp]
          apply hF.map_congr; intro x hx
          simp only [inter, Bool.and_eq_true, K012, K023, imgComplex, List.all_eq_true,
            List.any_eq_true, beq_iff_eq] at hx
          rcases x with ⟨xv, hxv⟩
          (rcases (show xv = 0 ∨ xv = 1 ∨ xv = 2 ∨ xv = 3 by omega) with rfl | rfl | rfl | rfl)
          · simp [SimplicialMap.comp, interRight, sub02, subIncl, i02, edge01]
          · exfalso; rcases hx.2.2 _ (List.mem_cons_self ..) with ⟨⟨bv, hbv⟩, _, hb⟩
            (rcases (show bv = 0 ∨ bv = 1 ∨ bv = 2 by omega) with rfl | rfl | rfl) <;> simp [f023, triMap] at hb
          · simp [SimplicialMap.comp, interRight, sub02, subIncl, i02, edge01]
          · exfalso; rcases hx.1.2 _ (List.mem_cons_self ..) with ⟨⟨av, hav⟩, _, ha⟩
            (rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl) <;> simp [f012, triMap] at ha
        rw [hL, hR, hmul_tri σ012, hσ012_1, hσ012_2, hσ023_1]
      · -- Agree on inter K123 K023 (edge [2, 3])
        let i23 : SimplicialMap (inter K123 K023) (stdSimplex 1) :=
          { toFun := fun x => if x.val ≤ 2 then ⟨0, by omega⟩ else ⟨1, by omega⟩
            mono := fun x y hxy => by split <;> split <;> dsimp only <;> omega
            map_mem := stdSimplex_map_mem _ (fun x y hxy => by split <;> split <;> dsimp only <;> omega) }
        let sub23 : SimplicialMap (inter K123 K023) (inter (union K012 K123) K023) :=
          subIncl (inter K123 K023) (inter (union K012 K123) K023)
            (fun s hs => by simp only [inter, union, Bool.and_eq_true, Bool.or_eq_true] at hs ⊢; exact ⟨Or.inr hs.1, hs.2⟩)
        have hL : F.map sub23
            (F.map (interLeft (union K012 K123) K023) sU) = F.map i23 (F.map edge12 σ123) := by
          have hs123_eq : F.map (unionInr K012 K123) sU = s123 := congrArg (fun p => p.1.2) hsU
          have hfac : F.map sub23
              (F.map (interLeft (union K012 K123) K023) sU) =
              F.map (interLeft K123 K023) (F.map (unionInr K012 K123) sU) := by
            rw [← hF.map_comp, ← hF.map_comp]; apply hF.map_congr; intro _ _; rfl
          rw [hfac, hs123_eq]
          dsimp only [s123, liftTri]
          rw [← hF.map_comp, ← hF.map_comp]
          apply hF.map_congr; intro x hx
          simp only [inter, Bool.and_eq_true, K123, K023, imgComplex, List.all_eq_true,
            List.any_eq_true, beq_iff_eq] at hx
          rcases x with ⟨xv, hxv⟩
          (rcases (show xv = 0 ∨ xv = 1 ∨ xv = 2 ∨ xv = 3 by omega) with rfl | rfl | rfl | rfl)
          · exfalso; rcases hx.1.2 _ (List.mem_cons_self ..) with ⟨⟨av, hav⟩, _, ha⟩
            (rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl) <;> simp [f123, triMap] at ha
          · exfalso; rcases hx.2.2 _ (List.mem_cons_self ..) with ⟨⟨bv, hbv⟩, _, hb⟩
            (rcases (show bv = 0 ∨ bv = 1 ∨ bv = 2 by omega) with rfl | rfl | rfl) <;> simp [f023, triMap] at hb
          · simp [SimplicialMap.comp, interLeft, subIncl, i23, edge12]
          · simp [SimplicialMap.comp, interLeft, subIncl, i23, edge12]; rfl
        have hR : F.map sub23
            (F.map (interRight (union K012 K123) K023) s023) = F.map i23 (F.map edge12 σ023) := by
          dsimp only [s023, liftTri]
          rw [← hF.map_comp, ← hF.map_comp, ← hF.map_comp]
          apply hF.map_congr; intro x hx
          simp only [inter, Bool.and_eq_true, K123, K023, imgComplex, List.all_eq_true,
            List.any_eq_true, beq_iff_eq] at hx
          rcases x with ⟨xv, hxv⟩
          (rcases (show xv = 0 ∨ xv = 1 ∨ xv = 2 ∨ xv = 3 by omega) with rfl | rfl | rfl | rfl)
          · exfalso; rcases hx.1.2 _ (List.mem_cons_self ..) with ⟨⟨av, hav⟩, _, ha⟩
            (rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl) <;> simp [f123, triMap] at ha
          · exfalso; rcases hx.2.2 _ (List.mem_cons_self ..) with ⟨⟨bv, hbv⟩, _, hb⟩
            (rcases (show bv = 0 ∨ bv = 1 ∨ bv = 2 by omega) with rfl | rfl | rfl) <;> simp [f023, triMap] at hb
          · simp [SimplicialMap.comp, interRight, sub23, subIncl, i23, edge12]
          · simp [SimplicialMap.comp, interRight, sub23, subIncl, i23, edge12]; rfl
        rw [hL, hR, hσ123_2, hσ023_2]
    rcases (hF.glue (union K012 K123) K023).2 ⟨(sU, s023), hcompat2⟩ with ⟨sH, hsH⟩
    have hsH1 : F.map (unionInl (union K012 K123) K023) sH = sU := congrArg (fun p => p.1.1) hsH
    have hsH2 : F.map (unionInr (union K012 K123) K023) sH = s023 := congrArg (fun p => p.1.2) hsH
    -- Identify union (union K012 K123) K023 = horn 3 2
    have hhorn3_eq : horn 3 ⟨2, by omega⟩ = union (union K012 K123) K023 := by
      apply simplicialComplex_ext; intro s
      have hK012 : ∀ s, K012.mem s = true ↔ s ≠ [] ∧ strictlySorted s = true ∧ ∀ x ∈ s, x.val ≠ 3 := fun s => by
        simp only [K012, imgComplex, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          List.all_eq_true, List.any_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨⟨hne, hs⟩, hall⟩
          refine ⟨hne, hs, fun x hx => ?_⟩
          rcases hall x hx with ⟨i, _, hi⟩
          rcases i with ⟨iv, _⟩
          rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl <;>
            (simp [f012, triMap] at hi; rw [← hi]; decide)
        · rintro ⟨hne, hs, hall⟩
          refine ⟨⟨hne, hs⟩, fun x hx => ?_⟩
          have hne3 := hall x hx
          rcases x with ⟨xv, hxv⟩; dsimp only at hne3
          rcases (show xv = 0 ∨ xv = 1 ∨ xv = 2 by omega) with rfl | rfl | rfl
          · exact ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
          · exact ⟨⟨1, by omega⟩, List.mem_finRange _, rfl⟩
          · exact ⟨⟨2, by omega⟩, List.mem_finRange _, rfl⟩
      have hK123 : ∀ s, K123.mem s = true ↔ s ≠ [] ∧ strictlySorted s = true ∧ ∀ x ∈ s, x.val ≠ 0 := fun s => by
        simp only [K123, imgComplex, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          List.all_eq_true, List.any_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨⟨hne, hs⟩, hall⟩
          refine ⟨hne, hs, fun x hx => ?_⟩
          rcases hall x hx with ⟨i, _, hi⟩
          rcases i with ⟨iv, _⟩
          rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl <;>
            (simp [f123, triMap] at hi; rw [← hi]; decide)
        · rintro ⟨hne, hs, hall⟩
          refine ⟨⟨hne, hs⟩, fun x hx => ?_⟩
          have hne0 := hall x hx
          rcases x with ⟨xv, hxv⟩; dsimp only at hne0
          rcases (show xv = 1 ∨ xv = 2 ∨ xv = 3 by omega) with rfl | rfl | rfl
          · exact ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
          · exact ⟨⟨1, by omega⟩, List.mem_finRange _, rfl⟩
          · exact ⟨⟨2, by omega⟩, List.mem_finRange _, rfl⟩
      have hK023 : ∀ s, K023.mem s = true ↔ s ≠ [] ∧ strictlySorted s = true ∧ ∀ x ∈ s, x.val ≠ 1 := fun s => by
        simp only [K023, imgComplex, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          List.all_eq_true, List.any_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨⟨hne, hs⟩, hall⟩
          refine ⟨hne, hs, fun x hx => ?_⟩
          rcases hall x hx with ⟨i, _, hi⟩
          rcases i with ⟨iv, _⟩
          rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl <;>
            (simp [f023, triMap] at hi; rw [← hi]; decide)
        · rintro ⟨hne, hs, hall⟩
          refine ⟨⟨hne, hs⟩, fun x hx => ?_⟩
          have hne1 := hall x hx
          rcases x with ⟨xv, hxv⟩; dsimp only at hne1
          rcases (show xv = 0 ∨ xv = 2 ∨ xv = 3 by omega) with rfl | rfl | rfl
          · exact ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
          · exact ⟨⟨1, by omega⟩, List.mem_finRange _, rfl⟩
          · exact ⟨⟨2, by omega⟩, List.mem_finRange _, rfl⟩
      simp only [union, Bool.or_eq_true, hK012, hK123, hK023]
      simp only [horn, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        beq_eq_false_iff_ne, Bool.and_eq_false_iff, Bool.not_eq_false']
      constructor
      · rintro ⟨⟨⟨hne, hs⟩, hlen4⟩, hlen3⟩
        by_cases h3 : ∀ x ∈ s, x.val ≠ 3
        · exact Or.inl (Or.inl ⟨hne, hs, h3⟩)
        · by_cases h0 : ∀ x ∈ s, x.val ≠ 0
          · exact Or.inl (Or.inr ⟨hne, hs, h0⟩)
          · by_cases h1 : ∀ x ∈ s, x.val ≠ 1
            · exact Or.inr ⟨hne, hs, h1⟩
            · exfalso
              -- s contains 0, 1, 3, and is strictly sorted!
              have hm0 : (⟨0, by omega⟩ : Fin 4) ∈ s := by
                by_contra h; exact h0 (fun x hx hx0 => h ((Fin.ext hx0 : x = ⟨0, by omega⟩) ▸ hx))
              have hm1 : (⟨1, by omega⟩ : Fin 4) ∈ s := by
                by_contra h; exact h1 (fun x hx hx1 => h ((Fin.ext hx1 : x = ⟨1, by omega⟩) ▸ hx))
              have hm3 : (⟨3, by omega⟩ : Fin 4) ∈ s := by
                by_contra h; exact h3 (fun x hx hx3 => h ((Fin.ext hx3 : x = ⟨3, by omega⟩) ▸ hx))
              -- If s also contains 2, s.length ≥ 4; else s = [0, 1, 3] contradicting hlen3!
              cases s with
              | nil => exact hne rfl
              | cons a tl =>
                cases tl with
                | nil => simp at hm0 hm1; have := congrArg Fin.val (hm0.trans hm1.symm); omega
                | cons b tl2 =>
                  cases tl2 with
                  | nil =>
                    simp at hm0 hm1 hm3
                    rcases hm0 with rfl | rfl <;> rcases hm1 with h1a | h1b <;> rcases hm3 with h3a | h3b <;>
                      first | (have := congrArg Fin.val h1a; omega) | (have := congrArg Fin.val h1b; omega) |
                              (have := congrArg Fin.val h3a; omega) | (have := congrArg Fin.val h3b; omega) |
                              (have := congrArg Fin.val (h1a.symm.trans h3a); omega) |
                              (have := congrArg Fin.val (h1b.symm.trans h3b); omega)
                  | cons c tl3 =>
                    cases tl3 with
                    | nil =>
                      simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs
                      simp at hm0 hm1 hm3
                      have ha : a.val = 0 := by rcases hm0 with h | h | h <;> (have := congrArg Fin.val h; omega)
                      have hb : b.val = 1 := by rcases hm1 with h | h | h <;> (have := congrArg Fin.val h; omega)
                      have hc : c.val = 3 := by rcases hm3 with h | h | h <;> (have := congrArg Fin.val h; omega)
                      rcases hlen3 with hne3 | hcont
                      · exact hne3 rfl
                      · simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hcont
                        rcases hcont with h | h | h <;> (have := congrArg Fin.val h; rw [Fin.val_mk] at this; omega)
                    | cons d tl4 =>
                      cases tl4 with
                      | nil => exact hlen4 rfl
                      | cons e _ =>
                        simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs
                        omega
      · rintro ((⟨hne, hs, h3⟩ | ⟨hne, hs, h0⟩) | ⟨hne, hs, h1⟩) <;>
        · refine ⟨⟨⟨hne, hs⟩, ?_⟩, ?_⟩
          · intro h4
            cases s with
            | nil => simp at h4
            | cons a tl => cases tl with
              | nil => simp at h4
              | cons b tl2 => cases tl2 with
                | nil => simp at h4
                | cons c tl3 => cases tl3 with
                  | nil => simp at h4
                  | cons d tl4 => cases tl4 with
                    | nil =>
                      simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs
                      first | (have := h3 d (by simp); omega) | (have := h0 a (by simp); omega) | (have := h1 b (by simp); omega)
                    | cons _ _ => simp at h4
          · by_cases hlen3 : s.length = 3
            · refine Or.inr ?_
              cases s with
              | nil => simp at hlen3
              | cons a tl => cases tl with
                | nil => simp at hlen3
                | cons b tl2 => cases tl2 with
                  | nil => simp at hlen3
                  | cons c tl3 => cases tl3 with
                    | nil =>
                      simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hs
                      simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
                      first
                        | (have := h3 c (by simp); exact Or.inr (Or.inr (Fin.ext (by dsimp only; omega))))
                        | (have := h0 a (by simp); exact Or.inr (Or.inl (Fin.ext (by dsimp only; omega))))
                        | (have := h1 b (by simp); exact Or.inr (Or.inl (Fin.ext (by dsimp only; omega))))
                    | cons _ _ => simp at hlen3
            · exact Or.inl hlen3
    let castH : SimplicialMap (horn 3 ⟨2, by omega⟩) (union (union K012 K123) K023) :=
      subIncl _ _ (fun s hs => by rw [← hhorn3_eq]; exact hs)
    rcases (hF.collapse_bij 3 (by decide) ⟨2, by omega⟩).2 (F.map castH sH) with ⟨τ, hτ⟩
    -- Compute the 3 faces of τ: f012 τ = σ012, f123 τ = σ123, f023 τ = σ023
    have hτ_012 : F.map f012 τ = σ012 := by
      let f012H : SimplicialMap (stdSimplex 2) (horn 3 ⟨2, by omega⟩) :=
        { toFun := f012.toFun, mono := f012.mono
          map_mem := fun s hs => by
            rw [hhorn3_eq, dedupAdj_map_strict (hstrict_tri _ _ _ (by decide) (by decide)) s ((stdSimplex 2).valid s hs).2]
            simp only [union, Bool.or_eq_true, K012, mem_imgComplex_iff f012]
            exact Or.inl (Or.inl ⟨s, hs, rfl⟩) }
      have h1 : F.map f012 τ = F.map f012H (F.map (hornIncl 3 ⟨2, by omega⟩) τ) := by
        rw [← hF.map_comp]; apply hF.map_congr; intro _ _; rfl
      rw [h1, hτ, ← hF.map_comp]
      let f012K : SimplicialMap (stdSimplex 2) K012 :=
        { toFun := f012.toFun, mono := f012.mono
          map_mem := fun s hs => by
            rw [dedupAdj_map_strict (hstrict_tri _ _ _ (by decide) (by decide)) s ((stdSimplex 2).valid s hs).2,
                mem_imgComplex_iff f012]
            exact ⟨s, hs, rfl⟩ }
      have h3 : F.map (SimplicialMap.comp castH f012H) sH =
          F.map f012K (F.map (unionInl K012 K123) (F.map (unionInl (union K012 K123) K023) sH)) := by
        rw [← hF.map_comp, ← hF.map_comp]; apply hF.map_congr; intro _ _; rfl
      rw [h3, hsH1, hsU1]
      dsimp only [s012, liftTri]
      rw [← hF.map_comp]
      apply map_eq_of_id hF; intro i _; rcases i with ⟨iv, _⟩; (rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl) <;> (simp [SimplicialMap.comp, f012K, f012, triMap]; try decide)
    have hτ_123 : F.map f123 τ = σ123 := by
      let f123H : SimplicialMap (stdSimplex 2) (horn 3 ⟨2, by omega⟩) :=
        { toFun := f123.toFun, mono := f123.mono
          map_mem := fun s hs => by
            rw [hhorn3_eq, dedupAdj_map_strict (hstrict_tri _ _ _ (by decide) (by decide)) s ((stdSimplex 2).valid s hs).2]
            simp only [union, Bool.or_eq_true, K123, mem_imgComplex_iff f123]
            exact Or.inl (Or.inr ⟨s, hs, rfl⟩) }
      have h1 : F.map f123 τ = F.map f123H (F.map (hornIncl 3 ⟨2, by omega⟩) τ) := by
        rw [← hF.map_comp]; apply hF.map_congr; intro _ _; rfl
      rw [h1, hτ, ← hF.map_comp]
      let f123K : SimplicialMap (stdSimplex 2) K123 :=
        { toFun := f123.toFun, mono := f123.mono
          map_mem := fun s hs => by
            rw [dedupAdj_map_strict (hstrict_tri _ _ _ (by decide) (by decide)) s ((stdSimplex 2).valid s hs).2,
                mem_imgComplex_iff f123]
            exact ⟨s, hs, rfl⟩ }
      have h3 : F.map (SimplicialMap.comp castH f123H) sH =
          F.map f123K (F.map (unionInr K012 K123) (F.map (unionInl (union K012 K123) K023) sH)) := by
        rw [← hF.map_comp, ← hF.map_comp]; apply hF.map_congr; intro _ _; rfl
      rw [h3, hsH1, hsU2]
      dsimp only [s123, liftTri]
      rw [← hF.map_comp]
      apply map_eq_of_id hF; intro i _; rcases i with ⟨iv, _⟩; (rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl) <;> (simp [SimplicialMap.comp, f123K, f123, triMap]; try decide)
    have hτ_023 : F.map f023 τ = σ023 := by
      let f023H : SimplicialMap (stdSimplex 2) (horn 3 ⟨2, by omega⟩) :=
        { toFun := f023.toFun, mono := f023.mono
          map_mem := fun s hs => by
            rw [hhorn3_eq, dedupAdj_map_strict (hstrict_tri _ _ _ (by decide) (by decide)) s ((stdSimplex 2).valid s hs).2]
            simp only [union, Bool.or_eq_true, K023, mem_imgComplex_iff f023]
            exact Or.inr ⟨s, hs, rfl⟩ }
      have h1 : F.map f023 τ = F.map f023H (F.map (hornIncl 3 ⟨2, by omega⟩) τ) := by
        rw [← hF.map_comp]; apply hF.map_congr; intro _ _; rfl
      rw [h1, hτ, ← hF.map_comp]
      let f023K : SimplicialMap (stdSimplex 2) K023 :=
        { toFun := f023.toFun, mono := f023.mono
          map_mem := fun s hs => by
            rw [dedupAdj_map_strict (hstrict_tri _ _ _ (by decide) (by decide)) s ((stdSimplex 2).valid s hs).2,
                mem_imgComplex_iff f023]
            exact ⟨s, hs, rfl⟩ }
      have h3 : F.map (SimplicialMap.comp castH f023H) sH =
          F.map f023K (F.map (unionInr (union K012 K123) K023) sH) := by
        rw [← hF.map_comp]; apply hF.map_congr; intro _ _; rfl
      rw [h3, hsH2]
      dsimp only [s023, liftTri]
      rw [← hF.map_comp]
      apply map_eq_of_id hF; intro i _; rcases i with ⟨iv, _⟩; (rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl) <;> (simp [SimplicialMap.comp, f023K, f023, triMap]; try decide)
    -- Now read off associativity on face f013 τ!
    have h013 := hmul_tri (F.map f013 τ)
    have e01 : F.map edge01 (F.map f013 τ) = a := by
      have : F.map edge01 (F.map f013 τ) = F.map edge01 (F.map f012 τ) := by
        rw [← hF.map_comp, ← hF.map_comp]
        apply hF.map_congr; intro i _; rcases i with ⟨iv, _⟩
        (rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl) <;>
          simp [SimplicialMap.comp, f013, f012, triMap, edge01]
      rw [this, hτ_012, hσ012_1]
    have e13 : F.map edge12 (F.map f013 τ) = mulG b c := by
      have : F.map edge12 (F.map f013 τ) = F.map edge02 (F.map f123 τ) := by
        rw [← hF.map_comp, ← hF.map_comp]
        apply hF.map_congr; intro i _; rcases i with ⟨iv, _⟩
        (rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl) <;>
          simp [SimplicialMap.comp, f013, f123, triMap, edge12, edge02]
      rw [this, hτ_123, hmul_tri σ123, hσ123_1, hσ123_2]
    have e03 : F.map edge02 (F.map f013 τ) = mulG (mulG a b) c := by
      have : F.map edge02 (F.map f013 τ) = F.map edge02 (F.map f023 τ) := by
        rw [← hF.map_comp, ← hF.map_comp]
        apply hF.map_congr; intro i _; rcases i with ⟨iv, _⟩
        (rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl) <;>
          simp [SimplicialMap.comp, f013, f023, triMap, edge02]
      rw [this, hτ_023, hmul_tri σ023, hσ023_1, hσ023_2]
    rw [e01, e13, e03] at h013
    exact h013
  -- Right inverse from hbij_01_02, hence left inverse too!
  let invG : G → G := fun a => F.map edge12 (Classical.choose (hbij_01_02.2 (a, oneG)))
  have hmul_inv : ∀ a : G, mulG a (invG a) = oneG := by
    intro a
    let σ := Classical.choose (hbij_01_02.2 (a, oneG))
    have hσ := Classical.choose_spec (hbij_01_02.2 (a, oneG))
    have hσ1 : F.map edge01 σ = a := congrArg Prod.fst hσ
    have hσ2 : F.map edge02 σ = oneG := congrArg Prod.snd hσ
    have ht := hmul_tri σ
    rw [hσ1, hσ2] at ht
    exact ht.symm
  have hinv_mul : ∀ a : G, mulG (invG a) a = oneG := by
    intro a
    calc mulG (invG a) a
        = mulG (mulG (invG a) a) oneG := (hmul_one _).symm
      _ = mulG (mulG (invG a) a) (mulG (invG a) (invG (invG a))) := by rw [hmul_inv (invG a)]
      _ = mulG (invG a) (mulG (mulG a (invG a)) (invG (invG a))) := by rw [hmul_assoc, hmul_assoc]
      _ = mulG (invG a) (mulG oneG (invG (invG a))) := by rw [hmul_inv a]
      _ = mulG (invG a) (invG (invG a)) := by rw [hone_mul]
      _ = oneG := hmul_inv (invG a)
  let instG : Group G :=
    { mul := mulG
      mul_assoc := hmul_assoc
      one := oneG
      one_mul := hone_mul
      mul_one := hmul_one
      inv := invG
      inv_mul_cancel := hinv_mul }
  -- Build natural isomorphism η : SheafHom F (nerveData G)
  let η : SheafHom F (@nerveData G instG) :=
    { app := fun K s =>
        { val := fun u v huv hmem => F.map (edgeMap K u v huv hmem) s
          cocycle := fun u v w huv hvw hmem => by
            let σ := F.map (triMap K u v w huv hvw hmem) s
            have ht := hmul_tri σ
            have e01 : F.map edge01 σ = F.map (edgeMap K u v huv (mem_pair_of_mem_triple_01 huv hmem)) s := by
              rw [← hF.map_comp]; apply hF.map_congr; intro i _; rcases i with ⟨iv, _⟩
              (rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl) <;> simp [SimplicialMap.comp, triMap, edgeMap, edge01]
            have e12 : F.map edge12 σ = F.map (edgeMap K v w hvw (mem_pair_of_mem_triple_12 hvw hmem)) s := by
              rw [← hF.map_comp]; apply hF.map_congr; intro i _; rcases i with ⟨iv, _⟩
              (rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl) <;> simp [SimplicialMap.comp, triMap, edgeMap, edge12]
            have e02 : F.map edge02 σ = F.map (edgeMap K u w (Nat.lt_trans huv hvw) (mem_pair_of_mem_triple_02 huv hvw hmem)) s := by
              rw [← hF.map_comp]; apply hF.map_congr; intro i _; rcases i with ⟨iv, _⟩
              (rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl) <;> simp [SimplicialMap.comp, triMap, edgeMap, edge02]
            rw [e01, e12, e02] at ht
            exact ht.symm }
      natural := fun {n m K L} f s => by
        apply cocycle_ext; intro u v huv hmem
        dsimp [nerveData, cocyclePullback]
        by_cases hlt : (f.toFun u).val < (f.toFun v).val
        · rw [dif_pos hlt, ← hF.map_comp]
          apply hF.map_congr; intro i _
          rcases i with ⟨iv, _⟩
          (rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl) <;> simp [SimplicialMap.comp, edgeMap]
        · rw [dif_neg hlt]
          have heq : f.toFun u = f.toFun v :=
            Fin.ext (Nat.le_antisymm (f.mono u v (Nat.le_of_lt huv)) (Nat.not_lt.mp hlt))
          let ptInL : SimplicialMap (stdSimplex 0) L :=
            { toFun := fun _ => f.toFun u
              mono := fun _ _ _ => Nat.le_refl _
              map_mem := fun l hl => by
                have hv := (stdSimplex 0).valid l hl
                cases l with
                | nil => exact absurd rfl hv.1
                | cons a tl =>
                  cases tl with
                  | nil =>
                    exact f.map_mem [u] (K.downward [u] [u, v] hmem (by simp) (by simp [strictlySorted]) (by simp))
                  | cons b _ => have hst := hv.2; simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hst; omega }
          rw [← hF.map_comp]
          have hfac : F.map (SimplicialMap.comp f (edgeMap K u v huv hmem)) s =
              F.map (SimplicialMap.comp ptInL constToPoint) s :=
            hF.map_congr _ _ (fun i _ => by
              rcases i with ⟨iv, _⟩
              rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl
              · rfl
              · exact heq.symm) s
          rw [hfac, hF.map_comp]
          exact (honeG (F.map ptInL s)).symm }
  -- Prove η.app K is bijective for all K by induction on simplex count!
  have hallSorted_mem : ∀ {n : Nat} (s : List (Fin n)), strictlySorted s = true → s ∈ allSorted n := by
    intro n
    induction n with
    | zero =>
      intro s _
      cases s with
      | nil => simp [allSorted]
      | cons a _ => exact Fin.elim0 a
    | succ n ih =>
      intro s hs
      have hlast : ∀ (l : List (Fin (n + 1))), strictlySorted l = true →
          (∀ x ∈ l, x.val < n) ∨ ∃ l', strictlySorted l' = true ∧ (∀ x ∈ l', x.val < n) ∧ l = l' ++ [⟨n, by omega⟩] := by
        intro l
        induction l with
        | nil => intro _; exact Or.inl (fun _ h => absurd h (by simp))
        | cons a tl iht =>
          intro h
          have htl_sort : strictlySorted tl = true := by
            cases tl with | nil => rfl | cons _ _ => simp only [strictlySorted, Bool.and_eq_true] at h; exact h.2
          rcases iht htl_sort with hall | ⟨l', hl's, hl'lt, rfl⟩
          · by_cases ha : a.val < n
            · exact Or.inl (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact ha; exact hall x hx')
            · have han : a = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
              cases tl with
              | nil => exact Or.inr ⟨[], rfl, fun _ h => absurd h (by simp), by simp [han]⟩
              | cons b _ =>
                simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
                have : a.val = n := congrArg Fin.val han
                omega
          · have ha_lt : a.val < n := by
              cases l' with
              | nil =>
                simp only [List.nil_append, strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
                exact h.1
              | cons b _ =>
                simp only [List.cons_append, strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
                exact Nat.lt_trans h.1 (hl'lt b (List.mem_cons_self ..))
            have has : strictlySorted (a :: l') = true := by
              cases l' with
              | nil => rfl
              | cons b _ =>
                simp only [List.cons_append, strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
                exact ⟨h.1, hl's⟩
            exact Or.inr ⟨a :: l', has, fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'; exact ha_lt; exact hl'lt x hx', rfl⟩
      have hshrink : ∀ (l : List (Fin (n + 1))), strictlySorted l = true → (∀ x ∈ l, x.val < n) →
          ∃ t : List (Fin n), strictlySorted t = true ∧ t.map (fun i => (⟨i.val, by omega⟩ : Fin (n + 1))) = l := by
        intro l
        induction l with
        | nil => intro _ _; exact ⟨[], rfl, rfl⟩
        | cons a tl ihl =>
          intro h hlt
          have htl_s : strictlySorted tl = true := by
            cases tl with | nil => rfl | cons _ _ => simp only [strictlySorted, Bool.and_eq_true] at h; exact h.2
          rcases ihl htl_s (fun x hx => hlt x (List.mem_cons_of_mem a hx)) with ⟨t, hts, htm⟩
          have ha : a.val < n := hlt a (List.mem_cons_self ..)
          refine ⟨⟨a.val, ha⟩ :: t, ?_, by simp [htm]⟩
          cases t with
          | nil => rfl
          | cons b bs =>
            cases tl with
            | nil => simp at htm
            | cons c cs =>
              have hbc : (⟨b.val, by omega⟩ : Fin (n + 1)) = c := (List.cons.inj htm).1
              simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
              exact ⟨by rw [← hbc] at h; exact h.1, hts⟩
      simp only [allSorted, List.mem_append, List.mem_map]
      rcases hlast s hs with hall | ⟨l', hl's, hl'lt, rfl⟩
      · rcases hshrink s hs hall with ⟨t, hts, htm⟩
        exact Or.inl ⟨t, ih t hts, htm⟩
      · rcases hshrink l' hl's hl'lt with ⟨t, hts, htm⟩
        exact Or.inr ⟨l', ⟨t, ih t hts, htm⟩, rfl⟩
  let simpCount : {n : Nat} → SimplicialComplex n → Nat := fun {n} K =>
    ((allSorted n).filter (fun s => K.mem s)).length
  have hcount_lt : ∀ {n : Nat} (L K : SimplicialComplex n),
      (∀ s, L.mem s = true → K.mem s = true) →
      (∃ s, K.mem s = true ∧ L.mem s = false) →
      simpCount L < simpCount K := by
    intro n L K hsub ⟨s₀, hs₀K, hs₀L⟩
    have hfilt : ∀ (ls : List (List (Fin n))),
        (∀ s, L.mem s = true → K.mem s = true) →
        (ls.filter (fun s => L.mem s)).length ≤ (ls.filter (fun s => K.mem s)).length ∧
        (s₀ ∈ ls → (ls.filter (fun s => L.mem s)).length < (ls.filter (fun s => K.mem s)).length) := by
      intro ls hle
      induction ls with
      | nil => exact ⟨Nat.le_refl 0, fun h => absurd h (by simp)⟩
      | cons a as ih =>
        simp only [List.filter_cons]
        by_cases hL : L.mem a = true
        · have hK : K.mem a = true := hle a hL
          simp only [hL, hK, ↓reduceIte, List.length_cons]
          exact ⟨Nat.succ_le_succ ih.1, fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm'
            · rw [hs₀L] at hL; exact Bool.noConfusion hL
            · exact Nat.succ_lt_succ (ih.2 hm')⟩
        · have hLf : L.mem a = false := Bool.eq_false_iff.mpr hL
          simp only [hLf, Bool.false_eq_true, ↓reduceIte]
          by_cases hK : K.mem a = true
          · simp only [hK, ↓reduceIte, List.length_cons]
            exact ⟨Nat.le_succ_of_le ih.1, fun _ => Nat.lt_succ_of_le ih.1⟩
          · have hKf : K.mem a = false := Bool.eq_false_iff.mpr hK
            simp only [hKf, Bool.false_eq_true, ↓reduceIte]
            exact ⟨ih.1, fun hm => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · rw [hs₀K] at hKf; exact Bool.noConfusion hKf
              · exact ih.2 hm'⟩
    exact (hfilt (allSorted n) hsub).2 (hallSorted_mem s₀ (K.valid s₀ hs₀K).2)
  -- Strong induction on `m = simpCount K`
  have hη_bij : ∀ (m : Nat) {n : Nat} (K : SimplicialComplex n),
      simpCount K ≤ m → Function.Bijective (η.app K) := by
    intro m
    induction m with
    | zero =>
      intro n K hle
      have hempty : K = emptyComplex n := by
        cases K with
        | mk memK validK downK =>
          dsimp only [emptyComplex]; congr 1; funext s
          cases ht : memK s
          · rfl
          · exfalso
            have hmem_all := hallSorted_mem s (validK s ht).2
            have hmem_filt : s ∈ (allSorted n).filter (fun s => memK s) :=
              List.mem_filter.mpr ⟨hmem_all, ht⟩
            have hpos : 0 < ((allSorted n).filter (fun s => memK s)).length :=
              List.length_pos_of_mem hmem_filt
            dsimp only [simpCount] at hle
            omega
      subst hempty
      exact ⟨fun a b _ => (hF.empty_unique n).2 a b,
             fun c => ⟨Classical.choice (hF.empty_unique n).1, ((nerveData_isGroupSheaf G).empty_unique n).2 _ c⟩⟩
    | succ m ih =>
      intro n K hle
      by_cases hne : ∃ s, K.mem s = true
      · -- Pick a simplex t₀ of K of maximal length!
        have hex_max : ∃ t₀ : List (Fin n), K.mem t₀ = true ∧ ∀ s, K.mem s = true → s.length ≤ t₀.length := by
          let flt := (allSorted n).filter (fun s => K.mem s)
          have hflt_ne : flt ≠ [] := by
            rcases hne with ⟨s, hs⟩
            exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hallSorted_mem s (K.valid s hs).2, hs⟩)
          have hmax_list : ∀ (ls : List (List (Fin n))), ls ≠ [] →
              ∃ t ∈ ls, ∀ s ∈ ls, s.length ≤ t.length := by
            intro ls
            induction ls with
            | nil => intro h; exact absurd rfl h
            | cons a as ihls =>
              intro _
              cases as with
              | nil => exact ⟨a, List.mem_cons_self .., fun s hs => by simp at hs; rw [hs]; exact Nat.le_refl _⟩
              | cons b bs =>
                rcases ihls (by simp) with ⟨t, ht, htle⟩
                by_cases hab : a.length ≤ t.length
                · exact ⟨t, List.mem_cons_of_mem a ht, fun s hs => by
                    rcases List.mem_cons.mp hs with rfl | hs'; exact hab; exact htle s hs'⟩
                · exact ⟨a, List.mem_cons_self .., fun s hs => by
                    rcases List.mem_cons.mp hs with rfl | hs'; exact Nat.le_refl _; exact Nat.le_trans (htle s hs') (by omega)⟩
          rcases hmax_list flt hflt_ne with ⟨t₀, ht₀, hle₀⟩
          exact ⟨t₀, (List.mem_filter.mp ht₀).2, fun s hs =>
            hle₀ s (List.mem_filter.mpr ⟨hallSorted_mem s (K.valid s hs).2, hs⟩)⟩
        rcases hex_max with ⟨t₀, ht₀K, ht₀_max⟩
        -- Let L be K with t₀ removed
        let L : SimplicialComplex n :=
          { mem := fun s => K.mem s && !(s == t₀)
            valid := fun s h => by simp only [Bool.and_eq_true] at h; exact K.valid s h.1
            downward := fun s t ht hne' hsort hsub => by
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at ht ⊢
              refine ⟨K.downward s t ht.1 hne' hsort hsub, fun heq => ?_⟩
              subst s
              -- s = t₀ ⊆ t with t ∈ K and t.length ≤ t₀.length implies t = t₀!
              have hlen_le : t₀.length ≤ t.length := by
                have hlt_all : ∀ {x : Fin n} {xs : List (Fin n)},
                    strictlySorted (x :: xs) = true → ∀ y, y ∈ xs → x.val < y.val := by
                  intro x xs; induction xs generalizing x with
                  | nil => intro _ _ hy; exact absurd hy (by simp)
                  | cons z zs ihx =>
                    intro hxs y hy; simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hxs
                    rcases List.mem_cons.mp hy with rfl | hy'; exact hxs.1; exact Nat.lt_trans hxs.1 (ihx hxs.2 y hy')
                have htail : ∀ {x : Fin n} {xs : List (Fin n)}, strictlySorted (x :: xs) = true → strictlySorted xs = true := by
                  intro x xs hxs; cases xs with | nil => rfl | cons _ _ => simp only [strictlySorted, Bool.and_eq_true] at hxs; exact hxs.2
                have hlen : ∀ (l₁ l₂ : List (Fin n)), strictlySorted l₁ = true → strictlySorted l₂ = true →
                    (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length ∧ (l₁.length = l₂.length → l₁ = l₂) := by
                  intro l₁; induction l₁ with
                  | nil => intro l₂ _ _ _; exact ⟨Nat.zero_le _, fun h => by cases l₂ with | nil => rfl | cons _ _ => exact absurd h (by simp)⟩
                  | cons a as iha =>
                    intro l₂ hs1 hs2 hinc; induction l₂ with
                    | nil => exact absurd (hinc a (List.mem_cons_self ..)) (by simp)
                    | cons b bs ihb =>
                      rcases List.mem_cons.mp (hinc a (List.mem_cons_self ..)) with rfl | habs
                      · have hrec := iha bs (htail hs1) (htail hs2) (fun x hx => by
                          rcases List.mem_cons.mp (hinc x (List.mem_cons_of_mem a hx)) with rfl | hx'
                          · exact absurd (hlt_all hs1 x hx) (Nat.lt_irrefl _)
                          · exact hx')
                        exact ⟨Nat.succ_le_succ hrec.1, fun he => congrArg (a :: ·) (hrec.2 (Nat.succ.inj he))⟩
                      · have hba := hlt_all hs2 a habs
                        have hrec := ihb (htail hs2) (fun x hx => by
                          rcases List.mem_cons.mp hx with rfl | hx'
                          · exact habs
                          · rcases List.mem_cons.mp (hinc x (List.mem_cons_of_mem a hx')) with rfl | hx''
                            · exact absurd (Nat.lt_trans hba (hlt_all hs1 x hx')) (Nat.lt_irrefl _)
                            · exact hx'')
                        exact ⟨Nat.le_succ_of_le hrec.1, fun he => absurd he (Nat.ne_of_lt (Nat.lt_succ_of_le hrec.1))⟩
                exact (hlen t₀ t hsort (K.valid t ht.1).2 hsub).1
              have hlen_eq : t₀.length = t.length := Nat.le_antisymm hlen_le (ht₀_max t ht.1)
              -- Same length and subset with both strictlySorted implies t₀ = t
              have hlt_all : ∀ {x : Fin n} {xs : List (Fin n)},
                  strictlySorted (x :: xs) = true → ∀ y, y ∈ xs → x.val < y.val := by
                intro x xs; induction xs generalizing x with
                | nil => intro _ _ hy; exact absurd hy (by simp)
                | cons z zs ihx =>
                  intro hxs y hy; simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hxs
                  rcases List.mem_cons.mp hy with rfl | hy'; exact hxs.1; exact Nat.lt_trans hxs.1 (ihx hxs.2 y hy')
              have htail : ∀ {x : Fin n} {xs : List (Fin n)}, strictlySorted (x :: xs) = true → strictlySorted xs = true := by
                intro x xs hxs; cases xs with | nil => rfl | cons _ _ => simp only [strictlySorted, Bool.and_eq_true] at hxs; exact hxs.2
              have hlen : ∀ (l₁ l₂ : List (Fin n)), strictlySorted l₁ = true → strictlySorted l₂ = true →
                  (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length ∧ (l₁.length = l₂.length → l₁ = l₂) := by
                intro l₁; induction l₁ with
                | nil => intro l₂ _ _ _; exact ⟨Nat.zero_le _, fun h => by cases l₂ with | nil => rfl | cons _ _ => exact absurd h (by simp)⟩
                | cons a as iha =>
                  intro l₂ hs1 hs2 hinc; induction l₂ with
                  | nil => exact absurd (hinc a (List.mem_cons_self ..)) (by simp)
                  | cons b bs ihb =>
                    rcases List.mem_cons.mp (hinc a (List.mem_cons_self ..)) with rfl | habs
                    · have hrec := iha bs (htail hs1) (htail hs2) (fun x hx => by
                        rcases List.mem_cons.mp (hinc x (List.mem_cons_of_mem a hx)) with rfl | hx'
                        · exact absurd (hlt_all hs1 x hx) (Nat.lt_irrefl _)
                        · exact hx')
                      exact ⟨Nat.succ_le_succ hrec.1, fun he => congrArg (a :: ·) (hrec.2 (Nat.succ.inj he))⟩
                    · have hba := hlt_all hs2 a habs
                      have hrec := ihb (htail hs2) (fun x hx => by
                        rcases List.mem_cons.mp hx with rfl | hx'
                        · exact habs
                        · rcases List.mem_cons.mp (hinc x (List.mem_cons_of_mem a hx')) with rfl | hx''
                          · exact absurd (Nat.lt_trans hba (hlt_all hs1 x hx')) (Nat.lt_irrefl _)
                          · exact hx'')
                      exact ⟨Nat.le_succ_of_le hrec.1, fun he => absurd he (Nat.ne_of_lt (Nat.lt_succ_of_le hrec.1))⟩
              exact ht.2 ((hlen t₀ t hsort (K.valid t ht.1).2 hsub).2 hlen_eq).symm }
        -- Build the simplex map f : stdSimplex d → K with image t₀
        have ht₀_len : 1 ≤ t₀.length := by
          cases t₀ with | nil => exact absurd rfl (K.valid [] ht₀K).1 | cons _ _ => simp
        let d := t₀.length - 1
        have hd_eq : d + 1 = t₀.length := by omega
        have hf_strict : ∀ i j : Fin (d + 1), i.val < j.val →
            (t₀.get ⟨i.val, by omega⟩).val < (t₀.get ⟨j.val, by omega⟩).val := by
          have hget : ∀ (l : List (Fin n)), strictlySorted l = true →
              ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), i < j →
                (l.get ⟨i, hi⟩).val < (l.get ⟨j, hj⟩).val := by
            intro l; induction l with
            | nil => intro _ _ _ hi; simp at hi
            | cons a tl ihl =>
              intro h i j hi hj hij
              cases i with
              | zero =>
                cases j with
                | zero => omega
                | succ j' =>
                  have hlt_all : ∀ {x : Fin n} {xs : List (Fin n)},
                      strictlySorted (x :: xs) = true → ∀ y, y ∈ xs → x.val < y.val := by
                    intro x xs; induction xs generalizing x with
                    | nil => intro _ _ hy; exact absurd hy (by simp)
                    | cons z zs ihx =>
                      intro hxs y hy; simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hxs
                      rcases List.mem_cons.mp hy with rfl | hy'; exact hxs.1; exact Nat.lt_trans hxs.1 (ihx hxs.2 y hy')
                  exact hlt_all h (tl.get ⟨j', by simp at hj; omega⟩) (List.get_mem ..)
              | succ i' =>
                cases j with
                | zero => omega
                | succ j' =>
                  have htl_s : strictlySorted tl = true := by
                    cases tl with | nil => simp at hi | cons _ _ => simp only [strictlySorted, Bool.and_eq_true] at h; exact h.2
                  exact ihl htl_s i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)
          intro i j hij
          exact hget t₀ (K.valid t₀ ht₀K).2 i.val j.val (by omega) (by omega) hij
        let f : SimplicialMap (stdSimplex d) K :=
          { toFun := fun i => t₀.get ⟨i.val, by omega⟩
            mono := fun i j hij => by
              rcases Nat.eq_or_lt_of_le hij with heq | hlt
              · have : i = j := Fin.ext heq; rw [this]; exact Nat.le_refl _
              · exact Nat.le_of_lt (hf_strict i j hlt)
            map_mem := fun s hs => by
              have hv := (stdSimplex d).valid s hs
              rw [dedupAdj_map_strict hf_strict s hv.2]
              apply K.downward _ t₀ ht₀K
                (by cases s with | nil => exact absurd rfl hv.1 | cons _ _ => simp)
                (strictlySorted_map_strict hf_strict s hv.2)
              intro x hx
              rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
              exact List.get_mem .. }
        let Δ := imgComplex f hf_strict
        have hK_eq : K = union L Δ := by
          cases K with
          | mk memK validK downK =>
            dsimp only [union, L, Δ]
            congr 1; funext s
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
              mem_imgComplex_iff f hf_strict]
            constructor
            · intro hs
              by_cases hst : s = t₀
              · subst hst
                refine Or.inr ⟨List.finRange (d + 1), ?_, ?_⟩
                · simp only [stdSimplex, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
                  have hfr_ne : List.finRange (d + 1) ≠ [] := by simp [List.finRange_succ]
                  have hfr_sort : ∀ k : Nat, strictlySorted (List.finRange k) = true := by
                    intro k; induction k with
                    | zero => rfl
                    | succ k ihk =>
                      rw [List.finRange_succ]
                      cases k with
                      | zero => rfl
                      | succ k' =>
                        rw [List.finRange_succ, List.map_cons]
                        simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq]
                        refine ⟨by simp, ?_⟩
                        have hmap_s : ∀ (l : List (Fin (k' + 1))), strictlySorted l = true →
                            strictlySorted (l.map Fin.succ) = true := by
                          intro l; induction l with
                          | nil => intro _; rfl
                          | cons a tl ihl =>
                            cases tl with
                            | nil => intro _; rfl
                            | cons b rest =>
                              intro h; simp only [List.map_cons, strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
                              exact ⟨Nat.succ_lt_succ h.1, ihl h.2⟩
                        have h := hmap_s (List.finRange (k' + 1)) ihk
                        rw [List.finRange_succ, List.map_cons] at h
                        exact h
                  exact ⟨hfr_ne, hfr_sort (d + 1)⟩
                · apply List.ext_get (by simp; omega)
                  intro i h1 h2
                  simp [f]
              · exact Or.inl ⟨hs, hst⟩
            · rintro (⟨hs, _⟩ | ⟨t, ht, rfl⟩)
              · exact hs
              · have := f.map_mem t ht
                rw [dedupAdj_map_strict hf_strict t ((stdSimplex d).valid t ht).2] at this
                exact this
        -- By glue on L and Δ, η.app K is bijective if η.app L, η.app Δ, and η.app (inter L Δ) are bijective!
        have hL_lt : simpCount L < simpCount K :=
          hcount_lt L K (fun s hs => by simp only [L, Bool.and_eq_true] at hs; exact hs.1)
            ⟨t₀, ht₀K, by simp [L]⟩
        have hL_bij : Function.Bijective (η.app L) := ih L (by omega)
        have hI_lt : simpCount (inter L Δ) < simpCount K :=
          hcount_lt (inter L Δ) K (fun s hs => by simp only [inter, L, Bool.and_eq_true] at hs; exact hs.1.1)
            ⟨t₀, ht₀K, by simp [inter, L]⟩
        have hI_bij : Function.Bijective (η.app (inter L Δ)) := ih (inter L Δ) (by omega)
        -- And η.app Δ is bijective because Δ ≃ stdSimplex d:
        -- For d = 0: both singletons; for d = 1: nerveEdgeEval; for d ≥ 2: horn d 0 has fewer simplices than K!
        have hΔ_bij : Function.Bijective (η.app Δ) := by
          -- First show η.app (stdSimplex d) is bijective
          have hstd_bij : Function.Bijective (η.app (stdSimplex d)) := by
            match hd_eq : d with
            | 0 =>
              exact ⟨fun a b _ => hF.point_unique.2 a b,
                fun c => ⟨pt0, ((nerveData_isGroupSheaf G).point_unique).2 _ c⟩⟩
            | 1 =>
              have hev : ∀ g : G, nerveEdgeEval G (η.app (stdSimplex 1) g) = g := fun g => by
                dsimp [nerveEdgeEval, η]
                apply map_eq_of_id hF; intro i _; rcases i with ⟨iv, _⟩
                (rcases (show iv = 0 ∨ iv = 1 by omega) with rfl | rfl) <;> simp [edgeMap]
              have hcomp : (fun g => nerveEdgeEval G (η.app (stdSimplex 1) g)) = id := funext hev
              exact ⟨fun a b h => by have := congrArg (nerveEdgeEval G) h; rw [hev, hev] at this; exact this,
                fun c => ⟨nerveEdgeEval G c, (nerveEdgeEval_bijective G).1 (hev (nerveEdgeEval G c))⟩⟩
            | d' + 2 =>
              have hhorn_lt : simpCount (horn (d' + 2) ⟨0, by omega⟩) < simpCount K := by
                have hall_nodup : ∀ k : Nat, (allSorted k).Nodup := by
                  intro k; induction k with
                  | zero => simp [allSorted]
                  | succ k ihk =>
                    simp only [allSorted, List.nodup_append]
                    have hinj1 : Function.Injective (fun l : List (Fin k) => l.map (fun i : Fin k => (⟨i.val, by omega⟩ : Fin (k + 1)))) := by
                      intro l₁ l₂ h
                      induction l₁ generalizing l₂ with
                      | nil => cases l₂ with | nil => rfl | cons _ _ => simp at h
                      | cons a as iha =>
                        cases l₂ with
                        | nil => simp at h
                        | cons b bs =>
                          simp only [List.map_cons, List.cons.injEq] at h
                          exact congrArg₂ List.cons (Fin.ext (by have := congrArg Fin.val h.1; exact this)) (iha h.2)
                    have hnd1 : ((allSorted k).map (fun l => l.map (fun i => (⟨i.val, by omega⟩ : Fin (k + 1))))).Nodup :=
                      List.Pairwise.map _ (fun _ _ hne heq => hne (hinj1 heq)) ihk
                    refine ⟨hnd1, List.Pairwise.map _ (fun _ _ hne heq => hne (List.append_inj_left' heq rfl)) hnd1, ?_⟩
                    intro l₁ hl₁ l₂ hl₂ heq
                    subst heq
                    rcases List.mem_map.mp hl₁ with ⟨t₁, _, ht₁⟩
                    rcases List.mem_map.mp hl₂ with ⟨l', hl', hl₂'⟩
                    have hmem_n : (⟨k, by omega⟩ : Fin (k + 1)) ∈ l₁ := by rw [← hl₂']; simp
                    rw [← ht₁] at hmem_n
                    rcases List.mem_map.mp hmem_n with ⟨i, _, hi⟩
                    have hi1 := congrArg Fin.val hi
                    have hi2 := i.isLt
                    dsimp only at hi1
                    omega
                have hnodup_le : ∀ {α : Type} [DecidableEq α] (l₁ l₂ : List α),
                    l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
                  intro α _ l₁; induction l₁ with
                  | nil => intro _ _ _; exact Nat.zero_le _
                  | cons a as iha =>
                    intro l₂ hnd hsub
                    rw [List.nodup_cons] at hnd
                    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
                    have hrec := iha (l₂.erase a) hnd.2 (fun x hx => by
                      have hx2 := hsub x (List.mem_cons_of_mem a hx)
                      exact (List.mem_erase_of_ne (fun heq => by subst heq; exact hnd.1 hx)).mpr hx2)
                    have herase : (l₂.erase a).length + 1 = l₂.length := by
                      rw [List.length_erase_of_mem ha]
                      have hpos := List.length_pos_of_mem ha
                      omega
                    simp only [List.length_cons]
                    omega
                let f' : Fin (d' + 2 + 1) → Fin n := fun i => f.toFun ⟨i.val, by omega⟩
                let l₁ := ((allSorted (d' + 2 + 1)).filter (fun t => (horn (d' + 2) ⟨0, by omega⟩).mem t)).map (List.map f')
                have hfinj : Function.Injective f' := fun i j hij => by
                  by_contra hne
                  have hne' : i.val ≠ j.val := fun heq => hne (Fin.ext heq)
                  have hv : (t₀.get ⟨i.val, by omega⟩).val = (t₀.get ⟨j.val, by omega⟩).val := congrArg Fin.val hij
                  rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
                  · have h := hf_strict ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hlt; dsimp only at h; omega
                  · have h := hf_strict ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ hgt; dsimp only at h; omega
                have hmap_inj : Function.Injective (List.map f') := by
                  intro l₁; induction l₁ with
                  | nil => intro l₂ h; cases l₂ with | nil => rfl | cons _ _ => simp at h
                  | cons a as iha =>
                    intro l₂ h; cases l₂ with
                    | nil => simp at h
                    | cons b bs => simp only [List.map_cons, List.cons.injEq] at h; exact congrArg₂ List.cons (hfinj h.1) (iha h.2)
                have hl₁_nd : l₁.Nodup :=
                  List.Pairwise.map _ (fun _ _ hne heq => hne (hmap_inj heq)) ((hall_nodup (d' + 2 + 1)).filter _)
                have hl₁_sub : ∀ s ∈ l₁, s ∈ (allSorted n).filter (fun s => L.mem s) := by
                  intro s hs
                  rcases List.mem_map.mp hs with ⟨t, ht, rfl⟩
                  have htH := (List.mem_filter.mp ht).2
                  let t' : List (Fin (d + 1)) := t.map (fun i => ⟨i.val, by omega⟩)
                  have htS : (stdSimplex d).mem t' = true := by
                    simp only [horn, stdSimplex, Bool.and_eq_true] at htH ⊢
                    refine ⟨by cases t with | nil => simp at htH | cons _ _ => simp [t'], ?_⟩
                    have hss := htH.1.1.2
                    clear ht htH hs
                    induction t with
                    | nil => rfl
                    | cons a tl iht =>
                      cases tl with
                      | nil => rfl
                      | cons b tl2 =>
                        simp only [t', List.map_cons, strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at hss ⊢
                        exact ⟨hss.1, iht hss.2⟩
                  have heq_map : t.map f' = t'.map f.toFun := by
                    simp [t', f', List.map_map, Function.comp_def]
                  have hfK : K.mem (t.map f') = true := by
                    rw [heq_map]
                    have := f.map_mem t' htS
                    rw [dedupAdj_map_strict hf_strict t' ((stdSimplex d).valid t' htS).2] at this
                    exact this
                  have hne_t0 : t.map f' ≠ t₀ := by
                    intro heq
                    have hlen := congrArg List.length heq
                    simp only [List.length_map] at hlen
                    simp only [horn, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at htH
                    omega
                  exact List.mem_filter.mpr ⟨hallSorted_mem _ (K.valid _ hfK).2, by simp [L, hfK, hne_t0]⟩
                have hleL : simpCount (horn (d' + 2) ⟨0, by omega⟩) ≤ simpCount L := by
                  have hlen_eq : simpCount (horn (d' + 2) ⟨0, by omega⟩) = l₁.length := (List.length_map ..).symm
                  rw [hlen_eq]
                  exact hnodup_le l₁ ((allSorted n).filter (fun s => L.mem s)) hl₁_nd hl₁_sub
                omega
              have hhorn_bij : Function.Bijective (η.app (horn (d' + 2) ⟨0, by omega⟩)) :=
                ih (horn (d' + 2) ⟨0, by omega⟩) (by omega)
              have hnat : ∀ s, η.app (horn (d' + 2) ⟨0, by omega⟩) (F.map (hornIncl (d' + 2) ⟨0, by omega⟩) s) =
                  (@nerveData G instG).map (hornIncl (d' + 2) ⟨0, by omega⟩) (η.app (stdSimplex (d' + 2)) s) :=
                fun s => η.natural (hornIncl (d' + 2) ⟨0, by omega⟩) s
              have hFcol := hF.collapse_bij (d' + 2) (by omega) ⟨0, by omega⟩
              have hNcol := (nerveData_isGroupSheaf G).collapse_bij (d' + 2) (by omega) ⟨0, by omega⟩
              exact ⟨fun a b h => hFcol.1 (hhorn_bij.1 (by rw [hnat, hnat, h])),
                fun c => by
                  rcases hhorn_bij.2 ((@nerveData G instG).map (hornIncl (d' + 2) ⟨0, by omega⟩) c) with ⟨sH, hsH⟩
                  rcases hFcol.2 sH with ⟨s, hs⟩
                  exact ⟨s, hNcol.1 (by rw [← hnat, hs, hsH])⟩⟩
          -- Transfer bijectivity from stdSimplex d to Δ via f : stdSimplex d ≃ Δ
          let fΔ : SimplicialMap (stdSimplex d) Δ :=
            { toFun := f.toFun, mono := f.mono
              map_mem := fun s hs => by
                rw [dedupAdj_map_strict hf_strict s ((stdSimplex d).valid s hs).2, mem_imgComplex_iff f hf_strict]
                exact ⟨s, hs, rfl⟩ }
          let go : (r : Nat) → r ≤ d + 1 → Fin n → Fin (d + 1) := fun r =>
            Nat.rec (motive := fun k => k ≤ d + 1 → Fin n → Fin (d + 1))
              (fun _ _ => ⟨0, Nat.zero_lt_succ d⟩)
              (fun r ih hr x => if (f.toFun ⟨r, hr⟩).val ≤ x.val then ⟨r, hr⟩ else ih (Nat.le_of_succ_le hr) x)
              r
          let invΔ : Fin n → Fin (d + 1) := go (d + 1) (Nat.le_refl _)
          have hinv_le : ∀ (r : Nat) (hr : r ≤ d + 1) (x y : Fin n), x.val ≤ y.val →
              (go r hr x).val ≤ (go r hr y).val := by
            intro r; induction r with
            | zero => intro _ _ _ _; exact Nat.le_refl 0
            | succ r ihr =>
              intro hr x y hxy; dsimp only [go]
              by_cases hx : (f.toFun ⟨r, hr⟩).val ≤ x.val
              · rw [if_pos hx, if_pos (Nat.le_trans hx hxy)]; exact Nat.le_refl _
              · rw [if_neg hx]
                by_cases hy : (f.toFun ⟨r, hr⟩).val ≤ y.val
                · rw [if_pos hy]
                  have hb : ∀ (q : Nat) (hq : q ≤ d + 1), (go q hq x).val ≤ q := by
                    intro q; induction q with
                    | zero => intro _; exact Nat.zero_le 0
                    | succ q ihq => intro hq; dsimp only [go]; split; exact Nat.le_succ q; exact Nat.le_trans (ihq _) (Nat.le_succ q)
                  exact hb r (Nat.le_of_succ_le hr)
                · rw [if_neg hy]; exact ihr (Nat.le_of_succ_le hr) x y hxy
          have hinv_f : ∀ i : Fin (d + 1), invΔ (f.toFun i) = i := by
            intro i
            have hgo : ∀ (r : Nat) (hr : r ≤ d + 1), i.val < r → go r hr (f.toFun i) = i := by
              intro r; induction r with
              | zero => intro _ hi; omega
              | succ r ihr =>
                intro hr hi; dsimp only [go]
                by_cases heq : r = i.val
                · have hfi : (⟨r, hr⟩ : Fin (d + 1)) = i := Fin.ext heq; rw [hfi, if_pos (Nat.le_refl _)]
                · rw [if_neg (Nat.not_le_of_gt (hf_strict i ⟨r, hr⟩ (by dsimp only; omega)))]; exact ihr (Nat.le_of_succ_le hr) (by omega)
            exact hgo (d + 1) (Nat.le_refl _) i.isLt
          let gΔ : SimplicialMap Δ (stdSimplex d) :=
            { toFun := invΔ, mono := fun x y hxy => hinv_le (d + 1) (Nat.le_refl _) x y hxy
              map_mem := fun s hs => by
                rcases (mem_imgComplex_iff f hf_strict s).mp hs with ⟨t, ht, rfl⟩
                have htm : (t.map f.toFun).map invΔ = t := by
                  simp [List.map_map, Function.comp_def, hinv_f]
                rw [htm]
                have hstrict_id : ∀ l : List (Fin (d + 1)), strictlySorted l = true → dedupAdj l = l := by
                  intro l; induction l with
                  | nil => intro _; rfl
                  | cons a tl ih =>
                    cases tl with | nil => intro _; rfl | cons b rest =>
                      intro h; simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
                      have hne : a ≠ b := fun heq => Nat.lt_irrefl _ (heq ▸ h.1)
                      simp only [dedupAdj, if_neg hne]; exact congrArg (a :: ·) (ih h.2)
                rw [hstrict_id t ((stdSimplex d).valid t ht).2]; exact ht }
          have hFg : ∀ s : F.sec Δ, F.map gΔ (F.map fΔ s) = s := fun s => by
            rw [← hF.map_comp]
            apply map_eq_of_id hF; intro x hx
            rcases (mem_imgComplex_iff f hf_strict [x]).mp hx with ⟨t, _, htm⟩
            cases t with
            | nil => simp at htm
            | cons i tl =>
              cases tl with
              | nil => have hxi : f.toFun i = x := (List.cons.inj htm).1; dsimp [SimplicialMap.comp, fΔ, gΔ, SimplicialMap.id]; rw [← hxi, hinv_f i]
              | cons _ _ => simp at htm
          have hNg : ∀ c : (@nerveData G instG).sec Δ, (@nerveData G instG).map gΔ ((@nerveData G instG).map fΔ c) = c := fun c => by
            rw [← (nerveData_isGroupSheaf G).map_comp]
            apply map_eq_of_id (nerveData_isGroupSheaf G); intro x hx
            rcases (mem_imgComplex_iff f hf_strict [x]).mp hx with ⟨t, _, htm⟩
            cases t with
            | nil => simp at htm
            | cons i tl =>
              cases tl with
              | nil => have hxi : f.toFun i = x := (List.cons.inj htm).1; dsimp [SimplicialMap.comp, fΔ, gΔ, SimplicialMap.id]; rw [← hxi, hinv_f i]
              | cons _ _ => simp at htm
          have hFf : ∀ s : F.sec (stdSimplex d), F.map fΔ (F.map gΔ s) = s := fun s => by
            rw [← hF.map_comp]; apply map_eq_of_id hF; intro i _; exact hinv_f i
          exact ⟨fun s₁ s₂ h => by
              have h1 := congrArg ((@nerveData G instG).map fΔ) h
              rw [← η.natural fΔ s₁, ← η.natural fΔ s₂] at h1
              have h2 := hstd_bij.1 h1
              rw [← hFg s₁, ← hFg s₂, h2],
            fun c => by
              rcases hstd_bij.2 ((@nerveData G instG).map fΔ c) with ⟨s, hs⟩
              refine ⟨F.map gΔ s, ?_⟩
              rw [η.natural gΔ s, hs, hNg c]⟩
        -- Now combine hL_bij, hΔ_bij, hI_bij via glue on K = union L Δ!
        rw [hK_eq]
        have hFgl := hF.glue L Δ
        have hNgl := (nerveData_isGroupSheaf G).glue L Δ
        constructor
        · intro s₁ s₂ h
          apply hFgl.1
          apply Subtype.ext; apply Prod.ext
          · exact hL_bij.1 (by rw [η.natural, η.natural, h])
          · exact hΔ_bij.1 (by rw [η.natural, η.natural, h])
        · intro c
          rcases hL_bij.2 ((@nerveData G instG).map (unionInl L Δ) c) with ⟨sL, hsL⟩
          rcases hΔ_bij.2 ((@nerveData G instG).map (unionInr L Δ) c) with ⟨sΔ, hsΔ⟩
          have hcompat : F.map (interLeft L Δ) sL = F.map (interRight L Δ) sΔ := by
            apply hI_bij.1
            rw [η.natural, η.natural, hsL, hsΔ]
            calc (@nerveData G instG).map (interLeft L Δ) ((@nerveData G instG).map (unionInl L Δ) c)
                = (@nerveData G instG).map ((unionInl L Δ).comp (interLeft L Δ)) c :=
                  ((@nerveData_isGroupSheaf G instG).map_comp (unionInl L Δ) (interLeft L Δ) c).symm
              _ = (@nerveData G instG).map ((unionInr L Δ).comp (interRight L Δ)) c :=
                  (@nerveData_isGroupSheaf G instG).map_congr _ _ (fun _ _ => rfl) c
              _ = (@nerveData G instG).map (interRight L Δ) ((@nerveData G instG).map (unionInr L Δ) c) :=
                  (@nerveData_isGroupSheaf G instG).map_comp (unionInr L Δ) (interRight L Δ) c
          rcases hFgl.2 ⟨(sL, sΔ), hcompat⟩ with ⟨s, hs⟩
          have hs1 : F.map (unionInl L Δ) s = sL := congrArg (fun p => p.1.1) hs
          have hs2 : F.map (unionInr L Δ) s = sΔ := congrArg (fun p => p.1.2) hs
          refine ⟨s, hNgl.1 (Subtype.ext (Prod.ext ?_ ?_))⟩
          · dsimp only; rw [← η.natural, hs1, hsL]
          · dsimp only; rw [← η.natural, hs2, hsΔ]
      · -- K is empty
        have hempty : K = emptyComplex n := by
          cases K with
          | mk memK validK downK =>
            dsimp only [emptyComplex]; congr 1; funext s
            cases h : memK s
            · rfl
            · exact absurd ⟨s, h⟩ hne
        subst hempty
        exact ⟨fun a b _ => (hF.empty_unique n).2 a b,
               fun c => ⟨Classical.choice (hF.empty_unique n).1, ((nerveData_isGroupSheaf G).empty_unique n).2 _ c⟩⟩
  refine ⟨instG, honeG, hmul_tri, ⟨η, fun K => hη_bij (simpCount K) K (Nat.le_refl _)⟩⟩

/-! ### 5. Part 4: Geometric manifestations of basic group theory -/

private lemma homToSheafHom_bijective (G H : Type) [Group G] [Group H] :
    Function.Bijective (homToSheafHom (G := G) (H := H)) := by
  constructor
  · intro φ₁ φ₂ heq
    ext g
    let cG : Cocycle G (stdSimplex 1) :=
      { val := fun _ _ _ _ => g, cocycle := fun u v w huv hvw _ => by omega }
    have h1 := congrFun (congrFun (congrFun (congrFun
      (congrArg (fun α : SheafHom (nerveData G) (nerveData H) => (α.app (stdSimplex 1) cG).val) heq)
      ⟨0, by omega⟩) ⟨1, by omega⟩) (by decide)) (by decide)
    exact h1
  · intro α
    let mk1 : G → Cocycle G (stdSimplex 1) := fun g =>
      { val := fun _ _ _ _ => g, cocycle := fun u v w huv hvw _ => by omega }
    let φ : G →* H :=
      { toFun := fun g => nerveEdgeEval H (α.app (stdSimplex 1) (mk1 g))
        map_one' := by
          let pt : Cocycle G (stdSimplex 0) :=
            { val := fun u v huv _ => absurd huv (by omega)
              cocycle := fun u v _ huv _ _ => absurd huv (by omega) }
          have h1 : cocyclePullback constToPoint pt = mk1 1 :=
            cocycle_ext (fun u v huv _ => by dsimp [cocyclePullback, constToPoint, mk1])
          have hnat := α.natural constToPoint pt
          dsimp only [nerveData] at hnat
          rw [h1] at hnat
          dsimp [nerveEdgeEval, nerveData, cocyclePullback, constToPoint] at hnat ⊢
          rw [hnat]
        map_mul' := fun a b => by
          let c2 : Cocycle G (stdSimplex 2) :=
            { val := fun u v _ _ =>
                if u.val = 0 ∧ v.val = 1 then a
                else if u.val = 1 ∧ v.val = 2 then b
                else a * b
              cocycle := fun u v w huv hvw _ => by
                have hu : u.val = 0 := by omega
                have hv : v.val = 1 := by omega
                have hw : w.val = 2 := by omega
                simp [hu, hv, hw] }
          have h01 : cocyclePullback edge01 c2 = mk1 a :=
            cocycle_ext (fun u v huv _ => by
              have hu : u.val = 0 := by omega
              have hv : v.val = 1 := by omega
              dsimp [cocyclePullback, edge01, c2, mk1]
              simp [hu, hv])
          have h12 : cocyclePullback edge12 c2 = mk1 b :=
            cocycle_ext (fun u v huv _ => by
              have hu : u.val = 0 := by omega
              have hv : v.val = 1 := by omega
              dsimp [cocyclePullback, edge12, c2, mk1]
              simp [hu, hv])
          have h02 : cocyclePullback edge02 c2 = mk1 (a * b) :=
            cocycle_ext (fun u v huv _ => by
              have hu : u.val = 0 := by omega
              have hv : v.val = 1 := by omega
              dsimp [cocyclePullback, edge02, c2, mk1]
              simp [hu, hv])
          have hcoc := (α.app (stdSimplex 2) c2).cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
            (by decide) (by decide) (by decide)
          have n01 := congrArg (nerveEdgeEval H) (α.natural edge01 c2)
          have n12 := congrArg (nerveEdgeEval H) (α.natural edge12 c2)
          have n02 := congrArg (nerveEdgeEval H) (α.natural edge02 c2)
          dsimp only [nerveData] at n01 n12 n02
          rw [h01] at n01; rw [h12] at n12; rw [h02] at n02
          dsimp [nerveEdgeEval, nerveData, cocyclePullback, edge01, edge12, edge02] at n01 n12 n02 ⊢
          rw [n01, n12, n02]
          exact hcoc.symm }
    refine ⟨φ, ?_⟩
    cases α with
    | mk appα natα =>
      dsimp only [homToSheafHom]
      congr 1; funext n K c
      apply cocycle_ext; intro u v huv hmem
      have hpull : cocyclePullback (edgeMap K u v huv hmem) c = mk1 (c.val u v huv hmem) :=
        cocycle_ext (fun i j hij _ => by
          have hi : i.val = 0 := by omega
          have hj : j.val = 1 := by omega
          dsimp [cocyclePullback, edgeMap, mk1]
          simp only [hi, hj, ↓reduceIte, Nat.one_ne_zero, dif_pos huv])
      have hnat := congrArg (nerveEdgeEval H) (natα (edgeMap K u v huv hmem) c)
      dsimp only [nerveData] at hnat
      rw [hpull] at hnat
      change nerveEdgeEval H (appα (stdSimplex 1) (mk1 (c.val u v huv hmem))) = (appα K c).val u v huv hmem
      rw [hnat]
      dsimp only [nerveEdgeEval, cocyclePullback, edgeMap]
      simp [huv]

private lemma prismHomotopic_iff_gaugeEquivalent (G : Type) [Group G] (n : Nat)
    (K : SimplicialComplex n) (s t : Cocycle G K) :
    PrismHomotopic s t ↔ GaugeEquivalent s t := by
  constructor
  · rintro ⟨P, hbot, htop⟩
    let h : Fin n → G := fun u =>
      if hm : K.mem [u] = true then
        P.val ⟨u.val, by omega⟩ ⟨n + u.val, by omega⟩ (by dsimp only; omega) (by
          have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 u)
          have hnot : ¬ (n + u.val < n) := by omega
          have heq : (⟨n + u.val - n, by omega⟩ : Fin n) = u := Fin.ext (by simp)
          simp [prism, strictlySorted, weaklySorted, prismProj, u.isLt, hnot, dedupAdj, hm, hn])
      else 1
    refine ⟨h, fun u v huv hmem => ?_⟩
    have hmu : K.mem [u] = true := K.downward [u] [u, v] hmem (by simp) (by simp [strictlySorted]) (by simp)
    have hmv : K.mem [v] = true := K.downward [v] [u, v] hmem (by simp) (by simp [strictlySorted]) (by simp)
    have hne_uv : u ≠ v := fun heq => Nat.lt_irrefl _ (heq ▸ huv)
    have htri1 : (prism K).mem [⟨u.val, by omega⟩, ⟨v.val, by omega⟩, ⟨n + v.val, by omega⟩] = true := by
      have hnot : ¬ (n + v.val < n) := by omega
      simp [prism, strictlySorted, weaklySorted, prismProj, u.isLt, v.isLt, hnot,
        huv, Nat.le_of_lt huv, dedupAdj, hne_uv, hmem, (show v.val < n + v.val by omega)]
    have htri2 : (prism K).mem [⟨u.val, by omega⟩, ⟨n + u.val, by omega⟩, ⟨n + v.val, by omega⟩] = true := by
      have hnotu : ¬ (n + u.val < n) := by omega
      have hnotv : ¬ (n + v.val < n) := by omega
      simp [prism, strictlySorted, weaklySorted, prismProj, u.isLt, hnotu, hnotv,
        Nat.le_of_lt huv, dedupAdj, hne_uv, hmem, (show u.val < n + u.val by omega),
        (show n + u.val < n + v.val by omega)]
    have hc1 := P.cocycle ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ ⟨n + v.val, by omega⟩ huv (by dsimp only; omega) htri1
    have hc2 := P.cocycle ⟨u.val, by omega⟩ ⟨n + u.val, by omega⟩ ⟨n + v.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) htri2
    have hs_eq : s.val u v huv hmem = P.val ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ huv
        (mem_pair_of_mem_triple_01 huv htri1) := by
      have := congrFun (congrFun (congrFun (congrFun (congrArg Cocycle.val hbot) u) v) huv) hmem
      dsimp [cocyclePullback, prismBot] at this
      rw [dif_pos huv] at this
      exact this.symm
    have ht_eq : t.val u v huv hmem = P.val ⟨n + u.val, by omega⟩ ⟨n + v.val, by omega⟩ (by dsimp only; omega)
        (mem_pair_of_mem_triple_12 (by dsimp only; omega) htri2) := by
      have := congrFun (congrFun (congrFun (congrFun (congrArg Cocycle.val htop) u) v) huv) hmem
      dsimp [cocyclePullback, prismTop] at this
      rw [dif_pos (by omega)] at this
      exact this.symm
    dsimp only [h]
    rw [dif_pos hmu, dif_pos hmv, hs_eq, ht_eq]
    have heq := hc1.trans hc2.symm
    rw [mul_assoc, heq, inv_mul_cancel_left]
  · rintro ⟨h, hh⟩
    let P : Cocycle G (prism K) :=
      { val := fun x y hxy hmem =>
          if hx : x.val < n then
            if hy : y.val < n then
              s.val ⟨x.val, hx⟩ ⟨y.val, hy⟩ hxy (by
                simp only [prism, Bool.and_eq_true, prismProj, List.map, dif_pos hx, dif_pos hy] at hmem
                have hne : (⟨x.val, hx⟩ : Fin n) ≠ ⟨y.val, hy⟩ := fun heq => Nat.lt_irrefl _ (congrArg Fin.val heq ▸ hxy)
                simp only [dedupAdj, if_neg hne] at hmem
                exact hmem.2)
            else
              let u : Fin n := ⟨x.val, hx⟩
              let v : Fin n := ⟨y.val - n, by omega⟩
              if huv : u.val < v.val then
                s.val u v huv (by
                  simp only [prism, Bool.and_eq_true, prismProj, List.map, dif_pos hx, dif_neg hy] at hmem
                  have hne : (⟨x.val, hx⟩ : Fin n) ≠ ⟨y.val - n, by omega⟩ := fun heq => Nat.lt_irrefl _ (congrArg Fin.val heq ▸ huv)
                  simp only [dedupAdj, if_neg hne] at hmem
                  exact hmem.2) * h v
              else h u
          else
            t.val ⟨x.val - n, by omega⟩ ⟨y.val - n, by omega⟩ (by dsimp only; omega) (by
              have hy : ¬ (y.val < n) := by omega
              simp only [prism, Bool.and_eq_true, prismProj, List.map, dif_neg hx, dif_neg hy] at hmem
              have hne : (⟨x.val - n, by omega⟩ : Fin n) ≠ ⟨y.val - n, by omega⟩ := fun heq => by
                have := congrArg Fin.val heq; dsimp only at this; omega
              simp only [dedupAdj, if_neg hne] at hmem
              exact hmem.2)
        cocycle := fun x y z hxy hyz hmem => by
          have hmem' := hmem
          simp only [prism, Bool.and_eq_true, List.map, weaklySorted, decide_eq_true_eq] at hmem'
          by_cases hx : x.val < n
          · by_cases hy : y.val < n
            · by_cases hz : z.val < n
              · simp only [dif_pos hx, dif_pos hy, dif_pos hz]
                have htri : K.mem [⟨x.val, hx⟩, ⟨y.val, hy⟩, ⟨z.val, hz⟩] = true := by
                  simp only [prismProj, dif_pos hx, dif_pos hy, dif_pos hz] at hmem'
                  have hne1 : (⟨x.val, hx⟩ : Fin n) ≠ ⟨y.val, hy⟩ := fun e => Nat.lt_irrefl _ (congrArg Fin.val e ▸ hxy)
                  have hne2 : (⟨y.val, hy⟩ : Fin n) ≠ ⟨z.val, hz⟩ := fun e => Nat.lt_irrefl _ (congrArg Fin.val e ▸ hyz)
                  simp only [dedupAdj, if_neg hne1, if_neg hne2] at hmem'
                  exact hmem'.2
                exact s.cocycle ⟨x.val, hx⟩ ⟨y.val, hy⟩ ⟨z.val, hz⟩ hxy hyz htri
              · simp only [dif_pos hx, dif_pos hy, dif_neg hz]
                have hyz_le : y.val ≤ z.val - n := by
                  simp only [prismProj, dif_pos hx, dif_pos hy, dif_neg hz] at hmem'
                  exact hmem'.1.2.2.1
                have hxz_lt : x.val < z.val - n := by omega
                rw [dif_pos hxz_lt]
                by_cases hyz_lt : y.val < z.val - n
                · rw [dif_pos hyz_lt, ← mul_assoc]
                  have htri : K.mem [⟨x.val, hx⟩, ⟨y.val, hy⟩, ⟨z.val - n, by omega⟩] = true := by
                    simp only [prismProj, dif_pos hx, dif_pos hy, dif_neg hz] at hmem'
                    have hne1 : (⟨x.val, hx⟩ : Fin n) ≠ ⟨y.val, hy⟩ := fun e => Nat.lt_irrefl _ (congrArg Fin.val e ▸ hxy)
                    have hne2 : (⟨y.val, hy⟩ : Fin n) ≠ ⟨z.val - n, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
                    simp only [dedupAdj, if_neg hne1, if_neg hne2] at hmem'
                    exact hmem'.2
                  exact congrArg (· * h ⟨z.val - n, by omega⟩) (s.cocycle ⟨x.val, hx⟩ ⟨y.val, hy⟩ ⟨z.val - n, by omega⟩ hxy hyz_lt htri)
                · have hyz_eq : (⟨y.val, hy⟩ : Fin n) = ⟨z.val - n, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [dif_neg hyz_lt]
                  simp only [hyz_eq]
            · have hz : ¬ (z.val < n) := by omega
              simp only [dif_pos hx, dif_neg hy, dif_neg hz]
              have hxy_le : x.val ≤ y.val - n := by
                simp only [prismProj, dif_pos hx, dif_neg hy, dif_neg hz] at hmem'
                exact hmem'.1.2.1
              have hyz_lt : y.val - n < z.val - n := by omega
              have hxz_lt : x.val < z.val - n := by omega
              rw [dif_pos hxz_lt]
              have hmem_yz : K.mem [⟨y.val - n, by omega⟩, ⟨z.val - n, by omega⟩] = true := by
                have hne2 : (⟨y.val - n, by omega⟩ : Fin n) ≠ ⟨z.val - n, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
                simp only [prismProj, dif_pos hx, dif_neg hy, dif_neg hz, dedupAdj, if_neg hne2] at hmem'
                by_cases h1 : (⟨x.val, hx⟩ : Fin n) = ⟨y.val - n, by omega⟩
                · simp only [if_pos h1] at hmem'; exact hmem'.2
                · simp only [if_neg h1] at hmem'
                  exact K.downward _ _ hmem'.2 (by simp) (by simp [strictlySorted, hyz_lt]) (by intro a ha; simp at ha ⊢; exact Or.inr ha)
              have ht_yz : t.val ⟨y.val - n, by omega⟩ ⟨z.val - n, by omega⟩ hyz_lt hmem_yz =
                  (h ⟨y.val - n, by omega⟩)⁻¹ * s.val ⟨y.val - n, by omega⟩ ⟨z.val - n, by omega⟩ hyz_lt hmem_yz * h ⟨z.val - n, by omega⟩ :=
                hh ⟨y.val - n, by omega⟩ ⟨z.val - n, by omega⟩ hyz_lt hmem_yz
              by_cases hxy_lt : x.val < y.val - n
              · rw [dif_pos hxy_lt, ht_yz]
                have htri : K.mem [⟨x.val, hx⟩, ⟨y.val - n, by omega⟩, ⟨z.val - n, by omega⟩] = true := by
                  simp only [prismProj, dif_pos hx, dif_neg hy, dif_neg hz] at hmem'
                  have hne1 : (⟨x.val, hx⟩ : Fin n) ≠ ⟨y.val - n, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
                  have hne2 : (⟨y.val - n, by omega⟩ : Fin n) ≠ ⟨z.val - n, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
                  simp only [dedupAdj, if_neg hne1, if_neg hne2] at hmem'
                  exact hmem'.2
                have hcoc := s.cocycle ⟨x.val, hx⟩ ⟨y.val - n, by omega⟩ ⟨z.val - n, by omega⟩ hxy_lt hyz_lt htri
                calc s.val _ _ _ _ * h _ * ((h _)⁻¹ * s.val _ _ _ _ * h _)
                    = (s.val _ _ _ _ * s.val _ _ _ _) * h _ := by
                      rw [mul_assoc, ← mul_assoc (h _), ← mul_assoc (h _), mul_inv_cancel, one_mul, mul_assoc]
                  _ = s.val _ _ _ _ * h _ := by rw [hcoc]
              · have hxy_eq : (⟨x.val, hx⟩ : Fin n) = ⟨y.val - n, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [dif_neg hxy_lt, ht_yz]
                simp only [hxy_eq, mul_assoc, mul_inv_cancel_left]
          · have hy : ¬ (y.val < n) := by omega
            have hz : ¬ (z.val < n) := by omega
            simp only [dif_neg hx, dif_neg hy, dif_neg hz]
            have htri : K.mem [⟨x.val - n, by omega⟩, ⟨y.val - n, by omega⟩, ⟨z.val - n, by omega⟩] = true := by
              simp only [prismProj, dif_neg hx, dif_neg hy, dif_neg hz] at hmem'
              have hne1 : (⟨x.val - n, by omega⟩ : Fin n) ≠ ⟨y.val - n, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
              have hne2 : (⟨y.val - n, by omega⟩ : Fin n) ≠ ⟨z.val - n, by omega⟩ := fun e => by have := congrArg Fin.val e; dsimp only at this; omega
              simp only [dedupAdj, if_neg hne1, if_neg hne2] at hmem'
              exact hmem'.2
            exact t.cocycle ⟨x.val - n, by omega⟩ ⟨y.val - n, by omega⟩ ⟨z.val - n, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) htri }
    refine ⟨P, cocycle_ext (fun u v huv hmem => ?_), cocycle_ext (fun u v huv hmem => ?_)⟩
    · simp [cocyclePullback, prismBot, P, huv]
    · have hnu : ¬ (n + u.val < n) := by omega
      simp [cocyclePullback, prismTop, P, hnu, huv]

private lemma comm_iff_squareFillable (G : Type) [Group G] (a b : G) :
    a * b = b * a ↔ SquareFillable a b := by
  constructor
  · intro hab
    let P : Cocycle G (prism (stdSimplex 1)) :=
      { val := fun u v _ _ =>
          if u.val = 0 ∧ v.val = 1 then a
          else if u.val = 2 ∧ v.val = 3 then a
          else if u.val = 0 ∧ v.val = 2 then b
          else if u.val = 1 ∧ v.val = 3 then b
          else a * b
        cocycle := fun u v w huv hvw hmem => by
          rcases u with ⟨uv, _⟩; rcases v with ⟨vv, _⟩; rcases w with ⟨wv, _⟩
          dsimp only at huv hvw
          (rcases (show uv = 0 ∨ uv = 1 ∨ uv = 2 ∨ uv = 3 by omega) with rfl | rfl | rfl | rfl) <;>
            (rcases (show vv = 0 ∨ vv = 1 ∨ vv = 2 ∨ vv = 3 by omega) with rfl | rfl | rfl | rfl) <;>
            (rcases (show wv = 0 ∨ wv = 1 ∨ wv = 2 ∨ wv = 3 by omega) with rfl | rfl | rfl | rfl) <;>
            solve | omega | simp [hab] | (exfalso; simp [prism, strictlySorted, weaklySorted, prismProj, dedupAdj, stdSimplex] at hmem) }
    exact ⟨P, rfl, rfl, rfl, rfl⟩
  · rintro ⟨P, h01, h23, h02, h13⟩
    have hc1 := P.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) (by decide)
    have hc2 := P.cocycle ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) (by decide)
    rw [h01, h13] at hc1
    rw [h02, h23] at hc2
    exact hc1.trans hc2.symm

private lemma conj_iff_cylinderHomotopic (G : Type) [Group G] (a b : G) :
    (∃ h : G, b = h⁻¹ * a * h) ↔ CylinderHomotopic a b := by
  constructor
  · rintro ⟨h, hb⟩
    have hcomm : a * h = h * b := by rw [hb, mul_assoc, mul_inv_cancel_left]
    let P : Cocycle G (prism (stdSimplex 1)) :=
      { val := fun u v _ _ =>
          if u.val = 0 ∧ v.val = 1 then a
          else if u.val = 2 ∧ v.val = 3 then b
          else if u.val = 0 ∧ v.val = 2 then h
          else if u.val = 1 ∧ v.val = 3 then h
          else a * h
        cocycle := fun u v w huv hvw hmem => by
          rcases u with ⟨uv, _⟩; rcases v with ⟨vv, _⟩; rcases w with ⟨wv, _⟩
          dsimp only at huv hvw
          (rcases (show uv = 0 ∨ uv = 1 ∨ uv = 2 ∨ uv = 3 by omega) with rfl | rfl | rfl | rfl) <;>
            (rcases (show vv = 0 ∨ vv = 1 ∨ vv = 2 ∨ vv = 3 by omega) with rfl | rfl | rfl | rfl) <;>
            (rcases (show wv = 0 ∨ wv = 1 ∨ wv = 2 ∨ wv = 3 by omega) with rfl | rfl | rfl | rfl) <;>
            solve | omega | simp [hcomm] | (exfalso; simp [prism, strictlySorted, weaklySorted, prismProj, dedupAdj, stdSimplex] at hmem) }
    exact ⟨P, rfl, rfl, rfl⟩
  · rintro ⟨P, h01, h23, hvert⟩
    have hc1 := P.cocycle ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) (by decide)
    have hc2 := P.cocycle ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) (by decide)
    let h := P.val ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) (by decide)
    have h13 : P.val ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide) (by decide) = h := hvert.symm
    rw [h01, h13] at hc1
    rw [h23] at hc2
    refine ⟨h, ?_⟩
    have heq : a * h = h * b := hc1.trans hc2.symm
    calc b = h⁻¹ * (h * b) := (inv_mul_cancel_left h b).symm
      _ = h⁻¹ * (a * h) := by rw [heq]
      _ = h⁻¹ * a * h := (mul_assoc _ _ _).symm

end OMA_mo_225332

theorem OMA.solution : type_of% @OMA.S_mo_225332.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _
    exact ⟨OMA_mo_225332.nerveData_isGroupSheaf G,
           OMA_mo_225332.nerveEdgeEval_bijective G,
           OMA_mo_225332.nerve_collapse_surj_le1 G⟩
  · exact OMA_mo_225332.elementary_collapse_bij
  · exact OMA_mo_225332.reconstruction_and_equiv
  · exact OMA_mo_225332.homToSheafHom_bijective
  · exact OMA_mo_225332.prismHomotopic_iff_gaugeEquivalent
  · exact OMA_mo_225332.comm_iff_squareFillable
  · exact OMA_mo_225332.conj_iff_cylinderHomotopic
