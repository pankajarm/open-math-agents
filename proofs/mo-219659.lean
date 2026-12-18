import OMAStatements.S_mo_219659

namespace OMA_mo_219659

open OMA.S_mo_219659

-- Part 1: Cone homogeneity implies 0-1 invariance law

private lemma part1 {P : Type} (F : ForcingPoset P) (T : P → Prop)
    (hhom : ConeHomogeneous F)
    (hdown : ∀ p q, F.le q p → T p → T q)
    (hdense : ∀ p, (∀ r, F.le r p → ∃ s, F.le s r ∧ T s) → T p)
    (hiso : ∀ p q, Nonempty (ConeIso F p q) → (T p ↔ T q))
    (hex : ∃ p, T p) : ∀ q, T q := by
  obtain ⟨p, hp⟩ := hex
  intro q
  apply hdense q
  intro r hr
  obtain ⟨p', r', hp', hr', hc⟩ := hhom p r
  exact ⟨r', hr', (hiso p' r' hc).mp (hdown p p' hp' hp)⟩

-- Part 2: Standard Prikry forcing P_U is a forcing poset and cone homogeneous

private lemma list_append_cancel_left {α : Type} : ∀ (a b c : List α), a ++ b = a ++ c → b = c
  | [], _, _, h => h
  | _ :: tl, b, c, h => list_append_cancel_left tl b c (List.cons.inj h).2

private lemma list_drop_append {α : Type} : ∀ (a b : List α), (a ++ b).drop a.length = b
  | [], _ => rfl
  | _ :: tl, b => list_drop_append tl b

private lemma part2 {K : Type} (U : FilterOn K) :
    ∃ F : ForcingPoset (PrikryCond U),
      (∀ p' p, F.le p' p ↔ prikryLe U p' p) ∧ ConeHomogeneous F := by
  let F : ForcingPoset (PrikryCond U) :=
    { le := prikryLe U
      le_refl := fun p => ⟨[], by simp, (fun _ h => by cases h), fun _ h => h⟩
      le_trans := fun {p q r} hpq hqr => by
        obtain ⟨s1, hs1, hmem1, hsub1⟩ := hpq
        obtain ⟨s2, hs2, hmem2, hsub2⟩ := hqr
        refine ⟨s2 ++ s1, ?_, ?_, fun x hx => hsub2 x (hsub1 x hx)⟩
        · rw [hs1, hs2, List.append_assoc]
        · intro x hx
          rcases List.mem_append.mp hx with h2 | h1
          · exact hmem2 x h2
          · exact hsub2 x (hmem1 x h1) }
  refine ⟨F, fun _ _ => Iff.rfl, ?_⟩
  intro p q
  let R : K → Prop := fun x => p.res x ∧ q.res x
  have hR : U.mem R := U.inter p.res q.res p.hres q.hres
  let p' : PrikryCond U := ⟨p.stem, R, hR⟩
  let q' : PrikryCond U := ⟨q.stem, R, hR⟩
  have hp' : F.le p' p := ⟨[], by simp [p'], (fun _ h => by cases h), fun _ h => h.1⟩
  have hq' : F.le q' q := ⟨[], by simp [q'], (fun _ h => by cases h), fun _ h => h.2⟩
  refine ⟨p', q', hp', hq', ⟨?_⟩⟩
  let swap (a b : PrikryCond U) (hab : a.res = b.res) (x : {r : PrikryCond U // F.le r a}) :
      {r : PrikryCond U // F.le r b} :=
    ⟨⟨b.stem ++ x.1.stem.drop a.stem.length, x.1.res, x.1.hres⟩, by
      obtain ⟨s, hs, hmem, hsub⟩ := x.2
      refine ⟨s, ?_, ?_, ?_⟩
      · simp [hs]
      · intro k hk; rw [← hab]; exact hmem k hk
      · intro k hk; rw [← hab]; exact hsub k hk⟩
  have hswap_inv : ∀ (a b : PrikryCond U) (hab : a.res = b.res) (hba : b.res = a.res)
      (x : {r : PrikryCond U // F.le r a}),
      swap b a hba (swap a b hab x) = x := by
    intro a b hab hba ⟨r, hr⟩
    apply Subtype.ext
    obtain ⟨s, hs, _, _⟩ := hr
    cases r with | mk rstem rres rhres =>
    dsimp [swap] at hs ⊢
    congr 1
    rw [list_drop_append, hs, list_drop_append]
  have hswap_le : ∀ (a b : PrikryCond U) (hab : a.res = b.res)
      (x y : {r : PrikryCond U // F.le r a}),
      F.le (swap a b hab x).1 (swap a b hab y).1 ↔ F.le x.1 y.1 := by
    intro a b hab ⟨rx, hrx⟩ ⟨ry, hry⟩
    obtain ⟨sx, hsx, _, _⟩ := hrx
    obtain ⟨sy, hsy, _, _⟩ := hry
    dsimp [swap, F, prikryLe]
    rw [hsx, hsy, list_drop_append, list_drop_append]
    constructor
    · rintro ⟨s, hs, hmem, hsub⟩
      refine ⟨s, ?_, hmem, hsub⟩
      rw [List.append_assoc] at hs
      have h1 := list_append_cancel_left b.stem sx (sy ++ s) hs
      rw [h1, List.append_assoc]
    · rintro ⟨s, hs, hmem, hsub⟩
      refine ⟨s, ?_, hmem, hsub⟩
      rw [List.append_assoc] at hs
      have h1 := list_append_cancel_left a.stem sx (sy ++ s) hs
      rw [h1, List.append_assoc]
  exact
    { toFun := swap p' q' rfl
      invFun := swap q' p' rfl
      left_inv := hswap_inv p' q' rfl rfl
      right_inv := hswap_inv q' p' rfl rfl
      map_le_iff := hswap_le p' q' rfl }

-- Part 3: Variant Prikry forcing P_{\bar{U}} is a forcing poset and satisfies Markov cone homogeneity

private lemma validPath_append {K : Type} : ∀ (s1 s2 : List K) (suc : List K → K → Prop),
    ValidPath suc s1 → ValidPath (fun u => suc (s1 ++ u)) s2 → ValidPath suc (s1 ++ s2)
  | [], _, _, _, h2 => h2
  | x :: xs, s2, suc, ⟨hx, hxs⟩, h2 => ⟨hx, validPath_append xs s2 (fun u => suc (x :: u)) hxs h2⟩

private lemma validPath_mono {K : Type} : ∀ (s : List K) (suc1 suc2 : List K → K → Prop),
    (∀ u x, suc1 u x → suc2 u x) → ValidPath suc1 s → ValidPath suc2 s
  | [], _, _, _, _ => trivial
  | x :: xs, suc1, suc2, hsub, ⟨hx, hxs⟩ =>
    ⟨hsub [] x hx, validPath_mono xs (fun u => suc1 (x :: u)) (fun u => suc2 (x :: u))
      (fun u y hy => hsub (x :: u) y hy) hxs⟩

private lemma list_append_singleton_inj {α : Type} : ∀ (l1 l2 : List α) (a b : α),
    l1 ++ [a] = l2 ++ [b] → l1 = l2 ∧ a = b
  | [], [], a, b, h => ⟨rfl, (List.cons.inj h).1⟩
  | [], _ :: l2, a, b, h => by
    have hlen := congrArg List.length h
    simp at hlen
  | _ :: l1, [], a, b, h => by
    have hlen := congrArg List.length h
    simp at hlen
  | x :: l1, y :: l2, a, b, h => by
    have ⟨hxy, htl⟩ := List.cons.inj h
    have ⟨hl, hab⟩ := list_append_singleton_inj l1 l2 a b htl
    exact ⟨by rw [hxy, hl], hab⟩

private lemma var_init_decomp {K : Type} {U : K → FilterOn K} {A : K → K → Prop}
    {r p : VarPrikryCond U A} {s : List K} (h : fullTrunk r = fullTrunk p ++ s) :
    ∃ t : List K, r.init = p.init ++ t ∧ t ++ [r.last] = [p.last] ++ s := by
  unfold fullTrunk at h
  rw [List.append_assoc] at h
  have hlen : p.init.length ≤ r.init.length := by
    have := congrArg List.length h
    simp at this
    omega
  -- Write r.init = p.init ++ r.init.drop p.init.length
  have htake : ∀ (a b c d : List K), a ++ b = c ++ d → c.length ≤ a.length →
      a = c ++ a.drop c.length ∧ a.drop c.length ++ b = d := by
    intro a b c d heq hle
    induction c generalizing a with
    | nil => exact ⟨rfl, heq⟩
    | cons x cs ih =>
      cases a with
      | nil => simp at hle
      | cons y as =>
        have ⟨hxy, htl⟩ := List.cons.inj heq
        have hle' : cs.length ≤ as.length := by simp at hle; omega
        have ⟨ha, hb⟩ := ih as htl hle'
        exact ⟨by rw [hxy]; exact congrArg (x :: ·) ha, hb⟩
  have ⟨h1, h2⟩ := htake r.init [r.last] p.init ([p.last] ++ s) h hlen
  exact ⟨r.init.drop p.init.length, h1, h2⟩

private lemma part3 {K : Type} (U : K → FilterOn K) (A : K → K → Prop) :
    ∃ F : ForcingPoset (VarPrikryCond U A),
      (∀ p' p, F.le p' p ↔ varPrikryLe U A p' p) ∧
      (∀ p q : VarPrikryCond U A, p.last = q.last →
        ∃ p' q', F.le p' p ∧ F.le q' q ∧ Nonempty (ConeIso F p' q')) := by
  let F : ForcingPoset (VarPrikryCond U A) :=
    { le := varPrikryLe U A
      le_refl := fun p => ⟨[], by simp, trivial, fun _ _ h => h⟩
      le_trans := fun {p q r} hpq hqr => by
        obtain ⟨s1, hs1, hv1, hsub1⟩ := hpq
        obtain ⟨s2, hs2, hv2, hsub2⟩ := hqr
        refine ⟨s2 ++ s1, ?_, ?_, ?_⟩
        · rw [hs1, hs2, List.append_assoc]
        · exact validPath_append s2 s1 r.suc hv2 (validPath_mono s1 q.suc (fun u => r.suc (s2 ++ u)) hsub2 hv1)
        · intro u x hx
          rw [List.append_assoc]
          exact hsub2 (s1 ++ u) x (hsub1 u x hx) }
  refine ⟨F, fun _ _ => Iff.rfl, ?_⟩
  intro p q hlast
  let suc' : List K → K → Prop := fun s x => p.suc s x ∧ q.suc s x
  have hsuc'_mem_p : ∀ s, (U (lastOf p.last s)).mem (suc' s) := fun s =>
    (U (lastOf p.last s)).inter (p.suc s) (q.suc s) (p.hsuc_mem s) (hlast ▸ q.hsuc_mem s)
  have hsuc'_sub_p : ∀ s x, suc' s x → A (lastOf p.last s) x := fun s x h =>
    p.hsuc_sub s x h.1
  let p' : VarPrikryCond U A := ⟨p.init, p.last, suc', hsuc'_mem_p, hsuc'_sub_p⟩
  let q' : VarPrikryCond U A := ⟨q.init, q.last, suc', hlast ▸ hsuc'_mem_p, hlast ▸ hsuc'_sub_p⟩
  have hp' : F.le p' p := ⟨[], by simp [fullTrunk, p'], trivial, fun _ _ h => h.1⟩
  have hq' : F.le q' q := ⟨[], by simp [fullTrunk, q'], trivial, fun _ _ h => h.2⟩
  refine ⟨p', q', hp', hq', ⟨?_⟩⟩
  let swap (a b : VarPrikryCond U A) (hlab : a.last = b.last) (hsab : a.suc = b.suc)
      (x : {r : VarPrikryCond U A // F.le r a}) : {r : VarPrikryCond U A // F.le r b} :=
    ⟨⟨b.init ++ x.1.init.drop a.init.length, x.1.last, x.1.suc, x.1.hsuc_mem, x.1.hsuc_sub⟩, by
      obtain ⟨s, hs, hv, hsub⟩ := x.2
      obtain ⟨t, ht1, ht2⟩ := var_init_decomp hs
      refine ⟨s, ?_, ?_, ?_⟩
      · unfold fullTrunk
        rw [ht1, list_drop_append, List.append_assoc, ht2, hlab, List.append_assoc]
      · rw [← hsab]; exact hv
      · intro u k hk; rw [← hsab]; exact hsub u k hk⟩
  have hswap_inv : ∀ (a b : VarPrikryCond U A) (hlab : a.last = b.last) (hlba : b.last = a.last)
      (hsab : a.suc = b.suc) (hsba : b.suc = a.suc)
      (x : {r : VarPrikryCond U A // F.le r a}),
      swap b a hlba hsba (swap a b hlab hsab x) = x := by
    intro a b hlab hlba hsab hsba ⟨r, hr⟩
    apply Subtype.ext
    obtain ⟨s, hs, _, _⟩ := hr
    obtain ⟨t, ht1, _⟩ := var_init_decomp hs
    cases r with | mk rinit rlast rsuc rmem rsub =>
    dsimp [swap] at ht1 ⊢
    congr 1
    rw [list_drop_append, ht1, list_drop_append]
  have hswap_le : ∀ (a b : VarPrikryCond U A) (hlab : a.last = b.last) (hsab : a.suc = b.suc)
      (x y : {r : VarPrikryCond U A // F.le r a}),
      F.le (swap a b hlab hsab x).1 (swap a b hlab hsab y).1 ↔ F.le x.1 y.1 := by
    intro a b hlab hsab ⟨rx, hrx⟩ ⟨ry, hry⟩
    obtain ⟨sx, hsx, _, _⟩ := hrx
    obtain ⟨sy, hsy, _, _⟩ := hry
    obtain ⟨tx, htx1, htx2⟩ := var_init_decomp hsx
    obtain ⟨ty, hty1, hty2⟩ := var_init_decomp hsy
    dsimp [swap, F, varPrikryLe]
    constructor
    · rintro ⟨s, hs, hv, hsub⟩
      refine ⟨s, ?_, hv, hsub⟩
      unfold fullTrunk at hs ⊢
      dsimp only at hs ⊢
      rw [htx1, hty1, list_drop_append, list_drop_append, List.append_assoc, List.append_assoc, List.append_assoc] at hs
      have h1 := list_append_cancel_left b.init (tx ++ [rx.last]) (ty ++ ([ry.last] ++ s)) hs
      rw [htx1, hty1, List.append_assoc, List.append_assoc, List.append_assoc, h1]
    · rintro ⟨s, hs, hv, hsub⟩
      refine ⟨s, ?_, hv, hsub⟩
      unfold fullTrunk at hs ⊢
      dsimp only at hs ⊢
      rw [htx1, hty1, List.append_assoc, List.append_assoc, List.append_assoc] at hs
      have h1 := list_append_cancel_left a.init (tx ++ [rx.last]) (ty ++ ([ry.last] ++ s)) hs
      rw [htx1, hty1, list_drop_append, list_drop_append, List.append_assoc, List.append_assoc, List.append_assoc, h1]
  exact
    { toFun := swap p' q' hlast rfl
      invFun := swap q' p' hlast.symm rfl
      left_inv := hswap_inv p' q' hlast hlast.symm rfl rfl
      right_inv := hswap_inv q' p' hlast.symm hlast rfl rfl
      map_le_iff := hswap_le p' q' hlast rfl }

-- Part 4: Disjoint-measure predecessor rigidity & incomparable-roots obstruction

private lemma lastOf_eq_of_append {K : Type} (a b : K) (l1 l2 s : List K)
    (h : l1 ++ [b] = (l2 ++ [a]) ++ s) : b = lastOf a s := by
  induction s generalizing l2 a with
  | nil =>
    simp at h
    exact h.2
  | cons x xs ih =>
    have h' : l1 ++ [b] = ((l2 ++ [a]) ++ [x]) ++ xs := by
      rw [h]; simp [List.append_assoc]
    exact ih x (l2 ++ [a]) h'

private lemma validPath_reachable {K : Type} (A : K → K → Prop) :
    ∀ (s : List K) (a : K) (suc : List K → K → Prop),
      (∀ u x, suc u x → A (lastOf a u) x) →
      ValidPath suc s → Reachable A a (lastOf a s)
  | [], a, _, _, _ => Reachable.refl a
  | x :: xs, _, suc, hsub, ⟨hx, hxs⟩ =>
    Reachable.step (hsub [] x hx)
      (validPath_reachable A xs x (fun u => suc (x :: u)) (fun u y hy => hsub (x :: u) y hy) hxs)

private lemma reachable_trans {K : Type} {A : K → K → Prop} {a b c : K}
    (h1 : Reachable A a b) (h2 : Reachable A b c) : Reachable A a c := by
  induction h1 with
  | refl _ => exact h2
  | step hab _ ih => exact Reachable.step hab (ih h2)

private lemma reachable_cases_right {K : Type} {A : K → K → Prop} {a c : K}
    (h : Reachable A a c) : a = c ∨ ∃ b, Reachable A a b ∧ A b c := by
  induction h with
  | refl _ => exact Or.inl rfl
  | @step x y z hxy hyz ih =>
    rcases ih with rfl | ⟨b, h1, h2⟩
    · exact Or.inr ⟨x, Reachable.refl x, hxy⟩
    · exact Or.inr ⟨b, Reachable.step hxy h1, h2⟩

private lemma reachable_comparable (A : Nat → Nat → Prop)
    (hdisj : ∀ i j x, A i x → A j x → i = j)
    (hinc : ∀ i x, A i x → i < x) :
    ∀ (k i j : Nat), Reachable A i k → Reachable A j k →
      Reachable A i j ∨ Reachable A j i := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i j hik hjk
    rcases reachable_cases_right hik with rfl | ⟨b1, hib1, hb1k⟩
    · exact Or.inr hjk
    · rcases reachable_cases_right hjk with rfl | ⟨b2, hjb2, hb2k⟩
      · exact Or.inl (reachable_trans hib1 (Reachable.step hb1k (Reachable.refl _)))
      · have hb : b1 = b2 := hdisj b1 b2 k hb1k hb2k
        subst hb
        exact ih b1 (hinc b1 k hb1k) i j hib1 hjb2

private lemma reachable_le_of_inc (A : Nat → Nat → Prop) (hinc : ∀ i x, A i x → i < x)
    {a b : Nat} (h : Reachable A a b) : a ≤ b := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | step hab _ ih => have := hinc _ _ hab; omega

private lemma part4 :
    (∀ {K : Type} (U : K → FilterOn K) (A : K → K → Prop)
      (p' p : VarPrikryCond U A),
      varPrikryLe U A p' p → Reachable A p.last p'.last) ∧
    (∀ (A : Nat → Nat → Prop),
      (∀ i j x, A i x → A j x → i = j) →
      (∀ i x, A i x → i < x) →
      ∀ i j k, Reachable A i k → Reachable A j k →
        Reachable A i j ∨ Reachable A j i) ∧
    (∀ (U : Nat → FilterOn Nat)
      (p q : VarPrikryCond U (fun i x => x = 2 * i + 2)),
      p.last = 0 → q.last = 1 →
      ¬ ∃ p' q', varPrikryLe U (fun i x => x = 2 * i + 2) p' p ∧
        varPrikryLe U (fun i x => x = 2 * i + 2) q' q ∧ p'.last = q'.last) := by
  have h4a : ∀ {K : Type} (U : K → FilterOn K) (A : K → K → Prop)
      (p' p : VarPrikryCond U A),
      varPrikryLe U A p' p → Reachable A p.last p'.last := by
    intro K U A p' p ⟨s, hs, hv, _⟩
    have hlast : p'.last = lastOf p.last s := lastOf_eq_of_append p.last p'.last p'.init p.init s hs
    rw [hlast]
    exact validPath_reachable A s p.last p.suc p.hsuc_sub hv
  refine ⟨h4a, fun A hdisj hinc i j k hik hjk => reachable_comparable A hdisj hinc k i j hik hjk, ?_⟩
  intro U p q hp hq ⟨p', q', hp', hq', hlast⟩
  let A_step : Nat → Nat → Prop := fun i x => x = 2 * i + 2
  have hdisj : ∀ i j x, A_step i x → A_step j x → i = j := fun _ _ _ h1 h2 => by omega
  have hinc : ∀ i x, A_step i x → i < x := fun _ _ h => by omega
  have hrp : Reachable A_step 0 p'.last := hp ▸ h4a U A_step p' p hp'
  have hrq : Reachable A_step 1 p'.last := hlast ▸ (hq ▸ h4a U A_step q' q hq')
  rcases reachable_comparable A_step hdisj hinc p'.last 0 1 hrp hrq with h01 | h10
  · cases h01 with
    | step h0b hb1 =>
      have hle := reachable_le_of_inc A_step hinc hb1
      dsimp [A_step] at h0b
      omega
  · have hle := reachable_le_of_inc A_step hinc h10
    omega

end OMA_mo_219659

theorem OMA.solution : type_of% @OMA.S_mo_219659.main :=
  ⟨OMA_mo_219659.part1, OMA_mo_219659.part2, OMA_mo_219659.part3, OMA_mo_219659.part4⟩
