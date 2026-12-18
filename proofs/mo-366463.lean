import OMAStatements.S_mo_366463

namespace OMA_mo_366463

open OMA.S_mo_366463

-- Section 1: AbGroup & AbHom helpers

private def abHomId (A : AbGroup) : AbHom A A where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl

private def abHomZero (A B : AbGroup) : AbHom A B where
  toFun _ := B.zero
  map_zero := rfl
  map_add _ _ := (B.zero_add B.zero).symm

private def abHomComp {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add x y := by rw [f.map_add, g.map_add]

private lemma isGroupIso_id (A : AbGroup) : IsGroupIso (abHomId A) :=
  ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

private lemma isGroupIso_comp {A B C : AbGroup} {g : AbHom B C} {f : AbHom A B}
    (hg : IsGroupIso g) (hf : IsGroupIso f) : IsGroupIso (abHomComp g f) :=
  ⟨fun _ _ h => hf.1 _ _ (hg.1 _ _ h), fun z => by
    obtain ⟨y, hy⟩ := hg.2 z
    obtain ⟨x, hx⟩ := hf.2 y
    exact ⟨x, by change g.toFun (f.toFun x) = z; rw [hx, hy]⟩⟩

private lemma abGroup_neg_add (A : AbGroup) (a : A.Carrier) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private lemma abGroup_eq_of_add_neg_eq_zero (A : AbGroup) (a b : A.Carrier)
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  calc a = A.add a A.zero := (A.add_zero a).symm
    _ = A.add a (A.add (A.neg b) b) := by rw [abGroup_neg_add]
    _ = A.add (A.add a (A.neg b)) b := (A.add_assoc a (A.neg b) b).symm
    _ = A.add A.zero b := by rw [h]
    _ = b := A.zero_add b

private lemma abGroup_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_neg A.zero
  rw [A.zero_add] at h
  exact h

private lemma abGroup_neg_neg (A : AbGroup) (a : A.Carrier) : A.neg (A.neg a) = a :=
  abGroup_eq_of_add_neg_eq_zero A (A.neg (A.neg a)) a (abGroup_neg_add A (A.neg a))

private lemma abGroup_neg_add_distrib (A : AbGroup) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply abGroup_eq_of_add_neg_eq_zero A
  -- show -(a+b) + -(-a + -b) = 0, easier: show (a+b) + (-a + -b) = 0 then cancel
  have h0 : A.add (A.add a b) (A.add (A.neg a) (A.neg b)) = A.zero := by
    calc A.add (A.add a b) (A.add (A.neg a) (A.neg b))
      _ = A.add (A.add (A.add a b) (A.neg a)) (A.neg b) := (A.add_assoc _ _ _).symm
      _ = A.add (A.add (A.add b a) (A.neg a)) (A.neg b) := by rw [A.add_comm a b]
      _ = A.add (A.add b (A.add a (A.neg a))) (A.neg b) := by rw [A.add_assoc b a]
      _ = A.add (A.add b A.zero) (A.neg b) := by rw [A.add_neg]
      _ = A.add b (A.neg b) := by rw [A.add_zero]
      _ = A.zero := A.add_neg b
  have h1 : A.add (A.neg (A.add a b)) (A.add (A.add a b) (A.add (A.neg a) (A.neg b))) =
      A.neg (A.add a b) := by
    rw [h0, A.add_zero]
  rw [← A.add_assoc, abGroup_neg_add, A.zero_add] at h1
  rw [h1, A.add_neg]

private lemma abHom_map_neg {A B : AbGroup} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h1 : B.add (f.toFun a) (f.toFun (A.neg a)) = B.zero := by
    rw [← f.map_add, A.add_neg, f.map_zero]
  calc f.toFun (A.neg a) = B.add B.zero (f.toFun (A.neg a)) := (B.zero_add _).symm
    _ = B.add (B.add (B.neg (f.toFun a)) (f.toFun a)) (f.toFun (A.neg a)) := by rw [abGroup_neg_add]
    _ = B.add (B.neg (f.toFun a)) (B.add (f.toFun a) (f.toFun (A.neg a))) := B.add_assoc _ _ _
    _ = B.add (B.neg (f.toFun a)) B.zero := by rw [h1]
    _ = B.neg (f.toFun a) := B.add_zero _

private lemma isTrivial_of_iso {A B : AbGroup} (hA : IsTrivial A)
    (φ : AbHom A B) (hφ : IsGroupIso φ) : IsTrivial B := by
  intro y
  obtain ⟨x, rfl⟩ := hφ.2 y
  rw [hA x, φ.map_zero]

private def abNsmul (A : AbGroup) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | n + 1, x => A.add (abNsmul A n x) x

private lemma abNsmul_add (A : AbGroup) (m n : Nat) (x : A.Carrier) :
    abNsmul A (m + n) x = A.add (abNsmul A m x) (abNsmul A n x) := by
  induction n with
  | zero => simp [abNsmul, A.add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [abNsmul, ih, A.add_assoc]

private lemma abNsmul_sub_add (A : AbGroup) (m n : Nat) (x : A.Carrier) :
    A.add (abNsmul A m x) (A.neg (abNsmul A n x)) =
      if n ≤ m then abNsmul A (m - n) x else A.neg (abNsmul A (n - m) x) := by
  by_cases h : n ≤ m
  · rw [if_pos h]
    have hmn : m - n + n = m := Nat.sub_add_cancel h
    calc A.add (abNsmul A m x) (A.neg (abNsmul A n x))
      _ = A.add (abNsmul A (m - n + n) x) (A.neg (abNsmul A n x)) := by rw [hmn]
      _ = A.add (A.add (abNsmul A (m - n) x) (abNsmul A n x)) (A.neg (abNsmul A n x)) := by
            rw [abNsmul_add]
      _ = A.add (abNsmul A (m - n) x) (A.add (abNsmul A n x) (A.neg (abNsmul A n x))) :=
            A.add_assoc _ _ _
      _ = A.add (abNsmul A (m - n) x) A.zero := by rw [A.add_neg]
      _ = abNsmul A (m - n) x := A.add_zero _
  · rw [if_neg h]
    have hle : m ≤ n := Nat.le_of_lt (Nat.lt_of_not_ge h)
    have hnm : n - m + m = n := Nat.sub_add_cancel hle
    calc A.add (abNsmul A m x) (A.neg (abNsmul A n x))
      _ = A.add (abNsmul A m x) (A.neg (abNsmul A (n - m + m) x)) := by rw [hnm]
      _ = A.add (abNsmul A m x) (A.add (A.neg (abNsmul A (n - m) x)) (A.neg (abNsmul A m x))) := by
            rw [abNsmul_add, abGroup_neg_add_distrib]
      _ = A.add (A.add (abNsmul A m x) (A.neg (abNsmul A m x))) (A.neg (abNsmul A (n - m) x)) := by
            rw [A.add_comm (A.neg (abNsmul A (n - m) x)), ← A.add_assoc]
      _ = A.add A.zero (A.neg (abNsmul A (n - m) x)) := by rw [A.add_neg]
      _ = A.neg (abNsmul A (n - m) x) := A.zero_add _

private def abZsmul (A : AbGroup) (k : Int) (x : A.Carrier) : A.Carrier :=
  match k with
  | Int.ofNat n => abNsmul A n x
  | Int.negSucc n => A.neg (abNsmul A (n + 1) x)

private lemma abZsmul_add (A : AbGroup) (a b : Int) (x : A.Carrier) :
    abZsmul A (a + b) x = A.add (abZsmul A a x) (abZsmul A b x) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact abNsmul_add A m n x
    | negSucc n =>
      change abZsmul A (Int.subNatNat m (n + 1)) x = A.add (abNsmul A m x) (A.neg (abNsmul A (n + 1) x))
      rw [abNsmul_sub_add]
      by_cases h : n + 1 ≤ m
      · rw [if_pos h]
        have hsub : Int.subNatNat m (n + 1) = Int.ofNat (m - (n + 1)) := by
          unfold Int.subNatNat
          have h0 : n + 1 - m = 0 := Nat.sub_eq_zero_of_le h
          rw [h0]
        rw [hsub]; rfl
      · rw [if_neg h]
        have hlt : m < n + 1 := Nat.lt_of_not_ge h
        have hsub : Int.subNatNat m (n + 1) = Int.negSucc (n - m) := by
          unfold Int.subNatNat
          have hpos : n + 1 - m = (n - m) + 1 := Nat.succ_sub (Nat.le_of_lt_succ hlt)
          rw [hpos]
        rw [hsub]
        change A.neg (abNsmul A (n - m + 1) x) = A.neg (abNsmul A (n + 1 - m) x)
        rw [Nat.succ_sub (Nat.le_of_lt_succ hlt)]
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, A.add_comm]
      change abZsmul A (Int.subNatNat n (m + 1)) x = A.add (abNsmul A n x) (A.neg (abNsmul A (m + 1) x))
      rw [abNsmul_sub_add]
      by_cases h : m + 1 ≤ n
      · rw [if_pos h]
        have hsub : Int.subNatNat n (m + 1) = Int.ofNat (n - (m + 1)) := by
          unfold Int.subNatNat
          rw [Nat.sub_eq_zero_of_le h]
        rw [hsub]; rfl
      · rw [if_neg h]
        have hlt : n < m + 1 := Nat.lt_of_not_ge h
        have hsub : Int.subNatNat n (m + 1) = Int.negSucc (m - n) := by
          unfold Int.subNatNat
          rw [Nat.succ_sub (Nat.le_of_lt_succ hlt)]
        rw [hsub]
        change A.neg (abNsmul A (m - n + 1) x) = A.neg (abNsmul A (m + 1 - n) x)
        rw [Nat.succ_sub (Nat.le_of_lt_succ hlt)]
    | negSucc n =>
      change A.neg (abNsmul A (m + n + 1 + 1) x) =
        A.add (A.neg (abNsmul A (m + 1) x)) (A.neg (abNsmul A (n + 1) x))
      have hmn : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hmn, abNsmul_add, abGroup_neg_add_distrib]

private lemma abHom_map_abZsmul {A B : AbGroup} (f : AbHom A B) (k : Int) (x : A.Carrier) :
    f.toFun (abZsmul A k x) = abZsmul B k (f.toFun x) := by
  have hnat : ∀ n, f.toFun (abNsmul A n x) = abNsmul B n (f.toFun x) := by
    intro n
    induction n with
    | zero => exact f.map_zero
    | succ n ih => simp only [abNsmul, f.map_add, ih]
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    change f.toFun (A.neg (abNsmul A (n + 1) x)) = B.neg (abNsmul B (n + 1) (f.toFun x))
    rw [abHom_map_neg, hnat]

private def abSum (A : AbGroup) : {r : Nat} → (Fin r → A.Carrier) → A.Carrier
  | 0, _ => A.zero
  | _ + 1, f => A.add (f 0) (abSum A (fun i => f i.succ))

private lemma abSum_zero (A : AbGroup) : ∀ r, abSum A (r := r) (fun _ => A.zero) = A.zero
  | 0 => rfl
  | r + 1 => by simp only [abSum, abSum_zero A r, A.zero_add]

private lemma abSum_add (A : AbGroup) : ∀ {r : Nat} (f g : Fin r → A.Carrier),
    abSum A (fun i => A.add (f i) (g i)) = A.add (abSum A f) (abSum A g)
  | 0, _, _ => (A.zero_add A.zero).symm
  | r + 1, f, g => by
    simp only [abSum, abSum_add A (fun i => f i.succ) (fun i => g i.succ)]
    calc A.add (A.add (f 0) (g 0)) (A.add (abSum A (fun i => f i.succ)) (abSum A (fun i => g i.succ)))
      _ = A.add (f 0) (A.add (g 0) (A.add (abSum A (fun i => f i.succ)) (abSum A (fun i => g i.succ)))) :=
            A.add_assoc _ _ _
      _ = A.add (f 0) (A.add (A.add (g 0) (abSum A (fun i => f i.succ))) (abSum A (fun i => g i.succ))) := by
            rw [A.add_assoc (g 0)]
      _ = A.add (f 0) (A.add (A.add (abSum A (fun i => f i.succ)) (g 0)) (abSum A (fun i => g i.succ))) := by
            rw [A.add_comm (g 0)]
      _ = A.add (f 0) (A.add (abSum A (fun i => f i.succ)) (A.add (g 0) (abSum A (fun i => g i.succ)))) := by
            rw [A.add_assoc]
      _ = A.add (A.add (f 0) (abSum A (fun i => f i.succ))) (A.add (g 0) (abSum A (fun i => g i.succ))) :=
            (A.add_assoc _ _ _).symm

private lemma abHom_map_abSum {A B : AbGroup} (φ : AbHom A B) :
    ∀ {r : Nat} (f : Fin r → A.Carrier),
      φ.toFun (abSum A f) = abSum B (fun i => φ.toFun (f i))
  | 0, _ => φ.map_zero
  | r + 1, f => by
    simp only [abSum, φ.map_add, abHom_map_abSum φ (fun i => f i.succ)]

private def freeBasis (r : Nat) (i : Fin r) : (freeAbGroup r).Carrier :=
  fun j => if j = i then 1 else 0

private lemma freeAbGroup_eq_abSum :
    ∀ {r : Nat} (v : (freeAbGroup r).Carrier),
      v = abSum (freeAbGroup r) (fun i => abZsmul (freeAbGroup r) (v i) (freeBasis r i)) := by
  intro r v
  funext j
  have hsum : ∀ {m : Nat} (f : Fin m → (freeAbGroup r).Carrier) (j : Fin r),
      abSum (freeAbGroup r) f j =
        abSum (freeAbGroup 1) (fun i _ => f i j) ⟨0, by decide⟩ := by
    intro m f j
    induction m with
    | zero => rfl
    | succ m ih =>
      change f 0 j + abSum (freeAbGroup r) (fun i => f i.succ) j =
        f 0 j + abSum (freeAbGroup 1) (fun i _ => f i.succ j) ⟨0, by decide⟩
      rw [ih]
  -- Direct proof by induction on r:
  clear hsum
  induction r with
  | zero => exact absurd j.isLt (Nat.not_lt_zero _)
  | succ r ih =>
    have hpt : ∀ (k : Int) (a b : Fin (r + 1)),
        abZsmul (freeAbGroup (r + 1)) k (freeBasis (r + 1) a) b = if b = a then k else 0 := by
      intro k a b
      have hnat : ∀ n, abNsmul (freeAbGroup (r + 1)) n (freeBasis (r + 1) a) b =
          if b = a then Int.ofNat n else 0 := by
        intro n
        induction n with
        | zero => by_cases h : b = a <;> simp [abNsmul, freeAbGroup, h]
        | succ n ihn =>
          change abNsmul (freeAbGroup (r + 1)) n (freeBasis (r + 1) a) b + freeBasis (r + 1) a b = _
          rw [ihn]
          by_cases h : b = a
          · simp [freeBasis, h]
          · simp [freeBasis, h]
      cases k with
      | ofNat n => exact hnat n
      | negSucc n =>
        change -(abNsmul (freeAbGroup (r + 1)) (n + 1) (freeBasis (r + 1) a) b) = _
        rw [hnat (n + 1)]
        by_cases h : b = a
        · simp [h]; rfl
        · simp [h]
    -- Show abSum (freeAbGroup (r + 1)) (fun i => abZsmul _ (v i) (freeBasis _ i)) j = v j
    have haux : ∀ (m : Nat) (f : Fin m → Fin (r + 1) → Int) (j : Fin (r + 1)),
        (∀ i : Fin m, f i j = if i.val = j.val then v j else 0) →
        abSum (freeAbGroup (r + 1)) f j = if j.val < m then v j else 0 := by
      intro m
      induction m with
      | zero => intro f j _; simp [abSum, freeAbGroup]
      | succ m ihm =>
        intro f j hf
        change f 0 j + abSum (freeAbGroup (r + 1)) (fun i => f i.succ) j = _
        by_cases hj0 : j.val = 0
        · have hf0 : f 0 j = v j := by rw [hf 0]; simp [hj0]
          have hrest : abSum (freeAbGroup (r + 1)) (fun i => f i.succ) j = 0 := by
            have hzero : ∀ (k : Nat) (g : Fin k → Fin (r + 1) → Int),
                (∀ i, g i j = 0) → abSum (freeAbGroup (r + 1)) g j = 0 := by
              intro k
              induction k with
              | zero => intros; rfl
              | succ k ihk =>
                intro g hg
                change g 0 j + abSum (freeAbGroup (r + 1)) (fun i => g i.succ) j = 0
                rw [hg 0, ihk (fun i => g i.succ) (fun i => hg i.succ), Int.add_zero]
            exact hzero m (fun i => f i.succ) (fun i => by rw [hf i.succ]; simp [hj0])
          rw [hf0, hrest, Int.add_zero]
          have : j.val < m + 1 := by omega
          rw [if_pos this]
        · have hf0 : f 0 j = 0 := by rw [hf 0]; simp [Ne.symm hj0]
          -- Shift j.val down by 1
          have hrest : abSum (freeAbGroup (r + 1)) (fun i => f i.succ) j =
              if j.val < m + 1 then v j else 0 := by
            have hgen : ∀ (k : Nat) (g : Fin k → Fin (r + 1) → Int) (target : Nat),
                (∀ i : Fin k, g i j = if i.val = target then v j else 0) →
                abSum (freeAbGroup (r + 1)) g j = if target < k then v j else 0 := by
              intro k
              induction k with
              | zero => intro g target _; simp [abSum, freeAbGroup]
              | succ k ihk =>
                intro g target hg
                change g 0 j + abSum (freeAbGroup (r + 1)) (fun i => g i.succ) j = _
                cases target with
                | zero =>
                  have hg0 : g 0 j = v j := by rw [hg 0]; simp
                  have h0 : ∀ (l : Nat) (h : Fin l → Fin (r + 1) → Int),
                      (∀ i, h i j = 0) → abSum (freeAbGroup (r + 1)) h j = 0 := by
                    intro l
                    induction l with
                    | zero => intros; rfl
                    | succ l ihl =>
                      intro h hh
                      change h 0 j + abSum (freeAbGroup (r + 1)) (fun i => h i.succ) j = 0
                      rw [hh 0, ihl _ (fun i => hh i.succ), Int.add_zero]
                  rw [hg0, h0 k (fun i => g i.succ) (fun i => by rw [hg i.succ]; simp), Int.add_zero]
                  simp
                | succ t =>
                  have hg0 : g 0 j = 0 := by rw [hg 0]; simp
                  rw [hg0, Int.zero_add, ihk (fun i => g i.succ) t (fun i => by
                    rw [hg i.succ]; simp)]
                  by_cases ht : t < k
                  · rw [if_pos ht, if_pos (Nat.succ_lt_succ ht)]
                  · rw [if_neg ht, if_neg (fun h => ht (Nat.lt_of_succ_lt_succ h))]
            have := hgen m (fun i => f i.succ) (j.val - 1) (fun i => by
              rw [hf i.succ]
              simp only [Fin.val_succ]
              by_cases h : i.val + 1 = j.val
              · have h' : i.val = j.val - 1 := by omega
                rw [if_pos h, if_pos h']
              · have h' : i.val ≠ j.val - 1 := by omega
                rw [if_neg h, if_neg h'])
            rw [this]
            by_cases h : j.val - 1 < m
            · rw [if_pos h, if_pos (by omega)]
            · rw [if_neg h, if_neg (by omega)]
          rw [hf0, Int.zero_add, hrest]
    have hres := haux (r + 1) (fun i => abZsmul (freeAbGroup (r + 1)) (v i) (freeBasis (r + 1) i)) j (fun i => by
      rw [hpt]
      by_cases h : j = i
      · subst h; simp
      · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv.symm)
        rw [if_neg h, if_neg hne])
    rw [hres, if_pos j.isLt]

-- Section 2: Part 1 — Even-cell K-theory vanishing and rank

private lemma shortExact_split_free {S Y X : AbGroup} {r : Nat}
    (q : AbHom S Y) (j : AbHom Y X)
    (hq_inj : ∀ a b, q.toFun a = q.toFun b → a = b)
    (hj_surj : ∀ x, ∃ y, j.toFun y = x)
    (hex : IsExactAt q j)
    (φS : AbHom (freeAbGroup 1) S) (hφS : IsGroupIso φS)
    (φX : AbHom (freeAbGroup r) X) (hφX : IsGroupIso φX) :
    ∃ ψ : AbHom (freeAbGroup (r + 1)) Y, IsGroupIso ψ := by
  let ylift : Fin r → Y.Carrier := fun i => Classical.choose (hj_surj (φX.toFun (freeBasis r i)))
  have hylift : ∀ i, j.toFun (ylift i) = φX.toFun (freeBasis r i) :=
    fun i => Classical.choose_spec (hj_surj (φX.toFun (freeBasis r i)))
  let ψ : AbHom (freeAbGroup (r + 1)) Y :=
    { toFun := fun v =>
        Y.add (q.toFun (φS.toFun (fun _ => v 0)))
          (abSum Y (fun i : Fin r => abZsmul Y (v i.succ) (ylift i)))
      map_zero := by
        have h1 : q.toFun (φS.toFun (fun _ => (0 : Int))) = Y.zero := by
          change q.toFun (φS.toFun (freeAbGroup 1).zero) = Y.zero
          rw [φS.map_zero, q.map_zero]
        have h2 : abSum Y (fun i : Fin r => abZsmul Y 0 (ylift i)) = Y.zero := abSum_zero Y r
        change Y.add (q.toFun (φS.toFun (fun _ => 0))) (abSum Y (fun i : Fin r => abZsmul Y 0 (ylift i))) = Y.zero
        rw [h1, h2, Y.zero_add]
      map_add := fun u v => by
        have h1 : q.toFun (φS.toFun (fun _ => u 0 + v 0)) =
            Y.add (q.toFun (φS.toFun (fun _ => u 0))) (q.toFun (φS.toFun (fun _ => v 0))) := by
          rw [← q.map_add]
          exact congrArg q.toFun (φS.map_add (fun _ => u 0) (fun _ => v 0))
        have h2 : abSum Y (fun i : Fin r => abZsmul Y (u i.succ + v i.succ) (ylift i)) =
            Y.add (abSum Y (fun i : Fin r => abZsmul Y (u i.succ) (ylift i)))
              (abSum Y (fun i : Fin r => abZsmul Y (v i.succ) (ylift i))) := by
          have heq : (fun i : Fin r => abZsmul Y (u i.succ + v i.succ) (ylift i)) =
              (fun i : Fin r => Y.add (abZsmul Y (u i.succ) (ylift i)) (abZsmul Y (v i.succ) (ylift i))) := by
            funext i; exact abZsmul_add Y (u i.succ) (v i.succ) (ylift i)
          rw [heq, abSum_add]
        change Y.add (q.toFun (φS.toFun (fun _ => u 0 + v 0)))
            (abSum Y (fun i : Fin r => abZsmul Y (u i.succ + v i.succ) (ylift i))) = _
        rw [h1, h2]
        let a := q.toFun (φS.toFun (fun _ => u 0))
        let b := q.toFun (φS.toFun (fun _ => v 0))
        let c := abSum Y (fun i : Fin r => abZsmul Y (u i.succ) (ylift i))
        let d := abSum Y (fun i : Fin r => abZsmul Y (v i.succ) (ylift i))
        calc Y.add (Y.add a b) (Y.add c d)
          _ = Y.add a (Y.add b (Y.add c d)) := Y.add_assoc _ _ _
          _ = Y.add a (Y.add (Y.add b c) d) := by rw [Y.add_assoc b c d]
          _ = Y.add a (Y.add (Y.add c b) d) := by rw [Y.add_comm b c]
          _ = Y.add a (Y.add c (Y.add b d)) := by rw [Y.add_assoc c b d]
          _ = Y.add (Y.add a c) (Y.add b d) := (Y.add_assoc _ _ _).symm }
  have hj_sum : ∀ (u : Fin r → Int),
      j.toFun (abSum Y (fun i : Fin r => abZsmul Y (u i) (ylift i))) = φX.toFun u := by
    intro u
    rw [abHom_map_abSum]
    have hfun : (fun i : Fin r => j.toFun (abZsmul Y (u i) (ylift i))) =
        (fun i : Fin r => φX.toFun (abZsmul (freeAbGroup r) (u i) (freeBasis r i))) := by
      funext i
      rw [abHom_map_abZsmul, hylift i, ← abHom_map_abZsmul]
    rw [hfun, ← abHom_map_abSum, ← freeAbGroup_eq_abSum u]
  refine ⟨ψ, ?_, ?_⟩
  · -- Injective
    intro u v huv
    have hdiff : ψ.toFun ((freeAbGroup (r + 1)).add u ((freeAbGroup (r + 1)).neg v)) = Y.zero := by
      rw [ψ.map_add, abHom_map_neg, huv, Y.add_neg]
    have hzero : ∀ w : (freeAbGroup (r + 1)).Carrier, ψ.toFun w = Y.zero → w = (freeAbGroup (r + 1)).zero := by
      intro w hw
      have hjw : j.toFun (ψ.toFun w) = X.zero := by rw [hw, j.map_zero]
      change j.toFun (Y.add (q.toFun (φS.toFun (fun _ => w 0)))
        (abSum Y (fun i : Fin r => abZsmul Y (w i.succ) (ylift i)))) = X.zero at hjw
      rw [j.map_add, hex.1, X.zero_add, hj_sum (fun i => w i.succ)] at hjw
      have htail : (fun i : Fin r => w i.succ) = (freeAbGroup r).zero :=
        hφX.1 _ _ (by rw [hjw, φX.map_zero])
      have hsum0 : abSum Y (fun i : Fin r => abZsmul Y (w i.succ) (ylift i)) = Y.zero := by
        have : (fun i : Fin r => abZsmul Y (w i.succ) (ylift i)) = fun _ => Y.zero := by
          funext i
          have hi : w i.succ = 0 := congrFun htail i
          rw [hi]; rfl
        rw [this, abSum_zero]
      change Y.add (q.toFun (φS.toFun (fun _ => w 0)))
        (abSum Y (fun i : Fin r => abZsmul Y (w i.succ) (ylift i))) = Y.zero at hw
      rw [hsum0, Y.add_zero] at hw
      have h0 : (fun _ : Fin 1 => w 0) = (freeAbGroup 1).zero :=
        hφS.1 _ _ (hq_inj _ _ (by rw [hw, φS.map_zero, q.map_zero]))
      funext i
      refine Fin.cases ?_ ?_ i
      · exact congrFun h0 ⟨0, by decide⟩
      · intro k; exact congrFun htail k
    exact abGroup_eq_of_add_neg_eq_zero (freeAbGroup (r + 1)) u v (hzero _ hdiff)
  · -- Surjective
    intro y
    obtain ⟨u, hu⟩ := hφX.2 (j.toFun y)
    let y1 := abSum Y (fun i : Fin r => abZsmul Y (u i) (ylift i))
    have hj_diff : j.toFun (Y.add y (Y.neg y1)) = X.zero := by
      rw [j.map_add, abHom_map_neg, hj_sum u, hu, X.add_neg]
    obtain ⟨s, hs⟩ := hex.2 _ hj_diff
    obtain ⟨w, hw⟩ := hφS.2 s
    let v : Fin (r + 1) → Int := Fin.cases (w ⟨0, by decide⟩) u
    refine ⟨v, ?_⟩
    have hv0 : (fun _ : Fin 1 => v 0) = w := by
      funext i
      have hi : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi; rfl
    change Y.add (q.toFun (φS.toFun (fun _ => v 0)))
      (abSum Y (fun i : Fin r => abZsmul Y (v i.succ) (ylift i))) = y
    rw [hv0, hw, hs]
    change Y.add (Y.add y (Y.neg y1)) y1 = y
    rw [Y.add_assoc, abGroup_neg_add, Y.add_zero]

private lemma part1 (K : ComplexKTheory) (dims : List Nat) (X : K.Space)
    (heven : ∀ d ∈ dims, ∃ k : Nat, d = 2 * k)
    (hfilt : HasCellFiltration K dims X) :
    IsTrivial (K.K1 X) ∧
    ∃ φ : AbHom (freeAbGroup (dims.length + 1)) (K.K0 X), IsGroupIso φ := by
  induction hfilt with
  | base =>
    exact ⟨K.K1_pt, K.K0_pt⟩
  | @attach rest X Y d hfilt_rest hattach ih =>
    obtain ⟨k, rfl⟩ := heven d List.mem_cons_self
    obtain ⟨hK1X, φX, hφX⟩ := ih (fun d' hd' => heven d' (List.mem_cons_of_mem _ hd'))
    obtain ⟨hex⟩ := K.attach_hexagon hattach
    obtain ⟨φb0, hφb0⟩ := K.bott0 k
    obtain ⟨φb1, hφb1⟩ := K.bott1 k
    obtain ⟨φpt, hφpt⟩ := K.K0_pt
    have hK1S : IsTrivial (K.K1_sphere (2 * k)) := isTrivial_of_iso K.K1_pt φb1 hφb1
    have hK1Y : IsTrivial (K.K1 Y) := by
      intro y
      have hj1 : hex.j1.toFun y = (K.K1 X).zero := hK1X _
      obtain ⟨s, hs⟩ := hex.exact_K1Y.2 y hj1
      rw [← hs, hK1S s, hex.q1.map_zero]
    have hq0_inj : ∀ a b, hex.q0.toFun a = hex.q0.toFun b → a = b := by
      intro a b hab
      have h0 : hex.q0.toFun ((K.K0_sphere (2 * k)).add a ((K.K0_sphere (2 * k)).neg b)) = (K.K0 Y).zero := by
        rw [hex.q0.map_add, abHom_map_neg, hab, (K.K0 Y).add_neg]
      obtain ⟨x, hx⟩ := hex.exact_K0S.2 _ h0
      rw [hK1X x, hex.δ1.map_zero] at hx
      exact abGroup_eq_of_add_neg_eq_zero (K.K0_sphere (2 * k)) a b hx.symm
    have hj0_surj : ∀ x, ∃ y, hex.j0.toFun y = x := by
      intro x
      exact hex.exact_K0X.2 x (hK1S _)
    have hφS := isGroupIso_comp hφb0 hφpt
    exact ⟨hK1Y, shortExact_split_free hex.q0 hex.j0 hq0_inj hj0_surj hex.exact_K0Y
      (abHomComp φb0 φpt) hφS φX hφX⟩

-- Section 3: Part 2 & Part 3 — Symmetric group enumeration and Bruhat cells

private lemma perm_ext {n : Nat} {w₁ w₂ : Perm n} (h : ∀ i, w₁.toFun i = w₂.toFun i) :
    w₁ = w₂ := by
  cases w₁ with | mk f₁ g₁ hl₁ hr₁ =>
  cases w₂ with | mk f₂ g₂ hl₂ hr₂ =>
  have hf : f₁ = f₂ := funext h
  subst hf
  have hg : g₁ = g₂ := funext fun y => by
    calc g₁ y = g₂ (f₁ (g₁ y)) := (hl₂ (g₁ y)).symm
      _ = g₂ y := by rw [hr₁ y]
  subst hg
  rfl

private def permComp {n : Nat} (a b : Perm n) : Perm n where
  toFun i := a.toFun (b.toFun i)
  invFun i := b.invFun (a.invFun i)
  left_inv i := by rw [a.left_inv, b.left_inv]
  right_inv i := by rw [b.right_inv, a.right_inv]

private def swap0 {n : Nat} (k : Fin (n + 1)) : Perm (n + 1) where
  toFun i := if i = 0 then k else if i = k then 0 else i
  invFun i := if i = 0 then k else if i = k then 0 else i
  left_inv i := by
    by_cases h0 : i = 0
    · subst h0
      by_cases hk : (0 : Fin (n + 1)) = k
      · subst hk; simp
      · simp [Ne.symm hk]
    · by_cases hk : i = k
      · subst hk; simp [h0]
      · simp [h0, hk]
  right_inv i := by
    by_cases h0 : i = 0
    · subst h0
      by_cases hk : (0 : Fin (n + 1)) = k
      · subst hk; simp
      · simp [Ne.symm hk]
    · by_cases hk : i = k
      · subst hk; simp [h0]
      · simp [h0, hk]

private def liftPerm {n : Nat} (w : Perm n) : Perm (n + 1) where
  toFun i := Fin.cases 0 (fun j => (w.toFun j).succ) i
  invFun i := Fin.cases 0 (fun j => (w.invFun j).succ) i
  left_inv i := by
    refine Fin.cases rfl (fun j => ?_) i
    simp [w.left_inv]
  right_inv i := by
    refine Fin.cases rfl (fun j => ?_) i
    simp [w.right_inv]

private def allPerms : (n : Nat) → List (Perm n)
  | 0 => [permId 0]
  | n + 1 =>
    (List.finRange (n + 1)).flatMap fun k =>
      (allPerms n).map fun w => permComp (swap0 k) (liftPerm w)

private lemma permComp_swap0_liftPerm_id (n : Nat) :
    permComp (swap0 (0 : Fin (n + 1))) (liftPerm (permId n)) = permId (n + 1) := by
  apply perm_ext
  intro i
  refine Fin.cases ?_ ?_ i
  · simp [permComp, swap0, liftPerm, permId]
  · intro j
    simp [permComp, swap0, liftPerm, permId, Fin.succ_ne_zero]

private lemma allPerms_head : ∀ n : Nat, (allPerms n).head? = some (permId n)
  | 0 => rfl
  | n + 1 => by
    have ih := allPerms_head n
    cases h : allPerms n with
    | nil => rw [h] at ih; contradiction
    | cons w₀ ws =>
      rw [h] at ih
      injection ih with hw₀
      subst hw₀
      have hfr : (List.finRange (n + 1)).head? = some 0 := by
        simp [List.finRange]
      cases hfl : List.finRange (n + 1) with
      | nil => rw [hfl] at hfr; contradiction
      | cons k₀ ks =>
        rw [hfl] at hfr
        injection hfr with hk₀
        subst hk₀
        simp only [allPerms, hfl, h, List.flatMap_cons, List.map_cons, List.cons_append,
          List.head?_cons]
        rw [permComp_swap0_liftPerm_id]

private lemma allPerms_length : ∀ n : Nat, (allPerms n).length = fact n
  | 0 => rfl
  | n + 1 => by
    simp only [allPerms, fact, List.length_flatMap, List.length_map, allPerms_length n]
    have hsum : ∀ (l : List (Fin (n + 1))), (l.map (fun _ => fact n)).sum = l.length * fact n := by
      intro l
      induction l with
      | nil => simp
      | cons _ tl iht => simp [iht, Nat.add_mul, Nat.add_comm]
    rw [hsum, List.length_finRange]

private lemma allPerms_complete : ∀ (n : Nat) (w : Perm n), w ∈ allPerms n
  | 0, w => by
    have hw : w = permId 0 := perm_ext (fun i => absurd i.isLt (Nat.not_lt_zero _))
    rw [hw]; exact List.mem_cons_self
  | n + 1, w => by
    let k := w.toFun 0
    let w' := permComp (swap0 k) w
    have hw'0 : w'.toFun 0 = 0 := by
      simp [w', permComp, swap0, k]
    have hw'0_inv : w'.invFun 0 = 0 := by
      calc w'.invFun 0 = w'.invFun (w'.toFun 0) := by rw [hw'0]
        _ = 0 := w'.left_inv 0
    have hw'_ne0 : ∀ j : Fin n, w'.toFun j.succ ≠ 0 := by
      intro j h
      have := w'.left_inv j.succ
      rw [h, hw'0_inv] at this
      exact Fin.succ_ne_zero j this.symm
    have hw'_inv_ne0 : ∀ j : Fin n, w'.invFun j.succ ≠ 0 := by
      intro j h
      have := w'.right_inv j.succ
      rw [h, hw'0] at this
      exact Fin.succ_ne_zero j this.symm
    let u : Perm n :=
      { toFun := fun j => (w'.toFun j.succ).pred (hw'_ne0 j)
        invFun := fun j => (w'.invFun j.succ).pred (hw'_inv_ne0 j)
        left_inv := fun j => by
          apply Fin.succ_inj.mp
          rw [Fin.succ_pred, Fin.succ_pred, w'.left_inv]
        right_inv := fun j => by
          apply Fin.succ_inj.mp
          rw [Fin.succ_pred, Fin.succ_pred, w'.right_inv] }
    have hlift_u : liftPerm u = w' := by
      apply perm_ext
      intro i
      refine Fin.cases hw'0.symm (fun j => ?_) i
      simp [liftPerm, u]
    have hw_eq : w = permComp (swap0 k) (liftPerm u) := by
      rw [hlift_u]
      apply perm_ext
      intro i
      change w.toFun i = (swap0 k).toFun ((swap0 k).toFun (w.toFun i))
      exact ((swap0 k).left_inv (w.toFun i)).symm
    rw [hw_eq]
    simp only [allPerms, List.mem_flatMap, List.mem_map]
    exact ⟨k, List.mem_finRange k, u, allPerms_complete n u, rfl⟩

private lemma allPerms_nodup : ∀ n : Nat, (allPerms n).Nodup
  | 0 => by simp [allPerms]
  | n + 1 => by
    have hnodup_n := allPerms_nodup n
    have hinj : ∀ (k₁ k₂ : Fin (n + 1)) (w₁ w₂ : Perm n),
        permComp (swap0 k₁) (liftPerm w₁) = permComp (swap0 k₂) (liftPerm w₂) →
        k₁ = k₂ ∧ w₁ = w₂ := by
      intro k₁ k₂ w₁ w₂ h
      have hk : k₁ = k₂ := by
        have h0 := congrArg (fun p => p.toFun 0) h
        simpa [permComp, swap0, liftPerm] using h0
      subst hk
      refine ⟨rfl, perm_ext fun j => ?_⟩
      have hj := congrArg (fun p => (swap0 k₁).invFun (p.toFun j.succ)) h
      simp only [permComp, (swap0 k₁).left_inv, liftPerm, Fin.cases_succ] at hj
      exact Fin.succ_inj.mp hj
    -- Prove Nodup of flatMap over nodup list with pairwise disjoint nodup mapped lists
    have hflat : ∀ (ks : List (Fin (n + 1))), ks.Nodup →
        (ks.flatMap fun k => (allPerms n).map fun w => permComp (swap0 k) (liftPerm w)).Nodup := by
      intro ks hks
      induction ks with
      | nil => simp
      | cons k tl iht =>
        rw [List.nodup_cons] at hks
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, iht hks.2, ?_⟩
        · have hmap_nd : ∀ {α β : Type} (f : α → β) (l : List α),
              (∀ a b, f a = f b → a = b) → l.Nodup → (l.map f).Nodup := by
            intro α β f l hfinj hl
            induction l with
            | nil => simp
            | cons a as iha =>
              rw [List.nodup_cons] at hl
              rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hmem => ?_, iha hl.2⟩
              rw [List.mem_map] at hmem
              obtain ⟨b, hb, hab⟩ := hmem
              exact hl.1 (hfinj b a hab ▸ hb)
          exact hmap_nd _ _ (fun w₁ w₂ h => (hinj k k w₁ w₂ h).2) hnodup_n
        · intro x hx1 y hy2 hxy
          subst hxy
          rw [List.mem_map] at hx1
          rw [List.mem_flatMap] at hy2
          obtain ⟨w₁, _, rfl⟩ := hx1
          obtain ⟨k', hk', hy2'⟩ := hy2
          rw [List.mem_map] at hy2'
          obtain ⟨w₂, _, hEq⟩ := hy2'
          have hk_eq := (hinj k' k w₂ w₁ hEq).1
          subst hk_eq
          exact hks.1 hk'
    exact hflat (List.finRange (n + 1)) (List.nodup_finRange (n + 1))

private lemma nodup_complete_length_eq {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hsub : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length := by
  have hle : ∀ (a b : List α), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
    intro a
    induction a with
    | nil => intros; exact Nat.zero_le _
    | cons x xs ih =>
      intro b hnd hmem
      rw [List.nodup_cons] at hnd
      have hx : x ∈ b := hmem x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y ∈ b.erase x := by
        intro y hy
        have hyb : y ∈ b := hmem y (List.mem_cons_of_mem x hy)
        have hyx : y ≠ x := fun h => hnd.1 (h ▸ hy)
        exact (List.mem_erase_of_ne hyx).mpr hyb
      have hlen := ih (b.erase x) hnd.2 hxs
      have herase : (b.erase x).length + 1 = b.length := by
        rw [List.length_erase_of_mem hx]
        have hpos : 0 < b.length := List.length_pos_of_mem hx
        omega
      change xs.length + 1 ≤ b.length
      omega
  exact Nat.le_antisymm
    (hle l₁ l₂ h1 (fun x hx => (hsub x).mp hx))
    (hle l₂ l₁ h2 (fun x hx => (hsub x).mpr hx))

private lemma bruhat_dims_2 : (allPerms 2).map bruhatCellRealDim = [0, 2] := by
  decide

private lemma part2 (n : Nat) (_hn : 1 ≤ n) :
    ∃ ws : List (Perm n),
      IsBruhatCellList n ws ∧
      ws.length = fact n ∧
      (∀ w ∈ ws, ∃ k : Nat, bruhatCellRealDim w = 2 * k) ∧
      (n = 2 → ws.map bruhatCellRealDim = [0, 2]) := by
  refine ⟨allPerms n, ⟨allPerms_head n, allPerms_nodup n, allPerms_complete n⟩,
    allPerms_length n, fun w _ => ⟨bruhatLength w, rfl⟩, fun h2 => ?_⟩
  subst h2
  exact bruhat_dims_2

private lemma part3 (K : ComplexKTheory) (n : Nat) (X : K.Space) (_hn : 1 ≤ n)
    (hflag : IsFlagVarietyCW K n X) :
    IsTrivial (K.K1 X) ∧
    ∃ φ : AbHom (freeAbGroup (fact n)) (K.K0 X), IsGroupIso φ := by
  classical
  obtain ⟨ws, ⟨hhead, hnodup, hcomp⟩, hfilt⟩ := hflag
  have heven : ∀ d ∈ ws.tail.map bruhatCellRealDim, ∃ k : Nat, d = 2 * k := by
    intro d hd
    rw [List.mem_map] at hd
    obtain ⟨w, _, rfl⟩ := hd
    exact ⟨bruhatLength w, rfl⟩
  obtain ⟨hK1, φ, hφ⟩ := part1 K (ws.tail.map bruhatCellRealDim) X heven hfilt
  have hlen : ws.length = fact n := by
    rw [← allPerms_length n]
    exact nodup_complete_length_eq hnodup (allPerms_nodup n) (fun w => ⟨fun _ => allPerms_complete n w, fun _ => hcomp w⟩)
  have hne : ws ≠ [] := by
    intro hnil
    rw [hnil] at hhead
    contradiction
  have htail_len : (ws.tail.map bruhatCellRealDim).length + 1 = fact n := by
    rw [List.length_map, List.length_tail, hlen]
    cases ws with
    | nil => exact absurd rfl hne
    | cons _ tl => simp [← hlen]
  rw [← htail_len]
  exact ⟨hK1, φ, hφ⟩

-- Section 4: Part 4 — Concrete ComplexKTheory model with K¹(S¹) ≠ 0

private lemma part4 : ∃ (K : ComplexKTheory) (S1 : K.Space),
    HasCellFiltration K [1] S1 ∧ ¬ IsTrivial (K.K1 S1) := by
  let K : ComplexKTheory :=
    { Space := Bool
      pt := false
      K0 := fun _ => freeAbGroup 1
      K1 := fun b => if b then freeAbGroup 1 else freeAbGroup 0
      K0_sphere := fun d => if d % 2 = 0 then freeAbGroup 1 else freeAbGroup 0
      K1_sphere := fun d => if d % 2 = 0 then freeAbGroup 0 else freeAbGroup 1
      K0_pt := ⟨abHomId (freeAbGroup 1), isGroupIso_id _⟩
      K1_pt := fun x => funext fun i => absurd i.isLt (Nat.not_lt_zero _)
      bott0 := fun k => by
        have h : (2 * k) % 2 = 0 := by omega
        change ∃ φ : AbHom (freeAbGroup 1) (if (2 * k) % 2 = 0 then freeAbGroup 1 else freeAbGroup 0), IsGroupIso φ
        rw [if_pos h]
        exact ⟨abHomId (freeAbGroup 1), isGroupIso_id _⟩
      bott1 := fun k => by
        have h : (2 * k) % 2 = 0 := by omega
        change ∃ φ : AbHom (freeAbGroup 0) (if (2 * k) % 2 = 0 then freeAbGroup 0 else freeAbGroup 1), IsGroupIso φ
        rw [if_pos h]
        exact ⟨abHomId (freeAbGroup 0), isGroupIso_id _⟩
      AttachCell := fun X Y d => X = false ∧ Y = true ∧ d = 1
      attach_hexagon := fun {X Y d} h => by
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨{
          q0 := abHomZero (freeAbGroup 0) (freeAbGroup 1)
          j0 := abHomId (freeAbGroup 1)
          δ0 := abHomZero (freeAbGroup 1) (freeAbGroup 1)
          q1 := abHomId (freeAbGroup 1)
          j1 := abHomZero (freeAbGroup 1) (freeAbGroup 0)
          δ1 := abHomZero (freeAbGroup 0) (freeAbGroup 0)
          exact_K0Y := ⟨fun _ => rfl, fun b hb => ⟨(freeAbGroup 0).zero, hb.symm⟩⟩
          exact_K0X := ⟨fun _ => rfl, fun b _ => ⟨b, rfl⟩⟩
          exact_K1S := ⟨fun _ => rfl, fun b hb => ⟨(freeAbGroup 1).zero, hb.symm⟩⟩
          exact_K1Y := ⟨fun _ => rfl, fun b _ => ⟨b, rfl⟩⟩
          exact_K1X := ⟨fun _ => rfl, fun b _ => ⟨(freeAbGroup 1).zero, funext fun i => absurd i.isLt (Nat.not_lt_zero _)⟩⟩
          exact_K0S := ⟨fun _ => rfl, fun b _ => ⟨(freeAbGroup 0).zero, funext fun i => absurd i.isLt (Nat.not_lt_zero _)⟩⟩
        }⟩ }
  refine ⟨K, true, HasCellFiltration.attach HasCellFiltration.base ⟨rfl, rfl, rfl⟩, ?_⟩
  intro htriv
  have h1 : (fun _ : Fin 1 => (1 : Int)) = (fun _ : Fin 1 => (0 : Int)) := htriv (fun _ => 1)
  have h0 := congrFun h1 ⟨0, by decide⟩
  exact absurd h0 (by decide)

end OMA_mo_366463

theorem OMA.solution : type_of% @OMA.S_mo_366463.main :=
  ⟨OMA_mo_366463.part1, OMA_mo_366463.part2, OMA_mo_366463.part3, OMA_mo_366463.part4⟩
