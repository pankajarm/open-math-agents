import OMAStatements.S_mo_360628

namespace OMA.S_mo_360628

/-! ## Section 1: Basic `signZ`, `evalZ`, and `LinEq` Lemmas -/

private lemma signZ_zero : signZ 0 = 1 := rfl

private lemma signZ_add (a b : Int) : signZ (a + b) = signZ a * signZ b := by
  unfold signZ
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have : (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 = 1 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 = 1 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]

private lemma signZ_sub_one (a : Int) : signZ (a - 1) = - signZ a := by
  unfold signZ
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with ha | ha
  · have : (a - 1) % 2 = 1 := by omega
    simp [ha, this]
  · have : (a - 1) % 2 = 0 := by omega
    simp [ha, this]

private lemma signZ_add_one (a : Int) : signZ (a + 1) = - signZ a := by
  rw [signZ_add]; unfold signZ; simp

private lemma signZ_mul_self (a : Int) : signZ a * signZ a = 1 := by
  unfold signZ
  split <;> decide

private lemma evalZ_nil {α : Type} [DecidableEq α] (x : α) :
    evalZ ([] : List (Int × α)) x = 0 := rfl

private lemma evalZ_cons {α : Type} [DecidableEq α] (c : Int) (y : α)
    (rest : List (Int × α)) (x : α) :
    evalZ ((c, y) :: rest) x = (if y = x then c else 0) + evalZ rest x := rfl

private lemma evalZ_append {α : Type} [DecidableEq α] (v w : List (Int × α)) (x : α) :
    evalZ (v ++ w) x = evalZ v x + evalZ w x := by
  induction v with
  | nil => simp [evalZ]
  | cons p rest ih =>
    rcases p with ⟨c, y⟩
    simp only [List.cons_append, evalZ, ih]
    omega

private lemma evalZ_scaleZ {α : Type} [DecidableEq α] (k : Int) (v : List (Int × α)) (x : α) :
    evalZ (scaleZ k v) x = k * evalZ v x := by
  induction v with
  | nil => simp [scaleZ, evalZ]
  | cons p rest ih =>
    rcases p with ⟨c, y⟩
    simp only [scaleZ, List.map_cons, evalZ] at ih ⊢
    rw [ih]
    by_cases h : y = x <;> simp [h, Int.mul_add]

private lemma evalZ_flatMap {α β : Type} [DecidableEq β]
    (v : List α) (f : α → List (Int × β)) (y : β) :
    evalZ (v.flatMap f) y = (v.map (fun a => evalZ (f a) y)).foldr (· + ·) 0 := by
  induction v with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_cons, List.foldr_cons, evalZ_append, ih]

private lemma evalZ_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (v : List (Int × α)) (f : α → β) (hf : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂)
    (k : Int) (a : α) :
    evalZ (v.map (fun p => (k * p.1, f p.2))) (f a) = k * evalZ v a := by
  induction v with
  | nil => simp [evalZ]
  | cons p rest ih =>
    rcases p with ⟨c, y⟩
    simp only [List.map_cons, evalZ, ih]
    by_cases h : y = a
    · subst h; simp [Int.mul_add]
    · have hne : f y ≠ f a := fun heq => h (hf y a heq)
      simp [h, hne]

private lemma evalZ_map_ne {α β : Type} [DecidableEq β]
    (v : List (Int × α)) (f : α → β) (g : Int → Int) (b : β)
    (hne : ∀ a, f a ≠ b) :
    evalZ (v.map (fun p => (g p.1, f p.2))) b = 0 := by
  induction v with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, y⟩
    simp only [List.map_cons, evalZ, ih, hne y, ↓reduceIte]
    rfl

private lemma evalZ_linComp_eq {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (g : LinMap β γ) (v : List (Int × α)) (f : α → List (Int × β)) (z : γ) :
    evalZ ((v.flatMap (fun p => scaleZ p.1 (f p.2))).flatMap (fun q => scaleZ q.1 (g q.2))) z =
    evalZ (v.flatMap (fun p => scaleZ p.1 ((f p.2).flatMap (fun q => scaleZ q.1 (g q.2))))) z := by
  induction v with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, y⟩
    simp only [List.flatMap_cons, List.flatMap_append, evalZ_append, ih]
    congr 1
    clear ih rest
    induction f y with
    | nil => rfl
    | cons q rest2 ih2 =>
      rcases q with ⟨d, w⟩
      simp only [scaleZ, List.map_cons, List.flatMap_cons, evalZ_append] at ih2 ⊢
      rw [ih2]
      have h1 : evalZ (List.map (fun p => (c * d * p.1, p.2)) (g w)) z = c * (d * evalZ (g w) z) := by
        have := evalZ_scaleZ (c * d) (g w) z
        simp only [scaleZ] at this
        rw [this, Int.mul_assoc]
      have h2 : evalZ (List.map (fun p => (c * p.1, p.2)) (List.map (fun p => (d * p.1, p.2)) (g w) ++
          List.flatMap (fun q => List.map (fun p => (q.1 * p.1, p.2)) (g q.2)) rest2)) z =
          c * (d * evalZ (g w) z) +
          evalZ (List.map (fun p => (c * p.1, p.2))
            (List.flatMap (fun q => List.map (fun p => (q.1 * p.1, p.2)) (g q.2)) rest2)) z := by
        rw [List.map_append, evalZ_append]
        congr 1
        have hs1 := evalZ_scaleZ c (List.map (fun p => (d * p.1, p.2)) (g w)) z
        have hs2 := evalZ_scaleZ d (g w) z
        simp only [scaleZ] at hs1 hs2
        rw [hs1, hs2]
      rw [h1, h2]

private lemma evalZ_congr_flatMap {α β : Type} [DecidableEq α] [DecidableEq β]
    (g : LinMap α β) (v₁ v₂ : List (Int × α))
    (h : ∀ a, evalZ v₁ a = evalZ v₂ a) (y : β) :
    evalZ (v₁.flatMap (fun p => scaleZ p.1 (g p.2))) y =
    evalZ (v₂.flatMap (fun p => scaleZ p.1 (g p.2))) y := by
  -- Both sides equal sum over distinct elements a of (evalZ v a) * evalZ (g a) y.
  -- Prove by strong induction on (v₁.length + v₂.length) or by removing one element at a time.
  have aux : ∀ (l : List (Int × α)),
      evalZ (l.flatMap (fun p => scaleZ p.1 (g p.2))) y =
      (l.map (fun p => p.1 * evalZ (g p.2) y)).foldr (· + ·) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨c, a⟩
      simp only [List.flatMap_cons, List.map_cons, List.foldr_cons, evalZ_append, evalZ_scaleZ, ih]
  rw [aux v₁, aux v₂]
  -- Define weighted sum for any weight function w : α → Int
  have hsum : ∀ (w : α → Int) (l₁ l₂ : List (Int × α)),
      (∀ a, evalZ l₁ a = evalZ l₂ a) →
      (l₁.map (fun p => p.1 * w p.2)).foldr (· + ·) 0 =
      (l₂.map (fun p => p.1 * w p.2)).foldr (· + ·) 0 := by
    intro w l₁ l₂ heq
    -- Reduce to l₁ ++ scaleZ (-1) l₂ having evalZ = 0 everywhere
    have hzero : ∀ (l : List (Int × α)), (∀ a, evalZ l a = 0) →
        (l.map (fun p => p.1 * w p.2)).foldr (· + ·) 0 = 0 := by
      intro l
      -- Strong induction on l.length
      have hstrong : ∀ n (l : List (Int × α)), l.length ≤ n → (∀ a, evalZ l a = 0) →
          (l.map (fun p => p.1 * w p.2)).foldr (· + ·) 0 = 0 := by
        intro n
        induction n with
        | zero =>
          intro l hlen _
          cases l with
          | nil => rfl
          | cons _ _ => simp at hlen
        | succ n ih =>
          intro l hlen hz
          cases l with
          | nil => rfl
          | cons p rest =>
            rcases p with ⟨c, a₀⟩
            -- Split rest into entries with key = a₀ and entries with key ≠ a₀
            let rest' := rest.filter (fun q => decide (q.2 ≠ a₀))
            have hfilt_eval : ∀ a, evalZ rest' a = if a = a₀ then 0 else evalZ rest a := by
              intro a
              clear hlen hz
              induction rest with
              | nil => simp [rest', evalZ]
              | cons q r ihr =>
                rcases q with ⟨d, b⟩
                dsimp only [rest'] at ihr ⊢
                rw [List.filter_cons]
                by_cases hb : b = a₀
                · subst hb
                  have hd : decide (b ≠ b) = false := decide_eq_false (fun h => h rfl)
                  simp only [hd, Bool.false_eq_true, ↓reduceIte, evalZ, ihr]
                  by_cases ha : a = b
                  · simp [ha]
                  · simp [ha, Ne.symm ha]
                · have hd : decide (b ≠ a₀) = true := decide_eq_true hb
                  simp only [hd, ↓reduceIte, evalZ, ihr]
                  by_cases ha : a = a₀
                  · subst ha; simp [hb]
                  · simp [ha]
            have hfilt_sum : (rest.map (fun q => q.1 * w q.2)).foldr (· + ·) 0 =
                evalZ rest a₀ * w a₀ + (rest'.map (fun q => q.1 * w q.2)).foldr (· + ·) 0 := by
              clear hlen hz hfilt_eval
              induction rest with
              | nil => simp [rest', evalZ]
              | cons q r ihr =>
                rcases q with ⟨d, b⟩
                dsimp only [rest'] at ihr ⊢
                rw [List.filter_cons]
                by_cases hb : b = a₀
                · subst hb
                  have hd : decide (b ≠ b) = false := decide_eq_false (fun h => h rfl)
                  simp only [hd, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.foldr_cons, evalZ]
                  rw [ihr, Int.add_mul]
                  omega
                · have hd : decide (b ≠ a₀) = true := decide_eq_true hb
                  simp only [hd, ↓reduceIte, List.map_cons, List.foldr_cons, evalZ, hb, Int.zero_add]
                  rw [ihr]
                  omega
            have hlen' : rest'.length ≤ n := by
              have h1 : rest'.length ≤ rest.length := List.length_filter_le _ _
              simp only [List.length_cons] at hlen
              omega
            have hz' : ∀ a, evalZ rest' a = 0 := by
              intro a
              rw [hfilt_eval a]
              by_cases ha : a = a₀
              · simp [ha]
              · simp only [ha, ↓reduceIte]
                have hza := hz a
                simp only [evalZ, Ne.symm ha, ↓reduceIte, Int.zero_add] at hza
                exact hza
            have hih := ih rest' hlen' hz'
            simp only [List.map_cons, List.foldr_cons]
            rw [hfilt_sum, hih, Int.add_zero]
            have hza0 := hz a₀
            simp only [evalZ, ↓reduceIte] at hza0
            have : c * w a₀ + evalZ rest a₀ * w a₀ = (c + evalZ rest a₀) * w a₀ := (Int.add_mul c (evalZ rest a₀) (w a₀)).symm
            rw [this, hza0, Int.zero_mul]
      exact hstrong l.length l (Nat.le_refl _)
    have hdiff := hzero (l₁ ++ scaleZ (-1) l₂) (fun a => by
      rw [evalZ_append, evalZ_scaleZ, heq a]
      omega)
    have hfold_app : ∀ (a b : List Int), (a ++ b).foldr (· + ·) 0 = a.foldr (· + ·) 0 + b.foldr (· + ·) 0 := by
      intro a b; induction a with | nil => simp | cons x xs ih => simp [ih]; omega
    have hfold_neg : ∀ (l : List (Int × α)),
        ((scaleZ (-1) l).map (fun p => p.1 * w p.2)).foldr (· + ·) 0 =
        - (l.map (fun p => p.1 * w p.2)).foldr (· + ·) 0 := by
      intro l; induction l with
      | nil => rfl
      | cons p r ih =>
        rcases p with ⟨c, a⟩
        simp only [scaleZ, List.map_cons, List.foldr_cons] at ih ⊢
        rw [ih, Int.neg_mul, Int.one_mul, Int.neg_mul]; omega
    rw [List.map_append, hfold_app, hfold_neg] at hdiff
    omega
  exact hsum (fun a => evalZ (g a) y) v₁ v₂ h

/-! ## Section 2: Part 3 — Concrete Geometric Verification on `S^2` and `S^2 × S^2` -/

private lemma part3 :
    (∀ y, evalZ (sBoundary sphere2SSet s2Cell2) y = 0) ∧
    (∀ p, evalZ (awCoprod sphere2SSet s2Cell2) p = 0) ∧
    evalZ (awCoprod s2ProdS2SSet s2ProdS2Cell4) (s2LeftCell2, s2RightCell2) = 1 ∧
    evalZ (barCobarUnit s2ProdS2SSet s2ProdS2Cell4)
      (NEWord.cons (NEWord.single s2LeftCell2)
        (NEWord.single (NEWord.single s2RightCell2))) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    have h : sBoundary sphere2SSet s2Cell2 = [] := by decide
    rw [h]; rfl
  · intro p
    have h : awCoprod sphere2SSet s2Cell2 = [] := by decide
    rw [h]; rfl
  · decide
  · have haw : awCoprod s2ProdS2SSet s2ProdS2Cell4 = [(1, (s2LeftCell2, s2RightCell2))] := by decide
    have hawR : awCoprod s2ProdS2SSet s2RightCell2 = [] := by decide
    change evalZ (barCobarUnitAux s2ProdS2SSet 4 s2ProdS2Cell4) _ = 1
    simp only [barCobarUnitAux, haw, hawR, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil, Int.mul_one]
    decide

/-! ## Section 3: Part 1 — Bar-Coderivation Bijection and `A_infinity` Equivalence -/

private lemma deconcat_evalZ {α : Type} [DecidableEq α] (z : NEWord α) (u v : NEWord α) :
    evalZ (deconcat z) (u, v) = if u.append v = z then 1 else 0 := by
  induction z generalizing u with
  | single x =>
    simp only [deconcat, evalZ]
    have hne : u.append v ≠ NEWord.single x := by
      cases u <;> simp [NEWord.append]
    simp [hne]
  | cons x w ih =>
    simp only [deconcat, evalZ]
    cases u with
    | single a =>
      have htail : evalZ ((deconcat w).map (fun p => (p.1, (NEWord.cons x p.2.1, p.2.2)))) (NEWord.single a, v) = 0 := by
        exact evalZ_map_ne (deconcat w) (fun q => (NEWord.cons x q.1, q.2)) id (NEWord.single a, v)
          (fun q h => by cases h)
      rw [htail, Int.add_zero]
      simp only [NEWord.append, Prod.mk.injEq, NEWord.single.injEq, NEWord.cons.injEq]
      by_cases h1 : x = a <;> by_cases h2 : w = v <;> simp [h1, h2, Ne.symm]
    | cons a u' =>
      have hhead : (NEWord.single x, w) ≠ (NEWord.cons a u', v) := by intro h; cases h
      simp only [hhead, ↓reduceIte, Int.zero_add, NEWord.append, NEWord.cons.injEq]
      by_cases hxa : x = a
      · subst hxa
        have hinj : ∀ q₁ q₂ : NEWord α × NEWord α,
            (NEWord.cons x q₁.1, q₁.2) = (NEWord.cons x q₂.1, q₂.2) → q₁ = q₂ := by
          intro q₁ q₂ h; cases q₁; cases q₂; simp only [Prod.mk.injEq, NEWord.cons.injEq] at h
          rw [h.1.2, h.2]
        have h1 : evalZ ((deconcat w).map (fun p => (p.1, (NEWord.cons x p.2.1, p.2.2))))
            (NEWord.cons x u', v) = evalZ (deconcat w) (u', v) := by
          have := evalZ_map_inj (deconcat w) (fun q => (NEWord.cons x q.1, q.2)) hinj 1 (u', v)
          simpa using this
        rw [h1, ih u']
        simp
      · have htail : evalZ ((deconcat w).map (fun p => (p.1, (NEWord.cons x p.2.1, p.2.2))))
            (NEWord.cons a u', v) = 0 := by
          exact evalZ_map_ne (deconcat w) (fun q => (NEWord.cons x q.1, q.2)) id (NEWord.cons a u', v)
            (fun q h => hxa (by cases h; rfl))
        rw [htail]
        simp [Ne.symm hxa]

private lemma deconcat_deg {α : Type} (d : α → Int) (w : NEWord α)
    (p : Int × (NEWord α × NEWord α)) (hp : p ∈ deconcat w) :
    p.2.1.deg d + p.2.2.deg d = w.deg d := by
  induction w generalizing p with
  | single x => simp [deconcat] at hp
  | cons x u ih =>
    simp only [deconcat, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · rfl
    · have h := ih q hq
      simp only [NEWord.deg] at h ⊢
      omega

private lemma evalZ_deconcat_single {α : Type} [DecidableEq α]
    (v : List (Int × NEWord α)) (a : α) (y : NEWord α) :
    evalZ (v.flatMap (fun p => scaleZ p.1 (deconcat p.2))) (NEWord.single a, y) =
    evalZ v (NEWord.cons a y) := by
  induction v with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, z⟩
    simp only [List.flatMap_cons, evalZ_append, evalZ_scaleZ, deconcat_evalZ, ih, evalZ, NEWord.append]
    by_cases h : z = NEWord.cons a y
    · subst h; simp
    · have hne : NEWord.cons a y ≠ z := Ne.symm h
      simp [h, hne]

private lemma evalZ_projSingleVec {α : Type} [DecidableEq α] (v : List (Int × NEWord α)) (a : α) :
    evalZ (projSingleVec v) a = evalZ v (NEWord.single a) := by
  induction v with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, w⟩
    cases w with
    | single y =>
      simp only [projSingleVec, evalZ, NEWord.single.injEq, ih]
    | cons x u =>
      simp only [projSingleVec, evalZ, reduceCtorEq, ↓reduceIte, Int.zero_add, ih]

private lemma liftCoderiv_odd {α : Type} (d : α → Int) (b : LinMap (NEWord α) α)
    (hb : IsOddMap (NEWord.deg d) d b) :
    IsOddMap (NEWord.deg d) (NEWord.deg d) (liftCoderiv d b) := by
  intro w p hp
  induction w generalizing p with
  | single x =>
    simp only [liftCoderiv, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact hb (NEWord.single x) q hq
  | cons x u ih =>
    simp only [liftCoderiv, applyPrefix, List.mem_append, List.mem_map, List.mem_flatMap] at hp
    rcases hp with (⟨q, hq, rfl⟩ | ⟨r, hr, q, hq, rfl⟩) | ⟨q, hq, rfl⟩
    · exact hb (NEWord.cons x u) q hq
    · have hdeg := deconcat_deg d (NEWord.cons x u) r hr
      have hbq := hb r.2.1 q hq
      simp only [NEWord.deg]
      rw [signZ_add, hbq, Int.neg_mul, ← signZ_add, hdeg]
      rfl
    · have hq' := ih q hq
      simp only [NEWord.deg]
      rw [signZ_add, signZ_add, hq', Int.mul_neg]

private lemma projSingle_liftCoderiv {α : Type} [DecidableEq α] (d : α → Int)
    (b : LinMap (NEWord α) α) :
    LinEq (projSingle (liftCoderiv d b)) b := by
  intro w a
  simp only [projSingle, evalZ_projSingleVec]
  cases w with
  | single x =>
    simp only [liftCoderiv]
    have h := evalZ_map_inj (b (NEWord.single x)) NEWord.single (fun _ _ h => by cases h; rfl) 1 a
    simpa using h
  | cons x u =>
    simp only [liftCoderiv, applyPrefix, evalZ_append]
    have h1 : evalZ ((b (NEWord.cons x u)).map (fun p => (p.1, NEWord.single p.2))) (NEWord.single a) =
        evalZ (b (NEWord.cons x u)) a := by
      have h := evalZ_map_inj (b (NEWord.cons x u)) NEWord.single (fun _ _ h => by cases h; rfl) 1 a
      simpa using h
    have h2 : evalZ ((deconcat (NEWord.cons x u)).flatMap (fun p =>
        (b p.2.1).map (fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2)))) (NEWord.single a) = 0 := by
      rw [evalZ_flatMap]
      have hall : ∀ p : Int × (NEWord α × NEWord α),
          evalZ ((b p.2.1).map (fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2))) (NEWord.single a) = 0 := by
        intro p
        exact evalZ_map_ne (b p.2.1) (fun y => NEWord.cons y p.2.2) (fun c => p.1 * c) (NEWord.single a)
          (fun _ h => by cases h)
      induction deconcat (NEWord.cons x u) with
      | nil => rfl
      | cons p rest ihr =>
        simp only [List.map_cons, List.foldr_cons, hall p, ihr, Int.zero_add]
    have h3 : evalZ ((liftCoderiv d b u).map (fun p => (signZ (d x) * p.1, NEWord.cons x p.2))) (NEWord.single a) = 0 :=
      evalZ_map_ne (liftCoderiv d b u) (fun z => NEWord.cons x z) (fun c => signZ (d x) * c) (NEWord.single a)
        (fun _ h => by cases h)
    rw [h1, h2, h3]
    omega

private lemma evalZ_tensorLeft {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (f : LinMap α β) (v : List (Int × (α × γ))) (b : β) (c : γ) :
    evalZ (v.flatMap (fun p => scaleZ p.1 (tensorLeft f p.2))) (b, c) =
    (v.map (fun p => if p.2.2 = c then p.1 * evalZ (f p.2.1) b else 0)).foldr (· + ·) 0 := by
  induction v with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, ⟨a, c'⟩⟩
    simp only [List.flatMap_cons, List.map_cons, List.foldr_cons, evalZ_append, evalZ_scaleZ, ih, tensorLeft]
    congr 1
    by_cases hc : c' = c
    · subst hc
      have h := evalZ_map_inj (f a) (fun y => (y, c')) (fun _ _ h => by cases h; rfl) 1 b
      simp only [Int.one_mul] at h
      rw [if_pos rfl, h]
    · rw [if_neg hc]
      have h := evalZ_map_ne (f a) (fun y => (y, c')) (fun m => m) (b, c) (fun _ h => hc (by cases h; rfl))
      rw [h, Int.mul_zero]

private lemma evalZ_tensorRight {α β γ : Type} [DecidableEq α] [DecidableEq γ]
    (d : α → Int) (g : LinMap β γ) (v : List (Int × (α × β))) (a : α) (c : γ) :
    evalZ (v.flatMap (fun p => scaleZ p.1 (tensorRight d g p.2))) (a, c) =
    (v.map (fun p => if p.2.1 = a then p.1 * (signZ (d a) * evalZ (g p.2.2) c) else 0)).foldr (· + ·) 0 := by
  induction v with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, ⟨a', b⟩⟩
    simp only [List.flatMap_cons, List.map_cons, List.foldr_cons, evalZ_append, evalZ_scaleZ, ih, tensorRight]
    congr 1
    by_cases ha : a' = a
    · subst ha
      have h := evalZ_map_inj (g b) (fun y => (a', y)) (fun _ _ h => by cases h; rfl) (signZ (d a')) c
      rw [if_pos rfl, h]
    · rw [if_neg ha]
      have h := evalZ_map_ne (g b) (fun y => (a', y)) (fun m => signZ (d a') * m) (a, c) (fun _ h => ha (by cases h; rfl))
      rw [h, Int.mul_zero]

private lemma evalZ_tensorRightEven {α β γ : Type} [DecidableEq α] [DecidableEq γ]
    (g : LinMap β γ) (v : List (Int × (α × β))) (a : α) (c : γ) :
    evalZ (v.flatMap (fun p => scaleZ p.1 (tensorRightEven g p.2))) (a, c) =
    (v.map (fun p => if p.2.1 = a then p.1 * evalZ (g p.2.2) c else 0)).foldr (· + ·) 0 := by
  induction v with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, ⟨a', b⟩⟩
    simp only [List.flatMap_cons, List.map_cons, List.foldr_cons, evalZ_append, evalZ_scaleZ, ih, tensorRightEven]
    congr 1
    by_cases ha : a' = a
    · subst ha
      have h := evalZ_map_inj (g b) (fun y => (a', y)) (fun _ _ h => by cases h; rfl) 1 c
      simp only [Int.one_mul] at h
      rw [if_pos rfl, h]
    · rw [if_neg ha]
      have h := evalZ_map_ne (g b) (fun y => (a', y)) (fun m => m) (a, c) (fun _ h => ha (by cases h; rfl))
      rw [h, Int.mul_zero]

private lemma deconcat_coassoc_fold {α : Type} [DecidableEq α]
    (u' v : NEWord α) (f : NEWord α → Int) (z : NEWord α) :
    ((deconcat z).map (fun p => if u'.append v = p.2.2 then p.1 * f p.2.1 else 0)).foldr (· + ·) 0 =
    ((deconcat z).map (fun p => if p.2.2 = v then
      p.1 * ((deconcat p.2.1).map (fun q => if q.2.2 = u' then q.1 * f q.2.1 else 0)).foldr (· + ·) 0
      else 0)).foldr (· + ·) 0 := by
  induction z generalizing f with
  | single x => rfl
  | cons x w ih =>
    simp only [deconcat, List.map_cons, List.foldr_cons, List.map_map, List.map_nil, List.foldr_nil,
      Int.mul_zero, ite_self, Int.zero_add]
    have hih := ih (fun w1 => f (NEWord.cons x w1))
    -- Expand RHS inner deconcat (cons x p.2.1):
    have hrhs : ∀ (l : List (Int × (NEWord α × NEWord α))),
        (l.map ((fun p : Int × (NEWord α × NEWord α) =>
          if p.2.2 = v then p.1 * ((deconcat p.2.1).map (fun q => if q.2.2 = u' then q.1 * f q.2.1 else 0)).foldr (· + ·) 0 else 0) ∘
          (fun p => (p.1, (NEWord.cons x p.2.1, p.2.2))))).foldr (· + ·) 0 =
        (l.map (fun p => if p.2.2 = v then
          p.1 * (if p.2.1 = u' then f (NEWord.single x) else 0) else 0)).foldr (· + ·) 0 +
        (l.map (fun p => if p.2.2 = v then
          p.1 * ((deconcat p.2.1).map (fun q => if q.2.2 = u' then q.1 * f (NEWord.cons x q.2.1) else 0)).foldr (· + ·) 0 else 0)).foldr (· + ·) 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons p r ihr =>
        rcases p with ⟨k, ⟨w1, w2⟩⟩
        simp only [List.map_cons, Function.comp_apply, List.foldr_cons, deconcat, List.map_map, Int.one_mul] at ihr ⊢
        rw [ihr]
        by_cases hv : w2 = v
        · subst hv
          simp only [↓reduceIte, Int.mul_add, Function.comp_def]
          omega
        · simp [hv]
    rw [hrhs, ← hih]
    -- Now show head term (if u'.append v = w then 1 * f (single x) else 0)
    -- = ((deconcat w).map (fun p => if p.2.2 = v then p.1 * (if p.2.1 = u' then f (single x) else 0) else 0)).foldr (· + ·) 0!
    have hhead : (if u'.append v = w then (1 : Int) * f (NEWord.single x) else 0) =
        ((deconcat w).map (fun p => if p.2.2 = v then p.1 * (if p.2.1 = u' then f (NEWord.single x) else 0) else 0)).foldr (· + ·) 0 := by
      have hsum : ∀ (l : List (Int × (NEWord α × NEWord α))),
          (l.map (fun p => if p.2.2 = v then p.1 * (if p.2.1 = u' then f (NEWord.single x) else 0) else 0)).foldr (· + ·) 0 =
          evalZ l (u', v) * f (NEWord.single x) := by
        intro l
        induction l with
        | nil => simp [evalZ]
        | cons p r ihr =>
          rcases p with ⟨k, ⟨w1, w2⟩⟩
          simp only [List.map_cons, List.foldr_cons, evalZ, Prod.mk.injEq, ihr]
          by_cases h1 : w1 = u' <;> by_cases h2 : w2 = v
          · subst h1; subst h2; simp [Int.add_mul]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
      rw [hsum (deconcat w), deconcat_evalZ]
      by_cases h : u'.append v = w <;> simp [h]
    rw [hhead]
    rfl

private lemma liftCoderiv_coderiv {α : Type} [DecidableEq α] (d : α → Int)
    (b : LinMap (NEWord α) α) :
    IsCoderiv d (liftCoderiv d b) := by
  intro w uv
  rcases uv with ⟨u, v⟩
  simp only [linComp, linAdd, evalZ_append]
  induction w generalizing u v with
  | single x =>
    simp only [liftCoderiv, deconcat, List.flatMap_nil, evalZ]
    induction b (NEWord.single x) with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨c, y⟩
      simp only [List.map_cons, List.flatMap_cons, deconcat, evalZ_append, evalZ_scaleZ, evalZ, Int.mul_zero, Int.zero_add, ih]
  | cons x w' ih =>
    have hlhs : evalZ ((liftCoderiv d b (NEWord.cons x w')).flatMap (fun p => scaleZ p.1 (deconcat p.2))) (u, v) =
        evalZ (((deconcat (NEWord.cons x w')).flatMap (fun p =>
            (b p.2.1).map (fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2)))).flatMap
          (fun p => scaleZ p.1 (deconcat p.2))) (u, v) +
        evalZ (((liftCoderiv d b w').map (fun p => (signZ (d x) * p.1, NEWord.cons x p.2))).flatMap
          (fun p => scaleZ p.1 (deconcat p.2))) (u, v) := by
      simp only [liftCoderiv, applyPrefix, List.flatMap_append, evalZ_append]
      have hzero : evalZ (((b (NEWord.cons x w')).map (fun p => (p.1, NEWord.single p.2))).flatMap
          (fun p => scaleZ p.1 (deconcat p.2))) (u, v) = 0 := by
        induction b (NEWord.cons x w') with
        | nil => rfl
        | cons p rest ihr =>
          rcases p with ⟨c, y⟩
          simp only [List.map_cons, List.flatMap_cons, deconcat, evalZ_append, evalZ_scaleZ, evalZ, Int.mul_zero, Int.zero_add, ihr]
      rw [hzero, Int.zero_add]
    rw [hlhs]
    cases u with
    | single a =>
      rw [evalZ_deconcat_single, evalZ_deconcat_single]
      have ht1 : evalZ ((deconcat (NEWord.cons x w')).flatMap (fun p =>
          (b p.2.1).map (fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2)))) (NEWord.cons a v) =
          evalZ ((deconcat (NEWord.cons x w')).flatMap (fun p => scaleZ p.1 (tensorLeft (liftCoderiv d b) p.2))) (NEWord.single a, v) := by
        rw [evalZ_tensorLeft, evalZ_flatMap]
        congr 1
        apply List.map_congr_left
        intro p _
        by_cases hv : p.2.2 = v
        · subst hv
          have hinj : ∀ y₁ y₂, NEWord.cons y₁ p.2.2 = NEWord.cons y₂ p.2.2 → y₁ = y₂ := by
            intro y₁ y₂ h; cases h; rfl
          rw [if_pos rfl, evalZ_map_inj (b p.2.1) (fun y => NEWord.cons y p.2.2) hinj p.1 a]
          have hproj := projSingle_liftCoderiv d b p.2.1 a
          simp only [projSingle, evalZ_projSingleVec] at hproj
          rw [hproj]
        · rw [if_neg hv]
          exact evalZ_map_ne (b p.2.1) (fun y => NEWord.cons y p.2.2) (fun c => p.1 * c) (NEWord.cons a v)
            (fun _ h => hv (by cases h; rfl))
      have ht2 : evalZ ((liftCoderiv d b w').map (fun p => (signZ (d x) * p.1, NEWord.cons x p.2))) (NEWord.cons a v) =
          evalZ ((deconcat (NEWord.cons x w')).flatMap (fun p => scaleZ p.1 (tensorRight (NEWord.deg d) (liftCoderiv d b) p.2))) (NEWord.single a, v) := by
        rw [evalZ_tensorRight]
        simp only [deconcat, List.map_cons, List.foldr_cons, List.map_map]
        have htail0 : ((deconcat w').map ((fun p : Int × (NEWord α × NEWord α) =>
            if p.2.1 = NEWord.single a then p.1 * (signZ ((NEWord.single a).deg d) * evalZ (liftCoderiv d b p.2.2) v) else 0) ∘
            (fun p => (p.1, (NEWord.cons x p.2.1, p.2.2))))).foldr (· + ·) 0 = 0 := by
          induction deconcat w' with
          | nil => rfl
          | cons q r ihr =>
            simp only [List.map_cons, Function.comp_apply, reduceCtorEq, ↓reduceIte, List.foldr_cons, Int.zero_add, ihr]
        rw [htail0, Int.add_zero]
        by_cases hxa : x = a
        · subst hxa
          simp only [↓reduceIte, Int.one_mul, NEWord.deg]
          exact evalZ_map_inj (liftCoderiv d b w') (fun z => NEWord.cons x z) (fun _ _ h => by cases h; rfl) (signZ (d x)) v
        · have hne : NEWord.single x ≠ NEWord.single a := fun h => hxa (by cases h; rfl)
          rw [if_neg hne]
          exact evalZ_map_ne (liftCoderiv d b w') (fun z => NEWord.cons x z) (fun c => signZ (d x) * c) (NEWord.cons a v)
            (fun _ h => hxa (by cases h; rfl))
      rw [ht1, ht2]
    | cons a u' =>
      -- LHS term 1
      have hl1 : evalZ (((deconcat (NEWord.cons x w')).flatMap (fun p =>
            (b p.2.1).map (fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2)))).flatMap
          (fun p => scaleZ p.1 (deconcat p.2))) (NEWord.cons a u', v) =
          ((deconcat (NEWord.cons x w')).map (fun p => if u'.append v = p.2.2 then p.1 * evalZ (b p.2.1) a else 0)).foldr (· + ·) 0 := by
        have haux : ∀ (l : List (Int × (NEWord α × NEWord α))),
            evalZ ((l.flatMap (fun p => (b p.2.1).map (fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2)))).flatMap
              (fun r => scaleZ r.1 (deconcat r.2))) (NEWord.cons a u', v) =
            (l.map (fun p => if u'.append v = p.2.2 then p.1 * evalZ (b p.2.1) a else 0)).foldr (· + ·) 0 := by
          intro l
          induction l with
          | nil => rfl
          | cons p rest ihr =>
            rcases p with ⟨k, ⟨w1, w2⟩⟩
            simp only [List.flatMap_cons, List.flatMap_append, List.map_cons, List.foldr_cons, evalZ_append, ihr]
            congr 1
            clear ihr rest
            induction b w1 with
            | nil => simp [evalZ]
            | cons q rest2 ih2 =>
              rcases q with ⟨c, y⟩
              simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, deconcat_evalZ, evalZ, NEWord.append, NEWord.cons.injEq] at ih2 ⊢
              by_cases huv : u'.append v = w2
              · subst huv
                by_cases hya : y = a
                · subst hya; simp [ih2, Int.mul_add]
                · simp [hya, Ne.symm hya, ih2]
              · simp [huv, ih2]
        exact haux (deconcat (NEWord.cons x w'))
      -- LHS term 2: equals if x = a then signZ (d x) * evalZ (linComp deconcat (liftCoderiv d b) w') (u', v) else 0
      have hl2 : evalZ (((liftCoderiv d b w').map (fun p => (signZ (d x) * p.1, NEWord.cons x p.2))).flatMap
          (fun p => scaleZ p.1 (deconcat p.2))) (NEWord.cons a u', v) =
          if x = a then signZ (d x) * evalZ ((liftCoderiv d b w').flatMap (fun p => scaleZ p.1 (deconcat p.2))) (u', v) else 0 := by
        have haux : ∀ (l : List (Int × NEWord α)),
            evalZ ((l.map (fun p => (signZ (d x) * p.1, NEWord.cons x p.2))).flatMap
              (fun p => scaleZ p.1 (deconcat p.2))) (NEWord.cons a u', v) =
            if x = a then signZ (d x) * evalZ (l.flatMap (fun p => scaleZ p.1 (deconcat p.2))) (u', v) else 0 := by
          intro l
          induction l with
          | nil => simp [evalZ]
          | cons p rest ihr =>
            rcases p with ⟨c, z⟩
            simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, deconcat_evalZ, NEWord.append, NEWord.cons.injEq] at ihr ⊢
            rw [ihr]
            by_cases hxa : x = a
            · subst hxa
              simp only [↓reduceIte, true_and, Int.mul_add, Int.mul_assoc]
            · have hne : a ≠ x := Ne.symm hxa
              simp [hxa, hne]
        exact haux (liftCoderiv d b w')
      -- Now rewrite LHS using hl1, hl2, deconcat_coassoc_fold, and ih!
      rw [hl1, hl2, deconcat_coassoc_fold u' v (fun w1 => evalZ (b w1) a) (NEWord.cons x w')]
      -- Expand RHS tensorLeft and tensorRight
      rw [evalZ_tensorLeft, evalZ_tensorRight]
      -- Note: on w1 = cons x z, evalZ (liftCoderiv d b (cons x z)) (cons a u')
      --   = ((deconcat (cons x z)).map (fun q => if q.2.2 = u' then q.1 * evalZ (b q.2.1) a else 0)).foldr (· + ·) 0
      --   + (if x = a then signZ (d x) * evalZ (liftCoderiv d b z) u' else 0)
      have hlift_cons : ∀ (z : NEWord α),
          evalZ (liftCoderiv d b (NEWord.cons x z)) (NEWord.cons a u') =
          ((deconcat (NEWord.cons x z)).map (fun q => if q.2.2 = u' then q.1 * evalZ (b q.2.1) a else 0)).foldr (· + ·) 0 +
          (if x = a then signZ (d x) * evalZ (liftCoderiv d b z) u' else 0) := by
        intro z
        simp only [liftCoderiv, applyPrefix, evalZ_append]
        have h0 : evalZ ((b (NEWord.cons x z)).map (fun p => (p.1, NEWord.single p.2))) (NEWord.cons a u') = 0 :=
          evalZ_map_ne _ NEWord.single id _ (fun _ h => by cases h)
        have h1 : evalZ ((deconcat (NEWord.cons x z)).flatMap (fun p =>
            (b p.2.1).map (fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2)))) (NEWord.cons a u') =
            ((deconcat (NEWord.cons x z)).map (fun q => if q.2.2 = u' then q.1 * evalZ (b q.2.1) a else 0)).foldr (· + ·) 0 := by
          rw [evalZ_flatMap]
          congr 1
          apply List.map_congr_left
          intro q _
          by_cases hu : q.2.2 = u'
          · subst hu
            rw [if_pos rfl]
            exact evalZ_map_inj (b q.2.1) (fun y => NEWord.cons y q.2.2) (fun _ _ h => by cases h; rfl) q.1 a
          · rw [if_neg hu]
            exact evalZ_map_ne (b q.2.1) (fun y => NEWord.cons y q.2.2) (fun c => q.1 * c) (NEWord.cons a u')
              (fun _ h => hu (by cases h; rfl))
        have h2 : evalZ ((liftCoderiv d b z).map (fun p => (signZ (d x) * p.1, NEWord.cons x p.2))) (NEWord.cons a u') =
            if x = a then signZ (d x) * evalZ (liftCoderiv d b z) u' else 0 := by
          by_cases hxa : x = a
          · subst hxa
            rw [if_pos rfl]
            exact evalZ_map_inj (liftCoderiv d b z) (fun w => NEWord.cons x w) (fun _ _ h => by cases h; rfl) (signZ (d x)) u'
          · rw [if_neg hxa]
            exact evalZ_map_ne (liftCoderiv d b z) (fun w => NEWord.cons x w) (fun c => signZ (d x) * c) (NEWord.cons a u')
              (fun _ h => hxa (by cases h; rfl))
        rw [h0, h1, h2, Int.zero_add]
      -- Simplify deconcat (cons x w') on both sides: head (single x, w') gives 0 everywhere!
      have hsingle_cons : evalZ (liftCoderiv d b (NEWord.single x)) (NEWord.cons a u') = 0 :=
        evalZ_map_ne _ NEWord.single id _ (fun _ h => by cases h)
      simp only [deconcat, List.map_cons, List.foldr_cons, List.map_map, List.map_nil, List.foldr_nil,
        hsingle_cons, Int.mul_zero, ite_self, Int.zero_add, reduceCtorEq, ↓reduceIte]
      -- Split RHS tensorLeft using hlift_cons
      have hsplit_L : ∀ (l : List (Int × (NEWord α × NEWord α))),
          (l.map ((fun p : Int × (NEWord α × NEWord α) =>
            if p.2.2 = v then p.1 * evalZ (liftCoderiv d b p.2.1) (NEWord.cons a u') else 0) ∘
            (fun p => (p.1, (NEWord.cons x p.2.1, p.2.2))))).foldr (· + ·) 0 =
          (l.map ((fun p : Int × (NEWord α × NEWord α) =>
            if p.2.2 = v then p.1 * ((deconcat p.2.1).map (fun q => if q.2.2 = u' then q.1 * evalZ (b q.2.1) a else 0)).foldr (· + ·) 0 else 0) ∘
            (fun p => (p.1, (NEWord.cons x p.2.1, p.2.2))))).foldr (· + ·) 0 +
          (if x = a then signZ (d x) * (l.map (fun p => if p.2.2 = v then p.1 * evalZ (liftCoderiv d b p.2.1) u' else 0)).foldr (· + ·) 0 else 0) := by
        intro l
        induction l with
        | nil => simp
        | cons p r ihr =>
          rcases p with ⟨k, ⟨w1, w2⟩⟩
          simp only [List.map_cons, Function.comp_apply, List.foldr_cons, hlift_cons] at ihr ⊢
          rw [ihr]
          by_cases hv : w2 = v <;> by_cases hxa : x = a
          · subst hv; subst hxa
            simp only [↓reduceIte, Int.mul_add]
            have : k * (signZ (d x) * evalZ (liftCoderiv d b w1) u') = signZ (d x) * (k * evalZ (liftCoderiv d b w1) u') := by
              rw [← Int.mul_assoc, Int.mul_comm k (signZ (d x)), Int.mul_assoc]
            rw [this]; omega
          · simp [hv, hxa]
          · simp [hv, hxa]
          · simp [hv, hxa]
      have hsplit_R : ∀ (l : List (Int × (NEWord α × NEWord α))),
          (l.map ((fun p : Int × (NEWord α × NEWord α) =>
            if p.2.1 = NEWord.cons a u' then p.1 * (signZ ((NEWord.cons a u').deg d) * evalZ (liftCoderiv d b p.2.2) v) else 0) ∘
            (fun p => (p.1, (NEWord.cons x p.2.1, p.2.2))))).foldr (· + ·) 0 =
          if x = a then signZ (d x) * (l.map (fun p => if p.2.1 = u' then p.1 * (signZ (u'.deg d) * evalZ (liftCoderiv d b p.2.2) v) else 0)).foldr (· + ·) 0 else 0 := by
        intro l
        induction l with
        | nil => simp
        | cons p r ihr =>
          rcases p with ⟨k, ⟨w1, w2⟩⟩
          simp only [List.map_cons, Function.comp_apply, List.foldr_cons, NEWord.cons.injEq, NEWord.deg, signZ_add] at ihr ⊢
          rw [ihr]
          by_cases hxa : x = a
          · subst hxa
            simp only [↓reduceIte, true_and, Int.mul_add]
            by_cases hu : w1 = u'
            · subst hu
              simp only [↓reduceIte]
              have : k * (signZ (d x) * signZ (w1.deg d) * evalZ (liftCoderiv d b w2) v) =
                  signZ (d x) * (k * (signZ (w1.deg d) * evalZ (liftCoderiv d b w2) v)) := by
                rw [Int.mul_assoc (signZ (d x)), ← Int.mul_assoc k, Int.mul_comm k (signZ (d x)), Int.mul_assoc]
              rw [this]
            · simp [hu]
          · simp [hxa]
      rw [hsplit_L (deconcat w'), hsplit_R (deconcat w')]
      by_cases hxa : x = a
      · subst hxa
        simp only [↓reduceIte]
        rw [ih u' v, evalZ_tensorLeft, evalZ_tensorRight, Int.mul_add]
        omega
      · simp only [hxa, ↓reduceIte, Int.add_zero]

private lemma coderiv_zero_of_projSingle_zero {α : Type} [DecidableEq α] (d : α → Int)
    (E : LinMap (NEWord α) (NEWord α))
    (hE : IsCoderiv d E) (hproj : LinEq (projSingle E) linZero) :
    LinEq E linZero := by
  intro w y
  induction y generalizing w with
  | single a =>
    have hp := hproj w a
    simp only [projSingle, evalZ_projSingleVec, linZero, evalZ] at hp
    exact hp
  | cons a y' ih =>
    have h1 := evalZ_deconcat_single (E w) a y'
    have h2 := hE w (NEWord.single a, y')
    simp only [linComp, linAdd, evalZ_append] at h2
    rw [← h1, h2, evalZ_tensorLeft, evalZ_tensorRight]
    have hL : ((deconcat w).map (fun p => if p.2.2 = y' then p.1 * evalZ (E p.2.1) (NEWord.single a) else 0)).foldr (· + ·) 0 = 0 := by
      have hz : ∀ p : Int × (NEWord α × NEWord α),
          (if p.2.2 = y' then p.1 * evalZ (E p.2.1) (NEWord.single a) else 0) = 0 := by
        intro p
        have hp := hproj p.2.1 a
        simp only [projSingle, evalZ_projSingleVec, linZero, evalZ] at hp
        simp [hp]
      induction deconcat w with
      | nil => rfl
      | cons p r ihr => simp [hz p, ihr]
    have hR : ((deconcat w).map (fun p => if p.2.1 = NEWord.single a then p.1 * (signZ ((NEWord.single a).deg d) * evalZ (E p.2.2) y') else 0)).foldr (· + ·) 0 = 0 := by
      have hz : ∀ p : Int × (NEWord α × NEWord α),
          (if p.2.1 = NEWord.single a then p.1 * (signZ ((NEWord.single a).deg d) * evalZ (E p.2.2) y') else 0) = 0 := by
        intro p
        have hih := ih p.2.2
        simp only [linZero, evalZ] at hih
        simp [hih]
      induction deconcat w with
      | nil => rfl
      | cons p r ihr => simp [hz p, ihr]
    rw [hL, hR]; rfl

private lemma evenCoderiv_zero_of_projSingle_zero {α : Type} [DecidableEq α]
    (E : LinMap (NEWord α) (NEWord α))
    (hE : LinEq (linComp deconcat E)
      (linAdd (linComp (tensorLeft E) deconcat) (linComp (tensorRightEven E) deconcat)))
    (hproj : LinEq (projSingle E) linZero) :
    LinEq E linZero := by
  intro w y
  induction y generalizing w with
  | single a =>
    have hp := hproj w a
    simp only [projSingle, evalZ_projSingleVec, linZero, evalZ] at hp
    exact hp
  | cons a y' ih =>
    have h1 := evalZ_deconcat_single (E w) a y'
    have h2 := hE w (NEWord.single a, y')
    simp only [linComp, linAdd, evalZ_append] at h2
    rw [← h1, h2, evalZ_tensorLeft, evalZ_tensorRightEven]
    have hL : ((deconcat w).map (fun p => if p.2.2 = y' then p.1 * evalZ (E p.2.1) (NEWord.single a) else 0)).foldr (· + ·) 0 = 0 := by
      have hz : ∀ p : Int × (NEWord α × NEWord α),
          (if p.2.2 = y' then p.1 * evalZ (E p.2.1) (NEWord.single a) else 0) = 0 := by
        intro p
        have hp := hproj p.2.1 a
        simp only [projSingle, evalZ_projSingleVec, linZero, evalZ] at hp
        simp [hp]
      induction deconcat w with
      | nil => rfl
      | cons p r ihr => simp [hz p, ihr]
    have hR : ((deconcat w).map (fun p => if p.2.1 = NEWord.single a then p.1 * evalZ (E p.2.2) y' else 0)).foldr (· + ·) 0 = 0 := by
      have hz : ∀ p : Int × (NEWord α × NEWord α),
          (if p.2.1 = NEWord.single a then p.1 * evalZ (E p.2.2) y' else 0) = 0 := by
        intro p
        have hih := ih p.2.2
        simp only [linZero, evalZ] at hih
        simp [hih]
      induction deconcat w with
      | nil => rfl
      | cons p r ihr => simp [hz p, ihr]
    rw [hL, hR]; rfl

private lemma liftCoderiv_projSingle {α : Type} [DecidableEq α] (d : α → Int)
    (D : LinMap (NEWord α) (NEWord α)) (hD : IsCoderiv d D) :
    LinEq (liftCoderiv d (projSingle D)) D := by
  let L := liftCoderiv d (projSingle D)
  let E : LinMap (NEWord α) (NEWord α) := fun w => L w ++ scaleZ (-1) (D w)
  have hL : IsCoderiv d L := liftCoderiv_coderiv d (projSingle D)
  have hE : IsCoderiv d E := by
    intro w uv
    simp only [linComp, linAdd, E, List.flatMap_append, evalZ_append]
    have hneg_deconcat : evalZ ((scaleZ (-1) (D w)).flatMap (fun p => scaleZ p.1 (deconcat p.2))) uv =
        - evalZ ((D w).flatMap (fun p => scaleZ p.1 (deconcat p.2))) uv := by
      induction D w with
      | nil => rfl
      | cons p r ihr =>
        rcases p with ⟨c, z⟩
        simp only [scaleZ, List.map_cons, List.flatMap_cons, evalZ_append] at ihr ⊢
        rw [ihr]
        have hs1 := evalZ_scaleZ (-1 * c) (deconcat z) uv
        have hs2 := evalZ_scaleZ c (deconcat z) uv
        simp only [scaleZ] at hs1 hs2
        rw [hs1, hs2, Int.neg_mul, Int.one_mul, Int.neg_mul]; omega
    have hL_w := hL w uv
    have hD_w := hD w uv
    simp only [linComp, linAdd, evalZ_append] at hL_w hD_w
    rw [hneg_deconcat, hL_w, hD_w]
    rcases uv with ⟨u, v⟩
    rw [evalZ_tensorLeft, evalZ_tensorLeft, evalZ_tensorLeft,
        evalZ_tensorRight, evalZ_tensorRight, evalZ_tensorRight]
    have hfold_L : ∀ (l : List (Int × (NEWord α × NEWord α))),
        (l.map (fun p => if p.2.2 = v then p.1 * evalZ (L p.2.1 ++ scaleZ (-1) (D p.2.1)) u else 0)).foldr (· + ·) 0 =
        (l.map (fun p => if p.2.2 = v then p.1 * evalZ (L p.2.1) u else 0)).foldr (· + ·) 0 -
        (l.map (fun p => if p.2.2 = v then p.1 * evalZ (D p.2.1) u else 0)).foldr (· + ·) 0 := by
      intro l; induction l with
      | nil => rfl
      | cons p r ihr =>
        simp only [List.map_cons, List.foldr_cons, evalZ_append, evalZ_scaleZ] at ihr ⊢
        rw [ihr]
        by_cases hv : p.2.2 = v
        · simp [hv, Int.mul_add, Int.mul_neg]; omega
        · simp [hv]
    have hfold_R : ∀ (l : List (Int × (NEWord α × NEWord α))),
        (l.map (fun p => if p.2.1 = u then p.1 * (signZ (u.deg d) * evalZ (L p.2.2 ++ scaleZ (-1) (D p.2.2)) v) else 0)).foldr (· + ·) 0 =
        (l.map (fun p => if p.2.1 = u then p.1 * (signZ (u.deg d) * evalZ (L p.2.2) v) else 0)).foldr (· + ·) 0 -
        (l.map (fun p => if p.2.1 = u then p.1 * (signZ (u.deg d) * evalZ (D p.2.2) v) else 0)).foldr (· + ·) 0 := by
      intro l; induction l with
      | nil => rfl
      | cons p r ihr =>
        simp only [List.map_cons, List.foldr_cons, evalZ_append, evalZ_scaleZ] at ihr ⊢
        rw [ihr]
        by_cases hu : p.2.1 = u
        · simp [hu, Int.mul_add, Int.mul_neg]; omega
        · simp [hu]
    rw [hfold_L, hfold_R]
    omega
  have hproj : LinEq (projSingle E) linZero := by
    intro w a
    simp only [projSingle, evalZ_projSingleVec, E, evalZ_append, evalZ_scaleZ, linZero, evalZ]
    have hpl := projSingle_liftCoderiv d (projSingle D) w a
    simp only [projSingle, evalZ_projSingleVec] at hpl
    rw [hpl]; omega
  have hz := coderiv_zero_of_projSingle_zero d E hE hproj
  intro w y
  have hzy := hz w y
  simp only [E, L, evalZ_append, evalZ_scaleZ, linZero, evalZ] at hzy
  rw [Int.neg_mul, Int.one_mul] at hzy
  omega

private lemma liftCoderiv_sq_iff {α : Type} [DecidableEq α] (d : α → Int)
    (b : LinMap (NEWord α) α) (hb : IsOddMap (NEWord.deg d) d b) :
    LinEq (linComp (liftCoderiv d b) (liftCoderiv d b)) linZero ↔ IsAInfStasheff d b := by
  let D := liftCoderiv d b
  have hD_odd : IsOddMap (NEWord.deg d) (NEWord.deg d) D := liftCoderiv_odd d b hb
  have hD_cod : IsCoderiv d D := liftCoderiv_coderiv d b
  have hproj_comp : ∀ w a, evalZ (projSingle (linComp D D) w) a = evalZ (linComp b D w) a := by
    intro w a
    simp only [projSingle, evalZ_projSingleVec, linComp]
    induction D w with
    | nil => rfl
    | cons p r ihr =>
      rcases p with ⟨c, z⟩
      simp only [List.flatMap_cons, evalZ_append, evalZ_scaleZ, ihr]
      congr 2
      have hp := projSingle_liftCoderiv d b z a
      simp only [projSingle, evalZ_projSingleVec] at hp
      exact hp
  constructor
  · intro hsq w a
    rw [← hproj_comp w a]
    simp only [projSingle, evalZ_projSingleVec]
    exact hsq w (NEWord.single a)
  · intro hst
    apply evenCoderiv_zero_of_projSingle_zero (linComp D D)
    · -- Show linComp D D is an even coderivation
      intro w uv
      rcases uv with ⟨u, v⟩
      -- deconcat (D (D w)) = (D ⊗ id + id ⊗_K D) (deconcat (D w))
      --   = (D ⊗ id + id ⊗_K D) ((D ⊗ id + id ⊗_K D) (deconcat w))
      --   = (D^2 ⊗ id + id ⊗ D^2) (deconcat w) because cross terms cancel!
      have h1 : evalZ (linComp deconcat (linComp D D) w) (u, v) =
          evalZ (linComp (linAdd (linComp (tensorLeft D) deconcat) (linComp (tensorRight (NEWord.deg d) D) deconcat)) D w) (u, v) := by
        simp only [linComp]
        rw [evalZ_linComp_eq]
        have hstep : ∀ (l : List (Int × NEWord α)),
            evalZ (l.flatMap (fun p => scaleZ p.1 ((D p.2).flatMap (fun q => scaleZ q.1 (deconcat q.2))))) (u, v) =
            evalZ (l.flatMap (fun p => scaleZ p.1 (linAdd (linComp (tensorLeft D) deconcat) (linComp (tensorRight (NEWord.deg d) D) deconcat) p.2))) (u, v) := by
          intro l; induction l with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, z⟩
            simp only [List.flatMap_cons, evalZ_append, evalZ_scaleZ, ihr]
            congr 2
            exact hD_cod z (u, v)
        exact hstep (D w)
      rw [h1]
      -- Helper: for an odd map D, evalZ (D w1) u ≠ 0 → signZ (u.deg d) = - signZ (w1.deg d)
      have hodd_eval : ∀ (w1 u1 : NEWord α), evalZ (D w1) u1 ≠ 0 →
          signZ (u1.deg d) = - signZ (w1.deg d) := by
        intro w1 u1 hne
        have hmem : ∃ p ∈ D w1, p.2 = u1 := by
          have aux : ∀ (l : List (Int × NEWord α)), evalZ l u1 ≠ 0 → ∃ p ∈ l, p.2 = u1 := by
            intro l hl
            induction l with
            | nil => exact absurd rfl hl
            | cons p r ihr =>
              rcases p with ⟨c, y⟩
              by_cases hy : y = u1
              · exact ⟨(c, y), List.mem_cons_self .., hy⟩
              · simp only [evalZ, hy, ↓reduceIte, Int.zero_add] at hl
                rcases ihr hl with ⟨q, hq, hqy⟩
                exact ⟨q, List.mem_cons_of_mem _ hq, hqy⟩
          exact aux (D w1) hne
        rcases hmem with ⟨p, hp, rfl⟩
        exact hD_odd w1 p hp
      -- Split linAdd inside flatMap
      have hsplit : evalZ (linComp (linAdd (linComp (tensorLeft D) deconcat) (linComp (tensorRight (NEWord.deg d) D) deconcat)) D w) (u, v) =
          evalZ (linComp (tensorLeft D) (linComp deconcat D) w) (u, v) +
          evalZ (linComp (tensorRight (NEWord.deg d) D) (linComp deconcat D) w) (u, v) := by
        simp only [linComp, linAdd]
        rw [evalZ_linComp_eq, evalZ_linComp_eq]
        induction D w with
        | nil => rfl
        | cons p r ihr =>
          rcases p with ⟨c, z⟩
          simp only [List.flatMap_cons, evalZ_append, evalZ_scaleZ, ihr]
          rw [Int.mul_add]; omega
      rw [hsplit]
      -- Replace linComp deconcat D w using evalZ_congr_flatMap and hD_cod w
      have hL_rep := evalZ_congr_flatMap (tensorLeft D) (linComp deconcat D w)
        (linAdd (linComp (tensorLeft D) deconcat) (linComp (tensorRight (NEWord.deg d) D) deconcat) w)
        (hD_cod w) (u, v)
      have hR_rep := evalZ_congr_flatMap (tensorRight (NEWord.deg d) D) (linComp deconcat D w)
        (linAdd (linComp (tensorLeft D) deconcat) (linComp (tensorRight (NEWord.deg d) D) deconcat) w)
        (hD_cod w) (u, v)
      simp only [linComp] at hL_rep hR_rep ⊢
      rw [hL_rep, hR_rep]
      simp only [linAdd, List.flatMap_append, evalZ_append]
      -- Compute the 4 terms on deconcat w:
      have hLL : evalZ (((deconcat w).flatMap (fun p => scaleZ p.1 (tensorLeft D p.2))).flatMap
            (fun p => scaleZ p.1 (tensorLeft D p.2))) (u, v) =
          evalZ ((deconcat w).flatMap (fun p => scaleZ p.1 (tensorLeft (linComp D D) p.2))) (u, v) := by
        rw [evalZ_linComp_eq, evalZ_tensorLeft]
        induction deconcat w with
        | nil => rfl
        | cons p r ihr =>
          rcases p with ⟨k, ⟨w1, w2⟩⟩
          simp only [List.flatMap_cons, List.map_cons, List.foldr_cons, evalZ_append, evalZ_scaleZ, ihr, tensorLeft]
          congr 1
          by_cases hv : w2 = v
          · subst hv
            simp only [↓reduceIte, linComp]
            congr 1
            clear ihr r
            induction D w1 with
            | nil => rfl
            | cons q r2 ih2 =>
              rcases q with ⟨c, z⟩
              simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, ih2, tensorLeft]
              congr 2
              have h := evalZ_map_inj (D z) (fun y => (y, w2)) (fun _ _ h => by cases h; rfl) 1 u
              simpa using h
          · simp only [hv, ↓reduceIte]
            have hz : evalZ (((D w1).map (fun q => (q.1, (q.2, w2)))).flatMap
                (fun q => scaleZ q.1 (tensorLeft D q.2))) (u, v) = 0 := by
              clear ihr r
              induction D w1 with
              | nil => rfl
              | cons q r2 ih2 =>
                rcases q with ⟨c, z⟩
                simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, ih2]
                have h := evalZ_map_ne (D z) (fun y => (y, w2)) (fun m => m) (u, v) (fun _ h => hv (by cases h; rfl))
                erw [h, Int.mul_zero, Int.zero_add]
            erw [hz, Int.mul_zero]
      have hRR : evalZ (((deconcat w).flatMap (fun p => scaleZ p.1 (tensorRight (NEWord.deg d) D p.2))).flatMap
            (fun p => scaleZ p.1 (tensorRight (NEWord.deg d) D p.2))) (u, v) =
          evalZ ((deconcat w).flatMap (fun p => scaleZ p.1 (tensorRightEven (linComp D D) p.2))) (u, v) := by
        rw [evalZ_linComp_eq, evalZ_tensorRightEven]
        induction deconcat w with
        | nil => rfl
        | cons p r ihr =>
          rcases p with ⟨k, ⟨w1, w2⟩⟩
          simp only [List.flatMap_cons, List.map_cons, List.foldr_cons, evalZ_append, evalZ_scaleZ, ihr, tensorRight]
          congr 1
          by_cases hu : w1 = u
          · subst hu
            simp only [↓reduceIte, linComp]
            congr 1
            clear ihr r
            induction D w2 with
            | nil => rfl
            | cons q r2 ih2 =>
              rcases q with ⟨c, z⟩
              simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, ih2, tensorRight]
              congr 1
              have h := evalZ_map_inj (D z) (fun y => (w1, y)) (fun _ _ h => by cases h; rfl) (signZ (w1.deg d)) v
              rw [h, ← Int.mul_assoc, Int.mul_comm (signZ (w1.deg d)) c, Int.mul_assoc c, signZ_mul_self, Int.mul_one]
          · simp only [hu, ↓reduceIte]
            have hz : evalZ (((D w2).map (fun q => (signZ (w1.deg d) * q.1, (w1, q.2)))).flatMap
                (fun q => scaleZ q.1 (tensorRight (NEWord.deg d) D q.2))) (u, v) = 0 := by
              clear ihr r
              induction D w2 with
              | nil => rfl
              | cons q r2 ih2 =>
                rcases q with ⟨c, z⟩
                simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, ih2]
                have h := evalZ_map_ne (D z) (fun y => (w1, y)) (fun m => signZ (w1.deg d) * m) (u, v) (fun _ h => hu (by cases h; rfl))
                erw [h, Int.mul_zero, Int.zero_add]
            erw [hz, Int.mul_zero]
      have hCross : evalZ (((deconcat w).flatMap (fun p => scaleZ p.1 (tensorRight (NEWord.deg d) D p.2))).flatMap
            (fun p => scaleZ p.1 (tensorLeft D p.2))) (u, v) +
          evalZ (((deconcat w).flatMap (fun p => scaleZ p.1 (tensorLeft D p.2))).flatMap
            (fun p => scaleZ p.1 (tensorRight (NEWord.deg d) D p.2))) (u, v) = 0 := by
        rw [evalZ_linComp_eq, evalZ_linComp_eq]
        induction deconcat w with
        | nil => rfl
        | cons p r ihr =>
          rcases p with ⟨k, ⟨w1, w2⟩⟩
          simp only [List.flatMap_cons, evalZ_append, evalZ_scaleZ]
          have hLR : evalZ ((tensorRight (NEWord.deg d) D (w1, w2)).flatMap (fun q => scaleZ q.1 (tensorLeft D q.2))) (u, v) =
              signZ (w1.deg d) * evalZ (D w2) v * evalZ (D w1) u := by
            simp only [tensorRight]
            clear ihr r
            induction D w2 with
            | nil => simp [evalZ]
            | cons q r2 ih2 =>
              rcases q with ⟨c, z⟩
              simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, evalZ, ih2]
              by_cases hz : z = v
              · subst hz
                simp only [↓reduceIte]
                have h := evalZ_map_inj (D w1) (fun y => (y, z)) (fun _ _ h => by cases h; rfl) 1 u
                simp only [Int.one_mul] at h
                erw [h]; rw [Int.mul_add, Int.add_mul]
              · simp only [hz, ↓reduceIte, Int.zero_add]
                have h := evalZ_map_ne (D w1) (fun y => (y, z)) (fun m => m) (u, v) (fun _ h => hz (by cases h; rfl))
                erw [h]; rw [Int.mul_zero, Int.zero_add]
          have hRL : evalZ ((tensorLeft D (w1, w2)).flatMap (fun q => scaleZ q.1 (tensorRight (NEWord.deg d) D q.2))) (u, v) =
              signZ (u.deg d) * evalZ (D w1) u * evalZ (D w2) v := by
            simp only [tensorLeft]
            clear ihr r hLR
            induction D w1 with
            | nil => simp [evalZ]
            | cons q r2 ih2 =>
              rcases q with ⟨c, z⟩
              simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, evalZ, ih2]
              by_cases hz : z = u
              · subst hz
                simp only [↓reduceIte]
                have h := evalZ_map_inj (D w2) (fun y => (z, y)) (fun _ _ h => by cases h; rfl) (signZ (z.deg d)) v
                erw [h]; rw [Int.mul_add, Int.add_mul]
                have : c * (signZ (z.deg d) * evalZ (D w2) v) = signZ (z.deg d) * c * evalZ (D w2) v := by
                  rw [← Int.mul_assoc, Int.mul_comm c (signZ (z.deg d))]
                rw [this]
              · simp only [hz, ↓reduceIte, Int.zero_add]
                have h := evalZ_map_ne (D w2) (fun y => (z, y)) (fun m => signZ (z.deg d) * m) (u, v) (fun _ h => hz (by cases h; rfl))
                erw [h]; rw [Int.mul_zero, Int.zero_add]
          rw [hLR, hRL]
          have hpair : signZ (w1.deg d) * evalZ (D w2) v * evalZ (D w1) u +
              signZ (u.deg d) * evalZ (D w1) u * evalZ (D w2) v = 0 := by
            by_cases hdw1 : evalZ (D w1) u = 0
            · simp [hdw1]
            · rw [hodd_eval w1 u hdw1]
              have : (- signZ (w1.deg d)) * evalZ (D w1) u * evalZ (D w2) v =
                  - (signZ (w1.deg d) * evalZ (D w2) v * evalZ (D w1) u) := by
                rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc (signZ (w1.deg d)), Int.mul_comm (evalZ (D w1) u), ← Int.mul_assoc]
              rw [this]; omega
          have hkp : k * (signZ (w1.deg d) * evalZ (D w2) v * evalZ (D w1) u) +
              k * (signZ (u.deg d) * evalZ (D w1) u * evalZ (D w2) v) = 0 := by
            rw [← Int.mul_add, hpair, Int.mul_zero]
          omega
      simp only [linComp] at hLL hRR hCross ⊢
      rw [hLL, hRR]
      omega
    · intro w a
      rw [hproj_comp w a]
      exact hst w a

private lemma part1 (α : Type) [DecidableEq α] (d : α → Int) :
    (∀ b : LinMap (NEWord α) α,
      IsOddMap (NEWord.deg d) d b →
      IsOddMap (NEWord.deg d) (NEWord.deg d) (liftCoderiv d b) ∧
      IsCoderiv d (liftCoderiv d b)) ∧
    (∀ b : LinMap (NEWord α) α, LinEq (projSingle (liftCoderiv d b)) b) ∧
    (∀ D : LinMap (NEWord α) (NEWord α), IsCoderiv d D → LinEq (liftCoderiv d (projSingle D)) D) ∧
    (∀ b : LinMap (NEWord α) α,
      IsOddMap (NEWord.deg d) d b →
      (LinEq (linComp (liftCoderiv d b) (liftCoderiv d b)) linZero ↔ IsAInfStasheff d b)) :=
  ⟨fun b hb => ⟨liftCoderiv_odd d b hb, liftCoderiv_coderiv d b⟩,
   projSingle_liftCoderiv d,
   liftCoderiv_projSingle d,
   liftCoderiv_sq_iff d⟩

/-! ## Section 4: Part 2a–2c — Simplicial Boundary and Alexander-Whitney Coalgebra -/

private lemma ssimp_deg_ge_two {X : ReducedSSet} (s : SSimp X) : 2 ≤ s.1 := by
  rcases s with ⟨n, s⟩
  cases n with
  | zero => exact Empty.elim (X.reduced0 s)
  | succ m =>
    cases m with
    | zero => exact Empty.elim (X.reduced1 s)
    | succ k => exact Nat.le_add_left 2 k

private lemma face_eq_none_of_le_two {X : ReducedSSet} {n : Nat} (hn : n ≤ 2)
    (i : Fin (n + 1)) (s : X.Simplex n) : X.face i s = none := by
  cases h : X.face i s with
  | none => rfl
  | some t =>
    have hge : 2 ≤ n - 1 := ssimp_deg_ge_two ⟨n - 1, t⟩
    omega

private lemma evalZ_sBoundary {X : ReducedSSet} (s y : SSimp X) :
    evalZ (sBoundary X s) y =
    ((List.finRange (s.1 + 1)).map (fun i =>
      match X.face i s.2 with
      | none => 0
      | some t => if (⟨s.1 - 1, t⟩ : SSimp X) = y then signZ (Int.ofNat i.val) else 0)).foldr (· + ·) 0 := by
  simp only [sBoundary, evalZ_flatMap]
  congr 1
  apply List.map_congr_left
  intro i _
  cases X.face i s.2 with
  | none => rfl
  | some t => simp [evalZ]

private lemma sBoundary_sq (X : ReducedSSet) :
    LinEq (linComp (sBoundary X) (sBoundary X)) linZero := by
  intro s y
  simp only [linComp, linZero, evalZ]
  rcases s with ⟨n, s⟩
  have hn : 2 ≤ n := ssimp_deg_ge_two ⟨n, s⟩
  by_cases hn2 : n = 2
  · subst hn2
    have hbd : sBoundary X ⟨2, s⟩ = [] := by
      simp only [sBoundary, List.flatMap_eq_nil_iff]
      intro i _
      rw [face_eq_none_of_le_two (by omega) i s]
    rw [hbd]; rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let f : Fin (m + 2) → Fin (m + 1) → Int := fun i j =>
      match (X.face i s).bind (X.face j) with
      | none => 0
      | some t => if (⟨m - 1, t⟩ : SSimp X) = y then signZ (Int.ofNat i.val) * signZ (Int.ofNat j.val) else 0
    have hlhs : evalZ ((sBoundary X ⟨m + 1, s⟩).flatMap (fun p => scaleZ p.1 (sBoundary X p.2))) y =
        ((List.finRange (m + 2)).map (fun i =>
          ((List.finRange (m + 1)).map (fun j => f i j)).foldr (· + ·) 0)).foldr (· + ·) 0 := by
      rw [sBoundary, List.flatMap_assoc, evalZ_flatMap]
      congr 1
      apply List.map_congr_left
      intro i _
      cases hfi : X.face i s with
      | none =>
        simp only [List.flatMap_nil, evalZ]
        have h0 : ∀ (l2 : List (Fin (m + 1))), (l2.map (fun j => f i j)).foldr (· + ·) 0 = 0 := by
          intro l2; induction l2 with
          | nil => rfl
          | cons j r2 ih2 =>
            simp only [List.map_cons, List.foldr_cons, ih2]
            dsimp only [f]; rw [hfi]; rfl
        exact (h0 (List.finRange (m + 1))).symm
      | some t =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, evalZ_scaleZ, evalZ_sBoundary]
        have hmul : ∀ (c : Int) (l : List Int), c * l.foldr (· + ·) 0 = (l.map (fun x => c * x)).foldr (· + ·) 0 := by
          intro c l; induction l with
          | nil => simp
          | cons x r ihr => simp [Int.mul_add, ihr]
        rw [hmul, List.map_map]
        congr 1
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply, f, hfi, Option.bind]
        cases X.face j t with
        | none => simp
        | some u =>
          by_cases heq : (⟨m - 1, u⟩ : SSimp X) = y <;> simp [heq]
    rw [hlhs]
    -- Now prove the antisymmetric double sum over Fin (m + 2) × Fin (m + 1) is 0!
    -- For i ≤ j (as Fin (m + 1)), f ⟨j.val + 1, _⟩ i + f ⟨i.val, _⟩ j = 0!
    have hanti : ∀ (a b : Fin (m + 1)), a.val ≤ b.val →
        f ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩ a + f ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ b = 0 := by
      intro a b hab
      dsimp only [f]
      have hff : Option.bind (X.face ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩ s) (X.face a) =
          Option.bind (X.face ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ s) (X.face b) :=
        X.face_face a b s hab
      rw [hff]
      cases Option.bind (X.face ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ s) (X.face b) with
      | none => rfl
      | some t =>
        by_cases heq : (⟨m - 1, t⟩ : SSimp X) = y
        · simp only [heq, ↓reduceIte]
          have hsign : signZ (Int.ofNat (b.val + 1)) = - signZ (Int.ofNat b.val) := by
            have : Int.ofNat (b.val + 1) = Int.ofNat b.val + 1 := rfl
            rw [this, signZ_add_one]
          rw [hsign, Int.neg_mul, Int.mul_comm (signZ (Int.ofNat b.val))]
          omega
        · simp [heq]
    -- General lemma: double sum of g : Fin (k + 1) → Fin k → Int with g (b+1) a + g a b = 0 for a ≤ b is 0!
    have hsum_zero : ∀ (k : Nat) (g : Fin (k + 1) → Fin k → Int),
        (∀ (a b : Fin k), a.val ≤ b.val →
          g ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩ a + g ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ b = 0) →
        ((List.finRange (k + 1)).map (fun i =>
          ((List.finRange k).map (fun j => g i j)).foldr (· + ·) 0)).foldr (· + ·) 0 = 0 := by
      intro k
      induction k with
      | zero => intro g _; rfl
      | succ k ih =>
        intro g hg
        -- Peel off last element `k + 1` of outer sum and last element `k` of inner sums
        have hfin : ∀ (r : Nat) (h : Fin (r + 1) → Int),
            ((List.finRange (r + 1)).map h).foldr (· + ·) 0 =
            ((List.finRange r).map (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).foldr (· + ·) 0 +
            h ⟨r, Nat.lt_succ_self r⟩ := by
          intro r h
          -- List.finRange (r + 1) = (List.finRange r).map Fin.castSucc ++ [Fin.last r]
          have hfr : List.finRange (r + 1) = (List.finRange r).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++ [⟨r, Nat.lt_succ_self r⟩] := by
            apply List.ext_getElem
            · simp
            · intro idx h1 h2
              by_cases hlt : idx < r
              · rw [List.getElem_append_left (by simp [hlt])]
                simp [hlt]
              · have heq : idx = r := by simp at h1; omega
                subst heq
                rw [List.getElem_append_right (by simp)]
                simp
          rw [hfr, List.map_append, List.map_map]
          have hfold_app : ∀ (a b : List Int), (a ++ b).foldr (· + ·) 0 = a.foldr (· + ·) 0 + b.foldr (· + ·) 0 := by
            intro a b; induction a with | nil => simp | cons x xs iha => simp [iha]; omega
          rw [hfold_app]
          simp [Function.comp_def]
        rw [hfin (k + 1)]
        have hinner_split : ∀ (l : List (Fin (k + 1))),
            (l.map (fun i => ((List.finRange (k + 1)).map (fun j => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)).foldr (· + ·) 0)).foldr (· + ·) 0 =
            (l.map (fun i => ((List.finRange k).map (fun j => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).foldr (· + ·) 0)).foldr (· + ·) 0 +
            (l.map (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨k, Nat.lt_succ_self k⟩)).foldr (· + ·) 0 := by
          intro l; induction l with
          | nil => rfl
          | cons i r ihr =>
            simp only [List.map_cons, List.foldr_cons]
            rw [hfin k (fun j => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ihr]
            omega
        rw [hinner_split (List.finRange (k + 1))]
        have hih := ih (fun i j => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
          (fun a b hab => hg ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ hab)
        rw [hih, Int.zero_add]
        -- Remaining: sum_{i : Fin (k+1)} (g i k + g (k+1) i) = 0!
        have hpair : ∀ (l : List (Fin (k + 1))),
            (l.map (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨k, Nat.lt_succ_self k⟩)).foldr (· + ·) 0 +
            (l.map (fun i => g ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ i)).foldr (· + ·) 0 = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons i r ihr =>
            simp only [List.map_cons, List.foldr_cons]
            have hgi := hg i ⟨k, Nat.lt_succ_self k⟩ (Nat.le_of_lt_succ i.isLt)
            dsimp only at hgi
            omega
        exact hpair (List.finRange (k + 1))
    exact hsum_zero (m + 1) f hanti

/-- Sigma-level face operator (zero `▸` casts!). -/
private def faceOpt (X : ReducedSSet) (i : Nat) (o : Option (SSimp X)) : Option (SSimp X) :=
  o.bind (fun s => if h : i < s.1 + 1 then (X.face ⟨i, h⟩ s.2).map (fun t => ⟨s.1 - 1, t⟩) else none)

/-- Sigma-level iterated last-face operator (drops the last face `k` times). -/
private def frontOpt (X : ReducedSSet) : Nat → Option (SSimp X) → Option (SSimp X)
  | 0, o => o
  | k + 1, o => frontOpt X k (o.bind (fun s => (X.face ⟨s.1, Nat.lt_succ_self s.1⟩ s.2).map (fun t => ⟨s.1 - 1, t⟩)))

/-- Sigma-level iterated 0-th face operator (drops the 0-th face `p` times). -/
private def backOpt (X : ReducedSSet) : Nat → Option (SSimp X) → Option (SSimp X)
  | 0, o => o
  | p + 1, o => backOpt X p (o.bind (fun s => (X.face ⟨0, Nat.zero_lt_succ s.1⟩ s.2).map (fun t => ⟨s.1 - 1, t⟩)))

private lemma faceOpt_none (X : ReducedSSet) (i : Nat) : faceOpt X i none = none := rfl
private lemma frontOpt_none (X : ReducedSSet) (k : Nat) : frontOpt X k none = none := by
  induction k with | zero => rfl | succ k ih => exact ih
private lemma backOpt_none (X : ReducedSSet) (p : Nat) : backOpt X p none = none := by
  induction p with | zero => rfl | succ p ih => exact ih

private lemma faceOpt_deg {X : ReducedSSet} {i : Nat} {s t : SSimp X}
    (h : faceOpt X i (some s) = some t) : t.1 = s.1 - 1 := by
  simp only [faceOpt, Option.bind] at h
  by_cases hi : i < s.1 + 1
  · simp only [hi, ↓reduceDIte] at h
    cases hf : X.face ⟨i, hi⟩ s.2 with
    | none => rw [hf] at h; cases h
    | some u => rw [hf] at h; cases h; rfl
  · simp only [hi, ↓reduceDIte] at h; cases h

private lemma frontOpt_eq_frontFace (X : ReducedSSet) (n k : Nat) (o : Option (X.Simplex (n + k))) :
    frontOpt X k (o.map (fun s => (⟨n + k, s⟩ : SSimp X))) =
    (frontFace X n k o).map (fun t => (⟨n, t⟩ : SSimp X)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [frontOpt, frontFace]
    rw [← ih]
    congr 1
    cases o with
    | none => rfl
    | some s =>
      simp only [Option.map, Option.bind]
      cases X.face ⟨n + k + 1, Nat.lt_succ_self (n + k + 1)⟩ s <;> rfl

private lemma sigma_cast {X : ReducedSSet} {a b : Nat} (h : a = b) (t : X.Simplex a) :
    (⟨b, h ▸ t⟩ : SSimp X) = ⟨a, t⟩ := by
  subst h; rfl

private lemma option_map_sigma_cast {X : ReducedSSet} {a b : Nat} (h : a = b) (o : Option (X.Simplex a)) :
    (h ▸ o).map (fun t => (⟨b, t⟩ : SSimp X)) = o.map (fun t => (⟨a, t⟩ : SSimp X)) := by
  subst h; rfl

private lemma backOpt_eq_backFace (X : ReducedSSet) (p q : Nat) (o : Option (X.Simplex (p + q))) :
    backOpt X p (o.map (fun s => (⟨p + q, s⟩ : SSimp X))) =
    (backFace X p q o).map (fun t => (⟨q, t⟩ : SSimp X)) := by
  induction p with
  | zero =>
    simp only [backOpt, backFace]
    exact (option_map_sigma_cast (Nat.zero_add q) o).symm
  | succ p ih =>
    simp only [backOpt, backFace]
    rw [← ih]
    congr 1
    cases o with
    | none => rfl
    | some s =>
      simp only [Option.map, Option.bind]
      cases X.face ⟨0, Nat.zero_lt_succ (p + 1 + q)⟩ s with
      | none => rfl
      | some t =>
        simp only [Option.map, Option.some.injEq]
        exact (sigma_cast (by omega : p + 1 + q - 1 = p + q) t).symm

private lemma frontOpt_add (X : ReducedSSet) (k₁ k₂ : Nat) (o : Option (SSimp X)) :
    frontOpt X k₁ (frontOpt X k₂ o) = frontOpt X (k₁ + k₂) o := by
  induction k₂ generalizing o with
  | zero => rfl
  | succ k₂ ih =>
    simp only [frontOpt]
    rw [ih]
    rfl

private lemma backOpt_add (X : ReducedSSet) (p₁ p₂ : Nat) (o : Option (SSimp X)) :
    backOpt X p₂ (backOpt X p₁ o) = backOpt X (p₁ + p₂) o := by
  induction p₁ generalizing o with
  | zero => simp [backOpt]
  | succ p₁ ih =>
    simp only [backOpt]
    rw [ih]
    have : p₁ + 1 + p₂ = (p₁ + p₂) + 1 := by omega
    rw [this]; rfl

private lemma option_bind_map {α β γ : Type} (o : Option α) (f : α → β) (g : β → Option γ) :
    (o.map f).bind g = o.bind (fun x => g (f x)) := by
  cases o <;> rfl

private lemma option_map_bind {α β γ : Type} (o : Option α) (f : α → Option β) (g : β → γ) :
    (o.bind f).map g = o.bind (fun x => (f x).map g) := by
  cases o <;> rfl

private lemma faceOpt_faceOpt (X : ReducedSSet) (i j : Nat) (hij : i ≤ j) (o : Option (SSimp X)) :
    faceOpt X i (faceOpt X (j + 1) o) = faceOpt X j (faceOpt X i o) := by
  cases o with
  | none => rfl
  | some s =>
    rcases s with ⟨n, s⟩
    have hn : 2 ≤ n := ssimp_deg_ge_two ⟨n, s⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    by_cases hj : j < m + 1
    · have hi : i < m + 1 := by omega
      have hff := X.face_face ⟨i, hi⟩ ⟨j, hj⟩ s hij
      simp only [faceOpt, Option.bind_some, Nat.succ_lt_succ hj, Nat.lt_succ_of_lt hi, ↓reduceDIte,
        option_bind_map, Nat.add_sub_cancel, hi, hj]
      rw [← option_map_bind, ← option_map_bind, hff]
    · have hj1 : ¬ j + 1 < m + 1 + 1 := by omega
      simp only [faceOpt, Option.bind_some, hj1, ↓reduceDIte]
      by_cases hi1 : i < m + 1 + 1
      · simp only [hi1, ↓reduceDIte, option_bind_map, Nat.add_sub_cancel, hj]
        cases X.face ⟨i, hi1⟩ s <;> rfl
      · simp only [hi1, ↓reduceDIte]; rfl

private lemma backOpt_frontOpt_step (X : ReducedSSet) (p : Nat) (o : Option (SSimp X)) :
    backOpt X p (frontOpt X 1 o) = frontOpt X 1 (backOpt X p o) := by
  induction p generalizing o with
  | zero => rfl
  | succ p ih =>
    simp only [backOpt]
    rw [← ih]
    congr 1
    cases o with
    | none => rfl
    | some s =>
      rcases s with ⟨n, s⟩
      have hn : 2 ≤ n := ssimp_deg_ge_two ⟨n, s⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hff := faceOpt_faceOpt X 0 m (Nat.zero_le m) (some ⟨m + 1, s⟩)
      simp only [faceOpt, frontOpt, Option.bind_some, Nat.zero_lt_succ, Nat.lt_succ_self, ↓reduceDIte,
        option_bind_map, Nat.add_sub_cancel] at hff ⊢
      exact hff

private lemma backOpt_frontOpt (X : ReducedSSet) (p r : Nat) (o : Option (SSimp X)) :
    backOpt X p (frontOpt X r o) = frontOpt X r (backOpt X p o) := by
  induction r generalizing o with
  | zero => rfl
  | succ r ih =>
    have h1 : frontOpt X (r + 1) o = frontOpt X r (frontOpt X 1 o) := rfl
    rw [h1, ih, backOpt_frontOpt_step]
    rfl

private lemma awCoprod_evalZ_opt (X : ReducedSSet) (s a b : SSimp X) :
    evalZ (awCoprod X s) (a, b) =
    if a.1 + b.1 = s.1 ∧ frontOpt X b.1 (some s) = some a ∧ backOpt X a.1 (some s) = some b
    then 1 else 0 := by
  rcases s with ⟨n, s⟩
  rcases a with ⟨p, a⟩
  rcases b with ⟨q, b⟩
  have hp2 : 2 ≤ p := ssimp_deg_ge_two ⟨p, a⟩
  have hq2 : 2 ≤ q := ssimp_deg_ge_two ⟨q, b⟩
  simp only [awCoprod, evalZ_flatMap]
  have hterm : ∀ k : Nat,
      evalZ (if hk : 2 ≤ k ∧ k + 2 ≤ n then
        match frontFace X k (n - k) (some ((Nat.add_sub_of_le (by omega : k ≤ n)).symm ▸ s)),
              backFace X k (n - k) (some ((Nat.add_sub_of_le (by omega : k ≤ n)).symm ▸ s)) with
        | some a', some b' => [(1, ((⟨k, a'⟩ : SSimp X), (⟨n - k, b'⟩ : SSimp X)))]
        | _, _ => []
      else []) (⟨p, a⟩, ⟨q, b⟩) =
      if k = p then
        if p + q = n ∧ frontOpt X q (some ⟨n, s⟩) = some ⟨p, a⟩ ∧ backOpt X p (some ⟨n, s⟩) = some ⟨q, b⟩
        then 1 else 0
      else 0 := by
    intro k
    by_cases hkp : k = p
    · rcases hkp.symm with rfl
      rw [if_pos rfl]
      by_cases hpq : p + q = n
      · subst hpq
        have hcond : 2 ≤ p ∧ p + 2 ≤ p + q := ⟨hp2, by omega⟩
        rw [dif_pos hcond]
        have hadd : p + (p + q - p) = p + q := Nat.add_sub_of_le (by omega)
        have hf := frontOpt_eq_frontFace X p (p + q - p) (some (hadd.symm ▸ s))
        have hb := backOpt_eq_backFace X p (p + q - p) (some (hadd.symm ▸ s))
        have hcast_s : ((some (hadd.symm ▸ s)).map (fun t => (⟨p + (p + q - p), t⟩ : SSimp X))) = some ⟨p + q, s⟩ := by
          simp only [Option.map, Option.some.injEq]
          exact sigma_cast hadd.symm s
        rw [hcast_s] at hf hb
        have hsub : p + q - p = q := Nat.add_sub_cancel_left p q
        have hf' : frontOpt X q (some ⟨p + q, s⟩) =
            (frontFace X p (p + q - p) (some (hadd.symm ▸ s))).map (fun t => (⟨p, t⟩ : SSimp X)) :=
          (congrArg (fun k => frontOpt X k (some ⟨p + q, s⟩)) hsub.symm).trans hf
        rw [hf', hb]
        cases frontFace X p (p + q - p) (some (hadd.symm ▸ s)) with
        | none => simp [evalZ]
        | some a' =>
          cases backFace X p (p + q - p) (some (hadd.symm ▸ s)) with
          | none => simp [evalZ]
          | some b' =>
            dsimp only [evalZ, Option.map]
            by_cases ha : (⟨p, a'⟩ : SSimp X) = ⟨p, a⟩ <;> by_cases hbb : (⟨p + q - p, b'⟩ : SSimp X) = ⟨q, b⟩ <;> simp [ha, hbb]
      · simp only [hpq, false_and, ↓reduceIte]
        by_cases hcond : 2 ≤ p ∧ p + 2 ≤ n
        · rw [dif_pos hcond]
          cases frontFace X p (n - p) (some ((Nat.add_sub_of_le (by omega : p ≤ n)).symm ▸ s)) with
          | none => rfl
          | some a' =>
            cases backFace X p (n - p) (some ((Nat.add_sub_of_le (by omega : p ≤ n)).symm ▸ s)) with
            | none => rfl
            | some b' =>
              dsimp only [evalZ]
              have hne : (⟨p, a'⟩, ⟨n - p, b'⟩) ≠ ((⟨p, a⟩, ⟨q, b⟩) : SSimp X × SSimp X) :=
                fun h => hpq (by have := congrArg (fun x => x.2.1) h; dsimp only at this; omega)
              rw [if_neg hne]; rfl
        · rw [dif_neg hcond]; rfl
    · rw [if_neg hkp]
      by_cases hcond : 2 ≤ k ∧ k + 2 ≤ n
      · rw [dif_pos hcond]
        cases frontFace X k (n - k) (some ((Nat.add_sub_of_le (by omega : k ≤ n)).symm ▸ s)) with
        | none => rfl
        | some a' =>
          cases backFace X k (n - k) (some ((Nat.add_sub_of_le (by omega : k ≤ n)).symm ▸ s)) with
          | none => rfl
          | some b' =>
            dsimp only [evalZ]
            have hne : (⟨k, a'⟩, ⟨n - k, b'⟩) ≠ ((⟨p, a⟩, ⟨q, b⟩) : SSimp X × SSimp X) :=
              fun h => hkp (congrArg (fun x => x.1.1) h)
            rw [if_neg hne]; rfl
      · rw [dif_neg hcond]; rfl
  have hmap : ((List.range (n + 1)).map (fun k =>
      evalZ (if hk : 2 ≤ k ∧ k + 2 ≤ n then
        match frontFace X k (n - k) (some ((Nat.add_sub_of_le (by omega : k ≤ n)).symm ▸ s)),
              backFace X k (n - k) (some ((Nat.add_sub_of_le (by omega : k ≤ n)).symm ▸ s)) with
        | some a', some b' => [(1, ((⟨k, a'⟩ : SSimp X), (⟨n - k, b'⟩ : SSimp X)))]
        | _, _ => []
      else []) (⟨p, a⟩, ⟨q, b⟩))).foldr (· + ·) 0 =
      ((List.range (n + 1)).map (fun k =>
        if k = p then
          if p + q = n ∧ frontOpt X q (some ⟨n, s⟩) = some ⟨p, a⟩ ∧ backOpt X p (some ⟨n, s⟩) = some ⟨q, b⟩
          then 1 else 0
        else 0)).foldr (· + ·) 0 := by
    congr 1; apply List.map_congr_left; intro k _; exact hterm k
  apply Eq.trans hmap
  have hrange : ∀ (m : Nat) (v : Int),
      ((List.range m).map (fun k => if k = p then v else 0)).foldr (· + ·) 0 =
      if p < m then v else 0 := by
    intro m v; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append]
      have hfold_app : ∀ (l₁ l₂ : List Int), (l₁ ++ l₂).foldr (· + ·) 0 = l₁.foldr (· + ·) 0 + l₂.foldr (· + ·) 0 := by
        intro l₁ l₂; induction l₁ with | nil => simp | cons x xs iha => simp [iha]; omega
      rw [hfold_app, ih]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Int.add_zero]
      by_cases h1 : p < m
      · have h2 : m ≠ p := by omega
        have h3 : p < m + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : m = p
        · subst h2; simp [h1, Nat.lt_succ_self]
        · have h3 : ¬ p < m + 1 := by omega
          simp [h1, h2, h3]
  rw [hrange]
  by_cases hpq : p + q = n
  · have hlt : p < n + 1 := by omega
    simp [hlt, hpq]
  · simp [hpq]

private lemma awCoprod_coassoc (X : ReducedSSet) :
    LinEq (linComp assocProd (linComp (tensorLeft (awCoprod X)) (awCoprod X)))
          (linComp (tensorRightEven (awCoprod X)) (awCoprod X)) := by
  intro s xyz
  rcases xyz with ⟨a, ⟨b, c⟩⟩
  simp only [linComp]
  have hassoc : ∀ (l : List (Int × ((SSimp X × SSimp X) × SSimp X))),
      evalZ (l.flatMap (fun p => scaleZ p.1 (assocProd p.2))) (a, (b, c)) =
      evalZ l ((a, b), c) := by
    intro l; induction l with
    | nil => rfl
    | cons p r ihr =>
      rcases p with ⟨k, ⟨⟨a', b'⟩, c'⟩⟩
      simp only [List.flatMap_cons, evalZ_append, evalZ_scaleZ, assocProd, evalZ, Int.add_zero, ihr]
      congr 1
      by_cases h : a' = a ∧ b' = b ∧ c' = c
      · rcases h with ⟨rfl, rfl, rfl⟩
        rw [if_pos rfl, if_pos rfl, Int.mul_one]
      · have hn1 : (a', (b', c')) ≠ (a, (b, c)) := fun heq => h ⟨by cases heq; rfl, by cases heq; rfl, by cases heq; rfl⟩
        have hn2 : ((a', b'), c') ≠ ((a, b), c) := fun heq => h ⟨by cases heq; rfl, by cases heq; rfl, by cases heq; rfl⟩
        rw [if_neg hn1, if_neg hn2, Int.mul_zero]
  rw [hassoc, evalZ_tensorLeft, evalZ_tensorRightEven]
  -- Helper: evaluate a weighted sum over awCoprod X s using awCoprod_evalZ_opt!
  -- Actually, even simpler: both LHS and RHS equal
  --   if a.1 + b.1 + c.1 = s.1 ∧ frontOpt X (b.1 + c.1) (some s) = some a ∧
  --      backOpt X a.1 (frontOpt X c.1 (some s)) = some b ∧ backOpt X (a.1 + b.1) (some s) = some c
  --   then 1 else 0!
  have hsum_aw : ∀ (f : SSimp X → SSimp X → Int),
      ((awCoprod X s).map (fun p => p.1 * f p.2.1 p.2.2)).foldr (· + ·) 0 =
      ((List.range (s.1 + 1)).map (fun k =>
        if 2 ≤ k ∧ k + 2 ≤ s.1 then
          match frontOpt X (s.1 - k) (some s), backOpt X k (some s) with
          | some x, some y => f x y
          | _, _ => 0
        else 0)).foldr (· + ·) 0 := by
    intro f
    rcases s with ⟨n, s⟩
    rw [awCoprod, List.map_flatMap]
    have hfm : ∀ (l : List Nat),
        (l.flatMap (fun k => (if hk : 2 ≤ k ∧ k + 2 ≤ n then
          match frontFace X k (n - k) (some ((Nat.add_sub_of_le (by omega : k ≤ n)).symm ▸ s)),
                backFace X k (n - k) (some ((Nat.add_sub_of_le (by omega : k ≤ n)).symm ▸ s)) with
          | some a', some b' => [((1 : Int), ((⟨k, a'⟩ : SSimp X), (⟨n - k, b'⟩ : SSimp X)))]
          | _, _ => []
        else []).map (fun p => p.1 * f p.2.1 p.2.2))).foldr (· + ·) 0 =
        (l.map (fun k =>
          if 2 ≤ k ∧ k + 2 ≤ n then
            match frontOpt X (n - k) (some ⟨n, s⟩), backOpt X k (some ⟨n, s⟩) with
            | some x, some y => f x y
            | _, _ => 0
          else 0)).foldr (· + ·) 0 := by
      intro l; induction l with
      | nil => rfl
      | cons k r ihr =>
        simp only [List.flatMap_cons, List.map_cons, List.foldr_cons]
        have hfold_app : ∀ (l₁ l₂ : List Int), (l₁ ++ l₂).foldr (· + ·) 0 = l₁.foldr (· + ·) 0 + l₂.foldr (· + ·) 0 := by
          intro l₁ l₂; induction l₁ with | nil => simp | cons x xs iha => simp [iha]; omega
        rw [hfold_app, ihr]
        congr 1
        by_cases hk : 2 ≤ k ∧ k + 2 ≤ n
        · rw [dif_pos hk, if_pos hk]
          have hadd : k + (n - k) = n := Nat.add_sub_of_le (by omega)
          have hf := frontOpt_eq_frontFace X k (n - k) (some (hadd.symm ▸ s))
          have hb := backOpt_eq_backFace X k (n - k) (some (hadd.symm ▸ s))
          have hcast_s : ((some (hadd.symm ▸ s)).map (fun t => (⟨k + (n - k), t⟩ : SSimp X))) = some ⟨n, s⟩ := by
            simp only [Option.map, Option.some.injEq]
            exact sigma_cast hadd.symm s
          rw [hcast_s] at hf hb
          rw [hf, hb]
          cases frontFace X k (n - k) (some (hadd.symm ▸ s)) with
          | none => rfl
          | some a' =>
            cases backFace X k (n - k) (some (hadd.symm ▸ s)) with
            | none => rfl
            | some b' => simp
        · rw [dif_neg hk, if_neg hk]; rfl
    exact hfm (List.range (n + 1))
  -- Rewrite LHS and RHS using hsum_aw and awCoprod_evalZ_opt
  have hL_eq : ((awCoprod X s).map (fun p => if p.2.2 = c then p.1 * evalZ (awCoprod X p.2.1) (a, b) else 0)).foldr (· + ·) 0 =
      ((awCoprod X s).map (fun p => p.1 * (if p.2.2 = c then evalZ (awCoprod X p.2.1) (a, b) else 0))).foldr (· + ·) 0 := by
    congr 1; apply List.map_congr_left; intro p _; by_cases h : p.2.2 = c <;> simp [h]
  have hR_eq : ((awCoprod X s).map (fun p => if p.2.1 = a then p.1 * evalZ (awCoprod X p.2.2) (b, c) else 0)).foldr (· + ·) 0 =
      ((awCoprod X s).map (fun p => p.1 * (if p.2.1 = a then evalZ (awCoprod X p.2.2) (b, c) else 0))).foldr (· + ·) 0 := by
    congr 1; apply List.map_congr_left; intro p _; by_cases h : p.2.1 = a <;> simp [h]
  rw [hL_eq, hR_eq, hsum_aw (fun x y => if y = c then evalZ (awCoprod X x) (a, b) else 0),
      hsum_aw (fun x y => if x = a then evalZ (awCoprod X y) (b, c) else 0)]
  -- LHS only non-zero at k = a.1 + b.1; RHS only non-zero at k = a.1!
  have hrange : ∀ (m idx : Nat) (v : Int),
      ((List.range m).map (fun k => if k = idx then v else 0)).foldr (· + ·) 0 =
      if idx < m then v else 0 := by
    intro m idx v; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append]
      have hfold_app : ∀ (l₁ l₂ : List Int), (l₁ ++ l₂).foldr (· + ·) 0 = l₁.foldr (· + ·) 0 + l₂.foldr (· + ·) 0 := by
        intro l₁ l₂; induction l₁ with | nil => simp | cons x xs iha => simp [iha]; omega
      rw [hfold_app, ih]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Int.add_zero]
      by_cases h1 : idx < m
      · have h2 : m ≠ idx := by omega
        have h3 : idx < m + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : m = idx
        · subst h2; simp [h1, Nat.lt_succ_self]
        · have h3 : ¬ idx < m + 1 := by omega
          simp [h1, h2, h3]
  have ha2 : 2 ≤ a.1 := ssimp_deg_ge_two a
  have hb2 : 2 ≤ b.1 := ssimp_deg_ge_two b
  have hc2 : 2 ≤ c.1 := ssimp_deg_ge_two c
  have hfront_deg : ∀ (k : Nat) (x : SSimp X), frontOpt X (s.1 - k) (some s) = some x → k ≤ s.1 → x.1 = k := by
    intro k x hx hk
    have hadd : k + (s.1 - k) = s.1 := Nat.add_sub_of_le hk
    have hf := frontOpt_eq_frontFace X k (s.1 - k) (some (hadd.symm ▸ s.2))
    have hcast : ((some (hadd.symm ▸ s.2)).map (fun t => (⟨k + (s.1 - k), t⟩ : SSimp X))) = some s := by
      rcases s with ⟨n, s⟩; simp only [Option.map, Option.some.injEq]; exact sigma_cast hadd.symm s
    rw [hcast] at hf
    rw [hf] at hx
    cases hff : frontFace X k (s.1 - k) (some (hadd.symm ▸ s.2)) with
    | none => rw [hff] at hx; cases hx
    | some t => rw [hff] at hx; cases hx; rfl
  have hback_deg : ∀ (k : Nat) (y : SSimp X), backOpt X k (some s) = some y → k ≤ s.1 → y.1 = s.1 - k := by
    intro k y hy hk
    have hadd : k + (s.1 - k) = s.1 := Nat.add_sub_of_le hk
    have hb := backOpt_eq_backFace X k (s.1 - k) (some (hadd.symm ▸ s.2))
    have hcast : ((some (hadd.symm ▸ s.2)).map (fun t => (⟨k + (s.1 - k), t⟩ : SSimp X))) = some s := by
      rcases s with ⟨n, s⟩; simp only [Option.map, Option.some.injEq]; exact sigma_cast hadd.symm s
    rw [hcast] at hb
    rw [hb] at hy
    cases hbb : backFace X k (s.1 - k) (some (hadd.symm ▸ s.2)) with
    | none => rw [hbb] at hy; cases hy
    | some t => rw [hbb] at hy; cases hy; rfl
  -- Collapse LHS to a single term at k = a.1 + b.1
  have hLHS : ((List.range (s.1 + 1)).map (fun k =>
      if 2 ≤ k ∧ k + 2 ≤ s.1 then
        match frontOpt X (s.1 - k) (some s), backOpt X k (some s) with
        | some x, some y => if y = c then evalZ (awCoprod X x) (a, b) else 0
        | _, _ => 0
      else 0)).foldr (· + ·) 0 =
      if a.1 + b.1 + c.1 = s.1 ∧
         frontOpt X (b.1 + c.1) (some s) = some a ∧
         backOpt X a.1 (frontOpt X c.1 (some s)) = some b ∧
         backOpt X (a.1 + b.1) (some s) = some c
      then 1 else 0 := by
    have hcongr : ∀ k ∈ List.range (s.1 + 1),
        (if 2 ≤ k ∧ k + 2 ≤ s.1 then
          match frontOpt X (s.1 - k) (some s), backOpt X k (some s) with
          | some x, some y => if y = c then evalZ (awCoprod X x) (a, b) else 0
          | _, _ => 0
        else 0) =
        if k = a.1 + b.1 then
          if a.1 + b.1 + c.1 = s.1 ∧
             frontOpt X (b.1 + c.1) (some s) = some a ∧
             backOpt X a.1 (frontOpt X c.1 (some s)) = some b ∧
             backOpt X (a.1 + b.1) (some s) = some c
          then 1 else 0
        else 0 := by
      intro k _
      by_cases hk : k = a.1 + b.1
      · subst hk
        rw [if_pos rfl]
        by_cases hsum : a.1 + b.1 + c.1 = s.1
        · have hcond : 2 ≤ a.1 + b.1 ∧ a.1 + b.1 + 2 ≤ s.1 := ⟨by omega, by omega⟩
          rw [if_pos hcond]
          have hsub : s.1 - (a.1 + b.1) = c.1 := by omega
          rw [hsub]
          cases hf : frontOpt X c.1 (some s) with
          | none =>
            have hfn : frontOpt X (b.1 + c.1) (some s) = none := by
              rw [← frontOpt_add, hf, frontOpt_none]
            simp [hfn]
          | some x =>
            cases hb : backOpt X (a.1 + b.1) (some s) with
            | none => simp
            | some y =>
              by_cases hyc : y = c
              · rcases hyc with rfl
                dsimp only
                rw [if_pos rfl, awCoprod_evalZ_opt]
                have hx1 : x.1 = a.1 + b.1 := hfront_deg (a.1 + b.1) x (by rw [hsub]; exact hf) (by omega)
                have hfa : frontOpt X (b.1 + y.1) (some s) = frontOpt X b.1 (some x) := by
                  rw [← frontOpt_add, hf]
                rw [hfa, hx1]
                simp [hsum]
              · simp [hyc]
        · simp only [hsum, false_and, ↓reduceIte]
          by_cases hcond : 2 ≤ a.1 + b.1 ∧ a.1 + b.1 + 2 ≤ s.1
          · rw [if_pos hcond]
            cases frontOpt X (s.1 - (a.1 + b.1)) (some s) with
            | none => rfl
            | some x =>
              cases hb : backOpt X (a.1 + b.1) (some s) with
              | none => rfl
              | some y =>
                have hy1 : y.1 = s.1 - (a.1 + b.1) := hback_deg (a.1 + b.1) y hb (by omega)
                have hne : y ≠ c := fun h => hsum (by rw [← h, hy1]; omega)
                simp [hne]
          · rw [if_neg hcond]
      · rw [if_neg hk]
        by_cases hcond : 2 ≤ k ∧ k + 2 ≤ s.1
        · rw [if_pos hcond]
          cases hf : frontOpt X (s.1 - k) (some s) with
          | none => rfl
          | some x =>
            cases backOpt X k (some s) with
            | none => rfl
            | some y =>
              have hx1 : x.1 = k := hfront_deg k x hf (by omega)
              dsimp only
              by_cases hyc : y = c
              · rw [if_pos hyc, awCoprod_evalZ_opt, hx1]
                have hne : a.1 + b.1 ≠ k := Ne.symm hk
                simp [hne]
              · rw [if_neg hyc]
        · rw [if_neg hcond]
    rw [List.map_congr_left hcongr, hrange]
    by_cases hsum : a.1 + b.1 + c.1 = s.1
    · have hlt : a.1 + b.1 < s.1 + 1 := by omega
      simp [hlt, hsum]
    · simp [hsum]
  -- Collapse RHS to a single term at k = a.1
  have hRHS : ((List.range (s.1 + 1)).map (fun k =>
      if 2 ≤ k ∧ k + 2 ≤ s.1 then
        match frontOpt X (s.1 - k) (some s), backOpt X k (some s) with
        | some x, some y => if x = a then evalZ (awCoprod X y) (b, c) else 0
        | _, _ => 0
      else 0)).foldr (· + ·) 0 =
      if a.1 + b.1 + c.1 = s.1 ∧
         frontOpt X (b.1 + c.1) (some s) = some a ∧
         backOpt X a.1 (frontOpt X c.1 (some s)) = some b ∧
         backOpt X (a.1 + b.1) (some s) = some c
      then 1 else 0 := by
    have hcongr : ∀ k ∈ List.range (s.1 + 1),
        (if 2 ≤ k ∧ k + 2 ≤ s.1 then
          match frontOpt X (s.1 - k) (some s), backOpt X k (some s) with
          | some x, some y => if x = a then evalZ (awCoprod X y) (b, c) else 0
          | _, _ => 0
        else 0) =
        if k = a.1 then
          if a.1 + b.1 + c.1 = s.1 ∧
             frontOpt X (b.1 + c.1) (some s) = some a ∧
             backOpt X a.1 (frontOpt X c.1 (some s)) = some b ∧
             backOpt X (a.1 + b.1) (some s) = some c
          then 1 else 0
        else 0 := by
      intro k _
      by_cases hk : k = a.1
      · subst hk
        rw [if_pos rfl]
        by_cases hsum : a.1 + b.1 + c.1 = s.1
        · have hcond : 2 ≤ a.1 ∧ a.1 + 2 ≤ s.1 := ⟨ha2, by omega⟩
          rw [if_pos hcond]
          have hsub : s.1 - a.1 = b.1 + c.1 := by omega
          rw [hsub]
          cases hf : frontOpt X (b.1 + c.1) (some s) with
          | none => simp
          | some x =>
            cases hb : backOpt X a.1 (some s) with
            | none =>
              have hbn : backOpt X (a.1 + b.1) (some s) = none := by
                rw [← backOpt_add, hb, backOpt_none]
              simp [hbn]
            | some y =>
              by_cases hxa : x = a
              · subst hxa
                dsimp only
                rw [if_pos rfl, awCoprod_evalZ_opt]
                have hy1 : y.1 = b.1 + c.1 := by
                  have := hback_deg x.1 y hb (by omega); omega
                have hbc : backOpt X (x.1 + b.1) (some s) = backOpt X b.1 (some y) := by
                  rw [← backOpt_add, hb]
                have hmid : backOpt X x.1 (frontOpt X c.1 (some s)) = frontOpt X c.1 (some y) := by
                  rw [backOpt_frontOpt, hb]
                rw [hbc, hmid, hy1]
                simp [hsum]
              · simp [hxa]
        · simp only [hsum, false_and, ↓reduceIte]
          by_cases hcond : 2 ≤ a.1 ∧ a.1 + 2 ≤ s.1
          · rw [if_pos hcond]
            cases frontOpt X (s.1 - a.1) (some s) with
            | none => rfl
            | some x =>
              cases hb : backOpt X a.1 (some s) with
              | none => rfl
              | some y =>
                have hy1 : y.1 = s.1 - a.1 := hback_deg a.1 y hb (by omega)
                dsimp only
                by_cases hxa : x = a
                · rw [if_pos hxa, awCoprod_evalZ_opt, hy1]
                  have hne : b.1 + c.1 ≠ s.1 - a.1 := by omega
                  simp [hne]
                · rw [if_neg hxa]
          · rw [if_neg hcond]
      · rw [if_neg hk]
        by_cases hcond : 2 ≤ k ∧ k + 2 ≤ s.1
        · rw [if_pos hcond]
          cases hf : frontOpt X (s.1 - k) (some s) with
          | none => rfl
          | some x =>
            cases backOpt X k (some s) with
            | none => rfl
            | some y =>
              have hx1 : x.1 = k := hfront_deg k x hf (by omega)
              have hne : x ≠ a := fun h => hk (by rw [← hx1, h])
              simp [hne]
        · rw [if_neg hcond]
    rw [List.map_congr_left hcongr, hrange]
    by_cases hsum : a.1 + b.1 + c.1 = s.1
    · have hlt : a.1 < s.1 + 1 := by omega
      simp [hlt, hsum]
    · simp [hsum]
  rw [hLHS, hRHS]

private lemma frontOpt_deg {X : ReducedSSet} (k : Nat) (s x : SSimp X)
    (h : frontOpt X k (some s) = some x) (hk : k ≤ s.1) : x.1 = s.1 - k := by
  induction k generalizing s with
  | zero => simp only [frontOpt, Option.some.injEq] at h; rw [← h]; omega
  | succ k ih =>
    simp only [frontOpt, Option.bind] at h
    cases hf : X.face ⟨s.1, Nat.lt_succ_self s.1⟩ s.2 with
    | none => rw [hf] at h; simp only [Option.map, frontOpt_none] at h; cases h
    | some t =>
      rw [hf] at h
      simp only [Option.map] at h
      have h1 := ih ⟨s.1 - 1, t⟩ h (show k ≤ s.1 - 1 by omega)
      dsimp only at h1; omega

private lemma backOpt_deg {X : ReducedSSet} (p : Nat) (s y : SSimp X)
    (h : backOpt X p (some s) = some y) (hp : p ≤ s.1) : y.1 = s.1 - p := by
  induction p generalizing s with
  | zero => simp only [backOpt, Option.some.injEq] at h; rw [← h]; omega
  | succ p ih =>
    simp only [backOpt, Option.bind] at h
    cases hf : X.face ⟨0, Nat.zero_lt_succ s.1⟩ s.2 with
    | none => rw [hf] at h; simp only [Option.map, backOpt_none] at h; cases h
    | some t =>
      rw [hf] at h
      simp only [Option.map] at h
      have h1 := ih ⟨s.1 - 1, t⟩ h (show p ≤ s.1 - 1 by omega)
      dsimp only at h1; omega

private lemma frontOpt_one_eq_faceOpt (X : ReducedSSet) (s : SSimp X) :
    frontOpt X 1 (some s) = faceOpt X s.1 (some s) := by
  simp only [frontOpt, faceOpt, Option.bind_some, Nat.lt_succ_self, ↓reduceDIte]

private lemma backOpt_one_eq_faceOpt (X : ReducedSSet) (s : SSimp X) :
    backOpt X 1 (some s) = faceOpt X 0 (some s) := by
  simp only [backOpt, faceOpt, Option.bind_some, Nat.zero_lt_succ, ↓reduceDIte]

private lemma frontOpt_faceOpt_le (X : ReducedSSet) (k i : Nat) (s : SSimp X)
    (h : i + k < s.1) :
    frontOpt X k (faceOpt X i (some s)) = faceOpt X i (frontOpt X k (some s)) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have hstep : frontOpt X 1 (faceOpt X i (some s)) = faceOpt X i (frontOpt X 1 (some s)) := by
      have hi1 : i < s.1 := by omega
      obtain ⟨m, hm⟩ : ∃ m, s.1 = m + 1 := ⟨s.1 - 1, by omega⟩
      have hff := faceOpt_faceOpt X i m (by omega) (some s)
      have h1 : frontOpt X 1 (faceOpt X i (some s)) = faceOpt X m (faceOpt X i (some s)) := by
        cases hfi : faceOpt X i (some s) with
        | none => rfl
        | some t =>
          have ht := faceOpt_deg hfi
          rw [frontOpt_one_eq_faceOpt, ht, hm, Nat.add_sub_cancel]
      have h2 : frontOpt X 1 (some s) = faceOpt X (m + 1) (some s) := by
        rw [frontOpt_one_eq_faceOpt, hm]
      rw [h1, h2]
      exact hff.symm
    have hfront_succ : ∀ o, frontOpt X (k + 1) o = frontOpt X k (frontOpt X 1 o) := fun _ => rfl
    rw [hfront_succ, hfront_succ, hstep]
    cases hf1 : frontOpt X 1 (some s) with
    | none => simp [frontOpt_none, faceOpt_none]
    | some t =>
      have ht := frontOpt_deg 1 s t hf1 (by omega)
      exact ih t (by omega)

private lemma frontOpt_faceOpt_ge (X : ReducedSSet) (k i : Nat) (s : SSimp X)
    (h1 : s.1 - k ≤ i) (h2 : i ≤ s.1) (hk : k < s.1) :
    frontOpt X k (faceOpt X i (some s)) = frontOpt X (k + 1) (some s) := by
  induction k generalizing s i with
  | zero =>
    have hi : i = s.1 := by omega
    subst hi
    exact (frontOpt_one_eq_faceOpt X s).symm
  | succ k ih =>
    by_cases his : i = s.1
    · subst his
      rw [← frontOpt_one_eq_faceOpt]
      rfl
    · have hi1 : i < s.1 := by omega
      obtain ⟨m, hm⟩ : ∃ m, s.1 = m + 1 := ⟨s.1 - 1, by omega⟩
      have hstep : frontOpt X 1 (faceOpt X i (some s)) = faceOpt X i (frontOpt X 1 (some s)) := by
        have hff := faceOpt_faceOpt X i m (by omega) (some s)
        have ha : frontOpt X 1 (faceOpt X i (some s)) = faceOpt X m (faceOpt X i (some s)) := by
          cases hfi : faceOpt X i (some s) with
          | none => rfl
          | some t =>
            have ht := faceOpt_deg hfi
            rw [frontOpt_one_eq_faceOpt, ht, hm, Nat.add_sub_cancel]
        have hb : frontOpt X 1 (some s) = faceOpt X (m + 1) (some s) := by
          rw [frontOpt_one_eq_faceOpt, hm]
        rw [ha, hb]
        exact hff.symm
      have hfront_succ : ∀ o, frontOpt X (k + 1) o = frontOpt X k (frontOpt X 1 o) := fun _ => rfl
      have hfront_succ2 : ∀ o, frontOpt X (k + 1 + 1) o = frontOpt X (k + 1) (frontOpt X 1 o) := fun _ => rfl
      rw [hfront_succ, hfront_succ2, hstep]
      cases hf1 : frontOpt X 1 (some s) with
      | none => simp [frontOpt_none, faceOpt_none]
      | some t =>
        have ht := frontOpt_deg 1 s t hf1 (by omega)
        exact ih i t (by omega) (by omega) (by omega)

private lemma backOpt_faceOpt_le (X : ReducedSSet) (p i : Nat) (o : Option (SSimp X))
    (h : i ≤ p) :
    backOpt X p (faceOpt X i o) = backOpt X (p + 1) o := by
  induction p generalizing i o with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    cases o with
    | none => rfl
    | some s => exact (backOpt_one_eq_faceOpt X s).symm
  | succ p ih =>
    by_cases hi0 : i = 0
    · subst hi0
      cases o with
      | none => rfl
      | some s =>
        rw [← backOpt_one_eq_faceOpt]
        rfl
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hstep : backOpt X 1 (faceOpt X (i' + 1) o) = faceOpt X i' (backOpt X 1 o) := by
        cases o with
        | none => rfl
        | some s =>
          have hff := faceOpt_faceOpt X 0 i' (Nat.zero_le i') (some s)
          rw [backOpt_one_eq_faceOpt]
          cases hfi : faceOpt X (i' + 1) (some s) with
          | none => rw [hfi] at hff; exact hff
          | some t => rw [backOpt_one_eq_faceOpt, ← hfi]; exact hff
      have hback_succ : ∀ x, backOpt X (p + 1) x = backOpt X p (backOpt X 1 x) := fun _ => rfl
      have hback_succ2 : ∀ x, backOpt X (p + 1 + 1) x = backOpt X (p + 1) (backOpt X 1 x) := fun _ => rfl
      rw [hback_succ, hback_succ2, hstep]
      exact ih i' (backOpt X 1 o) (by omega)

private lemma backOpt_faceOpt_ge (X : ReducedSSet) (p i : Nat) (o : Option (SSimp X))
    (h : p ≤ i) :
    backOpt X p (faceOpt X i o) = faceOpt X (i - p) (backOpt X p o) := by
  induction p generalizing i o with
  | zero => simp [backOpt]
  | succ p ih =>
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hstep : backOpt X 1 (faceOpt X (i' + 1) o) = faceOpt X i' (backOpt X 1 o) := by
      cases o with
      | none => rfl
      | some s =>
        have hff := faceOpt_faceOpt X 0 i' (Nat.zero_le i') (some s)
        rw [backOpt_one_eq_faceOpt]
        cases hfi : faceOpt X (i' + 1) (some s) with
        | none => rw [hfi] at hff; exact hff
        | some t => rw [backOpt_one_eq_faceOpt, ← hfi]; exact hff
    have hback_succ : ∀ x, backOpt X (p + 1) x = backOpt X p (backOpt X 1 x) := fun _ => rfl
    rw [hback_succ, hback_succ, hstep]
    have hsub : i' + 1 - (p + 1) = i' - p := by omega
    rw [hsub]
    exact ih i' (backOpt X 1 o) (by omega)

private lemma evalZ_sBoundary_faceOpt {X : ReducedSSet} (s y : SSimp X) :
    evalZ (sBoundary X s) y =
    ((List.range (s.1 + 1)).map (fun i =>
      if faceOpt X i (some s) = some y then signZ (Int.ofNat i) else 0)).foldr (· + ·) 0 := by
  rw [evalZ_sBoundary]
  -- Convert List.finRange (s.1 + 1) to List.range (s.1 + 1)
  have haux : ∀ (m : Nat) (g : Nat → Int),
      ((List.finRange m).map (fun i => g i.val)).foldr (· + ·) 0 =
      ((List.range m).map g).foldr (· + ·) 0 := by
    intro m g
    have hfr : (List.finRange m).map Fin.val = List.range m := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2; simp
    rw [← hfr, List.map_map]; rfl
  rw [← haux (s.1 + 1)]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [faceOpt, Option.bind_some, i.isLt, ↓reduceDIte]
  cases X.face i s.2 with
  | none => simp [Option.map]
  | some t =>
    simp only [Option.map, Option.some.injEq]

private lemma awCoprod_leibniz (X : ReducedSSet) :
    LinEq (linComp (awCoprod X) (sBoundary X))
          (linAdd (linComp (tensorLeft (sBoundary X)) (awCoprod X))
                  (linComp (tensorRight ssimpDeg (sBoundary X)) (awCoprod X))) := by
  intro s ab
  rcases ab with ⟨a, b⟩
  simp only [linComp, linAdd, evalZ_append]
  rw [evalZ_tensorLeft, evalZ_tensorRight]
  have ha2 : 2 ≤ a.1 := ssimp_deg_ge_two a
  have hb2 : 2 ≤ b.1 := ssimp_deg_ge_two b
  -- Express LHS as sum over i ∈ range (s.1 + 1)
  have hLHS : evalZ ((sBoundary X s).flatMap (fun p => scaleZ p.1 (awCoprod X p.2))) (a, b) =
      ((List.range (s.1 + 1)).map (fun i =>
        match faceOpt X i (some s) with
        | none => 0
        | some t => signZ (Int.ofNat i) * evalZ (awCoprod X t) (a, b))).foldr (· + ·) 0 := by
    rw [sBoundary, List.flatMap_assoc, evalZ_flatMap]
    have haux : ∀ (m : Nat) (g : Nat → Int),
        ((List.finRange m).map (fun i => g i.val)).foldr (· + ·) 0 =
        ((List.range m).map g).foldr (· + ·) 0 := by
      intro m g
      have hfr : (List.finRange m).map Fin.val = List.range m := by
        apply List.ext_getElem; simp; intro idx h1 h2; simp
      rw [← hfr, List.map_map]; rfl
    rw [← haux (s.1 + 1)]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [faceOpt, Option.bind_some, i.isLt, ↓reduceDIte]
    cases X.face i s.2 with
    | none => rfl
    | some t =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, evalZ_scaleZ, Option.map]
  -- Helper: sum over awCoprod X s
  have hsum_aw : ∀ (f : SSimp X → SSimp X → Int),
      ((awCoprod X s).map (fun p => p.1 * f p.2.1 p.2.2)).foldr (· + ·) 0 =
      ((List.range (s.1 + 1)).map (fun k =>
        if 2 ≤ k ∧ k + 2 ≤ s.1 then
          match frontOpt X (s.1 - k) (some s), backOpt X k (some s) with
          | some x, some y => f x y
          | _, _ => 0
        else 0)).foldr (· + ·) 0 := by
    intro f
    rcases s with ⟨n, s⟩
    rw [awCoprod, List.map_flatMap]
    have hfm : ∀ (l : List Nat),
        (l.flatMap (fun k => (if hk : 2 ≤ k ∧ k + 2 ≤ n then
          match frontFace X k (n - k) (some ((Nat.add_sub_of_le (by omega : k ≤ n)).symm ▸ s)),
                backFace X k (n - k) (some ((Nat.add_sub_of_le (by omega : k ≤ n)).symm ▸ s)) with
          | some a', some b' => [((1 : Int), ((⟨k, a'⟩ : SSimp X), (⟨n - k, b'⟩ : SSimp X)))]
          | _, _ => []
        else []).map (fun p => p.1 * f p.2.1 p.2.2))).foldr (· + ·) 0 =
        (l.map (fun k =>
          if 2 ≤ k ∧ k + 2 ≤ n then
            match frontOpt X (n - k) (some ⟨n, s⟩), backOpt X k (some ⟨n, s⟩) with
            | some x, some y => f x y
            | _, _ => 0
          else 0)).foldr (· + ·) 0 := by
      intro l; induction l with
      | nil => rfl
      | cons k r ihr =>
        simp only [List.flatMap_cons, List.map_cons, List.foldr_cons]
        have hfold_app : ∀ (l₁ l₂ : List Int), (l₁ ++ l₂).foldr (· + ·) 0 = l₁.foldr (· + ·) 0 + l₂.foldr (· + ·) 0 := by
          intro l₁ l₂; induction l₁ with | nil => simp | cons x xs iha => simp [iha]; omega
        rw [hfold_app, ihr]
        congr 1
        by_cases hk : 2 ≤ k ∧ k + 2 ≤ n
        · rw [dif_pos hk, if_pos hk]
          have hadd : k + (n - k) = n := Nat.add_sub_of_le (by omega)
          have hf := frontOpt_eq_frontFace X k (n - k) (some (hadd.symm ▸ s))
          have hb := backOpt_eq_backFace X k (n - k) (some (hadd.symm ▸ s))
          have hcast_s : ((some (hadd.symm ▸ s)).map (fun t => (⟨k + (n - k), t⟩ : SSimp X))) = some ⟨n, s⟩ := by
            simp only [Option.map, Option.some.injEq]
            exact sigma_cast hadd.symm s
          rw [hcast_s] at hf hb
          rw [hf, hb]
          cases frontFace X k (n - k) (some (hadd.symm ▸ s)) with
          | none => rfl
          | some a' =>
            cases backFace X k (n - k) (some (hadd.symm ▸ s)) with
            | none => rfl
            | some b' => simp
        · rw [dif_neg hk, if_neg hk]; rfl
    exact hfm (List.range (n + 1))
  have hrange_single : ∀ (m idx : Nat) (v : Int),
      ((List.range m).map (fun k => if k = idx then v else 0)).foldr (· + ·) 0 =
      if idx < m then v else 0 := by
    intro m idx v; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append]
      have hfold_app : ∀ (l₁ l₂ : List Int), (l₁ ++ l₂).foldr (· + ·) 0 = l₁.foldr (· + ·) 0 + l₂.foldr (· + ·) 0 := by
        intro l₁ l₂; induction l₁ with | nil => simp | cons x xs iha => simp [iha]; omega
      rw [hfold_app, ih]
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Int.add_zero]
      by_cases h1 : idx < m
      · have h2 : m ≠ idx := by omega
        have h3 : idx < m + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : m = idx
        · subst h2; simp [h1, Nat.lt_succ_self]
        · have h3 : ¬ idx < m + 1 := by omega
          simp [h1, h2, h3]
  -- Check whether a.1 + b.1 + 1 = s.1
  by_cases hdeg : a.1 + b.1 + 1 = s.1
  · -- Main case: s.1 = a.1 + b.1 + 1
    -- Split LHS range (a.1 + b.1 + 2) into range (a.1 + 1) and (range (b.1 + 1)).map (· + (a.1 + 1))
    rw [hLHS]
    have hR1_eq : ((awCoprod X s).map (fun p => if p.2.2 = b then p.1 * evalZ (sBoundary X p.2.1) a else 0)).foldr (· + ·) 0 =
        ((awCoprod X s).map (fun p => p.1 * (if p.2.2 = b then evalZ (sBoundary X p.2.1) a else 0))).foldr (· + ·) 0 := by
      congr 1; apply List.map_congr_left; intro p _; by_cases h : p.2.2 = b <;> simp [h]
    have hR2_eq : ((awCoprod X s).map (fun p => if p.2.1 = a then p.1 * (signZ (ssimpDeg a) * evalZ (sBoundary X p.2.2) b) else 0)).foldr (· + ·) 0 =
        ((awCoprod X s).map (fun p => p.1 * (if p.2.1 = a then signZ (ssimpDeg a) * evalZ (sBoundary X p.2.2) b else 0))).foldr (· + ·) 0 := by
      congr 1; apply List.map_congr_left; intro p _; by_cases h : p.2.1 = a <;> simp [h]
    rw [hR1_eq, hR2_eq,
      hsum_aw (fun x y => if y = b then evalZ (sBoundary X x) a else 0),
      hsum_aw (fun x y => if x = a then signZ (ssimpDeg a) * evalZ (sBoundary X y) b else 0)]
    -- Collapse RHS1 to k = a.1 + 1, and RHS2 to k = a.1!
    have hRHS1 : ((List.range (s.1 + 1)).map (fun k =>
        if 2 ≤ k ∧ k + 2 ≤ s.1 then
          match frontOpt X (s.1 - k) (some s), backOpt X k (some s) with
          | some x, some y => if y = b then evalZ (sBoundary X x) a else 0
          | _, _ => 0
        else 0)).foldr (· + ·) 0 =
        ((List.range (a.1 + 1)).map (fun i =>
          if faceOpt X i (frontOpt X b.1 (some s)) = some a ∧ backOpt X (a.1 + 1) (some s) = some b
          then signZ (Int.ofNat i) else 0)).foldr (· + ·) 0 +
        (if frontOpt X (b.1 + 1) (some s) = some a ∧ backOpt X (a.1 + 1) (some s) = some b
         then - signZ (Int.ofNat a.1) else 0) := by
      have hcongr : ∀ k ∈ List.range (s.1 + 1),
          (if 2 ≤ k ∧ k + 2 ≤ s.1 then
            match frontOpt X (s.1 - k) (some s), backOpt X k (some s) with
            | some x, some y => if y = b then evalZ (sBoundary X x) a else 0
            | _, _ => 0
          else 0) =
          if k = a.1 + 1 then
            match frontOpt X b.1 (some s), backOpt X (a.1 + 1) (some s) with
            | some x, some y => if y = b then evalZ (sBoundary X x) a else 0
            | _, _ => 0
          else 0 := by
        intro k _
        by_cases hk : k = a.1 + 1
        · subst hk
          have hcond : 2 ≤ a.1 + 1 ∧ a.1 + 1 + 2 ≤ s.1 := ⟨by omega, by omega⟩
          have hsub : s.1 - (a.1 + 1) = b.1 := by omega
          rw [if_pos rfl, if_pos hcond, hsub]
        · rw [if_neg hk]
          by_cases hcond : 2 ≤ k ∧ k + 2 ≤ s.1
          · rw [if_pos hcond]
            cases frontOpt X (s.1 - k) (some s) with
            | none => rfl
            | some x =>
              cases hb : backOpt X k (some s) with
              | none => rfl
              | some y =>
                have hy1 := backOpt_deg k s y hb (by omega)
                have hne : y ≠ b := fun h => hk (by rw [← h, hy1] at hdeg; omega)
                simp [hne]
          · rw [if_neg hcond]
      rw [List.map_congr_left hcongr, hrange_single]
      have hlt : a.1 + 1 < s.1 + 1 := by omega
      rw [if_pos hlt]
      cases hf : frontOpt X b.1 (some s) with
      | none =>
        have hfn : frontOpt X (b.1 + 1) (some s) = none := by
          have : b.1 + 1 = 1 + b.1 := by omega
          rw [this, ← frontOpt_add, hf, frontOpt_none]
        have hz : ∀ (l : List Nat), (l.map (fun i => if faceOpt X i none = some a ∧ backOpt X (a.1 + 1) (some s) = some b then signZ (Int.ofNat i) else 0)).foldr (· + ·) 0 = 0 := by
          intro l; induction l with | nil => rfl | cons i r ihr => simp only [List.map_cons, List.foldr_cons, ihr]; rw [if_neg (by intro h; rw [faceOpt_none] at h; cases h.1)]; rfl
        rw [hz, hfn]; simp
      | some x =>
        have hx1 : x.1 = a.1 + 1 := by
          have := frontOpt_deg b.1 s x hf (by omega); omega
        cases hb : backOpt X (a.1 + 1) (some s) with
        | none =>
          have hz : ∀ (l : List Nat), (l.map (fun i => if faceOpt X i (some x) = some a ∧ (none : Option (SSimp X)) = some b then signZ (Int.ofNat i) else 0)).foldr (· + ·) 0 = 0 := by
            intro l; induction l with | nil => rfl | cons i r ihr => simp only [List.map_cons, List.foldr_cons, ihr]; rw [if_neg (by intro h; cases h.2)]; rfl
          rw [hz]; simp
        | some y =>
          by_cases hyb : y = b
          · rcases hyb with rfl
            dsimp only
            rw [if_pos rfl, evalZ_sBoundary_faceOpt, hx1, List.range_succ, List.map_append]
            have hfold_app : ∀ (l₁ l₂ : List Int), (l₁ ++ l₂).foldr (· + ·) 0 = l₁.foldr (· + ·) 0 + l₂.foldr (· + ·) 0 := by
              intro l₁ l₂; induction l₁ with | nil => simp | cons z zs iha => simp [iha]; omega
            rw [hfold_app]
            congr 1
            · congr 1; apply List.map_congr_left; intro i _; by_cases h : faceOpt X i (some x) = some a <;> simp [h]
            · simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Int.add_zero]
              have hlast : frontOpt X (y.1 + 1) (some s) = faceOpt X (a.1 + 1) (some x) := by
                have : y.1 + 1 = 1 + y.1 := by omega
                rw [this, ← frontOpt_add, hf, frontOpt_one_eq_faceOpt, hx1]
              rw [hlast]
              have hsign : signZ (Int.ofNat (a.1 + 1)) = - signZ (Int.ofNat a.1) := by
                have : Int.ofNat (a.1 + 1) = Int.ofNat a.1 + 1 := rfl
                rw [this, signZ_add_one]
              by_cases h : faceOpt X (a.1 + 1) (some x) = some a
              · simp only [h, and_self, ↓reduceIte, hsign]
              · simp only [h, false_and, ↓reduceIte]
          · dsimp only
            rw [if_neg hyb]
            have hz : ∀ (l : List Nat), (l.map (fun i => if faceOpt X i (some x) = some a ∧ some y = some b then signZ (Int.ofNat i) else 0)).foldr (· + ·) 0 = 0 := by
              intro l; induction l with | nil => rfl | cons i r ihr => simp only [List.map_cons, List.foldr_cons, ihr]; rw [if_neg (by intro h; exact hyb (by cases h.2; rfl))]; rfl
            rw [hz]; simp [hyb]
    have hRHS2 : ((List.range (s.1 + 1)).map (fun k =>
        if 2 ≤ k ∧ k + 2 ≤ s.1 then
          match frontOpt X (s.1 - k) (some s), backOpt X k (some s) with
          | some x, some y => if x = a then signZ (ssimpDeg a) * evalZ (sBoundary X y) b else 0
          | _, _ => 0
        else 0)).foldr (· + ·) 0 =
        (if frontOpt X (b.1 + 1) (some s) = some a ∧ backOpt X (a.1 + 1) (some s) = some b
         then signZ (Int.ofNat a.1) else 0) +
        ((List.range (b.1 + 1)).map (fun j =>
          if frontOpt X (b.1 + 1) (some s) = some a ∧ faceOpt X (j + 1) (backOpt X a.1 (some s)) = some b
          then signZ (Int.ofNat (a.1 + 1 + j)) else 0)).foldr (· + ·) 0 := by
      have hcongr : ∀ k ∈ List.range (s.1 + 1),
          (if 2 ≤ k ∧ k + 2 ≤ s.1 then
            match frontOpt X (s.1 - k) (some s), backOpt X k (some s) with
            | some x, some y => if x = a then signZ (ssimpDeg a) * evalZ (sBoundary X y) b else 0
            | _, _ => 0
          else 0) =
          if k = a.1 then
            match frontOpt X (b.1 + 1) (some s), backOpt X a.1 (some s) with
            | some x, some y => if x = a then signZ (ssimpDeg a) * evalZ (sBoundary X y) b else 0
            | _, _ => 0
          else 0 := by
        intro k _
        by_cases hk : k = a.1
        · subst hk
          have hcond : 2 ≤ a.1 ∧ a.1 + 2 ≤ s.1 := ⟨ha2, by omega⟩
          have hsub : s.1 - a.1 = b.1 + 1 := by omega
          rw [if_pos rfl, if_pos hcond, hsub]
        · rw [if_neg hk]
          by_cases hcond : 2 ≤ k ∧ k + 2 ≤ s.1
          · rw [if_pos hcond]
            cases hf : frontOpt X (s.1 - k) (some s) with
            | none => rfl
            | some x =>
              cases backOpt X k (some s) with
              | none => rfl
              | some y =>
                have hx1 := frontOpt_deg (s.1 - k) s x hf (by omega)
                have hne : x ≠ a := fun h => hk (by rw [← h, hx1]; omega)
                simp [hne]
          · rw [if_neg hcond]
      rw [List.map_congr_left hcongr, hrange_single]
      have hlt : a.1 < s.1 + 1 := by omega
      rw [if_pos hlt]
      cases hf : frontOpt X (b.1 + 1) (some s) with
      | none =>
        have hz : ∀ (l : List Nat), (l.map (fun j => if (none : Option (SSimp X)) = some a ∧ faceOpt X (j + 1) (backOpt X a.1 (some s)) = some b then signZ (Int.ofNat (a.1 + 1 + j)) else 0)).foldr (· + ·) 0 = 0 := by
          intro l; induction l with | nil => rfl | cons j r ihr => simp only [List.map_cons, List.foldr_cons, ihr]; rw [if_neg (by intro h; cases h.1)]; rfl
        rw [hz]; simp
      | some x =>
        cases hb : backOpt X a.1 (some s) with
        | none =>
          have hbn : backOpt X (a.1 + 1) (some s) = none := by
            rw [← backOpt_add, hb, backOpt_none]
          have hz : ∀ (l : List Nat), (l.map (fun j => if some x = some a ∧ faceOpt X (j + 1) none = some b then signZ (Int.ofNat (a.1 + 1 + j)) else 0)).foldr (· + ·) 0 = 0 := by
            intro l; induction l with | nil => rfl | cons j r ihr => simp only [List.map_cons, List.foldr_cons, ihr]; rw [if_neg (by intro h; rw [faceOpt_none] at h; cases h.2)]; rfl
          rw [hz, hbn]; simp
        | some y =>
          have hy1 : y.1 = b.1 + 1 := by
            have := backOpt_deg a.1 s y hb (by omega); omega
          by_cases hxa : x = a
          · subst hxa
            dsimp only
            rw [if_pos rfl, evalZ_sBoundary_faceOpt, hy1]
            have hrange_cons : List.range (b.1 + 1 + 1) = 0 :: (List.range (b.1 + 1)).map (· + 1) := by
              apply List.ext_getElem
              · simp
              · intro idx h1 h2
                cases idx with
                | zero => simp
                | succ idx => simp
            rw [hrange_cons, List.map_cons, List.foldr_cons, Int.mul_add]
            congr 1
            · have h0 : backOpt X (x.1 + 1) (some s) = faceOpt X 0 (some y) := by
                rw [← backOpt_add, hb, backOpt_one_eq_faceOpt]
              rw [h0]
              simp only [ssimpDeg, signZ_zero, Int.mul_one, Int.mul_zero, true_and]
              by_cases h : faceOpt X 0 (some y) = some b
              · rw [if_pos h, if_pos h]; exact Int.mul_one _
              · rw [if_neg h, if_neg h, Int.mul_zero]
            · have hmul : ∀ (c : Int) (l : List Int), c * l.foldr (· + ·) 0 = (l.map (fun z => c * z)).foldr (· + ·) 0 := by
                intro c l; induction l with | nil => simp | cons z r ihr => simp [Int.mul_add, ihr]
              rw [hmul, List.map_map, List.map_map]
              congr 1; apply List.map_congr_left; intro j _
              simp only [Function.comp_apply, ssimpDeg, true_and]
              by_cases h : faceOpt X (j + 1) (some y) = some b
              · rw [if_pos h, if_pos h]
                have hadd : Int.ofNat (x.1 + 1 + j) = Int.ofNat x.1 + Int.ofNat (j + 1) := by
                  have : x.1 + 1 + j = x.1 + (j + 1) := by omega
                  rw [this]; rfl
                rw [hadd, signZ_add]
              · simp [h]
          · dsimp only
            rw [if_neg hxa]
            have hz : ∀ (l : List Nat), (l.map (fun j => if some x = some a ∧ faceOpt X (j + 1) (some y) = some b then signZ (Int.ofNat (a.1 + 1 + j)) else 0)).foldr (· + ·) 0 = 0 := by
              intro l; induction l with | nil => rfl | cons j r ihr => simp only [List.map_cons, List.foldr_cons, ihr]; rw [if_neg (by intro h; exact hxa (by cases h.1; rfl))]; rfl
            rw [hz]; simp [hxa]
    rw [hRHS1, hRHS2]
    -- Split LHS range (s.1 + 1) = range (a.1 + 1) ++ (range (b.1 + 1)).map (fun j => a.1 + 1 + j)
    have hsplit_range : List.range (s.1 + 1) =
        List.range (a.1 + 1) ++ (List.range (b.1 + 1)).map (fun j => a.1 + 1 + j) := by
      apply List.ext_getElem
      · simp; omega
      · intro idx h1 h2
        by_cases hlt : idx < a.1 + 1
        · rw [List.getElem_append_left (by simp [hlt])]; simp
        · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    have hfold_app : ∀ (l₁ l₂ : List Int), (l₁ ++ l₂).foldr (· + ·) 0 = l₁.foldr (· + ·) 0 + l₂.foldr (· + ·) 0 := by
      intro l₁ l₂; induction l₁ with | nil => simp | cons z zs iha => simp [iha]; omega
    rw [hsplit_range, List.map_append, hfold_app, List.map_map]
    have hpart1 : ((List.range (a.1 + 1)).map (fun i =>
        match faceOpt X i (some s) with
        | none => 0
        | some t => signZ (Int.ofNat i) * evalZ (awCoprod X t) (a, b))).foldr (· + ·) 0 =
        ((List.range (a.1 + 1)).map (fun i =>
          if faceOpt X i (frontOpt X b.1 (some s)) = some a ∧ backOpt X (a.1 + 1) (some s) = some b
          then signZ (Int.ofNat i) else 0)).foldr (· + ·) 0 := by
      congr 1; apply List.map_congr_left; intro i hi
      rw [List.mem_range] at hi
      have hfl := frontOpt_faceOpt_le X b.1 i s (by omega)
      have hbl := backOpt_faceOpt_le X a.1 i (some s) (by omega)
      cases hfi : faceOpt X i (some s) with
      | none =>
        rw [hfi] at hfl hbl
        rw [frontOpt_none] at hfl
        simp [← hfl]
      | some t =>
        rw [hfi] at hfl hbl
        have ht1 := faceOpt_deg hfi
        dsimp only
        rw [awCoprod_evalZ_opt, ← hfl, ← hbl]
        have hsum : a.1 + b.1 = t.1 := by omega
        by_cases hc : frontOpt X b.1 (some t) = some a ∧ backOpt X a.1 (some t) = some b
        · simp [hsum, hc]
        · simp [hsum, hc]
    have hpart2 : ((List.range (b.1 + 1)).map ((fun i =>
        match faceOpt X i (some s) with
        | none => 0
        | some t => signZ (Int.ofNat i) * evalZ (awCoprod X t) (a, b)) ∘
        (fun j => a.1 + 1 + j))).foldr (· + ·) 0 =
        ((List.range (b.1 + 1)).map (fun j =>
          if frontOpt X (b.1 + 1) (some s) = some a ∧ faceOpt X (j + 1) (backOpt X a.1 (some s)) = some b
          then signZ (Int.ofNat (a.1 + 1 + j)) else 0)).foldr (· + ·) 0 := by
      congr 1; apply List.map_congr_left; intro j hj
      rw [List.mem_range] at hj
      simp only [Function.comp_apply]
      have hfg := frontOpt_faceOpt_ge X b.1 (a.1 + 1 + j) s (by omega) (by omega) (by omega)
      have hbg := backOpt_faceOpt_ge X a.1 (a.1 + 1 + j) (some s) (by omega)
      have hsub : a.1 + 1 + j - a.1 = j + 1 := by omega
      rw [hsub] at hbg
      cases hfi : faceOpt X (a.1 + 1 + j) (some s) with
      | none =>
        rw [hfi] at hfg hbg
        rw [frontOpt_none] at hfg
        simp [← hfg]
      | some t =>
        rw [hfi] at hfg hbg
        have ht1 := faceOpt_deg hfi
        dsimp only
        rw [awCoprod_evalZ_opt, ← hfg, ← hbg]
        have hsum : a.1 + b.1 = t.1 := by omega
        by_cases hc : frontOpt X b.1 (some t) = some a ∧ backOpt X a.1 (some t) = some b
        · simp [hsum, hc]
        · simp [hsum, hc]
    rw [hpart1, hpart2]
    by_cases hmid : frontOpt X (b.1 + 1) (some s) = some a ∧ backOpt X (a.1 + 1) (some s) = some b
    · rw [if_pos hmid, if_pos hmid]; omega
    · rw [if_neg hmid, if_neg hmid, Int.add_zero, Int.zero_add]
  · -- Degree mismatch case: both LHS and RHS are 0!
    rw [hLHS]
    have hL0 : ((List.range (s.1 + 1)).map (fun i =>
        match faceOpt X i (some s) with
        | none => 0
        | some t => signZ (Int.ofNat i) * evalZ (awCoprod X t) (a, b))).foldr (· + ·) 0 = 0 := by
      have hz : ∀ i, (match faceOpt X i (some s) with
          | none => 0
          | some t => signZ (Int.ofNat i) * evalZ (awCoprod X t) (a, b)) = 0 := by
        intro i
        cases hfi : faceOpt X i (some s) with
        | none => rfl
        | some t =>
          have ht1 := faceOpt_deg hfi
          have hs2 := ssimp_deg_ge_two s
          dsimp only
          rw [awCoprod_evalZ_opt]
          have hne : a.1 + b.1 ≠ t.1 := by omega
          simp [hne]
      induction List.range (s.1 + 1) with | nil => rfl | cons i r ihr => simp only [List.map_cons, List.foldr_cons, hz i, ihr, Int.zero_add]
    have hR1_0 : ((awCoprod X s).map (fun p => if p.2.2 = b then p.1 * evalZ (sBoundary X p.2.1) a else 0)).foldr (· + ·) 0 = 0 := by
      have hdeg_sbd : ∀ (x y : SSimp X), x.1 ≠ y.1 + 1 → evalZ (sBoundary X x) y = 0 := by
        intro x y hne
        rw [evalZ_sBoundary_faceOpt]
        have hx2 := ssimp_deg_ge_two x
        have hz : ∀ i, (if faceOpt X i (some x) = some y then signZ (Int.ofNat i) else 0) = 0 := by
          intro i
          by_cases h : faceOpt X i (some x) = some y
          · have := faceOpt_deg h; omega
          · simp [h]
        induction List.range (x.1 + 1) with | nil => rfl | cons i r ihr => simp only [List.map_cons, List.foldr_cons, hz i, ihr, Int.zero_add]
      have hR1_eq : ((awCoprod X s).map (fun p => if p.2.2 = b then p.1 * evalZ (sBoundary X p.2.1) a else 0)).foldr (· + ·) 0 =
          ((awCoprod X s).map (fun p => p.1 * (if p.2.2 = b then evalZ (sBoundary X p.2.1) a else 0))).foldr (· + ·) 0 := by
        congr 1; apply List.map_congr_left; intro p _; by_cases h : p.2.2 = b <;> simp [h]
      rw [hR1_eq, hsum_aw (fun x y => if y = b then evalZ (sBoundary X x) a else 0)]
      have hz : ∀ k, (if 2 ≤ k ∧ k + 2 ≤ s.1 then
          match frontOpt X (s.1 - k) (some s), backOpt X k (some s) with
          | some x, some y => if y = b then evalZ (sBoundary X x) a else 0
          | _, _ => 0
        else 0) = 0 := by
        intro k
        by_cases hk : 2 ≤ k ∧ k + 2 ≤ s.1
        · rw [if_pos hk]
          cases hf : frontOpt X (s.1 - k) (some s) with
          | none => rfl
          | some x =>
            cases hb : backOpt X k (some s) with
            | none => rfl
            | some y =>
              by_cases hyb : y = b
              · subst hyb
                have hx1 := frontOpt_deg (s.1 - k) s x hf (by omega)
                have hy1 := backOpt_deg k s y hb (by omega)
                simp only [↓reduceIte]
                exact hdeg_sbd x a (by omega)
              · simp [hyb]
        · rw [if_neg hk]
      induction List.range (s.1 + 1) with | nil => rfl | cons k r ihr => simp [hz k, ihr]
    have hR2_0 : ((awCoprod X s).map (fun p => if p.2.1 = a then p.1 * (signZ (ssimpDeg a) * evalZ (sBoundary X p.2.2) b) else 0)).foldr (· + ·) 0 = 0 := by
      have hdeg_sbd : ∀ (x y : SSimp X), x.1 ≠ y.1 + 1 → evalZ (sBoundary X x) y = 0 := by
        intro x y hne
        rw [evalZ_sBoundary_faceOpt]
        have hx2 := ssimp_deg_ge_two x
        have hz : ∀ i, (if faceOpt X i (some x) = some y then signZ (Int.ofNat i) else 0) = 0 := by
          intro i
          by_cases h : faceOpt X i (some x) = some y
          · have := faceOpt_deg h; omega
          · simp [h]
        induction List.range (x.1 + 1) with | nil => rfl | cons i r ihr => simp only [List.map_cons, List.foldr_cons, hz i, ihr, Int.zero_add]
      have hR2_eq : ((awCoprod X s).map (fun p => if p.2.1 = a then p.1 * (signZ (ssimpDeg a) * evalZ (sBoundary X p.2.2) b) else 0)).foldr (· + ·) 0 =
          ((awCoprod X s).map (fun p => p.1 * (if p.2.1 = a then signZ (ssimpDeg a) * evalZ (sBoundary X p.2.2) b else 0))).foldr (· + ·) 0 := by
        congr 1; apply List.map_congr_left; intro p _; by_cases h : p.2.1 = a <;> simp [h]
      rw [hR2_eq, hsum_aw (fun x y => if x = a then signZ (ssimpDeg a) * evalZ (sBoundary X y) b else 0)]
      have hz : ∀ k, (if 2 ≤ k ∧ k + 2 ≤ s.1 then
          match frontOpt X (s.1 - k) (some s), backOpt X k (some s) with
          | some x, some y => if x = a then signZ (ssimpDeg a) * evalZ (sBoundary X y) b else 0
          | _, _ => 0
        else 0) = 0 := by
        intro k
        by_cases hk : 2 ≤ k ∧ k + 2 ≤ s.1
        · rw [if_pos hk]
          cases hf : frontOpt X (s.1 - k) (some s) with
          | none => rfl
          | some x =>
            cases hb : backOpt X k (some s) with
            | none => rfl
            | some y =>
              by_cases hxa : x = a
              · subst hxa
                have hx1 := frontOpt_deg (s.1 - k) s x hf (by omega)
                have hy1 := backOpt_deg k s y hb (by omega)
                simp only [↓reduceIte, hdeg_sbd y b (by omega), Int.mul_zero]
              · simp [hxa]
        · rw [if_neg hk]
      induction List.range (s.1 + 1) with | nil => rfl | cons k r ihr => simp [hz k, ihr]
    rw [hL0, hR1_0, hR2_0]; rfl

/-! ## Section 5: Part 2d — Adams Cobar `A_infinity` / Stasheff Equations -/

private lemma neWord_append_assoc {α : Type} (u v w : NEWord α) :
    (u.append v).append w = u.append (v.append w) := by
  induction u with
  | single x => rfl
  | cons x u ih => simp only [NEWord.append, ih]

private lemma neWord_deg_append {α : Type} (d : α → Int) (u v : NEWord α) :
    (u.append v).deg d = u.deg d + v.deg d := by
  induction u with
  | single x => rfl
  | cons x u ih => simp only [NEWord.append, NEWord.deg, ih]; omega

private lemma cobarGenDiff_deg (X : ReducedSSet) (s : SSimp X) (p : Int × CobarWord X)
    (hp : p ∈ cobarGenDiff X s) : cobarDeg X p.2 = ssimpDeg s - 2 := by
  simp only [cobarGenDiff, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · simp only [sBoundary, List.mem_flatMap] at hq
    rcases hq with ⟨i, _, hi⟩
    cases hf : X.face i s.2 with
    | none => rw [hf] at hi; cases hi
    | some t =>
      rw [hf] at hi
      simp only [List.mem_singleton] at hi
      rcases hi with rfl
      have hs2 := ssimp_deg_ge_two s
      simp only [cobarDeg, NEWord.deg, ssimpDeg]
      obtain ⟨m, hm⟩ : ∃ m, s.1 = m + 1 := ⟨s.1 - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel]
      have : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
      omega
  · simp only [awCoprod, List.mem_flatMap] at hq
    rcases hq with ⟨k, _, hk⟩
    by_cases hcond : 2 ≤ k ∧ k + 2 ≤ s.1
    · rw [dif_pos hcond] at hk
      cases hf : frontFace X k (s.1 - k) (some ((Nat.add_sub_of_le (by omega : k ≤ s.1)).symm ▸ s.2)) with
      | none => rw [hf] at hk; cases hk
      | some a =>
        rw [hf] at hk
        cases hb : backFace X k (s.1 - k) (some ((Nat.add_sub_of_le (by omega : k ≤ s.1)).symm ▸ s.2)) with
        | none => rw [hb] at hk; cases hk
        | some b =>
          rw [hb] at hk
          simp only [List.mem_singleton] at hk
          rcases hk with rfl
          simp only [cobarDeg, NEWord.deg, ssimpDeg]
          have h1 : Int.ofNat k + Int.ofNat (s.1 - k) = Int.ofNat s.1 := by
            have hadd : k + (s.1 - k) = s.1 := Nat.add_sub_of_le (by omega)
            exact congrArg Int.ofNat hadd
          omega
    · rw [dif_neg hcond] at hk; cases hk

private lemma cobarDiff_deg (X : ReducedSSet) (u : CobarWord X) (p : Int × CobarWord X)
    (hp : p ∈ cobarDiff X u) : cobarDeg X p.2 = cobarDeg X u - 1 := by
  induction u generalizing p with
  | single s =>
    have h := cobarGenDiff_deg X s p hp
    simp only [cobarDeg, NEWord.deg] at h ⊢
    omega
  | cons s u ih =>
    simp only [cobarDiff, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have h := cobarGenDiff_deg X s q hq
      simp only [cobarDeg, neWord_deg_append, NEWord.deg] at h ⊢
      omega
    · have h := ih q hq
      simp only [cobarDeg, NEWord.deg] at h ⊢
      omega

private lemma cobarDiff_derivation (X : ReducedSSet) (u v : CobarWord X) (z : CobarWord X) :
    evalZ (cobarDiff X (u.append v)) z =
    evalZ ((cobarDiff X u).map (fun p => (p.1, p.2.append v))) z +
    signZ (cobarDeg X u) * evalZ ((cobarDiff X v).map (fun p => (p.1, u.append p.2))) z := by
  induction u generalizing z with
  | single s =>
    simp only [NEWord.append, cobarDiff, evalZ_append, cobarDeg, NEWord.deg]
    congr 1
    induction cobarDiff X v with
    | nil => simp [evalZ]
    | cons p r ihr =>
      rcases p with ⟨c, w⟩
      simp only [List.map_cons, evalZ] at ihr ⊢
      rw [ihr]
      by_cases h : NEWord.cons s w = z <;> simp [h, Int.mul_add]
  | cons s u ih =>
    simp only [NEWord.append, cobarDiff, evalZ_append, List.map_append, List.map_map, cobarDeg, NEWord.deg, signZ_add]
    have h1 : ((cobarGenDiff X s).map ((fun p : Int × CobarWord X => (p.1, p.2.append v)) ∘
        (fun p => (p.1, p.2.append u)))) =
        (cobarGenDiff X s).map (fun p => (p.1, p.2.append (u.append v))) := by
      apply List.map_congr_left; intro p _; simp only [Function.comp_apply, neWord_append_assoc]
    rw [h1]
    -- Now compare the `cons s _` terms on both sides:
    cases z with
    | single t =>
      have hz1 : evalZ ((cobarDiff X (u.append v)).map (fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2))) (NEWord.single t) = 0 :=
        evalZ_map_ne _ (fun w => NEWord.cons s w) _ _ (fun _ h => by cases h)
      have hz2 : evalZ ((cobarDiff X u).map ((fun p : Int × CobarWord X => (p.1, p.2.append v)) ∘
          (fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2)))) (NEWord.single t) = 0 := by
        have hcomp : ((cobarDiff X u).map ((fun p : Int × CobarWord X => (p.1, p.2.append v)) ∘
            (fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2)))) =
            (cobarDiff X u).map (fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s (p.2.append v))) := rfl
        rw [hcomp]
        exact evalZ_map_ne _ (fun (w : CobarWord X) => NEWord.cons s (w.append v)) (fun c => signZ (ssimpDeg s - 1) * c) (NEWord.single t) (fun _ h => by cases h)
      have hz3 : evalZ ((cobarDiff X v).map (fun p => (p.1, NEWord.cons s (u.append p.2)))) (NEWord.single t) = 0 :=
        evalZ_map_ne _ (fun w => NEWord.cons s (u.append w)) (fun m => m) (NEWord.single t) (fun _ h => by cases h)
      rw [hz1, hz2, hz3, Int.mul_zero]; omega
    | cons a z' =>
      by_cases hsa : s = a
      · subst hsa
        have hinj : ∀ w₁ w₂ : CobarWord X, NEWord.cons s w₁ = NEWord.cons s w₂ → w₁ = w₂ := by
          intro w₁ w₂ h; cases h; rfl
        have hL := evalZ_map_inj (cobarDiff X (u.append v)) (fun w => NEWord.cons s w) hinj (signZ (ssimpDeg s - 1)) z'
        have hR1 : evalZ ((cobarDiff X u).map ((fun p : Int × CobarWord X => (p.1, p.2.append v)) ∘
            (fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2)))) (NEWord.cons s z') =
            signZ (ssimpDeg s - 1) * evalZ ((cobarDiff X u).map (fun p => (p.1, p.2.append v))) z' := by
          have hcomp : ((cobarDiff X u).map ((fun p : Int × CobarWord X => (p.1, p.2.append v)) ∘
              (fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2)))) =
              ((cobarDiff X u).map (fun p => (p.1, p.2.append v))).map (fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2)) := by
            rw [List.map_map]; rfl
          rw [hcomp]
          exact evalZ_map_inj _ (fun w => NEWord.cons s w) hinj (signZ (ssimpDeg s - 1)) z'
        have hR2 : evalZ ((cobarDiff X v).map (fun p => (p.1, NEWord.cons s (u.append p.2)))) (NEWord.cons s z') =
            evalZ ((cobarDiff X v).map (fun p => (p.1, u.append p.2))) z' := by
          have hcomp : ((cobarDiff X v).map (fun p => (p.1, NEWord.cons s (u.append p.2)))) =
              ((cobarDiff X v).map (fun p => (p.1, u.append p.2))).map (fun p => (1 * p.1, NEWord.cons s p.2)) := by
            rw [List.map_map]; apply List.map_congr_left; intro p _; simp
          rw [hcomp]
          have := evalZ_map_inj ((cobarDiff X v).map (fun p => (p.1, u.append p.2))) (fun w => NEWord.cons s w) hinj 1 z'
          simpa using this
        rw [hL, hR1, hR2, ih z', Int.mul_add, ← Int.mul_assoc]
        dsimp only [cobarDeg]
        omega
      · have hz1 := evalZ_map_ne (cobarDiff X (u.append v)) (fun w => NEWord.cons s w) (fun c => signZ (ssimpDeg s - 1) * c) (NEWord.cons a z') (fun _ h => hsa (by cases h; rfl))
        have hz2 : evalZ ((cobarDiff X u).map ((fun p : Int × CobarWord X => (p.1, p.2.append v)) ∘
            (fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2)))) (NEWord.cons a z') = 0 := by
          have hcomp : ((cobarDiff X u).map ((fun p : Int × CobarWord X => (p.1, p.2.append v)) ∘
              (fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2)))) =
              (cobarDiff X u).map (fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s (p.2.append v))) := rfl
          rw [hcomp]
          exact evalZ_map_ne _ (fun (w : CobarWord X) => NEWord.cons s (w.append v)) (fun c => signZ (ssimpDeg s - 1) * c) (NEWord.cons a z') (fun _ h => hsa (by cases h; rfl))
        have hz3 := evalZ_map_ne (cobarDiff X v) (fun w => NEWord.cons s (u.append w)) (fun c => c) (NEWord.cons a z') (fun _ h => hsa (by cases h; rfl))
        rw [hz1, hz2, hz3, Int.mul_zero]; omega

private lemma cobarDiff_sq_single (X : ReducedSSet) (s : SSimp X) (z : CobarWord X) :
    evalZ (linComp (cobarDiff X) (cobarDiff X) (NEWord.single s)) z = 0 := by
  simp only [linComp, cobarDiff, cobarGenDiff, List.flatMap_append, evalZ_append]
  -- Term 1: cobarDiff applied to (sBoundary X s).map single
  -- Term 2: cobarDiff applied to (awCoprod X s).map (fun p => (- signZ (ssimpDeg p.2.1) * p.1, cons p.2.1 (single p.2.2)))
  cases z with
  | single t =>
    -- Only sBoundary ∘ sBoundary contributes!
    have h1 : evalZ (((sBoundary X s).map (fun p => (p.1, NEWord.single p.2))).flatMap
        (fun p => scaleZ p.1 (cobarDiff X p.2))) (NEWord.single t) =
        evalZ (linComp (sBoundary X) (sBoundary X) s) t := by
      simp only [linComp]
      induction sBoundary X s with
      | nil => rfl
      | cons p r ihr =>
        rcases p with ⟨c, x⟩
        simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, cobarDiff, cobarGenDiff, ihr]
        congr 2
        have ha := evalZ_map_inj (sBoundary X x) NEWord.single (fun _ _ h => by cases h; rfl) 1 t
        have hb := evalZ_map_ne (awCoprod X x) (fun q => NEWord.cons q.1 (NEWord.single q.2)) (fun _ => 0) (NEWord.single t) (fun _ h => by cases h)
        have hb' : evalZ ((awCoprod X x).map (fun q => (-signZ (ssimpDeg q.2.1) * q.1, NEWord.cons q.2.1 (NEWord.single q.2.2)))) (NEWord.single t) = 0 := by
          induction awCoprod X x with
          | nil => rfl
          | cons q r2 ih2 => simp only [List.map_cons, evalZ, reduceCtorEq, ↓reduceIte, Int.zero_add, ih2]
        simp only [Int.one_mul] at ha
        rw [ha, hb', Int.add_zero]
    have h2 : evalZ (((awCoprod X s).map (fun p => (-signZ (ssimpDeg p.2.1) * p.1, NEWord.cons p.2.1 (NEWord.single p.2.2)))).flatMap
        (fun p => scaleZ p.1 (cobarDiff X p.2))) (NEWord.single t) = 0 := by
      induction awCoprod X s with
      | nil => rfl
      | cons p r ihr =>
        rcases p with ⟨c, ⟨a, b⟩⟩
        simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, cobarDiff, ihr, Int.add_zero]
        have hz1 : evalZ ((cobarGenDiff X a).map (fun q => (q.1, q.2.append (NEWord.single b)))) (NEWord.single t) = 0 :=
          evalZ_map_ne (cobarGenDiff X a) (fun w => w.append (NEWord.single b)) (fun m => m) (NEWord.single t) (fun w h => by cases w with | single _ => cases h | cons _ _ => cases h)
        have hz2 : evalZ ((cobarGenDiff X b).map (fun q => (signZ (ssimpDeg a - 1) * q.1, NEWord.cons a q.2))) (NEWord.single t) = 0 :=
          evalZ_map_ne (cobarGenDiff X b) (fun w => NEWord.cons a w) (fun c => signZ (ssimpDeg a - 1) * c) (NEWord.single t) (fun _ h => by cases h)
        rw [hz1, hz2, Int.add_zero, Int.mul_zero]
    rw [h1, h2, sBoundary_sq X s t]; rfl
  | cons a z' =>
    cases z' with
    | single b =>
      -- Comes from awCoprod ∘ sBoundary (Term 1) and (sBoundary ⊗ id + id ⊗_K sBoundary) ∘ awCoprod (Term 2)!
      have h1 : evalZ (((sBoundary X s).map (fun p => (p.1, NEWord.single p.2))).flatMap
          (fun p => scaleZ p.1 (cobarDiff X p.2))) (NEWord.cons a (NEWord.single b)) =
          - signZ (ssimpDeg a) * evalZ (linComp (awCoprod X) (sBoundary X) s) (a, b) := by
        simp only [linComp]
        induction sBoundary X s with
        | nil => simp [evalZ]
        | cons p r ihr =>
          rcases p with ⟨c, x⟩
          simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, cobarDiff, cobarGenDiff, ihr, Int.mul_add]
          congr 1
          have hz1 := evalZ_map_ne (sBoundary X x) NEWord.single (fun m => m) (NEWord.cons a (NEWord.single b)) (fun _ h => by cases h)
          have h2 : evalZ ((awCoprod X x).map (fun q => (-signZ (ssimpDeg q.2.1) * q.1, NEWord.cons q.2.1 (NEWord.single q.2.2)))) (NEWord.cons a (NEWord.single b)) =
              - signZ (ssimpDeg a) * evalZ (awCoprod X x) (a, b) := by
            clear ihr r
            induction awCoprod X x with
            | nil => simp [evalZ]
            | cons q r2 ih2 =>
              rcases q with ⟨d, ⟨a', b'⟩⟩
              simp only [List.map_cons, evalZ, ih2]
              by_cases hab : a' = a ∧ b' = b
              · rcases hab with ⟨rfl, rfl⟩
                simp only [↓reduceIte, Int.mul_add]
              · have hn1 : NEWord.cons a' (NEWord.single b') ≠ NEWord.cons a (NEWord.single b) :=
                  fun h => hab ⟨by cases h; rfl, by cases h; rfl⟩
                have hn2 : (a', b') ≠ (a, b) := fun h => hab ⟨by cases h; rfl, by cases h; rfl⟩
                simp only [hn1, hn2, ↓reduceIte, Int.zero_add]
          rw [hz1, Int.mul_zero, Int.zero_add, h2, ← Int.mul_assoc, Int.mul_comm c (-signZ (ssimpDeg a)), Int.mul_assoc]
      have h2 : evalZ (((awCoprod X s).map (fun p => (-signZ (ssimpDeg p.2.1) * p.1, NEWord.cons p.2.1 (NEWord.single p.2.2)))).flatMap
          (fun p => scaleZ p.1 (cobarDiff X p.2))) (NEWord.cons a (NEWord.single b)) =
          signZ (ssimpDeg a) * (evalZ (linComp (tensorLeft (sBoundary X)) (awCoprod X) s) (a, b) +
            evalZ (linComp (tensorRight ssimpDeg (sBoundary X)) (awCoprod X) s) (a, b)) := by
        simp only [linComp]
        rw [evalZ_tensorLeft, evalZ_tensorRight]
        induction awCoprod X s with
        | nil => simp [evalZ]
        | cons p r ihr =>
          rcases p with ⟨c, ⟨a', b'⟩⟩
          simp only [List.map_cons, List.flatMap_cons, List.foldr_cons, evalZ_append, evalZ_scaleZ, cobarDiff, ihr]
          -- Evaluate cobarDiff (cons a' (single b')) at (cons a (single b)):
          -- Part A: (cobarGenDiff a').map (·.append (single b')) at (cons a (single b))
          --   = if b' = b then evalZ (sBoundary X a') a else 0
          -- Part B: (cobarGenDiff b').map (signZ (a'-1), cons a') at (cons a (single b))
          --   = if a' = a then signZ (a'-1) * evalZ (sBoundary X b') b else 0
          have hA : evalZ ((cobarGenDiff X a').map (fun q => (q.1, q.2.append (NEWord.single b')))) (NEWord.cons a (NEWord.single b)) =
              if b' = b then evalZ (sBoundary X a') a else 0 := by
            simp only [cobarGenDiff, List.map_append, evalZ_append, List.map_map]
            have hz : evalZ ((awCoprod X a').map ((fun q : Int × CobarWord X => (q.1, q.2.append (NEWord.single b'))) ∘
                (fun q => (-signZ (ssimpDeg q.2.1) * q.1, NEWord.cons q.2.1 (NEWord.single q.2.2))))) (NEWord.cons a (NEWord.single b)) = 0 := by
              clear ihr r
              induction awCoprod X a' with
              | nil => rfl
              | cons q r2 ih2 =>
                simp only [List.map_cons, Function.comp_apply, NEWord.append, evalZ, NEWord.cons.injEq, reduceCtorEq, and_false, ↓reduceIte, Int.zero_add, ih2]
            rw [hz, Int.add_zero]
            have hcomp : ((sBoundary X a').map ((fun q : Int × CobarWord X => (q.1, q.2.append (NEWord.single b'))) ∘
                (fun q => (q.1, NEWord.single q.2)))) =
                (sBoundary X a').map (fun q => (q.1, NEWord.cons q.2 (NEWord.single b'))) := rfl
            rw [hcomp]
            by_cases hbb : b' = b
            · subst hbb
              rw [if_pos rfl]
              have := evalZ_map_inj (sBoundary X a') (fun y => NEWord.cons y (NEWord.single b')) (fun _ _ h => by cases h; rfl) 1 a
              simpa using this
            · rw [if_neg hbb]
              exact evalZ_map_ne _ (fun y => NEWord.cons y (NEWord.single b')) (fun m => m) _ (fun _ h => hbb (by cases h; rfl))
          have hB : evalZ ((cobarGenDiff X b').map (fun q => (signZ (ssimpDeg a' - 1) * q.1, NEWord.cons a' q.2))) (NEWord.cons a (NEWord.single b)) =
              if a' = a then signZ (ssimpDeg a' - 1) * evalZ (sBoundary X b') b else 0 := by
            simp only [cobarGenDiff, List.map_append, evalZ_append, List.map_map]
            have hz : evalZ ((awCoprod X b').map ((fun q : Int × CobarWord X => (signZ (ssimpDeg a' - 1) * q.1, NEWord.cons a' q.2)) ∘
                (fun q => (-signZ (ssimpDeg q.2.1) * q.1, NEWord.cons q.2.1 (NEWord.single q.2.2))))) (NEWord.cons a (NEWord.single b)) = 0 := by
              clear ihr r hA
              induction awCoprod X b' with
              | nil => rfl
              | cons q r2 ih2 =>
                simp only [List.map_cons, Function.comp_apply, evalZ, NEWord.cons.injEq, reduceCtorEq, and_false, ↓reduceIte, Int.zero_add, ih2]
            rw [hz, Int.add_zero]
            have hcomp : ((sBoundary X b').map ((fun q : Int × CobarWord X => (signZ (ssimpDeg a' - 1) * q.1, NEWord.cons a' q.2)) ∘
                (fun q => (q.1, NEWord.single q.2)))) =
                (sBoundary X b').map (fun q => (signZ (ssimpDeg a' - 1) * q.1, NEWord.cons a' (NEWord.single q.2))) := rfl
            rw [hcomp]
            by_cases haa : a' = a
            · subst haa
              rw [if_pos rfl]
              exact evalZ_map_inj (sBoundary X b') (fun y => NEWord.cons a' (NEWord.single y)) (fun _ _ h => by cases h; rfl) (signZ (ssimpDeg a' - 1)) b
            · rw [if_neg haa]
              exact evalZ_map_ne _ (fun y => NEWord.cons a' (NEWord.single y)) _ _ (fun _ h => haa (by cases h; rfl))
          rw [hA, hB]
          -- Sign check for Part A: if evalZ (sBoundary X a') a ≠ 0 then a'.1 = a.1 + 1, so -signZ (a'.1) = signZ (a.1)!
          have hsignA : (-signZ (ssimpDeg a') * c) * (if b' = b then evalZ (sBoundary X a') a else 0) =
              signZ (ssimpDeg a) * (if b' = b then c * evalZ (sBoundary X a') a else 0) := by
            by_cases hbb : b' = b
            · rw [if_pos hbb, if_pos hbb]
              by_cases hbd : evalZ (sBoundary X a') a = 0
              · simp [hbd]
              · -- Since evalZ (sBoundary X a') a ≠ 0, a'.1 = a.1 + 1
                have hdeg : a'.1 = a.1 + 1 := by
                  rw [evalZ_sBoundary_faceOpt] at hbd
                  have hne : ∃ i ∈ List.range (a'.1 + 1), faceOpt X i (some a') = some a := by
                    have aux : ∀ (l : List Nat), (l.map (fun i => if faceOpt X i (some a') = some a then signZ (Int.ofNat i) else 0)).foldr (· + ·) 0 ≠ 0 →
                        ∃ i ∈ l, faceOpt X i (some a') = some a := by
                      intro l hl; induction l with
                      | nil => exact absurd rfl hl
                      | cons i r2 ih2 =>
                        by_cases hi : faceOpt X i (some a') = some a
                        · exact ⟨i, List.mem_cons_self .., hi⟩
                        · simp only [List.map_cons, List.foldr_cons, hi, ↓reduceIte, Int.zero_add] at hl
                          rcases ih2 hl with ⟨j, hj, hfj⟩
                          exact ⟨j, List.mem_cons_of_mem _ hj, hfj⟩
                    exact aux _ hbd
                  rcases hne with ⟨i, _, hi⟩
                  have := faceOpt_deg hi
                  have := ssimp_deg_ge_two a'
                  omega
                have hsgn : - signZ (ssimpDeg a') = signZ (ssimpDeg a) := by
                  simp only [ssimpDeg, hdeg]
                  have : Int.ofNat (a.1 + 1) = Int.ofNat a.1 + 1 := rfl
                  rw [this, signZ_add_one]; omega
                rw [hsgn, Int.mul_assoc]
            · simp [hbb]
          -- Sign check for Part B: when a' = a, (-signZ (a)) * signZ (a - 1) = signZ (a) * signZ (a) = 1!
          have hsignB : (-signZ (ssimpDeg a') * c) * (if a' = a then signZ (ssimpDeg a' - 1) * evalZ (sBoundary X b') b else 0) =
              signZ (ssimpDeg a) * (if a' = a then c * (signZ (ssimpDeg a) * evalZ (sBoundary X b') b) else 0) := by
            by_cases haa : a' = a
            · subst haa
              rw [if_pos rfl, if_pos rfl, signZ_sub_one]
              have : (-signZ (ssimpDeg a') * c) * (-signZ (ssimpDeg a') * evalZ (sBoundary X b') b) =
                  signZ (ssimpDeg a') * (c * (signZ (ssimpDeg a') * evalZ (sBoundary X b') b)) := by
                rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc]
              exact this
            · simp [haa]
          rw [Int.mul_add, hsignA, hsignB]
          have : signZ (ssimpDeg a) * ((if b' = b then c * evalZ (sBoundary X a') a else 0) +
              ((r.map (fun p => if p.2.2 = b then p.1 * evalZ (sBoundary X p.2.1) a else 0)).foldr (· + ·) 0) +
              ((if a' = a then c * (signZ (ssimpDeg a) * evalZ (sBoundary X b') b) else 0) +
              ((r.map (fun p => if p.2.1 = a then p.1 * (signZ (ssimpDeg a) * evalZ (sBoundary X p.2.2) b) else 0)).foldr (· + ·) 0))) =
              signZ (ssimpDeg a) * (if b' = b then c * evalZ (sBoundary X a') a else 0) +
              signZ (ssimpDeg a) * (if a' = a then c * (signZ (ssimpDeg a) * evalZ (sBoundary X b') b) else 0) +
              signZ (ssimpDeg a) * (((r.map (fun p => if p.2.2 = b then p.1 * evalZ (sBoundary X p.2.1) a else 0)).foldr (· + ·) 0) +
              ((r.map (fun p => if p.2.1 = a then p.1 * (signZ (ssimpDeg a) * evalZ (sBoundary X p.2.2) b) else 0)).foldr (· + ·) 0)) := by
            rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]; omega
          omega
      rw [h1, h2]
      have hleib := awCoprod_leibniz X s (a, b)
      simp only [linComp, linAdd, evalZ_append] at hleib
      simp only [linComp]
      rw [hleib, Int.neg_mul]
      omega
    | cons b z'' =>
      cases z'' with
      | single c =>
        -- Comes ONLY from Term 2 (awCoprod ∘ awCoprod), cancels by awCoprod_coassoc!
        have h1 : evalZ (((sBoundary X s).map (fun p => (p.1, NEWord.single p.2))).flatMap
            (fun p => scaleZ p.1 (cobarDiff X p.2))) (NEWord.cons a (NEWord.cons b (NEWord.single c))) = 0 := by
          induction sBoundary X s with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨k, x⟩
            simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, cobarDiff, cobarGenDiff, ihr, Int.add_zero]
            have hz1 := evalZ_map_ne (sBoundary X x) NEWord.single (fun m => m) (NEWord.cons a (NEWord.cons b (NEWord.single c))) (fun _ h => by cases h)
            have hz2 : evalZ ((awCoprod X x).map (fun q => (-signZ (ssimpDeg q.2.1) * q.1, NEWord.cons q.2.1 (NEWord.single q.2.2)))) (NEWord.cons a (NEWord.cons b (NEWord.single c))) = 0 := by
              clear ihr r
              induction awCoprod X x with
              | nil => rfl
              | cons q r2 ih2 => simp only [List.map_cons, evalZ, NEWord.cons.injEq, reduceCtorEq, and_false, ↓reduceIte, Int.zero_add, ih2]
            rw [hz1, hz2, Int.add_zero, Int.mul_zero]
        have h2 : evalZ (((awCoprod X s).map (fun p => (-signZ (ssimpDeg p.2.1) * p.1, NEWord.cons p.2.1 (NEWord.single p.2.2)))).flatMap
            (fun p => scaleZ p.1 (cobarDiff X p.2))) (NEWord.cons a (NEWord.cons b (NEWord.single c))) =
            signZ (ssimpDeg b) * (evalZ (linComp (tensorLeft (awCoprod X)) (awCoprod X) s) ((a, b), c) -
              evalZ (linComp (tensorRightEven (awCoprod X)) (awCoprod X) s) (a, (b, c))) := by
          simp only [linComp]
          rw [evalZ_tensorLeft, evalZ_tensorRightEven]
          induction awCoprod X s with
          | nil => simp [evalZ]
          | cons p r ihr =>
            rcases p with ⟨k, ⟨x, y⟩⟩
            simp only [List.map_cons, List.flatMap_cons, List.foldr_cons, evalZ_append, evalZ_scaleZ, cobarDiff, ihr]
            -- Part A: (cobarGenDiff X x).map (·.append (single y)) at [a, b, c]
            have hA : evalZ ((cobarGenDiff X x).map (fun q => (q.1, q.2.append (NEWord.single y)))) (NEWord.cons a (NEWord.cons b (NEWord.single c))) =
                if y = c then - signZ (ssimpDeg a) * evalZ (awCoprod X x) (a, b) else 0 := by
              simp only [cobarGenDiff, List.map_append, evalZ_append, List.map_map]
              have hz : evalZ ((sBoundary X x).map ((fun q : Int × CobarWord X => (q.1, q.2.append (NEWord.single y))) ∘
                  (fun q => (q.1, NEWord.single q.2)))) (NEWord.cons a (NEWord.cons b (NEWord.single c))) = 0 := by
                clear ihr r
                induction sBoundary X x with
                | nil => rfl
                | cons q r2 ih2 => simp only [List.map_cons, Function.comp_apply, NEWord.append, evalZ, NEWord.cons.injEq, reduceCtorEq, and_false, ↓reduceIte, Int.zero_add, ih2]
              rw [hz, Int.zero_add]
              clear ihr r hz
              induction awCoprod X x with
              | nil => simp [evalZ]
              | cons q r2 ih2 =>
                rcases q with ⟨d, ⟨a', b'⟩⟩
                simp only [List.map_cons, Function.comp_apply, NEWord.append, evalZ, ih2]
                by_cases hy : y = c
                · subst hy
                  rw [if_pos rfl]
                  by_cases hab : a' = a ∧ b' = b
                  · rcases hab with ⟨rfl, rfl⟩
                    simp only [↓reduceIte, Int.mul_add]
                  · have hn1 : NEWord.cons a' (NEWord.cons b' (NEWord.single y)) ≠ NEWord.cons a (NEWord.cons b (NEWord.single y)) :=
                      fun h => hab ⟨by cases h; rfl, by cases h; rfl⟩
                    have hn2 : (a', b') ≠ (a, b) := fun h => hab ⟨by cases h; rfl, by cases h; rfl⟩
                    simp only [hn1, hn2, ↓reduceIte, Int.zero_add]
                · rw [if_neg hy]
                  have hn : NEWord.cons a' (NEWord.cons b' (NEWord.single y)) ≠ NEWord.cons a (NEWord.cons b (NEWord.single c)) :=
                    fun h => hy (by cases h; rfl)
                  rw [if_neg hn, Int.zero_add]; simp [hy]
            -- Part B: (cobarGenDiff X y).map (signZ (x-1), cons x) at [a, b, c]
            have hB : evalZ ((cobarGenDiff X y).map (fun q => (signZ (ssimpDeg x - 1) * q.1, NEWord.cons x q.2))) (NEWord.cons a (NEWord.cons b (NEWord.single c))) =
                if x = a then signZ (ssimpDeg a - 1) * (- signZ (ssimpDeg b) * evalZ (awCoprod X y) (b, c)) else 0 := by
              simp only [cobarGenDiff, List.map_append, evalZ_append, List.map_map]
              have hz : evalZ ((sBoundary X y).map ((fun q : Int × CobarWord X => (signZ (ssimpDeg x - 1) * q.1, NEWord.cons x q.2)) ∘
                  (fun q => (q.1, NEWord.single q.2)))) (NEWord.cons a (NEWord.cons b (NEWord.single c))) = 0 := by
                clear ihr r hA
                induction sBoundary X y with
                | nil => rfl
                | cons q r2 ih2 => simp only [List.map_cons, Function.comp_apply, evalZ, NEWord.cons.injEq, reduceCtorEq, and_false, ↓reduceIte, Int.zero_add, ih2]
              rw [hz, Int.zero_add]
              clear ihr r hA hz
              induction awCoprod X y with
              | nil => simp [evalZ]
              | cons q r2 ih2 =>
                rcases q with ⟨d, ⟨b', c'⟩⟩
                simp only [List.map_cons, Function.comp_apply, evalZ, ih2]
                by_cases hx : x = a
                · subst hx
                  rw [if_pos rfl]
                  by_cases hbc : b' = b ∧ c' = c
                  · rcases hbc with ⟨rfl, rfl⟩
                    simp only [↓reduceIte, Int.mul_add]
                  · have hn1 : NEWord.cons x (NEWord.cons b' (NEWord.single c')) ≠ NEWord.cons x (NEWord.cons b (NEWord.single c)) :=
                      fun h => hbc ⟨by cases h; rfl, by cases h; rfl⟩
                    have hn2 : (b', c') ≠ (b, c) := fun h => hbc ⟨by cases h; rfl, by cases h; rfl⟩
                    simp only [hn1, hn2, ↓reduceIte, Int.zero_add]
                · rw [if_neg hx]
                  have hn : NEWord.cons x (NEWord.cons b' (NEWord.single c')) ≠ NEWord.cons a (NEWord.cons b (NEWord.single c)) :=
                    fun h => hx (by cases h; rfl)
                  rw [if_neg hn, Int.zero_add]; simp [hx]
            rw [hA, hB]
            -- Sign check for Part A: when evalZ (awCoprod X x) (a, b) ≠ 0, x.1 = a.1 + b.1, so (-signZ x)*(-signZ a) = signZ b!
            have hsignA : (-signZ (ssimpDeg x) * k) * (if y = c then -signZ (ssimpDeg a) * evalZ (awCoprod X x) (a, b) else 0) =
                signZ (ssimpDeg b) * (if y = c then k * evalZ (awCoprod X x) (a, b) else 0) := by
              by_cases hy : y = c
              · rw [if_pos hy, if_pos hy]
                by_cases haw : evalZ (awCoprod X x) (a, b) = 0
                · simp [haw]
                · rw [awCoprod_evalZ_opt] at haw
                  have hdeg : a.1 + b.1 = x.1 := by
                    by_cases h : a.1 + b.1 = x.1 ∧ frontOpt X b.1 (some x) = some a ∧ backOpt X a.1 (some x) = some b
                    · exact h.1
                    · rw [if_neg h] at haw; exact absurd rfl haw
                  have hsgn : (-signZ (ssimpDeg x)) * (-signZ (ssimpDeg a)) = signZ (ssimpDeg b) := by
                    rw [Int.neg_mul_neg]
                    have hxab : ssimpDeg x = ssimpDeg a + ssimpDeg b := by
                      simp only [ssimpDeg, ← hdeg]; rfl
                    rw [hxab, signZ_add, Int.mul_comm (signZ (ssimpDeg a)), Int.mul_assoc, signZ_mul_self, Int.mul_one]
                  have : (-signZ (ssimpDeg x) * k) * (-signZ (ssimpDeg a) * evalZ (awCoprod X x) (a, b)) =
                      ((-signZ (ssimpDeg x)) * (-signZ (ssimpDeg a))) * (k * evalZ (awCoprod X x) (a, b)) := by
                    rw [Int.mul_assoc, ← Int.mul_assoc k, Int.mul_comm k (-signZ (ssimpDeg a)), Int.mul_assoc (-signZ (ssimpDeg a)), ← Int.mul_assoc]
                  rw [this, hsgn]
              · simp [hy]
            -- Sign check for Part B: when x = a, (-signZ a) * signZ (a - 1) * (-signZ b) = - signZ b!
            have hsignB : (-signZ (ssimpDeg x) * k) * (if x = a then signZ (ssimpDeg a - 1) * (-signZ (ssimpDeg b) * evalZ (awCoprod X y) (b, c)) else 0) =
                - (signZ (ssimpDeg b) * (if x = a then k * evalZ (awCoprod X y) (b, c) else 0)) := by
              by_cases hx : x = a
              · subst hx
                rw [if_pos rfl, if_pos rfl, signZ_sub_one]
                have h : (-signZ (ssimpDeg x) * k) * (-signZ (ssimpDeg x) * (-signZ (ssimpDeg b) * evalZ (awCoprod X y) (b, c))) =
                    ((-signZ (ssimpDeg x)) * (-signZ (ssimpDeg x))) * (k * (-signZ (ssimpDeg b) * evalZ (awCoprod X y) (b, c))) := by
                  rw [Int.mul_assoc, ← Int.mul_assoc k, Int.mul_comm k (-signZ (ssimpDeg x)), Int.mul_assoc (-signZ (ssimpDeg x)), ← Int.mul_assoc]
                rw [h, Int.neg_mul, Int.mul_neg, Int.neg_neg, signZ_mul_self, Int.one_mul, Int.neg_mul, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm k (signZ (ssimpDeg b)), Int.mul_assoc]
              · simp [hx]
            rw [Int.mul_add, hsignA, hsignB]
            have : signZ (ssimpDeg b) * ((if y = c then k * evalZ (awCoprod X x) (a, b) else 0) +
                ((r.map (fun p => if p.2.2 = c then p.1 * evalZ (awCoprod X p.2.1) (a, b) else 0)).foldr (· + ·) 0) -
                ((if x = a then k * evalZ (awCoprod X y) (b, c) else 0) +
                ((r.map (fun p => if p.2.1 = a then p.1 * evalZ (awCoprod X p.2.2) (b, c) else 0)).foldr (· + ·) 0))) =
                signZ (ssimpDeg b) * (if y = c then k * evalZ (awCoprod X x) (a, b) else 0) -
                signZ (ssimpDeg b) * (if x = a then k * evalZ (awCoprod X y) (b, c) else 0) +
                signZ (ssimpDeg b) * (((r.map (fun p => if p.2.2 = c then p.1 * evalZ (awCoprod X p.2.1) (a, b) else 0)).foldr (· + ·) 0) -
                ((r.map (fun p => if p.2.1 = a then p.1 * evalZ (awCoprod X p.2.2) (b, c) else 0)).foldr (· + ·) 0)) := by
              rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_sub]; omega
            omega
        rw [h1, h2, Int.zero_add]
        have hco := awCoprod_coassoc X s (a, (b, c))
        simp only [linComp] at hco
        have hassoc : ∀ (l : List (Int × ((SSimp X × SSimp X) × SSimp X))),
            evalZ (l.flatMap (fun p => scaleZ p.1 (assocProd p.2))) (a, (b, c)) =
            evalZ l ((a, b), c) := by
          intro l; induction l with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨k, ⟨⟨a', b'⟩, c'⟩⟩
            simp only [List.flatMap_cons, evalZ_append, evalZ_scaleZ, assocProd, evalZ, Int.add_zero, ihr]
            congr 1
            by_cases h : a' = a ∧ b' = b ∧ c' = c
            · rcases h with ⟨rfl, rfl, rfl⟩; rw [if_pos rfl, if_pos rfl, Int.mul_one]
            · have hn1 : (a', (b', c')) ≠ (a, (b, c)) := fun heq => h ⟨by cases heq; rfl, by cases heq; rfl, by cases heq; rfl⟩
              have hn2 : ((a', b'), c') ≠ ((a, b), c) := fun heq => h ⟨by cases heq; rfl, by cases heq; rfl, by cases heq; rfl⟩
              rw [if_neg hn1, if_neg hn2, Int.mul_zero]
        rw [hassoc] at hco
        simp only [linComp]
        rw [hco]; simp
      | cons c z''' =>
        -- Length ≥ 4: both terms are 0!
        have h1 : evalZ (((sBoundary X s).map (fun p => (p.1, NEWord.single p.2))).flatMap
            (fun p => scaleZ p.1 (cobarDiff X p.2))) (NEWord.cons a (NEWord.cons b (NEWord.cons c z'''))) = 0 := by
          induction sBoundary X s with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨k, x⟩
            simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, cobarDiff, cobarGenDiff, ihr, Int.add_zero]
            have hz1 := evalZ_map_ne (sBoundary X x) NEWord.single (fun m => m) (NEWord.cons a (NEWord.cons b (NEWord.cons c z'''))) (fun _ h => by cases h)
            have hz2 : evalZ ((awCoprod X x).map (fun q => (-signZ (ssimpDeg q.2.1) * q.1, NEWord.cons q.2.1 (NEWord.single q.2.2)))) (NEWord.cons a (NEWord.cons b (NEWord.cons c z'''))) = 0 := by
              clear ihr r
              induction awCoprod X x with
              | nil => rfl
              | cons q r2 ih2 => simp only [List.map_cons, evalZ, NEWord.cons.injEq, reduceCtorEq, and_false, ↓reduceIte, Int.zero_add, ih2]
            rw [hz1, hz2, Int.add_zero, Int.mul_zero]
        have h2 : evalZ (((awCoprod X s).map (fun p => (-signZ (ssimpDeg p.2.1) * p.1, NEWord.cons p.2.1 (NEWord.single p.2.2)))).flatMap
            (fun p => scaleZ p.1 (cobarDiff X p.2))) (NEWord.cons a (NEWord.cons b (NEWord.cons c z'''))) = 0 := by
          induction awCoprod X s with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨k, ⟨x, y⟩⟩
            simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, cobarDiff, cobarGenDiff, List.map_append, List.map_map, ihr, Int.add_zero]
            have hz1 : evalZ ((sBoundary X x).map ((fun q : Int × CobarWord X => (q.1, q.2.append (NEWord.single y))) ∘ (fun q => (q.1, NEWord.single q.2)))) (NEWord.cons a (NEWord.cons b (NEWord.cons c z'''))) = 0 := by
              clear ihr r; induction sBoundary X x with | nil => rfl | cons q r2 ih2 => simp only [List.map_cons, Function.comp_apply, NEWord.append, evalZ, NEWord.cons.injEq, reduceCtorEq, and_false, ↓reduceIte, Int.zero_add, ih2]
            have hz2 : evalZ ((awCoprod X x).map ((fun q : Int × CobarWord X => (q.1, q.2.append (NEWord.single y))) ∘ (fun q => (-signZ (ssimpDeg q.2.1) * q.1, NEWord.cons q.2.1 (NEWord.single q.2.2))))) (NEWord.cons a (NEWord.cons b (NEWord.cons c z'''))) = 0 := by
              clear ihr r; induction awCoprod X x with | nil => rfl | cons q r2 ih2 => simp only [List.map_cons, Function.comp_apply, NEWord.append, evalZ, NEWord.cons.injEq, reduceCtorEq, and_false, ↓reduceIte, Int.zero_add, ih2]
            have hz3 : evalZ ((sBoundary X y).map ((fun q : Int × CobarWord X => (signZ (ssimpDeg x - 1) * q.1, NEWord.cons x q.2)) ∘ (fun q => (q.1, NEWord.single q.2)))) (NEWord.cons a (NEWord.cons b (NEWord.cons c z'''))) = 0 := by
              clear ihr r; induction sBoundary X y with | nil => rfl | cons q r2 ih2 => simp only [List.map_cons, Function.comp_apply, evalZ, NEWord.cons.injEq, reduceCtorEq, and_false, ↓reduceIte, Int.zero_add, ih2]
            have hz4 : evalZ ((awCoprod X y).map ((fun q : Int × CobarWord X => (signZ (ssimpDeg x - 1) * q.1, NEWord.cons x q.2)) ∘ (fun q => (-signZ (ssimpDeg q.2.1) * q.1, NEWord.cons q.2.1 (NEWord.single q.2.2))))) (NEWord.cons a (NEWord.cons b (NEWord.cons c z'''))) = 0 := by
              clear ihr r; induction awCoprod X y with | nil => rfl | cons q r2 ih2 => simp only [List.map_cons, Function.comp_apply, evalZ, NEWord.cons.injEq, reduceCtorEq, and_false, ↓reduceIte, Int.zero_add, ih2]
            rw [hz1, hz2, hz3, hz4]; simp
        rw [h1, h2]; rfl

private lemma cobarDiff_sq (X : ReducedSSet) :
    LinEq (linComp (cobarDiff X) (cobarDiff X)) linZero := by
  intro u z
  simp only [linZero, evalZ]
  induction u generalizing z with
  | single s => exact cobarDiff_sq_single X s z
  | cons s u ih =>
    -- cobarDiff (cons s u) = (cobarGenDiff s).map (·.append u) ++ (cobarDiff u).map (signZ (s-1), cons s)
    simp only [linComp, cobarDiff, List.flatMap_append, evalZ_append]
    -- Apply cobarDiff_derivation to Term 1 and cobarDiff to Term 2!
    have h1 : evalZ (((cobarGenDiff X s).map (fun p => (p.1, p.2.append u))).flatMap
        (fun p => scaleZ p.1 (cobarDiff X p.2))) z =
        evalZ (((cobarGenDiff X s).flatMap (fun p => scaleZ p.1 (cobarDiff X p.2))).map
          (fun p => (p.1, p.2.append u))) z +
        (- signZ (ssimpDeg s - 1)) * evalZ ((cobarGenDiff X s).flatMap (fun p =>
          (cobarDiff X u).map (fun q => (p.1 * q.1, p.2.append q.2)))) z := by
      have haux : ∀ (l : List (Int × CobarWord X)),
          (∀ p ∈ l, cobarDeg X p.2 = ssimpDeg s - 2) →
          evalZ ((l.map (fun p => (p.1, p.2.append u))).flatMap (fun p => scaleZ p.1 (cobarDiff X p.2))) z =
          evalZ ((l.flatMap (fun p => scaleZ p.1 (cobarDiff X p.2))).map (fun p => (p.1, p.2.append u))) z +
          (- signZ (ssimpDeg s - 1)) * evalZ (l.flatMap (fun p => (cobarDiff X u).map (fun q => (p.1 * q.1, p.2.append q.2)))) z := by
        intro l hl
        induction l with
        | nil => simp [evalZ]
        | cons p r ihr =>
          rcases p with ⟨c, w⟩
          have hw : cobarDeg X w = ssimpDeg s - 2 := hl (c, w) (List.mem_cons_self ..)
          have hsign : signZ (cobarDeg X w) = - signZ (ssimpDeg s - 1) := by
            rw [hw]; have : ssimpDeg s - 2 = (ssimpDeg s - 1) - 1 := by omega
            rw [this, signZ_sub_one]
          simp only [List.map_cons, List.flatMap_cons, List.map_append, evalZ_append, evalZ_scaleZ]
          rw [ihr (fun q hq => hl q (List.mem_cons_of_mem _ hq)), cobarDiff_derivation X w u z, hsign]
          have hs1 : evalZ ((scaleZ c (cobarDiff X w)).map (fun q => (q.1, q.2.append u))) z =
              c * evalZ ((cobarDiff X w).map (fun q => (q.1, q.2.append u))) z := by
            clear ihr r hl hw hsign
            induction cobarDiff X w with
            | nil => simp [scaleZ, evalZ]
            | cons q r2 ih2 =>
              rcases q with ⟨d, v⟩
              simp only [scaleZ, List.map_cons, evalZ] at ih2 ⊢
              rw [ih2]; by_cases h : v.append u = z <;> simp [h, Int.mul_add]
          have hs2 : evalZ ((cobarDiff X u).map (fun q => (c * q.1, w.append q.2))) z =
              c * evalZ ((cobarDiff X u).map (fun q => (q.1, w.append q.2))) z := by
            clear ihr r hl hw hsign hs1
            induction cobarDiff X u with
            | nil => simp [evalZ]
            | cons q r2 ih2 =>
              rcases q with ⟨d, v⟩
              simp only [List.map_cons, evalZ] at ih2 ⊢
              rw [ih2]; by_cases h : w.append v = z <;> simp [h, Int.mul_add]
          rw [hs1, hs2, Int.mul_add, Int.mul_add]
          have : c * (-signZ (ssimpDeg s - 1) * evalZ ((cobarDiff X u).map (fun q => (q.1, w.append q.2))) z) =
              -signZ (ssimpDeg s - 1) * (c * evalZ ((cobarDiff X u).map (fun q => (q.1, w.append q.2))) z) := by
            rw [← Int.mul_assoc, Int.mul_comm c (-signZ (ssimpDeg s - 1)), Int.mul_assoc]
          rw [this]; omega
      exact haux (cobarGenDiff X s) (cobarGenDiff_deg X s)
    -- Term 1a vanishes by cobarDiff_sq_single!
    have h1a : evalZ (((cobarGenDiff X s).flatMap (fun p => scaleZ p.1 (cobarDiff X p.2))).map
        (fun p => (p.1, p.2.append u))) z = 0 := by
      have hsq : ∀ w, evalZ ((cobarGenDiff X s).flatMap (fun p => scaleZ p.1 (cobarDiff X p.2))) w = 0 :=
        cobarDiff_sq_single X s
      have hcongr := evalZ_congr_flatMap (fun w => [(1, w.append u)])
        ((cobarGenDiff X s).flatMap (fun p => scaleZ p.1 (cobarDiff X p.2))) [] hsq z
      have hlhs : evalZ (((cobarGenDiff X s).flatMap (fun p => scaleZ p.1 (cobarDiff X p.2))).flatMap
          (fun p => scaleZ p.1 [(1, p.2.append u)])) z =
          evalZ (((cobarGenDiff X s).flatMap (fun p => scaleZ p.1 (cobarDiff X p.2))).map
            (fun p => (p.1, p.2.append u))) z := by
        induction (cobarGenDiff X s).flatMap (fun p => scaleZ p.1 (cobarDiff X p.2)) with
        | nil => rfl
        | cons p r ihr =>
          rcases p with ⟨c, w⟩
          simp only [List.flatMap_cons, List.map_cons, evalZ_append, evalZ, Int.add_zero]
          have hsc : evalZ (scaleZ c [(1, w.append u)]) z = if w.append u = z then c else 0 := by
            simp only [scaleZ, List.map_cons, List.map_nil, evalZ, Int.mul_one, Int.add_zero]
          rw [hsc, ihr]
      rw [← hlhs, hcongr]; rfl
    -- Term 2: cobarDiff applied to (cobarDiff u).map (signZ (s-1), cons s)
    have h2 : evalZ (((cobarDiff X u).map (fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2))).flatMap
        (fun p => scaleZ p.1 (cobarDiff X p.2))) z =
        signZ (ssimpDeg s - 1) * evalZ ((cobarGenDiff X s).flatMap (fun p =>
          (cobarDiff X u).map (fun q => (p.1 * q.1, p.2.append q.2)))) z +
        evalZ (((cobarDiff X u).flatMap (fun p => scaleZ p.1 (cobarDiff X p.2))).map
          (fun p => (p.1, NEWord.cons s p.2))) z := by
      have haux : ∀ (l : List (Int × CobarWord X)),
          evalZ ((l.map (fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2))).flatMap
            (fun p => scaleZ p.1 (cobarDiff X p.2))) z =
          signZ (ssimpDeg s - 1) * evalZ (l.flatMap (fun q => (cobarGenDiff X s).map (fun p => (p.1 * q.1, p.2.append q.2)))) z +
          evalZ ((l.flatMap (fun p => scaleZ p.1 (cobarDiff X p.2))).map (fun p => (p.1, NEWord.cons s p.2))) z := by
        intro l
        induction l with
        | nil => simp [evalZ]
        | cons q r ihr =>
          rcases q with ⟨d, v⟩
          simp only [List.map_cons, List.flatMap_cons, List.map_append, evalZ_append, evalZ_scaleZ, cobarDiff]
          rw [ihr]
          have hs1 : evalZ ((cobarGenDiff X s).map (fun p => (p.1 * d, p.2.append v))) z =
              d * evalZ ((cobarGenDiff X s).map (fun p => (p.1, p.2.append v))) z := by
            clear ihr r
            induction cobarGenDiff X s with
            | nil => simp [evalZ]
            | cons p r2 ih2 =>
              rcases p with ⟨c, w⟩
              simp only [List.map_cons, evalZ] at ih2 ⊢
              rw [ih2]; by_cases h : w.append v = z <;> simp [h, Int.mul_add, Int.mul_comm]
          have hs2 : evalZ ((cobarDiff X v).map (fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2))) z =
              signZ (ssimpDeg s - 1) * evalZ ((cobarDiff X v).map (fun p => (p.1, NEWord.cons s p.2))) z := by
            clear ihr r hs1
            induction cobarDiff X v with
            | nil => simp [evalZ]
            | cons p r2 ih2 =>
              rcases p with ⟨c, w⟩
              simp only [List.map_cons, evalZ] at ih2 ⊢
              rw [ih2]; by_cases h : NEWord.cons s w = z <;> simp [h, Int.mul_add]
          have hs3 : evalZ ((scaleZ d (cobarDiff X v)).map (fun p => (p.1, NEWord.cons s p.2))) z =
              d * evalZ ((cobarDiff X v).map (fun p => (p.1, NEWord.cons s p.2))) z := by
            clear ihr r hs1 hs2
            induction cobarDiff X v with
            | nil => simp [scaleZ, evalZ]
            | cons p r2 ih2 =>
              rcases p with ⟨c, w⟩
              simp only [scaleZ, List.map_cons, evalZ] at ih2 ⊢
              rw [ih2]; by_cases h : NEWord.cons s w = z <;> simp [h, Int.mul_add]
          rw [hs1, hs2, hs3, Int.mul_add, Int.mul_add]
          have hsign2 : (signZ (ssimpDeg s - 1) * d) * (signZ (ssimpDeg s - 1) * evalZ ((cobarDiff X v).map (fun p => (p.1, NEWord.cons s p.2))) z) =
              d * evalZ ((cobarDiff X v).map (fun p => (p.1, NEWord.cons s p.2))) z := by
            rw [← Int.mul_assoc, Int.mul_comm (signZ (ssimpDeg s - 1)) d, Int.mul_assoc d, signZ_mul_self, Int.mul_one]
          rw [hsign2, Int.mul_assoc]
          omega
      rw [haux (cobarDiff X u)]
      congr 2
      -- Swap double flatMap order
      have hswap : ∀ (l₁ l₂ : List (Int × CobarWord X)),
          evalZ (l₂.flatMap (fun q => l₁.map (fun p => (p.1 * q.1, p.2.append q.2)))) z =
          evalZ (l₁.flatMap (fun p => l₂.map (fun q => (p.1 * q.1, p.2.append q.2)))) z := by
        intro l₁ l₂
        induction l₁ with
        | nil =>
          induction l₂ with
          | nil => rfl
          | cons q r ihr => simp only [List.flatMap_cons, List.map_nil, List.nil_append]; exact ihr
        | cons p r1 ih1 =>
          rcases p with ⟨c, w⟩
          simp only [List.flatMap_cons, evalZ_append]
          rw [← ih1]
          clear ih1
          induction l₂ with
          | nil => simp [evalZ]
          | cons q r2 ih2 =>
            rcases q with ⟨d, v⟩
            simp only [List.flatMap_cons, List.map_cons, evalZ_append, evalZ] at ih2 ⊢
            omega
      exact hswap (cobarGenDiff X s) (cobarDiff X u)
    -- Term 2b vanishes by ih!
    have h2b : evalZ (((cobarDiff X u).flatMap (fun p => scaleZ p.1 (cobarDiff X p.2))).map
        (fun p => (p.1, NEWord.cons s p.2))) z = 0 := by
      cases z with
      | single _ => exact evalZ_map_ne _ (fun w => NEWord.cons s w) (fun m => m) _ (fun _ h => by cases h)
      | cons a z' =>
        by_cases hsa : s = a
        · subst hsa
          have h := evalZ_map_inj ((cobarDiff X u).flatMap (fun p => scaleZ p.1 (cobarDiff X p.2)))
            (fun w => NEWord.cons s w) (fun _ _ h => by cases h; rfl) 1 z'
          simp only [Int.one_mul] at h
          rw [h]; exact ih z'
        · exact evalZ_map_ne _ (fun w => NEWord.cons s w) (fun m => m) _ (fun _ h => hsa (by cases h; rfl))
    rw [h1, h1a, h2, h2b, Int.zero_add, Int.add_zero, Int.neg_mul]
    omega

private lemma cobar_stasheff (X : ReducedSSet) :
    IsAInfStasheff (barLetterDeg X) (cobarAInfOps X) := by
  intro w z
  simp only [linComp, linZero, evalZ]
  cases w with
  | single u =>
    simp only [liftCoderiv]
    have h : evalZ (((cobarAInfOps X (NEWord.single u)).map (fun p => (p.1, NEWord.single p.2))).flatMap
        (fun p => scaleZ p.1 (cobarAInfOps X p.2))) z =
        evalZ (linComp (cobarDiff X) (cobarDiff X) u) z := by
      simp only [linComp, cobarAInfOps]
      induction cobarDiff X u with
      | nil => rfl
      | cons p r ihr =>
        rcases p with ⟨c, v⟩
        simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ]
        exact congrArg _ ihr
    rw [h]; exact cobarDiff_sq X u z
  | cons u w' =>
    cases w' with
    | single v =>
      simp only [liftCoderiv, applyPrefix, deconcat, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, evalZ_append, evalZ_scaleZ, Int.one_mul]
      have h1 : evalZ (((cobarAInfOps X (NEWord.single u)).map (fun p => (p.1, NEWord.cons p.2 (NEWord.single v)))).flatMap
          (fun p => scaleZ p.1 (cobarAInfOps X p.2))) z =
          (- signZ (barLetterDeg X u)) * evalZ ((cobarDiff X u).map (fun p => (p.1, p.2.append v))) z := by
        have haux : ∀ (l : List (Int × CobarWord X)),
            (∀ p ∈ l, cobarDeg X p.2 = cobarDeg X u - 1) →
            evalZ ((l.map (fun p => (p.1, NEWord.cons p.2 (NEWord.single v)))).flatMap
              (fun p => scaleZ p.1 (cobarAInfOps X p.2))) z =
            (- signZ (barLetterDeg X u)) * evalZ (l.map (fun p => (p.1, p.2.append v))) z := by
          intro l hl; induction l with
          | nil => simp [evalZ]
          | cons p r ihr =>
            rcases p with ⟨c, u'⟩
            have hu' := hl (c, u') (List.mem_cons_self ..)
            have hsgn : signZ (barLetterDeg X u') = - signZ (barLetterDeg X u) := by
              simp only [barLetterDeg, hu']
              have : cobarDeg X u - 1 + 1 = (cobarDeg X u + 1) - 1 := by omega
              rw [this, signZ_sub_one]
            simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ]
            rw [ihr (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
            simp only [cobarAInfOps, evalZ, Int.add_zero, hsgn, Int.mul_add]
            by_cases h : u'.append v = z
            · simp only [h, ↓reduceIte]; rw [Int.mul_comm c (-signZ (barLetterDeg X u))]
            · simp [h]
        exact haux (cobarDiff X u) (cobarDiff_deg X u)
      have h2 : evalZ (((cobarDiff X v).map (fun p => (signZ (barLetterDeg X u) * p.1, NEWord.cons u (NEWord.single p.2)))).flatMap
          (fun p => scaleZ p.1 (cobarAInfOps X p.2))) z =
          evalZ ((cobarDiff X v).map (fun p => (p.1, u.append p.2))) z := by
        induction cobarDiff X v with
        | nil => rfl
        | cons p r ihr =>
          rcases p with ⟨c, v'⟩
          simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ]
          rw [ihr]
          simp only [cobarAInfOps, evalZ, Int.add_zero]
          by_cases h : u.append v' = z
          · simp only [h, ↓reduceIte]
            rw [Int.mul_comm (signZ (barLetterDeg X u)) c, Int.mul_assoc, signZ_mul_self, Int.mul_one]
          · simp [h]
      have h2' : evalZ ((((cobarAInfOps X (NEWord.single v)).map (fun p => (p.1, NEWord.single p.2))).map
          (fun p => (signZ (barLetterDeg X u) * p.1, NEWord.cons u p.2))).flatMap
          (fun p => scaleZ p.1 (cobarAInfOps X p.2))) z =
          evalZ ((cobarDiff X v).map (fun p => (p.1, u.append p.2))) z := by
        rw [List.map_map]; exact h2
      have h0 : evalZ (((cobarAInfOps X (NEWord.cons u (NEWord.single v))).map (fun p => (p.1, NEWord.single p.2))).flatMap
          (fun p => scaleZ p.1 (cobarAInfOps X p.2))) z =
          signZ (barLetterDeg X u) * evalZ (cobarDiff X (u.append v)) z := by
        simp only [cobarAInfOps, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, evalZ_scaleZ]
      rw [h0, h1, h2', cobarDiff_derivation X u v z]
      have hsgn : signZ (barLetterDeg X u) * signZ (cobarDeg X u) = -1 := by
        simp only [barLetterDeg, signZ_add_one, Int.neg_mul, signZ_mul_self]
      rw [Int.mul_add, ← Int.mul_assoc, hsgn, Int.neg_mul, Int.one_mul, Int.neg_mul]
      omega
    | cons v w'' =>
      cases w'' with
      | single t =>
        simp only [liftCoderiv, applyPrefix, deconcat, List.map_append, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.nil_append, evalZ_append, evalZ_scaleZ, Int.one_mul]
        have hlen3_zero : ∀ (l : List (Int × NEWord (CobarWord X))),
            (∀ p ∈ l, ∃ x1 x2 x3, p.2 = NEWord.cons x1 (NEWord.cons x2 (NEWord.single x3))) →
            evalZ (l.flatMap (fun p => scaleZ p.1 (cobarAInfOps X p.2))) z = 0 := by
          intro l hl; induction l with
          | nil => rfl
          | cons p r ihr =>
            rcases hl p (List.mem_cons_self ..) with ⟨x1, x2, x3, hx⟩
            simp only [List.flatMap_cons, evalZ_append, evalZ_scaleZ, hx, cobarAInfOps, evalZ, Int.mul_zero, Int.zero_add]
            exact ihr (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        have hz0 : evalZ (((cobarAInfOps X (NEWord.cons u (NEWord.cons v (NEWord.single t)))).map (fun p => (p.1, NEWord.single p.2))).flatMap
            (fun p => scaleZ p.1 (cobarAInfOps X p.2))) z = 0 := rfl
        have hz1 : evalZ (((cobarAInfOps X (NEWord.single u)).map (fun p => (p.1, NEWord.cons p.2 (NEWord.cons v (NEWord.single t))))).flatMap
            (fun p => scaleZ p.1 (cobarAInfOps X p.2))) z = 0 :=
          hlen3_zero _ (fun p hp => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact ⟨q.2, v, t, rfl⟩)
        have hz2 : evalZ ((((cobarAInfOps X (NEWord.single v)).map (fun p => (p.1, NEWord.cons p.2 (NEWord.single t)))).map
            (fun p => (signZ (barLetterDeg X u) * p.1, NEWord.cons u p.2))).flatMap
            (fun p => scaleZ p.1 (cobarAInfOps X p.2))) z = 0 :=
          hlen3_zero _ (fun p hp => by
            rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
            rcases List.mem_map.mp hq with ⟨r, _, rfl⟩
            exact ⟨u, r.2, t, rfl⟩)
        have hz3 : evalZ (((((cobarAInfOps X (NEWord.single t)).map (fun p => (p.1, NEWord.single p.2))).map
            (fun p => (signZ (barLetterDeg X v) * p.1, NEWord.cons v p.2))).map
            (fun p => (signZ (barLetterDeg X u) * p.1, NEWord.cons u p.2))).flatMap
            (fun p => scaleZ p.1 (cobarAInfOps X p.2))) z = 0 :=
          hlen3_zero _ (fun p hp => by
            rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
            rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
            rcases List.mem_map.mp hr with ⟨s, _, rfl⟩
            exact ⟨u, v, s.2, rfl⟩)
        rw [hz0, hz1, hz2, hz3]
        simp only [cobarAInfOps, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, evalZ_scaleZ, evalZ, Int.add_zero, Int.zero_add, neWord_append_assoc]
        have hdeg_uv : barLetterDeg X (u.append v) = barLetterDeg X u + barLetterDeg X v - 1 := by
          simp only [barLetterDeg, cobarDeg, neWord_deg_append]; omega
        rw [hdeg_uv, signZ_sub_one, signZ_add]
        by_cases h : u.append (v.append t) = z
        · simp only [h, ↓reduceIte]
          have h1 : signZ (barLetterDeg X u) * (- (signZ (barLetterDeg X u) * signZ (barLetterDeg X v))) =
              - signZ (barLetterDeg X v) := by
            rw [Int.mul_neg, ← Int.mul_assoc, signZ_mul_self, Int.one_mul]
          have h2 : signZ (barLetterDeg X u) * signZ (barLetterDeg X v) * signZ (barLetterDeg X u) =
              signZ (barLetterDeg X v) := by
            rw [Int.mul_comm (signZ (barLetterDeg X u)) (signZ (barLetterDeg X v)), Int.mul_assoc, signZ_mul_self, Int.mul_one]
          rw [h1, h2]; omega
        · simp [h]
      | cons t w''' =>
        -- Length ≥ 4: every term in liftCoderiv has length ≥ 3, so cobarAInfOps kills it!
        have hlen3 : ∀ (l : List (Int × NEWord (CobarWord X))),
            (∀ p ∈ l, ∃ a b c, p.2 = NEWord.cons a (NEWord.cons b c)) →
            evalZ (l.flatMap (fun p => scaleZ p.1 (cobarAInfOps X p.2))) z = 0 := by
          intro l hl; induction l with
          | nil => rfl
          | cons p r ihr =>
            rcases hl p (List.mem_cons_self ..) with ⟨a, b, c, hp⟩
            simp only [List.flatMap_cons, hp, cobarAInfOps, scaleZ, List.map_nil, List.nil_append]
            exact ihr (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        apply hlen3
        intro p hp
        -- Every term in liftCoderiv (barLetterDeg X) (cobarAInfOps X) (cons u (cons v (cons t w'''))) has length ≥ 3
        -- because cobarAInfOps X only outputs on words of length 1 or 2!
        have hcod_len : ∀ (w1 : NEWord (CobarWord X)) (a : CobarWord X) (q : Int × NEWord (CobarWord X)),
            q ∈ liftCoderiv (barLetterDeg X) (cobarAInfOps X) (NEWord.cons a w1) →
            (∃ x y, w1 = NEWord.cons x y) →
            ∃ x' y', q.2 = NEWord.cons x' y' := by
          intro w1 a q hq hw1
          rcases hw1 with ⟨x, y, rfl⟩
          simp only [liftCoderiv, applyPrefix, deconcat, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons] at hq
          rcases hq with (⟨r, hr, rfl⟩ | ⟨r, hr, r2, hr2, rfl⟩) | ⟨r, hr, rfl⟩
          · simp [cobarAInfOps] at hr
          · exact ⟨r2.2, r.2.2, rfl⟩
          · exact ⟨a, r.2, rfl⟩
        rw [liftCoderiv] at hp
        simp only [applyPrefix, deconcat, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons] at hp
        rcases hp with (⟨r, hr, rfl⟩ | ⟨r, hr, r2, hr2, rfl⟩) | ⟨r, hr, rfl⟩
        · simp [cobarAInfOps] at hr
        · rcases hr with rfl | ⟨r3, hr3, rfl⟩
          · exact ⟨r2.2, v, NEWord.cons t w''', rfl⟩
          · rcases hr3 with rfl | ⟨r4, hr4, rfl⟩
            · exact ⟨r2.2, t, w''', rfl⟩
            · simp [cobarAInfOps] at hr2
        · rcases hcod_len (NEWord.cons t w''') v r hr ⟨t, w''', rfl⟩ with ⟨x', y', hr'⟩
          exact ⟨u, x', y', by rw [hr']⟩

/-! ## Section 6: Bar-Cobar Unit, Coalgebra Map, Chain Map, and Homotopy Equivalence -/

private lemma list_flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private lemma awCoprod_deg (X : ReducedSSet) (s : SSimp X) :
    ∀ p ∈ awCoprod X s, p.2.1.1 + p.2.2.1 = s.1 ∧ 2 ≤ p.2.1.1 ∧ 2 ≤ p.2.2.1 := by
  intro p hp
  unfold awCoprod at hp
  dsimp only at hp
  rcases List.mem_flatMap.mp hp with ⟨k, _, hk⟩
  split at hk
  · rename_i hkn
    split at hk
    · rename_i a b ha hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk
      exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · cases hk
  · cases hk

private lemma barCobarUnitAux_eq (X : ReducedSSet) :
    ∀ (k₁ k₂ : Nat) (s : SSimp X), s.1 ≤ k₁ → s.1 ≤ k₂ →
      barCobarUnitAux X k₁ s = barCobarUnitAux X k₂ s := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ s hs1 _
    have h2 := ssimp_deg_ge_two s; omega
  | succ k₁ ih =>
    intro k₂ s hs1 hs2
    cases k₂ with
    | zero => have h2 := ssimp_deg_ge_two s; omega
    | succ k₂ =>
      simp only [barCobarUnitAux]
      congr 1
      apply list_flatMap_congr
      intro p hp
      have hdeg := awCoprod_deg X s p hp
      rw [ih k₂ p.2.2 (by omega) (by omega)]

private lemma barCobarUnit_unfold (X : ReducedSSet) (s : SSimp X) :
    barCobarUnit X s =
      (1, NEWord.single (NEWord.single s)) ::
      (awCoprod X s).flatMap (fun p =>
        (barCobarUnit X p.2.2).map (fun q =>
          (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2))) := by
  have h : barCobarUnit X s = barCobarUnitAux X (s.1 + 1) s :=
    barCobarUnitAux_eq X s.1 (s.1 + 1) s (Nat.le_refl _) (Nat.le_succ _)
  rw [h]; simp only [barCobarUnitAux]
  congr 1
  apply list_flatMap_congr
  intro p hp
  have hdeg := awCoprod_deg X s p hp
  rw [barCobarUnitAux_eq X s.1 p.2.2.1 p.2.2 (by omega) (Nat.le_refl _)]
  rfl

private lemma barCobarUnit_evalZ_single (X : ReducedSSet) (s : SSimp X) (u : CobarWord X) :
    evalZ (barCobarUnit X s) (NEWord.single u) =
      if NEWord.single s = u then 1 else 0 := by
  rw [barCobarUnit_unfold]
  simp only [evalZ]
  have hz : evalZ ((awCoprod X s).flatMap (fun p =>
      (barCobarUnit X p.2.2).map (fun q => (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2))))
      (NEWord.single u) = 0 := by
    induction awCoprod X s with
    | nil => rfl
    | cons p r ihr =>
      simp only [List.flatMap_cons, evalZ_append, ihr, Int.add_zero]
      exact evalZ_map_ne _ (fun w => NEWord.cons (NEWord.single p.2.1) w) _ _ (fun _ h => by cases h)
  rw [hz, Int.add_zero]
  by_cases h : NEWord.single s = u
  · subst h; simp
  · have hn : NEWord.single (NEWord.single s) ≠ NEWord.single u := fun heq => h (by cases heq; rfl)
    rw [if_neg hn, if_neg h]

private lemma barCobarUnit_evalZ_cons (X : ReducedSSet) (s : SSimp X) (u : CobarWord X) (w : NEWord (CobarWord X)) :
    evalZ (barCobarUnit X s) (NEWord.cons u w) =
      match u with
      | NEWord.single a =>
        ((awCoprod X s).map (fun p =>
          if p.2.1 = a then p.1 * evalZ (barCobarUnit X p.2.2) w else 0)).foldr (· + ·) 0
      | NEWord.cons _ _ => 0 := by
  rw [barCobarUnit_unfold]
  simp only [evalZ, reduceCtorEq, ↓reduceIte, Int.zero_add]
  cases u with
  | single a =>
    induction awCoprod X s with
    | nil => rfl
    | cons p r ihr =>
      rcases p with ⟨c, ⟨x, y⟩⟩
      simp only [List.flatMap_cons, List.map_cons, List.foldr_cons, evalZ_append, ihr]
      congr 1
      by_cases hxa : x = a
      · subst hxa
        rw [if_pos rfl]
        exact evalZ_map_inj (barCobarUnit X y) (fun v => NEWord.cons (NEWord.single x) v)
          (fun _ _ h => by cases h; rfl) c w
      · rw [if_neg hxa]
        exact evalZ_map_ne (barCobarUnit X y) (fun v => NEWord.cons (NEWord.single x) v)
          (fun d => c * d) (NEWord.cons (NEWord.single a) w) (fun _ h => hxa (by cases h; rfl))
  | cons a v =>
    induction awCoprod X s with
    | nil => rfl
    | cons p r ihr =>
      simp only [List.flatMap_cons, evalZ_append, ihr, Int.add_zero]
      exact evalZ_map_ne _ (fun q => NEWord.cons (NEWord.single p.2.1) q) _ _ (fun _ h => by cases h)

private lemma barCobarUnit_coalgMap_aux (X : ReducedSSet) :
    ∀ (n : Nat) (s : SSimp X), s.1 ≤ n →
      ∀ z : NEWord (CobarWord X) × NEWord (CobarWord X),
        evalZ (linComp deconcat (barCobarUnit X) s) z =
        evalZ (linComp (tensorBoth (barCobarUnit X) (barCobarUnit X)) (awCoprod X) s) z := by
  intro n
  induction n with
  | zero =>
    intro s hs; have := ssimp_deg_ge_two s; omega
  | succ n ih =>
    intro s hs z
    rcases z with ⟨w₁, w₂⟩
    -- Compute RHS first:
    have hRHS : evalZ (linComp (tensorBoth (barCobarUnit X) (barCobarUnit X)) (awCoprod X) s) (w₁, w₂) =
        ((awCoprod X s).map (fun p =>
          p.1 * (evalZ (barCobarUnit X p.2.1) w₁ * evalZ (barCobarUnit X p.2.2) w₂))).foldr (· + ·) 0 := by
      simp only [linComp]
      induction awCoprod X s with
      | nil => rfl
      | cons p r ihr =>
        rcases p with ⟨c, ⟨x, y⟩⟩
        simp only [List.flatMap_cons, List.map_cons, List.foldr_cons, evalZ_append, evalZ_scaleZ, ihr]
        congr 2
        -- evalZ (tensorBoth f g (x, y)) (w₁, w₂) = evalZ (f x) w₁ * evalZ (g y) w₂
        simp only [tensorBoth]
        induction barCobarUnit X x with
        | nil => simp [evalZ]
        | cons q r1 ih1 =>
          rcases q with ⟨d, u⟩
          simp only [List.flatMap_cons, evalZ_append, evalZ, ih1]
          by_cases hu : u = w₁
          · subst hu
            rw [if_pos rfl]
            have hm : evalZ ((barCobarUnit X y).map (fun q2 => (d * q2.1, (u, q2.2)))) (u, w₂) =
                d * evalZ (barCobarUnit X y) w₂ :=
              evalZ_map_inj (barCobarUnit X y) (fun v => (u, v)) (fun _ _ h => by cases h; rfl) d w₂
            rw [hm, Int.add_mul]
          · rw [if_neg hu, Int.zero_add]
            have hm : evalZ ((barCobarUnit X y).map (fun q2 => (d * q2.1, (u, q2.2)))) (w₁, w₂) = 0 :=
              evalZ_map_ne (barCobarUnit X y) (fun v => (u, v)) (fun e => d * e) (w₁, w₂) (fun _ h => hu (by cases h; rfl))
            rw [hm, Int.zero_add]
    rw [hRHS]
    -- Compute LHS by unfolding barCobarUnit X s:
    simp only [linComp]
    rw [barCobarUnit_unfold]
    simp only [List.flatMap_cons, evalZ_append, evalZ_scaleZ, deconcat, evalZ, Int.mul_zero, Int.zero_add]
    cases w₁ with
    | single u =>
      cases u with
      | single a =>
        have hLHS : evalZ (((awCoprod X s).flatMap (fun p =>
            (barCobarUnit X p.2.2).map (fun q => (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2)))).flatMap
            (fun p => scaleZ p.1 (deconcat p.2))) (NEWord.single (NEWord.single a), w₂) =
            ((awCoprod X s).map (fun p =>
              if p.2.1 = a then p.1 * evalZ (barCobarUnit X p.2.2) w₂ else 0)).foldr (· + ·) 0 := by
          induction awCoprod X s with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, ⟨x, y⟩⟩
            simp only [List.flatMap_cons, List.flatMap_append, List.map_cons, List.foldr_cons, evalZ_append, ihr]
            congr 1
            clear ihr r
            induction barCobarUnit X y with
            | nil => simp [evalZ]
            | cons q r2 ih2 =>
              rcases q with ⟨d, v⟩
              simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, deconcat, evalZ, ih2]
              have hz : evalZ ((deconcat v).map (fun p => (p.1, (NEWord.cons (NEWord.single x) p.2.1, p.2.2))))
                  (NEWord.single (NEWord.single a), w₂) = 0 :=
                evalZ_map_ne (deconcat v) (fun p => (NEWord.cons (NEWord.single x) p.1, p.2)) (fun m => m) _ (fun _ h => by cases h)
              rw [hz, Int.add_zero]
              by_cases hxa : x = a
              · subst hxa
                rw [if_pos rfl, if_pos rfl, Int.mul_add]
                by_cases hvw : v = w₂
                · subst hvw; simp [Int.mul_assoc]
                · have hn : (NEWord.single (NEWord.single x), v) ≠ (NEWord.single (NEWord.single x), w₂) :=
                    fun h => hvw (by cases h; rfl)
                  simp [hvw, hn]
              · rw [if_neg hxa, if_neg hxa]
                have hn : (NEWord.single (NEWord.single x), v) ≠ (NEWord.single (NEWord.single a), w₂) :=
                  fun h => hxa (by cases h; rfl)
                rw [if_neg hn, Int.mul_zero, Int.zero_add]
        rw [hLHS]
        congr 1
        apply List.map_congr_left
        intro p _
        rw [barCobarUnit_evalZ_single]
        by_cases h : p.2.1 = a
        · subst h; simp
        · have hn : NEWord.single p.2.1 ≠ NEWord.single a := fun heq => h (by cases heq; rfl)
          simp [h, hn]
      | cons a v =>
        have hLHS : evalZ (((awCoprod X s).flatMap (fun p =>
            (barCobarUnit X p.2.2).map (fun q => (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2)))).flatMap
            (fun p => scaleZ p.1 (deconcat p.2))) (NEWord.single (NEWord.cons a v), w₂) = 0 := by
          induction awCoprod X s with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, ⟨x, y⟩⟩
            simp only [List.flatMap_cons, List.flatMap_append, evalZ_append, ihr, Int.add_zero]
            clear ihr r
            induction barCobarUnit X y with
            | nil => rfl
            | cons q r2 ih2 =>
              rcases q with ⟨d, w⟩
              simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, deconcat, evalZ, ih2, Int.add_zero]
              have hz1 : (NEWord.single (NEWord.single x), w) ≠ (NEWord.single (NEWord.cons a v), w₂) := fun h => by cases h
              have hz2 : evalZ ((deconcat w).map (fun p => (p.1, (NEWord.cons (NEWord.single x) p.2.1, p.2.2))))
                  (NEWord.single (NEWord.cons a v), w₂) = 0 :=
                evalZ_map_ne (deconcat w) (fun p => (NEWord.cons (NEWord.single x) p.1, p.2)) (fun m => m) _ (fun _ h => by cases h)
              rw [if_neg hz1, hz2]; simp
        rw [hLHS]
        symm
        have hRHS0 : ∀ (l : List (Int × (SSimp X × SSimp X))),
            (l.map (fun p => p.1 * (evalZ (barCobarUnit X p.2.1) (NEWord.single (NEWord.cons a v)) * evalZ (barCobarUnit X p.2.2) w₂))).foldr (· + ·) 0 = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons p r ihr =>
            rw [List.map_cons, List.foldr_cons, ihr, barCobarUnit_evalZ_single]; simp
        exact hRHS0 (awCoprod X s)
    | cons u w₁' =>
      cases u with
      | single a =>
        have hLHS : evalZ (((awCoprod X s).flatMap (fun p =>
            (barCobarUnit X p.2.2).map (fun q => (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2)))).flatMap
            (fun p => scaleZ p.1 (deconcat p.2))) (NEWord.cons (NEWord.single a) w₁', w₂) =
            ((awCoprod X s).map (fun p =>
              if p.2.1 = a then p.1 * evalZ (linComp deconcat (barCobarUnit X) p.2.2) (w₁', w₂) else 0)).foldr (· + ·) 0 := by
          induction awCoprod X s with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, ⟨x, y⟩⟩
            simp only [List.flatMap_cons, List.flatMap_append, List.map_cons, List.foldr_cons, evalZ_append, ihr]
            congr 1
            clear ihr r
            simp only [linComp]
            induction barCobarUnit X y with
            | nil => simp [evalZ]
            | cons q r2 ih2 =>
              rcases q with ⟨d, v⟩
              simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, deconcat, evalZ, ih2]
              have hn0 : (NEWord.single (NEWord.single x), v) ≠ (NEWord.cons (NEWord.single a) w₁', w₂) := fun h => by cases h
              rw [if_neg hn0, Int.zero_add]
              by_cases hxa : x = a
              · subst hxa
                rw [if_pos rfl, if_pos rfl]
                have hm := evalZ_map_inj (deconcat v) (fun (p : NEWord (CobarWord X) × NEWord (CobarWord X)) => (NEWord.cons (NEWord.single x) p.1, p.2))
                  (fun p₁ p₂ h => by
                    rcases p₁ with ⟨u₁, v₁⟩; rcases p₂ with ⟨u₂, v₂⟩
                    injection h with h1 h2; injection h1 with _ h1'; subst h1' h2; rfl) 1 (w₁', w₂)
                simp only [Int.one_mul] at hm
                rw [hm, Int.mul_add, Int.mul_assoc]
              · rw [if_neg hxa, if_neg hxa]
                have hm := evalZ_map_ne (deconcat v) (fun p => (NEWord.cons (NEWord.single x) p.1, p.2))
                  (fun m => m) (NEWord.cons (NEWord.single a) w₁', w₂) (fun _ h => hxa (by cases h; rfl))
                rw [hm, Int.mul_zero, Int.zero_add]
        rw [hLHS]
        -- Apply IH to each p ∈ awCoprod X s (since p.2.2.1 ≤ n)!
        have hIH : ((awCoprod X s).map (fun p =>
            if p.2.1 = a then p.1 * evalZ (linComp deconcat (barCobarUnit X) p.2.2) (w₁', w₂) else 0)).foldr (· + ·) 0 =
            ((awCoprod X s).map (fun p =>
              if p.2.1 = a then p.1 * evalZ (linComp (tensorBoth (barCobarUnit X) (barCobarUnit X)) (awCoprod X) p.2.2) (w₁', w₂) else 0)).foldr (· + ·) 0 := by
          congr 1
          apply List.map_congr_left
          intro p hp
          have hdeg := awCoprod_deg X s p hp
          rw [ih p.2.2 (by omega)]
        rw [hIH]
        -- Now both sides are evaluated via awCoprod_coassoc X s!
        -- Express both as sums over (a, (y₁, y₂)) in (id ⊗ Δ)(Δ s) vs (Δ ⊗ id)(Δ s)!
        have hco_eval : ∀ (f : SSimp X × (SSimp X × SSimp X) → Int),
            evalZ (linComp assocProd (linComp (tensorLeft (awCoprod X)) (awCoprod X)) s) =
            evalZ (linComp (tensorRightEven (awCoprod X)) (awCoprod X) s) := by
          intro _; funext t; exact awCoprod_coassoc X s t
        -- Use evalZ_congr_flatMap with F(x, (y₁, y₂)) = if x = a then [(evalZ η(y₁) w₁' * evalZ η(y₂) w₂, ())] else []!
        let F : SSimp X × (SSimp X × SSimp X) → List (Int × Unit) :=
          fun t => if t.1 = a then [(evalZ (barCobarUnit X t.2.1) w₁' * evalZ (barCobarUnit X t.2.2) w₂, ())] else []
        have hF := evalZ_congr_flatMap F
          (linComp assocProd (linComp (tensorLeft (awCoprod X)) (awCoprod X)) s)
          (linComp (tensorRightEven (awCoprod X)) (awCoprod X) s)
          (awCoprod_coassoc X s) ()
        -- Compute LHS of hF = RHS of our goal, and RHS of hF = LHS of our goal!
        have hF_eval : ∀ (l : List (Int × (SSimp X × (SSimp X × SSimp X)))),
            evalZ (l.flatMap (fun p => scaleZ p.1 (F p.2))) () =
            (l.map (fun p => if p.2.1 = a then p.1 * (evalZ (barCobarUnit X p.2.2.1) w₁' * evalZ (barCobarUnit X p.2.2.2) w₂) else 0)).foldr (· + ·) 0 := by
          intro l; induction l with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, ⟨x, ⟨y₁, y₂⟩⟩⟩
            simp only [List.flatMap_cons, List.map_cons, List.foldr_cons, evalZ_append, evalZ_scaleZ, ihr]
            congr 1
            dsimp only [F]
            by_cases hxa : x = a
            · simp [hxa, evalZ]
            · simp [hxa, evalZ]
        rw [hF_eval, hF_eval] at hF
        have hfold_app : ∀ (l₁ l₂ : List Int), (l₁ ++ l₂).foldr (· + ·) 0 = l₁.foldr (· + ·) 0 + l₂.foldr (· + ·) 0 := by
          intro l₁ l₂; induction l₁ with
          | nil => simp
          | cons h t iht => simp only [List.cons_append, List.foldr_cons, iht, Int.add_assoc]
        -- Simplify RHS of hF (tensorRightEven):
        have hR : ((linComp (tensorRightEven (awCoprod X)) (awCoprod X) s).map
            (fun p => if p.2.1 = a then p.1 * (evalZ (barCobarUnit X p.2.2.1) w₁' * evalZ (barCobarUnit X p.2.2.2) w₂) else 0)).foldr (· + ·) 0 =
            ((awCoprod X s).map (fun p =>
              if p.2.1 = a then p.1 * evalZ (linComp (tensorBoth (barCobarUnit X) (barCobarUnit X)) (awCoprod X) p.2.2) (w₁', w₂) else 0)).foldr (· + ·) 0 := by
          simp only [linComp]
          induction awCoprod X s with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, ⟨x, y⟩⟩
            simp only [List.flatMap_cons, List.map_append, hfold_app, List.map_cons, List.foldr_cons, ihr]
            congr 1
            clear ihr r
            have htb : evalZ ((awCoprod X y).flatMap (fun p => scaleZ p.1 (tensorBoth (barCobarUnit X) (barCobarUnit X) p.2))) (w₁', w₂) =
                ((awCoprod X y).map (fun p => p.1 * (evalZ (barCobarUnit X p.2.1) w₁' * evalZ (barCobarUnit X p.2.2) w₂))).foldr (· + ·) 0 := by
              induction awCoprod X y with
              | nil => rfl
              | cons q r2 ih2 =>
                rcases q with ⟨d, ⟨y₁, y₂⟩⟩
                simp only [List.flatMap_cons, List.map_cons, List.foldr_cons, evalZ_append, evalZ_scaleZ, ih2]
                congr 2
                simp only [tensorBoth]
                induction barCobarUnit X y₁ with
                | nil => simp [evalZ]
                | cons q1 r1 ih1 =>
                  rcases q1 with ⟨e, u1⟩
                  simp only [List.flatMap_cons, evalZ_append, evalZ, ih1]
                  by_cases hu1 : u1 = w₁'
                  · subst hu1
                    rw [if_pos rfl, evalZ_map_inj (barCobarUnit X y₂) (fun v => (u1, v)) (fun _ _ h => by cases h; rfl) e w₂, Int.add_mul]
                  · rw [if_neg hu1, Int.zero_add, evalZ_map_ne (barCobarUnit X y₂) (fun v => (u1, v)) (fun m => e * m) (w₁', w₂) (fun _ h => hu1 (by cases h; rfl)), Int.zero_add]
            rw [htb]
            simp only [tensorRightEven, scaleZ, List.map_map]
            induction awCoprod X y with
            | nil => simp
            | cons q r2 ih2 =>
              rcases q with ⟨d, ⟨y₁, y₂⟩⟩
              simp only [List.map_cons, List.foldr_cons, Function.comp_apply, ih2]
              by_cases hxa : x = a
              · simp [hxa, Int.mul_add, Int.mul_assoc]
              · simp [hxa]
        -- Simplify LHS of hF (assocProd ∘ tensorLeft):
        have hL : ((linComp assocProd (linComp (tensorLeft (awCoprod X)) (awCoprod X)) s).map
            (fun p => if p.2.1 = a then p.1 * (evalZ (barCobarUnit X p.2.2.1) w₁' * evalZ (barCobarUnit X p.2.2.2) w₂) else 0)).foldr (· + ·) 0 =
            ((awCoprod X s).map (fun p =>
              p.1 * (evalZ (barCobarUnit X p.2.1) (NEWord.cons (NEWord.single a) w₁') * evalZ (barCobarUnit X p.2.2) w₂))).foldr (· + ·) 0 := by
          simp only [linComp]
          induction awCoprod X s with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, ⟨x, y⟩⟩
            simp only [List.flatMap_cons, List.flatMap_append, List.map_append, hfold_app, List.map_cons, List.foldr_cons, ihr]
            congr 1
            clear ihr r
            rw [barCobarUnit_evalZ_cons]
            simp only [tensorLeft, scaleZ, List.map_map]
            induction awCoprod X x with
            | nil => simp
            | cons q r2 ih2 =>
              rcases q with ⟨d, ⟨x₁, x₂⟩⟩
              simp only [List.map_cons, List.flatMap_cons, List.map_append, hfold_app, List.foldr_cons, Function.comp_apply]
              rw [ih2]
              by_cases hx1 : x₁ = a
              · simp [assocProd, scaleZ, hx1, Int.add_mul, Int.mul_add, Int.mul_assoc]
              · simp [assocProd, scaleZ, hx1]
        rw [hL, hR] at hF
        exact hF.symm
      | cons a v =>
        have hLHS : evalZ (((awCoprod X s).flatMap (fun p =>
            (barCobarUnit X p.2.2).map (fun q => (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2)))).flatMap
            (fun p => scaleZ p.1 (deconcat p.2))) (NEWord.cons (NEWord.cons a v) w₁', w₂) = 0 := by
          induction awCoprod X s with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, ⟨x, y⟩⟩
            simp only [List.flatMap_cons, List.flatMap_append, evalZ_append, ihr, Int.add_zero]
            clear ihr r
            induction barCobarUnit X y with
            | nil => rfl
            | cons q r2 ih2 =>
              rcases q with ⟨d, w⟩
              simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, deconcat, evalZ, ih2, Int.add_zero]
              have hz1 : (NEWord.single (NEWord.single x), w) ≠ (NEWord.cons (NEWord.cons a v) w₁', w₂) := fun h => by cases h
              have hz2 : evalZ ((deconcat w).map (fun p => (p.1, (NEWord.cons (NEWord.single x) p.2.1, p.2.2))))
                  (NEWord.cons (NEWord.cons a v) w₁', w₂) = 0 :=
                evalZ_map_ne (deconcat w) (fun p => (NEWord.cons (NEWord.single x) p.1, p.2)) (fun m => m) _ (fun _ h => by cases h)
              rw [if_neg hz1, hz2]; simp
        rw [hLHS]
        symm
        have hRHS0 : ∀ (l : List (Int × (SSimp X × SSimp X))),
            (l.map (fun p => p.1 * (evalZ (barCobarUnit X p.2.1) (NEWord.cons (NEWord.cons a v) w₁') * evalZ (barCobarUnit X p.2.2) w₂))).foldr (· + ·) 0 = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons p r ihr =>
            rw [List.map_cons, List.foldr_cons, ihr, barCobarUnit_evalZ_cons]; simp
        exact hRHS0 (awCoprod X s)

private lemma barCobarUnit_coalgMap (X : ReducedSSet) :
    LinEq (linComp deconcat (barCobarUnit X))
          (linComp (tensorBoth (barCobarUnit X) (barCobarUnit X)) (awCoprod X)) :=
  fun s z => barCobarUnit_coalgMap_aux X s.1 s (Nat.le_refl _) z


private lemma barLetterDeg_single (X : ReducedSSet) (a : SSimp X) :
    barLetterDeg X (NEWord.single a) = ssimpDeg a := by
  simp only [barLetterDeg, cobarDeg, NEWord.deg]; omega

private lemma barCobarDiff_single_single (X : ReducedSSet) (s : SSimp X) :
    barCobarDiff X (NEWord.single (NEWord.single s)) =
      (cobarGenDiff X s).map (fun p => (p.1, NEWord.single p.2)) := rfl

private lemma barCobarDiff_cons_single (X : ReducedSSet) (a : SSimp X) (w : NEWord (CobarWord X))
    (z : NEWord (CobarWord X)) :
    evalZ (barCobarDiff X (NEWord.cons (NEWord.single a) w)) z =
      evalZ ((cobarGenDiff X a).map (fun p => (p.1, NEWord.cons p.2 w))) z +
      (match w with
        | NEWord.single v => if NEWord.single (NEWord.cons a v) = z then signZ (ssimpDeg a) else 0
        | NEWord.cons v rest => if NEWord.cons (NEWord.cons a v) rest = z then signZ (ssimpDeg a) else 0) +
      signZ (ssimpDeg a) * evalZ ((barCobarDiff X w).map (fun p => (p.1, NEWord.cons (NEWord.single a) p.2))) z := by
  have htail : evalZ ((barCobarDiff X w).map (fun p => (signZ (barLetterDeg X (NEWord.single a)) * p.1, NEWord.cons (NEWord.single a) p.2))) z =
      signZ (ssimpDeg a) * evalZ ((barCobarDiff X w).map (fun p => (p.1, NEWord.cons (NEWord.single a) p.2))) z := by
    rw [barLetterDeg_single]
    induction barCobarDiff X w with
    | nil => simp [evalZ]
    | cons p r ihr =>
      rcases p with ⟨c, u⟩
      simp only [List.map_cons, evalZ, ihr]
      by_cases h : NEWord.cons (NEWord.single a) u = z <;> simp [h, Int.mul_add]
  cases w with
  | single v =>
    simp only [barCobarDiff, liftCoderiv, applyPrefix, deconcat, cobarAInfOps, cobarDiff,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      evalZ_append, evalZ, Int.add_zero, Int.one_mul, barLetterDeg_single]
    have htail' : evalZ (((cobarDiff X v).map (fun p => (p.1, NEWord.single p.2))).map
        (fun p => (signZ (ssimpDeg a) * p.1, NEWord.cons (NEWord.single a) p.2))) z =
        signZ (ssimpDeg a) * evalZ (((cobarDiff X v).map (fun p => (p.1, NEWord.single p.2))).map
          (fun p => (p.1, NEWord.cons (NEWord.single a) p.2))) z := by
      simpa only [barCobarDiff, liftCoderiv, cobarAInfOps, barLetterDeg_single] using htail
    rw [htail']; simp only [NEWord.append]
    by_cases h : NEWord.single (NEWord.cons a v) = z <;> simp [h] <;> omega
  | cons v rest =>
    rw [barCobarDiff, liftCoderiv]
    simp only [applyPrefix, deconcat,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      evalZ_append, evalZ, Int.add_zero, Int.one_mul, barLetterDeg_single]
    have hzero : evalZ (((deconcat rest).map (fun p => (p.1, (NEWord.cons (NEWord.single a) (NEWord.cons v p.2.1), p.2.2)))).flatMap
        (fun p => (cobarAInfOps X p.2.1).map
          (fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2)))) z = 0 := by
      induction deconcat rest with
      | nil => rfl
      | cons p r ihr =>
        rcases p with ⟨c, ⟨u₁, u₂⟩⟩
        simp only [List.map_cons, List.flatMap_cons, evalZ_append, cobarAInfOps, List.map_nil, evalZ, Int.zero_add]
        exact ihr
    have hzero' : evalZ ((((deconcat rest).map (fun p => (p.1, (NEWord.cons v p.2.1, p.2.2)))).map
        (fun p => (p.1, (NEWord.cons (NEWord.single a) p.2.1, p.2.2)))).flatMap
        (fun p => (cobarAInfOps X p.2.1).map
          (fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2)))) z = 0 := by
      rw [List.map_map]; exact hzero
    rw [hzero', Int.add_zero]
    have htail' : evalZ ((liftCoderiv (barLetterDeg X) (cobarAInfOps X) (NEWord.cons v rest)).map
        (fun p => (signZ (ssimpDeg a) * p.1, NEWord.cons (NEWord.single a) p.2))) z =
        signZ (ssimpDeg a) * evalZ ((liftCoderiv (barLetterDeg X) (cobarAInfOps X) (NEWord.cons v rest)).map
          (fun p => (p.1, NEWord.cons (NEWord.single a) p.2))) z := by
      simpa only [barCobarDiff, barLetterDeg_single] using htail
    rw [htail']
    simp only [cobarAInfOps, cobarDiff, List.map_cons, List.map_nil, evalZ, Int.add_zero, Int.one_mul, barLetterDeg_single, NEWord.append]
    by_cases h : NEWord.cons (NEWord.cons a v) rest = z <;> simp [h] <;> omega

private lemma barCobarUnit_chainMap_aux (X : ReducedSSet) :
    ∀ (n : Nat) (s : SSimp X), s.1 ≤ n →
      ∀ z : NEWord (CobarWord X),
        evalZ (linComp (barCobarDiff X) (barCobarUnit X) s) z =
        evalZ (linComp (barCobarUnit X) (sBoundary X) s) z := by
  intro n
  induction n with
  | zero => intro s hs; have := ssimp_deg_ge_two s; omega
  | succ n ih =>
    intro s hs z
    have hfold_app : ∀ (l₁ l₂ : List Int), (l₁ ++ l₂).foldr (· + ·) 0 = l₁.foldr (· + ·) 0 + l₂.foldr (· + ·) 0 := by
      intro l₁ l₂; induction l₁ with
      | nil => simp
      | cons h t iht => simp only [List.cons_append, List.foldr_cons, iht, Int.add_assoc]
    simp only [linComp]
    rw [barCobarUnit_unfold]
    simp only [List.flatMap_cons, evalZ_append, evalZ_scaleZ, Int.one_mul, barCobarDiff_single_single]
    cases z with
    | single u =>
      cases u with
      | single t =>
        -- z = single (single t)
        have h1 : evalZ ((cobarGenDiff X s).map (fun p => (p.1, NEWord.single p.2))) (NEWord.single (NEWord.single t)) =
            evalZ (sBoundary X s) t := by
          simp only [cobarGenDiff, List.map_append, List.map_map, evalZ_append]
          have hz : evalZ ((awCoprod X s).map ((fun p : Int × CobarWord X => (p.1, NEWord.single p.2)) ∘
              (fun p => (-signZ (ssimpDeg p.2.1) * p.1, NEWord.cons p.2.1 (NEWord.single p.2.2))))) (NEWord.single (NEWord.single t)) = 0 := by
            induction awCoprod X s with
            | nil => rfl
            | cons p r ihr => simp only [List.map_cons, Function.comp_apply, evalZ, NEWord.single.injEq, reduceCtorEq, ↓reduceIte, Int.zero_add, ihr]
          rw [hz, Int.add_zero]
          have hm := evalZ_map_inj (sBoundary X s) (fun x => NEWord.single (NEWord.single x))
            (fun _ _ h => by cases h; rfl) 1 t
          simp only [Int.one_mul] at hm; exact hm
        have h2 : evalZ (((awCoprod X s).flatMap (fun p =>
            (barCobarUnit X p.2.2).map (fun q => (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2)))).flatMap
            (fun p => scaleZ p.1 (barCobarDiff X p.2))) (NEWord.single (NEWord.single t)) = 0 := by
          induction awCoprod X s with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, ⟨x, y⟩⟩
            simp only [List.flatMap_cons, List.flatMap_append, evalZ_append, ihr, Int.add_zero]
            clear ihr r
            induction barCobarUnit X y with
            | nil => rfl
            | cons q r2 ih2 =>
              rcases q with ⟨d, v⟩
              simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, ih2, Int.add_zero]
              rw [barCobarDiff_cons_single]
              have hz1 := evalZ_map_ne (cobarGenDiff X x) (fun w => NEWord.cons w v) (fun m => m) (NEWord.single (NEWord.single t)) (fun _ h => by cases h)
              have hz3 := evalZ_map_ne (barCobarDiff X v) (fun w => NEWord.cons (NEWord.single x) w) (fun m => m) (NEWord.single (NEWord.single t)) (fun _ h => by cases h)
              rw [hz1, hz3]
              cases v <;> simp
        have hR : evalZ ((sBoundary X s).flatMap (fun p => scaleZ p.1 (barCobarUnit X p.2))) (NEWord.single (NEWord.single t)) =
            evalZ (sBoundary X s) t := by
          induction sBoundary X s with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, x⟩
            simp only [List.flatMap_cons, evalZ_append, evalZ_scaleZ, barCobarUnit_evalZ_single, evalZ, ihr]
            congr 1
            by_cases h : x = t
            · subst h; simp
            · have hn : NEWord.single x ≠ NEWord.single t := fun heq => h (by cases heq; rfl)
              simp [h, hn]
        rw [h1, h2, hR, Int.add_zero]
      | cons a v =>
        -- z = single (cons a v)
        have hR : evalZ ((sBoundary X s).flatMap (fun p => scaleZ p.1 (barCobarUnit X p.2))) (NEWord.single (NEWord.cons a v)) = 0 := by
          induction sBoundary X s with
          | nil => rfl
          | cons p r ihr =>
            simp only [List.flatMap_cons, evalZ_append, evalZ_scaleZ, barCobarUnit_evalZ_single, reduceCtorEq, ↓reduceIte, Int.mul_zero, Int.zero_add, ihr]
        rw [hR]
        cases v with
        | single b =>
          have h1 : evalZ ((cobarGenDiff X s).map (fun p => (p.1, NEWord.single p.2))) (NEWord.single (NEWord.cons a (NEWord.single b))) =
              - signZ (ssimpDeg a) * evalZ (awCoprod X s) (a, b) := by
            simp only [cobarGenDiff, List.map_append, List.map_map, evalZ_append]
            have hz : evalZ ((sBoundary X s).map ((fun p : Int × CobarWord X => (p.1, NEWord.single p.2)) ∘
                (fun p => (p.1, NEWord.single p.2)))) (NEWord.single (NEWord.cons a (NEWord.single b))) = 0 := by
              induction sBoundary X s with
              | nil => rfl
              | cons p r ihr => simp only [List.map_cons, Function.comp_apply, evalZ, NEWord.single.injEq, reduceCtorEq, ↓reduceIte, Int.zero_add, ihr]
            rw [hz, Int.zero_add]
            induction awCoprod X s with
            | nil => simp [evalZ]
            | cons p r ihr =>
              rcases p with ⟨c, ⟨x, y⟩⟩
              simp only [List.map_cons, Function.comp_apply, evalZ, ihr]
              by_cases h : x = a ∧ y = b
              · rcases h with ⟨rfl, rfl⟩; simp [Int.mul_add]
              · have hn1 : NEWord.single (NEWord.cons x (NEWord.single y)) ≠ NEWord.single (NEWord.cons a (NEWord.single b)) :=
                  fun heq => h ⟨by cases heq; rfl, by cases heq; rfl⟩
                have hn2 : (x, y) ≠ (a, b) := fun heq => h ⟨by cases heq; rfl, by cases heq; rfl⟩
                simp [hn1, hn2]
          have h2 : evalZ (((awCoprod X s).flatMap (fun p =>
              (barCobarUnit X p.2.2).map (fun q => (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2)))).flatMap
              (fun p => scaleZ p.1 (barCobarDiff X p.2))) (NEWord.single (NEWord.cons a (NEWord.single b))) =
              signZ (ssimpDeg a) * evalZ (awCoprod X s) (a, b) := by
            induction awCoprod X s with
            | nil => simp [evalZ]
            | cons p r ihr =>
              rcases p with ⟨c, ⟨x, y⟩⟩
              simp only [List.flatMap_cons, List.flatMap_append, evalZ_append, evalZ, ihr]
              have hinner : evalZ (((barCobarUnit X y).map (fun q => (c * q.1, NEWord.cons (NEWord.single x) q.2))).flatMap
                  (fun p => scaleZ p.1 (barCobarDiff X p.2))) (NEWord.single (NEWord.cons a (NEWord.single b))) =
                  if x = a ∧ y = b then signZ (ssimpDeg a) * c else 0 := by
                clear ihr r
                have hstep : ∀ (l : List (Int × NEWord (CobarWord X))),
                    evalZ ((l.map (fun q => (c * q.1, NEWord.cons (NEWord.single x) q.2))).flatMap
                      (fun p => scaleZ p.1 (barCobarDiff X p.2))) (NEWord.single (NEWord.cons a (NEWord.single b))) =
                    if x = a then (c * signZ (ssimpDeg a)) * evalZ l (NEWord.single (NEWord.single b)) else 0 := by
                  intro l; induction l with
                  | nil => simp [evalZ]
                  | cons q r2 ih2 =>
                    rcases q with ⟨d, w⟩
                    simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, ih2, evalZ]
                    rw [barCobarDiff_cons_single]
                    have hz1 := evalZ_map_ne (cobarGenDiff X x) (fun u => NEWord.cons u w) (fun m => m) (NEWord.single (NEWord.cons a (NEWord.single b))) (fun _ h => by cases h)
                    have hz3 := evalZ_map_ne (barCobarDiff X w) (fun u => NEWord.cons (NEWord.single x) u) (fun m => m) (NEWord.single (NEWord.cons a (NEWord.single b))) (fun _ h => by cases h)
                    rw [hz1, hz3, Int.zero_add, Int.mul_zero, Int.add_zero]
                    cases w with
                    | single u =>
                      by_cases hxa : x = a
                      · subst hxa
                        rw [if_pos rfl]
                        by_cases hub : u = NEWord.single b
                        · subst hub
                          simp only [↓reduceIte, Int.mul_add]
                          congr 1; rw [Int.mul_assoc, Int.mul_comm d (signZ (ssimpDeg x)), ← Int.mul_assoc]
                        · have hn1 : NEWord.single (NEWord.cons x u) ≠ NEWord.single (NEWord.cons x (NEWord.single b)) :=
                            fun h => hub (by cases h; rfl)
                          have hn2 : NEWord.single u ≠ NEWord.single (NEWord.single b) :=
                            fun h => hub (by cases h; rfl)
                          simp [hn1, hn2]
                      · rw [if_neg hxa]
                        have hn : NEWord.single (NEWord.cons x u) ≠ NEWord.single (NEWord.cons a (NEWord.single b)) :=
                          fun h => hxa (by cases h; rfl)
                        simp [hn, hxa]
                    | cons u rest =>
                      by_cases hxa : x = a <;> simp [hxa]
                rw [hstep (barCobarUnit X y), barCobarUnit_evalZ_single]
                by_cases h : x = a ∧ y = b
                · rcases h with ⟨rfl, rfl⟩
                  simp only [↓reduceIte, Int.mul_one, and_self]; exact Int.mul_comm c (signZ (ssimpDeg x))
                · by_cases hxa : x = a
                  · subst hxa
                    have hyb : y ≠ b := fun heq => h ⟨rfl, heq⟩
                    have hn : NEWord.single y ≠ NEWord.single b := fun heq => hyb (by cases heq; rfl)
                    simp [h, hn, hyb]
                  · simp [h, hxa]
              rw [hinner]
              by_cases h : x = a ∧ y = b
              · rcases h with ⟨rfl, rfl⟩; simp only [↓reduceIte, and_self, Int.mul_add]
              · have hn : (x, y) ≠ (a, b) := fun heq => h ⟨by cases heq; rfl, by cases heq; rfl⟩
                rw [if_neg h, if_neg hn, Int.zero_add, Int.zero_add]
          rw [h1, h2, Int.neg_mul]; omega
        | cons b v' =>
          have h1 : evalZ ((cobarGenDiff X s).map (fun p => (p.1, NEWord.single p.2))) (NEWord.single (NEWord.cons a (NEWord.cons b v'))) = 0 := by
            simp only [cobarGenDiff, List.map_append, List.map_map, evalZ_append]
            have hz1 : evalZ ((sBoundary X s).map ((fun p : Int × CobarWord X => (p.1, NEWord.single p.2)) ∘ (fun p => (p.1, NEWord.single p.2)))) (NEWord.single (NEWord.cons a (NEWord.cons b v'))) = 0 := by
              induction sBoundary X s with | nil => rfl | cons p r ihr => simp only [List.map_cons, Function.comp_apply, evalZ, NEWord.single.injEq, reduceCtorEq, ↓reduceIte, Int.zero_add, ihr]
            have hz2 : evalZ ((awCoprod X s).map ((fun p : Int × CobarWord X => (p.1, NEWord.single p.2)) ∘ (fun p => (-signZ (ssimpDeg p.2.1) * p.1, NEWord.cons p.2.1 (NEWord.single p.2.2))))) (NEWord.single (NEWord.cons a (NEWord.cons b v'))) = 0 := by
              induction awCoprod X s with | nil => rfl | cons p r ihr => simp only [List.map_cons, Function.comp_apply, evalZ, NEWord.single.injEq, NEWord.cons.injEq, reduceCtorEq, and_false, ↓reduceIte, Int.zero_add, ihr]
            rw [hz1, hz2]; rfl
          have h2 : evalZ (((awCoprod X s).flatMap (fun p =>
              (barCobarUnit X p.2.2).map (fun q => (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2)))).flatMap
              (fun p => scaleZ p.1 (barCobarDiff X p.2))) (NEWord.single (NEWord.cons a (NEWord.cons b v'))) = 0 := by
            induction awCoprod X s with
            | nil => rfl
            | cons p r ihr =>
              rcases p with ⟨c, ⟨x, y⟩⟩
              simp only [List.flatMap_cons, List.flatMap_append, evalZ_append, ihr, Int.add_zero]
              clear ihr r
              have hstep : ∀ (l : List (Int × NEWord (CobarWord X))),
                  evalZ ((l.map (fun q => (c * q.1, NEWord.cons (NEWord.single x) q.2))).flatMap
                    (fun p => scaleZ p.1 (barCobarDiff X p.2))) (NEWord.single (NEWord.cons a (NEWord.cons b v'))) =
                  if x = a then (c * signZ (ssimpDeg a)) * evalZ l (NEWord.single (NEWord.cons b v')) else 0 := by
                intro l; induction l with
                | nil => simp [evalZ]
                | cons q r2 ih2 =>
                  rcases q with ⟨d, w⟩
                  simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, ih2, evalZ]
                  rw [barCobarDiff_cons_single]
                  have hz1 := evalZ_map_ne (cobarGenDiff X x) (fun u => NEWord.cons u w) (fun m => m) (NEWord.single (NEWord.cons a (NEWord.cons b v'))) (fun _ h => by cases h)
                  have hz3 := evalZ_map_ne (barCobarDiff X w) (fun u => NEWord.cons (NEWord.single x) u) (fun m => m) (NEWord.single (NEWord.cons a (NEWord.cons b v'))) (fun _ h => by cases h)
                  rw [hz1, hz3, Int.zero_add, Int.mul_zero, Int.add_zero]
                  cases w with
                  | single u =>
                    by_cases hxa : x = a
                    · subst hxa
                      rw [if_pos rfl]
                      by_cases hub : u = NEWord.cons b v'
                      · subst hub
                        simp only [↓reduceIte, Int.mul_add]
                        congr 1; rw [Int.mul_assoc, Int.mul_comm d (signZ (ssimpDeg x)), ← Int.mul_assoc]
                      · have hn1 : NEWord.single (NEWord.cons x u) ≠ NEWord.single (NEWord.cons x (NEWord.cons b v')) :=
                          fun h => hub (by cases h; rfl)
                        have hn2 : NEWord.single u ≠ NEWord.single (NEWord.cons b v') :=
                          fun h => hub (by cases h; rfl)
                        simp [hn1, hn2]
                    · rw [if_neg hxa]
                      have hn : NEWord.single (NEWord.cons x u) ≠ NEWord.single (NEWord.cons a (NEWord.cons b v')) :=
                        fun h => hxa (by cases h; rfl)
                      simp [hn, hxa]
                  | cons u rest => by_cases hxa : x = a <;> simp [hxa]
              rw [hstep (barCobarUnit X y), barCobarUnit_evalZ_single]; simp
          rw [h1, h2]; rfl
    | cons u w' =>
      -- z = cons u w': first term (from single (single s)) is 0!
      have h1 : evalZ ((cobarGenDiff X s).map (fun p => (p.1, NEWord.single p.2))) (NEWord.cons u w') = 0 :=
        evalZ_map_ne _ NEWord.single (fun m => m) _ (fun _ h => by cases h)
      rw [h1, Int.zero_add]
      cases u with
      | single a =>
        -- z = cons (single a) w': uses awCoprod_leibniz X s and IH!
        have hLHS : evalZ (((awCoprod X s).flatMap (fun p =>
            (barCobarUnit X p.2.2).map (fun q => (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2)))).flatMap
            (fun p => scaleZ p.1 (barCobarDiff X p.2))) (NEWord.cons (NEWord.single a) w') =
            ((awCoprod X s).map (fun p =>
              p.1 * (evalZ (sBoundary X p.2.1) a * evalZ (barCobarUnit X p.2.2) w' +
                     (if p.2.1 = a then signZ (ssimpDeg a) * evalZ (linComp (barCobarDiff X) (barCobarUnit X) p.2.2) w' else 0)))).foldr (· + ·) 0 := by
          induction awCoprod X s with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, ⟨x, y⟩⟩
            simp only [List.flatMap_cons, List.flatMap_append, List.map_cons, List.foldr_cons, evalZ_append, ihr]
            congr 1
            clear ihr r
            simp only [linComp]
            induction barCobarUnit X y with
            | nil => simp [evalZ]
            | cons q r2 ih2 =>
              rcases q with ⟨d, v⟩
              simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, evalZ, ih2]
              rw [barCobarDiff_cons_single]
              have hm2 : (match v with
                  | NEWord.single v1 => if NEWord.single (NEWord.cons x v1) = NEWord.cons (NEWord.single a) w' then signZ (ssimpDeg x) else 0
                  | NEWord.cons v1 rest => if NEWord.cons (NEWord.cons x v1) rest = NEWord.cons (NEWord.single a) w' then signZ (ssimpDeg x) else 0) = 0 := by
                cases v <;> simp
              rw [hm2, Int.add_zero]
              have hm1 : evalZ ((cobarGenDiff X x).map (fun p => (p.1, NEWord.cons p.2 v))) (NEWord.cons (NEWord.single a) w') =
                  if v = w' then evalZ (sBoundary X x) a else 0 := by
                simp only [cobarGenDiff, List.map_append, List.map_map, evalZ_append]
                have hz : evalZ ((awCoprod X x).map ((fun p : Int × CobarWord X => (p.1, NEWord.cons p.2 v)) ∘
                    (fun p => (-signZ (ssimpDeg p.2.1) * p.1, NEWord.cons p.2.1 (NEWord.single p.2.2))))) (NEWord.cons (NEWord.single a) w') = 0 := by
                  clear ih2 r2
                  induction awCoprod X x with
                  | nil => rfl
                  | cons p2 r3 ih3 => simp only [List.map_cons, Function.comp_apply, evalZ, NEWord.cons.injEq, reduceCtorEq, false_and, ↓reduceIte, Int.zero_add, ih3]
                rw [hz, Int.add_zero]
                clear ih2 r2 hz
                induction sBoundary X x with
                | nil => simp [evalZ]
                | cons p2 r3 ih3 =>
                  rcases p2 with ⟨e, x'⟩
                  simp only [List.map_cons, Function.comp_apply, evalZ, ih3]
                  by_cases hv : v = w'
                  · subst hv
                    rw [if_pos rfl]
                    by_cases hx' : x' = a
                    · subst hx'; simp
                    · have hn : NEWord.cons (NEWord.single x') v ≠ NEWord.cons (NEWord.single a) v :=
                        fun h => hx' (by cases h; rfl)
                      simp [hx', hn]
                  · rw [if_neg hv]
                    have hn : NEWord.cons (NEWord.single x') v ≠ NEWord.cons (NEWord.single a) w' :=
                      fun h => hv (by cases h; rfl)
                    simp [hn, hv]
              have hm3 : evalZ ((barCobarDiff X v).map (fun p => (p.1, NEWord.cons (NEWord.single x) p.2))) (NEWord.cons (NEWord.single a) w') =
                  if x = a then evalZ (barCobarDiff X v) w' else 0 := by
                by_cases hxa : x = a
                · subst hxa
                  rw [if_pos rfl]
                  have h := evalZ_map_inj (barCobarDiff X v) (fun u => NEWord.cons (NEWord.single x) u)
                    (fun _ _ h => by cases h; rfl) 1 w'
                  simpa using h
                · rw [if_neg hxa]
                  exact evalZ_map_ne (barCobarDiff X v) (fun u => NEWord.cons (NEWord.single x) u) (fun m => m)
                    (NEWord.cons (NEWord.single a) w') (fun _ h => hxa (by cases h; rfl))
              rw [hm1, hm3]
              by_cases hxa : x = a <;> by_cases hv : v = w'
              · subst hxa; subst hv
                simp only [↓reduceIte, Int.mul_add, Int.add_mul, Int.mul_assoc]
                have hcomm1 : c * (evalZ (sBoundary X x) x * d) = c * (d * evalZ (sBoundary X x) x) := by
                  rw [Int.mul_comm (evalZ (sBoundary X x) x) d]
                have hcomm2 : c * (d * (signZ (ssimpDeg x) * evalZ (barCobarDiff X v) v)) =
                    c * (signZ (ssimpDeg x) * (d * evalZ (barCobarDiff X v) v)) := by
                  congr 1; rw [← Int.mul_assoc, Int.mul_comm d (signZ (ssimpDeg x)), Int.mul_assoc]
                rw [hcomm1, hcomm2]; omega
              · subst hxa
                simp only [hv, ↓reduceIte, Int.zero_add, Int.mul_zero, Int.mul_add, Int.mul_assoc]
                have hcomm : c * (d * (signZ (ssimpDeg x) * evalZ (barCobarDiff X v) w')) =
                    c * (signZ (ssimpDeg x) * (d * evalZ (barCobarDiff X v) w')) := by
                  congr 1; rw [← Int.mul_assoc, Int.mul_comm d (signZ (ssimpDeg x)), Int.mul_assoc]
                rw [hcomm]; omega
              · subst hv
                simp only [hxa, ↓reduceIte, Int.mul_zero, Int.add_zero, Int.mul_add, Int.add_mul, Int.mul_assoc]
                rw [Int.mul_comm (evalZ (sBoundary X x) a) d]
              · simp only [hxa, hv, ↓reduceIte, Int.mul_zero, Int.zero_add, Int.add_zero]
        rw [hLHS]
        -- Apply IH to p.2.2 in awCoprod X s:
        have hIH : ((awCoprod X s).map (fun p =>
            p.1 * (evalZ (sBoundary X p.2.1) a * evalZ (barCobarUnit X p.2.2) w' +
                   (if p.2.1 = a then signZ (ssimpDeg a) * evalZ (linComp (barCobarDiff X) (barCobarUnit X) p.2.2) w' else 0)))).foldr (· + ·) 0 =
            ((awCoprod X s).map (fun p =>
              p.1 * (evalZ (sBoundary X p.2.1) a * evalZ (barCobarUnit X p.2.2) w' +
                     (if p.2.1 = a then signZ (ssimpDeg a) * evalZ (linComp (barCobarUnit X) (sBoundary X) p.2.2) w' else 0)))).foldr (· + ·) 0 := by
          congr 1
          apply List.map_congr_left
          intro p hp
          have hdeg := awCoprod_deg X s p hp
          rw [ih p.2.2 (by omega)]
        rw [hIH]
        -- Use evalZ_congr_flatMap with F(x, y) = if x = a then [(evalZ (barCobarUnit X y) w', ())] else [] on awCoprod_leibniz X s!
        let F : SSimp X × SSimp X → List (Int × Unit) :=
          fun t => if t.1 = a then [(evalZ (barCobarUnit X t.2) w', ())] else []
        have hF := evalZ_congr_flatMap F
          (linComp (awCoprod X) (sBoundary X) s)
          (linAdd (linComp (tensorLeft (sBoundary X)) (awCoprod X))
                  (linComp (tensorRight ssimpDeg (sBoundary X)) (awCoprod X)) s)
          (awCoprod_leibniz X s) ()
        have hF_eval : ∀ (l : List (Int × (SSimp X × SSimp X))),
            evalZ (l.flatMap (fun p => scaleZ p.1 (F p.2))) () =
            (l.map (fun p => if p.2.1 = a then p.1 * evalZ (barCobarUnit X p.2.2) w' else 0)).foldr (· + ·) 0 := by
          intro l; induction l with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, ⟨x, y⟩⟩
            simp only [List.flatMap_cons, List.map_cons, List.foldr_cons, evalZ_append, evalZ_scaleZ, ihr]
            congr 1; dsimp only [F]
            by_cases hxa : x = a <;> simp [hxa, evalZ]
        rw [hF_eval, hF_eval] at hF
        -- LHS of hF = evalZ (linComp barCobarUnit sBoundary s) (cons (single a) w'):
        have hFL : ((linComp (awCoprod X) (sBoundary X) s).map (fun p => if p.2.1 = a then p.1 * evalZ (barCobarUnit X p.2.2) w' else 0)).foldr (· + ·) 0 =
            evalZ ((sBoundary X s).flatMap (fun p => scaleZ p.1 (barCobarUnit X p.2))) (NEWord.cons (NEWord.single a) w') := by
          simp only [linComp]
          induction sBoundary X s with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, x⟩
            simp only [List.flatMap_cons, List.map_append, hfold_app, evalZ_append, evalZ_scaleZ, barCobarUnit_evalZ_cons, ihr]
            congr 1
            clear ihr r
            simp only [scaleZ, List.map_map]
            induction awCoprod X x with
            | nil => simp
            | cons q r2 ih2 =>
              rcases q with ⟨d, ⟨x₁, x₂⟩⟩
              simp only [List.map_cons, List.foldr_cons, Function.comp_apply, ih2]
              by_cases hx1 : x₁ = a <;> simp [hx1, Int.mul_add, Int.mul_assoc]
        -- RHS of hF = our LHS!
        have hFR : ((linAdd (linComp (tensorLeft (sBoundary X)) (awCoprod X))
            (linComp (tensorRight ssimpDeg (sBoundary X)) (awCoprod X)) s).map
            (fun p => if p.2.1 = a then p.1 * evalZ (barCobarUnit X p.2.2) w' else 0)).foldr (· + ·) 0 =
            ((awCoprod X s).map (fun p =>
              p.1 * (evalZ (sBoundary X p.2.1) a * evalZ (barCobarUnit X p.2.2) w' +
                     (if p.2.1 = a then signZ (ssimpDeg a) * evalZ (linComp (barCobarUnit X) (sBoundary X) p.2.2) w' else 0)))).foldr (· + ·) 0 := by
          simp only [linAdd, linComp, List.map_append, hfold_app]
          have hFR1 : (((awCoprod X s).flatMap (fun p => scaleZ p.1 (tensorLeft (sBoundary X) p.2))).map
              (fun p => if p.2.1 = a then p.1 * evalZ (barCobarUnit X p.2.2) w' else 0)).foldr (· + ·) 0 =
              ((awCoprod X s).map (fun p => p.1 * (evalZ (sBoundary X p.2.1) a * evalZ (barCobarUnit X p.2.2) w'))).foldr (· + ·) 0 := by
            induction awCoprod X s with
            | nil => rfl
            | cons p r ihr =>
              rcases p with ⟨c, ⟨x, y⟩⟩
              simp only [List.flatMap_cons, List.map_append, hfold_app, List.map_cons, List.foldr_cons, ihr]
              congr 1; clear ihr r
              simp only [tensorLeft, scaleZ, List.map_map]
              induction sBoundary X x with
              | nil => simp [evalZ]
              | cons q r2 ih2 =>
                rcases q with ⟨d, x'⟩
                simp only [List.map_cons, List.foldr_cons, Function.comp_apply, evalZ, ih2]
                by_cases hx' : x' = a <;> simp [hx', Int.add_mul, Int.mul_add, Int.mul_assoc]
          have hFR2 : (((awCoprod X s).flatMap (fun p => scaleZ p.1 (tensorRight ssimpDeg (sBoundary X) p.2))).map
              (fun p => if p.2.1 = a then p.1 * evalZ (barCobarUnit X p.2.2) w' else 0)).foldr (· + ·) 0 =
              ((awCoprod X s).map (fun p =>
                if p.2.1 = a then p.1 * (signZ (ssimpDeg a) * evalZ ((sBoundary X p.2.2).flatMap (fun q => scaleZ q.1 (barCobarUnit X q.2))) w') else 0)).foldr (· + ·) 0 := by
            induction awCoprod X s with
            | nil => rfl
            | cons p r ihr =>
              rcases p with ⟨c, ⟨x, y⟩⟩
              simp only [List.flatMap_cons, List.map_append, hfold_app, List.map_cons, List.foldr_cons, ihr]
              congr 1; clear ihr r
              simp only [tensorRight, scaleZ, List.map_map]
              induction sBoundary X y with
              | nil => simp [evalZ]
              | cons q r2 ih2 =>
                rcases q with ⟨d, y'⟩
                simp only [List.map_cons, List.flatMap_cons, List.foldr_cons, Function.comp_apply, evalZ_append, ih2]
                have hsc : evalZ ((barCobarUnit X y').map (fun p => (d * p.1, p.2))) w' = d * evalZ (barCobarUnit X y') w' :=
                  evalZ_scaleZ d (barCobarUnit X y') w'
                rw [hsc]
                by_cases hxa : x = a
                · subst hxa
                  simp only [↓reduceIte, Int.mul_add, Int.mul_assoc]
                · simp [hxa]
          rw [hFR1, hFR2]
          clear hFR1 hFR2
          induction awCoprod X s with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, ⟨x, y⟩⟩
            simp only [List.map_cons, List.foldr_cons]
            rw [← ihr]
            by_cases hxa : x = a
            · subst hxa; simp only [↓reduceIte, Int.mul_add, linComp]; omega
            · simp only [hxa, ↓reduceIte, Int.add_zero, Int.zero_add]; omega
        rw [hFL, hFR] at hF
        exact hF.symm
      | cons a v =>
        -- z = cons (cons a v) w': RHS is 0!
        have hR : evalZ ((sBoundary X s).flatMap (fun p => scaleZ p.1 (barCobarUnit X p.2))) (NEWord.cons (NEWord.cons a v) w') = 0 := by
          induction sBoundary X s with
          | nil => rfl
          | cons p r ihr =>
            simp only [List.flatMap_cons, evalZ_append, evalZ_scaleZ, barCobarUnit_evalZ_cons, Int.mul_zero, Int.zero_add, ihr]
        rw [hR]
        cases v with
        | single b =>
          -- Uses awCoprod_coassoc X s!
          have hLHS : evalZ (((awCoprod X s).flatMap (fun p =>
              (barCobarUnit X p.2.2).map (fun q => (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2)))).flatMap
              (fun p => scaleZ p.1 (barCobarDiff X p.2))) (NEWord.cons (NEWord.cons a (NEWord.single b)) w') =
              signZ (ssimpDeg a) *
                (((awCoprod X s).map (fun p =>
                    if p.2.1 = a then p.1 * evalZ (barCobarUnit X p.2.2) (NEWord.cons (NEWord.single b) w') else 0)).foldr (· + ·) 0 -
                 ((awCoprod X s).map (fun p =>
                    p.1 * (evalZ (awCoprod X p.2.1) (a, b) * evalZ (barCobarUnit X p.2.2) w'))).foldr (· + ·) 0) := by
            induction awCoprod X s with
            | nil => simp [evalZ]
            | cons p r ihr =>
              rcases p with ⟨c, ⟨x, y⟩⟩
              simp only [List.flatMap_cons, List.flatMap_append, List.map_cons, List.foldr_cons, evalZ_append, ihr]
              have hinner : evalZ (((barCobarUnit X y).map (fun q => (c * q.1, NEWord.cons (NEWord.single x) q.2))).flatMap
                  (fun p => scaleZ p.1 (barCobarDiff X p.2))) (NEWord.cons (NEWord.cons a (NEWord.single b)) w') =
                  signZ (ssimpDeg a) *
                    ((if x = a then c * evalZ (barCobarUnit X y) (NEWord.cons (NEWord.single b) w') else 0) -
                     c * (evalZ (awCoprod X x) (a, b) * evalZ (barCobarUnit X y) w')) := by
                clear ihr r
                induction barCobarUnit X y with
                | nil => simp [evalZ]
                | cons q r2 ih2 =>
                  rcases q with ⟨d, w⟩
                  simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, evalZ, ih2]
                  rw [barCobarDiff_cons_single]
                  have hz3 := evalZ_map_ne (barCobarDiff X w) (fun u => NEWord.cons (NEWord.single x) u) (fun m => m)
                    (NEWord.cons (NEWord.cons a (NEWord.single b)) w') (fun _ h => by cases h)
                  rw [hz3, Int.mul_zero, Int.add_zero]
                  have hm1 : evalZ ((cobarGenDiff X x).map (fun p => (p.1, NEWord.cons p.2 w))) (NEWord.cons (NEWord.cons a (NEWord.single b)) w') =
                      if w = w' then - signZ (ssimpDeg a) * evalZ (awCoprod X x) (a, b) else 0 := by
                    simp only [cobarGenDiff, List.map_append, List.map_map, evalZ_append]
                    have hz : evalZ ((sBoundary X x).map ((fun p : Int × CobarWord X => (p.1, NEWord.cons p.2 w)) ∘ (fun p => (p.1, NEWord.single p.2)))) (NEWord.cons (NEWord.cons a (NEWord.single b)) w') = 0 := by
                      clear ih2 r2; induction sBoundary X x with | nil => rfl | cons p2 r3 ih3 => simp only [List.map_cons, Function.comp_apply, evalZ, NEWord.cons.injEq, reduceCtorEq, false_and, ↓reduceIte, Int.zero_add, ih3]
                    rw [hz, Int.zero_add]; clear ih2 r2 hz
                    induction awCoprod X x with
                    | nil => simp [evalZ]
                    | cons p2 r3 ih3 =>
                      rcases p2 with ⟨e, ⟨x₁, x₂⟩⟩
                      simp only [List.map_cons, Function.comp_apply, evalZ, ih3]
                      by_cases hw : w = w'
                      · subst hw
                        rw [if_pos rfl]
                        by_cases hx12 : x₁ = a ∧ x₂ = b
                        · rcases hx12 with ⟨rfl, rfl⟩; simp [Int.mul_add]
                        · have hn1 : NEWord.cons (NEWord.cons x₁ (NEWord.single x₂)) w ≠ NEWord.cons (NEWord.cons a (NEWord.single b)) w :=
                            fun h => hx12 ⟨by cases h; rfl, by cases h; rfl⟩
                          have hn2 : (x₁, x₂) ≠ (a, b) := fun h => hx12 ⟨by cases h; rfl, by cases h; rfl⟩
                          simp [hn1, hn2]
                      · rw [if_neg hw]
                        have hn : NEWord.cons (NEWord.cons x₁ (NEWord.single x₂)) w ≠ NEWord.cons (NEWord.cons a (NEWord.single b)) w' :=
                          fun h => hw (by cases h; rfl)
                        simp [hn, hw]
                  rw [hm1]
                  have hm2 : (match w with
                      | NEWord.single v1 => if NEWord.single (NEWord.cons x v1) = NEWord.cons (NEWord.cons a (NEWord.single b)) w' then signZ (ssimpDeg x) else 0
                      | NEWord.cons v1 rest => if NEWord.cons (NEWord.cons x v1) rest = NEWord.cons (NEWord.cons a (NEWord.single b)) w' then signZ (ssimpDeg x) else 0) =
                      if x = a ∧ w = NEWord.cons (NEWord.single b) w' then signZ (ssimpDeg a) else 0 := by
                    cases w with
                    | single v1 => simp
                    | cons v1 rest =>
                      by_cases h : x = a ∧ NEWord.cons v1 rest = NEWord.cons (NEWord.single b) w'
                      · rcases h with ⟨rfl, heq⟩; injection heq with h1 h2; subst h1 h2; simp
                      · have hn : NEWord.cons (NEWord.cons x v1) rest ≠ NEWord.cons (NEWord.cons a (NEWord.single b)) w' :=
                          fun heq => h ⟨by cases heq; rfl, by cases heq; rfl⟩
                        dsimp only; rw [if_neg hn, if_neg h]
                  rw [hm2]
                  have hne' : NEWord.cons (NEWord.single b) w' ≠ w' := by
                    intro heq; induction w' with
                    | single _ => cases heq
                    | cons _ _ ihw => cases heq
                  by_cases hxa : x = a <;> by_cases hw1 : w = NEWord.cons (NEWord.single b) w' <;> by_cases hw2 : w = w'
                  · exact absurd (hw1.symm.trans hw2) hne'
                  · subst hxa; subst hw1
                    simp only [hne', ↓reduceIte, and_self, Int.zero_add, Int.mul_add, Int.mul_sub, Int.mul_assoc]
                    have hcomm : c * (d * signZ (ssimpDeg x)) = signZ (ssimpDeg x) * (c * d) := by
                      rw [Int.mul_comm d (signZ (ssimpDeg x)), ← Int.mul_assoc, Int.mul_comm c (signZ (ssimpDeg x)), Int.mul_assoc]
                    rw [hcomm]; omega
                  · subst hxa; subst hw2
                    simp only [hw1, ↓reduceIte, and_false, Int.add_zero, Int.zero_add, Int.mul_add, Int.add_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.mul_assoc]
                    have hcomm : c * (d * (signZ (ssimpDeg x) * evalZ (awCoprod X x) (x, b))) =
                        signZ (ssimpDeg x) * (c * (evalZ (awCoprod X x) (x, b) * d)) := by
                      rw [Int.mul_comm (evalZ (awCoprod X x) (x, b)) d, ← Int.mul_assoc, ← Int.mul_assoc,
                          Int.mul_comm (c * d) (signZ (ssimpDeg x)), Int.mul_assoc, Int.mul_assoc]
                    rw [hcomm]; omega
                  · subst hxa; simp only [hw1, hw2, ↓reduceIte, and_false, Int.zero_add, Int.mul_zero]
                  · exact absurd (hw1.symm.trans hw2) hne'
                  · subst hw1; simp only [hxa, hne', ↓reduceIte, false_and, Int.zero_add, Int.mul_zero]
                  · subst hw2
                    simp only [hxa, hw1, ↓reduceIte, false_and, Int.add_zero, Int.zero_add, Int.mul_add, Int.add_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.mul_assoc]
                    have hcomm : c * (d * (signZ (ssimpDeg a) * evalZ (awCoprod X x) (a, b))) =
                        signZ (ssimpDeg a) * (c * (evalZ (awCoprod X x) (a, b) * d)) := by
                      rw [Int.mul_comm (evalZ (awCoprod X x) (a, b)) d, ← Int.mul_assoc, ← Int.mul_assoc,
                          Int.mul_comm (c * d) (signZ (ssimpDeg a)), Int.mul_assoc, Int.mul_assoc]
                    rw [hcomm]; omega
                  · simp only [hxa, hw1, hw2, ↓reduceIte, false_and, Int.zero_add, Int.mul_zero]
              rw [hinner]
              simp only [Int.mul_sub, Int.mul_add]; omega
          rw [hLHS]
          -- Now prove the difference is 0 by awCoprod_coassoc X s!
          let F : SSimp X × (SSimp X × SSimp X) → List (Int × Unit) :=
            fun t => if t.1 = a ∧ t.2.1 = b then [(evalZ (barCobarUnit X t.2.2) w', ())] else []
          have hF := evalZ_congr_flatMap F
            (linComp assocProd (linComp (tensorLeft (awCoprod X)) (awCoprod X)) s)
            (linComp (tensorRightEven (awCoprod X)) (awCoprod X) s)
            (awCoprod_coassoc X s) ()
          have hF_eval : ∀ (l : List (Int × (SSimp X × (SSimp X × SSimp X)))),
              evalZ (l.flatMap (fun p => scaleZ p.1 (F p.2))) () =
              (l.map (fun p => if p.2.1 = a ∧ p.2.2.1 = b then p.1 * evalZ (barCobarUnit X p.2.2.2) w' else 0)).foldr (· + ·) 0 := by
            intro l; induction l with
            | nil => rfl
            | cons p r ihr =>
              rcases p with ⟨c, ⟨x, ⟨y, z⟩⟩⟩
              simp only [List.flatMap_cons, List.map_cons, List.foldr_cons, evalZ_append, evalZ_scaleZ, ihr]
              congr 1; dsimp only [F]
              by_cases h : x = a ∧ y = b <;> simp [h, evalZ]
          rw [hF_eval, hF_eval] at hF
          have hFL : ((linComp assocProd (linComp (tensorLeft (awCoprod X)) (awCoprod X)) s).map
              (fun p => if p.2.1 = a ∧ p.2.2.1 = b then p.1 * evalZ (barCobarUnit X p.2.2.2) w' else 0)).foldr (· + ·) 0 =
              ((awCoprod X s).map (fun p => p.1 * (evalZ (awCoprod X p.2.1) (a, b) * evalZ (barCobarUnit X p.2.2) w'))).foldr (· + ·) 0 := by
            simp only [linComp]
            induction awCoprod X s with
            | nil => rfl
            | cons p r ihr =>
              rcases p with ⟨c, ⟨x, y⟩⟩
              simp only [List.flatMap_cons, List.flatMap_append, List.map_append, hfold_app, List.map_cons, List.foldr_cons, ihr]
              congr 1; clear ihr r
              simp only [tensorLeft, scaleZ, List.map_map]
              induction awCoprod X x with
              | nil => simp [evalZ]
              | cons q r2 ih2 =>
                rcases q with ⟨d, ⟨x₁, x₂⟩⟩
                simp only [List.map_cons, List.flatMap_cons, List.map_append, hfold_app, List.foldr_cons, Function.comp_apply, evalZ]
                rw [ih2]
                by_cases h : x₁ = a ∧ x₂ = b
                · rcases h with ⟨rfl, rfl⟩; simp [assocProd, scaleZ, Int.add_mul, Int.mul_add, Int.mul_assoc]
                · have hn : (x₁, x₂) ≠ (a, b) := fun heq => h ⟨by cases heq; rfl, by cases heq; rfl⟩
                  simp [assocProd, scaleZ, h, hn]
          have hFR : ((linComp (tensorRightEven (awCoprod X)) (awCoprod X) s).map
              (fun p => if p.2.1 = a ∧ p.2.2.1 = b then p.1 * evalZ (barCobarUnit X p.2.2.2) w' else 0)).foldr (· + ·) 0 =
              ((awCoprod X s).map (fun p =>
                if p.2.1 = a then p.1 * evalZ (barCobarUnit X p.2.2) (NEWord.cons (NEWord.single b) w') else 0)).foldr (· + ·) 0 := by
            simp only [linComp]
            induction awCoprod X s with
            | nil => rfl
            | cons p r ihr =>
              rcases p with ⟨c, ⟨x, y⟩⟩
              simp only [List.flatMap_cons, List.map_append, hfold_app, List.map_cons, List.foldr_cons, ihr]
              congr 1; clear ihr r
              rw [barCobarUnit_evalZ_cons]
              simp only [tensorRightEven, scaleZ, List.map_map]
              induction awCoprod X y with
              | nil => simp
              | cons q r2 ih2 =>
                rcases q with ⟨d, ⟨y₁, y₂⟩⟩
                simp only [List.map_cons, List.foldr_cons, Function.comp_apply, ih2]
                by_cases hxa : x = a <;> by_cases hy1 : y₁ = b <;> simp [hxa, hy1, Int.mul_add, Int.mul_assoc]
          rw [hFL, hFR] at hF
          rw [hF]; simp
        | cons b v' =>
          -- Length ≥ 3 in first CobarWord: 0!
          induction awCoprod X s with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, ⟨x, y⟩⟩
            simp only [List.flatMap_cons, List.flatMap_append, evalZ_append, ihr, Int.add_zero]
            clear ihr r
            have hstep : ∀ (l : List (Int × NEWord (CobarWord X))),
                evalZ ((l.map (fun q => (c * q.1, NEWord.cons (NEWord.single x) q.2))).flatMap
                  (fun p => scaleZ p.1 (barCobarDiff X p.2))) (NEWord.cons (NEWord.cons a (NEWord.cons b v')) w') =
                if x = a then (c * signZ (ssimpDeg a)) * evalZ l (NEWord.cons (NEWord.cons b v') w') else 0 := by
              intro l; induction l with
              | nil => simp [evalZ]
              | cons q r2 ih2 =>
                rcases q with ⟨d, w⟩
                simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, ih2, evalZ]
                rw [barCobarDiff_cons_single]
                have hz1 : evalZ ((cobarGenDiff X x).map (fun p => (p.1, NEWord.cons p.2 w))) (NEWord.cons (NEWord.cons a (NEWord.cons b v')) w') = 0 := by
                  simp only [cobarGenDiff, List.map_append, List.map_map, evalZ_append]
                  have ha : evalZ ((sBoundary X x).map ((fun p : Int × CobarWord X => (p.1, NEWord.cons p.2 w)) ∘ (fun p => (p.1, NEWord.single p.2)))) (NEWord.cons (NEWord.cons a (NEWord.cons b v')) w') = 0 := by
                    clear ih2 r2; induction sBoundary X x with | nil => rfl | cons p2 r3 ih3 => simp only [List.map_cons, Function.comp_apply, evalZ, NEWord.cons.injEq, reduceCtorEq, false_and, ↓reduceIte, Int.zero_add, ih3]
                  have hb : evalZ ((awCoprod X x).map ((fun p : Int × CobarWord X => (p.1, NEWord.cons p.2 w)) ∘ (fun p => (-signZ (ssimpDeg p.2.1) * p.1, NEWord.cons p.2.1 (NEWord.single p.2.2))))) (NEWord.cons (NEWord.cons a (NEWord.cons b v')) w') = 0 := by
                    clear ih2 r2; induction awCoprod X x with | nil => rfl | cons p2 r3 ih3 => simp only [List.map_cons, Function.comp_apply, evalZ, NEWord.cons.injEq, reduceCtorEq, and_false, false_and, ↓reduceIte, Int.zero_add, ih3]
                  rw [ha, hb]; rfl
                have hz3 := evalZ_map_ne (barCobarDiff X w) (fun u => NEWord.cons (NEWord.single x) u) (fun m => m)
                  (NEWord.cons (NEWord.cons a (NEWord.cons b v')) w') (fun _ h => by cases h)
                rw [hz1, hz3, Int.zero_add, Int.mul_zero, Int.add_zero]
                cases w with
                | single u => by_cases hxa : x = a <;> simp [hxa]
                | cons u rest =>
                  by_cases hxa : x = a
                  · subst hxa
                    rw [if_pos rfl]
                    by_cases h : u = NEWord.cons b v' ∧ rest = w'
                    · rcases h with ⟨rfl, rfl⟩
                      simp only [↓reduceIte, Int.mul_add]
                      congr 1; rw [Int.mul_assoc, Int.mul_comm d (signZ (ssimpDeg x)), ← Int.mul_assoc]
                    · have hn1 : NEWord.cons (NEWord.cons x u) rest ≠ NEWord.cons (NEWord.cons x (NEWord.cons b v')) w' :=
                        fun heq => h ⟨by cases heq; rfl, by cases heq; rfl⟩
                      have hn2 : NEWord.cons u rest ≠ NEWord.cons (NEWord.cons b v') w' :=
                        fun heq => h ⟨by cases heq; rfl, by cases heq; rfl⟩
                      simp [hn1, hn2]
                  · rw [if_neg hxa]
                    have hn : NEWord.cons (NEWord.cons x u) rest ≠ NEWord.cons (NEWord.cons a (NEWord.cons b v')) w' :=
                      fun heq => hxa (by cases heq; rfl)
                    simp [hn, hxa]
            rw [hstep (barCobarUnit X y), barCobarUnit_evalZ_cons]; simp

private lemma barCobarUnit_chainMap (X : ReducedSSet) :
    LinEq (linComp (barCobarDiff X) (barCobarUnit X))
          (linComp (barCobarUnit X) (sBoundary X)) :=
  fun s z => barCobarUnit_chainMap_aux X s.1 s (Nat.le_refl _) z

private lemma barCobarRetract_unit (X : ReducedSSet) :
    LinEq (linComp (barCobarRetract X) (barCobarUnit X)) linId := by
  intro s t
  simp only [linComp, linId, evalZ]
  rw [barCobarUnit_unfold]
  simp only [List.flatMap_cons, evalZ_append, evalZ_scaleZ, Int.one_mul]
  have h1 : evalZ (barCobarRetract X (NEWord.single (NEWord.single s))) t = if s = t then 1 else 0 := by
    simp [barCobarRetract, evalZ]
  have hz : evalZ (((awCoprod X s).flatMap (fun p =>
      (barCobarUnit X p.2.2).map (fun q => (p.1 * q.1, NEWord.cons (NEWord.single p.2.1) q.2)))).flatMap
      (fun p => scaleZ p.1 (barCobarRetract X p.2))) t = 0 := by
    induction awCoprod X s with
    | nil => rfl
    | cons p r ihr =>
      rcases p with ⟨c, ⟨x, y⟩⟩
      simp only [List.flatMap_cons, List.flatMap_append, evalZ_append, ihr, Int.add_zero]
      clear ihr r
      induction barCobarUnit X y with
      | nil => rfl
      | cons q r2 ih2 =>
        simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, barCobarRetract, evalZ, Int.mul_zero, Int.zero_add]
        exact ih2
  rw [h1, hz, Int.add_zero]

private lemma barCobarUnit_deg_aux (X : ReducedSSet) :
    ∀ (n : Nat) (s : SSimp X), s.1 ≤ n →
      ∀ p ∈ barCobarUnit X s, NEWord.deg (barLetterDeg X) p.2 = ssimpDeg s := by
  intro n; induction n with
  | zero => intro s hs; have := ssimp_deg_ge_two s; omega
  | succ n ih =>
    intro s hs p hp
    rw [barCobarUnit_unfold] at hp
    simp only [List.mem_cons, List.mem_flatMap, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, r, hr, rfl⟩
    · simp only [NEWord.deg, barLetterDeg_single]
    · have hdeg := awCoprod_deg X s q hq
      have hrdeg := ih q.2.2 (by omega) r hr
      simp only [NEWord.deg, barLetterDeg_single, hrdeg, ssimpDeg, ← hdeg.1]; rfl

private lemma barCobarUnit_deg (X : ReducedSSet) (s : SSimp X) :
    ∀ p ∈ barCobarUnit X s, NEWord.deg (barLetterDeg X) p.2 = ssimpDeg s :=
  barCobarUnit_deg_aux X s.1 s (Nat.le_refl _)

private lemma deconcat_evalZ_append_single {α : Type} [DecidableEq α]
    (w w₁ : NEWord α) (a : α) :
    evalZ (deconcat w) (w₁, NEWord.single a) =
      if w = w₁.append (NEWord.single a) then 1 else 0 := by
  induction w generalizing w₁ with
  | single x =>
    simp only [deconcat, evalZ]
    have hne : NEWord.single x ≠ w₁.append (NEWord.single a) := by
      cases w₁ <;> intro h <;> cases h
    rw [if_neg hne]
  | cons x w' ih =>
    simp only [deconcat, evalZ]
    cases w₁ with
    | single y =>
      simp only [NEWord.append]
      have hz : evalZ ((deconcat w').map (fun p => (p.1, (NEWord.cons x p.2.1, p.2.2)))) (NEWord.single y, NEWord.single a) = 0 :=
        evalZ_map_ne (deconcat w') (fun (p : NEWord α × NEWord α) => (NEWord.cons x p.1, p.2)) (fun m => m) _ (fun _ h => by cases h)
      rw [hz, Int.add_zero]
      by_cases h : x = y ∧ w' = NEWord.single a
      · rcases h with ⟨rfl, rfl⟩; simp
      · have hn1 : (NEWord.single x, w') ≠ (NEWord.single y, NEWord.single a) :=
          fun heq => h ⟨by cases heq; rfl, by cases heq; rfl⟩
        have hn2 : NEWord.cons x w' ≠ NEWord.cons y (NEWord.single a) :=
          fun heq => h ⟨by cases heq; rfl, by cases heq; rfl⟩
        simp [hn1, hn2]
    | cons y w₁' =>
      simp only [NEWord.append]
      have hn0 : (NEWord.single x, w') ≠ (NEWord.cons y w₁', NEWord.single a) := fun h => by cases h
      rw [if_neg hn0, Int.zero_add]
      by_cases hxy : x = y
      · subst hxy
        have hm := evalZ_map_inj (deconcat w') (fun (p : NEWord α × NEWord α) => (NEWord.cons x p.1, p.2))
          (fun p₁ p₂ h => by
            rcases p₁ with ⟨u₁, v₁⟩; rcases p₂ with ⟨u₂, v₂⟩
            injection h with h1 h2; injection h1 with _ h1'; subst h1' h2; rfl) 1 (w₁', NEWord.single a)
        simp only [Int.one_mul] at hm
        rw [hm, ih w₁']
        by_cases h : w' = w₁'.append (NEWord.single a)
        · subst h; simp
        · have hn : NEWord.cons x w' ≠ NEWord.cons x (w₁'.append (NEWord.single a)) :=
            fun heq => h (by injection heq)
          simp [h, hn]
      · have hm := evalZ_map_ne (deconcat w') (fun (p : NEWord α × NEWord α) => (NEWord.cons x p.1, p.2)) (fun m => m)
          (NEWord.cons y w₁', NEWord.single a) (fun _ h => hxy (by injection h with h1; injection h1))
        have hn : NEWord.cons x w' ≠ NEWord.cons y (w₁'.append (NEWord.single a)) :=
          fun heq => hxy (by injection heq)
        simp [hm, hn]

private lemma neWord_split_last {α : Type} (w : NEWord α) :
    (∃ a : α, w = NEWord.single a) ∨ (∃ (w₁ : NEWord α) (a : α), w = w₁.append (NEWord.single a)) := by
  induction w with
  | single a => exact Or.inl ⟨a, rfl⟩
  | cons a w' ih =>
    rcases ih with ⟨b, rfl⟩ | ⟨w₁, b, rfl⟩
    · exact Or.inr ⟨NEWord.single a, b, rfl⟩
    · exact Or.inr ⟨NEWord.cons a w₁, b, rfl⟩

private lemma neWord_append_single_inj {α : Type} (w₁ w₂ : NEWord α) (a b : α)
    (h : w₁.append (NEWord.single a) = w₂.append (NEWord.single b)) : w₁ = w₂ ∧ a = b := by
  induction w₁ generalizing w₂ with
  | single x =>
    cases w₂ with
    | single y => simp only [NEWord.append] at h; injection h with h1 h2; injection h2 with h3; exact ⟨by subst h1; rfl, h3⟩
    | cons y w₂' =>
      simp only [NEWord.append] at h; injection h with _ h2
      cases w₂' <;> cases h2
  | cons x w₁' ih =>
    cases w₂ with
    | single y =>
      simp only [NEWord.append] at h; injection h with _ h2
      cases w₁' <;> cases h2
    | cons y w₂' =>
      simp only [NEWord.append] at h; injection h with h1 h2
      rcases ih w₂' h2 with ⟨hw, hab⟩
      exact ⟨by subst h1; subst hw; rfl, hab⟩

private lemma barCobarUnit_unfold_right (X : ReducedSSet) (s : SSimp X) (w : NEWord (CobarWord X)) :
    evalZ (barCobarUnit X s) w =
      (if NEWord.single (NEWord.single s) = w then 1 else 0) +
      evalZ ((awCoprod X s).flatMap (fun p =>
        (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (NEWord.single (NEWord.single p.2.2)))))) w := by
  rcases neWord_split_last w with ⟨u, rfl⟩ | ⟨w₁, u, rfl⟩
  · rw [barCobarUnit_evalZ_single]
    have hz : evalZ ((awCoprod X s).flatMap (fun p =>
        (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (NEWord.single (NEWord.single p.2.2)))))) (NEWord.single u) = 0 := by
      induction awCoprod X s with
      | nil => rfl
      | cons p r ihr =>
        simp only [List.flatMap_cons, evalZ_append, ihr, Int.add_zero]
        exact evalZ_map_ne (barCobarUnit X p.2.1) (fun v => v.append (NEWord.single (NEWord.single p.2.2)))
          (fun d => p.1 * d) (NEWord.single u) (fun v h => by cases v <;> cases h)
    rw [hz, Int.add_zero]
    by_cases h : NEWord.single s = u
    · subst h; simp
    · have hn : NEWord.single (NEWord.single s) ≠ NEWord.single u := fun heq => h (by cases heq; rfl)
      rw [if_neg h, if_neg hn]
  · have hne : NEWord.single (NEWord.single s) ≠ w₁.append (NEWord.single u) := by
      cases w₁ <;> intro h <;> cases h
    rw [if_neg hne, Int.zero_add]
    have hco := barCobarUnit_coalgMap X s (w₁, NEWord.single u)
    -- LHS of hco = evalZ (barCobarUnit X s) (w₁.append (NEWord.single u))
    have hL : evalZ (linComp deconcat (barCobarUnit X) s) (w₁, NEWord.single u) =
        evalZ (barCobarUnit X s) (w₁.append (NEWord.single u)) := by
      simp only [linComp]
      induction barCobarUnit X s with
      | nil => rfl
      | cons p r ihr =>
        rcases p with ⟨c, v⟩
        simp only [List.flatMap_cons, evalZ_append, evalZ_scaleZ, deconcat_evalZ_append_single, evalZ, ihr]
        by_cases h : v = w₁.append (NEWord.single u) <;> simp [h]
    -- RHS of hco = evalZ ((awCoprod X s).flatMap ...) (w₁.append (NEWord.single u))
    have hR : evalZ (linComp (tensorBoth (barCobarUnit X) (barCobarUnit X)) (awCoprod X) s) (w₁, NEWord.single u) =
        evalZ ((awCoprod X s).flatMap (fun p =>
          (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (NEWord.single (NEWord.single p.2.2)))))) (w₁.append (NEWord.single u)) := by
      simp only [linComp]
      induction awCoprod X s with
      | nil => rfl
      | cons p r ihr =>
        rcases p with ⟨c, ⟨x, y⟩⟩
        simp only [List.flatMap_cons, evalZ_append, evalZ_scaleZ, ihr]
        congr 1; clear ihr r
        simp only [tensorBoth]
        induction barCobarUnit X x with
        | nil => simp [evalZ]
        | cons q r1 ih1 =>
          rcases q with ⟨d, v⟩
          simp only [List.flatMap_cons, List.map_cons, evalZ_append, evalZ, ih1, Int.mul_add]
          congr 1
          by_cases hv : v = w₁
          · subst hv
            have hm := evalZ_map_inj (barCobarUnit X y) (fun v2 => (v, v2)) (fun _ _ h => by cases h; rfl) d (NEWord.single u)
            rw [hm, barCobarUnit_evalZ_single]
            by_cases hyu : NEWord.single y = u
            · subst hyu; simp [Int.mul_assoc]
            · have hn : v.append (NEWord.single (NEWord.single y)) ≠ v.append (NEWord.single u) :=
                fun h => hyu (neWord_append_single_inj v v _ _ h).2
              simp [hyu, hn]
          · have hm := evalZ_map_ne (barCobarUnit X y) (fun v2 => (v, v2)) (fun e => d * e) (w₁, NEWord.single u) (fun _ h => hv (by cases h; rfl))
            have hn : v.append (NEWord.single (NEWord.single y)) ≠ w₁.append (NEWord.single u) :=
              fun h => hv (neWord_append_single_inj v w₁ _ _ h).1
            rw [hm, if_neg hn, Int.mul_zero]
    rw [← hL, hco, hR]

private def barCobarBridge (X : ReducedSSet) :
    NEWord (CobarWord X) → NEWord (CobarWord X) → List (Int × NEWord (CobarWord X))
  | NEWord.single a, NEWord.single b =>
      [(signZ (barLetterDeg X a), NEWord.single (a.append b))]
  | NEWord.single a, NEWord.cons b rest =>
      [(signZ (barLetterDeg X a), NEWord.cons (a.append b) rest)]
  | NEWord.cons a u', v =>
      (barCobarBridge X u' v).map (fun p => (signZ (barLetterDeg X a) * p.1, NEWord.cons a p.2))

private lemma barCobarDiff_cons (X : ReducedSSet) (a : CobarWord X) (w : NEWord (CobarWord X))
    (z : NEWord (CobarWord X)) :
    evalZ (barCobarDiff X (NEWord.cons a w)) z =
      evalZ ((cobarDiff X a).map (fun p => (p.1, NEWord.cons p.2 w))) z +
      evalZ (barCobarBridge X (NEWord.single a) w) z +
      signZ (barLetterDeg X a) * evalZ ((barCobarDiff X w).map (fun p => (p.1, NEWord.cons a p.2))) z := by
  have htail : evalZ ((barCobarDiff X w).map (fun p => (signZ (barLetterDeg X a) * p.1, NEWord.cons a p.2))) z =
      signZ (barLetterDeg X a) * evalZ ((barCobarDiff X w).map (fun p => (p.1, NEWord.cons a p.2))) z := by
    induction barCobarDiff X w with
    | nil => simp [evalZ]
    | cons p r ihr =>
      rcases p with ⟨c, u⟩
      simp only [List.map_cons, evalZ, ihr]
      by_cases h : NEWord.cons a u = z <;> simp [h, Int.mul_add]
  cases w with
  | single v =>
    simp only [barCobarDiff, liftCoderiv, applyPrefix, deconcat, cobarAInfOps, barCobarBridge,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      evalZ_append, evalZ, Int.add_zero, Int.one_mul]
    have htail' : evalZ (((cobarDiff X v).map (fun p => (p.1, NEWord.single p.2))).map
        (fun p => (signZ (barLetterDeg X a) * p.1, NEWord.cons a p.2))) z =
        signZ (barLetterDeg X a) * evalZ (((cobarDiff X v).map (fun p => (p.1, NEWord.single p.2))).map
          (fun p => (p.1, NEWord.cons a p.2))) z := htail
    rw [htail']; omega
  | cons v rest =>
    rw [barCobarDiff, liftCoderiv]
    simp only [applyPrefix, deconcat, barCobarBridge,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      evalZ_append, evalZ, Int.add_zero, Int.one_mul]
    have hzero : evalZ ((((deconcat rest).map (fun p => (p.1, (NEWord.cons v p.2.1, p.2.2)))).map
        (fun p => (p.1, (NEWord.cons a p.2.1, p.2.2)))).flatMap
        (fun p => (cobarAInfOps X p.2.1).map (fun q => (p.1 * q.1, NEWord.cons q.2 p.2.2)))) z = 0 := by
      rw [List.map_map]
      induction deconcat rest with
      | nil => rfl
      | cons p r ihr =>
        rcases p with ⟨c, ⟨u₁, u₂⟩⟩
        simp only [List.map_cons, List.flatMap_cons, Function.comp_apply, evalZ_append, cobarAInfOps, List.map_nil, evalZ, Int.zero_add]
        exact ihr
    rw [hzero, Int.add_zero]
    have htail' : evalZ ((liftCoderiv (barLetterDeg X) (cobarAInfOps X) (NEWord.cons v rest)).map
        (fun p => (signZ (barLetterDeg X a) * p.1, NEWord.cons a p.2))) z =
        signZ (barLetterDeg X a) * evalZ ((liftCoderiv (barLetterDeg X) (cobarAInfOps X) (NEWord.cons v rest)).map
          (fun p => (p.1, NEWord.cons a p.2))) z := htail
    rw [htail']
    simp only [cobarAInfOps, List.map_cons, List.map_nil, evalZ, Int.add_zero, Int.one_mul]; omega

private lemma barCobarDiff_append (X : ReducedSSet) (u v : NEWord (CobarWord X))
    (z : NEWord (CobarWord X)) :
    evalZ (barCobarDiff X (u.append v)) z =
      evalZ ((barCobarDiff X u).map (fun p => (p.1, p.2.append v))) z +
      evalZ (barCobarBridge X u v) z +
      signZ (NEWord.deg (barLetterDeg X) u) * evalZ ((barCobarDiff X v).map (fun p => (p.1, u.append p.2))) z := by
  induction u generalizing z with
  | single a =>
    simp only [NEWord.append, NEWord.deg]
    rw [barCobarDiff_cons]
    have h1 : evalZ ((barCobarDiff X (NEWord.single a)).map (fun p => (p.1, p.2.append v))) z =
        evalZ ((cobarDiff X a).map (fun p => (p.1, NEWord.cons p.2 v))) z := by
      simp only [barCobarDiff, liftCoderiv, cobarAInfOps, List.map_map]; rfl
    rw [h1]
  | cons a u' ih =>
    simp only [NEWord.append, NEWord.deg, signZ_add]
    rw [barCobarDiff_cons X a (u'.append v) z]
    -- Compare the 3 terms:
    -- Term 1: cobarDiff a on cons a (u'.append v)
    -- Term 2: bridge (single a) (u'.append v)
    -- Term 3: signZ (a) * (barCobarDiff (u'.append v)).map (cons a)
    -- On RHS, barCobarDiff (cons a u') also splits by barCobarDiff_cons!
    have hRHS1 : evalZ ((barCobarDiff X (NEWord.cons a u')).map (fun p => (p.1, p.2.append v))) z =
        evalZ ((cobarDiff X a).map (fun p => (p.1, NEWord.cons p.2 (u'.append v)))) z +
        evalZ (barCobarBridge X (NEWord.single a) (u'.append v)) z +
        signZ (barLetterDeg X a) * evalZ (((barCobarDiff X u').map (fun p => (p.1, p.2.append v))).map (fun p => (p.1, NEWord.cons a p.2))) z := by
      have hcongr := evalZ_congr_flatMap (fun w : NEWord (CobarWord X) => [(1, w.append v)])
        (barCobarDiff X (NEWord.cons a u'))
        ((cobarDiff X a).map (fun p => (p.1, NEWord.cons p.2 u')) ++
         barCobarBridge X (NEWord.single a) u' ++
         (barCobarDiff X u').map (fun p => (signZ (barLetterDeg X a) * p.1, NEWord.cons a p.2)))
        (fun w => by
          rw [barCobarDiff_cons, evalZ_append, evalZ_append]
          congr 1
          induction barCobarDiff X u' with
          | nil => simp [evalZ]
          | cons p r ihr =>
            rcases p with ⟨c, t⟩
            simp only [List.map_cons, evalZ]
            by_cases h : NEWord.cons a t = w <;> simp [h, Int.mul_add, ihr]) z
      have hflat : ∀ (l : List (Int × NEWord (CobarWord X))),
          evalZ (l.flatMap (fun p => scaleZ p.1 [(1, p.2.append v)])) z =
          evalZ (l.map (fun p => (p.1, p.2.append v))) z := by
        intro l; induction l with
        | nil => rfl
        | cons p r ihr =>
          rcases p with ⟨c, t⟩
          simp only [List.flatMap_cons, List.map_cons, evalZ_append, evalZ_scaleZ, evalZ, Int.add_zero]
          rw [ihr]; by_cases h : t.append v = z <;> simp [h]
      rw [hflat, hflat] at hcongr
      rw [hcongr]
      simp only [List.map_append, evalZ_append, List.map_map]
      have hb : evalZ ((barCobarBridge X (NEWord.single a) u').map (fun p => (p.1, p.2.append v))) z =
          evalZ (barCobarBridge X (NEWord.single a) (u'.append v)) z := by
        cases u' <;> cases v <;> simp [barCobarBridge, NEWord.append]
      have ht : evalZ ((barCobarDiff X u').map ((fun p : Int × NEWord (CobarWord X) => (p.1, p.2.append v)) ∘
          (fun p => (signZ (barLetterDeg X a) * p.1, NEWord.cons a p.2)))) z =
          signZ (barLetterDeg X a) * evalZ (((barCobarDiff X u').map (fun p => (p.1, p.2.append v))).map (fun p => (p.1, NEWord.cons a p.2))) z := by
        induction barCobarDiff X u' with
        | nil => simp [evalZ]
        | cons p r ihr =>
          rcases p with ⟨c, t⟩
          simp only [List.map_cons, Function.comp_apply, NEWord.append, evalZ, ihr]
          by_cases h : NEWord.cons a (t.append v) = z <;> simp [h, Int.mul_add]
      rw [← List.map_map, hb, ht]
      simp only [List.map_map]; rfl
    rw [hRHS1]
    -- Now compare the `cons a` tail terms on both sides using `ih`!
    cases z with
    | single b =>
      have hz1 := evalZ_map_ne (barCobarDiff X (u'.append v)) (fun w => NEWord.cons a w) (fun m => m) (NEWord.single b) (fun _ h => by cases h)
      have hz2 := evalZ_map_ne ((barCobarDiff X u').map (fun p => (p.1, p.2.append v))) (fun w => NEWord.cons a w) (fun m => m) (NEWord.single b) (fun _ h => by cases h)
      have hz3 : evalZ (barCobarBridge X (NEWord.cons a u') v) (NEWord.single b) = 0 :=
        evalZ_map_ne (barCobarBridge X u' v) (fun w => NEWord.cons a w) (fun m => signZ (barLetterDeg X a) * m) (NEWord.single b) (fun _ h => by cases h)
      have hz4 := evalZ_map_ne (barCobarDiff X v) (fun w => NEWord.cons a (u'.append w)) (fun m => m) (NEWord.single b) (fun _ h => by cases h)
      rw [hz1, hz2, hz3, hz4]; simp
    | cons b z' =>
      by_cases hab : a = b
      · subst hab
        have hinj : ∀ w₁ w₂ : NEWord (CobarWord X), NEWord.cons a w₁ = NEWord.cons a w₂ → w₁ = w₂ := by
          intro _ _ h; cases h; rfl
        have h1 : evalZ ((barCobarDiff X (u'.append v)).map (fun p => (p.1, NEWord.cons a p.2))) (NEWord.cons a z') =
            evalZ (barCobarDiff X (u'.append v)) z' := by
          have := evalZ_map_inj (barCobarDiff X (u'.append v)) (fun w => NEWord.cons a w) hinj 1 z'
          simpa using this
        have h2 : evalZ (((barCobarDiff X u').map (fun p => (p.1, p.2.append v))).map (fun p => (p.1, NEWord.cons a p.2))) (NEWord.cons a z') =
            evalZ ((barCobarDiff X u').map (fun p => (p.1, p.2.append v))) z' := by
          have := evalZ_map_inj ((barCobarDiff X u').map (fun p => (p.1, p.2.append v))) (fun w => NEWord.cons a w) hinj 1 z'
          simpa using this
        have h3 : evalZ (barCobarBridge X (NEWord.cons a u') v) (NEWord.cons a z') =
            signZ (barLetterDeg X a) * evalZ (barCobarBridge X u' v) z' :=
          evalZ_map_inj (barCobarBridge X u' v) (fun w => NEWord.cons a w) hinj (signZ (barLetterDeg X a)) z'
        have h4 : evalZ ((barCobarDiff X v).map (fun p => (p.1, NEWord.cons a (u'.append p.2)))) (NEWord.cons a z') =
            evalZ ((barCobarDiff X v).map (fun p => (p.1, u'.append p.2))) z' := by
          have hcomp : ((barCobarDiff X v).map (fun p => (p.1, NEWord.cons a (u'.append p.2)))) =
              ((barCobarDiff X v).map (fun p => (p.1, u'.append p.2))).map (fun p => (1 * p.1, NEWord.cons a p.2)) := by
            rw [List.map_map]; apply List.map_congr_left; intro p _; simp
          rw [hcomp]
          have := evalZ_map_inj ((barCobarDiff X v).map (fun p => (p.1, u'.append p.2))) (fun w => NEWord.cons a w) hinj 1 z'
          simpa using this
        rw [h1, h2, h3, h4, ih z', Int.mul_add, Int.mul_add, Int.mul_assoc]; omega
      · have hz1 := evalZ_map_ne (barCobarDiff X (u'.append v)) (fun w => NEWord.cons a w) (fun m => m) (NEWord.cons b z') (fun _ h => hab (by cases h; rfl))
        have hz2 := evalZ_map_ne ((barCobarDiff X u').map (fun p => (p.1, p.2.append v))) (fun w => NEWord.cons a w) (fun m => m) (NEWord.cons b z') (fun _ h => hab (by cases h; rfl))
        have hz3 : evalZ (barCobarBridge X (NEWord.cons a u') v) (NEWord.cons b z') = 0 :=
          evalZ_map_ne (barCobarBridge X u' v) (fun w => NEWord.cons a w) (fun m => signZ (barLetterDeg X a) * m) (NEWord.cons b z') (fun _ h => hab (by cases h; rfl))
        have hz4 := evalZ_map_ne (barCobarDiff X v) (fun w => NEWord.cons a (u'.append w)) (fun m => m) (NEWord.cons b z') (fun _ h => hab (by cases h; rfl))
        rw [hz1, hz2, hz3, hz4]; simp

private def barCobarHomotopy (X : ReducedSSet) :
    LinMap (NEWord (CobarWord X)) (NEWord (CobarWord X))
  | NEWord.single (NEWord.single _) => []
  | NEWord.single (NEWord.cons s v) =>
      (barCobarUnit X s).map (fun p => (signZ (ssimpDeg s) * p.1, p.2.append (NEWord.single v)))
  | NEWord.cons (NEWord.single _) _ => []
  | NEWord.cons (NEWord.cons s v) rest =>
      (barCobarUnit X s).map (fun p => (signZ (ssimpDeg s) * p.1, p.2.append (NEWord.cons v rest)))

private lemma barCobarHomotopy_cons_append (X : ReducedSSet) (s : SSimp X) (tail : NEWord (CobarWord X)) :
    barCobarHomotopy X (match tail with
      | NEWord.single v => NEWord.single (NEWord.cons s v)
      | NEWord.cons v rest => NEWord.cons (NEWord.cons s v) rest) =
    (barCobarUnit X s).map (fun p => (signZ (ssimpDeg s) * p.1, p.2.append tail)) := by
  cases tail <;> rfl

private def prependToHead (X : ReducedSSet) (b : SSimp X) :
    NEWord (CobarWord X) → NEWord (CobarWord X)
  | NEWord.single v => NEWord.single (NEWord.cons b v)
  | NEWord.cons v rest => NEWord.cons (NEWord.cons b v) rest

private lemma barCobarBridge_append_single (X : ReducedSSet) (u : NEWord (CobarWord X))
    (b : SSimp X) (tail : NEWord (CobarWord X)) (z : NEWord (CobarWord X)) :
    evalZ (barCobarBridge X (u.append (NEWord.single (NEWord.single b))) tail) z =
      signZ (NEWord.deg (barLetterDeg X) u + ssimpDeg b) *
      (if u.append (prependToHead X b tail) = z then 1 else 0) := by
  induction u generalizing z with
  | single a =>
    simp only [NEWord.append, barCobarBridge, NEWord.deg, signZ_add]
    cases tail with
    | single v =>
      simp only [barCobarBridge, prependToHead, List.map_cons, List.map_nil, evalZ, Int.add_zero, barLetterDeg_single, NEWord.append]
      by_cases h : NEWord.cons a (NEWord.single (NEWord.cons b v)) = z <;> simp [h]
    | cons v rest =>
      simp only [barCobarBridge, prependToHead, List.map_cons, List.map_nil, evalZ, Int.add_zero, barLetterDeg_single, NEWord.append]
      by_cases h : NEWord.cons a (NEWord.cons (NEWord.cons b v) rest) = z <;> simp [h]
  | cons a u' ih =>
    simp only [NEWord.append, barCobarBridge, NEWord.deg]
    have hdeg : barLetterDeg X a + NEWord.deg (barLetterDeg X) u' + ssimpDeg b =
        barLetterDeg X a + (NEWord.deg (barLetterDeg X) u' + ssimpDeg b) := by omega
    rw [hdeg, signZ_add]
    cases z with
    | single c =>
      have hz := evalZ_map_ne (barCobarBridge X (u'.append (NEWord.single (NEWord.single b))) tail)
        (fun w => NEWord.cons a w) (fun m => signZ (barLetterDeg X a) * m) (NEWord.single c) (fun _ h => by cases h)
      rw [hz]; simp
    | cons c z' =>
      by_cases hac : a = c
      · subst hac
        have hm := evalZ_map_inj (barCobarBridge X (u'.append (NEWord.single (NEWord.single b))) tail)
          (fun w => NEWord.cons a w) (fun _ _ h => by cases h; rfl) (signZ (barLetterDeg X a)) z'
        rw [hm, ih z', Int.mul_assoc]
        congr 1
        by_cases h : u'.append (prependToHead X b tail) = z'
        · subst h; simp
        · have hn : NEWord.cons a (u'.append (prependToHead X b tail)) ≠ NEWord.cons a z' :=
            fun heq => h (by injection heq)
          simp [h, hn]
      · have hz := evalZ_map_ne (barCobarBridge X (u'.append (NEWord.single (NEWord.single b))) tail)
          (fun w => NEWord.cons a w) (fun m => signZ (barLetterDeg X a) * m) (NEWord.cons c z') (fun _ h => hac (by cases h; rfl))
        have hn : NEWord.cons a (u'.append (prependToHead X b tail)) ≠ NEWord.cons c z' :=
          fun heq => hac (by injection heq)
        simp [hz, hn]

private lemma sBoundary_deg (X : ReducedSSet) (s : SSimp X) :
    ∀ p ∈ sBoundary X s, p.2.1 + 1 = s.1 := by
  intro p hp
  rcases s with ⟨n, x⟩
  cases n with
  | zero => exact Empty.elim (X.reduced0 x)
  | succ m =>
    unfold sBoundary at hp
    rcases List.mem_flatMap.mp hp with ⟨i, _, hi⟩
    dsimp only at hi
    split at hi
    · cases hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi; rfl

private lemma barCobar_homotopy_eq (X : ReducedSSet) :
    LinEq (linAdd (linComp (barCobarUnit X) (barCobarRetract X))
                  (linAdd (linComp (barCobarDiff X) (barCobarHomotopy X))
                          (linComp (barCobarHomotopy X) (barCobarDiff X))))
          linId := by
  intro w z
  simp only [linAdd, linComp, linId, evalZ_append, evalZ]
  -- Helper: evalZ ((barCobarUnit X s).flatMap (fun p => scaleZ p.1 (barCobarBridge X p.2 tail))) z
  have hbridge_unit : ∀ (s : SSimp X) (tail : NEWord (CobarWord X)),
      evalZ ((barCobarUnit X s).flatMap (fun p => scaleZ p.1 (barCobarBridge X p.2 tail))) z =
      signZ (ssimpDeg s) * (if prependToHead X s tail = z then 1 else 0) +
      signZ (ssimpDeg s) * evalZ ((awCoprod X s).flatMap (fun p =>
        (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (prependToHead X p.2.2 tail))))) z := by
    intro s tail
    have hcongr := evalZ_congr_flatMap (fun u => barCobarBridge X u tail)
      (barCobarUnit X s)
      ((1, NEWord.single (NEWord.single s)) ::
       (awCoprod X s).flatMap (fun p =>
         (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (NEWord.single (NEWord.single p.2.2))))))
      (fun w => by rw [barCobarUnit_unfold_right]; rfl) z
    rw [hcongr]
    simp only [List.flatMap_cons, evalZ_append, evalZ_scaleZ, Int.one_mul]
    have h1 : evalZ (barCobarBridge X (NEWord.single (NEWord.single s)) tail) z =
        signZ (ssimpDeg s) * (if prependToHead X s tail = z then 1 else 0) := by
      cases tail with
      | single v => by_cases h : NEWord.single (NEWord.cons s v) = z <;> simp [barCobarBridge, prependToHead, barLetterDeg_single, NEWord.append, evalZ, h]
      | cons v rest => by_cases h : NEWord.cons (NEWord.cons s v) rest = z <;> simp [barCobarBridge, prependToHead, barLetterDeg_single, NEWord.append, evalZ, h]
    rw [h1]; congr 1
    -- Second term: each p = (c, (a, b)) ∈ awCoprod X s has a.1 + b.1 = s.1, and each q ∈ barCobarUnit X a has deg = a.1!
    have haux : ∀ (l : List (Int × (SSimp X × SSimp X))),
        (∀ p ∈ l, p.2.1.1 + p.2.2.1 = s.1) →
        evalZ ((l.flatMap (fun p =>
          (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (NEWord.single (NEWord.single p.2.2)))))).flatMap
          (fun p => scaleZ p.1 (barCobarBridge X p.2 tail))) z =
        signZ (ssimpDeg s) * evalZ (l.flatMap (fun p =>
          (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (prependToHead X p.2.2 tail))))) z := by
      intro l hl; induction l with
      | nil => simp [evalZ]
      | cons p r ihr =>
        rcases p with ⟨c, ⟨a, b⟩⟩
        have hab := hl (c, (a, b)) (List.mem_cons_self ..)
        simp only [List.flatMap_cons, List.flatMap_append, evalZ_append, Int.mul_add]
        rw [ihr (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
        congr 1; clear ihr r hl
        have hinner : ∀ (m : List (Int × NEWord (CobarWord X))),
            (∀ q ∈ m, NEWord.deg (barLetterDeg X) q.2 = ssimpDeg a) →
            evalZ ((m.map (fun q => (c * q.1, q.2.append (NEWord.single (NEWord.single b))))).flatMap
              (fun p => scaleZ p.1 (barCobarBridge X p.2 tail))) z =
            signZ (ssimpDeg s) * evalZ (m.map (fun q => (c * q.1, q.2.append (prependToHead X b tail)))) z := by
          intro m hm; induction m with
          | nil => simp [evalZ]
          | cons q r2 ih2 =>
            rcases q with ⟨d, u⟩
            have hu := hm (d, u) (List.mem_cons_self ..)
            simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, evalZ, Int.mul_add]
            rw [ih2 (fun q' hq' => hm q' (List.mem_cons_of_mem _ hq')), barCobarBridge_append_single, hu]
            have hs : ssimpDeg a + ssimpDeg b = ssimpDeg s := by
              simp only [ssimpDeg, ← hab]; rfl
            rw [hs]
            by_cases h : u.append (prependToHead X b tail) = z
            · simp only [h, ↓reduceIte, Int.mul_one]; congr 1; exact Int.mul_comm (c * d) (signZ (ssimpDeg s))
            · simp [h]
        exact hinner (barCobarUnit X a) (barCobarUnit_deg X a)
    exact haux (awCoprod X s) (fun p hp => (awCoprod_deg X s p hp).1)
  -- Helper: evalZ ((barCobarUnit X s).flatMap (fun p => scaleZ p.1 (barCobarDiff X (p.2.append tail)))) z
  -- Wait: we need evalZ (linComp (barCobarDiff X) (barCobarHomotopy X) w) z for the two `cons s v` cases!
  have hdH : ∀ (s : SSimp X) (tail : NEWord (CobarWord X)),
      evalZ (((barCobarUnit X s).map (fun p => (signZ (ssimpDeg s) * p.1, p.2.append tail))).flatMap
        (fun p => scaleZ p.1 (barCobarDiff X p.2))) z =
      signZ (ssimpDeg s) * evalZ ((sBoundary X s).flatMap (fun p =>
        (barCobarUnit X p.2).map (fun q => (p.1 * q.1, q.2.append tail)))) z +
      (if prependToHead X s tail = z then 1 else 0) +
      evalZ ((awCoprod X s).flatMap (fun p =>
        (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (prependToHead X p.2.2 tail))))) z +
      evalZ ((barCobarDiff X tail).flatMap (fun p =>
        (barCobarUnit X s).map (fun q => (p.1 * q.1, q.2.append p.2)))) z := by
    intro s tail
    have hsplit : ∀ (m : List (Int × NEWord (CobarWord X))),
        (∀ p ∈ m, NEWord.deg (barLetterDeg X) p.2 = ssimpDeg s) →
        evalZ ((m.map (fun p => (signZ (ssimpDeg s) * p.1, p.2.append tail))).flatMap
          (fun p => scaleZ p.1 (barCobarDiff X p.2))) z =
        signZ (ssimpDeg s) * evalZ ((m.flatMap (fun p => scaleZ p.1 (barCobarDiff X p.2))).map (fun p => (p.1, p.2.append tail))) z +
        signZ (ssimpDeg s) * evalZ (m.flatMap (fun p => scaleZ p.1 (barCobarBridge X p.2 tail))) z +
        evalZ ((barCobarDiff X tail).flatMap (fun p => m.map (fun q => (p.1 * q.1, q.2.append p.2)))) z := by
      intro m hm; induction m with
      | nil =>
        simp only [List.map_nil, List.flatMap_nil, evalZ, Int.mul_zero, Int.add_zero]
        symm
        induction barCobarDiff X tail with
        | nil => rfl
        | cons p r ihr => simp only [List.flatMap_cons, List.map_nil, List.nil_append]; exact ihr
      | cons p r ihr =>
        rcases p with ⟨c, u⟩
        have hu := hm (c, u) (List.mem_cons_self ..)
        simp only [List.map_cons, List.flatMap_cons, List.map_append, evalZ_append, evalZ_scaleZ]
        rw [ihr (fun q hq => hm q (List.mem_cons_of_mem _ hq)), barCobarDiff_append, hu]
        have hs1 : evalZ ((scaleZ c (barCobarDiff X u)).map (fun q => (q.1, q.2.append tail))) z =
            c * evalZ ((barCobarDiff X u).map (fun q => (q.1, q.2.append tail))) z := by
          clear ihr r hm hu
          induction barCobarDiff X u with
          | nil => simp [scaleZ, evalZ]
          | cons q r2 ih2 =>
            rcases q with ⟨d, t⟩
            simp only [scaleZ, List.map_cons, evalZ] at ih2 ⊢
            rw [ih2]; by_cases h : t.append tail = z <;> simp [h, Int.mul_add]
        have hs3 : evalZ ((barCobarDiff X tail).flatMap (fun q => (q.1 * c, u.append q.2) :: r.map (fun q2 => (q.1 * q2.1, q2.2.append q.2)))) z =
            c * evalZ ((barCobarDiff X tail).map (fun q => (q.1, u.append q.2))) z +
            evalZ ((barCobarDiff X tail).flatMap (fun q => r.map (fun q2 => (q.1 * q2.1, q2.2.append q.2)))) z := by
          clear ihr hm hu hs1
          induction barCobarDiff X tail with
          | nil => simp [evalZ]
          | cons q r2 ih2 =>
            rcases q with ⟨d, t⟩
            simp only [List.flatMap_cons, List.map_cons, evalZ_append, evalZ] at ih2 ⊢
            rw [ih2]; by_cases h : u.append t = z <;> simp [h, Int.mul_add, Int.mul_comm] <;> omega
        rw [hs1, hs3]
        simp only [Int.mul_add]
        have hsgn : (signZ (ssimpDeg s) * c) * (signZ (ssimpDeg s) * evalZ ((barCobarDiff X tail).map (fun q => (q.1, u.append q.2))) z) =
            c * evalZ ((barCobarDiff X tail).map (fun q => (q.1, u.append q.2))) z := by
          rw [← Int.mul_assoc, Int.mul_comm (signZ (ssimpDeg s)) c, Int.mul_assoc c, signZ_mul_self, Int.mul_one]
        rw [hsgn, Int.mul_assoc, Int.mul_assoc]; omega
    rw [hsplit (barCobarUnit X s) (barCobarUnit_deg X s), hbridge_unit s tail]
    -- Use barCobarUnit_chainMap on Term 1!
    have h1 : evalZ (((barCobarUnit X s).flatMap (fun p => scaleZ p.1 (barCobarDiff X p.2))).map (fun p => (p.1, p.2.append tail))) z =
        evalZ ((sBoundary X s).flatMap (fun p => (barCobarUnit X p.2).map (fun q => (p.1 * q.1, q.2.append tail)))) z := by
      have hcongr := evalZ_congr_flatMap (fun u : NEWord (CobarWord X) => [(1, u.append tail)])
        (linComp (barCobarDiff X) (barCobarUnit X) s)
        (linComp (barCobarUnit X) (sBoundary X) s)
        (barCobarUnit_chainMap X s) z
      have hflat : ∀ (l : List (Int × NEWord (CobarWord X))),
          evalZ (l.flatMap (fun p => scaleZ p.1 [(1, p.2.append tail)])) z =
          evalZ (l.map (fun p => (p.1, p.2.append tail))) z := by
        intro l; induction l with
        | nil => rfl
        | cons p r ihr =>
          rcases p with ⟨c, u⟩
          simp only [List.flatMap_cons, List.map_cons, evalZ_append, evalZ_scaleZ, evalZ, Int.add_zero]
          rw [ihr]; split <;> simp
      rw [hflat, hflat] at hcongr
      change evalZ ((linComp (barCobarDiff X) (barCobarUnit X) s).map (fun p => (p.1, p.2.append tail))) z = _
      rw [hcongr]
      simp only [linComp]
      induction sBoundary X s with
      | nil => rfl
      | cons p r ihr =>
        rcases p with ⟨c, x⟩
        simp only [List.flatMap_cons, List.map_append, evalZ_append, ihr]
        congr 1; clear ihr r
        simp only [scaleZ, List.map_map]; rfl
    rw [h1, Int.mul_add]
    have hs1 : signZ (ssimpDeg s) * (signZ (ssimpDeg s) * (if prependToHead X s tail = z then 1 else 0)) =
        if prependToHead X s tail = z then 1 else 0 := by
      rw [← Int.mul_assoc, signZ_mul_self, Int.one_mul]
    have hs2 : signZ (ssimpDeg s) * (signZ (ssimpDeg s) * evalZ ((awCoprod X s).flatMap (fun p =>
        (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (prependToHead X p.2.2 tail))))) z) =
        evalZ ((awCoprod X s).flatMap (fun p =>
          (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (prependToHead X p.2.2 tail))))) z := by
      rw [← Int.mul_assoc, signZ_mul_self, Int.one_mul]
    rw [hs1, hs2]; omega
  -- Now dispatch the 4 cases of w!
  cases w with
  | single u =>
    cases u with
    | single s =>
      -- w = single (single s)
      simp only [barCobarRetract, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, evalZ_scaleZ, Int.one_mul, evalZ, Int.zero_add, barCobarDiff_single_single]
      have hH0 : evalZ ((barCobarHomotopy X (NEWord.single (NEWord.single s))).flatMap
          (fun p => scaleZ p.1 (barCobarDiff X p.2))) z = 0 := rfl
      rw [hH0, Int.zero_add]
      -- Compute H(d_B(single (single s)))!
      have hHd : evalZ (((cobarGenDiff X s).map (fun p => (p.1, NEWord.single p.2))).flatMap
          (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z =
          - evalZ ((awCoprod X s).flatMap (fun p =>
              (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (NEWord.single (NEWord.single p.2.2)))))) z := by
        simp only [cobarGenDiff, List.map_append, List.flatMap_append, evalZ_append, List.map_map]
        have hz : evalZ (((sBoundary X s).map ((fun p : Int × CobarWord X => (p.1, NEWord.single p.2)) ∘
            (fun p => (p.1, NEWord.single p.2)))).flatMap (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z = 0 := by
          induction sBoundary X s with
          | nil => rfl
          | cons p r ihr =>
            simp only [List.map_cons, Function.comp_apply, List.flatMap_cons, evalZ_append, evalZ_scaleZ, barCobarHomotopy, evalZ, Int.mul_zero, Int.zero_add]
            exact ihr
        rw [hz, Int.zero_add]
        induction awCoprod X s with
        | nil => rfl
        | cons p r ihr =>
          rcases p with ⟨c, ⟨a, b⟩⟩
          simp only [List.map_cons, Function.comp_apply, List.flatMap_cons, evalZ_append, evalZ_scaleZ]
          rw [ihr]; simp only [barCobarHomotopy]
          have hs : evalZ ((barCobarUnit X a).map (fun q => (signZ (ssimpDeg a) * q.1, q.2.append (NEWord.single (NEWord.single b))))) z =
              signZ (ssimpDeg a) * evalZ ((barCobarUnit X a).map (fun q => (q.1, q.2.append (NEWord.single (NEWord.single b))))) z := by
            clear ihr r
            induction barCobarUnit X a with
            | nil => simp [evalZ]
            | cons q r2 ih2 =>
              rcases q with ⟨d, u⟩
              simp only [List.map_cons, evalZ, ih2]
              by_cases h : u.append (NEWord.single (NEWord.single b)) = z <;> simp [h, Int.mul_add]
          have hs2 : evalZ ((barCobarUnit X a).map (fun q => (c * q.1, q.2.append (NEWord.single (NEWord.single b))))) z =
              c * evalZ ((barCobarUnit X a).map (fun q => (q.1, q.2.append (NEWord.single (NEWord.single b))))) z := by
            clear ihr r hs
            induction barCobarUnit X a with
            | nil => simp [evalZ]
            | cons q r2 ih2 =>
              rcases q with ⟨d, u⟩
              simp only [List.map_cons, evalZ, ih2]
              by_cases h : u.append (NEWord.single (NEWord.single b)) = z <;> simp [h, Int.mul_add]
          rw [hs, hs2]
          have hsign : (-signZ (ssimpDeg a) * c) * (signZ (ssimpDeg a) * evalZ ((barCobarUnit X a).map (fun q => (q.1, q.2.append (NEWord.single (NEWord.single b))))) z) =
              - (c * evalZ ((barCobarUnit X a).map (fun q => (q.1, q.2.append (NEWord.single (NEWord.single b))))) z) := by
            rw [Int.neg_mul, Int.neg_mul, Int.mul_comm (signZ (ssimpDeg a)) c, Int.mul_assoc c, ← Int.mul_assoc (signZ (ssimpDeg a)), signZ_mul_self, Int.one_mul]
          rw [hsign]; omega
      rw [hHd, barCobarUnit_unfold_right X s z]; omega
    | cons s v =>
      -- w = single (cons s v)
      simp only [barCobarRetract, List.flatMap_nil, evalZ, Int.zero_add]
      have hdH' : evalZ ((barCobarHomotopy X (NEWord.single (NEWord.cons s v))).flatMap
          (fun p => scaleZ p.1 (barCobarDiff X p.2))) z =
          signZ (ssimpDeg s) * evalZ ((sBoundary X s).flatMap (fun p =>
            (barCobarUnit X p.2).map (fun q => (p.1 * q.1, q.2.append (NEWord.single v))))) z +
          (if NEWord.single (NEWord.cons s v) = z then 1 else 0) +
          evalZ ((awCoprod X s).flatMap (fun p =>
            (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (NEWord.single (NEWord.cons p.2.2 v)))))) z +
          evalZ ((barCobarDiff X (NEWord.single v)).flatMap (fun p =>
            (barCobarUnit X s).map (fun q => (p.1 * q.1, q.2.append p.2)))) z :=
        hdH s (NEWord.single v)
      rw [hdH']
      -- Compute H(d_B(single (cons s v)))!
      have hHd : evalZ ((barCobarDiff X (NEWord.single (NEWord.cons s v))).flatMap
          (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z =
          - signZ (ssimpDeg s) * evalZ ((sBoundary X s).flatMap (fun p =>
              (barCobarUnit X p.2).map (fun q => (p.1 * q.1, q.2.append (NEWord.single v))))) z -
          evalZ ((awCoprod X s).flatMap (fun p =>
              (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (NEWord.single (NEWord.cons p.2.2 v)))))) z -
          evalZ ((barCobarDiff X (NEWord.single v)).flatMap (fun p =>
              (barCobarUnit X s).map (fun q => (p.1 * q.1, q.2.append p.2)))) z := by
        simp only [barCobarDiff, liftCoderiv, cobarAInfOps, cobarDiff, cobarGenDiff,
          List.map_append, List.flatMap_append, evalZ_append, List.map_map]
        -- Term A: sBoundary X s
        have hA : evalZ (((sBoundary X s).map ((fun p : Int × CobarWord X => (p.1, NEWord.single p.2)) ∘
            (fun p => (p.1, p.2.append v)) ∘ (fun p => (p.1, NEWord.single p.2)))).flatMap
            (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z =
            - signZ (ssimpDeg s) * evalZ ((sBoundary X s).flatMap (fun p =>
              (barCobarUnit X p.2).map (fun q => (p.1 * q.1, q.2.append (NEWord.single v))))) z := by
          have haux : ∀ (l : List (Int × SSimp X)),
              (∀ p ∈ l, p.2.1 + 1 = s.1) →
              evalZ ((l.map ((fun p : Int × CobarWord X => (p.1, NEWord.single p.2)) ∘
                (fun p => (p.1, p.2.append v)) ∘ (fun p => (p.1, NEWord.single p.2)))).flatMap
                (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z =
              - signZ (ssimpDeg s) * evalZ (l.flatMap (fun p =>
                (barCobarUnit X p.2).map (fun q => (p.1 * q.1, q.2.append (NEWord.single v))))) z := by
            intro l hl; induction l with
            | nil => simp [evalZ]
            | cons p r ihr =>
              rcases p with ⟨c, x⟩
              have hx := hl (c, x) (List.mem_cons_self ..)
              have hsgn : signZ (ssimpDeg x) = - signZ (ssimpDeg s) := by
                have : ssimpDeg s = ssimpDeg x + 1 := by simp only [ssimpDeg, ← hx]; rfl
                rw [this, signZ_add_one, Int.neg_neg]
              simp only [List.map_cons, Function.comp_apply, NEWord.append, List.flatMap_cons, evalZ_append, evalZ_scaleZ, Int.mul_add]
              rw [ihr (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
              simp only [barCobarHomotopy, hsgn]
              congr 1; clear ihr r hl hx hsgn
              induction barCobarUnit X x with
              | nil => simp [evalZ]
              | cons q r2 ih2 =>
                rcases q with ⟨d, u⟩
                simp only [List.map_cons, evalZ]
                by_cases h : u.append (NEWord.single v) = z
                · simp only [h, ↓reduceIte, Int.mul_add, ih2]
                  have hcomm : c * (-signZ (ssimpDeg s) * d) = -signZ (ssimpDeg s) * (c * d) := by
                    rw [← Int.mul_assoc, Int.mul_comm c (-signZ (ssimpDeg s)), Int.mul_assoc]
                  rw [hcomm]
                · simp [h, ih2]
          exact haux (sBoundary X s) (fun p hp => by
            have := sBoundary_deg X s p hp; omega)
        -- Term B: awCoprod X s
        have hB : evalZ (((awCoprod X s).map ((fun p : Int × CobarWord X => (p.1, NEWord.single p.2)) ∘
            (fun p => (p.1, p.2.append v)) ∘ (fun p => (-signZ (ssimpDeg p.2.1) * p.1, NEWord.cons p.2.1 (NEWord.single p.2.2))))).flatMap
            (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z =
            - evalZ ((awCoprod X s).flatMap (fun p =>
              (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (NEWord.single (NEWord.cons p.2.2 v)))))) z := by
          induction awCoprod X s with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, ⟨a, b⟩⟩
            simp only [List.map_cons, Function.comp_apply, NEWord.append, List.flatMap_cons, evalZ_append, evalZ_scaleZ]
            rw [ihr]; simp only [barCobarHomotopy]
            have hinner : (-signZ (ssimpDeg a) * c) * evalZ ((barCobarUnit X a).map (fun q => (signZ (ssimpDeg a) * q.1, q.2.append (NEWord.single (NEWord.cons b v))))) z =
                - evalZ ((barCobarUnit X a).map (fun q => (c * q.1, q.2.append (NEWord.single (NEWord.cons b v))))) z := by
              clear ihr r
              induction barCobarUnit X a with
              | nil => simp [evalZ]
              | cons q r2 ih2 =>
                rcases q with ⟨d, u⟩
                simp only [List.map_cons, evalZ, Int.mul_add, ih2]
                by_cases h : u.append (NEWord.single (NEWord.cons b v)) = z
                · simp only [h, ↓reduceIte]
                  have h1 : (-signZ (ssimpDeg a) * c) * (signZ (ssimpDeg a) * d) = - (c * d) := by
                    rw [Int.neg_mul, Int.neg_mul, Int.mul_comm (signZ (ssimpDeg a)) c, Int.mul_assoc c, ← Int.mul_assoc (signZ (ssimpDeg a)), signZ_mul_self, Int.one_mul]
                  rw [h1]; omega
                · simp [h]
            rw [hinner]; omega
        -- Term C: cobarDiff X v
        have hC : evalZ (((cobarDiff X v).map ((fun p : Int × CobarWord X => (p.1, NEWord.single p.2)) ∘
            (fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2)))).flatMap
            (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z =
            - evalZ (((cobarDiff X v).map (fun p => (p.1, NEWord.single p.2))).flatMap (fun p =>
              (barCobarUnit X s).map (fun q => (p.1 * q.1, q.2.append p.2)))) z := by
          induction cobarDiff X v with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, v'⟩
            simp only [List.map_cons, Function.comp_apply, List.flatMap_cons, evalZ_append, evalZ_scaleZ]
            rw [ihr]; simp only [barCobarHomotopy, signZ_sub_one]
            have hinner : (-signZ (ssimpDeg s) * c) * evalZ ((barCobarUnit X s).map (fun q => (signZ (ssimpDeg s) * q.1, q.2.append (NEWord.single v')))) z =
                - evalZ ((barCobarUnit X s).map (fun q => (c * q.1, q.2.append (NEWord.single v')))) z := by
              clear ihr r
              induction barCobarUnit X s with
              | nil => simp [evalZ]
              | cons q r2 ih2 =>
                rcases q with ⟨d, u⟩
                simp only [List.map_cons, evalZ, Int.mul_add, ih2]
                by_cases h : u.append (NEWord.single v') = z
                · simp only [h, ↓reduceIte]
                  have h1 : (-signZ (ssimpDeg s) * c) * (signZ (ssimpDeg s) * d) = - (c * d) := by
                    rw [Int.neg_mul, Int.neg_mul, Int.mul_comm (signZ (ssimpDeg s)) c, Int.mul_assoc c, ← Int.mul_assoc (signZ (ssimpDeg s)), signZ_mul_self, Int.one_mul]
                  rw [h1]; omega
                · simp [h]
            rw [hinner]; omega
        rw [hA, hB, hC]; omega
      rw [hHd]; simp only [Int.neg_mul]; omega
  | cons u rest =>
    cases u with
    | single s =>
      -- w = cons (single s) rest
      simp only [barCobarRetract, List.flatMap_nil, evalZ, Int.zero_add]
      have hH0 : evalZ ((barCobarHomotopy X (NEWord.cons (NEWord.single s) rest)).flatMap
          (fun p => scaleZ p.1 (barCobarDiff X p.2))) z = 0 := rfl
      rw [hH0, Int.zero_add]
      -- Compute H(d_B(cons (single s) rest))!
      have hcongr := evalZ_congr_flatMap (barCobarHomotopy X)
        (barCobarDiff X (NEWord.cons (NEWord.single s) rest))
        ((cobarGenDiff X s).map (fun p => (p.1, NEWord.cons p.2 rest)) ++
         [(signZ (ssimpDeg s), prependToHead X s rest)] ++
         (barCobarDiff X rest).map (fun p => (signZ (ssimpDeg s) * p.1, NEWord.cons (NEWord.single s) p.2)))
        (fun w' => by
          rw [barCobarDiff_cons_single, evalZ_append, evalZ_append]
          have h2 : evalZ [(signZ (ssimpDeg s), prependToHead X s rest)] w' =
              match rest with
              | NEWord.single v => if NEWord.single (NEWord.cons s v) = w' then signZ (ssimpDeg s) else 0
              | NEWord.cons v rest' => if NEWord.cons (NEWord.cons s v) rest' = w' then signZ (ssimpDeg s) else 0 := by
            cases rest with
            | single v => by_cases h : NEWord.single (NEWord.cons s v) = w' <;> simp [prependToHead, evalZ, h]
            | cons v rest' => by_cases h : NEWord.cons (NEWord.cons s v) rest' = w' <;> simp [prependToHead, evalZ, h]
          have h3 : evalZ ((barCobarDiff X rest).map (fun p => (signZ (ssimpDeg s) * p.1, NEWord.cons (NEWord.single s) p.2))) w' =
              signZ (ssimpDeg s) * evalZ ((barCobarDiff X rest).map (fun p => (p.1, NEWord.cons (NEWord.single s) p.2))) w' := by
            induction barCobarDiff X rest with
            | nil => simp [evalZ]
            | cons p r ihr =>
              rcases p with ⟨c, t⟩
              simp only [List.map_cons, evalZ]
              by_cases h : NEWord.cons (NEWord.single s) t = w' <;> simp [h, Int.mul_add, ihr]
          rw [h2, h3]; cases rest <;> rfl) z
      rw [hcongr]
      simp only [List.flatMap_append, evalZ_append]
      -- Term 3 vanishes because H(cons (single s) _) = []!
      have h3 : evalZ (((barCobarDiff X rest).map (fun p => (signZ (ssimpDeg s) * p.1, NEWord.cons (NEWord.single s) p.2))).flatMap
          (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z = 0 := by
        induction barCobarDiff X rest with
        | nil => rfl
        | cons p r ihr =>
          simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ, barCobarHomotopy, evalZ, Int.mul_zero, Int.zero_add]
          exact ihr
      -- Term 2 = evalZ ((barCobarUnit X s).map (fun p => (p.1, p.2.append rest))) z!
      have h2 : evalZ (([(signZ (ssimpDeg s), prependToHead X s rest)] : List (Int × NEWord (CobarWord X))).flatMap
          (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z =
          evalZ ((barCobarUnit X s).map (fun p => (p.1, p.2.append rest))) z := by
        cases rest with
        | single v =>
          simp only [prependToHead, List.flatMap_cons, List.flatMap_nil, List.append_nil, evalZ_scaleZ, barCobarHomotopy]
          induction barCobarUnit X s with
          | nil => simp [evalZ]
          | cons q r2 ih2 =>
            rcases q with ⟨d, u⟩
            simp only [List.map_cons, evalZ, Int.mul_add, ih2]
            by_cases h : u.append (NEWord.single v) = z
            · simp only [h, ↓reduceIte]; congr 1; rw [← Int.mul_assoc, signZ_mul_self, Int.one_mul]
            · simp [h]
        | cons v rest' =>
          simp only [prependToHead, List.flatMap_cons, List.flatMap_nil, List.append_nil, evalZ_scaleZ, barCobarHomotopy]
          induction barCobarUnit X s with
          | nil => simp [evalZ]
          | cons q r2 ih2 =>
            rcases q with ⟨d, u⟩
            simp only [List.map_cons, evalZ, Int.mul_add, ih2]
            by_cases h : u.append (NEWord.cons v rest') = z
            · simp only [h, ↓reduceIte]; congr 1; rw [← Int.mul_assoc, signZ_mul_self, Int.one_mul]
            · simp [h]
      -- Term 1 = - evalZ ((awCoprod X s).flatMap (fun p => (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (NEWord.cons (NEWord.single p.2.2) rest))))) z!
      have h1 : evalZ (((cobarGenDiff X s).map (fun p => (p.1, NEWord.cons p.2 rest))).flatMap
          (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z =
          - evalZ ((awCoprod X s).flatMap (fun p =>
              (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (NEWord.cons (NEWord.single p.2.2) rest))))) z := by
        simp only [cobarGenDiff, List.map_append, List.flatMap_append, evalZ_append, List.map_map]
        have hz : evalZ (((sBoundary X s).map ((fun p : Int × CobarWord X => (p.1, NEWord.cons p.2 rest)) ∘
            (fun p => (p.1, NEWord.single p.2)))).flatMap (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z = 0 := by
          induction sBoundary X s with
          | nil => rfl
          | cons p r ihr =>
            simp only [List.map_cons, Function.comp_apply, List.flatMap_cons, evalZ_append, evalZ_scaleZ, barCobarHomotopy, evalZ, Int.mul_zero, Int.zero_add]
            exact ihr
        rw [hz, Int.zero_add]
        induction awCoprod X s with
        | nil => rfl
        | cons p r ihr =>
          rcases p with ⟨c, ⟨a, b⟩⟩
          simp only [List.map_cons, Function.comp_apply, List.flatMap_cons, evalZ_append, evalZ_scaleZ]
          rw [ihr]; simp only [barCobarHomotopy]
          have hinner : (-signZ (ssimpDeg a) * c) * evalZ ((barCobarUnit X a).map (fun q => (signZ (ssimpDeg a) * q.1, q.2.append (NEWord.cons (NEWord.single b) rest)))) z =
              - evalZ ((barCobarUnit X a).map (fun q => (c * q.1, q.2.append (NEWord.cons (NEWord.single b) rest)))) z := by
            clear ihr r
            induction barCobarUnit X a with
            | nil => simp [evalZ]
            | cons q r2 ih2 =>
              rcases q with ⟨d, u⟩
              simp only [List.map_cons, evalZ, Int.mul_add, ih2]
              by_cases h : u.append (NEWord.cons (NEWord.single b) rest) = z
              · simp only [h, ↓reduceIte]
                have hsign : (-signZ (ssimpDeg a) * c) * (signZ (ssimpDeg a) * d) = - (c * d) := by
                  rw [Int.neg_mul, Int.neg_mul, Int.mul_comm (signZ (ssimpDeg a)) c, Int.mul_assoc c, ← Int.mul_assoc (signZ (ssimpDeg a)), signZ_mul_self, Int.one_mul]
                rw [hsign]; omega
              · simp [h]
          rw [hinner]; omega
      rw [h1, h2, h3, Int.add_zero]
      -- Unfold barCobarUnit X s on the right via evalZ_congr_flatMap!
      have hunf := evalZ_congr_flatMap (fun u : NEWord (CobarWord X) => [(1, u.append rest)])
        (barCobarUnit X s)
        ((1, NEWord.single (NEWord.single s)) ::
         (awCoprod X s).flatMap (fun p =>
           (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (NEWord.single (NEWord.single p.2.2))))))
        (fun w => by rw [barCobarUnit_unfold_right]; rfl) z
      have hflat : ∀ (l : List (Int × NEWord (CobarWord X))),
          evalZ (l.flatMap (fun p => scaleZ p.1 [(1, p.2.append rest)])) z =
          evalZ (l.map (fun p => (p.1, p.2.append rest))) z := by
        intro l; induction l with
        | nil => rfl
        | cons p r ihr =>
          rcases p with ⟨c, u⟩
          simp only [List.flatMap_cons, List.map_cons, evalZ_append, evalZ_scaleZ, evalZ, Int.add_zero]
          rw [ihr]; split <;> simp
      rw [hflat, hflat] at hunf
      rw [hunf]
      have hassoc : evalZ (List.map (fun p => (p.1, p.2.append rest))
          ((1, NEWord.single (NEWord.single s)) ::
           (awCoprod X s).flatMap (fun p =>
             (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (NEWord.single (NEWord.single p.2.2))))))) z =
          (if NEWord.cons (NEWord.single s) rest = z then 1 else 0) +
          evalZ ((awCoprod X s).flatMap (fun p =>
            (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (NEWord.cons (NEWord.single p.2.2) rest))))) z := by
        simp only [List.map_cons, evalZ, NEWord.append]
        congr 1; congr 1
        rw [List.map_flatMap]
        apply list_flatMap_congr; intro p _
        rw [List.map_map]
        apply List.map_congr_left; intro q _
        simp only [Function.comp_apply, neWord_append_assoc, NEWord.append]
      rw [hassoc]; omega
    | cons s v =>
      -- w = cons (cons s v) rest
      simp only [barCobarRetract, List.flatMap_nil, evalZ, Int.zero_add]
      have hdH' : evalZ ((barCobarHomotopy X (NEWord.cons (NEWord.cons s v) rest)).flatMap
          (fun p => scaleZ p.1 (barCobarDiff X p.2))) z =
          signZ (ssimpDeg s) * evalZ ((sBoundary X s).flatMap (fun p =>
            (barCobarUnit X p.2).map (fun q => (p.1 * q.1, q.2.append (NEWord.cons v rest))))) z +
          (if NEWord.cons (NEWord.cons s v) rest = z then 1 else 0) +
          evalZ ((awCoprod X s).flatMap (fun p =>
            (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (NEWord.cons (NEWord.cons p.2.2 v) rest))))) z +
          evalZ ((barCobarDiff X (NEWord.cons v rest)).flatMap (fun p =>
            (barCobarUnit X s).map (fun q => (p.1 * q.1, q.2.append p.2)))) z :=
        hdH s (NEWord.cons v rest)
      rw [hdH']
      -- Compute H(d_B(cons (cons s v) rest)) using barCobarDiff_cons!
      have hcongr := evalZ_congr_flatMap (barCobarHomotopy X)
        (barCobarDiff X (NEWord.cons (NEWord.cons s v) rest))
        ((cobarDiff X (NEWord.cons s v)).map (fun p => (p.1, NEWord.cons p.2 rest)) ++
         barCobarBridge X (NEWord.single (NEWord.cons s v)) rest ++
         (barCobarDiff X rest).map (fun p => (signZ (barLetterDeg X (NEWord.cons s v)) * p.1, NEWord.cons (NEWord.cons s v) p.2)))
        (fun w' => by
          rw [barCobarDiff_cons, evalZ_append, evalZ_append]
          congr 1
          induction barCobarDiff X rest with
          | nil => simp [evalZ]
          | cons p r ihr =>
            rcases p with ⟨c, t⟩
            simp only [List.map_cons, evalZ]
            by_cases h : NEWord.cons (NEWord.cons s v) t = w' <;> simp [h, Int.mul_add, ihr]) z
      rw [hcongr]
      simp only [List.flatMap_append, evalZ_append]
      -- Term 1: cobarDiff (cons s v) = (cobarGenDiff s).append v ++ signZ (s-1) * cons s (cobarDiff v)
      have h1 : evalZ (((cobarDiff X (NEWord.cons s v)).map (fun p => (p.1, NEWord.cons p.2 rest))).flatMap
          (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z =
          - signZ (ssimpDeg s) * evalZ ((sBoundary X s).flatMap (fun p =>
              (barCobarUnit X p.2).map (fun q => (p.1 * q.1, q.2.append (NEWord.cons v rest))))) z -
          evalZ ((awCoprod X s).flatMap (fun p =>
              (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (NEWord.cons (NEWord.cons p.2.2 v) rest))))) z -
          evalZ (((cobarDiff X v).map (fun p => (p.1, NEWord.cons p.2 rest))).flatMap (fun p =>
              (barCobarUnit X s).map (fun q => (p.1 * q.1, q.2.append p.2)))) z := by
        simp only [cobarDiff, cobarGenDiff, List.map_append, List.flatMap_append, evalZ_append, List.map_map]
        have hA : evalZ (((sBoundary X s).map ((fun p : Int × CobarWord X => (p.1, NEWord.cons p.2 rest)) ∘
            (fun p => (p.1, p.2.append v)) ∘ (fun p => (p.1, NEWord.single p.2)))).flatMap
            (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z =
            - signZ (ssimpDeg s) * evalZ ((sBoundary X s).flatMap (fun p =>
              (barCobarUnit X p.2).map (fun q => (p.1 * q.1, q.2.append (NEWord.cons v rest))))) z := by
          have haux : ∀ (l : List (Int × SSimp X)),
              (∀ p ∈ l, p.2.1 + 1 = s.1) →
              evalZ ((l.map ((fun p : Int × CobarWord X => (p.1, NEWord.cons p.2 rest)) ∘
                (fun p => (p.1, p.2.append v)) ∘ (fun p => (p.1, NEWord.single p.2)))).flatMap
                (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z =
              - signZ (ssimpDeg s) * evalZ (l.flatMap (fun p =>
                (barCobarUnit X p.2).map (fun q => (p.1 * q.1, q.2.append (NEWord.cons v rest))))) z := by
            intro l hl; induction l with
            | nil => simp [evalZ]
            | cons p r ihr =>
              rcases p with ⟨c, x⟩
              have hx := hl (c, x) (List.mem_cons_self ..)
              have hsgn : signZ (ssimpDeg x) = - signZ (ssimpDeg s) := by
                have : ssimpDeg s = ssimpDeg x + 1 := by simp only [ssimpDeg, ← hx]; rfl
                rw [this, signZ_add_one, Int.neg_neg]
              simp only [List.map_cons, Function.comp_apply, NEWord.append, List.flatMap_cons, evalZ_append, evalZ_scaleZ, Int.mul_add]
              rw [ihr (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
              simp only [barCobarHomotopy, hsgn]
              congr 1; clear ihr r hl hx hsgn
              induction barCobarUnit X x with
              | nil => simp [evalZ]
              | cons q r2 ih2 =>
                rcases q with ⟨d, u⟩
                simp only [List.map_cons, evalZ]
                by_cases h : u.append (NEWord.cons v rest) = z
                · simp only [h, ↓reduceIte, Int.mul_add, ih2]
                  have hcomm : c * (-signZ (ssimpDeg s) * d) = -signZ (ssimpDeg s) * (c * d) := by
                    rw [← Int.mul_assoc, Int.mul_comm c (-signZ (ssimpDeg s)), Int.mul_assoc]
                  rw [hcomm]
                · simp [h, ih2]
          exact haux (sBoundary X s) (fun p hp => by have := sBoundary_deg X s p hp; omega)
        have hB : evalZ (((awCoprod X s).map ((fun p : Int × CobarWord X => (p.1, NEWord.cons p.2 rest)) ∘
            (fun p => (p.1, p.2.append v)) ∘ (fun p => (-signZ (ssimpDeg p.2.1) * p.1, NEWord.cons p.2.1 (NEWord.single p.2.2))))).flatMap
            (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z =
            - evalZ ((awCoprod X s).flatMap (fun p =>
              (barCobarUnit X p.2.1).map (fun q => (p.1 * q.1, q.2.append (NEWord.cons (NEWord.cons p.2.2 v) rest))))) z := by
          induction awCoprod X s with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, ⟨a, b⟩⟩
            simp only [List.map_cons, Function.comp_apply, NEWord.append, List.flatMap_cons, evalZ_append, evalZ_scaleZ]
            rw [ihr]; simp only [barCobarHomotopy]
            have hinner : (-signZ (ssimpDeg a) * c) * evalZ ((barCobarUnit X a).map (fun q => (signZ (ssimpDeg a) * q.1, q.2.append (NEWord.cons (NEWord.cons b v) rest)))) z =
                - evalZ ((barCobarUnit X a).map (fun q => (c * q.1, q.2.append (NEWord.cons (NEWord.cons b v) rest)))) z := by
              clear ihr r
              induction barCobarUnit X a with
              | nil => simp [evalZ]
              | cons q r2 ih2 =>
                rcases q with ⟨d, u⟩
                simp only [List.map_cons, evalZ, Int.mul_add, ih2]
                by_cases h : u.append (NEWord.cons (NEWord.cons b v) rest) = z
                · simp only [h, ↓reduceIte]
                  have hsign : (-signZ (ssimpDeg a) * c) * (signZ (ssimpDeg a) * d) = - (c * d) := by
                    rw [Int.neg_mul, Int.neg_mul, Int.mul_comm (signZ (ssimpDeg a)) c, Int.mul_assoc c, ← Int.mul_assoc (signZ (ssimpDeg a)), signZ_mul_self, Int.one_mul]
                  rw [hsign]; omega
                · simp [h]
            rw [hinner]; omega
        have hC : evalZ (((cobarDiff X v).map ((fun p : Int × CobarWord X => (p.1, NEWord.cons p.2 rest)) ∘
            (fun p => (signZ (ssimpDeg s - 1) * p.1, NEWord.cons s p.2)))).flatMap
            (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z =
            - evalZ (((cobarDiff X v).map (fun p => (p.1, NEWord.cons p.2 rest))).flatMap (fun p =>
              (barCobarUnit X s).map (fun q => (p.1 * q.1, q.2.append p.2)))) z := by
          induction cobarDiff X v with
          | nil => rfl
          | cons p r ihr =>
            rcases p with ⟨c, v'⟩
            simp only [List.map_cons, Function.comp_apply, List.flatMap_cons, evalZ_append, evalZ_scaleZ]
            rw [ihr]; simp only [barCobarHomotopy, signZ_sub_one]
            have hinner : (-signZ (ssimpDeg s) * c) * evalZ ((barCobarUnit X s).map (fun q => (signZ (ssimpDeg s) * q.1, q.2.append (NEWord.cons v' rest)))) z =
                - evalZ ((barCobarUnit X s).map (fun q => (c * q.1, q.2.append (NEWord.cons v' rest)))) z := by
              clear ihr r
              induction barCobarUnit X s with
              | nil => simp [evalZ]
              | cons q r2 ih2 =>
                rcases q with ⟨d, u⟩
                simp only [List.map_cons, evalZ, Int.mul_add, ih2]
                by_cases h : u.append (NEWord.cons v' rest) = z
                · simp only [h, ↓reduceIte]
                  have hsign : (-signZ (ssimpDeg s) * c) * (signZ (ssimpDeg s) * d) = - (c * d) := by
                    rw [Int.neg_mul, Int.neg_mul, Int.mul_comm (signZ (ssimpDeg s)) c, Int.mul_assoc c, ← Int.mul_assoc (signZ (ssimpDeg s)), signZ_mul_self, Int.one_mul]
                  rw [hsign]; omega
                · simp [h]
            rw [hinner]; omega
        rw [hA, hB, hC]; omega
      -- Term 2 + Term 3 + Term 1c = - evalZ ((barCobarDiff X (cons v rest)).flatMap (fun p => (barCobarUnit X s).map ...)) z!
      have hdeg_sv : barLetterDeg X (NEWord.cons s v) = ssimpDeg s - 1 + barLetterDeg X v := by
        simp only [barLetterDeg, cobarDeg, NEWord.deg]; omega
      have hsgn_sv : signZ (barLetterDeg X (NEWord.cons s v)) * signZ (ssimpDeg s) = - signZ (barLetterDeg X v) := by
        rw [hdeg_sv, signZ_add, signZ_sub_one, Int.neg_mul, Int.neg_mul, Int.mul_comm (signZ (ssimpDeg s)) (signZ (barLetterDeg X v)), Int.mul_assoc, signZ_mul_self, Int.mul_one]
      have h2 : evalZ ((barCobarBridge X (NEWord.single (NEWord.cons s v)) rest).flatMap
          (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z =
          - evalZ ((barCobarBridge X (NEWord.single v) rest).flatMap (fun p =>
              (barCobarUnit X s).map (fun q => (p.1 * q.1, q.2.append p.2)))) z := by
        cases rest with
        | single t =>
          simp only [barCobarBridge, NEWord.append, List.flatMap_cons, List.flatMap_nil, List.append_nil, evalZ_scaleZ, barCobarHomotopy]
          induction barCobarUnit X s with
          | nil => simp [evalZ]
          | cons q r2 ih2 =>
            rcases q with ⟨d, u⟩
            simp only [List.map_cons, evalZ, Int.mul_add, ih2]
            by_cases h : u.append (NEWord.single (v.append t)) = z
            · simp only [h, ↓reduceIte]
              have hsign : signZ (barLetterDeg X (NEWord.cons s v)) * (signZ (ssimpDeg s) * d) = - (signZ (barLetterDeg X v) * d) := by
                rw [← Int.mul_assoc, hsgn_sv, Int.neg_mul]
              rw [hsign]; omega
            · simp [h]
        | cons t rest' =>
          simp only [barCobarBridge, NEWord.append, List.flatMap_cons, List.flatMap_nil, List.append_nil, evalZ_scaleZ, barCobarHomotopy]
          induction barCobarUnit X s with
          | nil => simp [evalZ]
          | cons q r2 ih2 =>
            rcases q with ⟨d, u⟩
            simp only [List.map_cons, evalZ, Int.mul_add, ih2]
            by_cases h : u.append (NEWord.cons (v.append t) rest') = z
            · simp only [h, ↓reduceIte]
              have hsign : signZ (barLetterDeg X (NEWord.cons s v)) * (signZ (ssimpDeg s) * d) = - (signZ (barLetterDeg X v) * d) := by
                rw [← Int.mul_assoc, hsgn_sv, Int.neg_mul]
              rw [hsign]; omega
            · simp [h]
      have h3 : evalZ (((barCobarDiff X rest).map (fun p => (signZ (barLetterDeg X (NEWord.cons s v)) * p.1, NEWord.cons (NEWord.cons s v) p.2))).flatMap
          (fun p => scaleZ p.1 (barCobarHomotopy X p.2))) z =
          - evalZ (((barCobarDiff X rest).map (fun p => (signZ (barLetterDeg X v) * p.1, NEWord.cons v p.2))).flatMap (fun p =>
              (barCobarUnit X s).map (fun q => (p.1 * q.1, q.2.append p.2)))) z := by
        induction barCobarDiff X rest with
        | nil => rfl
        | cons p r ihr =>
          rcases p with ⟨c, rest'⟩
          simp only [List.map_cons, List.flatMap_cons, evalZ_append, evalZ_scaleZ]
          rw [ihr]; simp only [barCobarHomotopy]
          have hinner : (signZ (barLetterDeg X (NEWord.cons s v)) * c) * evalZ ((barCobarUnit X s).map (fun q => (signZ (ssimpDeg s) * q.1, q.2.append (NEWord.cons v rest')))) z =
              - evalZ ((barCobarUnit X s).map (fun q => ((signZ (barLetterDeg X v) * c) * q.1, q.2.append (NEWord.cons v rest')))) z := by
            clear ihr r
            induction barCobarUnit X s with
            | nil => simp [evalZ]
            | cons q r2 ih2 =>
              rcases q with ⟨d, u⟩
              simp only [List.map_cons, evalZ, Int.mul_add, ih2]
              by_cases h : u.append (NEWord.cons v rest') = z
              · simp only [h, ↓reduceIte]
                have hsign : (signZ (barLetterDeg X (NEWord.cons s v)) * c) * (signZ (ssimpDeg s) * d) = - (signZ (barLetterDeg X v) * c * d) := by
                  rw [Int.mul_assoc, ← Int.mul_assoc c, Int.mul_comm c (signZ (ssimpDeg s)), Int.mul_assoc (signZ (ssimpDeg s)), ← Int.mul_assoc, hsgn_sv, Int.neg_mul]
                  congr 1; exact (Int.mul_assoc _ _ _).symm
                rw [hsign]; omega
              · simp [h]
          rw [hinner]; omega
      -- And expand barCobarDiff X (cons v rest) in hdH using evalZ_congr_flatMap!
      have hdiff_tail := evalZ_congr_flatMap (fun u : NEWord (CobarWord X) =>
          (barCobarUnit X s).map (fun q => (q.1, q.2.append u)))
        (barCobarDiff X (NEWord.cons v rest))
        ((cobarDiff X v).map (fun p => (p.1, NEWord.cons p.2 rest)) ++
         barCobarBridge X (NEWord.single v) rest ++
         (barCobarDiff X rest).map (fun p => (signZ (barLetterDeg X v) * p.1, NEWord.cons v p.2)))
        (fun w' => by
          rw [barCobarDiff_cons, evalZ_append, evalZ_append]
          congr 1
          induction barCobarDiff X rest with
          | nil => simp [evalZ]
          | cons p r ihr =>
            rcases p with ⟨c, t⟩
            simp only [List.map_cons, evalZ]
            by_cases h : NEWord.cons v t = w' <;> simp [h, Int.mul_add, ihr]) z
      have hflat2 : ∀ (l : List (Int × NEWord (CobarWord X))),
          evalZ (l.flatMap (fun p => scaleZ p.1 ((barCobarUnit X s).map (fun q => (q.1, q.2.append p.2))))) z =
          evalZ (l.flatMap (fun p => (barCobarUnit X s).map (fun q => (p.1 * q.1, q.2.append p.2)))) z := by
        intro l; induction l with
        | nil => rfl
        | cons p r ihr =>
          rcases p with ⟨c, u⟩
          simp only [List.flatMap_cons, evalZ_append]
          rw [ihr]; simp only [scaleZ, List.map_map]; rfl
      rw [hflat2, hflat2] at hdiff_tail
      rw [hdiff_tail, List.flatMap_append, List.flatMap_append, evalZ_append, evalZ_append, h1, h2, h3]
      simp only [Int.neg_mul, Int.add_zero]
      have hcancel : ∀ (a b c d e f : Int), a + b + c + (d + e + f) + ((-a - c - d) + -e + -f) = b := by
        intro a b c d e f; omega
      exact hcancel _ _ _ _ _ _

private lemma barCobar_homotopyEquiv (X : ReducedSSet) :
    ∃ H : LinMap (NEWord (CobarWord X)) (NEWord (CobarWord X)),
      LinEq (linComp (barCobarRetract X) (barCobarUnit X)) linId ∧
      LinEq (linAdd (linComp (barCobarUnit X) (barCobarRetract X))
                    (linAdd (linComp (barCobarDiff X) H) (linComp H (barCobarDiff X))))
            linId :=
  ⟨barCobarHomotopy X, barCobarRetract_unit X, barCobar_homotopy_eq X⟩

end OMA.S_mo_360628

theorem OMA.solution : type_of% @OMA.S_mo_360628.main :=
  ⟨OMA.S_mo_360628.part1,
   fun X =>
     ⟨OMA.S_mo_360628.sBoundary_sq X,
      OMA.S_mo_360628.awCoprod_coassoc X,
      OMA.S_mo_360628.awCoprod_leibniz X,
      OMA.S_mo_360628.cobar_stasheff X,
      OMA.S_mo_360628.barCobarUnit_chainMap X,
      OMA.S_mo_360628.barCobarUnit_coalgMap X,
      OMA.S_mo_360628.barCobar_homotopyEquiv X⟩,
   OMA.S_mo_360628.part3⟩

