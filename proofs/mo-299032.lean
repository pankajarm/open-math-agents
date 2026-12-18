import OMAStatements.S_mo_299032

open OMA.S_mo_299032

namespace OMA.P_mo_299032

/-! ### Section 1: `FreeMod` basic algebra -/

private lemma freeMod_ext {α k : Type} [DecidableEq α] [AddCommMonoid k]
    {x y : FreeMod α k} (h : ∀ a, FreeMod.coeff x a = FreeMod.coeff y a) : x = y := by
  revert h
  refine Quot.inductionOn x fun l₁ => Quot.inductionOn y fun l₂ h => Quot.sound h

private lemma freeMod_coeff_ofList {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (l : List (k × α)) (a : α) : FreeMod.coeff (FreeMod.ofList l) a = listCoeff l a := rfl

private lemma freeMod_coeff_zero {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (a : α) : FreeMod.coeff (FreeMod.zero : FreeMod α k) a = 0 := rfl

private lemma freeMod_coeff_single {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (c : k) (a b : α) :
    FreeMod.coeff (FreeMod.single c a) b = if a = b then c else 0 := by
  simp [FreeMod.single, freeMod_coeff_ofList, listCoeff]

private lemma freeMod_coeff_add {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (x y : FreeMod α k) (a : α) :
    FreeMod.coeff (FreeMod.add x y) a = FreeMod.coeff x a + FreeMod.coeff y a := by
  refine Quot.inductionOn x fun l₁ => Quot.inductionOn y fun l₂ => ?_
  change listCoeff (l₁ ++ l₂) a = listCoeff l₁ a + listCoeff l₂ a
  simp [listCoeff, List.map_append, List.sum_append]

private lemma freeMod_coeff_neg {α k : Type} [DecidableEq α] [AddCommGroup k]
    (x : FreeMod α k) (a : α) :
    FreeMod.coeff (FreeMod.neg x) a = -FreeMod.coeff x a := by
  refine Quot.inductionOn x fun l => ?_
  change listCoeff (l.map fun p => (-p.1, p.2)) a = -listCoeff l a
  induction l with
  | nil => simp [listCoeff]
  | cons p t ih =>
    simp only [List.map_cons, listCoeff, List.sum_cons] at ih ⊢
    by_cases hp : p.2 = a
    · simp only [hp, ↓reduceIte, neg_add]; rw [ih]
    · simp only [hp, ↓reduceIte, zero_add]; exact ih

private lemma freeMod_coeff_sub {α k : Type} [DecidableEq α] [AddCommGroup k]
    (x y : FreeMod α k) (a : α) :
    FreeMod.coeff (FreeMod.sub x y) a = FreeMod.coeff x a - FreeMod.coeff y a := by
  rw [FreeMod.sub, freeMod_coeff_add, freeMod_coeff_neg, sub_eq_add_neg]

private lemma freeMod_coeff_smul {α k : Type} [DecidableEq α] [CommRing k]
    (r : k) (x : FreeMod α k) (a : α) :
    FreeMod.coeff (FreeMod.smul r x) a = r * FreeMod.coeff x a := by
  refine Quot.inductionOn x fun l => ?_
  change listCoeff (l.map fun p => (r * p.1, p.2)) a = r * listCoeff l a
  induction l with
  | nil => simp [listCoeff]
  | cons p t ih =>
    simp only [List.map_cons, listCoeff, List.sum_cons] at ih ⊢
    by_cases hp : p.2 = a
    · simp only [hp, ↓reduceIte, mul_add]; rw [ih]
    · simp only [hp, ↓reduceIte, zero_add]; exact ih

private lemma freeMod_add_zero {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (x : FreeMod α k) : FreeMod.add x FreeMod.zero = x :=
  freeMod_ext fun a => by rw [freeMod_coeff_add, freeMod_coeff_zero, add_zero]

private lemma freeMod_zero_add {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (x : FreeMod α k) : FreeMod.add FreeMod.zero x = x :=
  freeMod_ext fun a => by rw [freeMod_coeff_add, freeMod_coeff_zero, zero_add]

private lemma freeMod_add_assoc {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (x y z : FreeMod α k) :
    FreeMod.add (FreeMod.add x y) z = FreeMod.add x (FreeMod.add y z) :=
  freeMod_ext fun a => by simp [freeMod_coeff_add, add_assoc]

private lemma freeMod_add_comm {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (x y : FreeMod α k) : FreeMod.add x y = FreeMod.add y x :=
  freeMod_ext fun a => by simp [freeMod_coeff_add, add_comm]

private lemma freeMod_smul_add {α k : Type} [DecidableEq α] [CommRing k]
    (r : k) (x y : FreeMod α k) :
    FreeMod.smul r (FreeMod.add x y) = FreeMod.add (FreeMod.smul r x) (FreeMod.smul r y) :=
  freeMod_ext fun a => by simp [freeMod_coeff_smul, freeMod_coeff_add, mul_add]

private lemma freeMod_smul_zero {α k : Type} [DecidableEq α] [CommRing k]
    (r : k) : FreeMod.smul r (FreeMod.zero : FreeMod α k) = FreeMod.zero :=
  freeMod_ext fun a => by simp [freeMod_coeff_smul, freeMod_coeff_zero]

private lemma freeMod_one_smul {α k : Type} [DecidableEq α] [CommRing k]
    (x : FreeMod α k) : FreeMod.smul (1 : k) x = x :=
  freeMod_ext fun a => by simp [freeMod_coeff_smul]

private lemma freeMod_smul_smul {α k : Type} [DecidableEq α] [CommRing k]
    (r s : k) (x : FreeMod α k) :
    FreeMod.smul r (FreeMod.smul s x) = FreeMod.smul (r * s) x :=
  freeMod_ext fun a => by simp [freeMod_coeff_smul, mul_assoc]

private lemma freeMod_ofList_cons {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (c : k) (a : α) (l : List (k × α)) :
    FreeMod.ofList ((c, a) :: l) = FreeMod.add (FreeMod.single c a) (FreeMod.ofList l) :=
  freeMod_ext fun b => by
    simp [FreeMod.single, freeMod_coeff_add, freeMod_coeff_ofList, listCoeff]

private lemma freeMod_single_eq_smul {α k : Type} [DecidableEq α] [CommRing k]
    (c : k) (a : α) : FreeMod.single c a = FreeMod.smul c (FreeMod.single (1 : k) a) :=
  freeMod_ext fun b => by
    simp only [freeMod_coeff_single, freeMod_coeff_smul]
    split <;> simp

private lemma freeMod_lift_zero {α β k : Type} [DecidableEq α] [DecidableEq β] [CommRing k]
    (f : α → List (k × β)) : FreeMod.lift f FreeMod.zero = FreeMod.zero := rfl

private lemma freeMod_lift_add {α β k : Type} [DecidableEq α] [DecidableEq β] [CommRing k]
    (f : α → List (k × β)) (x y : FreeMod α k) :
    FreeMod.lift f (FreeMod.add x y) = FreeMod.add (FreeMod.lift f x) (FreeMod.lift f y) := by
  refine Quot.inductionOn x fun l₁ => Quot.inductionOn y fun l₂ => ?_
  exact freeMod_ext fun b => by
    change listCoeff (listFlatMap f (l₁ ++ l₂)) b = listCoeff (listFlatMap f l₁ ++ listFlatMap f l₂) b
    simp [listFlatMap, listCoeff, List.flatMap_append, List.map_append, List.sum_append]

private lemma freeMod_lift_smul {α β k : Type} [DecidableEq α] [DecidableEq β] [CommRing k]
    (f : α → List (k × β)) (r : k) (x : FreeMod α k) :
    FreeMod.lift f (FreeMod.smul r x) = FreeMod.smul r (FreeMod.lift f x) := by
  refine Quot.inductionOn x fun l => ?_
  exact freeMod_ext fun b => by
    rw [freeMod_coeff_smul]
    change listCoeff (listFlatMap f (l.map fun p => (r * p.1, p.2))) b =
      r * listCoeff (listFlatMap f l) b
    induction l with
    | nil => simp [listFlatMap, listCoeff]
    | cons p t ih =>
      simp only [List.map_cons, listFlatMap, List.flatMap_cons, listCoeff,
        List.map_append, List.sum_append, mul_add] at ih ⊢
      rw [ih]; congr 1; clear ih t
      induction (f p.2) with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.map_cons, List.sum_cons, mul_assoc] at ihy ⊢
        by_cases hy : y.2 = b
        · simp only [hy, ↓reduceIte, mul_add]; rw [ihy]
        · simp only [hy, ↓reduceIte, zero_add]; exact ihy

private lemma freeMod_lift_single {α β k : Type} [DecidableEq α] [DecidableEq β] [CommRing k]
    (f : α → List (k × β)) (c : k) (a : α) :
    FreeMod.lift f (FreeMod.single c a) = FreeMod.smul c (FreeMod.ofList (f a)) := by
  exact freeMod_ext fun b => by
    rw [freeMod_coeff_smul]
    change listCoeff (listFlatMap f [(c, a)]) b = c * listCoeff (f a) b
    simp only [listFlatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    induction (f a) with
    | nil => simp [listCoeff]
    | cons y ys ih =>
      simp only [List.map_cons, listCoeff, List.sum_cons] at ih ⊢
      by_cases hy : y.2 = b
      · simp only [hy, ↓reduceIte, mul_add]; rw [ih]
      · simp only [hy, ↓reduceIte, zero_add]; exact ih

private lemma freeMod_lift_single_one {α β k : Type} [DecidableEq α] [DecidableEq β] [CommRing k]
    (f : α → List (k × β)) (a : α) :
    FreeMod.lift f (FreeMod.single (1 : k) a) = FreeMod.ofList (f a) := by
  rw [freeMod_lift_single, freeMod_one_smul]

private lemma freeMod_listSum_append {α k : Type} [DecidableEq α] [AddCommMonoid k]
    (l₁ l₂ : List (FreeMod α k)) :
    FreeMod.listSum (l₁ ++ l₂) = FreeMod.add (FreeMod.listSum l₁) (FreeMod.listSum l₂) := by
  induction l₁ with
  | nil => simp [FreeMod.listSum, freeMod_zero_add]
  | cons a t ih => simp only [List.cons_append, FreeMod.listSum, ih, freeMod_add_assoc]

/-! ### Section 2: Path helpers and `gMul` / `d0Mul` algebra -/

private lemma extArrowsTgt_append {Q : Quiver} (u : Fin Q.nV) (l₁ l₂ : List (ExtArrow Q)) :
    extArrowsTgt Q u (l₁ ++ l₂) = extArrowsTgt Q (extArrowsTgt Q u l₁) l₂ := by
  induction l₁ generalizing u with
  | nil => rfl
  | cons e es ih => exact ih e.tgt

private lemma extPath_mul_assoc {Q : Quiver} (p q r : ExtPath Q) :
    (ExtPath.mul p q).bind (fun pq => ExtPath.mul pq r) =
    (ExtPath.mul q r).bind (fun qr => ExtPath.mul p qr) := by
  unfold ExtPath.mul
  by_cases h1 : p.tgt = q.src <;> by_cases h2 : q.tgt = r.src
  · simp only [h1, h2, ↓reduceDIte, Option.bind_some]
    have h12 : extArrowsTgt Q p.src (p.arrows ++ q.arrows) = r.src := by
      rw [extArrowsTgt_append]; change extArrowsTgt Q p.src p.arrows = q.src at h1; rw [h1]; exact h2
    simp only [ExtPath.tgt, h12, ↓reduceDIte]
    congr 1; cases p; cases q; cases r; simp [List.append_assoc]
  · simp only [h1, h2, ↓reduceDIte, Option.bind_some, Option.bind_none]
    have h12 : ¬ extArrowsTgt Q p.src (p.arrows ++ q.arrows) = r.src := by
      rw [extArrowsTgt_append]; change extArrowsTgt Q p.src p.arrows = q.src at h1; rw [h1]; exact h2
    simp only [ExtPath.tgt, h12, ↓reduceDIte]
  · simp only [h1, h2, ↓reduceDIte, Option.bind_some, Option.bind_none]
  · simp only [h1, h2, ↓reduceDIte, Option.bind_none]

private lemma extPath_nil_mul {Q : Quiver} (v : Fin Q.nV) (p : ExtPath Q) :
    ExtPath.mul (ExtPath.nil v) p = if v = p.src then some p else none := by
  unfold ExtPath.mul
  by_cases h : v = p.src
  · subst h; simp [ExtPath.nil, ExtPath.tgt, extArrowsTgt]
  · simp [ExtPath.nil, ExtPath.tgt, extArrowsTgt, h]

private lemma extPath_mul_nil {Q : Quiver} (p : ExtPath Q) (v : Fin Q.nV) :
    ExtPath.mul p (ExtPath.nil v) = if p.tgt = v then some p else none := by
  unfold ExtPath.mul
  by_cases h : p.tgt = v
  · simp [ExtPath.nil, h]
  · simp [ExtPath.nil, h]

private lemma gMul_add_left {Q : Quiver} {k : Type} [CommRing k]
    (x y z : GinzburgAlg Q k) :
    gMul (FreeMod.add x y) z = FreeMod.add (gMul x z) (gMul y z) := by
  refine Quot.inductionOn z fun l => ?_
  exact freeMod_lift_add _ x y

private lemma gMul_add_right {Q : Quiver} {k : Type} [CommRing k]
    (x y z : GinzburgAlg Q k) :
    gMul x (FreeMod.add y z) = FreeMod.add (gMul x y) (gMul x z) := by
  refine Quot.inductionOn x fun l₁ => Quot.inductionOn y fun l₂ => Quot.inductionOn z fun l₃ => ?_
  exact freeMod_ext fun r => by
    rw [freeMod_coeff_add]
    change listCoeff (gMulList l₁ (l₂ ++ l₃)) r =
      listCoeff (gMulList l₁ l₂) r + listCoeff (gMulList l₁ l₃) r
    induction l₁ with
    | nil => simp [gMulList, listFlatMap, listCoeff]
    | cons a t ih =>
      simp only [gMulList, listFlatMap, List.flatMap_cons, List.filterMap_append,
        List.map_append, listCoeff, List.sum_append] at ih ⊢
      rw [ih]; ac_rfl

private lemma gMul_zero_left {Q : Quiver} {k : Type} [CommRing k] (x : GinzburgAlg Q k) :
    gMul FreeMod.zero x = FreeMod.zero := by
  refine Quot.inductionOn x fun l => rfl

private lemma gMul_zero_right {Q : Quiver} {k : Type} [CommRing k] (x : GinzburgAlg Q k) :
    gMul x FreeMod.zero = FreeMod.zero := by
  refine Quot.inductionOn x fun l => freeMod_ext fun r => by
    change listCoeff (gMulList l []) r = 0
    induction l with
    | nil => rfl
    | cons a t ih => simp [gMulList, listFlatMap, listCoeff] at ih ⊢; exact ih

private lemma gMul_smul_left {Q : Quiver} {k : Type} [CommRing k]
    (r : k) (x y : GinzburgAlg Q k) :
    gMul (FreeMod.smul r x) y = FreeMod.smul r (gMul x y) := by
  refine Quot.inductionOn y fun l => freeMod_lift_smul _ r x

private lemma gMul_smul_right {Q : Quiver} {k : Type} [CommRing k]
    (r : k) (x y : GinzburgAlg Q k) :
    gMul x (FreeMod.smul r y) = FreeMod.smul r (gMul x y) := by
  refine Quot.inductionOn x fun l₁ => Quot.inductionOn y fun l₂ => freeMod_ext fun b => by
    rw [freeMod_coeff_smul]
    change listCoeff (gMulList l₁ (l₂.map fun p => (r * p.1, p.2))) b =
      r * listCoeff (gMulList l₁ l₂) b
    induction l₁ with
    | nil => simp [gMulList, listFlatMap, listCoeff]
    | cons a t ih =>
      simp only [gMulList, listFlatMap, List.flatMap_cons, listCoeff,
        List.map_append, List.sum_append, mul_add] at ih ⊢
      rw [ih]; congr 1; clear ih t
      induction l₂ with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.map_cons, List.filterMap_cons] at ihy ⊢
        cases ExtPath.mul a.2 y.2 with
        | none => exact ihy
        | some s =>
          simp only [Option.map_some, List.map_cons, List.sum_cons] at ihy ⊢
          by_cases hs : s = b
          · subst hs; simp only [↓reduceIte, mul_add]; rw [ihy, mul_left_comm]
          · simp only [hs, ↓reduceIte, zero_add]; exact ihy

private lemma gMul_single_single {Q : Quiver} {k : Type} [CommRing k]
    (c₁ c₂ : k) (p q : ExtPath Q) :
    gMul (FreeMod.single c₁ p) (FreeMod.single c₂ q) =
      match ExtPath.mul p q with
      | some r => FreeMod.single (c₁ * c₂) r
      | none => FreeMod.zero := by
  change FreeMod.ofList (gMulList [(c₁, p)] [(c₂, q)]) = _
  cases h : ExtPath.mul p q <;> simp [gMulList, listFlatMap, h, FreeMod.single, FreeMod.zero]

private lemma gMul_assoc {Q : Quiver} {k : Type} [CommRing k]
    (x y z : GinzburgAlg Q k) : gMul (gMul x y) z = gMul x (gMul y z) := by
  refine Quot.inductionOn x fun l₁ => ?_
  change gMul (gMul (FreeMod.ofList l₁) y) z = gMul (FreeMod.ofList l₁) (gMul y z)
  induction l₁ with
  | nil =>
    change gMul (gMul FreeMod.zero y) z = gMul FreeMod.zero (gMul y z)
    rw [gMul_zero_left, gMul_zero_left, gMul_zero_left]
  | cons a t ih =>
    rw [freeMod_ofList_cons, gMul_add_left, gMul_add_left, gMul_add_left, ih]
    congr 1; clear ih t
    refine Quot.inductionOn y fun l₂ => ?_
    change gMul (gMul (FreeMod.single a.1 a.2) (FreeMod.ofList l₂)) z =
      gMul (FreeMod.single a.1 a.2) (gMul (FreeMod.ofList l₂) z)
    induction l₂ with
    | nil =>
      change gMul (gMul _ FreeMod.zero) z = gMul _ (gMul FreeMod.zero z)
      rw [gMul_zero_right, gMul_zero_left, gMul_zero_right]
    | cons b t₂ ih₂ =>
      rw [freeMod_ofList_cons, gMul_add_right, gMul_add_left, gMul_add_left, gMul_add_right, ih₂]
      congr 1; clear ih₂ t₂
      refine Quot.inductionOn z fun l₃ => ?_
      change gMul (gMul (FreeMod.single a.1 a.2) (FreeMod.single b.1 b.2)) (FreeMod.ofList l₃) =
        gMul (FreeMod.single a.1 a.2) (gMul (FreeMod.single b.1 b.2) (FreeMod.ofList l₃))
      induction l₃ with
      | nil =>
        change gMul _ FreeMod.zero = gMul _ (gMul _ FreeMod.zero)
        rw [gMul_zero_right, gMul_zero_right, gMul_zero_right]
      | cons c t₃ ih₃ =>
        rw [freeMod_ofList_cons, gMul_add_right, gMul_add_right, gMul_add_right, ih₃]
        congr 1; clear ih₃ t₃
        rw [gMul_single_single, gMul_single_single]
        have hass := extPath_mul_assoc a.2 b.2 c.2
        cases h1 : ExtPath.mul a.2 b.2 with
        | none =>
          rw [h1, Option.bind_none] at hass
          rw [gMul_zero_left]
          cases h2 : ExtPath.mul b.2 c.2 with
          | none => rw [gMul_zero_right]
          | some bc =>
            rw [h2, Option.bind_some] at hass
            rw [gMul_single_single, ← hass]
        | some ab =>
          rw [h1, Option.bind_some] at hass
          rw [gMul_single_single]
          cases h2 : ExtPath.mul b.2 c.2 with
          | none =>
            rw [h2, Option.bind_none] at hass
            rw [hass, gMul_zero_right]
          | some bc =>
            rw [h2, Option.bind_some] at hass
            rw [gMul_single_single, hass]
            cases ExtPath.mul a.2 bc with
            | none => rfl
            | some abc => simp [mul_assoc]

private lemma gMul_gOne_left {Q : Quiver} {k : Type} [CommRing k] (x : GinzburgAlg Q k) :
    gMul (gOne Q k) x = x := by
  refine Quot.inductionOn x fun l => ?_
  change gMul (gOne Q k) (FreeMod.ofList l) = FreeMod.ofList l
  induction l with
  | nil => exact gMul_zero_right _
  | cons a t ih =>
    rw [freeMod_ofList_cons, gMul_add_right, ih]; congr 1
    rw [freeMod_single_eq_smul, gMul_smul_right]; congr 1
    exact freeMod_ext fun r => by
      change listCoeff (gMulList ((List.finRange Q.nV).map fun v => (1, ExtPath.nil v)) [(1, a.2)]) r =
        FreeMod.coeff (FreeMod.single (1 : k) a.2) r
      rw [freeMod_coeff_single]
      have aux : ∀ (vs : List (Fin Q.nV)), vs.Nodup →
          listCoeff (gMulList (vs.map fun v => ((1 : k), ExtPath.nil v)) [((1 : k), a.2)]) r =
            if a.2.src ∈ vs ∧ a.2 = r then 1 else 0 := by
        intro vs hnd
        induction vs with
        | nil => simp [gMulList, listFlatMap, listCoeff]
        | cons v vs ihv =>
          simp only [List.nodup_cons] at hnd
          simp only [List.map_cons, gMulList, listFlatMap, List.flatMap_cons,
            listCoeff, List.map_append, List.sum_append] at ihv ⊢
          rw [ihv hnd.2]
          simp only [List.filterMap_cons, List.filterMap_nil, extPath_nil_mul]
          by_cases hv : v = a.2.src
          · subst hv
            simp only [↓reduceIte, Option.map_some, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, mul_one, add_zero, List.mem_cons, true_or, true_and]
            have hnot : ¬ (a.2.src ∈ vs ∧ a.2 = r) := fun h => hnd.1 h.1
            simp [hnot]
          · simp only [hv, ↓reduceIte, Option.map_none, List.map_nil, List.sum_nil, zero_add,
              List.mem_cons, Ne.symm hv, false_or]
      rw [aux (List.finRange Q.nV) (List.nodup_finRange Q.nV)]
      simp [List.mem_finRange]

private lemma gMul_gOne_right {Q : Quiver} {k : Type} [CommRing k] (x : GinzburgAlg Q k) :
    gMul x (gOne Q k) = x := by
  refine Quot.inductionOn x fun l => ?_
  change gMul (FreeMod.ofList l) (gOne Q k) = FreeMod.ofList l
  induction l with
  | nil => exact gMul_zero_left _
  | cons a t ih =>
    rw [freeMod_ofList_cons, gMul_add_left, ih]; congr 1
    rw [freeMod_single_eq_smul, gMul_smul_left]; congr 1
    exact freeMod_ext fun r => by
      change listCoeff (gMulList [(1, a.2)] ((List.finRange Q.nV).map fun v => (1, ExtPath.nil v))) r =
        FreeMod.coeff (FreeMod.single (1 : k) a.2) r
      rw [freeMod_coeff_single]
      simp only [gMulList, listFlatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have aux : ∀ (vs : List (Fin Q.nV)), vs.Nodup →
          listCoeff (((vs.map fun v => ((1 : k), ExtPath.nil v)).filterMap
            fun y => (ExtPath.mul a.2 y.2).map fun r => (y.1, r)).map fun y => ((1 : k) * y.1, y.2)) r =
            if a.2.tgt ∈ vs ∧ a.2 = r then 1 else 0 := by
        intro vs hnd
        induction vs with
        | nil => simp [listCoeff]
        | cons v vs ihv =>
          simp only [List.nodup_cons] at hnd
          simp only [List.map_cons, List.filterMap_cons, extPath_mul_nil] at ihv ⊢
          by_cases hv : a.2.tgt = v
          · subst hv
            simp only [↓reduceIte, Option.map_some, List.map_cons, listCoeff, List.sum_cons, mul_one] at ihv ⊢
            rw [ihv hnd.2]
            have hnot : ¬ (a.2.tgt ∈ vs ∧ a.2 = r) := fun h => hnd.1 h.1
            simp [hnot]
          · simp only [hv, ↓reduceIte, Option.map_none, List.mem_cons, false_or]
            exact ihv hnd.2
      rw [aux (List.finRange Q.nV) (List.nodup_finRange Q.nV)]
      simp [List.mem_finRange]

private lemma gMul_gIdem {Q : Quiver} {k : Type} [CommRing k] (u v : Fin Q.nV) :
    gMul (gIdem Q k u) (gIdem Q k v) = if u = v then gIdem Q k u else FreeMod.zero := by
  rw [gIdem, gIdem, gMul_single_single, extPath_nil_mul]
  by_cases h : u = v
  · subst h; simp [ExtPath.nil]
  · simp [ExtPath.nil, h]

/-! ### Section 3: Ginzburg differential `gDiff`, Leibniz rule, homogeneity, and `d² = 0` -/

private lemma gDiff_add {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (x y : GinzburgAlg Q k) :
    gDiff W (FreeMod.add x y) = FreeMod.add (gDiff W x) (gDiff W y) :=
  freeMod_lift_add _ x y

private lemma gDiff_smul {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (r : k) (x : GinzburgAlg Q k) :
    gDiff W (FreeMod.smul r x) = FreeMod.smul r (gDiff W x) :=
  freeMod_lift_smul _ r x

private lemma gDiff_zero {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k) :
    gDiff W FreeMod.zero = FreeMod.zero := rfl

private lemma kSign_add {k : Type} [CommRing k] (m n : ℕ) :
    kSign k (m + n) = kSign k m * kSign k n := by
  simp only [kSign]
  by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0
  · have hmn : (m + n) % 2 = 0 := by omega
    simp [hm, hn, hmn]
  · have hmn : (m + n) % 2 ≠ 0 := by omega
    simp [hm, hn, hmn]
  · have hmn : (m + n) % 2 ≠ 0 := by omega
    simp [hm, hn, hmn]
  · have hmn : (m + n) % 2 = 0 := by omega
    simp [hm, hn, hmn]

private lemma kSign_succ {k : Type} [CommRing k] (n : ℕ) :
    kSign k (n + 1) = -kSign k n := by
  simp only [kSign]
  by_cases hn : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [hn, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [hn, h1]

private lemma gMul_ofList {Q : Quiver} {k : Type} [CommRing k]
    (l₁ l₂ : List (k × ExtPath Q)) :
    gMul (FreeMod.ofList l₁) (FreeMod.ofList l₂) = FreeMod.ofList (gMulList l₁ l₂) := rfl

private lemma gDiff_single_one {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (p : ExtPath Q) :
    gDiff W (FreeMod.single (1 : k) p) = FreeMod.ofList (dArrowsList W p.src p.arrows p.valid) :=
  freeMod_lift_single_one _ p

private lemma deg0Path_ext {Q : Quiver} {p q : Deg0Path Q}
    (hs : p.src = q.src) (ha : p.arrows = q.arrows) : p = q := by
  cases p; cases q; cases hs; cases ha; rfl

private lemma deg0ArrowsTgt_append {Q : Quiver} (u : Fin Q.nV) (l₁ l₂ : List (Fin Q.nA)) :
    deg0ArrowsTgt Q u (l₁ ++ l₂) = deg0ArrowsTgt Q (deg0ArrowsTgt Q u l₁) l₂ := by
  induction l₁ generalizing u with
  | nil => rfl
  | cons a as ih => exact ih (Q.tgt a)

private lemma deg0Path_toExt_tgt {Q : Quiver} (p : Deg0Path Q) :
    p.toExt.tgt = p.tgt := by
  cases p with
  | mk u as hv =>
    simp only [Deg0Path.toExt, ExtPath.tgt, Deg0Path.tgt]
    induction as generalizing u with
    | nil => rfl
    | cons a as ih =>
      simp only [validDeg0Arrows, Bool.and_eq_true, beq_iff_eq] at hv
      exact ih (Q.tgt a) hv.2

private lemma validDeg0Arrows_split {Q : Quiver} {u : Fin Q.nV} {l₁ l₂ : List (Fin Q.nA)}
    (h : validDeg0Arrows Q u (l₁ ++ l₂) = true) :
    validDeg0Arrows Q u l₁ = true ∧ validDeg0Arrows Q (deg0ArrowsTgt Q u l₁) l₂ = true := by
  induction l₁ generalizing u with
  | nil => exact ⟨rfl, h⟩
  | cons a as ih =>
    simp only [List.cons_append, validDeg0Arrows, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rcases ih h.2 with ⟨h1, h2⟩
    exact ⟨⟨h.1, h1⟩, h2⟩

private lemma validDeg0Arrows_append {Q : Quiver} {u : Fin Q.nV} {l₁ l₂ : List (Fin Q.nA)}
    (h1 : validDeg0Arrows Q u l₁ = true) (h2 : validDeg0Arrows Q (deg0ArrowsTgt Q u l₁) l₂ = true) :
    validDeg0Arrows Q u (l₁ ++ l₂) = true := by
  induction l₁ generalizing u with
  | nil => exact h2
  | cons a as ih =>
    simp only [List.cons_append, validDeg0Arrows, Bool.and_eq_true, beq_iff_eq] at h1 ⊢
    exact ⟨h1.1, ih h1.2 h2⟩

private lemma deg0ArrowsTgt_take_get {Q : Quiver} {u : Fin Q.nV} {l : List (Fin Q.nA)}
    (hv : validDeg0Arrows Q u l = true) (r : Fin l.length) :
    deg0ArrowsTgt Q u (l.take r.val) = Q.src (l[r.val]'r.isLt) ∧
    deg0ArrowsTgt Q u (l.take (r.val + 1)) = Q.tgt (l[r.val]'r.isLt) := by
  induction l generalizing u with
  | nil => exact Fin.elim0 r
  | cons a as ih =>
    simp only [validDeg0Arrows, Bool.and_eq_true, beq_iff_eq] at hv
    cases r using Fin.cases with
    | zero =>
      simp [deg0ArrowsTgt, hv.1]
    | succ r' =>
      simpa [deg0ArrowsTgt] using ih hv.2 r'

private lemma cyclicDerivTermList_src_tgt {Q : Quiver} (c : CyclicPath Q) (a : Fin Q.nA)
    {p : ExtPath Q} (hp : p ∈ cyclicDerivTermList Q c a) :
    p.src = Q.tgt a ∧ p.tgt = Q.src a ∧ p.deg = 0 := by
  simp only [cyclicDerivTermList, List.mem_filterMap] at hp
  rcases hp with ⟨r, _, hr⟩
  by_cases hEq : c.path.arrows[r.val]'r.isLt = a
  · simp only [hEq, ↓reduceIte] at hr
    split at hr
    · rename_i hv
      injection hr with hp_eq
      subst hp_eq
      have hsrc : (Deg0Path.toExt ⟨Q.tgt a, c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val, hv⟩).src = Q.tgt a := rfl
      have hdeg : (Deg0Path.toExt ⟨Q.tgt a, c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val, hv⟩).deg = 0 := by
        have aux : ∀ l : List (Fin Q.nA), ((l.map ExtArrow.orig).map ExtArrow.deg).sum = 0 := by
          intro l; induction l with | nil => rfl | cons _ _ ih => simp only [List.map_cons, ExtArrow.deg, List.sum_cons, zero_add, ih]
        exact aux _
      have htgt : (Deg0Path.toExt ⟨Q.tgt a, c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val, hv⟩).tgt = Q.src a := by
        rw [deg0Path_toExt_tgt]
        simp only [Deg0Path.tgt, deg0ArrowsTgt_append]
        have hsplit := deg0ArrowsTgt_take_get c.path.valid r
        have hdrop_tgt : deg0ArrowsTgt Q (Q.tgt a) (c.path.arrows.drop (r.val + 1)) = c.path.src := by
          have hcat : c.path.arrows.take (r.val + 1) ++ c.path.arrows.drop (r.val + 1) = c.path.arrows :=
            List.take_append_drop _ _
          have hcl := c.closed
          simp only [Deg0Path.tgt] at hcl
          rw [← hcat, deg0ArrowsTgt_append, hsplit.2, hEq] at hcl
          exact hcl
        rw [hdrop_tgt, hsplit.1, hEq]
      exact ⟨hsrc, htgt, hdeg⟩
    · cases hr
  · simp [hEq] at hr

private lemma dArrowList_src_tgt_deg {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (e : ExtArrow Q) {cp : k × ExtPath Q} (h : cp ∈ dArrowList W e) :
    cp.2.src = e.src ∧ cp.2.tgt = e.tgt ∧ cp.2.deg + 1 = e.deg := by
  cases e with
  | orig a => cases h
  | rev a =>
    simp only [dArrowList, cyclicDerivList, List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨⟨coef, c⟩, _, p, hp, rfl⟩
    rcases cyclicDerivTermList_src_tgt c a hp with ⟨hs, ht, hd⟩
    exact ⟨hs, ht, by simp [ExtArrow.deg, hd]⟩
  | loop v =>
    simp only [dArrowList, List.mem_append, List.mem_filterMap] at h
    rcases h with ⟨a, _, ha⟩ | ⟨a, _, ha⟩
    · split at ha
      · rename_i hsrc; injection ha with hcp; subst hcp
        exact ⟨rfl, by simp [ExtPath.tgt, extArrowsTgt, ExtArrow.tgt, hsrc], by simp [ExtPath.deg, ExtArrow.deg]⟩
      · cases ha
    · split at ha
      · rename_i htgt; injection ha with hcp; subst hcp
        exact ⟨rfl, by simp [ExtPath.tgt, extArrowsTgt, ExtArrow.tgt, htgt], by simp [ExtPath.deg, ExtArrow.deg]⟩
      · cases ha

private lemma gMulList_mem {Q : Quiver} {k : Type} [CommRing k]
    {l₁ l₂ : List (k × ExtPath Q)} {cp : k × ExtPath Q} (h : cp ∈ gMulList l₁ l₂) :
    ∃ a ∈ l₁, ∃ b ∈ l₂, ExtPath.mul a.2 b.2 = some cp.2 := by
  simp only [gMulList, listFlatMap, List.mem_flatMap, List.mem_map, List.mem_filterMap] at h
  rcases h with ⟨a, ha, y, ⟨b, hb, hmul⟩, rfl⟩
  cases h : ExtPath.mul a.2 b.2 with
  | none => rw [h] at hmul; cases hmul
  | some r =>
    rw [h] at hmul; simp only [Option.map_some, Option.some.injEq] at hmul
    subst hmul; exact ⟨a, ha, b, hb, h⟩

private lemma extPath_mul_props {Q : Quiver} {p q r : ExtPath Q} (h : ExtPath.mul p q = some r) :
    r.src = p.src ∧ r.tgt = q.tgt ∧ r.deg = p.deg + q.deg := by
  unfold ExtPath.mul at h
  split at h
  · rename_i hpq
    injection h with hr; subst hr
    refine ⟨rfl, ?_, ?_⟩
    · simp only [ExtPath.tgt, extArrowsTgt_append]; exact hpq.symm ▸ rfl
    · simp [ExtPath.deg, List.map_append, List.sum_append]
  · cases h

private lemma dArrowsList_src_tgt_deg {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (u : Fin Q.nV) (es : List (ExtArrow Q)) (hv : validExtArrows Q u es = true)
    {cp : k × ExtPath Q} (h : cp ∈ dArrowsList W u es hv) :
    cp.2.src = u ∧ cp.2.tgt = extArrowsTgt Q u es ∧
    cp.2.deg + 1 = (es.map ExtArrow.deg).sum := by
  induction es generalizing u cp with
  | nil => cases h
  | cons e es ih =>
    have hsplit : e.src = u ∧ validExtArrows Q e.tgt es = true := by
      simpa [validExtArrows, Bool.and_eq_true, beq_iff_eq] using hv
    simp only [dArrowsList, List.mem_append, List.mem_map] at h
    rcases h with hhead | ⟨cp', htail, rfl⟩
    · rcases gMulList_mem hhead with ⟨a, ha, b, hb, hmul⟩
      simp only [List.mem_singleton] at hb; subst hb
      rcases dArrowList_src_tgt_deg W e ha with ⟨has, hat, had⟩
      rcases extPath_mul_props hmul with ⟨hrs, hrt, hrd⟩
      refine ⟨hrs.trans (has.trans hsplit.1), hrt, ?_⟩
      simp only [List.map_cons, List.sum_cons]
      have : (⟨e.tgt, es, hsplit.2⟩ : ExtPath Q).deg = (es.map ExtArrow.deg).sum := rfl
      dsimp only at hrd
      omega
    · rcases gMulList_mem htail with ⟨a, ha, b, hb, hmul⟩
      simp only [List.mem_singleton] at ha; subst ha
      rcases ih e.tgt hsplit.2 hb with ⟨hbs, hbt, hbd⟩
      rcases extPath_mul_props hmul with ⟨hrs, hrt, hrd⟩
      refine ⟨hrs.trans hsplit.1, hrt.trans hbt, ?_⟩
      simp only [List.map_cons, List.sum_cons]
      have : (ExtPath.ofArrow e).deg = e.deg := by simp [ExtPath.ofArrow, ExtPath.deg]
      dsimp only at hrd
      omega

private lemma gMul_nil_ofList_of_src {Q : Quiver} {k : Type} [CommRing k]
    (u : Fin Q.nV) (l : List (k × ExtPath Q)) :
    (∀ cp ∈ l, cp.2.src = u) →
    gMul (FreeMod.single (1 : k) (ExtPath.nil u)) (FreeMod.ofList l) = FreeMod.ofList l := by
  intro hall
  exact freeMod_ext fun r => by
    change listCoeff (gMulList [(1, ExtPath.nil u)] l) r = listCoeff l r
    simp only [gMulList, listFlatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    induction l with
    | nil => rfl
    | cons cp t ih =>
      have hsrc := hall cp List.mem_cons_self
      simp only [List.filterMap_cons, extPath_nil_mul, hsrc, ↓reduceIte, Option.map_some,
        List.map_cons, one_mul, listCoeff, List.sum_cons] at ih ⊢
      rw [ih (fun x hx => hall x (List.mem_cons_of_mem cp hx))]

private lemma gMul_nil_ofList_of_ne_src {Q : Quiver} {k : Type} [CommRing k]
    (u : Fin Q.nV) (l : List (k × ExtPath Q)) :
    (∀ cp ∈ l, cp.2.src ≠ u) →
    gMul (FreeMod.single (1 : k) (ExtPath.nil u)) (FreeMod.ofList l) = FreeMod.zero := by
  intro hall
  exact freeMod_ext fun r => by
    change listCoeff (gMulList [(1, ExtPath.nil u)] l) r = 0
    simp only [gMulList, listFlatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    induction l with
    | nil => rfl
    | cons cp t ih =>
      have hsrc : u ≠ cp.2.src := Ne.symm (hall cp List.mem_cons_self)
      simp only [List.filterMap_cons, extPath_nil_mul, hsrc, ↓reduceIte, Option.map_none] at ih ⊢
      exact ih (fun x hx => hall x (List.mem_cons_of_mem cp hx))

private lemma gDiff_cons_path {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (u : Fin Q.nV) (e : ExtArrow Q) (es : List (ExtArrow Q))
    (hv : validExtArrows Q u (e :: es) = true) :
    have hsplit : e.src = u ∧ validExtArrows Q e.tgt es = true := by
      simpa [validExtArrows, Bool.and_eq_true, beq_iff_eq] using hv
    gDiff W (FreeMod.single (1 : k) ⟨u, e :: es, hv⟩) =
      FreeMod.add
        (gMul (gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow e)))
              (FreeMod.single (1 : k) ⟨e.tgt, es, hsplit.2⟩))
        (FreeMod.smul (kSign k e.deg)
          (gMul (FreeMod.single (1 : k) (ExtPath.ofArrow e))
                (gDiff W (FreeMod.single (1 : k) ⟨e.tgt, es, hsplit.2⟩)))) := by
  intro hsplit
  rw [gDiff_single_one, gDiff_single_one, gDiff_single_one]
  have hd_arr : FreeMod.ofList (dArrowsList W e.src [e] (ExtPath.ofArrow e).valid) =
      FreeMod.ofList (dArrowList W e) := by
    simp only [dArrowsList, gMulList, listFlatMap, List.filterMap_nil, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact freeMod_ext fun r => by
      change listCoeff (gMulList (dArrowList W e) [(1, ExtPath.nil e.tgt)]) r =
        listCoeff (dArrowList W e) r
      have aux : ∀ l : List (k × ExtPath Q), (∀ cp ∈ l, cp.2.tgt = e.tgt) →
          listCoeff (gMulList l [(1, ExtPath.nil e.tgt)]) r = listCoeff l r := by
        intro l hl
        induction l with
        | nil => rfl
        | cons cp t ih =>
          have ht := hl cp List.mem_cons_self
          simp only [gMulList, listFlatMap, List.flatMap_cons, List.filterMap_cons,
            List.filterMap_nil, extPath_mul_nil, ht, ↓reduceIte, Option.map_some,
            List.map_cons, List.map_nil, mul_one, List.singleton_append, listCoeff, List.sum_cons] at ih ⊢
          rw [ih (fun x hx => hl x (List.mem_cons_of_mem cp hx))]
      exact aux (dArrowList W e) (fun cp hcp => (dArrowList_src_tgt_deg W e hcp).2.1)
  change FreeMod.ofList (dArrowsList W u (e :: es) hv) =
    FreeMod.add
      (gMul (FreeMod.ofList (dArrowsList W e.src [e] (ExtPath.ofArrow e).valid))
            (FreeMod.single (1 : k) ⟨e.tgt, es, hsplit.2⟩))
      (FreeMod.smul (kSign k e.deg)
        (gMul (FreeMod.single (1 : k) (ExtPath.ofArrow e))
              (FreeMod.ofList (dArrowsList W e.tgt es hsplit.2))))
  rw [hd_arr]
  rfl

private lemma gDiff_leibniz_paths {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (p q : ExtPath Q) :
    gDiff W (gMul (FreeMod.single (1 : k) p) (FreeMod.single (1 : k) q)) =
      FreeMod.add
        (gMul (gDiff W (FreeMod.single (1 : k) p)) (FreeMod.single (1 : k) q))
        (FreeMod.smul (kSign k p.deg)
          (gMul (FreeMod.single (1 : k) p) (gDiff W (FreeMod.single (1 : k) q)))) := by
  cases p with
  | mk u es hv =>
    induction es generalizing u with
    | nil =>
      simp only [ExtPath.deg, List.map_nil, List.sum_nil, kSign, Nat.zero_mod, ↓reduceIte,
        freeMod_one_smul]
      have hdnil : gDiff W (FreeMod.single (1 : k) ⟨u, [], hv⟩) = FreeMod.zero := by
        rw [gDiff_single_one]; rfl
      rw [hdnil, gMul_zero_left, freeMod_zero_add]
      change gDiff W (gMul (FreeMod.single (1 : k) (ExtPath.nil u)) (FreeMod.single (1 : k) q)) =
        gMul (FreeMod.single (1 : k) (ExtPath.nil u)) (gDiff W (FreeMod.single (1 : k) q))
      rw [gMul_single_single, extPath_nil_mul]
      by_cases hu : u = q.src
      · subst hu
        simp only [↓reduceIte, mul_one]
        rw [gDiff_single_one]
        exact (gMul_nil_ofList_of_src q.src _ fun cp hcp =>
          (dArrowsList_src_tgt_deg W q.src q.arrows q.valid hcp).1).symm
      · simp only [hu, ↓reduceIte, gDiff_zero]
        rw [gDiff_single_one]
        exact (gMul_nil_ofList_of_ne_src u _ fun cp hcp => by
          rw [(dArrowsList_src_tgt_deg W q.src q.arrows q.valid hcp).1]; exact Ne.symm hu).symm
    | cons e es ih =>
      have hsplit : e.src = u ∧ validExtArrows Q e.tgt es = true := by
        simpa [validExtArrows, Bool.and_eq_true, beq_iff_eq] using hv
      let p_tail : ExtPath Q := ⟨e.tgt, es, hsplit.2⟩
      have hfactor : FreeMod.single (1 : k) (⟨u, e :: es, hv⟩ : ExtPath Q) =
          gMul (FreeMod.single (1 : k) (ExtPath.ofArrow e)) (FreeMod.single (1 : k) p_tail) := by
        rw [gMul_single_single]
        have hm : ExtPath.mul (ExtPath.ofArrow e) p_tail = some ⟨u, e :: es, hv⟩ := by
          unfold ExtPath.mul
          have ht : (ExtPath.ofArrow e).tgt = p_tail.src := by
            simp [ExtPath.ofArrow, ExtPath.tgt, extArrowsTgt, p_tail]
          simp only [ht, ↓reduceDIte]
          congr 1; cases hsplit.1; rfl
        rw [hm, mul_one]
      have hdeg : (⟨u, e :: es, hv⟩ : ExtPath Q).deg = e.deg + p_tail.deg := by
        simp [ExtPath.deg, p_tail]
      -- Expand using gDiff_cons_path and hfactor
      rw [gDiff_cons_path W u e es hv]
      rw [gMul_add_left, gMul_assoc, gMul_smul_left, gMul_assoc, hdeg, kSign_add,
          ← freeMod_smul_smul, freeMod_add_assoc, ← freeMod_smul_add,
          hfactor, gMul_assoc, gMul_assoc, ← gMul_smul_right, ← gMul_add_right,
          ← ih e.tgt hsplit.2]
      cases hmq : ExtPath.mul p_tail q with
      | none =>
        rw [gMul_single_single, hmq, gMul_zero_right, gDiff_zero, gMul_zero_right,
            gMul_zero_right, freeMod_smul_zero, freeMod_add_zero]
      | some r =>
        have hsr : r.src = e.tgt := (extPath_mul_props hmq).1
        have hr_valid : validExtArrows Q e.tgt r.arrows = true := hsr ▸ r.valid
        have hm2 : ExtPath.mul (ExtPath.ofArrow e) r = some ⟨u, e :: r.arrows, by
            simp [validExtArrows, hsplit.1, hr_valid]⟩ := by
          unfold ExtPath.mul
          have ht : (ExtPath.ofArrow e).tgt = r.src := by
            simp [ExtPath.ofArrow, ExtPath.tgt, extArrowsTgt, hsr]
          simp only [ht, ↓reduceDIte]
          congr 1; cases hsplit.1; rfl
        rw [gMul_single_single, hmq, mul_one, gMul_single_single, hm2, mul_one]
        rw [gDiff_cons_path W u e r.arrows]
        congr 1
        · congr 1; cases r; cases hsr; rfl
        · congr 2; congr 1; cases r; cases hsr; rfl

private lemma freeMod_ofList_filter_deg {Q : Quiver} {k : Type} [CommRing k]
    (n : ℕ) (l : List (k × ExtPath Q)) (hh : IsHomog n (FreeMod.ofList l)) :
    FreeMod.ofList l = FreeMod.ofList (l.filter fun cp => cp.2.deg == n) := by
  exact freeMod_ext fun p => by
    change listCoeff l p = listCoeff (l.filter fun cp => cp.2.deg == n) p
    by_cases hp : p.deg = n
    · clear hh
      induction l with
      | nil => rfl
      | cons cp t ih =>
        simp only [List.filter_cons]
        by_cases hc : cp.2.deg = n
        · simp only [hc, beq_self_eq_true, ↓reduceIte, listCoeff, List.map_cons, List.sum_cons]
          exact congrArg _ ih
        · have hne : cp.2 ≠ p := fun h => hc (h ▸ hp)
          have hbf : (cp.2.deg == n) = false := beq_false_of_ne hc
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, listCoeff, List.map_cons, List.sum_cons,
            hne, zero_add]
          exact ih
    · have h0 : listCoeff l p = 0 := hh p hp
      rw [h0]
      symm
      clear hh h0
      induction l with
      | nil => rfl
      | cons cp t ih =>
        simp only [List.filter_cons]
        by_cases hc : cp.2.deg = n
        · have hne : cp.2 ≠ p := fun h => hp (h ▸ hc)
          simp only [hc, beq_self_eq_true, ↓reduceIte, listCoeff, List.map_cons, List.sum_cons,
            hne, zero_add]
          exact ih
        · have hbf : (cp.2.deg == n) = false := beq_false_of_ne hc
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          exact ih

private lemma gDiff_leibniz {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (n : ℕ) (x y : GinzburgAlg Q k) (hx : IsHomog n x) :
    gDiff W (gMul x y) =
      FreeMod.add (gMul (gDiff W x) y) (FreeMod.smul (kSign k n) (gMul x (gDiff W y))) := by
  refine Quot.inductionOn x (fun l hx => ?_) hx
  change gDiff W (gMul (FreeMod.ofList l) y) =
    FreeMod.add (gMul (gDiff W (FreeMod.ofList l)) y) (FreeMod.smul (kSign k n) (gMul (FreeMod.ofList l) (gDiff W y)))
  rw [freeMod_ofList_filter_deg n l hx]
  have hall : ∀ cp ∈ l.filter (fun cp => cp.2.deg == n), cp.2.deg = n := fun cp hcp =>
    eq_of_beq (List.mem_filter.mp hcp).2
  generalize l.filter (fun cp => cp.2.deg == n) = l' at hall
  induction l' with
  | nil =>
    change gDiff W (gMul FreeMod.zero y) =
      FreeMod.add (gMul (gDiff W FreeMod.zero) y) (FreeMod.smul (kSign k n) (gMul FreeMod.zero (gDiff W y)))
    rw [gMul_zero_left, gDiff_zero, gMul_zero_left, gMul_zero_left, freeMod_smul_zero, freeMod_add_zero]
  | cons cp t ih =>
    have hdeg : cp.2.deg = n := hall cp List.mem_cons_self
    rw [freeMod_ofList_cons, gMul_add_left, gDiff_add, gDiff_add, gMul_add_left,
        gMul_add_left, freeMod_smul_add, ih (fun a ha => hall a (List.mem_cons_of_mem cp ha))]
    have hstep : gDiff W (gMul (FreeMod.single cp.1 cp.2) y) =
        FreeMod.add (gMul (gDiff W (FreeMod.single cp.1 cp.2)) y)
          (FreeMod.smul (kSign k n) (gMul (FreeMod.single cp.1 cp.2) (gDiff W y))) := by
      rw [freeMod_single_eq_smul, gMul_smul_left, gDiff_smul, gDiff_smul, gMul_smul_left,
          gMul_smul_left, freeMod_smul_smul, mul_comm (kSign k n) cp.1, ← freeMod_smul_smul,
          ← freeMod_smul_add]
      congr 1
      refine Quot.inductionOn y fun ly => ?_
      change gDiff W (gMul (FreeMod.single (1 : k) cp.2) (FreeMod.ofList ly)) =
        FreeMod.add (gMul (gDiff W (FreeMod.single (1 : k) cp.2)) (FreeMod.ofList ly))
          (FreeMod.smul (kSign k n) (gMul (FreeMod.single (1 : k) cp.2) (gDiff W (FreeMod.ofList ly))))
      induction ly with
      | nil =>
        change gDiff W (gMul (FreeMod.single (1 : k) cp.2) FreeMod.zero) =
          FreeMod.add (gMul (gDiff W (FreeMod.single (1 : k) cp.2)) FreeMod.zero)
            (FreeMod.smul (kSign k n) (gMul (FreeMod.single (1 : k) cp.2) (gDiff W FreeMod.zero)))
        rw [gMul_zero_right, gDiff_zero, gMul_zero_right, gMul_zero_right, freeMod_smul_zero, freeMod_add_zero]
      | cons cq ty ihy =>
        rw [freeMod_ofList_cons, gMul_add_right, gDiff_add, gDiff_add, gMul_add_right,
            gMul_add_right, freeMod_smul_add, ihy]
        have h1 : gDiff W (gMul (FreeMod.single (1 : k) cp.2) (FreeMod.single cq.1 cq.2)) =
            FreeMod.add (gMul (gDiff W (FreeMod.single (1 : k) cp.2)) (FreeMod.single cq.1 cq.2))
              (FreeMod.smul (kSign k n) (gMul (FreeMod.single (1 : k) cp.2) (gDiff W (FreeMod.single cq.1 cq.2)))) := by
          rw [freeMod_single_eq_smul cq.1 cq.2, gMul_smul_right, gDiff_smul, gDiff_smul,
              gMul_smul_right, gMul_smul_right, freeMod_smul_smul, mul_comm (kSign k n) cq.1,
              ← freeMod_smul_smul, ← freeMod_smul_add]
          congr 1
          rw [← hdeg]
          exact gDiff_leibniz_paths W cp.2 cq.2
        rw [h1]
        exact freeMod_ext fun p => by simp only [freeMod_coeff_add]; ac_rfl
    rw [hstep]
    exact freeMod_ext fun p => by simp only [freeMod_coeff_add]; ac_rfl

private lemma gDiff_homog {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (n : ℕ) (x : GinzburgAlg Q k) (hx : IsHomog (n + 1) x) :
    IsHomog n (gDiff W x) := by
  refine Quot.inductionOn x (fun l hx => ?_) hx
  change IsHomog n (gDiff W (FreeMod.ofList l))
  rw [freeMod_ofList_filter_deg (n + 1) l hx]
  have hall : ∀ cp ∈ l.filter (fun cp => cp.2.deg == n + 1), cp.2.deg = n + 1 := fun cp hcp =>
    eq_of_beq (List.mem_filter.mp hcp).2
  generalize l.filter (fun cp => cp.2.deg == n + 1) = l' at hall
  intro p hp
  induction l' with
  | nil => rfl
  | cons cp t ih =>
    rw [freeMod_ofList_cons, gDiff_add, freeMod_coeff_add,
        ih (fun a ha => hall a (List.mem_cons_of_mem cp ha)), add_zero]
    rw [freeMod_single_eq_smul, gDiff_smul, freeMod_coeff_smul, gDiff_single_one]
    have hdeg : cp.2.deg = n + 1 := hall cp List.mem_cons_self
    have hzero : listCoeff (dArrowsList W cp.2.src cp.2.arrows cp.2.valid) p = 0 := by
      have aux : ∀ m : List (k × ExtPath Q), (∀ y ∈ m, y.2.deg = n) → listCoeff m p = 0 := by
        intro m hm
        induction m with
        | nil => rfl
        | cons y ys ihy =>
          have hne : y.2 ≠ p := fun h => hp (h ▸ hm y List.mem_cons_self)
          simp only [listCoeff, List.map_cons, List.sum_cons, hne, ↓reduceIte, zero_add]
          exact ihy (fun z hz => hm z (List.mem_cons_of_mem y hz))
      apply aux
      intro y hy
      have h1 := (dArrowsList_src_tgt_deg W cp.2.src cp.2.arrows cp.2.valid hy).2.2
      change cp.2.deg = n + 1 at hdeg
      unfold ExtPath.deg at hdeg
      omega
    rw [freeMod_coeff_ofList, hzero, mul_zero]

private lemma gDiff_homog_zero {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (x : GinzburgAlg Q k) (hx : IsHomog 0 x) :
    gDiff W x = FreeMod.zero := by
  refine Quot.inductionOn x (fun l hx => ?_) hx
  change gDiff W (FreeMod.ofList l) = FreeMod.zero
  rw [freeMod_ofList_filter_deg 0 l hx]
  have hall : ∀ cp ∈ l.filter (fun cp => cp.2.deg == 0), cp.2.deg = 0 := fun cp hcp =>
    eq_of_beq (List.mem_filter.mp hcp).2
  generalize l.filter (fun cp => cp.2.deg == 0) = l' at hall
  induction l' with
  | nil => rfl
  | cons cp t ih =>
    rw [freeMod_ofList_cons, gDiff_add, ih (fun a ha => hall a (List.mem_cons_of_mem cp ha)),
        freeMod_add_zero, freeMod_single_eq_smul, gDiff_smul, gDiff_single_one]
    have hdeg : cp.2.deg = 0 := hall cp List.mem_cons_self
    have hnil : dArrowsList W cp.2.src cp.2.arrows cp.2.valid = [] := by
      cases h : dArrowsList W cp.2.src cp.2.arrows cp.2.valid with
      | nil => rfl
      | cons y ys =>
        have h1 := (dArrowsList_src_tgt_deg W cp.2.src cp.2.arrows cp.2.valid
          (h ▸ List.mem_cons_self)).2.2
        unfold ExtPath.deg at hdeg
        omega
    rw [hnil]; exact freeMod_smul_zero _

private lemma gDiff_loop_sq {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (v : Fin Q.nV) :
    gDiff W (gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow (.loop v)))) = FreeMod.zero := by
  -- First compute gDiff W (single 1 (ofArrow (.loop v)))
  have hd_loop : gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow (.loop v))) =
      FreeMod.ofList (dArrowList W (.loop v)) := by
    rw [gDiff_single_one]
    have h := gDiff_cons_path W v (.loop v) [] (ExtPath.ofArrow (.loop v)).valid
    rw [gDiff_single_one] at h
    exact freeMod_ext fun r => by
      change listCoeff (dArrowsList W v [.loop v] _) r = listCoeff (dArrowList W (.loop v)) r
      simp only [dArrowsList, gMulList, listFlatMap, List.filterMap_nil, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have aux : ∀ l : List (k × ExtPath Q), (∀ cp ∈ l, cp.2.tgt = v) →
          listCoeff (gMulList l [(1, ExtPath.nil v)]) r = listCoeff l r := by
        intro l hl
        induction l with
        | nil => rfl
        | cons cp t ih =>
          have ht := hl cp List.mem_cons_self
          simp only [gMulList, listFlatMap, List.flatMap_cons, List.filterMap_cons,
            List.filterMap_nil, extPath_mul_nil, ht, ↓reduceIte, Option.map_some,
            List.map_cons, List.map_nil, mul_one, List.singleton_append, listCoeff, List.sum_cons] at ih ⊢
          rw [ih (fun x hx => hl x (List.mem_cons_of_mem cp hx))]
      exact aux (dArrowList W (.loop v)) (fun cp hcp => (dArrowList_src_tgt_deg W (.loop v) hcp).2.1)
  rw [hd_loop]
  -- Now compute gDiff W (ofList (posTerms ++ negTerms))
  -- For each a with src a = v: d(a · a*) = a · ∂_a W
  -- For each a with tgt a = v: d(-(a* · a)) = -(∂_a W · a)
  -- For each (coef, c) ∈ W, the sum over a of (if src a = v then a · ∂_a c else 0)
  -- minus (if tgt a = v then ∂_a c · a else 0) cancels term-by-term by cyclic rotation!
  have hd_pos : ∀ a : Fin Q.nA, ∀ h : Q.src a = v,
      gDiff W (FreeMod.single (1 : k) ⟨v, [.orig a, .rev a], by
        simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h]⟩) =
      gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
           (FreeMod.ofList (cyclicDerivList W a)) := by
    intro a h
    have h1 := gDiff_cons_path W v (.orig a) [.rev a] (by simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h])
    rw [h1]
    have hd0 : gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a))) = FreeMod.zero := by
      apply gDiff_homog_zero W
      intro p hp
      rw [freeMod_coeff_single]
      split
      · rename_i heq; subst heq; exact absurd (by simp [ExtPath.ofArrow, ExtPath.deg, ExtArrow.deg]) hp
      · rfl
    rw [hd0, gMul_zero_left, freeMod_zero_add]
    simp only [ExtArrow.deg, kSign, Nat.zero_mod, ↓reduceIte, freeMod_one_smul]
    congr 1
    rw [gDiff_single_one]
    exact freeMod_ext fun r => by
      change listCoeff (dArrowsList W (Q.tgt a) [.rev a] _) r = listCoeff (cyclicDerivList W a) r
      simp only [dArrowsList, dArrowList, gMulList, listFlatMap, List.filterMap_nil, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have aux : ∀ l : List (k × ExtPath Q), (∀ cp ∈ l, cp.2.tgt = Q.src a) →
          listCoeff (gMulList l [(1, ExtPath.nil (Q.src a))]) r = listCoeff l r := by
        intro l hl
        induction l with
        | nil => rfl
        | cons cp t ih =>
          have ht := hl cp List.mem_cons_self
          simp only [gMulList, listFlatMap, List.flatMap_cons, List.filterMap_cons,
            List.filterMap_nil, extPath_mul_nil, ht, ↓reduceIte, Option.map_some,
            List.map_cons, List.map_nil, mul_one, List.singleton_append, listCoeff, List.sum_cons] at ih ⊢
          rw [ih (fun x hx => hl x (List.mem_cons_of_mem cp hx))]
      exact aux (cyclicDerivList W a) (fun cp hcp => (dArrowList_src_tgt_deg W (.rev a) hcp).2.1)
  have hd_neg : ∀ a : Fin Q.nA, ∀ h : Q.tgt a = v,
      gDiff W (FreeMod.single (-1 : k) ⟨v, [.rev a, .orig a], by
        simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h]⟩) =
      FreeMod.smul (-1 : k)
        (gMul (FreeMod.ofList (cyclicDerivList W a))
              (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))) := by
    intro a h
    rw [freeMod_single_eq_smul (-1 : k), gDiff_smul]
    congr 1
    have h1 := gDiff_cons_path W v (.rev a) [.orig a] (by simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h])
    rw [h1]
    dsimp only [ExtArrow.tgt]
    have hd0 : gDiff W (FreeMod.single (1 : k) ⟨Q.src a, [.orig a], by simp [validExtArrows, ExtArrow.src]⟩) =
        FreeMod.zero := by
      apply gDiff_homog_zero W
      intro p hp
      rw [freeMod_coeff_single]
      split
      · rename_i heq; subst heq; exact absurd (by simp [ExtPath.deg, ExtArrow.deg]) hp
      · rfl
    rw [hd0, gMul_zero_right, freeMod_smul_zero, freeMod_add_zero]
    congr 1
    rw [gDiff_single_one]
    exact freeMod_ext fun r => by
      change listCoeff (dArrowsList W (Q.tgt a) [.rev a] _) r = listCoeff (cyclicDerivList W a) r
      simp only [dArrowsList, dArrowList, gMulList, listFlatMap, List.filterMap_nil, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have aux : ∀ l : List (k × ExtPath Q), (∀ cp ∈ l, cp.2.tgt = Q.src a) →
          listCoeff (gMulList l [(1, ExtPath.nil (Q.src a))]) r = listCoeff l r := by
        intro l hl
        induction l with
        | nil => rfl
        | cons cp t ih =>
          have ht := hl cp List.mem_cons_self
          simp only [gMulList, listFlatMap, List.flatMap_cons, List.filterMap_cons,
            List.filterMap_nil, extPath_mul_nil, ht, ↓reduceIte, Option.map_some,
            List.map_cons, List.map_nil, mul_one, List.singleton_append, listCoeff, List.sum_cons] at ih ⊢
          rw [ih (fun x hx => hl x (List.mem_cons_of_mem cp hx))]
      exact aux (cyclicDerivList W a) (fun cp hcp => (dArrowList_src_tgt_deg W (.rev a) hcp).2.1)
  -- Express gDiff W (ofList (dArrowList W (.loop v))) as a sum over finRange Q.nA
  have hdiff_filterMap : ∀ (l : List (k × ExtPath Q)),
      gDiff W (FreeMod.ofList l) = FreeMod.listSum (l.map fun cp => gDiff W (FreeMod.single cp.1 cp.2)) := by
    intro l
    induction l with
    | nil => rfl
    | cons cp t ih => rw [freeMod_ofList_cons, gDiff_add, ih]; rfl
  rw [hdiff_filterMap]
  simp only [dArrowList, List.map_append, freeMod_listSum_append]
  -- Check coefficient at each target path p : ExtPath Q
  exact freeMod_ext fun p => by
    rw [freeMod_coeff_add, freeMod_coeff_zero]
    -- Helper: coeff of listSum
    have hcoeff_listSum : ∀ l : List (GinzburgAlg Q k),
        FreeMod.coeff (FreeMod.listSum l) p = (l.map fun x => FreeMod.coeff x p).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih => simp [FreeMod.listSum, freeMod_coeff_add, ih]
    rw [hcoeff_listSum, hcoeff_listSum]
    -- Compute the positive sum over a : Fin Q.nA
    have hpos_sum : ∀ (as : List (Fin Q.nA)),
        ((List.map (fun cp => gDiff W (FreeMod.single cp.1 cp.2))
          (as.filterMap fun a => if h : Q.src a = v then some (1, ⟨v, [.orig a, .rev a], by simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h]⟩) else none)).map
          fun x => FreeMod.coeff x p).sum =
        (as.map fun a => if Q.src a = v then
          FreeMod.coeff (gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
                              (FreeMod.ofList (cyclicDerivList W a))) p else 0).sum := by
      intro as
      induction as with
      | nil => rfl
      | cons a t ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        by_cases h : Q.src a = v
        · simp only [h, ↓reduceDIte, ↓reduceIte, List.map_cons, List.sum_cons]
          rw [hd_pos a h, ih]
        · simp only [h, ↓reduceDIte, ↓reduceIte, zero_add]
          exact ih
    have hneg_sum : ∀ (as : List (Fin Q.nA)),
        ((List.map (fun cp => gDiff W (FreeMod.single cp.1 cp.2))
          (as.filterMap fun a => if h : Q.tgt a = v then some (-1, ⟨v, [.rev a, .orig a], by simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h]⟩) else none)).map
          fun x => FreeMod.coeff x p).sum =
        (as.map fun a => if Q.tgt a = v then
          -(FreeMod.coeff (gMul (FreeMod.ofList (cyclicDerivList W a))
                                (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))) p) else 0).sum := by
      intro as
      induction as with
      | nil => rfl
      | cons a t ih =>
        simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
        by_cases h : Q.tgt a = v
        · simp only [h, ↓reduceDIte, ↓reduceIte, List.map_cons, List.sum_cons]
          rw [hd_neg a h, freeMod_coeff_smul, neg_one_mul, ih]
        · simp only [h, ↓reduceDIte, ↓reduceIte, zero_add]
          exact ih
    rw [hpos_sum, hneg_sum]
    clear hd_loop hd_pos hd_neg hdiff_filterMap hcoeff_listSum hpos_sum hneg_sum
    -- Now induct on W : Potential Q k!
    -- For each (coef, c) ∈ W, both sums are linear in W, and for a single cyclic path c:
    -- pos(c) = ∑_{r : Fin m} (if src(a_r) = v ∧ rot(c, r) = p then coef else 0)
    -- neg(c) = ∑_{r : Fin m} (if tgt(a_r) = v ∧ rot(c, (r+1)%m) = p then -coef else 0)
    -- And since tgt(a_r) = src(a_{(r+1)%m}), these two sums are negatives of each other!
    induction W with
    | nil =>
      have h0 : ∀ (f : Fin Q.nA → k), (∀ a, f a = 0) → ((List.finRange Q.nA).map f).sum = 0 := by
        intro f hf
        induction (List.finRange Q.nA) with
        | nil => rfl
        | cons a t ih => simp [hf a, ih]
      rw [h0 _ (fun a => by split <;> [ (change FreeMod.coeff (gMul _ FreeMod.zero) p = 0; rw [gMul_zero_right, freeMod_coeff_zero]); rfl ]),
          h0 _ (fun a => by split <;> [ (change -FreeMod.coeff (gMul FreeMod.zero _) p = 0; rw [gMul_zero_left, freeMod_coeff_zero, neg_zero]); rfl ]),
          add_zero]
    | cons term W' ihW =>
      rcases term with ⟨coef, c⟩
      have hcd_cons : ∀ a : Fin Q.nA,
          FreeMod.ofList (cyclicDerivList ((coef, c) :: W') a) =
          FreeMod.add (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))
                      (FreeMod.ofList (cyclicDerivList W' a)) := fun a => rfl
      have hsplit_sum : ∀ (f g : Fin Q.nA → k),
          ((List.finRange Q.nA).map fun a => f a + g a).sum =
          ((List.finRange Q.nA).map f).sum + ((List.finRange Q.nA).map g).sum := by
        intro f g
        induction (List.finRange Q.nA) with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ac_rfl
      have hpos_step :
          ((List.finRange Q.nA).map fun a => if Q.src a = v then
            FreeMod.coeff (gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
                                (FreeMod.ofList (cyclicDerivList ((coef, c) :: W') a))) p else 0).sum =
          ((List.finRange Q.nA).map fun a => if Q.src a = v then
            FreeMod.coeff (gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
                                (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))) p else 0).sum +
          ((List.finRange Q.nA).map fun a => if Q.src a = v then
            FreeMod.coeff (gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
                                (FreeMod.ofList (cyclicDerivList W' a))) p else 0).sum := by
        rw [← hsplit_sum]; congr 1; refine List.map_congr_left fun a _ => ?_
        by_cases h : Q.src a = v
        · simp only [h, ↓reduceIte, hcd_cons, gMul_add_right, freeMod_coeff_add]
        · simp [h]
      have hneg_step :
          ((List.finRange Q.nA).map fun a => if Q.tgt a = v then
            -(FreeMod.coeff (gMul (FreeMod.ofList (cyclicDerivList ((coef, c) :: W') a))
                                  (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))) p) else 0).sum =
          ((List.finRange Q.nA).map fun a => if Q.tgt a = v then
            -(FreeMod.coeff (gMul (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))
                                  (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))) p) else 0).sum +
          ((List.finRange Q.nA).map fun a => if Q.tgt a = v then
            -(FreeMod.coeff (gMul (FreeMod.ofList (cyclicDerivList W' a))
                                  (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))) p) else 0).sum := by
        rw [← hsplit_sum]; congr 1; refine List.map_congr_left fun a _ => ?_
        by_cases h : Q.tgt a = v
        · simp only [h, ↓reduceIte, hcd_cons, gMul_add_left, freeMod_coeff_add, neg_add]
        · simp [h]
      rw [hpos_step, hneg_step]
      suffices hc_cancel :
          ((List.finRange Q.nA).map fun a => if Q.src a = v then
            FreeMod.coeff (gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
                                (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))) p else 0).sum +
          ((List.finRange Q.nA).map fun a => if Q.tgt a = v then
            -(FreeMod.coeff (gMul (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))
                                  (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))) p) else 0).sum = 0 by
        calc _ = (((List.finRange Q.nA).map fun a => if Q.src a = v then
                  FreeMod.coeff (gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
                                      (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))) p else 0).sum +
                ((List.finRange Q.nA).map fun a => if Q.tgt a = v then
                  -(FreeMod.coeff (gMul (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))
                                        (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))) p) else 0).sum) +
                (((List.finRange Q.nA).map fun a => if Q.src a = v then
                  FreeMod.coeff (gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
                                      (FreeMod.ofList (cyclicDerivList W' a))) p else 0).sum +
                ((List.finRange Q.nA).map fun a => if Q.tgt a = v then
                  -(FreeMod.coeff (gMul (FreeMod.ofList (cyclicDerivList W' a))
                                        (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))) p) else 0).sum) := by ac_rfl
          _ = 0 + 0 := by rw [hc_cancel, ihW]
          _ = 0 := add_zero 0
      -- Prove hc_cancel for a single cyclic path c!
      let m := c.path.arrows.length
      have hm_pos : 0 < m := List.length_pos_iff.mpr c.nonempty
      -- Define the r-th cyclic rotation of c as an ExtPath Q
      have hrot_valid : ∀ r : Fin m,
          validDeg0Arrows Q (Q.src (c.path.arrows[r.val]'r.isLt))
            (c.path.arrows.drop r.val ++ c.path.arrows.take r.val) = true := by
        intro r
        have hcat := List.take_append_drop r.val c.path.arrows
        have hsp := validDeg0Arrows_split (hcat.symm ▸ c.path.valid)
        have htg := (deg0ArrowsTgt_take_get c.path.valid r).1
        apply validDeg0Arrows_append (htg ▸ hsp.2)
        have hdt : deg0ArrowsTgt Q (Q.src (c.path.arrows[r.val]'r.isLt)) (c.path.arrows.drop r.val) = c.path.src := by
          have hcl := c.closed
          simp only [Deg0Path.tgt] at hcl
          rw [← hcat, deg0ArrowsTgt_append, htg] at hcl
          exact hcl
        rw [hdt]; exact hsp.1
      let rotPath (r : Fin m) : ExtPath Q :=
        Deg0Path.toExt ⟨Q.src (c.path.arrows[r.val]'r.isLt),
          c.path.arrows.drop r.val ++ c.path.arrows.take r.val, hrot_valid r⟩
      -- Helper: sum over finRange Q.nA of (if f a = a₀ then g a else 0) = g a₀
      have hsum_unique : ∀ (a₀ : Fin Q.nA) (g : Fin Q.nA → k),
          ((List.finRange Q.nA).map fun a => if a₀ = a then g a else 0).sum = g a₀ := by
        intro a₀ g
        have aux : ∀ (l : List (Fin Q.nA)), l.Nodup →
            (l.map fun a => if a₀ = a then g a else 0).sum = if a₀ ∈ l then g a₀ else 0 := by
          intro l hnd
          induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons, ih hnd.2]
            by_cases h : a₀ = a
            · subst h; simp [hnd.1]
            · simp [h]
        rw [aux (List.finRange Q.nA) (List.nodup_finRange Q.nA)]
        simp [List.mem_finRange]
      -- Swap sum over a and r for pos term
      have hpos_c :
          ((List.finRange Q.nA).map fun a => if Q.src a = v then
            FreeMod.coeff (gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
                                (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))) p else 0).sum =
          ((List.finRange m).map fun r =>
            if Q.src (c.path.arrows[r.val]'r.isLt) = v ∧ rotPath r = p then coef else 0).sum := by
        -- Expand each term over r ∈ finRange m
        have hterm_a : ∀ a : Fin Q.nA,
            FreeMod.coeff (gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
                                (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))) p =
            ((List.finRange m).map fun r =>
              if c.path.arrows[r.val]'r.isLt = a ∧ rotPath r = p then coef else 0).sum := by
          intro a
          change listCoeff (gMulList [(1, ExtPath.ofArrow (.orig a))]
            ((cyclicDerivTermList Q c a).map fun q => (coef, q))) p = _
          simp only [gMulList, listFlatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            cyclicDerivTermList]
          have aux : ∀ (rs : List (Fin m)),
              listCoeff (((((rs.filterMap fun r =>
                if c.path.arrows[r.val]'r.isLt = a then
                  if hv : validDeg0Arrows Q (Q.tgt a) (c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val) = true then
                    some (Deg0Path.toExt ⟨Q.tgt a, c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val, hv⟩)
                  else none
                else none).map fun q => (coef, q)).filterMap fun y =>
                (ExtPath.mul (ExtPath.ofArrow (.orig a)) y.2).map fun s => (y.1, s)).map fun y => ((1 : k) * y.1, y.2))) p =
              (rs.map fun r => if c.path.arrows[r.val]'r.isLt = a ∧ rotPath r = p then coef else 0).sum := by
            intro rs
            induction rs with
            | nil => rfl
            | cons r t ihr =>
              simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
              by_cases ha : c.path.arrows[r.val]'r.isLt = a
              · have hv : validDeg0Arrows Q (Q.tgt a) (c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val) = true := by
                  have hdrop : c.path.arrows.drop r.val = a :: c.path.arrows.drop (r.val + 1) := by
                    rw [← ha]; exact List.drop_eq_getElem_cons r.isLt
                  have hrv := hrot_valid r
                  rw [hdrop, List.cons_append, validDeg0Arrows, Bool.and_eq_true] at hrv
                  exact hrv.2
                simp only [ha, hv, ↓reduceIte, ↓reduceDIte, List.map_cons, List.filterMap_cons]
                have hmul : ExtPath.mul (ExtPath.ofArrow (.orig a))
                    (Deg0Path.toExt ⟨Q.tgt a, c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val, hv⟩) =
                    some (rotPath r) := by
                  unfold ExtPath.mul
                  have ht : (ExtPath.ofArrow (.orig a)).tgt = Q.tgt a := by
                    simp [ExtPath.ofArrow, ExtPath.tgt, extArrowsTgt, ExtArrow.tgt]
                  simp only [ht, Deg0Path.toExt, ↓reduceDIte]
                  congr 1
                  have hdrop : c.path.arrows.drop r.val = a :: c.path.arrows.drop (r.val + 1) := by
                    rw [← ha]; exact List.drop_eq_getElem_cons r.isLt
                  simp only [rotPath, Deg0Path.toExt, ExtPath.ofArrow, ExtArrow.src, ha, hdrop,
                    List.cons_append, List.map_cons, List.nil_append]
                simp only [hmul, Option.map_some, List.map_cons, one_mul, listCoeff, List.sum_cons,
                  true_and]
                simp only [one_mul] at ihr
                exact congrArg _ ihr
              · simp only [ha, ↓reduceIte, false_and, zero_add]
                exact ihr
          exact aux (List.finRange m)
        -- Now swap ∑_a and ∑_r
        have hswap : ∀ (f : Fin Q.nA → Fin m → k),
            ((List.finRange Q.nA).map fun a => ((List.finRange m).map fun r => f a r).sum).sum =
            ((List.finRange m).map fun r => ((List.finRange Q.nA).map fun a => f a r).sum).sum := by
          intro f
          induction (List.finRange Q.nA) with
          | nil =>
            symm
            induction (List.finRange m) with
            | nil => rfl
            | cons r t ih => simp
          | cons a t ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            have hadd : ∀ (l : List (Fin m)) (g₁ g₂ : Fin m → k),
                (l.map g₁).sum + (l.map g₂).sum = (l.map fun r => g₁ r + g₂ r).sum := by
              intro l g₁ g₂
              induction l with
              | nil => simp
              | cons r rs ihr => simp only [List.map_cons, List.sum_cons, ← ihr]; ac_rfl
            rw [hadd]
        have hstep1 :
            ((List.finRange Q.nA).map fun a => if Q.src a = v then
              FreeMod.coeff (gMul (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))
                                  (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))) p else 0).sum =
            ((List.finRange Q.nA).map fun a => ((List.finRange m).map fun r =>
              if c.path.arrows[r.val]'r.isLt = a then
                (if Q.src a = v ∧ rotPath r = p then coef else 0) else 0).sum).sum := by
          congr 1; refine List.map_congr_left fun a _ => ?_
          rw [hterm_a a]
          by_cases h : Q.src a = v
          · simp only [h, ↓reduceIte, true_and]
            congr 1; refine List.map_congr_left fun r _ => ?_
            by_cases ha : c.path.arrows[r.val]'r.isLt = a <;> simp [ha]
          · simp only [h, ↓reduceIte, false_and]
            symm
            induction (List.finRange m) with
            | nil => rfl
            | cons r t ih => simp
        rw [hstep1, hswap]
        congr 1; refine List.map_congr_left fun r _ => ?_
        exact hsum_unique (c.path.arrows[r.val]'r.isLt) (fun a => if Q.src a = v ∧ rotPath r = p then coef else 0)
      -- Similarly for neg term:
      let nextFin (r : Fin m) : Fin m := ⟨(r.val + 1) % m, Nat.mod_lt _ hm_pos⟩
      have hneg_c :
          ((List.finRange Q.nA).map fun a => if Q.tgt a = v then
            -(FreeMod.coeff (gMul (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))
                                  (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))) p) else 0).sum =
          ((List.finRange m).map fun r =>
            if Q.src (c.path.arrows[(nextFin r).val]'(nextFin r).isLt) = v ∧ rotPath (nextFin r) = p then -coef else 0).sum := by
        have hterm_a : ∀ a : Fin Q.nA,
            FreeMod.coeff (gMul (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))
                                (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))) p =
            ((List.finRange m).map fun r =>
              if c.path.arrows[r.val]'r.isLt = a ∧ rotPath (nextFin r) = p then coef else 0).sum := by
          intro a
          change listCoeff (gMulList ((cyclicDerivTermList Q c a).map fun q => (coef, q))
            [(1, ExtPath.ofArrow (.orig a))]) p = _
          simp only [gMulList, listFlatMap, cyclicDerivTermList]
          have aux : ∀ (rs : List (Fin m)),
              listCoeff (((rs.filterMap fun r =>
                if c.path.arrows[r.val]'r.isLt = a then
                  if hv : validDeg0Arrows Q (Q.tgt a) (c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val) = true then
                    some (Deg0Path.toExt ⟨Q.tgt a, c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val, hv⟩)
                  else none
                else none).map fun q => (coef, q)).flatMap fun x =>
                ([(1, ExtPath.ofArrow (.orig a))].filterMap fun y =>
                  (ExtPath.mul x.2 y.2).map fun s => (y.1, s)).map fun y => (x.1 * y.1, y.2)) p =
              (rs.map fun r => if c.path.arrows[r.val]'r.isLt = a ∧ rotPath (nextFin r) = p then coef else 0).sum := by
            intro rs
            induction rs with
            | nil => rfl
            | cons r t ihr =>
              simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
              by_cases ha : c.path.arrows[r.val]'r.isLt = a
              · have hv : validDeg0Arrows Q (Q.tgt a) (c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val) = true := by
                  have hdrop : c.path.arrows.drop r.val = a :: c.path.arrows.drop (r.val + 1) := by
                    rw [← ha]; exact List.drop_eq_getElem_cons r.isLt
                  have hrv := hrot_valid r
                  rw [hdrop, List.cons_append, validDeg0Arrows, Bool.and_eq_true] at hrv
                  exact hrv.2
                simp only [ha, hv, ↓reduceIte, ↓reduceDIte, List.map_cons, List.flatMap_cons,
                  List.filterMap_nil]
                have hmul : ExtPath.mul
                    (Deg0Path.toExt ⟨Q.tgt a, c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val, hv⟩)
                    (ExtPath.ofArrow (.orig a)) = some (rotPath (nextFin r)) := by
                  unfold ExtPath.mul
                  have htg : (Deg0Path.toExt ⟨Q.tgt a, c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val, hv⟩).tgt = Q.src a := by
                    have hmem : Deg0Path.toExt ⟨Q.tgt a, c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val, hv⟩ ∈
                        cyclicDerivTermList Q c a := by
                      simp only [cyclicDerivTermList, List.mem_filterMap]
                      exact ⟨r, List.mem_finRange r, by simp [ha, hv]⟩
                    exact (cyclicDerivTermList_src_tgt c a hmem).2.1
                  have hsrc_next : Q.src (c.path.arrows[(nextFin r).val]'(nextFin r).isLt) = Q.tgt a := by
                    by_cases hlast : r.val + 1 < m
                    · have hnv : (nextFin r).val = r.val + 1 := Nat.mod_eq_of_lt hlast
                      have h1 := (deg0ArrowsTgt_take_get c.path.valid r).2
                      have h2 := (deg0ArrowsTgt_take_get c.path.valid (nextFin r)).1
                      simp only [hnv] at h2
                      rw [← ha, ← h1, h2]; simp only [hnv]
                    · have hlast' : r.val + 1 = m := by omega
                      have hnv : (nextFin r).val = 0 := by simp [nextFin, hlast']
                      have h1 := (deg0ArrowsTgt_take_get c.path.valid r).2
                      have h2 := (deg0ArrowsTgt_take_get c.path.valid (nextFin r)).1
                      simp only [hnv, List.take_zero, deg0ArrowsTgt] at h2
                      have htake_all : c.path.arrows.take (r.val + 1) = c.path.arrows := by
                        rw [hlast']; exact List.take_length
                      rw [htake_all] at h1
                      have hcl : deg0ArrowsTgt Q c.path.src c.path.arrows = c.path.src := c.closed
                      rw [← ha, ← h1, hcl, h2]; simp only [hnv]
                  simp only [htg, ExtPath.ofArrow, ExtArrow.src, ↓reduceDIte]
                  congr 1
                  have harrs : (c.path.arrows.drop (r.val + 1) ++ c.path.arrows.take r.val) ++ [a] =
                      c.path.arrows.drop (nextFin r).val ++ c.path.arrows.take (nextFin r).val := by
                    rw [List.append_assoc]
                    have htake_succ : c.path.arrows.take r.val ++ [a] = c.path.arrows.take (r.val + 1) := by
                      rw [← ha]; exact (List.take_succ_eq_append_getElem r.isLt).symm
                    rw [htake_succ]
                    by_cases hlast : r.val + 1 < m
                    · have hnv : (nextFin r).val = r.val + 1 := Nat.mod_eq_of_lt hlast
                      rw [hnv]
                    · have hlast' : r.val + 1 = m := by omega
                      have hnv : (nextFin r).val = 0 := by simp [nextFin, hlast']
                      rw [hnv, hlast', List.drop_length, List.take_length, List.drop_zero,
                          List.take_zero, List.nil_append, List.append_nil]
                  simp only [rotPath, Deg0Path.toExt, hsrc_next]
                  congr 1
                  rw [← harrs]; simp [List.map_append]
                simp only [hmul, Option.map_some, List.map_cons, List.map_nil, mul_one,
                  listCoeff, List.map_append, List.sum_append, List.sum_cons, List.sum_nil,
                  add_zero, true_and]
                exact congrArg _ ihr
              · simp only [ha, ↓reduceIte, false_and, zero_add]
                exact ihr
          exact aux (List.finRange m)
        -- Swap ∑_a and ∑_r and use Q.tgt (c.path.arrows[r]) = Q.src (c.path.arrows[nextFin r])
        have hswap : ∀ (f : Fin Q.nA → Fin m → k),
            ((List.finRange Q.nA).map fun a => ((List.finRange m).map fun r => f a r).sum).sum =
            ((List.finRange m).map fun r => ((List.finRange Q.nA).map fun a => f a r).sum).sum := by
          intro f
          induction (List.finRange Q.nA) with
          | nil =>
            symm
            induction (List.finRange m) with
            | nil => rfl
            | cons r t ih => simp
          | cons a t ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            have hadd : ∀ (l : List (Fin m)) (g₁ g₂ : Fin m → k),
                (l.map g₁).sum + (l.map g₂).sum = (l.map fun r => g₁ r + g₂ r).sum := by
              intro l g₁ g₂
              induction l with
              | nil => simp
              | cons r rs ihr => simp only [List.map_cons, List.sum_cons, ← ihr]; ac_rfl
            rw [hadd]
        have hneg_list : ∀ (l : List (Fin m)) (g : Fin m → k),
            -(l.map g).sum = (l.map fun r => -g r).sum := by
          intro l g
          induction l with
          | nil => simp
          | cons r t ih => simp [ih, add_comm]
        have hstep1 :
            ((List.finRange Q.nA).map fun a => if Q.tgt a = v then
              -(FreeMod.coeff (gMul (FreeMod.ofList ((cyclicDerivTermList Q c a).map fun q => (coef, q)))
                                    (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a)))) p) else 0).sum =
            ((List.finRange Q.nA).map fun a => ((List.finRange m).map fun r =>
              if c.path.arrows[r.val]'r.isLt = a then
                (if Q.tgt a = v ∧ rotPath (nextFin r) = p then -coef else 0) else 0).sum).sum := by
          congr 1; refine List.map_congr_left fun a _ => ?_
          rw [hterm_a a, hneg_list]
          by_cases h : Q.tgt a = v
          · simp only [h, ↓reduceIte, true_and]
            congr 1; refine List.map_congr_left fun r _ => ?_
            by_cases ha : c.path.arrows[r.val]'r.isLt = a
            · simp only [ha, ↓reduceIte, true_and]; split <;> simp
            · simp [ha]
          · simp only [h, ↓reduceIte, false_and]
            symm
            induction (List.finRange m) with
            | nil => rfl
            | cons r t ih => simp
        rw [hstep1, hswap]
        congr 1; refine List.map_congr_left fun r _ => ?_
        rw [hsum_unique (c.path.arrows[r.val]'r.isLt)]
        have hsrc_next : Q.src (c.path.arrows[(nextFin r).val]'(nextFin r).isLt) = Q.tgt (c.path.arrows[r.val]'r.isLt) := by
          by_cases hlast : r.val + 1 < m
          · have hnv : (nextFin r).val = r.val + 1 := Nat.mod_eq_of_lt hlast
            have h1 := (deg0ArrowsTgt_take_get c.path.valid r).2
            have h2 := (deg0ArrowsTgt_take_get c.path.valid (nextFin r)).1
            simp only [hnv] at h2
            rw [← h1, h2]; simp only [hnv]
          · have hlast' : r.val + 1 = m := by omega
            have hnv : (nextFin r).val = 0 := by simp [nextFin, hlast']
            have h1 := (deg0ArrowsTgt_take_get c.path.valid r).2
            have h2 := (deg0ArrowsTgt_take_get c.path.valid (nextFin r)).1
            simp only [hnv, List.take_zero, deg0ArrowsTgt] at h2
            have htake_all : c.path.arrows.take (r.val + 1) = c.path.arrows := by
              rw [hlast']; exact List.take_length
            rw [htake_all] at h1
            have hcl : deg0ArrowsTgt Q c.path.src c.path.arrows = c.path.src := c.closed
            rw [← h1, hcl, h2]; simp only [hnv]
        rw [hsrc_next]
      rw [hpos_c, hneg_c]
      -- Finally, sum_{r : Fin m} f (nextFin r) = sum_{r : Fin m} f r!
      let F (r : Fin m) : k :=
        if Q.src (c.path.arrows[r.val]'r.isLt) = v ∧ rotPath r = p then coef else 0
      have hneg_F : ((List.finRange m).map fun r =>
          if Q.src (c.path.arrows[(nextFin r).val]'(nextFin r).isLt) = v ∧ rotPath (nextFin r) = p then -coef else 0).sum =
          -((List.finRange m).map fun r => F (nextFin r)).sum := by
        have aux : ∀ l : List (Fin m),
            (l.map fun r => if Q.src (c.path.arrows[(nextFin r).val]'(nextFin r).isLt) = v ∧ rotPath (nextFin r) = p then -coef else 0).sum =
            -(l.map fun r => F (nextFin r)).sum := by
          intro l
          induction l with
          | nil => simp
          | cons r t ih =>
            simp only [List.map_cons, List.sum_cons, ih, neg_add, F]
            congr 1; split <;> simp
        exact aux (List.finRange m)
      have hshift_gen : ∀ {n : ℕ} (hn : 0 < n) (g : Fin n → k),
          ((List.finRange n).map fun r => g ⟨(r.val + 1) % n, Nat.mod_lt _ hn⟩).sum =
          ((List.finRange n).map g).sum := by
        intro n hn g
        cases n with
        | zero => omega
        | succ d =>
          have hperm : (List.finRange (d + 1)).map (fun r => g ⟨(r.val + 1) % (d + 1), Nat.mod_lt _ hn⟩) =
              ((List.finRange d).map (fun r => g r.succ)) ++ [g ⟨0, hn⟩] := by
            apply List.ext_getElem
            · simp
            · intro i h1 h2
              simp only [List.length_map, List.length_finRange] at h1
              simp only [List.getElem_map, List.getElem_finRange]
              by_cases hi : i < d
              · rw [List.getElem_append_left (by simp [hi])]
                simp only [List.getElem_map, List.getElem_finRange]
                congr 1; ext; dsimp
                exact Nat.mod_eq_of_lt (by omega)
              · have hi_eq : i = d := by omega
                rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, List.length_finRange, hi_eq, Nat.sub_self, List.getElem_singleton]
                congr 1; ext; dsimp
                exact Nat.mod_self (d + 1)
          rw [hperm, List.sum_append, List.finRange_succ, List.map_cons, List.map_map,
              List.sum_cons, List.sum_cons, List.sum_nil, add_zero, add_comm]
          rfl
      have hshift_sum : ((List.finRange m).map fun r => F (nextFin r)).sum =
          ((List.finRange m).map F).sum := hshift_gen hm_pos F
      rw [hneg_F, hshift_sum, add_neg_cancel]

private lemma gDiff_sq {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)
    (x : GinzburgAlg Q k) : gDiff W (gDiff W x) = FreeMod.zero := by
  refine Quot.inductionOn x fun l => ?_
  induction l with
  | nil => rfl
  | cons cp t ih =>
    change gDiff W (gDiff W (FreeMod.ofList (cp :: t))) = FreeMod.zero
    have ih' : gDiff W (gDiff W (FreeMod.ofList t)) = FreeMod.zero := ih
    rw [freeMod_ofList_cons, gDiff_add, gDiff_add, ih', freeMod_add_zero,
        freeMod_single_eq_smul, gDiff_smul, gDiff_smul]
    suffices h1 : gDiff W (gDiff W (FreeMod.single (1 : k) cp.2)) = FreeMod.zero by
      rw [h1, freeMod_smul_zero]
    rcases cp with ⟨_, ⟨u, es, hv⟩⟩
    induction es generalizing u with
    | nil =>
      have h0 : gDiff W (FreeMod.single (1 : k) ⟨u, [], hv⟩) = FreeMod.zero := by
        rw [gDiff_single_one]; rfl
      rw [h0, gDiff_zero]
    | cons e es ihes =>
      have hsplit : e.src = u ∧ validExtArrows Q e.tgt es = true := by
        simpa [validExtArrows, Bool.and_eq_true, beq_iff_eq] using hv
      rw [gDiff_cons_path W u e es hv, gDiff_add, gDiff_smul]
      -- First term: d(d(e) · tail)
      have hde_sq : gDiff W (gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow e))) = FreeMod.zero := by
        cases e with
        | orig a =>
          have h0 : gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a))) = FreeMod.zero :=
            gDiff_homog_zero W _ fun p hp => by
              rw [freeMod_coeff_single]; split
              · rename_i heq; subst heq; exact absurd (by simp [ExtPath.ofArrow, ExtPath.deg, ExtArrow.deg]) hp
              · rfl
          rw [h0, gDiff_zero]
        | rev a =>
          apply gDiff_homog_zero W
          apply gDiff_homog W 0
          intro p hp
          rw [freeMod_coeff_single]; split
          · rename_i heq; subst heq; exact absurd (by simp [ExtPath.ofArrow, ExtPath.deg, ExtArrow.deg]) hp
          · rfl
        | loop v => exact gDiff_loop_sq W v
      have hterm1 : gDiff W (gMul (gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow e)))
          (FreeMod.single (1 : k) ⟨e.tgt, es, hsplit.2⟩)) =
          FreeMod.smul (kSign k (e.deg - 1))
            (gMul (gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow e)))
                  (gDiff W (FreeMod.single (1 : k) ⟨e.tgt, es, hsplit.2⟩))) := by
        cases e with
        | orig a =>
          have h0 : gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a))) = FreeMod.zero :=
            gDiff_homog_zero W _ fun p hp => by
              rw [freeMod_coeff_single]; split
              · rename_i heq; subst heq; exact absurd (by simp [ExtPath.ofArrow, ExtPath.deg, ExtArrow.deg]) hp
              · rfl
          rw [h0, gMul_zero_left, gDiff_zero, gMul_zero_left, freeMod_smul_zero]
        | rev a =>
          have hh : IsHomog 0 (gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow (.rev a)))) :=
            gDiff_homog W 0 _ fun p hp => by
              rw [freeMod_coeff_single]; split
              · rename_i heq; subst heq; exact absurd (by simp [ExtPath.ofArrow, ExtPath.deg, ExtArrow.deg]) hp
              · rfl
          rw [gDiff_leibniz W 0 _ _ hh, hde_sq, gMul_zero_left, freeMod_zero_add]
          rfl
        | loop v =>
          have hh : IsHomog 1 (gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow (.loop v)))) :=
            gDiff_homog W 1 _ fun p hp => by
              rw [freeMod_coeff_single]; split
              · rename_i heq; subst heq; exact absurd (by simp [ExtPath.ofArrow, ExtPath.deg, ExtArrow.deg]) hp
              · rfl
          rw [gDiff_leibniz W 1 _ _ hh, hde_sq, gMul_zero_left, freeMod_zero_add]
          rfl
      have he_homog : IsHomog e.deg (FreeMod.single (1 : k) (ExtPath.ofArrow e)) := fun p hp => by
        rw [freeMod_coeff_single]; split
        · rename_i heq; subst heq; exact absurd (by simp [ExtPath.ofArrow, ExtPath.deg]) hp
        · rfl
      rw [hterm1, gDiff_leibniz W e.deg _ _ he_homog, ihes e.tgt hsplit.2, gMul_zero_right,
          freeMod_smul_zero, freeMod_add_zero]
      cases e with
      | orig a =>
        have h0 : gDiff W (FreeMod.single (1 : k) (ExtPath.ofArrow (.orig a))) = FreeMod.zero :=
          gDiff_homog_zero W _ fun p hp => by
            rw [freeMod_coeff_single]; split
            · rename_i heq; subst heq; exact absurd (by simp [ExtPath.ofArrow, ExtPath.deg, ExtArrow.deg]) hp
            · rfl
        rw [h0, gMul_zero_left, freeMod_smul_zero, freeMod_smul_zero, freeMod_add_zero]
      | rev a =>
        simp only [ExtArrow.deg, kSign, Nat.sub_self, Nat.zero_mod, ↓reduceIte,
          show (1 : ℕ) % 2 ≠ 0 by decide, freeMod_one_smul]
        exact freeMod_ext fun p => by simp [freeMod_coeff_add, freeMod_coeff_smul, freeMod_coeff_zero]
      | loop v =>
        simp only [ExtArrow.deg, kSign, show (2 : ℕ) - 1 = 1 from rfl,
          show (1 : ℕ) % 2 ≠ 0 by decide, show (2 : ℕ) % 2 = 0 from rfl, ↓reduceIte, freeMod_one_smul]
        exact freeMod_ext fun p => by simp [freeMod_coeff_add, freeMod_coeff_smul, freeMod_coeff_zero]

private lemma part1 (Q : Quiver) (k : Type) [CommRing k] (W : Potential Q k) :
    (∀ x y z : GinzburgAlg Q k, gMul (gMul x y) z = gMul x (gMul y z)) ∧
    (∀ x : GinzburgAlg Q k, gMul (gOne Q k) x = x ∧ gMul x (gOne Q k) = x) ∧
    (∀ u v : Fin Q.nV, gMul (gIdem Q k u) (gIdem Q k v) =
      if u = v then gIdem Q k u else FreeMod.zero) ∧
    (∀ x y : GinzburgAlg Q k, gDiff W (FreeMod.add x y) = FreeMod.add (gDiff W x) (gDiff W y)) ∧
    (∀ (r : k) (x : GinzburgAlg Q k), gDiff W (FreeMod.smul r x) = FreeMod.smul r (gDiff W x)) ∧
    (∀ (n : ℕ) (x y : GinzburgAlg Q k), IsHomog n x →
      gDiff W (gMul x y) =
        FreeMod.add (gMul (gDiff W x) y) (FreeMod.smul (kSign k n) (gMul x (gDiff W y)))) ∧
    (∀ (n : ℕ) (x : GinzburgAlg Q k), IsHomog (n + 1) x → IsHomog n (gDiff W x)) ∧
    (∀ x : GinzburgAlg Q k, IsHomog 0 x → gDiff W x = FreeMod.zero) ∧
    (∀ x : GinzburgAlg Q k, gDiff W (gDiff W x) = FreeMod.zero) :=
  ⟨gMul_assoc, fun x => ⟨gMul_gOne_left x, gMul_gOne_right x⟩, gMul_gIdem,
   gDiff_add W, gDiff_smul W, gDiff_leibniz W, gDiff_homog W, gDiff_homog_zero W, gDiff_sq W⟩

/-! ### Section 4: Part 2 — `HH₀(Γ(Q, W))` -/

private lemma hh0_add_zero {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k} (a : HH0 Q W) :
    hh0Add a hh0Zero = a :=
  Quot.inductionOn a fun x => by change hh0Mk (FreeMod.add x FreeMod.zero) = hh0Mk x; rw [freeMod_add_zero]

private lemma hh0_zero_add {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k} (a : HH0 Q W) :
    hh0Add hh0Zero a = a :=
  Quot.inductionOn a fun x => by change hh0Mk (FreeMod.add FreeMod.zero x) = hh0Mk x; rw [freeMod_zero_add]

private lemma hh0_add_assoc {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k} (a b c : HH0 Q W) :
    hh0Add (hh0Add a b) c = hh0Add a (hh0Add b c) :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z => by
    change hh0Mk (FreeMod.add (FreeMod.add x y) z) = hh0Mk (FreeMod.add x (FreeMod.add y z))
    rw [freeMod_add_assoc]

private lemma hh0_add_comm {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k} (a b : HH0 Q W) :
    hh0Add a b = hh0Add b a :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y => by
    change hh0Mk (FreeMod.add x y) = hh0Mk (FreeMod.add y x)
    rw [freeMod_add_comm]

private lemma hh0_add_neg_self {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k} (a : HH0 Q W) :
    hh0Add a (hh0Neg a) = hh0Zero :=
  Quot.inductionOn a fun x => by
    change hh0Mk (FreeMod.add x (FreeMod.neg x)) = hh0Mk FreeMod.zero
    congr 1; exact freeMod_ext fun p => by simp [freeMod_coeff_add, freeMod_coeff_neg, freeMod_coeff_zero]

private lemma hh0_neg_add {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k} (a b : HH0 Q W) :
    hh0Neg (hh0Add a b) = hh0Add (hh0Neg a) (hh0Neg b) :=
  Quot.inductionOn a fun x => Quot.inductionOn b fun y => by
    change hh0Mk (FreeMod.neg (FreeMod.add x y)) = hh0Mk (FreeMod.add (FreeMod.neg x) (FreeMod.neg y))
    congr 1; exact freeMod_ext fun p => by simp [freeMod_coeff_add, freeMod_coeff_neg, add_comm]

private lemma hh0_neg_zero {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k} :
    hh0Neg (hh0Zero : HH0 Q W) = hh0Zero :=
  congrArg hh0Mk (freeMod_ext fun p => by simp [freeMod_coeff_neg, freeMod_coeff_zero])

private lemma hh0_one_smul {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k} (a : HH0 Q W) :
    hh0Smul (1 : k) a = a :=
  Quot.inductionOn a fun x => by change hh0Mk (FreeMod.smul (1 : k) x) = hh0Mk x; rw [freeMod_one_smul]

private lemma hh0_neg_one_smul {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k} (a : HH0 Q W) :
    hh0Smul (-1 : k) a = hh0Neg a :=
  Quot.inductionOn a fun x => by
    change hh0Mk (FreeMod.smul (-1 : k) x) = hh0Mk (FreeMod.neg x)
    congr 1; exact freeMod_ext fun p => by simp [freeMod_coeff_smul, freeMod_coeff_neg]

private lemma hh0_smul_neg {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k} (r : k) (a : HH0 Q W) :
    hh0Smul (-r) a = hh0Neg (hh0Smul r a) :=
  Quot.inductionOn a fun x => by
    change hh0Mk (FreeMod.smul (-r) x) = hh0Mk (FreeMod.neg (FreeMod.smul r x))
    congr 1; exact freeMod_ext fun p => by simp [freeMod_coeff_smul, freeMod_coeff_neg]

private lemma hh0_listSum_append {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (l₁ l₂ : List (HH0 Q W)) :
    hh0ListSum (l₁ ++ l₂) = hh0Add (hh0ListSum l₁) (hh0ListSum l₂) := by
  induction l₁ with
  | nil => simp [hh0ListSum, hh0_zero_add]
  | cons a t ih => simp [hh0ListSum, ih, hh0_add_assoc]

private lemma hh0Mk_listSum {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}
    (l : List (Deg0Alg Q k)) :
    hh0Mk (W := W) (FreeMod.listSum l) = hh0ListSum (l.map hh0Mk) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [FreeMod.listSum, List.map_cons, hh0ListSum, ← ih]; rfl

private lemma part2 (Q : Quiver) (k : Type) [CommRing k] (W : Potential Q k) :
    (∃ (f : HH0 Q W → JacCocentre Q W) (g : JacCocentre Q W → HH0 Q W),
      (∀ x : Deg0Alg Q k, f (hh0Mk x) = Quot.mk (JacCocentreRel W) (jacMk x)) ∧
      (∀ a : HH0 Q W, g (f a) = a) ∧
      (∀ b : JacCocentre Q W, f (g b) = b)) ∧
    (∀ p : Deg0Path Q, p.src ≠ p.tgt → hh0Mk (W := W) (FreeMod.single (1 : k) p) = hh0Zero) ∧
    (∀ p q : Deg0Path Q, p.tgt = q.src → q.tgt = p.src →
      hh0Mk (W := W) (d0Mul (FreeMod.single (1 : k) p) (FreeMod.single (1 : k) q)) =
      hh0Mk (W := W) (d0Mul (FreeMod.single (1 : k) q) (FreeMod.single (1 : k) p))) ∧
    (IsAcyclic Q → W = [] →
      ∃ (Φ : HH0 Q W → (Fin Q.nV → k)) (Ψ : (Fin Q.nV → k) → HH0 Q W),
        (∀ a b : HH0 Q W, Φ (hh0Add a b) = fun v => Φ a v + Φ b v) ∧
        (∀ (r : k) (a : HH0 Q W), Φ (hh0Smul r a) = fun v => r * Φ a v) ∧
        (∀ v w : Fin Q.nV, Φ (hh0Mk (d0Idem Q k v)) w = if v = w then 1 else 0) ∧
        (∀ a : HH0 Q W, Ψ (Φ a) = a) ∧
        (∀ f : Fin Q.nV → k, Φ (Ψ f) = f)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- HH0 ≃ JacCocentre
    have hrel_to_jac : ∀ {x y : Deg0Alg Q k}, HH0Rel W x y → JacCocentreRel W (jacMk x) (jacMk y) := by
      intro x y h
      induction h with
      | refl x => exact JacCocentreRel.refl _
      | symm _ ih => exact JacCocentreRel.symm ih
      | trans _ _ ih1 ih2 => exact JacCocentreRel.trans ih1 ih2
      | add _ _ ih1 ih2 => exact JacCocentreRel.add ih1 ih2
      | smul r _ ih => exact JacCocentreRel.smul r ih
      | comm x y => exact JacCocentreRel.comm x y
      | @imD1 x hx =>
        have hsub : FreeMod.sub x FreeMod.zero = x := freeMod_ext fun p => by
          simp [freeMod_coeff_sub, freeMod_coeff_zero]
        have hjac : jacMk (W := W) x = jacMk FreeMod.zero :=
          Quot.sound (by rwa [JacRel, hsub])
        rw [hjac]; exact JacCocentreRel.refl _
    let f' : HH0 Q W → JacCocentre Q W :=
      Quot.lift (fun x => Quot.mk (JacCocentreRel W) (jacMk x))
        (fun _ _ h => Quot.sound (hrel_to_jac h))
    let gJac : JacAlg Q W → HH0 Q W :=
      Quot.lift (fun x => hh0Mk x) (fun x y h => by
        have h0 : hh0Mk (W := W) (FreeMod.sub x y) = hh0Zero := Quot.sound (HH0Rel.imD1 h)
        have hxy : FreeMod.add (FreeMod.sub x y) y = x := freeMod_ext fun p => by
          simp [freeMod_coeff_add, freeMod_coeff_sub]
        calc hh0Mk (W := W) x = hh0Mk (FreeMod.add (FreeMod.sub x y) y) := by rw [hxy]
          _ = hh0Add (hh0Mk (FreeMod.sub x y)) (hh0Mk y) := rfl
          _ = hh0Add hh0Zero (hh0Mk y) := by rw [h0]
          _ = hh0Mk y := hh0_zero_add _)
    let g' : JacCocentre Q W → HH0 Q W :=
      Quot.lift gJac (fun a b h => by
        induction h with
        | refl => rfl
        | symm _ ih => exact ih.symm
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
        | add _ _ ih1 ih2 =>
          change hh0Add (gJac (jacMk _)) (gJac (jacMk _)) = hh0Add (gJac (jacMk _)) (gJac (jacMk _))
          rw [ih1, ih2]
        | smul r _ ih =>
          change hh0Smul r (gJac (jacMk _)) = hh0Smul r (gJac (jacMk _))
          rw [ih]
        | comm x y => exact Quot.sound (HH0Rel.comm x y))
    refine ⟨f', g', fun _ => rfl, ?_, ?_⟩
    · intro a; exact Quot.inductionOn a fun _ => rfl
    · intro b; exact Quot.inductionOn b fun a => Quot.inductionOn a fun _ => rfl
  · -- Non-cyclic path vanishes
    intro p hne
    have h1 : d0Mul (d0Idem Q k p.src) (FreeMod.single (1 : k) p) = FreeMod.single (1 : k) p := by
      exact freeMod_ext fun r => by
        change listCoeff (listFlatMap (fun q => [(1, p)].filterMap (fun y => (Deg0Path.mul q y.2).map (fun s => (y.1, s)))) [(1, Deg0Path.nil p.src)]) r =
          FreeMod.coeff (FreeMod.single (1 : k) p) r
        simp [listFlatMap, Deg0Path.mul, Deg0Path.nil, Deg0Path.tgt, deg0ArrowsTgt,
          freeMod_coeff_single, listCoeff]
    have h2 : d0Mul (FreeMod.single (1 : k) p) (d0Idem Q k p.src) = FreeMod.zero := by
      exact freeMod_ext fun r => by
        change listCoeff (listFlatMap (fun q => [(1, Deg0Path.nil p.src)].filterMap (fun y => (Deg0Path.mul q y.2).map (fun s => (y.1, s)))) [(1, p)]) r = 0
        simp [listFlatMap, Deg0Path.mul, Deg0Path.nil, Ne.symm hne, listCoeff]
    rw [← h1]
    exact (Quot.sound (HH0Rel.comm _ _)).trans (by rw [h2]; rfl)
  · -- Cyclic shift
    intro p q _ _
    exact Quot.sound (HH0Rel.comm _ _)
  · -- Acyclic quiver with W = []
    intro hacyc hW
    subst hW
    have hd1_zero : ∀ x : Deg0Alg Q k, InImD1 ([] : Potential Q k) x → x = FreeMod.zero := by
      intro x ⟨y, hy1, hxy⟩
      have hdy : gDiff ([] : Potential Q k) y = FreeMod.zero := by
        refine Quot.inductionOn y (fun l hl => ?_) hy1
        change gDiff ([] : Potential Q k) (FreeMod.ofList l) = FreeMod.zero
        rw [freeMod_ofList_filter_deg 1 l hl]
        have hall : ∀ cp ∈ l.filter (fun cp => cp.2.deg == 1), cp.2.deg = 1 := fun cp hcp =>
          eq_of_beq (List.mem_filter.mp hcp).2
        generalize l.filter (fun cp => cp.2.deg == 1) = l' at hall
        induction l' with
        | nil => rfl
        | cons cp t ih =>
          rw [freeMod_ofList_cons, gDiff_add, ih (fun a ha => hall a (List.mem_cons_of_mem cp ha)),
              freeMod_add_zero, freeMod_single_eq_smul, gDiff_smul, gDiff_single_one]
          have hdeg : cp.2.deg = 1 := hall cp List.mem_cons_self
          have hnil_aux : ∀ (u : Fin Q.nV) (es : List (ExtArrow Q)) (hv : validExtArrows Q u es = true),
              (es.map ExtArrow.deg).sum = 1 → dArrowsList ([] : Potential Q k) u es hv = [] := by
            intro u es hv hdeg
            induction es generalizing u with
            | nil => rfl
            | cons e es ihes =>
              have hsplit : e.src = u ∧ validExtArrows Q e.tgt es = true := by
                simpa [validExtArrows, Bool.and_eq_true, beq_iff_eq] using hv
              simp only [List.map_cons, List.sum_cons] at hdeg
              cases e with
              | orig a =>
                simp only [ExtArrow.deg, zero_add] at hdeg
                have htail := ihes (Q.tgt a) hsplit.2 hdeg
                simp only [dArrowsList, dArrowList, gMulList, listFlatMap, List.flatMap_nil,
                  ExtArrow.tgt, htail, List.filterMap_nil, List.map_nil, List.flatMap_cons,
                  List.append_nil]
              | rev a =>
                simp only [ExtArrow.deg] at hdeg
                have hrest : (es.map ExtArrow.deg).sum = 0 := by omega
                have htail : dArrowsList ([] : Potential Q k) (Q.src a) es hsplit.2 = [] := by
                  cases h : dArrowsList ([] : Potential Q k) (Q.src a) es hsplit.2 with
                  | nil => rfl
                  | cons z zs =>
                    have h1 := (dArrowsList_src_tgt_deg ([] : Potential Q k) (Q.src a) es hsplit.2
                      (h ▸ List.mem_cons_self)).2.2
                    omega
                simp only [dArrowsList, dArrowList, cyclicDerivList, List.flatMap_nil,
                  gMulList, listFlatMap, ExtArrow.tgt, htail, List.filterMap_nil, List.map_nil,
                  List.flatMap_cons, List.append_nil]
              | loop v =>
                simp only [ExtArrow.deg] at hdeg; omega
          have hnil : dArrowsList ([] : Potential Q k) cp.2.src cp.2.arrows cp.2.valid = [] :=
            hnil_aux cp.2.src cp.2.arrows cp.2.valid hdeg
          rw [hnil]; exact freeMod_smul_zero _
      rw [hdy] at hxy
      exact freeMod_ext fun p => by
        have hp := congrArg (fun z => FreeMod.coeff z p.toExt) hxy
        rw [freeMod_coeff_zero] at hp
        rw [freeMod_coeff_zero, ← hp]
        refine Quot.inductionOn x fun l => ?_
        change listCoeff l p = listCoeff (listFlatMap (fun q => [(1, q.toExt)]) l) p.toExt
        induction l with
        | nil => rfl
        | cons cp t ih =>
          simp only [listFlatMap, List.flatMap_cons, List.map_cons, List.map_nil, mul_one,
            List.singleton_append, listCoeff, List.sum_cons] at ih ⊢
          have hinj : cp.2.toExt = p.toExt ↔ cp.2 = p := by
            constructor
            · intro h
              simp only [Deg0Path.toExt, ExtPath.mk.injEq] at h
              exact deg0Path_ext h.1 (List.map_injective_iff.mpr (fun a b hab => by cases hab; rfl) h.2)
            · intro h; rw [h]
          by_cases h : cp.2 = p
          · simp [h, ih]
          · have h2 : cp.2.toExt ≠ p.toExt := fun h' => h (hinj.mp h')
            simp [h, h2, ih]
    have hcoeff_d0Mul_nil : ∀ (x y : Deg0Alg Q k) (v : Fin Q.nV),
        FreeMod.coeff (d0Mul x y) (Deg0Path.nil v) =
        FreeMod.coeff x (Deg0Path.nil v) * FreeMod.coeff y (Deg0Path.nil v) := by
      intro x y v
      refine Quot.inductionOn x fun l₁ => Quot.inductionOn y fun l₂ => ?_
      change listCoeff (listFlatMap (fun p => l₂.filterMap (fun q => (Deg0Path.mul p q.2).map (fun r => (q.1, r)))) l₁) (Deg0Path.nil v) =
        listCoeff l₁ (Deg0Path.nil v) * listCoeff l₂ (Deg0Path.nil v)
      induction l₁ with
      | nil => simp [listFlatMap, listCoeff]
      | cons cp t ih =>
        simp only [listFlatMap, List.flatMap_cons, listCoeff, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons, add_mul] at ih ⊢
        rw [ih]; congr 1; clear ih t
        induction l₂ with
        | nil => simp
        | cons cq ty ihy =>
          simp only [List.filterMap_cons, List.map_cons, List.sum_cons, mul_add] at ihy ⊢
          cases hmul : Deg0Path.mul cp.2 cq.2 with
          | none =>
            have hnot : ¬ (cp.2 = Deg0Path.nil v ∧ cq.2 = Deg0Path.nil v) := by
              rintro ⟨h1, h2⟩
              rw [h1, h2] at hmul
              simp [Deg0Path.mul, Deg0Path.nil, Deg0Path.tgt, deg0ArrowsTgt] at hmul
            by_cases h1 : cp.2 = Deg0Path.nil v
            · have h2 : cq.2 ≠ Deg0Path.nil v := fun h2 => hnot ⟨h1, h2⟩
              simp only [Option.map_none, h1, h2, ↓reduceIte, mul_zero, zero_add] at ihy ⊢; exact ihy
            · simp only [Option.map_none, h1, ↓reduceIte, zero_mul, zero_add] at ihy ⊢; exact ihy
          | some r =>
            simp only [Option.map_some, List.map_cons, List.sum_cons]
            have hr_nil : r = Deg0Path.nil v ↔ cp.2 = Deg0Path.nil v ∧ cq.2 = Deg0Path.nil v := by
              unfold Deg0Path.mul at hmul
              split at hmul
              · rename_i hpq
                injection hmul with hr; subst hr
                constructor
                · intro h
                  simp only [Deg0Path.nil] at h
                  injection h with hs ha
                  rcases List.append_eq_nil_iff.mp ha with ⟨ha1, ha2⟩
                  have hpq' : cp.2.src = cq.2.src := by
                    have := hpq; unfold Deg0Path.tgt at this; rw [ha1] at this; exact this
                  exact ⟨deg0Path_ext hs ha1, deg0Path_ext (hpq'.symm.trans hs) ha2⟩
                · rintro ⟨h1, h2⟩
                  simp only [h1, h2, Deg0Path.nil, List.nil_append]
              · cases hmul
            by_cases h1 : cp.2 = Deg0Path.nil v <;> by_cases h2 : cq.2 = Deg0Path.nil v
            · have hr : r = Deg0Path.nil v := hr_nil.mpr ⟨h1, h2⟩
              simp only [h1, h2, hr, ↓reduceIte] at ihy ⊢; rw [ihy]
            · have hr : r ≠ Deg0Path.nil v := fun h => h2 (hr_nil.mp h).2
              simp only [h1, h2, hr, ↓reduceIte, zero_add, mul_zero] at ihy ⊢; exact ihy
            · have hr : r ≠ Deg0Path.nil v := fun h => h1 (hr_nil.mp h).1
              simp only [h1, h2, hr, ↓reduceIte, zero_add, zero_mul] at ihy ⊢; exact ihy
            · have hr : r ≠ Deg0Path.nil v := fun h => h1 (hr_nil.mp h).1
              simp only [h1, h2, hr, ↓reduceIte, zero_add, zero_mul] at ihy ⊢; exact ihy
    let Φ : HH0 Q ([] : Potential Q k) → (Fin Q.nV → k) :=
      Quot.lift (fun x v => FreeMod.coeff x (Deg0Path.nil v)) (fun x y h => by
        funext v
        induction h with
        | refl => rfl
        | symm _ ih => exact ih.symm
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
        | add _ _ ih1 ih2 => simp [freeMod_coeff_add, ih1, ih2]
        | smul r _ ih => simp [freeMod_coeff_smul, ih]
        | comm x y => rw [hcoeff_d0Mul_nil, hcoeff_d0Mul_nil, mul_comm]
        | imD1 hx => rw [hd1_zero _ hx])
    let Ψ : (Fin Q.nV → k) → HH0 Q ([] : Potential Q k) :=
      fun f => hh0ListSum ((List.finRange Q.nV).map fun v => hh0Smul (f v) (hh0Mk (d0Idem Q k v)))
    refine ⟨Φ, Ψ, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      exact Quot.inductionOn a fun x => Quot.inductionOn b fun y =>
        funext fun v => freeMod_coeff_add x y (Deg0Path.nil v)
    · intro r a
      exact Quot.inductionOn a fun x =>
        funext fun v => freeMod_coeff_smul r x (Deg0Path.nil v)
    · intro v w
      change FreeMod.coeff (d0Idem Q k v) (Deg0Path.nil w) = if v = w then 1 else 0
      rw [d0Idem, freeMod_coeff_single]
      by_cases h : v = w
      · subst h; simp
      · have hne : Deg0Path.nil v ≠ Deg0Path.nil w := fun h' => h (by cases h'; rfl)
        simp [h, hne]
    · intro a
      refine Quot.inductionOn a fun x => ?_
      -- Show Ψ (Φ (hh0Mk x)) = hh0Mk x by induction on x
      refine Quot.inductionOn x fun l => ?_
      induction l with
      | nil =>
        have h0 : ∀ vs : List (Fin Q.nV),
            hh0ListSum (vs.map fun v => hh0Smul (0 : k) (hh0Mk (W := ([] : Potential Q k)) (d0Idem Q k v))) = hh0Zero := by
          intro vs
          induction vs with
          | nil => rfl
          | cons v t ih =>
            simp only [List.map_cons, hh0ListSum, ih, hh0_add_zero]
            change hh0Mk (FreeMod.smul (0 : k) (d0Idem Q k v)) = hh0Mk FreeMod.zero
            congr 1; exact freeMod_ext fun p => by simp [freeMod_coeff_smul, freeMod_coeff_zero]
        exact h0 (List.finRange Q.nV)
      | cons cp t ih =>
        change Ψ (Φ (hh0Mk (FreeMod.ofList (cp :: t)))) = hh0Mk (FreeMod.ofList (cp :: t))
        rw [freeMod_ofList_cons]
        have hadd_psi : ∀ f g : Fin Q.nV → k, Ψ (fun v => f v + g v) = hh0Add (Ψ f) (Ψ g) := by
          intro f g
          have aux : ∀ vs : List (Fin Q.nV),
              hh0ListSum (vs.map fun v => hh0Smul (f v + g v) (hh0Mk (W := ([] : Potential Q k)) (d0Idem Q k v))) =
              hh0Add (hh0ListSum (vs.map fun v => hh0Smul (f v) (hh0Mk (d0Idem Q k v))))
                     (hh0ListSum (vs.map fun v => hh0Smul (g v) (hh0Mk (d0Idem Q k v)))) := by
            intro vs
            induction vs with
            | nil => simp [hh0ListSum, hh0_zero_add]
            | cons v t ihv =>
              simp only [List.map_cons, hh0ListSum, ihv]
              have hs : hh0Smul (f v + g v) (hh0Mk (W := ([] : Potential Q k)) (d0Idem Q k v)) =
                  hh0Add (hh0Smul (f v) (hh0Mk (d0Idem Q k v))) (hh0Smul (g v) (hh0Mk (d0Idem Q k v))) := by
                change hh0Mk (FreeMod.smul (f v + g v) _) = hh0Mk (FreeMod.add (FreeMod.smul (f v) _) (FreeMod.smul (g v) _))
                congr 1; exact freeMod_ext fun p => by simp [freeMod_coeff_smul, freeMod_coeff_add, add_mul]
              rw [hs, hh0_add_assoc, hh0_add_assoc]
              congr 1
              rw [← hh0_add_assoc (hh0Smul (g v) _), hh0_add_comm (hh0Smul (g v) _), hh0_add_assoc]
          exact aux (List.finRange Q.nV)
        have hphi_add : Φ (hh0Mk (FreeMod.add (FreeMod.single cp.1 cp.2) (FreeMod.ofList t))) =
            fun v => Φ (hh0Mk (FreeMod.single cp.1 cp.2)) v + Φ (hh0Mk (FreeMod.ofList t)) v :=
          funext fun v => freeMod_coeff_add _ _ _
        have ih' : Ψ (Φ (hh0Mk (FreeMod.ofList t))) = hh0Mk (FreeMod.ofList t) := ih
        rw [hphi_add, hadd_psi, ih']
        change hh0Add (Ψ (Φ (hh0Mk (FreeMod.single cp.1 cp.2)))) (hh0Mk (FreeMod.ofList t)) =
          hh0Add (hh0Mk (FreeMod.single cp.1 cp.2)) (hh0Mk (FreeMod.ofList t))
        congr 1
        by_cases hst : cp.2.src = cp.2.tgt
        · have harr : cp.2.arrows = [] := hacyc cp.2 hst.symm
          have hnil : cp.2 = Deg0Path.nil cp.2.src := deg0Path_ext rfl harr
          rw [hnil]
          have aux : ∀ vs : List (Fin Q.nV), vs.Nodup →
              hh0ListSum (vs.map fun v => hh0Smul (FreeMod.coeff (FreeMod.single cp.1 (Deg0Path.nil cp.2.src)) (Deg0Path.nil v))
                (hh0Mk (W := ([] : Potential Q k)) (d0Idem Q k v))) =
              if cp.2.src ∈ vs then hh0Mk (FreeMod.single cp.1 (Deg0Path.nil cp.2.src)) else hh0Zero := by
            intro vs hnd
            induction vs with
            | nil => rfl
            | cons v t ihv =>
              simp only [List.nodup_cons] at hnd
              simp only [List.map_cons, hh0ListSum, ihv hnd.2]
              by_cases hv : cp.2.src = v
              · subst hv
                simp only [freeMod_coeff_single, ↓reduceIte, List.mem_cons, true_or, hnd.1, hh0_add_zero]
                change hh0Mk (FreeMod.smul cp.1 (d0Idem Q k cp.2.src)) = _
                congr 1; rw [d0Idem, ← freeMod_single_eq_smul]
              · have hne : Deg0Path.nil cp.2.src ≠ Deg0Path.nil v := fun h => hv (by cases h; rfl)
                have h0 : hh0Smul (0 : k) (hh0Mk (W := ([] : Potential Q k)) (d0Idem Q k v)) = hh0Zero := by
                  change hh0Mk (FreeMod.smul (0 : k) (d0Idem Q k v)) = hh0Mk FreeMod.zero
                  congr 1; exact freeMod_ext fun p => by simp [freeMod_coeff_smul, freeMod_coeff_zero]
                simp only [freeMod_coeff_single, hne, ↓reduceIte, h0, hh0_zero_add, List.mem_cons, hv, false_or]
          exact (aux (List.finRange Q.nV) (List.nodup_finRange Q.nV)).trans (by simp [List.mem_finRange])
        · -- cp.2.src ≠ cp.2.tgt: both sides are hh0Zero!
          have hrhs : hh0Mk (W := ([] : Potential Q k)) (FreeMod.single cp.1 cp.2) = hh0Zero := by
            rw [freeMod_single_eq_smul]
            have h1 : hh0Mk (W := ([] : Potential Q k)) (FreeMod.single (1 : k) cp.2) = hh0Zero := by
              have hm1 : d0Mul (d0Idem Q k cp.2.src) (FreeMod.single (1 : k) cp.2) = FreeMod.single (1 : k) cp.2 :=
                freeMod_ext fun r => by
                  change listCoeff (listFlatMap (fun q => [(1, cp.2)].filterMap (fun y => (Deg0Path.mul q y.2).map (fun s => (y.1, s)))) [(1, Deg0Path.nil cp.2.src)]) r =
                    FreeMod.coeff (FreeMod.single (1 : k) cp.2) r
                  simp [listFlatMap, Deg0Path.mul, Deg0Path.nil, Deg0Path.tgt, deg0ArrowsTgt,
                    freeMod_coeff_single, listCoeff]
              have hm2 : d0Mul (FreeMod.single (1 : k) cp.2) (d0Idem Q k cp.2.src) = FreeMod.zero :=
                freeMod_ext fun r => by
                  change listCoeff (listFlatMap (fun q => [(1, Deg0Path.nil cp.2.src)].filterMap (fun y => (Deg0Path.mul q y.2).map (fun s => (y.1, s)))) [(1, cp.2)]) r = 0
                  simp [listFlatMap, Deg0Path.mul, Deg0Path.nil, Ne.symm hst, listCoeff]
              rw [← hm1]
              exact (Quot.sound (HH0Rel.comm _ _)).trans (by rw [hm2]; rfl)
            change hh0Smul cp.1 (hh0Mk (FreeMod.single (1 : k) cp.2)) = hh0Zero
            rw [h1]
            change hh0Mk (FreeMod.smul cp.1 FreeMod.zero) = hh0Mk FreeMod.zero
            rw [freeMod_smul_zero]
          rw [hrhs]
          have h0 : ∀ vs : List (Fin Q.nV),
              hh0ListSum (vs.map fun v => hh0Smul (0 : k) (hh0Mk (W := ([] : Potential Q k)) (d0Idem Q k v))) = hh0Zero := by
            intro vs
            induction vs with
            | nil => rfl
            | cons v t ihv =>
              have hs0 : hh0Smul (0 : k) (hh0Mk (W := ([] : Potential Q k)) (d0Idem Q k v)) = hh0Zero := by
                change hh0Mk (FreeMod.smul (0 : k) (d0Idem Q k v)) = hh0Mk FreeMod.zero
                congr 1; exact freeMod_ext fun p => by simp [freeMod_coeff_smul, freeMod_coeff_zero]
              simp only [List.map_cons, hh0ListSum, hs0, ihv, hh0_add_zero]
          exact h0 (List.finRange Q.nV)
    · intro f
      funext w
      have hphi_sum : ∀ l : List (HH0 Q ([] : Potential Q k)),
          Φ (hh0ListSum l) w = (l.map fun a => Φ a w).sum := by
        intro l
        induction l with
        | nil => rfl
        | cons a t ih =>
          simp only [hh0ListSum, List.map_cons, List.sum_cons, ← ih]
          exact Quot.inductionOn a fun x => Quot.inductionOn (hh0ListSum t) fun y =>
            freeMod_coeff_add x y (Deg0Path.nil w)
      rw [hphi_sum, List.map_map]
      have aux : ∀ vs : List (Fin Q.nV), vs.Nodup →
          (vs.map fun v => Φ (hh0Smul (f v) (hh0Mk (d0Idem Q k v))) w).sum =
          if w ∈ vs then f w else 0 := by
        intro vs hnd
        induction vs with
        | nil => simp
        | cons v t ih =>
          simp only [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons, ih hnd.2]
          have h1 : Φ (hh0Smul (f v) (hh0Mk (d0Idem Q k v))) w = if v = w then f v else 0 := by
            change FreeMod.coeff (FreeMod.smul (f v) (d0Idem Q k v)) (Deg0Path.nil w) = _
            rw [freeMod_coeff_smul, d0Idem, freeMod_coeff_single]
            by_cases h : v = w
            · subst h; simp
            · have hne : Deg0Path.nil v ≠ Deg0Path.nil w := fun h' => h (by cases h'; rfl)
              simp [h, hne]
          rw [h1]
          by_cases h : v = w
          · subst h; simp [hnd.1]
          · simp [h, Ne.symm h]
      dsimp only [Function.comp_def]
      rw [aux (List.finRange Q.nV) (List.nodup_finRange Q.nV)]
      simp [List.mem_finRange]

/-! ### Section 5: Part 3 — Chern character and vertex formulas -/

private lemma part3 (Q : Quiver) (k : Type) [CommRing k] (W : Potential Q k) :
    (∀ P₁ P₂ : ProjRep Q k, ProjIso P₁ P₂ → chernProj W P₁ = chernProj W P₂) ∧
    (∀ P₁ P₂ : ProjRep Q k,
      chernProj W (P₁.directSum P₂) = hh0Add (chernProj W P₁) (chernProj W P₂)) ∧
    (∀ C₁ C₂ : PerfComplex Q k,
      chernPerf W (C₁ ++ C₂) = hh0Add (chernPerf W C₁) (chernPerf W C₂)) ∧
    (∀ C : PerfComplex Q k,
      chernPerf W C.shift = hh0Neg (chernPerf W C)) ∧
    (∀ v : Fin Q.nV,
      chernProj W (vertexProj Q k v) = hh0Mk (d0Idem Q k v)) ∧
    (∀ v : Fin Q.nV,
      chernPerf W (vertexSimpleRes Q k v) =
        hh0Sub
          (hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
            if Q.tgt a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.src a))) else none))
          (hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
            if Q.src a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.tgt a))) else none))) ∧
    (∀ v : Fin Q.nV,
      (∀ u : Fin Q.nV,
        ((List.finRange Q.nA).filter fun a => Q.src a == u && Q.tgt a == v).length =
        ((List.finRange Q.nA).filter fun a => Q.src a == v && Q.tgt a == u).length) →
      chernPerf W (vertexSimpleRes Q k v) = hh0Zero) := by
  have hchernPerf_append : ∀ C₁ C₂ : PerfComplex Q k,
      chernPerf W (C₁ ++ C₂) = hh0Add (chernPerf W C₁) (chernPerf W C₂) := by
    intro C₁ C₂
    induction C₁ with
    | nil => simp [chernPerf, hh0_zero_add]
    | cons p t ih =>
      rcases p with ⟨n, P⟩
      simp [chernPerf, ih, hh0_add_assoc]
  have hchernProj_vertex : ∀ v : Fin Q.nV,
      chernProj W (vertexProj Q k v) = hh0Mk (d0Idem Q k v) := by
    intro v
    simp only [chernProj, vertexProj, List.finRange_succ, List.finRange_zero, List.map_cons,
      List.map_nil, FreeMod.listSum, freeMod_add_zero]
  have hchernPerf_simple : ∀ v : Fin Q.nV,
      chernPerf W (vertexSimpleRes Q k v) =
        hh0Sub
          (hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
            if Q.tgt a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.src a))) else none))
          (hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
            if Q.src a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.tgt a))) else none)) := by
    intro v
    unfold vertexSimpleRes
    rw [hchernPerf_append, hchernPerf_append, hchernPerf_append]
    have h0 : chernPerf W [(0, vertexProj Q k v)] = hh0Mk (d0Idem Q k v) := by
      simp [chernPerf, kSign, hchernProj_vertex, hh0_one_smul, hh0_add_zero]
    have h3 : chernPerf W [(3, vertexProj Q k v)] = hh0Neg (hh0Mk (d0Idem Q k v)) := by
      simp [chernPerf, kSign, hchernProj_vertex, hh0_neg_one_smul, hh0_add_zero]
    have h1 : chernPerf W ((List.finRange Q.nA).filterMap fun a =>
          if Q.src a = v then some (1, vertexProj Q k (Q.tgt a)) else none) =
        hh0Neg (hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
          if Q.src a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.tgt a))) else none)) := by
      induction (List.finRange Q.nA) with
      | nil => simp [chernPerf, hh0ListSum, hh0_neg_zero]
      | cons a t ih =>
        simp only [List.filterMap_cons]
        by_cases h : Q.src a = v
        · simp only [h, ↓reduceIte, chernPerf, hh0ListSum, kSign, show (1 : ℕ) % 2 ≠ 0 by decide,
            hchernProj_vertex, hh0_neg_one_smul, hh0_neg_add, ih]
        · simp only [h, ↓reduceIte, ih]
    have h2 : chernPerf W ((List.finRange Q.nA).filterMap fun a =>
          if Q.tgt a = v then some (2, vertexProj Q k (Q.src a)) else none) =
        hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
          if Q.tgt a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.src a))) else none) := by
      induction (List.finRange Q.nA) with
      | nil => rfl
      | cons a t ih =>
        simp only [List.filterMap_cons]
        by_cases h : Q.tgt a = v
        · simp only [h, ↓reduceIte, chernPerf, hh0ListSum, kSign, hchernProj_vertex,
            hh0_one_smul, ih]
        · simp only [h, ↓reduceIte, ih]
    rw [h0, h1, h2, h3, hh0Sub]
    let e := hh0Mk (W := W) (d0Idem Q k v)
    let S_in := hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
      if Q.tgt a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.src a))) else none)
    let S_out := hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
      if Q.src a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.tgt a))) else none)
    change hh0Add (hh0Add (hh0Add e (hh0Neg S_out)) S_in) (hh0Neg e) = hh0Add S_in (hh0Neg S_out)
    calc hh0Add (hh0Add (hh0Add e (hh0Neg S_out)) S_in) (hh0Neg e)
        = hh0Add (hh0Add e (hh0Neg e)) (hh0Add S_in (hh0Neg S_out)) := by
          rw [hh0_add_comm (hh0Add e (hh0Neg S_out)) S_in, hh0_add_assoc S_in,
              hh0_add_assoc, hh0_add_comm (hh0Neg S_out) (hh0Neg e), ← hh0_add_assoc e,
              hh0_add_comm S_in, hh0_add_assoc, hh0_add_comm (hh0Neg S_out) S_in]
      _ = hh0Add hh0Zero (hh0Add S_in (hh0Neg S_out)) := by rw [hh0_add_neg_self]
      _ = hh0Add S_in (hh0Neg S_out) := hh0_zero_add _
  refine ⟨?_, ?_, hchernPerf_append, ?_, hchernProj_vertex, hchernPerf_simple, ?_⟩
  · -- ProjIso invariance
    intro P₁ P₂ ⟨U, V, hUV, hVU⟩
    simp only [chernProj, ← hUV, ← hVU, matMul, hh0Mk_listSum, List.map_map]
    have hswap : ∀ {r s : ℕ} (f : Fin r → Fin s → HH0 Q W),
        hh0ListSum ((List.finRange r).map fun i => hh0ListSum ((List.finRange s).map fun j => f i j)) =
        hh0ListSum ((List.finRange s).map fun j => hh0ListSum ((List.finRange r).map fun i => f i j)) := by
      intro r s f
      induction (List.finRange r) with
      | nil =>
        symm
        induction (List.finRange s) with
        | nil => rfl
        | cons j t ih => simp only [List.map_cons, List.map_nil, hh0ListSum, hh0_zero_add]; exact ih
      | cons i t ih =>
        simp only [List.map_cons, hh0ListSum, ih]
        have hadd : ∀ (l : List (Fin s)) (g₁ g₂ : Fin s → HH0 Q W),
            hh0Add (hh0ListSum (l.map g₁)) (hh0ListSum (l.map g₂)) =
            hh0ListSum (l.map fun j => hh0Add (g₁ j) (g₂ j)) := by
          intro l g₁ g₂
          induction l with
          | nil => simp [hh0ListSum, hh0_zero_add]
          | cons j js ihj =>
            simp only [List.map_cons, hh0ListSum, ← ihj]
            rw [hh0_add_assoc, hh0_add_assoc]
            congr 1
            rw [← hh0_add_assoc (hh0ListSum _), hh0_add_comm (hh0ListSum _), hh0_add_assoc]
        exact hadd (List.finRange s) _ _
    have h1 : hh0ListSum ((List.finRange P₁.r).map
          (hh0Mk ∘ fun i => FreeMod.listSum ((List.finRange P₂.r).map fun j => d0Mul (U i j) (V j i)))) =
        hh0ListSum ((List.finRange P₁.r).map fun i =>
          hh0ListSum ((List.finRange P₂.r).map fun j => hh0Mk (W := W) (d0Mul (U i j) (V j i)))) := by
      congr 1; refine List.map_congr_left fun i _ => ?_
      simp [Function.comp_def, hh0Mk_listSum, List.map_map]
    have h2 : hh0ListSum ((List.finRange P₂.r).map
          (hh0Mk ∘ fun j => FreeMod.listSum ((List.finRange P₁.r).map fun i => d0Mul (V j i) (U i j)))) =
        hh0ListSum ((List.finRange P₂.r).map fun j =>
          hh0ListSum ((List.finRange P₁.r).map fun i => hh0Mk (W := W) (d0Mul (V j i) (U i j)))) := by
      congr 1; refine List.map_congr_left fun j _ => ?_
      simp [Function.comp_def, hh0Mk_listSum, List.map_map]
    rw [h1, h2, hswap]
    congr 1; refine List.map_congr_left fun j _ => ?_
    congr 1; refine List.map_congr_left fun i _ => ?_
    exact Quot.sound (HH0Rel.comm _ _)
  · -- directSum additivity
    intro P₁ P₂
    have hfin_split : List.finRange (P₁.r + P₂.r) =
        (List.finRange P₁.r).map (fun m => ⟨m.val, Nat.lt_add_right P₂.r m.isLt⟩) ++
        (List.finRange P₂.r).map (fun m => ⟨P₁.r + m.val, Nat.add_lt_add_left m.isLt P₁.r⟩) := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        simp only [List.getElem_finRange]
        by_cases hidx : idx < P₁.r
        · rw [List.getElem_append_left (by simp [hidx])]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
          ext; dsimp; omega
    simp only [chernProj, ProjRep.directSum, hfin_split, List.map_append, freeMod_listSum_append,
      List.map_map]
    change hh0Add (hh0Mk _) (hh0Mk _) = hh0Add (hh0Mk _) (hh0Mk _)
    congr 1
    · congr 1; congr 1; refine List.map_congr_left fun m _ => by simp [m.isLt]
    · congr 1; congr 1; refine List.map_congr_left fun m _ => by
        have hge : ¬ (P₁.r + m.val < P₁.r) := by omega
        simp [hge]
  · -- shift sign reversal
    intro C
    induction C with
    | nil => simp [PerfComplex.shift, chernPerf, hh0_neg_zero]
    | cons p t ih =>
      rcases p with ⟨n, P⟩
      simp only [PerfComplex.shift, List.map_cons, chernPerf, kSign_succ, hh0_smul_neg, hh0_neg_add]
      exact congrArg (hh0Add _) ih
  · -- Symmetric quiver at v → ch(S_v) = 0
    intro v hsym
    rw [hchernPerf_simple v, hh0Sub]
    -- Group both sums by u : Fin Q.nV
    have hgroup : ∀ (f : Fin Q.nA → Fin Q.nV) (p : Fin Q.nA → Bool),
        hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
          if p a = true then some (hh0Mk (W := W) (d0Idem Q k (f a))) else none) =
        hh0ListSum ((List.finRange Q.nV).map fun u =>
          hh0ListSum (((List.finRange Q.nA).filter fun a => f a == u && p a).map fun _ =>
            hh0Mk (W := W) (d0Idem Q k u))) := by
      intro f p
      induction (List.finRange Q.nA) with
      | nil =>
        symm
        induction (List.finRange Q.nV) with
        | nil => rfl
        | cons u t ih => simp only [List.map_cons, List.filter_nil, List.map_nil, hh0ListSum, hh0_zero_add]; exact ih
      | cons a t ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        by_cases hp : p a = true
        · simp only [hp, ↓reduceIte, Bool.and_true, hh0ListSum, ih]
          have hadd_u : ∀ (vs : List (Fin Q.nV)), vs.Nodup → f a ∈ vs →
              hh0ListSum (vs.map fun u =>
                hh0ListSum ((if (f a == u) = true then a :: (t.filter fun x => f x == u && p x)
                             else t.filter fun x => f x == u && p x).map fun _ =>
                  hh0Mk (W := W) (d0Idem Q k u))) =
              hh0Add (hh0Mk (W := W) (d0Idem Q k (f a)))
                (hh0ListSum (vs.map fun u =>
                  hh0ListSum ((t.filter fun x => f x == u && p x).map fun _ =>
                    hh0Mk (W := W) (d0Idem Q k u)))) := by
            intro vs hnd hmem
            induction vs with
            | nil => cases hmem
            | cons u us ihu =>
              simp only [List.nodup_cons] at hnd
              simp only [List.map_cons, hh0ListSum]
              by_cases hu : f a = u
              · subst hu
                simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, hh0ListSum, hh0_add_assoc]
                congr 2
                congr 1; refine List.map_congr_left fun w hw => ?_
                have hne : (f a == w) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ hw))
                simp [hne]
              · have hne : (f a == u) = false := beq_false_of_ne hu
                simp only [hne, Bool.false_eq_true, ↓reduceIte]
                rw [ihu hnd.2 ((List.mem_cons.mp hmem).resolve_left hu)]
                rw [← hh0_add_assoc, hh0_add_comm _ (hh0Mk _), hh0_add_assoc]
          exact (hadd_u (List.finRange Q.nV) (List.nodup_finRange Q.nV) (List.mem_finRange _)).symm
        · have hpf : p a = false := by cases h : p a <;> simp_all
          simp only [hpf, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
          exact ih
    have h1 := hgroup Q.src (fun a => Q.tgt a == v)
    have h2 := hgroup Q.tgt (fun a => Q.src a == v)
    have h1' : hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
          if Q.tgt a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.src a))) else none) =
        hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
          if (Q.tgt a == v) = true then some (hh0Mk (W := W) (d0Idem Q k (Q.src a))) else none) := by
      congr 1; refine List.filterMap_congr fun a _ => by simp
    have h2' : hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
          if Q.src a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.tgt a))) else none) =
        hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
          if (Q.src a == v) = true then some (hh0Mk (W := W) (d0Idem Q k (Q.tgt a))) else none) := by
      congr 1; refine List.filterMap_congr fun a _ => by simp
    have heq_sums :
        hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
          if Q.tgt a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.src a))) else none) =
        hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
          if Q.src a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.tgt a))) else none) := by
      rw [h1', h2', h1, h2]
      congr 1; refine List.map_congr_left fun u _ => ?_
      have hlen_sum : ∀ {α : Type} (l₁ l₂ : List α) (c : HH0 Q W),
          l₁.length = l₂.length →
          hh0ListSum (l₁.map fun _ => c) = hh0ListSum (l₂.map fun _ => c) := by
        intro α l₁ l₂ c hlen
        induction l₁ generalizing l₂ with
        | nil => cases l₂ with | nil => rfl | cons _ _ => simp at hlen
        | cons _ t₁ ih =>
          cases l₂ with
          | nil => simp at hlen
          | cons _ t₂ =>
            simp only [List.map_cons, hh0ListSum]
            rw [ih t₂ (Nat.succ.inj hlen)]
      apply hlen_sum
      have hcomm : ((List.finRange Q.nA).filter fun a => Q.tgt a == u && Q.src a == v) =
          ((List.finRange Q.nA).filter fun a => Q.src a == v && Q.tgt a == u) := by
        congr 1; funext a; exact Bool.and_comm _ _
      rw [hcomm]; exact hsym u
    rw [heq_sums, hh0_add_neg_self]

/-! ### Section 6: Part 4 — Concrete witnesses over `ℤ` (`A₂` and 3-loop `ℂ³`) -/

private lemma part4a :
    let v0A2 : Fin quiverA2.nV := ⟨0, by decide⟩
    let v1A2 : Fin quiverA2.nV := ⟨1, by decide⟩
    let W0 : Potential quiverA2 ℤ := []
    hh0Mk (W := W0) (d0Idem quiverA2 ℤ v0A2) ≠ hh0Zero ∧
    hh0Mk (W := W0) (d0Idem quiverA2 ℤ v1A2) ≠ hh0Zero ∧
    hh0Mk (W := W0) (d0Idem quiverA2 ℤ v0A2) ≠ hh0Mk (W := W0) (d0Idem quiverA2 ℤ v1A2) ∧
    chernPerf W0 (vertexSimpleRes quiverA2 ℤ v0A2) =
      hh0Neg (hh0Mk (W := W0) (d0Idem quiverA2 ℤ v1A2)) ∧
    chernPerf W0 (vertexSimpleRes quiverA2 ℤ v0A2) ≠ hh0Zero ∧
    chernPerf W0 (vertexSimpleRes quiverA2 ℤ v1A2) =
      hh0Mk (W := W0) (d0Idem quiverA2 ℤ v0A2) ∧
    chernPerf W0 (vertexSimpleRes quiverA2 ℤ v1A2) ≠ hh0Zero := by
  dsimp only
  have hacyc : IsAcyclic quiverA2 := by
    intro p hcl
    cases p with
    | mk u as hv =>
      cases as with
      | nil => rfl
      | cons a rest =>
        simp only [validDeg0Arrows, Bool.and_eq_true, beq_iff_eq] at hv
        cases rest with
        | nil =>
          simp only [Deg0Path.tgt, deg0ArrowsTgt] at hcl
          have h0 : quiverA2.src a = ⟨0, by decide⟩ := rfl
          have h1 : quiverA2.tgt a = ⟨1, by decide⟩ := rfl
          rw [h0] at hv; rw [h1, ← hv.1] at hcl
          cases hcl
        | cons b _ =>
          simp only [validDeg0Arrows, Bool.and_eq_true, beq_iff_eq] at hv
          have h0 : quiverA2.src b = ⟨0, by decide⟩ := rfl
          have h1 : quiverA2.tgt a = ⟨1, by decide⟩ := rfl
          rw [h0, h1] at hv
          cases hv.2.1
  rcases (part2 quiverA2 ℤ []).2.2.2 hacyc rfl with ⟨Φ, Ψ, hΦadd, hΦsmul, hΦidem, _, _⟩
  have hΦ0 : ∀ w, Φ hh0Zero w = 0 := by
    intro w
    have h := congrFun (hΦsmul 0 hh0Zero) w
    have hs : hh0Smul (0 : ℤ) (hh0Zero : HH0 quiverA2 ([] : Potential quiverA2 ℤ)) = hh0Zero := by
      change hh0Mk (FreeMod.smul (0 : ℤ) FreeMod.zero) = hh0Mk FreeMod.zero
      rw [freeMod_smul_zero]
    rw [hs, zero_mul] at h; exact h
  have hv0_ne : hh0Mk (W := ([] : Potential quiverA2 ℤ)) (d0Idem quiverA2 ℤ ⟨0, by decide⟩) ≠ hh0Zero := by
    intro h
    have h1 := congrFun (congrArg Φ h) ⟨0, by decide⟩
    rw [hΦidem, hΦ0] at h1; simp at h1
  have hv1_ne : hh0Mk (W := ([] : Potential quiverA2 ℤ)) (d0Idem quiverA2 ℤ ⟨1, by decide⟩) ≠ hh0Zero := by
    intro h
    have h1 := congrFun (congrArg Φ h) ⟨1, by decide⟩
    rw [hΦidem, hΦ0] at h1; simp at h1
  have hv01_ne : hh0Mk (W := ([] : Potential quiverA2 ℤ)) (d0Idem quiverA2 ℤ ⟨0, by decide⟩) ≠
      hh0Mk (W := ([] : Potential quiverA2 ℤ)) (d0Idem quiverA2 ℤ ⟨1, by decide⟩) := by
    intro h
    have h1 := congrFun (congrArg Φ h) ⟨0, by decide⟩
    rw [hΦidem, hΦidem] at h1; simp at h1
  have hS0 : chernPerf ([] : Potential quiverA2 ℤ) (vertexSimpleRes quiverA2 ℤ ⟨0, by decide⟩) =
      hh0Neg (hh0Mk (W := ([] : Potential quiverA2 ℤ)) (d0Idem quiverA2 ℤ ⟨1, by decide⟩)) := by
    rw [(part3 quiverA2 ℤ []).2.2.2.2.2.1 ⟨0, by decide⟩]
    simp [quiverA2, List.finRange_succ, List.finRange_zero, hh0ListSum, hh0Sub,
      hh0_zero_add, hh0_add_zero]
  have hS1 : chernPerf ([] : Potential quiverA2 ℤ) (vertexSimpleRes quiverA2 ℤ ⟨1, by decide⟩) =
      hh0Mk (W := ([] : Potential quiverA2 ℤ)) (d0Idem quiverA2 ℤ ⟨0, by decide⟩) := by
    rw [(part3 quiverA2 ℤ []).2.2.2.2.2.1 ⟨1, by decide⟩]
    simp [quiverA2, List.finRange_succ, List.finRange_zero, hh0ListSum, hh0Sub,
      hh0_neg_zero, hh0_add_zero]
  have hS0_ne : chernPerf ([] : Potential quiverA2 ℤ) (vertexSimpleRes quiverA2 ℤ ⟨0, by decide⟩) ≠ hh0Zero := by
    rw [hS0]
    intro h
    have hneg : hh0Neg (hh0Neg (hh0Mk (W := ([] : Potential quiverA2 ℤ)) (d0Idem quiverA2 ℤ ⟨1, by decide⟩))) =
        hh0Mk (d0Idem quiverA2 ℤ ⟨1, by decide⟩) := by
      rw [← hh0_neg_one_smul, ← hh0_neg_one_smul]
      change hh0Mk (FreeMod.smul (-1 : ℤ) (FreeMod.smul (-1 : ℤ) _)) = _
      rw [freeMod_smul_smul]; simp [freeMod_one_smul]
    apply hv1_ne
    rw [← hneg, h, hh0_neg_zero]
  exact ⟨hv0_ne, hv1_ne, hv01_ne, hS0, hS0_ne, hS1, hS1 ▸ hv0_ne⟩

private lemma part4b :
    let v0 : Fin quiverThreeLoop.nV := ⟨0, by decide⟩
    let ax : Fin quiverThreeLoop.nA := ⟨0, by decide⟩
    let ay : Fin quiverThreeLoop.nA := ⟨1, by decide⟩
    let az : Fin quiverThreeLoop.nA := ⟨2, by decide⟩
    let p (a : Fin quiverThreeLoop.nA) : GinzburgAlg quiverThreeLoop ℤ :=
      FreeMod.single 1 (ExtPath.ofArrow (.orig a))
    let ps (a : Fin quiverThreeLoop.nA) : GinzburgAlg quiverThreeLoop ℤ :=
      FreeMod.single 1 (ExtPath.ofArrow (.rev a))
    gDiff potentialC3 (ps ax) = FreeMod.sub (gMul (p ay) (p az)) (gMul (p az) (p ay)) ∧
    gDiff potentialC3 (ps ay) = FreeMod.sub (gMul (p az) (p ax)) (gMul (p ax) (p az)) ∧
    gDiff potentialC3 (ps az) = FreeMod.sub (gMul (p ax) (p ay)) (gMul (p ay) (p ax)) ∧
    chernProj potentialC3 (vertexProj quiverThreeLoop ℤ v0) =
      hh0Mk (W := potentialC3) (d0Idem quiverThreeLoop ℤ v0) ∧
    chernPerf potentialC3 (vertexSimpleRes quiverThreeLoop ℤ v0) = hh0Zero := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact freeMod_ext fun q => rfl
  · exact freeMod_ext fun q => rfl
  · exact freeMod_ext fun q => rfl
  · exact (part3 quiverThreeLoop ℤ potentialC3).2.2.2.2.1 ⟨0, by decide⟩
  · apply (part3 quiverThreeLoop ℤ potentialC3).2.2.2.2.2.2 ⟨0, by decide⟩
    intro u
    have hu : u = ⟨0, by decide⟩ := by
      cases u with | mk val hlt => change val < 1 at hlt; congr; omega
    subst hu; rfl

end OMA.P_mo_299032

theorem OMA.solution : type_of% @OMA.S_mo_299032.main :=
  ⟨OMA.P_mo_299032.part1, OMA.P_mo_299032.part2, OMA.P_mo_299032.part3,
   OMA.P_mo_299032.part4a, OMA.P_mo_299032.part4b⟩

