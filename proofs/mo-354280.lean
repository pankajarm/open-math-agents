import OMAStatements.S_mo_354280
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_354280

theorem iter_zero {α : Type} (op : α → Option α) (x : α) : iterOp op 0 x = some x := rfl

theorem iter_succ {α : Type} (op : α → Option α) (k : ℕ) (x : α) :
    iterOp op (k + 1) x = (op x).bind (iterOp op k) := by
  simp only [iterOp]
  cases op x <;> rfl

theorem iter_succ' {α : Type} (op : α → Option α) (k : ℕ) (x : α) :
    iterOp op (k + 1) x = (iterOp op k x).bind op := by
  induction k generalizing x with
  | zero => rw [iter_succ]; cases h : op x <;> simp [h, iter_zero]
  | succ k ih =>
    rw [iter_succ, iter_succ op k x]
    cases op x with
    | none => rfl
    | some y => simp only [Option.bind_some]; exact ih y

theorem bind_iter_zero {α : Type} (op : α → Option α) (o : Option α) :
    o.bind (iterOp op 0) = o := by cases o <;> rfl

theorem iter_transfer {α β : Type} (op : α → Option α) (op' : β → Option β) (φ : α → β)
    (h : ∀ b, op' (φ b) = (op b).map φ) :
    ∀ k b, iterOp op' k (φ b) = (iterOp op k b).map φ := by
  intro k
  induction k with
  | zero => intro b; rfl
  | succ k ih =>
    intro b
    rw [iter_succ, iter_succ, h]
    cases op b with
    | none => rfl
    | some y => simp only [Option.map_some, Option.bind_some]; exact ih y

theorem iter_isSome_le {α : Type} (op : α → Option α) (x : α) :
    ∀ m k, k ≤ m → (iterOp op m x).isSome = true → (iterOp op k x).isSome = true := by
  intro m
  induction m with
  | zero => intro k hk h; rw [Nat.le_zero.mp hk]; exact h
  | succ m ih =>
    intro k hk h
    rcases Nat.lt_or_ge k (m + 1) with h1 | h1
    · apply ih k (by omega)
      rw [iter_succ'] at h
      cases hc : iterOp op m x with
      | none => rw [hc] at h; simp at h
      | some y => rfl
    · rw [show k = m + 1 by omega]; exact h

/-! ## Part 1 -/

theorem quad_eq (v : Fin 2 → Int) : rank2QuadForm affineSl2Datum v = 2 * (v 0 - v 1) ^ 2 := by
  simp [rank2QuadForm, affineSl2Datum, affineSl2Cartan]
  ring

theorem part1 (J : Fin 2 → Bool) :
    IsFiniteTypeSubset affineSl2Datum J ↔ ¬ (J 0 = true ∧ J 1 = true) := by
  constructor
  · intro h ⟨h0, h1⟩
    have := h (fun _ => 1) (by
      intro i hi
      fin_cases i
      · simp [h0] at hi
      · simp [h1] at hi) ⟨0, by simp⟩
    rw [quad_eq] at this
    simp at this
  · intro h v hv hne
    rw [quad_eq]
    obtain ⟨i, hi⟩ := hne
    by_cases h0 : J 0 = true
    · have h1 : J 1 = false := by
        cases hJ : J 1
        · rfl
        · exact absurd ⟨h0, hJ⟩ h
      have hv1 := hv 1 h1
      have : v 0 ≠ 0 := by
        fin_cases i
        · exact hi
        · exact absurd hv1 hi
      rw [hv1]
      have : 0 < (v 0) ^ 2 := by positivity
      nlinarith
    · have h0' : J 0 = false := by simpa using h0
      have hv0 := hv 0 h0'
      have : v 1 ≠ 0 := by
        fin_cases i
        · exact absurd hv0 hi
        · exact hi
      rw [hv0]
      have : 0 < (v 1) ^ 2 := by positivity
      nlinarith

/-! ## Part 2 -/

theorem sl2E_eq {C : Type} {len : C → Nat} (x : (c : C) × Fin (len c + 1)) :
    sl2DirectSumE x = if h : x.2.val = 0 then none
      else some ⟨x.1, ⟨x.2.val - 1, by omega⟩⟩ := by
  rcases x with ⟨c, ⟨k, hk⟩⟩
  cases k with
  | zero => rfl
  | succ m => simp [sl2DirectSumE]

theorem sl2F_eq {C : Type} {len : C → Nat} (x : (c : C) × Fin (len c + 1)) :
    sl2DirectSumF x = if h : x.2.val + 1 < len x.1 + 1 then some ⟨x.1, ⟨x.2.val + 1, h⟩⟩
      else none := by
  rcases x with ⟨c, ⟨k, hk⟩⟩
  rfl

theorem sl2E_iter {C : Type} {len : C → Nat} (c : C) :
    ∀ m k (hk : k < len c + 1),
      (iterOp (sl2DirectSumE (C := C) (len := len)) m ⟨c, ⟨k, hk⟩⟩).isSome = decide (m ≤ k) := by
  intro m
  induction m with
  | zero => intro k hk; simp [iter_zero]
  | succ m ih =>
    intro k hk
    rw [iter_succ, sl2E_eq]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_one_ne_zero, ↓reduceDIte, Option.bind_some, Nat.add_sub_cancel]
      rw [ih k (by omega)]
      simp

theorem sl2F_iter {C : Type} {len : C → Nat} (c : C) :
    ∀ m k (hk : k < len c + 1),
      (iterOp (sl2DirectSumF (C := C) (len := len)) m ⟨c, ⟨k, hk⟩⟩).isSome =
        decide (k + m ≤ len c) := by
  intro m
  induction m with
  | zero => intro k hk; simp [iter_zero]; omega
  | succ m ih =>
    intro k hk
    rw [iter_succ, sl2F_eq]
    by_cases h : k + 1 < len c + 1
    · simp only [h, ↓reduceDIte, Option.bind_some]
      rw [ih (k + 1) h]
      simp only [decide_eq_decide]
      omega
    · simp only [h, ↓reduceDIte, Option.bind_none, Option.isSome_none]
      simp only [Bool.false_eq, decide_eq_false_iff_not]
      omega

theorem isSome_map {α β : Type} (f : α → β) (o : Option α) :
    (o.map f).isSome = o.isSome := by cases o <;> rfl

theorem integrable_to_semi {n : Nat} {D : SymmetrisableCartanDatum n}
    (B : AbstractCrystal D) (i : Fin n) (h : IsIntegrableSl2At B i) (b : B.Carrier) :
    0 ≤ B.eps i b ∧
    0 ≤ B.phi i b ∧
    (iterOp (B.e i) (B.eps i b).toNat b).isSome = true ∧
    iterOp (B.e i) ((B.eps i b).toNat + 1) b = none ∧
    (iterOp (B.f i) (B.phi i b).toNat b).isSome = true ∧
    iterOp (B.f i) ((B.phi i b).toNat + 1) b = none := by
  obtain ⟨C, len, toComp, fromComp, h1, h2, hE, hF, heps, hphi⟩ := h
  have tE := iter_transfer (B.e i) sl2DirectSumE toComp hE
  have tF := iter_transfer (B.f i) sl2DirectSumF toComp hF
  rcases hx : toComp b with ⟨c, ⟨k, hk⟩⟩
  have he : B.eps i b = (k : ℤ) := by rw [heps, hx]; rfl
  have hp : B.phi i b = ((len c - k : ℕ) : ℤ) := by rw [hphi, hx]; rfl
  have isE : ∀ m, (iterOp (B.e i) m b).isSome = decide (m ≤ k) := by
    intro m
    rw [← isSome_map toComp, ← tE, hx, sl2E_iter]
  have isF : ∀ m, (iterOp (B.f i) m b).isSome = decide (k + m ≤ len c) := by
    intro m
    rw [← isSome_map toComp, ← tF, hx, sl2F_iter]
  rw [he, hp]
  simp only [Int.toNat_natCast]
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [isE]; simp
  · rw [← Option.not_isSome_iff_eq_none, isE]; simp
  · rw [isF]; simp; omega
  · rw [← Option.not_isSome_iff_eq_none, isF]; simp; omega

section semi

variable {n : Nat} {D : SymmetrisableCartanDatum n} (B : AbstractCrystal D) (i : Fin n)

/-- seminormal at a single color -/
def SemiAt : Prop :=
  ∀ b, 0 ≤ B.eps i b ∧
    0 ≤ B.phi i b ∧
    (iterOp (B.e i) (B.eps i b).toNat b).isSome = true ∧
    iterOp (B.e i) ((B.eps i b).toNat + 1) b = none ∧
    (iterOp (B.f i) (B.phi i b).toNat b).isSome = true ∧
    iterOp (B.f i) ((B.phi i b).toNat + 1) b = none

theorem e_iter_props : ∀ k b c, iterOp (B.e i) k b = some c →
    iterOp (B.f i) k c = some b ∧ B.eps i c = B.eps i b - k ∧ B.phi i c = B.phi i b + k := by
  intro k
  induction k with
  | zero => intro b c h; simp [iter_zero] at h; subst h; simp [iter_zero]
  | succ k ih =>
    intro b c h
    rw [iter_succ'] at h
    cases hc : iterOp (B.e i) k b with
    | none => rw [hc] at h; simp at h
    | some y =>
      rw [hc] at h
      simp only [Option.bind_some] at h
      obtain ⟨h1, h2, h3⟩ := ih b y hc
      refine ⟨?_, ?_, ?_⟩
      · rw [iter_succ, (B.f_iff_e i c y).mpr h]
        simpa using h1
      · rw [B.e_eps i y c h, h2]; push_cast; ring
      · rw [B.e_phi i y c h, h3]; push_cast; ring

theorem f_iter_props : ∀ k b c, iterOp (B.f i) k b = some c →
    iterOp (B.e i) k c = some b ∧ B.eps i c = B.eps i b + k ∧ B.phi i c = B.phi i b - k := by
  intro k
  induction k with
  | zero => intro b c h; simp [iter_zero] at h; subst h; simp [iter_zero]
  | succ k ih =>
    intro b c h
    rw [iter_succ'] at h
    cases hc : iterOp (B.f i) k b with
    | none => rw [hc] at h; simp at h
    | some y =>
      rw [hc] at h
      simp only [Option.bind_some] at h
      obtain ⟨h1, h2, h3⟩ := ih b y hc
      refine ⟨?_, ?_, ?_⟩
      · rw [iter_succ, (B.f_iff_e i y c).mp h]
        simpa using h1
      · rw [B.f_eps i y c h, h2]; push_cast; ring
      · rw [B.f_phi i y c h, h3]; push_cast; ring

variable {B i}

theorem get_some {α : Type} (o : Option α) (h : o.isSome = true) : o = some (o.get h) := by
  cases o
  · simp at h
  · rfl

/-- the top of the string -/
noncomputable def topOf (hs : SemiAt B i) (b : B.Carrier) : B.Carrier :=
  (iterOp (B.e i) (B.eps i b).toNat b).get (hs b).2.2.1

theorem topOf_spec (hs : SemiAt B i) (b : B.Carrier) :
    iterOp (B.e i) (B.eps i b).toNat b = some (topOf hs b) :=
  get_some _ _

theorem topOf_eps (hs : SemiAt B i) (b : B.Carrier) : B.eps i (topOf hs b) = 0 := by
  have := (e_iter_props B i _ _ _ (topOf_spec hs b)).2.1
  rw [this, Int.toNat_of_nonneg (hs b).1]; ring

theorem topOf_phi (hs : SemiAt B i) (b : B.Carrier) :
    B.phi i (topOf hs b) = B.phi i b + B.eps i b := by
  have := (e_iter_props B i _ _ _ (topOf_spec hs b)).2.2
  rw [this, Int.toNat_of_nonneg (hs b).1]

/-- component type -/
def TopT (B : AbstractCrystal D) (i : Fin n) : Type := { u : B.Carrier // B.eps i u = 0 }

/-- string length -/
def lenT : TopT B i → Nat := fun u => (B.phi i u.1).toNat

theorem toComp_lt (hs : SemiAt B i) (b : B.Carrier) :
    (B.eps i b).toNat < (lenT (B := B) (i := i) ⟨topOf hs b, topOf_eps hs b⟩) + 1 := by
  simp only [lenT, topOf_phi]
  have := (hs b).1
  have := (hs b).2.1
  omega

/-- to components -/
noncomputable def toCompT (hs : SemiAt B i) (b : B.Carrier) :
    (c : TopT B i) × Fin (lenT c + 1) :=
  ⟨⟨topOf hs b, topOf_eps hs b⟩, ⟨(B.eps i b).toNat, toComp_lt hs b⟩⟩

/-- from components -/
def fromCompT (x : (c : TopT B i) × Fin (lenT c + 1)) : B.Carrier :=
  (iterOp (B.f i) x.2.val x.1.1).getD x.1.1

theorem sigma_mk_eq (u u' : TopT B i) (h : u.1 = u'.1) (k : Fin (lenT u + 1))
    (k' : Fin (lenT u' + 1)) (hk : k.val = k'.val) :
    (⟨u, k⟩ : (c : TopT B i) × Fin (lenT c + 1)) = ⟨u', k'⟩ := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨u', hu'⟩ := u'
  simp only at h
  subst h
  congr
  exact Fin.ext hk

theorem fromComp_spec (hs : SemiAt B i) (x : (c : TopT B i) × Fin (lenT c + 1)) :
    iterOp (B.f i) x.2.val x.1.1 = some (fromCompT x) := by
  have h1 : (iterOp (B.f i) x.2.val x.1.1).isSome = true := by
    apply iter_isSome_le _ _ (B.phi i x.1.1).toNat
    · have := x.2.2; simp only [lenT] at this; omega
    · exact (hs x.1.1).2.2.2.2.1
  unfold fromCompT
  rw [get_some _ h1]
  rfl

theorem left_invT (hs : SemiAt B i) (b : B.Carrier) : fromCompT (toCompT hs b) = b := by
  have h := fromComp_spec hs (toCompT hs b)
  have h2 := (e_iter_props B i _ _ _ (topOf_spec hs b)).1
  simp only [toCompT] at h
  rw [h2] at h
  exact (Option.some_injective _ h).symm

theorem right_invT (hs : SemiAt B i) (x : (c : TopT B i) × Fin (lenT c + 1)) :
    toCompT hs (fromCompT x) = x := by
  have h := fromComp_spec hs x
  obtain ⟨h1, h2, h3⟩ := f_iter_props B i _ _ _ h
  have hx1 := x.1.2
  have heps : (B.eps i (fromCompT x)).toNat = x.2.val := by
    rw [h2, hx1]; simp
  have htop : topOf hs (fromCompT x) = x.1.1 := by
    have := topOf_spec hs (fromCompT x)
    rw [heps, h1] at this
    exact (Option.some_injective _ this).symm
  exact sigma_mk_eq _ _ htop _ _ heps

theorem semi_to_integrable (hs : SemiAt B i) : IsIntegrableSl2At B i := by
  refine ⟨TopT B i, lenT, toCompT hs, fromCompT, left_invT hs, right_invT hs, ?_, ?_, ?_, ?_⟩
  · intro b
    rw [sl2E_eq]
    obtain ⟨he0, -, -, heN, -, -⟩ := hs b
    by_cases h0 : (B.eps i b).toNat = 0
    · have : (toCompT hs b).2.val = 0 := h0
      rw [dif_pos this]
      rw [h0, iter_succ, bind_iter_zero] at heN
      cases hc : B.e i b with
      | none => rfl
      | some y => rw [hc] at heN; simp at heN
    · have : ¬ (toCompT hs b).2.val = 0 := h0
      rw [dif_neg this]
      have hsome := iter_isSome_le (B.e i) b _ 1 (by omega) (hs b).2.2.1
      rw [iter_succ, bind_iter_zero] at hsome
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (by simpa using hsome)
      rw [hy, Option.map_some]
      congr 1
      have hey := B.e_eps i b y hy
      have htop : topOf hs y = topOf hs b := by
        have t1 := topOf_spec hs b
        have : (B.eps i b).toNat = (B.eps i y).toNat + 1 := by rw [hey]; omega
        rw [this, iter_succ, hy, Option.bind_some, topOf_spec hs y] at t1
        exact Option.some_injective _ t1
      apply sigma_mk_eq _ _ htop.symm
      simp only [toCompT, hey]
      omega
  · intro b
    rw [sl2F_eq]
    obtain ⟨he0, hp0, -, -, hfS, hfN⟩ := hs b
    have hlen : lenT (toCompT hs b).1 = (B.eps i b).toNat + (B.phi i b).toNat := by
      simp only [toCompT, lenT, topOf_phi]; omega
    by_cases h0 : (B.phi i b).toNat = 0
    · have hv : (toCompT hs b).2.val = (B.eps i b).toNat := rfl
      have : ¬ ((toCompT hs b).2.val + 1 < lenT (toCompT hs b).1 + 1) := by
        omega
      rw [dif_neg this]
      rw [h0, iter_succ, bind_iter_zero] at hfN
      cases hc : B.f i b with
      | none => rfl
      | some y => rw [hc] at hfN; simp at hfN
    · have hv : (toCompT hs b).2.val = (B.eps i b).toNat := rfl
      have hlt : (toCompT hs b).2.val + 1 < lenT (toCompT hs b).1 + 1 := by
        omega
      rw [dif_pos hlt]
      have hsome := iter_isSome_le (B.f i) b _ 1 (by omega) hfS
      rw [iter_succ, bind_iter_zero] at hsome
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (by simpa using hsome)
      rw [hy, Option.map_some]
      congr 1
      have hey := B.f_eps i b y hy
      have hye := (B.f_iff_e i b y).mp hy
      have htop : topOf hs y = topOf hs b := by
        have t1 := topOf_spec hs y
        have : (B.eps i y).toNat = (B.eps i b).toNat + 1 := by rw [hey]; omega
        rw [this, iter_succ, hye, Option.bind_some, topOf_spec hs b] at t1
        exact (Option.some_injective _ t1).symm
      apply sigma_mk_eq _ _ htop.symm
      simp only [toCompT, hey]
      omega
  · intro b
    simp only [toCompT]
    rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg (hs b).1]
  · intro b
    simp only [toCompT, lenT, topOf_phi]
    have := (hs b).1
    have := (hs b).2.1
    rw [Int.ofNat_eq_natCast]
    omega

end semi

theorem part2 (B : AbstractCrystal affineSl2Datum) :
    IsKashiwaraNormal B ↔ IsSeminormalCrystal B := by
  constructor
  · intro h i b
    have hJ : IsFiniteTypeSubset affineSl2Datum (fun j => decide (j = i)) := by
      rw [part1]
      intro ⟨h0, h1⟩
      simp only [decide_eq_true_eq] at h0 h1
      rw [← h0] at h1
      exact absurd h1 (by decide)
    exact integrable_to_semi B i (h _ hJ i (by simp)) b
  · intro h J _ i _
    exact semi_to_integrable (fun b => h i b)

/-! ## Part 3 -/

/-- low end predicate -/
def lowP (i : Fin 2) (n : ℤ) : Prop := n % 2 = (i.val : ℤ)

instance lowP_dec (i : Fin 2) (n : ℤ) : Decidable (lowP i n) := by
  unfold lowP; infer_instance

/-- chain weight -/
def chainWt (n : ℤ) : ℤ × ℤ × ℤ :=
  if n % 2 = 0 then (1, -1, -(n / 2)) else (-1, 1, -(n / 2) - 1)

/-- chain e -/
def chainE (i : Fin 2) (n : ℤ) : Option ℤ := if lowP i (n - 1) then some (n - 1) else none

/-- chain f -/
def chainF (i : Fin 2) (n : ℤ) : Option ℤ := if lowP i n then some (n + 1) else none

/-- chain eps -/
def chainEps (i : Fin 2) (n : ℤ) : ℤ := if lowP i (n - 1) then 1 else 0

/-- chain phi -/
def chainPhi (i : Fin 2) (n : ℤ) : ℤ := if lowP i n then 1 else 0

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

theorem lowP_iff (i : Fin 2) (n : ℤ) :
    lowP i n ↔ (i = 0 ∧ n % 2 = 0) ∨ (i = 1 ∧ n % 2 = 1) := by
  rcases fin2_cases i with rfl | rfl <;> simp [lowP]

/-- the chain crystal -/
def chainCrystal : AbstractCrystal affineSl2Datum where
  Carrier := ℤ
  wt := chainWt
  e := chainE
  f := chainF
  eps := chainEps
  phi := chainPhi
  phi_sub_eps := by
    intro i b
    show chainPhi i b - chainEps i b = affineSl2Coroot i (chainWt b)
    simp only [chainPhi, chainEps, affineSl2Coroot, chainWt, lowP_iff]
    rcases fin2_cases i with rfl | rfl <;>
      rcases Int.emod_two_eq_zero_or_one b with h | h <;>
      simp [h, show (b - 1) % 2 = 1 - b % 2 by omega]
  e_wt := by
    intro i b b' h
    show chainWt b' = (fun x y : ℤ × ℤ × ℤ => (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2))
      (chainWt b) (affineSl2Root i)
    simp only [chainE] at h
    split_ifs at h with hl
    simp only [Option.some.injEq] at h
    subst h
    rw [lowP_iff] at hl
    simp only [chainWt, affineSl2Root]
    rcases hl with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
    · have h2 : b % 2 = 1 := by omega
      simp only [h1, h2, ↓reduceIte, Fin.val_zero, one_ne_zero, zero_ne_one]
      simp only [Prod.mk.injEq]
      omega
    · have h2 : b % 2 = 0 := by omega
      simp only [h1, h2, ↓reduceIte, Fin.val_one, one_ne_zero, zero_ne_one]
      simp only [Prod.mk.injEq]
      omega
  e_eps := by
    intro i b b' h
    show chainEps i b' = chainEps i b - 1
    simp only [chainE] at h
    split_ifs at h with hl
    simp only [Option.some.injEq] at h
    subst h
    simp only [chainEps, hl, ↓reduceIte]
    rw [if_neg]
    · ring
    · rw [lowP_iff] at hl ⊢; omega
  e_phi := by
    intro i b b' h
    show chainPhi i b' = chainPhi i b + 1
    simp only [chainE] at h
    split_ifs at h with hl
    simp only [Option.some.injEq] at h
    subst h
    simp only [chainPhi, hl, ↓reduceIte]
    rw [if_neg]
    · ring
    · rw [lowP_iff] at hl ⊢; omega
  f_wt := by
    intro i b b' h
    show chainWt b' = (fun x y : ℤ × ℤ × ℤ => (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2))
      (chainWt b) (affineSl2Root i)
    simp only [chainF] at h
    split_ifs at h with hl
    simp only [Option.some.injEq] at h
    subst h
    rw [lowP_iff] at hl
    simp only [chainWt, affineSl2Root]
    rcases hl with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
    · have h2 : (b + 1) % 2 = 1 := by omega
      simp only [h1, h2, ↓reduceIte, Fin.val_zero, one_ne_zero, zero_ne_one]
      simp only [Prod.mk.injEq]
      omega
    · have h2 : (b + 1) % 2 = 0 := by omega
      simp only [h1, h2, ↓reduceIte, Fin.val_one, one_ne_zero, zero_ne_one]
      simp only [Prod.mk.injEq]
      omega
  f_eps := by
    intro i b b' h
    show chainEps i b' = chainEps i b + 1
    simp only [chainF] at h
    split_ifs at h with hl
    simp only [Option.some.injEq] at h
    subst h
    simp only [chainEps, show b + 1 - 1 = b by ring, hl, ↓reduceIte]
    rw [if_neg]
    · ring
    · rw [lowP_iff] at hl ⊢; omega
  f_phi := by
    intro i b b' h
    show chainPhi i b' = chainPhi i b - 1
    simp only [chainF] at h
    split_ifs at h with hl
    simp only [Option.some.injEq] at h
    subst h
    simp only [chainPhi, hl, ↓reduceIte]
    rw [if_neg]
    · ring
    · rw [lowP_iff] at hl ⊢; omega
  f_iff_e := by
    intro i b b'
    show chainF i b = some b' ↔ chainE i b' = some b
    simp only [chainF, chainE]
    constructor
    · intro h
      split_ifs at h with hl
      simp only [Option.some.injEq] at h
      subst h
      simp [hl]
    · intro h
      split_ifs at h with hl
      simp only [Option.some.injEq] at h
      subst h
      simp [hl]

theorem iter_one {α : Type} (op : α → Option α) (x : α) : iterOp op 1 x = op x := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, iter_succ, bind_iter_zero]

theorem iter_two {α : Type} (op : α → Option α) (x : α) :
    iterOp op 2 x = (op x).bind op := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iter_succ]
  cases op x <;> simp [iter_one]

theorem chain_semi : IsSeminormalCrystal chainCrystal := by
  intro i b
  change ℤ at b
  show 0 ≤ chainEps i b ∧ 0 ≤ chainPhi i b ∧
    (iterOp (chainE i) (chainEps i b).toNat b).isSome = true ∧
    iterOp (chainE i) ((chainEps i b).toNat + 1) b = none ∧
    (iterOp (chainF i) (chainPhi i b).toNat b).isSome = true ∧
    iterOp (chainF i) ((chainPhi i b).toNat + 1) b = none
  have key : lowP i b ↔ ¬ lowP i (b - 1) := by
    rw [lowP_iff, lowP_iff]; omega
  have key2 : lowP i (b - 1 - 1) ↔ lowP i b := by
    rw [lowP_iff, lowP_iff]; omega
  have key3 : lowP i (b + 1) ↔ lowP i (b - 1) := by
    rw [lowP_iff, lowP_iff]; omega
  by_cases hl : lowP i b
  · have hl' : ¬ lowP i (b - 1) := key.mp hl
    simp only [chainEps, chainPhi, hl, hl', ↓reduceIte, le_refl, zero_le_one, true_and]
    simp [iter_one, iter_two, iter_zero, chainE, chainF, hl, hl', key3, key2]
  · have hl' : lowP i (b - 1) := by by_contra h; exact hl (key.mpr h)
    simp only [chainEps, chainPhi, hl, hl', ↓reduceIte, le_refl, zero_le_one, true_and]
    simp [iter_one, iter_two, iter_zero, chainE, chainF, hl, hl', key3, key2]

theorem reach_trans {n : Nat} {D : SymmetrisableCartanDatum n} (B : AbstractCrystal D)
    {a b c : B.Carrier} (h1 : CrystalReach B a b) (h2 : CrystalReach B b c) :
    CrystalReach B a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact CrystalReach.step hs (ih h2)

theorem chain_up (n : ℤ) : CrystalReach chainCrystal n (n + 1 : ℤ) := by
  refine CrystalReach.step ?_ (CrystalReach.refl _)
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · refine ⟨0, Or.inr ?_⟩
    show chainF 0 n = some (n + 1)
    simp [chainF, lowP, h]
  · refine ⟨1, Or.inr ?_⟩
    show chainF 1 n = some (n + 1)
    simp [chainF, lowP, h]

theorem chain_down (n : ℤ) : CrystalReach chainCrystal (n + 1 : ℤ) n := by
  refine CrystalReach.step ?_ (CrystalReach.refl _)
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · refine ⟨0, Or.inl ?_⟩
    show chainE 0 (n + 1) = some n
    simp [chainE, lowP, h]
  · refine ⟨1, Or.inl ?_⟩
    show chainE 1 (n + 1) = some n
    simp [chainE, lowP, h]

theorem chain_conn : IsConnectedCrystal chainCrystal := by
  have up : ∀ (a : ℤ) (k : ℕ), CrystalReach chainCrystal a (a + k : ℤ) := by
    intro a k
    induction k with
    | zero => simpa using CrystalReach.refl (B := chainCrystal) a
    | succ k ih =>
      have := reach_trans _ ih (chain_up (a + k))
      simpa [add_assoc] using this
  have down : ∀ (a : ℤ) (k : ℕ), CrystalReach chainCrystal (a + k : ℤ) a := by
    intro a k
    induction k with
    | zero => simpa using CrystalReach.refl (B := chainCrystal) a
    | succ k ih =>
      have := reach_trans _ (chain_down (a + k)) ih
      simpa [add_assoc] using this
  intro a b
  change ℤ at a b
  rcases le_total a b with h | h
  · have := up a (b - a).toNat
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
  · have := down b (a - b).toNat
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this

theorem chain_noHW (b : chainCrystal.Carrier) : ¬ IsHighestWeight chainCrystal b := by
  intro h
  change ℤ at b
  rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · have h2 : chainE 1 b = some (b - 1) := by
      unfold chainE
      rw [if_pos]
      show (b - 1) % 2 = ((1 : Fin 2).val : ℤ)
      simp; omega
    have := h 1
    change chainE 1 b = none at this
    rw [h2] at this
    exact absurd this (by simp)
  · have h2 : chainE 0 b = some (b - 1) := by
      unfold chainE
      rw [if_pos]
      show (b - 1) % 2 = ((0 : Fin 2).val : ℤ)
      simp; omega
    have := h 0
    change chainE 0 b = none at this
    rw [h2] at this
    exact absurd this (by simp)

theorem part3 : ∃ B : AbstractCrystal affineSl2Datum,
      Nonempty B.Carrier ∧
      IsConnectedCrystal B ∧
      IsKashiwaraNormal B ∧
      (∀ b : B.Carrier, ¬ IsHighestWeight B b) ∧
      (∀ B' : AbstractCrystal affineSl2Datum,
        (∃ b' : B'.Carrier, IsHighestWeight B' b') →
        ¬ Nonempty (CrystalIso B B')) := by
  refine ⟨chainCrystal, ⟨(0 : ℤ)⟩, chain_conn, (part2 _).mpr chain_semi, chain_noHW, ?_⟩
  rintro B' ⟨b', hb'⟩ ⟨φ⟩
  apply chain_noHW (φ.invFun b')
  intro i
  have h1 := φ.map_e i (φ.invFun b')
  rw [φ.right_inv, hb' i] at h1
  cases hc : chainCrystal.e i (φ.invFun b') with
  | none => rfl
  | some y => rw [hc] at h1; simp at h1

end OMA.S_mo_354280

theorem OMA.solution : type_of% @OMA.S_mo_354280.main :=
  ⟨OMA.S_mo_354280.part1, OMA.S_mo_354280.part2, OMA.S_mo_354280.part3⟩
