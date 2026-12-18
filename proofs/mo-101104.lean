import OMAStatements.S_mo_101104

open OMA.S_mo_101104

-- ============================================================================
-- Section 1: Basic Lattice, FinGroup, and CommRing1 lemmas
-- ============================================================================

private lemma lat_add_zero (L : Lattice) (a : L.Carrier) : L.add a L.zero = a := by
  rw [L.add_comm, L.zero_add]

private lemma lat_neg_add (L : Lattice) (a : L.Carrier) : L.add (L.neg a) a = L.zero := by
  rw [L.add_comm, L.add_neg]

private lemma lat_add_neg_cancel_right (L : Lattice) (a b : L.Carrier) :
    L.add (L.add a b) (L.neg b) = a := by
  rw [L.add_assoc, L.add_neg, lat_add_zero]

private lemma lat_neg_add_dist (L : Lattice) (a b : L.Carrier) :
    L.neg (L.add a b) = L.add (L.neg a) (L.neg b) := by
  have h : L.add (L.add a b) (L.add (L.neg a) (L.neg b)) = L.zero := by
    calc L.add (L.add a b) (L.add (L.neg a) (L.neg b))
        = L.add (L.add a (L.neg a)) (L.add b (L.neg b)) := by
            rw [L.add_assoc, ← L.add_assoc b (L.neg a), L.add_comm b (L.neg a),
                L.add_assoc (L.neg a), ← L.add_assoc]
      _ = L.zero := by rw [L.add_neg, L.add_neg, L.zero_add]
  calc L.neg (L.add a b)
      = L.add (L.neg (L.add a b)) L.zero := (lat_add_zero L _).symm
    _ = L.add (L.neg (L.add a b)) (L.add (L.add a b) (L.add (L.neg a) (L.neg b))) := by rw [h]
    _ = L.add (L.add (L.neg (L.add a b)) (L.add a b)) (L.add (L.neg a) (L.neg b)) := (L.add_assoc _ _ _).symm
    _ = L.add (L.neg a) (L.neg b) := by rw [lat_neg_add, L.zero_add]

private lemma act_neg (D : CrystData) (g : D.G.Carrier) (u : D.L.Carrier) :
    D.act g (D.L.neg u) = D.L.neg (D.act g u) := by
  have h : D.L.add (D.act g u) (D.act g (D.L.neg u)) = D.L.zero := by
    rw [← D.act_add, D.L.add_neg, D.act_zero]
  calc D.act g (D.L.neg u)
      = D.L.add D.L.zero (D.act g (D.L.neg u)) := (D.L.zero_add _).symm
    _ = D.L.add (D.L.add (D.L.neg (D.act g u)) (D.act g u)) (D.act g (D.L.neg u)) := by rw [lat_neg_add]
    _ = D.L.add (D.L.neg (D.act g u)) (D.L.add (D.act g u) (D.act g (D.L.neg u))) := D.L.add_assoc _ _ _
    _ = D.L.neg (D.act g u) := by rw [h, lat_add_zero]

private lemma grp_inv_one (G : FinGroup) : G.inv G.one = G.one := by
  calc G.inv G.one = G.mul (G.inv G.one) G.one := (G.mul_one _).symm
    _ = G.one := G.inv_mul G.one

private lemma grp_inv_inv (G : FinGroup) (g : G.Carrier) : G.inv (G.inv g) = g := by
  calc G.inv (G.inv g)
      = G.mul (G.inv (G.inv g)) G.one := (G.mul_one _).symm
    _ = G.mul (G.inv (G.inv g)) (G.mul (G.inv g) g) := by rw [G.inv_mul]
    _ = G.mul (G.mul (G.inv (G.inv g)) (G.inv g)) g := (G.mul_assoc _ _ _).symm
    _ = g := by rw [G.inv_mul, G.one_mul]

private lemma grp_inv_mul_eq (G : FinGroup) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a), G.inv_mul, G.one_mul, G.inv_mul]
  calc G.inv (G.mul a b)
      = G.mul G.one (G.inv (G.mul a b)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b)) (G.inv (G.mul a b)) := by rw [h]
    _ = G.mul (G.mul (G.inv b) (G.inv a)) (G.mul (G.mul a b) (G.inv (G.mul a b))) := G.mul_assoc _ _ _
    _ = G.mul (G.inv b) (G.inv a) := by rw [G.mul_inv, G.mul_one]

private lemma cocycle_act_inv (D : CrystData) (g : D.G.Carrier) :
    D.act g (D.cocycle (D.G.inv g) g) = D.cocycle g (D.G.inv g) := by
  have h := D.cocycle_id g (D.G.inv g) g
  rw [D.G.inv_mul, D.G.mul_inv, D.cocycle_one_right, D.cocycle_one_left,
      lat_add_zero, D.L.zero_add] at h
  exact h

private lemma ring_add_zero (R : CommRing1) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private lemma ring_mul_one (R : CommRing1) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private lemma ring_right_distrib (R : CommRing1) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private lemma ring_mul_zero (R : CommRing1) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  calc R.mul a R.zero
      = R.add (R.mul a R.zero) R.zero := (ring_add_zero R _).symm
    _ = R.add (R.mul a R.zero) (R.add (R.mul a R.zero) (R.neg (R.mul a R.zero))) := by rw [R.add_neg]
    _ = R.add (R.add (R.mul a R.zero) (R.mul a R.zero)) (R.neg (R.mul a R.zero)) := (R.add_assoc _ _ _).symm
    _ = R.zero := by rw [h, R.add_neg]

private lemma ring_zero_mul (R : CommRing1) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

-- ============================================================================
-- Section 2: sumList helpers
-- ============================================================================

private lemma foldl_add_shift (R : CommRing1) {α : Type} (l : List α) (f : α → R.Carrier)
    (init : R.Carrier) :
    l.foldl (fun acc x => R.add acc (f x)) init =
      R.add init (l.foldl (fun acc x => R.add acc (f x)) R.zero) := by
  induction l generalizing init with
  | nil => simp [ring_add_zero]
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (R.add init (f a)), ih (R.add R.zero (f a)), R.zero_add, R.add_assoc]

private lemma sumList_nil (R : CommRing1) {α : Type} (f : α → R.Carrier) :
    sumList R ([] : List α) f = R.zero := rfl

private lemma sumList_cons (R : CommRing1) {α : Type} (a : α) (t : List α) (f : α → R.Carrier) :
    sumList R (a :: t) f = R.add (f a) (sumList R t f) := by
  unfold sumList
  simp only [List.foldl_cons, R.zero_add]
  exact foldl_add_shift R t f (f a)

private lemma sumList_append (R : CommRing1) {α : Type} (l₁ l₂ : List α) (f : α → R.Carrier) :
    sumList R (l₁ ++ l₂) f = R.add (sumList R l₁ f) (sumList R l₂ f) := by
  induction l₁ with
  | nil => simp [sumList_nil, R.zero_add]
  | cons a t ih =>
    simp only [List.cons_append, sumList_cons, ih, R.add_assoc]

private lemma sumList_congr (R : CommRing1) {α : Type} (l : List α) (f g : α → R.Carrier)
    (h : ∀ x ∈ l, f x = g x) : sumList R l f = sumList R l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [sumList_cons, sumList_cons, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private lemma sumList_zero (R : CommRing1) {α : Type} (l : List α) (f : α → R.Carrier)
    (h : ∀ x ∈ l, f x = R.zero) : sumList R l f = R.zero := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [sumList_cons, h a (List.mem_cons_self ..), R.zero_add,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private lemma sumList_single (R : CommRing1) {α : Type} (l : List α) (hnd : l.Nodup)
    (a : α) (ha : a ∈ l) (f : α → R.Carrier) (h0 : ∀ x ∈ l, x ≠ a → f x = R.zero) :
    sumList R l f = f a := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    rw [sumList_cons]
    rcases List.mem_cons.mp ha with rfl | hat
    · have ht : sumList R t f = R.zero :=
        sumList_zero R t f (fun y hy => h0 y (List.mem_cons_of_mem _ hy) (fun h => hnd.1 (h ▸ hy)))
      rw [ht, ring_add_zero]
    · have hxne : x ≠ a := fun h => hnd.1 (h ▸ hat)
      rw [h0 x (List.mem_cons_self ..) hxne, R.zero_add]
      exact ih hnd.2 hat (fun y hy => h0 y (List.mem_cons_of_mem _ hy))

private lemma sumList_mul_left (R : CommRing1) {α : Type} (l : List α) (c : R.Carrier)
    (f : α → R.Carrier) :
    R.mul c (sumList R l f) = sumList R l (fun x => R.mul c (f x)) := by
  induction l with
  | nil => exact ring_mul_zero R c
  | cons a t ih =>
    rw [sumList_cons, sumList_cons, R.left_distrib, ih]

private lemma sumList_mul_right (R : CommRing1) {α : Type} (l : List α) (c : R.Carrier)
    (f : α → R.Carrier) :
    R.mul (sumList R l f) c = sumList R l (fun x => R.mul (f x) c) := by
  rw [R.mul_comm, sumList_mul_left]
  exact sumList_congr R l _ _ (fun x _ => R.mul_comm _ _)

private lemma sumList_add (R : CommRing1) {α : Type} (l : List α) (f g : α → R.Carrier) :
    sumList R l (fun x => R.add (f x) (g x)) = R.add (sumList R l f) (sumList R l g) := by
  induction l with
  | nil => simp [sumList_nil, R.zero_add]
  | cons a t ih =>
    rw [sumList_cons, sumList_cons, sumList_cons, ih]
    rw [R.add_assoc, ← R.add_assoc (g a), R.add_comm (g a) (sumList R t f),
        R.add_assoc (sumList R t f), ← R.add_assoc]

private lemma sumList_swap (R : CommRing1) {α β : Type} (l₁ : List α) (l₂ : List β)
    (f : α → β → R.Carrier) :
    sumList R l₁ (fun a => sumList R l₂ (fun b => f a b)) =
      sumList R l₂ (fun b => sumList R l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    rw [sumList_nil]
    exact (sumList_zero R l₂ _ (fun _ _ => rfl)).symm
  | cons a t ih =>
    rw [sumList_cons, ih, ← sumList_add]
    exact sumList_congr R l₂ _ _ (fun b _ => (sumList_cons R a t (fun x => f x b)).symm)

private lemma sumList_map (R : CommRing1) {α β : Type} (l : List α) (g : α → β) (f : β → R.Carrier) :
    sumList R (l.map g) f = sumList R l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumList_cons, ih]

private lemma sumList_flatMap (R : CommRing1) {α β : Type} (l : List α) (g : α → List β)
    (f : β → R.Carrier) :
    sumList R (l.flatMap g) f = sumList R l (fun x => sumList R (g x) f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, sumList_append, sumList_cons, ih]

-- ============================================================================
-- Section 3: Part 1 — Crystallographic Group Extension Laws
-- ============================================================================

private lemma part1_cryst (D : CrystData) :
    (∀ x y z : CrystElem D, crystMul D (crystMul D x y) z = crystMul D x (crystMul D y z)) ∧
    (∀ x : CrystElem D, crystMul D (crystOne D) x = x ∧ crystMul D x (crystOne D) = x) ∧
    (∀ x : CrystElem D, crystMul D (crystInv D x) x = crystOne D ∧ crystMul D x (crystInv D x) = crystOne D) ∧
    (∀ u v, crystEmbed D (D.L.add u v) = crystMul D (crystEmbed D u) (crystEmbed D v)) ∧
    (∀ (x : CrystElem D) (u : D.L.Carrier),
      crystMul D (crystMul D x (crystEmbed D u)) (crystInv D x) = crystEmbed D (D.act x.2 u)) ∧
    (∀ x : CrystElem D, crystProj D x = D.G.one ↔ ∃ u, x = crystEmbed D u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Associativity
    rintro ⟨v₁, g₁⟩ ⟨v₂, g₂⟩ ⟨v₃, g₃⟩
    apply Prod.ext
    · simp only [crystMul, D.act_add, D.act_mul]
      have hcoc := D.cocycle_id g₁ g₂ g₃
      -- LHS: ((v₁ + act g₁ v₂) + coc g₁ g₂) + act (g₁*g₂) v₃ + coc (g₁*g₂) g₃
      -- RHS: (v₁ + ((act g₁ v₂ + act g₁ (act g₂ v₃)) + act g₁ (coc g₂ g₃))) + coc g₁ (g₂*g₃)
      calc D.L.add (D.L.add (D.L.add (D.L.add v₁ (D.act g₁ v₂)) (D.cocycle g₁ g₂))
            (D.act g₁ (D.act g₂ v₃))) (D.cocycle (D.G.mul g₁ g₂) g₃)
          = D.L.add (D.L.add (D.L.add v₁ (D.act g₁ v₂)) (D.act g₁ (D.act g₂ v₃)))
              (D.L.add (D.cocycle (D.G.mul g₁ g₂) g₃) (D.cocycle g₁ g₂)) := by
              rw [D.L.add_assoc (D.L.add v₁ (D.act g₁ v₂)),
                  D.L.add_comm (D.cocycle g₁ g₂) (D.act g₁ (D.act g₂ v₃)),
                  ← D.L.add_assoc (D.L.add v₁ (D.act g₁ v₂)),
                  D.L.add_assoc, D.L.add_comm (D.cocycle g₁ g₂)]
        _ = D.L.add (D.L.add (D.L.add v₁ (D.act g₁ v₂)) (D.act g₁ (D.act g₂ v₃)))
              (D.L.add (D.act g₁ (D.cocycle g₂ g₃)) (D.cocycle g₁ (D.G.mul g₂ g₃))) := by rw [← hcoc]
        _ = D.L.add (D.L.add v₁ (D.L.add (D.L.add (D.act g₁ v₂) (D.act g₁ (D.act g₂ v₃)))
              (D.act g₁ (D.cocycle g₂ g₃)))) (D.cocycle g₁ (D.G.mul g₂ g₃)) := by
              rw [← D.L.add_assoc, D.L.add_assoc v₁, D.L.add_assoc v₁]
    · exact D.G.mul_assoc g₁ g₂ g₃
  · -- Identity
    rintro ⟨v, g⟩
    constructor
    · apply Prod.ext
      · simp only [crystMul, crystOne, D.L.zero_add, D.act_one, D.cocycle_one_left, lat_add_zero]
      · exact D.G.one_mul g
    · apply Prod.ext
      · simp only [crystMul, crystOne, D.act_zero, lat_add_zero, D.cocycle_one_right]
      · exact D.G.mul_one g
  · -- Inverse
    rintro ⟨v, g⟩
    constructor
    · apply Prod.ext
      · simp only [crystMul, crystInv, crystOne]
        rw [← lat_neg_add_dist, D.L.add_assoc, lat_neg_add]
      · exact D.G.inv_mul g
    · apply Prod.ext
      · simp only [crystMul, crystInv, crystOne, D.act_add, act_neg, ← D.act_mul, D.G.mul_inv,
          D.act_one, cocycle_act_inv]
        rw [← D.L.add_assoc, D.L.add_neg, D.L.zero_add, lat_neg_add]
      · exact D.G.mul_inv g
  · -- Embed hom
    intro u v
    apply Prod.ext
    · simp only [crystEmbed, crystMul, D.act_one, D.cocycle_one_left, lat_add_zero]
    · exact (D.G.one_mul D.G.one).symm
  · -- Conjugation
    rintro ⟨v, g⟩ u
    apply Prod.ext
    · simp only [crystMul, crystEmbed, crystInv, D.cocycle_one_right, lat_add_zero, D.G.mul_one,
        D.act_add, act_neg, ← D.act_mul, D.G.mul_inv, D.act_one, cocycle_act_inv]
      rw [D.L.add_assoc (D.L.add v (D.act g u)), D.L.add_assoc (D.L.neg v), lat_neg_add,
          lat_add_zero, D.L.add_comm v (D.act g u), D.L.add_assoc, D.L.add_neg, lat_add_zero]
    · simp only [crystMul, crystEmbed, crystInv, D.G.mul_one, D.G.mul_inv]
  · -- Kernel of proj
    rintro ⟨v, g⟩
    constructor
    · intro hg; exact ⟨v, Prod.ext rfl hg⟩
    · rintro ⟨u, h⟩; exact congrArg Prod.snd h

-- ============================================================================
-- Section 4: Part 2 — Contragredient Dual Action & Mackey 2-Cocycle
-- ============================================================================

private lemma part2_mackey (D : CrystData) (R : CommRing1) (χ : LatChar D.L R) :
    (∀ g u v, charActVal D R g χ (D.L.add u v) =
      R.mul (charActVal D R g χ u) (charActVal D R g χ v)) ∧
    (∀ g₁ g₂ v, charActVal D R (D.G.mul g₁ g₂) χ v =
      charActVal D R g₂ χ (D.act (D.G.inv g₁) v)) ∧
    (∀ v, charActVal D R D.G.one χ v = χ.val v) ∧
    (∀ g, mackeyCocycle D R χ D.G.one g = R.one ∧ mackeyCocycle D R χ g D.G.one = R.one) ∧
    (∀ g₁ g₂ g₃,
      (∀ v, charActVal D R (D.G.inv g₁) χ v = χ.val v) →
      R.mul (mackeyCocycle D R χ g₂ g₃) (mackeyCocycle D R χ g₁ (D.G.mul g₂ g₃)) =
      R.mul (mackeyCocycle D R χ (D.G.mul g₁ g₂) g₃) (mackeyCocycle D R χ g₁ g₂)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g u v
    simp only [charActVal, D.act_add, χ.val_add]
  · intro g₁ g₂ v
    simp only [charActVal, grp_inv_mul_eq, D.act_mul]
  · intro v
    simp only [charActVal, grp_inv_one, D.act_one]
  · intro g
    exact ⟨by simp only [mackeyCocycle, D.cocycle_one_left, χ.val_zero],
           by simp only [mackeyCocycle, D.cocycle_one_right, χ.val_zero]⟩
  · intro g₁ g₂ g₃ hstab
    have h1 : χ.val (D.act g₁ (D.cocycle g₂ g₃)) = χ.val (D.cocycle g₂ g₃) := by
      have := hstab (D.cocycle g₂ g₃)
      simpa only [charActVal, grp_inv_inv] using this
    unfold mackeyCocycle
    rw [← h1, ← χ.val_add, D.cocycle_id g₁ g₂ g₃, χ.val_add]

-- ============================================================================
-- Section 5: Part 3 — Induced Matrix Rep, Convolution Theorem & Trace Formula
-- ============================================================================

private lemma part3_fourier (D : CrystData) (R : CommRing1) (χ : LatChar D.L R) :
    (∀ g₁ g₂, inducedMat D R χ (crystOne D) g₁ g₂ = matId D R g₁ g₂) ∧
    (∀ γ₁ γ₂ g₁ g₃,
      inducedMat D R χ (crystMul D γ₁ γ₂) g₁ g₃ =
      matMul D R (inducedMat D R χ γ₁) (inducedMat D R χ γ₂) g₁ g₃) ∧
    (∀ f₁ f₂ g₁ g₃,
      fourierTransform D R χ (convAlg D R f₁ f₂) g₁ g₃ =
      matMul D R (fourierTransform D R χ f₁) (fourierTransform D R χ f₂) g₁ g₃) ∧
    (∀ f,
      matTrace D R (fourierTransform D R χ f) =
      sumList R D.G.elems (fun g =>
        sumList R f (fun t =>
          let : DecidableEq D.G.Carrier := D.G.decEq
          if t.2.2 = D.G.one then R.mul t.1 (charActVal D R g χ t.2.1) else R.zero))) := by
  let : DecidableEq D.G.Carrier := D.G.decEq
  have hind_one : ∀ g₁ g₂, inducedMat D R χ (crystOne D) g₁ g₂ = matId D R g₁ g₂ := by
    intro g₁ g₂
    unfold inducedMat matId crystOne
    simp only [D.G.one_mul, D.cocycle_one_left, D.L.zero_add, D.act_zero, χ.val_zero]
  have hind_mul : ∀ γ₁ γ₂ g₁ g₃,
      inducedMat D R χ (crystMul D γ₁ γ₂) g₁ g₃ =
      matMul D R (inducedMat D R χ γ₁) (inducedMat D R χ γ₂) g₁ g₃ := by
    rintro ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ g₁ g₃
    unfold matMul
    let g₂₀ := D.G.mul h₂ g₃
    rw [sumList_single R D.G.elems D.G.nodup g₂₀ (D.G.complete g₂₀) _ (fun g₂ _ hne => by
      dsimp only [g₂₀] at hne
      unfold inducedMat
      simp only [if_neg hne, ring_mul_zero])]
    unfold inducedMat crystMul
    simp only [g₂₀, ↓reduceIte, D.G.mul_assoc]
    by_cases hcond : g₁ = D.G.mul h₁ (D.G.mul h₂ g₃)
    · rw [if_pos hcond, if_pos hcond]
      rw [← χ.val_add]
      congr 1
      have hinv : D.G.inv g₁ = D.G.mul (D.G.inv (D.G.mul h₂ g₃)) (D.G.inv h₁) := by
        rw [hcond, grp_inv_mul_eq]
      rw [hinv, D.act_mul, D.act_mul, ← D.act_add]
      congr 1
      -- Need: act h₁⁻¹ ((v₁ + act h₁ v₂ + coc h₁ h₂) + coc (h₁*h₂) g₃)
      --     = act h₁⁻¹ (v₁ + coc h₁ (h₂*g₃)) + (v₂ + coc h₂ g₃)
      -- Apply D.act h₁ to both sides (or just simplify with act_add, act_mul, cocycle_id)!
      rw [D.act_add, D.act_add, D.act_add, D.act_add, ← D.act_mul, D.G.inv_mul, D.act_one]
      have hcoc : D.L.add (D.cocycle (D.G.mul h₁ h₂) g₃) (D.cocycle h₁ h₂) =
          D.L.add (D.act h₁ (D.cocycle h₂ g₃)) (D.cocycle h₁ (D.G.mul h₂ g₃)) :=
        (D.cocycle_id h₁ h₂ g₃).symm
      have hcoc' : D.L.add (D.act (D.G.inv h₁) (D.cocycle (D.G.mul h₁ h₂) g₃))
            (D.act (D.G.inv h₁) (D.cocycle h₁ h₂)) =
          D.L.add (D.cocycle h₂ g₃) (D.act (D.G.inv h₁) (D.cocycle h₁ (D.G.mul h₂ g₃))) := by
        rw [← D.act_add, hcoc, D.act_add, ← D.act_mul, D.G.inv_mul, D.act_one]
      calc D.L.add (D.L.add (D.L.add (D.act (D.G.inv h₁) v₁) v₂)
              (D.act (D.G.inv h₁) (D.cocycle h₁ h₂)))
            (D.act (D.G.inv h₁) (D.cocycle (D.G.mul h₁ h₂) g₃))
          = D.L.add (D.L.add (D.act (D.G.inv h₁) v₁) v₂)
              (D.L.add (D.act (D.G.inv h₁) (D.cocycle (D.G.mul h₁ h₂) g₃))
                (D.act (D.G.inv h₁) (D.cocycle h₁ h₂))) := by
              rw [D.L.add_assoc, D.L.add_comm (D.act (D.G.inv h₁) (D.cocycle h₁ h₂))]
        _ = D.L.add (D.L.add (D.act (D.G.inv h₁) v₁) v₂)
              (D.L.add (D.cocycle h₂ g₃) (D.act (D.G.inv h₁) (D.cocycle h₁ (D.G.mul h₂ g₃)))) := by
              rw [hcoc']
        _ = D.L.add (D.L.add (D.act (D.G.inv h₁) v₁) (D.act (D.G.inv h₁) (D.cocycle h₁ (D.G.mul h₂ g₃))))
              (D.L.add v₂ (D.cocycle h₂ g₃)) := by
              rw [D.L.add_assoc, D.L.add_comm (D.cocycle h₂ g₃),
                  ← D.L.add_assoc v₂, D.L.add_comm v₂ (D.act (D.G.inv h₁) (D.cocycle h₁ (D.G.mul h₂ g₃))),
                  D.L.add_assoc (D.act (D.G.inv h₁) (D.cocycle h₁ (D.G.mul h₂ g₃))),
                  ← D.L.add_assoc]
    · rw [if_neg hcond, if_neg hcond, ring_zero_mul]
  refine ⟨hind_one, hind_mul, ?_, ?_⟩
  · -- Convolution theorem
    intro f₁ f₂ g₁ g₃
    unfold fourierTransform convAlg matMul
    rw [sumList_flatMap]
    apply Eq.trans (b := sumList R f₁ (fun t₁ => sumList R f₂ (fun t₂ =>
      sumList R D.G.elems (fun g₂ =>
        R.mul (R.mul t₁.1 (inducedMat D R χ t₁.2 g₁ g₂))
              (R.mul t₂.1 (inducedMat D R χ t₂.2 g₂ g₃))))))
    · refine sumList_congr R f₁ _ _ fun t₁ _ => ?_
      rw [sumList_map]
      refine sumList_congr R f₂ _ _ fun t₂ _ => ?_
      rw [hind_mul t₁.2 t₂.2 g₁ g₃]
      unfold matMul
      rw [sumList_mul_left]
      refine sumList_congr R D.G.elems _ _ fun g₂ _ => ?_
      rw [R.mul_assoc, ← R.mul_assoc t₂.1, R.mul_comm t₂.1 (inducedMat D R χ t₁.2 g₁ g₂),
          R.mul_assoc (inducedMat D R χ t₁.2 g₁ g₂), ← R.mul_assoc]
    · have hswap1 : sumList R f₁ (fun t₁ => sumList R f₂ (fun t₂ =>
          sumList R D.G.elems (fun g₂ =>
            R.mul (R.mul t₁.1 (inducedMat D R χ t₁.2 g₁ g₂))
                  (R.mul t₂.1 (inducedMat D R χ t₂.2 g₂ g₃))))) =
          sumList R f₁ (fun t₁ => sumList R D.G.elems (fun g₂ =>
            sumList R f₂ (fun t₂ =>
              R.mul (R.mul t₁.1 (inducedMat D R χ t₁.2 g₁ g₂))
                    (R.mul t₂.1 (inducedMat D R χ t₂.2 g₂ g₃))))) :=
        sumList_congr R f₁ _ _ fun t₁ _ => sumList_swap R f₂ D.G.elems _
      rw [hswap1, sumList_swap R f₁ D.G.elems]
      refine sumList_congr R D.G.elems _ _ fun g₂ _ => ?_
      rw [sumList_mul_right]
      refine sumList_congr R f₁ _ _ fun t₁ _ => ?_
      rw [sumList_mul_left]
  · -- Trace formula
    intro f
    unfold matTrace fourierTransform
    refine sumList_congr R D.G.elems _ _ fun g _ => ?_
    refine sumList_congr R f _ _ fun t _ => ?_
    unfold inducedMat charActVal
    have hiff : g = D.G.mul t.2.2 g ↔ t.2.2 = D.G.one := by
      constructor
      · intro h
        calc t.2.2 = D.G.mul t.2.2 D.G.one := (D.G.mul_one _).symm
          _ = D.G.mul t.2.2 (D.G.mul g (D.G.inv g)) := by rw [D.G.mul_inv]
          _ = D.G.mul (D.G.mul t.2.2 g) (D.G.inv g) := (D.G.mul_assoc _ _ _).symm
          _ = D.G.mul g (D.G.inv g) := by rw [← h]
          _ = D.G.one := D.G.mul_inv g
      · intro h; rw [h, D.G.one_mul]
    by_cases h1 : t.2.2 = D.G.one
    · rw [if_pos h1, if_pos (hiff.mpr h1), h1, D.cocycle_one_left, lat_add_zero]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mp h)), ring_mul_zero]

-- ============================================================================
-- Section 6: Part 4 — Non-Symmorphic Obstruction on `pg`
-- ============================================================================

private lemma part4_pg :
    (¬ ∃ s : Bool → CrystElem crystPG,
      (∀ g, crystProj crystPG (s g) = g) ∧
      (∀ g₁ g₂, s (grpZ2.mul g₁ g₂) = crystMul crystPG (s g₁) (s g₂))) ∧
    (∀ g v, charActVal crystPG ringInt g charPG v = charPG.val v) ∧
    (mackeyCocycle crystPG ringInt charPG true true = (-1 : Int)) := by
  refine ⟨?_, ?_, rfl⟩
  · rintro ⟨s, hproj, hmul⟩
    have hf : (s false).2 = false := hproj false
    have ht : (s true).2 = true := hproj true
    have h0 : s false = crystMul crystPG (s false) (s false) := hmul false false
    have h0x : (s false).1.1 = 0 := by
      have h1 := congrArg (fun p => p.1.1) h0
      simp [crystMul, crystPG, latZ2, hf] at h1
      omega
    have h2 : s false = crystMul crystPG (s true) (s true) := hmul true true
    have h2x := congrArg (fun p => p.1.1) h2
    simp [crystMul, crystPG, latZ2, ht, h0x] at h2x
    omega
  · intro g v
    cases g <;> rfl

-- ============================================================================
-- Main Theorem
-- ============================================================================

theorem OMA.solution : type_of% @OMA.S_mo_101104.main :=
  ⟨part1_cryst, part2_mackey, part3_fourier, part4_pg⟩
