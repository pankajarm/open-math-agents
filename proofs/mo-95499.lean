import OMAStatements.S_mo_95499

open OMA.S_mo_95499

/-! ### Helper 1: `finEqAux` characterization -/

private lemma finEqAux_true_iff {α : Type} (eqb : α → α → Bool)
    (heqb : ∀ a b, eqb a b = true ↔ a = b) :
    ∀ (k n : Nat) (hk : k ≤ n) (f g : Fin n → α),
      finEqAux eqb k n hk f g = true ↔ ∀ i : Fin n, i.val < k → f i = g i := by
  intro k
  induction k with
  | zero =>
    intro n _ f g
    simp only [finEqAux]
    constructor
    · intro _ i hi; omega
    · intro _; trivial
  | succ k ih =>
    intro n hk f g
    simp only [finEqAux, Bool.and_eq_true, ih n (Nat.le_of_succ_le hk) f g, heqb]
    constructor
    · rintro ⟨hprev, hlast⟩ i hi
      by_cases h : i.val < k
      · exact hprev i h
      · have heq : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega)
        rw [heq]; exact hlast
    · intro hall
      exact ⟨fun i hi => hall i (Nat.lt_succ_of_lt hi), hall ⟨k, hk⟩ (Nat.lt_succ_self k)⟩

private lemma finEqFin_iff {n : Nat} (f g : Fin n → Fin n) :
    finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) f g = true ↔ ∀ i, f i = g i := by
  rw [finEqAux_true_iff _ (fun a b => by
    simp only [decide_eq_true_eq]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩)]
  exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩

private lemma finEqBool_iff {n : Nat} (f g : Fin n → Bool) :
    finEqAux (fun a b => a == b) n n (Nat.le_refl n) f g = true ↔ ∀ i, f i = g i := by
  rw [finEqAux_true_iff _ (fun a b => beq_iff_eq)]
  exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩

/-! ### Helper 2: `signParity` and `signChar` properties -/

private lemma signParityAux_congr {k n : Nat} (hk : k ≤ n) {ε₁ ε₂ : Fin n → Bool}
    (h : ∀ i : Fin n, i.val < k → ε₁ i = ε₂ i) :
    signParityAux k n hk ε₁ = signParityAux k n hk ε₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [signParityAux, ih (Nat.le_of_succ_le hk) (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h ⟨k, hk⟩ (Nat.lt_succ_self k)]

private lemma signParity_congr {n : Nat} {ε₁ ε₂ : Fin n → Bool} (h : ∀ i, ε₁ i = ε₂ i) :
    signParity ε₁ = signParity ε₂ :=
  signParityAux_congr (Nat.le_refl n) (fun i _ => h i)

private lemma signParityAux_xor {k n : Nat} (hk : k ≤ n) (ε₁ ε₂ : Fin n → Bool) :
    signParityAux k n hk (signXor ε₁ ε₂) =
      xor (signParityAux k n hk ε₁) (signParityAux k n hk ε₂) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [signParityAux, signXor, ih (Nat.le_of_succ_le hk)]
    cases signParityAux k n (Nat.le_of_succ_le hk) ε₁ <;>
    cases signParityAux k n (Nat.le_of_succ_le hk) ε₂ <;>
    cases ε₁ ⟨k, hk⟩ <;> cases ε₂ ⟨k, hk⟩ <;> rfl

private lemma signParity_xor {n : Nat} (ε₁ ε₂ : Fin n → Bool) :
    signParity (signXor ε₁ ε₂) = xor (signParity ε₁) (signParity ε₂) :=
  signParityAux_xor (Nat.le_refl n) ε₁ ε₂

private lemma signParity_snoc {n : Nat} (b : Bool) (ε : Fin n → Bool) :
    signParity (signSnoc b ε) = xor (signParity ε) b := by
  unfold signParity
  have haux : ∀ (k : Nat) (hk : k ≤ n),
      signParityAux k (n + 1) (Nat.le_succ_of_le hk) (signSnoc b ε) = signParityAux k n hk ε := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [signParityAux, ih (Nat.le_of_succ_le hk), signSnoc]
      rw [dif_pos (Nat.lt_of_succ_le hk)]
  simp only [signParityAux, haux n (Nat.le_refl n), signSnoc, Nat.lt_irrefl, ↓reduceDIte]

private lemma signCharAux_congr {k n : Nat} (hk : k ≤ n) {A₁ A₂ ε₁ ε₂ : Fin n → Bool}
    (hA : ∀ i : Fin n, i.val < k → A₁ i = A₂ i)
    (hε : ∀ i : Fin n, i.val < k → ε₁ i = ε₂ i) :
    signCharAux k n hk A₁ ε₁ = signCharAux k n hk A₂ ε₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [signCharAux,
      ih (Nat.le_of_succ_le hk) (fun i hi => hA i (Nat.lt_succ_of_lt hi))
        (fun i hi => hε i (Nat.lt_succ_of_lt hi)),
      hA ⟨k, hk⟩ (Nat.lt_succ_self k), hε ⟨k, hk⟩ (Nat.lt_succ_self k)]

private lemma signChar_congr {n : Nat} {A₁ A₂ ε₁ ε₂ : Fin n → Bool}
    (hA : ∀ i, A₁ i = A₂ i) (hε : ∀ i, ε₁ i = ε₂ i) :
    signChar A₁ ε₁ = signChar A₂ ε₂ :=
  signCharAux_congr (Nat.le_refl n) (fun i _ => hA i) (fun i _ => hε i)

private lemma signCharAux_xor_right {k n : Nat} (hk : k ≤ n) (A ε₁ ε₂ : Fin n → Bool) :
    signCharAux k n hk A (signXor ε₁ ε₂) =
      signCharAux k n hk A ε₁ * signCharAux k n hk A ε₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [signCharAux, signXor, ih (Nat.le_of_succ_le hk)]
    by_cases hA : A ⟨k, hk⟩ = true <;> by_cases h1 : ε₁ ⟨k, hk⟩ = true <;>
      by_cases h2 : ε₂ ⟨k, hk⟩ = true <;> simp [hA, h1, h2] <;> grind

private lemma signChar_xor_right {n : Nat} (A ε₁ ε₂ : Fin n → Bool) :
    signChar A (signXor ε₁ ε₂) = signChar A ε₁ * signChar A ε₂ :=
  signCharAux_xor_right (Nat.le_refl n) A ε₁ ε₂

private lemma signCharAux_sq {k n : Nat} (hk : k ≤ n) (A ε : Fin n → Bool) :
    signCharAux k n hk A ε * signCharAux k n hk A ε = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [signCharAux]
    have h := ih (Nat.le_of_succ_le hk)
    by_cases hA : A ⟨k, hk⟩ = true <;> by_cases h1 : ε ⟨k, hk⟩ = true <;>
      simp [hA, h1, h, Int.neg_mul_neg]

private lemma signChar_sq {n : Nat} (A ε : Fin n → Bool) :
    signChar A ε * signChar A ε = 1 :=
  signCharAux_sq (Nat.le_refl n) A ε

private lemma signCharAux_true {k n : Nat} (hk : k ≤ n) (ε : Fin n → Bool) :
    signCharAux k n hk (fun _ => true) ε = if signParityAux k n hk ε then -1 else 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [signCharAux, signParityAux, ih (Nat.le_of_succ_le hk)]
    by_cases hp : signParityAux k n (Nat.le_of_succ_le hk) ε = true <;>
      by_cases h1 : ε ⟨k, hk⟩ = true <;> simp [hp, h1]

private lemma signCharAux_not_mul {k n : Nat} (hk : k ≤ n) (A ε : Fin n → Bool) :
    signCharAux k n hk (fun i => !(A i)) ε * signCharAux k n hk A ε =
      signCharAux k n hk (fun _ => true) ε := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [signCharAux]
    have h := ih (Nat.le_of_succ_le hk)
    by_cases hA : A ⟨k, hk⟩ = true <;> by_cases h1 : ε ⟨k, hk⟩ = true <;> simp [hA, h1] <;> grind

private lemma signChar_not {n : Nat} (A ε : Fin n → Bool) (heven : signParity ε = false) :
    signChar (fun i => !(A i)) ε = signChar A ε := by
  have h1 := signCharAux_not_mul (Nat.le_refl n) A ε
  have h2 := signCharAux_true (Nat.le_refl n) ε
  unfold signParity at heven
  rw [heven] at h2
  have h3 : signChar (fun i => !(A i)) ε * signChar A ε = 1 := by
    unfold signChar; rw [h1, h2]; rfl
  have h4 := signChar_sq A ε
  have h5 := congrArg (· * signChar A ε) h3
  rw [Int.mul_assoc, h4, Int.mul_one, Int.one_mul] at h5
  exact h5

/-! ### Helper 3: `signVecsWithParity` enumeration & foldr lemmas -/

private lemma foldr_add_shift {α : Type} (L : List α) (f : α → Int) (c : Int) :
    L.foldr (fun x acc => f x + acc) c = L.foldr (fun x acc => f x + acc) 0 + c := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, ih]; omega

private lemma foldr_append {α : Type} (L₁ L₂ : List α) (f : α → Int) :
    (L₁ ++ L₂).foldr (fun x acc => f x + acc) 0 =
      L₁.foldr (fun x acc => f x + acc) 0 + L₂.foldr (fun x acc => f x + acc) 0 := by
  induction L₁ with
  | nil => simp
  | cons a t ih => simp only [List.cons_append, List.foldr_cons, ih]; omega

private lemma foldr_map {α β : Type} (L : List α) (g : α → β) (f : β → Int) :
    (L.map g).foldr (fun x acc => f x + acc) 0 = L.foldr (fun x acc => f (g x) + acc) 0 := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.foldr_cons, ih]

private lemma foldr_congr {α : Type} (L : List α) (f g : α → Int) (h : ∀ x ∈ L, f x = g x) :
    L.foldr (fun x acc => f x + acc) 0 = L.foldr (fun x acc => g x + acc) 0 := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons, h a (List.Mem.head t),
      ih (fun x hx => h x (List.Mem.tail a hx))]

private lemma foldr_zero {α : Type} (L : List α) (f : α → Int) (h : ∀ x ∈ L, f x = 0) :
    L.foldr (fun x acc => f x + acc) 0 = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons, h a (List.Mem.head t),
      ih (fun x hx => h x (List.Mem.tail a hx))]
    rfl

private lemma foldr_const {α : Type} (L : List α) (c : Int) :
    L.foldr (fun _ acc => c + acc) 0 = (L.length : Int) * c := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, List.length_cons, ih, Int.natCast_add]
    grind

private lemma foldr_mul_left {α : Type} (L : List α) (c : Int) (f : α → Int) :
    L.foldr (fun x acc => c * f x + acc) 0 = c * L.foldr (fun x acc => f x + acc) 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, ih, Int.mul_add]

private lemma signVecs_parity {n : Nat} : ∀ (p : Bool) (ε : Fin n → Bool),
    ε ∈ signVecsWithParity n p → signParity ε = p := by
  induction n with
  | zero =>
    intro p ε hε
    cases p
    · simp only [signVecsWithParity] at hε; rfl
    · simp only [signVecsWithParity] at hε; cases hε
  | succ n ih =>
    intro p ε hε
    simp only [signVecsWithParity, List.mem_append, List.mem_map] at hε
    rcases hε with ⟨ε', hε', rfl⟩ | ⟨ε', hε', rfl⟩
    · rw [signParity_snoc, ih p ε' hε']; cases p <;> rfl
    · rw [signParity_snoc, ih (!p) ε' hε']; cases p <;> rfl

private lemma foldr_signVecs_delta {n : Nat} :
    ∀ (p : Bool) (δ : Fin n → Bool) (F : (Fin n → Bool) → Int)
      (_hF : ∀ ε₁ ε₂, (∀ i, ε₁ i = ε₂ i) → F ε₁ = F ε₂),
      (signVecsWithParity n p).foldr (fun ε acc =>
        (if finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε δ then F ε else 0) + acc) 0 =
        if signParity δ = p then F δ else 0 := by
  induction n with
  | zero =>
    intro p δ F hF
    cases p
    · simp only [signVecsWithParity, List.foldr_cons, List.foldr_nil, finEqAux, ↓reduceIte,
        Int.add_zero]
      have hpar : signParity δ = false := rfl
      rw [if_pos hpar]
      exact hF _ δ (fun i => Fin.elim0 i)
    · simp only [signVecsWithParity, List.foldr_nil]
      have hpar : signParity δ = false := rfl
      rw [hpar]; rfl
  | succ n ih =>
    intro p δ F hF
    simp only [signVecsWithParity]
    rw [foldr_append, foldr_map, foldr_map]
    let δ' : Fin n → Bool := fun i => δ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let b : Bool := δ ⟨n, Nat.lt_succ_self n⟩
    have hδ_eq : ∀ i : Fin (n + 1), signSnoc b δ' i = δ i := by
      intro i
      dsimp only [signSnoc, δ', b]
      by_cases h : i.val < n
      · simp [h]
      · have hi := i.isLt
        have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by omega)
        simp [heq]
    have hpar_δ : signParity δ = xor (signParity δ') b := by
      rw [← signParity_congr hδ_eq, signParity_snoc]
    have hbranch : ∀ (c : Bool) (q : Bool),
        (signVecsWithParity n q).foldr (fun ε acc =>
          (if finEqAux (fun a b => a == b) (n + 1) (n + 1) (Nat.le_refl _) (signSnoc c ε) δ
            then F (signSnoc c ε) else 0) + acc) 0 =
        if c = b then (if signParity δ' = q then F δ else 0) else 0 := by
      intro c q
      by_cases hcb : c = b
      · rw [hcb]
        have hcongr := foldr_congr (signVecsWithParity n q)
          (fun ε => if finEqAux (fun a b => a == b) (n + 1) (n + 1) (Nat.le_refl _) (signSnoc b ε) δ
            then F (signSnoc b ε) else 0)
          (fun ε => if finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε δ'
            then F (signSnoc b ε) else 0)
          (fun ε _ => by
            have hiff : finEqAux (fun a b => a == b) (n + 1) (n + 1) (Nat.le_refl _) (signSnoc b ε) δ = true ↔
                finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε δ' = true := by
              rw [finEqBool_iff, finEqBool_iff]
              constructor
              · intro h i; have := h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
                simp only [signSnoc, i.isLt, ↓reduceDIte] at this; exact this
              · intro h i
                by_cases hi : i.val < n
                · simp only [signSnoc, hi, ↓reduceDIte]; exact h ⟨i.val, hi⟩
                · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by omega)
                  subst heq; simp [signSnoc, b]
            cases h1 : finEqAux (fun a b => a == b) (n + 1) (n + 1) (Nat.le_refl _) (signSnoc b ε) δ <;>
            cases h2 : finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε δ'
            · rfl
            · exact False.elim (by have := hiff.mpr h2; rw [h1] at this; cases this)
            · exact False.elim (by have := hiff.mp h1; rw [h2] at this; cases this)
            · rfl)
        rw [hcongr, ih q δ' (fun ε => F (signSnoc b ε)) (fun ε₁ ε₂ h => hF _ _ (fun i => by
          dsimp only [signSnoc]; split; exact h _; rfl))]
        rw [if_pos rfl]
        by_cases hq : signParity δ' = q
        · rw [if_pos hq, if_pos hq]
          exact hF _ _ hδ_eq
        · rw [if_neg hq, if_neg hq]
      · rw [if_neg hcb]
        apply foldr_zero
        intro ε _
        have hne : finEqAux (fun a b => a == b) (n + 1) (n + 1) (Nat.le_refl _) (signSnoc c ε) δ = false := by
          cases h : finEqAux (fun a b => a == b) (n + 1) (n + 1) (Nat.le_refl _) (signSnoc c ε) δ
          · rfl
          · exfalso
            have hall := (finEqBool_iff _ _).mp h
            have := hall ⟨n, Nat.lt_succ_self n⟩
            simp only [signSnoc, Nat.lt_irrefl, ↓reduceDIte] at this
            exact hcb this
        rw [hne]; rfl
    rw [hbranch false p, hbranch true (!p), hpar_δ]
    cases b <;> cases p <;> cases signParity δ' <;> simp

private lemma foldr_signVecs_unique {n : Nat} (p : Bool) (δ : Fin n → Bool) (hδ : signParity δ = p)
    (F : (Fin n → Bool) → Int) (hF : ∀ ε₁ ε₂, (∀ i, ε₁ i = ε₂ i) → F ε₁ = F ε₂) :
    (signVecsWithParity n p).foldr (fun ε acc =>
      if finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε δ then F ε + acc else acc) 0 = F δ := by
  have hcongr : (signVecsWithParity n p).foldr (fun ε acc =>
      if finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε δ then F ε + acc else acc) 0 =
      (signVecsWithParity n p).foldr (fun ε acc =>
      (if finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε δ then F ε else 0) + acc) 0 := by
    induction signVecsWithParity n p with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldr_cons, ih]
      cases finEqAux (fun a b => a == b) n n (Nat.le_refl n) a δ <;> simp
  rw [hcongr, foldr_signVecs_delta p δ F hF, if_pos hδ]

/-! ### Helper 4: Invariance of `signParity` and `signChar` under permutations -/

private lemma signParity_perm_aux {n : Nat} (σ : Perm n) :
    ∀ (k : Nat) (ε : Fin n → Bool),
      (signVecsWithParity n false).length = (signVecsWithParity n false).length → True := by
  intro _ _ _; trivial

-- Direct proof: `signParity (ε ∘ σ) = signParity ε` and `signChar A (ε ∘ σ⁻¹) = signChar (A ∘ σ) ε`
-- by counting true entries (induction on number of `true` entries in `ε`)!
private def countTrueFin : ∀ (k n : Nat), k ≤ n → (Fin n → Bool) → Nat
  | 0, _, _, _ => 0
  | k + 1, n, hk, f => (if f ⟨k, hk⟩ then 1 else 0) + countTrueFin k n (Nat.le_of_succ_le hk) f

private lemma countTrueFin_congr {k n : Nat} (hk : k ≤ n) {f g : Fin n → Bool}
    (h : ∀ i : Fin n, i.val < k → f i = g i) :
    countTrueFin k n hk f = countTrueFin k n hk g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [countTrueFin, h ⟨k, hk⟩ (Nat.lt_succ_self k),
      ih (Nat.le_of_succ_le hk) (fun i hi => h i (Nat.lt_succ_of_lt hi))]

private lemma signParityAux_eq_decide_mod {k n : Nat} (hk : k ≤ n) (ε : Fin n → Bool) :
    signParityAux k n hk ε = decide (countTrueFin k n hk ε % 2 = 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [signParityAux, countTrueFin, ih (Nat.le_of_succ_le hk)]
    by_cases hε : ε ⟨k, hk⟩ = true <;> simp [hε] <;>
    · by_cases h : countTrueFin k n (Nat.le_of_succ_le hk) ε % 2 = 1 <;> simp [h] <;> omega

private lemma signCharAux_eq_pow {k n : Nat} (hk : k ≤ n) (A ε : Fin n → Bool) :
    signCharAux k n hk A ε =
      if countTrueFin k n hk (fun i => A i && ε i) % 2 = 1 then -1 else 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [signCharAux, countTrueFin, ih (Nat.le_of_succ_le hk)]
    by_cases hA : A ⟨k, hk⟩ = true <;> by_cases hε : ε ⟨k, hk⟩ = true <;> simp [hA, hε] <;>
    · by_cases h : countTrueFin k n (Nat.le_of_succ_le hk) (fun i => A i && ε i) % 2 = 1 <;>
        simp [h] <;> omega

private lemma countTrueFin_eq_zero_iff {k n : Nat} (hk : k ≤ n) (f : Fin n → Bool) :
    countTrueFin k n hk f = 0 ↔ ∀ i : Fin n, i.val < k → f i = false := by
  induction k with
  | zero =>
    exact ⟨fun _ i hi => by omega, fun _ => rfl⟩
  | succ k ih =>
    simp only [countTrueFin]
    constructor
    · intro h i hi
      have h1 : (if f ⟨k, hk⟩ = true then 1 else 0) = 0 := by omega
      have h2 : countTrueFin k n (Nat.le_of_succ_le hk) f = 0 := by omega
      have hlast : f ⟨k, hk⟩ = false := by cases hf : f ⟨k, hk⟩; rfl; simp [hf] at h1
      by_cases hlt : i.val < k
      · exact (ih (Nat.le_of_succ_le hk)).mp h2 i hlt
      · have heq : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega)
        rw [heq]; exact hlast
    · intro hall
      have hlast := hall ⟨k, hk⟩ (Nat.lt_succ_self k)
      have hrest := (ih (Nat.le_of_succ_le hk)).mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))
      simp [hlast, hrest]

private lemma countTrueFin_erase {k n : Nat} (hk : k ≤ n) (f : Fin n → Bool)
    (i₀ : Fin n) (hi₀_lt : i₀.val < k) (hi₀ : f i₀ = true) :
    countTrueFin k n hk f = 1 + countTrueFin k n hk (fun i => if i = i₀ then false else f i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [countTrueFin]
    by_cases hlast : i₀.val = k
    · have heq : i₀ = ⟨k, hk⟩ := Fin.ext hlast
      subst heq
      simp only [hi₀, ↓reduceIte, Bool.false_eq_true, Nat.zero_add]
      have hcongr := countTrueFin_congr (Nat.le_of_succ_le hk)
        (f := f) (g := fun i => if i = ⟨k, hk⟩ then false else f i)
        (fun i hi => by
          have hne : i ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; omega
          simp [hne])
      rw [hcongr]
    · have hlt : i₀.val < k := by omega
      have hne : (⟨k, hk⟩ : Fin n) ≠ i₀ := fun h => hlast (congrArg Fin.val h).symm
      simp only [hne, ↓reduceIte]
      rw [ih (Nat.le_of_succ_le hk) hlt]
      omega

private lemma countTrueFin_perm {n : Nat} (σ : Perm n) :
    ∀ (m : Nat) (f : Fin n → Bool),
      countTrueFin n n (Nat.le_refl n) f = m →
      countTrueFin n n (Nat.le_refl n) (fun i => f (σ.toFun i)) = m := by
  intro m
  induction m with
  | zero =>
    intro f hf
    have hall := (countTrueFin_eq_zero_iff (Nat.le_refl n) f).mp hf
    exact (countTrueFin_eq_zero_iff (Nat.le_refl n) _).mpr (fun i _ => hall (σ.toFun i) (σ.toFun i).isLt)
  | succ m ih =>
    intro f hf
    have hex : ∃ i₀ : Fin n, f i₀ = true :=
      Classical.byContradiction fun hno => by
        have hall : ∀ i : Fin n, i.val < n → f i = false := fun i _ => by
          cases hfi : f i
          · rfl
          · exact False.elim (hno ⟨i, hfi⟩)
        have := (countTrueFin_eq_zero_iff (Nat.le_refl n) f).mpr hall
        omega
    obtain ⟨i₀, hi₀⟩ := hex
    let f' : Fin n → Bool := fun i => if i = i₀ then false else f i
    have hf_erase := countTrueFin_erase (Nat.le_refl n) f i₀ i₀.isLt hi₀
    have hf'_eq : countTrueFin n n (Nat.le_refl n) f' = m := by
      change countTrueFin n n (Nat.le_refl n) (fun i => if i = i₀ then false else f i) = m
      omega
    have hσi₀ : f (σ.toFun (σ.invFun i₀)) = true := by rw [σ.right_inv]; exact hi₀
    have hcomp_erase := countTrueFin_erase (Nat.le_refl n) (fun i => f (σ.toFun i))
      (σ.invFun i₀) (σ.invFun i₀).isLt hσi₀
    have hcongr : countTrueFin n n (Nat.le_refl n) (fun i => if i = σ.invFun i₀ then false else f (σ.toFun i)) =
        countTrueFin n n (Nat.le_refl n) (fun i => f' (σ.toFun i)) := by
      apply countTrueFin_congr
      intro i _
      dsimp only [f']
      by_cases h : i = σ.invFun i₀
      · subst h; simp [σ.right_inv]
      · have hne : σ.toFun i ≠ i₀ := fun heq => h (by have := congrArg σ.invFun heq; rwa [σ.left_inv] at this)
        simp [h, hne]
    rw [hcomp_erase, hcongr, ih f' hf'_eq]
    omega

private lemma signParity_comp_perm {n : Nat} (σ : Perm n) (ε : Fin n → Bool) :
    signParity (fun i => ε (σ.toFun i)) = signParity ε := by
  unfold signParity
  rw [signParityAux_eq_decide_mod, signParityAux_eq_decide_mod,
    countTrueFin_perm σ _ ε rfl]

private lemma signChar_comp_perm {n : Nat} (σ : Perm n) (A ε : Fin n → Bool) :
    signChar A (fun i => ε (σ.invFun i)) = signChar (fun i => A (σ.toFun i)) ε := by
  unfold signChar
  rw [signCharAux_eq_pow, signCharAux_eq_pow]
  have h := countTrueFin_perm σ _ (fun i => A i && ε (σ.invFun i)) rfl
  have hcongr : countTrueFin n n (Nat.le_refl n) (fun i => A (σ.toFun i) && ε (σ.invFun (σ.toFun i))) =
      countTrueFin n n (Nat.le_refl n) (fun i => A (σ.toFun i) && ε i) := by
    apply countTrueFin_congr
    intro i _
    rw [σ.left_inv]
  rw [hcongr] at h
  rw [h]

/-! ### Helper 5: Evaluation formulas for `evenSignCoeff`, `mulRightEvenSign`, `mulLeftEvenSign`, `mulEvenSignEvenSign` -/

private lemma evenSignCoeff_eq {n : Nat} (A : Fin n → Bool) (g : WDn n) :
    evenSignCoeff A g =
      if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun
      then signChar A g.sign else 0 := by
  unfold evenSignCoeff
  cases hperm : finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    induction signVecsWithParity n false with | nil => rfl | cons _ _ ih => exact ih
  · simp only [Bool.true_and, ↓reduceIte]
    exact foldr_signVecs_unique false g.sign g.even (signChar A) (fun _ _ h => signChar_congr (fun _ => rfl) h)

private lemma mulEvenSignEvenSign_eq {n : Nat} (A B : Fin n → Bool) (g : WDn n) :
    mulEvenSignEvenSign A B g =
      if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun
      then signChar B g.sign *
        (signVecsWithParity n false).foldr (fun ε acc => signChar A ε * signChar B ε + acc) 0
      else 0 := by
  unfold mulEvenSignEvenSign
  cases hperm : finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hinner : (signVecsWithParity n false).foldr (fun _ (acc₂ : Int) => acc₂) 0 = 0 := by
      have h : ∀ L : List (Fin n → Bool), L.foldr (fun _ (acc₂ : Int) => acc₂) 0 = 0 := by
        intro L; induction L with | nil => rfl | cons _ _ ih => exact ih
      exact h _
    simp only [hinner, Int.add_zero]
  · simp only [Bool.true_and, ↓reduceIte]
    have hinner : ∀ ε₁ ∈ signVecsWithParity n false,
        (signVecsWithParity n false).foldr (fun ε₂ acc₂ =>
          if finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor ε₁ ε₂) g.sign
          then signChar A ε₁ * signChar B ε₂ + acc₂
          else acc₂) 0 =
        signChar B g.sign * (signChar A ε₁ * signChar B ε₁) := by
      intro ε₁ hε₁
      have hpar1 := signVecs_parity false ε₁ hε₁
      have hpar_xor : signParity (signXor ε₁ g.sign) = false := by
        rw [signParity_xor, hpar1, g.even]; rfl
      have hcongr : (signVecsWithParity n false).foldr (fun ε₂ acc₂ =>
          if finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor ε₁ ε₂) g.sign
          then signChar A ε₁ * signChar B ε₂ + acc₂
          else acc₂) 0 =
        (signVecsWithParity n false).foldr (fun ε₂ acc₂ =>
          if finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε₂ (signXor ε₁ g.sign)
          then signChar A ε₁ * signChar B ε₂ + acc₂
          else acc₂) 0 := by
        induction signVecsWithParity n false with
        | nil => rfl
        | cons ε₂ t ih =>
          simp only [List.foldr_cons, ih]
          have hiff : finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor ε₁ ε₂) g.sign = true ↔
              finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε₂ (signXor ε₁ g.sign) = true := by
            rw [finEqBool_iff, finEqBool_iff]
            constructor
            · intro h i; have := h i; dsimp only [signXor] at this ⊢
              cases h1 : ε₁ i <;> cases h2 : ε₂ i <;> cases h3 : g.sign i <;> simp [h1, h2, h3] at this ⊢
            · intro h i; have := h i; dsimp only [signXor] at this ⊢
              cases h1 : ε₁ i <;> cases h2 : ε₂ i <;> cases h3 : g.sign i <;> simp [h1, h2, h3] at this ⊢
          cases h1 : finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor ε₁ ε₂) g.sign <;>
          cases h2 : finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε₂ (signXor ε₁ g.sign)
          · rfl
          · exact False.elim (by have := hiff.mpr h2; rw [h1] at this; cases this)
          · exact False.elim (by have := hiff.mp h1; rw [h2] at this; cases this)
          · rfl
      rw [hcongr, foldr_signVecs_unique false (signXor ε₁ g.sign) hpar_xor
        (fun ε₂ => signChar A ε₁ * signChar B ε₂)
        (fun _ _ h => congrArg _ (signChar_congr (fun _ => rfl) h))]
      rw [signChar_xor_right]
      grind
    have houter : (signVecsWithParity n false).foldr (fun ε₁ acc₁ =>
        acc₁ + (signVecsWithParity n false).foldr (fun ε₂ acc₂ =>
          if finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor ε₁ ε₂) g.sign
          then signChar A ε₁ * signChar B ε₂ + acc₂
          else acc₂) 0) 0 =
      (signVecsWithParity n false).foldr (fun ε₁ acc₁ =>
        signChar B g.sign * (signChar A ε₁ * signChar B ε₁) + acc₁) 0 := by
      have hcomm : ∀ (L : List (Fin n → Bool)) (F G : (Fin n → Bool) → Int),
          (∀ x ∈ L, F x = G x) →
          L.foldr (fun x acc => acc + F x) 0 = L.foldr (fun x acc => G x + acc) 0 := by
        intro L F G hFG
        induction L with
        | nil => rfl
        | cons a t ih =>
          simp only [List.foldr_cons, hFG a (List.Mem.head t),
            ih (fun x hx => hFG x (List.Mem.tail a hx))]
          omega
      exact hcomm _ _ _ hinner
    rw [houter, foldr_mul_left]

private lemma foldr_signVecs_xor_shift {n : Nat} (τ : Fin n → Bool) (hτ : signParity τ = false)
    (F : (Fin n → Bool) → Int) (hF : ∀ ε₁ ε₂, (∀ i, ε₁ i = ε₂ i) → F ε₁ = F ε₂) :
    (signVecsWithParity n false).foldr (fun ε acc => F (signXor ε τ) + acc) 0 =
      (signVecsWithParity n false).foldr (fun ε acc => F ε + acc) 0 := by
  have hgen : ∀ (m : Nat) (p : Bool) (τ : Fin m → Bool)
      (F : (Fin m → Bool) → Int),
      (∀ ε₁ ε₂, (∀ i, ε₁ i = ε₂ i) → F ε₁ = F ε₂) →
      (signVecsWithParity m p).foldr (fun ε acc => F (signXor ε τ) + acc) 0 =
        (signVecsWithParity m (xor p (signParity τ))).foldr (fun ε acc => F ε + acc) 0 := by
    intro m
    induction m with
    | zero =>
      intro p τ F hF
      have hpar : signParity τ = false := rfl
      rw [hpar]
      cases p
      · simp only [Bool.xor_false, signVecsWithParity, List.foldr_cons, List.foldr_nil, Int.add_zero]
        exact hF _ _ (fun i => Fin.elim0 i)
      · simp only [Bool.xor_false, signVecsWithParity, List.foldr_nil]
    | succ m ih =>
      intro p τ F hF
      let τ' : Fin m → Bool := fun i => τ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let b : Bool := τ ⟨m, Nat.lt_succ_self m⟩
      have hτ_eq : ∀ i : Fin (m + 1), signSnoc b τ' i = τ i := by
        intro i; dsimp only [signSnoc, τ', b]
        by_cases h : i.val < m
        · simp [h]
        · have hi := i.isLt
          have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
          simp [heq]
      have hpar_τ : signParity τ = xor (signParity τ') b := by
        rw [← signParity_congr hτ_eq, signParity_snoc]
      simp only [signVecsWithParity]
      rw [foldr_append, foldr_map, foldr_map, foldr_append, foldr_map, foldr_map]
      have hsnoc_xor : ∀ (c : Bool) (ε : Fin m → Bool) (i : Fin (m + 1)),
          signXor (signSnoc c ε) τ i = signSnoc (xor c b) (signXor ε τ') i := by
        intro c ε i
        dsimp only [signXor, signSnoc, τ', b]
        by_cases h : i.val < m
        · simp [h]
        · have hi := i.isLt
          have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by omega)
          subst heq; simp
      have hc0 : (signVecsWithParity m p).foldr (fun ε acc => F (signXor (signSnoc false ε) τ) + acc) 0 =
          (signVecsWithParity m (xor p (signParity τ'))).foldr (fun ε acc => F (signSnoc b ε) + acc) 0 := by
        rw [foldr_congr _ _ (fun ε => F (signSnoc b (signXor ε τ'))) (fun ε _ => hF _ _ (fun i => by
          rw [hsnoc_xor false ε i]; simp))]
        exact ih p τ' (fun ε => F (signSnoc b ε)) (fun ε₁ ε₂ h => hF _ _ (fun i => by
          dsimp only [signSnoc]; split; exact h _; rfl))
      have hc1 : (signVecsWithParity m (!p)).foldr (fun ε acc => F (signXor (signSnoc true ε) τ) + acc) 0 =
          (signVecsWithParity m (xor (!p) (signParity τ'))).foldr (fun ε acc => F (signSnoc (!b) ε) + acc) 0 := by
        rw [foldr_congr _ _ (fun ε => F (signSnoc (!b) (signXor ε τ'))) (fun ε _ => hF _ _ (fun i => by
          rw [hsnoc_xor true ε i]; simp))]
        exact ih (!p) τ' (fun ε => F (signSnoc (!b) ε)) (fun ε₁ ε₂ h => hF _ _ (fun i => by
          dsimp only [signSnoc]; split; exact h _; rfl))
      rw [hc0, hc1, hpar_τ]
      cases b <;> cases p <;> cases signParity τ' <;> simp <;> omega
  have h := hgen n false τ F hF
  rw [hτ] at h
  exact h

private lemma mulRightEvenSign_permElem {n : Nat} (σ : Perm n) (A : Fin n → Bool) (g : WDn n) :
    mulRightEvenSign (permElem σ) A g =
      if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) σ.toFun g.perm.toFun
      then signChar A g.sign else 0 := by
  unfold mulRightEvenSign permElem wdnOfPerm
  simp only [List.foldr_cons, List.foldr_nil, Int.zero_add, Int.one_mul]
  cases hperm : finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) σ.toFun g.perm.toFun
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    induction signVecsWithParity n false with | nil => rfl | cons _ _ ih => exact ih
  · simp only [Bool.true_and, ↓reduceIte]
    have hcongr : (signVecsWithParity n false).foldr (fun ε acc₂ =>
        if finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor (fun _ => false) ε) g.sign
        then signChar A ε + acc₂ else acc₂) 0 =
      (signVecsWithParity n false).foldr (fun ε acc₂ =>
        if finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε g.sign
        then signChar A ε + acc₂ else acc₂) 0 := by
      induction signVecsWithParity n false with
      | nil => rfl
      | cons ε t ih =>
        simp only [List.foldr_cons, ih]
        have heq : (signXor (fun _ => false) ε) = ε := by
          funext i; simp [signXor]
        rw [heq]
    rw [hcongr]
    exact foldr_signVecs_unique false g.sign g.even (signChar A) (fun _ _ h => signChar_congr (fun _ => rfl) h)

private lemma mulLeftEvenSign_permElem {n : Nat} (A : Fin n → Bool) (σ : Perm n) (g : WDn n) :
    mulLeftEvenSign A (permElem σ) g =
      if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) σ.toFun g.perm.toFun
      then signChar (fun i => A (σ.toFun i)) g.sign else 0 := by
  unfold mulLeftEvenSign permElem wdnOfPerm
  simp only [List.foldr_cons, List.foldr_nil, Int.mul_one]
  cases hperm : finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) σ.toFun g.perm.toFun
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
    induction signVecsWithParity n false with | nil => rfl | cons _ _ ih => exact ih
  · simp only [Bool.true_and, ↓reduceIte]
    let δ : Fin n → Bool := fun i => g.sign (σ.invFun i)
    have hpar_δ : signParity δ = false := by
      let σinv : Perm n := ⟨σ.invFun, σ.toFun, σ.right_inv, σ.left_inv⟩
      change signParity (fun i => g.sign (σinv.toFun i)) = false
      rw [signParity_comp_perm σinv g.sign, g.even]
    have hcongr : (signVecsWithParity n false).foldr (fun ε acc =>
        acc + if finEqAux (fun a b => a == b) n n (Nat.le_refl n)
            (signXor (fun i => ε (σ.toFun i)) (fun _ => false)) g.sign
          then signChar A ε + 0 else 0) 0 =
      (signVecsWithParity n false).foldr (fun ε acc =>
        if finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε δ
        then signChar A ε + acc else acc) 0 := by
      induction signVecsWithParity n false with
      | nil => rfl
      | cons ε t ih =>
        simp only [List.foldr_cons]
        rw [ih]
        have hiff : finEqAux (fun a b => a == b) n n (Nat.le_refl n)
              (signXor (fun i => ε (σ.toFun i)) (fun _ => false)) g.sign = true ↔
            finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε δ = true := by
          rw [finEqBool_iff, finEqBool_iff]
          constructor
          · intro h i
            have := h (σ.invFun i)
            simp only [signXor, Bool.xor_false, σ.right_inv] at this
            exact this
          · intro h i
            have := h (σ.toFun i)
            simp only [signXor, Bool.xor_false, δ, σ.left_inv] at this ⊢
            exact this
        cases h1 : finEqAux (fun a b => a == b) n n (Nat.le_refl n)
            (signXor (fun i => ε (σ.toFun i)) (fun _ => false)) g.sign <;>
        cases h2 : finEqAux (fun a b => a == b) n n (Nat.le_refl n) ε δ
        · simp
        · exact False.elim (by have := hiff.mpr h2; rw [h1] at this; cases this)
        · exact False.elim (by have := hiff.mp h1; rw [h2] at this; cases this)
        · simp; omega
    rw [hcongr, foldr_signVecs_unique false δ hpar_δ (signChar A) (fun _ _ h => signChar_congr (fun _ => rfl) h)]
    exact signChar_comp_perm σ A g.sign

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_95499.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Quasi-idempotence
    intro n A g
    rw [mulEvenSignEvenSign_eq, evenSignCoeff_eq]
    cases finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun
    · simp
    · simp only [↓reduceIte]
      rw [foldr_congr _ _ (fun _ => (1 : Int)) (fun ε _ => signChar_sq A ε), foldr_const]
      grind
  · -- Part 2: Complement identification
    intro n A g
    rw [evenSignCoeff_eq, evenSignCoeff_eq]
    cases finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun
    · rfl
    · simp only [↓reduceIte]
      exact signChar_not A g.sign g.even
  · -- Part 3: Orthogonality
    intro n A B i₀ j₀ hne heq g
    rw [mulEvenSignEvenSign_eq]
    cases finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) (fun i => i) g.perm.toFun
    · rfl
    · simp only [↓reduceIte]
      have hij : i₀ ≠ j₀ := fun h => hne (h ▸ heq)
      let τ : Fin n → Bool := fun i => decide (i = i₀) || decide (i = j₀)
      have hτ_even : signParity τ = false := by
        unfold signParity
        rw [signParityAux_eq_decide_mod]
        have hcount : countTrueFin n n (Nat.le_refl n) τ = 2 := by
          have hi₀ : τ i₀ = true := by simp [τ]
          have h1 := countTrueFin_erase (Nat.le_refl n) τ i₀ i₀.isLt hi₀
          let τ₁ : Fin n → Bool := fun i => if i = i₀ then false else τ i
          have hj₀ : τ₁ j₀ = true := by simp [τ₁, τ, hij.symm]
          have h2 := countTrueFin_erase (Nat.le_refl n) τ₁ j₀ j₀.isLt hj₀
          have h3 : countTrueFin n n (Nat.le_refl n) (fun i => if i = j₀ then false else τ₁ i) = 0 := by
            apply (countTrueFin_eq_zero_iff (Nat.le_refl n) _).mpr
            intro i _
            by_cases h1 : i = j₀
            · simp [h1]
            · by_cases h2 : i = i₀
              · simp [h1, h2, τ₁]
              · simp [h1, h2, τ₁, τ]
          change countTrueFin n n (Nat.le_refl n) τ = 1 + countTrueFin n n (Nat.le_refl n) τ₁ at h1
          omega
        rw [hcount]; rfl
      have hchar_τ : signChar A τ * signChar B τ = -1 := by
        have hchar_single : ∀ (C : Fin n → Bool),
            signChar C τ = (if C i₀ then -1 else 1) * (if C j₀ then -1 else 1) := by
          intro C
          unfold signChar
          rw [signCharAux_eq_pow]
          have hcount : countTrueFin n n (Nat.le_refl n) (fun i => C i && τ i) =
              (if C i₀ then 1 else 0) + (if C j₀ then 1 else 0) := by
            have hstep : ∀ (k : Nat) (hk : k ≤ n),
                countTrueFin k n hk (fun i => C i && τ i) =
                  (if i₀.val < k ∧ C i₀ then 1 else 0) + (if j₀.val < k ∧ C j₀ then 1 else 0) := by
              intro k
              induction k with
              | zero => intro _; simp [countTrueFin]
              | succ k ih =>
                intro hk
                simp only [countTrueFin, ih (Nat.le_of_succ_le hk)]
                by_cases hki : i₀.val = k
                · have heqi : i₀ = ⟨k, hk⟩ := Fin.ext hki
                  have hkj : j₀.val ≠ k := fun h => hij (Fin.ext (hki.trans h.symm))
                  subst heqi
                  have hltj_iff : (j₀.val < k + 1) ↔ (j₀.val < k) := by omega
                  by_cases hC : C ⟨k, hk⟩ = true <;> simp [τ, hC, hltj_iff]
                · by_cases hkj : j₀.val = k
                  · have heqj : j₀ = ⟨k, hk⟩ := Fin.ext hkj
                    subst heqj
                    have hlti_iff : (i₀.val < k + 1) ↔ (i₀.val < k) := by omega
                    by_cases hC : C ⟨k, hk⟩ = true <;> simp [τ, hC, hlti_iff] <;> omega
                  · have hne1 : (⟨k, hk⟩ : Fin n) ≠ i₀ := fun h => hki (congrArg Fin.val h).symm
                    have hne2 : (⟨k, hk⟩ : Fin n) ≠ j₀ := fun h => hkj (congrArg Fin.val h).symm
                    have hlti : (i₀.val < k + 1) ↔ (i₀.val < k) := by omega
                    have hltj : (j₀.val < k + 1) ↔ (j₀.val < k) := by omega
                    simp [τ, hne1, hne2, hlti, hltj]
            have := hstep n (Nat.le_refl n)
            simpa [i₀.isLt, j₀.isLt] using this
          rw [hcount]
          cases C i₀ <;> cases C j₀ <;> rfl
        rw [hchar_single A, hchar_single B, heq]
        cases hAi : A i₀ <;> cases hBi : B i₀ <;> cases B j₀ <;> simp [hAi, hBi] at hne ⊢
      let S : Int := (signVecsWithParity n false).foldr (fun ε acc => signChar A ε * signChar B ε + acc) 0
      have hS_neg : S = -S := by
        have hshift := foldr_signVecs_xor_shift τ hτ_even
          (fun ε => signChar A ε * signChar B ε)
          (fun ε₁ ε₂ h => by rw [signChar_congr (fun _ => rfl) h, signChar_congr (fun _ => rfl) h])
        have hneg : (signVecsWithParity n false).foldr (fun ε acc => signChar A (signXor ε τ) * signChar B (signXor ε τ) + acc) 0 =
            (-1 : Int) * S := by
          rw [← foldr_mul_left]
          apply foldr_congr
          intro ε _
          rw [signChar_xor_right, signChar_xor_right]
          have : signChar A ε * signChar A τ * (signChar B ε * signChar B τ) =
              (signChar A τ * signChar B τ) * (signChar A ε * signChar B ε) := by grind
          rw [this, hchar_τ]
        change _ = S at hshift
        rw [hneg] at hshift
        omega
      have hS0 : S = 0 := by omega
      change signChar B g.sign * S = 0
      rw [hS0, Int.mul_zero]
  · -- Part 4: Commutation with permutations preserving {A, A^c}
    intro n A σ hσ g
    rw [mulRightEvenSign_permElem, mulLeftEvenSign_permElem]
    cases finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) σ.toFun g.perm.toFun
    · rfl
    · simp only [↓reduceIte]
      rcases hσ with hsame | hswap
      · exact (signChar_congr hsame (fun _ => rfl)).symm
      · rw [signChar_congr hswap (fun _ => rfl), signChar_not A g.sign g.even]
  · -- Part 5: Splitting quasi-idempotents
    intro n A w₀ hw₀_inv hw₀_swap
    dsimp only
    have hcomm_id : ∀ g : WDn n, mulRightEvenSign (permElem (permId n)) A g =
        mulLeftEvenSign A (permElem (permId n)) g := by
      intro g
      rw [mulRightEvenSign_permElem, mulLeftEvenSign_permElem]
      rfl
    have hcomm_w0 : ∀ g : WDn n, mulRightEvenSign (permElem w₀) A g =
        mulLeftEvenSign A (permElem w₀) g := by
      intro g
      rw [mulRightEvenSign_permElem, mulLeftEvenSign_permElem]
      cases finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) w₀.toFun g.perm.toFun
      · rfl
      · simp only [↓reduceIte]
        rw [signChar_congr hw₀_swap (fun _ => rfl), signChar_not A g.sign g.even]
    have hright_add : ∀ (L₁ L₂ : AlgElem n) (g : WDn n),
        mulRightEvenSign (algAdd L₁ L₂) A g = mulRightEvenSign L₁ A g + mulRightEvenSign L₂ A g := by
      intro L₁ L₂ g
      unfold mulRightEvenSign algAdd
      induction L₁ with
      | nil => simp
      | cons p t ih => simp only [List.cons_append, List.foldr_cons, ih]; omega
    have hleft_add : ∀ (L₁ L₂ : AlgElem n) (g : WDn n),
        mulLeftEvenSign A (algAdd L₁ L₂) g = mulLeftEvenSign A L₁ g + mulLeftEvenSign A L₂ g := by
      intro L₁ L₂ g
      unfold mulLeftEvenSign algAdd
      have hinner : ∀ (ε : Fin n → Bool),
          (L₁ ++ L₂).foldr (fun p acc₂ =>
            if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) p.2.perm.toFun g.perm.toFun &&
               finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor (fun i => ε (p.2.perm.toFun i)) p.2.sign) g.sign
            then signChar A ε * p.1 + acc₂ else acc₂) 0 =
          L₁.foldr (fun p acc₂ =>
            if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) p.2.perm.toFun g.perm.toFun &&
               finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor (fun i => ε (p.2.perm.toFun i)) p.2.sign) g.sign
            then signChar A ε * p.1 + acc₂ else acc₂) 0 +
          L₂.foldr (fun p acc₂ =>
            if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) p.2.perm.toFun g.perm.toFun &&
               finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor (fun i => ε (p.2.perm.toFun i)) p.2.sign) g.sign
            then signChar A ε * p.1 + acc₂ else acc₂) 0 := by
        intro ε
        induction L₁ with
        | nil => simp
        | cons p t ih =>
          simp only [List.cons_append, List.foldr_cons, ih]
          split <;> omega
      induction signVecsWithParity n false with
      | nil => simp
      | cons ε t ih => simp only [List.foldr_cons, ih, hinner ε]; omega
    have hright_scale : ∀ (c : Int) (L : AlgElem n) (g : WDn n),
        mulRightEvenSign (algScale c L) A g = c * mulRightEvenSign L A g := by
      intro c L g
      unfold mulRightEvenSign algScale
      induction L with
      | nil => simp
      | cons p t ih =>
        simp only [List.map_cons, List.foldr_cons, ih]
        have hinner : (signVecsWithParity n false).foldr (fun ε acc₂ =>
            if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) p.2.perm.toFun g.perm.toFun &&
               finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor p.2.sign ε) g.sign
            then c * p.1 * signChar A ε + acc₂ else acc₂) 0 =
          c * (signVecsWithParity n false).foldr (fun ε acc₂ =>
            if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) p.2.perm.toFun g.perm.toFun &&
               finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor p.2.sign ε) g.sign
            then p.1 * signChar A ε + acc₂ else acc₂) 0 := by
          induction signVecsWithParity n false with
          | nil => simp
          | cons ε t₂ ih₂ =>
            simp only [List.foldr_cons, ih₂]
            split
            · rw [Int.mul_add, Int.mul_assoc]
            · rfl
        rw [hinner, Int.mul_add]
    have hleft_scale : ∀ (c : Int) (L : AlgElem n) (g : WDn n),
        mulLeftEvenSign A (algScale c L) g = c * mulLeftEvenSign A L g := by
      intro c L g
      unfold mulLeftEvenSign algScale
      have hinner : ∀ ε : Fin n → Bool,
          (L.map fun p => (c * p.1, p.2)).foldr (fun p acc₂ =>
            if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) p.2.perm.toFun g.perm.toFun &&
               finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor (fun i => ε (p.2.perm.toFun i)) p.2.sign) g.sign
            then signChar A ε * p.1 + acc₂ else acc₂) 0 =
          c * L.foldr (fun p acc₂ =>
            if finEqAux (fun a b => decide (a.val = b.val)) n n (Nat.le_refl n) p.2.perm.toFun g.perm.toFun &&
               finEqAux (fun a b => a == b) n n (Nat.le_refl n) (signXor (fun i => ε (p.2.perm.toFun i)) p.2.sign) g.sign
            then signChar A ε * p.1 + acc₂ else acc₂) 0 := by
        intro ε
        induction L with
        | nil => simp
        | cons p t ih =>
          simp only [List.map_cons, List.foldr_cons, ih]
          split
          · rw [Int.mul_add]; grind
          · rfl
      induction signVecsWithParity n false with
      | nil => simp
      | cons ε t ih => simp only [List.foldr_cons, ih, hinner ε, Int.mul_add]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g; rw [hright_add, hleft_add, hcomm_id, hcomm_w0]
    · intro g; rw [hright_add, hleft_add, hright_scale, hleft_scale, hcomm_id, hcomm_w0]
    · intro g
      rw [hright_add, hright_add, hright_scale, mulRightEvenSign_permElem, evenSignCoeff_eq]
      dsimp only [permId]
      grind
    · intro g
      unfold algMulCoeff algAdd algScale permElem wdnOfPerm permId
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.foldr_cons, List.foldr_nil, Int.zero_add, Int.mul_one, Int.one_mul]
      have hcomp_eq : (fun i => w₀.toFun (w₀.toFun i)) = (fun i => i) := funext hw₀_inv
      have hxor0 : (signXor (n := n) (fun _ => false) (fun _ => false)) = (fun _ => false) := by
        funext i; rfl
      rw [hcomp_eq, hxor0]
      split <;> split <;> omega
