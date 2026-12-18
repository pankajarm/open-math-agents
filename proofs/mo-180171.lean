import OMAStatements.S_mo_180171

open OMA.S_mo_180171

namespace OMA.P_mo_180171

/-! ### Section 1: `𝔽₂` linear algebra (`foldXor`, `vecAdd`, `matMulVec`) -/

private lemma contains_iff_mem {n : Nat} {l : List (Fin n)} {x : Fin n} :
    l.contains x = true ↔ x ∈ l := by
  induction l with
  | nil => constructor <;> (intro h; cases h)
  | cons a as ih =>
    simp only [List.contains, List.elem_cons, List.mem_cons]
    cases h : (x == a)
    · exact ⟨fun hm => Or.inr (ih.mp hm), fun hm => hm.elim (fun heq => by subst heq; simp at h) ih.mpr⟩
    · have heq : x = a := eq_of_beq h
      subst heq; simp

private lemma nodup_get_inj {α : Type} {l : List α} (h : l.Nodup) {i j : Fin l.length}
    (heq : l.get i = l.get j) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a as ih =>
    rcases List.nodup_cons.mp h with ⟨hna, hnd⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' => exact False.elim (hna (by have h' : a = as.get j' := heq; rw [h']; exact List.get_mem as j'))
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact False.elim (hna (by have h' : a = as.get i' := heq.symm; rw [h']; exact List.get_mem as i'))
      | succ j' => exact congrArg Fin.succ (ih hnd heq)

private lemma foldXor_false (m : Nat) : foldXor (m := m) (fun _ => false) = false := by
  induction m with
  | zero => rfl
  | succ m ih => simp [foldXor, ih]

private lemma foldXor_xor {m : Nat} (f g : Fin m → Bool) :
    foldXor (fun i => xor (f i) (g i)) = xor (foldXor f) (foldXor g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [foldXor, ih]
    cases f ⟨0, Nat.zero_lt_succ _⟩ <;> cases g ⟨0, Nat.zero_lt_succ _⟩ <;>
      cases foldXor (fun i => f i.succ) <;> cases foldXor (fun i => g i.succ) <;> rfl

private lemma foldXor_vecAdd {m : Nat} (u v : F2Vec m) :
    foldXor (vecAdd u v) = xor (foldXor u) (foldXor v) := foldXor_xor u v

private lemma foldXor_and_left {m : Nat} (b : Bool) (f : Fin m → Bool) :
    foldXor (fun i => b && f i) = (b && foldXor f) := by
  cases b
  · simp [foldXor_false]
  · simp

private lemma foldXor_and_right {m : Nat} (f : Fin m → Bool) (b : Bool) :
    foldXor (fun i => f i && b) = (foldXor f && b) := by
  cases b
  · simp [foldXor_false]
  · simp

private lemma foldXor_swap {m n : Nat} (f : Fin m → Fin n → Bool) :
    foldXor (fun i => foldXor (fun j => f i j)) = foldXor (fun j => foldXor (fun i => f i j)) := by
  induction m with
  | zero =>
    simp [foldXor, foldXor_false]
  | succ m ih =>
    simp only [foldXor]
    rw [ih, ← foldXor_xor]

private lemma foldXor_ite_eq {m : Nat} (k : Fin m) (b : Bool) :
    foldXor (fun i : Fin m => if i = k then b else false) = b := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [foldXor]
    cases k using Fin.cases with
    | zero =>
      have h0 : (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then b else false) = fun _ => false := by
        funext i; simp [Fin.succ_ne_zero]
      have hz : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
      rw [if_pos hz, h0, foldXor_false, Bool.xor_false]
    | succ k' =>
      have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ k'.succ := (Fin.succ_ne_zero k').symm
      rw [if_neg h0, Bool.false_xor]
      have h1 : (fun i : Fin m => if i.succ = k'.succ then b else false) =
          fun i : Fin m => if i = k' then b else false := by
        funext i
        by_cases h : i = k'
        · subst h; simp
        · simp [h]
      rw [h1, ih k']

private lemma foldXor_ite_eq_unique {m : Nat} (f : Fin m → Bool) (k : Fin m)
    (hzero : ∀ i : Fin m, i ≠ k → f i = false) :
    foldXor f = f k := by
  have h : f = fun i => if i = k then f k else false := by
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · rw [if_neg hi, hzero i hi]
  exact Eq.trans (congrArg foldXor h) (foldXor_ite_eq k (f k))

private lemma foldXor_two_true {m : Nat} (f : Fin m → Bool) (k₁ k₂ : Fin m)
    (hne : k₁ ≠ k₂) (h1 : f k₁ = true) (h2 : f k₂ = true)
    (hzero : ∀ i : Fin m, i ≠ k₁ → i ≠ k₂ → f i = false) :
    foldXor f = false := by
  have h : f = fun i => xor (if i = k₁ then true else false) (if i = k₂ then true else false) := by
    funext i
    by_cases hi1 : i = k₁
    · subst hi1; rw [if_pos rfl, if_neg hne, h1]; rfl
    · by_cases hi2 : i = k₂
      · subst hi2; rw [if_neg hi1, if_pos rfl, h2]; rfl
      · rw [if_neg hi1, if_neg hi2, hzero i hi1 hi2]; rfl
  rw [h, foldXor_xor, foldXor_ite_eq, foldXor_ite_eq]
  rfl

private lemma foldXor_perm {m : Nat} (e : Fin m → Fin m) (eInv : Fin m → Fin m)
    (hL : ∀ i, eInv (e i) = i) (hR : ∀ j, e (eInv j) = j) (f : Fin m → Bool) :
    foldXor (fun i => f (e i)) = foldXor f := by
  have hdecomp : ∀ (g : Fin m → Bool),
      foldXor g = foldXor (fun k => foldXor (fun i => if i = k then g i else false)) := by
    intro g
    rw [foldXor_swap]
    congr 1
    funext i
    have : (fun k => if i = k then g i else false) = (fun k => if k = i then g i else false) := by
      funext k; by_cases h : i = k <;> simp [h, eq_comm]
    rw [this, foldXor_ite_eq]
  rw [hdecomp (fun i => f (e i)), hdecomp f]
  -- Actually simpler: prove foldXor_eq_foldXor_of_bij by induction on m? No, we can do:
  -- For any f, f = ∑_k (if · = k then f k else false)
  have h1 : ∀ (g : Fin m → Bool),
      foldXor (fun i => g (e i)) = foldXor (fun k => foldXor (fun i => if e i = k then g k else false)) := by
    intro g
    rw [foldXor_swap]
    congr 1
    funext i
    have : (fun k => if e i = k then g k else false) = (fun k => if k = e i then g (e i) else false) := by
      funext k
      by_cases h : e i = k
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [this, foldXor_ite_eq]
  rw [← hdecomp (fun i => f (e i)), h1 f]
  congr 1
  funext k
  have : (fun i => if e i = k then f k else false) = (fun i => if i = eInv k then f k else false) := by
    funext i
    by_cases h : e i = k
    · have hi : i = eInv k := by rw [← h, hL]
      rw [if_pos h, if_pos hi]
    · have hi : i ≠ eInv k := fun heq => h (by rw [heq, hR])
      rw [if_neg h, if_neg hi]
  rw [this, foldXor_ite_eq]
  rw [foldXor_ite_eq_unique _ k (fun i hi => by simp [hi])]
  simp

private lemma vecAdd_zero_left {m : Nat} (v : F2Vec m) : vecAdd (vecZero m) v = v := by
  funext i; simp [vecAdd, vecZero]

private lemma vecAdd_zero_right {m : Nat} (v : F2Vec m) : vecAdd v (vecZero m) = v := by
  funext i; simp [vecAdd, vecZero]

private lemma vecAdd_self {m : Nat} (v : F2Vec m) : vecAdd v v = vecZero m := by
  funext i; simp [vecAdd, vecZero]

private lemma vecAdd_comm {m : Nat} (u v : F2Vec m) : vecAdd u v = vecAdd v u := by
  funext i; simp [vecAdd, Bool.xor_comm]

private lemma vecAdd_assoc {m : Nat} (u v w : F2Vec m) :
    vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) := by
  funext i; simp [vecAdd, Bool.xor_assoc]

private lemma vecAdd_eq_zero_iff {m : Nat} (u v : F2Vec m) :
    vecAdd u v = vecZero m ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simp only [vecAdd, vecZero] at hi
    cases hu : u i <;> cases hv : v i <;> simp [hu, hv] at hi ⊢
  · intro h; subst h; exact vecAdd_self u

private lemma matMulVec_zero {r c : Nat} (M : F2Mat r c) :
    matMulVec M (vecZero c) = vecZero r := by
  funext i; simp [matMulVec, vecZero, foldXor_false]

private lemma matMulVec_add {r c : Nat} (M : F2Mat r c) (u v : F2Vec c) :
    matMulVec M (vecAdd u v) = vecAdd (matMulVec M u) (matMulVec M v) := by
  funext i
  simp only [matMulVec, vecAdd]
  have h : (fun j => M i j && xor (u j) (v j)) =
      (fun j => xor (M i j && u j) (M i j && v j)) := by
    funext j
    cases M i j <;> cases u j <;> cases v j <;> rfl
  rw [h, foldXor_xor]

/-! ### Section 2: `IsStrictlySorted`, `isSublist`, and `∂_d ∘ ∂_{d+1} = 0` -/

private lemma isStrictlySorted_tail {n : Nat} {a : Fin n} {t : List (Fin n)}
    (h : IsStrictlySorted (a :: t)) : IsStrictlySorted t := by
  cases t with
  | nil => trivial
  | cons b bs => exact h.2

private lemma isStrictlySorted_head_lt {n : Nat} {a : Fin n} {t : List (Fin n)}
    (h : IsStrictlySorted (a :: t)) : ∀ x ∈ t, a.val < x.val := by
  induction t generalizing a with
  | nil => intro _ hx; cases hx
  | cons b bs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 x hmem)

private lemma isStrictlySorted_not_mem_tail {n : Nat} {a : Fin n} {t : List (Fin n)}
    (h : IsStrictlySorted (a :: t)) : a ∉ t := fun hmem =>
  Nat.lt_irrefl a.val (isStrictlySorted_head_lt h a hmem)

private lemma isSublist_refl {n : Nat} (s : List (Fin n)) : isSublist s s = true := by
  induction s with
  | nil => rfl
  | cons a as ih => simp [isSublist, ih]

private lemma isSublist_mem {n : Nat} {t s : List (Fin n)} (hsub : isSublist t s = true) :
    ∀ x ∈ t, x ∈ s := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => intro _ hx; cases hx
    | cons _ _ => simp [isSublist] at hsub
  | cons b bs ih =>
    cases t with
    | nil => intro _ hx; cases hx
    | cons a as =>
      simp only [isSublist] at hsub
      cases hab : (a == b)
      · rw [hab] at hsub; simp only [Bool.false_eq_true, ↓reduceIte] at hsub
        intro x hx
        exact List.mem_cons_of_mem b (ih hsub x hx)
      · rw [hab] at hsub; simp only [↓reduceIte] at hsub
        have heq : a = b := eq_of_beq hab
        subst heq
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem a (ih hsub x hmem)

private lemma isSublist_length_le {n : Nat} {t s : List (Fin n)} (hsub : isSublist t s = true) :
    t.length ≤ s.length := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact Nat.le_refl 0
    | cons _ _ => simp [isSublist] at hsub
  | cons b bs ih =>
    cases t with
    | nil => exact Nat.zero_le _
    | cons a as =>
      simp only [isSublist] at hsub
      cases hab : (a == b)
      · rw [hab] at hsub; simp only [Bool.false_eq_true, ↓reduceIte] at hsub
        have := ih hsub
        simp only [List.length_cons] at this ⊢
        omega
      · rw [hab] at hsub; simp only [↓reduceIte] at hsub
        have := ih hsub
        simp only [List.length_cons]
        omega

private lemma isSublist_eq_of_length_eq {n : Nat} {t s : List (Fin n)}
    (hsub : isSublist t s = true) (hlen : t.length = s.length) : t = s := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons _ _ => simp [isSublist] at hsub
  | cons b bs ih =>
    cases t with
    | nil => simp at hlen
    | cons a as =>
      simp only [isSublist] at hsub
      cases hab : (a == b)
      · rw [hab] at hsub; simp only [Bool.false_eq_true, ↓reduceIte] at hsub
        have := isSublist_length_le hsub
        simp only [List.length_cons] at this hlen
        omega
      · rw [hab] at hsub; simp only [↓reduceIte] at hsub
        have heq : a = b := eq_of_beq hab
        subst heq
        simp only [List.length_cons] at hlen
        rw [ih hsub (by omega)]

private lemma isSublist_of_subset {n : Nat} {t s : List (Fin n)}
    (ht : IsStrictlySorted t) (hs : IsStrictlySorted s) (hsub : ∀ x ∈ t, x ∈ s) :
    isSublist t s = true := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons a _ => exact False.elim (List.not_mem_nil (hsub a (List.mem_cons_self ..)))
  | cons b bs ih =>
    cases t with
    | nil => rfl
    | cons a as =>
      simp only [isSublist]
      have ha : a ∈ b :: bs := hsub a (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha with rfl | habs
      · simp only [beq_self_eq_true, ↓reduceIte]
        apply ih (isStrictlySorted_tail ht) (isStrictlySorted_tail hs)
        intro x hx
        rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx)) with rfl | hxbs
        · exact False.elim (isStrictlySorted_not_mem_tail ht hx)
        · exact hxbs
      · have hba : b.val < a.val := isStrictlySorted_head_lt hs a habs
        have hne : (a == b) = false := beq_false_of_ne (fun h => Nat.lt_irrefl b.val (h ▸ hba))
        rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        apply ih ht (isStrictlySorted_tail hs)
        intro x hx
        rcases List.mem_cons.mp (hsub x hx) with hxb | hxbs
        · rw [hxb] at hx
          rcases List.mem_cons.mp hx with hEq | hmem
          · exact False.elim (Nat.lt_irrefl b.val (hEq ▸ hba))
          · exact False.elim (Nat.lt_irrefl b.val (Nat.lt_trans hba (isStrictlySorted_head_lt ht b hmem)))
        · exact hxbs

private lemma isSublist_iff_subset {n : Nat} {t s : List (Fin n)}
    (ht : IsStrictlySorted t) (hs : IsStrictlySorted s) :
    isSublist t s = true ↔ ∀ x ∈ t, x ∈ s :=
  ⟨isSublist_mem, isSublist_of_subset ht hs⟩

private lemma isSublist_trans_sorted {n : Nat} {r t s : List (Fin n)}
    (hr : IsStrictlySorted r) (hs : IsStrictlySorted s)
    (h1 : isSublist r t = true) (h2 : isSublist t s = true) : isSublist r s = true :=
  isSublist_of_subset hr hs (fun x hx => isSublist_mem h2 x (isSublist_mem h1 x hx))

private lemma isStrictlySorted_filter {n : Nat} {s : List (Fin n)} (hs : IsStrictlySorted s)
    (p : Fin n → Bool) : IsStrictlySorted (s.filter p) := by
  induction s with
  | nil => trivial
  | cons a as ih =>
    simp only [List.filter_cons]
    cases hp : p a
    · exact ih (isStrictlySorted_tail hs)
    · have htail := ih (isStrictlySorted_tail hs)
      cases hf : as.filter p with
      | nil => trivial
      | cons b bs =>
        have hb : b ∈ as := (List.mem_filter.mp (hf ▸ List.mem_cons_self ..)).1
        exact ⟨isStrictlySorted_head_lt hs b hb, hf ▸ htail⟩

private lemma length_filter_sublist_diff {n : Nat} {t s : List (Fin n)}
    (ht : IsStrictlySorted t) (hs : IsStrictlySorted s) (hsub : isSublist t s = true) :
    (s.filter (fun x => !t.contains x)).length + t.length = s.length := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons _ _ => simp [isSublist] at hsub
  | cons b bs ih =>
    cases t with
    | nil => simp
    | cons a as =>
      simp only [isSublist] at hsub
      cases hab : (a == b)
      · rw [hab] at hsub; simp only [Bool.false_eq_true, ↓reduceIte] at hsub
        have hba : b.val < a.val := by
          have ha : a ∈ bs := isSublist_mem hsub a (List.mem_cons_self ..)
          exact isStrictlySorted_head_lt hs a ha
        have hb_not : (a :: as).contains b = false := by
          cases hc : (a :: as).contains b
          · rfl
          · have hmem : b ∈ a :: as := contains_iff_mem.mp hc
            rcases List.mem_cons.mp hmem with hEq | htail
            · exact False.elim (Nat.lt_irrefl b.val (hEq ▸ hba))
            · exact False.elim (Nat.lt_irrefl b.val (Nat.lt_trans hba (isStrictlySorted_head_lt ht b htail)))
        simp only [List.filter_cons, hb_not, Bool.not_false, ↓reduceIte, List.length_cons]
        have h1 := ih ht (isStrictlySorted_tail hs) hsub
        simp only [List.length_cons] at h1 ⊢
        omega
      · rw [hab] at hsub; simp only [↓reduceIte] at hsub
        have heq : a = b := eq_of_beq hab
        subst heq
        have ha_in : (a :: as).contains a = true := contains_iff_mem.mpr (List.mem_cons_self ..)
        simp only [List.filter_cons, ha_in, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hfilt : bs.filter (fun x => !(a :: as).contains x) = bs.filter (fun x => !as.contains x) := by
          apply List.filter_congr
          intro x hx
          have hne : (x == a) = false :=
            beq_false_of_ne (fun h => Nat.lt_irrefl a.val (h ▸ isStrictlySorted_head_lt hs x hx))
          rw [List.contains, List.elem_cons, hne]
        rw [hfilt]
        have := ih (isStrictlySorted_tail ht) (isStrictlySorted_tail hs) hsub
        omega

private lemma length_filter_ne_of_mem {n : Nat} {s : List (Fin n)} (hs : IsStrictlySorted s)
    {x : Fin n} (hx : x ∈ s) : (s.filter (fun y => y != x)).length + 1 = s.length := by
  induction s with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.filter_cons, List.length_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hfilt : as.filter (fun y => y != x) = as := by
        apply List.filter_eq_self.mpr
        intro y hy
        exact bne_iff_ne.mpr (fun h => Nat.lt_irrefl x.val (h ▸ isStrictlySorted_head_lt hs y hy))
      rw [hfilt]
    · have hne : (a != x) = true :=
        bne_iff_ne.mpr (fun h => Nat.lt_irrefl a.val (h ▸ isStrictlySorted_head_lt hs x hmem))
      rw [hne]; simp only [↓reduceIte, List.length_cons]
      have := ih (isStrictlySorted_tail hs) hmem
      omega

private lemma list_eq_of_sorted_ext {n : Nat} {s t : List (Fin n)}
    (hs : IsStrictlySorted s) (ht : IsStrictlySorted t) (hext : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  have h1 : isSublist s t = true := isSublist_of_subset hs ht (fun x hx => (hext x).mp hx)
  have h2 : isSublist t s = true := isSublist_of_subset ht hs (fun x hx => (hext x).mpr hx)
  exact isSublist_eq_of_length_eq h1 (Nat.le_antisymm (isSublist_length_le h1) (isSublist_length_le h2))

private lemma bdry_bdry_zero (K : FinSimpComplex) (d : Nat) (w : F2Vec (dimC K (d + 2))) :
    matMulVec (bdryMat K d) (matMulVec (bdryMat K (d + 1)) w) = vecZero (dimC K d) := by
  funext i
  simp only [matMulVec, vecZero]
  have hswap : foldXor (fun j => bdryMat K d i j && foldXor (fun k => bdryMat K (d + 1) j k && w k)) =
      foldXor (fun k => foldXor (fun j => bdryMat K d i j && bdryMat K (d + 1) j k) && w k) := by
    have h1 : (fun j => bdryMat K d i j && foldXor (fun k => bdryMat K (d + 1) j k && w k)) =
        fun j => foldXor (fun k => (bdryMat K d i j && bdryMat K (d + 1) j k) && w k) := by
      funext j
      rw [← foldXor_and_left]
      congr 1; funext k; rw [Bool.and_assoc]
    rw [h1, foldXor_swap]
    congr 1; funext k
    rw [foldXor_and_right]
  rw [hswap]
  have hzero : ∀ k : Fin (dimC K (d + 2)),
      foldXor (fun j : Fin (dimC K (d + 1)) => bdryMat K d i j && bdryMat K (d + 1) j k) = false := by
    intro k
    let τ := (simplicesOfDim K d).get i
    let σ := (simplicesOfDim K (d + 2)).get k
    have hτ_mem : τ ∈ K.simplices := (List.mem_filter.mp (List.get_mem _ i)).1
    have hτ_len : τ.length = d + 1 := eq_of_beq (List.mem_filter.mp (List.get_mem _ i)).2
    have hσ_mem : σ ∈ K.simplices := (List.mem_filter.mp (List.get_mem _ k)).1
    have hσ_len : σ.length = d + 3 := eq_of_beq (List.mem_filter.mp (List.get_mem _ k)).2
    have hτ_sort : IsStrictlySorted τ := (K.nonempty_sorted τ hτ_mem).2
    have hσ_sort : IsStrictlySorted σ := (K.nonempty_sorted σ hσ_mem).2
    by_cases hsub : isSublist τ σ = true
    · have hdiff_len : (σ.filter (fun x => !τ.contains x)).length = 2 := by
        have := length_filter_sublist_diff hτ_sort hσ_sort hsub
        omega
      cases hdiff : σ.filter (fun x => !τ.contains x) with
      | nil => rw [hdiff] at hdiff_len; simp at hdiff_len
      | cons x₁ rest =>
        cases rest with
        | nil => rw [hdiff] at hdiff_len; simp at hdiff_len
        | cons x₂ rest2 =>
          cases rest2 with
          | cons _ _ => rw [hdiff] at hdiff_len; simp at hdiff_len
          | nil =>
            have hx1_mem : x₁ ∈ σ ∧ x₁ ∉ τ := by
              have h := List.mem_filter.mp (hdiff ▸ List.mem_cons_self ..)
              exact ⟨h.1, fun hm => by have hc := contains_iff_mem.mpr hm; rw [hc] at h; cases h.2⟩
            have hx2_mem : x₂ ∈ σ ∧ x₂ ∉ τ := by
              have h := List.mem_filter.mp (hdiff ▸ List.mem_cons_of_mem x₁ (List.mem_cons_self ..))
              exact ⟨h.1, fun hm => by have hc := contains_iff_mem.mpr hm; rw [hc] at h; cases h.2⟩
            have hx12_ne : x₁ ≠ x₂ := by
              have hds : IsStrictlySorted [x₁, x₂] := hdiff ▸ isStrictlySorted_filter hσ_sort _
              intro hEq; subst hEq; exact Nat.lt_irrefl x₁.val hds.1
            let ρ₁ := σ.filter (fun y => y != x₁)
            let ρ₂ := σ.filter (fun y => y != x₂)
            have hρ1_len : ρ₁.length = d + 2 := by
              have := length_filter_ne_of_mem hσ_sort hx1_mem.1
              change (σ.filter (fun y => y != x₁)).length = d + 2; omega
            have hρ2_len : ρ₂.length = d + 2 := by
              have := length_filter_ne_of_mem hσ_sort hx2_mem.1
              change (σ.filter (fun y => y != x₂)).length = d + 2; omega
            have hρ1_sort : IsStrictlySorted ρ₁ := isStrictlySorted_filter hσ_sort _
            have hρ2_sort : IsStrictlySorted ρ₂ := isStrictlySorted_filter hσ_sort _
            have hρ1_sub : isSublist ρ₁ σ = true :=
              isSublist_of_subset hρ1_sort hσ_sort (fun y hy => (List.mem_filter.mp hy).1)
            have hρ2_sub : isSublist ρ₂ σ = true :=
              isSublist_of_subset hρ2_sort hσ_sort (fun y hy => (List.mem_filter.mp hy).1)
            have hρ1_mem : ρ₁ ∈ simplicesOfDim K (d + 1) := by
              rw [simplicesOfDim, List.mem_filter]
              exact ⟨K.downward_closed σ hσ_mem ρ₁ (fun h => by simp [h] at hρ1_len) hρ1_sub, by simp [hρ1_len]⟩
            have hρ2_mem : ρ₂ ∈ simplicesOfDim K (d + 1) := by
              rw [simplicesOfDim, List.mem_filter]
              exact ⟨K.downward_closed σ hσ_mem ρ₂ (fun h => by simp [h] at hρ2_len) hρ2_sub, by simp [hρ2_len]⟩
            rcases List.mem_iff_get.mp hρ1_mem with ⟨j₁, hj₁⟩
            rcases List.mem_iff_get.mp hρ2_mem with ⟨j₂, hj₂⟩
            have hj12_ne : j₁ ≠ j₂ := by
              intro hEq; subst hEq
              have hρeq : ρ₁ = ρ₂ := hj₁.symm.trans hj₂
              have hx1_in_ρ2 : x₁ ∈ ρ₂ := List.mem_filter.mpr ⟨hx1_mem.1, bne_iff_ne.mpr hx12_ne⟩
              rw [← hρeq, List.mem_filter] at hx1_in_ρ2
              simp at hx1_in_ρ2
            have hτ_ρ1 : isSublist τ ρ₁ = true :=
              isSublist_of_subset hτ_sort hρ1_sort (fun y hy =>
                List.mem_filter.mpr ⟨isSublist_mem hsub y hy, bne_iff_ne.mpr (fun h => hx1_mem.2 (h ▸ hy))⟩)
            have hτ_ρ2 : isSublist τ ρ₂ = true :=
              isSublist_of_subset hτ_sort hρ2_sort (fun y hy =>
                List.mem_filter.mpr ⟨isSublist_mem hsub y hy, bne_iff_ne.mpr (fun h => hx2_mem.2 (h ▸ hy))⟩)
            apply foldXor_two_true _ j₁ j₂ hj12_ne
            · change (isSublist τ ((simplicesOfDim K (d + 1)).get j₁) && isSublist ((simplicesOfDim K (d + 1)).get j₁) σ) = true
              rw [hj₁, hτ_ρ1, hρ1_sub]; rfl
            · change (isSublist τ ((simplicesOfDim K (d + 1)).get j₂) && isSublist ((simplicesOfDim K (d + 1)).get j₂) σ) = true
              rw [hj₂, hτ_ρ2, hρ2_sub]; rfl
            · intro j hj1_ne hj2_ne
              cases hval : (bdryMat K d i j && bdryMat K (d + 1) j k)
              · rfl
              · rw [Bool.and_eq_true] at hval
                let ρ := (simplicesOfDim K (d + 1)).get j
                have hρ_mem : ρ ∈ K.simplices := (List.mem_filter.mp (List.get_mem _ j)).1
                have hρ_len : ρ.length = d + 2 := eq_of_beq (List.mem_filter.mp (List.get_mem _ j)).2
                have hρ_sort : IsStrictlySorted ρ := (K.nonempty_sorted ρ hρ_mem).2
                have hnodup : (simplicesOfDim K (d + 1)).Nodup := K.nodup.filter _
                have hρ_ne_ρ1 : ρ ≠ ρ₁ := fun h => hj1_ne (by
                  have := nodup_get_inj hnodup (h.trans hj₁.symm); exact this)
                have hρ_ne_ρ2 : ρ ≠ ρ₂ := fun h => hj2_ne (by
                  have := nodup_get_inj hnodup (h.trans hj₂.symm); exact this)
                -- Every element of ρ is in σ, and every element of τ is in ρ.
                -- So σ \ ρ has size 1, and its unique element must be in σ \ τ = {x₁, x₂}.
                have hdiff_ρ : (σ.filter (fun y => !ρ.contains y)).length = 1 := by
                  have := length_filter_sublist_diff hρ_sort hσ_sort hval.2
                  omega
                cases hdp : σ.filter (fun y => !ρ.contains y) with
                | nil => rw [hdp] at hdiff_ρ; simp at hdiff_ρ
                | cons y rest =>
                  cases rest with
                  | cons _ _ => rw [hdp] at hdiff_ρ; simp at hdiff_ρ
                  | nil =>
                    have hy_mem : y ∈ σ ∧ y ∉ ρ := by
                      have h := List.mem_filter.mp (hdp ▸ List.mem_cons_self ..)
                      exact ⟨h.1, fun hm => by have hc := contains_iff_mem.mpr hm; rw [hc] at h; cases h.2⟩
                    have hy_not_τ : y ∉ τ := fun hm => hy_mem.2 (isSublist_mem hval.1 y hm)
                    have hy_in_diff : y ∈ [x₁, x₂] := by
                      rw [← hdiff, List.mem_filter]
                      refine ⟨hy_mem.1, ?_⟩
                      cases hc : τ.contains y
                      · rfl
                      · exact False.elim (hy_not_τ (contains_iff_mem.mp hc))
                    have hρ_eq_filt : ρ = σ.filter (fun z => z != y) := by
                      apply list_eq_of_sorted_ext hρ_sort (isStrictlySorted_filter hσ_sort _)
                      intro z
                      constructor
                      · intro hz
                        exact List.mem_filter.mpr ⟨isSublist_mem hval.2 z hz,
                          bne_iff_ne.mpr (fun h => hy_mem.2 (h ▸ hz))⟩
                      · intro hz
                        rw [List.mem_filter] at hz
                        by_cases hzr : z ∈ ρ
                        · exact hzr
                        · have hz_in : z ∈ [y] := by
                            rw [← hdp, List.mem_filter]
                            refine ⟨hz.1, ?_⟩
                            cases hc : ρ.contains z
                            · rfl
                            · exact False.elim (hzr (contains_iff_mem.mp hc))
                          simp only [List.mem_singleton] at hz_in
                          exact False.elim ((bne_iff_ne.mp hz.2) hz_in)
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy_in_diff
                    rcases hy_in_diff with rfl | rfl
                    · exact False.elim (hρ_ne_ρ1 hρ_eq_filt)
                    · exact False.elim (hρ_ne_ρ2 hρ_eq_filt)
    · have hfalse : (fun j : Fin (dimC K (d + 1)) => bdryMat K d i j && bdryMat K (d + 1) j k) = fun _ => false := by
        funext j
        cases hval : (bdryMat K d i j && bdryMat K (d + 1) j k)
        · rfl
        · rw [Bool.and_eq_true] at hval
          exact False.elim (hsub (isSublist_trans_sorted hτ_sort hσ_sort hval.1 hval.2))
      rw [hfalse, foldXor_false]
  have hall : (fun k => foldXor (fun j => bdryMat K d i j && bdryMat K (d + 1) j k) && w k) = fun _ => false := by
    funext k; rw [hzero k]; rfl
  rw [hall, foldXor_false]

/-! ### Section 3: Subcomplex Inclusion Decomposition & Part (2) LES Characterization -/

private lemma inclChainMap_zero {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat) :
    inclChainMap ι d (vecZero (dimC K₁ d)) = vecZero (dimC K₂ d) := by
  funext j
  simp only [inclChainMap, vecZero]
  have h : (fun i : Fin (dimC K₁ d) =>
      if (((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j) = true
      then false else false) = fun _ => false := by
    funext i; split <;> rfl
  exact Eq.trans (congrArg foldXor h) (foldXor_false _)

private lemma inclChainMap_add {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (u v : F2Vec (dimC K₁ d)) :
    inclChainMap ι d (vecAdd u v) = vecAdd (inclChainMap ι d u) (inclChainMap ι d v) := by
  funext j
  simp only [inclChainMap, vecAdd]
  have h : (fun i : Fin (dimC K₁ d) =>
      if (((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j) = true
      then xor (u i) (v i) else false) =
      fun i => xor
        (if (((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j) = true then u i else false)
        (if (((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j) = true then v i else false) := by
    funext i; split <;> rfl
  exact Eq.trans (congrArg foldXor h) (foldXor_xor _ _)

private lemma map_fin_cast_inj {n₁ n₂ : Nat} (hn : n₁ = n₂) {s t : List (Fin n₁)}
    (h : s.map (Fin.cast hn) = t.map (Fin.cast hn)) : s = t := by
  subst hn
  simpa using h

private lemma isSublist_map_cast {n₁ n₂ : Nat} (hn : n₁ = n₂) (s t : List (Fin n₁)) :
    isSublist (s.map (Fin.cast hn)) (t.map (Fin.cast hn)) = isSublist s t := by
  subst hn
  simp

private lemma inclChainMap_at_image {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₁ d)) (i : Fin (dimC K₁ d)) (j : Fin (dimC K₂ d))
    (hj : ((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) = (simplicesOfDim K₂ d).get j) :
    inclChainMap ι d v j = v i := by
  simp only [inclChainMap]
  refine Eq.trans (foldXor_ite_eq_unique (m := dimC K₁ d) _ i ?_) ?_
  · intro i' hi'
    have hne : ((simplicesOfDim K₁ d).get i').map (Fin.cast ι.hn) ≠ (simplicesOfDim K₂ d).get j := by
      intro hEq
      have h1 : (simplicesOfDim K₁ d).get i' = (simplicesOfDim K₁ d).get i :=
        map_fin_cast_inj ι.hn (hEq.trans hj.symm)
      exact hi' (nodup_get_inj (K₁.nodup.filter _) h1)
    exact if_neg (fun h => hne (eq_of_beq h))
  · exact if_pos (by rw [hj]; exact beq_self_eq_true _)

private lemma inclChainMap_at_rel {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₁ d)) (j : Fin (dimC K₂ d))
    (hrel : K₁.simplices.any (fun t => t.map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j) = false) :
    inclChainMap ι d v j = false := by
  simp only [inclChainMap]
  have h : (fun i : Fin (dimC K₁ d) =>
      if (((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j) = true
      then v i else false) = fun _ => false := by
    funext i
    have hi_mem : (simplicesOfDim K₁ d).get i ∈ K₁.simplices := (List.mem_filter.mp (List.get_mem _ i)).1
    cases hbeq : (((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j)
    · rfl
    · have hany : K₁.simplices.any (fun t => t.map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j) = true :=
        List.any_eq_true.mpr ⟨_, hi_mem, hbeq⟩
      rw [hrel] at hany; cases hany
  exact Eq.trans (congrArg foldXor h) (foldXor_false _)

private lemma inclChainMap_injective {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    {u v : F2Vec (dimC K₁ d)} (h : inclChainMap ι d u = inclChainMap ι d v) : u = v := by
  funext i
  have hi_mem : (simplicesOfDim K₁ d).get i ∈ K₁.simplices := (List.mem_filter.mp (List.get_mem _ i)).1
  have hi_len : ((simplicesOfDim K₁ d).get i).length = d + 1 := eq_of_beq (List.mem_filter.mp (List.get_mem _ i)).2
  have himg : ((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) ∈ simplicesOfDim K₂ d := by
    rw [simplicesOfDim, List.mem_filter]
    exact ⟨ι.subset _ hi_mem, by simp [hi_len]⟩
  rcases List.mem_iff_get.mp himg with ⟨j, hj⟩
  have hu := inclChainMap_at_image ι d u i j hj.symm
  have hv := inclChainMap_at_image ι d v i j hj.symm
  rw [← hu, ← hv, h]

/-- Projection `π : C_d(K₂) → C_d(K₂, K₁)` restricting a chain to relative simplices. -/
private def projRel {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₂ d)) : F2Vec (relDimC ι d) :=
  fun r => foldXor (fun j : Fin (dimC K₂ d) =>
    if (simplicesOfDim K₂ d).get j == (relSimplicesOfDim ι d).get r then v j else false)

/-- Section `σ : C_d(K₂, K₁) → C_d(K₂)` extending a relative chain by `0` on `K₁`. -/
private def liftRel {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (r : F2Vec (relDimC ι d)) : F2Vec (dimC K₂ d) :=
  fun j => foldXor (fun k : Fin (relDimC ι d) =>
    if (relSimplicesOfDim ι d).get k == (simplicesOfDim K₂ d).get j then r k else false)

private lemma projRel_add {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (u v : F2Vec (dimC K₂ d)) :
    projRel ι d (vecAdd u v) = vecAdd (projRel ι d u) (projRel ι d v) := by
  funext r
  simp only [projRel, vecAdd]
  have h : (fun j : Fin (dimC K₂ d) =>
      if ((simplicesOfDim K₂ d).get j == (relSimplicesOfDim ι d).get r) = true
      then xor (u j) (v j) else false) =
      fun j => xor
        (if ((simplicesOfDim K₂ d).get j == (relSimplicesOfDim ι d).get r) = true then u j else false)
        (if ((simplicesOfDim K₂ d).get j == (relSimplicesOfDim ι d).get r) = true then v j else false) := by
    funext j; split <;> rfl
  exact Eq.trans (congrArg foldXor h) (foldXor_xor _ _)

private lemma projRel_incl {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₁ d)) :
    projRel ι d (inclChainMap ι d v) = vecZero (relDimC ι d) := by
  funext r
  simp only [projRel, vecZero]
  have hr_rel := (List.mem_filter.mp (List.get_mem (relSimplicesOfDim ι d) r)).2
  have h : (fun j : Fin (dimC K₂ d) =>
      if ((simplicesOfDim K₂ d).get j == (relSimplicesOfDim ι d).get r) = true
      then inclChainMap ι d v j else false) = fun _ => false := by
    funext j
    cases hbeq : ((simplicesOfDim K₂ d).get j == (relSimplicesOfDim ι d).get r)
    · rfl
    · have hEq : (simplicesOfDim K₂ d).get j = (relSimplicesOfDim ι d).get r := eq_of_beq hbeq
      simp only [↓reduceIte]
      apply inclChainMap_at_rel ι d v j
      rw [hEq]
      cases h : K₁.simplices.any (fun t => t.map (Fin.cast ι.hn) == (relSimplicesOfDim ι d).get r)
      · rfl
      · simp [h] at hr_rel
  rw [h, foldXor_false]

private lemma projRel_liftRel {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (r : F2Vec (relDimC ι d)) :
    projRel ι d (liftRel ι d r) = r := by
  funext k
  have hk_mem : (relSimplicesOfDim ι d).get k ∈ simplicesOfDim K₂ d :=
    (List.mem_filter.mp (List.get_mem (relSimplicesOfDim ι d) k)).1
  rcases List.mem_iff_get.mp hk_mem with ⟨j₀, hj₀⟩
  simp only [projRel]
  refine Eq.trans (foldXor_ite_eq_unique (m := dimC K₂ d) _ (j₀ : Fin (dimC K₂ d)) ?_) ?_
  · intro j hj
    have hne : (simplicesOfDim K₂ d).get j ≠ (relSimplicesOfDim ι d).get k := by
      intro hEq
      exact hj (nodup_get_inj (K₂.nodup.filter _) (hEq.trans hj₀.symm))
    exact if_neg (fun h => hne (eq_of_beq h))
  · rw [if_pos (by rw [hj₀]; exact beq_self_eq_true _)]
    unfold liftRel
    refine Eq.trans (foldXor_ite_eq_unique (m := relDimC ι d) _ k ?_) ?_
    · intro k' hk'
      have hne : (relSimplicesOfDim ι d).get k' ≠ (simplicesOfDim K₂ d).get j₀ := by
        intro hEq
        have hnodup : (relSimplicesOfDim ι d).Nodup := (K₂.nodup.filter _).filter _
        exact hk' (nodup_get_inj hnodup (hEq.trans hj₀))
      exact if_neg (fun h => hne (eq_of_beq h))
    · exact if_pos (by rw [hj₀]; exact beq_self_eq_true _)

private lemma exists_incl_of_projRel_zero {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₂ d)) (h0 : projRel ι d v = vecZero (relDimC ι d)) :
    ∃ u : F2Vec (dimC K₁ d), inclChainMap ι d u = v := by
  let u : F2Vec (dimC K₁ d) := fun i =>
    foldXor (fun j : Fin (dimC K₂ d) =>
      if ((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j
      then v j else false)
  refine ⟨u, ?_⟩
  funext j
  by_cases hany : K₁.simplices.any (fun t => t.map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j) = true
  · rw [List.any_eq_true] at hany
    rcases hany with ⟨t, ht_mem, ht_eq⟩
    have ht_eq' : t.map (Fin.cast ι.hn) = (simplicesOfDim K₂ d).get j := eq_of_beq ht_eq
    have ht_len : t.length = d + 1 := by
      have hj_len : ((simplicesOfDim K₂ d).get j).length = d + 1 :=
        eq_of_beq (List.mem_filter.mp (List.get_mem _ j)).2
      rw [← ht_eq', List.length_map] at hj_len; exact hj_len
    have ht_dim : t ∈ simplicesOfDim K₁ d := List.mem_filter.mpr ⟨ht_mem, by simp [ht_len]⟩
    rcases List.mem_iff_get.mp ht_dim with ⟨i, hi⟩
    rw [inclChainMap_at_image ι d u i j (by rw [hi, ht_eq'])]
    simp only [u]
    rw [foldXor_ite_eq_unique _ j]
    · exact if_pos (by rw [hi, ht_eq']; exact beq_self_eq_true _)
    · intro j' hj'
      have hne : ((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) ≠ (simplicesOfDim K₂ d).get j' := by
        intro hEq
        rw [hi, ht_eq'] at hEq
        exact hj' (nodup_get_inj (K₂.nodup.filter _) hEq.symm)
      exact if_neg (fun h => hne (eq_of_beq h))
  · have hfalse : K₁.simplices.any (fun t => t.map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j) = false := by
      cases h : K₁.simplices.any (fun t => t.map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j)
      · rfl
      · exact False.elim (hany h)
    rw [inclChainMap_at_rel ι d u j hfalse]
    have hj_rel : (simplicesOfDim K₂ d).get j ∈ relSimplicesOfDim ι d :=
      List.mem_filter.mpr ⟨List.get_mem _ j, by simp [hfalse]⟩
    rcases List.mem_iff_get.mp hj_rel with ⟨r, hr⟩
    have hr0 := congrFun h0 r
    simp only [projRel, vecZero] at hr0
    rw [foldXor_ite_eq_unique _ j] at hr0
    · rw [if_pos (by rw [hr]; exact beq_self_eq_true _)] at hr0
      exact hr0.symm
    · intro j' hj'
      have hne : (simplicesOfDim K₂ d).get j' ≠ (relSimplicesOfDim ι d).get r := by
        intro hEq
        exact hj' (nodup_get_inj (K₂.nodup.filter _) (hEq.trans hr))
      exact if_neg (fun h => hne (eq_of_beq h))

private lemma bdry_inclChainMap {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₁ (d + 1))) :
    matMulVec (bdryMat K₂ d) (inclChainMap ι (d + 1) v) = inclChainMap ι d (matMulVec (bdryMat K₁ d) v) := by
  funext j
  simp only [matMulVec, inclChainMap]
  -- Expand LHS: ∑_{k ∈ K₂(d+1)} bdryMat K₂ d j k && ∑_{i ∈ K₁(d+1)} (if img i == k then v i else false)
  have hLHS : foldXor (fun k => bdryMat K₂ d j k && foldXor (fun i =>
        if (((simplicesOfDim K₁ (d + 1)).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ (d + 1)).get k) = true
        then v i else false)) =
      foldXor (fun i => isSublist ((simplicesOfDim K₂ d).get j) (((simplicesOfDim K₁ (d + 1)).get i).map (Fin.cast ι.hn)) && v i) := by
    have h1 : (fun k => bdryMat K₂ d j k && foldXor (fun i =>
        if (((simplicesOfDim K₁ (d + 1)).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ (d + 1)).get k) = true
        then v i else false)) =
        fun k => foldXor (fun i => bdryMat K₂ d j k &&
          if (((simplicesOfDim K₁ (d + 1)).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ (d + 1)).get k) = true
          then v i else false) := by
      funext k; rw [← foldXor_and_left]
    rw [h1, foldXor_swap]
    congr 1; funext i
    have hi_mem : (simplicesOfDim K₁ (d + 1)).get i ∈ K₁.simplices := (List.mem_filter.mp (List.get_mem _ i)).1
    have hi_len : ((simplicesOfDim K₁ (d + 1)).get i).length = d + 2 := eq_of_beq (List.mem_filter.mp (List.get_mem _ i)).2
    have himg : ((simplicesOfDim K₁ (d + 1)).get i).map (Fin.cast ι.hn) ∈ simplicesOfDim K₂ (d + 1) :=
      List.mem_filter.mpr ⟨ι.subset _ hi_mem, by rw [List.length_map, hi_len]; exact beq_self_eq_true _⟩
    rcases List.mem_iff_get.mp himg with ⟨k₀, hk₀⟩
    refine Eq.trans (foldXor_ite_eq_unique (m := dimC K₂ (d + 1)) _ (k₀ : Fin (dimC K₂ (d + 1))) ?_) ?_
    · intro k hk
      have hne : ((simplicesOfDim K₁ (d + 1)).get i).map (Fin.cast ι.hn) ≠ (simplicesOfDim K₂ (d + 1)).get k := by
        intro hEq; exact hk (nodup_get_inj (K₂.nodup.filter _) (hk₀.trans hEq).symm)
      rw [if_neg (fun h => hne (eq_of_beq h)), Bool.and_false]
    · rw [if_pos (by rw [hk₀]; exact beq_self_eq_true _)]
      congr 1
      unfold bdryMat
      exact congrArg (isSublist ((simplicesOfDim K₂ d).get j)) hk₀
  rw [hLHS]
  by_cases hany : K₁.simplices.any (fun t => t.map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j) = true
  · rw [List.any_eq_true] at hany
    rcases hany with ⟨t, ht_mem, ht_eq⟩
    have ht_eq' : t.map (Fin.cast ι.hn) = (simplicesOfDim K₂ d).get j := eq_of_beq ht_eq
    have ht_len : t.length = d + 1 := by
      have hj_len : ((simplicesOfDim K₂ d).get j).length = d + 1 :=
        eq_of_beq (List.mem_filter.mp (List.get_mem _ j)).2
      rw [← ht_eq', List.length_map] at hj_len; exact hj_len
    have ht_dim : t ∈ simplicesOfDim K₁ d := List.mem_filter.mpr ⟨ht_mem, by simp [ht_len]⟩
    rcases List.mem_iff_get.mp ht_dim with ⟨i₀, hi₀⟩
    rw [foldXor_ite_eq_unique (fun i =>
        if (((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j) = true
        then foldXor (fun k => bdryMat K₁ d i k && v k) else false) i₀]
    · simp only [hi₀, ht_eq', beq_self_eq_true, ↓reduceIte, bdryMat]
      congr 1; funext k
      rw [← ht_eq', isSublist_map_cast ι.hn]
    · intro i hi
      have hne : ((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) ≠ (simplicesOfDim K₂ d).get j := by
        intro hEq
        have h1 : (simplicesOfDim K₁ d).get i = (simplicesOfDim K₁ d).get i₀ :=
          map_fin_cast_inj ι.hn (hEq.trans (by rw [hi₀, ht_eq']))
        exact hi (nodup_get_inj (K₁.nodup.filter _) h1)
      exact if_neg (fun h => hne (eq_of_beq h))
  · have hfalse : K₁.simplices.any (fun t => t.map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j) = false := by
      cases h : K₁.simplices.any (fun t => t.map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j)
      · rfl
      · exact False.elim (hany h)
    have hRHS : foldXor (fun i =>
        if (((simplicesOfDim K₁ d).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j) = true
        then foldXor (fun k => bdryMat K₁ d i k && v k) else false) = false := by
      exact inclChainMap_at_rel ι d (matMulVec (bdryMat K₁ d) v) j hfalse
    rw [hRHS]
    have hLHS0 : (fun i => isSublist ((simplicesOfDim K₂ d).get j) (((simplicesOfDim K₁ (d + 1)).get i).map (Fin.cast ι.hn)) && v i) =
        fun _ => false := by
      funext i
      cases hsub : isSublist ((simplicesOfDim K₂ d).get j) (((simplicesOfDim K₁ (d + 1)).get i).map (Fin.cast ι.hn))
      · rfl
      · -- Since K₁ is downward closed, (simplicesOfDim K₂ d).get j must be in image of K₁!
        have hi_mem : (simplicesOfDim K₁ (d + 1)).get i ∈ K₁.simplices := (List.mem_filter.mp (List.get_mem _ i)).1
        let t := ((simplicesOfDim K₂ d).get j).map (Fin.cast ι.hn.symm)
        have ht_img : t.map (Fin.cast ι.hn) = (simplicesOfDim K₂ d).get j := by
          simp only [t, List.map_map]
          have : (Fin.cast ι.hn ∘ Fin.cast ι.hn.symm) = id := by funext x; cases x; rfl
          rw [this, List.map_id]
        have ht_sub : isSublist t ((simplicesOfDim K₁ (d + 1)).get i) = true := by
          rw [← isSublist_map_cast ι.hn, ht_img]; exact hsub
        have ht_ne : t ≠ [] := by
          intro hnil
          have hj_mem : (simplicesOfDim K₂ d).get j ∈ K₂.simplices := (List.mem_filter.mp (List.get_mem _ j)).1
          exact (K₂.nonempty_sorted _ hj_mem).1 (by rw [← ht_img, hnil]; rfl)
        have ht_mem : t ∈ K₁.simplices := K₁.downward_closed _ hi_mem t ht_ne ht_sub
        have hany' : K₁.simplices.any (fun s => s.map (Fin.cast ι.hn) == (simplicesOfDim K₂ d).get j) = true :=
          List.any_eq_true.mpr ⟨t, ht_mem, by simp [ht_img]⟩
        rw [hfalse] at hany'; cases hany'
    rw [hLHS0, foldXor_false]

private lemma projRel_bdry {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (v : F2Vec (dimC K₂ (d + 1))) :
    projRel ι d (matMulVec (bdryMat K₂ d) v) = matMulVec (relBdryMat ι d) (projRel ι (d + 1) v) := by
  funext r
  have hr_mem : (relSimplicesOfDim ι d).get r ∈ simplicesOfDim K₂ d :=
    (List.mem_filter.mp (List.get_mem (relSimplicesOfDim ι d) r)).1
  have hr_rel := (List.mem_filter.mp (List.get_mem (relSimplicesOfDim ι d) r)).2
  rcases List.mem_iff_get.mp hr_mem with ⟨j₀, hj₀⟩
  simp only [projRel, matMulVec]
  rw [foldXor_ite_eq_unique (fun j : Fin (dimC K₂ d) =>
      if ((simplicesOfDim K₂ d).get j == (relSimplicesOfDim ι d).get r) = true
      then foldXor (fun k => bdryMat K₂ d j k && v k) else false) j₀]
  · simp only [hj₀, beq_self_eq_true, ↓reduceIte]
    have hRHS : foldXor (fun s : Fin (relDimC ι (d + 1)) =>
        relBdryMat ι d r s && foldXor (fun k : Fin (dimC K₂ (d + 1)) =>
          if ((simplicesOfDim K₂ (d + 1)).get k == (relSimplicesOfDim ι (d + 1)).get s) = true
          then v k else false)) =
        foldXor (fun k : Fin (dimC K₂ (d + 1)) =>
          foldXor (fun s : Fin (relDimC ι (d + 1)) =>
            relBdryMat ι d r s &&
            if ((simplicesOfDim K₂ (d + 1)).get k == (relSimplicesOfDim ι (d + 1)).get s) = true
            then v k else false)) := by
      have h1 : (fun s => relBdryMat ι d r s && foldXor (fun k =>
          if ((simplicesOfDim K₂ (d + 1)).get k == (relSimplicesOfDim ι (d + 1)).get s) = true
          then v k else false)) =
          fun s => foldXor (fun k => relBdryMat ι d r s &&
            if ((simplicesOfDim K₂ (d + 1)).get k == (relSimplicesOfDim ι (d + 1)).get s) = true
            then v k else false) := by
        funext s; rw [← foldXor_and_left]
      exact Eq.trans (congrArg foldXor h1) (foldXor_swap _)
    rw [hRHS]
    congr 1; funext k
    by_cases hk_rel : K₁.simplices.any (fun t => t.map (Fin.cast ι.hn) == (simplicesOfDim K₂ (d + 1)).get k) = true
    · -- k is in K₁, so bdryMat K₂ d j₀ k = false (otherwise j₀ would be in K₁) and no s equals k
      have h0_rhs : (fun s : Fin (relDimC ι (d + 1)) =>
          relBdryMat ι d r s &&
          if ((simplicesOfDim K₂ (d + 1)).get k == (relSimplicesOfDim ι (d + 1)).get s) = true
          then v k else false) = fun _ => false := by
        funext s
        cases hbeq : ((simplicesOfDim K₂ (d + 1)).get k == (relSimplicesOfDim ι (d + 1)).get s)
        · simp
        · have hEq : (simplicesOfDim K₂ (d + 1)).get k = (relSimplicesOfDim ι (d + 1)).get s := eq_of_beq hbeq
          have hs_rel := (List.mem_filter.mp (List.get_mem (relSimplicesOfDim ι (d + 1)) s)).2
          rw [← hEq, hk_rel] at hs_rel; simp at hs_rel
      rw [h0_rhs, foldXor_false]
      cases hsub : bdryMat K₂ d j₀ k
      · rfl
      · rw [List.any_eq_true] at hk_rel
        rcases hk_rel with ⟨t, ht_mem, ht_eq⟩
        have ht_eq' : t.map (Fin.cast ι.hn) = (simplicesOfDim K₂ (d + 1)).get k := eq_of_beq ht_eq
        let u := ((simplicesOfDim K₂ d).get j₀).map (Fin.cast ι.hn.symm)
        have hu_img : u.map (Fin.cast ι.hn) = (simplicesOfDim K₂ d).get j₀ := by
          simp only [u, List.map_map]
          have : (Fin.cast ι.hn ∘ Fin.cast ι.hn.symm) = id := by funext x; cases x; rfl
          rw [this, List.map_id]
        have hu_sub : isSublist u t = true := by
          rw [← isSublist_map_cast ι.hn, hu_img, ht_eq']; exact hsub
        have hu_ne : u ≠ [] := by
          intro hnil
          have hj0_mem : (simplicesOfDim K₂ d).get j₀ ∈ K₂.simplices := (List.mem_filter.mp (List.get_mem _ j₀)).1
          exact (K₂.nonempty_sorted _ hj0_mem).1 (by rw [← hu_img, hnil]; rfl)
        have hu_mem : u ∈ K₁.simplices := K₁.downward_closed t ht_mem u hu_ne hu_sub
        have hany : K₁.simplices.any (fun s => s.map (Fin.cast ι.hn) == (relSimplicesOfDim ι d).get r) = true :=
          List.any_eq_true.mpr ⟨u, hu_mem, by rw [hu_img, hj₀]; exact beq_self_eq_true _⟩
        simp [hany] at hr_rel
    · have hk_false : K₁.simplices.any (fun t => t.map (Fin.cast ι.hn) == (simplicesOfDim K₂ (d + 1)).get k) = false := by
        cases h : K₁.simplices.any (fun t => t.map (Fin.cast ι.hn) == (simplicesOfDim K₂ (d + 1)).get k)
        · rfl
        · exact False.elim (hk_rel h)
      have hk_in_rel : (simplicesOfDim K₂ (d + 1)).get k ∈ relSimplicesOfDim ι (d + 1) :=
        List.mem_filter.mpr ⟨List.get_mem _ k, by simp [hk_false]⟩
      rcases List.mem_iff_get.mp hk_in_rel with ⟨s₀, hs₀⟩
      symm
      refine Eq.trans (foldXor_ite_eq_unique (m := relDimC ι (d + 1)) _ (s₀ : Fin (relDimC ι (d + 1))) ?_) ?_
      · intro s hs
        have hne : (simplicesOfDim K₂ (d + 1)).get k ≠ (relSimplicesOfDim ι (d + 1)).get s := by
          intro hEq
          have hnodup : (relSimplicesOfDim ι (d + 1)).Nodup := (K₂.nodup.filter _).filter _
          exact hs (nodup_get_inj hnodup (hs₀.trans hEq).symm)
        simp [beq_false_of_ne hne]
      · rw [if_pos (by rw [hs₀]; exact beq_self_eq_true _)]
        congr 1
        unfold relBdryMat bdryMat
        exact congrArg₂ isSublist hj₀.symm hs₀
  · intro j hj
    have hne : (simplicesOfDim K₂ d).get j ≠ (relSimplicesOfDim ι d).get r := by
      intro hEq
      exact hj (nodup_get_inj (K₂.nodup.filter _) (hEq.trans hj₀.symm))
    simp [beq_false_of_ne hne]

private lemma les_part2 (K₁ K₂ : FinSimpComplex) (ι : SubcomplexInclusion K₁ K₂) :
    (∀ d : Nat, InclInducesHomologyIso ι d) ↔ (∀ d : Nat, RelAcyclic ι d) := by
  constructor
  · intro hiso d z hz
    let c : F2Vec (dimC K₂ d) := liftRel ι d z
    have hpc : projRel ι d c = z := projRel_liftRel ι d z
    cases d with
    | zero =>
      rcases (hiso 0).2.2 ⟨c, trivial⟩ with ⟨z₁, w, hw⟩
      refine ⟨projRel ι 1 w, ?_⟩
      rw [← projRel_bdry ι 0 w, hw, projRel_add, hpc, projRel_incl, vecAdd_zero_right]
    | succ k =>
      have hp_bdry : projRel ι k (matMulVec (bdryMat K₂ k) c) = vecZero (relDimC ι k) := by
        rw [projRel_bdry, hpc]; exact hz
      rcases exists_incl_of_projRel_zero ι k _ hp_bdry with ⟨y, hy⟩
      have hy_cyc : IsCycle K₁ k y := by
        cases k with
        | zero => trivial
        | succ m =>
          apply inclChainMap_injective ι m
          rw [← bdry_inclChainMap ι m y, hy, bdry_bdry_zero, inclChainMap_zero]
      have hy_bdry : IsBoundary K₁ k y :=
        (hiso k).2.1 ⟨y, hy_cyc⟩ ⟨c, hy.symm⟩
      rcases hy_bdry with ⟨u, hu⟩
      have hcyc : IsCycle K₂ (k + 1) (vecAdd c (inclChainMap ι (k + 1) u)) := by
        change matMulVec (bdryMat K₂ k) (vecAdd c (inclChainMap ι (k + 1) u)) = vecZero (dimC K₂ k)
        rw [matMulVec_add, bdry_inclChainMap, hu, hy, vecAdd_self]
      rcases (hiso (k + 1)).2.2 ⟨vecAdd c (inclChainMap ι (k + 1) u), hcyc⟩ with ⟨z₁, w, hw⟩
      refine ⟨projRel ι (k + 2) w, ?_⟩
      rw [← projRel_bdry ι (k + 1) w, hw, projRel_add, projRel_add, hpc, projRel_incl, projRel_incl,
        vecAdd_zero_right, vecAdd_zero_right]
  · intro hrel d
    refine ⟨?_, ?_, ?_⟩
    · intro z
      cases d with
      | zero => trivial
      | succ k =>
        change matMulVec (bdryMat K₂ k) (inclChainMap ι (k + 1) z.1) = vecZero (dimC K₂ k)
        rw [bdry_inclChainMap, z.2, inclChainMap_zero]
    · intro z ⟨w, hw⟩
      have hpw_cyc : IsRelCycle ι (d + 1) (projRel ι (d + 1) w) := by
        change matMulVec (relBdryMat ι d) (projRel ι (d + 1) w) = vecZero (relDimC ι d)
        rw [← projRel_bdry, hw, projRel_incl]
      rcases hrel (d + 1) (projRel ι (d + 1) w) hpw_cyc with ⟨r, hr⟩
      let w' := liftRel ι (d + 2) r
      have hp0 : projRel ι (d + 1) (vecAdd w (matMulVec (bdryMat K₂ (d + 1)) w')) = vecZero (relDimC ι (d + 1)) := by
        rw [projRel_add, projRel_bdry, projRel_liftRel, hr, vecAdd_self]
      rcases exists_incl_of_projRel_zero ι (d + 1) _ hp0 with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      apply inclChainMap_injective ι d
      rw [← bdry_inclChainMap, hu, matMulVec_add, hw, bdry_bdry_zero, vecAdd_zero_right]
    · intro z₂
      have hpz_cyc : IsRelCycle ι d (projRel ι d z₂.1) := by
        cases d with
        | zero => trivial
        | succ k =>
          change matMulVec (relBdryMat ι k) (projRel ι (k + 1) z₂.1) = vecZero (relDimC ι k)
          rw [← projRel_bdry, z₂.2]
          funext r; simp [projRel, vecZero, foldXor_false]
      rcases hrel d (projRel ι d z₂.1) hpz_cyc with ⟨r, hr⟩
      let w := liftRel ι (d + 1) r
      have hp0 : projRel ι d (vecAdd z₂.1 (matMulVec (bdryMat K₂ d) w)) = vecZero (relDimC ι d) := by
        rw [projRel_add, projRel_bdry, projRel_liftRel, hr, vecAdd_self]
      rcases exists_incl_of_projRel_zero ι d _ hp0 with ⟨z₁, hz₁⟩
      have hz₁_cyc : IsCycle K₁ d z₁ := by
        cases d with
        | zero => trivial
        | succ k =>
          apply inclChainMap_injective ι k
          rw [← bdry_inclChainMap, hz₁, matMulVec_add, z₂.2, bdry_bdry_zero, vecAdd_self, inclChainMap_zero]
      refine ⟨⟨z₁, hz₁_cyc⟩, w, ?_⟩
      rw [hz₁, ← vecAdd_assoc, vecAdd_self, vecAdd_zero_left]

/-! ### Section 4: `F2HomologyEquiv`, `Homologous` Equivalence, and Part (3) -/

private lemma homologous_refl (K : FinSimpComplex) (d : Nat) (z : Cycle K d) :
    Homologous K d z z :=
  ⟨vecZero (dimC K (d + 1)), by rw [matMulVec_zero, vecAdd_self]⟩

private lemma homologous_symm (K : FinSimpComplex) (d : Nat) {z₁ z₂ : Cycle K d}
    (h : Homologous K d z₁ z₂) : Homologous K d z₂ z₁ := by
  rcases h with ⟨w, hw⟩
  exact ⟨w, by rw [vecAdd_comm, hw]⟩

private lemma homologous_trans (K : FinSimpComplex) (d : Nat) {z₁ z₂ z₃ : Cycle K d}
    (h12 : Homologous K d z₁ z₂) (h23 : Homologous K d z₂ z₃) : Homologous K d z₁ z₃ := by
  rcases h12 with ⟨w₁, hw₁⟩
  rcases h23 with ⟨w₂, hw₂⟩
  refine ⟨vecAdd w₁ w₂, ?_⟩
  rw [matMulVec_add, hw₁, hw₂]
  funext i; simp only [vecAdd]; cases z₁.1 i <;> cases z₂.1 i <;> cases z₃.1 i <;> rfl

private lemma quot_mk_eq_iff_homologous (K : FinSimpComplex) (d : Nat) (z₁ z₂ : Cycle K d) :
    Quot.mk (Homologous K d) z₁ = Quot.mk (Homologous K d) z₂ ↔ Homologous K d z₁ z₂ := by
  constructor
  · intro h
    have hpred : Quot.lift (fun z => Homologous K d z₁ z)
        (fun a b hab => propext ⟨fun h1a => homologous_trans K d h1a hab,
          fun h1b => homologous_trans K d h1b (homologous_symm K d hab)⟩)
        (Quot.mk (Homologous K d) z₁) =
        Quot.lift (fun z => Homologous K d z₁ z)
        (fun a b hab => propext ⟨fun h1a => homologous_trans K d h1a hab,
          fun h1b => homologous_trans K d h1b (homologous_symm K d hab)⟩)
        (Quot.mk (Homologous K d) z₂) := congrArg _ h
    exact hpred.mp (homologous_refl K d z₁)
  · exact Quot.sound

private def homEquiv_refl (K : FinSimpComplex) (d : Nat) : F2HomologyEquiv K K d where
  toFun := id
  invFun := id
  map_zero := rfl
  map_add := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def homEquiv_symm {K₁ K₂ : FinSimpComplex} {d : Nat} (e : F2HomologyEquiv K₁ K₂ d) :
    F2HomologyEquiv K₂ K₁ d where
  toFun := e.invFun
  invFun := e.toFun
  map_zero := by rw [← e.map_zero, e.left_inv]
  map_add := fun x y => by
    have h := e.map_add (e.invFun x) (e.invFun y)
    rw [e.right_inv, e.right_inv] at h
    rw [← h, e.left_inv]
  left_inv := e.right_inv
  right_inv := e.left_inv

private def homEquiv_trans {K₁ K₂ K₃ : FinSimpComplex} {d : Nat}
    (e₁ : F2HomologyEquiv K₁ K₂ d) (e₂ : F2HomologyEquiv K₂ K₃ d) :
    F2HomologyEquiv K₁ K₃ d where
  toFun := fun x => e₂.toFun (e₁.toFun x)
  invFun := fun z => e₁.invFun (e₂.invFun z)
  map_zero := by rw [e₁.map_zero, e₂.map_zero]
  map_add := fun x y => by rw [e₁.map_add, e₂.map_add]
  left_inv := fun x => by rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun z => by rw [e₁.right_inv, e₂.right_inv]

private lemma homEquiv_of_inclIso {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂) (d : Nat)
    (hiso : InclInducesHomologyIso ι d) : Nonempty (F2HomologyEquiv K₁ K₂ d) := by
  let toFun : Homology K₁ d → Homology K₂ d :=
    Quot.lift (fun z => Quot.mk (Homologous K₂ d) ⟨inclChainMap ι d z.1, hiso.1 z⟩) (by
      intro z₁ z₂ ⟨w, hw⟩
      apply Quot.sound
      exact ⟨inclChainMap ι (d + 1) w, by rw [bdry_inclChainMap, hw, inclChainMap_add]⟩)
  have hmap_zero : toFun (homZero K₁ d) = homZero K₂ d := by
    apply Quot.sound
    refine ⟨vecZero (dimC K₂ (d + 1)), ?_⟩
    change matMulVec (bdryMat K₂ d) (vecZero (dimC K₂ (d + 1))) = vecAdd (inclChainMap ι d (vecZero (dimC K₁ d))) (vecZero (dimC K₂ d))
    rw [matMulVec_zero, inclChainMap_zero, vecAdd_self]
  have hmap_add : ∀ x y, toFun (homAdd K₁ d x y) = homAdd K₂ d (toFun x) (toFun y) := by
    intro x y
    refine @Quot.ind _ _ (fun x => toFun (homAdd K₁ d x y) = homAdd K₂ d (toFun x) (toFun y)) (fun z₁ => ?_) x
    refine @Quot.ind _ _ (fun y => toFun (homAdd K₁ d (Quot.mk _ z₁) y) = homAdd K₂ d (toFun (Quot.mk _ z₁)) (toFun y)) (fun z₂ => ?_) y
    apply Quot.sound
    exact ⟨vecZero (dimC K₂ (d + 1)), by rw [matMulVec_zero]; simp only [cycleAdd, inclChainMap_add, vecAdd_self]⟩
  have hinj : ∀ x₁ x₂, toFun x₁ = toFun x₂ → x₁ = x₂ := by
    intro x₁ x₂
    refine @Quot.ind _ _ (fun x₁ => toFun x₁ = toFun x₂ → x₁ = x₂) (fun z₁ => ?_) x₁
    refine @Quot.ind _ _ (fun x₂ => toFun (Quot.mk _ z₁) = toFun x₂ → Quot.mk _ z₁ = x₂) (fun z₂ h => ?_) x₂
    have h' : Quot.mk (Homologous K₂ d) ⟨inclChainMap ι d z₁.1, hiso.1 z₁⟩ =
        Quot.mk (Homologous K₂ d) ⟨inclChainMap ι d z₂.1, hiso.1 z₂⟩ := h
    rw [quot_mk_eq_iff_homologous] at h' ⊢
    have hadd : IsBoundary K₂ d (inclChainMap ι d (cycleAdd K₁ d z₁ z₂).1) := by
      rw [cycleAdd, inclChainMap_add]; exact h'
    exact hiso.2.1 (cycleAdd K₁ d z₁ z₂) hadd
  have hsurj : ∀ y, ∃ x, toFun x = y := by
    intro y
    refine @Quot.ind _ _ (fun y => ∃ x, toFun x = y) (fun z₂ => ?_) y
    rcases hiso.2.2 z₂ with ⟨z₁, hw⟩
    refine ⟨Quot.mk (Homologous K₁ d) z₁, ?_⟩
    apply Quot.sound
    exact homologous_symm K₂ d hw
  let invFun : Homology K₂ d → Homology K₁ d := fun y => Classical.choose (hsurj y)
  have hright : ∀ y, toFun (invFun y) = y := fun y => Classical.choose_spec (hsurj y)
  have hleft : ∀ x, invFun (toFun x) = x := fun x => hinj _ _ (hright (toFun x))
  exact ⟨⟨toFun, invFun, hmap_zero, hmap_add, hleft, hright⟩⟩

private lemma part3a (E B : FinSimpComplex) (p : SimpMap E B)
    (hB : B.simplices ≠ []) (hconn : IsConnected B)
    (hiso : ∀ σ ∈ B.simplices, ∀ τ ∈ B.simplices, ∀ (hface : isSublist σ τ = true), ∀ d : Nat,
      InclInducesHomologyIso (preimageInclusion E B p hface) d) :
    ∃ F : FinSimpComplex, IsHomologyQuasifib E B p F := by
  cases hBs : B.simplices with
  | nil => exact False.elim (hB hBs)
  | cons σ₀ rest =>
    have hσ0 : σ₀ ∈ B.simplices := by rw [hBs]; exact List.mem_cons_self ..
    refine ⟨preimageSubcomplex E B p σ₀, ?_, hiso⟩
    intro σ hσ d
    have hfc : FaceConn B σ σ₀ := hconn σ hσ σ₀ hσ0
    induction hfc with
    | refl _ _ => exact ⟨homEquiv_refl _ d⟩
    | up h1 h2 hface _ ih =>
      rcases homEquiv_of_inclIso (preimageInclusion E B p hface) d (hiso _ h1 _ h2 hface d) with ⟨e1⟩
      rcases ih hBs hσ0 h2 with ⟨e2⟩
      exact ⟨homEquiv_trans e1 e2⟩
    | down h1 h2 hface _ ih =>
      rcases homEquiv_of_inclIso (preimageInclusion E B p hface) d (hiso _ h2 _ h1 hface d) with ⟨e1⟩
      rcases ih hBs hσ0 h2 with ⟨e2⟩
      exact ⟨homEquiv_trans (homEquiv_symm e1) e2⟩

private lemma inclIso_self (K : FinSimpComplex) (ι : SubcomplexInclusion K K) (d : Nat) :
    InclInducesHomologyIso ι d := by
  have hid : ∀ v : F2Vec (dimC K d), inclChainMap ι d v = v := by
    intro v
    funext j
    have hj : ((simplicesOfDim K d).get j).map (Fin.cast ι.hn) = (simplicesOfDim K d).get j :=
      List.map_id _
    exact inclChainMap_at_image ι d v j j hj
  refine ⟨fun z => by rw [hid]; exact z.2,
          fun z hz => by rw [hid] at hz; exact hz,
          fun z => ⟨z, by rw [hid, vecAdd_self]; exact ⟨vecZero _, matMulVec_zero _⟩⟩⟩

private lemma foldXor_bdry0_zero (K : FinSimpComplex) (w : F2Vec (dimC K 1)) :
    foldXor (matMulVec (bdryMat K 0) w) = false := by
  unfold matMulVec
  rw [foldXor_swap]
  have hcol : ∀ j : Fin (dimC K 1), foldXor (fun i : Fin (dimC K 0) => bdryMat K 0 i j && w j) = false := by
    intro j
    rw [foldXor_and_right]
    let e := (simplicesOfDim K 1).get j
    have he_mem : e ∈ K.simplices := (List.mem_filter.mp (List.get_mem _ j)).1
    have he_len : e.length = 2 := eq_of_beq (List.mem_filter.mp (List.get_mem _ j)).2
    have he_sort : IsStrictlySorted e := (K.nonempty_sorted e he_mem).2
    cases he_eq : e with
    | nil => simp [he_eq] at he_len
    | cons a rest =>
      cases rest with
      | nil => simp [he_eq] at he_len
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp [he_eq] at he_len
        | nil =>
          have hab : a.val < b.val := (he_eq ▸ he_sort).1
          have ha_mem : [a] ∈ simplicesOfDim K 0 := by
            rw [simplicesOfDim, List.mem_filter]
            refine ⟨K.downward_closed e he_mem [a] (by simp) ?_, rfl⟩
            rw [he_eq]; simp [isSublist]
          have hb_mem : [b] ∈ simplicesOfDim K 0 := by
            rw [simplicesOfDim, List.mem_filter]
            refine ⟨K.downward_closed e he_mem [b] (by simp) ?_, rfl⟩
            have hba : (b == a) = false := beq_false_of_ne (fun h : b = a => Nat.lt_irrefl a.val (h ▸ hab))
            rw [he_eq]; simp [isSublist, hba]
          rcases List.mem_iff_get.mp ha_mem with ⟨i₁, hi₁⟩
          rcases List.mem_iff_get.mp hb_mem with ⟨i₂, hi₂⟩
          have hi12 : i₁ ≠ i₂ := by
            intro hEq; subst hEq
            have h1 := hi₁.symm.trans hi₂
            have h2 : a = b := (List.cons.inj h1).1
            exact Nat.lt_irrefl a.val (h2 ▸ hab)
          have htwo : foldXor (fun i : Fin (dimC K 0) => bdryMat K 0 i j) = false := by
            apply foldXor_two_true _ i₁ i₂ hi12
            · change isSublist ((simplicesOfDim K 0).get i₁) e = true
              rw [hi₁, he_eq]; simp [isSublist]
            · have hba : (b == a) = false := beq_false_of_ne (fun h : b = a => Nat.lt_irrefl a.val (h ▸ hab))
              change isSublist ((simplicesOfDim K 0).get i₂) e = true
              rw [hi₂, he_eq]; simp [isSublist, hba]
            · intro i hi1_ne hi2_ne
              cases hval : bdryMat K 0 i j
              · rfl
              · let v := (simplicesOfDim K 0).get i
                have hv_len : v.length = 1 := eq_of_beq (List.mem_filter.mp (List.get_mem _ i)).2
                cases hv_eq : v with
                | nil => simp [hv_eq] at hv_len
                | cons x xs =>
                  cases xs with
                  | cons _ _ => simp [hv_eq] at hv_len
                  | nil =>
                    have hx_mem : x ∈ [a, b] := by
                      rw [← he_eq]
                      unfold bdryMat at hval
                      change isSublist v e = true at hval
                      rw [hv_eq] at hval
                      exact isSublist_mem hval x (List.mem_cons_self ..)
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_mem
                    rcases hx_mem with rfl | rfl
                    · exact False.elim (hi1_ne (nodup_get_inj (K.nodup.filter _) (hv_eq.trans hi₁.symm)))
                    · exact False.elim (hi2_ne (nodup_get_inj (K.nodup.filter _) (hv_eq.trans hi₂.symm)))
          rw [htwo]; rfl
  have hall : (fun j : Fin (dimC K 1) => foldXor (fun i : Fin (dimC K 0) => bdryMat K 0 i j && w j)) = fun _ => false :=
    funext hcol
  rw [hall, foldXor_false]

private lemma not_homEquiv_nonempty_empty (K₁ K₂ : FinSimpComplex)
    (h1 : dimC K₁ 0 > 0) (h2 : dimC K₂ 0 = 0) :
    ¬ Nonempty (F2HomologyEquiv K₁ K₂ 0) := by
  intro ⟨e⟩
  let z₁ : Cycle K₁ 0 := ⟨fun i => if i = ⟨0, h1⟩ then true else false, trivial⟩
  have hne : Quot.mk (Homologous K₁ 0) z₁ ≠ homZero K₁ 0 := by
    intro hEq
    rw [homZero, quot_mk_eq_iff_homologous] at hEq
    rcases hEq with ⟨w, hw⟩
    have h0 := foldXor_bdry0_zero K₁ w
    rw [hw] at h0
    have hsum : foldXor (vecAdd z₁.1 (cycleZero K₁ 0).1) = true := by
      have : vecAdd z₁.1 (cycleZero K₁ 0).1 = fun i : Fin (dimC K₁ 0) => if i = ⟨0, h1⟩ then true else false := by
        funext i; simp [vecAdd, z₁, cycleZero, vecZero]
      rw [this, foldXor_ite_eq]
    rw [hsum] at h0; cases h0
  have hsub : ∀ x y : Homology K₂ 0, x = y := by
    intro x y
    refine @Quot.ind _ _ (fun x => x = y) (fun a => ?_) x
    refine @Quot.ind _ _ (fun y => Quot.mk _ a = y) (fun b => ?_) y
    have hab : a = b := by
      cases a; cases b; congr 1; funext i; exact Fin.elim0 (h2 ▸ i)
    rw [hab]
  have heq2 : e.toFun (Quot.mk (Homologous K₁ 0) z₁) = e.toFun (homZero K₁ 0) := hsub _ _
  have heq1 : Quot.mk (Homologous K₁ 0) z₁ = homZero K₁ 0 := by
    rw [← e.left_inv (Quot.mk _ z₁), ← e.left_inv (homZero K₁ 0), heq2]
  exact hne heq1

private lemma part3b :
    ∃ (E B : FinSimpComplex) (p : SimpMap E B),
      (∀ σ ∈ B.simplices, ∀ τ ∈ B.simplices, ∀ (hface : isSublist σ τ = true), ∀ d : Nat,
        InclInducesHomologyIso (preimageInclusion E B p hface) d) ∧
      ∀ F : FinSimpComplex, ¬ IsHomologyQuasifib E B p F := by
  let p : SimpMap delta0 twoPts := {
    toFun := fun _ => ⟨0, by decide⟩
    map_simplex := by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hnil
      · decide
      · cases hnil
  }
  refine ⟨delta0, twoPts, p, ?_, ?_⟩
  · intro σ hσ τ hτ hface d
    have hσ_eq : σ = [⟨0, by decide⟩] ∨ σ = [⟨1, by decide⟩] := by
      rcases List.mem_cons.mp hσ with rfl | hσ
      · exact Or.inl rfl
      · rcases List.mem_cons.mp hσ with rfl | hnil
        · exact Or.inr rfl
        · cases hnil
    have hτ_eq : τ = [⟨0, by decide⟩] ∨ τ = [⟨1, by decide⟩] := by
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact Or.inl rfl
      · rcases List.mem_cons.mp hτ with rfl | hnil
        · exact Or.inr rfl
        · cases hnil
    have heq : σ = τ := by
      rcases hσ_eq with rfl | rfl <;> rcases hτ_eq with rfl | rfl
      · rfl
      · simp [isSublist] at hface
      · simp [isSublist] at hface
      · rfl
    subst heq
    exact inclIso_self _ _ d
  · intro F ⟨hF, _⟩
    have h0 : [⟨0, by decide⟩] ∈ twoPts.simplices := by decide
    have h1 : [⟨1, by decide⟩] ∈ twoPts.simplices := by decide
    rcases hF _ h0 0 with ⟨e0⟩
    rcases hF _ h1 0 with ⟨e1⟩
    exact not_homEquiv_nonempty_empty (preimageSubcomplex delta0 twoPts p [⟨0, by decide⟩])
      (preimageSubcomplex delta0 twoPts p [⟨1, by decide⟩]) (by decide) (by decide)
      ⟨homEquiv_trans e0 (homEquiv_symm e1)⟩

/-! ### Section 5: `IsF2Acyclic` Characterization, Cone Acyclicity, and Part (4) -/

private lemma delta0_homology_pos_subsingleton (k : Nat) (x y : Homology delta0 (k + 1)) : x = y := by
  refine @Quot.ind _ _ (fun x => x = y) (fun a => ?_) x
  refine @Quot.ind _ _ (fun y => Quot.mk _ a = y) (fun b => ?_) y
  have hab : a = b := by
    cases a; cases b; congr 1; funext i
    have hdim : dimC delta0 (k + 1) = 0 := by simp [dimC, simplicesOfDim, delta0]
    exact Fin.elim0 (hdim ▸ i)
  rw [hab]

private lemma isF2Acyclic_iff (K : FinSimpComplex) :
    IsF2Acyclic K ↔
      (dimC K 0 > 0 ∧
       (∀ z : F2Vec (dimC K 0), foldXor z = false → IsBoundary K 0 z) ∧
       (∀ k : Nat, ∀ z : Cycle K (k + 1), IsBoundary K (k + 1) z.1)) := by
  constructor
  · intro hacyc
    have hpos : dimC K 0 > 0 := by
      cases h0 : dimC K 0 with
      | zero =>
        rcases hacyc 0 with ⟨e⟩
        exact False.elim (not_homEquiv_nonempty_empty delta0 K (by decide) h0 ⟨homEquiv_symm e⟩)
      | succ m => exact Nat.zero_lt_succ m
    refine ⟨hpos, ?_, ?_⟩
    · intro z hfz
      rcases hacyc 0 with ⟨e⟩
      -- H_0(delta0) has 2 elements: homZero and z0_1
      let u0 : Cycle delta0 0 := ⟨fun _ => true, trivial⟩
      have hdelta0_cases : ∀ y : Homology delta0 0, y = homZero delta0 0 ∨ y = Quot.mk (Homologous delta0 0) u0 := by
        intro y
        refine @Quot.ind _ _ (fun y => y = homZero delta0 0 ∨ y = Quot.mk _ u0) (fun c => ?_) y
        cases hc : c.1 ⟨0, by decide⟩
        · left
          have hEq : c = cycleZero delta0 0 := by
            cases c; exact Subtype.ext (funext fun i => by
              have hdim : dimC delta0 0 = 1 := by decide
              have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
              rw [hi]; exact hc)
          rw [hEq]; rfl
        · right
          have hEq : c = u0 := by
            cases c; exact Subtype.ext (funext fun i => by
              have hdim : dimC delta0 0 = 1 := by decide
              have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
              rw [hi]; exact hc)
          rw [hEq]
      -- Augmentation aug : Homology K 0 → Bool is well-defined
      let aug : Homology K 0 → Bool :=
        Quot.lift (fun c => foldXor c.1) (by
          intro c₁ c₂ ⟨w, hw⟩
          have h0 := foldXor_bdry0_zero K w
          rw [hw] at h0
          have hxor : foldXor (vecAdd c₁.1 c₂.1) = xor (foldXor c₁.1) (foldXor c₂.1) := foldXor_xor c₁.1 c₂.1
          rw [hxor] at h0
          cases h1 : foldXor c₁.1 <;> cases h2 : foldXor c₂.1 <;> simp [h1, h2] at h0 ⊢)
      have haug_zero : aug (homZero K 0) = false := foldXor_false _
      let v1 : Cycle K 0 := ⟨fun i => if i = ⟨0, hpos⟩ then true else false, trivial⟩
      have haug_v1 : aug (Quot.mk (Homologous K 0) v1) = true := foldXor_ite_eq ⟨0, hpos⟩ true
      have he_v1 : e.toFun (Quot.mk (Homologous K 0) v1) = Quot.mk (Homologous delta0 0) u0 := by
        rcases hdelta0_cases (e.toFun (Quot.mk (Homologous K 0) v1)) with h0 | h1
        · have hEq : Quot.mk (Homologous K 0) v1 = homZero K 0 := by
            rw [← e.left_inv (Quot.mk _ v1), h0, ← e.map_zero, e.left_inv]
          have := congrArg aug hEq
          rw [haug_v1, haug_zero] at this; cases this
        · exact h1
      rcases hdelta0_cases (e.toFun (Quot.mk (Homologous K 0) ⟨z, trivial⟩)) with h0 | h1
      · have hEq : Quot.mk (Homologous K 0) ⟨z, trivial⟩ = homZero K 0 := by
          rw [← e.left_inv (Quot.mk _ ⟨z, trivial⟩), h0, ← e.map_zero, e.left_inv]
        rw [homZero, quot_mk_eq_iff_homologous] at hEq
        simpa only [Homologous, cycleZero, vecAdd_zero_right] using hEq
      · have hEq : Quot.mk (Homologous K 0) ⟨z, trivial⟩ = Quot.mk (Homologous K 0) v1 := by
          have h2 : e.invFun (e.toFun (Quot.mk (Homologous K 0) ⟨z, trivial⟩)) =
              e.invFun (e.toFun (Quot.mk (Homologous K 0) v1)) := by rw [h1, he_v1]
          exact (e.left_inv _).symm.trans (h2.trans (e.left_inv _))
        have := congrArg aug hEq
        change foldXor z = aug (Quot.mk (Homologous K 0) v1) at this
        rw [hfz, haug_v1] at this; cases this
    · intro k z
      rcases hacyc (k + 1) with ⟨e⟩
      have hEq : e.toFun (Quot.mk (Homologous K (k + 1)) z) = e.toFun (homZero K (k + 1)) :=
        delta0_homology_pos_subsingleton k _ _
      have hEq' : Quot.mk (Homologous K (k + 1)) z = homZero K (k + 1) := by
        rw [← e.left_inv (Quot.mk _ z), ← e.left_inv (homZero K (k + 1)), hEq]
      rw [homZero, quot_mk_eq_iff_homologous] at hEq'
      simpa only [Homologous, cycleZero, vecAdd_zero_right] using hEq'
  · intro ⟨hpos, h0, hpos_d⟩ d
    cases d with
    | zero =>
      let toFun : Homology K 0 → Homology delta0 0 :=
        Quot.lift (fun c => Quot.mk (Homologous delta0 0) ⟨fun _ => foldXor c.1, trivial⟩) (by
          intro c₁ c₂ ⟨w, hw⟩
          have hf := foldXor_bdry0_zero K w
          rw [hw, foldXor_vecAdd] at hf
          have hfeq : foldXor c₁.1 = foldXor c₂.1 := by
            cases h1 : foldXor c₁.1 <;> cases h2 : foldXor c₂.1 <;> simp [h1, h2] at hf ⊢
          rw [hfeq])
      let invFun : Homology delta0 0 → Homology K 0 :=
        Quot.lift (fun c => Quot.mk (Homologous K 0) ⟨fun i => if i = ⟨0, hpos⟩ then c.1 ⟨0, by decide⟩ else false, trivial⟩) (by
          intro c₁ c₂ ⟨w, hw⟩
          have hf := foldXor_bdry0_zero delta0 w
          rw [hw] at hf
          have hfeq : c₁.1 ⟨0, by decide⟩ = c₂.1 ⟨0, by decide⟩ := by
            have h1 : foldXor (vecAdd c₁.1 c₂.1) = xor (c₁.1 ⟨0, by decide⟩) (c₂.1 ⟨0, by decide⟩) := by
              change xor (xor (c₁.1 ⟨0, by decide⟩) (c₂.1 ⟨0, by decide⟩)) false = _
              simp
            rw [h1] at hf
            cases ha : c₁.1 ⟨0, by decide⟩ <;> cases hb : c₂.1 ⟨0, by decide⟩ <;> simp [ha, hb] at hf ⊢
          rw [hfeq])
      refine ⟨⟨toFun, invFun, ?_, ?_, ?_, ?_⟩⟩
      · change Quot.mk (Homologous delta0 0) ⟨fun _ => foldXor (vecZero (dimC K 0)), trivial⟩ = homZero delta0 0
        apply congrArg (Quot.mk (Homologous delta0 0))
        exact Subtype.ext (funext fun _ => foldXor_false _)
      · intro x y
        refine @Quot.ind _ _ (fun x => toFun (homAdd K 0 x y) = homAdd delta0 0 (toFun x) (toFun y)) (fun a => ?_) x
        refine @Quot.ind _ _ (fun y => toFun (homAdd K 0 (Quot.mk _ a) y) = homAdd delta0 0 (toFun (Quot.mk _ a)) (toFun y)) (fun b => ?_) y
        apply congrArg (Quot.mk (Homologous delta0 0))
        congr 1; funext _; exact foldXor_xor a.1 b.1
      · intro x
        refine @Quot.ind _ _ (fun x => invFun (toFun x) = x) (fun a => ?_) x
        apply Quot.sound
        apply h0
        rw [foldXor_vecAdd, foldXor_ite_eq, Bool.xor_self]
      · intro y
        refine @Quot.ind _ _ (fun y => toFun (invFun y) = y) (fun b => ?_) y
        apply congrArg (Quot.mk (Homologous delta0 0))
        cases b with | mk bv _ =>
        congr 1; funext i
        have hdim : dimC delta0 0 = 1 := by decide
        have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
        rw [hi, foldXor_ite_eq]
    | succ k =>
      refine ⟨⟨fun _ => homZero delta0 (k + 1), fun _ => homZero K (k + 1),
        rfl, fun _ _ => delta0_homology_pos_subsingleton k _ _, ?_, fun y => delta0_homology_pos_subsingleton k _ _⟩⟩
      intro x
      refine @Quot.ind _ _ (fun x => homZero K (k + 1) = x) (fun a => ?_) x
      apply Quot.sound
      simpa only [Homologous, cycleZero, vecAdd_zero_left] using hpos_d k a

private lemma inclIso_of_acyclic {K₁ K₂ : FinSimpComplex} (ι : SubcomplexInclusion K₁ K₂)
    (h1 : IsF2Acyclic K₁) (h2 : IsF2Acyclic K₂) (d : Nat) :
    InclInducesHomologyIso ι d := by
  rw [isF2Acyclic_iff] at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro z
    cases d with
    | zero => trivial
    | succ k =>
      change matMulVec (bdryMat K₂ k) (inclChainMap ι (k + 1) z.1) = vecZero (dimC K₂ k)
      rw [bdry_inclChainMap, z.2, inclChainMap_zero]
  · intro z hz
    cases d with
    | zero =>
      rcases hz with ⟨w, hw⟩
      have hf := foldXor_bdry0_zero K₂ w
      rw [hw] at hf
      have hpres : foldXor (inclChainMap ι 0 z.1) = foldXor z.1 := by
        unfold inclChainMap
        rw [foldXor_swap]
        congr 1; funext i
        have hi_mem : (simplicesOfDim K₁ 0).get i ∈ K₁.simplices := (List.mem_filter.mp (List.get_mem _ i)).1
        have hi_len : ((simplicesOfDim K₁ 0).get i).length = 1 := eq_of_beq (List.mem_filter.mp (List.get_mem _ i)).2
        have himg : ((simplicesOfDim K₁ 0).get i).map (Fin.cast ι.hn) ∈ simplicesOfDim K₂ 0 :=
          List.mem_filter.mpr ⟨ι.subset _ hi_mem, by rw [List.length_map, hi_len]; rfl⟩
        rcases List.mem_iff_get.mp himg with ⟨j₀, hj₀⟩
        have hj₀' : (simplicesOfDim K₂ 0).get (j₀ : Fin (dimC K₂ 0)) = ((simplicesOfDim K₁ 0).get i).map (Fin.cast ι.hn) := hj₀
        exact Eq.trans
          (foldXor_ite_eq_unique (m := dimC K₂ 0)
            (fun j : Fin (dimC K₂ 0) => if (((simplicesOfDim K₁ 0).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ 0).get j) then z.1 i else false)
            (j₀ : Fin (dimC K₂ 0))
            (fun j hj => by
              have hne : ((simplicesOfDim K₁ 0).get i).map (Fin.cast ι.hn) ≠ (simplicesOfDim K₂ 0).get j := by
                intro hEq; exact hj (nodup_get_inj (K₂.nodup.filter _) (hj₀.trans hEq).symm)
              exact if_neg (fun h => hne (eq_of_beq h))))
          (if_pos (by rw [hj₀']; exact beq_self_eq_true _))
      rw [hpres] at hf
      exact h1.2.1 z.1 hf
    | succ k =>
      exact h1.2.2 k z
  · intro z₂
    cases d with
    | zero =>
      let z₁ : Cycle K₁ 0 := ⟨fun i => if i = ⟨0, h1.1⟩ then foldXor z₂.1 else false, trivial⟩
      refine ⟨z₁, h2.2.1 _ ?_⟩
      rw [foldXor_vecAdd]
      have hpres : foldXor (inclChainMap ι 0 z₁.1) = foldXor z₁.1 := by
        unfold inclChainMap
        rw [foldXor_swap]
        congr 1; funext i
        have hi_mem : (simplicesOfDim K₁ 0).get i ∈ K₁.simplices := (List.mem_filter.mp (List.get_mem _ i)).1
        have hi_len : ((simplicesOfDim K₁ 0).get i).length = 1 := eq_of_beq (List.mem_filter.mp (List.get_mem _ i)).2
        have himg : ((simplicesOfDim K₁ 0).get i).map (Fin.cast ι.hn) ∈ simplicesOfDim K₂ 0 :=
          List.mem_filter.mpr ⟨ι.subset _ hi_mem, by rw [List.length_map, hi_len]; rfl⟩
        rcases List.mem_iff_get.mp himg with ⟨j₀, hj₀⟩
        have hj₀' : (simplicesOfDim K₂ 0).get (j₀ : Fin (dimC K₂ 0)) = ((simplicesOfDim K₁ 0).get i).map (Fin.cast ι.hn) := hj₀
        exact Eq.trans
          (foldXor_ite_eq_unique (m := dimC K₂ 0)
            (fun j : Fin (dimC K₂ 0) => if (((simplicesOfDim K₁ 0).get i).map (Fin.cast ι.hn) == (simplicesOfDim K₂ 0).get j) then z₁.1 i else false)
            (j₀ : Fin (dimC K₂ 0))
            (fun j hj => by
              have hne : ((simplicesOfDim K₁ 0).get i).map (Fin.cast ι.hn) ≠ (simplicesOfDim K₂ 0).get j := by
                intro hEq; exact hj (nodup_get_inj (K₂.nodup.filter _) (hj₀.trans hEq).symm)
              exact if_neg (fun h => hne (eq_of_beq h))))
          (if_pos (by rw [hj₀']; exact beq_self_eq_true _))
      rw [hpres, foldXor_ite_eq, Bool.xor_self]
    | succ k =>
      refine ⟨cycleZero K₁ (k + 1), ?_⟩
      rw [cycleZero, inclChainMap_zero, vecAdd_zero_right]
      exact h2.2.2 k z₂

private lemma coneComplex_acyclic (K : FinSimpComplex) : IsF2Acyclic (coneComplex K) := by
  rw [isF2Acyclic_iff]
  let apex : Fin (K.n + 1) := ⟨K.n, Nat.lt_succ_self K.n⟩
  have hapex_mem : [apex] ∈ simplicesOfDim (coneComplex K) 0 := by
    apply List.mem_filter.mpr
    refine ⟨?_, rfl⟩
    have : [apex] ∈ K.simplices.map (fun s => s.map Fin.castSucc) ++ [[apex]] ++
        K.simplices.map (fun s => s.map Fin.castSucc ++ [apex]) := by simp
    exact this
  have hpos : dimC (coneComplex K) 0 > 0 := by
    rcases List.mem_iff_get.mp hapex_mem with ⟨i, _⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hmem_cone : ∀ s ∈ (coneComplex K).simplices,
      (∃ u ∈ K.simplices, s = u.map Fin.castSucc) ∨
      s = [apex] ∨
      (∃ u ∈ K.simplices, s = u.map Fin.castSucc ++ [apex]) := by
    intro s hs
    have hs' : (s : List (Fin (K.n + 1))) ∈ K.simplices.map (fun s => s.map Fin.castSucc) ++
        [[apex]] ++ K.simplices.map (fun s => s.map Fin.castSucc ++ [apex]) := hs
    rcases List.mem_append.mp hs' with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨u, hu, heq⟩; exact Or.inl ⟨u, hu, heq.symm⟩
      · rcases List.mem_cons.mp h2 with heq | hnil
        · exact Or.inr (Or.inl heq)
        · cases hnil
    · rcases List.mem_map.mp h3 with ⟨u, hu, heq⟩; exact Or.inr (Or.inr ⟨u, hu, heq.symm⟩)
  have hapex_not_in_map : ∀ (u : List (Fin K.n)), apex ∉ u.map Fin.castSucc := by
    intro u hm
    rw [List.mem_map] at hm
    rcases hm with ⟨v, _, hv⟩
    have := congrArg Fin.val hv
    exact Nat.ne_of_lt v.isLt this
  refine ⟨hpos, ?_, ?_⟩
  · -- Degree 0: every 0-chain with foldXor = false is a boundary
    intro z hfz
    let w : F2Vec (dimC (coneComplex K) 1) := fun j =>
      let e := (simplicesOfDim (coneComplex K) 1).get j
      if e.contains apex then
        foldXor (fun i : Fin (dimC (coneComplex K) 0) =>
          if (simplicesOfDim (coneComplex K) 0).get i != [apex] &&
             isSublist ((simplicesOfDim (coneComplex K) 0).get i) e
          then z i else false)
      else false
    refine ⟨w, ?_⟩
    funext i
    let v := (simplicesOfDim (coneComplex K) 0).get i
    have hv_mem : v ∈ (coneComplex K).simplices := (List.mem_filter.mp (List.get_mem _ i)).1
    have hv_len : v.length = 1 := eq_of_beq (List.mem_filter.mp (List.get_mem _ i)).2
    rcases hmem_cone v hv_mem with ⟨u, hu_mem, hu_eq⟩ | hv_apex | ⟨u, hu_mem, hu_eq⟩
    · -- v = u.map Fin.castSucc, where u has length 1
      have hu_len : u.length = 1 := (List.length_map Fin.castSucc).symm.trans (by rw [← hu_eq]; exact hv_len)
      let e₀ := u.map Fin.castSucc ++ [apex]
      have he0_mem : e₀ ∈ simplicesOfDim (coneComplex K) 1 := by
        apply List.mem_filter.mpr
        refine ⟨?_, ?_⟩
        · have hmem : e₀ ∈ K.simplices.map (fun s => s.map Fin.castSucc) ++ [[apex]] ++
              K.simplices.map (fun s => s.map Fin.castSucc ++ [apex]) := by
            rw [List.mem_append]; right; exact List.mem_map.mpr ⟨u, hu_mem, rfl⟩
          exact hmem
        · rw [beq_iff_eq]; exact (by simp [hu_len] : (u.map Fin.castSucc ++ [apex]).length = 2)
      rcases List.mem_iff_get.mp he0_mem with ⟨j₀, hj₀⟩
      simp only [matMulVec]
      rw [foldXor_ite_eq_unique (fun j : Fin (dimC (coneComplex K) 1) => bdryMat (coneComplex K) 0 i j && w j) j₀]
      · have hsub_v : isSublist v e₀ = true := by
          have hv_sort := ((coneComplex K).nonempty_sorted v hv_mem).2
          have he0_sort := ((coneComplex K).nonempty_sorted e₀ (List.mem_filter.mp he0_mem).1).2
          apply isSublist_of_subset hv_sort he0_sort
          intro x hx; rw [hu_eq] at hx; exact List.mem_append_left [apex] hx
        have he0_apex : e₀.contains apex = true :=
          contains_iff_mem.mpr (List.mem_append_right _ (List.mem_cons_self ..))
        have hv_ne_apex : v ≠ [apex] := by
          intro hEq; rw [hEq] at hu_eq
          exact hapex_not_in_map u (hu_eq ▸ List.mem_cons_self ..)
        have hj₀' : (simplicesOfDim (coneComplex K) 1).get (j₀ : Fin (dimC (coneComplex K) 1)) = (e₀ : List (Fin (coneComplex K).n)) := hj₀
        dsimp only [bdryMat, w]
        change (isSublist v ((simplicesOfDim (coneComplex K) 1).get (j₀ : Fin (dimC (coneComplex K) 1))) &&
          if ((simplicesOfDim (coneComplex K) 1).get (j₀ : Fin (dimC (coneComplex K) 1))).contains apex = true then
            foldXor (fun i' : Fin (dimC (coneComplex K) 0) =>
              if ((simplicesOfDim (coneComplex K) 0).get i' != [apex] &&
                  isSublist ((simplicesOfDim (coneComplex K) 0).get i') ((simplicesOfDim (coneComplex K) 1).get (j₀ : Fin (dimC (coneComplex K) 1)))) = true
              then z i' else false)
          else false) = z i
        rw [hj₀', hsub_v, Bool.true_and]
        refine (if_pos he0_apex).trans ?_
        rw [foldXor_ite_eq_unique _ i]
        · have hcond : (v != [apex] && isSublist v e₀) = true := by simp [bne_iff_ne.mpr hv_ne_apex, hsub_v]
          exact if_pos hcond
        · intro i' hi'
          let v' := (simplicesOfDim (coneComplex K) 0).get i'
          cases hcond : (v' != [apex] && isSublist v' e₀)
          · rfl
          · rw [Bool.and_eq_true] at hcond
            have hv'_len : v'.length = 1 := eq_of_beq (List.mem_filter.mp (List.get_mem _ i')).2
            cases hv'_eq : v' with
            | nil => simp [hv'_eq] at hv'_len
            | cons x xs =>
              cases xs with
              | cons _ _ => simp [hv'_eq] at hv'_len
              | nil =>
                have hx_e0 : x ∈ e₀ := isSublist_mem hcond.2 x (hv'_eq ▸ List.mem_cons_self ..)
                rcases List.mem_append.mp hx_e0 with hx_u | hx_a
                · cases hu_cases : u with
                  | nil => simp [hu_cases] at hu_len
                  | cons y ys =>
                    cases ys with
                    | cons _ _ => simp [hu_cases] at hu_len
                    | nil =>
                      rw [hu_cases] at hx_u
                      rcases List.mem_cons.mp hx_u with hx_y | hnil
                      · have hv'_eq_v : v' = v := by rw [hv'_eq, hx_y, hu_eq, hu_cases]; rfl
                        exact False.elim (hi' (nodup_get_inj ((coneComplex K).nodup.filter _) hv'_eq_v))
                      · cases hnil
                · rcases List.mem_cons.mp hx_a with hx_ap | hnil
                  · have hv'_eq_a : v' = [apex] := by rw [hv'_eq, hx_ap]; rfl
                    exact False.elim ((bne_iff_ne.mp hcond.1) hv'_eq_a)
                  · cases hnil
      · intro j hj
        let e := (simplicesOfDim (coneComplex K) 1).get j
        cases hbd : bdryMat (coneComplex K) 0 i j
        · rfl
        · cases hap : e.contains apex
          · simp [w, e, hap]
          · have he_mem : e ∈ (coneComplex K).simplices := (List.mem_filter.mp (List.get_mem _ j)).1
            have he_len : e.length = 2 := eq_of_beq (List.mem_filter.mp (List.get_mem _ j)).2
            rcases hmem_cone e he_mem with ⟨u', _, hu'_eq⟩ | he_a | ⟨u', _, hu'_eq⟩
            · have : apex ∈ e := contains_iff_mem.mp hap
              exact False.elim (hapex_not_in_map u' (hu'_eq ▸ this))
            · rw [he_a] at he_len
              have h2 : 1 = 2 := (rfl : ([apex] : List (Fin (K.n + 1))).length = 1).symm.trans he_len
              cases h2
            · have hu'_len : u'.length = 1 := by
                rw [hu'_eq] at he_len
                have hlen_a : (u'.map Fin.castSucc ++ [apex]).length = u'.length + 1 := by simp
                have h2 : u'.length + 1 = 2 := hlen_a.symm.trans he_len
                omega
              cases hu_cases : u with
              | nil => simp [hu_cases] at hu_len
              | cons y ys =>
                cases ys with
                | cons _ _ => simp [hu_cases] at hu_len
                | nil =>
                  cases hu'_cases : u' with
                  | nil => simp [hu'_cases] at hu'_len
                  | cons y' ys' =>
                    cases ys' with
                    | cons _ _ => simp [hu'_cases] at hu'_len
                    | nil =>
                      have hy_in_v : y.castSucc ∈ v := by rw [hu_eq, hu_cases]; exact List.mem_cons_self ..
                      have hy_in_e : y.castSucc ∈ e := isSublist_mem hbd y.castSucc hy_in_v
                      rw [hu'_eq, hu'_cases] at hy_in_e
                      rcases List.mem_cons.mp hy_in_e with hy_eq | hy_rest
                      · have hyy : y = y' := Fin.ext (by simpa using congrArg Fin.val hy_eq)
                        subst hyy
                        have he_eq : e = e₀ := hu'_eq.trans (by rw [hu'_cases, ← hu_cases])
                        exact False.elim (hj (nodup_get_inj ((coneComplex K).nodup.filter _) (he_eq.trans hj₀.symm)))
                      · rcases List.mem_cons.mp hy_rest with hy_ap | hnil
                        · exact False.elim (Nat.ne_of_lt y.isLt (congrArg Fin.val hy_ap))
                        · cases hnil
    · -- v = [apex]: sum over all edges containing apex = foldXor of z over all non-apex vertices = z i
      simp only [matMulVec]
      have hsum_eq : foldXor (fun j : Fin (dimC (coneComplex K) 1) => bdryMat (coneComplex K) 0 i j && w j) =
          foldXor (fun i' : Fin (dimC (coneComplex K) 0) => if i' = i then false else z i') := by
        have h1 : (fun j : Fin (dimC (coneComplex K) 1) => bdryMat (coneComplex K) 0 i j && w j) =
            fun j => foldXor (fun i' : Fin (dimC (coneComplex K) 0) =>
              if (simplicesOfDim (coneComplex K) 1).get j |>.contains apex then
                if (simplicesOfDim (coneComplex K) 0).get i' != [apex] &&
                   isSublist ((simplicesOfDim (coneComplex K) 0).get i') ((simplicesOfDim (coneComplex K) 1).get j)
                then z i' else false
              else false) := by
          funext j
          cases hap : ((simplicesOfDim (coneComplex K) 1).get j).contains apex
          · simp [w, hap, foldXor_false]
          · have hsub_a : bdryMat (coneComplex K) 0 i j = true := by
              simp only [bdryMat]
              have hv_ap : (simplicesOfDim (coneComplex K) 0).get i = [apex] := hv_apex
              rw [hv_ap]
              have he_sort := ((coneComplex K).nonempty_sorted _ (List.mem_filter.mp (List.get_mem _ j)).1).2
              apply isSublist_of_subset (by trivial : IsStrictlySorted [apex]) he_sort
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hnil
              · exact contains_iff_mem.mp hap
              · cases hnil
            rw [hsub_a, Bool.true_and]
            dsimp only [w]
            rw [if_pos hap]
            congr 1
        rw [h1]
        refine (foldXor_swap _).trans (congrArg foldXor (funext fun i' => ?_))
        by_cases hi' : i' = i
        · subst hi'
          have h0 : (fun j : Fin (dimC (coneComplex K) 1) =>
              if ((simplicesOfDim (coneComplex K) 1).get j).contains apex = true then
                if ((simplicesOfDim (coneComplex K) 0).get i' != [apex] &&
                    isSublist ((simplicesOfDim (coneComplex K) 0).get i') ((simplicesOfDim (coneComplex K) 1).get j)) = true
                then z i' else false
              else false) = fun _ => false := by
            funext j
            have hv_ap : (simplicesOfDim (coneComplex K) 0).get i' = [apex] := hv_apex
            rw [hv_ap]
            split
            · exact if_neg (fun h => (bne_iff_ne.mp ((Bool.and_eq_true _ _).mp h).1) rfl)
            · rfl
          rw [if_pos rfl, h0, foldXor_false]
        · rw [if_neg hi']
          let v' := (simplicesOfDim (coneComplex K) 0).get i'
          have hv'_mem : v' ∈ (coneComplex K).simplices := (List.mem_filter.mp (List.get_mem _ i')).1
          have hv'_len : v'.length = 1 := eq_of_beq (List.mem_filter.mp (List.get_mem _ i')).2
          have hv'_ne_a : v' ≠ [apex] := fun h =>
            hi' (nodup_get_inj ((coneComplex K).nodup.filter _) (h.trans hv_apex.symm))
          rcases hmem_cone v' hv'_mem with ⟨u', hu'_mem, hu'_eq⟩ | hv'_a | ⟨u', hu'_mem, hu'_eq⟩
          · have hu'_len : u'.length = 1 := (List.length_map Fin.castSucc).symm.trans (by rw [← hu'_eq]; exact hv'_len)
            let e₀ := u'.map Fin.castSucc ++ [apex]
            have he0_mem : e₀ ∈ simplicesOfDim (coneComplex K) 1 := by
              apply List.mem_filter.mpr
              refine ⟨?_, ?_⟩
              · have hmem : e₀ ∈ K.simplices.map (fun s => s.map Fin.castSucc) ++ [[apex]] ++
                    K.simplices.map (fun s => s.map Fin.castSucc ++ [apex]) := by
                  rw [List.mem_append]; right; exact List.mem_map.mpr ⟨u', hu'_mem, rfl⟩
                exact hmem
              · rw [beq_iff_eq]; exact (by simp [hu'_len] : (u'.map Fin.castSucc ++ [apex]).length = 2)
            rcases List.mem_iff_get.mp he0_mem with ⟨j₀, hj₀⟩
            refine (foldXor_ite_eq_unique _ (j₀ : Fin (dimC (coneComplex K) 1)) ?_).trans ?_
            · intro j hj
              let e := (simplicesOfDim (coneComplex K) 1).get j
              cases hap : e.contains apex
              · rfl
              · simp only [↓reduceIte]
                cases hsub : isSublist v' e
                · simp
                · have he_mem : e ∈ (coneComplex K).simplices := (List.mem_filter.mp (List.get_mem _ j)).1
                  have he_len : e.length = 2 := eq_of_beq (List.mem_filter.mp (List.get_mem _ j)).2
                  rcases hmem_cone e he_mem with ⟨u'', _, hu''_eq⟩ | he_a | ⟨u'', _, hu''_eq⟩
                  · exact False.elim (hapex_not_in_map u'' (hu''_eq ▸ contains_iff_mem.mp hap))
                  · rw [he_a] at he_len
                    have h2 : 1 = 2 := (rfl : ([apex] : List (Fin (K.n + 1))).length = 1).symm.trans he_len
                    cases h2
                  · have hu''_len : u''.length = 1 := by
                      rw [hu''_eq] at he_len
                      have hlen_a : (u''.map Fin.castSucc ++ [apex]).length = u''.length + 1 := by simp
                      have h2 : u''.length + 1 = 2 := hlen_a.symm.trans he_len
                      omega
                    cases hu'_c : u' with
                    | nil => simp [hu'_c] at hu'_len
                    | cons y ys =>
                      cases ys with
                      | cons _ _ => simp [hu'_c] at hu'_len
                      | nil =>
                        cases hu''_c : u'' with
                        | nil => simp [hu''_c] at hu''_len
                        | cons y'' ys'' =>
                          cases ys'' with
                          | cons _ _ => simp [hu''_c] at hu''_len
                          | nil =>
                            have hy_in : y.castSucc ∈ e :=
                              isSublist_mem hsub y.castSucc (by rw [hu'_eq, hu'_c]; exact List.mem_cons_self ..)
                            rw [hu''_eq, hu''_c] at hy_in
                            rcases List.mem_cons.mp hy_in with hy_eq | hy_rest
                            · have hyy : y = y'' := Fin.ext (by simpa using congrArg Fin.val hy_eq)
                              subst hyy
                              have he_eq : e = e₀ := hu''_eq.trans (by rw [hu''_c, ← hu'_c])
                              exact False.elim (hj (nodup_get_inj ((coneComplex K).nodup.filter _) (he_eq.trans hj₀.symm)))
                            · rcases List.mem_cons.mp hy_rest with hy_ap | hnil
                              · exact False.elim (Nat.ne_of_lt y.isLt (congrArg Fin.val hy_ap))
                              · cases hnil
            · have he0_ap : e₀.contains apex = true :=
                contains_iff_mem.mpr (List.mem_append_right _ (List.mem_cons_self ..))
              have hsub_v' : isSublist v' e₀ = true := by
                have hv'_sort := ((coneComplex K).nonempty_sorted v' hv'_mem).2
                have he0_sort := ((coneComplex K).nonempty_sorted e₀ (List.mem_filter.mp he0_mem).1).2
                apply isSublist_of_subset hv'_sort he0_sort
                intro x hx; rw [hu'_eq] at hx; exact List.mem_append_left [apex] hx
              have hj₀' : (simplicesOfDim (coneComplex K) 1).get (j₀ : Fin (dimC (coneComplex K) 1)) = (e₀ : List (Fin (coneComplex K).n)) := hj₀
              rw [hj₀']
              refine (if_pos he0_ap).trans ?_
              have hcond : (v' != [apex] && isSublist v' e₀) = true := by simp [bne_iff_ne.mpr hv'_ne_a, hsub_v']
              exact if_pos hcond
          · exact False.elim (hv'_ne_a hv'_a)
          · have hune : u' ≠ [] := (K.nonempty_sorted u' hu'_mem).1
            cases u' with
            | nil => exact False.elim (hune rfl)
            | cons a as =>
              rw [hu'_eq] at hv'_len
              have hlen : (List.map Fin.castSucc (a :: as) ++ [apex]).length = as.length + 2 := by simp
              have h2 : as.length + 2 = 1 := hlen.symm.trans hv'_len
              omega
      rw [hsum_eq]
      have hdecomp : foldXor z = xor (z i) (foldXor (fun i' => if i' = i then false else z i')) := by
        have h : z = fun i' => xor (if i' = i then z i else false) (if i' = i then false else z i') := by
          funext i'; by_cases hi' : i' = i <;> simp [hi']
        calc foldXor z
            = foldXor (fun i' => xor (if i' = i then z i else false) (if i' = i then false else z i')) := congrArg foldXor h
          _ = xor (z i) (foldXor (fun i' => if i' = i then false else z i')) := by rw [foldXor_xor, foldXor_ite_eq]
      rw [hfz] at hdecomp
      cases hzi : z i <;> cases hrest : foldXor (fun i' => if i' = i then false else z i') <;>
        (rw [hzi, hrest] at hdecomp; try cases hdecomp; try rfl)
    · -- v = u.map Fin.castSucc ++ [apex], impossible since v.length = 1 and u ≠ []
      have hune : u ≠ [] := (K.nonempty_sorted u hu_mem).1
      cases u with
      | nil => exact False.elim (hune rfl)
      | cons a as =>
        rw [hu_eq] at hv_len
        have hlen : (List.map Fin.castSucc (a :: as) ++ [apex]).length = as.length + 2 := by simp
        have h2 : as.length + 2 = 1 := hlen.symm.trans hv_len
        omega
  · -- Degree k + 1 ≥ 1: cone homotopy
    intro k z
    let w : F2Vec (dimC (coneComplex K) (k + 2)) := fun j =>
      let σ := (simplicesOfDim (coneComplex K) (k + 2)).get j
      if σ.contains apex then
        foldXor (fun i : Fin (dimC (coneComplex K) (k + 1)) =>
          if List.append ((simplicesOfDim (coneComplex K) (k + 1)).get i) [apex] == σ then z.1 i else false)
      else false
    refine ⟨w, ?_⟩
    -- Let z' = z + ∂_{k+2} w. First show z' vanishes on all simplices not containing apex.
    have hz'_no_apex : ∀ i : Fin (dimC (coneComplex K) (k + 1)),
        ((simplicesOfDim (coneComplex K) (k + 1)).get i).contains apex = false →
        matMulVec (bdryMat (coneComplex K) (k + 1)) w i = z.1 i := by
      intro i hno
      let τ := (simplicesOfDim (coneComplex K) (k + 1)).get i
      have hτ_mem : τ ∈ (coneComplex K).simplices := (List.mem_filter.mp (List.get_mem _ i)).1
      have hτ_len : τ.length = k + 2 := eq_of_beq (List.mem_filter.mp (List.get_mem _ i)).2
      rcases hmem_cone τ hτ_mem with ⟨u, hu_mem, hu_eq⟩ | hτ_a | ⟨u, _, hu_eq⟩
      · let σ₀ : List (Fin (K.n + 1)) := u.map Fin.castSucc ++ [apex]
        have hσ0_mem : σ₀ ∈ simplicesOfDim (coneComplex K) (k + 2) := by
          apply List.mem_filter.mpr
          refine ⟨?_, ?_⟩
          · have hmem : σ₀ ∈ K.simplices.map (fun s => s.map Fin.castSucc) ++ [[apex]] ++
                K.simplices.map (fun s => s.map Fin.castSucc ++ [apex]) := by
              rw [List.mem_append]; right; exact List.mem_map.mpr ⟨u, hu_mem, rfl⟩
            exact hmem
          · rw [beq_iff_eq]
            have hlen_u : (u.map Fin.castSucc).length = k + 2 := by rw [← hu_eq]; exact hτ_len
            have hlen_a : (u.map Fin.castSucc ++ [apex]).length = (u.map Fin.castSucc).length + 1 := List.length_append ..
            exact hlen_a.trans (by rw [hlen_u])
        rcases List.mem_iff_get.mp hσ0_mem with ⟨j₀, hj₀⟩
        simp only [matMulVec]
        rw [foldXor_ite_eq_unique (fun j : Fin (dimC (coneComplex K) (k + 2)) => bdryMat (coneComplex K) (k + 1) i j && w j) j₀]
        · have hsub0 : isSublist τ σ₀ = true := by
            have hτ_sort := ((coneComplex K).nonempty_sorted τ hτ_mem).2
            have hσ0_sort := ((coneComplex K).nonempty_sorted σ₀ (List.mem_filter.mp hσ0_mem).1).2
            apply isSublist_of_subset hτ_sort hσ0_sort
            intro x hx; rw [hu_eq] at hx; exact List.mem_append_left [apex] hx
          have hσ0_ap : σ₀.contains apex = true :=
            contains_iff_mem.mpr (List.mem_append_right _ (List.mem_cons_self ..))
          have hj₀' : (simplicesOfDim (coneComplex K) (k + 2)).get (j₀ : Fin (dimC (coneComplex K) (k + 2))) = (σ₀ : List (Fin (coneComplex K).n)) := hj₀
          dsimp only [bdryMat, w]
          change (isSublist τ ((simplicesOfDim (coneComplex K) (k + 2)).get (j₀ : Fin (dimC (coneComplex K) (k + 2)))) &&
            if ((simplicesOfDim (coneComplex K) (k + 2)).get (j₀ : Fin (dimC (coneComplex K) (k + 2)))).contains apex = true then
              foldXor (fun i' : Fin (dimC (coneComplex K) (k + 1)) =>
                if ((simplicesOfDim (coneComplex K) (k + 1)).get i').append [apex] ==
                  (simplicesOfDim (coneComplex K) (k + 2)).get (j₀ : Fin (dimC (coneComplex K) (k + 2))) then z.1 i' else false)
            else false) = z.1 i
          rw [hj₀', hsub0, Bool.true_and]
          refine (if_pos hσ0_ap).trans ?_
          rw [foldXor_ite_eq_unique _ i]
          · have hbeq : (τ.append [apex] == σ₀) = true := by rw [hu_eq]; exact beq_self_eq_true σ₀
            exact if_pos hbeq
          · intro i' hi'
            have hne : ((simplicesOfDim (coneComplex K) (k + 1)).get i').append [apex] ≠ σ₀ := by
              intro hEq
              have hi'_len : ((simplicesOfDim (coneComplex K) (k + 1)).get i').length = k + 2 :=
                eq_of_beq (List.mem_filter.mp (List.get_mem _ i')).2
              have h1 : (simplicesOfDim (coneComplex K) (k + 1)).get i' = τ := by
                rw [hu_eq]
                exact List.append_inj_left hEq (by rw [hi'_len, ← hu_eq, hτ_len])
              exact hi' (nodup_get_inj ((coneComplex K).nodup.filter _) h1)
            cases hbeq : (((simplicesOfDim (coneComplex K) (k + 1)).get i').append [apex] == σ₀)
            · rfl
            · exact False.elim (hne (eq_of_beq hbeq))
        · intro j hj
          let σ := (simplicesOfDim (coneComplex K) (k + 2)).get j
          cases hbd : bdryMat (coneComplex K) (k + 1) i j
          · rfl
          · cases hap : σ.contains apex
            · simp [w, σ, hap]
            · have hσ_mem : σ ∈ (coneComplex K).simplices := (List.mem_filter.mp (List.get_mem _ j)).1
              have hσ_len : σ.length = k + 3 := eq_of_beq (List.mem_filter.mp (List.get_mem _ j)).2
              have hσ_sort := ((coneComplex K).nonempty_sorted σ hσ_mem).2
              have hσ0_sort := ((coneComplex K).nonempty_sorted σ₀ (List.mem_filter.mp hσ0_mem).1).2
              have hσ_eq : σ₀ = σ := by
                apply isSublist_eq_of_length_eq _ (by
                  have hlen_a : (u.map Fin.castSucc ++ [apex]).length = (u.map Fin.castSucc).length + 1 := List.length_append ..
                  have hlen_u : (u.map Fin.castSucc).length = k + 2 := by rw [← hu_eq]; exact hτ_len
                  exact (hlen_a.trans (by rw [hlen_u])).trans hσ_len.symm)
                apply isSublist_of_subset hσ0_sort hσ_sort
                intro x hx
                rcases List.mem_append.mp hx with hx_u | hx_a
                · have hxt : x ∈ τ := by rw [hu_eq]; exact hx_u
                  exact isSublist_mem hbd x hxt
                · rcases List.mem_cons.mp hx_a with rfl | hnil
                  · exact contains_iff_mem.mp hap
                  · cases hnil
              exact False.elim (hj (nodup_get_inj ((coneComplex K).nodup.filter _) (hσ_eq.symm.trans hj₀.symm)))
      · rw [hτ_a] at hτ_len
        have h2 : 1 = k + 2 := (rfl : ([apex] : List (Fin (K.n + 1))).length = 1).symm.trans hτ_len
        omega
      · have : apex ∈ τ := hu_eq ▸ List.mem_append_right _ (List.mem_cons_self ..)
        have htrue : τ.contains apex = true := contains_iff_mem.mpr this
        rw [hno] at htrue; cases htrue
    -- Now show matMulVec (bdryMat (k+1)) w = z.1 on simplices WITH apex too!
    funext i
    by_cases hno : ((simplicesOfDim (coneComplex K) (k + 1)).get i).contains apex = false
    · exact hz'_no_apex i hno
    · have hap : ((simplicesOfDim (coneComplex K) (k + 1)).get i).contains apex = true := by
        cases h : ((simplicesOfDim (coneComplex K) (k + 1)).get i).contains apex
        · exact False.elim (hno h)
        · rfl
      let σ := (simplicesOfDim (coneComplex K) (k + 1)).get i
      have hσ_mem : σ ∈ (coneComplex K).simplices := (List.mem_filter.mp (List.get_mem _ i)).1
      have hσ_len : σ.length = k + 2 := eq_of_beq (List.mem_filter.mp (List.get_mem _ i)).2
      rcases hmem_cone σ hσ_mem with ⟨u, _, hu_eq⟩ | hσ_a | ⟨u, hu_mem, hu_eq⟩
      · exact False.elim (hapex_not_in_map u (hu_eq ▸ contains_iff_mem.mp hap))
      · rw [hσ_a] at hσ_len
        have h2 : 1 = k + 2 := (rfl : ([apex] : List (Fin (K.n + 1))).length = 1).symm.trans hσ_len
        omega
      · let τ : List (Fin (coneComplex K).n) := u.map Fin.castSucc
        have hτ_mem : τ ∈ simplicesOfDim (coneComplex K) k := by
          rw [simplicesOfDim, List.mem_filter]
          refine ⟨?_, ?_⟩
          · have hmem : u.map Fin.castSucc ∈ K.simplices.map (fun s => s.map Fin.castSucc) ++ [[apex]] ++
                K.simplices.map (fun s => s.map Fin.castSucc ++ [apex]) := by
              rw [List.mem_append, List.mem_append]; left; left; exact List.mem_map.mpr ⟨u, hu_mem, rfl⟩
            exact hmem
          · have hlen_u : (u.map Fin.castSucc).length = k + 1 := by
              rw [hu_eq] at hσ_len
              have hlen_a : (u.map Fin.castSucc ++ [apex]).length = (u.map Fin.castSucc).length + 1 := List.length_append ..
              have h2 : (u.map Fin.castSucc).length + 1 = k + 2 := hlen_a.symm.trans hσ_len
              omega
            rw [beq_iff_eq]; exact hlen_u
        rcases List.mem_iff_get.mp hτ_mem with ⟨r, hr⟩
        -- Evaluate ∂_{k+1} (z + ∂_{k+2} w) = 0 at r!
        let z' : F2Vec (dimC (coneComplex K) (k + 1)) := vecAdd z.1 (matMulVec (bdryMat (coneComplex K) (k + 1)) w)
        have hz'_cyc : matMulVec (bdryMat (coneComplex K) k) z' = vecZero (dimC (coneComplex K) k) := by
          rw [matMulVec_add, z.2, bdry_bdry_zero, vecAdd_self]
        have hr0 := congrFun hz'_cyc r
        simp only [matMulVec, vecZero] at hr0
        rw [foldXor_ite_eq_unique _ i] at hr0
        · have hsub_τσ : isSublist τ σ = true := by
            have hτ_sort := ((coneComplex K).nonempty_sorted τ (List.mem_filter.mp hτ_mem).1).2
            have hσ_sort := ((coneComplex K).nonempty_sorted σ hσ_mem).2
            apply isSublist_of_subset hτ_sort hσ_sort
            intro x hx; rw [hu_eq]; exact List.mem_append_left [apex] hx
          simp only [bdryMat] at hr0
          rw [hr] at hr0
          change (isSublist τ σ && z' i) = false at hr0
          rw [hsub_τσ, Bool.true_and] at hr0
          simp only [z', vecAdd] at hr0
          cases ha : z.1 i <;> cases hb : matMulVec (bdryMat (coneComplex K) (k + 1)) w i <;>
            simp [ha, hb] at hr0 ⊢
        · intro i' hi'
          let σ' := (simplicesOfDim (coneComplex K) (k + 1)).get i'
          cases hap' : σ'.contains apex
          · have hz'0 : z' i' = false := by
              simp only [z', vecAdd, hz'_no_apex i' hap', Bool.xor_self]
            rw [hz'0, Bool.and_false]
          · cases hbd : bdryMat (coneComplex K) k r i'
            · rfl
            · have hσ'_mem : σ' ∈ (coneComplex K).simplices := (List.mem_filter.mp (List.get_mem _ i')).1
              have hσ'_len : σ'.length = k + 2 := eq_of_beq (List.mem_filter.mp (List.get_mem _ i')).2
              have hσ'_sort := ((coneComplex K).nonempty_sorted σ' hσ'_mem).2
              have hσ_sort := ((coneComplex K).nonempty_sorted σ hσ_mem).2
              have hσ'_eq : σ = σ' := by
                apply isSublist_eq_of_length_eq _ (by omega)
                apply isSublist_of_subset hσ_sort hσ'_sort
                intro x hx
                rw [hu_eq] at hx
                rcases List.mem_append.mp hx with hx_u | hx_a
                · have hbd' : isSublist τ σ' = true := by
                    simp only [bdryMat] at hbd; rw [hr] at hbd; exact hbd
                  exact isSublist_mem hbd' x hx_u
                · rcases List.mem_cons.mp hx_a with rfl | hnil
                  · exact contains_iff_mem.mp hap'
                  · cases hnil
              exact False.elim (hi' (nodup_get_inj ((coneComplex K).nodup.filter _) hσ'_eq.symm))

private lemma preimage_coneProj_0_equiv (K : FinSimpComplex) (d : Nat) :
    Nonempty (F2HomologyEquiv (preimageSubcomplex (coneComplex K) delta1 (coneProj K) [⟨0, by decide⟩]) K d) := by
  let apex : Fin (K.n + 1) := ⟨K.n, Nat.lt_succ_self K.n⟩
  let P0 := preimageSubcomplex (coneComplex K) delta1 (coneProj K) [⟨0, by decide⟩]
  have hP0_simps : P0.simplices = K.simplices.map (fun s => s.map Fin.castSucc) := by
    change ((K.simplices.map (fun (s : List (Fin K.n)) => s.map Fin.castSucc) ++ [[apex]]) ++
        K.simplices.map (fun (s : List (Fin K.n)) => s.map Fin.castSucc ++ [apex])).filter
        (fun τ => τ.all (fun v => ([⟨0, by decide⟩] : List (Fin 2)).contains ((coneProj K).toFun v))) =
      K.simplices.map (fun s => s.map Fin.castSucc)
    rw [List.filter_append, List.filter_append]
    have h1 : (K.simplices.map (fun s => s.map Fin.castSucc)).filter
        (fun τ => τ.all (fun v => ([⟨0, by decide⟩] : List (Fin 2)).contains ((coneProj K).toFun v))) =
        K.simplices.map (fun s => s.map Fin.castSucc) := by
      apply List.filter_eq_self.mpr
      intro s hs
      rw [List.mem_map] at hs
      rcases hs with ⟨u, _, rfl⟩
      rw [List.all_eq_true]
      intro v hv
      rw [List.mem_map] at hv
      rcases hv with ⟨w, _, rfl⟩
      simp [coneProj, w.isLt]; decide
    have h2 : ([[apex]] : List (List (Fin (K.n + 1)))).filter
        (fun τ => τ.all (fun v => ([⟨0, by decide⟩] : List (Fin 2)).contains ((coneProj K).toFun v))) = [] := by
      simp [coneProj, apex]; decide
    have h3 : (K.simplices.map (fun s => s.map Fin.castSucc ++ [apex])).filter
        (fun τ => τ.all (fun v => ([⟨0, by decide⟩] : List (Fin 2)).contains ((coneProj K).toFun v))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s hs
      rw [List.mem_map] at hs
      rcases hs with ⟨u, _, rfl⟩
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, coneProj, apex,
        Nat.lt_irrefl, ↓reduceIte, Bool.and_eq_true]
      intro h; exact absurd h.2 (by decide)
    rw [h1, h2, h3, List.append_nil, List.append_nil]
  have hsimps_dim : ∀ m : Nat, simplicesOfDim P0 m = (simplicesOfDim K m).map (fun s => s.map Fin.castSucc) := by
    intro m
    rw [simplicesOfDim, hP0_simps, simplicesOfDim]
    change (K.simplices.map (fun s => s.map Fin.castSucc)).filter (fun s => s.length == m + 1) = _
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro s _; simp
  have hdim : ∀ m : Nat, dimC P0 m = dimC K m := fun m => by
    rw [dimC, hsimps_dim]; exact List.length_map _
  have hget_map : ∀ {α β : Type} (f : α → β) (l₁ : List β) (l₂ : List α)
      (hl : l₁ = l₂.map f) (i : Fin l₁.length),
      l₁.get i = f (l₂.get (Fin.cast (by rw [hl, List.length_map]) i)) := by
    intro α β f l₁ l₂ hl i; subst hl; simp
  have hcast_bdry : ∀ (m : Nat) (v : F2Vec (dimC K (m + 1))),
      matMulVec (bdryMat P0 m) (fun j => v (Fin.cast (hdim (m + 1)) j)) =
        fun i => matMulVec (bdryMat K m) v (Fin.cast (hdim m) i) := by
    intro m v
    funext i
    simp only [matMulVec]
    have hsub_eq : ∀ (a : Fin (dimC P0 m)) (b : Fin (dimC P0 (m + 1))),
        bdryMat P0 m a b = bdryMat K m (Fin.cast (hdim m) a) (Fin.cast (hdim (m + 1)) b) := by
      intro a b
      simp only [bdryMat]
      have ha : (simplicesOfDim P0 m).get a = ((simplicesOfDim K m).get (Fin.cast (hdim m) a)).map Fin.castSucc :=
        hget_map (fun s => s.map Fin.castSucc) (simplicesOfDim P0 m) (simplicesOfDim K m) (hsimps_dim m) a
      have hb : (simplicesOfDim P0 (m + 1)).get b = ((simplicesOfDim K (m + 1)).get (Fin.cast (hdim (m + 1)) b)).map Fin.castSucc :=
        hget_map (fun s => s.map Fin.castSucc) (simplicesOfDim P0 (m + 1)) (simplicesOfDim K (m + 1)) (hsimps_dim (m + 1)) b
      rw [ha, hb]
      have hmap_sub : ∀ (s t : List (Fin K.n)), isSublist (s.map Fin.castSucc) (t.map Fin.castSucc) = isSublist s t := by
        intro s t
        induction t generalizing s with
        | nil => cases s <;> rfl
        | cons x xs ih =>
          cases s with
          | nil => rfl
          | cons y ys =>
            simp only [List.map_cons, isSublist]
            have hbeq : (y.castSucc == x.castSucc) = (y == x) := by
              by_cases h : y = x
              · subst h; simp
              · have h' : y.castSucc ≠ x.castSucc := fun heq => h (Fin.ext (by simpa using congrArg Fin.val heq))
                simp [beq_false_of_ne h, beq_false_of_ne h']
            rw [hbeq]
            cases (y == x)
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih (y :: ys)
            · simp only [↓reduceIte]; exact ih ys
      exact hmap_sub _ _
    have hfold_cast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (f : Fin n₂ → Bool),
        foldXor (fun j : Fin n₁ => f (Fin.cast hn j)) = foldXor f := by
      intro n₁ n₂ hn f; subst hn; rfl
    have hfun : (fun b : Fin (dimC P0 (m + 1)) => bdryMat P0 m i b && v (Fin.cast (hdim (m + 1)) b)) =
        fun b => bdryMat K m (Fin.cast (hdim m) i) (Fin.cast (hdim (m + 1)) b) && v (Fin.cast (hdim (m + 1)) b) := by
      funext b; rw [hsub_eq]
    rw [hfun]
    exact hfold_cast (hdim (m + 1)) (fun j => bdryMat K m (Fin.cast (hdim m) i) j && v j)
  -- Build F2HomologyEquiv from the chain isomorphism!
  let fwdC : F2Vec (dimC P0 d) → F2Vec (dimC K d) := fun v i => v (Fin.cast (hdim d).symm i)
  let bwdC : F2Vec (dimC K d) → F2Vec (dimC P0 d) := fun v i => v (Fin.cast (hdim d) i)
  have hfb : ∀ v, fwdC (bwdC v) = v := fun v => by funext i; simp [fwdC, bwdC]
  have hbf : ∀ v, bwdC (fwdC v) = v := fun v => by funext i; simp [fwdC, bwdC]
  have hfwd_cyc : ∀ z : Cycle P0 d, IsCycle K d (fwdC z.1) := by
    intro z
    cases d with
    | zero => trivial
    | succ k =>
      funext i
      have h1 := congrFun (hcast_bdry k (fwdC z.1)) (Fin.cast (hdim k).symm i)
      have h2 : (fun j => fwdC z.1 (Fin.cast (hdim (k + 1)) j)) = z.1 := hbf z.1
      rw [h2, z.2] at h1
      simpa [vecZero] using h1.symm
  have hbwd_cyc : ∀ z : Cycle K d, IsCycle P0 d (bwdC z.1) := by
    intro z
    cases d with
    | zero => trivial
    | succ k =>
      change matMulVec (bdryMat P0 k) (bwdC z.1) = vecZero (dimC P0 k)
      rw [hcast_bdry k z.1, z.2]; rfl
  let toFun : Homology P0 d → Homology K d :=
    Quot.lift (fun z => Quot.mk (Homologous K d) ⟨fwdC z.1, hfwd_cyc z⟩) (by
      intro z₁ z₂ ⟨w, hw⟩
      apply Quot.sound
      refine ⟨fun j => w (Fin.cast (hdim (d + 1)).symm j), ?_⟩
      funext i
      have h1 := congrFun (hcast_bdry d (fun j => w (Fin.cast (hdim (d + 1)).symm j))) (Fin.cast (hdim d).symm i)
      have h2 : (fun j => w (Fin.cast (hdim (d + 1)).symm (Fin.cast (hdim (d + 1)) j))) = w := by funext j; simp
      rw [h2, hw] at h1
      simpa [fwdC, vecAdd] using h1.symm)
  let invFun : Homology K d → Homology P0 d :=
    Quot.lift (fun z => Quot.mk (Homologous P0 d) ⟨bwdC z.1, hbwd_cyc z⟩) (by
      intro z₁ z₂ ⟨w, hw⟩
      apply Quot.sound
      refine ⟨fun j => w (Fin.cast (hdim (d + 1)) j), ?_⟩
      rw [hcast_bdry d w, hw]; rfl)
  refine ⟨⟨toFun, invFun, ?_, ?_, ?_, ?_⟩⟩
  · rfl
  · intro x y
    refine @Quot.ind _ _ (fun x => toFun (homAdd P0 d x y) = homAdd K d (toFun x) (toFun y)) (fun a => ?_) x
    refine @Quot.ind _ _ (fun y => toFun (homAdd P0 d (Quot.mk _ a) y) = homAdd K d (toFun (Quot.mk _ a)) (toFun y)) (fun b => ?_) y
    rfl
  · intro x
    refine @Quot.ind _ _ (fun x => invFun (toFun x) = x) (fun a => ?_) x
    apply congrArg (Quot.mk (Homologous P0 d))
    cases a; exact Subtype.ext (hbf _)
  · intro y
    refine @Quot.ind _ _ (fun y => toFun (invFun y) = y) (fun b => ?_) y
    apply congrArg (Quot.mk (Homologous K d))
    cases b; exact Subtype.ext (hfb _)

private lemma preimage_coneProj_1_acyclic (K : FinSimpComplex) :
    IsF2Acyclic (preimageSubcomplex (coneComplex K) delta1 (coneProj K) [⟨1, by decide⟩]) := by
  let apex : Fin (K.n + 1) := ⟨K.n, Nat.lt_succ_self K.n⟩
  let P1 := preimageSubcomplex (coneComplex K) delta1 (coneProj K) [⟨1, by decide⟩]
  have hP1_simps : P1.simplices = [[apex]] := by
    change ((K.simplices.map (fun (s : List (Fin K.n)) => s.map Fin.castSucc) ++ [[apex]]) ++
        K.simplices.map (fun (s : List (Fin K.n)) => s.map Fin.castSucc ++ [apex])).filter
        (fun τ => τ.all (fun v => ([⟨1, by decide⟩] : List (Fin 2)).contains ((coneProj K).toFun v))) =
      [[apex]]
    rw [List.filter_append, List.filter_append]
    have h1 : (K.simplices.map (fun s => s.map Fin.castSucc)).filter
        (fun τ => τ.all (fun v => ([⟨1, by decide⟩] : List (Fin 2)).contains ((coneProj K).toFun v))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s hs
      rw [List.mem_map] at hs
      rcases hs with ⟨u, hu, rfl⟩
      cases hu_c : u with
      | nil => exact False.elim ((K.nonempty_sorted u hu).1 hu_c)
      | cons v vs =>
        simp only [List.map_cons, List.all_cons, coneProj, Bool.and_eq_true]
        intro h
        have h1 : ([⟨1, by decide⟩] : List (Fin 2)).contains (if v.val < K.n then ⟨0, by decide⟩ else ⟨1, by decide⟩) = true := h.1
        rw [if_pos v.isLt] at h1
        exact absurd h1 (by decide)
    have h2 : ([[apex]] : List (List (Fin (K.n + 1)))).filter
        (fun τ => τ.all (fun v => ([⟨1, by decide⟩] : List (Fin 2)).contains ((coneProj K).toFun v))) =
        [[apex]] := by
      simp [coneProj, apex]; decide
    have h3 : (K.simplices.map (fun s => s.map Fin.castSucc ++ [apex])).filter
        (fun τ => τ.all (fun v => ([⟨1, by decide⟩] : List (Fin 2)).contains ((coneProj K).toFun v))) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s hs
      rw [List.mem_map] at hs
      rcases hs with ⟨u, hu, rfl⟩
      cases hu_c : u with
      | nil => exact False.elim ((K.nonempty_sorted u hu).1 hu_c)
      | cons v vs =>
        simp only [List.map_cons, List.cons_append, List.all_cons, coneProj, Bool.and_eq_true]
        intro h
        have h1 : ([⟨1, by decide⟩] : List (Fin 2)).contains (if v.val < K.n then ⟨0, by decide⟩ else ⟨1, by decide⟩) = true := h.1
        rw [if_pos v.isLt] at h1
        exact absurd h1 (by decide)
    rw [h1, h2, h3, List.nil_append, List.append_nil]
  change IsF2Acyclic P1
  rw [isF2Acyclic_iff]
  have hdim0 : dimC P1 0 = 1 := by simp only [dimC, simplicesOfDim, hP1_simps]; rfl
  refine ⟨by omega, ?_, ?_⟩
  · intro z hfz
    refine ⟨vecZero (dimC P1 1), ?_⟩
    rw [matMulVec_zero]
    funext i
    have h1 : foldXor z = z ⟨0, by omega⟩ := by
      have : ∀ (m : Nat) (hm : m = 1) (f : Fin m → Bool), foldXor f = f ⟨0, by omega⟩ := by
        intro m hm f; subst hm; simp [foldXor]
      exact this (dimC P1 0) hdim0 z
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hi, ← h1, hfz]; rfl
  · intro k z
    refine ⟨vecZero (dimC P1 (k + 2)), ?_⟩
    rw [matMulVec_zero]
    funext i
    have hdimk : dimC P1 (k + 1) = 0 := by
      rw [dimC, simplicesOfDim, hP1_simps]
      have hfilt : ([[apex]] : List (List (Fin (K.n + 1)))).filter (fun s => s.length == k + 1 + 1) = [] := by
        simp [beq_false_of_ne (by omega : 1 ≠ k + 1 + 1)]
      exact congrArg List.length hfilt
    exact Fin.elim0 (hdimk ▸ i)

private lemma preimage_coneProj_01_eq (K : FinSimpComplex) :
    preimageSubcomplex (coneComplex K) delta1 (coneProj K) [⟨0, by decide⟩, ⟨1, by decide⟩] = coneComplex K := by
  have hsimps : (preimageSubcomplex (coneComplex K) delta1 (coneProj K) [⟨0, by decide⟩, ⟨1, by decide⟩]).simplices =
      (coneComplex K).simplices := by
    apply List.filter_eq_self.mpr
    intro s _
    rw [List.all_eq_true]
    intro v _
    cases hv : (coneProj K).toFun v with
    | mk val hlt =>
      match val, hlt with
      | 0, _ => rfl
      | 1, _ => rfl
  have hmk : ∀ {n : Nat} {s₁ s₂ : List (List (Fin n))} {a₁ a₂ b₁ b₂ c₁ c₂},
      s₁ = s₂ → FinSimpComplex.mk n s₁ a₁ b₁ c₁ = FinSimpComplex.mk n s₂ a₂ b₂ c₂ := by
    intro _ _ _ _ _ _ _ _ _ h; subst h; rfl
  exact hmk hsimps

private lemma part4 (K : FinSimpComplex) :
    IsF2Acyclic (coneComplex K) ∧
    (IsHomologyQuasifib (coneComplex K) delta1 (coneProj K) delta0 ↔ IsF2Acyclic K) := by
  refine ⟨coneComplex_acyclic K, ?_⟩
  constructor
  · intro ⟨hfib, _⟩ d
    have h0 : [⟨0, by decide⟩] ∈ delta1.simplices := by decide
    rcases hfib _ h0 d with ⟨e1⟩
    rcases preimage_coneProj_0_equiv K d with ⟨e0⟩
    exact ⟨homEquiv_trans (homEquiv_symm e0) e1⟩
  · intro hK
    have hP0_acyc : IsF2Acyclic (preimageSubcomplex (coneComplex K) delta1 (coneProj K) [⟨0, by decide⟩]) := fun d => by
      rcases preimage_coneProj_0_equiv K d with ⟨e0⟩
      rcases hK d with ⟨eK⟩
      exact ⟨homEquiv_trans e0 eK⟩
    have hP1_acyc : IsF2Acyclic (preimageSubcomplex (coneComplex K) delta1 (coneProj K) [⟨1, by decide⟩]) :=
      preimage_coneProj_1_acyclic K
    have hP01_acyc : IsF2Acyclic (preimageSubcomplex (coneComplex K) delta1 (coneProj K) [⟨0, by decide⟩, ⟨1, by decide⟩]) := by
      rw [preimage_coneProj_01_eq]; exact coneComplex_acyclic K
    have h_all_acyc : ∀ σ ∈ delta1.simplices, IsF2Acyclic (preimageSubcomplex (coneComplex K) delta1 (coneProj K) σ) := by
      intro σ hσ
      rcases List.mem_cons.mp hσ with rfl | hσ
      · exact hP0_acyc
      · rcases List.mem_cons.mp hσ with rfl | hσ
        · exact hP1_acyc
        · rcases List.mem_cons.mp hσ with rfl | hσ
          · exact hP01_acyc
          · cases hσ
    refine ⟨fun σ hσ d => h_all_acyc σ hσ d, fun σ hσ τ hτ hface d =>
      inclIso_of_acyclic (preimageInclusion (coneComplex K) delta1 (coneProj K) hface)
        (h_all_acyc σ hσ) (h_all_acyc τ hτ) d⟩

/-! ### Section 6: Part (1), Part (5), and Main Theorem -/

private lemma part5 :
    HasHomologyQuasifib (coneComplex delta0) delta1 ∧
    HasHomologyQuasifib (coneComplex delta1) delta1 ∧
    ¬ HasHomologyQuasifib delta0 delta1 ∧
    ¬ HasHomologyQuasifib twoPts delta1 := by
  have hdelta0_acyc : IsF2Acyclic delta0 := fun d => ⟨homEquiv_refl delta0 d⟩
  have hdelta1_acyc : IsF2Acyclic delta1 := by
    rw [isF2Acyclic_iff]
    refine ⟨by decide, ?_, ?_⟩
    · intro z hfz
      have hfz' : z ⟨0, by decide⟩ = z ⟨1, by decide⟩ := by
        change xor (z ⟨0, by decide⟩) (xor (z ⟨1, by decide⟩) false) = false at hfz
        cases h0 : z ⟨0, by decide⟩ <;> cases h1 : z ⟨1, by decide⟩ <;> simp [h0, h1] at hfz ⊢
      refine ⟨fun _ => z ⟨0, by decide⟩, ?_⟩
      funext i
      have hbd0 : bdryMat delta1 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide
      have hbd1 : bdryMat delta1 0 ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by decide
      match i with
      | ⟨0, _⟩ =>
        change xor (bdryMat delta1 0 ⟨0, by decide⟩ ⟨0, by decide⟩ && z ⟨0, by decide⟩) false = z ⟨0, by decide⟩
        rw [hbd0]; simp
      | ⟨1, _⟩ =>
        change xor (bdryMat delta1 0 ⟨1, by decide⟩ ⟨0, by decide⟩ && z ⟨0, by decide⟩) false = z ⟨1, by decide⟩
        rw [hbd1, hfz']; simp
    · intro k z
      refine ⟨vecZero (dimC delta1 (k + 2)), ?_⟩
      rw [matMulVec_zero]
      cases k with
      | zero =>
        funext i
        have hi : i = ⟨0, by decide⟩ := by
          have hdim : dimC delta1 (0 + 1) = 1 := by decide
          have hlt := i.isLt
          exact Fin.ext (by omega)
        have hbd0 : bdryMat delta1 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by decide
        have hz0 := congrFun z.2 ⟨0, by decide⟩
        change xor (bdryMat delta1 0 ⟨0, by decide⟩ ⟨0, by decide⟩ && z.1 ⟨0, by decide⟩) false = false at hz0
        rw [hbd0, Bool.true_and, Bool.xor_false] at hz0
        rw [hi, hz0]; rfl
      | succ m =>
        funext i
        have hdim : dimC delta1 (m + 2) = 0 := by
          simp only [dimC, simplicesOfDim, delta1, List.filter_cons, List.filter_nil]
          have h1 : (1 == m + 2 + 1) = false := beq_false_of_ne (by omega)
          have h2 : (2 == m + 2 + 1) = false := beq_false_of_ne (by omega)
          simp [h1, h2]
        exact Fin.elim0 (hdim ▸ i)
  refine ⟨⟨coneProj delta0, delta0, (part4 delta0).2.mpr hdelta0_acyc⟩,
          ⟨coneProj delta1, delta0, (part4 delta1).2.mpr hdelta1_acyc⟩, ?_, ?_⟩
  · rintro ⟨p, F, hF, _⟩
    have h0 : [⟨0, by decide⟩] ∈ delta1.simplices := by decide
    have h1 : [⟨1, by decide⟩] ∈ delta1.simplices := by decide
    rcases hF _ h0 0 with ⟨e0⟩
    rcases hF _ h1 0 with ⟨e1⟩
    have he01 : Nonempty (F2HomologyEquiv
        (preimageSubcomplex delta0 delta1 p [⟨0, by decide⟩])
        (preimageSubcomplex delta0 delta1 p [⟨1, by decide⟩]) 0) :=
      ⟨homEquiv_trans e0 (homEquiv_symm e1)⟩
    cases hp : p.toFun ⟨0, Nat.zero_lt_one⟩ with
    | mk val hlt =>
      match val, hlt with
      | 0, _ =>
        exact not_homEquiv_nonempty_empty _ _
          (by rw [dimC, simplicesOfDim, preimageSubcomplex]; simp [delta0]; exact hp)
          (by rw [dimC, simplicesOfDim, preimageSubcomplex]; simp [delta0]; intro h; have := hp.symm.trans h; cases this)
          ⟨homEquiv_trans e0 (homEquiv_symm e1)⟩
      | 1, _ =>
        exact not_homEquiv_nonempty_empty _ _
          (by rw [dimC, simplicesOfDim, preimageSubcomplex]; simp [delta0]; exact hp)
          (by rw [dimC, simplicesOfDim, preimageSubcomplex]; simp [delta0]; intro h; have := hp.symm.trans h; cases this)
          ⟨homEquiv_trans e1 (homEquiv_symm e0)⟩
  · rintro ⟨p, F, hF, _⟩
    have h0 : [⟨0, by decide⟩] ∈ delta1.simplices := by decide
    have h1 : [⟨1, by decide⟩] ∈ delta1.simplices := by decide
    have h01 : [⟨0, by decide⟩, ⟨1, by decide⟩] ∈ delta1.simplices := by decide
    rcases hF _ h0 0 with ⟨e0⟩
    rcases hF _ h1 0 with ⟨e1⟩
    rcases hF _ h01 0 with ⟨e01⟩
    have hP01_simps : (preimageSubcomplex twoPts delta1 p [⟨0, by decide⟩, ⟨1, by decide⟩]).simplices = twoPts.simplices := by
      apply List.filter_eq_self.mpr
      intro s _
      rw [List.all_eq_true]
      intro v _
      cases p.toFun v with
      | mk val hlt => match val, hlt with | 0, _ => rfl | 1, _ => rfl
    have hP01_dim : dimC (preimageSubcomplex twoPts delta1 p [⟨0, by decide⟩, ⟨1, by decide⟩]) 0 = 2 := by
      rw [dimC, simplicesOfDim, hP01_simps]; rfl
    have hP01_dim1 : dimC (preimageSubcomplex twoPts delta1 p [⟨0, by decide⟩, ⟨1, by decide⟩]) 1 = 0 := by
      rw [dimC, simplicesOfDim, hP01_simps]; rfl
    have hcontra_1_2 : ∀ (P0 : FinSimpComplex), dimC P0 0 = 1 →
        Nonempty (F2HomologyEquiv (preimageSubcomplex twoPts delta1 p [⟨0, by decide⟩, ⟨1, by decide⟩]) P0 0) → False := by
      intro P0 hP0_dim ⟨e⟩
      let P01 := preimageSubcomplex twoPts delta1 p [⟨0, by decide⟩, ⟨1, by decide⟩]
      have h01_d0 : dimC P01 0 = 2 := hP01_dim
      have h01_d1 : dimC P01 1 = 0 := hP01_dim1
      let c1 : Cycle P01 0 := ⟨fun i => if i = ⟨0, by omega⟩ then true else false, trivial⟩
      let c2 : Cycle P01 0 := ⟨fun i => if i = ⟨1, by omega⟩ then true else false, trivial⟩
      let c3 : Cycle P01 0 := ⟨fun _ => true, trivial⟩
      have hne_of_ne : ∀ a b : Cycle P01 0, a.1 ≠ b.1 → Quot.mk (Homologous P01 0) a ≠ Quot.mk (Homologous P01 0) b := by
        intro a b hab hEq
        rw [quot_mk_eq_iff_homologous] at hEq
        rcases hEq with ⟨w, hw⟩
        have hw0 : w = vecZero (dimC P01 1) := by funext j; exact Fin.elim0 (h01_d1 ▸ j)
        rw [hw0, matMulVec_zero] at hw
        exact hab ((vecAdd_eq_zero_iff a.1 b.1).mp hw.symm)
      have hP0_two : ∀ x : Homology P0 0,
          x = homZero P0 0 ∨ x = Quot.mk (Homologous P0 0) ⟨fun _ => true, trivial⟩ := by
        intro x
        refine @Quot.ind _ _ (fun x => x = homZero P0 0 ∨ x = Quot.mk _ ⟨fun _ => true, trivial⟩) (fun c => ?_) x
        cases hc : c.1 ⟨0, by omega⟩
        · left; apply congrArg (Quot.mk _); cases c; exact Subtype.ext (by funext i; have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega); rw [hi, hc]; rfl)
        · right; apply congrArg (Quot.mk _); cases c; exact Subtype.ext (by funext i; have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega); rw [hi, hc])
      have hinj : ∀ x y : Homology P01 0, e.toFun x = e.toFun y → x = y := fun x y h => by
        rw [← e.left_inv x, ← e.left_inv y, h]
      rcases hP0_two (e.toFun (Quot.mk _ c1)) with h1a | h1b <;>
      rcases hP0_two (e.toFun (Quot.mk _ c2)) with h2a | h2b <;>
      rcases hP0_two (e.toFun (Quot.mk _ c3)) with h3a | h3b
      · exact hne_of_ne c1 c2 (fun h => by have := congrFun h ⟨0, by omega⟩; simp [c1, c2] at this) (hinj _ _ (h1a.trans h2a.symm))
      · exact hne_of_ne c1 c2 (fun h => by have := congrFun h ⟨0, by omega⟩; simp [c1, c2] at this) (hinj _ _ (h1a.trans h2a.symm))
      · exact hne_of_ne c1 c3 (fun h => by have := congrFun h ⟨1, by omega⟩; simp [c1, c3] at this) (hinj _ _ (h1a.trans h3a.symm))
      · exact hne_of_ne c2 c3 (fun h => by have := congrFun h ⟨0, by omega⟩; simp [c2, c3] at this) (hinj _ _ (h2b.trans h3b.symm))
      · exact hne_of_ne c2 c3 (fun h => by have := congrFun h ⟨0, by omega⟩; simp [c2, c3] at this) (hinj _ _ (h2a.trans h3a.symm))
      · exact hne_of_ne c1 c3 (fun h => by have := congrFun h ⟨1, by omega⟩; simp [c1, c3] at this) (hinj _ _ (h1b.trans h3b.symm))
      · exact hne_of_ne c1 c2 (fun h => by have := congrFun h ⟨0, by omega⟩; simp [c1, c2] at this) (hinj _ _ (h1b.trans h2b.symm))
      · exact hne_of_ne c1 c2 (fun h => by have := congrFun h ⟨0, by omega⟩; simp [c1, c2] at this) (hinj _ _ (h1b.trans h2b.symm))
    have hdim_pre : ∀ (σ : List (Fin delta1.n)),
        dimC (preimageSubcomplex twoPts delta1 p σ) 0 =
          (if σ.contains (p.toFun ⟨0, by decide⟩) then 1 else 0) +
          (if σ.contains (p.toFun ⟨1, by decide⟩) then 1 else 0) := by
      intro σ
      change (List.filter (fun s => s.length == 1)
        (List.filter (fun τ => τ.all (fun v => σ.contains (p.toFun v)))
          ([[⟨0, by decide⟩], [⟨1, by decide⟩]] : List (List (Fin twoPts.n))))).length = _
      cases h0 : σ.contains (p.toFun ⟨0, by decide⟩) <;> cases h1 : σ.contains (p.toFun ⟨1, by decide⟩) <;>
        (simp only [List.filter_cons, List.filter_nil, List.all_cons, List.all_nil, Bool.and_true]; rw [h0, h1]; rfl)
    cases hp0 : p.toFun ⟨0, by decide⟩ with
    | mk v0 hlt0 =>
      cases hp1 : p.toFun ⟨1, by decide⟩ with
      | mk v1 hlt1 =>
        match v0, hlt0, v1, hlt1 with
        | 0, _, 0, _ =>
          exact not_homEquiv_nonempty_empty _ _ (by omega)
            (by rw [hdim_pre, hp0, hp1]; rfl)
            ⟨homEquiv_trans e01 (homEquiv_symm e1)⟩
        | 1, _, 1, _ =>
          exact not_homEquiv_nonempty_empty _ _ (by omega)
            (by rw [hdim_pre, hp0, hp1]; rfl)
            ⟨homEquiv_trans e01 (homEquiv_symm e0)⟩
        | 0, _, 1, _ =>
          exact hcontra_1_2 _ (by rw [hdim_pre, hp0, hp1]; rfl) ⟨homEquiv_trans e01 (homEquiv_symm e0)⟩
        | 1, _, 0, _ =>
          exact hcontra_1_2 _ (by rw [hdim_pre, hp0, hp1]; rfl) ⟨homEquiv_trans e01 (homEquiv_symm e0)⟩

private theorem proof : type_of% @OMA.S_mo_180171.main :=
  ⟨⟨fun E B => @decide (HasHomologyQuasifib E B) (Classical.propDecidable _),
    fun E B => by simp⟩,
   les_part2,
   part3a,
   part3b,
   part4,
   part5⟩

end OMA.P_mo_180171

theorem OMA.solution : type_of% @OMA.S_mo_180171.main :=
  OMA.P_mo_180171.proof
