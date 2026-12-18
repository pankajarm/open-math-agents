import OMAStatements.S_mo_265240

open OMA.S_mo_265240

section BasicChainLemmas

private lemma my_neg_add {R : Type} [CommRing R] (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [add_assoc, ← add_assoc b (-a), add_comm b (-a), add_assoc (-a) b (-b),
        add_neg_cancel, add_zero, add_neg_cancel]
  have h2 : -(a + b) + ((a + b) + (-a + -b)) = -(a + b) + 0 := congrArg (fun x => -(a + b) + x) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

private lemma my_neg_neg {R : Type} [CommRing R] (a : R) : -(-a) = a := by
  have h : -(-a) + (-a + a) = -(-a) + 0 := congrArg (fun x => -(-a) + x) (neg_add_cancel a)
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h
  exact h.symm

private lemma my_neg_sub {R : Type} [CommRing R] (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, sub_eq_add_neg, my_neg_add, my_neg_neg, add_comm]

private lemma my_sub_zero {R : Type} [CommRing R] (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

private lemma my_sub_add_sub_cancel {R : Type} [CommRing R] (a b c : R) :
    (a - b) + (b - c) = a - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b) b,
      neg_add_cancel, zero_add]

private lemma chainEval_nil {V R : Type} [DecidableEq V] [CommRing R] (τ : List V) :
    chainEval (R := R) [] τ = 0 := rfl

private lemma chainEval_append {V R : Type} [DecidableEq V] [CommRing R]
    (P Q : SimpChain V R) (τ : List V) :
    chainEval (P ++ Q) τ = chainEval P τ + chainEval Q τ := by
  induction P with
  | nil => simp [chainEval]
  | cons hd tl ih =>
    rcases hd with ⟨c, σ⟩
    simp only [List.cons_append, chainEval, ih, add_assoc]

private lemma chainEval_neg {V R : Type} [DecidableEq V] [CommRing R]
    (P : SimpChain V R) (τ : List V) :
    chainEval (chainNeg P) τ = -chainEval P τ := by
  induction P with
  | nil => simp [chainNeg, chainEval]
  | cons hd tl ih =>
    rcases hd with ⟨c, σ⟩
    simp only [chainNeg, List.map_cons, chainEval, my_neg_add]
    rw [← chainNeg, ih]
    split <;> simp

private lemma chainEval_sub {V R : Type} [DecidableEq V] [CommRing R]
    (P Q : SimpChain V R) (τ : List V) :
    chainEval (chainSub P Q) τ = chainEval P τ - chainEval Q τ := by
  rw [chainSub, chainEval_append, chainEval_neg, sub_eq_add_neg]

private lemma chainEval_scale {V R : Type} [DecidableEq V] [CommRing R]
    (r : R) (P : SimpChain V R) (τ : List V) :
    chainEval (chainScale r P) τ = r * chainEval P τ := by
  induction P with
  | nil => simp [chainScale, chainEval]
  | cons hd tl ih =>
    rcases hd with ⟨c, σ⟩
    simp only [chainScale, List.map_cons, chainEval, mul_add]
    rw [← chainScale, ih]
    split <;> simp

private lemma chainBdry_append {V R : Type} [DecidableEq V] [CommRing R]
    (P Q : SimpChain V R) :
    chainBdry (P ++ Q) = chainBdry P ++ chainBdry Q := by
  induction P with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, σ⟩
    simp only [List.cons_append, chainBdry, ih, List.append_assoc]

private lemma simplexBdryAux_scale {V R : Type} [CommRing R]
    (r c : R) (σ : List V) (k : Nat) :
    simplexBdryAux (r * c) σ k = chainScale r (simplexBdryAux c σ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [simplexBdryAux, chainScale, List.map_cons, mul_assoc]
    congr 1

private lemma simplexBdry_scale {V R : Type} [CommRing R]
    (r c : R) (σ : List V) :
    simplexBdry (r * c) σ = chainScale r (simplexBdry c σ) := by
  unfold simplexBdry
  split
  · rfl
  · exact simplexBdryAux_scale r c σ σ.length

private lemma chainBdry_scale {V R : Type} [CommRing R]
    (r : R) (P : SimpChain V R) :
    chainBdry (chainScale r P) = chainScale r (chainBdry P) := by
  induction P with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, σ⟩
    simp only [chainScale, List.map_cons, chainBdry, simplexBdry_scale, List.map_append]
    congr 1

end BasicChainLemmas

section InvolutionLemma

/-- Sum of `f i` for `i : Fin n` using simple recursion, so we need no `Finset` import. -/
private def finSum {R : Type} [CommRing R] : ∀ (n : Nat), (Fin n → R) → R
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private lemma finSum_zero {R : Type} [CommRing R] :
    ∀ (n : Nat) (f : Fin n → R), (∀ i, f i = 0) → finSum n f = 0 := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro f hf
    simp only [finSum, hf, zero_add]
    exact ih _ (fun _ => rfl)

private lemma finSum_add {R : Type} [CommRing R] :
    ∀ (n : Nat) (f g : Fin n → R), finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  intro n
  induction n with
  | zero => intro _ _; simp [finSum]
  | succ n ih =>
    intro f g
    simp only [finSum, ih]
    rw [add_assoc, ← add_assoc (g _), add_comm (g _), add_assoc, ← add_assoc]

private lemma finSum_single {R : Type} [CommRing R] :
    ∀ (n : Nat) (j : Fin n) (v : R),
      finSum n (fun i => if i = j then v else 0) = v := by
  intro n
  induction n with
  | zero => intro j; exact Fin.elim0 j
  | succ n ih =>
    intro j v
    simp only [finSum]
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hj
      subst hj0
      simp only [↓reduceIte]
      have hrest : finSum n (fun i => if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ then v else 0) = 0 := by
        apply finSum_zero
        intro i
        have : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg this]
      rw [hrest, add_zero]
    · have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ j := by
        intro h; apply hj; exact (congrArg Fin.val h).symm
      rw [if_neg hne, zero_add]
      let j' : Fin n := ⟨j.val - 1, by omega⟩
      have heq : (fun i : Fin n => if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) = j then v else 0) =
          (fun i : Fin n => if i = j' then v else 0) := by
        funext i
        by_cases h : i = j'
        · subst h
          have h1 : (⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ : Fin (n + 1)) = j := by
            apply Fin.ext; dsimp [j']; omega
          rw [if_pos h1, if_pos rfl]
        · have h1 : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) ≠ j := by
            intro heq'
            apply h
            apply Fin.ext
            have := congrArg Fin.val heq'
            dsimp [j'] at this ⊢; omega
          rw [if_neg h1, if_neg h]
      rw [heq]
      exact ih j' v

private lemma finSum_eq_finSum_of_involution {R : Type} [CommRing R]
    (n : Nat) (f : Fin n → R) (pair : Fin n → Fin n)
    (hinv : ∀ i, pair (pair i) = i)
    (hne : ∀ i, pair i ≠ i)
    (hneg : ∀ i, f (pair i) = -f i) :
    finSum n f = 0 := by
  have hdecomp : ∀ i : Fin n,
      f i = finSum n (fun j => if j.val < (pair j).val then
        (if i = j then f j else 0) + (if i = pair j then f (pair j) else 0) else 0) := by
    intro i
    by_cases hlt : i.val < (pair i).val
    · have h1 : (fun j : Fin n => if j.val < (pair j).val then
          (if i = j then f j else 0) + (if i = pair j then f (pair j) else 0) else 0) =
          (fun j : Fin n => if j = i then f i else 0) := by
        funext j
        by_cases hji : j = i
        · subst hji
          rw [if_pos hlt, if_pos rfl, if_neg (hne j).symm, add_zero]
        · rw [if_neg hji]
          by_cases hjlt : j.val < (pair j).val
          · rw [if_pos hjlt, if_neg (Ne.symm hji), zero_add]
            have hne2 : i ≠ pair j := by
              intro h
              have : pair i = j := by rw [h, hinv]
              omega
            rw [if_neg hne2]
          · rw [if_neg hjlt]
      rw [h1, finSum_single]
    · have hgt : (pair i).val < i.val := by
        have := hne i
        have : (pair i).val ≠ i.val := fun h => this (Fin.ext h)
        omega
      have h1 : (fun j : Fin n => if j.val < (pair j).val then
          (if i = j then f j else 0) + (if i = pair j then f (pair j) else 0) else 0) =
          (fun j : Fin n => if j = pair i then f i else 0) := by
        funext j
        by_cases hjp : j = pair i
        · subst hjp
          have hjlt : (pair i).val < (pair (pair i)).val := by rw [hinv]; exact hgt
          rw [if_pos hjlt, if_pos rfl, if_neg (hne i).symm, zero_add, hinv, if_pos rfl]
        · rw [if_neg hjp]
          by_cases hjlt : j.val < (pair j).val
          · rw [if_pos hjlt]
            have h1' : i ≠ j := by
              intro h; subst h; exact hlt hjlt
            have h2' : i ≠ pair j := by
              intro h; apply hjp; rw [h, hinv]
            rw [if_neg h1', if_neg h2', add_zero]
          · rw [if_neg hjlt]
      rw [h1, finSum_single]
  have hswap : ∀ (m : Nat) (g : Fin m → Fin n → R),
      finSum m (fun i => finSum n (fun j => g i j)) =
      finSum n (fun j => finSum m (fun i => g i j)) := by
    intro m
    induction m with
    | zero =>
      intro g
      simp only [finSum]
      exact (finSum_zero n _ (fun _ => rfl)).symm
    | succ m ihm =>
      intro g
      simp only [finSum, ihm, ← finSum_add]
  have hmain : finSum n f = finSum n (fun j =>
      finSum n (fun i => if j.val < (pair j).val then
        (if i = j then f j else 0) + (if i = pair j then f (pair j) else 0) else 0)) := by
    rw [← hswap]
    congr 1
    funext i
    exact hdecomp i
  rw [hmain]
  apply finSum_zero
  intro j
  by_cases hjlt : j.val < (pair j).val
  · simp only [hjlt, ↓reduceIte]
    rw [finSum_add, finSum_single, finSum_single, hneg j, add_neg_cancel]
  · simp only [hjlt, ↓reduceIte]
    exact finSum_zero n _ (fun _ => rfl)

private lemma chainEval_eq_finSum {V R : Type} [DecidableEq V] [CommRing R]
    (l : SimpChain V R) (τ : List V) :
    chainEval l τ = finSum l.length (fun i => if l[i].2 = τ then l[i].1 else 0) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, σ⟩
    simp only [chainEval, List.length_cons, finSum, ih]
    rfl

private lemma chainEq_nil_of_involution {V R : Type} [DecidableEq V] [CommRing R]
    (l : SimpChain V R)
    (pair : Fin l.length → Fin l.length)
    (hinv : ∀ i, pair (pair i) = i)
    (hne : ∀ i, pair i ≠ i)
    (hface : ∀ i, l[pair i].2 = l[i].2)
    (hcoeff : ∀ i, l[pair i].1 = -(l[i].1)) :
    ChainEq l [] := by
  intro τ
  rw [chainEval_eq_finSum, chainEval_nil]
  apply finSum_eq_finSum_of_involution l.length _ pair hinv hne
  intro i
  rw [hface i, hcoeff i]
  split <;> simp

end InvolutionLemma

section Part1Simplicial

private lemma removeAt_length {V : Type} :
    ∀ (i : Nat) (σ : List V), i < σ.length → (removeAt i σ).length = σ.length - 1 := by
  intro i
  induction i with
  | zero =>
    intro σ h
    cases σ with
    | nil => simp at h
    | cons x xs => simp [removeAt]
  | succ i ih =>
    intro σ h
    cases σ with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons] at h ⊢
      simp only [removeAt, List.length_cons]
      have := ih xs (by omega)
      omega

private lemma removeAt_comm {V : Type} :
    ∀ (j i : Nat) (σ : List V), j < i →
      removeAt j (removeAt i σ) = removeAt (i - 1) (removeAt j σ) := by
  intro j
  induction j with
  | zero =>
    intro i σ hji
    cases i with
    | zero => omega
    | succ i =>
      cases σ with
      | nil => simp [removeAt]
      | cons x xs =>
        simp [removeAt]
  | succ j ih =>
    intro i σ hji
    cases i with
    | zero => omega
    | succ i =>
      cases σ with
      | nil => simp [removeAt]
      | cons x xs =>
        simp only [removeAt]
        have h1 : i + 1 - 1 = i := by omega
        rw [h1]
        cases i with
        | zero => omega
        | succ i' =>
          simp only [removeAt]
          congr 1
          have := ih (i' + 1) xs (by omega)
          simpa using this

private lemma altSign_succ {R : Type} [CommRing R] (k : Nat) :
    altSign (R := R) (k + 1) = -altSign k := by
  unfold altSign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    rw [if_neg h1, if_pos h]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_pos h1, if_neg h, neg_neg]

private lemma altSign_neg_of_lt {R : Type} [CommRing R] (j i : Nat) (hji : j < i) :
    altSign (R := R) j * altSign (i - 1) = -(altSign i * altSign j) := by
  have hi : i = (i - 1) + 1 := by omega
  conv => rhs; rw [hi, altSign_succ]
  rw [neg_mul, my_neg_neg, mul_comm]

private lemma chainEval_simplexBdryAux {V R : Type} [DecidableEq V] [CommRing R]
    (c : R) (σ : List V) (τ : List V) :
    ∀ k : Nat,
      chainEval (simplexBdryAux c σ k) τ =
      finSum k (fun i => if removeAt i.val σ = τ then c * altSign i.val else 0) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsplit : ∀ (m : Nat) (f : Fin (m + 1) → R),
        finSum (m + 1) f = f ⟨m, Nat.lt_succ_self m⟩ + finSum m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
      intro m
      induction m with
      | zero => intro f; simp [finSum]
      | succ m ihm =>
        intro f
        rw [finSum, ihm (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), finSum]
        rw [← add_assoc, add_comm (f ⟨0, _⟩), add_assoc]
    rw [simplexBdryAux, chainEval, ih, hsplit]

private lemma chainEval_chainBdry_simplexBdryAux {V R : Type} [DecidableEq V] [CommRing R]
    (c : R) (σ : List V) (hge : 3 ≤ σ.length) (τ : List V) :
    ∀ k : Nat, k ≤ σ.length →
      chainEval (chainBdry (simplexBdryAux c σ k)) τ =
      finSum k (fun i => finSum (σ.length - 1) (fun j =>
        if removeAt j.val (removeAt i.val σ) = τ then c * altSign i.val * altSign j.val else 0)) := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsplit : ∀ (m : Nat) (f : Fin (m + 1) → R),
        finSum (m + 1) f = f ⟨m, Nat.lt_succ_self m⟩ + finSum m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
      intro m
      induction m with
      | zero => intro f; simp [finSum]
      | succ m ihm =>
        intro f
        rw [finSum, ihm (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), finSum]
        rw [← add_assoc, add_comm (f ⟨0, _⟩), add_assoc]
    rw [simplexBdryAux, chainBdry, chainEval_append, ih (by omega), hsplit]
    congr 1
    have hlen : (removeAt k σ).length = σ.length - 1 := removeAt_length k σ (by omega)
    unfold simplexBdry
    have hnotle : ¬ (removeAt k σ).length ≤ 1 := by omega
    rw [if_neg hnotle, hlen]
    exact chainEval_simplexBdryAux (c * altSign k) (removeAt k σ) τ (σ.length - 1)

private lemma finSum_prod_eq_finSum {R : Type} [CommRing R] :
    ∀ (a b : Nat) (f : Fin a → Fin b → R),
      finSum a (fun i => finSum b (fun j => f i j)) =
      finSum (a * b) (fun idx =>
        have hb : 0 < b := by
          by_cases h : b = 0
          · subst h; simp at idx; exact Fin.elim0 idx
          · omega
        f ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ idx.isLt)⟩
          ⟨idx.val % b, Nat.mod_lt _ hb⟩) := by
  intro a
  induction a with
  | zero =>
    intro b f
    simp only [finSum]
    exact (finSum_zero (0 * b) _ (fun idx =>
      Fin.elim0 ⟨idx.val, Nat.lt_of_lt_of_eq idx.isLt (Nat.zero_mul b)⟩)).symm
  | succ a iha =>
    intro b f
    by_cases hb : b = 0
    · subst hb
      simp only [Nat.mul_zero, finSum]
      rw [finSum_zero a _ (fun _ => rfl), add_zero]
    · have hbpos : 0 < b := Nat.pos_of_ne_zero hb
      have hcast : ∀ (n1 n2 : Nat) (h : n1 = n2) (g1 : Fin n1 → R) (g2 : Fin n2 → R),
          (∀ i : Fin n1, g1 i = g2 ⟨i.val, h ▸ i.isLt⟩) → finSum n1 g1 = finSum n2 g2 := by
        intro n1 n2 h g1 g2 hg
        subst h
        congr 1
        funext i
        exact hg i
      have hsplit : ∀ (m k : Nat) (g : Fin (m + k) → R),
          finSum (m + k) g =
          finSum m (fun i => g ⟨i.val, by omega⟩) + finSum k (fun j => g ⟨m + j.val, by omega⟩) := by
        intro m
        induction m with
        | zero =>
          intro k g
          simp only [finSum, zero_add]
          exact hcast (0 + k) k (Nat.zero_add k) g _ (fun i => congrArg g (Fin.ext (Nat.zero_add i.val).symm))
        | succ m ihm =>
          intro k g
          rw [hcast (m + 1 + k) (m + k + 1) (by omega) g (fun i => g ⟨i.val, by omega⟩) (fun _ => rfl)]
          rw [finSum, ihm k (fun i => g ⟨i.val + 1, by omega⟩), finSum, add_assoc]
          congr 1
          congr 1
          congr 1
          funext j
          congr 1
          apply Fin.ext; dsimp; omega
      have hmul : (a + 1) * b = b + a * b := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [finSum, iha b (fun i j => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j)]
      rw [hcast ((a + 1) * b) (b + a * b) hmul _
        (fun idx => f ⟨idx.val / b, Nat.div_lt_of_lt_mul (by
          have := idx.isLt
          have hba : b * (a + 1) = b + a * b := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm, Nat.add_comm]
          omega)⟩
                      ⟨idx.val % b, Nat.mod_lt _ hbpos⟩)
        (fun _ => rfl)]
      rw [hsplit b (a * b)]
      congr 1
      · congr 1
        funext j
        have hdiv : j.val / b = 0 := Nat.div_eq_of_lt j.isLt
        have hmod : j.val % b = j.val := Nat.mod_eq_of_lt j.isLt
        congr 1
        · apply Fin.ext; exact hdiv.symm
        · apply Fin.ext; exact hmod.symm
      · congr 1
        funext idx
        have hdiv : (b + idx.val) / b = idx.val / b + 1 := by
          rw [Nat.add_comm, Nat.add_div_right _ hbpos]
        have hmod : (b + idx.val) % b = idx.val % b := Nat.add_mod_left b idx.val
        have hf1 : (⟨idx.val / b + 1, Nat.succ_lt_succ (Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ idx.isLt))⟩ : Fin (a + 1)) =
            ⟨(b + idx.val) / b, Nat.div_lt_of_lt_mul (by
              have := idx.isLt
              have hba : b * (a + 1) = b + a * b := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm, Nat.add_comm]
              omega)⟩ := Fin.ext hdiv.symm
        have hf2 : (⟨idx.val % b, Nat.mod_lt _ hbpos⟩ : Fin b) = ⟨(b + idx.val) % b, Nat.mod_lt _ hbpos⟩ :=
          Fin.ext hmod.symm
        dsimp only
        rw [hf1, hf2]

private lemma chainBdry_simplexBdry_eq_nil {V R : Type} [DecidableEq V] [CommRing R]
    (c : R) (σ : List V) :
    ChainEq (chainBdry (simplexBdry c σ)) [] := by
  intro τ
  by_cases h1 : σ.length ≤ 1
  · simp [simplexBdry, h1, chainBdry, chainEval]
  · by_cases h2 : σ.length = 2
    · unfold simplexBdry
      rw [if_neg h1, h2]
      have hlen0 : (removeAt 0 σ).length = 1 := by rw [removeAt_length 0 σ (by omega)]; omega
      have hlen1 : (removeAt 1 σ).length = 1 := by rw [removeAt_length 1 σ (by omega)]; omega
      simp [simplexBdryAux, chainBdry, simplexBdry, hlen0, hlen1, chainEval]
    · have hge : 3 ≤ σ.length := by omega
      unfold simplexBdry
      rw [if_neg h1, chainEval_chainBdry_simplexBdryAux c σ hge τ σ.length (Nat.le_refl _),
          chainEval_nil, finSum_prod_eq_finSum]
      let n := σ.length
      let m := σ.length - 1
      have hmpos : 0 < m := by omega
      let pair : Fin (n * m) → Fin (n * m) := fun idx =>
        let i := idx.val / m
        let j := idx.val % m
        if hlt : j < i then
          ⟨j * m + (i - 1), by
            have hi : i < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n m ▸ idx.isLt)
            have hj : j < m := Nat.mod_lt _ hmpos
            have : j * m + (i - 1) < (j + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
            have : (j + 1) * m ≤ n * m := Nat.mul_le_mul_right m (by omega)
            omega⟩
        else
          ⟨(j + 1) * m + i, by
            have hi : i < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n m ▸ idx.isLt)
            have hj : j < m := Nat.mod_lt _ hmpos
            have : (j + 1) * m + i < (j + 2) * m := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
            have : (j + 2) * m ≤ n * m := Nat.mul_le_mul_right m (by omega)
            omega⟩
      apply finSum_eq_finSum_of_involution (n * m) _ pair
      · intro idx
        apply Fin.ext
        dsimp only [pair]
        have hi : idx.val / m < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n m ▸ idx.isLt)
        have hj : idx.val % m < m := Nat.mod_lt _ hmpos
        by_cases hlt : idx.val % m < idx.val / m
        · rw [dif_pos hlt]
          have hdiv : (idx.val % m * m + (idx.val / m - 1)) / m = idx.val % m := by
            rw [Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod : (idx.val % m * m + (idx.val / m - 1)) % m = idx.val / m - 1 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hnot : ¬ (idx.val / m - 1 < idx.val % m) := by omega
          dsimp only
          rw [dif_neg (by rw [hdiv, hmod]; exact hnot)]
          simp only [hdiv, hmod]
          have hsub : idx.val / m - 1 + 1 = idx.val / m := by omega
          rw [hsub, Nat.mul_comm]
          exact Nat.div_add_mod idx.val m
        · rw [dif_neg hlt]
          have hdiv : ((idx.val % m + 1) * m + idx.val / m) / m = idx.val % m + 1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod : ((idx.val % m + 1) * m + idx.val / m) % m = idx.val / m := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hlt2 : idx.val / m < idx.val % m + 1 := by omega
          dsimp only
          rw [dif_pos (by rw [hdiv, hmod]; exact hlt2)]
          simp only [hdiv, hmod]
          have hsub : idx.val % m + 1 - 1 = idx.val % m := by omega
          rw [hsub, Nat.mul_comm]
          exact Nat.div_add_mod idx.val m
      · intro idx heq
        have hval := congrArg Fin.val heq
        dsimp only [pair] at hval
        have hi : idx.val / m < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n m ▸ idx.isLt)
        have hj : idx.val % m < m := Nat.mod_lt _ hmpos
        by_cases hlt : idx.val % m < idx.val / m
        · rw [dif_pos hlt] at hval
          dsimp only at hval
          have hdiv : (idx.val % m * m + (idx.val / m - 1)) / m = idx.val % m := by
            rw [Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          rw [hval] at hdiv
          omega
        · rw [dif_neg hlt] at hval
          dsimp only at hval
          have hdiv : ((idx.val % m + 1) * m + idx.val / m) / m = idx.val % m + 1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          rw [hval] at hdiv
          omega
      · intro idx
        have hi : idx.val / m < n := Nat.div_lt_of_lt_mul (Nat.mul_comm n m ▸ idx.isLt)
        have hj : idx.val % m < m := Nat.mod_lt _ hmpos
        dsimp only [pair]
        by_cases hlt : idx.val % m < idx.val / m
        · simp only [hlt, dite_true]
          have hdiv : (idx.val % m * m + (idx.val / m - 1)) / m = idx.val % m := by
            rw [Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod : (idx.val % m * m + (idx.val / m - 1)) % m = idx.val / m - 1 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          dsimp only [m] at hdiv hmod ⊢
          simp only [hdiv, hmod, ← removeAt_comm (idx.val % (σ.length - 1)) (idx.val / (σ.length - 1)) σ hlt]
          have hsign := altSign_neg_of_lt (R := R) (idx.val % (σ.length - 1)) (idx.val / (σ.length - 1)) hlt
          split
          · rw [mul_assoc, hsign, mul_neg, mul_assoc]
          · simp
        · simp only [hlt, dite_false]
          have hdiv : ((idx.val % m + 1) * m + idx.val / m) / m = idx.val % m + 1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod : ((idx.val % m + 1) * m + idx.val / m) % m = idx.val / m := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hsub : idx.val % m + 1 - 1 = idx.val % m := by omega
          dsimp only [m] at hdiv hmod hsub hlt ⊢
          simp only [hdiv, hmod, removeAt_comm (idx.val / (σ.length - 1)) (idx.val % (σ.length - 1) + 1) σ (by omega), hsub]
          have hsign : altSign (R := R) (idx.val % m + 1) * altSign (idx.val / m) =
              -(altSign (idx.val / m) * altSign (idx.val % m)) := by
            rw [altSign_succ, neg_mul, mul_comm]
          split
          · rw [mul_assoc, hsign, mul_neg, mul_assoc]
          · simp

private lemma part1 {V R : Type} [DecidableEq V] [CommRing R] (P : SimpChain V R) :
    ChainEq (chainBdry (chainBdry P)) [] := by
  induction P with
  | nil => intro _; rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, σ⟩
    intro τ
    rw [chainBdry, chainBdry_append, chainEval_append, chainBdry_simplexBdry_eq_nil c σ τ, ih τ,
        chainEval_nil, add_zero]

end Part1Simplicial

section Part3Stellar

private lemma simplexBdryAux_cons_eval {V R : Type} [DecidableEq V] [CommRing R]
    (w : V) (c : R) (σ : List V) (τ : List V) :
    ∀ k : Nat,
      chainEval (simplexBdryAux c (w :: σ) (k + 1)) τ =
      (if σ = τ then c else 0) - chainEval (stellarSubdivAux w c σ k) τ := by
  intro k
  induction k with
  | zero =>
    simp only [simplexBdryAux, stellarSubdivAux, removeAt, altSign, chainEval, mul_one, add_zero,
               Nat.zero_mod, ↓reduceIte, my_sub_zero]
  | succ k ih =>
    rw [simplexBdryAux, chainEval, ih, stellarSubdivAux, chainEval]
    have hrem : removeAt (k + 1) (w :: σ) = w :: removeAt k σ := rfl
    rw [hrem, altSign_succ, mul_neg]
    by_cases h : w :: removeAt k σ = τ
    · rw [if_pos h, if_pos h]
      rw [sub_eq_add_neg, sub_eq_add_neg, my_neg_add]
      rw [add_comm (-(c * altSign k)), add_assoc, add_comm (-(c * altSign k))]
    · rw [if_neg h, if_neg h, zero_add, zero_add]

private lemma part3 {V R : Type} [DecidableEq V] [CommRing R]
    (L : List (V × R × List V)) (hL : ∀ t ∈ L, 1 ≤ t.2.2.length) :
    ChainEq (chainSub (L.map (fun t => t.2)) (chainStellarSubdiv L))
            (chainBdry (chainStellarCone L)) := by
  induction L with
  | nil => intro _; rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, c, σ⟩
    have hσ : 1 ≤ σ.length := hL (w, c, σ) (List.mem_cons_self ..)
    have htl : ∀ t ∈ tl, 1 ≤ t.2.2.length := fun t ht => hL t (List.mem_cons_of_mem _ ht)
    intro τ
    rw [chainEval_sub]
    simp only [List.map_cons, chainStellarSubdiv, chainStellarCone, chainBdry,
               chainEval, chainEval_append]
    have hih := ih htl τ
    rw [chainEval_sub] at hih
    rw [← hih]
    unfold simplexBdry stellarSubdiv
    have hnotle : ¬ (w :: σ).length ≤ 1 := by simp only [List.length_cons]; omega
    rw [if_neg hnotle, List.length_cons, simplexBdryAux_cons_eval w c σ τ σ.length]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, my_neg_add]
    rw [add_assoc, ← add_assoc (chainEval (tl.map fun t => t.2) τ),
        add_comm (chainEval (tl.map fun t => t.2) τ) (-chainEval (stellarSubdivAux w c σ σ.length) τ),
        add_assoc, ← add_assoc]

end Part3Stellar

theorem OMA.solution : type_of% @OMA.S_mo_265240.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro V R _ _ P
    exact part1 P
  · -- Part 2
    intro V R _ _ K hpair
    rcases hpair with ⟨pair, hinv, hne, hface, hcoeff⟩
    exact chainEq_nil_of_involution (chainBdry (fundChain (R := R) K)) pair hinv hne hface hcoeff
  · -- Part 3
    intro V R _ _ L hL
    exact part3 L hL
  · -- Part 4a: Homologous is an equivalence relation
    intro A n
    let _ := A.instC n
    let _ := A.instC (n + 1)
    refine ⟨?_, ?_, ?_⟩
    · intro P
      refine ⟨0, ?_⟩
      rw [sub_self, A.d_zero n]
    · rintro P Q ⟨C, hC⟩
      refine ⟨-C, ?_⟩
      rw [A.d_neg n C, ← hC, my_neg_sub]
    · rintro P Q S ⟨C1, hC1⟩ ⟨C2, hC2⟩
      refine ⟨C1 + C2, ?_⟩
      rw [A.d_add n C1 C2, ← hC1, ← hC2, my_sub_add_sub_cancel]
  · -- Part 4b: Chain-homotopy invariance
    intro A B f g h n z hz hhtp hh0
    let _ := A.instC n
    let _ := B.instC (n + 1)
    refine ⟨h (n + 1) z, ?_⟩
    rw [hhtp, hz, hh0, add_zero]
  · -- Part 5a: Rational orbifold weighting
    intro V R _ _ m_inv P Q C hP hPQ
    refine ⟨?_, ?_⟩
    · intro τ
      rw [chainBdry_scale, chainEval_scale, hP τ, chainEval_nil, mul_zero]
    · intro τ
      rw [chainEval_sub, chainEval_scale, chainEval_scale, chainBdry_scale, chainEval_scale,
          ← mul_sub, ← chainEval_sub, hPQ τ]
  · -- Part 5b: No integer inverse for m >= 2
    intro m hm k hk
    by_cases hk0 : k ≤ 0
    · have : m * k ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hk0
      omega
    · have hk1 : 1 ≤ k := by omega
      have : m * 1 ≤ m * k := Int.mul_le_mul_of_nonneg_left hk1 (by omega)
      omega
