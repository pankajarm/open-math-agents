import OMAStatements.S_mo_245559

open OMA.S_mo_245559

namespace OMA.P_mo_245559

private lemma transport_zero {B : DeltaSet} (L : LocalSystem B) (e : B.simplex 1) :
    letI := L.instGroup
    L.transport e 0 = 0 := by
  let := L.instGroup
  have h := L.transport_add e 0 0
  rw [add_zero] at h
  have h2 := congrArg (fun z => z - L.transport e 0) h
  simp only [add_sub_cancel_right, sub_self] at h2
  exact h2.symm

private lemma transport_neg {B : DeltaSet} (L : LocalSystem B) (e : B.simplex 1) (x : L.Fiber) :
    letI := L.instGroup
    L.transport e (-x) = -L.transport e x := by
  let := L.instGroup
  have h := L.transport_add e (-x) x
  rw [neg_add_cancel, transport_zero L e] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma transport_sub {B : DeltaSet} (L : LocalSystem B) (e : B.simplex 1) (x y : L.Fiber) :
    letI := L.instGroup
    L.transport e (x - y) = L.transport e x - L.transport e y := by
  let := L.instGroup
  rw [sub_eq_add_neg, L.transport_add, transport_neg, ← sub_eq_add_neg]

private lemma altSign_zero {M : Type} [AddCommGroup M] (i : Nat) :
    altSign i (0 : M) = 0 := by
  unfold altSign
  split
  · rfl
  · exact neg_zero

private lemma altSign_neg {M : Type} [AddCommGroup M] (i : Nat) (x : M) :
    altSign i (-x) = -altSign i x := by
  unfold altSign
  split
  · rfl
  · rfl

private lemma altSign_add {M : Type} [AddCommGroup M] (i : Nat) (x y : M) :
    altSign i (x + y) = altSign i x + altSign i y := by
  unfold altSign
  split
  · rfl
  · exact neg_add x y

private lemma altSign_sub {M : Type} [AddCommGroup M] (i : Nat) (x y : M) :
    altSign i (x - y) = altSign i x - altSign i y := by
  rw [sub_eq_add_neg, altSign_add, altSign_neg, ← sub_eq_add_neg]

private lemma altSign_succ {M : Type} [AddCommGroup M] (i : Nat) (x : M) :
    altSign (i + 1) x = -altSign i x := by
  unfold altSign
  by_cases h : i % 2 = 0
  · have h1 : (i + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, neg_neg]

private lemma altSign_altSign {M : Type} [AddCommGroup M] (i j : Nat) (x : M) :
    altSign i (altSign j x) = altSign (i + j) x := by
  unfold altSign
  by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
  · have hij : (i + j) % 2 = 0 := by omega
    rw [if_pos hi, if_pos hj, if_pos hij]
  · have hij : (i + j) % 2 ≠ 0 := by omega
    rw [if_pos hi, if_neg hj, if_neg hij]
  · have hij : (i + j) % 2 ≠ 0 := by omega
    rw [if_neg hi, if_pos hj, if_neg hij]
  · have hij : (i + j) % 2 = 0 := by omega
    rw [if_neg hi, if_neg hj, if_pos hij, neg_neg]

private lemma altSign_self {M : Type} [AddCommGroup M] (i : Nat) (x : M) :
    altSign i (altSign i x) = x := by
  unfold altSign
  split
  · rfl
  · exact neg_neg x

private lemma transport_altSign {B : DeltaSet} (L : LocalSystem B) (e : B.simplex 1)
    (i : Nat) (x : L.Fiber) :
    letI := L.instGroup
    L.transport e (altSign i x) = altSign i (L.transport e x) := by
  let := L.instGroup
  unfold altSign
  split
  · rfl
  · exact transport_neg L e x

private lemma finSum_zero {M : Type} [AddCommGroup M] {n : Nat} (f : Fin n → M)
    (hf : ∀ i, f i = 0) : finSum f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih (fun i => f i.castSucc) (fun i => hf i.castSucc),
      hf (Fin.last n), add_zero]

private lemma finSum_add {M : Type} [AddCommGroup M] {n : Nat} (f g : Fin n → M) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => exact (add_zero 0).symm
  | succ n ih =>
    simp only [finSum, ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [add_assoc, add_assoc, add_left_comm (f (Fin.last n))]

private lemma finSum_neg {M : Type} [AddCommGroup M] {n : Nat} (f : Fin n → M) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => exact neg_zero.symm
  | succ n ih =>
    simp only [finSum, ih (fun i => f i.castSucc), neg_add]

private lemma finSum_sub {M : Type} [AddCommGroup M] {n : Nat} (f g : Fin n → M) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  have h : (fun i => f i - g i) = fun i => f i + (-g i) := by
    funext i; exact sub_eq_add_neg _ _
  rw [h, finSum_add, finSum_neg, ← sub_eq_add_neg]

private lemma finSum_altSign {M : Type} [AddCommGroup M] {n : Nat} (k : Nat) (f : Fin n → M) :
    finSum (fun i => altSign k (f i)) = altSign k (finSum f) := by
  unfold altSign
  split
  · rfl
  · exact finSum_neg f

private lemma transport_finSum {B : DeltaSet} (L : LocalSystem B) (e : B.simplex 1)
    {n : Nat} (f : Fin n → L.Fiber) :
    letI := L.instGroup
    L.transport e (finSum f) = finSum (fun i => L.transport e (f i)) := by
  let := L.instGroup
  induction n with
  | zero => exact transport_zero L e
  | succ n ih =>
    simp only [finSum, L.transport_add, ih (fun i => f i.castSucc)]

private lemma finSum_succ_zero {M : Type} [AddCommGroup M] {n : Nat} (f : Fin (n + 1) → M) :
    finSum f = f 0 + finSum (fun i : Fin n => f i.succ) := by
  induction n with
  | zero =>
    simp only [finSum, zero_add, add_zero]
    rfl
  | succ n ih =>
    change finSum (fun i : Fin (n + 1) => f i.castSucc) + f (Fin.last (n + 1)) =
      f 0 + (finSum (fun i : Fin n => f i.castSucc.succ) + f (Fin.last n).succ)
    rw [ih (fun i => f i.castSucc), add_assoc]
    rfl

private lemma finSum_single_last {M : Type} [AddCommGroup M] {n : Nat} (x : M) :
    finSum (fun i : Fin (n + 1) => if i = Fin.last n then x else 0) = x := by
  simp only [finSum, ite_true]
  rw [finSum_zero (fun i : Fin n => if i.castSucc = Fin.last n then x else 0)]
  · exact zero_add x
  · intro i
    have hne : i.castSucc ≠ Fin.last n := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    rw [if_neg hne]

private lemma leadEdge_face_ge2 (B : DeltaSet) :
    ∀ {k : Nat} (τ : B.simplex (k + 2)) (i : Fin (k + 3)),
      2 ≤ i.val → leadEdge B (B.face i τ) = leadEdge B τ
  | 0, τ, i, hi => by
    have hi2 : i = Fin.last 2 := by
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    rw [hi2]
    rfl
  | k + 1, τ, i, hi => by
    by_cases hlast : i = Fin.last (k + 3)
    · rw [hlast]; rfl
    · have hlt : i.val < k + 3 := by
        have h1 := i.isLt
        have h2 : i.val ≠ k + 3 := fun h => hlast (Fin.ext h)
        omega
      let i' : Fin (k + 3) := ⟨i.val, hlt⟩
      have hi_eq : i = i'.castSucc := Fin.ext rfl
      rw [hi_eq]
      change leadEdge B (B.face (Fin.last (k + 2)) (B.face i'.castSucc τ)) =
        leadEdge B (B.face (Fin.last (k + 3)) τ)
      have hff := B.face_face i' (Fin.last (k + 2)) (by simp [i']; omega) τ
      have hsucc : (Fin.last (k + 2)).succ = Fin.last (k + 3) := rfl
      rw [hsucc] at hff
      rw [← hff]
      exact leadEdge_face_ge2 B (B.face (Fin.last (k + 3)) τ) i' hi

private def leadTwo (B : DeltaSet) : {k : Nat} → B.simplex (k + 2) → B.simplex 2
  | 0, τ => τ
  | k + 1, τ => leadTwo B (B.face (Fin.last (k + 3)) τ)

private lemma leadEdge_eq_face2_leadTwo (B : DeltaSet) :
    ∀ {k : Nat} (τ : B.simplex (k + 2)),
      leadEdge B τ = B.face ⟨2, by omega⟩ (leadTwo B τ)
  | 0, _ => rfl
  | k + 1, τ => leadEdge_eq_face2_leadTwo B (B.face (Fin.last (k + 3)) τ)

private lemma leadEdge_face0_eq_face0_leadTwo (B : DeltaSet) :
    ∀ {k : Nat} (τ : B.simplex (k + 2)),
      leadEdge B (B.face 0 τ) = B.face ⟨0, by omega⟩ (leadTwo B τ)
  | 0, _ => rfl
  | k + 1, τ => by
    change leadEdge B (B.face (Fin.last (k + 2)) (B.face (0 : Fin (k + 3)).castSucc τ)) =
      B.face ⟨0, by omega⟩ (leadTwo B (B.face (Fin.last (k + 3)) τ))
    have hff := B.face_face (0 : Fin (k + 3)) (Fin.last (k + 2)) (Nat.zero_le _) τ
    have hsucc : (Fin.last (k + 2)).succ = Fin.last (k + 3) := rfl
    rw [hsucc] at hff
    rw [← hff]
    exact leadEdge_face0_eq_face0_leadTwo B (B.face (Fin.last (k + 3)) τ)

private lemma leadEdge_face1_eq_face1_leadTwo (B : DeltaSet) :
    ∀ {k : Nat} (τ : B.simplex (k + 2)),
      leadEdge B (B.face ⟨1, by omega⟩ τ) = B.face ⟨1, by omega⟩ (leadTwo B τ)
  | 0, _ => rfl
  | k + 1, τ => by
    change leadEdge B (B.face (Fin.last (k + 2)) (B.face (⟨1, by omega⟩ : Fin (k + 3)).castSucc τ)) =
      B.face ⟨1, by omega⟩ (leadTwo B (B.face (Fin.last (k + 3)) τ))
    have hff := B.face_face (⟨1, by omega⟩ : Fin (k + 3)) (Fin.last (k + 2)) (by simp) τ
    have hsucc : (Fin.last (k + 2)).succ = Fin.last (k + 3) := rfl
    rw [hsucc] at hff
    rw [← hff]
    exact leadEdge_face1_eq_face1_leadTwo B (B.face (Fin.last (k + 3)) τ)

private lemma transport_leadEdge_cocycle (B : DeltaSet) (L : LocalSystem B) {k : Nat}
    (τ : B.simplex (k + 2)) (m : L.Fiber) :
    L.transport (leadEdge B τ) (L.transport (leadEdge B (B.face 0 τ)) m) =
      L.transport (leadEdge B (B.face ⟨1, by omega⟩ τ)) m := by
  rw [leadEdge_eq_face2_leadTwo, leadEdge_face0_eq_face0_leadTwo, leadEdge_face1_eq_face1_leadTwo]
  exact L.transport_cocycle (leadTwo B τ) m

private lemma alt_double_sum_zero {M : Type} [AddCommGroup M] :
    ∀ {n : Nat} (g : Fin (n + 1) → Fin n → M),
      (∀ (i j : Fin n), i.val ≤ j.val → g j.succ i = g i.castSucc j) →
      finSum (fun i : Fin (n + 1) => finSum (fun j : Fin n => altSign (i.val + j.val) (g i j))) = 0
  | 0, _, _ => by
    simp only [finSum, zero_add]
  | n + 1, g, hsym => by
    change finSum (fun i : Fin (n + 1) =>
        finSum (fun j : Fin n => altSign (i.castSucc.val + j.castSucc.val) (g i.castSucc j.castSucc)) +
        altSign (i.castSucc.val + (Fin.last n).val) (g i.castSucc (Fin.last n))) +
      (finSum (fun j : Fin n =>
        altSign ((Fin.last (n + 1)).val + j.castSucc.val) (g (Fin.last (n + 1)) j.castSucc)) +
        altSign ((Fin.last (n + 1)).val + (Fin.last n).val) (g (Fin.last (n + 1)) (Fin.last n))) = 0
    have hsplit : finSum (fun i : Fin (n + 1) =>
        finSum (fun j : Fin n => altSign (i.castSucc.val + j.castSucc.val) (g i.castSucc j.castSucc)) +
        altSign (i.castSucc.val + (Fin.last n).val) (g i.castSucc (Fin.last n))) =
      finSum (fun i : Fin (n + 1) =>
        finSum (fun j : Fin n => altSign (i.val + j.val) (g i.castSucc j.castSucc))) +
      finSum (fun i : Fin (n + 1) =>
        altSign (i.val + n) (g i.castSucc (Fin.last n))) :=
      finSum_add _ _
    rw [hsplit]
    have hih : finSum (fun i : Fin (n + 1) =>
        finSum (fun j : Fin n => altSign (i.val + j.val) (g i.castSucc j.castSucc))) = 0 :=
      alt_double_sum_zero (fun i j => g i.castSucc j.castSucc) (fun i j hij => by
        have h := hsym i.castSucc j.castSucc hij
        exact h)
    rw [hih, zero_add]
    have hlast : finSum (fun j : Fin (n + 1) =>
        altSign ((Fin.last (n + 1)).val + j.val) (g (Fin.last (n + 1)) j)) =
      -finSum (fun i : Fin (n + 1) => altSign (i.val + n) (g i.castSucc (Fin.last n))) := by
      rw [← finSum_neg]
      congr 1
      funext r
      have hr : r.val ≤ (Fin.last n).val := Nat.le_of_lt_succ r.isLt
      have hsym_r := hsym r (Fin.last n) hr
      have hlast_eq : (Fin.last n).succ = Fin.last (n + 1) := rfl
      rw [hlast_eq] at hsym_r
      rw [hsym_r]
      have hidx : (Fin.last (n + 1)).val + r.val = (r.val + n) + 1 := by
        simp only [Fin.val_last]
        omega
      rw [hidx, altSign_succ]
    have hlast_split : finSum (fun j : Fin n =>
        altSign ((Fin.last (n + 1)).val + j.castSucc.val) (g (Fin.last (n + 1)) j.castSucc)) +
      altSign ((Fin.last (n + 1)).val + (Fin.last n).val) (g (Fin.last (n + 1)) (Fin.last n)) =
      finSum (fun j : Fin (n + 1) =>
        altSign ((Fin.last (n + 1)).val + j.val) (g (Fin.last (n + 1)) j)) := rfl
    rw [hlast_split, hlast, add_neg_cancel]

private theorem part1_coboundary_sq (B : DeltaSet) (L : LocalSystem B) (k : Nat)
    (c : B.simplex k → L.Fiber) (τ : B.simplex (k + 2)) :
    coboundary L (coboundary L c) τ = @OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0 := by
  let := L.instGroup
  unfold coboundary faceBoundarySum
  dsimp only
  rw [L.transport_add, transport_finSum]
  rw [finSum_succ_zero (fun i : Fin (k + 2) =>
    altSign (i.val + 1)
      (L.transport (leadEdge B (B.face i.succ τ)) (c (B.face 0 (B.face i.succ τ))) +
       finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face i.succ τ))))))]
  have h1 : altSign ((0 : Fin (k + 2)).val + 1)
      (L.transport (leadEdge B (B.face (0 : Fin (k + 2)).succ τ)) (c (B.face 0 (B.face (0 : Fin (k + 2)).succ τ))) +
       finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face (0 : Fin (k + 2)).succ τ))))) =
    -L.transport (leadEdge B (B.face ⟨1, by omega⟩ τ)) (c (B.face 0 (B.face 0 τ))) +
    finSum (fun j : Fin (k + 1) => altSign (0 + j.val) (c (B.face j.succ (B.face (0 : Fin (k + 2)).succ τ)))) := by
    rw [altSign_add]
    congr 1
    · have hff := B.face_face (0 : Fin (k + 2)) (0 : Fin (k + 2)) (Nat.le_refl _) τ
      have h0s : (0 : Fin (k + 2)).succ = ⟨1, by omega⟩ := rfl
      rw [h0s]
      change altSign 1 (L.transport (leadEdge B (B.face ⟨1, by omega⟩ τ)) (c (B.face 0 (B.face (0 : Fin (k + 2)).succ τ)))) = _
      rw [hff]
      rfl
    · rw [← finSum_altSign]
      congr 1
      funext j
      rw [altSign_altSign]
      simp only [Fin.val_zero]
      unfold altSign
      by_cases hj : j.val % 2 = 0
      · have h1' : (0 + 1 + (j.val + 1)) % 2 = 0 := by omega
        have h2' : (0 + j.val) % 2 = 0 := by omega
        rw [if_pos h1', if_pos h2']
      · have h1' : (0 + 1 + (j.val + 1)) % 2 ≠ 0 := by omega
        have h2' : (0 + j.val) % 2 ≠ 0 := by omega
        rw [if_neg h1', if_neg h2']
  rw [h1]
  have h2 : finSum (fun i : Fin (k + 1) =>
      altSign (i.succ.val + 1)
        (L.transport (leadEdge B (B.face i.succ.succ τ)) (c (B.face 0 (B.face i.succ.succ τ))) +
         finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face i.succ.succ τ)))))) =
    finSum (fun i : Fin (k + 1) =>
      altSign (i.val + 2) (L.transport (leadEdge B (B.face i.succ.succ τ)) (c (B.face 0 (B.face i.succ.succ τ))))) +
    finSum (fun i : Fin (k + 1) =>
      finSum (fun j : Fin (k + 1) => altSign (i.succ.val + j.val) (c (B.face j.succ (B.face i.succ.succ τ))))) := by
    have hsplit : (fun i : Fin (k + 1) =>
        altSign (i.succ.val + 1)
          (L.transport (leadEdge B (B.face i.succ.succ τ)) (c (B.face 0 (B.face i.succ.succ τ))) +
           finSum (fun j : Fin (k + 1) => altSign (j.val + 1) (c (B.face j.succ (B.face i.succ.succ τ)))))) =
      fun i : Fin (k + 1) =>
        altSign (i.val + 2) (L.transport (leadEdge B (B.face i.succ.succ τ)) (c (B.face 0 (B.face i.succ.succ τ)))) +
        finSum (fun j : Fin (k + 1) => altSign (i.succ.val + j.val) (c (B.face j.succ (B.face i.succ.succ τ)))) := by
      funext i
      rw [altSign_add]
      congr 1
      rw [← finSum_altSign]
      congr 1
      funext j
      rw [altSign_altSign]
      unfold altSign
      by_cases hij : (i.succ.val + j.val) % 2 = 0
      · have h' : (i.succ.val + 1 + (j.val + 1)) % 2 = 0 := by omega
        rw [if_pos h', if_pos hij]
      · have h' : (i.succ.val + 1 + (j.val + 1)) % 2 ≠ 0 := by omega
        rw [if_neg h', if_neg hij]
    rw [hsplit, finSum_add]
  rw [h2]
  -- Cancel (0, 0) against (1, 0)
  have hc01 : L.transport (leadEdge B τ) (L.transport (leadEdge B (B.face 0 τ)) (c (B.face 0 (B.face 0 τ)))) +
      (-L.transport (leadEdge B (B.face ⟨1, by omega⟩ τ)) (c (B.face 0 (B.face 0 τ)))) = 0 := by
    rw [transport_leadEdge_cocycle B L τ, add_neg_cancel]
  -- Cancel (0, j+1) against (r+2, 0)
  have hc0r : finSum (fun j : Fin (k + 1) => L.transport (leadEdge B τ) (altSign (j.val + 1) (c (B.face j.succ (B.face 0 τ))))) +
      finSum (fun i : Fin (k + 1) => altSign (i.val + 2) (L.transport (leadEdge B (B.face i.succ.succ τ)) (c (B.face 0 (B.face i.succ.succ τ))))) = 0 := by
    rw [← finSum_add]
    apply finSum_zero
    intro r
    rw [transport_altSign]
    have hle : 2 ≤ r.succ.succ.val := by simp
    rw [leadEdge_face_ge2 B τ r.succ.succ hle]
    have hff := B.face_face (0 : Fin (k + 2)) r.succ (Nat.zero_le _) τ
    have h0c : (0 : Fin (k + 2)).castSucc = 0 := rfl
    rw [h0c] at hff
    rw [hff]
    have hsign : altSign (r.val + 2) (L.transport (leadEdge B τ) (c (B.face r.succ (B.face 0 τ)))) =
        -altSign (r.val + 1) (L.transport (leadEdge B τ) (c (B.face r.succ (B.face 0 τ)))) :=
      altSign_succ (r.val + 1) _
    rw [hsign, add_neg_cancel]
  -- Cancel the remaining (i+1, j+1) double sum
  have hdbl : finSum (fun j : Fin (k + 1) => altSign (0 + j.val) (c (B.face j.succ (B.face (0 : Fin (k + 2)).succ τ)))) +
      finSum (fun i : Fin (k + 1) =>
        finSum (fun j : Fin (k + 1) => altSign (i.succ.val + j.val) (c (B.face j.succ (B.face i.succ.succ τ))))) = 0 := by
    have h := alt_double_sum_zero (fun (i : Fin (k + 2)) (j : Fin (k + 1)) =>
      c (B.face j.succ (B.face i.succ τ))) (fun i j hij => by
        have hff := B.face_face i.succ j.succ (Nat.succ_le_succ hij) τ
        exact congrArg c hff)
    rw [finSum_succ_zero] at h
    exact h
  -- Reassociate the 6 terms into 3 cancelling pairs
  let A := L.transport (leadEdge B τ) (L.transport (leadEdge B (B.face 0 τ)) (c (B.face 0 (B.face 0 τ))))
  let B1 := finSum (fun j : Fin (k + 1) => L.transport (leadEdge B τ) (altSign (j.val + 1) (c (B.face j.succ (B.face 0 τ)))))
  let C := -L.transport (leadEdge B (B.face ⟨1, by omega⟩ τ)) (c (B.face 0 (B.face 0 τ)))
  let D := finSum (fun j : Fin (k + 1) => altSign (0 + j.val) (c (B.face j.succ (B.face (0 : Fin (k + 2)).succ τ))))
  let E := finSum (fun i : Fin (k + 1) => altSign (i.val + 2) (L.transport (leadEdge B (B.face i.succ.succ τ)) (c (B.face 0 (B.face i.succ.succ τ)))))
  let F := finSum (fun i : Fin (k + 1) => finSum (fun j : Fin (k + 1) => altSign (i.succ.val + j.val) (c (B.face j.succ (B.face i.succ.succ τ)))))
  change (A + B1) + ((C + D) + (E + F)) = 0
  have hre : (A + B1) + ((C + D) + (E + F)) = (A + C) + (B1 + E) + (D + F) := by
    rw [add_add_add_comm C D E F, ← add_assoc, add_add_add_comm A B1 C E]
  rw [hre, hc01, hc0r, hdbl, add_zero, add_zero]

private lemma coboundary_sub {B : DeltaSet} (L : LocalSystem B) {k : Nat}
    (c₁ c₂ : B.simplex k → L.Fiber) (σ : B.simplex (k + 1)) :
    letI := L.instGroup
    coboundary L (fun α => c₁ α - c₂ α) σ = coboundary L c₁ σ - coboundary L c₂ σ := by
  let := L.instGroup
  unfold coboundary faceBoundarySum
  rw [transport_sub]
  have hf : (fun i : Fin (k + 1) => altSign (i.val + 1) (c₁ (B.face i.succ σ) - c₂ (B.face i.succ σ))) =
      fun i : Fin (k + 1) => altSign (i.val + 1) (c₁ (B.face i.succ σ)) - altSign (i.val + 1) (c₂ (B.face i.succ σ)) := by
    funext i; exact altSign_sub _ _ _
  rw [hf, finSum_sub]
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_add_add_comm]

private lemma coboundary_neg {B : DeltaSet} (L : LocalSystem B) {k : Nat}
    (c : B.simplex k → L.Fiber) (σ : B.simplex (k + 1)) :
    letI := L.instGroup
    coboundary L (fun α => -c α) σ = -coboundary L c σ := by
  let := L.instGroup
  unfold coboundary faceBoundarySum
  rw [transport_neg]
  have hf : (fun i : Fin (k + 1) => altSign (i.val + 1) (-c (B.face i.succ σ))) =
      fun i : Fin (k + 1) => -altSign (i.val + 1) (c (B.face i.succ σ)) := by
    funext i; exact altSign_neg _ _
  rw [hf, finSum_neg, neg_add]

private theorem part2_difference_and_indep (B : DeltaSet) (L : LocalSystem B) (q : Nat)
    (E : TwistedFibration B L q)
    (hsq : ∀ (c : B.simplex q → L.Fiber) (τ : B.simplex (q + 2)),
      coboundary L (coboundary L c) τ = @OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0)
    (s₀ s₁ : SectionQ E) :
    (∀ σ : B.simplex (q + 1),
      @HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub)
        ((obstructionCocycle E s₁ hsq).val σ) ((obstructionCocycle E s₀ hsq).val σ) =
        coboundary L (fun α => @HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub) (s₀.sec α) (s₁.sec α)) σ) ∧
    Quotient.mk (cohomSetoid L q) (obstructionCocycle E s₀ hsq) = primaryObstruction E ∧
    Quotient.mk (cohomSetoid L q) (obstructionCocycle E (zeroSection E) hsq) = primaryObstruction E := by
  let := L.instGroup
  refine ⟨?_, ?_, ?_⟩
  · intro σ
    show (E.twist.val σ - coboundary L s₁.sec σ) - (E.twist.val σ - coboundary L s₀.sec σ) =
      coboundary L (fun α => s₀.sec α - s₁.sec α) σ
    rw [coboundary_sub]
    rw [sub_sub_sub_cancel_left]
  · apply Quotient.sound
    refine ⟨fun α => -s₀.sec α, fun σ => ?_⟩
    show (E.twist.val σ - coboundary L s₀.sec σ) - E.twist.val σ = coboundary L (fun α => -s₀.sec α) σ
    rw [coboundary_neg]
    rw [sub_sub_cancel_left]
  · apply Quotient.sound
    refine ⟨fun α => -(zeroSection E).sec α, fun σ => ?_⟩
    show (E.twist.val σ - coboundary L (zeroSection E).sec σ) - E.twist.val σ =
      coboundary L (fun α => -(zeroSection E).sec α) σ
    rw [coboundary_neg]
    rw [sub_sub_cancel_left]

private theorem part3_extension_iff (B : DeltaSet) (L : LocalSystem B) (q : Nat)
    (E : TwistedFibration B L q) :
    Nonempty (SectionQ1 E) ↔ primaryObstruction E = zeroCohomology L q := by
  let := L.instGroup
  constructor
  · rintro ⟨s⟩
    apply Quotient.sound
    refine ⟨s.sec, fun σ => ?_⟩
    show E.twist.val σ - 0 = coboundary L s.sec σ
    rw [sub_zero]
    unfold coboundary
    have hf : (fun i : Fin (q + 2) => s.sec (B.face i σ)) = (s.lift σ).faces := by
      funext i; exact (s.lift_face σ i).symm
    rw [hf, (s.lift σ).filling]
  · intro h
    obtain ⟨d, hd⟩ := Quotient.exact h
    refine ⟨⟨d, fun σ => ⟨fun i => d (B.face i σ), ?_⟩, fun _ _ => rfl⟩⟩
    have hσ : E.twist.val σ - 0 = coboundary L d σ := hd σ
    rw [sub_zero] at hσ
    exact hσ.symm

private lemma map_leadEdge {B' B : DeltaSet} (g : DeltaMap B' B) :
    ∀ {m : Nat} (x : B'.simplex (m + 1)), g.map (leadEdge B' x) = leadEdge B (g.map x)
  | 0, _ => rfl
  | m + 1, x => by
    simp only [leadEdge, map_leadEdge g (B'.face (Fin.last (m + 2)) x), g.map_face]

private theorem part4_general_naturality (B' B : DeltaSet) (L' : LocalSystem B') (L : LocalSystem B)
    (q : Nat) (g : DeltaMap B' B) (E' : TwistedFibration B' L' q) (E : TwistedFibration B L q)
    (f : FiberPreservingMap E' E g) :
    pullbackCohom g L (primaryObstruction E) =
      pushforwardCohom f.fiberHom (primaryObstruction E') := by
  let := L'.instGroup
  let := L.instGroup
  let := (pullbackLocalSystem g L).instGroup
  apply Quotient.sound
  refine ⟨fun α' => f.mapQ α' (@OfNat.ofNat _ 0 L'.instGroup.toZero.toOfNat0), fun σ' => ?_⟩
  -- Construct a filling simplex x over σ' with only the last face nonzero
  let zero' : L'.Fiber := @OfNat.ofNat _ 0 L'.instGroup.toZero.toOfNat0
  let xFaces : Fin (q + 2) → L'.Fiber :=
    fun i => if i = Fin.last (q + 1) then altSign (q + 1) (E'.twist.val σ') else zero'
  have hxFill : faceBoundarySum L' σ' xFaces = E'.twist.val σ' := by
    unfold faceBoundarySum
    have h0 : xFaces 0 = zero' := by
      change (if (0 : Fin (q + 2)) = Fin.last (q + 1) then _ else zero') = zero'
      have hne : (0 : Fin (q + 2)) ≠ Fin.last (q + 1) := by
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv
      rw [if_neg hne]
    rw [h0, transport_zero L', zero_add]
    have hf : (fun i : Fin (q + 1) => altSign (i.val + 1) (xFaces i.succ)) =
        fun i : Fin (q + 1) => if i = Fin.last q then E'.twist.val σ' else zero' := by
      funext i
      by_cases hi : i = Fin.last q
      · subst hi
        have hlast : (Fin.last q).succ = Fin.last (q + 1) := rfl
        simp only [xFaces, hlast, ite_true, Fin.val_last]
        exact altSign_self (q + 1) (E'.twist.val σ')
      · have hne : i.succ ≠ Fin.last (q + 1) := by
          intro heq
          apply hi
          apply Fin.ext
          have hv := congrArg Fin.val heq
          simp only [Fin.val_succ, Fin.val_last] at hv ⊢
          omega
        simp only [xFaces, if_neg hne, if_neg hi]
        exact altSign_zero (i.val + 1)
    rw [hf, finSum_single_last]
  let x : TotalSimplexQ1 E' σ' := ⟨xFaces, hxFill⟩
  have hmapFill : faceBoundarySum L (g.map σ') (f.mapQ1 σ' x).faces = E.twist.val (g.map σ') :=
    (f.mapQ1 σ' x).filling
  -- Express (f.mapQ1 σ' x).faces i as f.fiberHom.toFun (xFaces i) + f.mapQ (B'.face i σ') zero'
  have hface_eq : ∀ i : Fin (q + 2),
      (f.mapQ1 σ' x).faces i =
        @HAdd.hAdd _ _ _ (@instHAdd _ L.instGroup.toAdd)
          (f.fiberHom.toFun (xFaces i)) (f.mapQ (B'.face i σ') zero') := by
    intro i
    rw [f.face_comm σ' x i]
    have heq := f.fiber_equivariant (B'.face i σ') (xFaces i)
    exact eq_add_of_sub_eq heq
  -- Helper: f.fiberHom.toFun preserves 0, neg, altSign, finSum
  have hhom_zero : f.fiberHom.toFun zero' = @OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0 := by
    have h := f.fiberHom.map_add zero' zero'
    rw [add_zero] at h
    have h2 := congrArg (fun z => @HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub) z (f.fiberHom.toFun zero')) h
    change f.fiberHom.toFun zero' - f.fiberHom.toFun zero' =
      (f.fiberHom.toFun zero' + f.fiberHom.toFun zero') - f.fiberHom.toFun zero' at h2
    simp only [add_sub_cancel_right, sub_self] at h2
    exact h2.symm
  have hhom_neg : ∀ z : L'.Fiber,
      f.fiberHom.toFun (@Neg.neg _ L'.instGroup.toNeg z) =
        @Neg.neg _ L.instGroup.toNeg (f.fiberHom.toFun z) := by
    intro z
    have h := f.fiberHom.map_add (@Neg.neg _ L'.instGroup.toNeg z) z
    rw [neg_add_cancel, hhom_zero] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hhom_alt : ∀ (i : Nat) (z : L'.Fiber),
      f.fiberHom.toFun (altSign i z) = altSign i (f.fiberHom.toFun z) := by
    intro i z
    unfold altSign
    split
    · rfl
    · exact hhom_neg z
  have hhom_sum : ∀ {m : Nat} (h : Fin m → L'.Fiber),
      f.fiberHom.toFun (finSum h) = finSum (fun i => f.fiberHom.toFun (h i)) := by
    intro m
    induction m with
    | zero => intro _; exact hhom_zero
    | succ m ih =>
      intro h
      simp only [finSum, f.fiberHom.map_add, ih (fun i => h i.castSucc)]
  -- Expand hmapFill
  have hsplit_sum : faceBoundarySum L (g.map σ') (f.mapQ1 σ' x).faces =
      @HAdd.hAdd _ _ _ (@instHAdd _ L.instGroup.toAdd)
        (f.fiberHom.toFun (faceBoundarySum L' σ' xFaces))
        (coboundary (pullbackLocalSystem g L) (fun α' => f.mapQ α' zero') σ') := by
    unfold coboundary faceBoundarySum
    simp only [pullbackLocalSystem, hface_eq, L.transport_add, ← map_leadEdge g σ']
    have hf1 : (fun i : Fin (q + 1) =>
        altSign (i.val + 1)
          (@HAdd.hAdd _ _ _ (@instHAdd _ L.instGroup.toAdd)
            (f.fiberHom.toFun (xFaces i.succ)) (f.mapQ (B'.face i.succ σ') zero'))) =
      fun i : Fin (q + 1) =>
        @HAdd.hAdd _ _ _ (@instHAdd _ L.instGroup.toAdd)
          (altSign (i.val + 1) (f.fiberHom.toFun (xFaces i.succ)))
          (altSign (i.val + 1) (f.mapQ (B'.face i.succ σ') zero')) := by
      funext i; exact altSign_add _ _ _
    rw [hf1, finSum_add, f.fiberHom.map_add, f.fiberHom.equivariant, hhom_sum]
    simp only [pullbackLocalSystem]
    have hf2 : (fun i : Fin (q + 1) => f.fiberHom.toFun (altSign (i.val + 1) (xFaces i.succ))) =
        fun i : Fin (q + 1) => altSign (i.val + 1) (f.fiberHom.toFun (xFaces i.succ)) := by
      funext i; exact hhom_alt _ _
    rw [hf2]
    exact add_add_add_comm _ _ _ _
  rw [hxFill] at hsplit_sum
  have hmain : E.twist.val (g.map σ') =
      @HAdd.hAdd _ _ _ (@instHAdd _ L.instGroup.toAdd)
        (f.fiberHom.toFun (E'.twist.val σ'))
        (coboundary (pullbackLocalSystem g L) (fun α' => f.mapQ α' zero') σ') := by
    rw [← hmapFill, hsplit_sum]
  show @HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub)
    (E.twist.val (g.map σ')) (f.fiberHom.toFun (E'.twist.val σ')) =
    coboundary (pullbackLocalSystem g L) (fun α' => f.mapQ α' zero') σ'
  rw [hmain]
  exact @add_sub_cancel_left L.Fiber L.instGroup
    (f.fiberHom.toFun (E'.twist.val σ'))
    (coboundary (pullbackLocalSystem g L) (fun α' => f.mapQ α' zero') σ')

private theorem part5_same_base (B : DeltaSet) (L' L : LocalSystem B) (q : Nat)
    (E' : TwistedFibration B L' q) (E : TwistedFibration B L q)
    (f : FiberPreservingMap E' E (DeltaMap.id B)) :
    primaryObstruction E = pushforwardCohom f.fiberHom (primaryObstruction E') := by
  exact part4_general_naturality B B L' L q (DeltaMap.id B) E' E f

private theorem part6_pullback_fibration (B' B : DeltaSet) (L : LocalSystem B) (q : Nat)
    (g : DeltaMap B' B) (E : TwistedFibration B L q) :
    primaryObstruction (pullbackFibration g E) = pullbackCohom g L (primaryObstruction E) :=
  rfl

private theorem part7a_section_kills_pullback (B' B : DeltaSet) (L' : LocalSystem B')
    (L : LocalSystem B) (q : Nat) (g : DeltaMap B' B)
    (E' : TwistedFibration B' L' q) (E : TwistedFibration B L q)
    (f : FiberPreservingMap E' E g) (hs : Nonempty (SectionQ1 E')) :
    pullbackCohom g L (primaryObstruction E) = zeroCohomology (pullbackLocalSystem g L) q := by
  rw [part4_general_naturality B' B L' L q g E' E f]
  rw [(part3_extension_iff B' L' q E').mp hs]
  apply Quotient.sound
  let := L'.instGroup
  let := L.instGroup
  let := (pullbackLocalSystem g L).instGroup
  let zero' : L'.Fiber := @OfNat.ofNat _ 0 L'.instGroup.toZero.toOfNat0
  have hhom_zero : f.fiberHom.toFun zero' = @OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0 := by
    have h := f.fiberHom.map_add zero' zero'
    rw [add_zero] at h
    have h2 := congrArg (fun z => @HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub) z (f.fiberHom.toFun zero')) h
    change f.fiberHom.toFun zero' - f.fiberHom.toFun zero' =
      (f.fiberHom.toFun zero' + f.fiberHom.toFun zero') - f.fiberHom.toFun zero' at h2
    simp only [add_sub_cancel_right, sub_self] at h2
    exact h2.symm
  refine ⟨fun _ => @OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0, fun σ' => ?_⟩
  show @HSub.hSub _ _ _ (@instHSub _ L.instGroup.toSub)
    (f.fiberHom.toFun zero') (@OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0) =
    coboundary (pullbackLocalSystem g L) (fun _ => @OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0) σ'
  rw [hhom_zero, sub_self]
  unfold coboundary faceBoundarySum
  dsimp only [pullbackLocalSystem]
  rw [transport_zero L]
  have hz : finSum (fun i : Fin (q + 1) => altSign (i.val + 1) (@OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0)) =
      @OfNat.ofNat _ 0 L.instGroup.toZero.toOfNat0 :=
    finSum_zero _ (fun i => altSign_zero (i.val + 1))
  change (0 : L.Fiber) = 0 + finSum (fun i : Fin (q + 1) => altSign (i.val + 1) (0 : L.Fiber))
  rw [hz, add_zero]

private theorem part7b_section_pushforward (B : DeltaSet) (L' L : LocalSystem B) (q : Nat)
    (E' : TwistedFibration B L' q) (E : TwistedFibration B L q)
    (f : FiberPreservingMap E' E (DeltaMap.id B)) (hs : Nonempty (SectionQ1 E')) :
    Nonempty (SectionQ1 E) := by
  rw [part3_extension_iff B L q E]
  exact part7a_section_kills_pullback B B L' L q (DeltaMap.id B) E' E f hs

end OMA.P_mo_245559

theorem OMA.solution : type_of% @OMA.S_mo_245559.main :=
  ⟨OMA.P_mo_245559.part1_coboundary_sq,
   OMA.P_mo_245559.part2_difference_and_indep,
   OMA.P_mo_245559.part3_extension_iff,
   OMA.P_mo_245559.part4_general_naturality,
   OMA.P_mo_245559.part5_same_base,
   OMA.P_mo_245559.part6_pullback_fibration,
   OMA.P_mo_245559.part7a_section_kills_pullback,
   OMA.P_mo_245559.part7b_section_pushforward⟩
