import OMAStatements.S_mo_408126

namespace OMA.S_mo_408126

universe u v w

/-! ### General Alternating Double-Sum Cancellation Lemma -/

private lemma altSign_zero {M : Type v} [AddCommGroup M] (x : M) : altSign 0 x = x := rfl

private lemma altSign_succ {M : Type v} [AddCommGroup M] (k : Nat) (x : M) :
    altSign (k + 1) x = -altSign k x := by
  unfold altSign
  cases Nat.mod_two_eq_zero_or_one k with
  | inl h =>
    have h1 : (k + 1) % 2 = 1 := by omega
    simp [h, h1]
  | inr h =>
    have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]

private lemma altSign_add {M : Type v} [AddCommGroup M] (k : Nat) (x y : M) :
    altSign k (x + y) = altSign k x + altSign k y := by
  unfold altSign
  split
  · rfl
  · rw [neg_add]

private lemma altSign_neg {M : Type v} [AddCommGroup M] (k : Nat) (x : M) :
    altSign k (-x) = -altSign k x := by
  unfold altSign
  split
  · rfl
  · rfl

private lemma altSign_zero_val {M : Type v} [AddCommGroup M] (k : Nat) :
    altSign k (0 : M) = 0 := by
  unfold altSign
  split
  · rfl
  · exact neg_zero

private lemma sumFin_add {M : Type v} [AddCommGroup M] :
    ∀ (n : Nat) (f g : Fin n → M), sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => (add_zero 0).symm
  | n + 1, f, g => by
    dsimp only [sumFin]
    rw [sumFin_add n]
    simp only [add_assoc]
    congr 1
    rw [← add_assoc, add_comm (sumFin n (fun i => g i.castSucc)), add_assoc]

private lemma sumFin_neg {M : Type v} [AddCommGroup M] :
    ∀ (n : Nat) (f : Fin n → M), sumFin n (fun i => -f i) = -sumFin n f
  | 0, _ => neg_zero.symm
  | n + 1, f => by
    dsimp only [sumFin]
    rw [sumFin_neg n, neg_add]

private lemma sumFin_altSign {M : Type v} [AddCommGroup M] (k : Nat) (n : Nat) (f : Fin n → M) :
    altSign k (sumFin n f) = sumFin n (fun i => altSign k (f i)) := by
  unfold altSign
  split
  · rfl
  · exact (sumFin_neg n f).symm

private lemma sumFin_comm {M : Type v} [AddCommGroup M] :
    ∀ (m n : Nat) (F : Fin m → Fin n → M),
      sumFin m (fun i => sumFin n (fun j => F i j)) =
      sumFin n (fun j => sumFin m (fun i => F i j))
  | 0, n, _ => by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (0 : M) = sumFin n (fun _ => 0) + 0
      rw [add_zero]
      exact ih (fun _ _ => 0)
  | m + 1, n, F => by
    dsimp only [sumFin]
    rw [sumFin_comm m n (fun i j => F i.castSucc j), ← sumFin_add]

private lemma sumFin_succ_first {M : Type v} [AddCommGroup M] :
    ∀ (n : Nat) (f : Fin (n + 1) → M),
      sumFin (n + 1) f = f ⟨0, Nat.succ_pos n⟩ + sumFin n (fun i => f i.succ)
  | 0, f => by dsimp only [sumFin]; rw [zero_add, add_zero]; rfl
  | n + 1, f => by
    change sumFin (n + 1) (fun i => f i.castSucc) + f (Fin.last (n + 1)) =
      f ⟨0, Nat.succ_pos (n + 1)⟩ + (sumFin n (fun i => f i.succ.castSucc) + f (Fin.last (n + 1)))
    rw [sumFin_succ_first n (fun i => f i.castSucc), add_assoc]
    rfl

/-- Simplicial double-sum cancellation: if `F j.succ i = F i.castSucc j` for all `i ≤ j`,
    then `∑_k (-1)^k ∑_l (-1)^l F k l = 0`. -/
private lemma simplicial_cancel {M : Type v} [AddCommGroup M] :
    ∀ (n : Nat) (F : Fin (n + 2) → Fin (n + 1) → M),
      (∀ (i j : Fin (n + 1)), i.val ≤ j.val → F j.succ i = F i.castSucc j) →
      sumFin (n + 2) (fun k => altSign k.val (sumFin (n + 1) (fun l => altSign l.val (F k l)))) = 0
  | 0, F, hF => by
    have h0 := hF ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ (Nat.le_refl 0)
    change (0 + altSign 0 (0 + altSign 0 (F ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_one⟩))) +
      altSign 1 (0 + altSign 0 (F ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩)) = 0
    rw [zero_add, zero_add, zero_add, altSign_zero, altSign_zero, altSign_succ, altSign_zero]
    have h0' : F ⟨1, by decide⟩ ⟨0, Nat.zero_lt_one⟩ = F ⟨0, Nat.zero_lt_two⟩ ⟨0, Nat.zero_lt_one⟩ := h0
    rw [h0', altSign_zero, add_neg_cancel]
  | n + 1, F, hF => by
    -- Peel off k = Fin.last (n + 2) and l = Fin.last (n + 1)
    change sumFin (n + 2) (fun k : Fin (n + 2) =>
        altSign k.val (sumFin (n + 1) (fun l => altSign l.val (F k.castSucc l.castSucc)) +
          altSign (n + 1) (F k.castSucc (Fin.last (n + 1))))) +
      altSign (n + 2) (sumFin (n + 1) (fun l => altSign l.val (F (Fin.last (n + 2)) l.castSucc)) +
        altSign (n + 1) (F (Fin.last (n + 2)) (Fin.last (n + 1)))) = 0
    -- Separate l = Fin.last (n + 1) in the inner sum of k < n + 2
    have hsplit :
        sumFin (n + 2) (fun k : Fin (n + 2) =>
          altSign k.val (sumFin (n + 1) (fun l => altSign l.val (F k.castSucc l.castSucc)) +
            altSign (n + 1) (F k.castSucc (Fin.last (n + 1))))) =
        sumFin (n + 2) (fun k : Fin (n + 2) =>
          altSign k.val (sumFin (n + 1) (fun l => altSign l.val (F k.castSucc l.castSucc)))) +
        sumFin (n + 2) (fun k : Fin (n + 2) =>
          altSign k.val (altSign (n + 1) (F k.castSucc (Fin.last (n + 1))))) := by
      rw [← sumFin_add]
      congr 1; funext k; exact altSign_add k.val _ _
    rw [hsplit]
    have hIH := simplicial_cancel n (fun k l => F k.castSucc l.castSucc) (fun i j hij => by
      have h := hF i.castSucc j.castSucc hij
      exact h)
    rw [hIH, zero_add]
    -- Now cancel the two remaining sums of length n + 2
    rw [altSign_add, sumFin_altSign]
    have hlast :
        altSign (n + 2) (altSign (n + 1) (F (Fin.last (n + 2)) (Fin.last (n + 1)))) =
        -altSign (n + 1) (altSign (n + 1) (F (Fin.last (n + 1)).castSucc (Fin.last (n + 1)))) := by
      have h := hF (Fin.last (n + 1)) (Fin.last (n + 1)) (Nat.le_refl _)
      have hsucc : (Fin.last (n + 1)).succ = Fin.last (n + 2) := rfl
      rw [hsucc] at h
      rw [h, altSign_succ]
    have hsum_cancel :
        sumFin (n + 1) (fun k : Fin (n + 1) =>
          altSign k.val (altSign (n + 1) (F k.castSucc.castSucc (Fin.last (n + 1))))) +
        sumFin (n + 1) (fun l : Fin (n + 1) =>
          altSign (n + 2) (altSign l.val (F (Fin.last (n + 2)) l.castSucc))) = 0 := by
      rw [← sumFin_add]
      have hzero : ∀ (k : Fin (n + 1)),
          altSign k.val (altSign (n + 1) (F k.castSucc.castSucc (Fin.last (n + 1)))) +
          altSign (n + 2) (altSign k.val (F (Fin.last (n + 2)) k.castSucc)) = 0 := by
        intro k
        have h := hF k.castSucc (Fin.last (n + 1)) (Nat.le_of_lt k.isLt)
        have hsucc : (Fin.last (n + 1)).succ = Fin.last (n + 2) := rfl
        rw [hsucc] at h
        rw [h]
        have hcomm : ∀ (a b : Nat) (x : M), altSign a (altSign b x) = altSign b (altSign a x) := by
          intro a b x; unfold altSign; split <;> split <;> rfl
        rw [altSign_succ (n + 1), hcomm (n + 1) k.val, add_neg_cancel]
      have hall : ∀ (m : Nat) (g : Fin m → M), (∀ i, g i = 0) → sumFin m g = 0 := by
        intro m g hg
        induction m with
        | zero => rfl
        | succ m ih => dsimp only [sumFin]; rw [ih _ (fun i => hg _), hg _, add_zero]
      exact hall (n + 1) _ hzero
    change (sumFin (n + 1) (fun k : Fin (n + 1) =>
        altSign k.val (altSign (n + 1) (F k.castSucc.castSucc (Fin.last (n + 1))))) +
        altSign (n + 1) (altSign (n + 1) (F (Fin.last (n + 1)).castSucc (Fin.last (n + 1))))) +
      (sumFin (n + 1) (fun l : Fin (n + 1) =>
        altSign (n + 2) (altSign l.val (F (Fin.last (n + 2)) l.castSucc))) +
        altSign (n + 2) (altSign (n + 1) (F (Fin.last (n + 2)) (Fin.last (n + 1))))) = 0
    rw [hlast]
    have hrearr : ∀ (a b c d : M), a + b + (c + -b) = (a + c) + (b + -b) := by
      intro a b c d
      simp only [add_assoc]
      ac_rfl
    rw [hrearr _ _ _ (0 : M), hsum_cancel, add_neg_cancel, add_zero]

/-! ### Part 1: General-Degree Hochschild Cochain Complex -/

private def hFace {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
    (B : Bimodule A M) {q : Nat} (f : Cochain A M q)
    (a : Fin (q + 1) → A) (k : Fin (q + 2)) : M :=
  if h0 : k.val = 0 then
    B.lsmul (a ⟨0, Nat.succ_pos q⟩) (f (tailTuple a))
  else if hlast : k.val < q + 1 then
    f (mulFace a ⟨k.val - 1, by omega⟩)
  else
    B.rsmul (f (initTuple a)) (a (Fin.last q))

private lemma hochschildDiff_eq_sumFin {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
    (B : Bimodule A M) {q : Nat} (f : Cochain A M q) (a : Fin (q + 1) → A) :
    hochschildDiff B f a = sumFin (q + 2) (fun k => altSign k.val (hFace B f a k)) := by
  unfold hochschildDiff
  change _ = sumFin (q + 1) (fun k => altSign k.val (hFace B f a k.castSucc)) +
    altSign (q + 1) (hFace B f a (Fin.last (q + 1)))
  rw [sumFin_succ_first q (fun k => altSign k.val (hFace B f a k.castSucc))]
  congr 1
  · congr 1
    · congr 1; funext i
      have hne0 : i.succ.castSucc.val ≠ 0 := Nat.succ_ne_zero i.val
      have hlt : i.succ.castSucc.val < q + 1 := Nat.succ_lt_succ i.isLt
      simp [hFace, hne0, hlt]
  · simp [hFace]

private lemma bimod_lsmul_sumFin {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
    (B : Bimodule A M) (x : A) :
    ∀ (n : Nat) (g : Fin n → M), B.lsmul x (sumFin n g) = sumFin n (fun i => B.lsmul x (g i))
  | 0, _ => by
    dsimp only [sumFin]
    have h : B.lsmul x 0 + B.lsmul x 0 = B.lsmul x 0 + 0 := by
      rw [← B.lsmul_add, add_zero, add_zero]
    exact add_left_cancel h
  | n + 1, g => by
    dsimp only [sumFin]
    rw [B.lsmul_add, bimod_lsmul_sumFin B x n]

private lemma bimod_lsmul_altSign {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
    (B : Bimodule A M) (x : A) (k : Nat) (m : M) :
    B.lsmul x (altSign k m) = altSign k (B.lsmul x m) := by
  unfold altSign
  split
  · rfl
  · have h : B.lsmul x m + B.lsmul x (-m) = B.lsmul x m + -B.lsmul x m := by
      rw [← B.lsmul_add, add_neg_cancel, add_neg_cancel]
      have h0 : B.lsmul x 0 + B.lsmul x 0 = B.lsmul x 0 + 0 := by
        rw [← B.lsmul_add, add_zero, add_zero]
      exact add_left_cancel h0
    exact add_left_cancel h

private lemma bimod_rsmul_sumFin {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
    (B : Bimodule A M) (x : A) :
    ∀ (n : Nat) (g : Fin n → M), B.rsmul (sumFin n g) x = sumFin n (fun i => B.rsmul (g i) x)
  | 0, _ => by
    dsimp only [sumFin]
    have h : B.rsmul 0 x + B.rsmul 0 x = B.rsmul 0 x + 0 := by
      rw [← B.rsmul_add, add_zero, add_zero]
    exact add_left_cancel h
  | n + 1, g => by
    dsimp only [sumFin]
    rw [B.rsmul_add, bimod_rsmul_sumFin B x n]

private lemma bimod_rsmul_altSign {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
    (B : Bimodule A M) (x : A) (k : Nat) (m : M) :
    B.rsmul (altSign k m) x = altSign k (B.rsmul m x) := by
  unfold altSign
  split
  · rfl
  · have h : B.rsmul m x + B.rsmul (-m) x = B.rsmul m x + -B.rsmul m x := by
      rw [← B.rsmul_add, add_neg_cancel, add_neg_cancel]
      have h0 : B.rsmul 0 x + B.rsmul 0 x = B.rsmul 0 x + 0 := by
        rw [← B.rsmul_add, add_zero, add_zero]
      exact add_left_cancel h0
    exact add_left_cancel h

private def hFace2 {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
    (B : Bimodule A M) {q : Nat} (f : Cochain A M q)
    (a : Fin (q + 2) → A) (k : Fin (q + 3)) (l : Fin (q + 2)) : M :=
  if h0 : k.val = 0 then
    B.lsmul (a ⟨0, Nat.succ_pos (q + 1)⟩) (hFace B f (tailTuple a) l)
  else if hlast : k.val < q + 2 then
    hFace B f (mulFace a ⟨k.val - 1, by omega⟩) l
  else
    B.rsmul (hFace B f (initTuple a) l) (a (Fin.last (q + 1)))

private lemma hFace_hochschildDiff {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
    (B : Bimodule A M) {q : Nat} (f : Cochain A M q) (a : Fin (q + 2) → A) (k : Fin (q + 3)) :
    hFace B (hochschildDiff B f) a k = sumFin (q + 2) (fun l => altSign l.val (hFace2 B f a k l)) := by
  unfold hFace hFace2
  by_cases h0 : k.val = 0
  · simp only [h0, ↓reduceDIte]
    rw [hochschildDiff_eq_sumFin, bimod_lsmul_sumFin]
    congr 1; funext l; exact bimod_lsmul_altSign B _ _ _
  · by_cases hlast : k.val < q + 2
    · simp only [h0, hlast, ↓reduceDIte]
      rw [hochschildDiff_eq_sumFin]
    · simp only [h0, hlast, ↓reduceDIte]
      rw [hochschildDiff_eq_sumFin, bimod_rsmul_sumFin]
      congr 1; funext l; exact bimod_rsmul_altSign B _ _ _

private lemma hochschild_sq_zero {A : Type u} [Ring A] {M : Type v} [AddCommGroup M]
    (B : Bimodule A M) (q : Nat) (f : Cochain A M q) (a : Fin (q + 2) → A) :
    hochschildDiff B (hochschildDiff B f) a = 0 := by
  rw [hochschildDiff_eq_sumFin]
  have h1 : sumFin (q + 3) (fun k => altSign k.val (hFace B (hochschildDiff B f) a k)) =
      sumFin (q + 3) (fun k => altSign k.val (sumFin (q + 2) (fun l => altSign l.val (hFace2 B f a k l)))) := by
    congr 1; funext k; rw [hFace_hochschildDiff]
  rw [h1]
  apply simplicial_cancel (q + 1) (hFace2 B f a)
  intro i j hij
  unfold hFace2 hFace
  -- Case split on i = 0, 0 < i < q + 1, i = q + 1 and j < q + 1, j = q + 1
  by_cases hi0 : i.val = 0
  · -- i = 0, so j.succ.val = j.val + 1 > 0
    have hi0' : i.castSucc.val = 0 := hi0
    have hj0 : j.succ.val ≠ 0 := by simp
    by_cases hjlast : j.val < q + 1
    · have hjlt : j.succ.val < q + 2 := by dsimp [Fin.succ]; omega
      simp only [hi0, hi0', hj0, hjlt, ↓reduceDIte]
      by_cases hjz : j.val = 0
      · -- i = 0, j = 0: lsmul (a 0 * a 1) (f (tail (tail a)))
        simp only [hjz, ↓reduceDIte]
        rw [← B.mul_lsmul]
        congr 1
        · simp [mulFace, hjz, tailTuple]
        · congr 1; funext r; simp [tailTuple, mulFace, hjz]
      · -- i = 0, 0 < j < q + 1: lsmul (a 0) (f (mulFace (tail a) (j - 1)))
        simp only [hjz, hjlast, ↓reduceDIte]
        congr 1
        · simp [mulFace, show 0 < j.val by omega]
        · congr 1; funext r
          unfold tailTuple mulFace
          simp only [Fin.val_succ]
          by_cases h1 : r.val < j.val - 1
          · have h2 : r.val + 1 < j.val := by omega
            simp [h1, h2]
          · by_cases h2 : r.val = j.val - 1
            · simp only [h2, show j.val - 1 + 1 = j.val by omega,
                Nat.add_sub_cancel, lt_irrefl, ↓reduceIte]
              congr 1
              · exact congrArg a (Fin.ext (by dsimp [Fin.castSucc, Fin.succ]; omega))
              · exact congrArg a (Fin.ext (by dsimp [Fin.castSucc, Fin.succ]; omega))
            · have h3 : ¬ (r.val + 1 < j.val) := by omega
              have h4 : r.val + 1 ≠ j.val := by omega
              simp [h1, h2, h3, h4]
    · -- i = 0, j = q + 1: rsmul (lsmul (a 0) (f (tail (init a)))) (a (q + 1))
      have hjlt : ¬ (j.succ.val < q + 2) := by dsimp [Fin.succ]; omega
      have hjz : j.val ≠ 0 := by omega
      simp only [hi0, hi0', hj0, hjlt, hjz, hjlast, ↓reduceDIte]
      rw [B.bimod_assoc]
      rfl
  · -- i > 0, so j.succ.val > 0 and i.castSucc.val > 0
    have hj0 : j.succ.val ≠ 0 := by simp
    have hi0' : i.castSucc.val ≠ 0 := hi0
    by_cases hjlast : j.val < q + 1
    · -- 0 < i ≤ j < q + 1: both are mulFace
      have hjlt : j.succ.val < q + 2 := by dsimp [Fin.succ]; omega
      have hilt : i.castSucc.val < q + 2 := by dsimp [Fin.castSucc]; omega
      have hilt' : i.val < q + 1 := by omega
      have hjz : j.val ≠ 0 := by omega
      simp only [hi0, hi0', hj0, hjlt, hilt, hilt', hjz, hjlast, ↓reduceDIte]
      congr 1
      funext r
      unfold mulFace
      simp only [Fin.val_castSucc, Fin.val_succ]
      repeat' (split <;> try omega)
      all_goals
        first
        | rfl
        | (congr 1; exact Fin.ext (by simp; omega))
        | (congr 1 <;> (congr 1; exact Fin.ext (by simp; omega)))
        | (rw [mul_assoc]; congr 1 <;> (first | (congr 1; exact Fin.ext (by simp; omega)) | (congr 1 <;> (congr 1; exact Fin.ext (by simp; omega)))))
        | (rw [← mul_assoc]; congr 1 <;> (first | (congr 1; exact Fin.ext (by simp; omega)) | (congr 1 <;> (congr 1; exact Fin.ext (by simp; omega)))))
    · -- j = q + 1, i > 0
      have hjlt : ¬ (j.succ.val < q + 2) := by dsimp [Fin.succ]; omega
      have hjz : j.val ≠ 0 := by omega
      by_cases hilt : i.val < q + 1
      · -- 0 < i < q + 1, j = q + 1: rsmul (f (mulFace (init a) (i - 1))) (a (q + 1))
        have hilt2 : i.castSucc.val < q + 2 := by dsimp [Fin.castSucc]; omega
        simp only [hi0, hi0', hj0, hjlt, hilt, hilt2, hjz, hjlast, ↓reduceDIte]
        congr 1
        have hne : ¬ (q < i.val - 1) := by omega
        have hne2 : q ≠ i.val - 1 := by omega
        simp [mulFace, Fin.last, hne, hne2]
      · -- i = q + 1, j = q + 1: rsmul (f (init (init a))) (a q * a (q + 1))
        have hilt2 : i.castSucc.val < q + 2 := by dsimp [Fin.castSucc]; omega
        have hieq : i.val = q + 1 := by omega
        simp only [hi0, hi0', hj0, hjlt, hilt, hilt2, hjz, hjlast, ↓reduceDIte]
        rw [← B.mul_rsmul]
        congr 1
        · congr 1; funext r
          unfold initTuple mulFace
          have hr : r.val < q := r.isLt
          have h1 : r.val < i.val - 1 := by omega
          simp [h1]
        · have h2 : q = i.val - 1 := by omega
          simp [initTuple, mulFace, Fin.last, h2]

private lemma part1 {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] (B : Bimodule A M) :
    (∀ (q : Nat) (f : Cochain A M q) (a : Fin (q + 2) → A),
      hochschildDiff B (hochschildDiff B f) a = 0) ∧
    (∀ (f : Cochain A M 0),
      (∀ a : Fin 1 → A, hochschildDiff B f a = 0) ↔
        ∀ x : A, B.lsmul x (f Fin.elim0) = B.rsmul (f Fin.elim0) x) ∧
    (∀ (f : Cochain A M 1),
      (∀ a : Fin 2 → A, hochschildDiff B f a = 0) ↔
        ∀ x y : A,
          f (fun _ => x * y) =
            B.lsmul x (f (fun _ => y)) + B.rsmul (f (fun _ => x)) y) := by
  refine ⟨hochschild_sq_zero B, ?_, ?_⟩
  · intro f
    constructor
    · intro h x
      have hx := h (fun _ => x)
      unfold hochschildDiff sumFin altSign at hx
      simp only [add_zero, show (1 : Nat) % 2 ≠ 0 by decide, ↓reduceIte] at hx
      have h1 : tailTuple (fun _ : Fin 1 => x) = Fin.elim0 := funext (fun i => Fin.elim0 i)
      have h2 : initTuple (fun _ : Fin 1 => x) = Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [h1, h2] at hx
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hx)
    · intro h a
      unfold hochschildDiff sumFin altSign
      simp only [add_zero, show (1 : Nat) % 2 ≠ 0 by decide, ↓reduceIte]
      have h1 : tailTuple a = Fin.elim0 := funext (fun i => Fin.elim0 i)
      have h2 : initTuple a = Fin.elim0 := funext (fun i => Fin.elim0 i)
      have h3 : a ⟨0, Nat.succ_pos 0⟩ = a (Fin.last 0) := rfl
      rw [h1, h2, h3, h (a (Fin.last 0)), add_neg_cancel]
  · intro f
    constructor
    · intro h x y
      have hxy := h (fun i => if i.val = 0 then x else y)
      unfold hochschildDiff sumFin altSign at hxy
      simp only [zero_add, show (1 : Nat) % 2 ≠ 0 by decide, show (2 : Nat) % 2 = 0 by decide,
        ↓reduceIte] at hxy
      have ht : tailTuple (fun i : Fin 2 => if i.val = 0 then x else y) = (fun _ => y) := by
        funext i; have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega); subst this; rfl
      have hi : initTuple (fun i : Fin 2 => if i.val = 0 then x else y) = (fun _ => x) := by
        funext i; have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega); subst this; rfl
      have hm : mulFace (fun i : Fin 2 => if i.val = 0 then x else y) ⟨0, Nat.zero_lt_one⟩ = (fun _ => x * y) := by
        funext i; have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega); subst this; simp [mulFace]
      dsimp only [sumFin, Fin.last] at hxy
      simp only [zero_add, show (1 : Nat) % 2 ≠ 0 by decide, ↓reduceIte] at hxy
      rw [ht, hi, hm] at hxy
      have h0 : B.lsmul x (f (fun _ => y)) + B.rsmul (f (fun _ => x)) y - f (fun _ => x * y) = 0 := by
        rw [← hxy]; simp only [sub_eq_add_neg, add_assoc]; ac_rfl
      exact (sub_eq_zero.mp h0).symm
    · intro h a
      unfold hochschildDiff sumFin altSign
      dsimp only [sumFin, Fin.last]
      simp only [zero_add, show (1 : Nat) % 2 ≠ 0 by decide, show (2 : Nat) % 2 = 0 by decide,
        ↓reduceIte]
      have ht : tailTuple a = (fun _ => a ⟨1, by decide⟩) := by
        funext i; have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega); subst this; rfl
      have hi : initTuple a = (fun _ => a ⟨0, by decide⟩) := by
        funext i; have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega); subst this; rfl
      have hm : mulFace a ⟨0, Nat.zero_lt_one⟩ = (fun _ => a ⟨0, by decide⟩ * a ⟨1, by decide⟩) := by
        funext i; have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega); subst this; simp [mulFace]
      rw [ht, hi, hm, h (a ⟨0, by decide⟩) (a ⟨1, by decide⟩)]
      have hc : ∀ (u v : M), u + -(u + v) + v = 0 := fun u v => by
        rw [neg_add, add_comm (-u) (-v), add_comm (-v) (-u), ← add_assoc, add_neg_cancel,
          zero_add, neg_add_cancel]
      exact hc _ _

/-! ### Part 2: Diagonal Enveloping-Algebra Action -/

private lemma part2 {P : Type w} (O : Poset P) (F : PresheafAlgBimod O) :
    (∀ (U : P),
      let := F.algRing U
      let := F.modGroup U
      let B := F.bimod U
      (∀ m : F.mod U, envAct B 1 1 m = m) ∧
      (∀ (a₁ a₂ b₁ b₂ : F.alg U) (m : F.mod U),
        envAct B (a₁ * a₂) (b₂ * b₁) m = envAct B a₁ b₁ (envAct B a₂ b₂ m)) ∧
      (∀ (a₁ a₂ b : F.alg U) (m : F.mod U),
        envAct B (a₁ + a₂) b m = envAct B a₁ b m + envAct B a₂ b m) ∧
      (∀ (a b₁ b₂ : F.alg U) (m : F.mod U),
        envAct B a (b₁ + b₂) m = envAct B a b₁ m + envAct B a b₂ m) ∧
      (∀ (a b : F.alg U) (m₁ m₂ : F.mod U),
        envAct B a b (m₁ + m₂) = envAct B a b m₁ + envAct B a b m₂)) ∧
    (∀ {U V : P} (h : O.le V U) (a b : F.alg U) (m : F.mod U),
      let := F.algRing U; let := F.algRing V
      let := F.modGroup U; let := F.modGroup V
      F.resMod h (envAct (F.bimod U) a b m) =
        envAct (F.bimod V) (F.resAlg h a) (F.resAlg h b) (F.resMod h m)) := by
  refine ⟨fun U => ?_, fun h a b m => ?_⟩
  · let := F.algRing U
    let := F.modGroup U
    let B := F.bimod U
    refine ⟨fun m => by simp [envAct, (F.bimod U).rsmul_one, (F.bimod U).one_lsmul],
      fun a₁ a₂ b₁ b₂ m => by simp [envAct, (F.bimod U).mul_lsmul, (F.bimod U).mul_rsmul, (F.bimod U).bimod_assoc],
      fun a₁ a₂ b m => by simp [envAct, (F.bimod U).add_lsmul],
      fun a b₁ b₂ m => by simp [envAct, (F.bimod U).add_rsmul, (F.bimod U).lsmul_add],
      fun a b m₁ m₂ => by simp [envAct, (F.bimod U).rsmul_add, (F.bimod U).lsmul_add]⟩
  · simp [envAct, F.resMod_lsmul, F.resMod_rsmul]

/-! ### Part 3: Gerstenhaber–Schack Bicomplex -/

private lemma resMod_zero {P : Type w} {O : Poset P} (F : PresheafAlgBimod O)
    {U V : P} (h : O.le V U) :
    let := F.modGroup U; let := F.modGroup V
    F.resMod h 0 = 0 := by
  let := F.modGroup U; let := F.modGroup V
  have h1 : F.resMod h 0 + F.resMod h 0 = F.resMod h 0 + 0 := by
    rw [← F.resMod_add, add_zero, add_zero]
  exact add_left_cancel h1

private lemma resMod_neg {P : Type w} {O : Poset P} (F : PresheafAlgBimod O)
    {U V : P} (h : O.le V U) (m : F.mod U) :
    let := F.modGroup U; let := F.modGroup V
    F.resMod h (-m) = -F.resMod h m := by
  let := F.modGroup U; let := F.modGroup V
  have h1 : F.resMod h m + F.resMod h (-m) = F.resMod h m + -F.resMod h m := by
    rw [← F.resMod_add, add_neg_cancel, resMod_zero, add_neg_cancel]
  exact add_left_cancel h1

private lemma resMod_altSign {P : Type w} {O : Poset P} (F : PresheafAlgBimod O)
    {U V : P} (h : O.le V U) (k : Nat) (m : F.mod U) :
    let := F.modGroup U; let := F.modGroup V
    F.resMod h (altSign k m) = altSign k (F.resMod h m) := by
  let := F.modGroup U; let := F.modGroup V
  unfold altSign
  split
  · rfl
  · exact resMod_neg F h m

private lemma resMod_sumFin {P : Type w} {O : Poset P} (F : PresheafAlgBimod O)
    {U V : P} (h : O.le V U) :
    ∀ (n : Nat) (g : Fin n → F.mod U),
      let := F.modGroup U; let := F.modGroup V
      F.resMod h (sumFin n g) = sumFin n (fun i => F.resMod h (g i))
  | 0, _ => resMod_zero F h
  | n + 1, g => by
    let := F.modGroup U; let := F.modGroup V
    dsimp only [sumFin]
    rw [F.resMod_add, resMod_sumFin F h n]

private lemma delChain_comm {P : Type w} {O : Poset P} {p : Nat}
    (c : Chain O (p + 2)) (i j : Fin (p + 2)) (hij : i.val ≤ j.val) :
    delChain (delChain c j.succ) i = delChain (delChain c i.castSucc) j := by
  cases c with | mk obj anti =>
  simp only [delChain, Chain.mk.injEq]
  funext r
  congr 1
  apply Fin.ext
  unfold skipIdx
  by_cases h1 : r.val < i.val
  · have h2 : r.val < j.val + 1 := by omega
    have h3 : r.val < j.val := by omega
    simp [h1, h2, h3]
  · by_cases h2 : r.val < j.val
    · have h3 : r.val + 1 < j.val + 1 := by omega
      have h4 : ¬ (r.val + 1 < i.val) := by omega
      simp [h1, h2, h3, h4]
    · have h3 : ¬ (r.val + 1 < j.val + 1) := by omega
      have h4 : ¬ (r.val + 1 < i.val) := by omega
      simp [h1, h2, h3, h4]

private lemma gsSimpDiff_sq_zero {P : Type w} (O : Poset P) (F : PresheafAlgBimod O)
    (p q : Nat) (f : GSCochain F p q) (c : Chain O (p + 2))
    (a : Fin q → F.alg (chainHead c)) :
    let := F.modGroup (chainLast c)
    gsSimpDiff F (gsSimpDiff F f) c a = 0 := by
  let := F.modGroup (chainLast c)
  change sumFin (p + 3) (fun k => altSign k.val (gsFaceTerm F (gsSimpDiff F f) c k a)) = 0
  let G : Fin (p + 3) → Fin (p + 2) → F.mod (chainLast c) := fun k l =>
    have hHead1 : O.le (chainHead (delChain c k)) (chainHead c) :=
      c.antitone ⟨0, Nat.succ_pos (p + 2)⟩ (skipIdx k ⟨0, Nat.succ_pos (p + 1)⟩) (Nat.zero_le _)
    have hLast1 : O.le (chainLast c) (chainLast (delChain c k)) := by
      apply c.antitone; unfold skipIdx; split
      · exact Nat.le_of_lt (Nat.lt_succ_self (p + 1))
      · exact Nat.le_refl (p + 2)
    F.resMod hLast1 (gsFaceTerm F f (delChain c k) l (fun j => F.resAlg hHead1 (a j)))
  have hrew :
      sumFin (p + 3) (fun k => altSign k.val (gsFaceTerm F (gsSimpDiff F f) c k a)) =
      sumFin (p + 3) (fun k => altSign k.val (sumFin (p + 2) (fun l => altSign l.val (G k l)))) := by
    congr 1; funext k
    unfold gsFaceTerm gsSimpDiff
    dsimp only
    congr 1
    refine (resMod_sumFin F _ (p + 2) _).trans ?_
    congr 1; funext l
    exact resMod_altSign F _ _ _
  rw [hrew]
  apply simplicial_cancel (p + 1) G
  intro i j hij
  dsimp only [G, gsFaceTerm]
  refine Eq.trans (F.resMod_comp _ _ _) (Eq.trans ?_ (F.resMod_comp _ _ _).symm)
  have hdc := delChain_comm c i j hij
  have hfun : ∀ (c₁ c₂ : Chain O p) (hc : c₁ = c₂)
      (hL₁ : O.le (chainLast c) (chainLast c₁)) (hL₂ : O.le (chainLast c) (chainLast c₂))
      (U₁ U₂ : P)
      (hH₁a : O.le U₁ (chainHead c)) (hH₁b : O.le (chainHead c₁) U₁)
      (hH₂a : O.le U₂ (chainHead c)) (hH₂b : O.le (chainHead c₂) U₂),
      F.resMod hL₁ (f c₁ (fun r => F.resAlg hH₁b (F.resAlg hH₁a (a r)))) =
      F.resMod hL₂ (f c₂ (fun r => F.resAlg hH₂b (F.resAlg hH₂a (a r)))) := by
    intro c₁ c₂ hc hL₁ hL₂ U₁ U₂ hH₁a hH₁b hH₂a hH₂b
    subst hc
    congr 1; congr 1; funext r
    exact (F.resAlg_comp hH₁a hH₁b (a r)).trans (F.resAlg_comp hH₂a hH₂b (a r)).symm
  exact hfun _ _ hdc _ _ _ _ _ _ _ _

private lemma gs_comm {P : Type w} (O : Poset P) (F : PresheafAlgBimod O)
    (p q : Nat) (f : GSCochain F p q) (c : Chain O (p + 1))
    (a : Fin (q + 1) → F.alg (chainHead c)) :
    gsSimpDiff F (gsHochDiff F f) c a = gsHochDiff F (gsSimpDiff F f) c a := by
  let := F.algRing (chainHead c)
  let := F.modGroup (chainLast c)
  let hHL : O.le (chainLast c) (chainHead c) :=
    c.antitone ⟨0, Nat.succ_pos (p + 1)⟩ (Fin.last (p + 1)) (Nat.zero_le _)
  change sumFin (p + 2) (fun k => altSign k.val (gsFaceTerm F (gsHochDiff F f) c k a)) =
    hochschildDiff (restrictBimod F hHL) (gsSimpDiff F f c) a
  rw [hochschildDiff_eq_sumFin]
  have hlhs :
      sumFin (p + 2) (fun k => altSign k.val (gsFaceTerm F (gsHochDiff F f) c k a)) =
      sumFin (p + 2) (fun k => altSign k.val (sumFin (q + 2) (fun l => altSign l.val
        (hFace (restrictBimod F hHL) (fun b => gsFaceTerm F f c k b) a l)))) := by
    congr 1; funext k
    unfold gsFaceTerm gsHochDiff
    dsimp only
    let := F.algRing (chainHead (delChain c k))
    let := F.modGroup (chainLast (delChain c k))
    rw [hochschildDiff_eq_sumFin]
    congr 1
    refine (resMod_sumFin F _ (q + 2) _).trans ?_
    congr 1; funext l
    refine (resMod_altSign F _ _ _).trans ?_
    congr 1
    unfold hFace restrictBimod
    by_cases h0 : l.val = 0
    · simp only [h0, ↓reduceDIte]
      refine (F.resMod_lsmul _ _ _).trans ?_
      congr 1
      exact (F.resAlg_comp _ _ _).trans (F.resAlg_comp _ _ _)
    · by_cases hlast : l.val < q + 1
      · simp only [h0, hlast, ↓reduceDIte]
        congr 1; congr 1; funext j
        unfold mulFace
        by_cases h1 : j.val < l.val - 1
        · simp [h1]
        · by_cases h2 : j.val = l.val - 1
          · simp [h2]; exact (F.resAlg_mul _ _ _).symm
          · simp [h1, h2]
      · simp only [h0, hlast, ↓reduceDIte]
        refine (F.resMod_rsmul _ _ _).trans ?_
        congr 1
        exact (F.resAlg_comp _ _ _).trans (F.resAlg_comp _ _ _)
  rw [hlhs]
  have hrhs :
      sumFin (q + 2) (fun l => altSign l.val (hFace (restrictBimod F hHL) (gsSimpDiff F f c) a l)) =
      sumFin (q + 2) (fun l => altSign l.val (sumFin (p + 2) (fun k => altSign k.val
        (hFace (restrictBimod F hHL) (fun b => gsFaceTerm F f c k b) a l)))) := by
    congr 1; funext l
    unfold hFace gsSimpDiff
    dsimp only
    by_cases h0 : l.val = 0
    · simp only [h0, ↓reduceDIte]
      rw [bimod_lsmul_sumFin]
      congr 1; congr 1; funext k; exact bimod_lsmul_altSign _ _ _ _
    · by_cases hlast : l.val < q + 1
      · simp only [h0, hlast, ↓reduceDIte]
      · simp only [h0, hlast, ↓reduceDIte]
        rw [bimod_rsmul_sumFin]
        congr 1; congr 1; funext k; exact bimod_rsmul_altSign _ _ _ _
  rw [hrhs]
  have h1 : ∀ (k : Fin (p + 2)),
      altSign k.val (sumFin (q + 2) (fun l => altSign l.val
        (hFace (restrictBimod F hHL) (fun b => gsFaceTerm F f c k b) a l))) =
      sumFin (q + 2) (fun l => altSign k.val (altSign l.val
        (hFace (restrictBimod F hHL) (fun b => gsFaceTerm F f c k b) a l))) := fun k => sumFin_altSign k.val _ _
  have h2 : ∀ (l : Fin (q + 2)),
      altSign l.val (sumFin (p + 2) (fun k => altSign k.val
        (hFace (restrictBimod F hHL) (fun b => gsFaceTerm F f c k b) a l))) =
      sumFin (p + 2) (fun k => altSign l.val (altSign k.val
        (hFace (restrictBimod F hHL) (fun b => gsFaceTerm F f c k b) a l))) := fun l => sumFin_altSign l.val _ _
  simp only [h1, h2]
  rw [sumFin_comm]
  congr 1; funext l; congr 1; funext k
  unfold altSign; split <;> split <;> rfl

private lemma chain0_eq_singleton {P : Type w} {O : Poset P} (c : Chain O 0) :
    c = singletonChain O (chainHead c) := by
  cases c with | mk obj anti =>
  simp only [singletonChain, Chain.mk.injEq]
  funext i
  have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
  subst this; rfl

private lemma chain1_eq_edge {P : Type w} {O : Poset P} (c : Chain O 1) :
    c = edgeChain O (c.antitone ⟨0, Nat.succ_pos 1⟩ (Fin.last 1) (Nat.zero_le _)) := by
  cases c with | mk obj anti =>
  simp only [edgeChain, Chain.mk.injEq]
  funext i
  by_cases hi : i.val = 0
  · have : i = ⟨0, Nat.succ_pos 1⟩ := Fin.ext hi
    subst this; rfl
  · have : i = Fin.last 1 := Fin.ext (by dsimp [Fin.last]; omega)
    subst this; simp [hi]

private lemma gsSimpDiff_0_eq {P : Type w} {O : Poset P} (F : PresheafAlgBimod O)
    {q : Nat} (f : GSCochain F 0 q) {U V : P} (h : O.le V U) (a : Fin q → F.alg U) :
    let := F.modGroup V
    gsSimpDiff F f (edgeChain O h) a =
      f (singletonChain O V) (fun j => F.resAlg h (a j)) -
      F.resMod h (f (singletonChain O U) a) := by
  let := F.modGroup V
  let x0 : F.mod V := gsFaceTerm F f (edgeChain O h) ⟨0, by decide⟩ a
  let x1 : F.mod V := gsFaceTerm F f (edgeChain O h) (Fin.last 1) a
  change ((0 : F.mod V) + x0) + -x1 = _
  rw [zero_add, ← sub_eq_add_neg]
  congr 1
  · dsimp only [x0]; unfold gsFaceTerm
    have hd : delChain (edgeChain O h) ⟨0, by decide⟩ = singletonChain O V := by
      simp [delChain, singletonChain, edgeChain, skipIdx]
    have hL : F.resMod (O.le_refl V) (f (singletonChain O V) (fun j => F.resAlg h (a j))) =
        f (singletonChain O V) (fun j => F.resAlg h (a j)) := F.resMod_refl V _
    have hfun : ∀ (c₁ : Chain O 0) (hc : c₁ = singletonChain O V)
        (hL₁ : O.le V (chainLast c₁)) (hH₁ : O.le (chainHead c₁) U),
        F.resMod hL₁ (f c₁ (fun j => F.resAlg hH₁ (a j))) =
        f (singletonChain O V) (fun j => F.resAlg h (a j)) := by
      intro c₁ hc hL₁ hH₁; subst hc; exact F.resMod_refl V _
    exact hfun _ hd _ _
  · dsimp only [x1]; unfold gsFaceTerm
    have hd : delChain (edgeChain O h) (Fin.last 1) = singletonChain O U := by
      simp [delChain, singletonChain, edgeChain, skipIdx]
    have hfun : ∀ (c₁ : Chain O 0) (hc : c₁ = singletonChain O U)
        (hL₁ : O.le V (chainLast c₁)) (hH₁ : O.le (chainHead c₁) U),
        F.resMod hL₁ (f c₁ (fun j => F.resAlg hH₁ (a j))) =
        F.resMod h (f (singletonChain O U) a) := by
      intro c₁ hc hL₁ hH₁; subst hc
      congr 1; congr 1; funext j; exact F.resAlg_refl U (a j)
    exact hfun _ hd _ _

private lemma part3 {P : Type w} (O : Poset P) (F : PresheafAlgBimod O) :
    (∀ (p q : Nat) (f : GSCochain F p q) (c : Chain O (p + 2))
        (a : Fin q → F.alg (chainHead c)),
      let := F.modGroup (chainLast c)
      gsSimpDiff F (gsSimpDiff F f) c a = 0) ∧
    (∀ (p q : Nat) (f : GSCochain F p q) (c : Chain O p)
        (a : Fin (q + 2) → F.alg (chainHead c)),
      let := F.modGroup (chainLast c)
      gsHochDiff F (gsHochDiff F f) c a = 0) ∧
    (∀ (p q : Nat) (f : GSCochain F p q) (c : Chain O (p + 1))
        (a : Fin (q + 1) → F.alg (chainHead c)),
      gsSimpDiff F (gsHochDiff F f) c a = gsHochDiff F (gsSimpDiff F f) c a) ∧
    (∀ (p q : Nat) (f : GSCochain F p q) (c : Chain O (p + 1))
        (a : Fin (q + 1) → F.alg (chainHead c)),
      let := F.modGroup (chainLast c)
      altSign p (gsSimpDiff F (gsHochDiff F f) c a) +
        altSign (p + 1) (gsHochDiff F (gsSimpDiff F f) c a) = 0) ∧
    (∀ (m : GSCochain F 0 0),
      ((∀ (c : Chain O 1) (a : Fin 0 → F.alg (chainHead c)),
          let := F.modGroup (chainLast c); gsSimpDiff F m c a = 0) ∧
        (∀ (c : Chain O 0) (a : Fin 1 → F.alg (chainHead c)),
          let := F.modGroup (chainLast c); gsHochDiff F m c a = 0)) ↔
      ((∀ {U V : P} (h : O.le V U),
          F.resMod h (m (singletonChain O U) Fin.elim0) =
            m (singletonChain O V) Fin.elim0) ∧
        (∀ (U : P) (x : F.alg U),
          let := F.algRing U; let := F.modGroup U
          (F.bimod U).lsmul x (m (singletonChain O U) Fin.elim0) =
            (F.bimod U).rsmul (m (singletonChain O U) Fin.elim0) x))) ∧
    (∀ (c₁ : GSCochain F 1 0) (d₁ : GSCochain F 0 1),
      ((∀ (c : Chain O 2) (a : Fin 0 → F.alg (chainHead c)),
          let := F.modGroup (chainLast c); gsSimpDiff F c₁ c a = 0) ∧
        (∀ (c : Chain O 1) (a : Fin 1 → F.alg (chainHead c)),
          let := F.modGroup (chainLast c)
          gsSimpDiff F d₁ c a - gsHochDiff F c₁ c a = 0) ∧
        (∀ (c : Chain O 0) (a : Fin 2 → F.alg (chainHead c)),
          let := F.modGroup (chainLast c); gsHochDiff F d₁ c a = 0)) ↔
      ((∀ (c : Chain O 2) (a : Fin 0 → F.alg (chainHead c)),
          let := F.modGroup (chainLast c); gsSimpDiff F c₁ c a = 0) ∧
        (∀ {U V : P} (h : O.le V U) (x : F.alg U),
          let := F.algRing V; let := F.modGroup V
          d₁ (singletonChain O V) (fun _ => F.resAlg h x) -
            F.resMod h (d₁ (singletonChain O U) (fun _ => x)) =
            (F.bimod V).lsmul (F.resAlg h x) (c₁ (edgeChain O h) Fin.elim0) -
            (F.bimod V).rsmul (c₁ (edgeChain O h) Fin.elim0) (F.resAlg h x)) ∧
        (∀ (U : P) (x y : F.alg U),
          let := F.algRing U; let := F.modGroup U
          d₁ (singletonChain O U) (fun _ => x * y) =
            (F.bimod U).lsmul x (d₁ (singletonChain O U) (fun _ => y)) +
            (F.bimod U).rsmul (d₁ (singletonChain O U) (fun _ => x)) y))) := by
  refine ⟨gsSimpDiff_sq_zero O F, ?_, gs_comm O F, ?_, ?_, ?_⟩
  · intro p q f c a
    let := F.algRing (chainHead c)
    let := F.modGroup (chainLast c)
    exact hochschild_sq_zero (restrictBimod F _) q (f c) a
  · intro p q f c a
    dsimp only
    let := F.modGroup (chainLast c)
    rw [gs_comm O F p q f c a, altSign_succ, add_neg_cancel]
  · intro m
    constructor
    · rintro ⟨hS, hH⟩
      refine ⟨fun {U V} h => ?_, fun U x => ?_⟩
      · let := F.modGroup V
        let := F.modGroup (chainLast (edgeChain O h))
        have h1 : gsSimpDiff F m (edgeChain O h) Fin.elim0 = 0 := hS (edgeChain O h) Fin.elim0
        rw [gsSimpDiff_0_eq F m h Fin.elim0] at h1
        have he : (fun j : Fin 0 => F.resAlg h (Fin.elim0 j)) = Fin.elim0 := funext (fun j => Fin.elim0 j)
        rw [he] at h1
        exact (sub_eq_zero.mp h1).symm
      · let := F.algRing U; let := F.modGroup U
        have h1 := (part1 (restrictBimod F (O.le_refl U))).2.1 (m (singletonChain O U))
        have h2 := h1.mp (hH (singletonChain O U)) x
        dsimp only [restrictBimod] at h2
        rw [F.resAlg_refl] at h2
        exact h2
    · rintro ⟨hS, hH⟩
      refine ⟨fun c a => ?_, fun c a => ?_⟩
      · revert a; rw [chain1_eq_edge c]; intro a
        let := F.modGroup (chainLast c)
        have hle := c.antitone ⟨0, Nat.succ_pos 1⟩ (Fin.last 1) (Nat.zero_le _)
        rw [gsSimpDiff_0_eq F m hle a]
        have ha : a = Fin.elim0 := funext (fun i => Fin.elim0 i)
        have ha2 : (fun j : Fin 0 => F.resAlg hle (Fin.elim0 j)) = Fin.elim0 := funext (fun i => Fin.elim0 i)
        rw [ha, ha2, hS, sub_self]
      · revert a; rw [chain0_eq_singleton c]; intro a
        let := F.algRing (chainHead c); let := F.modGroup (chainHead c)
        have h1 := (part1 (restrictBimod F (O.le_refl (chainHead c)))).2.1 (m (singletonChain O (chainHead c)))
        refine h1.mpr (fun x => ?_) a
        dsimp only [restrictBimod]
        rw [F.resAlg_refl]
        exact hH (chainHead c) x
  · intro c₁ d₁
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun {U V} h x => ?_, fun U x y => ?_⟩
      · let := F.algRing U; let := F.algRing V; let := F.modGroup V
        have h2' := h2 (edgeChain O h) (fun _ => x)
        rw [gsSimpDiff_0_eq F d₁ h (fun _ => x)] at h2'
        have hH : gsHochDiff F c₁ (edgeChain O h) (fun _ => x) =
            (F.bimod V).lsmul (F.resAlg h x) (c₁ (edgeChain O h) Fin.elim0) -
            (F.bimod V).rsmul (c₁ (edgeChain O h) Fin.elim0) (F.resAlg h x) := by
          unfold gsHochDiff hochschildDiff sumFin altSign restrictBimod
          simp only [add_zero, show (1 : Nat) % 2 ≠ 0 by decide, ↓reduceIte]
          have ht : tailTuple (fun _ : Fin 1 => x) = Fin.elim0 := funext (fun i => Fin.elim0 i)
          have hi : initTuple (fun _ : Fin 1 => x) = Fin.elim0 := funext (fun i => Fin.elim0 i)
          change (F.bimod V).lsmul (F.resAlg h x) (c₁ (edgeChain O h) (tailTuple (fun _ => x))) + 0 +
            -(F.bimod V).rsmul (c₁ (edgeChain O h) (initTuple (fun _ => x))) (F.resAlg h x) = _
          rw [ht, hi, add_zero, ← sub_eq_add_neg]
        rw [hH] at h2'
        exact sub_eq_zero.mp h2'
      · let := F.algRing U; let := F.modGroup U
        have h3' := (part1 (restrictBimod F (O.le_refl U))).2.2 (d₁ (singletonChain O U))
        have h4 := h3'.mp (h3 (singletonChain O U)) x y
        dsimp only [restrictBimod] at h4
        rw [F.resAlg_refl, F.resAlg_refl] at h4
        exact h4
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun c a => ?_, fun c a => ?_⟩
      · revert a; rw [chain1_eq_edge c]; intro a
        let := F.algRing (chainHead c); let := F.algRing (chainLast c); let := F.modGroup (chainLast c)
        have hle := c.antitone ⟨0, Nat.succ_pos 1⟩ (Fin.last 1) (Nat.zero_le _)
        have ha : a = fun _ => a ⟨0, Nat.zero_lt_one⟩ := funext (fun i => by
          have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega); subst this; rfl)
        rw [ha, gsSimpDiff_0_eq F d₁ hle]
        have hH : gsHochDiff F c₁ (edgeChain O hle)
              (fun _ => a ⟨0, Nat.zero_lt_one⟩) =
            (F.bimod (chainLast c)).lsmul (F.resAlg hle (a ⟨0, Nat.zero_lt_one⟩))
              (c₁ (edgeChain O hle) Fin.elim0) -
            (F.bimod (chainLast c)).rsmul (c₁ (edgeChain O hle) Fin.elim0)
              (F.resAlg hle (a ⟨0, Nat.zero_lt_one⟩)) := by
          unfold gsHochDiff hochschildDiff sumFin altSign restrictBimod
          simp only [show (1 : Nat) % 2 ≠ 0 by decide, ↓reduceIte]
          have ht : tailTuple (fun _ : Fin 1 => a ⟨0, Nat.zero_lt_one⟩) = Fin.elim0 :=
            funext (fun i => Fin.elim0 i)
          have hi : initTuple (fun _ : Fin 1 => a ⟨0, Nat.zero_lt_one⟩) = Fin.elim0 :=
            funext (fun i => Fin.elim0 i)
          change (F.bimod (chainLast c)).lsmul (F.resAlg hle (a ⟨0, Nat.zero_lt_one⟩))
              (c₁ (edgeChain O hle) (tailTuple (fun _ => a ⟨0, Nat.zero_lt_one⟩))) + 0 +
            -(F.bimod (chainLast c)).rsmul (c₁ (edgeChain O hle) (initTuple (fun _ => a ⟨0, Nat.zero_lt_one⟩)))
              (F.resAlg hle (a ⟨0, Nat.zero_lt_one⟩)) = _
          rw [ht, hi, add_zero, ← sub_eq_add_neg]
        let := F.modGroup (chainLast (edgeChain O hle))
        rw [hH, h2 hle]
        exact sub_self _
      · revert a; rw [chain0_eq_singleton c]; intro a
        let := F.algRing (chainHead c); let := F.modGroup (chainHead c)
        have h3' := (part1 (restrictBimod F (O.le_refl (chainHead c)))).2.2 (d₁ (singletonChain O (chainHead c)))
        refine h3'.mpr (fun x y => ?_) a
        dsimp only [restrictBimod]
        rw [F.resAlg_refl, F.resAlg_refl]
        exact h3 (chainHead c) x y

/-! ### Part 4: Concrete Non-Commutative Witness `T₂(ℤ) ↠ ℤ` -/

private lemma part4 :
    ((⟨1, 0, 0⟩ : T2Z) * ⟨0, 1, 0⟩ ≠ (⟨0, 1, 0⟩ : T2Z) * ⟨1, 0, 0⟩ ∧
      (∃ m : GSCochain t2Presheaf 0 0,
        m (singletonChain sierpPoset true) Fin.elim0 = (⟨1, 0, 1⟩ : T2Z) ∧
        (∀ (c : Chain sierpPoset 1) (a : Fin 0 → t2Presheaf.alg (chainHead c)),
          let := t2Presheaf.modGroup (chainLast c); gsSimpDiff t2Presheaf m c a = 0) ∧
        (∀ (c : Chain sierpPoset 0) (a : Fin 1 → t2Presheaf.alg (chainHead c)),
          let := t2Presheaf.modGroup (chainLast c); gsHochDiff t2Presheaf m c a = 0)) ∧
      (¬ ∃ m : GSCochain t2Presheaf 0 0,
        m (singletonChain sierpPoset true) Fin.elim0 = (⟨1, 0, 0⟩ : T2Z) ∧
        (∀ (c : Chain sierpPoset 0) (a : Fin 1 → t2Presheaf.alg (chainHead c)),
          let := t2Presheaf.modGroup (chainLast c); gsHochDiff t2Presheaf m c a = 0)) ∧
      (∃ (c₁ : GSCochain t2Presheaf 1 0) (d₁ : GSCochain t2Presheaf 0 1),
        c₁ (edgeChain sierpPoset (Or.inl rfl : sierpPoset.le false true)) Fin.elim0 = (1 : Int) ∧
        d₁ (singletonChain sierpPoset true) (fun _ => (⟨0, 1, 0⟩ : T2Z)) = (⟨0, 1, 0⟩ : T2Z) ∧
        (∀ (c : Chain sierpPoset 2) (a : Fin 0 → t2Presheaf.alg (chainHead c)),
          let := t2Presheaf.modGroup (chainLast c); gsSimpDiff t2Presheaf c₁ c a = 0) ∧
        (∀ (c : Chain sierpPoset 1) (a : Fin 1 → t2Presheaf.alg (chainHead c)),
          let := t2Presheaf.modGroup (chainLast c)
          gsSimpDiff t2Presheaf d₁ c a - gsHochDiff t2Presheaf c₁ c a = 0) ∧
        (∀ (c : Chain sierpPoset 0) (a : Fin 2 → t2Presheaf.alg (chainHead c)),
          let := t2Presheaf.modGroup (chainLast c); gsHochDiff t2Presheaf d₁ c a = 0))) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · -- Global central section m = (1, 1)
    let m : GSCochain t2Presheaf 0 0 := fun c _ =>
      match h : chainLast c with
      | true => (⟨1, 0, 1⟩ : T2Z)
      | false => (1 : Int)
    have hiff := (part3 sierpPoset t2Presheaf).2.2.2.2.1 m
    have hcond :
        (∀ {U V : Bool} (h : sierpPoset.le V U),
          t2Presheaf.resMod h (m (singletonChain sierpPoset U) Fin.elim0) =
            m (singletonChain sierpPoset V) Fin.elim0) ∧
        (∀ (U : Bool) (x : t2Presheaf.alg U),
          let := t2Presheaf.algRing U; let := t2Presheaf.modGroup U
          (t2Presheaf.bimod U).lsmul x (m (singletonChain sierpPoset U) Fin.elim0) =
            (t2Presheaf.bimod U).rsmul (m (singletonChain sierpPoset U) Fin.elim0) x) := by
      refine ⟨fun {U V} h => ?_, fun U x => ?_⟩
      · cases U <;> cases V
        · rfl
        · exact False.elim (by cases h with | inl h1 => cases h1 | inr h2 => cases h2)
        · rfl
        · rfl
      · cases U
        · dsimp only [t2Presheaf] at x; exact Int.mul_comm x 1
        · dsimp only [t2Presheaf] at x; exact (mul_one x).trans (one_mul x).symm
    exact ⟨m, rfl, (hiff.mpr hcond).1, (hiff.mpr hcond).2⟩
  · -- No 0-cocycle with m(true) = ⟨1, 0, 0⟩
    rintro ⟨m, hm, hH⟩
    let := t2Presheaf.algRing true; let := t2Presheaf.modGroup true
    have h1 := (part1 (restrictBimod t2Presheaf (sierpPoset.le_refl true))).2.1
      (m (singletonChain sierpPoset true))
    have h2 := h1.mp (hH (singletonChain sierpPoset true)) (⟨0, 1, 0⟩ : T2Z)
    dsimp only [restrictBimod, t2Presheaf, regularBimod] at h2
    let v : T2Z := m (singletonChain sierpPoset true) Fin.elim0
    have h2' : (⟨0, 1, 0⟩ : T2Z) * v = v * ⟨0, 1, 0⟩ := h2
    have hv : v = ⟨1, 0, 0⟩ := hm
    rw [hv] at h2'
    exact absurd h2' (by decide)
  · -- Non-trivial total 1-cocycle (c₁, d₁)
    let c₁ : GSCochain t2Presheaf 1 0 := fun c _ =>
      match h0 : chainHead c, h1 : chainLast c with
      | true, false => (1 : Int)
      | true, true => (0 : T2Z)
      | false, false => (0 : Int)
      | false, true => (0 : T2Z)
    let d₁ : GSCochain t2Presheaf 0 1 := fun c a =>
      match h0 : chainLast c with
      | true =>
        let x : T2Z := cast (by
          have heq : chainHead c = true := by
            have : chainHead c = chainLast c := rfl
            rw [this, h0]
          rw [heq]; rfl) (a ⟨0, Nat.zero_lt_one⟩)
        (⟨0, x.b, 0⟩ : T2Z)
      | false => (0 : Int)
    have hiff := (part3 sierpPoset t2Presheaf).2.2.2.2.2 c₁ d₁
    have hS : ∀ (c : Chain sierpPoset 2) (a : Fin 0 → t2Presheaf.alg (chainHead c)),
        let := t2Presheaf.modGroup (chainLast c); gsSimpDiff t2Presheaf c₁ c a = 0 := by
      intro c a
      have ha01 := c.antitone ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      have ha12 := c.antitone ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
      have hmk : ∀ (u0 u1 u2 : Bool) (h01 : sierpPoset.le u1 u0) (h12 : sierpPoset.le u2 u1)
          (c' : Chain sierpPoset 2),
          c'.obj ⟨0, by decide⟩ = u0 → c'.obj ⟨1, by decide⟩ = u1 → c'.obj ⟨2, by decide⟩ = u2 →
          ∀ (a' : Fin 0 → t2Presheaf.alg (chainHead c')),
            let := t2Presheaf.modGroup (chainLast c'); gsSimpDiff t2Presheaf c₁ c' a' = 0 := by
        intro u0 u1 u2 h01 h12 c' he0 he1 he2 a'
        have hc : c' = ⟨fun i => if i.val = 0 then u0 else if i.val = 1 then u1 else u2, by
            intro i j hij
            have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
            have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
            rcases hi with h | h | h <;> rcases hj with h' | h' | h' <;> simp [h, h']
            · exact sierpPoset.le_refl u0
            · exact h01
            · exact sierpPoset.le_trans h12 h01
            · omega
            · exact sierpPoset.le_refl u1
            · exact h12
            · omega
            · omega
            · exact sierpPoset.le_refl u2⟩ := by
          cases c' with | mk obj anti =>
          simp only [Chain.mk.injEq]
          funext i
          have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
          rcases hi with h | h | h
          · have : i = ⟨0, by decide⟩ := Fin.ext h; subst this; exact he0
          · have : i = ⟨1, by decide⟩ := Fin.ext h; subst this; exact he1
          · have : i = ⟨2, by decide⟩ := Fin.ext h; subst this; exact he2
        subst hc
        cases u0 <;> cases u1 <;> cases u2
        · rfl
        · exact False.elim (by cases h12 with | inl h => cases h | inr h => cases h)
        · exact False.elim (by cases h01 with | inl h => cases h | inr h => cases h)
        · exact False.elim (by cases h01 with | inl h => cases h | inr h => cases h)
        · rfl
        · exact False.elim (by cases h12 with | inl h => cases h | inr h => cases h)
        · rfl
        · rfl
      exact hmk (c.obj ⟨0, by decide⟩) (c.obj ⟨1, by decide⟩) (c.obj ⟨2, by decide⟩) ha01 ha12 c rfl rfl rfl a
    have hcond :
        (∀ (c : Chain sierpPoset 2) (a : Fin 0 → t2Presheaf.alg (chainHead c)),
          let := t2Presheaf.modGroup (chainLast c); gsSimpDiff t2Presheaf c₁ c a = 0) ∧
        (∀ {U V : Bool} (h : sierpPoset.le V U) (x : t2Presheaf.alg U),
          let := t2Presheaf.algRing V; let := t2Presheaf.modGroup V
          d₁ (singletonChain sierpPoset V) (fun _ => t2Presheaf.resAlg h x) -
            t2Presheaf.resMod h (d₁ (singletonChain sierpPoset U) (fun _ => x)) =
            (t2Presheaf.bimod V).lsmul (t2Presheaf.resAlg h x) (c₁ (edgeChain sierpPoset h) Fin.elim0) -
            (t2Presheaf.bimod V).rsmul (c₁ (edgeChain sierpPoset h) Fin.elim0) (t2Presheaf.resAlg h x)) ∧
        (∀ (U : Bool) (x y : t2Presheaf.alg U),
          let := t2Presheaf.algRing U; let := t2Presheaf.modGroup U
          d₁ (singletonChain sierpPoset U) (fun _ => x * y) =
            (t2Presheaf.bimod U).lsmul x (d₁ (singletonChain sierpPoset U) (fun _ => y)) +
            (t2Presheaf.bimod U).rsmul (d₁ (singletonChain sierpPoset U) (fun _ => x)) y) := by
      refine ⟨hS, fun {U V} h x => ?_, fun U x y => ?_⟩
      · cases U <;> cases V
        · dsimp only [t2Presheaf] at x
          change (0 : Int) - 0 = x * 0 - 0 * x; simp
        · exact False.elim (by cases h with | inl h1 => cases h1 | inr h2 => cases h2)
        · dsimp only [t2Presheaf] at x
          change (0 : Int) - 0 = x.a * 1 - 1 * x.a; simp
        · dsimp only [t2Presheaf] at x
          change (⟨0, x.b, 0⟩ : T2Z) - ⟨0, x.b, 0⟩ = x * 0 - 0 * x
          rw [sub_self, mul_zero, zero_mul, sub_self]
      · cases U
        · dsimp only [t2Presheaf] at x y
          change (0 : Int) = x * 0 + 0 * y; simp
        · rcases x with ⟨a₁, b₁, c₁'⟩; rcases y with ⟨a₂, b₂, c₂'⟩
          change (⟨0, a₁ * b₂ + b₁ * c₂', 0⟩ : T2Z) =
            ⟨a₁, b₁, c₁'⟩ * ⟨0, b₂, 0⟩ + ⟨0, b₁, 0⟩ * ⟨a₂, b₂, c₂'⟩
          apply (T2Z.mk.injEq ..).mpr
          refine ⟨?_, ?_, ?_⟩
          · change (0 : Int) = a₁ * 0 + 0 * a₂; simp
          · change a₁ * b₂ + b₁ * c₂' = (a₁ * b₂ + b₁ * 0) + (0 * b₂ + b₁ * c₂'); simp
          · change (0 : Int) = c₁' * 0 + 0 * c₂'; simp
    exact ⟨c₁, d₁, rfl, rfl, (hiff.mpr hcond).1, (hiff.mpr hcond).2.1, (hiff.mpr hcond).2.2⟩

end OMA.S_mo_408126

theorem OMA.solution : type_of% @OMA.S_mo_408126.main :=
  ⟨OMA.S_mo_408126.part1, OMA.S_mo_408126.part2, OMA.S_mo_408126.part3, OMA.S_mo_408126.part4⟩
