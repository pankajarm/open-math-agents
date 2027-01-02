import OMAStatements.S_oeis_a058347_c2
import Mathlib

namespace A058347C2Proof
open OMA.S_oeis_a058347_c2 Finset

lemma scan_any {α : Type} (p : α → Bool) (l : List α) : (scanUntil p l).any p = l.any p := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [scanUntil, h, ih]

lemma scan_append {α : Type} (p : α → Bool) (l₁ l₂ : List α) :
    scanUntil p (l₁ ++ l₂) = if l₁.any p then scanUntil p l₁ else l₁ ++ scanUntil p l₂ := by
  induction l₁ with
  | nil => simp [scanUntil]
  | cons a l ih =>
    by_cases h : p a
    · simp [scanUntil, h]
    · simp only [List.cons_append, scanUntil, h, ih]
      by_cases h2 : l.any p <;> simp [h, h2]

lemma scan_sub {α : Type} (p : α → Bool) (l : List α) : ∀ y ∈ scanUntil p l, y ∈ l := by
  induction l with
  | nil => simp [scanUntil]
  | cons a l ih =>
    intro y hy
    by_cases h : p a
    · simp [scanUntil, h] at hy; simp [hy]
    · simp [scanUntil, h] at hy
      rcases hy with hy | hy
      · simp [hy]
      · exact List.mem_cons_of_mem _ (ih y hy)

lemma scan_update {k : ℕ} (x : Fin k → Bool) (c : Fin k) (b : Bool) (l : List (Fin k))
    (hc : c ∉ scanUntil x l) : scanUntil (Function.update x c b) l = scanUntil x l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hca : c ≠ a := by
      intro h; subst h; apply hc; by_cases h : x c <;> simp [scanUntil, h]
    have hu : Function.update x c b a = x a := Function.update_of_ne (Ne.symm hca) _ _
    by_cases h : x a
    · simp [scanUntil, h, hu]
    · simp only [scanUntil, hu, h] at hc ⊢
      simp at hc ⊢
      exact ih hc.2

lemma scan_reach {k : ℕ} (x : Fin k → Bool) (c : Fin k) (l : List (Fin k))
    (hc : c ∈ scanUntil x l) :
    c ∈ (scanUntil (Function.update x c true) l).filter (Function.update x c true) := by
  induction l with
  | nil => simp [scanUntil] at hc
  | cons a l ih =>
    by_cases hca : c = a
    · subst hca; simp [scanUntil]
    · have hu : Function.update x c true a = x a := Function.update_of_ne (Ne.symm hca) _ _
      by_cases h : x a
      · simp [scanUntil, h] at hc; exact absurd hc hca
      · simp [scanUntil, h, hca] at hc
        simp only [scanUntil, hu, h]
        simpa [List.filter_cons, hu, h] using ih hc

lemma scan_filter {α : Type} (p : α → Bool) (l : List α) (h : l.any p) :
    ∃ c ∈ l, p c ∧ (scanUntil p l).filter p = [c] := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : p a
    · exact ⟨a, by simp, ha, by simp [scanUntil, ha]⟩
    · have hl : l.any p := by simpa [ha] using h
      obtain ⟨c, hc, hpc, he⟩ := ih hl
      exact ⟨c, List.mem_cons_of_mem _ hc, hpc, by simp [scanUntil, ha, List.filter_cons, he]⟩

/-! ### splitting a sum over rows at one column -/

lemma sum_split {k : ℕ} (c : Fin k) (f : (Fin k → Bool) → ℚ) :
    2 * ∑ x, f x = ∑ x, (f (Function.update x c true) + f (Function.update x c false)) := by
  let σ : (Fin k → Bool) → (Fin k → Bool) := fun x => Function.update x c (!x c)
  have hσ : Function.Involutive σ := by
    intro x; simp [σ]
  have h1 : ∑ x, f (σ x) = ∑ x, f x := Equiv.sum_comp hσ.toPerm f
  have h2 : ∀ x, f (Function.update x c true) + f (Function.update x c false) = f x + f (σ x) := by
    intro x
    by_cases hx : x c
    · have : Function.update x c true = x := by rw [← hx]; exact Function.update_eq_self c x
      simp [σ, hx, this]
    · have hx' : x c = false := by simpa using hx
      have : Function.update x c false = x := by rw [← hx']; exact Function.update_eq_self c x
      simp [σ, hx', this, add_comm]
  rw [Finset.sum_congr rfl (fun x _ => h2 x), Finset.sum_add_distrib, h1]; ring


lemma card_rows (k : ℕ) : (Fintype.card (Fin k → Bool) : ℚ) = 2 ^ k := by simp

lemma sum_scan_len {k : ℕ} (L : List (Fin k)) (hL : L.Nodup) :
    (2 : ℚ) ^ L.length * ∑ x : Fin k → Bool, ((scanUntil x L).length : ℚ) =
      2 ^ (k + 1) * (2 ^ L.length - 1) := by
  induction L with
  | nil => simp [scanUntil]
  | cons c L ih =>
    rw [List.nodup_cons] at hL
    have h2 := sum_split c (fun x => ((scanUntil x (c :: L)).length : ℚ))
    have h3 : ∀ x : Fin k → Bool, ((scanUntil (Function.update x c true) (c :: L)).length : ℚ) +
        (scanUntil (Function.update x c false) (c :: L)).length = 2 + (scanUntil x L).length := by
      intro x
      have hn : c ∉ scanUntil x L := fun h => hL.1 (scan_sub _ _ _ h)
      simp [scanUntil, scan_update x c false L hn]; ring
    rw [Finset.sum_congr rfl (fun x _ => h3 x), Finset.sum_add_distrib] at h2
    simp only [Finset.sum_const, Finset.card_univ, card_rows, nsmul_eq_mul] at h2
    have := ih hL.2
    simp only [List.length_cons, pow_succ] at *
    linear_combination (2 : ℚ) ^ L.length * h2 + this

lemma any_update {k : ℕ} (x : Fin k → Bool) (c : Fin k) (b : Bool) (L : List (Fin k))
    (hc : c ∉ L) : L.any (Function.update x c b) = L.any x := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.mem_cons, not_or] at hc
    simp [Function.update_of_ne (Ne.symm hc.1), ih hc.2]

lemma sum_none {k : ℕ} (L : List (Fin k)) (hL : L.Nodup) :
    (2 : ℚ) ^ L.length * ∑ x : Fin k → Bool, (if L.any x then 0 else 1 : ℚ) = 2 ^ k := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.nodup_cons] at hL
    have h2 := sum_split c (fun x => (if (c :: L).any x then 0 else 1 : ℚ))
    have h3 : ∀ x : Fin k → Bool, (if (c :: L).any (Function.update x c true) then 0 else 1 : ℚ) +
        (if (c :: L).any (Function.update x c false) then 0 else 1 : ℚ) =
          (if L.any x then 0 else 1 : ℚ) := by
      intro x
      have : L.any (Function.update x c false) = L.any x := by
        exact any_update x c false L hL.1
      simp [this]
    rw [Finset.sum_congr rfl (fun x _ => h3 x)] at h2
    have := ih hL.2
    simp only [List.length_cons, pow_succ] at *
    linear_combination (2 : ℚ) ^ L.length * h2 + this

lemma columns_perm {k : ℕ} (s : Finset (Fin k)) :
    (columns k s false ++ columns k s true).Perm (List.finRange k) := by
  have h := List.filter_append_perm (fun c => decide (c ∈ s) == false) (List.finRange k)
  have e : (List.finRange k).filter (fun c => !(decide (c ∈ s) == false)) = columns k s true := by
    unfold columns; apply List.filter_congr; intro c _; by_cases hc : c ∈ s <;> simp [hc]
  rw [e] at h; exact h

lemma columns_nodup {k : ℕ} (s : Finset (Fin k)) : (columns k s false ++ columns k s true).Nodup :=
  (columns_perm s).nodup_iff.2 (List.nodup_finRange k)

lemma columns_len {k : ℕ} (s : Finset (Fin k)) : (columns k s false ++ columns k s true).length = k := by
  rw [(columns_perm s).length_eq, List.length_finRange]

lemma mem_columns {k : ℕ} (s : Finset (Fin k)) (b : Bool) (c : Fin k) :
    c ∈ columns k s b ↔ decide (c ∈ s) = b := by
  simp [columns]

lemma columns_false_len {k : ℕ} (s : Finset (Fin k)) : (columns k s false).length = #(univ \ s) := by
  have hn : (columns k s false).Nodup := (List.nodup_append.1 (columns_nodup s)).1
  rw [← List.toFinset_card_of_nodup hn]
  congr 1; ext c; simp [mem_columns]

lemma scan_none {α : Type} (p : α → Bool) (l : List α) (h : ¬ l.any p) : scanUntil p l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : ¬ p a := by intro h'; exact h (by simp [h'])
    have hl : ¬ l.any p := by intro h'; exact h (by simp [h'])
    simp [scanUntil, ha, ih hl]

lemma rowStep_len {k : ℕ} (s : Finset (Fin k)) (x : Fin k → Bool) :
    (rowStep s x).1.length = (scanUntil x (columns k s false ++ columns k s true)).length := by
  by_cases h : (columns k s false).any x
  · have h' : (scanUntil x (columns k s false)).any x := by rw [scan_any]; exact h
    simp [rowStep, h', scan_append, h]
  · have h' : ¬ (scanUntil x (columns k s false)).any x := by rw [scan_any]; exact h
    simp [rowStep, h', scan_append, h, scan_none x _ h]

lemma sum_rowStep_len {k : ℕ} (s : Finset (Fin k)) :
    ∑ x : Fin k → Bool, ((rowStep s x).1.length : ℚ) = 2 ^ (k + 1) - 2 := by
  have h := sum_scan_len _ (columns_nodup s)
  rw [columns_len] at h
  simp only [rowStep_len]
  have h2 : (0 : ℚ) < 2 ^ k := by positivity
  apply mul_left_cancel₀ h2.ne'
  push_cast at h ⊢
  rw [h]; ring

/-! ### one row step -/

lemma filter_update {k : ℕ} (x : Fin k → Bool) (c : Fin k) (b : Bool) (L : List (Fin k))
    (hc : c ∉ L) : L.filter (Function.update x c b) = L.filter x := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.mem_cons, not_or] at hc
    simp [List.filter_cons, Function.update_of_ne (Ne.symm hc.1), ih hc.2]

lemma rowStep_sub {k : ℕ} (s : Finset (Fin k)) (x : Fin k → Bool) : s ⊆ (rowStep s x).2 := by
  unfold rowStep; split_ifs <;> simp

lemma rowPhase_sub {k : ℕ} (R : List (Fin k → Bool)) : ∀ s : Finset (Fin k), s ⊆ (rowPhase R s).2 := by
  induction R with
  | nil => intro s; simp [rowPhase]
  | cons x R ih => intro s; exact (rowStep_sub s x).trans (ih _)

lemma scan_in_row {k : ℕ} (s : Finset (Fin k)) (x : Fin k → Bool) (c : Fin k)
    (h : c ∈ scanUntil x (columns k s false)) : c ∈ (rowStep s x).1 := by
  unfold rowStep; split_ifs <;> simp [h]

lemma row_in_scan {k : ℕ} (s : Finset (Fin k)) (x : Fin k → Bool) (c : Fin k) (hs : c ∉ s)
    (h : c ∈ (rowStep s x).1) : c ∈ scanUntil x (columns k s false) := by
  unfold rowStep at h; split_ifs at h
  · exact h
  · rcases List.mem_append.1 h with h | h
    · exact h
    · have := (mem_columns s true c).1 (scan_sub _ _ _ h); simp [hs] at this

lemma rowStep_skip {k : ℕ} (s : Finset (Fin k)) (x : Fin k → Bool) (c : Fin k) (b : Bool)
    (hs : c ∉ s) (h : c ∉ (rowStep s x).1) : rowStep s (Function.update x c b) = rowStep s x := by
  have hu : c ∉ scanUntil x (columns k s false) := fun h' => h (scan_in_row s x c h')
  have e1 := scan_update x c b _ hu
  have hS : c ∉ columns k s true := by rw [mem_columns]; simp [hs]
  have e2 := scan_update x c b _ (fun h' => hS (scan_sub _ _ _ h'))
  unfold rowStep
  rw [e1, any_update x c b _ hu, filter_update x c b _ hu, e2]

lemma rowStep_notin {k : ℕ} (s : Finset (Fin k)) (x : Fin k → Bool) (c : Fin k)
    (hs : c ∉ s) (hx : x c = false) : c ∉ (rowStep s x).2 := by
  unfold rowStep; split_ifs <;> simp [hs, hx]

lemma rowStep_reach {k : ℕ} (s : Finset (Fin k)) (x : Fin k → Bool) (c : Fin k)
    (hs : c ∉ s) (h : c ∈ (rowStep s x).1) : c ∈ (rowStep s (Function.update x c true)).2 := by
  have h1 := scan_reach x c _ (row_in_scan s x c hs h)
  have h2 : (scanUntil (Function.update x c true) (columns k s false)).any (Function.update x c true) := by
    rw [List.mem_filter] at h1; exact List.any_eq_true.2 ⟨c, h1.1, h1.2⟩
  unfold rowStep; rw [if_pos h2]
  simp only [Finset.mem_union, List.mem_toFinset]; exact Or.inr h1

lemma rowStep_card {k : ℕ} (s : Finset (Fin k)) (x : Fin k → Bool) :
    (#(univ \ (rowStep s x).2) : ℚ) + (if (columns k s false).any x then 1 else 0) = #(univ \ s) := by
  by_cases h : (columns k s false).any x
  · obtain ⟨c, hc, _, he⟩ := scan_filter x _ h
    have h' : (scanUntil x (columns k s false)).any x := by rw [scan_any]; exact h
    have hcs : c ∉ s := by have := (mem_columns s false c).1 hc; simpa using this
    have e : univ \ s = insert c (univ \ (rowStep s x).2) := by
      ext d; simp [rowStep, h', he]; by_cases hd : d = c <;> simp [hd, hcs]
    have hn : c ∉ univ \ (rowStep s x).2 := by simp [rowStep, h', he]
    rw [e, Finset.card_insert_of_notMem hn, if_pos h]; push_cast; ring
  · have h' : ¬ (scanUntil x (columns k s false)).any x := by rw [scan_any]; exact h
    simp [rowStep, h', h]

lemma unchecked_cons {k : ℕ} (x : Fin k → Bool) (R : List (Fin k → Bool)) (l : List (Fin k))
    (ch : List (List (Fin k))) (c : Fin k) :
    unchecked (x :: R) (l :: ch) c = if c ∈ l then unchecked R ch c else x :: unchecked R ch c := by
  by_cases h : c ∈ l <;> simp [unchecked, List.filter_cons, h]

/-! ### sums over all matrices, row by row -/

lemma rsum_succ {k n : ℕ} (f : List (Fin k → Bool) → ℚ) :
    ∑ M : Fin (n + 1) → Fin k → Bool, f (List.ofFn M) =
      ∑ x : Fin k → Bool, ∑ M : Fin n → Fin k → Bool, f (x :: List.ofFn M) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Fin k → Bool)), Fintype.sum_prod_type]
  simp [Fin.consEquiv, List.ofFn_succ]

lemma rsum_const {k n : ℕ} (a : ℚ) :
    ∑ _M : Fin n → Fin k → Bool, a = 2 ^ (n * k) * a := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; ring

noncomputable def P1 {k : ℕ} (R : List (Fin k → Bool)) (s : Finset (Fin k)) : ℚ :=
  (((rowPhase R s).1.map List.length).sum : ℕ)

noncomputable def Uns {k : ℕ} (R : List (Fin k → Bool)) (s : Finset (Fin k)) : ℚ :=
  (#(univ \ (rowPhase R s).2) : ℕ)

noncomputable def Ec {k : ℕ} (R : List (Fin k → Bool)) (s : Finset (Fin k)) (c : Fin k) : ℚ :=
  if c ∈ (rowPhase R s).2 then 0 else 1

noncomputable def C2 {k : ℕ} (R : List (Fin k → Bool)) (s : Finset (Fin k)) (c : Fin k) : ℚ :=
  ((scanUntil (fun x => x c) (unchecked R (rowPhase R s).1 c)).length : ℕ)

lemma sum_P1 {k : ℕ} (n : ℕ) : ∀ s : Finset (Fin k),
    ∑ M : Fin n → Fin k → Bool, P1 (List.ofFn M) s * 2 ^ k = n * 2 ^ (n * k) * (2 ^ (k + 1) - 2) := by
  induction n with
  | zero => intro s; simp [P1, rowPhase]
  | succ n ih =>
    intro s
    have hs := rsum_succ (n := n) (fun R => P1 R s * 2 ^ k)
    try simp only at hs
    rw [hs]
    have h : ∀ x : Fin k → Bool, ∀ R, P1 (x :: R) s = (rowStep s x).1.length + P1 R (rowStep s x).2 := by
      intro x R; simp [P1, rowPhase]
    simp only [h, add_mul, Finset.sum_add_distrib, ih, rsum_const]
    simp_rw [show ∀ x : Fin k → Bool, (2 : ℚ) ^ (n * k) * (((rowStep s x).1.length : ℚ) * 2 ^ k) =
      (2 ^ (n * k) * 2 ^ k) * ((rowStep s x).1.length : ℚ) from fun x => by ring]
    rw [← Finset.mul_sum, sum_rowStep_len]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_rows]
    push_cast; ring

noncomputable def e : ℕ → ℕ → ℚ
  | 0, u => u
  | n + 1, u => e n u / 2 ^ u + (1 - 1 / 2 ^ u) * e n (u - 1)

lemma sum_Uns {k : ℕ} (n : ℕ) : ∀ s : Finset (Fin k),
    ∑ M : Fin n → Fin k → Bool, Uns (List.ofFn M) s = 2 ^ (n * k) * e n #(univ \ s) := by
  induction n with
  | zero => intro s; simp [Uns, rowPhase, e]
  | succ n ih =>
    intro s
    have hs := rsum_succ (n := n) (fun R => Uns R s)
    try simp only at hs
    rw [hs]
    have h : ∀ x : Fin k → Bool, ∀ R, Uns (x :: R) s = Uns R (rowStep s x).2 := by
      intro x R; simp [Uns, rowPhase]
    simp only [h, ih]
    set u := #(univ \ s)
    have hx : ∀ x : Fin k → Bool, e n #(univ \ (rowStep s x).2) =
        e n (u - 1) + (e n u - e n (u - 1)) * (if (columns k s false).any x then 0 else 1) := by
      intro x
      have hc := rowStep_card s x
      by_cases ha : (columns k s false).any x
      · rw [if_pos ha] at hc ⊢
        have : #(univ \ (rowStep s x).2) = u - 1 := by
          have : (#(univ \ (rowStep s x).2) : ℚ) + 1 = (u : ℚ) := hc
          have h2 : #(univ \ (rowStep s x).2) + 1 = u := by exact_mod_cast this
          omega
        rw [this]; ring
      · rw [if_neg ha] at hc ⊢
        have : #(univ \ (rowStep s x).2) = u := by exact_mod_cast (by simpa using hc)
        rw [this]; ring
    rw [← Finset.mul_sum]
    simp only [hx, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hn := sum_none (columns k s false) (List.nodup_append.1 (columns_nodup s)).1
    rw [columns_false_len] at hn
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_rows]
    have hp : (2 : ℚ) ^ u ≠ 0 := by positivity
    have : ∑ x : Fin k → Bool, (if (columns k s false).any x then 0 else 1 : ℚ) = 2 ^ k / 2 ^ u := by
      field_simp; linarith
    rw [this, e]
    rw [show (n + 1) * k = n * k + k by ring, pow_add]
    field_simp
    ring

lemma Ec_mem {k : ℕ} (R : List (Fin k → Bool)) (s : Finset (Fin k)) (c : Fin k) (h : c ∈ s) :
    Ec R s c = 0 := by simp [Ec, rowPhase_sub R s h]

lemma Ec_cons {k : ℕ} (x : Fin k → Bool) (R : List (Fin k → Bool)) (s : Finset (Fin k)) (c : Fin k) :
    Ec (x :: R) s c = Ec R (rowStep s x).2 c := rfl

lemma C2_cons {k : ℕ} (x : Fin k → Bool) (R : List (Fin k → Bool)) (s : Finset (Fin k)) (c : Fin k) :
    C2 (x :: R) s c = if c ∈ (rowStep s x).1 then C2 R (rowStep s x).2 c
      else (if x c then 1 else 1 + C2 R (rowStep s x).2 c) := by
  unfold C2
  simp only [rowPhase, unchecked_cons]
  by_cases h : c ∈ (rowStep s x).1
  · simp [h]
  · by_cases hx : x c
    · simp [h, hx, scanUntil]
    · simp [h, hx, scanUntil]; ring

lemma sum_D {k : ℕ} (n : ℕ) : ∀ (s : Finset (Fin k)) (c : Fin k), c ∉ s →
    ∑ M : Fin n → Fin k → Bool, Ec (List.ofFn M) s c * (2 - C2 (List.ofFn M) s c) =
      2 ^ (n * k) * 2 / 2 ^ n := by
  induction n with
  | zero => intro s c hc; simp [Ec, C2, rowPhase, unchecked, scanUntil, hc]
  | succ n ih =>
    intro s c hc
    have hs := rsum_succ (n := n) (fun R => Ec R s c * (2 - C2 R s c))
    try simp only at hs
    rw [hs]
    set F : (Fin k → Bool) → ℚ := fun x => ∑ M : Fin n → Fin k → Bool,
      Ec (x :: List.ofFn M) s c * (2 - C2 (x :: List.ofFn M) s c) with hF
    have key : ∀ x, F (Function.update x c true) + F (Function.update x c false) =
        2 ^ (n * k) * 2 / 2 ^ n := by
      intro x
      set x0 := Function.update x c false
      have hx0 : x0 c = false := by simp [x0]
      have hT : Function.update x c true = Function.update x0 c true := by simp [x0]
      rw [hT]
      have hn0 := rowStep_notin s x0 c hc hx0
      by_cases hr : c ∈ (rowStep s x0).1
      · have hin := rowStep_reach s x0 c hc hr
        have h1 : F (Function.update x0 c true) = 0 := by
          simp only [hF, Ec_cons, Ec_mem _ _ _ hin, zero_mul, Finset.sum_const_zero]
        have h2 : F x0 = 2 ^ (n * k) * 2 / 2 ^ n := by
          rw [← ih _ c hn0]
          simp only [hF, Ec_cons, C2_cons, if_pos hr]
        rw [h1, h2, zero_add]
      · have he := rowStep_skip s x0 c true hc hr
        have h1 : F (Function.update x0 c true) = ∑ M : Fin n → Fin k → Bool,
            Ec (List.ofFn M) (rowStep s x0).2 c * (2 - 1) := by
          simp only [hF, Ec_cons, C2_cons, he, if_neg hr, Function.update_self, if_true]
        have h2 : F x0 = ∑ M : Fin n → Fin k → Bool,
            Ec (List.ofFn M) (rowStep s x0).2 c * (2 - (1 + C2 (List.ofFn M) (rowStep s x0).2 c)) := by
          simp only [hF, Ec_cons, C2_cons, if_neg hr, hx0]; rfl
        rw [h1, h2, ← Finset.sum_add_distrib, ← ih _ c hn0]
        apply Finset.sum_congr rfl; intro M _; ring
    have h2 := sum_split c F
    rw [Finset.sum_congr rfl (fun x _ => key x), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_rows] at h2
    have hp : (2 : ℚ) ^ n ≠ 0 := by positivity
    rw [show (n + 1) * k = n * k + k by ring, pow_add, pow_succ]
    field_simp
    field_simp at h2
    linear_combination h2

/-! ### the total count -/

lemma checks_eq {n k : ℕ} (M : Fin n → Fin k → Bool) :
    (checks M : ℚ) = P1 (List.ofFn M) ∅ + 2 * Uns (List.ofFn M) ∅ -
      ∑ c, Ec (List.ofFn M) ∅ c * (2 - C2 (List.ofFn M) ∅ c) := by
  have h1 : ∀ S : Finset (Fin k), ∀ f : Fin k → ℚ,
      ∑ c ∈ univ \ S, f c = ∑ c, (if c ∈ S then 0 else 1) * f c := by
    intro S f
    rw [show univ \ S = univ.filter (fun c => c ∉ S) by ext; simp, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro c _; split_ifs <;> simp
  have h2 : ∀ S : Finset (Fin k), ((#(univ \ S) : ℕ) : ℚ) = ∑ c, (if c ∈ S then 0 else 1 : ℚ) := by
    intro S
    rw [Finset.cast_card, h1 S (fun _ => 1)]; simp
  unfold checks P1 Uns Ec C2
  rw [Nat.cast_add, Nat.cast_sum, h1, h2, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro c _; ring

noncomputable def Φ (n k : ℕ) : ℚ :=
  n * 2 ^ (n * k) * (2 ^ (k + 1) - 2) / 2 ^ k + 2 * 2 ^ (n * k) * e n k - k * 2 ^ (n * k) * 2 / 2 ^ n

lemma Tcount_eq (n k : ℕ) : (Tcount n k : ℚ) = Φ n k := by
  unfold Tcount
  push_cast
  simp only [checks_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hD : ∀ c : Fin k, ∑ M : Fin n → Fin k → Bool,
      Ec (List.ofFn M) ∅ c * (2 - C2 (List.ofFn M) ∅ c) = 2 ^ (n * k) * 2 / 2 ^ n :=
    fun c => sum_D n ∅ c (Finset.notMem_empty c)
  have hP := sum_P1 (k := k) n ∅
  rw [← Finset.sum_mul] at hP
  simp only [hD, sum_Uns, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sdiff_empty, Finset.card_univ]
  have hk : (2 : ℚ) ^ k ≠ 0 := by positivity
  have : ∑ M : Fin n → Fin k → Bool, P1 (List.ofFn M) ∅ = n * 2 ^ (n * k) * (2 ^ (k + 1) - 2) / 2 ^ k := by
    rw [← hP]; field_simp
  rw [this, Φ]; ring

lemma e_zero (n : ℕ) : e n 0 = 0 := by
  induction n with
  | zero => simp [e]
  | succ n ih => simp [e, ih]

theorem T_eq : ∀ n k : ℕ, (T n k : ℚ) = Φ n k
  | 0, k => by simp [T, Φ, e]; ring
  | 1, 0 => by simp [T, Φ, e]
  | 1, k + 1 => by
    simp only [T, Φ, e]; push_cast
    have : (2 : ℚ) ^ (k + 1) ≠ 0 := by positivity
    field_simp; ring
  | n + 2, 0 => by simp [T, Φ, e_zero]
  | n + 2, 1 => by
    rw [T]; push_cast; rw [T_eq (n + 1) 1]
    simp only [Φ]
    rw [show e (n + 2) 1 = e (n + 1) 1 / 2 ^ 1 + (1 - 1 / 2 ^ 1) * e (n + 1) (1 - 1) from rfl]
    simp only [Nat.sub_self, e_zero]; push_cast
    field_simp; ring
  | n + 2, k + 2 => by
    rw [T]
    push_cast [Nat.cast_sub (Nat.le_self_pow (by omega : k + 3 ≠ 0) 2),
      Nat.cast_sub (Nat.one_le_two_pow (n := k + 2))]
    rw [T_eq (n + 1) (k + 2), T_eq (n + 1) (k + 1)]
    simp only [Φ]
    rw [show e (n + 2) (k + 2) = e (n + 1) (k + 2) / 2 ^ (k + 2) +
      (1 - 1 / 2 ^ (k + 2)) * e (n + 1) (k + 2 - 1) from rfl]
    simp only [show k + 2 - 1 = k + 1 by omega]
    push_cast
    field_simp
    ring


section parent
open OMA.S_oeis_a058347_c2 Nat

/-- The former edition's proof from upstream main, with the namespace renamed. -/
theorem parent_symm : ∀ n k : ℕ, T n k = T k n := by
  let S (n k : ℕ) : ℚ := T n k/2^(n*k)
  let q (n : ℕ) : ℚ := (2^n)⁻¹
  have t n : T n 0 = 0 := by rcases n with _ | _ | n <;> simp [T]
  have z n : S 0 n = 0 ∧ S n 0 = 0 ∧ S 1 n = n ∧ q (n+1) = q n/2 ∧ q 0 = 1 := by
    rcases n with _ | n <;> simp [S, T, q, t] <;> ring
  have v n k : S (n+1) (k+1) = q (k+1)*S n (k+1)+(1-q (k+1))*(S n k+2+2*n*q (k+1))+2*(k-1)*q (n+1)+4*q (n+1)*q (k+1) := by
    simp only [S, q]
    match n, k with
    | 0, _ | _+1, 0 =>
      simp [T, t]
      field_simp
      ring
    | n+1, k+1 =>
      rw [T]
      push_cast [cast_sub (le_self_pow (by omega : k+3 ≠ 0) 2), cast_sub (Nat.one_le_two_pow (n := k+2))]
      field_simp
      ring
  have s N : ∀ n k, n+k < N → S n k = S k n := by
    induction N with
    | zero => simp
    | succ N H =>
      rintro (_ | _ | n) (_ | _ | k) h
      any_goals simp [z]
      · grind
      · grind
      linear_combination (norm := (simp only [z]; push_cast; ring)) v (n+1) (k+1)-v (k+1) (n+1)+q k/4*(H (n+1) (k+2) (by omega)+v (k+1) n)+q n/4*(H (n+2) (k+1) (by omega)-v (n+1) k)-(1-q n/2)/2*(v n k+q k/2*H n (k+1) (by omega)+(1-q k/2)*H n k (by omega))+(1-q k/2)/2*(v k n-q n/2*H (n+1) k (by omega))+(3-q k/2-q n/2-q n*q k/4)/2*H (n+1) (k+1) (by omega)
  intro n k
  simpa [S, mul_comm k n] using s _ n k (by omega : _ < n+k+1)

end parent

end A058347C2Proof

open OMA.S_oeis_a058347_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a058347_c2.main := by
  have h2 : ∀ n k : ℕ, Tcount n k = T n k := fun n k => by
    exact_mod_cast (A058347C2Proof.Tcount_eq n k).trans (A058347C2Proof.T_eq n k).symm
  exact ⟨A058347C2Proof.parent_symm, h2, fun n k => by rw [h2, h2, A058347C2Proof.parent_symm]⟩
