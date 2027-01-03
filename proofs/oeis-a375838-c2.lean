import OMAStatements.S_oeis_a375838_c2

/-!
Proof of OMA.S_oeis_a375838_c2.main.
Credit: @pankajarm (corrected edition oeis-a375838-c2).
The proof of Kurkov's array identity `R n 0 = a n` (`Kurkov.result`) is adapted from
`proofs/oeis-a375838.lean` on upstream main by @mbilenko03 (PR 44635; parent statement PR 44571
by @mbilenko03), as shortened by @ANaka (current shortest proof on main).
The proofs that `permLt` is a strict partial order and `(RootedChains n).ncard = a n` (via
canonical cycle merging and the Stirling1 cycle-count bijection) are new in this edition.
-/

namespace OMA.P_oeis_a375838_c2

open Finset OMA.S_oeis_a375838_c2

/-! ### 1. Kurkov's array identity `R n 0 = a n` (adapted from parent proof) -/

private def rowPart (n k : ℕ) := ∑ i ∈ range k, R n i
private def total (n : ℕ) := rowPart n (n + 1)

private lemma moment (k t : ℕ) :
    total (t + k) + rowPart (t + k) k =
      ∑ i ∈ range (k + 1), (k + 1).stirlingFirst (i + 1) * total (t + i) := by
  induction k generalizing t with
  | zero => simp [rowPart, Nat.stirlingFirst_self]
  | succ k ih =>
    have step : rowPart (t + k + 1) (k + 1) =
        rowPart (t + k + 1) k + (k + 1) * (total (t + k) + rowPart (t + k) k) := by
      rw [rowPart, sum_range_succ, R, if_pos (by omega)]
      rfl
    have shifted := ih (t + 1)
    rw [show t + 1 + k = t + k + 1 by omega] at shifted
    simp_rw [Nat.stirlingFirst_succ_succ (k + 1), Nat.add_mul ((k + 1) * _), Nat.mul_assoc (k + 1)]
    rw [sum_add_distrib, ← mul_sum,
      sum_range_succ (fun i => (k + 1).stirlingFirst (i + 1) * total (t + i)),
      sum_range_succ' (fun i => (k + 1).stirlingFirst i * total (t + i))]
    simp only [Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self _),
      Nat.stirlingFirst_succ_zero, zero_mul, add_zero]
    rw [← Nat.add_assoc t k 1, step, ← add_assoc, shifted, ih t, add_comm]
    simp only [Nat.add_succ, Nat.succ_add]

private lemma total_eq (n : ℕ) : total n = a (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := moment n 0
    simp only [Nat.zero_add, sum_range_succ, Nat.stirlingFirst_self, one_mul] at h
    have diag : R n n = 1 := by cases n <;> simp [R]
    change rowPart n (n + 1) = _
    rw [rowPart, sum_range_succ, diag, a,
      Fin.sum_univ_eq_sum_range (fun i => (n + 1).stirlingFirst (i + 1) * a (i + 1))]
    have eqsum := sum_congr (s₁ := range n) rfl
      (fun i hi => congrArg ((n + 1).stirlingFirst (i + 1) * ·) (ih i (mem_range.mp hi)))
    rw [← eqsum]
    change rowPart n n + 1 = _
    omega

private theorem kurkov_result (n : ℕ) : R n 0 = a n := by
  cases n with
  | zero => simp [R, a]
  | succ n => simpa [R, total, rowPart] using total_eq n

/-! ### 2. Basic properties of `CanonPerm` and `mergeCycles` -/

private lemma flatten_map_map {α β : Type*} (f : α → β) (L : List (List α)) :
    (L.map (List.map f)).flatten = L.flatten.map f := by
  induction L with
  | nil => rfl
  | cons d ds ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

private lemma canonCycle_ne_nil {n : ℕ} {c : List (Fin n)} (hc : IsCanonCycle c) : c ≠ [] := by
  cases c with
  | nil => exact hc.elim
  | cons _ _ => exact List.cons_ne_nil _ _

private lemma canonCycle_head_le {n : ℕ} {c : List (Fin n)} (hc : IsCanonCycle c)
    {x y : Fin n} (hx : x ∈ c.head?) (hy : y ∈ c) : x ≤ y := by
  cases c with
  | nil => exact hc.elim
  | cons a t =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_rfl
    · exact hc y hy

private lemma canonPerm_nodup_flatten {n : ℕ} (L : CanonPerm n) : L.1.flatten.Nodup :=
  L.2.2.2.nodup_iff.mpr (List.nodup_finRange n)

private lemma canonPerm_head_lt {n : ℕ} (L : CanonPerm n) {i j : Fin L.1.length} (hij : i < j)
    {x y : Fin n} (hx : x ∈ (L.1[i]).head?) (hy : y ∈ (L.1[j]).head?) : x < y :=
  List.pairwise_iff_getElem.mp L.2.2.1 i.1 j.1 i.2 j.2 hij x hx y hy

private lemma canonPerm_head_le {n : ℕ} (L : CanonPerm n) {i j : Fin L.1.length} (hij : i ≤ j)
    {x y : Fin n} (hx : x ∈ (L.1[i]).head?) (hy : y ∈ (L.1[j]).head?) : x ≤ y := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [Option.mem_def] at hx hy
    rw [hx] at hy
    exact le_of_eq (Option.some.inj hy)
  · exact (canonPerm_head_lt L hlt hx hy).le

private lemma canonPerm_head_eq_iff {n : ℕ} (L : CanonPerm n) {i j : Fin L.1.length}
    {x : Fin n} (hx1 : x ∈ (L.1[i]).head?) (hx2 : x ∈ (L.1[j]).head?) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact lt_irrefl x (canonPerm_head_lt L h hx1 hx2)
  · exact lt_irrefl x (canonPerm_head_lt L h hx2 hx1)

private lemma head?_flatten_map {n : ℕ} (L : CanonPerm n) {cyc : List (Fin L.1.length)}
    {j : Fin L.1.length} {t : List (Fin L.1.length)} (hcyc : cyc = j :: t) :
    ((cyc.map fun i => L.1[i]).flatten).head? = (L.1[j]).head? := by
  subst hcyc
  simp only [List.map_cons, List.flatten_cons]
  have hne : L.1[j] ≠ [] := canonCycle_ne_nil (L.2.1 _ (List.getElem_mem j.2))
  cases hLj : L.1[j] with
  | nil => exact (hne hLj).elim
  | cons a rest => simp

private lemma mergeCycles_isCanon {n : ℕ} (L : CanonPerm n) (M : CanonPerm L.1.length) :
    IsCanonCycles n (mergeCycles L M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨cyc, hcyc, rfl⟩ := List.mem_map.mp hc
    have hMcyc := M.2.1 cyc hcyc
    cases cyc with
    | nil => exact hMcyc.elim
    | cons j t =>
      have hLj_canon := L.2.1 _ (List.getElem_mem j.2)
      cases hLj : L.1[j] with
      | nil => exact (canonCycle_ne_nil hLj_canon hLj).elim
      | cons a rest =>
        simp only [List.map_cons, List.flatten_cons, hLj, List.cons_append, IsCanonCycle]
        intro y hy
        rcases List.mem_append.mp hy with hy1 | hy2
        · rw [Fin.getElem_fin] at hLj
          rw [hLj] at hLj_canon
          exact hLj_canon y hy1
        · obtain ⟨d, hd, hyd⟩ := List.mem_flatten.mp hy2
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
          have hji : j ≤ i := hMcyc i hi
          have hLi_canon := L.2.1 _ (List.getElem_mem i.2)
          cases hLi : L.1[i] with
          | nil => exact (canonCycle_ne_nil hLi_canon hLi).elim
          | cons b rest' =>
            have hab : a ≤ b := by
              apply canonPerm_head_le L hji
              · simp [hLj]
              · simp [hLi]
            have hby : b ≤ y := by
              rw [Fin.getElem_fin] at hLi
              exact canonCycle_head_le hLi_canon (by rw [hLi]; rfl) hyd
            exact hab.trans hby
  · unfold mergeCycles
    rw [List.pairwise_map]
    refine M.2.2.1.imp_of_mem fun {c1 c2} hc1 hc2 hlt => ?_
    have h1 := M.2.1 c1 hc1
    have h2 := M.2.1 c2 hc2
    cases c1 with
    | nil => exact h1.elim
    | cons j1 t1 =>
      cases c2 with
      | nil => exact h2.elim
      | cons j2 t2 =>
        intro x hx y hy
        rw [head?_flatten_map L rfl] at hx
        rw [head?_flatten_map L rfl] at hy
        have hj : j1 < j2 := hlt j1 (by simp) j2 (by simp)
        exact canonPerm_head_lt L hj hx hy
  · unfold mergeCycles
    have hflat : (M.1.map fun cyc => (cyc.map fun j => L.1[j]).flatten).flatten =
        (M.1.flatten.map fun j => L.1[j]).flatten := by
      induction M.1 with
      | nil => simp
      | cons c cs ih => simp only [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append, ih]
    rw [hflat]
    have hperm1 : (M.1.flatten.map fun j => L.1[j]).Perm ((List.finRange L.1.length).map fun j => L.1[j]) :=
      M.2.2.2.map _
    have hperm2 : ((List.finRange L.1.length).map fun j => L.1[j]) = L.1 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [hperm2] at hperm1
    exact hperm1.flatten.trans L.2.2.2

private def mergePerm {n : ℕ} (L : CanonPerm n) (M : CanonPerm L.1.length) : CanonPerm n :=
  ⟨mergeCycles L M, mergeCycles_isCanon L M⟩

private lemma mergePerm_length {n : ℕ} (L : CanonPerm n) (M : CanonPerm L.1.length) :
    (mergePerm L M).1.length = M.1.length := by
  simp [mergePerm, mergeCycles]

private lemma flatten_map_getElem_inj {n : ℕ} (L : CanonPerm n) :
    Function.Injective (fun cyc : List (Fin L.1.length) => (cyc.map fun j => L.1[j]).flatten) := by
  intro c1 c2 h
  induction c1 generalizing c2 with
  | nil =>
    cases c2 with
    | nil => rfl
    | cons j2 t2 =>
      simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at h
      have hne := canonCycle_ne_nil (L.2.1 _ (List.getElem_mem j2.2))
      cases hL : L.1[j2] with
      | nil => exact (hne hL).elim
      | cons a r => rw [hL] at h; simp at h
  | cons j1 t1 ih =>
    cases c2 with
    | nil =>
      simp only [List.map_nil, List.flatten_nil, List.map_cons, List.flatten_cons] at h
      have hne := canonCycle_ne_nil (L.2.1 _ (List.getElem_mem j1.2))
      cases hL : L.1[j1] with
      | nil => exact (hne hL).elim
      | cons a r => rw [hL] at h; simp at h
    | cons j2 t2 =>
      have hh : (L.1[j1]).head? = (L.1[j2]).head? := by
        have h1 := congrArg List.head? h
        rw [head?_flatten_map L rfl, head?_flatten_map L rfl] at h1
        exact h1
      have hj1_ne := canonCycle_ne_nil (L.2.1 _ (List.getElem_mem j1.2))
      cases hL1 : L.1[j1] with
      | nil => exact (hj1_ne hL1).elim
      | cons a rest =>
        have hx1 : a ∈ (L.1[j1]).head? := by simp [hL1]
        have hx2 : a ∈ (L.1[j2]).head? := by rw [← hh]; exact hx1
        have heq : j1 = j2 := canonPerm_head_eq_iff L hx1 hx2
        subst heq
        simp only [List.map_cons, List.flatten_cons] at h
        have ht := List.append_cancel_left h
        rw [ih ht]

private lemma mergePerm_injective {n : ℕ} (L : CanonPerm n) :
    Function.Injective (mergePerm L) := by
  intro M1 M2 h
  have hval : mergeCycles L M1 = mergeCycles L M2 := congrArg Subtype.val h
  unfold mergeCycles at hval
  exact Subtype.ext (List.map_injective_iff.mpr (flatten_map_getElem_inj L) hval)

private lemma mergeCycles_assoc {n : ℕ} (L : CanonPerm n) (M1 : CanonPerm L.1.length)
    (M2 : CanonPerm (mergePerm L M1).1.length) :
    let M2' : CanonPerm M1.1.length :=
      ⟨M2.1.map (List.map (Fin.cast (mergePerm_length L M1))), by
        obtain ⟨h1, h2, h3⟩ := M2.2
        have hlen := mergePerm_length L M1
        refine ⟨?_, ?_, ?_⟩
        · intro c hc
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
          have hd' := h1 d hd
          cases d with
          | nil => exact hd'.elim
          | cons x xs =>
            simp only [List.map_cons, IsCanonCycle]
            intro y hy
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
            exact hd' z hz
        · rw [List.pairwise_map]
          refine h2.imp fun h => ?_
          intro x hx y hy
          rw [List.head?_map] at hx hy
          obtain ⟨x0, hx0, rfl⟩ := Option.mem_map.mp hx
          obtain ⟨y0, hy0, rfl⟩ := Option.mem_map.mp hy
          exact h x0 hx0 y0 hy0
        · rw [flatten_map_map]
          have hfin : (List.finRange (mergePerm L M1).1.length).map (Fin.cast hlen) =
              List.finRange M1.1.length := by
            apply List.ext_getElem
            · simp [hlen]
            · intro i hi1 hi2
              simp
          rw [← hfin]
          exact h3.map _⟩
    mergeCycles (mergePerm L M1) M2 = mergeCycles L (mergePerm M1 M2') := by
  intro M2'
  have hcyc : ∀ c : List (Fin (mergePerm L M1).1.length),
      (c.map fun j => (mergePerm L M1).1[j]).flatten =
      ((c.map (Fin.cast (mergePerm_length L M1)) |>.map fun j => M1.1[j]).flatten.map fun i => L.1[i]).flatten := by
    intro c
    induction c with
    | nil => simp
    | cons j t ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append, ih]
      congr 1
      change (mergeCycles L M1)[j.1]'(j.2) =
        ((M1.1[j.1]'(by have := j.2; have := mergePerm_length L M1; omega)).map fun i => L.1[i]).flatten
      simp only [mergeCycles, List.getElem_map]
  change (M2.1.map fun cyc => (cyc.map fun j => (mergePerm L M1).1[j]).flatten) =
    (M2'.1.map fun cyc => (cyc.map fun j => M1.1[j]).flatten).map fun cyc => (cyc.map fun j => L.1[j]).flatten
  simp only [M2', List.map_map]
  refine List.map_congr_left fun cyc _ => ?_
  simpa only [Function.comp_apply, List.map_map] using hcyc cyc

private theorem permLt_irrefl (n : ℕ) (L : CanonPerm n) : ¬ permLt L L := by
  rintro ⟨M, hlt, heq⟩
  have hlen := congrArg List.length heq
  simp only [mergeCycles, List.length_map] at hlen
  omega

private theorem permLt_trans (n : ℕ) (L1 L2 L3 : CanonPerm n)
    (h12 : permLt L1 L2) (h23 : permLt L2 L3) : permLt L1 L3 := by
  obtain ⟨M1, hM1_lt, hM1_eq⟩ := h12
  have hL2 : L2 = mergePerm L1 M1 := Subtype.ext hM1_eq.symm
  subst hL2
  obtain ⟨M2, hM2_lt, hM2_eq⟩ := h23
  have hassoc := mergeCycles_assoc L1 M1 M2
  set M2' : CanonPerm M1.1.length :=
    ⟨M2.1.map (List.map (Fin.cast (mergePerm_length L1 M1))), by
      obtain ⟨h1, h2, h3⟩ := M2.2
      have hlen := mergePerm_length L1 M1
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
        have hd' := h1 d hd
        cases d with
        | nil => exact hd'.elim
        | cons x xs =>
          simp only [List.map_cons, IsCanonCycle]
          intro y hy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          exact hd' z hz
      · rw [List.pairwise_map]
        refine h2.imp fun h => ?_
        intro x hx y hy
        rw [List.head?_map] at hx hy
        obtain ⟨x0, hx0, rfl⟩ := Option.mem_map.mp hx
        obtain ⟨y0, hy0, rfl⟩ := Option.mem_map.mp hy
        exact h x0 hx0 y0 hy0
      · rw [flatten_map_map]
        have hfin : (List.finRange (mergePerm L1 M1).1.length).map (Fin.cast hlen) =
            List.finRange M1.1.length := by
          apply List.ext_getElem
          · simp [hlen]
          · intro i hi1 hi2
            simp
        rw [← hfin]
        exact h3.map _⟩
  refine ⟨mergePerm M1 M2', ?_, ?_⟩
  · rw [mergePerm_length]
    have hlen1 : M2'.1.length = M2.1.length := by simp [M2']
    have hlen2 : (mergePerm L1 M1).1.length = M1.1.length := mergePerm_length L1 M1
    omega
  · rw [← hassoc, hM2_eq]

/-! ### 3. Counting `CanonPerm n` by cycle count = `Nat.stirlingFirst n k` -/

private def canonByLen (n k : ℕ) : Set (CanonPerm n) :=
  {L | L.1.length = k}

private def insertAfterList {n : ℕ} (x : Fin n) : List (Fin n) → List (Fin (n + 1))
  | [] => []
  | y :: ys =>
    if y = x then y.castSucc :: Fin.last n :: ys.map Fin.castSucc
    else y.castSucc :: insertAfterList x ys

private lemma insertAfterList_of_not_mem {n : ℕ} (x : Fin n) {l : List (Fin n)} (hx : x ∉ l) :
    insertAfterList x l = l.map Fin.castSucc := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    have hne : y ≠ x := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
    simp [insertAfterList, hne, ih hxs]

private lemma insertAfterList_head? {n : ℕ} (x : Fin n) (l : List (Fin n)) :
    (insertAfterList x l).head? = l.head?.map Fin.castSucc := by
  cases l with
  | nil => rfl
  | cons y ys =>
    simp only [insertAfterList, List.head?_cons, Option.map_some]
    split_ifs <;> rfl

private lemma insertAfterList_isCanon {n : ℕ} (x : Fin n) {l : List (Fin n)}
    (hl : IsCanonCycle l) : IsCanonCycle (insertAfterList x l) := by
  cases l with
  | nil => exact hl.elim
  | cons y ys =>
    simp only [insertAfterList]
    split_ifs with hyx
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Fin.le_last _
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
        exact Fin.castSucc_le_castSucc_iff.mpr (hl w hw)
    · intro z hz
      have hmem : ∀ (u : List (Fin n)), (∀ w ∈ u, y ≤ w) →
          ∀ z ∈ insertAfterList x u, y.castSucc ≤ z := by
        intro u hu
        induction u with
        | nil => intro z hz; simp [insertAfterList] at hz
        | cons a as ih =>
          intro z hz
          simp only [insertAfterList] at hz
          split_ifs at hz with hax
          · rcases List.mem_cons.mp hz with rfl | hz
            · exact Fin.castSucc_le_castSucc_iff.mpr (hu a List.mem_cons_self)
            · rcases List.mem_cons.mp hz with rfl | hz
              · exact Fin.le_last _
              · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
                exact Fin.castSucc_le_castSucc_iff.mpr (hu w (List.mem_cons_of_mem a hw))
          · rcases List.mem_cons.mp hz with rfl | hz
            · exact Fin.castSucc_le_castSucc_iff.mpr (hu a List.mem_cons_self)
            · exact ih (fun w hw => hu w (List.mem_cons_of_mem a hw)) z hz
      exact hmem ys hl z hz

private lemma insertAfterList_perm_of_mem {n : ℕ} (x : Fin n) {l : List (Fin n)}
    (hnd : l.Nodup) (hx : x ∈ l) :
    (insertAfterList x l).Perm (Fin.last n :: l.map Fin.castSucc) := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    simp only [insertAfterList]
    by_cases hyx : y = x
    · subst hyx
      rw [if_pos rfl]
      exact List.Perm.swap (Fin.last n) y.castSucc (ys.map Fin.castSucc)
    · rw [if_neg hyx]
      have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm hyx)
      exact ((ih hnd.2 hx').cons y.castSucc).trans (List.Perm.swap (Fin.last n) y.castSucc _)

private lemma filter_insertAfterList {n : ℕ} (x : Fin n) (l : List (Fin n)) :
    (insertAfterList x l).filter (fun z => decide (z ≠ Fin.last n)) = l.map Fin.castSucc := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertAfterList]
    split_ifs with hyx
    · simp only [List.filter_cons, Fin.castSucc_ne_last, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, not_false_eq_true, decide_true, List.map_cons]
      congr 1
      rw [List.filter_eq_self]
      intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      simp [Fin.castSucc_ne_last]
    · simp only [List.filter_cons, Fin.castSucc_ne_last, ne_eq, not_false_eq_true, decide_true,
        ↓reduceIte, List.map_cons, ih]

private lemma insertAfterList_ne_singleton_last {n : ℕ} (x : Fin n) (l : List (Fin n)) :
    insertAfterList x l ≠ [Fin.last n] := by
  cases l with
  | nil => simp [insertAfterList]
  | cons y ys =>
    simp only [insertAfterList]
    split_ifs
    · intro h; simp at h
    · intro h
      have h1 := congrArg List.head? h
      simp [Fin.castSucc_ne_last] at h1

private lemma flatten_insertAfter_perm {n : ℕ} (x : Fin n) {L : List (List (Fin n))}
    (hnd : L.flatten.Nodup) (hx : x ∈ L.flatten) :
    (L.map (insertAfterList x)).flatten.Perm (Fin.last n :: L.flatten.map Fin.castSucc) := by
  induction L with
  | nil => simp at hx
  | cons c cs ih =>
    simp only [List.flatten_cons, List.nodup_append, List.mem_append, List.map_cons] at hnd hx ⊢
    rcases hx with hxc | hxcs
    · have hnot : ∀ d ∈ cs, x ∉ d := fun d hd hxd =>
        hnd.2.2 x hxc x (List.mem_flatten.mpr ⟨d, hd, hxd⟩) rfl
      have hcs : cs.map (insertAfterList x) = cs.map (List.map Fin.castSucc) :=
        List.map_congr_left fun d hd => insertAfterList_of_not_mem x (hnot d hd)
      rw [hcs, flatten_map_map, List.map_append]
      exact (insertAfterList_perm_of_mem x hnd.1 hxc).append_right _
    · have hnot : x ∉ c := fun hxc => hnd.2.2 x hxc x hxcs rfl
      rw [insertAfterList_of_not_mem x hnot, List.map_append]
      have h1 := (ih hnd.2.1 hxcs).append_left (c.map Fin.castSucc)
      exact h1.trans List.perm_middle

private def embedLast {n : ℕ} (L : CanonPerm n) : CanonPerm (n + 1) :=
  ⟨L.1.map (List.map Fin.castSucc) ++ [[Fin.last n]], by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc1
        have hd' := L.2.1 d hd
        cases d with
        | nil => exact hd'.elim
        | cons a t =>
          simp only [List.map_cons, IsCanonCycle]
          intro y hy
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
          exact Fin.castSucc_le_castSucc_iff.mpr (hd' w hw)
      · simp only [List.mem_singleton] at hc2
        subst hc2
        intro y hy; simp at hy
    · rw [List.pairwise_append]
      refine ⟨?_, by simp, ?_⟩
      · rw [List.pairwise_map]
        refine L.2.2.1.imp fun h => ?_
        intro x hx y hy
        rw [List.head?_map] at hx hy
        obtain ⟨x0, hx0, rfl⟩ := Option.mem_map.mp hx
        obtain ⟨y0, hy0, rfl⟩ := Option.mem_map.mp hy
        exact Fin.castSucc_lt_castSucc_iff.mpr (h x0 hx0 y0 hy0)
      · intro c1 hc1 c2 hc2 x hx y hy
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc1
        simp only [List.mem_singleton] at hc2
        subst hc2
        rw [List.head?_map] at hx
        obtain ⟨x0, _, rfl⟩ := Option.mem_map.mp hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        exact Fin.castSucc_lt_last x0
    · rw [List.flatten_append, List.flatten_singleton]
      rw [flatten_map_map, List.finRange_succ_last]
      exact (L.2.2.2.map Fin.castSucc).append_right [Fin.last n]⟩

private def insertAfter {n : ℕ} (x : Fin n) (L : CanonPerm n) : CanonPerm (n + 1) :=
  ⟨L.1.map (insertAfterList x), by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact insertAfterList_isCanon x (L.2.1 d hd)
    · rw [List.pairwise_map]
      refine L.2.2.1.imp fun h => ?_
      intro a ha b hb
      rw [insertAfterList_head?] at ha hb
      obtain ⟨a0, ha0, rfl⟩ := Option.mem_map.mp ha
      obtain ⟨b0, hb0, rfl⟩ := Option.mem_map.mp hb
      exact Fin.castSucc_lt_castSucc_iff.mpr (h a0 ha0 b0 hb0)
    · have hx : x ∈ L.1.flatten := L.2.2.2.mem_iff.mpr (List.mem_finRange x)
      have h1 := flatten_insertAfter_perm x (canonPerm_nodup_flatten L) hx
      have h2 : (Fin.last n :: L.1.flatten.map Fin.castSucc).Perm
          (L.1.flatten.map Fin.castSucc ++ [Fin.last n]) := by
        simpa using (List.perm_append_singleton (Fin.last n) (L.1.flatten.map Fin.castSucc)).symm
      rw [List.finRange_succ_last]
      exact h1.trans (h2.trans ((L.2.2.2.map Fin.castSucc).append_right [Fin.last n]))⟩

private lemma prev_of_insertAfterList {n : ℕ} (x : Fin n) {l : List (Fin n)} (hnd : l.Nodup) :
    ∀ (a b : List (Fin (n + 1))) (z : Fin (n + 1)),
      insertAfterList x l = a ++ [z, Fin.last n] ++ b → z = x.castSucc := by
  induction l with
  | nil =>
    intro a b z h
    simp [insertAfterList] at h
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    intro a b z h
    simp only [insertAfterList] at h
    split_ifs at h with hyx
    · subst hyx
      cases a with
      | nil =>
        simp at h
        exact h.1.symm
      | cons a0 as =>
        simp only [List.cons_append, List.cons.injEq] at h
        have hmem : Fin.last n ∈ ys.map Fin.castSucc := by
          cases as with
          | nil =>
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
            have h1 : Fin.last n ∈ Fin.last n :: b := List.mem_cons_self
            rw [← h.2.2] at h1
            exact h1
          | cons a1 as' =>
            simp only [List.cons_append, List.cons.injEq] at h
            have h1 : Fin.last n ∈ as' ++ [z, Fin.last n] ++ b := by simp
            rw [← h.2.2] at h1
            exact h1
        obtain ⟨w, _, hw⟩ := List.mem_map.mp hmem
        exact (Fin.castSucc_ne_last w hw).elim
    · cases a with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        have hhead := congrArg List.head? h.2
        rw [insertAfterList_head?] at hhead
        cases ys with
        | nil => simp at hhead
        | cons y2 ys2 =>
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
          exact (Fin.castSucc_ne_last y2 hhead).elim
      | cons a0 as =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact ih hnd.2 as b z h.2

private lemma insertAfter_injective (n : ℕ) :
    Function.Injective (fun p : Fin n × CanonPerm n => insertAfter p.1 p.2) := by
  rintro ⟨x1, L1⟩ ⟨x2, L2⟩ h
  have hval : L1.1.map (insertAfterList x1) = L2.1.map (insertAfterList x2) := congrArg Subtype.val h
  have hL : L1 = L2 := by
    have hfilt := congrArg (List.map (List.filter (fun z : Fin (n + 1) => decide (z ≠ Fin.last n)))) hval
    simp only [List.map_map, Function.comp_def, filter_insertAfterList] at hfilt
    have hmap : L1.1.map (List.map Fin.castSucc) = L2.1.map (List.map Fin.castSucc) := hfilt
    exact Subtype.ext (List.map_injective_iff.mpr (List.map_injective_iff.mpr (Fin.castSucc_injective n)) hmap)
  subst hL
  have hx1 : x1 ∈ L1.1.flatten := L1.2.2.2.mem_iff.mpr (List.mem_finRange x1)
  obtain ⟨c, hc, hxc⟩ := List.mem_flatten.mp hx1
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hci : insertAfterList x1 L1.1[i] = insertAfterList x2 L1.1[i] := by
    have := congrArg (fun ll => ll[i]?) hval
    simpa [List.getElem?_map, hi] using this
  have hsplit : ∃ a b : List (Fin (n + 1)),
      insertAfterList x1 L1.1[i] = a ++ [x1.castSucc, Fin.last n] ++ b := by
    have haux : ∀ (l : List (Fin n)), x1 ∈ l →
        ∃ a b, insertAfterList x1 l = a ++ [x1.castSucc, Fin.last n] ++ b := by
      intro l hl
      induction l with
      | nil => simp at hl
      | cons y ys ih =>
        simp only [insertAfterList]
        by_cases hyx : y = x1
        · subst hyx
          exact ⟨[], ys.map Fin.castSucc, by simp⟩
        · rw [if_neg hyx]
          obtain ⟨a, b, hab⟩ := ih ((List.mem_cons.mp hl).resolve_left (Ne.symm hyx))
          exact ⟨y.castSucc :: a, b, by simp [hab]⟩
    exact haux L1.1[i] hxc
  obtain ⟨a, b, hab⟩ := hsplit
  rw [hci] at hab
  have hnd_c : L1.1[i].Nodup := by
    have hnd := canonPerm_nodup_flatten L1
    have hsub := List.nodup_flatten.mp hnd
    exact hsub.1 L1.1[i] (List.getElem_mem hi)
  have hcast := prev_of_insertAfterList x2 hnd_c a b x1.castSucc hab
  have hx : x1 = x2 := Fin.castSucc_injective n hcast
  subst hx; rfl

private lemma embedLast_injective (n : ℕ) :
    Function.Injective (@embedLast n) := by
  intro L1 L2 h
  have hval : L1.1.map (List.map Fin.castSucc) ++ [[Fin.last n]] =
      L2.1.map (List.map Fin.castSucc) ++ [[Fin.last n]] := congrArg Subtype.val h
  have hmap := List.append_cancel_right hval
  exact Subtype.ext (List.map_injective_iff.mpr (List.map_injective_iff.mpr (Fin.castSucc_injective n)) hmap)

private lemma uncast_list {n : ℕ} {l : List (Fin (n + 1))} (hl : Fin.last n ∉ l) :
    ∃ l' : List (Fin n), l'.map Fin.castSucc = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a t ih =>
    have ha : a ≠ Fin.last n := fun h => hl (h ▸ List.mem_cons_self)
    have ht : Fin.last n ∉ t := fun h => hl (List.mem_cons_of_mem a h)
    obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.mpr ha
    obtain ⟨t', rfl⟩ := ih ht
    exact ⟨a' :: t', rfl⟩

private lemma uncast_list_list {n : ℕ} {L : List (List (Fin (n + 1)))}
    (hL : Fin.last n ∉ L.flatten) :
    ∃ L' : List (List (Fin n)), L'.map (List.map Fin.castSucc) = L := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    simp only [List.flatten_cons, List.mem_append, not_or] at hL
    obtain ⟨c', rfl⟩ := uncast_list hL.1
    obtain ⟨cs', rfl⟩ := ih hL.2
    exact ⟨c' :: cs', rfl⟩

private lemma perm_of_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {l1 l2 : List α}
    (h : (l1.map f).Perm (l2.map f)) : l1.Perm l2 := by
  rw [List.perm_iff_count] at h ⊢
  intro a
  have ha := h (f a)
  rwa [List.count_map_of_injective _ _ hf, List.count_map_of_injective _ _ hf] at ha

private lemma canonPerm_decomp {n : ℕ} (L : CanonPerm (n + 1)) :
    ([Fin.last n] ∈ L.1 → ∃ L' : CanonPerm n, embedLast L' = L ∧ L'.1.length + 1 = L.1.length) ∧
    ([Fin.last n] ∉ L.1 → ∃ (x : Fin n) (L' : CanonPerm n), insertAfter x L' = L ∧ L'.1.length = L.1.length) := by
  constructor
  · intro hmem
    -- [Fin.last n] must be the last element of L.1
    obtain ⟨init, tail, hsplit⟩ := List.append_of_mem hmem
    have htail : tail = [] := by
      cases tail with
      | nil => rfl
      | cons c cs =>
        have hpw := L.2.2.1
        rw [hsplit, List.pairwise_append] at hpw
        have hlt := (List.pairwise_cons.mp hpw.2.1).1 c List.mem_cons_self
        have hc_ne := canonCycle_ne_nil (L.2.1 c (by rw [hsplit]; simp))
        cases hc : c with
        | nil => exact (hc_ne hc).elim
        | cons y ys =>
          have hlast_lt := hlt (Fin.last n) (by simp) y (by simp [hc])
          exact (not_lt_of_ge (Fin.le_last y) hlast_lt).elim
    subst htail
    have hnot : Fin.last n ∉ init.flatten := by
      have hnd := canonPerm_nodup_flatten L
      rw [hsplit, List.flatten_append, List.flatten_singleton, List.nodup_append] at hnd
      intro h
      exact hnd.2.2 (Fin.last n) h (Fin.last n) List.mem_cons_self rfl
    obtain ⟨L', hL'⟩ := uncast_list_list hnot
    have hL'_canon : IsCanonCycles n L' := by
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        have h1 := L.2.1 (c.map Fin.castSucc) (by rw [hsplit, ← hL']; simp [List.mem_map.mpr ⟨c, hc, rfl⟩])
        cases c with
        | nil => exact h1.elim
        | cons a t =>
          intro y hy
          exact Fin.castSucc_le_castSucc_iff.mp (h1 y.castSucc (List.mem_map_of_mem hy))
      · have hpw := L.2.2.1
        rw [hsplit, ← hL', List.pairwise_append, List.pairwise_map] at hpw
        refine hpw.1.imp fun h => ?_
        intro x hx y hy
        exact Fin.castSucc_lt_castSucc_iff.mp
          (h x.castSucc (by rw [List.head?_map]; exact Option.mem_map_of_mem Fin.castSucc hx)
             y.castSucc (by rw [List.head?_map]; exact Option.mem_map_of_mem Fin.castSucc hy))
      · have hp := L.2.2.2
        rw [hsplit, ← hL', List.flatten_append, flatten_map_map, List.flatten_singleton,
          List.finRange_succ_last] at hp
        have hp' := (List.perm_append_right_iff [Fin.last n]).mp hp
        exact perm_of_map_inj (Fin.castSucc_injective n) hp'
    refine ⟨⟨L', hL'_canon⟩, Subtype.ext (by simp [embedLast, hL', hsplit]), ?_⟩
    have hlen := congrArg List.length hsplit
    rw [← hL'] at hlen
    simp only [List.length_append, List.length_map, List.length_singleton] at hlen
    change L'.length + 1 = L.1.length
    omega
  · intro hnot_mem
    have hlast_mem : Fin.last n ∈ L.1.flatten := L.2.2.2.mem_iff.mpr (List.mem_finRange (Fin.last n))
    obtain ⟨c, hc, hlast_c⟩ := List.mem_flatten.mp hlast_mem
    have hc_canon := L.2.1 c hc
    have hnd_c : c.Nodup := (List.nodup_flatten.mp (canonPerm_nodup_flatten L)).1 c hc
    -- Since c ≠ [Fin.last n], Fin.last n cannot be the head of c
    have hnot_head : ∀ rest, c ≠ Fin.last n :: rest := by
      intro rest heq
      cases rest with
      | nil => exact hnot_mem (heq ▸ hc)
      | cons y ys =>
        rw [heq] at hc_canon hnd_c
        have hy : Fin.last n ≤ y := hc_canon y List.mem_cons_self
        have hy_eq : y = Fin.last n := le_antisymm (Fin.le_last y) hy
        rw [hy_eq, List.nodup_cons] at hnd_c
        exact hnd_c.1 List.mem_cons_self
    -- So Fin.last n appears right after some x.castSucc in c!
    have hex_prev : ∃ (a b : List (Fin (n + 1))) (x : Fin n),
        c = a ++ [x.castSucc, Fin.last n] ++ b := by
      cases c with
      | nil => exact hc_canon.elim
      | cons y ys =>
        have hy_ne : y ≠ Fin.last n := fun h => hnot_head ys (h ▸ rfl)
        have hlast_ys : Fin.last n ∈ ys := (List.mem_cons.mp hlast_c).resolve_left hy_ne.symm
        have haux : ∀ (u : List (Fin (n + 1))) (prev : Fin (n + 1)),
            prev ≠ Fin.last n → (prev :: u).Nodup → Fin.last n ∈ u →
            ∃ (a b : List (Fin (n + 1))) (x : Fin n), prev :: u = a ++ [x.castSucc, Fin.last n] ++ b := by
          intro u
          induction u with
          | nil => intro _ _ _ h; simp at h
          | cons z zs ih =>
            intro prev hprev hnd hu
            by_cases hz : z = Fin.last n
            · subst hz
              obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.mpr hprev
              exact ⟨[], zs, x, by simp⟩
            · have hlast_zs : Fin.last n ∈ zs := (List.mem_cons.mp hu).resolve_left (Ne.symm hz)
              obtain ⟨a, b, x, hab⟩ := ih z hz (List.nodup_cons.mp hnd).2 hlast_zs
              exact ⟨prev :: a, b, x, by simp [hab]⟩
        exact haux ys y hy_ne hnd_c hlast_ys
    obtain ⟨a0, b0, x, hc_eq⟩ := hex_prev
    -- Remove Fin.last n from every cycle in L.1
    let Lfilt : List (List (Fin (n + 1))) :=
      L.1.map (List.filter (fun z : Fin (n + 1) => decide (z ≠ Fin.last n)))
    have hnot_last_filt : Fin.last n ∉ Lfilt.flatten := by
      intro h
      obtain ⟨d, hd, hfd⟩ := List.mem_flatten.mp h
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hd
      simp at hfd
    obtain ⟨L', hL'⟩ := uncast_list_list hnot_last_filt
    -- Show L'.map (insertAfterList x) = L.1
    have hrec : L'.map (insertAfterList x) = L.1 := by
      have hlen_eq : L'.length = L.1.length := by
        have h1 := congrArg List.length hL'
        simp [Lfilt] at h1
        exact h1
      apply List.ext_getElem
      · simp [hlen_eq]
      · intro i hi1 hi2
        have hL'_i : L'[i].map Fin.castSucc =
            L.1[i].filter (fun z : Fin (n + 1) => decide (z ≠ Fin.last n)) := by
          have := congrArg (fun ll => ll[i]?) hL'
          simpa [Lfilt, List.getElem?_map, show i < L'.length by omega, hi2] using this
        by_cases hlast_i : Fin.last n ∈ L.1[i]
        · -- Then L.1[i] = c!
          have heq_c : L.1[i] = c := by
            have hnd := canonPerm_nodup_flatten L
            obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
            have hij : i = j := by
              by_contra hne
              have hdisj := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hnd).2
              rcases lt_or_gt_of_ne hne with h | h
              · exact hdisj i j hi2 hj h hlast_i (hcj ▸ hlast_c)
              · exact hdisj j i hj hi2 h (hcj ▸ hlast_c) hlast_i
            subst hij; exact hcj
          rw [heq_c] at hL'_i ⊢
          rw [hc_eq] at hL'_i ⊢
          have hnd_ab : (a0 ++ [x.castSucc, Fin.last n] ++ b0).Nodup := hc_eq ▸ hnd_c
          have hnot_a0 : Fin.last n ∉ a0 := by
            intro h
            rw [List.append_assoc, List.nodup_append] at hnd_ab
            exact hnd_ab.2.2 (Fin.last n) h (Fin.last n) (by simp) rfl
          have hnot_b0 : Fin.last n ∉ b0 := by
            intro h
            rw [List.nodup_append] at hnd_ab
            exact hnd_ab.2.2 (Fin.last n) (by simp) (Fin.last n) h rfl
          have hfilt_c : (a0 ++ [x.castSucc, Fin.last n] ++ b0).filter
              (fun z : Fin (n + 1) => decide (z ≠ Fin.last n)) = a0 ++ x.castSucc :: b0 := by
            rw [List.filter_append, List.filter_append]
            have ha : a0.filter (fun z : Fin (n + 1) => decide (z ≠ Fin.last n)) = a0 :=
              List.filter_eq_self.mpr fun z hz => by simp; intro h; exact hnot_a0 (h ▸ hz)
            have hb : b0.filter (fun z : Fin (n + 1) => decide (z ≠ Fin.last n)) = b0 :=
              List.filter_eq_self.mpr fun z hz => by simp; intro h; exact hnot_b0 (h ▸ hz)
            rw [ha, hb]
            simp [Fin.castSucc_ne_last]
          rw [hfilt_c] at hL'_i
          obtain ⟨a0', ha0'⟩ := uncast_list hnot_a0
          obtain ⟨b0', hb0'⟩ := uncast_list hnot_b0
          have hL'_eq : L'[i] = a0' ++ x :: b0' := by
            apply List.map_injective_iff.mpr (Fin.castSucc_injective n)
            rw [hL'_i, List.map_append, List.map_cons, ha0', hb0']
          have hx_not_a0' : x ∉ a0' := by
            intro h
            have h1 : x.castSucc ∈ a0 := ha0' ▸ List.mem_map_of_mem h
            rw [List.append_assoc, List.nodup_append] at hnd_ab
            exact hnd_ab.2.2 x.castSucc h1 x.castSucc (by simp) rfl
          rw [List.getElem_map, hL'_eq]
          have hins_app : ∀ (u : List (Fin n)), x ∉ u →
              insertAfterList x (u ++ x :: b0') =
                u.map Fin.castSucc ++ x.castSucc :: Fin.last n :: b0'.map Fin.castSucc := by
            intro u hu
            induction u with
            | nil => simp [insertAfterList]
            | cons y ys ih =>
              have hyx : y ≠ x := fun h => hu (h ▸ List.mem_cons_self)
              have hys : x ∉ ys := fun h => hu (List.mem_cons_of_mem y h)
              simp [insertAfterList, hyx, ih hys]
          rw [hins_app a0' hx_not_a0', ha0', hb0']
          simp
        · have hfilt_i : L.1[i].filter (fun z : Fin (n + 1) => decide (z ≠ Fin.last n)) = L.1[i] :=
            List.filter_eq_self.mpr fun z hz => by simp; intro h; exact hlast_i (h ▸ hz)
          rw [hfilt_i] at hL'_i
          have hx_not : x ∉ L'[i] := by
            intro h
            have hx_in_i : x.castSucc ∈ L.1[i] := hL'_i ▸ List.mem_map_of_mem h
            have hx_in_c : x.castSucc ∈ c := by rw [hc_eq]; simp
            have hnd := canonPerm_nodup_flatten L
            obtain ⟨j, hj, hcj⟩ := List.mem_iff_getElem.mp hc
            have hij : i = j := by
              by_contra hne
              have hdisj := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hnd).2
              rcases lt_or_gt_of_ne hne with h | h
              · exact hdisj i j hi2 hj h hx_in_i (hcj ▸ hx_in_c)
              · exact hdisj j i hj hi2 h (hcj ▸ hx_in_c) hx_in_i
            subst hij
            exact hlast_i (hcj ▸ hlast_c)
          rw [List.getElem_map, insertAfterList_of_not_mem x hx_not, hL'_i]
    -- Now prove IsCanonCycles n L'
    have hL'_canon : IsCanonCycles n L' := by
      refine ⟨?_, ?_, ?_⟩
      · intro d hd
        have hd_in : insertAfterList x d ∈ L.1 := hrec ▸ List.mem_map_of_mem hd
        have hcan := L.2.1 _ hd_in
        cases d with
        | nil => simp [insertAfterList, IsCanonCycle] at hcan
        | cons y ys =>
          intro w hw
          have hmem : w.castSucc ∈ insertAfterList x (y :: ys) := by
            have h1 := filter_insertAfterList x (y :: ys)
            have h2 : w.castSucc ∈ (y :: ys).map Fin.castSucc :=
              List.mem_map_of_mem (List.mem_cons_of_mem y hw)
            rw [← h1] at h2
            exact (List.mem_filter.mp h2).1
          have hhead : y.castSucc ∈ (insertAfterList x (y :: ys)).head? := by
            rw [insertAfterList_head?]; simp
          exact Fin.castSucc_le_castSucc_iff.mp (canonCycle_head_le hcan hhead hmem)
      · have hpw := L.2.2.1
        rw [← hrec, List.pairwise_map] at hpw
        refine hpw.imp fun h => ?_
        intro a ha b hb
        exact Fin.castSucc_lt_castSucc_iff.mp
          (h a.castSucc (by rw [insertAfterList_head?]; exact Option.mem_map_of_mem Fin.castSucc ha)
             b.castSucc (by rw [insertAfterList_head?]; exact Option.mem_map_of_mem Fin.castSucc hb))
      · have hp := L.2.2.2
        have hfilt_flat : L.1.flatten.filter (fun z : Fin (n + 1) => decide (z ≠ Fin.last n)) =
            L'.flatten.map Fin.castSucc := by
          have h1 : L.1.flatten.filter (fun z : Fin (n + 1) => decide (z ≠ Fin.last n)) =
              Lfilt.flatten := by
            simp only [Lfilt]
            induction L.1 with
            | nil => rfl
            | cons d ds ih => simp only [List.map_cons, List.flatten_cons, List.filter_append, ih]
          rw [h1, ← hL', flatten_map_map]
        have hfp := hp.filter (fun z : Fin (n + 1) => decide (z ≠ Fin.last n))
        rw [hfilt_flat, List.finRange_succ_last, List.filter_append] at hfp
        have hfin_filt : ((List.finRange n).map Fin.castSucc).filter
            (fun z : Fin (n + 1) => decide (z ≠ Fin.last n)) =
            (List.finRange n).map Fin.castSucc :=
          List.filter_eq_self.mpr fun z hz => by
            obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
            simp [Fin.castSucc_ne_last]
        rw [hfin_filt] at hfp
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.filter_nil, List.append_nil] at hfp
        exact perm_of_map_inj (Fin.castSucc_injective n) hfp
    refine ⟨x, ⟨L', hL'_canon⟩, Subtype.ext hrec, ?_⟩
    have h1 := congrArg List.length hrec
    simp at h1
    exact h1

private theorem canonByLen_finite_and_ncard (n k : ℕ) :
    (canonByLen n k).Finite ∧ (canonByLen n k).ncard = Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have heq : canonByLen 0 0 = {idCanon 0} := by
        ext L
        simp only [canonByLen, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro hlen
          exact Subtype.ext (List.eq_nil_of_length_eq_zero hlen)
        · rintro rfl; rfl
      rw [heq]
      exact ⟨Set.finite_singleton _, by simp⟩
    | succ k =>
      have heq : canonByLen 0 (k + 1) = ∅ := by
        ext L
        simp only [canonByLen, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hlen
        cases hL : L.1 with
        | nil => rw [hL] at hlen; simp at hlen
        | cons c cs =>
          have hc := L.2.1 c (hL ▸ List.mem_cons_self)
          cases c with
          | nil => exact hc.elim
          | cons x _ => exact Fin.elim0 x
      rw [heq]
      exact ⟨Set.finite_empty, by simp⟩
  | succ n ih =>
    cases k with
    | zero =>
      have heq : canonByLen (n + 1) 0 = ∅ := by
        ext L
        simp only [canonByLen, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hlen
        have hnil := List.eq_nil_of_length_eq_zero hlen
        have hperm := L.2.2.2
        rw [hnil, List.flatten_nil] at hperm
        have hlenp := hperm.length_eq
        simp at hlenp
      rw [heq]
      exact ⟨Set.finite_empty, by simp⟩
    | succ k =>
      let S1 : Set (CanonPerm (n + 1)) := {L | L.1.length = k + 1 ∧ [Fin.last n] ∈ L.1}
      let S2 : Set (CanonPerm (n + 1)) := {L | L.1.length = k + 1 ∧ [Fin.last n] ∉ L.1}
      have hunion : canonByLen (n + 1) (k + 1) = S1 ∪ S2 := by
        ext L
        simp only [canonByLen, S1, S2, Set.mem_union, Set.mem_ofPred_eq]
        tauto
      have hdisj : Disjoint S1 S2 := by
        rw [Set.disjoint_left]
        intro L h1 h2
        exact h2.2 h1.2
      have hS1_eq : S1 = embedLast '' canonByLen n k := by
        ext L
        simp only [S1, Set.mem_image, canonByLen, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hlen, hmem⟩
          obtain ⟨L', hL', hlen'⟩ := (canonPerm_decomp L).1 hmem
          exact ⟨L', by omega, hL'⟩
        · rintro ⟨L', hlen', rfl⟩
          refine ⟨by simp [embedLast, hlen'], by simp [embedLast]⟩
      have hS2_eq : S2 = (fun p : Fin n × CanonPerm n => insertAfter p.1 p.2) ''
          ((Set.univ : Set (Fin n)) ×ˢ canonByLen n (k + 1)) := by
        ext L
        simp only [S2, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and, canonByLen,
          Set.mem_ofPred_eq, Prod.exists]
        constructor
        · rintro ⟨hlen, hnot⟩
          obtain ⟨x, L', hL', hlen'⟩ := (canonPerm_decomp L).2 hnot
          exact ⟨x, L', by omega, hL'⟩
        · rintro ⟨x, L', hlen', rfl⟩
          refine ⟨by simp [insertAfter, hlen'], ?_⟩
          intro hmem
          obtain ⟨c, _, hc⟩ := List.mem_map.mp hmem
          exact insertAfterList_ne_singleton_last x c hc
      have h1 := ih k
      have h2 := ih (k + 1)
      have hS1_fin : S1.Finite := hS1_eq ▸ h1.1.image _
      have hS2_fin : S2.Finite := hS2_eq ▸ (Set.finite_univ.prod h2.1).image _
      have hS1_card : S1.ncard = Nat.stirlingFirst n k := by
        rw [hS1_eq, Set.ncard_image_of_injective _ (embedLast_injective n), h1.2]
      have hS2_card : S2.ncard = n * Nat.stirlingFirst n (k + 1) := by
        rw [hS2_eq, Set.ncard_image_of_injective _ (insertAfter_injective n),
          Set.ncard_prod, Set.ncard_univ, Nat.card_fin, h2.2]
      rw [hunion]
      refine ⟨hS1_fin.union hS2_fin, ?_⟩
      rw [Set.ncard_union_eq hdisj hS1_fin hS2_fin, hS1_card, hS2_card,
        Nat.stirlingFirst_succ_succ, add_comm]

/-! ### 4. Counting rooted chains starting from any `L : CanonPerm n` -/

private def RootedChainsFrom {n : ℕ} (L : CanonPerm n) : Set (List (CanonPerm n)) :=
  {ch | ch.head? = some L ∧ ch.IsChain permLt}

private theorem rootedChainsFrom_finite_and_ncard :
    ∀ (m : ℕ) {n : ℕ} (L : CanonPerm n), L.1.length = m →
      (RootedChainsFrom L).Finite ∧ (RootedChainsFrom L).ncard = a m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n L hLm
    cases m with
    | zero =>
      have heq : RootedChainsFrom L = {[L]} := by
        ext ch
        simp only [RootedChainsFrom, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hh, hch⟩
          cases ch with
          | nil => simp at hh
          | cons L0 rest =>
            simp only [List.head?_cons, Option.some.injEq] at hh
            subst L0
            cases rest with
            | nil => rfl
            | cons L1 rest' =>
              have hlt : permLt L L1 := (List.isChain_cons_cons.mp hch).1
              obtain ⟨M, hM, _⟩ := hlt
              omega
        · rintro rfl
          simp
      rw [heq]
      exact ⟨Set.finite_singleton _, by simp [a]⟩
    | succ m =>
      let S_sing : Set (List (CanonPerm n)) := {[L]}
      let S_ext : Set (List (CanonPerm n)) :=
        ⋃ k : Fin m, ⋃ M ∈ canonByLen L.1.length (k.1 + 1),
          (fun ch => L :: ch) '' RootedChainsFrom (mergePerm L M)
      have hunion : RootedChainsFrom L = S_sing ∪ S_ext := by
        ext ch
        simp only [RootedChainsFrom, S_sing, S_ext, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hh, hch⟩
          cases ch with
          | nil => simp at hh
          | cons L0 rest =>
            simp only [List.head?_cons, Option.some.injEq] at hh
            subst L0
            cases rest with
            | nil => left; rfl
            | cons L1 rest' =>
              right
              have hstep := List.isChain_cons_cons.mp hch
              obtain ⟨M, hM_lt, hM_eq⟩ := hstep.1
              have hM_pos : 0 < M.1.length := by
                by_contra h0
                have hnil := List.eq_nil_of_length_eq_zero (by omega : M.1.length = 0)
                have hp := M.2.2.2
                rw [hnil, List.flatten_nil] at hp
                have hlp := hp.length_eq
                simp [hLm] at hlp
              have hL1 : L1 = mergePerm L M := Subtype.ext hM_eq.symm
              subst hL1
              refine ⟨⟨M.1.length - 1, by omega⟩, M, ?_, mergePerm L M :: rest', ⟨by simp, hstep.2⟩, rfl⟩
              simp only [canonByLen, Set.mem_ofPred_eq]
              omega
        · rintro (rfl | ⟨k, M, hM, rest, ⟨hrest_h, hrest_c⟩, rfl⟩)
          · simp
          · refine ⟨by simp, ?_⟩
            cases rest with
            | nil => simp at hrest_h
            | cons L1 rest' =>
              simp only [List.head?_cons, Option.some.injEq] at hrest_h
              subst hrest_h
              rw [List.isChain_cons_cons]
              refine ⟨⟨M, ?_, rfl⟩, hrest_c⟩
              simp only [canonByLen, Set.mem_ofPred_eq] at hM
              omega
      have hdisj_sing : Disjoint S_sing S_ext := by
        rw [Set.disjoint_left]
        rintro ch rfl h2
        simp only [S_ext, Set.mem_iUnion, Set.mem_image] at h2
        obtain ⟨_, _, _, rest, ⟨hrest_h, _⟩, heq⟩ := h2
        simp only [List.cons.injEq] at heq
        rw [heq.2] at hrest_h
        simp at hrest_h
      let piece (M : CanonPerm L.1.length) : Set (List (CanonPerm n)) :=
        (fun ch => L :: ch) '' RootedChainsFrom (mergePerm L M)
      let layer (k : Fin m) : Set (List (CanonPerm n)) :=
        ⋃ M ∈ canonByLen L.1.length (k.1 + 1), piece M
      have hpiece_head : ∀ {M : CanonPerm L.1.length} {ch : List (CanonPerm n)},
          ch ∈ piece M → ch.tail.head? = some (mergePerm L M) := by
        rintro M ch ⟨rest, ⟨hrest_h, _⟩, rfl⟩
        simpa using hrest_h
      have hlayer_fin_card : ∀ k : Fin m,
          (layer k).Finite ∧ (layer k).ncard = Nat.stirlingFirst (m + 1) (k.1 + 1) * a (k.1 + 1) := by
        intro k
        have hcb := canonByLen_finite_and_ncard L.1.length (k.1 + 1)
        let s : Finset (CanonPerm L.1.length) := hcb.1.toFinset
        have hlayer_eq : layer k = ⋃ M ∈ s, piece M := by
          ext ch
          simp [layer, s]
        have hpiece_fin : ∀ M ∈ s, (piece M).Finite := by
          intro M hM
          have hMlen : M.1.length = k.1 + 1 := (Set.Finite.mem_toFinset hcb.1).mp hM
          have hih := ih (k.1 + 1) (by omega) (mergePerm L M) (by rw [mergePerm_length, hMlen])
          exact hih.1.image _
        have hpiece_card : ∀ M ∈ s, (piece M).ncard = a (k.1 + 1) := by
          intro M hM
          have hMlen : M.1.length = k.1 + 1 := (Set.Finite.mem_toFinset hcb.1).mp hM
          have hih := ih (k.1 + 1) (by omega) (mergePerm L M) (by rw [mergePerm_length, hMlen])
          rw [Set.ncard_image_of_injective _ (List.cons_injective (a := L)), hih.2]
        have hpiece_disj : Set.PairwiseDisjoint (s : Set (CanonPerm L.1.length)) piece := by
          intro M1 _ M2 _ hne
          change Disjoint (piece M1) (piece M2)
          rw [Set.disjoint_left]
          intro ch h1 h2
          have e1 := hpiece_head h1
          have e2 := hpiece_head h2
          rw [e1] at e2
          exact hne (mergePerm_injective L (Option.some.inj e2))
        have hfin : (⋃ M ∈ s, piece M).Finite := Finset.finite_toSet s |>.biUnion hpiece_fin
        have hncard_biUnion : ∀ (t : Finset (CanonPerm L.1.length)),
            (∀ M ∈ t, (piece M).Finite) →
            Set.PairwiseDisjoint (t : Set (CanonPerm L.1.length)) piece →
            (⋃ M ∈ t, piece M).ncard = ∑ M ∈ t, (piece M).ncard := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro _ _; simp
          | insert M t hMt iht =>
            intro htf htd
            rw [Finset.set_biUnion_insert, Finset.sum_insert hMt]
            have htf' : ∀ M' ∈ t, (piece M').Finite := fun M' hM' => htf M' (Finset.mem_insert_of_mem hM')
            have htd' : Set.PairwiseDisjoint (t : Set (CanonPerm L.1.length)) piece :=
              htd.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
            have hdisj_M : Disjoint (piece M) (⋃ M' ∈ t, piece M') := by
              rw [Set.disjoint_iUnion₂_right]
              intro M' hM'
              exact htd (Finset.mem_insert_self M t) (Finset.mem_insert_of_mem hM')
                (fun h => hMt (h ▸ hM'))
            have hfin_rest : (⋃ M' ∈ t, piece M').Finite := (Finset.finite_toSet t).biUnion htf'
            rw [Set.ncard_union_eq hdisj_M (htf M (Finset.mem_insert_self M t)) hfin_rest,
              iht htf' htd']
        rw [hlayer_eq]
        refine ⟨hfin, ?_⟩
        rw [hncard_biUnion s hpiece_fin hpiece_disj, Finset.sum_congr rfl hpiece_card,
          Finset.sum_const, smul_eq_mul]
        have hscard : s.card = Nat.stirlingFirst (m + 1) (k.1 + 1) := by
          rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hcb.2, hLm]
        rw [hscard]
      have hS_ext_eq : S_ext = ⋃ k ∈ (Finset.univ : Finset (Fin m)), layer k := by
        ext ch; simp [S_ext, layer, piece]
      have hlayer_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m)) layer := by
        intro k1 _ k2 _ hne
        change Disjoint (layer k1) (layer k2)
        rw [Set.disjoint_left]
        intro ch h1 h2
        simp only [layer, Set.mem_iUnion] at h1 h2
        obtain ⟨M1, hM1, hch1⟩ := h1
        obtain ⟨M2, hM2, hch2⟩ := h2
        have e1 := hpiece_head hch1
        have e2 := hpiece_head hch2
        rw [e1] at e2
        have hMeq : M1 = M2 := mergePerm_injective L (Option.some.inj e2)
        subst hMeq
        simp only [canonByLen, Set.mem_ofPred_eq] at hM1 hM2
        exact hne (Fin.ext (by omega))
      have hncard_layer : ∀ (t : Finset (Fin m)),
          Set.PairwiseDisjoint (t : Set (Fin m)) layer →
          (⋃ k ∈ t, layer k).Finite ∧ (⋃ k ∈ t, layer k).ncard = ∑ k ∈ t, (layer k).ncard := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; exact ⟨by simp, by simp⟩
        | insert k t hkt iht =>
          intro htd
          have htd' : Set.PairwiseDisjoint (t : Set (Fin m)) layer :=
            htd.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
          obtain ⟨hfin_t, hcard_t⟩ := iht htd'
          have hdisj_k : Disjoint (layer k) (⋃ k' ∈ t, layer k') := by
            rw [Set.disjoint_iUnion₂_right]
            intro k' hk'
            exact htd (Finset.mem_insert_self k t) (Finset.mem_insert_of_mem hk')
              (fun h => hkt (h ▸ hk'))
          rw [Finset.set_biUnion_insert, Finset.sum_insert hkt]
          refine ⟨(hlayer_fin_card k).1.union hfin_t, ?_⟩
          rw [Set.ncard_union_eq hdisj_k (hlayer_fin_card k).1 hfin_t, hcard_t]
      obtain ⟨hS_ext_fin, hS_ext_card⟩ := hncard_layer Finset.univ hlayer_disj
      rw [← hS_ext_eq] at hS_ext_fin hS_ext_card
      rw [hunion]
      refine ⟨(Set.finite_singleton [L]).union hS_ext_fin, ?_⟩
      rw [Set.ncard_union_eq hdisj_sing (Set.finite_singleton [L]) hS_ext_fin,
        Set.ncard_singleton, hS_ext_card, a]
      congr 1
      exact Finset.sum_congr rfl fun k _ => (hlayer_fin_card k).2

private theorem rootedChains_eq_a (n : ℕ) :
    (RootedChains n).Finite ∧ (RootedChains n).ncard = a n := by
  have hlen : (idCanon n).1.length = n := by simp [idCanon]
  exact rootedChainsFrom_finite_and_ncard n (idCanon n) hlen

end OMA.P_oeis_a375838_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a375838_c2.main :=
  ⟨fun n => ⟨OMA.P_oeis_a375838_c2.permLt_irrefl n, OMA.P_oeis_a375838_c2.permLt_trans n⟩,
   OMA.P_oeis_a375838_c2.rootedChains_eq_a,
   fun n => by rw [(OMA.P_oeis_a375838_c2.rootedChains_eq_a n).2, OMA.P_oeis_a375838_c2.kurkov_result n],
   OMA.P_oeis_a375838_c2.kurkov_result⟩
