import OMAStatements.S_mo_470112

namespace OMA.S_mo_470112

/-! ## Helper lemmas for IndexedPreorder -/

private lemma lt_trans (P : IndexedPreorder) {x y z : Nat} (h1 : P.lt x y) (h2 : P.lt y z) :
    P.lt x z :=
  ⟨P.le_trans x y z h1.1 h2.1, fun hzx => h1.2 (P.le_trans y z x h2.1 hzx)⟩

private lemma lt_of_le_of_lt (P : IndexedPreorder) {x y z : Nat} (h1 : P.le x y) (h2 : P.lt y z) :
    P.lt x z :=
  ⟨P.le_trans x y z h1 h2.1, fun hzx => h2.2 (P.le_trans z x y hzx h1)⟩

private lemma lt_of_lt_of_le (P : IndexedPreorder) {x y z : Nat} (h1 : P.lt x y) (h2 : P.le y z) :
    P.lt x z :=
  ⟨P.le_trans x y z h1.1 h2, fun hzx => h1.2 (P.le_trans y z x h2 hzx)⟩

private lemma lt_irrefl (P : IndexedPreorder) (x : Nat) : ¬ P.lt x x :=
  fun h => h.2 h.1

/-! ## Part 1: Structural Theory of Unfilled Gaps -/

private lemma gap_c_mono (P : IndexedPreorder) {c d : Nat → Nat} (hg : IsGap P c d) :
    ∀ i j, i < j → P.lt (c i) (c j) := by
  intro i j hij
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases h : i = k
    · subst h; exact (hg.1 i).1
    · exact lt_trans P (ih (by omega)) (hg.1 k).1

private lemma gap_d_anti (P : IndexedPreorder) {c d : Nat → Nat} (hg : IsGap P c d) :
    ∀ i j, i < j → P.lt (d j) (d i) := by
  intro i j hij
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases h : i = k
    · subst h; exact (hg.1 i).2.2
    · exact lt_trans P (hg.1 k).2.2 (ih (by omega))

private lemma gap_c_le (P : IndexedPreorder) {c d : Nat → Nat} (hg : IsGap P c d)
    {i j : Nat} (h : i ≤ j) : P.le (c i) (c j) := by
  by_cases heq : i = j
  · subst heq; exact P.le_refl _
  · exact (gap_c_mono P hg i j (by omega)).1

private lemma gap_d_le (P : IndexedPreorder) {c d : Nat → Nat} (hg : IsGap P c d)
    {i j : Nat} (h : i ≤ j) : P.le (d j) (d i) := by
  by_cases heq : i = j
  · subst heq; exact P.le_refl _
  · exact (gap_d_anti P hg i j (by omega)).1

private lemma gap_cd (P : IndexedPreorder) {c d : Nat → Nat} (hg : IsGap P c d) :
    ∀ i j, P.lt (c i) (d j) := by
  intro i j
  have hmax : P.lt (c (max i j + 1)) (d (max i j + 1)) := (hg.1 (max i j)).2.1
  have hc : P.le (c i) (c (max i j + 1)) := gap_c_le P hg (by omega)
  have hd : P.le (d (max i j + 1)) (d j) := gap_d_le P hg (by omega)
  exact lt_of_le_of_lt P hc (lt_of_lt_of_le P hmax hd)

private lemma strict_mono_ge (f : Nat → Nat) (hf : ∀ i, f i < f (i + 1)) :
    ∀ i, i ≤ f i := by
  intro i
  induction i with
  | zero => omega
  | succ k ih => have := hf k; omega

private theorem part1 (P : IndexedPreorder) (c d : Nat → Nat) (hg : IsGap P c d) :
    ((∀ i j, i < j → P.lt (c i) (c j)) ∧
     (∀ i j, i < j → P.lt (d j) (d i)) ∧
     (∀ i j, P.lt (c i) (d j))) ∧
    (∀ a b, P.lt a (c 0) → P.lt (d 0) b → IsIntervalGap P a b c d) ∧
    (∀ a b (f : Nat → Nat),
      IsIntervalGap P a b c d →
      (∀ i, f i < f (i + 1)) →
      IsIntervalGap P a b (fun i => c (f i)) (fun i => d (f i))) ∧
    (¬ ∃ e, ∀ n, ∃ i, n ≤ i ∧ P.lt (c i) e ∧ P.lt e (d i)) := by
  refine ⟨⟨gap_c_mono P hg, gap_d_anti P hg, gap_cd P hg⟩, ?_, ?_, ?_⟩
  · intro a b ha hb
    refine ⟨hg, fun i => ⟨lt_of_lt_of_le P ha (gap_c_le P hg (Nat.zero_le i)),
      lt_of_le_of_lt P (gap_d_le P hg (Nat.zero_le i)) hb⟩⟩
  · intro a b f hfg hf
    refine ⟨⟨fun i => ⟨gap_c_mono P hg (f i) (f (i + 1)) (hf i),
      gap_cd P hg (f (i + 1)) (f (i + 1)),
      gap_d_anti P hg (f i) (f (i + 1)) (hf i)⟩, ?_⟩, fun i => hfg.2 (f i)⟩
    rintro ⟨e, he⟩
    apply hg.2
    refine ⟨e, fun i => ?_⟩
    have hfi : i ≤ f i := strict_mono_ge f hf i
    exact ⟨lt_of_le_of_lt P (gap_c_le P hg hfi) (he i).1,
           lt_of_lt_of_le P (he i).2 (gap_d_le P hg hfi)⟩
  · rintro ⟨e, he⟩
    apply hg.2
    refine ⟨e, fun n => ?_⟩
    obtain ⟨i, hni, hci, hdi⟩ := he n
    exact ⟨lt_of_le_of_lt P (gap_c_le P hg hni) hci,
           lt_of_lt_of_le P hdi (gap_d_le P hg hni)⟩

/-! ## Part 2: Effective Density of (a, b)-Gaps -/

private def gapStep (P : EffectiveDensePreorder) (n : Nat) (st : Nat × Nat) : Nat × Nat :=
  let cn := st.1
  let dn := st.2
  let m1 := P.mid cn dn
  if P.leBool m1 n then
    (P.mid cn m1, m1)
  else
    (m1, P.mid m1 dn)

private def gapSeq (P : EffectiveDensePreorder) (a b : Nat) : Nat → Nat × Nat
  | 0 =>
    let m := P.mid a b
    (P.mid a m, P.mid m b)
  | n + 1 => gapStep P n (gapSeq P a b n)

private theorem part2 (P : EffectiveDensePreorder) (a b : Nat) (hab : P.lt a b) :
    ∃ c d, IsIntervalGap P.toIndexedPreorder a b c d := by
  let c : Nat → Nat := fun n => (gapSeq P a b n).1
  let d : Nat → Nat := fun n => (gapSeq P a b n).2
  have hbase : P.lt a (c 0) ∧ P.lt (c 0) (d 0) ∧ P.lt (d 0) b := by
    have hm := P.mid_spec a b hab
    have hc := P.mid_spec a (P.mid a b) hm.1
    have hd := P.mid_spec (P.mid a b) b hm.2
    exact ⟨hc.1, lt_trans P.toIndexedPreorder hc.2 hd.1, hd.2⟩
  have hcd : ∀ n, P.lt (c n) (d n) := by
    intro n
    induction n with
    | zero => exact hbase.2.1
    | succ k ih =>
      dsimp only [c, d, gapSeq, gapStep]
      have hm := P.mid_spec (gapSeq P a b k).1 (gapSeq P a b k).2 ih
      split
      · exact (P.mid_spec _ _ hm.1).2
      · exact (P.mid_spec _ _ hm.2).1
  have hmono : ∀ i, P.lt (c i) (c (i + 1)) ∧ P.lt (c (i + 1)) (d (i + 1)) ∧ P.lt (d (i + 1)) (d i) := by
    intro i
    have hi := hcd i
    dsimp only [c, d, gapSeq, gapStep]
    have hm := P.mid_spec (gapSeq P a b i).1 (gapSeq P a b i).2 hi
    split
    · have h1 := P.mid_spec _ _ hm.1
      exact ⟨h1.1, h1.2, hm.2⟩
    · have h2 := P.mid_spec _ _ hm.2
      exact ⟨hm.1, h2.1, h2.2⟩
  have hunfilled : ¬ ∃ e, ∀ i, P.lt (c i) e ∧ P.lt e (d i) := by
    rintro ⟨e, he⟩
    have he' := he (e + 1)
    dsimp only [c, d, gapSeq, gapStep] at he'
    split at he'
    · rename_i hle
      have hle' : P.le (P.mid (gapSeq P a b e).1 (gapSeq P a b e).2) e := (P.leBool_iff _ _).mp hle
      exact he'.2.2 hle'
    · rename_i hle
      have hnle : ¬ P.le (P.mid (gapSeq P a b e).1 (gapSeq P a b e).2) e := by
        intro h; exact hle ((P.leBool_iff _ _).mpr h)
      exact hnle he'.1.1
  have hgap : IsGap P.toIndexedPreorder c d := ⟨hmono, hunfilled⟩
  exact ⟨c, d, (part1 P.toIndexedPreorder c d hgap).2.1 a b hbase.1 hbase.2.2⟩

/-! ## Part 3: No Finite Maximal Chains in Dense Open Intervals -/

private lemma chain_has_max (P : IndexedPreorder) :
    ∀ (L : List Nat), L ≠ [] → IsChain P (fun x => x ∈ L) →
      ∃ m, m ∈ L ∧ ∀ x, x ∈ L → P.le x m
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => ⟨a, List.Mem.head _, fun x hx => by
      cases hx with
      | head => exact P.le_refl a
      | tail _ h => cases h⟩
  | a :: b :: rest, _, hch => by
    have hch' : IsChain P (fun x => x ∈ b :: rest) :=
      fun x y hx hy => hch x y (List.Mem.tail _ hx) (List.Mem.tail _ hy)
    obtain ⟨m, hm, hmax⟩ := chain_has_max P (b :: rest) (by simp) hch'
    rcases hch a m (List.Mem.head _) (List.Mem.tail _ hm) with ham | hma
    · refine ⟨m, List.Mem.tail _ hm, fun x hx => ?_⟩
      cases hx with
      | head => exact ham
      | tail _ hx' => exact hmax x hx'
    · refine ⟨a, List.Mem.head _, fun x hx => ?_⟩
      cases hx with
      | head => exact P.le_refl a
      | tail _ hx' => exact P.le_trans x m a (hmax x hx') hma

private theorem part3 (P : IndexedPreorder) (hd : IsDense P) (a b : Nat) (hab : P.lt a b) :
    ¬ ∃ L : List Nat, IsMaximalIntervalChain P a b (fun x => x ∈ L) := by
  rintro ⟨L, ⟨hsub, hch⟩, hmax⟩
  cases L with
  | nil =>
    obtain ⟨e, hae, heb⟩ := hd a b hab
    obtain ⟨x, hx, _⟩ := hmax e hae heb (fun x hx => by cases hx)
    cases hx
  | cons u us =>
    obtain ⟨m, hm, hle⟩ := chain_has_max P (u :: us) (by simp) hch
    have hmb : P.lt m b := (hsub m hm).2
    obtain ⟨e, hme, heb⟩ := hd m b hmb
    have hae : P.lt a e := lt_trans P (hsub m hm).1 hme
    have hcomp : ∀ x, x ∈ u :: us → P.comp x e :=
      fun x hx => Or.inl (P.le_trans x m e (hle x hx) hme.1)
    obtain ⟨x, hx, heq⟩ := hmax e hae heb hcomp
    exact hme.2 (P.le_trans e x m heq.2 (hle x hx))

/-! ## Part 4: Effective Maximal Chains & Maximal Antichains -/

private def greedyChainList (P : EffectiveDensePreorder) (a : Nat) : Nat → List Nat
  | 0 => [a]
  | n + 1 =>
    let prev := greedyChainList P a n
    if prev.all (fun x => P.leBool x n || P.leBool n x) then n :: prev else prev

private lemma mem_greedyChainList_mono (P : EffectiveDensePreorder) (a : Nat) {n m : Nat}
    (h : n ≤ m) {x : Nat} (hx : x ∈ greedyChainList P a n) : x ∈ greedyChainList P a m := by
  induction m with
  | zero => have hn : n = 0 := Nat.le_zero.mp h; subst hn; exact hx
  | succ k ih =>
    by_cases heq : n = k + 1
    · subst heq; exact hx
    · have hxk := ih (by omega)
      dsimp only [greedyChainList]
      split
      · exact List.Mem.tail _ hxk
      · exact hxk

private lemma mem_greedyChainList_iff (P : EffectiveDensePreorder) (a : Nat) :
    ∀ n x, x ∈ greedyChainList P a n → x = a ∨ (x < n ∧ x ∈ greedyChainList P a (x + 1)) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    cases hx with
    | head => exact Or.inl rfl
    | tail _ h => cases h
  | succ k ih =>
    intro x hx
    dsimp only [greedyChainList] at hx
    split at hx
    · cases hx with
      | head =>
        refine Or.inr ⟨Nat.lt_succ_self k, ?_⟩
        dsimp only [greedyChainList]
        rename_i hall
        simp [hall]
      | tail _ hx' =>
        rcases ih x hx' with rfl | ⟨hlt, hmem⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨Nat.lt_succ_of_lt hlt, hmem⟩
    · rcases ih x hx with rfl | ⟨hlt, hmem⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Nat.lt_succ_of_lt hlt, hmem⟩

private lemma greedyChainList_isChain (P : EffectiveDensePreorder) (a : Nat) :
    ∀ n, IsChain P.toIndexedPreorder (fun x => x ∈ greedyChainList P a n) := by
  intro n
  induction n with
  | zero =>
    intro x y hx hy
    cases hx with
    | head =>
      cases hy with
      | head => exact Or.inl (P.le_refl a)
      | tail _ h => cases h
    | tail _ h => cases h
  | succ k ih =>
    dsimp only [greedyChainList]
    split
    · rename_i hall
      intro x y hx hy
      have hcomp_k : ∀ z, z ∈ greedyChainList P a k → P.comp z k := by
        intro z hz
        have hbz := List.all_eq_true.mp hall z hz
        rcases Bool.or_eq_true_iff.mp hbz with h1 | h2
        · exact Or.inl ((P.leBool_iff z k).mp h1)
        · exact Or.inr ((P.leBool_iff k z).mp h2)
      cases hx with
      | head =>
        cases hy with
        | head => exact Or.inl (P.le_refl k)
        | tail _ hy' =>
          rcases hcomp_k y hy' with h1 | h2
          · exact Or.inr h1
          · exact Or.inl h2
      | tail _ hx' =>
        cases hy with
        | head => exact hcomp_k x hx'
        | tail _ hy' => exact ih x y hx' hy'
    · exact ih

private def greedyAntiList (P : EffectiveDensePreorder) (a : Nat) : Nat → List Nat
  | 0 => [a]
  | n + 1 =>
    let prev := greedyAntiList P a n
    if prev.all (fun x => !(P.leBool x n || P.leBool n x)) then n :: prev else prev

private lemma mem_greedyAntiList_mono (P : EffectiveDensePreorder) (a : Nat) {n m : Nat}
    (h : n ≤ m) {x : Nat} (hx : x ∈ greedyAntiList P a n) : x ∈ greedyAntiList P a m := by
  induction m with
  | zero => have hn : n = 0 := Nat.le_zero.mp h; subst hn; exact hx
  | succ k ih =>
    by_cases heq : n = k + 1
    · subst heq; exact hx
    · have hxk := ih (by omega)
      dsimp only [greedyAntiList]
      split
      · exact List.Mem.tail _ hxk
      · exact hxk

private lemma mem_greedyAntiList_iff (P : EffectiveDensePreorder) (a : Nat) :
    ∀ n x, x ∈ greedyAntiList P a n → x = a ∨ (x < n ∧ x ∈ greedyAntiList P a (x + 1)) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    cases hx with
    | head => exact Or.inl rfl
    | tail _ h => cases h
  | succ k ih =>
    intro x hx
    dsimp only [greedyAntiList] at hx
    split at hx
    · cases hx with
      | head =>
        refine Or.inr ⟨Nat.lt_succ_self k, ?_⟩
        dsimp only [greedyAntiList]
        rename_i hall
        rw [if_pos hall]
        exact List.Mem.head _
      | tail _ hx' =>
        rcases ih x hx' with rfl | ⟨hlt, hmem⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨Nat.lt_succ_of_lt hlt, hmem⟩
    · rcases ih x hx with rfl | ⟨hlt, hmem⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Nat.lt_succ_of_lt hlt, hmem⟩

private lemma greedyAntiList_isAntichain (P : EffectiveDensePreorder) (a : Nat) :
    ∀ n, IsAntichain P.toIndexedPreorder (fun x => x ∈ greedyAntiList P a n) := by
  intro n
  induction n with
  | zero =>
    intro x y hx hy _
    cases hx with
    | head =>
      cases hy with
      | head => exact ⟨P.le_refl a, P.le_refl a⟩
      | tail _ h => cases h
    | tail _ h => cases h
  | succ k ih =>
    dsimp only [greedyAntiList]
    split
    · rename_i hall
      intro x y hx hy hcomp
      have hinc_k : ∀ z, z ∈ greedyAntiList P a k → ¬ P.comp z k := by
        intro z hz hcz
        have hbz := List.all_eq_true.mp hall z hz
        have hfalse : (P.leBool z k || P.leBool k z) = false := by
          cases h : (P.leBool z k || P.leBool k z) <;> simp_all
        rcases hcz with h1 | h2
        · have := (P.leBool_iff z k).mpr h1; simp [this] at hfalse
        · have := (P.leBool_iff k z).mpr h2; simp [this] at hfalse
      cases hx with
      | head =>
        cases hy with
        | head => exact ⟨P.le_refl k, P.le_refl k⟩
        | tail _ hy' =>
          exact False.elim (hinc_k y hy' (hcomp.symm))
      | tail _ hx' =>
        cases hy with
        | head => exact False.elim (hinc_k x hx' hcomp)
        | tail _ hy' => exact ih x y hx' hy' hcomp
    · exact ih

private theorem part4 (P : EffectiveDensePreorder) (a : Nat) :
    (∃ C : Nat → Bool,
      C a = true ∧ IsMaximalChain P.toIndexedPreorder (fun x => C x = true)) ∧
    (∃ A : Nat → Bool,
      A a = true ∧ IsMaximalAntichain P.toIndexedPreorder (fun x => A x = true)) := by
  constructor
  · let C : Nat → Bool := fun n => (greedyChainList P a (n + 1)).contains n
    have hC_iff : ∀ n, C n = true ↔ n ∈ greedyChainList P a (n + 1) := by
      intro n; exact List.contains_iff_mem
    refine ⟨C, (hC_iff a).mpr (mem_greedyChainList_mono P a (Nat.zero_le _) (List.Mem.head _)), ?_, ?_⟩
    · intro x y hx hy
      have hx' := (hC_iff x).mp hx
      have hy' := (hC_iff y).mp hy
      exact greedyChainList_isChain P a (max x y + 1) x y
        (mem_greedyChainList_mono P a (by omega) hx')
        (mem_greedyChainList_mono P a (by omega) hy')
    · intro e he
      have hall : (greedyChainList P a e).all (fun x => P.leBool x e || P.leBool e x) = true := by
        rw [List.all_eq_true]
        intro x hx
        have hCx : C x = true := by
          rcases mem_greedyChainList_iff P a e x hx with hxa | ⟨_, hmem⟩
          · subst hxa; exact (hC_iff x).mpr (mem_greedyChainList_mono P x (Nat.zero_le _) (List.Mem.head _))
          · exact (hC_iff x).mpr hmem
        rcases he x hCx with h1 | h2
        · simp [(P.leBool_iff x e).mpr h1]
        · simp [(P.leBool_iff e x).mpr h2]
      refine ⟨e, ?_, P.le_refl e, P.le_refl e⟩
      dsimp only
      rw [hC_iff]
      dsimp only [greedyChainList]
      rw [if_pos hall]
      exact List.Mem.head _
  · let A : Nat → Bool := fun n => (greedyAntiList P a (n + 1)).contains n
    have hA_iff : ∀ n, A n = true ↔ n ∈ greedyAntiList P a (n + 1) := by
      intro n; exact List.contains_iff_mem
    refine ⟨A, (hA_iff a).mpr (mem_greedyAntiList_mono P a (Nat.zero_le _) (List.Mem.head _)), ?_, ?_⟩
    · intro x y hx hy hcomp
      have hx' := (hA_iff x).mp hx
      have hy' := (hA_iff y).mp hy
      exact greedyAntiList_isAntichain P a (max x y + 1) x y
        (mem_greedyAntiList_mono P a (by omega) hx')
        (mem_greedyAntiList_mono P a (by omega) hy') hcomp
    · intro e
      by_cases hall : (greedyAntiList P a e).all (fun x => !(P.leBool x e || P.leBool e x)) = true
      · refine ⟨e, ?_, Or.inl (P.le_refl e)⟩
        dsimp only
        rw [hA_iff]
        dsimp only [greedyAntiList]
        rw [if_pos hall]
        exact List.Mem.head _
      · have hfalse : (greedyAntiList P a e).all (fun x => !(P.leBool x e || P.leBool e x)) = false := by
          cases h : (greedyAntiList P a e).all (fun x => !(P.leBool x e || P.leBool e x))
          · rfl
          · exact absurd h hall
        obtain ⟨x, hx, hbx⟩ := List.all_eq_false.mp hfalse
        have hAx : A x = true := by
          rcases mem_greedyAntiList_iff P a e x hx with hxa | ⟨_, hmem⟩
          · subst hxa; exact (hA_iff x).mpr (mem_greedyAntiList_mono P x (Nat.zero_le _) (List.Mem.head _))
          · exact (hA_iff x).mpr hmem
        have hcomp : P.comp x e := by
          have hor : (P.leBool x e || P.leBool e x) = true := by
            cases h : (P.leBool x e || P.leBool e x) <;> simp_all
          rcases Bool.or_eq_true_iff.mp hor with h1 | h2
          · exact Or.inl ((P.leBool_iff x e).mp h1)
          · exact Or.inr ((P.leBool_iff e x).mp h2)
        exact ⟨x, hAx, hcomp⟩

/-! ## Part 5: Nontriviality of Maximal Antichains -/

private theorem part5 (P : IndexedPreorder) (S : Nat → Prop) (a b : Nat)
    (hmax : IsMaximalAntichain P S) (ha : S a) (hinc : ¬ P.comp a b) :
    ∃ y, S y ∧ ¬ P.equiv a y ∧ ¬ P.comp a y := by
  obtain ⟨y, hy, hyb⟩ := hmax.2 b
  have hneq : ¬ P.equiv a y := by
    intro heq
    apply hinc
    rcases hyb with h1 | h2
    · exact Or.inl (P.le_trans a y b heq.1 h1)
    · exact Or.inr (P.le_trans b y a h2 heq.2)
  have hnc : ¬ P.comp a y := fun hc => hneq (hmax.1 a y ha hy hc)
  exact ⟨y, hy, hneq, hnc⟩

/-! ## Part 6: Concrete Non-Degenerate, Non-Linear, Non-Antisymmetric Instantiation -/

private def pairNat (a b : Nat) : Nat :=
  2 ^ a * (2 * b + 1) - 1

private def unpairAux : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | fuel + 1, m =>
    if m % 2 = 0 then
      let r := unpairAux fuel (m / 2)
      (r.1 + 1, r.2)
    else
      (0, m / 2)

private def unpairNat (n : Nat) : Nat × Nat :=
  unpairAux (n + 1) (n + 1)

private lemma unpairAux_spec : ∀ a b fuel, a < fuel →
    unpairAux fuel (2 ^ a * (2 * b + 1)) = (a, b) := by
  intro a
  induction a with
  | zero =>
    intro b fuel hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [unpairAux]
      have h1 : 2 ^ 0 * (2 * b + 1) = 2 * b + 1 := by simp
      have hmod : (2 * b + 1) % 2 = 1 := by omega
      have hdiv : (2 * b + 1) / 2 = b := by omega
      rw [h1, hmod, if_neg (by decide), hdiv]
  | succ k ih =>
    intro b fuel hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      dsimp only [unpairAux]
      have hpow : 2 ^ (k + 1) * (2 * b + 1) = 2 * (2 ^ k * (2 * b + 1)) := by
        rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm _ 2]
      have hmod : 2 ^ (k + 1) * (2 * b + 1) % 2 = 0 := by rw [hpow]; omega
      have hdiv : 2 ^ (k + 1) * (2 * b + 1) / 2 = 2 ^ k * (2 * b + 1) := by rw [hpow]; omega
      simp only [hmod, ↓reduceIte, hdiv, ih b f (by omega)]

private lemma pow_two_gt : ∀ a, a < 2 ^ a := by
  intro a
  induction a with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private lemma pow_two_pos : ∀ k, 0 < 2 ^ k
  | 0 => by omega
  | k + 1 => by rw [Nat.pow_succ]; have := pow_two_pos k; omega

private lemma unpairNat_pairNat (a b : Nat) : unpairNat (pairNat a b) = (a, b) := by
  have hpos : 0 < 2 ^ a * (2 * b + 1) := Nat.mul_pos (pow_two_pos a) (by omega)
  have hsub : pairNat a b + 1 = 2 ^ a * (2 * b + 1) := by
    dsimp only [pairNat]; omega
  dsimp only [unpairNat]
  rw [hsub]
  apply unpairAux_spec
  have := pow_two_gt a
  have : 2 ^ a ≤ 2 ^ a * (2 * b + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

private def decode4 (n : Nat) : (Nat × Nat) × (Nat × Nat) :=
  let p := unpairNat n
  (unpairNat p.1, unpairNat p.2)

private def encode4 (x y : Nat × Nat) : Nat :=
  pairNat (pairNat x.1 x.2) (pairNat y.1 y.2)

private lemma decode4_encode4 (x y : Nat × Nat) : decode4 (encode4 x y) = (x, y) := by
  dsimp only [decode4, encode4]
  rw [unpairNat_pairNat, unpairNat_pairNat, unpairNat_pairNat]

private def dyLe (u v : Nat × Nat) : Prop :=
  u.1 * 2 ^ v.2 ≤ v.1 * 2 ^ u.2

private def dyLeBool (u v : Nat × Nat) : Bool :=
  decide (u.1 * 2 ^ v.2 ≤ v.1 * 2 ^ u.2)

private lemma dyLe_refl (u : Nat × Nat) : dyLe u u := Nat.le_refl _

private lemma dyLe_trans {u v w : Nat × Nat} (h1 : dyLe u v) (h2 : dyLe v w) : dyLe u w := by
  dsimp only [dyLe] at h1 h2 ⊢
  have hpos : 0 < 2 ^ v.2 := pow_two_pos v.2
  have hm1 : u.1 * 2 ^ v.2 * 2 ^ w.2 ≤ v.1 * 2 ^ u.2 * 2 ^ w.2 := Nat.mul_le_mul_right _ h1
  have hm2 : v.1 * 2 ^ w.2 * 2 ^ u.2 ≤ w.1 * 2 ^ v.2 * 2 ^ u.2 := Nat.mul_le_mul_right _ h2
  have hcomm1 : v.1 * 2 ^ u.2 * 2 ^ w.2 = v.1 * 2 ^ w.2 * 2 ^ u.2 := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ u.2) (2 ^ w.2), ← Nat.mul_assoc]
  have hcomm2 : u.1 * 2 ^ w.2 * 2 ^ v.2 = u.1 * 2 ^ v.2 * 2 ^ w.2 := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ w.2) (2 ^ v.2), ← Nat.mul_assoc]
  have hcomm3 : w.1 * 2 ^ v.2 * 2 ^ u.2 = w.1 * 2 ^ u.2 * 2 ^ v.2 := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ v.2) (2 ^ u.2), ← Nat.mul_assoc]
  have hcomb : u.1 * 2 ^ w.2 * 2 ^ v.2 ≤ w.1 * 2 ^ u.2 * 2 ^ v.2 := by
    rw [hcomm2]; exact Nat.le_trans hm1 (by rw [hcomm1, ← hcomm3]; exact hm2)
  exact Nat.le_of_mul_le_mul_right hcomb hpos

private def dyMid (u v : Nat × Nat) : Nat × Nat :=
  (u.1 * 2 ^ v.2 + v.1 * 2 ^ u.2, u.2 + v.2 + 1)

private lemma mul_pow_two_left (x a b : Nat) :
    x * (2 ^ a * 2 ^ b * 2) = (x * 2 ^ b + x * 2 ^ b) * 2 ^ a := by
  rw [Nat.add_mul, ← Nat.mul_two (x * 2 ^ b * 2 ^ a),
      Nat.mul_assoc x (2 ^ b) (2 ^ a), Nat.mul_comm (2 ^ b) (2 ^ a),
      ← Nat.mul_assoc, Nat.mul_assoc x (2 ^ a * 2 ^ b) 2]

private lemma mul_pow_two_right (x a b : Nat) :
    x * (2 ^ a * 2 ^ b * 2) = (x * 2 ^ a + x * 2 ^ a) * 2 ^ b := by
  rw [Nat.add_mul, ← Nat.mul_two (x * 2 ^ a * 2 ^ b),
      Nat.mul_assoc x (2 ^ a) (2 ^ b), Nat.mul_assoc x (2 ^ a * 2 ^ b) 2]

private lemma dyLe_mid_left {u v : Nat × Nat} (h : dyLe u v) : dyLe u (dyMid u v) := by
  dsimp only [dyLe, dyMid] at h ⊢
  rw [Nat.pow_succ, Nat.pow_add, mul_pow_two_left]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_left h _)

private lemma dyLe_mid_right {u v : Nat × Nat} (h : dyLe u v) : dyLe (dyMid u v) v := by
  dsimp only [dyLe, dyMid] at h ⊢
  rw [Nat.pow_succ, Nat.pow_add, mul_pow_two_right]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right h _)

private lemma dyLt_mid_left {u v : Nat × Nat} (_h : dyLe u v) (hns : ¬ dyLe v u) :
    ¬ dyLe (dyMid u v) u := by
  dsimp only [dyLe, dyMid] at hns ⊢
  intro hle
  rw [Nat.pow_succ, Nat.pow_add, mul_pow_two_left] at hle
  have hlt : u.1 * 2 ^ v.2 < v.1 * 2 ^ u.2 := by omega
  have h1 : (u.1 * 2 ^ v.2 + v.1 * 2 ^ u.2) * 2 ^ u.2 >
      (u.1 * 2 ^ v.2 + u.1 * 2 ^ v.2) * 2 ^ u.2 :=
    Nat.mul_lt_mul_of_pos_right (by omega) (pow_two_pos u.2)
  omega

private lemma dyLt_mid_right {u v : Nat × Nat} (_h : dyLe u v) (hns : ¬ dyLe v u) :
    ¬ dyLe v (dyMid u v) := by
  dsimp only [dyLe, dyMid] at hns ⊢
  intro hle
  rw [Nat.pow_succ, Nat.pow_add, mul_pow_two_right] at hle
  have hlt : u.1 * 2 ^ v.2 < v.1 * 2 ^ u.2 := by omega
  have h1 : (u.1 * 2 ^ v.2 + v.1 * 2 ^ u.2) * 2 ^ v.2 <
      (v.1 * 2 ^ u.2 + v.1 * 2 ^ u.2) * 2 ^ v.2 :=
    Nat.mul_lt_mul_of_pos_right (by omega) (pow_two_pos v.2)
  omega

private def dyadicPreorder : EffectiveDensePreorder where
  le n m := dyLe (decode4 n).1 (decode4 m).1 ∧ dyLe (decode4 n).2 (decode4 m).2
  le_refl n := ⟨dyLe_refl _, dyLe_refl _⟩
  le_trans n m k h1 h2 := ⟨dyLe_trans h1.1 h2.1, dyLe_trans h1.2 h2.2⟩
  leBool n m := dyLeBool (decode4 n).1 (decode4 m).1 && dyLeBool (decode4 n).2 (decode4 m).2
  leBool_iff n m := by
    simp only [Bool.and_eq_true, dyLeBool, decide_eq_true_eq, dyLe]
  mid n m := encode4 (dyMid (decode4 n).1 (decode4 m).1) (dyMid (decode4 n).2 (decode4 m).2)
  mid_spec n m hnm := by
    obtain ⟨⟨h1, h2⟩, hnot⟩ := hnm
    have hdec := decode4_encode4 (dyMid (decode4 n).1 (decode4 m).1) (dyMid (decode4 n).2 (decode4 m).2)
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [hdec]; exact dyLe_mid_left h1
    · rw [hdec]; exact dyLe_mid_left h2
    · intro hle
      dsimp only at hle
      rw [hdec] at hle
      by_cases h1' : dyLe (decode4 m).1 (decode4 n).1
      · have h2' : ¬ dyLe (decode4 m).2 (decode4 n).2 := fun h2' => hnot ⟨h1', h2'⟩
        exact dyLt_mid_left h2 h2' hle.2
      · exact dyLt_mid_left h1 h1' hle.1
    · rw [hdec]; exact dyLe_mid_right h1
    · rw [hdec]; exact dyLe_mid_right h2
    · intro hle
      dsimp only at hle
      rw [hdec] at hle
      by_cases h1' : dyLe (decode4 m).1 (decode4 n).1
      · have h2' : ¬ dyLe (decode4 m).2 (decode4 n).2 := fun h2' => hnot ⟨h1', h2'⟩
        exact dyLt_mid_right h2 h2' hle.2
      · exact dyLt_mid_right h1 h1' hle.1

private theorem part6 :
    ∃ P : EffectiveDensePreorder,
      (∃ a b, ¬ P.comp a b) ∧
      (∃ i j, i ≠ j ∧ P.equiv i j) ∧
      (∃ a b, P.lt a b ∧ ∃ c d, IsIntervalGap P.toIndexedPreorder a b c d) ∧
      (∃ A : Nat → Bool,
        IsMaximalAntichain P.toIndexedPreorder (fun x => A x = true) ∧
        ∃ x y, A x = true ∧ A y = true ∧ ¬ P.comp x y) := by
  refine ⟨dyadicPreorder, ?_, ?_, ?_, ?_⟩
  · refine ⟨encode4 (1, 0) (0, 0), encode4 (0, 0) (1, 0), ?_⟩
    rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · simp only [decode4_encode4, dyLe] at h1; omega
    · simp only [decode4_encode4, dyLe] at h2; omega
  · refine ⟨encode4 (0, 0) (0, 0), encode4 (0, 1) (0, 0), ?_, ?_⟩
    · intro h
      have h' := congrArg decode4 h
      rw [decode4_encode4, decode4_encode4] at h'
      simp at h'
    · simp only [IndexedPreorder.equiv, dyadicPreorder, decode4_encode4, dyLe]
      omega
  · have hlt : dyadicPreorder.lt (encode4 (0, 0) (0, 0)) (encode4 (1, 0) (0, 0)) := by
      refine ⟨?_, ?_⟩
      · simp only [dyadicPreorder, decode4_encode4, dyLe]; omega
      · rintro ⟨h1, _⟩
        simp only [decode4_encode4, dyLe] at h1; omega
    exact ⟨encode4 (0, 0) (0, 0), encode4 (1, 0) (0, 0), hlt, part2 dyadicPreorder _ _ hlt⟩
  · let a := encode4 (1, 0) (0, 0)
    let b := encode4 (0, 0) (1, 0)
    have hinc : ¬ dyadicPreorder.comp a b := by
      rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · simp only [a, b, decode4_encode4, dyLe] at h1; omega
      · simp only [a, b, decode4_encode4, dyLe] at h2; omega
    obtain ⟨A, hAa, hAmax⟩ := (part4 dyadicPreorder a).2
    obtain ⟨y, hAy, _, hAinc⟩ := part5 dyadicPreorder.toIndexedPreorder (fun x => A x = true) a b hAmax hAa hinc
    exact ⟨A, hAmax, a, y, hAa, hAy, hAinc⟩

end OMA.S_mo_470112

theorem OMA.solution : type_of% @OMA.S_mo_470112.main :=
  ⟨OMA.S_mo_470112.part1,
   OMA.S_mo_470112.part2,
   OMA.S_mo_470112.part3,
   OMA.S_mo_470112.part4,
   OMA.S_mo_470112.part5,
   OMA.S_mo_470112.part6⟩
