import OMAStatements.S_mo_320751

namespace OMA_mo_320751

open OMA.S_mo_320751

universe u v

-- Part 1: Fundamental critical-point laws and left-reassociation

private lemma le_act {A : Type u} {O : Type v} (L : CritLDAlgebra A O) (x : A) (α : O) :
    L.le α (L.act x α) := by
  induction α using L.wf.induction with
  | h α ih =>
    rcases L.lt_trichotomy α (L.act x α) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr heq
    · exfalso
      have h1 : L.le (L.act x α) (L.act x (L.act x α)) := ih (L.act x α) hgt
      have h2 : L.lt (L.act x (L.act x α)) (L.act x α) := L.act_strictMono x (L.act x α) α hgt
      rcases h1 with hlt' | heq'
      · exact L.lt_irrefl _ (L.lt_trans _ _ _ hlt' h2)
      · rw [← heq'] at h2
        exact L.lt_irrefl _ h2

private lemma crit_op_gt_of_eq {A : Type u} {O : Type v} (L : CritLDAlgebra A O) (x y : A)
    (h : L.crit x = L.crit y) : L.lt (L.crit y) (L.crit (L.op x y)) := by
  rw [L.crit_op, ← h]
  exact L.act_crit_gt x

private lemma crit_op_eq_of_lt {A : Type u} {O : Type v} (L : CritLDAlgebra A O) (x y : A)
    (h : L.lt (L.crit y) (L.crit x)) : L.crit (L.op x y) = L.crit y := by
  rw [L.crit_op]
  exact L.act_fix_lt x (L.crit y) h

private lemma crit_le_crit_op {A : Type u} {O : Type v} (L : CritLDAlgebra A O) (x y : A) :
    L.le (L.crit y) (L.crit (L.op x y)) := by
  rw [L.crit_op]
  exact le_act L x (L.crit y)

private lemma crit_reassoc {A : Type u} {O : Type v} (L : CritLDAlgebra A O) (x y z : A)
    (h : L.lt (L.crit z) (L.crit x)) :
    L.crit (L.op x (L.op y z)) = L.crit (L.op (L.op x y) z) := by
  rw [L.ld, L.crit_op, L.crit_op, L.crit_op, L.act_fix_lt x (L.crit z) h]

private lemma crit_shift_conj {A : Type u} {O : Type v} (L : CritLDAlgebra A O) (x y : A)
    (h : L.lt (L.crit x) (L.crit y)) :
    L.crit (L.op (L.op y x) x) = L.act y (L.crit (L.op x x)) := by
  rw [← crit_reassoc L y x x h, L.crit_op]

-- Part 2: Single-generator unique arrival and 2-adic ruler pattern on p_0..p_7

private lemma evalSeq_constSeq {A : Type u} {r : Nat} (op : A → A → A) (j : Fin r → A)
    (i : Fin r) (k : Nat) :
    evalSeq op j (constSeq i k) = leftPow op (j i) k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [evalSeq, constSeq, List.replicate_succ', List.foldl_append, List.foldl_cons,
      List.foldl_nil, leftPow] at ih ⊢
    rw [ih]

private lemma eq_constSeq_fin1 (w : NonemptySeq 1) :
    w = constSeq ⟨0, by decide⟩ w.2.length := by
  rcases w with ⟨a, l⟩
  have ha : a = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
  subst ha
  simp only [constSeq, Prod.mk.injEq, true_and]
  induction l with
  | nil => rfl
  | cons b tl ih =>
    have hb : b = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp b.isLt)
    subst hb
    rw [List.length_cons, List.replicate_succ]
    exact congrArg _ ih

private lemma uniqueArrival_fin1 {A : Type u} {O : Type v} (L : CritLDAlgebra A O)
    (j : Fin 1 → A) : UniqueArrival L.op L.crit L.lt j := by
  intro α w₁ w₂ h1 h2
  rw [eq_constSeq_fin1 w₁, eq_constSeq_fin1 w₂]
  have hlen : w₁.2.length = w₂.2.length := by
    rcases Nat.lt_trichotomy w₁.2.length w₂.2.length with hlt | heq | hgt
    · exfalso
      have hp := h2.2 w₁.2.length hlt
      have hpre : prefixSeq w₂ w₁.2.length = w₁ := by
        rw [eq_constSeq_fin1 w₁, eq_constSeq_fin1 w₂]
        simp only [prefixSeq, constSeq, List.take_replicate, List.length_replicate,
          Nat.min_eq_left (Nat.le_of_lt hlt)]
      rw [hpre, h1.1] at hp
      exact L.lt_irrefl α hp
    · exact heq
    · exfalso
      have hp := h1.2 w₂.2.length hgt
      have hpre : prefixSeq w₁ w₂.2.length = w₂ := by
        rw [eq_constSeq_fin1 w₁, eq_constSeq_fin1 w₂]
        simp only [prefixSeq, constSeq, List.take_replicate, List.length_replicate,
          Nat.min_eq_left (Nat.le_of_lt hgt)]
      rw [hpre, h2.1] at hp
      exact L.lt_irrefl α hp
  rw [hlen]

private lemma ruler_pattern {A : Type u} {O : Type v} (L : CritLDAlgebra A O) (x : A) :
    let p := leftPow L.op x
    L.lt (L.crit (p 0)) (L.crit (p 1)) ∧
    L.lt (L.crit (p 1)) (L.crit (p 3)) ∧
    L.lt (L.crit (p 3)) (L.crit (p 7)) ∧
    L.crit (p 2) = L.crit (p 0) ∧
    L.crit (p 4) = L.crit (p 0) ∧
    L.crit (p 5) = L.crit (p 1) ∧
    L.crit (p 6) = L.crit (p 0) := by
  dsimp only
  let p := leftPow L.op x
  have hp01 : L.lt (L.crit (p 0)) (L.crit (p 1)) :=
    crit_op_gt_of_eq L x x rfl
  have hp2 : L.crit (p 2) = L.crit (p 0) :=
    crit_op_eq_of_lt L (p 1) x hp01
  have hp3_eq : L.crit (p 3) = L.act (p 1) (L.crit (p 1)) :=
    crit_shift_conj L x (p 1) hp01
  have hp13 : L.lt (L.crit (p 1)) (L.crit (p 3)) := by
    rw [hp3_eq]
    exact L.act_crit_gt (p 1)
  have hp03 : L.lt (L.crit (p 0)) (L.crit (p 3)) :=
    L.lt_trans _ _ _ hp01 hp13
  have hp4 : L.crit (p 4) = L.crit (p 0) :=
    crit_op_eq_of_lt L (p 3) x hp03
  have hp5 : L.crit (p 5) = L.crit (p 1) := by
    have h1 : L.crit (p 5) = L.act (p 3) (L.crit (p 1)) :=
      crit_shift_conj L x (p 3) hp03
    rw [h1]
    exact L.act_fix_lt (p 3) (L.crit (p 1)) hp13
  have hp6 : L.crit (p 6) = L.crit (p 0) := by
    have hlt : L.lt (L.crit x) (L.crit (p 5)) := by rw [hp5]; exact hp01
    exact crit_op_eq_of_lt L (p 5) x hlt
  have hp37 : L.lt (L.crit (p 3)) (L.crit (p 7)) := by
    have h5lt : L.lt (L.crit x) (L.crit (p 5)) := by rw [hp5]; exact hp01
    have h7a : L.crit (p 7) = L.act (p 5) (L.crit (p 1)) :=
      crit_shift_conj L x (p 5) h5lt
    have h1_act4 : L.crit (p 1) = L.act (p 4) (L.crit x) := by
      rw [← L.crit_op]; exact hp5.symm
    have h7b : L.act (p 5) (L.crit (p 1)) = L.act (p 4) (L.crit (p 1)) :=
      calc L.act (p 5) (L.crit (p 1))
        _ = L.act (L.op (p 4) x) (L.act (p 4) (L.crit x)) := by rw [h1_act4]; rfl
        _ = L.act (p 4) (L.act x (L.crit x)) := L.act_op (p 4) x (L.crit x)
        _ = L.act (p 4) (L.crit (p 1)) := by rw [← L.crit_op]; rfl
    have h1_act3 : L.crit (p 1) = L.act (p 3) (L.crit (p 1)) :=
      (L.act_fix_lt (p 3) (L.crit (p 1)) hp13).symm
    have h7c : L.act (p 4) (L.crit (p 1)) = L.act (p 3) (L.act x (L.crit (p 1))) :=
      calc L.act (p 4) (L.crit (p 1))
        _ = L.act (L.op (p 3) x) (L.act (p 3) (L.crit (p 1))) := by
              conv => lhs; rw [h1_act3]
              rfl
        _ = L.act (p 3) (L.act x (L.crit (p 1))) := L.act_op (p 3) x (L.crit (p 1))
    have h3_actx : L.act x (L.crit (p 1)) = L.crit (p 3) := by
      rw [hp3_eq]
      have h1x : L.crit (p 1) = L.act x (L.crit x) := L.crit_op x x
      rw [h1x]
      exact (L.act_op x x (L.crit x)).symm
    rw [h7a, h7b, h7c, h3_actx]
    exact L.act_crit_gt (p 3)
  exact ⟨hp01, hp13, hp37, hp2, hp4, hp5, hp6⟩

private lemma arrivesAt_constSeq_0137 {A : Type u} {O : Type v} (L : CritLDAlgebra A O)
    {r : Nat} (j : Fin r → A) (i : Fin r) :
    let p := leftPow L.op (j i)
    ArrivesAt L.op L.crit L.lt j (constSeq i 0) (L.crit (p 0)) ∧
    ArrivesAt L.op L.crit L.lt j (constSeq i 1) (L.crit (p 1)) ∧
    ArrivesAt L.op L.crit L.lt j (constSeq i 3) (L.crit (p 3)) ∧
    ArrivesAt L.op L.crit L.lt j (constSeq i 7) (L.crit (p 7)) := by
  dsimp only
  let p := leftPow L.op (j i)
  obtain ⟨hp01, hp13, hp37, hp2, hp4, hp5, hp6⟩ := ruler_pattern L (j i)
  have hp03 : L.lt (L.crit (p 0)) (L.crit (p 3)) := L.lt_trans _ _ _ hp01 hp13
  have hp07 : L.lt (L.crit (p 0)) (L.crit (p 7)) := L.lt_trans _ _ _ hp03 hp37
  have hp17 : L.lt (L.crit (p 1)) (L.crit (p 7)) := L.lt_trans _ _ _ hp13 hp37
  have hpre : ∀ (k m : Nat), m < k →
      evalSeq L.op j (prefixSeq (constSeq i k) m) = p m := by
    intro k m hmk
    have : prefixSeq (constSeq i k) m = constSeq i m := by
      simp only [prefixSeq, constSeq, List.take_replicate, Nat.min_eq_left (Nat.le_of_lt hmk)]
    rw [this, evalSeq_constSeq]
  refine ⟨⟨evalSeq_constSeq L.op j i 0 ▸ rfl, fun m hm => by simp [constSeq] at hm⟩,
    ⟨evalSeq_constSeq L.op j i 1 ▸ rfl, fun m hm => by
      simp only [constSeq, List.length_replicate] at hm
      rw [hpre 1 m hm]
      have : m = 0 := by omega
      subst this; exact hp01⟩,
    ⟨evalSeq_constSeq L.op j i 3 ▸ rfl, fun m hm => by
      simp only [constSeq, List.length_replicate] at hm
      rw [hpre 3 m hm]
      match m with
      | 0 => exact hp03
      | 1 => exact hp13
      | 2 => rw [hp2]; exact hp03⟩,
    ⟨evalSeq_constSeq L.op j i 7 ▸ rfl, fun m hm => by
      simp only [constSeq, List.length_replicate] at hm
      rw [hpre 7 m hm]
      match m with
      | 0 => exact hp07
      | 1 => exact hp17
      | 2 => rw [hp2]; exact hp07
      | 3 => exact hp37
      | 4 => rw [hp4]; exact hp07
      | 5 => rw [hp5]; exact hp17
      | 6 => rw [hp6]; exact hp07⟩⟩

private lemma part2 {A : Type u} {O : Type v} (L : CritLDAlgebra A O) (j : Fin 1 → A) :
    UniqueArrival L.op L.crit L.lt j ∧
    let p := leftPow L.op (j ⟨0, by decide⟩)
    L.lt (L.crit (p 0)) (L.crit (p 1)) ∧
    L.lt (L.crit (p 1)) (L.crit (p 3)) ∧
    L.lt (L.crit (p 3)) (L.crit (p 7)) ∧
    L.crit (p 2) = L.crit (p 0) ∧
    L.crit (p 4) = L.crit (p 0) ∧
    L.crit (p 5) = L.crit (p 1) ∧
    L.crit (p 6) = L.crit (p 0) ∧
    ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 0) (L.crit (p 0)) ∧
    ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 1) (L.crit (p 1)) ∧
    ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 3) (L.crit (p 3)) ∧
    ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 7) (L.crit (p 7)) ∧
    ¬ ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 2) (L.crit (p 2)) ∧
    ¬ ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 4) (L.crit (p 4)) ∧
    ¬ ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 5) (L.crit (p 5)) ∧
    ¬ ArrivesAt L.op L.crit L.lt j (constSeq ⟨0, by decide⟩ 6) (L.crit (p 6)) := by
  dsimp only
  let z : Fin 1 := ⟨0, by decide⟩
  let p := leftPow L.op (j z)
  obtain ⟨hp01, hp13, hp37, hp2, hp4, hp5, hp6⟩ := ruler_pattern L (j z)
  obtain ⟨ha0, ha1, ha3, ha7⟩ := arrivesAt_constSeq_0137 L j z
  have hpre : ∀ (k m : Nat), m < k →
      evalSeq L.op j (prefixSeq (constSeq z k) m) = p m := by
    intro k m hmk
    have : prefixSeq (constSeq z k) m = constSeq z m := by
      simp only [prefixSeq, constSeq, List.take_replicate, Nat.min_eq_left (Nat.le_of_lt hmk)]
    rw [this, evalSeq_constSeq]
  refine ⟨uniqueArrival_fin1 L j, hp01, hp13, hp37, hp2, hp4, hp5, hp6,
    ha0, ha1, ha3, ha7, ?_, ?_, ?_, ?_⟩
  · intro h
    have hlt := h.2 0 (by simp [constSeq])
    rw [hpre 2 0 (by decide), hp2] at hlt
    exact L.lt_irrefl _ hlt
  · intro h
    have hlt := h.2 0 (by simp [constSeq])
    rw [hpre 4 0 (by decide), hp4] at hlt
    exact L.lt_irrefl _ hlt
  · intro h
    have hlt := h.2 1 (by simp [constSeq])
    rw [hpre 5 1 (by decide), hp5] at hlt
    exact L.lt_irrefl _ hlt
  · intro h
    have hlt := h.2 0 (by simp [constSeq])
    rw [hpre 6 0 (by decide), hp6] at hlt
    exact L.lt_irrefl _ hlt

-- Part 3: Structural obstructions to unique arrival

private lemma arrivesAt_single {A : Type u} {O : Type v} (L : CritLDAlgebra A O)
    {r : Nat} (j : Fin r → A) (q : Fin r) :
    ArrivesAt L.op L.crit L.lt j (q, []) (L.crit (j q)) :=
  ⟨rfl, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩

private lemma part3 {A : Type u} {O : Type v} (L : CritLDAlgebra A O)
    (r : Nat) (j : Fin r → A) (hU : UniqueArrival L.op L.crit L.lt j) :
    (∀ p q : Fin r, L.crit (j p) = L.crit (j q) → p = q) ∧
    (∀ (q : Fin r) (w : NonemptySeq r),
      ArrivesAt L.op L.crit L.lt j w (L.crit (j q)) → w = (q, [])) ∧
    (∀ p q : Fin r, L.lt (L.crit (j p)) (L.crit (j q)) →
      L.crit (leftPow L.op (j p) 1) ≠ L.crit (j q) ∧
      L.crit (leftPow L.op (j p) 3) ≠ L.crit (j q) ∧
      L.crit (leftPow L.op (j p) 7) ≠ L.crit (j q)) ∧
    (∀ (a : Fin r) (mid : List (Fin r)) (last : Fin r) (α : O),
      ArrivesAt L.op L.crit L.lt j (a, mid ++ [last]) α →
      L.le (L.crit (evalSeq L.op j (a, mid))) (L.crit (j last)) ∧
      L.lt (L.crit (j last)) α) := by
  have hiso : ∀ (q : Fin r) (w : NonemptySeq r),
      ArrivesAt L.op L.crit L.lt j w (L.crit (j q)) → w = (q, []) :=
    fun q w hw => hU (L.crit (j q)) w (q, []) hw (arrivesAt_single L j q)
  refine ⟨?_, hiso, ?_, ?_⟩
  · intro p q hpq
    have h1 : ArrivesAt L.op L.crit L.lt j (p, []) (L.crit (j q)) := by
      rw [← hpq]; exact arrivesAt_single L j p
    have heq := hiso q (p, []) h1
    exact (Prod.mk.inj heq).1
  · intro p q _
    obtain ⟨_, ha1, ha3, ha7⟩ := arrivesAt_constSeq_0137 L j p
    refine ⟨?_, ?_, ?_⟩
    · intro h
      rw [h] at ha1
      have heq := hiso q (constSeq p 1) ha1
      have hlen := congrArg (fun w => w.2.length) heq
      simp [constSeq] at hlen
    · intro h
      rw [h] at ha3
      have heq := hiso q (constSeq p 3) ha3
      have hlen := congrArg (fun w => w.2.length) heq
      simp [constSeq] at hlen
    · intro h
      rw [h] at ha7
      have heq := hiso q (constSeq p 7) ha7
      have hlen := congrArg (fun w => w.2.length) heq
      simp [constSeq] at hlen
  · intro a mid last α harr
    have heval : evalSeq L.op j (a, mid ++ [last]) = L.op (evalSeq L.op j (a, mid)) (j last) := by
      simp [evalSeq]
    have hα : L.crit (L.op (evalSeq L.op j (a, mid)) (j last)) = α := by
      rw [← heval]; exact harr.1
    have hpre : prefixSeq (a, mid ++ [last]) mid.length = (a, mid) := by
      simp [prefixSeq]
    have hlt_mid : L.lt (L.crit (evalSeq L.op j (a, mid))) α := by
      have h := harr.2 mid.length (by simp)
      rw [hpre] at h
      exact h
    constructor
    · rcases L.lt_trichotomy (L.crit (evalSeq L.op j (a, mid))) (L.crit (j last)) with hlt | heq | hgt
      · exact Or.inl hlt
      · exact Or.inr heq
      · exfalso
        have hdrop : L.crit (L.op (evalSeq L.op j (a, mid)) (j last)) = L.crit (j last) :=
          crit_op_eq_of_lt L (evalSeq L.op j (a, mid)) (j last) hgt
        rw [hα] at hdrop
        rw [← hdrop] at hgt
        exact L.lt_irrefl _ (L.lt_trans _ _ _ hlt_mid hgt)
    · have hle : L.le (L.crit (j last)) α := by
        rw [← hα]
        exact crit_le_crit_op L (evalSeq L.op j (a, mid)) (j last)
      rcases hle with hlt | heq
      · exact hlt
      · exfalso
        rw [← heq] at harr
        have heq_w := hiso last (a, mid ++ [last]) harr
        have hlen := congrArg (fun w => w.2.length) heq_w
        simp at hlen

-- Part 4: Explicit Laver table A_2 model and r = 2 failure of unique arrival

private lemma part4 :
    (∀ x y z : Fin 4, laver2Op x (laver2Op y z) = laver2Op (laver2Op x y) (laver2Op x z)) ∧
    (∀ x : Fin 4, laver2Op ⟨3, by decide⟩ x = x ∧ laver2Op x ⟨3, by decide⟩ = ⟨3, by decide⟩) ∧
    (leftPow laver2Op ⟨0, by decide⟩ 0 = ⟨0, by decide⟩ ∧
     leftPow laver2Op ⟨0, by decide⟩ 1 = ⟨1, by decide⟩ ∧
     leftPow laver2Op ⟨0, by decide⟩ 2 = ⟨2, by decide⟩ ∧
     leftPow laver2Op ⟨0, by decide⟩ 3 = ⟨3, by decide⟩) ∧
    (∃ j : Fin 2 → Fin 4,
      laver2Crit (j ⟨0, by decide⟩) < laver2Crit (j ⟨1, by decide⟩) ∧
      ¬ UniqueArrival laver2Op laver2Crit (· < ·) j) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  let j : Fin 2 → Fin 4 := fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  refine ⟨j, by decide, ?_⟩
  intro hU
  have ha1 : ArrivesAt laver2Op laver2Crit (· < ·) j (⟨0, by decide⟩, [⟨0, by decide⟩]) 1 := by
    refine ⟨rfl, fun u hu => ?_⟩
    simp at hu
    subst hu
    decide
  have ha2 : ArrivesAt laver2Op laver2Crit (· < ·) j (⟨1, by decide⟩, []) 1 :=
    ⟨rfl, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
  have heq := hU 1 _ _ ha1 ha2
  have hlen := congrArg (fun w => w.2.length) heq
  simp at hlen

end OMA_mo_320751

theorem OMA.solution : type_of% @OMA.S_mo_320751.main := by
  refine ⟨fun A O L x y z =>
    ⟨OMA_mo_320751.le_act L x,
     OMA_mo_320751.crit_op_gt_of_eq L x y,
     OMA_mo_320751.crit_op_eq_of_lt L x y,
     OMA_mo_320751.crit_le_crit_op L x y,
     OMA_mo_320751.crit_reassoc L x y z,
     OMA_mo_320751.crit_shift_conj L x y⟩,
    fun A O L j => OMA_mo_320751.part2 L j,
    fun A O L r j hU => OMA_mo_320751.part3 L r j hU,
    OMA_mo_320751.part4⟩
