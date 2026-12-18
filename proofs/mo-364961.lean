import OMAStatements.S_mo_364961

namespace OMA.S_mo_364961.Proof

open OMA.S_mo_364961

/-! ### Part 1: Hilbert combinators and internal derivations in `GL` -/

private theorem gl_id (A : ModalFormula) : GLProv (.imp A A) :=
  .mp (.mp (.axS A (.imp A A) A) (.axK A (.imp A A))) (.axK A A)

private theorem gl_comp {A B C : ModalFormula}
    (h1 : GLProv (.imp B C)) (h2 : GLProv (.imp A B)) : GLProv (.imp A C) :=
  .mp (.mp (.axS A B C) (.mp (.axK (.imp B C) A) h1)) h2

private theorem gl_imp_of_imp {A B C : ModalFormula} (h : GLProv (.imp B C)) :
    GLProv (.imp (.imp A B) (.imp A C)) :=
  .mp (.axS A B C) (.mp (.axK (.imp B C) A) h)

private theorem gl_syl {A B C : ModalFormula} :
    GLProv (.imp (.imp B C) (.imp (.imp A B) (.imp A C))) :=
  gl_comp (.axS A B C) (.axK (.imp B C) A)

private theorem gl_box_imp {A B : ModalFormula} (h : GLProv (.imp A B)) :
    GLProv (.imp (.box A) (.box B)) :=
  .mp (.axDist A B) (.nec h)

private def mAnd (A B : ModalFormula) : ModalFormula :=
  mNeg (.imp A (mNeg B))

private theorem gl_efq (A : ModalFormula) : GLProv (.imp .bot A) :=
  gl_comp (.axDN A) (.axK .bot (mNeg A))

private theorem gl_flip {X Y Z : ModalFormula} (h : GLProv (.imp X (.imp Y Z))) :
    GLProv (.imp Y (.imp X Z)) := by
  have h' : GLProv (.imp Y (.imp (.imp X Y) (.imp X Z))) :=
    gl_comp (.axS X Y Z) (.mp (.axK (.imp X (.imp Y Z)) Y) h)
  exact .mp (.mp (.axS Y (.imp X Y) (.imp X Z)) h') (.axK Y X)

private theorem gl_contrapos {A B : ModalFormula} (h : GLProv (.imp A B)) :
    GLProv (.imp (mNeg B) (mNeg A)) :=
  .mp (gl_flip (gl_comp (.axS A B .bot) (.axK (mNeg B) A))) h

private theorem gl_and_intro (A B : ModalFormula) : GLProv (.imp A (.imp B (mAnd A B))) := by
  have h1 : GLProv (.imp A (.imp (.imp A (mNeg B)) (mNeg B))) :=
    gl_flip (gl_id (.imp A (mNeg B)))
  have h2 : GLProv (.imp B (.imp (mNeg B) .bot)) :=
    gl_flip (gl_id (mNeg B))
  have h3 : GLProv (.imp B (.imp (.imp (.imp A (mNeg B)) (mNeg B)) (mAnd A B))) :=
    gl_comp gl_syl h2
  exact gl_comp (gl_flip h3) h1

private theorem gl_and_left (A B : ModalFormula) : GLProv (.imp (mAnd A B) A) := by
  have h1 : GLProv (.imp (mNeg A) (.imp A (mNeg B))) :=
    gl_imp_of_imp (gl_efq (mNeg B))
  exact gl_comp (.axDN A) (gl_contrapos h1)

private theorem gl_and_right (A B : ModalFormula) : GLProv (.imp (mAnd A B) B) := by
  have h1 : GLProv (.imp (mNeg B) (.imp A (mNeg B))) := .axK (mNeg B) A
  exact gl_comp (.axDN B) (gl_contrapos h1)

private theorem gl_trans4 (A : ModalFormula) : GLProv (.imp (.box A) (.box (.box A))) := by
  let B := mAnd A (.box A)
  have h1 : GLProv (.imp A (.imp (.box A) B)) := gl_and_intro A (.box A)
  have h2 : GLProv (.imp (.box B) (.box A)) := gl_box_imp (gl_and_left A (.box A))
  have hc : GLProv (.imp (.imp (.box A) B) (.imp (.box B) B)) :=
    .mp (gl_flip gl_syl) h2
  have h3 : GLProv (.imp A (.imp (.box B) B)) := gl_comp hc h1
  have h4 : GLProv (.imp (.box A) (.box (.imp (.box B) B))) := gl_box_imp h3
  have h5 : GLProv (.imp (.box (.imp (.box B) B)) (.box B)) := .axLob B
  have h6 : GLProv (.imp (.box B) (.box (.box A))) := gl_box_imp (gl_and_right A (.box A))
  exact gl_comp h6 (gl_comp h5 h4)

private theorem gl_lob_rule (A : ModalFormula) (h : GLProv (.imp (.box A) A)) : GLProv A :=
  .mp h (.mp (.axLob A) (.nec h))

private theorem gl_godel2 :
    GLProv (.imp (mNeg (.box .bot)) (mNeg (.box (mNeg (.box .bot))))) :=
  gl_contrapos (.axLob .bot)

/-! ### Part 2: Finite Kripke soundness and converse frame characterization -/

private theorem allFin_true_iff : ∀ (n : Nat) (p : Fin n → Bool),
    allFin n p = true ↔ ∀ i : Fin n, p i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, p => by
    simp only [allFin, Bool.and_eq_true]
    rw [allFin_true_iff n]
    constructor
    · rintro ⟨hlast, hprev⟩ ⟨i, hi⟩
      by_cases heq : i = n
      · subst heq; exact hlast
      · exact hprev ⟨i, by omega⟩
    · intro hall
      exact ⟨hall ⟨n, Nat.lt_succ_self n⟩, fun i => hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩⟩

private def countFin : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => (if p ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) +
      countFin n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem countFin_lt_of_imp_strict : ∀ (n : Nat) (p q : Fin n → Bool),
    (∀ i, p i = true → q i = true) → (∃ i, p i = false ∧ q i = true) →
    countFin n p < countFin n q
  | 0, _, _, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, p, q, himp, ⟨⟨i, hi⟩, hpi, hqi⟩ => by
    simp only [countFin]
    have hle : ∀ (m : Nat) (a b : Fin m → Bool), (∀ j, a j = true → b j = true) →
        countFin m a ≤ countFin m b := by
      intro m
      induction m with
      | zero => intro _ _ _; exact Nat.le_refl 0
      | succ m ih =>
        intro a b hab
        simp only [countFin]
        have h1 : (if a ⟨m, Nat.lt_succ_self m⟩ = true then 1 else 0) ≤
            (if b ⟨m, Nat.lt_succ_self m⟩ = true then 1 else 0) := by
          cases ha : a ⟨m, Nat.lt_succ_self m⟩
          · simp
          · simp [hab _ ha]
        have h2 := ih (fun j => a ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
          (fun j => b ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (fun j hj => hab _ hj)
        omega
    by_cases heq : i = n
    · subst heq
      have h2 := hle i (fun j => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun j => q ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) (fun j hj => himp _ hj)
      simp [hpi, hqi]
      omega
    · have h1 : (if p ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) ≤
          (if q ⟨n, Nat.lt_succ_self n⟩ = true then 1 else 0) := by
        cases hp : p ⟨n, Nat.lt_succ_self n⟩
        · simp
        · simp [himp _ hp]
      have h2 := countFin_lt_of_imp_strict n
        (fun j => p ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun j => q ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        (fun j hj => himp _ hj)
        ⟨⟨i, by omega⟩, hpi, hqi⟩
      omega

private theorem eval_lob_sound (n : Nat) (R : Fin n → Fin n → Bool)
    (hirr : ∀ i : Fin n, R i i = false)
    (htrans : ∀ i j k : Fin n, R i j = true → R j k = true → R i k = true)
    (V : Nat → Fin n → Bool) (A : ModalFormula) :
    ∀ k : Nat, ∀ w : Fin n, countFin n (R w) ≤ k →
      evalModal n R V w (.imp (.box (.imp (.box A) A)) (.box A)) = true := by
  intro k
  induction k with
  | zero =>
    intro w hle
    simp only [evalModal, Bool.or_eq_true, Bool.not_eq_true']
    right
    rw [allFin_true_iff]
    intro u
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    left
    cases hru : R w u with
    | false => rfl
    | true =>
      have hpos : countFin n (fun _ => false) < countFin n (R w) :=
        countFin_lt_of_imp_strict n (fun _ => false) (R w) (fun _ h => nomatch h) ⟨u, rfl, hru⟩
      omega
  | succ k ih =>
    intro w hle
    simp only [evalModal, Bool.or_eq_true, Bool.not_eq_true']
    cases hprem : allFin n (fun u => !(R w u) || (!(allFin n (fun v => !(R u v) || evalModal n R V v A)) || evalModal n R V u A)) with
    | false => exact Or.inl rfl
    | true =>
      right
      rw [allFin_true_iff] at hprem ⊢
      intro u
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      cases hwu : R w u with
      | false => exact Or.inl rfl
      | true =>
        right
        have hu_imp := hprem u
        simp only [hwu, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true'] at hu_imp
        rcases hu_imp with hbox_false | hu_true
        · -- Show □A is actually true at u using IH on u!
          have hcnt : countFin n (R u) < countFin n (R w) :=
            countFin_lt_of_imp_strict n (R u) (R w) (fun v huv => htrans w u v hwu huv) ⟨u, hirr u, hwu⟩
          have hih := ih u (by omega)
          simp only [evalModal, Bool.or_eq_true, Bool.not_eq_true'] at hih
          have hu_prem : allFin n (fun v => !(R u v) || (!(allFin n (fun z => !(R v z) || evalModal n R V z A)) || evalModal n R V v A)) = true := by
            rw [allFin_true_iff]
            intro v
            simp only [Bool.or_eq_true, Bool.not_eq_true']
            cases huv : R u v with
            | false => exact Or.inl rfl
            | true =>
              right
              have hwv := htrans w u v hwu huv
              have hv := hprem v
              simp only [hwv, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true'] at hv
              exact hv
          rcases hih with hfalse | hbox_true
          · rw [hu_prem] at hfalse; cases hfalse
          · rw [hbox_true] at hbox_false; cases hbox_false
        · exact hu_true

private theorem kripke_sound (n : Nat) (R : Fin n → Fin n → Bool)
    (hirr : ∀ i : Fin n, R i i = false)
    (htrans : ∀ i j k : Fin n, R i j = true → R j k = true → R i k = true)
    (V : Nat → Fin n → Bool) (φ : ModalFormula) (h : GLProv φ) :
    ∀ w : Fin n, evalModal n R V w φ = true := by
  induction h with
  | axK A B =>
    intro w; simp only [evalModal]
    cases evalModal n R V w A <;> cases evalModal n R V w B <;> rfl
  | axS A B C =>
    intro w; simp only [evalModal]
    cases evalModal n R V w A <;> cases evalModal n R V w B <;> cases evalModal n R V w C <;> rfl
  | axDN A =>
    intro w; simp only [evalModal]
    cases evalModal n R V w A <;> rfl
  | axDist A B =>
    intro w
    simp only [evalModal, Bool.or_eq_true, Bool.not_eq_true']
    cases h1 : allFin n (fun u => !(R w u) || (!(evalModal n R V u A) || evalModal n R V u B)) with
    | false => exact Or.inl rfl
    | true =>
      right
      cases h2 : allFin n (fun u => !(R w u) || evalModal n R V u A) with
      | false => exact Or.inl rfl
      | true =>
        right
        rw [allFin_true_iff] at h1 h2 ⊢
        intro u
        have hu1 := h1 u
        have hu2 := h2 u
        cases hwu : R w u <;> cases hA : evalModal n R V u A <;> cases hB : evalModal n R V u B <;>
          simp_all
  | axLob A =>
    intro w
    exact eval_lob_sound n R hirr htrans V A (countFin n (R w)) w (Nat.le_refl _)
  | mp _ _ ih1 ih2 =>
    intro w
    have h1 := ih1 w
    have h2 := ih2 w
    simp only [evalModal, h2, Bool.not_true, Bool.false_or] at h1
    exact h1
  | nec _ ih =>
    intro w
    simp only [evalModal]
    rw [allFin_true_iff]
    intro u
    simp [ih u]

private theorem kripke_converse (n : Nat) (R : Fin n → Fin n → Bool)
    (hvalid : ∀ (V : Nat → Fin n → Bool) (w : Fin n),
      evalModal n R V w (.imp (.box (.imp (.box (.var 0)) (.var 0))) (.box (.var 0))) = true) :
    (∀ i : Fin n, R i i = false) ∧
    (¬ ∃ f : Nat → Fin n, ∀ t : Nat, R (f t) (f (t + 1)) = true) := by
  constructor
  · intro i
    cases hii : R i i with
    | false => rfl
    | true =>
      let V : Nat → Fin n → Bool := fun _ u => !(u == i)
      have hv := hvalid V i
      simp only [evalModal, Bool.or_eq_true, Bool.not_eq_true'] at hv
      have hbox_false : allFin n (fun u => !(R i u) || V 0 u) = false := by
        cases h : allFin n (fun u => !(R i u) || V 0 u) with
        | false => rfl
        | true =>
          have hi := (allFin_true_iff n _).mp h i
          simp [V, hii] at hi
      have hprem_true : allFin n (fun u => !(R i u) || (!(allFin n (fun v => !(R u v) || V 0 v)) || V 0 u)) = true := by
        rw [allFin_true_iff]
        intro u
        simp only [Bool.or_eq_true, Bool.not_eq_true']
        by_cases hui : u = i
        · subst hui
          right; left; exact hbox_false
        · right; right
          have hne : (u == i) = false := beq_false_of_ne hui
          simp [V, hne]
      rcases hv with h1 | h2
      · rw [hprem_true] at h1; cases h1
      · rw [hbox_false] at h2; cases h2
  · rintro ⟨f, hf⟩
    let V : Nat → Fin n → Bool := fun _ u =>
      @ite Bool (∃ t : Nat, f t = u) (Classical.propDecidable _) false true
    have hV_false : ∀ t, V 0 (f t) = false := fun t => by
      simp [V]
    have hv := hvalid V (f 0)
    simp only [evalModal, Bool.or_eq_true, Bool.not_eq_true'] at hv
    have hbox_false : ∀ t, allFin n (fun u => !(R (f t) u) || V 0 u) = false := by
      intro t
      cases h : allFin n (fun u => !(R (f t) u) || V 0 u) with
      | false => rfl
      | true =>
        have h1 := (allFin_true_iff n _).mp h (f (t + 1))
        simp [hf t, hV_false (t + 1)] at h1
    have hprem_true : allFin n (fun u => !(R (f 0) u) || (!(allFin n (fun v => !(R u v) || V 0 v)) || V 0 u)) = true := by
      rw [allFin_true_iff]
      intro u
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      by_cases hex : ∃ t : Nat, f t = u
      · rcases hex with ⟨t, rfl⟩
        right; left; exact hbox_false t
      · right; right
        simp [V, hex]
    rcases hv with h1 | h2
    · rw [hprem_true] at h1; cases h1
    · rw [hbox_false 0] at h2; cases h2

/-! ### Part 3: Arithmetical soundness of `GL` from HBL1–HBL3 + Diagonal Lemma -/

private theorem ps_comp (S : ProvabilityStructure) {A B C : S.Form}
    (h1 : S.Prv (S.imp B C)) (h2 : S.Prv (S.imp A B)) : S.Prv (S.imp A C) :=
  S.mp (S.mp (S.axS A B C) (S.mp (S.axK (S.imp B C) A) h1)) h2

private theorem ps_box_imp (S : ProvabilityStructure) {A B : S.Form}
    (h : S.Prv (S.imp A B)) : S.Prv (S.imp (S.box A) (S.box B)) :=
  S.mp (S.hbl2 A B) (S.hbl1 h)

private theorem ps_lob (S : ProvabilityStructure) (A : S.Form) :
    S.Prv (S.imp (S.box (S.imp (S.box A) A)) (S.box A)) := by
  rcases S.diag A with ⟨D, hD1, hD2⟩
  -- 1. □D → □A
  have h1 : S.Prv (S.imp (S.box D) (S.box (S.imp (S.box D) A))) := ps_box_imp S hD1
  have h2 : S.Prv (S.imp (S.box D) (S.imp (S.box (S.box D)) (S.box A))) :=
    ps_comp S (S.hbl2 (S.box D) A) h1
  have hDA : S.Prv (S.imp (S.box D) (S.box A)) :=
    S.mp (S.mp (S.axS (S.box D) (S.box (S.box D)) (S.box A)) h2) (S.hbl3 D)
  -- 2. (□A → A) → D
  have h3 : S.Prv (S.imp (S.imp (S.box A) A) (S.imp (S.box D) A)) := by
    -- Flip of syl: (□D → □A) → (□A → A) → (□D → A)
    have hflip : ∀ X Y Z, S.Prv (S.imp X (S.imp Y Z)) → S.Prv (S.imp Y (S.imp X Z)) := by
      intro X Y Z h
      have h' : S.Prv (S.imp Y (S.imp (S.imp X Y) (S.imp X Z))) :=
        ps_comp S (S.axS X Y Z) (S.mp (S.axK (S.imp X (S.imp Y Z)) Y) h)
      exact S.mp (S.mp (S.axS Y (S.imp X Y) (S.imp X Z)) h') (S.axK Y X)
    have hsyl : S.Prv (S.imp (S.imp (S.box A) A) (S.imp (S.imp (S.box D) (S.box A)) (S.imp (S.box D) A))) :=
      ps_comp S (S.axS (S.box D) (S.box A) A) (S.axK (S.imp (S.box A) A) (S.box D))
    exact S.mp (hflip _ _ _ hsyl) hDA
  have h4 : S.Prv (S.imp (S.imp (S.box A) A) D) := ps_comp S hD2 h3
  -- 3. □(□A → A) → □D → □A
  exact ps_comp S hDA (ps_box_imp S h4)

private theorem part3 (S : ProvabilityStructure) (val : Nat → S.Form) (φ : ModalFormula)
    (h : GLProv φ) : S.Prv (realize S val φ) := by
  induction h with
  | axK A B => exact S.axK (realize S val A) (realize S val B)
  | axS A B C => exact S.axS (realize S val A) (realize S val B) (realize S val C)
  | axDN A => exact S.axDN (realize S val A)
  | axDist A B => exact S.hbl2 (realize S val A) (realize S val B)
  | axLob A => exact ps_lob S (realize S val A)
  | mp _ _ ih1 ih2 => exact S.mp ih1 ih2
  | nec _ ih => exact S.hbl1 ih

/-! ### Part 4: Iterated-consistency non-collapse & concrete non-degenerate model -/

private theorem iterBox_bot_not_provable (k : Nat) : ¬ GLProv (iterBox k .bot) := by
  intro hprov
  let R : Fin (k + 1) → Fin (k + 1) → Bool := fun i j => decide (i.val < j.val)
  have hirr : ∀ i : Fin (k + 1), R i i = false := fun i => by simp [R]
  have htrans : ∀ i j l : Fin (k + 1), R i j = true → R j l = true → R i l = true := by
    intro i j l h1 h2
    simp only [R, decide_eq_true_eq] at h1 h2 ⊢
    omega
  have hsound := kripke_sound (k + 1) R hirr htrans (fun _ _ => false) (iterBox k .bot) hprov
    ⟨0, Nat.zero_lt_succ k⟩
  have hfalse : ∀ m : Nat, m ≤ k →
      evalModal (k + 1) R (fun _ _ => false) ⟨k - m, by omega⟩ (iterBox m .bot) = false := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      simp only [iterBox, evalModal]
      cases h : allFin (k + 1) (fun u => !(R ⟨k - (m + 1), by omega⟩ u) ||
          evalModal (k + 1) R (fun _ _ => false) u (iterBox m .bot)) with
      | false => rfl
      | true =>
        have h1 := (allFin_true_iff (k + 1) _).mp h ⟨k - m, by omega⟩
        have hlt : R ⟨k - (m + 1), by omega⟩ ⟨k - m, by omega⟩ = true := by
          simp only [R, decide_eq_true_eq]; omega
        rw [hlt, ih (by omega)] at h1
        cases h1
  have h0 := hfalse k (Nat.le_refl k)
  simp only [Nat.sub_self] at h0
  rw [hsound] at h0
  cases h0

private def natDiag (A : Nat → Prop) (n : Nat) : Prop :=
  (∀ m, m < n → natDiag A m) → A n

private def natModel : ProvabilityStructure where
  Form := Nat → Prop
  bot := fun _ => False
  imp := fun P Q n => P n → Q n
  box := fun P n => ∀ m, m < n → P m
  Prv := fun P => ∀ n, P n
  axK := fun _ _ _ ha _ => ha
  axS := fun _ _ _ _ habc hab ha => habc ha (hab ha)
  axDN := fun _ _ hnn => Classical.byContradiction hnn
  mp := fun hab ha n => hab n (ha n)
  hbl1 := fun ha _ m _ => ha m
  hbl2 := fun _ _ _ hab ha m hm => hab m hm (ha m hm)
  hbl3 := fun _ _ ha m hm l hl => ha l (Nat.lt_trans hl hm)
  diag := fun A =>
    ⟨natDiag A,
     fun n h => by rw [natDiag] at h; exact h,
     fun n h => by rw [natDiag]; exact h⟩

private theorem natModel_noncollapse : ∀ k : Nat, ¬ natModel.Prv (iterBoxS natModel k natModel.bot) := by
  have hnot : ∀ k : Nat, ¬ iterBoxS natModel k natModel.bot k := by
    intro k
    induction k with
    | zero => intro h; exact h
    | succ k ih =>
      intro h
      exact ih (h k (Nat.lt_succ_self k))
  intro k hprv
  exact hnot k (hprv k)

end OMA.S_mo_364961.Proof

theorem OMA.solution : type_of% @OMA.S_mo_364961.main :=
  ⟨⟨OMA.S_mo_364961.Proof.gl_trans4,
    OMA.S_mo_364961.Proof.gl_lob_rule,
    OMA.S_mo_364961.Proof.gl_godel2⟩,
   ⟨OMA.S_mo_364961.Proof.kripke_sound,
    OMA.S_mo_364961.Proof.kripke_converse⟩,
   OMA.S_mo_364961.Proof.part3,
   ⟨OMA.S_mo_364961.Proof.iterBox_bot_not_provable,
    ⟨OMA.S_mo_364961.Proof.natModel, OMA.S_mo_364961.Proof.natModel_noncollapse⟩⟩⟩
