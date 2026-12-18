import OMAStatements.S_mo_242174

open OMA.S_mo_242174 CategoryTheory

private lemma pentagon_mask (A B C D : Obj) (i : ℕ) :
    Bool.xor
      (Bool.xor ((tensorHom (assocIso A B C).hom (identity D)).mask i)
        ((assocIso A (tensorObj B C) D).hom.mask i))
      ((tensorHom (identity A) (assocIso B C D).hom).mask i) =
    Bool.xor
      ((assocIso (tensorObj A B) C D).hom.mask i)
      ((assocIso A B (tensorObj C D)).hom.mask i) := by
  simp only [tensorHom, assocIso, signIso, identity, tensorObj, concatMask, assocMask]
  by_cases h1 : i < A.length
  · have h2 : i < A.length + B.length := by omega
    have h3 : i < A.length + B.length + C.length := by omega
    have h4 : i < A.length + B.length + C.length + D.length := by omega
    have h5 : i < A.length + (B.length + C.length) := by omega
    have h6 : i < A.length + (B.length + C.length) + D.length := by omega
    have h7 : i < A.length + B.length + (C.length + D.length) := by omega
    simp [h1, h2, h3, h4, h5, h6, h7]
  · by_cases h2 : i < A.length + B.length
    · have h3 : i < A.length + B.length + C.length := by omega
      have h4 : i < A.length + B.length + C.length + D.length := by omega
      have h5 : i < A.length + (B.length + C.length) := by omega
      have h6 : i < A.length + (B.length + C.length) + D.length := by omega
      have h7 : i < A.length + B.length + (C.length + D.length) := by omega
      have h8 : i - A.length < B.length := by omega
      have h9 : ¬ (A.length + (B.length + C.length) ≤ i) := by omega
      simp [h1, h2, h3, h4, h6, h7, h8, h9]
    · by_cases h3 : i < A.length + B.length + C.length
      · have h4 : i < A.length + B.length + C.length + D.length := by omega
        have h5 : i < A.length + (B.length + C.length) := by omega
        have h6 : i < A.length + (B.length + C.length) + D.length := by omega
        have h7 : i < A.length + B.length + (C.length + D.length) := by omega
        have h8 : ¬ (i - A.length < B.length) := by omega
        have h9 : ¬ (B.length + C.length ≤ i - A.length) := by omega
        have h10 : A.length + B.length ≤ i := by omega
        have h11 : ¬ (A.length + (B.length + C.length) ≤ i) := by omega
        simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
      · by_cases h4 : i < A.length + B.length + C.length + D.length
        · have h5 : ¬ (i < A.length + (B.length + C.length)) := by omega
          have h6 : i < A.length + (B.length + C.length) + D.length := by omega
          have h7 : i < A.length + B.length + (C.length + D.length) := by omega
          have h8 : ¬ (i - A.length < B.length) := by omega
          have h9 : B.length + C.length ≤ i - A.length := by omega
          have h10 : i - A.length < B.length + C.length + D.length := by omega
          have h11 : A.length + B.length ≤ i := by omega
          have h12 : A.length + (B.length + C.length) ≤ i := by omega
          have h13 : A.length + B.length + C.length ≤ i := by omega
          simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
        · have h5 : ¬ (i < A.length + (B.length + C.length)) := by omega
          have h6 : ¬ (i < A.length + (B.length + C.length) + D.length) := by omega
          have h7 : ¬ (i < A.length + B.length + (C.length + D.length)) := by omega
          have h8 : ¬ (i - A.length < B.length) := by omega
          have h9 : ¬ (i - A.length < B.length + C.length + D.length) := by omega
          simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]

private def edgeSign : Fin 5 → Signs
  | ⟨0, _⟩ => (true, false, true, false)
  | ⟨1, _⟩ => (true, false, false, true)
  | ⟨2, _⟩ => (false, true, false, true)
  | ⟨3, _⟩ => (true, true, false, true)
  | ⟨4, _⟩ => (true, false, true, true)

private def wordSign : List (Fin 5) → Signs
  | [] => (false, false, false, false)
  | e :: es => xorSigns (edgeSign e) (wordSign es)

private lemma edgeMask_eq_blockMask (A B C D : Obj) (e : Fin 5) (i : ℕ) :
    edgeMask A B C D e i = blockMask A B C D (edgeSign e) i := by
  match e with
  | ⟨0, _⟩ =>
    change concatMask (A.length + B.length + C.length)
      (assocMask A.length B.length C.length) (fun _ => false) i =
      blockMask A B C D (true, false, true, false) i
    unfold concatMask assocMask blockMask
    split_ifs <;>
      first | rfl | (apply decide_eq_true; omega) | (apply decide_eq_false; omega) | omega
  | ⟨1, _⟩ =>
    change assocMask A.length (B.length + C.length) D.length i =
      blockMask A B C D (true, false, false, true) i
    unfold assocMask blockMask
    split_ifs <;>
      first | rfl | (apply decide_eq_true; omega) | (apply decide_eq_false; omega) | omega
  | ⟨2, _⟩ =>
    change concatMask A.length (fun _ => false)
      (assocMask B.length C.length D.length) i =
      blockMask A B C D (false, true, false, true) i
    unfold concatMask assocMask blockMask
    split_ifs <;>
      first | rfl | (apply decide_eq_true; omega) | (apply decide_eq_false; omega) | omega
  | ⟨3, _⟩ =>
    change assocMask (A.length + B.length) C.length D.length i =
      blockMask A B C D (true, true, false, true) i
    unfold assocMask blockMask
    split_ifs <;>
      first | rfl | (apply decide_eq_true; omega) | (apply decide_eq_false; omega) | omega
  | ⟨4, _⟩ =>
    change assocMask A.length B.length (C.length + D.length) i =
      blockMask A B C D (true, false, true, true) i
    unfold assocMask blockMask
    split_ifs <;>
      first | rfl | (apply decide_eq_true; omega) | (apply decide_eq_false; omega) | omega

private lemma wordMask_eq_blockMask (A B C D : Obj) (w : List (Fin 5)) (i : ℕ) :
    wordMask A B C D w i = blockMask A B C D (wordSign w) i := by
  induction w with
  | nil =>
    simp [wordMask, wordSign, blockMask]
  | cons e es ih =>
    simp only [wordMask, wordSign, ih, edgeMask_eq_blockMask]
    unfold blockMask xorSigns
    split_ifs <;> rfl

private def genWord (s : Signs) : List (Fin 5) :=
  (if s.1 then [1, 2, 1, 3] else []) ++
  (if s.2.1 then [1, 3] else []) ++
  (if s.2.2.1 then [0, 1, 2, 1, 3] else []) ++
  (if s.2.2.2 then [2, 1, 3] else [])

private lemma wordSign_genWord (s : Signs) : wordSign (genWord s) = s := by
  rcases s with ⟨b1, b2, b3, b4⟩
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_242174.main := by
  have hgen : generated = Set.range signFamily := by
    ext F
    simp only [generated, Set.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨wordSign w, ?_⟩
      funext A B C D
      simp only [signFamily]
      congr 1
      funext i
      exact (wordMask_eq_blockMask A B C D w i).symm
    · rintro ⟨s, rfl⟩
      refine ⟨genWord s, ?_⟩
      funext A B C D
      simp only [signFamily]
      congr 1
      funext i
      rw [wordMask_eq_blockMask, wordSign_genWord]
  have hinj_pos : ∀ A B C D : Obj, 0 < A.length → 0 < B.length → 0 < C.length → 0 < D.length →
      Function.Injective (fun s => signFamily s A B C D) := by
    intro A B C D hA hB hC hD s t hst
    have hval : ∀ i : Fin (Flat A B C D).length,
        blockMask A B C D s i.val = blockMask A B C D t i.val := by
      intro i
      have h1 := congrFun (congrArg (fun p : Equiv.Perm (Tuple (Flat A B C D)) =>
        p (fun _ => (1 : ℤ))) hst) i
      change act (blockMask A B C D s) (fun _ => (1 : ℤ)) i =
        act (blockMask A B C D t) (fun _ => (1 : ℤ)) i at h1
      simp only [act] at h1
      cases hs : blockMask A B C D s i.val <;> cases ht : blockMask A B C D t i.val <;>
        simp_all
    have h1 := hval ⟨0, by dsimp [Flat, tensorObj]; omega⟩
    have h2 := hval ⟨A.length, by dsimp [Flat, tensorObj]; omega⟩
    have h3 := hval ⟨A.length + B.length, by dsimp [Flat, tensorObj]; omega⟩
    have h4 := hval ⟨A.length + B.length + C.length, by dsimp [Flat, tensorObj]; omega⟩
    simp only [blockMask, hA, ↓reduceIte, lt_irrefl, lt_add_iff_pos_right, hB,
      show ¬ (A.length + B.length < A.length) by omega,
      show ¬ (A.length + B.length < A.length + B.length) by omega,
      show A.length + B.length < A.length + B.length + C.length by omega,
      show ¬ (A.length + B.length + C.length < A.length) by omega,
      show ¬ (A.length + B.length + C.length < A.length + B.length) by omega,
      show ¬ (A.length + B.length + C.length < A.length + B.length + C.length) by omega,
      show A.length + B.length + C.length < A.length + B.length + C.length + D.length by omega] at h1 h2 h3 h4
    rcases s with ⟨s1, s2, s3, s4⟩
    rcases t with ⟨t1, t2, t3, t4⟩
    simp only [Prod.mk.injEq]
    exact ⟨h1, h2, h3, h4⟩
  have hmon : ∃ M : MonoidalCategory Obj, M.toMonoidalCategoryStruct = signTensor := by
    refine ⟨{
      toMonoidalCategoryStruct := signTensor
      tensorHom_def := fun f g => SignHom.ext_mask (funext fun i => by
        change concatMask _ f.mask g.mask i =
          Bool.xor (concatMask _ f.mask (fun _ => false) i) (concatMask _ (fun _ => false) g.mask i)
        rw [← f.sameLength]; unfold concatMask; split_ifs <;> simp)
      id_tensorHom_id := fun X Y => SignHom.ext_mask (funext fun i => by
        change concatMask X.length (fun _ => false) (fun _ => false) i = false
        unfold concatMask; split_ifs <;> rfl)
      tensorHom_comp_tensorHom := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ => SignHom.ext_mask (funext fun i => by
        change Bool.xor (concatMask X₁.length f₁.mask f₂.mask i) (concatMask Y₁.length g₁.mask g₂.mask i) =
          concatMask X₁.length (fun j => Bool.xor (f₁.mask j) (g₁.mask j))
            (fun j => Bool.xor (f₂.mask j) (g₂.mask j)) i
        rw [← f₁.sameLength]; unfold concatMask; split_ifs <;> rfl)
      whiskerLeft_id := fun X Y => SignHom.ext_mask (funext fun i => by
        change concatMask X.length (fun _ => false) (fun _ => false) i = false
        unfold concatMask; split_ifs <;> rfl)
      id_whiskerRight := fun X Y => SignHom.ext_mask (funext fun i => by
        change concatMask X.length (fun _ => false) (fun _ => false) i = false
        unfold concatMask; split_ifs <;> rfl)
      associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => SignHom.ext_mask (funext fun i => by
        change Bool.xor (concatMask (X₁.length + X₂.length) (concatMask X₁.length f₁.mask f₂.mask) f₃.mask i)
            (assocMask Y₁.length Y₂.length Y₃.length i) =
          Bool.xor (assocMask X₁.length X₂.length X₃.length i)
            (concatMask X₁.length f₁.mask (concatMask X₂.length f₂.mask f₃.mask) i)
        rw [← f₁.sameLength, ← f₂.sameLength, ← f₃.sameLength]
        have hmask : concatMask (X₁.length + X₂.length) (concatMask X₁.length f₁.mask f₂.mask) f₃.mask i =
            concatMask X₁.length f₁.mask (concatMask X₂.length f₂.mask f₃.mask) i := by
          unfold concatMask
          by_cases h1 : i < X₁.length
          · have h2 : i < X₁.length + X₂.length := by omega
            simp [h1, h2]
          · by_cases h2 : i < X₁.length + X₂.length
            · have h3 : i - X₁.length < X₂.length := by omega
              simp [h1, h2, h3]
            · have h3 : ¬ (i - X₁.length < X₂.length) := by omega
              have h4 : i - X₁.length - X₂.length = i - (X₁.length + X₂.length) := by omega
              simp [h1, h2, h3, h4]
        rw [hmask, Bool.xor_comm])
      leftUnitor_naturality := fun {X Y} f => SignHom.ext_mask (funext fun i => by
        change Bool.xor (concatMask 0 (fun _ => false) f.mask i) (decide (i < Y.length)) =
          Bool.xor (decide (i < X.length)) (f.mask i)
        rw [← f.sameLength]; simp [concatMask, Bool.xor_comm])
      rightUnitor_naturality := fun {X Y} f => SignHom.ext_mask (funext fun i => by
        change Bool.xor (concatMask X.length f.mask (fun _ => false) i) (decide (i < Y.length)) =
          Bool.xor (decide (i < X.length)) (f.mask i)
        rw [← f.sameLength]; unfold concatMask
        by_cases h : i < X.length
        · simp [h, Bool.xor_comm]
        · simp [h, f.outside i (by omega)])
      pentagon := fun A B C D => SignHom.ext_mask (funext fun i => by
        change Bool.xor ((tensorHom (assocIso A B C).hom (identity D)).mask i)
            (Bool.xor ((assocIso A (tensorObj B C) D).hom.mask i)
              ((tensorHom (identity A) (assocIso B C D).hom).mask i)) =
          Bool.xor ((assocIso (tensorObj A B) C D).hom.mask i)
            ((assocIso A B (tensorObj C D)).hom.mask i)
        rw [← Bool.xor_assoc]
        exact pentagon_mask A B C D i)
      triangle := fun X Y => SignHom.ext_mask (funext fun i => by
        change Bool.xor (assocMask X.length 0 Y.length i)
            (concatMask X.length (fun _ => false) (fun j => decide (j < Y.length)) i) =
          concatMask X.length (fun j => decide (j < X.length)) (fun _ => false) i
        unfold assocMask concatMask
        by_cases h1 : i < X.length
        · simp [h1]
        · by_cases h2 : i < X.length + Y.length
          · have h3 : i - X.length < Y.length := by omega
            have h4 : X.length ≤ i := by omega
            simp [h1, h2, h3, h4]
          · have h3 : ¬ (i - X.length < Y.length) := by omega
            simp [h1, h2, h3]) }, rfl⟩
  refine ⟨hmon, ?_, ?_, ?_, ?_, hgen, ?_, hinj_pos, ?_⟩
  · intro X Y Z
    cases X; cases Y; cases Z
    simp [tensorObj, Nat.add_assoc]
  · intro X Y Z X' Y' Z' f g h
    funext i
    simp only [tensorHom, tensorObj, concatMask]
    by_cases h1 : i < X.length
    · have h2 : i < X.length + Y.length := by omega
      simp [h1, h2]
    · by_cases h2 : i < X.length + Y.length
      · have h3 : i - X.length < Y.length := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ (i - X.length < Y.length) := by omega
        have h4 : i - X.length - Y.length = i - (X.length + Y.length) := by omega
        simp [h1, h2, h3, h4]
  · intro X Y f g x y
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [act, tensorHom, concatMask, Fin.append_left, j.isLt]
    · simp [act, tensorHom, concatMask, Fin.append_right,
        show ¬ (X.length + j.val < X.length) by omega]
  · intro A B C D
    exact SignHom.ext_mask (funext fun i => by
      change Bool.xor ((tensorHom (assocIso A B C).hom (identity D)).mask i)
          (Bool.xor ((assocIso A (tensorObj B C) D).hom.mask i)
            ((tensorHom (identity A) (assocIso B C D).hom).mask i)) =
        Bool.xor ((assocIso (tensorObj A B) C D).hom.mask i)
          ((assocIso A B (tensorObj C D)).hom.mask i)
      rw [← Bool.xor_assoc]
      exact pentagon_mask A B C D i)
  · intro A B C D s t
    ext x i
    change act (blockMask A B C D (xorSigns s t)) x i =
      act (blockMask A B C D s) (act (blockMask A B C D t) x) i
    have hbm : blockMask A B C D (xorSigns s t) i.val =
        Bool.xor (blockMask A B C D s i.val) (blockMask A B C D t i.val) := by
      unfold blockMask xorSigns; split_ifs <;> rfl
    simp only [act, hbm]
    cases blockMask A B C D s i.val <;> cases blockMask A B C D t i.val <;> simp
  · rw [hgen]
    have hinj : Function.Injective signFamily := by
      intro s t hst
      exact hinj_pos ⟨1⟩ ⟨1⟩ ⟨1⟩ ⟨1⟩ (by decide) (by decide) (by decide) (by decide)
        (congrFun (congrFun (congrFun (congrFun hst ⟨1⟩) ⟨1⟩) ⟨1⟩) ⟨1⟩)
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
    decide
