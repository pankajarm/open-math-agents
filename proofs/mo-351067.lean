import OMAStatements.S_mo_351067

namespace OMA.S_mo_351067

private lemma part1 :
    ∀ (ms : List RMove) (d1 d2 : DiagState),
      RSeq ms d1 d2 →
      Int.natAbs (d2.writhe - d1.writhe) ≤ countR1 ms ∧
      Int.natAbs ((d2.crossings : Int) - d1.crossings) ≤ countR1 ms + 2 * countR2 ms ∧
      (countR1 ms = 0 →
        d1.writhe = d2.writhe ∧
        Int.natAbs ((d2.crossings : Int) - d1.crossings) ≤ 2 * countR2 ms) := by
  intro ms d1 d2 hseq
  induction hseq with
  | nil d =>
    simp [DiagState.writhe, DiagState.crossings, countR1, countR2]
  | @cons m ms d1 d2 d3 hstep _ ih =>
    rcases ih with ⟨ihw, ihc, _⟩
    have hstep_bounds :
        Int.natAbs (d2.writhe - d1.writhe) ≤ countR1 (m :: ms) - countR1 ms ∧
        Int.natAbs ((d2.crossings : Int) - d1.crossings) ≤
          (countR1 (m :: ms) - countR1 ms) + 2 * (countR2 (m :: ms) - countR2 ms) ∧
        countR1 ms ≤ countR1 (m :: ms) ∧
        countR2 ms ≤ countR2 (m :: ms) := by
      cases hstep <;>
        simp [DiagState.writhe, DiagState.crossings, countR1, countR2] <;> omega
    rcases hstep_bounds with ⟨hsw, hsc, hr1, hr2⟩
    have hw : Int.natAbs (d3.writhe - d1.writhe) ≤ countR1 (m :: ms) := by
      have : d3.writhe - d1.writhe = (d3.writhe - d2.writhe) + (d2.writhe - d1.writhe) := by omega
      rw [this]
      have htri := Int.natAbs_add_le (d3.writhe - d2.writhe) (d2.writhe - d1.writhe)
      omega
    have hc : Int.natAbs ((d3.crossings : Int) - d1.crossings) ≤
        countR1 (m :: ms) + 2 * countR2 (m :: ms) := by
      have : (d3.crossings : Int) - d1.crossings =
          ((d3.crossings : Int) - d2.crossings) + ((d2.crossings : Int) - d1.crossings) := by omega
      rw [this]
      have htri := Int.natAbs_add_le ((d3.crossings : Int) - d2.crossings) ((d2.crossings : Int) - d1.crossings)
      omega
    refine ⟨hw, hc, ?_⟩
    intro hr1_zero
    rw [hr1_zero] at hw hc
    refine ⟨?_, by omega⟩
    have h0 : Int.natAbs (d3.writhe - d1.writhe) = 0 := by omega
    have hsub : d3.writhe - d1.writhe = 0 := Int.natAbs_eq_zero.mp h0
    omega

private lemma part2 :
    ∀ (ms : List LinkMove) (L1 L2 : LinkState),
      LinkSeq ms L1 L2 →
      L1.twiceLk = L2.twiceLk ∧
      L1.mixed % 2 = L2.mixed % 2 ∧
      Int.natAbs ((L2.mixed : Int) - L1.mixed) ≤ 2 * countLinkR2 ms := by
  intro ms L1 L2 hseq
  induction hseq with
  | nil L =>
    simp [LinkState.twiceLk, LinkState.mixed, countLinkR2]
  | @cons m ms L1 L2 L3 hstep _ ih =>
    rcases ih with ⟨ihlk, ihp, ihm⟩
    have hstep_b :
        L1.twiceLk = L2.twiceLk ∧
        L1.mixed % 2 = L2.mixed % 2 ∧
        Int.natAbs ((L2.mixed : Int) - L1.mixed) ≤ 2 * (countLinkR2 (m :: ms) - countLinkR2 ms) ∧
        countLinkR2 ms ≤ countLinkR2 (m :: ms) := by
      cases hstep <;>
        simp [LinkState.twiceLk, LinkState.mixed, countLinkR2] <;> omega
    rcases hstep_b with ⟨hslk, hsp, hsm, hcnt⟩
    refine ⟨hslk.trans ihlk, hsp.trans ihp, ?_⟩
    have : (L3.mixed : Int) - L1.mixed =
        ((L3.mixed : Int) - L2.mixed) + ((L2.mixed : Int) - L1.mixed) := by omega
    rw [this]
    have htri := Int.natAbs_add_le ((L3.mixed : Int) - L2.mixed) ((L2.mixed : Int) - L1.mixed)
    omega

private def IsReduced : BraidWord → Prop
  | [] => True
  | [_] => True
  | (i, b) :: (j, c) :: rest => ¬ (i = j ∧ b = !c) ∧ IsReduced ((j, c) :: rest)

private lemma freeRed_isReduced (w : BraidWord) : IsReduced (freeRed w) := by
  induction w with
  | nil => trivial
  | cons l w ih =>
    rcases l with ⟨i, b⟩
    simp only [freeRed]
    cases h : freeRed w with
    | nil => trivial
    | cons l2 rest =>
      rcases l2 with ⟨j, c⟩
      rw [h] at ih
      by_cases hcan : i = j ∧ b = !c
      · simp only [hcan, and_self, ite_true]
        cases rest with
        | nil => trivial
        | cons l3 rest' => exact ih.2
      · simp only [hcan, ite_false]
        exact ⟨hcan, ih⟩

private lemma freeRed_del (u v : BraidWord) (i : Nat) (b : Bool) :
    freeRed (u ++ (i, b) :: (i, !b) :: v) = freeRed (u ++ v) := by
  induction u with
  | nil =>
    simp only [List.nil_append]
    have hred : IsReduced (freeRed v) := freeRed_isReduced v
    simp only [freeRed]
    cases h : freeRed v with
    | nil =>
      simp
    | cons l rest =>
      rcases l with ⟨j, c⟩
      rw [h] at hred
      by_cases h1 : i = j ∧ b = c
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [Bool.not_inj_iff, and_self, ite_true]
        cases rest with
        | nil => rfl
        | cons l2 rest' =>
          rcases l2 with ⟨j2, c2⟩
          have hne := hred.1
          simp [hne]
      · simp only [Bool.not_inj_iff, h1, ite_false]
        simp
  | cons l u ih =>
    rcases l with ⟨a, ba⟩
    simp only [List.cons_append, freeRed, ih]

private lemma r2Step_symm {w1 w2 : BraidWord} (h : R2Step w1 w2) : R2Step w2 w1 := by
  cases h with
  | add u v i b => exact R2Step.del u v i b
  | del u v i b => exact R2Step.add u v i b

private lemma r2Step_cons (l : BraidLetter) {w1 w2 : BraidWord} (h : R2Step w1 w2) :
    R2Step (l :: w1) (l :: w2) := by
  cases h with
  | add u v i b => exact R2Step.add (l :: u) v i b
  | del u v i b => exact R2Step.del (l :: u) v i b

private lemma r2Path_cons (l : BraidLetter) {k : Nat} {w1 w2 : BraidWord} (h : R2Path k w1 w2) :
    R2Path k (l :: w1) (l :: w2) := by
  induction h with
  | nil w => exact R2Path.nil (l :: w)
  | cons hstep _ ih => exact R2Path.cons (r2Step_cons l hstep) ih

private lemma r2Path_trans {k1 k2 : Nat} {w1 w2 w3 : BraidWord}
    (h1 : R2Path k1 w1 w2) (h2 : R2Path k2 w2 w3) : R2Path (k1 + k2) w1 w3 := by
  induction h1 with
  | nil w =>
    simpa using h2
  | @cons k w1 w2 w3 hstep _ ih =>
    have h := R2Path.cons hstep (ih h2)
    have heq : k + k2 + 1 = k + 1 + k2 := by omega
    rw [heq] at h
    exact h

private lemma r2Path_symm {k : Nat} {w1 w2 : BraidWord} (h : R2Path k w1 w2) : R2Path k w2 w1 := by
  induction h with
  | nil w => exact R2Path.nil w
  | @cons k w1 w2 w3 hstep _ ih =>
    exact r2Path_trans ih (R2Path.cons (r2Step_symm hstep) (R2Path.nil w1))

private lemma r2Path_to_freeRed (w : BraidWord) :
    ∃ k : Nat, R2Path k w (freeRed w) ∧ 2 * k + (freeRed w).length = w.length := by
  induction w with
  | nil =>
    exact ⟨0, R2Path.nil [], rfl⟩
  | cons l w ih =>
    rcases l with ⟨i, b⟩
    rcases ih with ⟨k, hpath, hlen⟩
    have hpath' : R2Path k ((i, b) :: w) ((i, b) :: freeRed w) := r2Path_cons (i, b) hpath
    simp only [freeRed]
    cases h : freeRed w with
    | nil =>
      rw [h] at hpath' hlen
      exact ⟨k, hpath', by simp at hlen ⊢; omega⟩
    | cons l2 rest =>
      rcases l2 with ⟨j, c⟩
      rw [h] at hpath' hlen
      by_cases hcan : i = j ∧ b = !c
      · rcases hcan with ⟨rfl, rfl⟩
        simp only [and_self, ite_true]
        have hstep : R2Step ((i, !c) :: (i, c) :: rest) rest := by
          have := R2Step.del [] rest i (!c)
          simpa using this
        refine ⟨k + 1, r2Path_trans hpath' (R2Path.cons hstep (R2Path.nil rest)), ?_⟩
        simp at hlen ⊢
        omega
      · simp only [hcan, ite_false]
        refine ⟨k, hpath', ?_⟩
        simp at hlen ⊢
        omega

private lemma part3 :
    ∀ (w1 w2 : BraidWord),
      (freeRed w1 = freeRed w2 →
        ∃ k : Nat, R2Path k w1 w2 ∧
          2 * k + 2 * (freeRed w1).length = w1.length + w2.length) ∧
      (∀ k : Nat, R2Path k w1 w2 →
        freeRed w1 = freeRed w2 ∧
        Int.natAbs ((w2.length : Int) - w1.length) ≤ 2 * k) := by
  intro w1 w2
  constructor
  · intro heq
    rcases r2Path_to_freeRed w1 with ⟨k1, hp1, hl1⟩
    rcases r2Path_to_freeRed w2 with ⟨k2, hp2, hl2⟩
    rw [heq] at hp1
    refine ⟨k1 + k2, r2Path_trans hp1 (r2Path_symm hp2), ?_⟩
    rw [heq] at hl1 ⊢
    omega
  · intro k hpath
    induction hpath with
    | nil w =>
      simp
    | @cons k w1 w2 w3 hstep _ ih =>
      rcases ih with ⟨ihred, ihlen⟩
      have hs : freeRed w1 = freeRed w2 ∧ Int.natAbs ((w2.length : Int) - w1.length) ≤ 2 := by
        cases hstep with
        | add u v i b =>
          refine ⟨(freeRed_del u v i b).symm, ?_⟩
          simp [List.length_append]; omega
        | del u v i b =>
          refine ⟨freeRed_del u v i b, ?_⟩
          simp [List.length_append]; omega
      refine ⟨hs.1.trans ihred, ?_⟩
      have : (w3.length : Int) - w1.length =
          ((w3.length : Int) - w2.length) + ((w2.length : Int) - w1.length) := by omega
      rw [this]
      have htri := Int.natAbs_add_le ((w3.length : Int) - w2.length) ((w2.length : Int) - w1.length)
      omega

private lemma braidWrithe_append (u v : BraidWord) :
    braidWrithe (u ++ v) = braidWrithe u + braidWrithe v := by
  induction u with
  | nil => simp [braidWrithe]
  | cons l u ih =>
    rcases l with ⟨i, b⟩
    cases b <;> simp [braidWrithe, ih] <;> omega

private lemma part4 :
    ∀ (w1 w2 : BraidWord),
      R3Path w1 w2 →
      w1.length = w2.length ∧
      braidWrithe w1 = braidWrithe w2 ∧
      (IsPositive w1 ↔ IsPositive w2) := by
  intro w1 w2 hpath
  induction hpath with
  | nil w =>
    exact ⟨rfl, rfl, Iff.rfl⟩
  | @cons w1 w2 w3 hstep _ ih =>
    have hs : w1.length = w2.length ∧
        braidWrithe w1 = braidWrithe w2 ∧
        (IsPositive w1 ↔ IsPositive w2) := by
      cases hstep with
      | braid u v i b =>
        refine ⟨by simp [List.length_append], ?_, ?_⟩
        · cases b <;> simp [braidWrithe_append, braidWrithe]
        · constructor
          · intro h l hl
            simp only [List.mem_append, List.mem_cons] at hl
            rcases hl with hu | rfl | rfl | rfl | hv
            · exact h l (by simp [hu])
            · exact h (i, b) (by simp)
            · exact h (i, b) (by simp)
            · exact h (i, b) (by simp)
            · exact h l (by simp [hv])
          · intro h l hl
            simp only [List.mem_append, List.mem_cons] at hl
            rcases hl with hu | rfl | rfl | rfl | hv
            · exact h l (by simp [hu])
            · exact h (i + 1, b) (by simp)
            · exact h (i + 1, b) (by simp)
            · exact h (i + 1, b) (by simp)
            · exact h l (by simp [hv])
      | comm u v i j bi bj _ =>
        refine ⟨by simp [List.length_append], ?_, ?_⟩
        · cases bi <;> cases bj <;> simp [braidWrithe_append, braidWrithe]
        · constructor
          · intro h l hl
            simp only [List.mem_append, List.mem_cons] at hl
            rcases hl with hu | rfl | rfl | hv
            · exact h l (by simp [hu])
            · exact h (j, bj) (by simp)
            · exact h (i, bi) (by simp)
            · exact h l (by simp [hv])
          · intro h l hl
            simp only [List.mem_append, List.mem_cons] at hl
            rcases hl with hu | rfl | rfl | hv
            · exact h l (by simp [hu])
            · exact h (i, bi) (by simp)
            · exact h (j, bj) (by simp)
            · exact h l (by simp [hv])
    exact ⟨hs.1.trans ih.1, hs.2.1.trans ih.2.1, hs.2.2.trans ih.2.2⟩

end OMA.S_mo_351067

theorem OMA.solution : type_of% @OMA.S_mo_351067.main :=
  ⟨OMA.S_mo_351067.part1,
   OMA.S_mo_351067.part2,
   OMA.S_mo_351067.part3,
   OMA.S_mo_351067.part4⟩
