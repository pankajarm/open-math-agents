import OMAStatements.S_mo_95088

namespace OMA.S_mo_95088_Proof

open OMA.S_mo_95088

private lemma strictlySorted_cons_iff (a : Nat) (t : List Nat) :
    StrictlySorted (a :: t) ↔ (∀ x ∈ t, a < x) ∧ StrictlySorted t := by
  induction t generalizing a with
  | nil => simp [StrictlySorted]
  | cons b t' ih =>
    simp only [StrictlySorted, List.mem_cons]
    constructor
    · rintro ⟨hab, hbt⟩
      have ⟨hbt_lt, _⟩ := (ih b).1 hbt
      refine ⟨fun x hx => ?_, hbt⟩
      rcases hx with rfl | hx'
      · exact hab
      · exact Nat.lt_trans hab (hbt_lt x hx')
    · rintro ⟨hlt, hbt⟩
      exact ⟨hlt b (Or.inl rfl), hbt⟩

private lemma extMulBasis_mem :
    ∀ (I J : List Nat) (s : Int) (K : List Nat),
      extMulBasis I J = some (s, K) →
      ∀ x, x ∈ K ↔ x ∈ I ∨ x ∈ J
  | [], J, s, K, h, x => by
    simp only [extMulBasis, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    simp
  | a :: I', [], s, K, h, x => by
    simp only [extMulBasis, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    simp
  | a :: I', b :: J', s, K, h, x => by
    simp only [extMulBasis] at h
    split at h
    · cases hrec : extMulBasis I' (b :: J') with
      | none => rw [hrec] at h; cases h
      | some p =>
        rcases p with ⟨s', K'⟩
        rw [hrec] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        have ih := extMulBasis_mem I' (b :: J') s' K' hrec x
        simp only [List.mem_cons] at ih ⊢
        tauto
    · split at h
      · cases hrec : extMulBasis (a :: I') J' with
        | none => rw [hrec] at h; cases h
        | some p =>
          rcases p with ⟨s', K'⟩
          rw [hrec] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have ih := extMulBasis_mem (a :: I') J' s' K' hrec x
          simp only [List.mem_cons] at ih ⊢
          tauto
      · cases h

private lemma extMulBasis_props :
    ∀ (I J : List Nat), StrictlySorted I → StrictlySorted J →
      ∀ s K, extMulBasis I J = some (s, K) →
        StrictlySorted K ∧
        K.length = I.length + J.length ∧
        totalDeg K = totalDeg I + totalDeg J ∧
        (s = 1 ∨ s = -1)
  | [], J, _, hJ, s, K, h => by
    simp only [extMulBasis, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hJ, by simp, by simp [totalDeg], Or.inl rfl⟩
  | a :: I', [], hI, _, s, K, h => by
    simp only [extMulBasis, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hI, by simp, by simp [totalDeg], Or.inl rfl⟩
  | a :: I', b :: J', hI, hJ, s, K, h => by
    have ⟨haI, hI'⟩ := (strictlySorted_cons_iff a I').1 hI
    have ⟨hbJ, hJ'⟩ := (strictlySorted_cons_iff b J').1 hJ
    simp only [extMulBasis] at h
    split at h
    · rename_i hab
      cases hrec : extMulBasis I' (b :: J') with
      | none => rw [hrec] at h; cases h
      | some p =>
        rcases p with ⟨s', K'⟩
        rw [hrec] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases extMulBasis_props I' (b :: J') hI' hJ s' K' hrec with ⟨hK', hlen, hdeg, hs⟩
        refine ⟨(strictlySorted_cons_iff a K').2 ⟨fun x hx => ?_, hK'⟩, ?_, ?_, hs⟩
        · rcases (extMulBasis_mem I' (b :: J') s' K' hrec x).1 hx with hxI | hxJ
          · exact haI x hxI
          · rcases List.mem_cons.1 hxJ with rfl | hxJ'
            · exact hab
            · exact Nat.lt_trans hab (hbJ x hxJ')
        · simp only [List.length_cons, hlen]; omega
        · simp only [totalDeg, hdeg]; omega
    · split at h
      · rename_i _ hba
        cases hrec : extMulBasis (a :: I') J' with
        | none => rw [hrec] at h; cases h
        | some p =>
          rcases p with ⟨s', K'⟩
          rw [hrec] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases extMulBasis_props (a :: I') J' hI hJ' s' K' hrec with ⟨hK', hlen, hdeg, hs⟩
          refine ⟨(strictlySorted_cons_iff b K').2 ⟨fun x hx => ?_, hK'⟩, ?_, ?_, ?_⟩
          · rcases (extMulBasis_mem (a :: I') J' s' K' hrec x).1 hx with hxI | hxJ
            · rcases List.mem_cons.1 hxI with rfl | hxI'
              · exact hba
              · exact Nat.lt_trans hba (haI x hxI')
            · exact hbJ x hxJ
          · simp only [List.length_cons, hlen]; omega
          · simp only [totalDeg, hdeg]; omega
          · split
            · exact hs
            · rcases hs with rfl | rfl
              · exact Or.inr rfl
              · exact Or.inl rfl
      · cases h

private lemma extMulBasis_none_iff :
    ∀ (I J : List Nat), StrictlySorted I → StrictlySorted J →
      (extMulBasis I J = none ↔ ∃ x, x ∈ I ∧ x ∈ J)
  | [], J, _, _ => by simp [extMulBasis]
  | a :: I', [], _, _ => by simp [extMulBasis]
  | a :: I', b :: J', hI, hJ => by
    have ⟨haI, hI'⟩ := (strictlySorted_cons_iff a I').1 hI
    have ⟨hbJ, hJ'⟩ := (strictlySorted_cons_iff b J').1 hJ
    simp only [extMulBasis]
    split
    · rename_i hab
      have ih := extMulBasis_none_iff I' (b :: J') hI' hJ
      cases hrec : extMulBasis I' (b :: J') with
      | none =>
        have ⟨x, hx1, hx2⟩ := ih.1 hrec
        simp only [true_iff]
        exact ⟨x, List.mem_cons_of_mem a hx1, hx2⟩
      | some p =>
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro x hxI hxJ
        rcases List.mem_cons.1 hxI with rfl | hxI'
        · rcases List.mem_cons.1 hxJ with rfl | hxJ'
          · omega
          · have := hbJ x hxJ'; omega
        · have : ∃ y, y ∈ I' ∧ y ∈ b :: J' := ⟨x, hxI', hxJ⟩
          have := ih.2 this
          rw [hrec] at this; cases this
    · split
      · rename_i _ hba
        have ih := extMulBasis_none_iff (a :: I') J' hI hJ'
        cases hrec : extMulBasis (a :: I') J' with
        | none =>
          have ⟨x, hx1, hx2⟩ := ih.1 hrec
          simp only [true_iff]
          exact ⟨x, hx1, List.mem_cons_of_mem b hx2⟩
        | some p =>
          simp only [reduceCtorEq, false_iff, not_exists, not_and]
          intro x hxI hxJ
          rcases List.mem_cons.1 hxJ with rfl | hxJ'
          · rcases List.mem_cons.1 hxI with rfl | hxI'
            · omega
            · have := haI x hxI'; omega
          · have : ∃ y, y ∈ a :: I' ∧ y ∈ J' := ⟨x, hxI, hxJ'⟩
            have := ih.2 this
            rw [hrec] at this; cases this
      · rename_i h1 h2
        have hab : a = b := by omega
        subst hab
        simp only [true_iff]
        exact ⟨a, List.mem_cons_self, List.mem_cons_self⟩

private lemma extMulBasis_comm_len :
    ∀ (I J : List Nat) (s : Int) (K : List Nat),
      extMulBasis I J = some (s, K) →
      extMulBasis J I = some (if (I.length * J.length) % 2 = 0 then s else -s, K)
  | [], J, s, K, h => by
    simp only [extMulBasis, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    cases J <;> simp [extMulBasis]
  | a :: I', [], s, K, h => by
    simp only [extMulBasis, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [extMulBasis]
  | a :: I', b :: J', s, K, h => by
    simp only [extMulBasis] at h ⊢
    split at h
    · rename_i hab
      have hba : ¬ b < a := by omega
      rw [if_neg hba, if_pos hab]
      cases hrec : extMulBasis I' (b :: J') with
      | none => rw [hrec] at h; cases h
      | some p =>
        rcases p with ⟨s', K'⟩
        rw [hrec] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [extMulBasis_comm_len I' (b :: J') s' K' hrec]
        simp only [Option.some.injEq, Prod.mk.injEq, and_true, List.length_cons]
        have hmul : (I'.length + 1) * (J'.length + 1) = I'.length * (J'.length + 1) + (J'.length + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        simp only [hmul]
        by_cases h1 : (J'.length + 1) % 2 = 0 <;> by_cases h2 : (I'.length * (J'.length + 1)) % 2 = 0
        · simp [h1, h2, show (I'.length * (J'.length + 1) + (J'.length + 1)) % 2 = 0 by omega]
        · simp [h1, h2, show ¬(I'.length * (J'.length + 1) + (J'.length + 1)) % 2 = 0 by omega]
        · simp [h1, h2, show ¬(I'.length * (J'.length + 1) + (J'.length + 1)) % 2 = 0 by omega]
        · simp [h1, h2, show (I'.length * (J'.length + 1) + (J'.length + 1)) % 2 = 0 by omega]
    · split at h
      · rename_i hnotab hba
        rw [if_pos hba]
        cases hrec : extMulBasis (a :: I') J' with
        | none => rw [hrec] at h; cases h
        | some p =>
          rcases p with ⟨s', K'⟩
          rw [hrec] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rw [extMulBasis_comm_len (a :: I') J' s' K' hrec]
          simp only [Option.some.injEq, Prod.mk.injEq, and_true, List.length_cons]
          have hmul : (I'.length + 1) * (J'.length + 1) = (I'.length + 1) * J'.length + (I'.length + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          simp only [hmul]
          by_cases h1 : (I'.length + 1) % 2 = 0 <;> by_cases h2 : ((I'.length + 1) * J'.length) % 2 = 0
          · simp [h1, h2, show ((I'.length + 1) * J'.length + (I'.length + 1)) % 2 = 0 by omega]
          · simp [h1, h2, show ¬((I'.length + 1) * J'.length + (I'.length + 1)) % 2 = 0 by omega]
          · simp [h1, h2, show ¬((I'.length + 1) * J'.length + (I'.length + 1)) % 2 = 0 by omega]
          · simp [h1, h2, show ((I'.length + 1) * J'.length + (I'.length + 1)) % 2 = 0 by omega]
      · cases h

private lemma totalDeg_mod2_of_allOdd :
    ∀ (I : List Nat), AllOdd I → totalDeg I % 2 = I.length % 2
  | [], _ => rfl
  | a :: I', h => by
    have ha : a % 2 = 1 := h a List.mem_cons_self
    have ih := totalDeg_mod2_of_allOdd I' (fun d hd => h d (List.mem_cons_of_mem a hd))
    simp only [totalDeg, List.length_cons]
    omega

private lemma part1 (I J : List Nat) (hI : StrictlySorted I) (hJ : StrictlySorted J) :
    (∀ s K, extMulBasis I J = some (s, K) →
      StrictlySorted K ∧
      K.length = I.length + J.length ∧
      totalDeg K = totalDeg I + totalDeg J ∧
      (s = 1 ∨ s = -1)) ∧
    (extMulBasis I J = none ↔ extMulBasis J I = none) ∧
    (AllOdd I → AllOdd J → ∀ s K, extMulBasis I J = some (s, K) →
      extMulBasis J I = some (if (totalDeg I * totalDeg J) % 2 = 0 then s else -s, K)) ∧
    (I ≠ [] → extMulBasis I I = none) := by
  refine ⟨extMulBasis_props I J hI hJ, ?_, ?_, ?_⟩
  · rw [extMulBasis_none_iff I J hI hJ, extMulBasis_none_iff J I hJ hI]
    exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩, fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩⟩
  · intro hoI hoJ s K h
    rw [extMulBasis_comm_len I J s K h]
    have h1 := totalDeg_mod2_of_allOdd I hoI
    have h2 := totalDeg_mod2_of_allOdd J hoJ
    have hmod : (totalDeg I * totalDeg J) % 2 = (I.length * J.length) % 2 := by
      rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]
    rw [hmod]
  · intro hne
    cases I with
    | nil => exact absurd rfl hne
    | cons a I' => simp [extMulBasis]

private lemma extMulOpt_assoc_aux :
    ∀ (N : Nat) (I J K : List Nat), I.length + J.length + K.length ≤ N →
      StrictlySorted I → StrictlySorted J → StrictlySorted K →
      extMulOpt (extMulBasis I J) K = extMulOptR I (extMulBasis J K)
  | 0, I, J, K, hN, _, _, _ => by
    cases I <;> cases J <;> cases K
    · simp [extMulOpt, extMulOptR, extMulBasis]
    all_goals simp at hN
  | N + 1, I, J, K, hN, hI, hJ, hK => by
    cases I with
    | nil =>
      simp only [extMulBasis, extMulOpt, extMulOptR]
    | cons a I' =>
      cases J with
      | nil =>
        simp only [extMulBasis, extMulOpt, extMulOptR]
        cases extMulBasis (a :: I') K with
        | none => rfl
        | some p => simp
      | cons b J' =>
        cases K with
        | nil =>
          simp only [extMulOpt, extMulOptR]
          have h1 : extMulBasis (b :: J') [] = some (1, b :: J') := by simp [extMulBasis]
          rw [h1]
          dsimp only
          cases hIJ : extMulBasis (a :: I') (b :: J') with
          | none => rfl
          | some p =>
            rcases p with ⟨s, IJ⟩
            dsimp only
            cases IJ <;> simp [extMulBasis]
        | cons c K' =>
          have ⟨haI, hI'⟩ := (strictlySorted_cons_iff a I').1 hI
          have ⟨hbJ, hJ'⟩ := (strictlySorted_cons_iff b J').1 hJ
          have ⟨hcK, hK'⟩ := (strictlySorted_cons_iff c K').1 hK
          by_cases hab : a = b
          · subst hab
            have hL : extMulBasis (a :: I') (a :: J') = none := by simp [extMulBasis]
            rw [hL, extMulOpt]
            simp only [extMulOptR]
            cases hJK : extMulBasis (a :: J') (c :: K') with
            | none => rfl
            | some p =>
              rcases p with ⟨s2, JK⟩
              have hJK_ss := (extMulBasis_props (a :: J') (c :: K') hJ hK s2 JK hJK).1
              have haJK : a ∈ JK := (extMulBasis_mem (a :: J') (c :: K') s2 JK hJK a).2 (Or.inl List.mem_cons_self)
              have hnone : extMulBasis (a :: I') JK = none :=
                (extMulBasis_none_iff (a :: I') JK hI hJK_ss).2 ⟨a, List.mem_cons_self, haJK⟩
              simp [hnone]
          · by_cases hbc : b = c
            · subst hbc
              have hR : extMulBasis (b :: J') (b :: K') = none := by simp [extMulBasis]
              rw [hR, extMulOptR]
              simp only [extMulOpt]
              cases hIJ : extMulBasis (a :: I') (b :: J') with
              | none => rfl
              | some p =>
                rcases p with ⟨s1, IJ⟩
                have hIJ_ss := (extMulBasis_props (a :: I') (b :: J') hI hJ s1 IJ hIJ).1
                have hbIJ : b ∈ IJ := (extMulBasis_mem (a :: I') (b :: J') s1 IJ hIJ b).2 (Or.inr List.mem_cons_self)
                have hnone : extMulBasis IJ (b :: K') = none :=
                  (extMulBasis_none_iff IJ (b :: K') hIJ_ss hK).2 ⟨b, hbIJ, List.mem_cons_self⟩
                simp [hnone]
            · by_cases hac : a = c
              · subst hac
                have hLnone : extMulOpt (extMulBasis (a :: I') (b :: J')) (a :: K') = none := by
                  simp only [extMulOpt]
                  cases hIJ : extMulBasis (a :: I') (b :: J') with
                  | none => rfl
                  | some p =>
                    rcases p with ⟨s1, IJ⟩
                    have hIJ_ss := (extMulBasis_props (a :: I') (b :: J') hI hJ s1 IJ hIJ).1
                    have haIJ : a ∈ IJ := (extMulBasis_mem (a :: I') (b :: J') s1 IJ hIJ a).2 (Or.inl List.mem_cons_self)
                    have hnone : extMulBasis IJ (a :: K') = none :=
                      (extMulBasis_none_iff IJ (a :: K') hIJ_ss hK).2 ⟨a, haIJ, List.mem_cons_self⟩
                    simp [hnone]
                have hRnone : extMulOptR (a :: I') (extMulBasis (b :: J') (a :: K')) = none := by
                  simp only [extMulOptR]
                  cases hJK : extMulBasis (b :: J') (a :: K') with
                  | none => rfl
                  | some p =>
                    rcases p with ⟨s2, JK⟩
                    have hJK_ss := (extMulBasis_props (b :: J') (a :: K') hJ hK s2 JK hJK).1
                    have haJK : a ∈ JK := (extMulBasis_mem (b :: J') (a :: K') s2 JK hJK a).2 (Or.inr List.mem_cons_self)
                    have hnone : extMulBasis (a :: I') JK = none :=
                      (extMulBasis_none_iff (a :: I') JK hI hJK_ss).2 ⟨a, List.mem_cons_self, haJK⟩
                    simp [hnone]
                rw [hLnone, hRnone]
              · -- a, b, c are pairwise distinct; split on which is smallest
                by_cases ha_min : a < b ∧ a < c
                · have ih := extMulOpt_assoc_aux N I' (b :: J') (c :: K') (by simp at hN ⊢; omega) hI' hJ hK
                  have hL : extMulBasis (a :: I') (b :: J') =
                      match extMulBasis I' (b :: J') with
                      | none => none
                      | some (s, L) => some (s, a :: L) := by
                    simp [extMulBasis, ha_min.1]; rfl
                  rw [hL]
                  simp only [extMulOpt, extMulOptR] at ih ⊢
                  cases hIJ : extMulBasis I' (b :: J') with
                  | none =>
                    simp only [hIJ] at ih
                    cases hJK : extMulBasis (b :: J') (c :: K') with
                    | none => rfl
                    | some p =>
                      rcases p with ⟨s2, JK⟩
                      simp only [hJK] at ih
                      cases JK with
                      | nil =>
                        have := (extMulBasis_props (b :: J') (c :: K') hJ hK s2 [] hJK).2.1
                        simp at this
                      | cons d JK' =>
                        have hd : a < d := by
                          rcases (extMulBasis_mem (b :: J') (c :: K') s2 (d :: JK') hJK d).1 List.mem_cons_self with hdJ | hdK
                          · rcases List.mem_cons.1 hdJ with rfl | hdJ'
                            · exact ha_min.1
                            · exact Nat.lt_trans ha_min.1 (hbJ d hdJ')
                          · rcases List.mem_cons.1 hdK with rfl | hdK'
                            · exact ha_min.2
                            · exact Nat.lt_trans ha_min.2 (hcK d hdK')
                        simp only [extMulBasis, hd, ↓reduceIte]
                        cases hrec : extMulBasis I' (d :: JK') with
                        | none => rfl
                        | some q => simp only [hrec] at ih; cases ih
                  | some p =>
                    rcases p with ⟨s1, IJ⟩
                    simp only [hIJ] at ih
                    have hL2 : extMulBasis (a :: IJ) (c :: K') =
                        match extMulBasis IJ (c :: K') with
                        | none => none
                        | some (s, L) => some (s, a :: L) := by
                      simp [extMulBasis, ha_min.2]; rfl
                    dsimp only
                    rw [hL2]
                    cases hIJK : extMulBasis IJ (c :: K') with
                    | none =>
                      simp only [hIJK] at ih
                      cases hJK : extMulBasis (b :: J') (c :: K') with
                      | none => rfl
                      | some p2 =>
                        rcases p2 with ⟨s2, JK⟩
                        simp only [hJK] at ih
                        cases JK with
                        | nil =>
                          have := (extMulBasis_props (b :: J') (c :: K') hJ hK s2 [] hJK).2.1
                          simp at this
                        | cons d JK' =>
                          have hd : a < d := by
                            rcases (extMulBasis_mem (b :: J') (c :: K') s2 (d :: JK') hJK d).1 List.mem_cons_self with hdJ | hdK
                            · rcases List.mem_cons.1 hdJ with rfl | hdJ'
                              · exact ha_min.1
                              · exact Nat.lt_trans ha_min.1 (hbJ d hdJ')
                            · rcases List.mem_cons.1 hdK with rfl | hdK'
                              · exact ha_min.2
                              · exact Nat.lt_trans ha_min.2 (hcK d hdK')
                          simp only [extMulBasis, hd, ↓reduceIte]
                          cases hrec : extMulBasis I' (d :: JK') with
                          | none => rfl
                          | some q => simp only [hrec] at ih; cases ih
                    | some p3 =>
                      rcases p3 with ⟨s3, IJK⟩
                      simp only [hIJK] at ih
                      cases hJK : extMulBasis (b :: J') (c :: K') with
                      | none => simp only [hJK] at ih; cases ih
                      | some p2 =>
                        rcases p2 with ⟨s2, JK⟩
                        simp only [hJK] at ih
                        cases JK with
                        | nil =>
                          have := (extMulBasis_props (b :: J') (c :: K') hJ hK s2 [] hJK).2.1
                          simp at this
                        | cons d JK' =>
                          have hd : a < d := by
                            rcases (extMulBasis_mem (b :: J') (c :: K') s2 (d :: JK') hJK d).1 List.mem_cons_self with hdJ | hdK
                            · rcases List.mem_cons.1 hdJ with rfl | hdJ'
                              · exact ha_min.1
                              · exact Nat.lt_trans ha_min.1 (hbJ d hdJ')
                            · rcases List.mem_cons.1 hdK with rfl | hdK'
                              · exact ha_min.2
                              · exact Nat.lt_trans ha_min.2 (hcK d hdK')
                          simp only [extMulBasis, hd, ↓reduceIte]
                          cases hrec : extMulBasis I' (d :: JK') with
                          | none => simp only [hrec] at ih; cases ih
                          | some q =>
                            rcases q with ⟨sq, Lq⟩
                            simp only [hrec] at ih
                            simp only [Option.some.injEq, Prod.mk.injEq] at ih ⊢
                            exact ⟨ih.1, congrArg (a :: ·) ih.2⟩
                · by_cases hb_min : b < a ∧ b < c
                  · have ih := extMulOpt_assoc_aux N (a :: I') J' (c :: K') (by simp at hN ⊢; omega) hI hJ' hK
                    have hL : extMulBasis (a :: I') (b :: J') =
                        match extMulBasis (a :: I') J' with
                        | none => none
                        | some (s, L) => some (if (a :: I').length % 2 = 0 then s else -s, b :: L) := by
                      simp [extMulBasis, show ¬ a < b by omega, hb_min.1]; rfl
                    have hR : extMulBasis (b :: J') (c :: K') =
                        match extMulBasis J' (c :: K') with
                        | none => none
                        | some (s, L) => some (s, b :: L) := by
                      simp [extMulBasis, hb_min.2]; rfl
                    rw [hL, hR]
                    simp only [extMulOpt, extMulOptR] at ih ⊢
                    cases hIJ : extMulBasis (a :: I') J' with
                    | none =>
                      simp only [hIJ] at ih
                      cases hJK : extMulBasis J' (c :: K') with
                      | none => rfl
                      | some p =>
                        rcases p with ⟨s2, JK⟩
                        simp only [hJK] at ih
                        simp only [extMulBasis, show ¬ a < b by omega, hb_min.1, ↓reduceIte]
                        cases hrec : extMulBasis (a :: I') JK with
                        | none => rfl
                        | some q => simp only [hrec] at ih; cases ih
                    | some p1 =>
                      rcases p1 with ⟨s1, IJ⟩
                      simp only [hIJ] at ih
                      simp only [extMulBasis, hb_min.2, ↓reduceIte]
                      cases hIJK : extMulBasis IJ (c :: K') with
                      | none =>
                        simp only [hIJK] at ih
                        cases hJK : extMulBasis J' (c :: K') with
                        | none => rfl
                        | some p2 =>
                          rcases p2 with ⟨s2, JK⟩
                          simp only [hJK] at ih
                          simp only [extMulBasis, show ¬ a < b by omega, hb_min.1, ↓reduceIte]
                          cases hrec : extMulBasis (a :: I') JK with
                          | none => rfl
                          | some q => simp only [hrec] at ih; cases ih
                      | some p3 =>
                        rcases p3 with ⟨s3, IJK⟩
                        simp only [hIJK] at ih
                        cases hJK : extMulBasis J' (c :: K') with
                        | none => simp only [hJK] at ih; cases ih
                        | some p2 =>
                          rcases p2 with ⟨s2, JK⟩
                          simp only [hJK] at ih
                          simp only [extMulBasis, show ¬ a < b by omega, hb_min.1, ↓reduceIte]
                          cases hrec : extMulBasis (a :: I') JK with
                          | none => simp only [hrec] at ih; cases ih
                          | some q =>
                            rcases q with ⟨sq, Lq⟩
                            simp only [hrec] at ih
                            simp only [Option.some.injEq, Prod.mk.injEq] at ih ⊢
                            refine ⟨?_, congrArg (b :: ·) ih.2⟩
                            simp only [List.length_cons]
                            by_cases hpar : (I'.length + 1) % 2 = 0
                            · simp [hpar, ih.1]
                            · simp [hpar, ← ih.1, Int.neg_mul]
                  · have hc_min : c < a ∧ c < b := by omega
                    have ih := extMulOpt_assoc_aux N (a :: I') (b :: J') K' (by simp at hN ⊢; omega) hI hJ hK'
                    have hR : extMulBasis (b :: J') (c :: K') =
                        match extMulBasis (b :: J') K' with
                        | none => none
                        | some (s, L) => some (if (b :: J').length % 2 = 0 then s else -s, c :: L) := by
                      simp [extMulBasis, show ¬ b < c by omega, hc_min.2]; rfl
                    rw [hR]
                    simp only [extMulOpt, extMulOptR] at ih ⊢
                    cases hIJ : extMulBasis (a :: I') (b :: J') with
                    | none =>
                      simp only [hIJ] at ih
                      cases hJK : extMulBasis (b :: J') K' with
                      | none => rfl
                      | some p2 =>
                        rcases p2 with ⟨s2, JK⟩
                        simp only [hJK] at ih
                        simp only [extMulBasis, show ¬ a < c by omega, hc_min.1, ↓reduceIte]
                        cases hrec : extMulBasis (a :: I') JK with
                        | none => rfl
                        | some q => simp only [hrec] at ih; cases ih
                    | some p1 =>
                      rcases p1 with ⟨s1, IJ⟩
                      simp only [hIJ] at ih
                      have hIJ_len : IJ.length = (a :: I').length + (b :: J').length :=
                        (extMulBasis_props (a :: I') (b :: J') hI hJ s1 IJ hIJ).2.1
                      cases IJ with
                      | nil => simp at hIJ_len
                      | cons d IJ' =>
                        have hc_lt_d : c < d := by
                          rcases (extMulBasis_mem (a :: I') (b :: J') s1 (d :: IJ') hIJ d).1 List.mem_cons_self with hdI | hdJ
                          · rcases List.mem_cons.1 hdI with rfl | hdI'
                            · exact hc_min.1
                            · exact Nat.lt_trans hc_min.1 (haI d hdI')
                          · rcases List.mem_cons.1 hdJ with rfl | hdJ'
                            · exact hc_min.2
                            · exact Nat.lt_trans hc_min.2 (hbJ d hdJ')
                        simp only [extMulBasis, show ¬ d < c by omega, hc_lt_d, ↓reduceIte]
                        cases hIJK : extMulBasis (d :: IJ') K' with
                        | none =>
                          simp only [hIJK] at ih
                          cases hJK : extMulBasis (b :: J') K' with
                          | none => rfl
                          | some p2 =>
                            rcases p2 with ⟨s2, JK⟩
                            simp only [hJK] at ih
                            simp only [extMulBasis, show ¬ a < c by omega, hc_min.1, ↓reduceIte]
                            cases hrec : extMulBasis (a :: I') JK with
                            | none => rfl
                            | some q => simp only [hrec] at ih; cases ih
                        | some p3 =>
                          rcases p3 with ⟨s3, IJK⟩
                          simp only [hIJK] at ih
                          cases hJK : extMulBasis (b :: J') K' with
                          | none => simp only [hJK] at ih; cases ih
                          | some p2 =>
                            rcases p2 with ⟨s2, JK⟩
                            simp only [hJK] at ih
                            simp only [extMulBasis, show ¬ a < c by omega, hc_min.1, ↓reduceIte]
                            cases hrec : extMulBasis (a :: I') JK with
                            | none => simp only [hrec] at ih; cases ih
                            | some q =>
                              rcases q with ⟨sq, Lq⟩
                              simp only [hrec] at ih
                              simp only [Option.some.injEq, Prod.mk.injEq] at ih ⊢
                              refine ⟨?_, congrArg (c :: ·) ih.2⟩
                              rw [hIJ_len]
                              simp only [List.length_cons]
                              by_cases h1 : (I'.length + 1) % 2 = 0 <;> by_cases h2 : (J'.length + 1) % 2 = 0
                              · simp [h1, h2, show (I'.length + 1 + (J'.length + 1)) % 2 = 0 by omega, ih.1]
                              · simp [h1, h2, show ¬(I'.length + 1 + (J'.length + 1)) % 2 = 0 by omega, ← ih.1, Int.mul_neg]
                              · simp [h1, h2, show ¬(I'.length + 1 + (J'.length + 1)) % 2 = 0 by omega, ← ih.1, Int.mul_neg, Int.neg_mul]
                              · simp [h1, h2, show (I'.length + 1 + (J'.length + 1)) % 2 = 0 by omega, ih.1, Int.neg_mul_neg]

private lemma part2 (I J K : List Nat) (hI : StrictlySorted I) (hJ : StrictlySorted J)
    (hK : StrictlySorted K) :
    extMulBasis [] I = some (1, I) ∧
    extMulBasis I [] = some (1, I) ∧
    extMulOpt (extMulBasis I J) K = extMulOptR I (extMulBasis J K) :=
  ⟨by simp [extMulBasis], by cases I <;> simp [extMulBasis],
   extMulOpt_assoc_aux (I.length + J.length + K.length) I J K (Nat.le_refl _) hI hJ hK⟩

private lemma part3 :
    (∀ v : List Nat → Int,
      IsPrimitive v ↔ ∀ I : List Nat, StrictlySorted I → I.length ≠ 1 → v I = 0) ∧
    (∀ (v : List Nat → Int) (A B C : List Nat),
      StrictlySorted A → StrictlySorted B → StrictlySorted C →
      (match extMulBasis A B with
       | none => 0
       | some (s, AB) => s * coprodCoeff v AB C) =
      (match extMulBasis B C with
       | none => 0
       | some (s, BC) => s * coprodCoeff v A BC)) := by
  constructor
  · intro v
    constructor
    · rintro ⟨h0, hcop⟩ I hI hlen
      cases I with
      | nil => exact h0
      | cons a t =>
        cases t with
        | nil => exact absurd rfl hlen
        | cons b t' =>
          have ⟨hab, hbt⟩ := hI
          have hmul : extMulBasis [a] (b :: t') = some (1, a :: b :: t') := by
            simp [extMulBasis, hab]
          have hc := hcop [a] (b :: t') trivial hbt (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          simp only [coprodCoeff, hmul, Int.one_mul] at hc
          exact hc
    · intro hv
      refine ⟨hv [] trivial (by decide), fun A B hA hB hAne hBne => ?_⟩
      simp only [coprodCoeff]
      cases hAB : extMulBasis A B with
      | none => rfl
      | some p =>
        rcases p with ⟨s, K⟩
        have ⟨hK, hKlen, _, _⟩ := extMulBasis_props A B hA hB s K hAB
        have hAlen : 0 < A.length := List.length_pos_of_ne_nil hAne
        have hBlen : 0 < B.length := List.length_pos_of_ne_nil hBne
        dsimp only
        rw [hv K hK (by omega), Int.mul_zero]
  · intro v A B C hA hB hC
    have hassoc := (part2 A B C hA hB hC).2.2
    have hL : (match extMulBasis A B with
        | none => 0
        | some (s, AB) => s * coprodCoeff v AB C) =
        (match extMulOpt (extMulBasis A B) C with
        | none => 0
        | some (s, ABC) => s * v ABC) := by
      simp only [extMulOpt, coprodCoeff]
      cases h1 : extMulBasis A B with
      | none => rfl
      | some p =>
        rcases p with ⟨s1, AB⟩
        dsimp only
        cases h2 : extMulBasis AB C with
        | none => simp
        | some q => rcases q with ⟨s2, ABC⟩; dsimp only; rw [Int.mul_assoc]
    have hR : (match extMulBasis B C with
        | none => 0
        | some (s, BC) => s * coprodCoeff v A BC) =
        (match extMulOptR A (extMulBasis B C) with
        | none => 0
        | some (s, ABC) => s * v ABC) := by
      simp only [extMulOptR, coprodCoeff]
      cases h1 : extMulBasis B C with
      | none => rfl
      | some p =>
        rcases p with ⟨s2, BC⟩
        dsimp only
        cases h2 : extMulBasis A BC with
        | none => simp
        | some q =>
          rcases q with ⟨s1, ABC⟩
          dsimp only
          rw [← Int.mul_assoc, Int.mul_comm s2 s1]
    rw [hL, hR, hassoc]

private lemma part4 :
    (borelBetti 0, borelBetti 1, borelBetti 2, borelBetti 3, borelBetti 4,
     borelBetti 5, borelBetti 6, borelBetti 7, borelBetti 8, borelBetti 9,
     borelBetti 10, borelBetti 11, borelBetti 12, borelBetti 13, borelBetti 14) =
    (1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1) ∧
    (suBetti 0, suBetti 1, suBetti 2, suBetti 3, suBetti 4, suBetti 5,
     suBetti 6, suBetti 7, suBetti 8, suBetti 9, suBetti 10, suBetti 11, suBetti 12) =
    (1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2) :=
  ⟨rfl, rfl⟩

end OMA.S_mo_95088_Proof

theorem OMA.solution : type_of% @OMA.S_mo_95088.main :=
  ⟨OMA.S_mo_95088_Proof.part1,
   OMA.S_mo_95088_Proof.part2,
   OMA.S_mo_95088_Proof.part3,
   OMA.S_mo_95088_Proof.part4⟩
