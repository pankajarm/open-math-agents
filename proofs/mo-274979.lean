import OMAStatements.S_mo_274979

namespace OMA.S_mo_274979_Proof

open OMA.S_mo_274979

private lemma neg_mul_pos_of_pos_of_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) :
    -a * b < 0 := by
  have h : 0 < a * b := Int.mul_pos ha hb
  rw [Int.neg_mul]
  omega

private lemma neg_mul_neg_of_pos_of_neg {a b : Int} (ha : 0 < a) (hb : b < 0) :
    0 < -a * b := by
  have h : 0 < a * (-b) := Int.mul_pos ha (by omega)
  rw [Int.mul_neg] at h
  rw [Int.neg_mul]
  exact h

private def concreteFlip : Rank2FlipData where
  D1 := (0, 1)
  C1 := (1, 0)
  C1plus := (-1, 0)
  C2 := (0, 1)
  C2plus := (0, 1)
  flipScale := 1
  flipScale_pos := by decide
  D1_contracts_C1 := rfl
  D1_pos_C2 := by decide
  D1_pos_C2plus := by decide
  flip_sign_reversal := fun D => by
    simp only [pair]
    omega
  semiAmplePlus := fun D => 0 ≤ pair D (-1, 0) ∧ 0 ≤ pair D (0, 1)
  semiAmplePlus_implies_nefPlus := fun _ h => h
  amplePlus_implies_semiAmplePlus := fun _ ⟨h1, h2⟩ => ⟨by omega, by omega⟩
  baseLocusInR := fun D => 0 < pair D (1, 0) ∧ 0 < pair D (0, 1)
  ampleX_implies_baseLocusInR := fun _ h => h

end OMA.S_mo_274979_Proof

theorem OMA.solution : type_of% @OMA.S_mo_274979.main := by
  open OMA.S_mo_274979 OMA.S_mo_274979_Proof in
  refine ⟨fun F => ⟨by rw [F.flip_sign_reversal, F.D1_contracts_C1]; simp,
                    by have := F.D1_pos_C2plus; omega⟩,
          fun F D2 h1 h2 => ⟨F.ampleX_implies_baseLocusInR D2 ⟨h1, h2⟩, fun hsa => by
            have hnef := (F.semiAmplePlus_implies_nefPlus D2 hsa).1
            rw [F.flip_sign_reversal] at hnef
            have hlt := neg_mul_pos_of_pos_of_pos F.flipScale_pos h1
            omega⟩,
          fun F D2 h1 h2 => F.amplePlus_implies_semiAmplePlus D2
            ⟨by rw [F.flip_sign_reversal]; exact neg_mul_neg_of_pos_of_neg F.flipScale_pos h1, h2⟩,
          ⟨concreteFlip, (1, 1), (-1, -1), (-1, 1),
            ⟨⟨⟨by decide, by decide⟩, fun h => by simp [concreteFlip, pair] at h⟩,
             ⟨by decide, fun h => by simp [concreteFlip, pair] at h⟩,
             ⟨by decide, ⟨by decide, by decide⟩⟩⟩⟩⟩
