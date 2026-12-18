import OMAStatements.S_mo_322010
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD

open OMA.S_mo_322010

private lemma matEqMod_refl (n : Nat) (A : Mat2) : MatEqMod n A A := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

private lemma matEqMod_symm {n : Nat} {A B : Mat2} (h : MatEqMod n A B) : MatEqMod n B A := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [neg_sub] using Int.dvd_neg.mpr h1
  · simpa [neg_sub] using Int.dvd_neg.mpr h2
  · simpa [neg_sub] using Int.dvd_neg.mpr h3
  · simpa [neg_sub] using Int.dvd_neg.mpr h4

private lemma matEqMod_trans {n : Nat} {A B C : Mat2}
    (h1 : MatEqMod n A B) (h2 : MatEqMod n B C) : MatEqMod n A C := by
  rcases h1 with ⟨a1, a2, a3, a4⟩
  rcases h2 with ⟨b1, b2, b3, b4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Int.dvd_add a1 b1; rwa [sub_add_sub_cancel] at this
  · have := Int.dvd_add a2 b2; rwa [sub_add_sub_cancel] at this
  · have := Int.dvd_add a3 b3; rwa [sub_add_sub_cancel] at this
  · have := Int.dvd_add a4 b4; rwa [sub_add_sub_cancel] at this

private lemma matEqMod_mul {n : Nat} {A1 A2 B1 B2 : Mat2}
    (hA : MatEqMod n A1 A2) (hB : MatEqMod n B1 B2) :
    MatEqMod n (matMul A1 B1) (matMul A2 B2) := by
  rcases hA with ⟨a11, a12, a21, a22⟩
  rcases hB with ⟨b11, b12, b21, b22⟩
  have hmul : ∀ x1 x2 y1 y2 : Int,
      (n : Int) ∣ (x1 - x2) → (n : Int) ∣ (y1 - y2) → (n : Int) ∣ (x1 * y1 - x2 * y2) := by
    intro x1 x2 y1 y2 hx hy
    have heq : x1 * y1 - x2 * y2 = (x1 - x2) * y1 + x2 * (y1 - y2) := by ring
    rw [heq]
    exact Int.dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hy _)
  simp only [MatEqMod, matMul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : (A1.a11 * B1.a11 + A1.a12 * B1.a21) - (A2.a11 * B2.a11 + A2.a12 * B2.a21) =
        (A1.a11 * B1.a11 - A2.a11 * B2.a11) + (A1.a12 * B1.a21 - A2.a12 * B2.a21) := by ring
    rw [heq]
    exact Int.dvd_add (hmul _ _ _ _ a11 b11) (hmul _ _ _ _ a12 b21)
  · have heq : (A1.a11 * B1.a12 + A1.a12 * B1.a22) - (A2.a11 * B2.a12 + A2.a12 * B2.a22) =
        (A1.a11 * B1.a12 - A2.a11 * B2.a12) + (A1.a12 * B1.a22 - A2.a12 * B2.a22) := by ring
    rw [heq]
    exact Int.dvd_add (hmul _ _ _ _ a11 b12) (hmul _ _ _ _ a12 b22)
  · have heq : (A1.a21 * B1.a11 + A1.a22 * B1.a21) - (A2.a21 * B2.a11 + A2.a22 * B2.a21) =
        (A1.a21 * B1.a11 - A2.a21 * B2.a11) + (A1.a22 * B1.a21 - A2.a22 * B2.a21) := by ring
    rw [heq]
    exact Int.dvd_add (hmul _ _ _ _ a21 b11) (hmul _ _ _ _ a22 b21)
  · have heq : (A1.a21 * B1.a12 + A1.a22 * B1.a22) - (A2.a21 * B2.a12 + A2.a22 * B2.a22) =
        (A1.a21 * B1.a12 - A2.a21 * B2.a12) + (A1.a22 * B1.a22 - A2.a22 * B2.a22) := by ring
    rw [heq]
    exact Int.dvd_add (hmul _ _ _ _ a21 b12) (hmul _ _ _ _ a22 b22)

private lemma matMul_assoc (A B C : Mat2) : matMul (matMul A B) C = matMul A (matMul B C) := by
  cases A; cases B; cases C
  simp only [matMul]
  congr 1 <;> ring

private lemma matMul_id_left (A : Mat2) : matMul matId A = A := by
  cases A; simp only [matMul, matId]; congr 1 <;> ring

private lemma matMul_id_right (A : Mat2) : matMul A matId = A := by
  cases A; simp only [matMul, matId]; congr 1 <;> ring

private lemma cartanMat_comm (delta phi a1 b1 a2 b2 : Int) :
    matMul (cartanMat delta phi a1 b1) (cartanMat delta phi a2 b2) =
    matMul (cartanMat delta phi a2 b2) (cartanMat delta phi a1 b1) := by
  simp only [matMul, cartanMat]
  congr 1 <;> ring

private lemma cartanMat_mul (delta phi a1 b1 a2 b2 : Int) :
    matMul (cartanMat delta phi a1 b1) (cartanMat delta phi a2 b2) =
    cartanMat delta phi (a1 * a2 - phi * b1 * b2) (a1 * b2 + b1 * a2 + delta * b1 * b2) := by
  simp only [matMul, cartanMat]
  congr 1 <;> ring

private lemma conjMat_sq (delta : Int) :
    matMul (conjMat delta) (conjMat delta) = matId := by
  simp only [matMul, conjMat, matId]
  congr 1 <;> ring

private lemma conjMat_cartan_conj (delta phi a b : Int) :
    matMul (matMul (conjMat delta) (cartanMat delta phi a b)) (conjMat delta) =
    cartanMat delta phi (a + delta * b) (-b) := by
  simp only [matMul, conjMat, cartanMat]
  congr 1 <;> ring

private lemma cartan_comm_conj_iff (n : Nat) (delta phi a b : Int) :
    MatEqMod n
      (matMul (cartanMat delta phi a b) (conjMat delta))
      (matMul (conjMat delta) (cartanMat delta phi a b)) ↔
    ((n : Int) ∣ 2 * b ∧ (n : Int) ∣ delta * b) := by
  simp only [MatEqMod, matMul, cartanMat, conjMat]
  have h11 : a * 1 + -phi * b * 0 - (1 * a + delta * b) = -(delta * b) := by ring
  have h12 : a * delta + -phi * b * -1 - (1 * (-phi * b) + delta * (a + delta * b)) =
      phi * (2 * b) - delta * (delta * b) := by ring
  have h21 : b * 1 + (a + delta * b) * 0 - (0 * a + -1 * b) = 2 * b := by ring
  have h22 : b * delta + (a + delta * b) * -1 - (0 * (-phi * b) + -1 * (a + delta * b)) =
      delta * b := by ring
  rw [h11, h12, h21, h22]
  constructor
  · rintro ⟨_, _, h3, h4⟩
    exact ⟨h3, h4⟩
  · rintro ⟨h2b, hdb⟩
    exact ⟨Int.dvd_neg.mpr hdb, Int.dvd_sub (dvd_mul_of_dvd_right h2b _) (dvd_mul_of_dvd_right hdb _), h2b, hdb⟩

private lemma inCartan_abelian (n : Nat) (delta phi : Int) :
    IsAbelianMod n (InCartan n delta phi) := by
  rintro A B ⟨a1, b1, hA, _⟩ ⟨a2, b2, hB, _⟩
  have h1 := matEqMod_mul hA hB
  have h2 := matEqMod_mul hB hA
  rw [cartanMat_comm] at h1
  exact matEqMod_trans h1 (matEqMod_symm h2)

private lemma inCartan_has_inv {n : Nat} {delta phi : Int} {C : Mat2}
    (hC : InCartan n delta phi C) :
    ∃ D : Mat2, InCartan n delta phi D ∧
      MatEqMod n (matMul D C) matId ∧ MatEqMod n (matMul C D) matId := by
  rcases hC with ⟨a, b, hCeq, u, hu⟩
  let D := cartanMat delta phi (u * (a + delta * b)) (-(u * b))
  have hDC : MatEqMod n (matMul D (cartanMat delta phi a b)) matId := by
    have hmul : matMul D (cartanMat delta phi a b) =
        ⟨(a * (a + delta * b) - -phi * b * b) * u, 0, 0,
         (a * (a + delta * b) - -phi * b * b) * u⟩ := by
      simp only [D, matMul, cartanMat]
      congr 1 <;> ring
    rw [hmul]
    simp only [MatEqMod, matId, matDet, cartanMat] at hu ⊢
    exact ⟨hu, by simp, by simp, hu⟩
  have hD_unit : IsUnitMod n (matDet D) := by
    refine ⟨matDet (cartanMat delta phi a b), ?_⟩
    have heq : matDet D * matDet (cartanMat delta phi a b) - 1 =
        (matDet (cartanMat delta phi a b) * u - 1) * (matDet (cartanMat delta phi a b) * u + 1) := by
      simp only [D, matDet, cartanMat]; ring
    rw [heq]
    exact dvd_mul_of_dvd_left hu _
  have hD_in : InCartan n delta phi D := ⟨_, _, matEqMod_refl n D, hD_unit⟩
  have h1 : MatEqMod n (matMul D C) matId :=
    matEqMod_trans (matEqMod_mul (matEqMod_refl n D) hCeq) hDC
  have h2 : MatEqMod n (matMul C D) matId :=
    matEqMod_trans (inCartan_abelian n delta phi C D ⟨a, b, hCeq, u, hu⟩ hD_in) h1
  exact ⟨D, hD_in, h1, h2⟩

private lemma inCartan_mul {n : Nat} {delta phi : Int} {A B : Mat2}
    (hA : InCartan n delta phi A) (hB : InCartan n delta phi B) :
    InCartan n delta phi (matMul A B) := by
  rcases hA with ⟨a1, b1, hAeq, u1, hu1⟩
  rcases hB with ⟨a2, b2, hBeq, u2, hu2⟩
  refine ⟨a1 * a2 - phi * b1 * b2, a1 * b2 + b1 * a2 + delta * b1 * b2, ?_, ?_⟩
  · rw [← cartanMat_mul]
    exact matEqMod_mul hAeq hBeq
  · refine ⟨u1 * u2, ?_⟩
    have hdet : matDet (cartanMat delta phi (a1 * a2 - phi * b1 * b2) (a1 * b2 + b1 * a2 + delta * b1 * b2)) =
        matDet (cartanMat delta phi a1 b1) * matDet (cartanMat delta phi a2 b2) := by
      simp only [matDet, cartanMat]; ring
    rw [hdet]
    have heq : matDet (cartanMat delta phi a1 b1) * matDet (cartanMat delta phi a2 b2) * (u1 * u2) - 1 =
        (matDet (cartanMat delta phi a1 b1) * u1 - 1) * (matDet (cartanMat delta phi a2 b2) * u2) +
        (matDet (cartanMat delta phi a2 b2) * u2 - 1) := by ring
    rw [heq]
    exact Int.dvd_add (dvd_mul_of_dvd_left hu1 _) hu2

private lemma inNormalizer_isSubgroup (n : Nat) (delta phi : Int) :
    IsSubgroupOfNormalizer n delta phi (InNormalizer n delta phi) := by
  refine ⟨?_, fun _ h => h, ?_, ?_, ?_⟩
  · intro A B hAB hA
    rcases hA with ⟨a, b, hAeq, hu⟩ | ⟨C, hC, hAeq⟩
    · exact Or.inl ⟨a, b, matEqMod_trans (matEqMod_symm hAB) hAeq, hu⟩
    · exact Or.inr ⟨C, hC, matEqMod_trans (matEqMod_symm hAB) hAeq⟩
  · left
    refine ⟨1, 0, ?_, 1, ?_⟩
    · simp only [MatEqMod, matId, cartanMat]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
    · simp only [matDet, cartanMat]; simp
  · intro A B hA hB
    rcases hA with hA | ⟨C1, hC1, hAeq⟩ <;> rcases hB with hB | ⟨C2, hC2, hBeq⟩
    · exact Or.inl (inCartan_mul hA hB)
    · refine Or.inr ⟨matMul A C2, inCartan_mul hA hC2, ?_⟩
      rw [matMul_assoc]
      exact matEqMod_mul (matEqMod_refl n A) hBeq
    · rcases hB with ⟨a, b, hBeq, u, hu⟩
      let B' := cartanMat delta phi (a + delta * b) (-b)
      have hB'_in : InCartan n delta phi B' := by
        refine ⟨a + delta * b, -b, matEqMod_refl n B', u, ?_⟩
        have hdet : matDet B' = matDet (cartanMat delta phi a b) := by
          simp only [B', matDet, cartanMat]; ring
        rwa [hdet]
      refine Or.inr ⟨matMul C1 B', inCartan_mul hC1 hB'_in, ?_⟩
      have h1 : MatEqMod n (matMul A B) (matMul (matMul C1 (conjMat delta)) (cartanMat delta phi a b)) :=
        matEqMod_mul hAeq hBeq
      have h2 : matMul (matMul C1 (conjMat delta)) (cartanMat delta phi a b) =
          matMul (matMul C1 B') (conjMat delta) := by
        calc
          matMul (matMul C1 (conjMat delta)) (cartanMat delta phi a b)
              = matMul C1 (matMul (conjMat delta) (matMul (cartanMat delta phi a b) (matMul (conjMat delta) (conjMat delta)))) := by
                  rw [conjMat_sq, matMul_id_right, matMul_assoc]
          _ = matMul (matMul C1 B') (conjMat delta) := by
                  simp only [B', ← conjMat_cartan_conj, matMul_assoc]
      rwa [h2] at h1
    · rcases hC2 with ⟨a, b, hC2eq, u, hu⟩
      let C2' := cartanMat delta phi (a + delta * b) (-b)
      have hC2'_in : InCartan n delta phi C2' := by
        refine ⟨a + delta * b, -b, matEqMod_refl n C2', u, ?_⟩
        have hdet : matDet C2' = matDet (cartanMat delta phi a b) := by
          simp only [C2', matDet, cartanMat]; ring
        rwa [hdet]
      left
      have h1 : MatEqMod n (matMul A B) (matMul C1 C2') := by
        have hmul1 := matEqMod_mul hAeq (matEqMod_trans hBeq (matEqMod_mul hC2eq (matEqMod_refl n (conjMat delta))))
        have hmul2 : matMul (matMul C1 (conjMat delta)) (matMul (cartanMat delta phi a b) (conjMat delta)) =
            matMul C1 C2' := by
          simp only [C2', ← conjMat_cartan_conj, matMul_assoc]
        rwa [hmul2] at hmul1
      rcases inCartan_mul hC1 hC2'_in with ⟨a', b', hEq', hu'⟩
      exact ⟨a', b', matEqMod_trans h1 hEq', hu'⟩
  · intro A hA
    rcases hA with hA | ⟨C, hC, hAeq⟩
    · rcases inCartan_has_inv hA with ⟨D, hD, _, hCD⟩
      exact ⟨D, Or.inl hD, hCD⟩
    · rcases hC with ⟨a, b, hCeq, u, hu⟩
      rcases inCartan_has_inv ⟨a, b, hCeq, u, hu⟩ with ⟨D, hD, _, hCD_orig⟩
      rcases hD with ⟨a', b', hDeq, u', hu'⟩
      let D' := cartanMat delta phi (a' + delta * b') (-b')
      have hD'_in : InCartan n delta phi D' := by
        refine ⟨a' + delta * b', -b', matEqMod_refl n D', u', ?_⟩
        have hdet : matDet D' = matDet (cartanMat delta phi a' b') := by
          simp only [D', matDet, cartanMat]; ring
        rwa [hdet]
      refine ⟨matMul D' (conjMat delta), Or.inr ⟨D', hD'_in, matEqMod_refl n _⟩, ?_⟩
      have h1 := matEqMod_mul hAeq (matEqMod_refl n (matMul D' (conjMat delta)))
      have h2 : matMul (matMul C (conjMat delta)) (matMul D' (conjMat delta)) =
          matMul C (cartanMat delta phi a' b') := by
        have hconjD : matMul (matMul (conjMat delta) D') (conjMat delta) = cartanMat delta phi a' b' := by
          simp only [D', matMul, conjMat, cartanMat]
          congr 1 <;> ring
        calc
          matMul (matMul C (conjMat delta)) (matMul D' (conjMat delta))
              = matMul C (matMul (matMul (conjMat delta) D') (conjMat delta)) := by simp only [matMul_assoc]
          _ = matMul C (cartanMat delta phi a' b') := by rw [hconjD]
      rw [h2] at h1
      have hCD : MatEqMod n (matMul C (cartanMat delta phi a' b')) matId :=
        matEqMod_trans (matEqMod_mul (matEqMod_refl n C) (matEqMod_symm hDeq)) hCD_orig
      exact matEqMod_trans h1 hCD

private lemma subgroup_abelian_iff (n : Nat) (delta phi : Int) (G : Mat2 → Prop)
    (hG : IsSubgroupOfNormalizer n delta phi G)
    (houter : ∃ C : Mat2, InCartan n delta phi C ∧ G (matMul C (conjMat delta))) :
    IsAbelianMod n G ↔
      ∀ a b : Int, G (cartanMat delta phi a b) →
        ((n : Int) ∣ 2 * b ∧ (n : Int) ∣ delta * b) := by
  rcases hG with ⟨hcompat, hsub, _, hmul, hinv⟩
  rcases houter with ⟨C0, hC0, hC0G⟩
  constructor
  · intro hab a b hGab
    have hcomm := hab (cartanMat delta phi a b) (matMul C0 (conjMat delta)) hGab hC0G
    rcases inCartan_has_inv hC0 with ⟨D0, _, hD0C0, _⟩
    have hC0_comm : MatEqMod n (matMul (cartanMat delta phi a b) C0) (matMul C0 (cartanMat delta phi a b)) := by
      rcases hC0 with ⟨a0, b0, hC0eq, _⟩
      have h1 := matEqMod_mul (matEqMod_refl n (cartanMat delta phi a b)) hC0eq
      have h2 := matEqMod_mul hC0eq (matEqMod_refl n (cartanMat delta phi a b))
      rw [cartanMat_comm] at h1
      exact matEqMod_trans h1 (matEqMod_symm h2)
    have h1a : MatEqMod n (matMul C0 (matMul (cartanMat delta phi a b) (conjMat delta)))
        (matMul (cartanMat delta phi a b) (matMul C0 (conjMat delta))) := by
      rw [← matMul_assoc, ← matMul_assoc]
      exact matEqMod_mul (matEqMod_symm hC0_comm) (matEqMod_refl n (conjMat delta))
    have h1b : MatEqMod n (matMul (cartanMat delta phi a b) (matMul C0 (conjMat delta)))
        (matMul C0 (matMul (conjMat delta) (cartanMat delta phi a b))) := by
      rw [matMul_assoc] at hcomm; exact hcomm
    have h1 := matEqMod_trans h1a h1b
    have h2 : MatEqMod n
        (matMul (matMul D0 C0) (matMul (cartanMat delta phi a b) (conjMat delta)))
        (matMul (matMul D0 C0) (matMul (conjMat delta) (cartanMat delta phi a b))) := by
      rw [matMul_assoc, matMul_assoc]
      exact matEqMod_mul (matEqMod_refl n D0) h1
    have hL := matEqMod_mul hD0C0 (matEqMod_refl n (matMul (cartanMat delta phi a b) (conjMat delta)))
    have hR := matEqMod_mul hD0C0 (matEqMod_refl n (matMul (conjMat delta) (cartanMat delta phi a b)))
    rw [matMul_id_left] at hL hR
    have h3 := matEqMod_trans (matEqMod_symm hL) (matEqMod_trans h2 hR)
    exact (cartan_comm_conj_iff n delta phi a b).mp h3
  · intro hcond
    have hcartan_comm_conj : ∀ A, G A → InCartan n delta phi A →
        MatEqMod n (matMul A (conjMat delta)) (matMul (conjMat delta) A) := by
      intro A hGA ⟨a, b, hAeq, _⟩
      have hGab : G (cartanMat delta phi a b) := hcompat A _ hAeq hGA
      have hcomm := (cartan_comm_conj_iff n delta phi a b).mpr (hcond a b hGab)
      exact matEqMod_trans (matEqMod_mul hAeq (matEqMod_refl n _))
        (matEqMod_trans hcomm (matEqMod_mul (matEqMod_refl n _) (matEqMod_symm hAeq)))
    have hcartan_comm_all : ∀ A B, G A → InCartan n delta phi A → G B →
        MatEqMod n (matMul A B) (matMul B A) := by
      intro A B hGA hAC hGB
      rcases hsub B hGB with hBC | ⟨C, hC, hBeq⟩
      · exact inCartan_abelian n delta phi A B hAC hBC
      · have hAC_comm := inCartan_abelian n delta phi A C hAC hC
        have hAconj := hcartan_comm_conj A hGA hAC
        have h1 : MatEqMod n (matMul A B) (matMul (matMul A C) (conjMat delta)) := by
          rw [matMul_assoc]; exact matEqMod_mul (matEqMod_refl n A) hBeq
        have h2 : MatEqMod n (matMul (matMul A C) (conjMat delta)) (matMul C (matMul A (conjMat delta))) := by
          rw [← matMul_assoc]; exact matEqMod_mul hAC_comm (matEqMod_refl n (conjMat delta))
        have h3 : MatEqMod n (matMul C (matMul A (conjMat delta))) (matMul (matMul C (conjMat delta)) A) := by
          rw [matMul_assoc]; exact matEqMod_mul (matEqMod_refl n C) hAconj
        have h4 : MatEqMod n (matMul (matMul C (conjMat delta)) A) (matMul B A) :=
          matEqMod_mul (matEqMod_symm hBeq) (matEqMod_refl n A)
        exact matEqMod_trans h1 (matEqMod_trans h2 (matEqMod_trans h3 h4))
    intro A B hGA hGB
    rcases hsub A hGA with hAC | ⟨C1, hC1, hAeq⟩
    · exact hcartan_comm_all A B hGA hAC hGB
    · rcases hsub B hGB with hBC | ⟨C2, hC2, hBeq⟩
      · exact matEqMod_symm (hcartan_comm_all B A hGB hBC hGA)
      · rcases hinv B hGB with ⟨Binv, hBinvG, hBBinv⟩
        have hABinvG : G (matMul A Binv) := hmul A Binv hGA hBinvG
        -- Show A * Binv is in Cartan
        have hABinvC : InCartan n delta phi (matMul A Binv) := by
          rcases hsub Binv hBinvG with hBinvC | ⟨C3, hC3, hBinveq⟩
          · -- Impossible if B = C2 * conj and B * Binv = I, unless... wait: Binv can be in Cartan if n = 1 or n = 2!
            -- Wait: if Binv ∈ InCartan, then B * Binv = C2 * conj * Binv = C2 * (conj * Binv * conj) * conj = I!
            -- That means conj ∈ InCartan, so A = C1 * conj ∈ InCartan, hence A * Binv ∈ InCartan!
            rcases hBinvC with ⟨a3, b3, hBinv_eq, u3, hu3⟩
            let Binv' := cartanMat delta phi (a3 + delta * b3) (-b3)
            have hBinv'_in : InCartan n delta phi Binv' := by
              refine ⟨a3 + delta * b3, -b3, matEqMod_refl n _, u3, ?_⟩
              have hdet : matDet Binv' = matDet (cartanMat delta phi a3 b3) := by
                simp only [Binv', matDet, cartanMat]; ring
              rwa [hdet]
            have hI_eq : MatEqMod n matId (matMul (matMul C2 Binv') (conjMat delta)) := by
              have h1 := matEqMod_mul hBeq hBinv_eq
              have h2 : matMul (matMul C2 (conjMat delta)) (cartanMat delta phi a3 b3) =
                  matMul (matMul C2 Binv') (conjMat delta) := by
                calc
                  matMul (matMul C2 (conjMat delta)) (cartanMat delta phi a3 b3)
                      = matMul C2 (matMul (conjMat delta) (matMul (cartanMat delta phi a3 b3) (matMul (conjMat delta) (conjMat delta)))) := by
                          rw [conjMat_sq, matMul_id_right, matMul_assoc]
                  _ = matMul (matMul C2 Binv') (conjMat delta) := by
                          simp only [Binv', ← conjMat_cartan_conj, matMul_assoc]
              rw [h2] at h1
              exact matEqMod_trans (matEqMod_symm hBBinv) h1
            -- Multiply on left by (C2 * Binv')⁻¹ to get conj ∈ InCartan
            rcases inCartan_has_inv (inCartan_mul hC2 hBinv'_in) with ⟨K, hK, hKC, _⟩
            have hconj_in : InCartan n delta phi (conjMat delta) := by
              have h1 := matEqMod_mul (matEqMod_refl n K) hI_eq
              rw [matMul_id_right, ← matMul_assoc] at h1
              have h2 := matEqMod_mul hKC (matEqMod_refl n (conjMat delta))
              rw [matMul_id_left] at h2
              have hKconj := matEqMod_trans h1 h2
              rcases hK with ⟨ak, bk, hKeq, huk⟩
              exact ⟨ak, bk, matEqMod_trans (matEqMod_symm hKconj) hKeq, huk⟩
            have hAC : InCartan n delta phi A := by
              rcases inCartan_mul hC1 hconj_in with ⟨a', b', hEq', hu'⟩
              exact ⟨a', b', matEqMod_trans hAeq hEq', hu'⟩
            exact inCartan_mul hAC ⟨a3, b3, hBinv_eq, u3, hu3⟩
          · -- Standard case: Binv ≡ C3 * conj, so A * Binv ≡ C1 * conj * C3 * conj ∈ InCartan
            rcases hC3 with ⟨a3, b3, hC3eq, u3, hu3⟩
            let C3' := cartanMat delta phi (a3 + delta * b3) (-b3)
            have hC3'_in : InCartan n delta phi C3' := by
              refine ⟨a3 + delta * b3, -b3, matEqMod_refl n _, u3, ?_⟩
              have hdet : matDet C3' = matDet (cartanMat delta phi a3 b3) := by
                simp only [C3', matDet, cartanMat]; ring
              rwa [hdet]
            have h1 := matEqMod_mul hAeq (matEqMod_trans hBinveq (matEqMod_mul hC3eq (matEqMod_refl n (conjMat delta))))
            have h2 : matMul (matMul C1 (conjMat delta)) (matMul (cartanMat delta phi a3 b3) (conjMat delta)) =
                matMul C1 C3' := by
              simp only [C3', ← conjMat_cartan_conj, matMul_assoc]
            rw [h2] at h1
            rcases inCartan_mul hC1 hC3'_in with ⟨a', b', hEq', hu'⟩
            exact ⟨a', b', matEqMod_trans h1 hEq', hu'⟩
        -- Now A * Binv commutes with B, so A * B ≡ B * A!
        have hcomm_B := hcartan_comm_all (matMul A Binv) B hABinvG hABinvC hGB
        -- Note: Binv * B ≡ I? We have B * Binv ≡ I. Multiply hcomm_B on left?
        -- Wait: we have (A * Binv) * B ≡ B * (A * Binv).
        -- Also B * Binv ≡ I, so A * B = A * I * B ≡ A * (B * Binv) * B = (A * B) * (Binv * B)...
        -- Even simpler: (A * Binv) * B * B ≡ B * (A * Binv) * B = B * A * (Binv * B)?
        -- No! Just use Binv * B ≡ I! Since B ∈ InNormalizer, B has a two-sided inverse, or just note:
        -- A * (Binv * B) ≡ A, and (A * Binv) * B ≡ B * (A * Binv) => A * B ≡ B * A!
        -- Wait: we have hBBinv : B * Binv ≡ I. So (B * A) * Binv = B * (A * Binv) ≡ (A * Binv) * B!
        -- Even easier: Binv has an inverse Binv2 in G, so Binv * B ≡ I!
        rcases hinv Binv hBinvG with ⟨B2, _, hBinvB2⟩
        have hBinvB : MatEqMod n (matMul Binv B) matId := by
          -- B = B * (Binv * B2) = (B * Binv) * B2 = B2, so Binv * B = Binv * B2 = I
          have h1 : MatEqMod n B B2 := by
            have hL := matEqMod_mul (matEqMod_refl n B) hBinvB2
            rw [matMul_id_right] at hL
            have hR := matEqMod_mul hBBinv (matEqMod_refl n B2)
            rw [matMul_id_left] at hR
            rw [← matMul_assoc] at hL
            exact matEqMod_trans (matEqMod_symm hL) hR
          exact matEqMod_trans (matEqMod_mul (matEqMod_refl n Binv) h1) hBinvB2
        -- Now A * B ≡ (A * (Binv * B)) * B = ((A * Binv) * B) * B ≡ (B * (A * Binv)) * B = B * (A * (Binv * B)) ≡ B * A!
        have hA_eq : MatEqMod n A (matMul (matMul A Binv) B) := by
          rw [matMul_assoc]
          have h1 := matEqMod_mul (matEqMod_refl n A) hBinvB
          rw [matMul_id_right] at h1
          exact matEqMod_symm h1
        have h1 : MatEqMod n (matMul A B) (matMul (matMul (matMul A Binv) B) B) :=
          matEqMod_mul hA_eq (matEqMod_refl n B)
        have h2 : MatEqMod n (matMul (matMul (matMul A Binv) B) B) (matMul (matMul B (matMul A Binv)) B) :=
          matEqMod_mul hcomm_B (matEqMod_refl n B)
        have h3 : MatEqMod n (matMul (matMul B (matMul A Binv)) B) (matMul B A) := by
          rw [matMul_assoc, matMul_assoc]
          exact matEqMod_mul (matEqMod_refl n B) (matEqMod_symm (by rw [← matMul_assoc]; exact hA_eq))
        exact matEqMod_trans h1 (matEqMod_trans h2 h3)

private lemma isUnitMod_of_gcd_one (n : Nat) (d : Int) (h : Nat.Coprime n d.natAbs) :
    IsUnitMod n d := by
  have hg : Int.gcd (n : Int) d = 1 := h
  have hbez := Int.gcd_eq_gcd_ab (n : Int) d
  rw [hg] at hbez
  refine ⟨Int.gcdB (n : Int) d, ⟨-Int.gcdA (n : Int) d, ?_⟩⟩
  have : d * Int.gcdB (n : Int) d - 1 = (n : Int) * (-Int.gcdA (n : Int) d) := by
    have h1 : (1 : Int) = (n : Int) * Int.gcdA (n : Int) d + d * Int.gcdB (n : Int) d := hbez
    rw [h1]; ring
  exact this

private lemma exists_noncomm_of_ge_three (n : Nat) (delta phi : Int)
    (hn : 3 ≤ n) (hdelta : delta = 0 ∨ delta = 1) :
    ∃ a b : Int,
      IsUnitMod n (matDet (cartanMat delta phi a b)) ∧
      ¬ ((n : Int) ∣ 2 * b ∧ (n : Int) ∣ delta * b) := by
  by_cases h4 : 4 ∣ n
  · rcases h4 with ⟨m, rfl⟩
    have hm_pos : 1 ≤ m := by
      rcases m with _ | m
      · simp at hn
      · exact Nat.succ_pos m
    by_cases hm_even : 2 ∣ m
    · -- a = 1, b = m
      refine ⟨1, (m : Int), isUnitMod_of_gcd_one (4 * m) _ ?_, ?_⟩
      · rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        have hp := Nat.exists_prime_and_dvd hne
        rcases hp with ⟨p, hp_prime, hp_dvd⟩
        have hp_n : p ∣ 4 * m := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
        have hp_d : p ∣ (matDet (cartanMat delta phi 1 (m : Int))).natAbs :=
          dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
        have hp_m : p ∣ m := by
          rcases hp_prime.dvd_mul.mp hp_n with hp4 | hpm
          · have hp2 : p ∣ 2 := by
              have : 4 = 2 * 2 := by decide
              rw [this] at hp4
              rcases hp_prime.dvd_mul.mp hp4 with h | h <;> exact h
            exact dvd_trans hp2 hm_even
          · exact hpm
        have hp_dZ : (p : Int) ∣ matDet (cartanMat delta phi 1 (m : Int)) :=
          Int.natCast_dvd.mpr hp_d
        have hp_mZ : (p : Int) ∣ (m : Int) := Int.natCast_dvd_natCast.mpr hp_m
        have hdet : matDet (cartanMat delta phi 1 (m : Int)) = 1 + (m : Int) * (delta + phi * (m : Int)) := by
          simp only [matDet, cartanMat]; ring
        rw [hdet] at hp_dZ
        have hp1 : (p : Int) ∣ 1 := by
          have := Int.dvd_sub hp_dZ (dvd_mul_of_dvd_left hp_mZ (delta + phi * (m : Int)))
          simpa using this
        have hp1N : p ∣ 1 := Int.natCast_dvd_natCast.mp hp1
        exact hp_prime.not_dvd_one hp1N
      · rintro ⟨h2m, _⟩
        have h2mN : 4 * m ∣ 2 * m := by
          have : ((2 * m : Nat) : Int) = 2 * (m : Int) := by push_cast; ring
          rw [← this] at h2m
          exact Int.natCast_dvd_natCast.mp h2m
        have hle : 4 * m ≤ 2 * m := Nat.le_of_dvd (by omega) h2mN
        omega
    · -- m is odd
      by_cases hodd : ¬ ((2 : Int) ∣ (1 + delta + phi))
      · refine ⟨1, (m : Int), isUnitMod_of_gcd_one (4 * m) _ ?_, ?_⟩
        · rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          rcases Nat.exists_prime_and_dvd hne with ⟨p, hp_prime, hp_dvd⟩
          have hp_n : p ∣ 4 * m := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
          have hp_dZ : (p : Int) ∣ matDet (cartanMat delta phi 1 (m : Int)) :=
            Int.natCast_dvd.mpr (dvd_trans hp_dvd (Nat.gcd_dvd_right _ _))
          rcases hp_prime.dvd_mul.mp hp_n with hp4 | hpm
          · have hp2 : p = 2 := by
              have : 4 = 2 * 2 := by decide
              rw [this] at hp4
              rcases hp_prime.dvd_mul.mp hp4 with h | h
              · exact (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h
              · exact (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h
            subst hp2
            have hm1 : (2 : Int) ∣ ((m : Int) - 1) := by
              have : m % 2 = 1 := by omega
              exact ⟨(m / 2 : Nat), by omega⟩
            have hdet : matDet (cartanMat delta phi 1 (m : Int)) =
                (1 + delta + phi) + ((m : Int) - 1) * (delta + phi * ((m : Int) + 1)) := by
              simp only [matDet, cartanMat]; ring
            rw [hdet] at hp_dZ
            have h2div := Int.dvd_sub hp_dZ (dvd_mul_of_dvd_left hm1 (delta + phi * ((m : Int) + 1)))
            exact hodd (by simpa using h2div)
          · have hp_mZ : (p : Int) ∣ (m : Int) := Int.natCast_dvd_natCast.mpr hpm
            have hdet : matDet (cartanMat delta phi 1 (m : Int)) = 1 + (m : Int) * (delta + phi * (m : Int)) := by
              simp only [matDet, cartanMat]; ring
            rw [hdet] at hp_dZ
            have hp1 : (p : Int) ∣ 1 := by
              have := Int.dvd_sub hp_dZ (dvd_mul_of_dvd_left hp_mZ (delta + phi * (m : Int)))
              simpa using this
            exact hp_prime.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)
        · rintro ⟨h2m, _⟩
          have h2mN : 4 * m ∣ 2 * m := by
            have : ((2 * m : Nat) : Int) = 2 * (m : Int) := by push_cast; ring
            rw [← this] at h2m
            exact Int.natCast_dvd_natCast.mp h2m
          have hle : 4 * m ≤ 2 * m := Nat.le_of_dvd (by omega) h2mN
          omega
      · have heven : (2 : Int) ∣ (1 + delta + phi) := by
          by_contra hc; exact hodd hc
        rcases hdelta with rfl | rfl
        · -- delta = 0, so phi is odd; take a = 2, b = m
          refine ⟨2, (m : Int), isUnitMod_of_gcd_one (4 * m) _ ?_, ?_⟩
          · rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hne
            rcases Nat.exists_prime_and_dvd hne with ⟨p, hp_prime, hp_dvd⟩
            have hp_n : p ∣ 4 * m := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
            have hp_dZ : (p : Int) ∣ matDet (cartanMat 0 phi 2 (m : Int)) :=
              Int.natCast_dvd.mpr (dvd_trans hp_dvd (Nat.gcd_dvd_right _ _))
            rcases hp_prime.dvd_mul.mp hp_n with hp4 | hpm
            · have hp2 : p = 2 := by
                have : 4 = 2 * 2 := by decide
                rw [this] at hp4
                rcases hp_prime.dvd_mul.mp hp4 with h | h
                · exact (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h
                · exact (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h
              subst hp2
              have hm1 : (2 : Int) ∣ ((m : Int) - 1) := ⟨(m / 2 : Nat), by omega⟩
              have hdet : matDet (cartanMat 0 phi 2 (m : Int)) =
                  4 + phi + phi * ((m : Int) - 1) * ((m : Int) + 1) := by
                simp only [matDet, cartanMat]; ring
              rw [hdet] at hp_dZ
              have h2phi : (2 : Int) ∣ phi := by
                have h1 := Int.dvd_sub hp_dZ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hm1 phi) ((m : Int) + 1))
                have h2 : (2 : Int) ∣ (4 : Int) := by decide
                have h3 := Int.dvd_sub (by simpa using h1) h2
                simpa using h3
              have h21 : (2 : Int) ∣ (1 : Int) := by
                have := Int.dvd_sub heven h2phi
                simp at this
              omega
            · have hp_mZ : (p : Int) ∣ (m : Int) := Int.natCast_dvd_natCast.mpr hpm
              have hdet : matDet (cartanMat 0 phi 2 (m : Int)) = 4 + (m : Int) * (phi * (m : Int)) := by
                simp only [matDet, cartanMat]; ring
              rw [hdet] at hp_dZ
              have hp4 : (p : Int) ∣ (4 : Int) := by
                have := Int.dvd_sub hp_dZ (dvd_mul_of_dvd_left hp_mZ (phi * (m : Int)))
                simpa using this
              have hp4N : p ∣ 4 := Int.natCast_dvd_natCast.mp hp4
              have hp2 : p = 2 := by
                have : 4 = 2 * 2 := by decide
                rw [this] at hp4N
                rcases hp_prime.dvd_mul.mp hp4N with h | h
                · exact (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h
                · exact (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h
              subst hp2
              exact hm_even hpm
          · rintro ⟨h2m, _⟩
            have h2mN : 4 * m ∣ 2 * m := by
              have : ((2 * m : Nat) : Int) = 2 * (m : Int) := by push_cast; ring
              rw [← this] at h2m
              exact Int.natCast_dvd_natCast.mp h2m
            have hle : 4 * m ≤ 2 * m := Nat.le_of_dvd (by omega) h2mN
            omega
        · -- delta = 1; take a = 1, b = 2 * m
          refine ⟨1, (2 * m : Int), isUnitMod_of_gcd_one (4 * m) _ ?_, ?_⟩
          · rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hne
            rcases Nat.exists_prime_and_dvd hne with ⟨p, hp_prime, hp_dvd⟩
            have hp_n : p ∣ 4 * m := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
            have hp_dZ : (p : Int) ∣ matDet (cartanMat 1 phi 1 (2 * m : Int)) :=
              Int.natCast_dvd.mpr (dvd_trans hp_dvd (Nat.gcd_dvd_right _ _))
            have hp_2m : (p : Int) ∣ (2 * (m : Int)) := by
              rcases hp_prime.dvd_mul.mp hp_n with hp4 | hpm
              · have hp2 : p ∣ 2 := by
                  have : 4 = 2 * 2 := by decide
                  rw [this] at hp4
                  rcases hp_prime.dvd_mul.mp hp4 with h | h <;> exact h
                exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp2) _
              · exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpm) _
            have hdet : matDet (cartanMat 1 phi 1 (2 * m : Int)) =
                1 + (2 * (m : Int)) * (1 + phi * (2 * (m : Int))) := by
              simp only [matDet, cartanMat]; ring
            rw [hdet] at hp_dZ
            have hp1 : (p : Int) ∣ 1 := by
              have := Int.dvd_sub hp_dZ (dvd_mul_of_dvd_left hp_2m (1 + phi * (2 * (m : Int))))
              simpa using this
            exact hp_prime.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)
          · rintro ⟨_, h1m⟩
            have h2mN : 4 * m ∣ 2 * m := by
              have : ((2 * m : Nat) : Int) = 1 * (2 * (m : Int)) := by push_cast; ring
              rw [← this] at h1m
              exact Int.natCast_dvd_natCast.mp h1m
            have hle : 4 * m ≤ 2 * m := Nat.le_of_dvd (by omega) h2mN
            omega
  · -- n is not divisible by 4, and n ≥ 3, so n has an odd prime factor p ≥ 3
    have hodd_part : ∃ p : Nat, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ n := by
      by_cases h2 : 2 ∣ n
      · rcases h2 with ⟨k, rfl⟩
        have hk : 2 ≤ k := by omega
        have hk_odd : ¬ (2 ∣ k) := fun ⟨j, hj⟩ => h4 ⟨j, by omega⟩
        let p := Nat.minFac k
        have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
        have hp_dvd_k : p ∣ k := Nat.minFac_dvd k
        have hp_ne2 : p ≠ 2 := fun h => hk_odd (h ▸ hp_dvd_k)
        exact ⟨p, hp_prime, by have := hp_prime.two_le; omega, dvd_mul_of_dvd_right hp_dvd_k 2⟩
      · let p := Nat.minFac n
        have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
        have hp_dvd : p ∣ n := Nat.minFac_dvd n
        have hp_ne2 : p ≠ 2 := fun h => h2 (h ▸ hp_dvd)
        exact ⟨p, hp_prime, by have := hp_prime.two_le; omega, hp_dvd⟩
    rcases hodd_part with ⟨p, hp_prime, hp3, m, rfl⟩
    have hm_pos : 1 ≤ m := by
      rcases m with _ | m
      · simp at hn
      · exact Nat.succ_pos m
    -- Choose k ∈ {0, 1, 2} such that p ∤ det(1 + k*m, m)
    have hex_k : ∃ k : Int, ¬ ((p : Int) ∣ matDet (cartanMat delta phi (1 + k * (m : Int)) (m : Int))) := by
      by_contra hall
      have h0 : (p : Int) ∣ matDet (cartanMat delta phi (1 + 0 * (m : Int)) (m : Int)) :=
        by by_contra hc; exact hall ⟨0, hc⟩
      have h1 : (p : Int) ∣ matDet (cartanMat delta phi (1 + 1 * (m : Int)) (m : Int)) :=
        by by_contra hc; exact hall ⟨1, hc⟩
      have h2 : (p : Int) ∣ matDet (cartanMat delta phi (1 + 2 * (m : Int)) (m : Int)) :=
        by by_contra hc; exact hall ⟨2, hc⟩
      have h2nd : (p : Int) ∣ (2 * (m : Int) * (m : Int)) := by
        have hdiff := Int.dvd_sub (Int.dvd_sub h2 h1) (Int.dvd_sub h1 h0)
        have heq : (matDet (cartanMat delta phi (1 + 2 * (m : Int)) (m : Int)) -
                    matDet (cartanMat delta phi (1 + 1 * (m : Int)) (m : Int))) -
                   (matDet (cartanMat delta phi (1 + 1 * (m : Int)) (m : Int)) -
                    matDet (cartanMat delta phi (1 + 0 * (m : Int)) (m : Int))) =
                   2 * (m : Int) * (m : Int) := by
          simp only [matDet, cartanMat]; ring
        rwa [heq] at hdiff
      have hp_2mm : p ∣ 2 * m * m := by
        have : ((2 * m * m : Nat) : Int) = 2 * (m : Int) * (m : Int) := by push_cast; ring
        rw [← this] at h2nd
        exact Int.natCast_dvd_natCast.mp h2nd
      have hp_m : p ∣ m := by
        rcases hp_prime.dvd_mul.mp hp_2mm with h2m | hm
        · rcases hp_prime.dvd_mul.mp h2m with h2 | hm
          · have : p ≤ 2 := Nat.le_of_dvd (by decide) h2
            omega
          · exact hm
        · exact hm
      have hp_mZ : (p : Int) ∣ (m : Int) := Int.natCast_dvd_natCast.mpr hp_m
      have hdet0 : matDet (cartanMat delta phi (1 + 0 * (m : Int)) (m : Int)) =
          1 + (m : Int) * (delta + phi * (m : Int)) := by
        simp only [matDet, cartanMat]; ring
      rw [hdet0] at h0
      have hp1 : (p : Int) ∣ 1 := by
        have := Int.dvd_sub h0 (dvd_mul_of_dvd_left hp_mZ (delta + phi * (m : Int)))
        simpa using this
      exact hp_prime.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)
    rcases hex_k with ⟨k, hk⟩
    refine ⟨1 + k * (m : Int), (m : Int), isUnitMod_of_gcd_one (p * m) _ ?_, ?_⟩
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      rcases Nat.exists_prime_and_dvd hne with ⟨q, hq_prime, hq_dvd⟩
      have hq_n : q ∣ p * m := dvd_trans hq_dvd (Nat.gcd_dvd_left _ _)
      have hq_dZ : (q : Int) ∣ matDet (cartanMat delta phi (1 + k * (m : Int)) (m : Int)) :=
        Int.natCast_dvd.mpr (dvd_trans hq_dvd (Nat.gcd_dvd_right _ _))
      rcases hq_prime.dvd_mul.mp hq_n with hqp | hqm
      · have hEq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hqp
        subst hEq
        exact hk hq_dZ
      · have hq_mZ : (q : Int) ∣ (m : Int) := Int.natCast_dvd_natCast.mpr hqm
        have hdet : matDet (cartanMat delta phi (1 + k * (m : Int)) (m : Int)) =
            1 + (m : Int) * (2 * k + k * k * (m : Int) + delta * (1 + k * (m : Int)) + phi * (m : Int)) := by
          simp only [matDet, cartanMat]; ring
        rw [hdet] at hq_dZ
        have hq1 : (q : Int) ∣ 1 := by
          have := Int.dvd_sub hq_dZ (dvd_mul_of_dvd_left hq_mZ (2 * k + k * k * (m : Int) + delta * (1 + k * (m : Int)) + phi * (m : Int)))
          simpa using this
        exact hq_prime.not_dvd_one (Int.natCast_dvd_natCast.mp hq1)
    · rintro ⟨h2m, _⟩
      have h2mN : p * m ∣ 2 * m := by
        have : ((2 * m : Nat) : Int) = 2 * (m : Int) := by push_cast; ring
        rw [← this] at h2m
        exact Int.natCast_dvd_natCast.mp h2m
      have hle : p * m ≤ 2 * m := Nat.le_of_dvd (by omega) h2mN
      have : 3 * m ≤ p * m := Nat.mul_le_mul_right m hp3
      omega

private lemma normalizer_abelian_iff (n : Nat) (delta phi : Int)
    (hn : 1 ≤ n) (hdelta : delta = 0 ∨ delta = 1) :
    IsAbelianMod n (InNormalizer n delta phi) ↔
      (n = 1 ∨ (n = 2 ∧ (delta = 0 ∨ (2 : Int) ∣ phi))) := by
  have hsub := inNormalizer_isSubgroup n delta phi
  have houter : ∃ C : Mat2, InCartan n delta phi C ∧ InNormalizer n delta phi (matMul C (conjMat delta)) := by
    refine ⟨matId, ?_, Or.inr ⟨matId, ?_, matEqMod_refl n _⟩⟩
    · refine ⟨1, 0, ?_, 1, ?_⟩
      · simp only [MatEqMod, matId, cartanMat]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
      · simp only [matDet, cartanMat]; simp
    · refine ⟨1, 0, ?_, 1, ?_⟩
      · simp only [MatEqMod, matId, cartanMat]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
      · simp only [matDet, cartanMat]; simp
  rw [subgroup_abelian_iff n delta phi _ hsub houter]
  constructor
  · intro h
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · by_cases hn2 : n = 2
      · subst hn2
        right
        refine ⟨rfl, ?_⟩
        rcases hdelta with rfl | rfl
        · exact Or.inl rfl
        · right
          by_contra hodd
          have hu : IsUnitMod 2 (matDet (cartanMat 1 phi 0 1)) := by
            refine ⟨1, ?_⟩
            simp only [matDet, cartanMat]
            have : 0 * (0 + 1 * 1) - -phi * 1 * 1 = phi := by ring
            rw [this]
            omega
          have hmem : InNormalizer 2 1 phi (cartanMat 1 phi 0 1) :=
            Or.inl ⟨0, 1, matEqMod_refl 2 _, hu⟩
          have hcond := (h 0 1 hmem).2
          omega
      · exfalso
        rcases exists_noncomm_of_ge_three n delta phi (by omega) hdelta with ⟨a, b, hu, hnot⟩
        exact hnot (h a b (Or.inl ⟨a, b, matEqMod_refl n _, hu⟩))
  · rintro (rfl | ⟨rfl, rfl | h2phi⟩)
    · intro a b _
      exact ⟨one_dvd _, one_dvd _⟩
    · intro a b _
      exact ⟨dvd_mul_right 2 b, by simp⟩
    · rcases hdelta with rfl | rfl
      · intro a b _
        exact ⟨dvd_mul_right 2 b, by simp⟩
      · intro a b hmem
        refine ⟨dvd_mul_right 2 b, ?_⟩
        rw [one_mul]
        -- If cartanMat 1 phi a b ∈ InNormalizer 2 1 phi, its det is a unit mod 2!
        have hunit : IsUnitMod 2 (matDet (cartanMat 1 phi a b)) := by
          rcases hmem with ⟨a', b', hEq, u, hu⟩ | ⟨C, ⟨a', b', hCeq, u, hu⟩, hEq⟩
          · refine ⟨u, ?_⟩
            rcases hEq with ⟨h11, h12, h21, h22⟩
            have hdet_dvd : (2 : Int) ∣ (matDet (cartanMat 1 phi a b) - matDet (cartanMat 1 phi a' b')) := by
              simp only [matDet]
              have heq : (cartanMat 1 phi a b).a11 * (cartanMat 1 phi a b).a22 -
                  (cartanMat 1 phi a b).a12 * (cartanMat 1 phi a b).a21 -
                  ((cartanMat 1 phi a' b').a11 * (cartanMat 1 phi a' b').a22 -
                  (cartanMat 1 phi a' b').a12 * (cartanMat 1 phi a' b').a21) =
                  ((cartanMat 1 phi a b).a11 - (cartanMat 1 phi a' b').a11) * (cartanMat 1 phi a b).a22 +
                  (cartanMat 1 phi a' b').a11 * ((cartanMat 1 phi a b).a22 - (cartanMat 1 phi a' b').a22) -
                  (((cartanMat 1 phi a b).a12 - (cartanMat 1 phi a' b').a12) * (cartanMat 1 phi a b).a21 +
                  (cartanMat 1 phi a' b').a12 * ((cartanMat 1 phi a b).a21 - (cartanMat 1 phi a' b').a21)) := by ring
              rw [heq]
              exact Int.dvd_sub
                (Int.dvd_add (dvd_mul_of_dvd_left h11 _) (dvd_mul_of_dvd_right h22 _))
                (Int.dvd_add (dvd_mul_of_dvd_left h12 _) (dvd_mul_of_dvd_right h21 _))
            have h1 := Int.dvd_add (dvd_mul_of_dvd_left hdet_dvd u) hu
            have heq : (matDet (cartanMat 1 phi a b) - matDet (cartanMat 1 phi a' b')) * u +
                (matDet (cartanMat 1 phi a' b') * u - 1) =
                matDet (cartanMat 1 phi a b) * u - 1 := by ring
            rwa [heq] at h1
          · refine ⟨-u, ?_⟩
            have hEq' := matEqMod_trans hEq (matEqMod_mul hCeq (matEqMod_refl 2 (conjMat 1)))
            rcases hEq' with ⟨h11, h12, h21, h22⟩
            have hdet_conj : matDet (matMul (cartanMat 1 phi a' b') (conjMat 1)) =
                -matDet (cartanMat 1 phi a' b') := by
              simp only [matDet, matMul, cartanMat, conjMat]; ring
            have hdet_dvd : (2 : Int) ∣ (matDet (cartanMat 1 phi a b) -
                matDet (matMul (cartanMat 1 phi a' b') (conjMat 1))) := by
              simp only [matDet]
              have heq : (cartanMat 1 phi a b).a11 * (cartanMat 1 phi a b).a22 -
                  (cartanMat 1 phi a b).a12 * (cartanMat 1 phi a b).a21 -
                  ((matMul (cartanMat 1 phi a' b') (conjMat 1)).a11 * (matMul (cartanMat 1 phi a' b') (conjMat 1)).a22 -
                  (matMul (cartanMat 1 phi a' b') (conjMat 1)).a12 * (matMul (cartanMat 1 phi a' b') (conjMat 1)).a21) =
                  ((cartanMat 1 phi a b).a11 - (matMul (cartanMat 1 phi a' b') (conjMat 1)).a11) * (cartanMat 1 phi a b).a22 +
                  (matMul (cartanMat 1 phi a' b') (conjMat 1)).a11 * ((cartanMat 1 phi a b).a22 - (matMul (cartanMat 1 phi a' b') (conjMat 1)).a22) -
                  (((cartanMat 1 phi a b).a12 - (matMul (cartanMat 1 phi a' b') (conjMat 1)).a12) * (cartanMat 1 phi a b).a21 +
                  (matMul (cartanMat 1 phi a' b') (conjMat 1)).a12 * ((cartanMat 1 phi a b).a21 - (matMul (cartanMat 1 phi a' b') (conjMat 1)).a21)) := by ring
              rw [heq]
              exact Int.dvd_sub
                (Int.dvd_add (dvd_mul_of_dvd_left h11 _) (dvd_mul_of_dvd_right h22 _))
                (Int.dvd_add (dvd_mul_of_dvd_left h12 _) (dvd_mul_of_dvd_right h21 _))
            rw [hdet_conj] at hdet_dvd
            have h1 := Int.dvd_add (dvd_mul_of_dvd_left hdet_dvd (-u)) hu
            have heq : (matDet (cartanMat 1 phi a b) - -matDet (cartanMat 1 phi a' b')) * -u +
                (matDet (cartanMat 1 phi a' b') * u - 1) =
                matDet (cartanMat 1 phi a b) * -u - 1 := by ring
            rwa [heq] at h1
        rcases hunit with ⟨u, ⟨w, hw⟩⟩
        simp only [matDet, cartanMat] at hw
        rcases h2phi with ⟨t, rfl⟩
        by_contra hnb
        have hb_odd : b % 2 = 1 := by omega
        have hdet_even : (a * (a + 1 * b) - -(2 * t) * b * b) % 2 = 0 := by
          have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
          rcases ha2 with ha | ha
          · have : (a * (a + 1 * b) - -(2 * t) * b * b) % 2 =
                ((a % 2) * ((a % 2) + (b % 2))) % 2 := by
              have h1 : a = 2 * (a / 2) + a % 2 := by omega
              have h2 : b = 2 * (b / 2) + b % 2 := by omega
              conv_lhs => rw [h1, h2]
              have : (2 * (a / 2) + a % 2) * (2 * (a / 2) + a % 2 + 1 * (2 * (b / 2) + b % 2)) -
                  -(2 * t) * (2 * (b / 2) + b % 2) * (2 * (b / 2) + b % 2) =
                  (a % 2) * (a % 2 + b % 2) +
                  2 * (2 * (a / 2) * (a / 2) + 2 * (a / 2) * (a % 2) + 2 * (a / 2) * (b / 2) +
                    (a / 2) * (b % 2) + (a % 2) * (b / 2) +
                    t * (2 * (b / 2) + b % 2) * (2 * (b / 2) + b % 2)) := by ring
              rw [this, Int.add_mul_emod_self_left]
            rw [this, ha, hb_odd]; decide
          · have : (a * (a + 1 * b) - -(2 * t) * b * b) % 2 =
                ((a % 2) * ((a % 2) + (b % 2))) % 2 := by
              have h1 : a = 2 * (a / 2) + a % 2 := by omega
              have h2 : b = 2 * (b / 2) + b % 2 := by omega
              conv_lhs => rw [h1, h2]
              have : (2 * (a / 2) + a % 2) * (2 * (a / 2) + a % 2 + 1 * (2 * (b / 2) + b % 2)) -
                  -(2 * t) * (2 * (b / 2) + b % 2) * (2 * (b / 2) + b % 2) =
                  (a % 2) * (a % 2 + b % 2) +
                  2 * (2 * (a / 2) * (a / 2) + 2 * (a / 2) * (a % 2) + 2 * (a / 2) * (b / 2) +
                    (a / 2) * (b % 2) + (a % 2) * (b / 2) +
                    t * (2 * (b / 2) + b % 2) * (2 * (b / 2) + b % 2)) := by ring
              rw [this, Int.add_mul_emod_self_left]
            rw [this, ha, hb_odd]; decide
        have h2det : (2 : Int) ∣ (a * (a + 1 * b) - -(2 * t) * b * b) := Int.dvd_of_emod_eq_zero hdet_even
        rcases h2det with ⟨s, hs⟩
        rw [hs] at hw
        have hw' : 2 * (s * u) - 1 = 2 * w := by rw [← Int.mul_assoc]; exact hw
        omega

theorem OMA.solution : type_of% @OMA.S_mo_322010.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n delta phi
    refine ⟨inCartan_abelian n delta phi, ?_, ?_, ?_⟩
    · rw [conjMat_sq]; exact matEqMod_refl n matId
    · intro a b; rw [conjMat_cartan_conj]; exact matEqMod_refl n _
    · intro a b; exact cartan_comm_conj_iff n delta phi a b
  · exact subgroup_abelian_iff
  · exact normalizer_abelian_iff
  · refine ⟨?_, ?_, ?_⟩
    · exact (normalizer_abelian_iff 2 0 1 (by decide) (Or.inl rfl)).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
    · exact (normalizer_abelian_iff 2 1 2 (by decide) (Or.inr rfl)).mpr (Or.inr ⟨rfl, Or.inr (dvd_refl 2)⟩)
    · rw [normalizer_abelian_iff 2 1 1 (by decide) (Or.inr rfl)]
      rintro (h | ⟨_, h | ⟨k, hk⟩⟩) <;> omega
