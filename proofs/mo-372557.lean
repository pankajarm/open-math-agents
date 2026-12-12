import OMAStatements.S_mo_372557
import Mathlib
-- Credit: @pankajarm

namespace OMA.X120w3C
open Matrix OMA.S_mo_372557

variable {G k : Type} [AddCommGroup G] [Field k]

noncomputable def E (ε : Bicharacter G k) (g h : G) : k := (ε.toFun g h : k)

theorem E_ne (ε : Bicharacter G k) (g h : G) : E ε g h ≠ 0 := Units.ne_zero _

theorem E_add_l (ε : Bicharacter G k) (g g' h : G) : E ε (g + g') h = E ε g h * E ε g' h := by
  simp [E, ε.map_add_left]

theorem E_add_r (ε : Bicharacter G k) (g h h' : G) : E ε g (h + h') = E ε g h * E ε g h' := by
  simp [E, ε.map_add_right]

theorem E_sub_l (ε : Bicharacter G k) (g g' h : G) : E ε (g - g') h = E ε g h / E ε g' h := by
  rw [eq_div_iff (E_ne _ _ _), ← E_add_l, sub_add_cancel]

theorem E_sub_r (ε : Bicharacter G k) (g h h' : G) : E ε g (h - h') = E ε g h / E ε g h' := by
  rw [eq_div_iff (E_ne _ _ _), ← E_add_r, sub_add_cancel]

theorem E_skew (ε : Bicharacter G k) (hs : ε.IsSkewSymmetric) (g h : G) :
    E ε g h * E ε h g = 1 := by
  have := hs g h
  simp only [E]
  rw [← Units.val_mul, this, Units.val_one]

theorem part1 {n : ℕ} (gr : Fin n → G) (ε : Bicharacter G k)
    (τ : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k)
    (hτ : IsColorInvolution gr ε τ) (i j l : Fin n) :
    ε.toFun (gr i - gr j) (gr j - gr l) * ε.toFun (gr j - gr l) (gr i - gr j) = 1 := by
  obtain ⟨h1, h2, h3⟩ := hτ
  have hX : IsHomogeneous gr (gr i - gr j) (single i j (1 : k)) := by
    intro a b hab
    simp only [single_apply] at hab
    split_ifs at hab with h
    · obtain ⟨rfl, rfl⟩ := h; rfl
    · exact absurd rfl hab
  have hY : IsHomogeneous gr (gr j - gr l) (single j l (1 : k)) := by
    intro a b hab
    simp only [single_apply] at hab
    split_ifs at hab with h
    · obtain ⟨rfl, rfl⟩ := h; rfl
    · exact absurd rfl hab
  have e1 := h3 _ _ _ _ hX hY
  have e2 := h3 _ _ _ _ (h2 _ _ hY) (h2 _ _ hX)
  set X := single i j (1 : k)
  set Y := single j l (1 : k)
  have key : X * Y = ((ε.toFun (gr i - gr j) (gr j - gr l) : k) *
      (ε.toFun (gr j - gr l) (gr i - gr j) : k)) • (X * Y) := by
    calc X * Y = τ (τ (X * Y)) := (h1 _).symm
    _ = τ ((ε.toFun (gr i - gr j) (gr j - gr l) : k) • (τ Y * τ X)) := by rw [e1]
    _ = (ε.toFun (gr i - gr j) (gr j - gr l) : k) • τ (τ Y * τ X) := map_smul _ _ _
    _ = _ := by rw [e2, h1, h1, smul_smul]
  have hXY : X * Y = single i l 1 := by simp [X, Y]
  have := congrFun (congrFun key i) l
  rw [hXY] at this
  simp at this
  exact Units.ext (by push_cast; exact this.symm)


theorem E_sq (ε : Bicharacter G k) (hs : ε.IsSkewSymmetric) (g : G) : E ε g g * E ε g g = 1 :=
  E_skew ε hs g g

theorem E_pm (ε : Bicharacter G k) (hs : ε.IsSkewSymmetric) (g : G) :
    E ε g g = 1 ∨ E ε g g = -1 := by
  have h := E_sq ε hs g
  have : (E ε g g - 1) * (E ε g g + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · left; linear_combination h
  · right; linear_combination h

variable {n : ℕ}

noncomputable def sg (gr : Fin n → G) (ε : Bicharacter G k) (i j : Fin n) : k :=
  E ε (gr i) (gr j) * E ε (gr j) (gr j)

theorem sg_ne (gr : Fin n → G) (ε : Bicharacter G k) (i j : Fin n) : sg gr ε i j ≠ 0 :=
  mul_ne_zero (E_ne _ _ _) (E_ne _ _ _)

theorem invTwist_apply (gr : Fin n → G) (ε : Bicharacter G k) (X : Matrix (Fin n) (Fin n) k)
    (i j : Fin n) : invTwist gr ε X i j = (sg gr ε i j)⁻¹ * X i j := by
  change (((twistCoeff gr ε i j)⁻¹ : kˣ) : k) * X i j = _
  simp [sg, twistCoeff, E]

theorem invTwist_surj (gr : Fin n → G) (ε : Bicharacter G k) (Z : Matrix (Fin n) (Fin n) k) :
    (invTwist gr ε (Matrix.of fun i j => sg gr ε i j * Z j i))ᵀ = Z := by
  ext i j
  simp only [transpose_apply, invTwist_apply, of_apply]
  field_simp [sg_ne gr ε j i]

theorem mcm_apply (gr : Fin n → G) (ε : Bicharacter G k) (B : (Matrix (Fin n) (Fin n) k)ˣ)
    (X : Matrix (Fin n) (Fin n) k) :
    matrixColorMap gr ε B X = (B⁻¹ : (Matrix (Fin n) (Fin n) k)ˣ).val * (invTwist gr ε X)ᵀ * B.val :=
  rfl

theorem comm_scalar [NeZero n] (U Ui V Vi : Matrix (Fin n) (Fin n) k)
    (hV : V * Vi = 1) (hU : Ui * U = 1) (hU' : U * Ui = 1)
    (h : ∀ Z, Ui * Z * U = Vi * Z * V) : ∃ c : kˣ, V = (c : k) • U := by
  have hc : ∀ Z, (V * Ui) * Z = Z * (V * Ui) := by
    intro Z
    have := congrArg (fun W => V * W * Ui) (h Z)
    simp only [Matrix.mul_assoc] at this
    rw [hU', Matrix.mul_one, ← Matrix.mul_assoc V Vi, hV, Matrix.one_mul] at this
    simpa [Matrix.mul_assoc] using this
  obtain ⟨c, hcM⟩ := mem_range_scalar_of_commute_single (M := V * Ui)
    (fun i j _ => (hc (single i j 1)).symm)
  have hM : V * Ui = c • (1 : Matrix (Fin n) (Fin n) k) := by
    rw [← hcM]; simp [Matrix.scalar_apply, smul_one_eq_diagonal]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hM
    have : V * Ui * (U * Vi) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ui, hU, Matrix.one_mul, hV]
    rw [hM, Matrix.zero_mul] at this
    exact zero_ne_one this
  refine ⟨Units.mk0 c hc0, ?_⟩
  have : V = V * Ui * U := by rw [Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [this, hM]; simp

theorem part3 [NeZero n] (gr : Fin n → G) (ε : Bicharacter G k)
    (B₁ B₂ : (Matrix (Fin n) (Fin n) k)ˣ) :
    matrixColorMap gr ε B₁ = matrixColorMap gr ε B₂ ↔ ∃ c : kˣ, B₂.val = (c : k) • B₁.val := by
  constructor
  · intro h
    apply comm_scalar B₁.val (B₁⁻¹).val B₂.val (B₂⁻¹).val (by simp) (by simp) (by simp)
    intro Z
    have := LinearMap.congr_fun h (Matrix.of fun i j => sg gr ε i j * Z j i)
    rw [mcm_apply, mcm_apply, invTwist_surj] at this
    exact this
  · rintro ⟨c, hc⟩
    have hinv : (B₂⁻¹).val = ((c⁻¹ : kˣ) : k) • (B₁⁻¹).val := by
      symm
      apply left_inv_eq_right_inv (a := B₂.val)
      · rw [hc, Matrix.smul_mul]; simp
      · simp
    ext X : 1
    rw [mcm_apply, mcm_apply, hinv, hc]
    simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul]


open Classical in
noncomputable def Dg (gr : Fin n → G) (g : G) : Matrix (Fin n) (Fin n) k :=
  diagonal fun i => if gr i = g then 1 else 0

open Classical in
theorem gp_iff (gr : Fin n → G) (P : Matrix (Fin n) (Fin n) k) :
    IsGradingPreserving gr P ↔ ∀ g, P * Dg gr g = Dg gr g * P := by
  constructor
  · intro h g
    ext i j
    simp only [Dg, mul_diagonal, diagonal_mul]
    by_cases hP : P i j = 0
    · simp [hP]
    · have := h i j hP
      by_cases hj : gr j = g
      · have hi : gr i = g := by rw [this]; exact hj
        simp [hj, hi]
      · have hi : ¬ gr i = g := by rw [this]; exact hj
        simp [hj, hi]
  · intro h i j hP
    have := congrFun (congrFun (h (gr j)) i) j
    simp only [Dg, mul_diagonal, diagonal_mul] at this
    by_contra hne
    simp [hne] at this
    exact hP this

theorem gp_inv (gr : Fin n → G) (P : (Matrix (Fin n) (Fin n) k)ˣ)
    (hP : IsGradingPreserving gr P.val) : IsGradingPreserving gr (P⁻¹).val := by
  rw [gp_iff] at hP ⊢
  intro g
  have := congrArg (fun W => (P⁻¹).val * W * (P⁻¹).val) (hP g)
  simp only [Matrix.mul_assoc] at this
  simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at this
  rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at this
  exact this.symm

theorem sg_congr (gr : Fin n → G) (ε : Bicharacter G k) {i j a b : Fin n}
    (h1 : gr i = gr a) (h2 : gr j = gr b) : sg gr ε i j = sg gr ε a b := by
  simp [sg, h1, h2]

theorem invTwist_conj (gr : Fin n → G) (ε : Bicharacter G k) (P Q X : Matrix (Fin n) (Fin n) k)
    (hP : IsGradingPreserving gr P) (hQ : IsGradingPreserving gr Q) :
    invTwist gr ε (P * X * Q) = P * invTwist gr ε X * Q := by
  ext i j
  simp only [invTwist_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : P i a = 0
  · simp [ha]
  by_cases hb : Q b j = 0
  · simp [hb]
  rw [sg_congr gr ε (hP i a ha) (hQ b j hb).symm]
  ring

theorem part4 [NeZero n] (gr : Fin n → G) (ε : Bicharacter G k)
    (B₁ B₂ : (Matrix (Fin n) (Fin n) k)ˣ) :
    (∃ P : (Matrix (Fin n) (Fin n) k)ˣ,
        IsGradingPreserving gr P.val ∧
        ∀ X, matrixColorMap gr ε B₂ (P.val * X * (P⁻¹).val) =
          P.val * matrixColorMap gr ε B₁ X * (P⁻¹).val) ↔
      (∃ (P : (Matrix (Fin n) (Fin n) k)ˣ) (c : kˣ),
        IsGradingPreserving gr P.val ∧
        B₂.val = (c : k) • ((P⁻¹).valᵀ * B₁.val * (P⁻¹).val)) := by
  constructor
  · rintro ⟨P, hP, h⟩
    have hPi := gp_inv gr P hP
    obtain ⟨c, hc⟩ := comm_scalar (B₁.val * (P⁻¹).val) (P.val * (B₁⁻¹).val)
      (P.valᵀ * B₂.val) ((B₂⁻¹).val * (P⁻¹).valᵀ)
      (by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc B₂.val, Units.mul_inv, Matrix.one_mul,
          ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one])
      (by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B₁⁻¹).val, Units.inv_mul, Matrix.one_mul,
          Units.mul_inv])
      (by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P⁻¹).val, Units.inv_mul, Matrix.one_mul,
          Units.mul_inv])
      (by
        intro Z
        have := h (Matrix.of fun i j => sg gr ε i j * Z j i)
        rw [mcm_apply, mcm_apply, invTwist_conj gr ε _ _ _ hP hPi, invTwist_surj] at this
        rw [Matrix.transpose_mul, Matrix.transpose_mul, invTwist_surj] at this
        simp only [Matrix.mul_assoc] at this ⊢
        exact this.symm)
    refine ⟨P, c, hP, ?_⟩
    have := congrArg (fun W => (P⁻¹).valᵀ * W) hc
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
      Matrix.one_mul] at this
    rw [this, Matrix.mul_smul, Matrix.mul_assoc]
  · rintro ⟨P, c, hP, hc⟩
    refine ⟨P, hP, fun X => ?_⟩
    have hPi := gp_inv gr P hP
    have hPP : ∀ W : Matrix (Fin n) (Fin n) k, P.valᵀ * ((P⁻¹).valᵀ * W) = W := by
      intro W
      rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, Units.inv_mul P, Matrix.transpose_one,
        Matrix.one_mul]
    have hinv : (B₂⁻¹).val = ((c⁻¹ : kˣ) : k) • (P.val * (B₁⁻¹).val * P.valᵀ) := by
      symm
      apply left_inv_eq_right_inv (a := B₂.val)
      · rw [hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        simp only [Matrix.mul_assoc, hPP, Units.inv_mul_cancel_left, Units.mul_inv]
        simp
      · simp
    rw [mcm_apply, mcm_apply, invTwist_conj gr ε _ _ _ hP hPi, hinv, hc]
    rw [Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hPP]
    simp


theorem cocyc (ε : Bicharacter G k) (hs : ε.IsSkewSymmetric) (a b c : G) :
    E ε a b * E ε b b * (E ε b c * E ε c c) = E ε (a - b) (b - c) * (E ε a c * E ε c c) := by
  rw [E_sub_l, E_sub_r, E_sub_r]
  have := E_ne ε a c; have := E_ne ε b c; have := E_ne ε b b
  rcases E_pm ε hs b with h | h <;> rw [h] <;> field_simp <;> ring

theorem nu_id (ε : Bicharacter G k) (hs : ε.IsSkewSymmetric) (a b d : G) :
    E ε a d * E ε a a = (E ε a b * E ε b b) * (E ε (d - b) (d - a) * E ε (d - a) (d - a)) *
      (E ε b d * E ε b b) := by
  rw [E_sub_l, E_sub_r, E_sub_r, E_sub_l, E_sub_r, E_sub_r]
  have h1 := E_skew ε hs d a
  have h2 := E_skew ε hs b a
  rw [eq_inv_of_mul_eq_one_left h1, eq_inv_of_mul_eq_one_left h2]
  have := E_ne ε a d; have := E_ne ε b d; have := E_ne ε a b; have := E_ne ε a a
  rcases E_pm ε hs b with h | h <;> rw [h] <;>
  rcases E_pm ε hs d with h' | h' <;> rw [h'] <;>
  rcases E_pm ε hs a with h'' | h'' <;> rw [h''] <;> field_simp <;> ring

theorem nu_prod (ε : Bicharacter G k) (hs : ε.IsSkewSymmetric) (a b : G) :
    (E ε a (a + b) * E ε a a) * (E ε b (a + b) * E ε b b) = 1 := by
  rw [E_add_r, E_add_r]
  have h2 := E_skew ε hs a b
  have ha := E_sq ε hs a
  have hb := E_sq ε hs b
  linear_combination (E ε a a * E ε a a * E ε b b * E ε b b) * h2 + (E ε b b * E ε b b) * ha + hb

theorem twist_mul (gr : Fin n → G) (ε : Bicharacter G k) (hs : ε.IsSkewSymmetric)
    (g h : G) (X Y : Matrix (Fin n) (Fin n) k)
    (hX : IsHomogeneous gr g X) (hY : IsHomogeneous gr h Y) :
    invTwist gr ε (X * Y) = (ε.toFun g h : k) • (invTwist gr ε X * invTwist gr ε Y) := by
  ext i l
  simp only [invTwist_apply, Matrix.mul_apply, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hx : X i j = 0
  · simp [hx]
  by_cases hy : Y j l = 0
  · simp [hy]
  have e1 := hX i j hx
  have e2 := hY j l hy
  subst e1 e2
  have hc : sg gr ε i j * sg gr ε j l = E ε (gr i - gr j) (gr j - gr l) * sg gr ε i l :=
    cocyc ε hs (gr i) (gr j) (gr l)
  have hR := E_ne ε (gr i - gr j) (gr j - gr l)
  change _ = E ε _ _ * _
  calc (sg gr ε i l)⁻¹ * (X i j * Y j l)
      = (E ε (gr i - gr j) (gr j - gr l) * sg gr ε i l)⁻¹ * E ε (gr i - gr j) (gr j - gr l) *
          (X i j * Y j l) := by field_simp
    _ = (sg gr ε i j * sg gr ε j l)⁻¹ * E ε (gr i - gr j) (gr j - gr l) * (X i j * Y j l) := by
          rw [hc]
    _ = _ := by ring

open Classical in
theorem fh_iff (gr : Fin n → G) (d : G) (B : Matrix (Fin n) (Fin n) k) :
    IsFormHomogeneous gr d B ↔ ∀ g, B * Dg gr g = Dg gr (d - g) * B := by
  constructor
  · intro h g
    ext i j
    simp only [Dg, mul_diagonal, diagonal_mul]
    by_cases hB : B i j = 0
    · simp [hB]
    · have := h i j hB
      have : (gr j = g) ↔ (gr i = d - g) := by
        constructor
        · intro e; rw [← e]; exact eq_sub_of_add_eq this
        · intro e; rw [eq_sub_of_add_eq' this, e]; abel
      by_cases hj : gr j = g
      · simp [hj, this.1 hj]
      · have hi : ¬ gr i = d - g := fun e => hj (this.2 e)
        simp [hj, hi]
  · intro h i j hB
    have := congrFun (congrFun (h (gr j)) i) j
    simp only [Dg, mul_diagonal, diagonal_mul] at this
    by_contra hne
    have hi : ¬ gr i = d - gr j := fun e => hne (by rw [e]; abel)
    simp [hi] at this
    exact hB this

theorem fh_inv (gr : Fin n → G) (d : G) (B : (Matrix (Fin n) (Fin n) k)ˣ)
    (hB : IsFormHomogeneous gr d B.val) : IsFormHomogeneous gr d (B⁻¹).val := by
  rw [fh_iff] at hB ⊢
  intro g
  have := congrArg (fun W => (B⁻¹).val * W * (B⁻¹).val) (hB (d - g))
  simp only [Matrix.mul_assoc] at this
  simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at this
  rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, sub_sub_cancel] at this
  exact this.symm

noncomputable def sg' (gr : Fin n → G) (ε : Bicharacter G k) (d : G) (a b : Fin n) : k :=
  E ε (d - gr a) (d - gr b) * E ε (d - gr b) (d - gr b)

theorem conj_twist (gr : Fin n → G) (ε : Bicharacter G k) (d : G) (B : (Matrix (Fin n) (Fin n) k)ˣ)
    (hB : IsFormHomogeneous gr d B.val) (W : Matrix (Fin n) (Fin n) k) :
    invTwist gr ε ((B⁻¹).val * W * B.val) =
      (B⁻¹).val * (Matrix.of fun a b => (sg' gr ε d a b)⁻¹ * W a b) * B.val := by
  have hBi := fh_inv gr d B hB
  ext i j
  simp only [invTwist_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, of_apply]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : (B⁻¹).val i a = 0
  · simp [ha]
  by_cases hb : B.val b j = 0
  · simp [hb]
  have e1 : gr i = d - gr a := eq_sub_of_add_eq (hBi i a ha)
  have e2 : gr j = d - gr b := eq_sub_of_add_eq' (hB b j hb)
  have : sg gr ε i j = sg' gr ε d a b := by simp [sg, sg', e1, e2]
  rw [this]
  ring

noncomputable def nu (gr : Fin n → G) (ε : Bicharacter G k) (d : G) (i : Fin n) : k :=
  E ε (gr i) d * E ε (gr i) (gr i)

theorem nu_ne (gr : Fin n → G) (ε : Bicharacter G k) (d : G) (i : Fin n) : nu gr ε d i ≠ 0 :=
  mul_ne_zero (E_ne _ _ _) (E_ne _ _ _)

theorem T2 (gr : Fin n → G) (ε : Bicharacter G k) (hs : ε.IsSkewSymmetric) (d : G)
    (B : (Matrix (Fin n) (Fin n) k)ˣ) (hB : IsFormHomogeneous gr d B.val)
    (X : Matrix (Fin n) (Fin n) k) :
    matrixColorMap gr ε B (matrixColorMap gr ε B X) =
      ((B⁻¹).val * B.valᵀ) *
        (diagonal (fun i => (nu gr ε d i)⁻¹) * X * diagonal (nu gr ε d)) *
        ((B⁻¹).valᵀ * B.val) := by
  rw [mcm_apply, mcm_apply, conj_twist gr ε d B hB]
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  have key : (Matrix.of fun a b => (sg' gr ε d a b)⁻¹ * (invTwist gr ε X)ᵀ a b)ᵀ =
      diagonal (fun i => (nu gr ε d i)⁻¹) * X * diagonal (nu gr ε d) := by
    ext i j
    simp only [transpose_apply, of_apply, invTwist_apply, mul_diagonal, diagonal_mul]
    have h := nu_id ε hs (gr i) (gr j) d
    have := E_ne ε (gr i) (gr j); have := E_ne ε (gr j) (gr j); have := E_ne ε (d - gr j) (d - gr i)
    have := E_ne ε (d - gr i) (d - gr i); have := E_ne ε (gr i) d; have := E_ne ε (gr i) (gr i)
    have := E_ne ε (gr j) d
    simp only [sg, sg', nu] at *
    field_simp
    linear_combination (X i j) * h
  rw [key]
  simp only [Matrix.mul_assoc]


theorem mcm_homog (gr : Fin n → G) (ε : Bicharacter G k) (d : G) (B : (Matrix (Fin n) (Fin n) k)ˣ)
    (hB : IsFormHomogeneous gr d B.val) (h : G) (X : Matrix (Fin n) (Fin n) k)
    (hX : IsHomogeneous gr h X) : IsHomogeneous gr h (matrixColorMap gr ε B X) := by
  have hBi := fh_inv gr d B hB
  intro a b hab
  rw [mcm_apply, Matrix.mul_apply] at hab
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
  have hq1 : ((B⁻¹).val * (invTwist gr ε X)ᵀ) a q ≠ 0 := left_ne_zero_of_mul hq
  have hq2 : B.val q b ≠ 0 := right_ne_zero_of_mul hq
  rw [Matrix.mul_apply] at hq1
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq1
  have hp1 : (B⁻¹).val a p ≠ 0 := left_ne_zero_of_mul hp
  have hp2 : (invTwist gr ε X)ᵀ p q ≠ 0 := right_ne_zero_of_mul hp
  rw [transpose_apply, invTwist_apply] at hp2
  have hx : X q p ≠ 0 := right_ne_zero_of_mul hp2
  have e1 := hBi a p hp1
  have e2 := hB q b hq2
  have e3 := hX q p hx
  have : gr a - gr b = (gr a + gr p) - (gr q + gr b) + (gr q - gr p) := by abel
  rw [this, e1, e2, e3]; abel

theorem part2_back (gr : Fin n → G) (ε : Bicharacter G k) (hs : ε.IsSkewSymmetric)
    (B : (Matrix (Fin n) (Fin n) k)ˣ) (d : G) (lam : k) (hlam : lam ^ 2 = 1)
    (hB : IsFormHomogeneous gr d B.val) (hC : IsColorSymmetric gr ε d lam B.val) :
    IsColorInvolution gr ε (matrixColorMap gr ε B) := by
  have hl0 : lam ≠ 0 := by rintro rfl; simp at hlam
  refine ⟨fun X => ?_, fun h X hX => mcm_homog gr ε d B hB h X hX, fun g h X Y hX hY => ?_⟩
  · rw [T2 gr ε hs d B hB]
    have hBt : B.valᵀ = lam • (B.val * diagonal (nu gr ε d)) := by
      ext i j
      simp only [transpose_apply, Matrix.smul_apply, mul_diagonal, smul_eq_mul, hC i j, nu, E]
      ring
    have hN : (B⁻¹).val * B.valᵀ = lam • diagonal (nu gr ε d) := by
      rw [hBt, Matrix.mul_smul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    have hNi : (B⁻¹).valᵀ * B.val = lam⁻¹ • diagonal (fun i => (nu gr ε d i)⁻¹) := by
      apply left_inv_eq_right_inv (a := (B⁻¹).val * B.valᵀ)
      · rw [Matrix.mul_assoc, ← Matrix.mul_assoc B.val, Units.mul_inv, Matrix.one_mul,
          ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      · rw [hN, Matrix.smul_mul, Matrix.mul_smul, smul_smul, diagonal_mul_diagonal]
        ext i j
        simp only [Matrix.smul_apply, diagonal_apply, one_apply, smul_eq_mul]
        have := nu_ne gr ε d i
        split_ifs <;> field_simp
    rw [hN, hNi]
    ext i j
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, mul_diagonal, diagonal_mul,
      smul_eq_mul]
    have := nu_ne gr ε d i; have := nu_ne gr ε d j
    field_simp
  · rw [mcm_apply, mcm_apply, mcm_apply, twist_mul gr ε hs g h X Y hX hY]
    rw [Matrix.transpose_smul, Matrix.transpose_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Units.mul_inv_cancel_left]


theorem hom_single (gr : Fin n → G) (i j : Fin n) :
    IsHomogeneous gr (gr i - gr j) (single i j (1 : k)) := by
  intro a b hab
  simp only [single_apply] at hab
  split_ifs at hab with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · exact absurd rfl hab

theorem invTwist_single (gr : Fin n → G) (ε : Bicharacter G k) (i j : Fin n) :
    invTwist gr ε (single i j 1) = (sg gr ε i j)⁻¹ • single i j (1 : k) := by
  ext a b
  rw [invTwist_apply]
  simp only [single_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · simp

theorem conj_single_apply (Bi B : Matrix (Fin n) (Fin n) k) (i j a b : Fin n) :
    (Bi * single j i (1 : k) * B : Matrix (Fin n) (Fin n) k) a b = Bi a j * B i b := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, single_apply, mul_ite, mul_one, mul_zero]
  simp only [ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul]

theorem mcm_single (gr : Fin n → G) (ε : Bicharacter G k) (B : (Matrix (Fin n) (Fin n) k)ˣ)
    (i j : Fin n) : matrixColorMap gr ε B (single i j 1) =
      (sg gr ε i j)⁻¹ • ((B⁻¹).val * single j i 1 * B.val) := by
  rw [mcm_apply, invTwist_single, transpose_smul, transpose_single, Matrix.mul_smul,
    Matrix.smul_mul]

theorem lin_ext_single (f g : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k)
    (h : ∀ i j, f (single i j 1) = g (single i j 1)) : f = g := by
  ext X : 1
  rw [matrix_eq_sum_single X]
  have e : ∀ i j, single i j (X i j) = X i j • single i j (1 : k) := by
    intro i j; rw [smul_single, smul_eq_mul, mul_one]
  simp only [e, map_sum, map_smul, h]


theorem skolem [NeZero n] (F : Fin n → Fin n → Matrix (Fin n) (Fin n) k)
    (hF : ∀ i j l m, F i j * F l m = if j = l then F i m else 0) (h0 : F 0 0 ≠ 0) :
    ∃ C : Matrix (Fin n) (Fin n) k, IsUnit C ∧ ∀ i j, F i j * C = C * single i j 1 := by
  have hw : ∃ w, F 0 0 *ᵥ w ≠ 0 := by
    by_contra hc
    push Not at hc
    apply h0
    ext a b
    have := congrFun (hc (Pi.single b 1)) a
    simpa [mulVec_single] using this
  obtain ⟨w, hw⟩ := hw
  set v := F 0 0 *ᵥ w with hvdef
  have hv : F 0 0 *ᵥ v = v := by
    rw [hvdef, mulVec_mulVec, hF]; simp
  let C : Matrix (Fin n) (Fin n) k := Matrix.of fun a l => (F l 0 *ᵥ v) a
  have hFC : ∀ i j, F i j * C = C * single i j 1 := by
    intro i j
    ext a l
    have lhs : (F i j * C) a l = ((F i j * F l 0) *ᵥ v) a := by
      rw [← mulVec_mulVec]
      simp [Matrix.mul_apply, C, Matrix.mulVec, dotProduct]
    rw [lhs, hF]
    simp only [Matrix.mul_apply, single_apply, C, of_apply, mul_ite, mul_one, mul_zero, ite_and]
    by_cases hjl : j = l
    · subst hjl; simp
    · simp [hjl, Ne.symm hjl]
  refine ⟨C, ?_, hFC⟩
  rw [← mulVec_injective_iff_isUnit]
  intro x y hxy
  have hz : C *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  ext m
  have e1 := hFC 0 m
  have e2 : (F 0 m * C) *ᵥ (x - y) = 0 := by rw [← mulVec_mulVec, hz, mulVec_zero]
  rw [e1] at e2
  have e3 : (C * single 0 m 1) *ᵥ (x - y) = (x m - y m) • v := by
    ext b
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, single_apply, mul_ite, mul_one,
      mul_zero, ite_and, C, of_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    have hvb := congrFun hv b
    simp only [Matrix.mulVec, dotProduct] at hvb
    simp [hvb, mul_comm]
  rw [e3] at e2
  rcases smul_eq_zero.1 e2 with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hw


theorem part2_fwd [NeZero n] (gr : Fin n → G) (ε : Bicharacter G k) (hs : ε.IsSkewSymmetric)
    (τ : Matrix (Fin n) (Fin n) k →ₗ[k] Matrix (Fin n) (Fin n) k)
    (hτ : IsColorInvolution gr ε τ) :
    ∃ (B : (Matrix (Fin n) (Fin n) k)ˣ) (d : G) (lam : k),
      lam ^ 2 = 1 ∧ IsFormHomogeneous gr d B.val ∧ IsColorSymmetric gr ε d lam B.val ∧
      τ = matrixColorMap gr ε B := by
  obtain ⟨h1, h2, h3⟩ := hτ
  let F : Fin n → Fin n → Matrix (Fin n) (Fin n) k :=
    fun i j => sg gr ε i j • (τ (single i j 1))ᵀ
  have hF : ∀ i j l m, F i j * F l m = if j = l then F i m else 0 := by
    intro i j l m
    simp only [F, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.transpose_mul]
    have e := h3 _ _ _ _ (hom_single gr i j) (hom_single gr l m)
    have e' : τ (single l m 1) * τ (single i j 1) =
        ((ε.toFun (gr i - gr j) (gr l - gr m))⁻¹ : kˣ).val • τ (single i j 1 * single l m 1) := by
      rw [e, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [e']
    split_ifs with hjl
    · subst hjl
      rw [single_mul_single_same, mul_one, transpose_smul, smul_smul]
      congr 1
      have hc : sg gr ε i j * sg gr ε j m = E ε (gr i - gr j) (gr j - gr m) * sg gr ε i m :=
        cocyc ε hs (gr i) (gr j) (gr m)
      have hR := E_ne ε (gr i - gr j) (gr j - gr m)
      rw [Units.val_inv_eq_inv_val]
      change sg gr ε j m * sg gr ε i j * (E ε _ _)⁻¹ = _
      rw [mul_comm (sg gr ε j m), hc]; field_simp
    · rw [single_mul_single_of_ne (h := hjl), map_zero, smul_zero, transpose_zero, smul_zero]
  have hτ0 : τ (single 0 0 1) ≠ 0 := by
    intro h
    have := h1 (single 0 0 1)
    rw [h, map_zero] at this
    have := congrFun (congrFun this 0) 0
    simp at this
  have hF0 : F 0 0 ≠ 0 := by
    simp only [F]
    exact smul_ne_zero (sg_ne gr ε 0 0) (fun h => hτ0 (by simpa using congrArg transpose h))
  obtain ⟨C, hCu, hFC⟩ := skolem F hF hF0
  set Cu := hCu.unit
  have hC1 : C * (Cu⁻¹).val = 1 := by
    have := Cu.mul_inv; simpa [Cu] using this
  have hC2 : (Cu⁻¹).val * C = 1 := by
    have := Cu.inv_mul; simpa [Cu] using this
  let Bu : (Matrix (Fin n) (Fin n) k)ˣ :=
    ⟨Cᵀ, (Cu⁻¹).valᵀ, by rw [← transpose_mul, hC2, transpose_one],
      by rw [← transpose_mul, hC1, transpose_one]⟩
  have hBi : (Bu⁻¹).val = (Cu⁻¹).valᵀ := rfl
  have hBv : Bu.val = Cᵀ := rfl
  have hτB : τ = matrixColorMap gr ε Bu := by
    apply lin_ext_single
    intro i j
    rw [mcm_single, hBi, hBv]
    have hFij : F i j = C * single i j 1 * (Cu⁻¹).val := by
      rw [← hFC, Matrix.mul_assoc, hC1, Matrix.mul_one]
    have : τ (single i j 1) = (sg gr ε i j)⁻¹ • (F i j)ᵀ := by
      simp only [F, transpose_smul, transpose_transpose, smul_smul]
      rw [inv_mul_cancel₀ (sg_ne gr ε i j), one_smul]
    rw [this, hFij, transpose_mul, transpose_mul, transpose_single, Matrix.mul_assoc]
  refine ⟨Bu, ?_⟩
  -- form homogeneity
  have hBi0 : (Bu⁻¹).val ≠ 0 := by
    intro h
    have := Bu.inv_mul
    rw [h, Matrix.zero_mul] at this
    exact zero_ne_one this
  obtain ⟨a0, j0, ha0⟩ : ∃ a j, (Bu⁻¹).val a j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hBi0 (Matrix.ext hc)
  have hfh : IsFormHomogeneous gr (gr a0 + gr j0) Bu.val := by
    intro i b hib
    have hh := h2 _ _ (hom_single gr i j0)
    rw [hτB, mcm_single] at hh
    have := hh a0 b (by
      rw [Matrix.smul_apply, conj_single_apply, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero (sg_ne gr ε i j0)) (mul_ne_zero ha0 hib))
    exact (sub_eq_sub_iff_add_eq_add.mp this).symm
  set d := gr a0 + gr j0
  refine ⟨d, ?_⟩
  -- color symmetry
  have hT : ∀ X, X = ((Bu⁻¹).val * Bu.valᵀ) *
      (diagonal (fun i => (nu gr ε d i)⁻¹) * X * diagonal (nu gr ε d)) *
      ((Bu⁻¹).valᵀ * Bu.val) := by
    intro X
    rw [← T2 gr ε hs d Bu hfh, ← hτB, h1]
  set N := (Bu⁻¹).val * Bu.valᵀ
  set Ni := (Bu⁻¹).valᵀ * Bu.val
  have hNiN : Ni * N = 1 := by
    simp only [Ni, N]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Bu.val, Units.mul_inv, Matrix.one_mul,
      ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have hDD : diagonal (nu gr ε d) * diagonal (fun i => (nu gr ε d i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (nu_ne gr ε d i)
  obtain ⟨c, hc⟩ := comm_scalar (1 : Matrix (Fin n) (Fin n) k) 1
    (diagonal (nu gr ε d) * Ni) (N * diagonal (fun i => (nu gr ε d i)⁻¹))
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ni, hNiN, Matrix.one_mul, hDD])
    (by simp) (by simp)
    (by intro Z; rw [Matrix.one_mul, Matrix.mul_one]; conv_lhs => rw [hT Z]
        simp only [Matrix.mul_assoc])
  have hN : N = ((c⁻¹ : kˣ) : k) • diagonal (nu gr ε d) := by
    have := congrArg (fun W => W * N) hc
    simp only [Matrix.mul_assoc, hNiN, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at this
    rw [this, smul_smul]; simp
  have hBt : Bu.valᵀ = ((c⁻¹ : kˣ) : k) • (Bu.val * diagonal (nu gr ε d)) := by
    have : Bu.valᵀ = Bu.val * N := by
      simp only [N]; rw [Units.mul_inv_cancel_left]
    rw [this, hN, Matrix.mul_smul]
  have hcs : IsColorSymmetric gr ε d ((c⁻¹ : kˣ) : k) Bu.val := by
    intro i j
    have := congrFun (congrFun hBt i) j
    simp only [transpose_apply, Matrix.smul_apply, mul_diagonal, smul_eq_mul, nu, E] at this
    rw [this]; ring
  refine ⟨((c⁻¹ : kˣ) : k), ?_, hfh, hcs, hτB⟩
  -- lam ^ 2 = 1
  have hB0 : Bu.val ≠ 0 := by
    intro h
    have := Bu.mul_inv
    rw [h, Matrix.zero_mul] at this
    exact zero_ne_one this
  obtain ⟨i, j, hij⟩ : ∃ i j, Bu.val i j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hB0 (Matrix.ext hc)
  have e1 := hcs i j
  have e2 := hcs j i
  have hd := hfh i j hij
  have hp := nu_prod ε hs (gr i) (gr j)
  rw [hd] at hp
  have : Bu.val i j * (((c⁻¹ : kˣ) : k) ^ 2 * ((E ε (gr i) d * E ε (gr i) (gr i)) *
      (E ε (gr j) d * E ε (gr j) (gr j))) - 1) = 0 := by
    simp only [E] at hp ⊢
    rw [e1] at e2
    linear_combination -e2
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hij
  · rw [hp, mul_one] at h; exact sub_eq_zero.1 h

end OMA.X120w3C

theorem OMA.solution : type_of% @OMA.S_mo_372557.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G k _ _ n _ gr ε τ hτ i j l
    exact OMA.X120w3C.part1 gr ε τ hτ i j l
  · intro G k _ _ n _ gr ε hs τ
    refine ⟨OMA.X120w3C.part2_fwd gr ε hs τ, ?_⟩
    rintro ⟨B, d, lam, h1, h2, h3, rfl⟩
    exact OMA.X120w3C.part2_back gr ε hs B d lam h1 h2 h3
  · intro G k _ _ n _ gr ε B₁ B₂
    exact OMA.X120w3C.part3 gr ε B₁ B₂
  · intro G k _ _ n _ gr ε B₁ B₂
    exact OMA.X120w3C.part4 gr ε B₁ B₂
