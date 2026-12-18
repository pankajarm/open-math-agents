import OMAStatements.S_mo_178061

namespace OMA.S_mo_178061_Proof

open OMA.S_mo_178061

/-! ### Part 1: Free involution parity theorem -/

private lemma sumFin_congr {m : Nat} (F G : Fin m → Int) (h : ∀ i, F i = G i) :
    sumFin F = sumFin G := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumFin
    rw [h 0, ih _ _ (fun i => h i.succ)]

private lemma sumFin_zero {m : Nat} (F : Fin m → Int) (h : ∀ i, F i = 0) :
    sumFin F = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumFin
    rw [h 0, ih _ (fun i => h i.succ)]
    rfl

private lemma sumFin_add {m : Nat} (F G : Fin m → Int) :
    sumFin (fun i => F i + G i) = sumFin F + sumFin G := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumFin
    dsimp only
    rw [ih]
    omega

private lemma sumFin_neg {m : Nat} (F : Fin m → Int) :
    sumFin (fun i => -F i) = -sumFin F := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumFin
    dsimp only
    rw [ih]
    omega

private lemma sumFin_delta {m : Nat} (j : Fin m) (F : Fin m → Int) :
    sumFin (fun i => if i = j then F i else 0) = F j := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    unfold sumFin
    dsimp only
    by_cases hj : j = 0
    · subst hj
      rw [if_pos rfl]
      have hz : sumFin (fun i : Fin m => if i.succ = 0 then F i.succ else 0) = 0 := by
        apply sumFin_zero
        intro i
        have hne : i.succ ≠ 0 := by
          intro h; have h1 : i.val + 1 = 0 := congrArg Fin.val h; omega
        rw [if_neg hne]
      rw [hz, Int.add_zero]
    · rw [if_neg (Ne.symm hj), Int.zero_add]
      have hjpos : 0 < j.val := by
        by_cases h0 : 0 < j.val
        · exact h0
        · exfalso; apply hj; exact Fin.ext (show j.val = 0 by omega)
      let j' : Fin m := ⟨j.val - 1, by omega⟩
      have hj_eq : j'.succ = j := Fin.ext (show (j.val - 1) + 1 = j.val by omega)
      have hcongr : sumFin (fun i : Fin m => if i.succ = j then F i.succ else 0) =
          sumFin (fun i : Fin m => if i = j' then F i.succ else 0) := by
        apply sumFin_congr
        intro i
        by_cases hi : i = j'
        · subst hi; rw [if_pos rfl, if_pos hj_eq]
        · have hne : i.succ ≠ j := by
            intro h; apply hi
            have h1 : i.val + 1 = j.val := congrArg Fin.val h
            exact Fin.ext (show i.val = j.val - 1 by omega)
          rw [if_neg hi, if_neg hne]
      rw [hcongr, ih j', hj_eq]

private lemma sumFin_involution {m : Nat} (σ : Fin m → Fin m) (hinv : ∀ i, σ (σ i) = i)
    (F : Fin m → Int) : sumFin (fun i => F (σ i)) = sumFin F := by
  have hstep : ∀ k : Nat, k ≤ m →
      sumFin (fun i : Fin m => if i.val < k then F (σ i) else 0) =
      sumFin (fun i : Fin m => if (σ i).val < k then F i else 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [sumFin_zero _ (fun i => by rw [if_neg (by omega)]),
          sumFin_zero _ (fun i => by rw [if_neg (by omega)])]
    | succ k ih =>
      intro hk
      let j : Fin m := ⟨k, hk⟩
      have hlhs : sumFin (fun i : Fin m => if i.val < k + 1 then F (σ i) else 0) =
          sumFin (fun i : Fin m => if i.val < k then F (σ i) else 0) +
          sumFin (fun i : Fin m => if i = j then F (σ i) else 0) := by
        rw [← sumFin_add]
        apply sumFin_congr
        intro i
        by_cases h1 : i.val < k
        · have hne : i ≠ j := by intro h; have h2 : i.val = k := congrArg Fin.val h; omega
          rw [if_pos (by omega), if_pos h1, if_neg hne, Int.add_zero]
        · by_cases h2 : i = j
          · subst h2; rw [if_pos (by dsimp [j]; omega), if_neg h1, if_pos rfl, Int.zero_add]
          · have hgt : ¬ i.val < k + 1 := by
              intro hlt; apply h2; exact Fin.ext (show i.val = k by omega)
            rw [if_neg hgt, if_neg h1, if_neg h2, Int.add_zero]
      have hrhs : sumFin (fun i : Fin m => if (σ i).val < k + 1 then F i else 0) =
          sumFin (fun i : Fin m => if (σ i).val < k then F i else 0) +
          sumFin (fun i : Fin m => if i = σ j then F i else 0) := by
        rw [← sumFin_add]
        apply sumFin_congr
        intro i
        by_cases h1 : (σ i).val < k
        · have hne : i ≠ σ j := by
            intro h; subst h; rw [hinv] at h1; dsimp [j] at h1; omega
          rw [if_pos (by omega), if_pos h1, if_neg hne, Int.add_zero]
        · by_cases h2 : i = σ j
          · subst h2; rw [hinv] at h1; rw [hinv, if_pos (by dsimp [j]; omega), if_neg h1, if_pos rfl, Int.zero_add]
          · have hgt : ¬ (σ i).val < k + 1 := by
              intro hlt; apply h2
              have hσ : σ i = j := Fin.ext (show (σ i).val = k by omega)
              rw [← hinv i, hσ]
            rw [if_neg hgt, if_neg h1, if_neg h2, Int.add_zero]
      rw [hlhs, hrhs, ih (by omega), sumFin_delta j, sumFin_delta (σ j)]
  have hm := hstep m (Nat.le_refl m)
  have hL : sumFin (fun i : Fin m => if i.val < m then F (σ i) else 0) =
      sumFin (fun i => F (σ i)) := sumFin_congr _ _ (fun i => by rw [if_pos i.isLt])
  have hR : sumFin (fun i : Fin m => if (σ i).val < m then F i else 0) =
      sumFin F := sumFin_congr _ _ (fun i => by rw [if_pos (σ i).isLt])
  exact hL.symm.trans (hm.trans hR)

private lemma part1 (m : Nat) (σ : Fin m → Fin m) (D : Fin m → Int)
    (hinv : ∀ i, σ (σ i) = i) (hfree : ∀ i, σ i ≠ i) (hD : ∀ i, D (σ i) = D i) :
    ∃ k : Int, sumFin D = 2 * k := by
  let Dlt : Fin m → Int := fun i => if i.val < (σ i).val then D i else 0
  let Dgt : Fin m → Int := fun i => if (σ i).val < i.val then D i else 0
  have hsplit : sumFin D = sumFin Dlt + sumFin Dgt := by
    rw [← sumFin_add]
    apply sumFin_congr
    intro i
    dsimp [Dlt, Dgt]
    have hne : i.val ≠ (σ i).val := fun h => hfree i (Fin.ext h.symm)
    by_cases hlt : i.val < (σ i).val
    · rw [if_pos hlt, if_neg (by omega), Int.add_zero]
    · rw [if_neg hlt, if_pos (by omega), Int.zero_add]
  have heq : sumFin Dgt = sumFin Dlt := by
    rw [← sumFin_involution σ hinv Dgt]
    apply sumFin_congr
    intro i
    dsimp [Dlt, Dgt]
    rw [hinv i, hD i]
  refine ⟨sumFin Dlt, ?_⟩
  rw [hsplit, heq]
  omega

/-! ### Part 2: Linear equivalence preserves degree -/

private lemma part2 (m : Nat) (P : (Fin m → Int) → Prop)
    (h0 : P (fun _ => 0))
    (hadd : ∀ A B, P A → P B → P (divAdd A B))
    (hneg : ∀ A, P A → P (divNeg A))
    (hdeg : ∀ A, P A → sumFin A = 0) :
    (∀ D, LinEquiv P D D) ∧
    (∀ D₁ D₂, LinEquiv P D₁ D₂ → LinEquiv P D₂ D₁) ∧
    (∀ D₁ D₂ D₃, LinEquiv P D₁ D₂ → LinEquiv P D₂ D₃ → LinEquiv P D₁ D₃) ∧
    (∀ D₁ D₂, LinEquiv P D₁ D₂ → sumFin D₁ = sumFin D₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D
    unfold LinEquiv
    have : divAdd D (divNeg D) = fun _ => 0 := funext fun i => by unfold divAdd divNeg; omega
    rw [this]; exact h0
  · intro D₁ D₂ h12
    unfold LinEquiv at h12 ⊢
    have : divAdd D₂ (divNeg D₁) = divNeg (divAdd D₁ (divNeg D₂)) :=
      funext fun i => by unfold divAdd divNeg; dsimp only; omega
    rw [this]; exact hneg _ h12
  · intro D₁ D₂ D₃ h12 h23
    unfold LinEquiv at h12 h23 ⊢
    have : divAdd D₁ (divNeg D₃) = divAdd (divAdd D₁ (divNeg D₂)) (divAdd D₂ (divNeg D₃)) :=
      funext fun i => by unfold divAdd divNeg; omega
    rw [this]; exact hadd _ _ h12 h23
  · intro D₁ D₂ h12
    have hsum := hdeg _ h12
    unfold divAdd divNeg at hsum
    rw [sumFin_add, sumFin_neg] at hsum
    omega

/-! ### Part 3: Pointless conic over ℤ vs ℤ[i] -/

private lemma int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact Int.mul_nonneg ha ha
  · have := Int.mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ -a)
    grind

private lemma int_sq_eq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with h | h <;> exact h

private lemma part3 :
    (∀ x y z : Int, x * x + y * y + z * z = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    ∃ x y z : GaussInt,
      (x ≠ (0, 0) ∨ y ≠ (0, 0) ∨ z ≠ (0, 0)) ∧
      gAdd (gAdd (gMul x x) (gMul y y)) (gMul z z) = (0, 0) ∧
      gAdd (gAdd (gMul (gConj x) (gConj x)) (gMul (gConj y) (gConj y)))
        (gMul (gConj z) (gConj z)) = (0, 0) ∧
      (gConj x, gConj y, gConj z) ≠ (x, y, z) := by
  refine ⟨?_, (1, 0), (0, 1), (0, 0), by decide⟩
  intro x y z h
  have hx := int_sq_nonneg x
  have hy := int_sq_nonneg y
  have hz := int_sq_nonneg z
  exact ⟨int_sq_eq_zero (by omega), int_sq_eq_zero (by omega), int_sq_eq_zero (by omega)⟩

/-! ### Part 4: Solvable Galois derived series -/

private lemma grp_mul_inv {G : Type} (gr : Grp G) (a : G) : gr.mul a (gr.inv a) = gr.one := by
  have h1 : gr.mul (gr.inv (gr.mul a (gr.inv a))) (gr.mul a (gr.inv a)) = gr.one :=
    gr.inv_mul _
  have h2 : gr.mul (gr.mul a (gr.inv a)) (gr.mul a (gr.inv a)) = gr.mul a (gr.inv a) := by
    rw [gr.mul_assoc, ← gr.mul_assoc (gr.inv a), gr.inv_mul, gr.one_mul]
  have h3 := congrArg (gr.mul (gr.inv (gr.mul a (gr.inv a)))) h2
  rw [← gr.mul_assoc, h1, gr.one_mul] at h3
  exact h3

private lemma grp_mul_one {G : Type} (gr : Grp G) (a : G) : gr.mul a gr.one = a := by
  rw [← gr.inv_mul a, ← gr.mul_assoc, grp_mul_inv, gr.one_mul]

private lemma grp_inv_one {G : Type} (gr : Grp G) : gr.inv gr.one = gr.one := by
  rw [← grp_mul_one gr (gr.inv gr.one), gr.inv_mul]

private lemma derived_abelian {G : Type} (gr : Grp G)
    (hcomm : ∀ a b, gr.mul a b = gr.mul b a) :
    ∀ x, derivedSeries gr 1 x → x = gr.one := by
  intro x hx
  induction hx with
  | one => rfl
  | @comm a b _ _ =>
    unfold comm
    rw [hcomm a b, gr.mul_assoc b a, gr.mul_assoc b, grp_mul_inv, gr.one_mul, grp_mul_inv]
  | mul _ _ ihx ihy =>
    rw [ihx, ihy, gr.one_mul]
  | inv _ ihx =>
    rw [ihx, grp_inv_one]

private lemma s3_derived1_even : ∀ x, derivedSeries s3Grp 1 x → x.1 = false := by
  intro x hx
  induction hx with
  | one => rfl
  | @comm a b _ _ =>
    rcases a with ⟨ba, fa⟩
    rcases b with ⟨bb, fb⟩
    cases ba <;> cases bb <;> rfl
  | @mul a b _ _ ihx ihy =>
    rcases a with ⟨ba, fa⟩
    rcases b with ⟨bb, fb⟩
    dsimp only at ihx ihy
    subst ihx; subst ihy; rfl
  | @inv a _ ihx =>
    rcases a with ⟨ba, fa⟩
    dsimp only at ihx
    subst ihx; rfl

private lemma s3_derived2_trivial : ∀ x, derivedSeries s3Grp 2 x → x = s3Grp.one := by
  intro x hx
  induction hx with
  | one => rfl
  | @comm a b ha hb =>
    have h1 := s3_derived1_even a ha
    have h2 := s3_derived1_even b hb
    rcases a with ⟨ba, fa⟩
    rcases b with ⟨bb, fb⟩
    dsimp only at h1 h2
    subst h1; subst h2
    unfold comm s3Grp
    exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
  | mul _ _ ihx ihy =>
    rw [ihx, ihy, s3Grp.one_mul]
  | inv _ ihx =>
    rw [ihx, grp_inv_one]

private lemma part4 :
    (∀ {G : Type} (gr : Grp G),
      (∀ a b, gr.mul a b = gr.mul b a) →
      ∀ x, derivedSeries gr 1 x → x = gr.one) ∧
    (∀ x, derivedSeries z2Grp 1 x → x = z2Grp.one) ∧
    (∃ x, derivedSeries s3Grp 1 x ∧ x ≠ s3Grp.one) ∧
    (∀ x, derivedSeries s3Grp 2 x → x = s3Grp.one) := by
  refine ⟨fun gr hcomm => derived_abelian gr hcomm, ?_, ?_, s3_derived2_trivial⟩
  · exact derived_abelian z2Grp (fun a b => by cases a <;> cases b <;> rfl)
  · refine ⟨comm s3Grp (true, ⟨0, by decide⟩) (false, ⟨1, by decide⟩),
      DerivedStep.comm trivial trivial, by decide⟩

end OMA.S_mo_178061_Proof

theorem OMA.solution : type_of% @OMA.S_mo_178061.main :=
  ⟨OMA.S_mo_178061_Proof.part1, OMA.S_mo_178061_Proof.part2,
   OMA.S_mo_178061_Proof.part3, OMA.S_mo_178061_Proof.part4⟩
