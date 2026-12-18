import OMAStatements.S_mo_283897

namespace OMA.S_mo_283897

open Matrix PowerSeries

private lemma markedSpan_map {n : ℕ} (U B : Mat n R) (S : Set (Fin n)) :
    (markedSpan B S).map U.mulVecLin = markedSpan (U * B) S := by
  unfold markedSpan
  rw [Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, hj, ?_⟩
    ext i
    simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, hj, ?_⟩
    ext i
    simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]

private lemma gram_mul {n : ℕ} (Q U B : Mat n R) :
    gram Q (U * B) = gram (gram Q U) B := by
  unfold gram
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma orbitEq_symm {n : ℕ} {Q : Mat n R} (_hQ : IsUnit Q.det)
    {N P : Submodule R (Fin n → R)} (h : OrbitEq Q N P) : OrbitEq Q P N := by
  rcases h with ⟨U, hUdet, hUgram, hUmap⟩
  have hUunit : IsUnit U.det := by rw [hUdet]; exact isUnit_one
  refine ⟨U⁻¹, ?_, ?_, ?_⟩
  · rw [Matrix.det_nonsing_inv, hUdet, Ring.inverse_one]
  · have h1 := congrArg (fun M => U⁻¹.transpose * M * U⁻¹) hUgram
    dsimp only [gram] at h1 ⊢
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
        Matrix.mul_nonsing_inv U hUunit, Matrix.transpose_one, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv U hUunit, Matrix.mul_one] at h1
    exact h1.symm
  · rw [← hUmap, ← Submodule.map_comp]
    have hcomp : U⁻¹.mulVecLin.comp U.mulVecLin = LinearMap.id :=
      LinearMap.ext fun v => by
        simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U hUunit]
    rw [hcomp, Submodule.map_id]

private lemma records_subset_of_orbitEq {n : ℕ} {Q : Mat n R}
    {N P : Submodule R (Fin n → R)} (h : OrbitEq Q N P) :
    records Q N ⊆ records Q P := by
  rcases h with ⟨U, hUdet, hUgram, hUmap⟩
  intro d ⟨B, hBunit, hBspan, hBres, hBresG, hBvol⟩
  refine ⟨U * B, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul, hUdet, one_mul]; exact hBunit
  · rw [← markedSpan_map, hBspan, hUmap]
  · intro i j; rw [gram_mul, hUgram]; exact hBres i j
  · rw [gram_mul, hUgram]; exact hBresG
  · rw [Matrix.det_mul, hUdet, one_mul]; exact hBvol

private lemma records_nonempty {n : ℕ} (Q : Mat n R) (N : Submodule R (Fin n → R))
    (hN : Saturated N) : (records Q N).Nonempty := by
  classical
  have htf : Module.IsTorsionFree R ((Fin n → R) ⧸ N) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a q haq
    rcases Submodule.Quotient.mk_surjective N q with ⟨x, rfl⟩
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at haq
      rw [Submodule.Quotient.mk_eq_zero]
      exact hN a ha x haq
  have : Module.IsTorsionFree R ((Fin n → R) ⧸ N) := htf
  have : Module.Free R ((Fin n → R) ⧸ N) := Module.free_of_finite_type_torsion_free'
  have : Module.Free R N := Module.free_of_finite_type_torsion_free'
  rcases Module.projective_lifting_property N.mkQ LinearMap.id (Submodule.mkQ_surjective N) with ⟨s, hs⟩
  let bN := Module.Free.chooseBasis R N
  let bQ := Module.Free.chooseBasis R ((Fin n → R) ⧸ N)
  let eSplit : (N × ((Fin n → R) ⧸ N)) ≃ₗ[R] (Fin n → R) :=
    LinearEquiv.ofLinearMap
      (N.subtype.coprod s)
      (LinearMap.prod
        ((LinearMap.id - s.comp N.mkQ).codRestrict N (fun x => by
          rw [← Submodule.Quotient.mk_eq_zero]
          change N.mkQ (x - s (N.mkQ x)) = 0
          rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]))
        N.mkQ)
      (LinearMap.ext fun x => by simp)
      (LinearMap.ext fun ⟨⟨x, hx⟩, q⟩ => by
        have h1 : N.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hx
        have h2 : N.mkQ (s q) = q := LinearMap.congr_fun hs q
        apply Prod.ext
        · apply Subtype.ext
          simp [LinearMap.coprod_apply, h1, h2]
        · show N.mkQ (x + s q) = q
          rw [map_add, h1, h2, zero_add])
  let bProd : Module.Basis (Module.Free.ChooseBasisIndex R N ⊕ Module.Free.ChooseBasisIndex R ((Fin n → R) ⧸ N))
      R (Fin n → R) :=
    (bN.prod bQ).map eSplit
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex R N ⊕ Module.Free.ChooseBasisIndex R ((Fin n → R) ⧸ N)) = n := by
    have h1 := Module.finrank_eq_card_basis bProd
    have h2 : Module.finrank R (Fin n → R) = n := Module.finrank_fin_fun R
    omega
  let eIdx : (Module.Free.ChooseBasisIndex R N ⊕ Module.Free.ChooseBasisIndex R ((Fin n → R) ⧸ N)) ≃ Fin n :=
    Fintype.equivFinOfCardEq hcard
  let b : Module.Basis (Fin n) R (Fin n → R) := bProd.reindex eIdx
  let B : Mat n R := fun i j => b j i
  have hBunit : IsUnit B.det := by
    have hB : B = (Pi.basisFun R (Fin n)).toMatrix b := by
      ext i j; simp [B, Module.Basis.toMatrix_apply]
    rw [hB]
    have hmul : (Pi.basisFun R (Fin n)).toMatrix b * b.toMatrix (Pi.basisFun R (Fin n)) = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun R (Fin n)) b
    have hdet : ((Pi.basisFun R (Fin n)).toMatrix b).det * (b.toMatrix (Pi.basisFun R (Fin n))).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  let S : Set (Fin n) := {j | (eIdx.symm j).isLeft}
  have hBspan : markedSpan B S = N := by
    unfold markedSpan
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro v ⟨j, hj, rfl⟩
      have hje : ∃ a, eIdx.symm j = Sum.inl a := by
        cases h : eIdx.symm j with
        | inl a => exact ⟨a, rfl⟩
        | inr a => simp [S, h] at hj
      rcases hje with ⟨a, ha⟩
      change b j ∈ N
      simp only [b, Module.Basis.reindex_apply, ha, bProd, Module.Basis.map_apply,
        Module.Basis.prod_apply, eSplit, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
      change (N.subtype (bN a) + s 0) ∈ N
      rw [map_zero, add_zero]
      exact (bN a).2
    · intro x hx
      have hmem : (⟨x, hx⟩ : N) ∈ Submodule.span R (Set.range bN) := by
        rw [bN.span_eq]; trivial
      have hmap : x ∈ Submodule.span R (N.subtype '' Set.range bN) := by
        rw [← Submodule.map_span]
        exact ⟨⟨x, hx⟩, hmem, rfl⟩
      refine Submodule.span_mono ?_ hmap
      rintro v ⟨⟨y, hy⟩, ⟨a, ha⟩, rfl⟩
      refine ⟨eIdx (Sum.inl a), ?_, ?_⟩
      · simp [S]
      · funext i
        change (b (eIdx (Sum.inl a))) i = y i
        have hy' : (bN a).1 = y := congrArg Subtype.val ha
        rw [← hy']
        simp [b, bProd, eSplit, LinearMap.coprod_apply]
  refine ⟨⟨S, fun i j => gram Q B i j, PowerSeries.constantCoeff.mapMatrix (gram Q B),
    PowerSeries.constantCoeff B.det⟩, ⟨B, hBunit, hBspan, fun _ _ => rfl, rfl, rfl⟩⟩

-- Hensel lifting for symmetric matrices over PowerSeries ℂ fixing S-columns!
private noncomputable def splitSym {n : ℕ} (S : Set (Fin n)) (E : Mat n ℂ) : Mat n ℂ :=
  haveI := Classical.decPred (· ∈ S)
  fun i j =>
    if j ∈ S then 0
    else if i ∈ S then E i j
    else (2 : ℂ)⁻¹ * E i j

private lemma splitSym_add_transpose {n : ℕ} (S : Set (Fin n)) (E : Mat n ℂ)
    (hEsym : E.transpose = E) (hESS : ∀ i ∈ S, ∀ j ∈ S, E i j = 0) :
    splitSym S E + (splitSym S E).transpose = E := by
  classical
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, splitSym]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [hi, hj, hESS i hi j hj]
  · simp [hi, hj]
  · have hji : E j i = E i j := congrFun (congrFun hEsym i) j
    simp [hi, hj, hji]
  · have hji : E j i = E i j := congrFun (congrFun hEsym i) j
    simp only [hi, hj, ↓reduceIte, hji]
    ring

private lemma splitSym_col_zero {n : ℕ} (S : Set (Fin n)) (E : Mat n ℂ)
    {j : Fin n} (hj : j ∈ S) (i : Fin n) : splitSym S E i j = 0 := by
  classical
  simp [splitSym, hj]

private noncomputable def henselSeq {n : ℕ} (S : Set (Fin n)) (G₁ G₂ : Mat n R) (G0inv : Mat n ℂ) :
    ℕ → ℕ → Mat n ℂ
  | 0, r => if r = 0 then 1 else 0
  | m + 1, r =>
    let prev := henselSeq S G₁ G₂ G0inv m
    let Mprev : Mat n R := fun i j =>
      PowerSeries.mk (fun t => if t < m + 1 then prev t i j else 0)
    let E : Mat n ℂ := fun i j =>
      PowerSeries.coeff (m + 1) (G₁ i j - (Mprev.transpose * G₂ * Mprev) i j)
    if r = m + 1 then G0inv * splitSym S E else prev r

private lemma henselSeq_stable {n : ℕ} (S : Set (Fin n)) (G₁ G₂ : Mat n R) (G0inv : Mat n ℂ) :
    ∀ m r, r ≤ m → henselSeq S G₁ G₂ G0inv m r = henselSeq S G₁ G₂ G0inv r r := by
  intro m
  induction m with
  | zero =>
    intro r hr
    have h0 : r = 0 := Nat.le_zero.mp hr
    rw [h0]
  | succ m ih =>
    intro r hr
    by_cases hrm : r = m + 1
    · rw [hrm]
    · have hle : r ≤ m := by omega
      simp only [henselSeq, if_neg hrm]
      exact ih r hle

private lemma hensel_lift {n : ℕ} (S : Set (Fin n)) (G₁ G₂ : Mat n R)
    (hG₁sym : G₁.transpose = G₁) (hG₂sym : G₂.transpose = G₂)
    (hG₂unit : IsUnit G₂.det)
    (hSS : ∀ i ∈ S, ∀ j ∈ S, G₁ i j = G₂ i j)
    (h0 : PowerSeries.constantCoeff.mapMatrix G₁ = PowerSeries.constantCoeff.mapMatrix G₂) :
    ∃ M : Mat n R,
      (∀ i, ∀ j ∈ S, M i j = (1 : Mat n R) i j) ∧
      PowerSeries.constantCoeff.mapMatrix M = 1 ∧
      M.transpose * G₂ * M = G₁ := by
  classical
  let G0 : Mat n ℂ := PowerSeries.constantCoeff.mapMatrix G₂
  have hG0unit : IsUnit G0.det := by
    have hdet : G0.det = PowerSeries.constantCoeff G₂.det := by
      rw [← RingHom.map_det]
    rw [hdet]
    exact hG₂unit.map PowerSeries.constantCoeff
  let G0inv : Mat n ℂ := G0⁻¹
  have hG0_mul_inv : G0 * G0inv = 1 := Matrix.mul_nonsing_inv G0 hG0unit
  let Mcoeff : ℕ → Mat n ℂ := fun k => henselSeq S G₁ G₂ G0inv k k
  have hMcoeff0 : Mcoeff 0 = 1 := by simp [Mcoeff, henselSeq]
  have hMcoeff_succ : ∀ m : ℕ,
      let Mprev : Mat n R := fun i j =>
        PowerSeries.mk (fun r => if r < m + 1 then Mcoeff r i j else 0)
      let E : Mat n ℂ := fun i j =>
        PowerSeries.coeff (m + 1) (G₁ i j - (Mprev.transpose * G₂ * Mprev) i j)
      Mcoeff (m + 1) = G0inv * splitSym S E := by
    intro m
    dsimp only [Mcoeff, henselSeq]
    rw [if_pos rfl]
    have hMprev_eq :
        (fun i j : Fin n => PowerSeries.mk (fun t => if t < m + 1 then henselSeq S G₁ G₂ G0inv m t i j else 0)) =
        (fun i j : Fin n => PowerSeries.mk (fun r => if r < m + 1 then henselSeq S G₁ G₂ G0inv r r i j else 0)) := by
      ext i j r
      simp only [PowerSeries.coeff_mk]
      by_cases hr : r < m + 1
      · rw [if_pos hr, if_pos hr, henselSeq_stable S G₁ G₂ G0inv m r (by omega)]
      · rw [if_neg hr, if_neg hr]
    rw [hMprev_eq]
  let M : Mat n R := fun i j => PowerSeries.mk (fun r => Mcoeff r i j)
  have hM_col : ∀ k : ℕ, k > 0 → ∀ i, ∀ j ∈ S, Mcoeff k i j = 0 := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
      intro i j hj
      rw [hMcoeff_succ m]
      simp only [Matrix.mul_apply]
      exact Finset.sum_eq_zero (fun r _ => mul_eq_zero_of_right _ (splitSym_col_zero S _ hj r))
  have hM_S : ∀ i, ∀ j ∈ S, M i j = (1 : Mat n R) i j := by
    intro i j hj
    ext r
    simp only [M, PowerSeries.coeff_mk]
    cases r with
    | zero =>
      rw [hMcoeff0]
      simp only [Matrix.one_apply]
      split_ifs <;> simp
    | succ m =>
      rw [hM_col (m + 1) (Nat.succ_pos m) i j hj]
      simp only [Matrix.one_apply]
      split_ifs <;> simp
  have hM0 : PowerSeries.constantCoeff.mapMatrix M = 1 := by
    ext i j
    change PowerSeries.constantCoeff (M i j) = (1 : Mat n ℂ) i j
    simp [M, hMcoeff0]
  -- Now prove Mᵀ * G₂ * M = G₁ by checking coeff k for every k : ℕ!
  have hprod : M.transpose * G₂ * M = G₁ := by
    ext i j k
    cases k with
    | zero =>
      have hc : ∀ (X : Mat n R) (a b : Fin n),
          PowerSeries.coeff 0 (X a b) = (PowerSeries.constantCoeff.mapMatrix X) a b :=
        fun X a b => by simp [PowerSeries.coeff_zero_eq_constantCoeff]
      rw [hc, hc, map_mul, map_mul,
          show PowerSeries.constantCoeff.mapMatrix M.transpose = (PowerSeries.constantCoeff.mapMatrix M).transpose by
            ext a b; rfl,
          hM0, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, ← h0]
    | succ m =>
      let Mprev : Mat n R := fun a b =>
        PowerSeries.mk (fun r => if r < m + 1 then Mcoeff r a b else 0)
      let E : Mat n ℂ := fun a b =>
        PowerSeries.coeff (m + 1) (G₁ a b - (Mprev.transpose * G₂ * Mprev) a b)
      have hEsym : E.transpose = E := by
        ext a b
        change PowerSeries.coeff (m + 1) (G₁ b a - (Mprev.transpose * G₂ * Mprev) b a) =
          PowerSeries.coeff (m + 1) (G₁ a b - (Mprev.transpose * G₂ * Mprev) a b)
        have h1 : G₁ b a = G₁ a b := congrFun (congrFun hG₁sym a) b
        have h2 : (Mprev.transpose * G₂ * Mprev) b a = (Mprev.transpose * G₂ * Mprev) a b := by
          have hsym : (Mprev.transpose * G₂ * Mprev).transpose = Mprev.transpose * G₂ * Mprev := by
            simp [Matrix.transpose_mul, hG₂sym, Matrix.mul_assoc]
          exact congrFun (congrFun hsym a) b
        rw [h1, h2]
      have hESS : ∀ a ∈ S, ∀ b ∈ S, E a b = 0 := by
        intro a ha b hb
        have hMa : ∀ c, Mprev c a = (1 : Mat n R) c a := by
          intro c; ext r; simp only [Mprev, PowerSeries.coeff_mk]
          cases r with
          | zero => rw [if_pos (Nat.succ_pos m), hMcoeff0]; simp [Matrix.one_apply]
          | succ r' =>
            by_cases hr : r' + 1 < m + 1
            · rw [if_pos hr, hM_col (r' + 1) (Nat.succ_pos r') c a ha]; simp [Matrix.one_apply]; split_ifs <;> simp
            · rw [if_neg hr]; simp [Matrix.one_apply]; split_ifs <;> simp
        have hMb : ∀ c, Mprev c b = (1 : Mat n R) c b := by
          intro c; ext r; simp only [Mprev, PowerSeries.coeff_mk]
          cases r with
          | zero => rw [if_pos (Nat.succ_pos m), hMcoeff0]; simp [Matrix.one_apply]
          | succ r' =>
            by_cases hr : r' + 1 < m + 1
            · rw [if_pos hr, hM_col (r' + 1) (Nat.succ_pos r') c b hb]; simp [Matrix.one_apply]; split_ifs <;> simp
            · rw [if_neg hr]; simp [Matrix.one_apply]; split_ifs <;> simp
        have hGab : (Mprev.transpose * G₂ * Mprev) a b = G₂ a b := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, hMa, hMb, Matrix.one_apply]
          rw [Finset.sum_eq_single b]
          · simp only [↓reduceIte, mul_one]
            rw [Finset.sum_eq_single a]
            · simp
            · intro c _ hc; simp [hc]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro c _ hc; simp [hc]
          · intro h; exact (h (Finset.mem_univ _)).elim
        dsimp only [E]
        rw [hGab, hSS a ha b hb, sub_self, map_zero]
      -- Compute coeff (m + 1) (Mᵀ * G₂ * M) in terms of Mprev and Mcoeff (m + 1)!
      let δ : Mat n R := fun a b => PowerSeries.monomial (m + 1) (Mcoeff (m + 1) a b)
      have hM_mod : ∀ a b r, r ≤ m + 1 →
          PowerSeries.coeff r (M a b) = PowerSeries.coeff r ((Mprev + δ) a b) := by
        intro a b r hr
        rw [Matrix.add_apply, map_add]
        simp only [M, Mprev, δ, PowerSeries.coeff_mk, PowerSeries.coeff_monomial]
        by_cases hlt : r < m + 1
        · have hne : r ≠ m + 1 := by omega
          simp [hlt, hne]
        · have heq : r = m + 1 := by omega
          subst heq
          simp
      have hcoeff_eq : PowerSeries.coeff (m + 1) ((M.transpose * G₂ * M) i j) =
          PowerSeries.coeff (m + 1) (((Mprev + δ).transpose * G₂ * (Mprev + δ)) i j) := by
        -- Multiplication of power series at degree m+1 only depends on coefficients ≤ m+1!
        have hmul_congr : ∀ (A₁ A₂ B₁ B₂ : Mat n R) (a b : Fin n),
            (∀ x y r, r ≤ m + 1 → PowerSeries.coeff r (A₁ x y) = PowerSeries.coeff r (A₂ x y)) →
            (∀ x y r, r ≤ m + 1 → PowerSeries.coeff r (B₁ x y) = PowerSeries.coeff r (B₂ x y)) →
            PowerSeries.coeff (m + 1) ((A₁ * B₁) a b) = PowerSeries.coeff (m + 1) ((A₂ * B₂) a b) := by
          intro A₁ A₂ B₁ B₂ a b hA hB
          simp only [Matrix.mul_apply, map_sum, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun pq hpq => ?_))
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
          rw [hA a c pq.1 (by omega), hB c b pq.2 (by omega)]
        have hMt : ∀ x y r, r ≤ m + 1 → PowerSeries.coeff r (M.transpose x y) = PowerSeries.coeff r ((Mprev + δ).transpose x y) :=
          fun x y r hr => hM_mod y x r hr
        have hMG : ∀ x y r, r ≤ m + 1 → PowerSeries.coeff r ((M.transpose * G₂) x y) = PowerSeries.coeff r (((Mprev + δ).transpose * G₂) x y) := by
          intro x y r hr
          simp only [Matrix.mul_apply, map_sum, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun pq hpq => ?_))
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
          rw [hMt x c pq.1 (by omega)]
        exact hmul_congr (M.transpose * G₂) ((Mprev + δ).transpose * G₂) M (Mprev + δ) i j hMG hM_mod
      rw [hcoeff_eq]
      have hexp : (Mprev + δ).transpose * G₂ * (Mprev + δ) =
          Mprev.transpose * G₂ * Mprev + Mprev.transpose * G₂ * δ +
          δ.transpose * G₂ * Mprev + δ.transpose * G₂ * δ := by
        simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
        abel
      rw [hexp]
      simp only [Matrix.add_apply, map_add]
      have hMprev0 : ∀ a b, PowerSeries.coeff 0 (Mprev a b) = (1 : Mat n ℂ) a b := by
        intro a b; simp [Mprev, hMcoeff0]
      have hδ0 : ∀ a b r, r < m + 1 → PowerSeries.coeff r (δ a b) = 0 := by
        intro a b r hr
        simp [δ, PowerSeries.coeff_monomial, Nat.ne_of_lt hr]
      have hanti0 : Finset.HasAntidiagonal.antidiagonal (0 : ℕ) = {(0, 0)} := by
        ext ⟨a, b⟩
        simp
      have h1_all : ∀ a b : Fin n,
          PowerSeries.coeff (m + 1) ((Mprev.transpose * G₂ * δ) a b) =
          (G0 * Mcoeff (m + 1)) a b := by
        intro a b
        simp only [Matrix.mul_apply, map_sum, PowerSeries.coeff_mul, Matrix.transpose_apply]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_eq_single (0, m + 1)]
        · simp only [hanti0, Finset.sum_singleton, hMprev0, Matrix.one_apply,
            δ, PowerSeries.coeff_monomial, ↓reduceIte]
          rw [Finset.sum_eq_single a]
          · simp [G0]
          · intro r _ hr; simp [hr]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro pq hpq hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
          have hlt : pq.2 < m + 1 := by
            by_contra hge
            have hpq2 : pq.2 = m + 1 := by omega
            have hpq1 : pq.1 = 0 := by omega
            exact hne (Prod.ext hpq1 hpq2)
          rw [hδ0 c b pq.2 hlt, mul_zero]
        · intro h; exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _))).elim
      have h1 : PowerSeries.coeff (m + 1) ((Mprev.transpose * G₂ * δ) i j) =
          (G0 * Mcoeff (m + 1)) i j := h1_all i j
      have h2 : PowerSeries.coeff (m + 1) ((δ.transpose * G₂ * Mprev) i j) =
          (G0 * Mcoeff (m + 1)).transpose i j := by
        have hsym : (δ.transpose * G₂ * Mprev) i j = (Mprev.transpose * G₂ * δ) j i := by
          have h := congrFun (congrFun (show (Mprev.transpose * G₂ * δ).transpose = δ.transpose * G₂ * Mprev by
            simp [Matrix.transpose_mul, hG₂sym, Matrix.mul_assoc]) i) j
          exact h.symm
        rw [hsym]
        exact h1_all j i
      have h3 : PowerSeries.coeff (m + 1) ((δ.transpose * G₂ * δ) i j) = 0 := by
        simp only [Matrix.mul_apply, map_sum, PowerSeries.coeff_mul, Matrix.transpose_apply]
        refine Finset.sum_eq_zero (fun c _ => Finset.sum_eq_zero (fun pq hpq => ?_))
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
        by_cases hlt : pq.2 < m + 1
        · rw [hδ0 c j pq.2 hlt, mul_zero]
        · have hpq1 : pq.1 = 0 := by omega
          rw [hpq1, Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero (fun uv huv => ?_))]
          · exact zero_mul _
          · rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
            have huv1 : uv.1 < m + 1 := by omega
            rw [hδ0 r i uv.1 huv1, zero_mul]
      rw [h1, h2, h3, add_zero]
      have hGM : G0 * Mcoeff (m + 1) = splitSym S E := by
        rw [hMcoeff_succ m, ← Matrix.mul_assoc, hG0_mul_inv, Matrix.one_mul]
      have hsum : (G0 * Mcoeff (m + 1)) i j + (G0 * Mcoeff (m + 1)).transpose i j = E i j := by
        rw [hGM]
        exact congrFun (congrFun (splitSym_add_transpose S E hEsym hESS) i) j
      rw [add_assoc, hsum]
      dsimp only [E]
      rw [map_sub, add_sub_cancel]
  exact ⟨M, hM_S, hM0, hprod⟩

private lemma orbitEq_of_records_eq {n : ℕ} (Q : Mat n R) (hQsym : Q.transpose = Q)
    (hQunit : IsUnit Q.det) (N P : Submodule R (Fin n → R))
    (hN : Saturated N) (heq : records Q N = records Q P) : OrbitEq Q N P := by
  rcases records_nonempty Q N hN with ⟨d, hdN⟩
  have hdP : d ∈ records Q P := heq ▸ hdN
  rcases hdN with ⟨B₁, hB₁unit, hB₁span, hB₁res, hB₁resG, hB₁vol⟩
  rcases hdP with ⟨B₂, hB₂unit, hB₂span, hB₂res, hB₂resG, hB₂vol⟩
  let G₁ := gram Q B₁
  let G₂ := gram Q B₂
  have hG₁sym : G₁.transpose = G₁ := by
    dsimp only [G₁, gram]; simp [Matrix.transpose_mul, hQsym, Matrix.mul_assoc]
  have hG₂sym : G₂.transpose = G₂ := by
    dsimp only [G₂, gram]; simp [Matrix.transpose_mul, hQsym, Matrix.mul_assoc]
  have hG₂unit : IsUnit G₂.det := by
    dsimp only [G₂, gram]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hB₂unit.mul hQunit).mul hB₂unit
  have hSS : ∀ i ∈ d.marked, ∀ j ∈ d.marked, G₁ i j = G₂ i j := by
    intro i hi j hj
    exact (hB₁res ⟨i, hi⟩ ⟨j, hj⟩).trans (hB₂res ⟨i, hi⟩ ⟨j, hj⟩).symm
  have h0 : PowerSeries.constantCoeff.mapMatrix G₁ = PowerSeries.constantCoeff.mapMatrix G₂ :=
    hB₁resG.trans hB₂resG.symm
  rcases hensel_lift d.marked G₁ G₂ hG₁sym hG₂sym hG₂unit hSS h0 with ⟨M, hMS, hM0, hMprod⟩
  let U : Mat n R := B₂ * M * B₁⁻¹
  have hUgram : gram Q U = Q := by
    dsimp only [gram, U]
    have h1 : (B₂ * M * B₁⁻¹).transpose * Q * (B₂ * M * B₁⁻¹) =
        B₁⁻¹.transpose * (M.transpose * G₂ * M) * B₁⁻¹ := by
      dsimp only [G₂, gram]
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1, hMprod]
    dsimp only [G₁, gram]
    rw [← Matrix.mul_assoc B₁⁻¹.transpose, ← Matrix.mul_assoc B₁⁻¹.transpose,
        ← Matrix.transpose_mul, Matrix.mul_nonsing_inv B₁ hB₁unit, Matrix.transpose_one,
        Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv B₁ hB₁unit, Matrix.mul_one]
  have hUdet : U.det = 1 := by
    have hsq : U.det * U.det = 1 := by
      have hdet := congrArg Matrix.det hUgram
      dsimp only [gram] at hdet
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, mul_right_comm] at hdet
      have hmul : (U.det * U.det) * Q.det = 1 * Q.det := by rw [one_mul]; exact hdet
      exact hQunit.mul_right_cancel hmul
    have hc0 : PowerSeries.constantCoeff U.det = 1 := by
      dsimp only [U]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, map_mul, map_mul]
      have hMdet0 : PowerSeries.constantCoeff M.det = 1 := by
        rw [RingHom.map_det, hM0, Matrix.det_one]
      have hB₁inv0 : PowerSeries.constantCoeff (Ring.inverse B₁.det) = (PowerSeries.constantCoeff B₁.det)⁻¹ := by
        have h1 := Ring.mul_inverse_cancel B₁.det hB₁unit
        have h2 := congrArg PowerSeries.constantCoeff h1
        rw [map_mul, map_one] at h2
        have hne : PowerSeries.constantCoeff B₁.det ≠ 0 := by
          intro hz; rw [hz, zero_mul] at h2; exact zero_ne_one h2
        exact eq_inv_of_mul_eq_one_right h2
      rw [hMdet0, mul_one, hB₁inv0, hB₂vol, ← hB₁vol]
      have hne : PowerSeries.constantCoeff B₁.det ≠ 0 := by
        have h1 := congrArg PowerSeries.constantCoeff (Ring.mul_inverse_cancel B₁.det hB₁unit)
        rw [map_mul, map_one] at h1
        intro hz; rw [hz, zero_mul] at h1; exact zero_ne_one h1
      exact mul_inv_cancel₀ hne
    rcases mul_self_eq_one_iff.mp hsq with h1 | hneg1
    · exact h1
    · rw [hneg1, map_neg, map_one] at hc0
      norm_num at hc0
  have hUmap : N.map U.mulVecLin = P := by
    rw [← hB₁span, markedSpan_map, ← hB₂span]
    have hUB₁ : U * B₁ = B₂ * M := by
      dsimp only [U]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul B₁ hB₁unit, Matrix.mul_one]
    rw [hUB₁]
    unfold markedSpan
    congr 1
    ext v
    simp only [Set.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j, hj, ?_⟩
      ext i
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single j]
      · rw [hMS j j hj, Matrix.one_apply_eq, mul_one]
      · intro r _ hr; rw [hMS r j hj, Matrix.one_apply_ne hr, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j, hj, ?_⟩
      ext i
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single j]
      · rw [hMS j j hj, Matrix.one_apply_eq, mul_one]
      · intro r _ hr; rw [hMS r j hj, Matrix.one_apply_ne hr, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
  exact ⟨U, hUdet, hUgram, hUmap⟩

end OMA.S_mo_283897

theorem OMA.solution : type_of% @OMA.S_mo_283897.main := by
  intro n Q hQsym hQunit N P hN hP
  refine ⟨OMA.S_mo_283897.records_nonempty Q N hN, ?_⟩
  constructor
  · intro horb
    exact Set.Subset.antisymm (OMA.S_mo_283897.records_subset_of_orbitEq horb)
      (OMA.S_mo_283897.records_subset_of_orbitEq (OMA.S_mo_283897.orbitEq_symm hQunit horb))
  · exact OMA.S_mo_283897.orbitEq_of_records_eq Q hQsym hQunit N P hN
