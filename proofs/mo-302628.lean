import OMAStatements.S_mo_302628

namespace OMA.S_mo_302628

/-! ### Basic `ConjAbGrp` helpers -/

private lemma cg_mul_one {G : Type} (cg : ConjAbGrp G) (a : G) : cg.mul a cg.one = a := by
  rw [cg.mul_comm, cg.one_mul]

private lemma cg_mul_inv {G : Type} (cg : ConjAbGrp G) (a : G) : cg.mul a (cg.inv a) = cg.one := by
  rw [cg.mul_comm, cg.inv_mul]

private lemma cg_mul_lcomm {G : Type} (cg : ConjAbGrp G) (a b c : G) :
    cg.mul a (cg.mul b c) = cg.mul b (cg.mul a c) := by
  rw [← cg.mul_assoc, cg.mul_comm a b, cg.mul_assoc]

private lemma cg_conj_one {G : Type} (cg : ConjAbGrp G) : cg.conj cg.one = cg.one := by
  have h : cg.conj cg.one = cg.mul (cg.conj cg.one) (cg.conj cg.one) := by
    rw [← cg.conj_mul, cg.one_mul]
  calc cg.conj cg.one
      = cg.mul cg.one (cg.conj cg.one) := (cg.one_mul _).symm
    _ = cg.mul (cg.mul (cg.inv (cg.conj cg.one)) (cg.conj cg.one)) (cg.conj cg.one) := by
        rw [cg.inv_mul]
    _ = cg.mul (cg.inv (cg.conj cg.one)) (cg.mul (cg.conj cg.one) (cg.conj cg.one)) :=
        cg.mul_assoc _ _ _
    _ = cg.mul (cg.inv (cg.conj cg.one)) (cg.conj cg.one) := by rw [← h]
    _ = cg.one := cg.inv_mul _

/-! ### Basic `GaussInt` helpers -/

private lemma gAdd_zero (a : GaussInt) : gAdd a gZero = a := by
  rcases a with ⟨a1, a2⟩; simp [gAdd, gZero]

private lemma gZero_add (a : GaussInt) : gAdd gZero a = a := by
  rcases a with ⟨a1, a2⟩; simp [gAdd, gZero]

private lemma gMul_zero (a : GaussInt) : gMul a gZero = gZero := by
  rcases a with ⟨a1, a2⟩; simp [gMul, gZero]

private lemma gZero_mul (a : GaussInt) : gMul gZero a = gZero := by
  rcases a with ⟨a1, a2⟩; simp [gMul, gZero]

private lemma gMul_one (a : GaussInt) : gMul a gOne = a := by
  rcases a with ⟨a1, a2⟩; simp [gMul, gOne]

private lemma gOne_mul (a : GaussInt) : gMul gOne a = a := by
  rcases a with ⟨a1, a2⟩; simp [gMul, gOne]

private lemma gMul_comm (a b : GaussInt) : gMul a b = gMul b a := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  simp only [gMul, Prod.mk.injEq]
  exact ⟨by rw [Int.mul_comm a1 b1, Int.mul_comm a2 b2],
         by rw [Int.mul_comm a1 b2, Int.mul_comm a2 b1, Int.add_comm]⟩

private lemma gMul_assoc (a b c : GaussInt) : gMul (gMul a b) c = gMul a (gMul b c) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  simp only [gMul, Prod.mk.injEq]
  constructor
  · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    simp only [Int.mul_assoc]
    omega
  · rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
    simp only [Int.mul_assoc]
    omega

private lemma gMul_negOne (a : GaussInt) : gMul a (gNeg gOne) = gNeg a := by
  rcases a with ⟨a1, a2⟩; simp [gMul, gNeg, gOne]

private lemma gNegOne_mul (a : GaussInt) : gMul (gNeg gOne) a = gNeg a := by
  rcases a with ⟨a1, a2⟩; simp [gMul, gNeg, gOne]

private lemma gNeg_neg (a : GaussInt) : gNeg (gNeg a) = a := by
  rcases a with ⟨a1, a2⟩; simp [gNeg]

private lemma gNeg_zero : gNeg gZero = gZero := rfl

private lemma gMul_lcomm (a b c : GaussInt) : gMul a (gMul b c) = gMul b (gMul a c) := by
  rw [← gMul_assoc, gMul_comm a b, gMul_assoc]

private lemma gMul_eq_cancel_right {a b c : GaussInt} (hc : c ≠ gZero) (h : gMul a c = gMul b c) :
    a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  simp only [gMul, Prod.mk.injEq] at h
  have hnorm : c1 * c1 + c2 * c2 ≠ 0 := by
    intro h0
    have hc1 : c1 * c1 ≥ 0 := by cases c1 with | ofNat k => exact Int.natCast_nonneg _ | negSucc k => exact Int.natCast_nonneg _
    have hc2 : c2 * c2 ≥ 0 := by cases c2 with | ofNat k => exact Int.natCast_nonneg _ | negSucc k => exact Int.natCast_nonneg _
    have h1 : c1 * c1 = 0 := by omega
    have h2 : c2 * c2 = 0 := by omega
    have hz1 : c1 = 0 := Int.mul_eq_zero.mp h1 |>.elim id id
    have hz2 : c2 = 0 := Int.mul_eq_zero.mp h2 |>.elim id id
    exact hc (by rw [hz1, hz2]; rfl)
  have hre : (a1 - b1) * (c1 * c1 + c2 * c2) = 0 := by
    have e1 : (a1 - b1) * c1 = (a2 - b2) * c2 := by
      rw [Int.sub_mul, Int.sub_mul]; omega
    have e2 : (a1 - b1) * c2 = -((a2 - b2) * c1) := by
      rw [Int.sub_mul, Int.sub_mul]; omega
    calc (a1 - b1) * (c1 * c1 + c2 * c2)
        = ((a1 - b1) * c1) * c1 + ((a1 - b1) * c2) * c2 := by
          rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
      _ = ((a2 - b2) * c2) * c1 + (-((a2 - b2) * c1)) * c2 := by rw [e1, e2]
      _ = (a2 - b2) * (c2 * c1) + -((a2 - b2) * (c1 * c2)) := by
          rw [Int.neg_mul, Int.mul_assoc, Int.mul_assoc]
      _ = 0 := by rw [Int.mul_comm c2 c1]; omega
  have him : (a2 - b2) * (c1 * c1 + c2 * c2) = 0 := by
    have e1 : (a1 - b1) * c1 = (a2 - b2) * c2 := by
      rw [Int.sub_mul, Int.sub_mul]; omega
    have e2 : (a1 - b1) * c2 = -((a2 - b2) * c1) := by
      rw [Int.sub_mul, Int.sub_mul]; omega
    calc (a2 - b2) * (c1 * c1 + c2 * c2)
        = ((a2 - b2) * c1) * c1 + ((a2 - b2) * c2) * c2 := by
          rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
      _ = (-((a1 - b1) * c2)) * c1 + ((a1 - b1) * c1) * c2 := by
          have e2' : (a2 - b2) * c1 = -((a1 - b1) * c2) := by omega
          rw [e2', e1]
      _ = -((a1 - b1) * (c2 * c1)) + (a1 - b1) * (c1 * c2) := by
          rw [Int.neg_mul, Int.mul_assoc, Int.mul_assoc]
      _ = 0 := by rw [Int.mul_comm c2 c1]; omega
  have ha1 : a1 = b1 := by
    have := (Int.mul_eq_zero.mp hre).resolve_right hnorm
    omega
  have ha2 : a2 = b2 := by
    have := (Int.mul_eq_zero.mp him).resolve_right hnorm
    omega
  exact Prod.ext ha1 ha2

/-! ### Part 1: Real Weil group axioms -/

private theorem part1 :
    ∀ {G : Type} (cg : ConjAbGrp G) (u v w : WeilElem G) (z : G),
      weilMul cg (weilMul cg u v) w = weilMul cg u (weilMul cg v w) ∧
      weilMul cg (weilOne cg) u = u ∧
      weilMul cg (weilInv cg u) u = weilOne cg ∧
      weilMul cg (weilJ cg) (weilJ cg) = weilIncl cg.negOne ∧
      weilMul cg (weilMul cg (weilJ cg) (weilIncl z)) (weilInv cg (weilJ cg)) =
        weilIncl (cg.conj z) := by
  intro G cg u v w z
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases u with ⟨bu, a⟩; rcases v with ⟨bv, b⟩; rcases w with ⟨bw, c⟩
    cases bu <;> cases bv <;> cases bw <;> simp only [weilMul, Prod.mk.injEq, true_and]
    · exact cg.mul_assoc a b c
    · rw [cg.conj_mul, cg.mul_assoc]
    · exact cg.mul_assoc (cg.conj a) b c
    · rw [cg.conj_mul, cg.conj_invol, cg.mul_assoc, cg_mul_lcomm cg a cg.negOne]
    · exact cg.mul_assoc a b c
    · rw [cg.conj_mul, cg.mul_assoc]
    · rw [cg.mul_assoc, cg.mul_assoc]
    · rw [cg.conj_mul, cg.conj_negOne, cg.conj_mul, cg.conj_invol,
          ← cg.mul_assoc, ← cg.mul_assoc, cg.mul_comm cg.negOne a, cg.mul_assoc]
  · rcases u with ⟨bu, a⟩
    cases bu <;> simp only [weilMul, weilOne, Prod.mk.injEq, true_and]
    · exact cg.one_mul a
    · rw [cg_conj_one, cg.one_mul]
  · rcases u with ⟨bu, a⟩
    cases bu <;> simp only [weilMul, weilInv, weilOne, Prod.mk.injEq, true_and]
    · exact cg.inv_mul a
    · rw [cg.conj_mul, cg.conj_negOne, cg.conj_invol, cg.mul_assoc cg.negOne (cg.inv a),
          ← cg.mul_assoc cg.negOne cg.negOne, cg.negOne_sq, cg.one_mul, cg.inv_mul]
  · simp only [weilMul, weilJ, weilIncl, Prod.mk.injEq, true_and]
    rw [cg_conj_one, cg.one_mul, cg_mul_one]
  · simp only [weilMul, weilJ, weilIncl, weilInv, Prod.mk.injEq, true_and]
    have hinv1 : cg.inv cg.one = cg.one := (cg_mul_one cg (cg.inv cg.one)).symm.trans (cg.inv_mul cg.one)
    rw [cg.one_mul, cg_mul_lcomm cg cg.negOne (cg.conj z),
        ← cg.mul_assoc cg.negOne cg.negOne, cg.negOne_sq, cg.one_mul,
        hinv1, cg_conj_one, cg_mul_one]

/-! ### Part 2: `GL₁` archimedean base change -/

private lemma weilSgn_mul {G : Type} (cg : ConjAbGrp G) (u v : WeilElem G) :
    weilSgn (weilMul cg u v) = gMul (weilSgn u) (weilSgn v) := by
  rcases u with ⟨bu, a⟩; rcases v with ⟨bv, b⟩
  cases bu <;> cases bv <;> rfl

private theorem part2 :
    ∀ {G : Type} (cg : ConjAbGrp G) (ψ : WeilElem G → GaussInt),
      IsWRChar cg ψ →
      (∀ z : G, ψ (weilIncl (cg.conj z)) = ψ (weilIncl z)) ∧
      IsWRChar cg (fun w => gMul (ψ w) (weilSgn w)) ∧
      (∀ z : G, gMul (ψ (weilIncl z)) (weilSgn (weilIncl z)) = ψ (weilIncl z)) := by
  intro G cg ψ ⟨h1, hmul⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z
    have hconj := (part1 cg (weilJ cg) (weilIncl z) (weilInv cg (weilJ cg)) z).2.2.2.2
    have hinv := (part1 cg (weilJ cg) (weilJ cg) (weilJ cg) z).2.2.1
    rw [← hconj, hmul, hmul, gMul_comm (ψ (weilJ cg)), gMul_assoc,
        gMul_comm (ψ (weilJ cg)), ← hmul, hinv, h1, gMul_one]
  · refine ⟨?_, ?_⟩
    · change gMul (ψ (weilOne cg)) (weilSgn (weilOne cg)) = gOne
      rw [h1]; rfl
    · intro u v
      dsimp only
      rw [hmul, weilSgn_mul, gMul_assoc, gMul_comm (ψ v), gMul_assoc,
          gMul_comm (weilSgn v), ← gMul_assoc]
  · intro z
    exact gMul_one (ψ (weilIncl z))

/-! ### Part 3: `GL₂` induced Weil representation -/

private theorem part3 :
    ∀ {G : Type} (cg : ConjAbGrp G) (χ : G → GaussInt),
      IsWCChar cg χ →
      (indRep cg χ (weilOne cg) = matId ∧
        ∀ u v, indRep cg χ (weilMul cg u v) = matMul (indRep cg χ u) (indRep cg χ v)) ∧
      (∀ z : G, indRep cg χ (weilIncl z) = ⟨χ z, gZero, gZero, conjChar cg χ z⟩) ∧
      (let D : Mat2G := ⟨gOne, gZero, gZero, gNeg gOne⟩
       ∀ w, matMul (matMul D (indRep cg χ w)) D = matScale (weilSgn w) (indRep cg χ w)) ∧
      (let P : Mat2G := ⟨gZero, χ cg.negOne, gOne, gZero⟩
       let Pinv : Mat2G := ⟨gZero, gOne, χ cg.negOne, gZero⟩
       matMul P Pinv = matId ∧
       ∀ w, matMul (matMul P (indRep cg χ w)) Pinv = indRep cg (conjChar cg χ) w) ∧
      ((∃ z : G, χ z ≠ conjChar cg χ z) →
        ∀ v : GaussInt × GaussInt, v ≠ (gZero, gZero) →
          ¬ ∀ w : WeilElem G, ∃ lam : GaussInt,
            matApply (indRep cg χ w) v = (gMul lam v.1, gMul lam v.2)) := by
  intro G cg χ ⟨h1, hmul⟩
  have hneg_sq : gMul (χ cg.negOne) (χ cg.negOne) = gOne := by
    rw [← hmul, cg.negOne_sq, h1]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [indRep, weilOne, matId, cg_conj_one, h1]
  · intro u v
    rcases u with ⟨bu, a⟩; rcases v with ⟨bv, b⟩
    cases bu <;> cases bv <;>
      simp only [weilMul, indRep, matMul, gMul_zero, gZero_mul, gAdd_zero, gZero_add]
    · rw [hmul, cg.conj_mul, hmul]
    · rw [cg.conj_mul, hmul, cg.conj_invol, hmul, gMul_lcomm]
    · rw [hmul, cg.conj_mul, hmul, gMul_assoc]
    · rw [hmul, hmul, cg.conj_mul, cg.conj_negOne, cg.conj_mul, cg.conj_invol,
          hmul, hmul, gMul_lcomm (χ a), gMul_assoc]
  · intro z; rfl
  · intro D w
    rcases w with ⟨bw, z⟩
    cases bw <;>
      simp only [D, indRep, matMul, matScale, weilSgn, gMul_zero, gZero_mul, gAdd_zero, gZero_add,
        gOne_mul, gMul_one, gMul_negOne, gNegOne_mul, gNeg_neg, gNeg_zero]
  · simp only [matMul, matId, gMul_zero, gZero_mul, gAdd_zero, gZero_add, gOne_mul, hneg_sq]
  · intro w
    rcases w with ⟨bw, z⟩
    cases bw <;>
      simp only [indRep, conjChar, matMul, gMul_zero, gZero_mul, gAdd_zero, gZero_add,
        gOne_mul, gMul_one]
    · rw [gMul_comm (χ cg.negOne), gMul_assoc, hneg_sq, gMul_one, cg.conj_invol]
    · rw [cg.conj_negOne, cg.conj_invol, gMul_comm (χ cg.negOne) (χ (cg.conj z)),
          gMul_assoc, hneg_sq, gMul_one]
  · rintro ⟨z, hz⟩ ⟨v1, v2⟩ hv heig
    obtain ⟨lam, hlam⟩ := heig (weilIncl z)
    simp only [indRep, weilIncl, matApply, gZero_mul, gAdd_zero, gZero_add, Prod.mk.injEq] at hlam
    obtain ⟨lamJ, hlamJ⟩ := heig (weilJ cg)
    simp only [indRep, weilJ, matApply, cg_conj_one, h1, gZero_mul, gAdd_zero, gZero_add,
      gMul_one, gOne_mul, Prod.mk.injEq] at hlamJ
    by_cases hv1 : v1 = gZero
    · have hv2 : v2 ≠ gZero := fun h => hv (Prod.ext hv1 h)
      have h0 : gMul (χ cg.negOne) v2 = gZero := by
        rw [hlamJ.1, hv1, gMul_zero]
      have h2 : v2 = gZero := by
        calc v2 = gMul gOne v2 := (gOne_mul v2).symm
          _ = gMul (gMul (χ cg.negOne) (χ cg.negOne)) v2 := by rw [hneg_sq]
          _ = gMul (χ cg.negOne) (gMul (χ cg.negOne) v2) := gMul_assoc _ _ _
          _ = gZero := by rw [h0, gMul_zero]
      exact hv2 h2
    · by_cases hv2 : v2 = gZero
      · have h0 : v1 = gZero := by rw [hlamJ.2, hv2, gMul_zero]
        exact hv1 h0
      · have e1 : χ z = lam := gMul_eq_cancel_right hv1 hlam.1
        have e2 : conjChar cg χ z = lam := gMul_eq_cancel_right hv2 hlam.2
        exact hz (e1.trans e2.symm)

/-! ### Part 4: Explicit `unit4Char` witness -/

private theorem part4 :
    IsWCChar unit4Grp unit4Char ∧
      ∃ z : Fin 4, unit4Char z ≠ conjChar unit4Grp unit4Char z := by
  refine ⟨⟨rfl, by decide⟩, ⟨⟨1, by decide⟩, by decide⟩⟩

end OMA.S_mo_302628

theorem OMA.solution : type_of% @OMA.S_mo_302628.main :=
  ⟨OMA.S_mo_302628.part1, OMA.S_mo_302628.part2, OMA.S_mo_302628.part3, OMA.S_mo_302628.part4⟩
