import OMAStatements.S_mo_281750

open OMA.S_mo_281750

private lemma intRealDot_neg_left {d : ℕ} (v : Fin d → ℤ) (α : Fin d → ℝ) :
    intRealDot (-v) α = -intRealDot v α := by
  simp [intRealDot, Finset.sum_neg_distrib]

private lemma intRealDot_neg_right {d : ℕ} (v : Fin d → ℤ) (α : Fin d → ℝ) :
    intRealDot v (-α) = -intRealDot v α := by
  simp [intRealDot, Finset.sum_neg_distrib]

private lemma intRealDot_smul {d : ℕ} (v : Fin d → ℤ) (c : ℝ) (α : Fin d → ℝ) :
    intRealDot v (c • α) = c * intRealDot v α := by
  unfold intRealDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma intRealDot_add {d : ℕ} (v : Fin d → ℤ) (α β : Fin d → ℝ) :
    intRealDot v (α + β) = intRealDot v α + intRealDot v β := by
  unfold intRealDot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

private lemma intRealDot_fin2 (s0 s1 : ℤ) (α : Fin 2 → ℝ) :
    intRealDot ![s0, s1] α = (s0 : ℝ) * α 0 + (s1 : ℝ) * α 1 := by
  simp [intRealDot, Fin.sum_univ_two]

private lemma whitehead_norm (α : Fin 2 → ℝ) :
    thurstonNorm whiteheadDualVerts (by simp [whiteheadDualVerts]) α = |α 0| + |α 1| := by
  unfold thurstonNorm
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun v hv => ?_
    simp only [whiteheadDualVerts, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · rw [intRealDot_fin2]; push_cast; linarith [le_abs_self (α 0), le_abs_self (α 1)]
    · rw [intRealDot_fin2]; push_cast; linarith [le_abs_self (α 0), neg_le_abs (α 1)]
    · rw [intRealDot_fin2]; push_cast; linarith [neg_le_abs (α 0), le_abs_self (α 1)]
    · rw [intRealDot_fin2]; push_cast; linarith [neg_le_abs (α 0), neg_le_abs (α 1)]
  · by_cases h0 : 0 ≤ α 0 <;> by_cases h1 : 0 ≤ α 1
    · have hm : (![1, 1] : Fin 2 → ℤ) ∈ whiteheadDualVerts := by simp [whiteheadDualVerts]
      have hle := Finset.le_sup' (fun v => intRealDot v α) hm
      rw [intRealDot_fin2] at hle; push_cast at hle
      rw [abs_of_nonneg h0, abs_of_nonneg h1]; linarith
    · have hm : (![1, -1] : Fin 2 → ℤ) ∈ whiteheadDualVerts := by simp [whiteheadDualVerts]
      have hle := Finset.le_sup' (fun v => intRealDot v α) hm
      rw [intRealDot_fin2] at hle; push_cast at hle
      rw [abs_of_nonneg h0, abs_of_neg (not_le.mp h1)]; linarith
    · have hm : (![-1, 1] : Fin 2 → ℤ) ∈ whiteheadDualVerts := by simp [whiteheadDualVerts]
      have hle := Finset.le_sup' (fun v => intRealDot v α) hm
      rw [intRealDot_fin2] at hle; push_cast at hle
      rw [abs_of_neg (not_le.mp h0), abs_of_nonneg h1]; linarith
    · have hm : (![-1, -1] : Fin 2 → ℤ) ∈ whiteheadDualVerts := by simp [whiteheadDualVerts]
      have hle := Finset.le_sup' (fun v => intRealDot v α) hm
      rw [intRealDot_fin2] at hle; push_cast at hle
      rw [abs_of_neg (not_le.mp h0), abs_of_neg (not_le.mp h1)]; linarith

private lemma whitehead_cone (α : Fin 2 → ℝ) :
    α ∈ faceCone whiteheadDualVerts ![1, 1] ↔ 0 < α 0 ∧ 0 < α 1 := by
  constructor
  · intro h
    have h1 := h ![1, -1] (by simp [whiteheadDualVerts]) (by decide)
    have h2 := h ![-1, 1] (by simp [whiteheadDualVerts]) (by decide)
    rw [intRealDot_fin2, intRealDot_fin2] at h1 h2
    push_cast at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩ v hv hne
    simp only [whiteheadDualVerts, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [intRealDot_fin2, intRealDot_fin2]; push_cast; linarith
    · rw [intRealDot_fin2, intRealDot_fin2]; push_cast; linarith
    · rw [intRealDot_fin2, intRealDot_fin2]; push_cast; linarith

private def sl2TorusMap (a b c d : ℤ) : Torus2 → Torus2 :=
  Quotient.lift (fun p => Quotient.mk torusSetoid (matAct a b c d p)) (by
    intro p q ⟨m, n, h1, h2⟩
    apply Quotient.sound
    refine ⟨a * m + b * n, c * m + d * n, ?_, ?_⟩
    · simp only [matAct]
      push_cast
      linear_combination (a : ℝ) * h1 + (b : ℝ) * h2
    · simp only [matAct]
      push_cast
      linear_combination (c : ℝ) * h1 + (d : ℝ) * h2)

private lemma matAct_inv_left {a b c d : ℤ} (hdet : a * d - b * c = 1) (p : ℝ × ℝ) :
    matAct d (-b) (-c) a (matAct a b c d p) = p := by
  have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet
  ext <;> simp only [matAct, Int.cast_neg]
  · linear_combination p.1 * hdetR
  · linear_combination p.2 * hdetR

private lemma matAct_inv_right {a b c d : ℤ} (hdet : a * d - b * c = 1) (p : ℝ × ℝ) :
    matAct a b c d (matAct d (-b) (-c) a p) = p := by
  have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet
  ext <;> simp only [matAct, Int.cast_neg]
  · linear_combination p.1 * hdetR
  · linear_combination p.2 * hdetR

private lemma sl2TorusMap_origin (a b c d : ℤ) :
    sl2TorusMap a b c d torusOrigin = torusOrigin := by
  change Quotient.mk torusSetoid (matAct a b c d (0, 0)) = Quotient.mk torusSetoid (0, 0)
  simp [matAct]

private lemma sl2TorusMap_left_inv {a b c d : ℤ} (hdet : a * d - b * c = 1) (x : Torus2) :
    sl2TorusMap d (-b) (-c) a (sl2TorusMap a b c d x) = x := by
  refine Quotient.inductionOn x fun p => ?_
  change Quotient.mk torusSetoid (matAct d (-b) (-c) a (matAct a b c d p)) =
    Quotient.mk torusSetoid p
  rw [matAct_inv_left hdet]

private lemma sl2TorusMap_right_inv {a b c d : ℤ} (hdet : a * d - b * c = 1) (x : Torus2) :
    sl2TorusMap a b c d (sl2TorusMap d (-b) (-c) a x) = x := by
  refine Quotient.inductionOn x fun p => ?_
  change Quotient.mk torusSetoid (matAct a b c d (matAct d (-b) (-c) a p)) =
    Quotient.mk torusSetoid p
  rw [matAct_inv_right hdet]

private lemma hyperbolic_eigenvector {a b c d : ℤ} (hdet : a * d - b * c = 1) (hb : b ≠ 0)
    {μ : ℝ} (hμ : μ ^ 2 - ((a + d : ℤ) : ℝ) * μ + 1 = 0) :
    ∃ v : ℝ × ℝ, v ≠ (0, 0) ∧ matAct a b c d v = (μ * v.1, μ * v.2) := by
  refine ⟨((b : ℝ), μ - (a : ℝ)), ?_, ?_⟩
  · intro h
    have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    exact hbR (congrArg Prod.fst h)
  · have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet
    have hμ' : μ ^ 2 - ((a : ℝ) + (d : ℝ)) * μ + 1 = 0 := by
      push_cast at hμ
      exact hμ
    ext <;> simp only [matAct]
    · ring
    · linear_combination -hdetR - hμ'

private lemma mosher_consistent (w : Fin 4 → ℕ) (hw : switchConsistent w) :
    (-(carriedEulerChar w : ℝ) =
      thurstonNorm whiteheadDualVerts (by simp [whiteheadDualVerts]) (carriedClassReal w)) ∧
    ((∀ i : Fin 4, 0 < w i) ↔
      carriedClassReal w ∈ faceCone whiteheadDualVerts ![1, 1]) := by
  rcases hw with ⟨hw1, hw2⟩
  constructor
  · rw [whitehead_norm]
    simp only [carriedEulerChar, carriedClassReal, carriedClass,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_natCast, neg_neg]
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hw1.symm
  · rw [whitehead_cone]
    simp only [carriedClassReal, carriedClass,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast, Nat.cast_pos]
    constructor
    · intro h
      exact ⟨h 0, h 1⟩
    · rintro ⟨h0, h1⟩ i
      match i with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega

theorem OMA.solution : type_of% @OMA.S_mo_281750.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d V hV hSym
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro α
      have ⟨v, hv⟩ := hV
      have h1 : intRealDot v α ≤ thurstonNorm V hV α :=
        Finset.le_sup' (fun w => intRealDot w α) hv
      have h2 : intRealDot (-v) α ≤ thurstonNorm V hV α :=
        Finset.le_sup' (fun w => intRealDot w α) (hSym v hv)
      rw [intRealDot_neg_left] at h2
      linarith
    · intro α
      apply le_antisymm
      · refine Finset.sup'_le hV _ fun v hv => ?_
        rw [intRealDot_neg_right, ← intRealDot_neg_left]
        exact Finset.le_sup' (fun w => intRealDot w α) (hSym v hv)
      · refine Finset.sup'_le hV _ fun v hv => ?_
        have h : intRealDot v α = intRealDot (-v) (-α) := by
          rw [intRealDot_neg_left, intRealDot_neg_right, neg_neg]
        rw [h]
        exact Finset.le_sup' (fun w => intRealDot w (-α)) (hSym v hv)
    · intro c α hc
      apply le_antisymm
      · refine Finset.sup'_le hV _ fun v hv => ?_
        rw [intRealDot_smul]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun w => intRealDot w α) hv) hc
      · obtain ⟨v, hv, hveq⟩ := Finset.exists_mem_eq_sup' hV (fun w => intRealDot w α)
        change c * V.sup' hV (fun w => intRealDot w α) ≤ thurstonNorm V hV (c • α)
        rw [hveq, ← intRealDot_smul]
        exact Finset.le_sup' (fun w => intRealDot w (c • α)) hv
    · intro α β
      refine Finset.sup'_le hV _ fun v hv => ?_
      rw [intRealDot_add]
      exact add_le_add (Finset.le_sup' (fun w => intRealDot w α) hv)
        (Finset.le_sup' (fun w => intRealDot w β) hv)
    · intro v₀ hv₀
      refine ⟨?_, ?_⟩
      · intro α hα β hβ a b ha hb hab v hv hne
        rw [intRealDot_add, intRealDot_smul, intRealDot_smul,
          intRealDot_add, intRealDot_smul, intRealDot_smul]
        have hα' := hα v hv hne
        have hβ' := hβ v hv hne
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb' : b = 1 := by linarith
          subst hb'
          linarith
        · have h1 : a * intRealDot v α < a * intRealDot v₀ α :=
            mul_lt_mul_of_pos_left hα' ha'
          have h2 : b * intRealDot v β ≤ b * intRealDot v₀ β :=
            mul_le_mul_of_nonneg_left hβ'.le hb
          linarith
      · intro α hα
        apply le_antisymm
        · refine Finset.sup'_le hV _ fun v hv => ?_
          by_cases hne : v = v₀
          · subst hne
            exact le_rfl
          · exact (hα v hv hne).le
        · exact Finset.le_sup' (fun w => intRealDot w α) hv₀
  · exact ⟨whitehead_norm, whitehead_cone⟩
  · intro S φ
    refine ⟨?_, ?_, ?_⟩
    · intro p
      refine Quotient.inductionOn p fun ⟨x, t⟩ => ?_
      change Quotient.mk (mappingTorusSetoid φ) (x, t + 0) =
        Quotient.mk (mappingTorusSetoid φ) (x, t)
      rw [add_zero]
    · intro s₁ s₂ p
      refine Quotient.inductionOn p fun ⟨x, t⟩ => ?_
      change Quotient.mk (mappingTorusSetoid φ) (x, t + s₂ + s₁) =
        Quotient.mk (mappingTorusSetoid φ) (x, t + (s₁ + s₂))
      have ht : t + s₂ + s₁ = t + (s₁ + s₂) := by ring
      rw [ht]
    · intro k x
      change Quotient.mk (mappingTorusSetoid φ) (x, 0 + (k : ℝ)) =
        Quotient.mk (mappingTorusSetoid φ) ((φ ^ k) x, 0)
      exact Quotient.sound ⟨k, rfl, by simp⟩
  · intro a b c d hdet htr
    let t : ℝ := ((a + d : ℤ) : ℝ)
    have ht3 : (3 : ℝ) ≤ t := by
      change (3 : ℝ) ≤ ((a + d : ℤ) : ℝ)
      exact_mod_cast (by omega : (3 : ℤ) ≤ a + d)
    let s : ℝ := Real.sqrt (t ^ 2 - 4)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = t ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    have hlam_gt : 1 < stretchFactor a d := by
      change 1 < (t + s) / 2
      linarith
    have hlam_ne : stretchFactor a d ≠ 0 := ne_of_gt (by linarith)
    have hquad : (stretchFactor a d) ^ 2 - t * (stretchFactor a d) + 1 = 0 := by
      change ((t + s) / 2) ^ 2 - t * ((t + s) / 2) + 1 = 0
      linear_combination (1 / 4 : ℝ) * hs2
    have hsum : stretchFactor a d + (stretchFactor a d)⁻¹ = t := by
      have hmul : (stretchFactor a d + (stretchFactor a d)⁻¹) * stretchFactor a d =
          t * stretchFactor a d := by
        rw [add_mul, inv_mul_cancel₀ hlam_ne]
        linarith
      exact mul_right_cancel₀ hlam_ne hmul
    have hquad_inv : ((stretchFactor a d)⁻¹) ^ 2 - t * (stretchFactor a d)⁻¹ + 1 = 0 := by
      rw [← hsum, add_mul, mul_inv_cancel₀ hlam_ne]
      ring
    have hb_ne : b ≠ 0 := by
      intro hb
      subst hb
      have had : a * d = 1 := by linarith
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    let ψ : Equiv.Perm PuncturedTorus :=
      { toFun := fun ⟨x, hx⟩ => ⟨sl2TorusMap a b c d x, fun h => hx (by
          have h' := congrArg (sl2TorusMap d (-b) (-c) a) h
          rwa [sl2TorusMap_left_inv hdet, sl2TorusMap_origin] at h')⟩
        invFun := fun ⟨x, hx⟩ => ⟨sl2TorusMap d (-b) (-c) a x, fun h => hx (by
          have h' := congrArg (sl2TorusMap a b c d) h
          rwa [sl2TorusMap_right_inv hdet, sl2TorusMap_origin] at h')⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (sl2TorusMap_left_inv hdet x)
        right_inv := fun ⟨x, _⟩ => Subtype.ext (sl2TorusMap_right_inv hdet x) }
    refine ⟨⟨ψ, fun p hq => rfl⟩, hlam_gt, hsum, ?_, ?_⟩
    · exact hyperbolic_eigenvector hdet hb_ne hquad
    · exact hyperbolic_eigenvector hdet hb_ne hquad_inv
  · refine ⟨mosher_consistent, ?_⟩
    intro α hα
    rw [whitehead_cone] at hα
    have hα0 : 0 < α 0 := by exact_mod_cast hα.1
    have hα1 : 0 < α 1 := by exact_mod_cast hα.2
    let w : Fin 4 → ℕ := ![(α 0).toNat, (α 1).toNat, (α 0 + α 1).toNat, (α 1).toNat]
    have hsw : switchConsistent w := by
      simp only [switchConsistent, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      omega
    have hpos : ∀ i : Fin 4, 0 < w i := by
      intro i
      fin_cases i <;> simp [w] <;> omega
    have hcc : carriedClass w = α := by
      ext i
      fin_cases i <;> simp [carriedClass, w] <;> omega
    have hccR : carriedClassReal w = fun i => (α i : ℝ) := by
      funext i
      simp [carriedClassReal, hcc]
    refine ⟨w, hsw, hpos, hcc, ?_⟩
    rw [← hccR]
    exact (mosher_consistent w hsw).1
