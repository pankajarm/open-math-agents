import OMAStatements.S_arxiv_2208_09060_c2
import Mathlib

open scoped Classical

namespace PosetContact
open OMA.S_arxiv_2208_09060_c2
open Matrix

section iso
variable {P Q : Type} [Fintype P] [PartialOrder P] [Fintype Q] [PartialOrder Q]

private theorem typeA_sub (e : P ≃o Q) (X : Matrix Q Q ℂ) (h : TypeA Q X) :
    TypeA P (X.submatrix e e) := by
  refine ⟨fun i j hij => h.1 _ _ (fun h' => hij (e.le_iff_le.1 h')), ?_⟩
  rw [← h.2]
  exact Equiv.sum_comp e.toEquiv fun i => X i i

private noncomputable def pull (e : P ≃o Q) (φ : Matrix P P ℂ →ₗ[ℂ] ℂ) : Matrix Q Q ℂ →ₗ[ℂ] ℂ :=
  φ ∘ₗ (Matrix.reindexLinearEquiv ℂ ℂ e.symm.toEquiv e.symm.toEquiv).toLinearMap

private theorem pull_apply (e : P ≃o Q) (φ : Matrix P P ℂ →ₗ[ℂ] ℂ) (X : Matrix Q Q ℂ) :
    pull e φ X = φ (X.submatrix e e) := rfl

private theorem sub_sub (e : P ≃o Q) (X : Matrix Q Q ℂ) :
    (X.submatrix e e).submatrix e.symm e.symm = X := by
  ext i j; simp

private theorem sub_sub' (e : P ≃o Q) (X : Matrix P P ℂ) :
    (X.submatrix e.symm e.symm).submatrix e e = X := by
  ext i j; simp

private theorem rad_sub (e : P ≃o Q) (φ : Matrix P P ℂ →ₗ[ℂ] ℂ) (X : Matrix Q Q ℂ) :
    InRadical Q (pull e φ) X ↔ InRadical P φ (X.submatrix e e) := by
  have hm : ∀ X Y : Matrix Q Q ℂ, (X * Y - Y * X).submatrix e e =
      X.submatrix e e * Y.submatrix e e - Y.submatrix e e * X.submatrix e e := by
    intro X Y
    have h1 : ∀ X Y : Matrix Q Q ℂ, (X * Y).submatrix e e = X.submatrix e e * Y.submatrix e e :=
      fun X Y => (Matrix.submatrix_mul_equiv X Y e e.toEquiv e).symm
    rw [← h1, ← h1]; rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨typeA_sub e X h1, fun Y hY => ?_⟩
    have := h2 (Y.submatrix e.symm e.symm) (typeA_sub e.symm Y hY)
    rwa [pull_apply, hm, sub_sub'] at this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun Y hY => ?_⟩
    · have := typeA_sub e.symm _ h1
      rwa [sub_sub] at this
    · rw [pull_apply, hm]; exact h2 _ (typeA_sub e Y hY)

private theorem frob_iso (e : P ≃o Q) (h : Frobenius P) : Frobenius Q := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨pull e φ, fun X hX => ?_⟩
  have := hφ _ ((rad_sub e φ X).1 hX)
  rw [← sub_sub e X, this]; rfl

private theorem contact_iso (e : P ≃o Q) (h : Contact P) : Contact Q := by
  obtain ⟨φ, B, hB, hφ⟩ := h
  refine ⟨pull e φ, B.submatrix e.symm e.symm, ?_, fun X => ?_⟩
  · rwa [pull_apply, sub_sub']
  · rw [rad_sub, hφ]
    refine exists_congr fun c => ⟨fun h => ?_, fun h => ?_⟩
    · rw [← sub_sub e X, h]; rfl
    · rw [h]
      change c • (B.submatrix e.symm e.symm).submatrix e e = _
      rw [sub_sub']

end iso

section sum
variable {P Q : Type} [Fintype P] [PartialOrder P] [Fintype Q] [PartialOrder Q]

omit [PartialOrder P] [PartialOrder Q] in
private theorem trace_fb (A : Matrix P P ℂ) (D : Matrix Q Q ℂ) :
    (fromBlocks A 0 0 D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- The central element of the algebra of a disjoint sum. -/
private noncomputable def Z (P Q : Type) [Fintype P] [Fintype Q] : Matrix (P ⊕ Q) (P ⊕ Q) ℂ :=
  fromBlocks ((Fintype.card Q : ℂ) • 1) 0 0 (-(Fintype.card P : ℂ) • 1)

private theorem blocks (X : Matrix (P ⊕ Q) (P ⊕ Q) ℂ) (h : TypeA (P ⊕ Q) X) :
    ∃ A D, X = fromBlocks A 0 0 D ∧ (∀ i j, ¬ i ≤ j → A i j = 0) ∧ (∀ i j, ¬ i ≤ j → D i j = 0) ∧
      A.trace + D.trace = 0 := by
  refine ⟨X.toBlocks₁₁, X.toBlocks₂₂, ?_, fun i j hij => h.1 _ _ (by simpa using hij),
    fun i j hij => h.1 _ _ (by simpa using hij), ?_⟩
  · conv_lhs => rw [← fromBlocks_toBlocks X]
    congr 1
    · ext i j; exact h.1 _ _ (by simp)
    · ext i j; exact h.1 _ _ (by simp)
  · have := h.2
    rw [← this, Matrix.trace, Matrix.trace, Matrix.trace, Fintype.sum_sum_type]; rfl

private theorem typeA_blocks (A : Matrix P P ℂ) (D : Matrix Q Q ℂ) (hA : ∀ i j, ¬ i ≤ j → A i j = 0)
    (hD : ∀ i j, ¬ i ≤ j → D i j = 0) (h : A.trace + D.trace = 0) :
    TypeA (P ⊕ Q) (fromBlocks A 0 0 D) := by
  refine ⟨?_, by rw [trace_fb, h]⟩
  rintro (i | i) (j | j) hij
  · exact hA i j (by simpa using hij)
  · rfl
  · rfl
  · exact hD i j (by simpa using hij)

private theorem br (A A' : Matrix P P ℂ) (D D' : Matrix Q Q ℂ) :
    fromBlocks A 0 0 D * fromBlocks A' 0 0 D' - fromBlocks A' 0 0 D' * fromBlocks A 0 0 D =
      fromBlocks (A * A' - A' * A) 0 0 (D * D' - D' * D) := by
  rw [fromBlocks_multiply, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp [sub_eq_add_neg]

private theorem scal (c : ℂ) (i j : P) (h : ¬ i ≤ j) : (c • (1 : Matrix P P ℂ)) i j = 0 := by
  rw [Matrix.smul_apply, one_apply_ne (fun e => h e.le), smul_zero]

private theorem Z_rad (φ : Matrix (P ⊕ Q) (P ⊕ Q) ℂ →ₗ[ℂ] ℂ) (c : ℂ) :
    InRadical (P ⊕ Q) φ (c • Z P Q) := by
  have e : c • Z P Q = fromBlocks ((c * Fintype.card Q) • 1) 0 0 ((-(c * Fintype.card P)) • 1) := by
    rw [Z, fromBlocks_smul]; simp [smul_smul]
  rw [e]
  refine ⟨typeA_blocks _ _ (scal _) (scal _) ?_, fun Y hY => ?_⟩
  · rw [trace_smul, trace_smul, trace_one, trace_one]; simp only [smul_eq_mul]; ring
  · obtain ⟨A, D, rfl, _⟩ := blocks Y hY
    rw [br]
    simp

/-- Traceless part. -/
private noncomputable def pr (P : Type) [Fintype P] : Matrix P P ℂ →ₗ[ℂ] Matrix P P ℂ :=
  LinearMap.id - (Matrix.traceLinearMap P ℂ ℂ).smulRight ((Fintype.card P : ℂ)⁻¹ • (1 : Matrix P P ℂ))

omit [PartialOrder P] in
private theorem pr_apply (A : Matrix P P ℂ) :
    pr P A = A - (A.trace * (Fintype.card P : ℂ)⁻¹) • (1 : Matrix P P ℂ) := by
  simp [pr, smul_smul]

private theorem pr_typeA [Nonempty P] (A : Matrix P P ℂ) (hA : ∀ i j, ¬ i ≤ j → A i j = 0) :
    TypeA P (pr P A) := by
  rw [pr_apply]
  refine ⟨fun i j hij => by rw [Matrix.sub_apply, hA i j hij, scal _ i j hij, sub_zero], ?_⟩
  have : (Fintype.card P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [trace_sub, trace_smul, trace_one, smul_eq_mul]
  field_simp; ring

private theorem br_pr_left (A Y : Matrix P P ℂ) : pr P A * Y - Y * pr P A = A * Y - Y * A := by
  rw [pr_apply, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel

private theorem br_pr_right (A Y : Matrix P P ℂ) : A * pr P Y - pr P Y * A = A * Y - Y * A := by
  rw [pr_apply, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel

private theorem pr_br (A Y : Matrix P P ℂ) : pr P (A * Y - Y * A) = A * Y - Y * A := by
  rw [pr_apply, trace_sub, trace_mul_comm A Y, sub_self, zero_mul, zero_smul, sub_zero]

private theorem frob_of_contact [Nonempty P] [Nonempty Q] (h : Contact (P ⊕ Q)) :
    Frobenius P ∧ Frobenius Q := by
  obtain ⟨φ, B, hB, hφ⟩ := h
  have hp : (Fintype.card P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hq : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨p0⟩ := ‹Nonempty P›
  obtain ⟨q0⟩ := ‹Nonempty Q›
  obtain ⟨c, hc⟩ := (hφ (Z P Q)).1 (by have := Z_rad (P := P) (Q := Q) φ 1; rwa [one_smul] at this)
  -- every element of the radical is a multiple of `Z`
  have hc0 : c ≠ 0 := by
    rintro rfl
    have := congrFun (congrFun hc (Sum.inl p0)) (Sum.inl p0)
    simp [Z] at this
  have hrad : ∀ X, InRadical (P ⊕ Q) φ X → ∃ k : ℂ, X = k • Z P Q := by
    intro X hX
    obtain ⟨k, rfl⟩ := (hφ X).1 hX
    exact ⟨k * c⁻¹, by rw [hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]⟩
  constructor
  · refine ⟨φ ∘ₗ { toFun := fun A => fromBlocks A 0 0 (0 : Matrix Q Q ℂ)
                   map_add' := fun A B => by rw [fromBlocks_add]; simp
                   map_smul' := fun k A => by rw [RingHom.id_apply, fromBlocks_smul]; simp }, ?_⟩
    rintro X ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := hrad (fromBlocks X 0 0 0) ⟨typeA_blocks _ _ h1.1 (fun _ _ _ => rfl) (by
      rw [h1.2, trace_zero, add_zero]), fun Y hY => by
        obtain ⟨A, D, rfl, hA, _⟩ := blocks Y hY
        rw [br]
        have : Nonempty P := ⟨p0⟩
        have h3 := h2 _ (pr_typeA A hA)
        rw [br_pr_right] at h3
        rw [zero_mul, mul_zero, sub_zero]
        exact h3⟩
    have hk0 : k = 0 := by
      have := congrFun (congrFun hk (Sum.inr q0)) (Sum.inr q0)
      simpa [Z] using this
    rw [hk0, zero_smul] at hk
    ext i j
    exact congrFun (congrFun hk (Sum.inl i)) (Sum.inl j)
  · refine ⟨φ ∘ₗ { toFun := fun A => fromBlocks (0 : Matrix P P ℂ) 0 0 A
                   map_add' := fun A B => by rw [fromBlocks_add]; simp
                   map_smul' := fun k A => by rw [RingHom.id_apply, fromBlocks_smul]; simp }, ?_⟩
    rintro X ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := hrad (fromBlocks 0 0 0 X) ⟨typeA_blocks _ _ (fun _ _ _ => rfl) h1.1 (by
      rw [h1.2, trace_zero, add_zero]), fun Y hY => by
        obtain ⟨A, D, rfl, _, hD, _⟩ := blocks Y hY
        rw [br]
        have : Nonempty Q := ⟨q0⟩
        have h3 := h2 _ (pr_typeA D hD)
        rw [br_pr_right] at h3
        rw [zero_mul, mul_zero, sub_zero]
        exact h3⟩
    have hk0 : k = 0 := by
      have := congrFun (congrFun hk (Sum.inl p0)) (Sum.inl p0)
      simpa [Z] using this
    rw [hk0, zero_smul] at hk
    ext i j
    exact congrFun (congrFun hk (Sum.inr i)) (Sum.inr j)

private theorem contact_of_frob [Nonempty P] [Nonempty Q] (h1 : Frobenius P) (h2 : Frobenius Q) :
    Contact (P ⊕ Q) := by
  obtain ⟨φ₁, h1⟩ := h1
  obtain ⟨φ₂, h2⟩ := h2
  have hp : (Fintype.card P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hq : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let φ : Matrix (P ⊕ Q) (P ⊕ Q) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => φ₁ (pr P X.toBlocks₁₁) + φ₂ (pr Q X.toBlocks₂₂) + X.toBlocks₁₁.trace
      map_add' := fun X Y => by
        have e1 : (X + Y).toBlocks₁₁ = X.toBlocks₁₁ + Y.toBlocks₁₁ := rfl
        have e2 : (X + Y).toBlocks₂₂ = X.toBlocks₂₂ + Y.toBlocks₂₂ := rfl
        rw [e1, e2, map_add, map_add, map_add, map_add, trace_add]; ring
      map_smul' := fun c X => by
        have e1 : (c • X).toBlocks₁₁ = c • X.toBlocks₁₁ := rfl
        have e2 : (c • X).toBlocks₂₂ = c • X.toBlocks₂₂ := rfl
        rw [e1, e2, map_smul, map_smul, map_smul, map_smul, trace_smul]
        simp only [smul_eq_mul, RingHom.id_apply]; ring }
  have hφ : ∀ A D, φ (fromBlocks A 0 0 D) = φ₁ (pr P A) + φ₂ (pr Q D) + A.trace := fun _ _ => rfl
  have pr1 : ∀ {R : Type} [Fintype R] [Nonempty R] (c : ℂ), pr R (c • 1) = 0 := by
    intro R _ _ c
    have : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [pr_apply, trace_smul, trace_one, smul_eq_mul, mul_assoc, mul_inv_cancel₀ this, mul_one, sub_self]
  refine ⟨φ, Z P Q, ?_, fun X => ⟨fun hX => ?_, ?_⟩⟩
  · rw [Z, hφ, pr1, pr1, trace_smul, trace_one, map_zero, map_zero, zero_add, zero_add, smul_eq_mul]
    exact mul_ne_zero hq hp
  · obtain ⟨A, D, rfl, hA, hD, ht⟩ := blocks X hX.1
    have a0 : pr P A = 0 := h1 _ ⟨pr_typeA A hA, fun Y hY => by
      have := hX.2 (fromBlocks Y 0 0 0) (typeA_blocks _ _ hY.1 (fun _ _ _ => rfl) (by
        rw [hY.2, trace_zero, add_zero]))
      rw [br, hφ, mul_zero, zero_mul, sub_zero, pr_br, map_zero, map_zero, add_zero, trace_sub,
        trace_mul_comm A Y, sub_self, add_zero] at this
      rw [br_pr_left]; exact this⟩
    have d0 : pr Q D = 0 := h2 _ ⟨pr_typeA D hD, fun Y hY => by
      have := hX.2 (fromBlocks 0 0 0 Y) (typeA_blocks _ _ (fun _ _ _ => rfl) hY.1 (by
        rw [hY.2, trace_zero, add_zero]))
      rw [br, hφ, mul_zero, zero_mul, sub_zero, pr_br, map_zero, map_zero, zero_add, trace_zero,
        add_zero] at this
      rw [br_pr_left]; exact this⟩
    rw [pr_apply, sub_eq_zero] at a0 d0
    refine ⟨A.trace * (Fintype.card P : ℂ)⁻¹ * (Fintype.card Q : ℂ)⁻¹, ?_⟩
    have ht' : D.trace = -A.trace := by linear_combination ht
    rw [Z, fromBlocks_smul, smul_zero, smul_zero, smul_smul, smul_smul]
    congr 1
    · conv_lhs => rw [a0]
      congr 1; field_simp
    · conv_lhs => rw [d0, ht']
      congr 1; field_simp
  · rintro ⟨c, rfl⟩
    exact Z_rad φ c

private theorem not_frob_sum [Nonempty P] [Nonempty Q] : ¬ Frobenius (P ⊕ Q) := by
  rintro ⟨φ, hφ⟩
  have h := hφ _ (Z_rad φ 1)
  obtain ⟨p0⟩ := ‹Nonempty P›
  have := congrFun (congrFun h (Sum.inl p0)) (Sum.inl p0)
  simp [Z] at this

end sum

/-- A split poset is the disjoint sum of its parts. -/
private noncomputable def splitIso (P : Type) [PartialOrder P] (S : Set P) (h : Splits P S) :
    S ⊕ (Sᶜ : Set P) ≃o P where
  toEquiv := Equiv.Set.sumCompl S
  map_rel_iff' := by
    rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩)
    · simp
    · simpa using (h.2.2 a ha b hb).1
    · simpa using (h.2.2 b hb a ha).2
    · simp

private theorem part1 (P : Type) [Fintype P] [PartialOrder P] (S : Set P) (h : Splits P S) :
    Contact P ↔ Frobenius S ∧ Frobenius (Sᶜ : Set P) := by
  have h1 : Nonempty S := h.1.to_subtype
  have h2 : Nonempty (Sᶜ : Set P) := h.2.1.to_subtype
  exact ⟨fun hc => frob_of_contact (contact_iso (splitIso P S h).symm hc),
    fun hf => contact_iso (splitIso P S h) (contact_of_frob hf.1 hf.2)⟩

private theorem part2 (P : Type) [Fintype P] [PartialOrder P] (S : Set P) (hf : Frobenius P) :
    ¬ Splits P S := by
  intro h
  have h1 : Nonempty S := h.1.to_subtype
  have h2 : Nonempty (Sᶜ : Set P) := h.2.1.to_subtype
  exact not_frob_sum (frob_iso (splitIso P S h).symm hf)

/-- The left copy of `P` in `P ⊕ P`. -/
private noncomputable def leftIso (P : Type) [PartialOrder P] :
    P ≃o (Set.range (Sum.inl : P → P ⊕ P)) where
  toEquiv := Equiv.ofInjective _ Sum.inl_injective
  map_rel_iff' := by
    intro a b
    change (Sum.inl a : P ⊕ P) ≤ Sum.inl b ↔ a ≤ b
    simp

private theorem split_double (P : Type) [PartialOrder P] [Nonempty P] :
    Splits (P ⊕ P) (Set.range Sum.inl) := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine ⟨⟨_, p, rfl⟩, ⟨Sum.inr p, by simp⟩, ?_⟩
  rintro _ ⟨a, rfl⟩ (b | b) hb
  · exact absurd ⟨b, rfl⟩ hb
  · simp

end PosetContact

open PosetContact OMA.S_arxiv_2208_09060_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_09060_c2.main := by
  refine ⟨part1, part2, fun T hT => ⟨fun h P _ _ hP hF => ?_, fun h P _ _ S hS n1 n2 => ?_⟩⟩
  · have : Nonempty P := hP.to_nonempty
    have hs := split_double P
    obtain ⟨a, b, hab⟩ := hP
    have hc : Contact (P ⊕ P) := contact_of_frob hF hF
    have := (h (P ⊕ P) _ hs ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, fun e => hab (Sum.inl_injective e)⟩
      ⟨Sum.inr a, by simp, Sum.inr b, by simp, fun e => hab (Sum.inr_injective e)⟩).1 hc
    have key : ∀ (A B : Type) (i : Fintype A) (o : PartialOrder A) (j : Fintype B) (o' : PartialOrder B),
        A ≃o B → @T A i o → @T B j o' := fun A B _ _ _ _ => hT A B
    exact key _ _ _ _ _ _ (leftIso P).symm this.1.2
  · rw [part1 P S hS]
    have t1 : Nontrivial S := n1.coe_sort
    have t2 : Nontrivial (Sᶜ : Set P) := n2.coe_sort
    exact ⟨fun hf => ⟨⟨hf.1, h _ t1 hf.1⟩, ⟨hf.2, h _ t2 hf.2⟩⟩, fun hf => ⟨hf.1.1, hf.2.1⟩⟩
