import OMAStatements.S_arxiv_2209_04910_c2
import Mathlib

namespace W30A
open OMA.S_arxiv_2209_04910_c2 Matrix

variable {K : Type} [Field K]

lemma mem_line (μ : K) (x : Fin 4 → K) : x ∈ line μ ↔ x 0 = x 2 ∧ x 1 = μ * x 3 := by
  unfold line
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp [mul_comm]
  · rintro ⟨h1, h2⟩
    refine ⟨x 3, x 0, ?_⟩
    ext i; fin_cases i <;> simp [h1, h2, mul_comm]

lemma cube_mul (A B : Matrix (Fin 2) (Fin 2) K) : cube (A * B) = cube A * cube B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cube, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

lemma cube_one : cube (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cube]

lemma act_mul (ℓ : Submodule K (Fin 4 → K)) (A B : GL (Fin 2) K) : act ℓ (A * B) = act (act ℓ A) B := by
  unfold act
  rw [← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun x => ?_
  simp [cube_mul, Matrix.vecMul_vecMul]

lemma act_one (ℓ : Submodule K (Fin 4 → K)) : act ℓ 1 = ℓ := by
  unfold act
  have : Matrix.vecMulLinear (cube (1 : GL (Fin 2) K).val) = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    simp [cube_one]
  rw [this, Submodule.map_id]

/-- The right action of `GL(2)` as an action of the opposite group. -/
abbrev actI : MulAction (GL (Fin 2) K)ᵐᵒᵖ (Submodule K (Fin 4 → K)) where
  smul A ℓ := act ℓ A.unop
  one_smul ℓ := act_one ℓ
  mul_smul A B ℓ := act_mul ℓ B.unop A.unop

/-- The matrices taking `ℓ_μ` into `ℓ_ν`, in characteristic 2. -/
lemma key [CharP K 2] {μ ν : K} (hν1 : ν ≠ 1) (A : GL (Fin 2) K)
    (h : act (line μ) A ≤ line ν) :
    μ = ν ∧ ((A.val 0 1 = 0 ∧ A.val 1 0 = 0 ∧ A.val 0 0 = A.val 1 1) ∨
      (A.val 0 0 = 0 ∧ A.val 1 1 = 0 ∧ A.val 1 0 ^ 2 = μ * A.val 0 1 ^ 2)) := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hdet : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two]; exact (Matrix.isUnit_iff_isUnit_det _).1 A.isUnit |>.ne_zero
  have e1 := (mem_line ν _).1 (h (Submodule.mem_map_of_mem (f := Matrix.vecMulLinear (cube A.val))
    ((mem_line μ ![1, 0, 1, 0]).2 (by simp))))
  have e2 := (mem_line ν _).1 (h (Submodule.mem_map_of_mem (f := Matrix.vecMulLinear (cube A.val))
    ((mem_line μ ![0, μ, 0, 1]).2 (by simp))))
  simp [cube, Matrix.vecMul, dotProduct, Fin.sum_univ_four] at e1 e2
  generalize A.val 0 0 = a at *
  generalize A.val 0 1 = c at *
  generalize A.val 1 0 = b at *
  generalize A.val 1 1 = d at *
  obtain ⟨p1, p2⟩ := e1
  obtain ⟨p3, p4⟩ := e2
  have hsq : ∀ x y : K, x ^ 2 = y ^ 2 → x = y := fun x y hxy => by
    have : (x - y) ^ 2 = 0 := by linear_combination hxy + (y ^ 2 - x * y) * h2
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have q1 : a * ((a + b) ^ 2 - (c + d) ^ 2) = 0 := by
    linear_combination p1 + (a ^ 2 * b - a * b ^ 2 - a * c * d + b * c * d) * h2
  have q2 : c * ((a + b) ^ 2 - ν * (c + d) ^ 2) = 0 := by
    linear_combination p2 + (a * b * c - a * b * d - ν * c ^ 2 * d + ν * c * d ^ 2) * h2
  have q3 : b * ((μ * a ^ 2 + b ^ 2) - (μ * c ^ 2 + d ^ 2)) = 0 := by
    linear_combination p3 + (μ * a * c * d - μ * a ^ 2 * b) * h2
  have q4 : d * ((μ * a ^ 2 + b ^ 2) - ν * (μ * c ^ 2 + d ^ 2)) = 0 := by
    linear_combination p4 + (ν * μ * c ^ 2 * d - μ * a * b * c) * h2
  have hν : ν - 1 ≠ 0 := sub_ne_zero.2 hν1
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := by rintro rfl; simp at hdet
    have hc : c ≠ 0 := by rintro rfl; simp at hdet
    have q2' := (mul_eq_zero.1 q2).resolve_left hc
    have q3' := (mul_eq_zero.1 q3).resolve_left hb
    have hd : d = 0 := by
      by_contra hd
      have q4' := (mul_eq_zero.1 q4).resolve_left hd
      have : (ν - 1) * b ^ 2 = 0 := by linear_combination ν * q3' - q4'
      exact (mul_ne_zero hν (pow_ne_zero 2 hb)) this
    subst hd
    refine ⟨?_, Or.inr ⟨rfl, rfl, by linear_combination q3'⟩⟩
    have : (μ - ν) * c ^ 2 = 0 := by linear_combination q2' - q3'
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 hc))
  · have q1' := (mul_eq_zero.1 q1).resolve_left ha
    have hc : c = 0 := by
      by_contra hc
      have q2' := (mul_eq_zero.1 q2).resolve_left hc
      have t1 : (ν - 1) * (c + d) ^ 2 = 0 := by linear_combination q1' - q2'
      have t2 := (mul_eq_zero.1 t1).resolve_left hν
      have t3 : (a + b) ^ 2 = 0 := by linear_combination q1' + t2
      have t2' := pow_eq_zero_iff two_ne_zero |>.1 t2
      have t3' := pow_eq_zero_iff two_ne_zero |>.1 t3
      exact hdet (by linear_combination a * t2' - c * t3')
    subst hc
    have hd : d ≠ 0 := by rintro rfl; simp at hdet
    have q4' := (mul_eq_zero.1 q4).resolve_left hd
    have hb : b = 0 := by
      by_contra hb
      have q3' := (mul_eq_zero.1 q3).resolve_left hb
      have : (ν - 1) * d ^ 2 = 0 := by linear_combination q3' - q4'
      exact (mul_ne_zero hν (pow_ne_zero 2 hd)) this
    subst hb
    have had : a = d := hsq _ _ (by linear_combination q1')
    refine ⟨?_, Or.inl ⟨rfl, rfl, had⟩⟩
    subst had
    have : (μ - ν) * a ^ 2 = 0 := by linear_combination q4'
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 ha))

lemma finrank_line (μ : K) : Module.finrank K (line μ) = 2 := by
  unfold line
  have hli : LinearIndependent K ![(![0, μ, 0, 1] : Fin 4 → K), ![1, 0, 1, 0]] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h3 := congrFun h 3
    simp at h0 h3
    exact ⟨h3, h0⟩
  have := finrank_span_eq_card hli
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at this

/-- Conversely the listed matrices map `ℓ_μ` into itself. -/
lemma conv [CharP K 2] {μ : K} (A : GL (Fin 2) K)
    (h : (A.val 0 1 = 0 ∧ A.val 1 0 = 0 ∧ A.val 0 0 = A.val 1 1) ∨
      (A.val 0 0 = 0 ∧ A.val 1 1 = 0 ∧ A.val 1 0 ^ 2 = μ * A.val 0 1 ^ 2)) :
    act (line μ) A = line μ := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hle : act (line μ) A ≤ line μ := by
    unfold act
    rw [Submodule.map_le_iff_le_comap]
    intro x hx
    rw [mem_line] at hx
    rw [Submodule.mem_comap, mem_line]
    simp only [cube, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    generalize A.val 0 0 = a at *
    generalize A.val 0 1 = c at *
    generalize A.val 1 0 = b at *
    generalize A.val 1 1 = d at *
    obtain ⟨x1, x2⟩ := hx
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hb⟩
    · simp [x1, x2]; ring_nf; simp
    · simp [x1, x2]
      constructor
      · linear_combination x 3 * b * hb
      · linear_combination x 2 * c * hb
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hinj : Function.Injective (Matrix.vecMulLinear (cube A.val)) := by
    intro x y hxy
    have := congrArg (fun v => v ᵥ* cube (A⁻¹).val) hxy
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, ← cube_mul] at this
    rw [← Units.val_mul, mul_inv_cancel] at this
    simpa [cube_one] using this
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).symm

lemma act_line_iff [CharP K 2] {μ : K} (hμ1 : μ ≠ 1) (A : GL (Fin 2) K) :
    act (line μ) A = line μ ↔ ((A.val 0 1 = 0 ∧ A.val 1 0 = 0 ∧ A.val 0 0 = A.val 1 1) ∨
      (A.val 0 0 = 0 ∧ A.val 1 1 = 0 ∧ A.val 1 0 ^ 2 = μ * A.val 0 1 ^ 2)) :=
  ⟨fun h => (key hμ1 A h.le).2, conv A⟩

/-- The stabilizer of `ℓ_μ` in `GL(2, q)` has `2(q-1)` elements. -/
lemma card_stab [Fintype K] [CharP K 2] {μ : K} (hμ : μ ≠ 0) (hμ1 : μ ≠ 1) :
    Nat.card {A : GL (Fin 2) K // act (line μ) A = line μ} = 2 * (Fintype.card K - 1) := by
  classical
  obtain ⟨s, hs⟩ := FiniteField.isSquare_of_char_two (CharP.eq K (ringChar.charP K) ‹_›) μ
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hμ hs
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hsq : ∀ x y : K, x ^ 2 = y ^ 2 → x = y := fun x y hxy => by
    have : (x - y) ^ 2 = 0 := by linear_combination hxy + (y ^ 2 - x * y) * h2
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  let f : Kˣ ⊕ Kˣ → {A : GL (Fin 2) K // act (line μ) A = line μ} := Sum.elim
    (fun a => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : K), 0; 0, a] (by simp),
      (act_line_iff hμ1 _).2 (Or.inl (by simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]))⟩)
    (fun c => ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, (c : K); s * c, 0] (by simp [hs0]),
      (act_line_iff hμ1 _).2 (Or.inr (by
        simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]; rw [hs]; ring))⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro (a | a) (b | b) h <;>
        have h' := congrArg (fun A => A.1.val) h <;>
        have h0 := congrFun (congrFun h' 0) 0 <;> have h1 := congrFun (congrFun h' 0) 1 <;>
        simp [f, Matrix.GeneralLinearGroup.mkOfDetNeZero] at h0 h1
      · rw [Units.ext h0]
      · rw [Units.ext h1]
    · rintro ⟨A, hA⟩
      have hdet : A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 ≠ 0 := by
        rw [← Matrix.det_fin_two]; exact (Matrix.isUnit_iff_isUnit_det _).1 A.isUnit |>.ne_zero
      rcases (act_line_iff hμ1 A).1 hA with ⟨h1, h3, h4⟩ | ⟨h1, h3, h4⟩
      · have h0 : A.val 0 0 ≠ 0 := by intro h; rw [h, h1] at hdet; simp at hdet
        refine ⟨Sum.inl (Units.mk0 _ h0), Subtype.ext (Units.ext ?_)⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [f, Matrix.GeneralLinearGroup.mkOfDetNeZero, h1, h3, h4]
      · have h0 : A.val 0 1 ≠ 0 := by intro h; rw [h, h1] at hdet; simp at hdet
        have h5 : A.val 1 0 = s * A.val 0 1 := hsq _ _ (by rw [h4, hs]; ring)
        refine ⟨Sum.inr (Units.mk0 _ h0), Subtype.ext (Units.ext ?_)⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [f, Matrix.GeneralLinearGroup.mkOfDetNeZero, h1, h3, h5]
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_units]
  ring

/-- Orbit-stabilizer count. -/
lemma card_orbit [Fintype K] [CharP K 2] {μ : K} (hμ : μ ≠ 0) (hμ1 : μ ≠ 1) :
    2 * (Set.range (act (line μ))).ncard = Fintype.card K ^ 3 - Fintype.card K := by
  classical
  let _ := actI (K := K)
  have : Finite (GL (Fin 2) K)ᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
  let _ : Fintype (GL (Fin 2) K)ᵐᵒᵖ := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbit (GL (Fin 2) K)ᵐᵒᵖ (line μ)) := Fintype.ofFinite _
  let _ : Fintype (MulAction.stabilizer (GL (Fin 2) K)ᵐᵒᵖ (line μ)) := Fintype.ofFinite _
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (GL (Fin 2) K)ᵐᵒᵖ (line μ)
  have horb : MulAction.orbit (GL (Fin 2) K)ᵐᵒᵖ (line μ) = Set.range (act (line μ)) := by
    ext ℓ
    constructor
    · rintro ⟨A, rfl⟩; exact ⟨A.unop, rfl⟩
    · rintro ⟨A, rfl⟩; exact ⟨MulOpposite.op A, rfl⟩
  have hst : Nat.card (MulAction.stabilizer (GL (Fin 2) K)ᵐᵒᵖ (line μ)) = 2 * (Fintype.card K - 1) := by
    rw [← card_stab hμ hμ1]
    exact Nat.card_congr (MulOpposite.opEquiv.symm.subtypeEquiv fun A => Iff.rfl)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hst,
    Nat.card_congr MulOpposite.opEquiv.symm, Matrix.card_GL_field, horb, Nat.card_coe_set_eq] at h
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  generalize Fintype.card K = q at *
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hq
  have a1 : 1 + r + 1 - 1 = r + 1 := by omega
  have a2 : (1 + r + 1) ^ 2 - 1 = (r + 1) * (r + 3) := Nat.sub_eq_of_eq_add (by ring)
  have a3 : (1 + r + 1) ^ 2 - (1 + r + 1) = (r + 2) * (r + 1) := Nat.sub_eq_of_eq_add (by ring)
  have a4 : (1 + r + 1) ^ 3 - (1 + r + 1) = (r + 2) * (r + 1) * (r + 3) := Nat.sub_eq_of_eq_add (by ring)
  rw [a1, a2, a3] at h
  rw [a4]
  refine Nat.eq_of_mul_eq_mul_right (Nat.succ_pos r) ?_
  rw [Nat.succ_eq_add_one]
  linarith

lemma isO6 [CharP K 2] {μ : K} (hμ : μ ≠ 0) (hμ1 : μ ≠ 1) : IsO6 (line μ) := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have g1 : (![1, 0, 1, 0] : Fin 4 → K) ∈ line μ := (mem_line μ _).2 (by simp)
  have g2 : (![0, μ, 0, 1] : Fin 4 → K) ∈ line μ := (mem_line μ _).2 (by simp)
  have hμ' : μ - 1 ≠ 0 := sub_ne_zero.2 hμ1
  refine ⟨finrank_line μ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have := (mem_line μ _).1 ht
    simp at this
    obtain ⟨h1, h3⟩ := this
    have h4 : t * (t ^ 2 - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h4 with h | h
    · rw [h] at h3; apply hμ; rw [← h3]; ring
    · apply hμ1; linear_combination h - h3
  · intro ht
    have := (mem_line μ _).1 ht
    simp at this
  · intro t h
    have e1 := h _ g1
    have e2 := h _ g2
    simp at e1 e2
    have e3 : (t - 1) ^ 2 = 0 := by linear_combination e1 - (t ^ 2 + t) * h2
    have e4 : t = 1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 e3)
    subst e4
    exact hμ' (by linear_combination e2 + 2 * μ * h2)
  · intro h
    have := h _ g2
    simp at this
  · intro s p h
    have e1 := (h _).1 g1
    have e2 := (h _).1 g2
    simp at e1 e2
    obtain ⟨e1, e1'⟩ := e1
    obtain ⟨e2, e2'⟩ := e2
    exact hμ' (by linear_combination e2' - e1)
  · intro s p h
    have e1 := (h _).1 g1
    have e2 := (h _).1 g2
    simp at e1 e2
    obtain ⟨e1, e1'⟩ := e1
    obtain ⟨e2, e2'⟩ := e2
    have hs : s = 0 := by
      rcases e1' with h | h
      · exact absurd (show (1 : K) = 0 by linear_combination h - h2) one_ne_zero
      · exact h
    subst hs
    exact hμ' (by linear_combination e2' - (μ + p) * h2 - e1)

end W30A

open OMA.S_arxiv_2209_04910_c2 W30A in
theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04910_c2.main := by
  intro K _ _ _ μ hμ hμ1
  refine ⟨isO6 hμ hμ1, card_orbit hμ hμ1, ?_⟩
  intro ν _ hν1 hne
  rw [Set.disjoint_left]
  rintro _ ⟨A, rfl⟩ ⟨B, hB⟩
  apply hne
  have : act (line μ) (A * B⁻¹) = line ν := by
    rw [act_mul, ← hB, ← act_mul, mul_inv_cancel, act_one]
  exact (key hν1 _ this.le).1.symm
