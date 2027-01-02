import OMAStatements.S_mo_143288_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_143288_c2 Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {A P : Matrix V V ℝ}

private lemma solve (ha : A.PosDef) (x : V → ℝ) : A *ᵥ (A⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ha.isUnit), one_mulVec]

private lemma enSolve (ha : A.PosDef) (b : V → ℝ) :
    energy A (A⁻¹ *ᵥ b) = energy A⁻¹ b := by
  unfold energy
  rw [solve ha, dotProduct_comm]

omit [DecidableEq V] in
private lemma enSub (ha : A.PosDef) (x y : V → ℝ) :
    energy A (x - y) = energy A x - 2 * (y ⬝ᵥ (A *ᵥ x)) + energy A y := by
  have ht : Aᵀ = A := (conjTranspose_eq_transpose_of_trivial A).symm.trans ha.1.eq
  have h := dotProduct_transpose_mulVec A x y
  rw [ht] at h
  unfold energy
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, h]
  ring

omit [DecidableEq V] in
private lemma enn (ha : A.PosDef) (v : V → ℝ) : 0 ≤ energy A v := by
  simpa [energy] using ha.posSemidef.dotProduct_mulVec_nonneg v

private lemma compareSolves (ha : A.PosDef) (hp : P.PosDef) {κ : ℝ} (hk : 0 < κ)
    (h : ∀ v, energy P v ≤ κ * energy A v) (b : V → ℝ) :
    energy A⁻¹ b ≤ κ * energy P⁻¹ b := by
  have hq := enn hp (κ • (P⁻¹ *ᵥ b) - A⁻¹ *ᵥ b)
  have he : energy P (κ • (P⁻¹ *ᵥ b)) = κ * (κ * energy P⁻¹ b) := by
    rw [← enSolve hp]
    unfold energy
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [enSub hp, he, mulVec_smul, solve hp, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (A⁻¹ *ᵥ b) b] at hq
  have hv := h (A⁻¹ *ᵥ b)
  rw [enSolve ha] at hv
  apply le_of_mul_le_mul_left _ hk
  change _ - 2 * (κ * energy A⁻¹ b) + _ ≥ 0 at hq
  linarith

private lemma dense {S : Matrix V V ℝ} {c : ℝ} (hs : Lap S) (hc : 0 < c)
    (conn : ∀ i j, Relation.ReflTransGen (fun u v => S u v < 0) i j)
    (hp : (S + c • (1 : Matrix V V ℝ)).PosDef) (i j : V) :
    0 < (S + c • (1 : Matrix V V ℝ))⁻¹ i j := by
  let Q := S + c • (1 : Matrix V V ℝ)
  let v : V → ℝ := fun k => Q⁻¹ k j
  let f := fun u k => S u k * (v k - v u)
  have eq (u : V) : (∑ k, f u k) + c * v u = if u = j then 1 else 0 := by
    have h := congrArg (fun M : Matrix V V ℝ => M u j)
      (mul_nonsing_inv Q ((isUnit_iff_isUnit_det _).mp hp.isUnit))
    change (Q * Q⁻¹) u j = (1 : Matrix V V ℝ) u j at h
    have h' : Q * Q⁻¹ = S * Q⁻¹ + c • Q⁻¹ := by
      change (S + c • (1 : Matrix V V ℝ)) * _ = _
      rw [add_mul, smul_mul_assoc, one_mul]
    rw [h', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_apply, one_apply] at h
    simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs.2.1 u, zero_mul, sub_zero]
    exact h
  have temp (u : V) (h : ∀ k, v u ≤ v k) : ∀ k ∈ Finset.univ, f u k ≤ 0 := by
    intro k _
    by_cases hk : u = k
    · subst k
      simp [f]
    exact mul_nonpos_of_nonpos_of_nonneg (hs.2.2 u k hk) (sub_nonneg.mpr (h k))
  have rhs (u : V) : 0 ≤ (∑ k, f u k) + c * v u := by
    rw [eq]
    split <;> simp
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ v ⟨i, Finset.mem_univ _⟩
  have nonneg (u : V) : 0 ≤ v u := by
    apply le_trans _ (hm u (Finset.mem_univ _))
    have hsum := Finset.sum_nonpos (temp m (fun k => hm k (Finset.mem_univ _)))
    by_contra! he
    linarith [rhs m, mul_neg_of_pos_of_neg hc he]
  have vanish (u : V) (hu : v u = 0) : (∑ k, f u k) = 0 := by
    have hsum := Finset.sum_nonpos (temp u (fun k => hu.le.trans (nonneg k)))
    have hh := rhs u
    rw [hu, mul_zero] at hh
    linarith
  have step (u w : V) (huw : S u w < 0) (hu : v u = 0) : v w = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonpos (temp u (fun k => hu.le.trans (nonneg k)))).mp
      (vanish u hu) w (Finset.mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left huw.ne)).trans hu
  change 0 < v i
  by_contra! bad
  have start := le_antisymm bad (nonneg i)
  have propagate (w : V) (path : Relation.ReflTransGen (fun u z => S u z < 0) i w) :
      v w = 0 := by
    induction path with
    | refl => exact start
    | tail _ edge ih => exact step _ _ edge ih
  have hj := propagate j (conn i j)
  have hh := eq j
  rw [vanish j hj, hj, if_pos rfl] at hh
  simp at hh

theorem OMA.solution : type_of% @OMA.S_mo_143288_c2.main := by
  intro V _ _ L S κ c hl hs conn hk hc approx A P
  have h0 : 0 < κ := lt_of_lt_of_le zero_lt_one hk
  have hi : (c • (1 : Matrix V V ℝ)).PosDef := PosDef.one.smul hc
  have ha : A.PosDef := by
    dsimp [A]
    rw [add_comm]
    exact hi.add_posSemidef hl.1
  have hp : P.PosDef := by
    dsimp [P]
    rw [add_comm]
    exact hi.add_posSemidef hs.1
  have shift (M : Matrix V V ℝ) (v : V → ℝ) :
      energy (M + c • (1 : Matrix V V ℝ)) v =
        energy M v + energy (c • (1 : Matrix V V ℝ)) v := by
    unfold energy
    rw [add_mulVec, dotProduct_add]
  have sandwich (v : V → ℝ) : energy A v ≤ energy P v ∧ energy P v ≤ κ * energy A v := by
    dsimp [A, P]
    rw [shift, shift]
    obtain ⟨h1,h2⟩ := approx v
    constructor
    · exact add_le_add_left h1 _
    rw [mul_add]
    exact add_le_add h2 (le_mul_of_one_le_left (enn hi v) hk)
  have upper := compareSolves ha hp h0 (fun v => (sandwich v).2)
  refine ⟨ha, hp, ?_, dense hs hc conn hp, ?_, ?_⟩
  · intro i j hij
    simp [P, Matrix.one_apply, hij]
  · intro b
    refine ⟨?_, upper b⟩
    simpa using compareSolves hp ha (show (0 : ℝ) < 1 from zero_lt_one)
      (fun v => by simpa using (sandwich v).1) b
  intro e n
  let T := fun x => x - P⁻¹ *ᵥ (A *ᵥ x)
  have dec (x : V → ℝ) : energy A (T x) ≤ (1 - κ⁻¹) * energy A x := by
    have h1 := (sandwich (P⁻¹ *ᵥ (A *ᵥ x))).1
    rw [enSolve hp] at h1
    have h2 := upper (A *ᵥ x)
    rw [← enSolve ha, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp ha.isUnit),
      one_mulVec] at h2
    have h3 : κ⁻¹ * energy A x ≤ energy P⁻¹ (A *ᵥ x) := (inv_mul_le_iff₀ h0).mpr h2
    dsimp [T]
    rw [enSub ha, dotProduct_comm (P⁻¹ *ᵥ (A *ᵥ x))]
    change _ - 2 * energy P⁻¹ (A *ᵥ x) + _ ≤ _
    linarith
  change energy A (T^[n] e) ≤ _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (dec _).trans (mul_le_mul_of_nonneg_left ih
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hk)))
