import OMAStatements.S_mo_483607_c2
import Mathlib

namespace OMA.S_mo_483607_c2

/-- Real quaternion structure on a 2 by 2 matrix. -/
def IsH (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop := M 1 1 = star (M 0 0) ∧ M 1 0 = - star (M 0 1)

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

lemma IsH.add {M N : M2} (h : IsH M) (k : IsH N) : IsH (M + N) := by
  constructor <;> simp only [Matrix.add_apply, h.1, h.2, k.1, k.2, star_add]; ring

lemma IsH.mul {M N : M2} (h : IsH M) (k : IsH N) : IsH (M * N) := by
  constructor <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, h.1, h.2, k.1, k.2, star_add, star_mul', star_neg, star_star] <;> ring

lemma IsH.smul {M : M2} (h : IsH M) {r : ℂ} (hr : star r = r) : IsH (r • M) := by
  constructor <;> simp only [Matrix.smul_apply, smul_eq_mul, h.1, h.2, star_mul', hr] ; ring

lemma IsH.one : IsH 1 := by constructor <;> simp

lemma IsH.trR {M : M2} (h : IsH M) : star M.trace = M.trace := by
  rw [Matrix.trace_fin_two, h.1, star_add, star_star, add_comm]

lemma IsH.detR {M : M2} (h : IsH M) : M.det = ((Complex.normSq (M 0 0) + Complex.normSq (M 0 1) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, h.1, h.2]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  simp only [Complex.star_def]; ring

lemma IsH.eq_zero {M : M2} (h : IsH M) (h0 : M.det = 0) : M = 0 := by
  rw [h.detR] at h0
  have h1 : Complex.normSq (M 0 0) + Complex.normSq (M 0 1) = 0 := by exact_mod_cast h0
  have h2 := Complex.normSq_nonneg (M 0 0)
  have h3 := Complex.normSq_nonneg (M 0 1)
  have h4 : M 0 0 = 0 := Complex.normSq_eq_zero.1 (by linarith)
  have h5 : M 0 1 = 0 := Complex.normSq_eq_zero.1 (by linarith)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h4, h5, h.1, h.2]

lemma sq_tr0 {a : M2} (h : a.trace = 0) : a * a = (-a.det) • (1 : M2) := by
  rw [Matrix.trace_fin_two] at h
  have h1 : a 1 1 = - a 0 0 := by linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, h1] <;> ring

lemma anti_tr0 {a b : M2} (h : a.trace = 0) (k : b.trace = 0) : a * b + b * a = (a * b).trace • (1 : M2) := by
  rw [Matrix.trace_fin_two] at h k
  have h1 : a 1 1 = - a 0 0 := by linear_combination h
  have k1 : b 1 1 = - b 0 0 := by linear_combination k
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, h1, k1] <;> ring

/-- Intertwiner for anticommuting elements. -/
lemma inter {a c a' c' : M2} {α δ : ℂ} (hα : α ≠ 0) (hδ : δ ≠ 0) (hδr : star δ = δ)
    (Ha : IsH a) (Hc : IsH c) (Ha' : IsH a') (Hc' : IsH c')
    (aa : a * a = (-α) • (1 : M2)) (aa' : a' * a' = (-α) • (1 : M2))
    (cc : c * c = (-δ) • (1 : M2)) (cc' : c' * c' = (-δ) • (1 : M2))
    (ac : a * c = -(c * a)) (ac' : a' * c' = -(c' * a')) :
    ∃ T : M2, IsH T ∧ T ≠ 0 ∧ T * a = a' * T ∧ T * c = c' * T := by
  have can : ∀ {x : M2}, x * a = 0 → x = 0 := by
    intro x hx
    have : x * a * a = 0 := by rw [hx, zero_mul]
    rw [mul_assoc, aa, Matrix.mul_smul, mul_one] at this
    exact (smul_eq_zero.1 this).resolve_left (neg_ne_zero.2 hα)
  have canc : ∀ {x : M2}, c * x = 0 → x = 0 := by
    intro x hx
    have : c * (c * x) = 0 := by rw [hx, mul_zero]
    rw [← mul_assoc, cc, Matrix.smul_mul, one_mul] at this
    exact (smul_eq_zero.1 this).resolve_left (neg_ne_zero.2 hδ)
  have h0 : ∃ t : M2, IsH t ∧ t ≠ 0 ∧ t * a = a' * t := by
    by_cases h : a' + a = 0
    · refine ⟨a' * c + c * a, (Ha'.mul Hc).add (Hc.mul Ha), ?_, ?_⟩
      · have h1 : a' = -a := eq_neg_of_add_eq_zero_left h
        rw [h1, neg_mul, ac, neg_neg]
        intro h2
        have h3 : (2 : ℂ) • (c * a) = 0 := by rw [two_smul]; exact h2
        have h4 := can ((smul_eq_zero.1 h3).resolve_left two_ne_zero)
        rw [h4, mul_zero] at cc
        have := congrFun (congrFun cc 0) 0
        simp at this
        exact hδ this
      · rw [add_mul, mul_add, ← mul_assoc a' a' c, aa', mul_assoc c a a, aa, mul_assoc]
        simp [add_comm]
    · refine ⟨a' + a, Ha'.add Ha, h, ?_⟩
      rw [add_mul, mul_add, aa, aa', add_comm]
  obtain ⟨t, Ht, ht0, hta⟩ := h0
  have sol : ∀ t : M2, t * a = a' * t →
      (δ • t - c' * t * c) * a = a' * (δ • t - c' * t * c) ∧ (δ • t - c' * t * c) * c = c' * (δ • t - c' * t * c) := by
    intro t hta
    constructor
    · rw [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hta]
      congr 1
      calc c' * t * c * a = c' * t * (c * a) := by noncomm_ring
        _ = c' * t * (-(a * c)) := by rw [ac, neg_neg]
        _ = -(c' * (t * a) * c) := by noncomm_ring
        _ = -((c' * a') * t * c) := by rw [hta]; noncomm_ring
        _ = a' * c' * t * c := by rw [ac']; noncomm_ring
        _ = a' * (c' * t * c) := by noncomm_ring
    · have e1 : c' * t * c * c = (-δ) • (c' * t) := by rw [mul_assoc, cc, Matrix.mul_smul, mul_one]
      have e2 : c' * (c' * t * c) = (-δ) • (t * c) := by
        rw [mul_assoc c' t c, ← mul_assoc c' c', cc', Matrix.smul_mul, one_mul]
      rw [sub_mul, mul_sub, e1, e2, Matrix.smul_mul, Matrix.mul_smul, neg_smul, neg_smul]
      abel
  have HT : ∀ t : M2, IsH t → IsH (δ • t - c' * t * c) := by
    intro t Ht
    have : δ • t - c' * t * c = δ • t + (-1 : ℂ) • (c' * t * c) := by rw [neg_one_smul, sub_eq_add_neg]
    rw [this]
    exact (Ht.smul hδr).add (((Hc'.mul Ht).mul Hc).smul (by simp))
  by_cases h : δ • t - c' * t * c = 0
  · have hta2 : (t * a) * a = a' * (t * a) := by rw [hta, mul_assoc, hta]
    refine ⟨_, HT (t * a) (Ht.mul Ha), ?_, sol _ hta2⟩
    intro h2
    have h3 : c' * (t * a) * c = -(c' * t * c * a) := by
      calc c' * (t * a) * c = c' * t * (a * c) := by noncomm_ring
        _ = _ := by rw [ac]; noncomm_ring
    have h4 : c' * t * c = δ • t := (sub_eq_zero.1 h).symm
    rw [h3, h4, Matrix.smul_mul, sub_neg_eq_add, ← two_smul ℂ, smul_smul] at h2
    exact ht0 (can ((smul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero hδ)))
  · exact ⟨_, HT t Ht, h, sol t hta⟩

lemma core {a b a' b' : M2} (Ha : IsH a) (Hb : IsH b) (Ha' : IsH a') (Hb' : IsH b')
    (ta : a.trace = 0) (tb : b.trace = 0) (ta' : a'.trace = 0) (tb' : b'.trace = 0)
    (da : a.det = a'.det) (db : b.det = b'.det) (tab : (a * b).trace = (a' * b').trace) (hc : a * b ≠ b * a) :
    ∃ T : M2, IsH T ∧ T ≠ 0 ∧ T * a = a' * T ∧ T * b = b' * T := by
  have hα : a.det ≠ 0 := fun h => hc (by rw [Ha.eq_zero h]; simp)
  have hαr : star a.det = a.det := by rw [Ha.detR]; simp
  have hβr : star b.det = b.det := by rw [Hb.detR]; simp
  have hsr : star (a * b).trace = (a * b).trace := (Ha.mul Hb).trR
  have aa := sq_tr0 ta
  have aa' := sq_tr0 ta'
  have bb := sq_tr0 tb
  have bb' := sq_tr0 tb'
  have ab := anti_tr0 ta tb
  have ab' := anti_tr0 ta' tb'
  rw [← da] at aa'
  rw [← db] at bb'
  rw [← tab] at ab'
  generalize a.det = α at *
  generalize b.det = β at *
  generalize (a * b).trace = s at *
  have h2r : star (2 * α) = 2 * α := by rw [star_mul', hαr]; simp
  have Hc : IsH ((2 * α) • b + s • a) := (Hb.smul h2r).add (Ha.smul hsr)
  have Hc' : IsH ((2 * α) • b' + s • a') := (Hb'.smul h2r).add (Ha'.smul hsr)
  have sq : ∀ {a b : M2}, a * a = (-α) • (1 : M2) → b * b = (-β) • (1 : M2) → a * b + b * a = s • (1 : M2) →
      ((2 * α) • b + s • a) * ((2 * α) • b + s • a) = (-(4 * α ^ 2 * β - α * s ^ 2)) • (1 : M2) := by
    intro a b aa bb ab
    have : ((2 * α) • b + s • a) * ((2 * α) • b + s • a)
        = (4 * α ^ 2) • (b * b) + (2 * α * s) • (a * b + b * a) + (s ^ 2) • (a * a) := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
      module
    rw [this, aa, bb, ab]
    module
  have anti : ∀ {a b : M2}, a * a = (-α) • (1 : M2) → a * b + b * a = s • (1 : M2) →
      a * ((2 * α) • b + s • a) = -(((2 * α) • b + s • a) * a) := by
    intro a b aa ab
    have : a * ((2 * α) • b + s • a) + ((2 * α) • b + s • a) * a = (2 * α) • (a * b + b * a) + (2 * s) • (a * a) := by
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
      module
    rw [aa, ab] at this
    apply eq_neg_of_add_eq_zero_left
    rw [this]
    module
  have hδ : 4 * α ^ 2 * β - α * s ^ 2 ≠ 0 := by
    intro h0
    have h1 := sq aa bb ab
    rw [h0, neg_zero, zero_smul] at h1
    have h2 : ((2 * α) • b + s • a).det = 0 := by
      have := congrArg Matrix.det h1
      rw [Matrix.det_mul, Matrix.det_zero] at this
      exact mul_self_eq_zero.1 this
    have h3 := Hc.eq_zero h2
    apply hc
    have h4 : (2 * α) • (a * b) = (2 * α) • (b * a) := by
      have e1 : a * ((2 * α) • b + s • a) = ((2 * α) • b + s • a) * a := by rw [h3]; simp
      simpa [mul_add, add_mul] using e1
    exact smul_right_injective _ (mul_ne_zero two_ne_zero hα) h4
  obtain ⟨T, HT, hT, h1, h2⟩ := inter hα hδ (by
      simp only [star_sub, star_mul', star_pow, hαr, hβr, hsr]; simp) Ha Hc Ha' Hc' aa aa' (sq aa bb ab) (sq aa' bb' ab')
      (anti aa ab) (anti aa' ab')
  refine ⟨T, HT, hT, h1, ?_⟩
  have h3 : (2 * α) • (T * b) = (2 * α) • (b' * T) := by
    simpa [mul_add, add_mul, h1] using h2
  exact smul_right_injective _ (mul_ne_zero two_ne_zero hα) h3

lemma su_isH (A : SU2) : IsH (A : M2) := by
  have h := A.2
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff'] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : star (A : M2) = (A : M2).adjugate := by
    have h4 : (A : M2) * (A : M2).adjugate = 1 := by rw [Matrix.mul_adjugate, h2, one_smul]
    calc star (A : M2) = star (A : M2) * ((A : M2) * (A : M2).adjugate) := by rw [h4, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  rw [Matrix.adjugate_fin_two] at h3
  have h5 := congrFun (congrFun h3 0) 0
  have h6 := congrFun (congrFun h3 1) 0
  simp [Matrix.star_apply] at h5 h6
  constructor
  · simp [← h5]
  · simp [h6]

lemma isH_su {M : M2} (h : IsH M) (hd : M.det = 1) : M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, hd⟩
  have h3 : star M = M.adjugate := by
    rw [Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, h.1, h.2]
  rw [h3, Matrix.mul_adjugate, hd, one_smul]

/-- Trace free part. -/
noncomputable def pu (A : M2) : M2 := A + (-(A.trace / 2)) • (1 : M2)

lemma pu_tr (A : M2) : (pu A).trace = 0 := by
  simp only [pu, Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]; ring
lemma pu_det (A : M2) : (pu A).det = A.det - A.trace ^ 2 / 4 := by
  simp [pu, Matrix.trace_fin_two, Matrix.det_fin_two]; ring
lemma pu_mul (A B : M2) : (pu A * pu B).trace = (A * B).trace - A.trace * B.trace / 2 := by
  simp [pu, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
lemma pu_H {A : M2} (h : IsH A) : IsH (pu A) :=
  h.add (IsH.one.smul (by rw [star_neg, star_div₀, h.trR]; simp))

lemma pair_conj (A B A' B' : SU2) (h1 : tr A = tr A') (h2 : tr B = tr B') (h3 : tr (A * B) = tr (A' * B'))
    (hc : (A : M2) * B ≠ B * A) : ∃ u : SU2, A' = u * A * u⁻¹ ∧ B' = u * B * u⁻¹ := by
  have dt : ∀ A : SU2, (A : M2).det = 1 := fun A => (Matrix.mem_specialUnitaryGroup_iff.1 A.2).2
  have h3' : ((A : M2) * B).trace = ((A' : M2) * B').trace := h3
  have h1' : (A : M2).trace = (A' : M2).trace := h1
  have h2' : (B : M2).trace = (B' : M2).trace := h2
  obtain ⟨T, HT, hT, k1, k2⟩ := core (pu_H (su_isH A)) (pu_H (su_isH B)) (pu_H (su_isH A')) (pu_H (su_isH B'))
    (pu_tr _) (pu_tr _) (pu_tr _) (pu_tr _) (by rw [pu_det, pu_det, dt, dt, h1']) (by rw [pu_det, pu_det, dt, dt, h2'])
    (by rw [pu_mul, pu_mul, h3', h1', h2']) (by
      intro h
      apply hc
      simpa [pu, add_mul, mul_add, smul_smul, mul_comm, add_comm, add_left_comm, add_assoc] using h)
  have e1 : T * A = A' * T := by
    simpa [pu, add_mul, mul_add, h1'] using k1
  have e2 : T * B = B' * T := by
    simpa [pu, add_mul, mul_add, h2'] using k2
  have hd : T.det ≠ 0 := fun h => hT (HT.eq_zero h)
  set ν : ℝ := Complex.normSq (T 0 0) + Complex.normSq (T 0 1) with hν
  have hν0 : 0 ≤ ν := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hdν : T.det = (ν : ℂ) := HT.detR
  have hνp : 0 < ν := lt_of_le_of_ne hν0 (fun h => hd (by rw [hdν, ← h]; simp))
  let w : ℝ := (Real.sqrt ν)⁻¹
  have hw : w ^ 2 * ν = 1 := by
    have := Real.sq_sqrt hν0
    have h5 : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.2 hνp).ne'
    change ((Real.sqrt ν)⁻¹) ^ 2 * ν = 1
    rw [inv_pow, this, inv_mul_cancel₀ hνp.ne']
  have hU : ((w : ℂ) • T) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine isH_su (HT.smul (by simp)) ?_
    rw [Matrix.det_smul, hdν]
    simp only [Fintype.card_fin]
    exact_mod_cast hw
  refine ⟨⟨_, hU⟩, ?_, ?_⟩
  · rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    change (A' : M2) * ((w : ℂ) • T) = ((w : ℂ) • T) * (A : M2)
    rw [Matrix.mul_smul, Matrix.smul_mul, e1]
  · rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    change (B' : M2) * ((w : ℂ) • T) = ((w : ℂ) • T) * (B : M2)
    rw [Matrix.mul_smul, Matrix.smul_mul, e2]

lemma common_eig (A B : M2) (h : A * B = B * A) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ (∃ c : ℂ, A.mulVec v = c • v) ∧ ∃ c : ℂ, B.mulVec v = c • v := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  let V := Module.End.eigenspace (Matrix.toLin' A) μ
  have hV : ∀ x ∈ V, Matrix.toLin' B x ∈ V := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    simp only [Matrix.toLin'_apply] at hx ⊢
    rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul]
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.2 hμ
  obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue ((Matrix.toLin' B).restrict hV)
  obtain ⟨w, hw⟩ := hν.exists_hasEigenvector
  refine ⟨w, fun h0 => hw.2 (Subtype.ext h0), ⟨μ, ?_⟩, ⟨ν, ?_⟩⟩
  · have := Module.End.mem_eigenspace_iff.1 w.2
    simpa using this
  · have := congrArg Subtype.val hw.apply_eq_smul
    simpa using this

lemma gen_induct {p q r : ℕ} (P : Tri p q r → Prop) (h1 : P 1) (hg : ∀ i, P (gen p q r i))
    (hi : ∀ g, P g → P g⁻¹) (hm : ∀ g k, P g → P k → P (g * k)) (g : Tri p q r) : P g := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective (rels p q r) g
  induction w using FreeGroup.induction_on with
  | C1 => simpa using h1
  | of i => exact hg i
  | inv_of i _ => rw [map_inv]; exact hi _ (hg i)
  | mul x y hx hy => rw [map_mul]; exact hm _ _ hx hy

lemma irr_nc {p q r : ℕ} (ρ : Tri p q r →* SU2) (h : Irr ρ) :
    (ρ (gen p q r 0) : M2) * ρ (gen p q r 1) ≠ ρ (gen p q r 1) * ρ (gen p q r 0) := by
  intro hc
  obtain ⟨v, hv, h0, h1⟩ := common_eig _ _ hc
  refine h ⟨v, hv, gen_induct _ ⟨1, by simp⟩ (fun i => ?_) ?_ ?_⟩
  · fin_cases i
    · exact h0
    · exact h1
  · rintro g ⟨c, hc⟩
    have e : ((ρ g⁻¹ : SU2) : M2) * (ρ g : M2) = 1 := by
      have : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul]; simp
      exact congrArg Subtype.val this
    have h2 : v = c • (ρ g⁻¹ : M2).mulVec v := by
      have := congrArg ((ρ g⁻¹ : M2).mulVec) hc
      rwa [Matrix.mulVec_mulVec, e, Matrix.one_mulVec, Matrix.mulVec_smul] at this
    have hc0 : c ≠ 0 := by rintro rfl; exact hv (by rw [h2, zero_smul])
    exact ⟨c⁻¹, by conv_rhs => rw [h2]; rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  · rintro g k ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨d * c, ?_⟩
    rw [map_mul]
    change ((ρ g : M2) * (ρ k : M2)).mulVec v = _
    rw [← Matrix.mulVec_mulVec, hd, Matrix.mulVec_smul, hc, smul_smul]

lemma part1 (p q r : ℕ) (ρ σ : Tri p q r →* SU2) (h : Irr ρ)
    (h1 : tr (ρ (gen p q r 0)) = tr (σ (gen p q r 0))) (h2 : tr (ρ (gen p q r 1)) = tr (σ (gen p q r 1)))
    (h3 : tr (ρ (gen p q r 0 * gen p q r 1)) = tr (σ (gen p q r 0 * gen p q r 1))) : Conj ρ σ := by
  rw [map_mul, map_mul] at h3
  obtain ⟨u, e1, e2⟩ := pair_conj _ _ _ _ h1 h2 h3 (irr_nc ρ h)
  refine ⟨u, gen_induct _ (by simp) (fun i => ?_) ?_ ?_⟩
  · fin_cases i
    · exact e1
    · exact e2
  · intro g hg; rw [map_inv, map_inv, hg]; group
  · intro g k hg hk; rw [map_mul, map_mul, hg, hk]; group

/-- The possible traces of elements with `A^p = 1`. -/
noncomputable def trs (p : ℕ) : Finset ℂ := (Polynomial.nthRootsFinset p (1 : ℂ)).image fun μ => μ + μ⁻¹

lemma tr_mem {p : ℕ} (hp : 1 ≤ p) (A : SU2) (h : A ^ p = 1) : tr A ∈ trs p := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (A : M2))
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h1 : (A : M2).mulVec v = μ • v := by simpa using hv.apply_eq_smul
  have h2 : ∀ k : ℕ, ((A : M2) ^ k).mulVec v = μ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have h3 : (A : M2) ^ p = 1 := by
    have := congrArg Subtype.val h
    simpa using this
  have h4 : μ ^ p = 1 := by
    have := h2 p
    rw [h3, Matrix.one_mulVec] at this
    exact smul_left_injective ℂ hv.2 (show μ ^ p • v = (1 : ℂ) • v by rw [← this, one_smul])
  have hμ0 : μ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at h4; exact zero_ne_one h4
  refine Finset.mem_image.2 ⟨μ, (Polynomial.mem_nthRootsFinset (by omega) 1).2 h4, ?_⟩
  have hd : (A : M2).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 A.2).2
  have h5 : ((A : M2) * A) = (A : M2).trace • (A : M2) - (1 : M2) := by
    ext i j
    rw [Matrix.det_fin_two] at hd
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;>
      first | linear_combination -hd | (ring; done)
  have h6 := congrArg (fun M : M2 => M.mulVec v) h5
  simp only [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_smul] at h6
  have h7 : (μ * μ) • v = (((A : M2).trace * μ) - 1) • v := by rw [h6, sub_smul, one_smul]
  have h8 := smul_left_injective ℂ hv.2 h7
  change μ + μ⁻¹ = (A : M2).trace
  field_simp
  linear_combination h8

lemma rel_eq {p q r : ℕ} {w : FreeGroup (Fin 2)} (hw : w ∈ rels p q r) : PresentedGroup.mk (rels p q r) w = 1 :=
  PresentedGroup.one_of_mem hw

lemma part2 (p q r : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    ∃ F : Finset (Tri p q r →* SU2), (∀ ρ ∈ F, Irr ρ) ∧ ∀ σ : Tri p q r →* SU2, Irr σ → ∃ ρ ∈ F, Conj ρ σ := by
  classical
  let t : (Tri p q r →* SU2) → ℂ × ℂ × ℂ := fun ρ =>
    (tr (ρ (gen p q r 0)), tr (ρ (gen p q r 1)), tr (ρ (gen p q r 0 * gen p q r 1)))
  let I : Set (Tri p q r →* SU2) := {ρ | Irr ρ}
  have hx : gen p q r 0 ^ p = 1 := by
    have := rel_eq (p := p) (q := q) (r := r) (w := FreeGroup.of 0 ^ p) (by simp [rels])
    rwa [map_pow] at this
  have hy : gen p q r 1 ^ q = 1 := by
    have := rel_eq (p := p) (q := q) (r := r) (w := FreeGroup.of 1 ^ q) (by simp [rels])
    rwa [map_pow] at this
  have hxy : (gen p q r 0 * gen p q r 1) ^ r = 1 := by
    have := rel_eq (p := p) (q := q) (r := r) (w := (FreeGroup.of 0 * FreeGroup.of 1) ^ r) (by simp [rels])
    rwa [map_pow, map_mul] at this
  have hfin : (t '' I).Finite := by
    refine (trs p ×ˢ trs q ×ˢ trs r).finite_toSet.subset ?_
    rintro _ ⟨ρ, -, rfl⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
    exact ⟨tr_mem hp _ (by rw [← map_pow, hx, map_one]), tr_mem hq _ (by rw [← map_pow, hy, map_one]),
      tr_mem hr _ (by rw [← map_pow, hxy, map_one])⟩
  have : Nonempty (Tri p q r →* SU2) := ⟨1⟩
  refine ⟨(hfin.image (Function.invFunOn t I)).toFinset, fun ρ h => ?_, fun σ hσ => ?_⟩
  · obtain ⟨z, ⟨ρ', h1, h2⟩, rfl⟩ := (Set.Finite.mem_toFinset _).1 h
    exact Function.invFunOn_mem ⟨ρ', h1, h2⟩
  have hex : ∃ ρ ∈ I, t ρ = t σ := ⟨σ, hσ, rfl⟩
  have he : t (Function.invFunOn t I (t σ)) = t σ := Function.invFunOn_eq hex
  refine ⟨_, (Set.Finite.mem_toFinset _).2 ⟨t σ, ⟨σ, hσ, rfl⟩, rfl⟩, part1 p q r _ σ (Function.invFunOn_mem hex) ?_ ?_ ?_⟩
  · exact congrArg Prod.fst he
  · exact congrArg (fun z => z.2.1) he
  · exact congrArg (fun z => z.2.2) he

noncomputable def qi : SU2 := ⟨!![Complex.I, 0; 0, -Complex.I], isH_su (by constructor <;> simp) (by simp)⟩
noncomputable def qj : SU2 := ⟨!![0, 1; -1, 0], isH_su (by constructor <;> simp) (by simp)⟩

lemma qi4 : qi ^ 4 = 1 := by
  apply Subtype.ext
  change (!![Complex.I, 0; 0, -Complex.I] : M2) ^ 4 = 1
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two, pow_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp
lemma qj4 : qj ^ 4 = 1 := by
  apply Subtype.ext
  change (!![0, 1; -1, 0] : M2) ^ 4 = 1
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two, pow_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp
lemma qk4 : (qi * qj) ^ 4 = 1 := by
  apply Subtype.ext
  change ((!![Complex.I, 0; 0, -Complex.I] : M2) * !![0, 1; -1, 0]) ^ 4 = 1
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two, pow_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma part3 (p q r : ℕ) (hp : 4 ∣ p) (hq : 4 ∣ q) (hr : 4 ∣ r) : ∃ ρ : Tri p q r →* SU2, Irr ρ := by
  have h4 : ∀ {A : SU2} {n : ℕ}, 4 ∣ n → A ^ 4 = 1 → A ^ n = 1 := by
    rintro A _ ⟨k, rfl⟩ h; rw [pow_mul, h, one_pow]
  have hrel : ∀ w ∈ rels p q r, FreeGroup.lift ![qi, qj] w = 1 := by
    rintro w (rfl | rfl | rfl)
    · simpa using h4 hp qi4
    · simpa using h4 hq qj4
    · simpa using h4 hr qk4
  refine ⟨PresentedGroup.toGroup hrel, ?_⟩
  rintro ⟨v, hv, h⟩
  obtain ⟨c, hc⟩ := h (gen p q r 0)
  obtain ⟨d, hd⟩ := h (gen p q r 1)
  have e0 : PresentedGroup.toGroup hrel (gen p q r 0) = qi := PresentedGroup.toGroup.of hrel
  have e1 : PresentedGroup.toGroup hrel (gen p q r 1) = qj := PresentedGroup.toGroup.of hrel
  rw [e0] at hc
  rw [e1] at hd
  have c0 := congrFun hc 0
  have c1 := congrFun hc 1
  have d0 := congrFun hd 0
  have d1 := congrFun hd 1
  simp [qi, qj, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at c0 c1 d0 d1
  have hI := Complex.I_ne_zero
  have key : v 0 * v 1 = 0 := by
    rcases c0 with h0 | h0
    · rw [← h0] at c1
      have : (2 * Complex.I) * v 1 = 0 := by linear_combination -c1
      rw [(mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero hI), mul_zero]
    · rw [h0, zero_mul]
  apply hv
  have h00 : v 0 = 0 ∧ v 1 = 0 := by
    rcases mul_eq_zero.1 key with h0 | h0
    · exact ⟨h0, by rw [d0, h0, mul_zero]⟩
    · refine ⟨?_, h0⟩
      rw [h0, mul_zero] at d1
      simpa using d1
  ext i
  fin_cases i
  · exact h00.1
  · exact h00.2

theorem mainP : type_of% @main := ⟨fun p q r ρ σ h _ h1 h2 h3 => part1 p q r ρ σ h h1 h2 h3, part2, part3⟩

end OMA.S_mo_483607_c2

theorem OMA.solution : type_of% @OMA.S_mo_483607_c2.main := @OMA.S_mo_483607_c2.mainP
