import OMAStatements.S_mo_335655_c2

/-!
Proof of `OMA.S_mo_335655_c2.main`:
1. Verbatim parent disproof of Question 1 from `proofs/mo-335655.lean` by @Robertboy18 (PR #241587).
2. Faithful differential-operator representation `evalOp r : Expansion →ₗ[ℂ] Module.End ℂ (ℤ →₀ ℂ)`
   proving associativity, unit laws, and all defining relations of the fractional Weyl algebra
   `A_1(ℂ)^{-1/r}` on normal-form expansions.
3. Negative answer to Question 2 in `A_1(ℂ)^{-1/r}`, plus the universal non-constant counterexample
   `A = 0`, `B = x^{n/r + 1} y` for every `r > 0`, `n < 0`, `lam, mu ≠ 0` (working in both the
   commutative and Weyl cases).
4. Rigidity in `A_1(ℂ)^{-1/r}` for `n > 0` and `B ∈ ℂ[x^{1/r}, x^{-1/r}]` via top `y`-degree
   cancellation and support-extremum rigidity of Laurent polynomial products.

Credit: @pankajarm (corrected edition and Weyl algebra proof); preserves the Question 1 proof
from `proofs/mo-335655.lean` by @Robertboy18 (PR #241587).
-/

noncomputable section

namespace OMA.Mo335655C2

open OMA.S_mo_335655_c2

/-! ### Section 1: Parent Question 1 proof -/

private lemma part1 :
    ¬ (∀ (r : ℕ) (n : ℤ) (lam mu : ℂ) (A B : Expansion),
      0 < r → n ≠ 0 → lam ≠ 0 → mu ≠ 0 →
      below r A n → below r B (-n) →
      (∃ c : ℂ, c ≠ 0 ∧
        jac r (Finsupp.single (n + (r : ℤ), 1) lam + A)
          (Finsupp.single (-n, 0) mu + B) = Finsupp.single (0, 0) c) →
      (∀ (i : ℤ) (j : ℕ), 0 < j → A (i, j) = 0) ∧ B = 0) := by
  classical
  intro h
  let B : Expansion := Finsupp.single (0, 0) 1
  have hB : below 1 B (-(-1)) := by
    intro i j hij
    change Finsupp.single (0, 0) (1 : ℂ) (i, j) ≠ 0 at hij
    obtain ⟨he, _⟩ := Finsupp.single_apply_ne_zero.mp hij
    cases he
    norm_num
  have hbad := h 1 (-1) 1 1 0 B (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simp [below]) hB
  have hJ : jac 1 (Finsupp.single (-1 + (1 : ℤ), 1) 1 + 0)
      (Finsupp.single (-(-1), 0) 1 + B) = Finsupp.single (0, 0) (-1) := by
    norm_num [jac, B, Finsupp.sum_single_index, Finsupp.sum_add_index',
      mul_add, Finsupp.single_add]
    apply Finsupp.ext
    intro a
    by_cases ha : (0, 0) = a <;>
      simp [Finsupp.mul_apply, ha]
  have hz := (hbad ⟨-1, by norm_num, hJ⟩).2
  have h1 : B (0, 0) = 1 := by simp [B]
  rw [hz] at h1
  simp at h1

/-! ### Section 2: Faithful operator representation and algebra relations of `A_1(ℂ)^{-1/r}` -/

private def shiftOp (i : ℤ) : Module.End ℂ (ℤ →₀ ℂ) :=
  Finsupp.lsum ℂ fun k : ℤ => Finsupp.lsingle (k + i)

private def derivOp (r : ℕ) : Module.End ℂ (ℤ →₀ ℂ) :=
  Finsupp.lsum ℂ fun k : ℤ => ((k : ℂ) / (r : ℂ)) • Finsupp.lsingle (k - (r : ℤ))

private lemma shiftOp_single (i k : ℤ) (c : ℂ) :
    shiftOp i (Finsupp.single k c) = Finsupp.single (k + i) c := by
  simp [shiftOp]

private lemma derivOp_single (r : ℕ) (k : ℤ) (c : ℂ) :
    derivOp r (Finsupp.single k c) = Finsupp.single (k - (r : ℤ)) (((k : ℂ) / (r : ℂ)) * c) := by
  simp [derivOp, Finsupp.smul_single]

private lemma shiftOp_zero : shiftOp 0 = 1 := by
  apply Finsupp.lhom_ext'
  intro k
  ext
  simp [shiftOp_single]

private lemma shiftOp_mul (a c : ℤ) : shiftOp a * shiftOp c = shiftOp (a + c) := by
  apply Finsupp.lhom_ext'
  intro k
  ext
  simp only [LinearMap.comp_apply, Module.End.mul_apply, Finsupp.lsingle_apply, shiftOp_single]
  have h : k + c + a = k + (a + c) := by omega
  rw [h]

private lemma derivOp_mul_shiftOp (r : ℕ) (c : ℤ) :
    derivOp r * shiftOp c =
      shiftOp c * derivOp r + ((c : ℂ) / (r : ℂ)) • shiftOp (c - (r : ℤ)) := by
  apply Finsupp.lhom_ext'
  intro k
  ext
  simp only [LinearMap.comp_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Finsupp.lsingle_apply, shiftOp_single, derivOp_single,
    Finsupp.smul_single, smul_eq_mul]
  have h1 : k - (r : ℤ) + c = k + c - (r : ℤ) := by omega
  have h2 : k + (c - (r : ℤ)) = k + c - (r : ℤ) := by omega
  rw [h1, h2, ← Finsupp.single_add]
  congr 1
  push_cast
  ring

private def evalOp (r : ℕ) : Expansion →ₗ[ℂ] Module.End ℂ (ℤ →₀ ℂ) :=
  Finsupp.lsum ℂ fun p : ℤ × ℕ =>
    LinearMap.toSpanSingleton ℂ (Module.End ℂ (ℤ →₀ ℂ)) (shiftOp p.1 * (derivOp r) ^ p.2)

private lemma evalOp_single (r : ℕ) (a : ℤ) (b : ℕ) (u : ℂ) :
    evalOp r (Finsupp.single (a, b) u) = u • (shiftOp a * (derivOp r) ^ b) := by
  simp [evalOp]

private lemma evalOp_weylMulMonom (r : ℕ) (a : ℤ) (b : ℕ) :
    ∀ (c : ℤ) (d : ℕ),
      evalOp r (weylMulMonom r a b c d) =
        (shiftOp a * (derivOp r) ^ b) * (shiftOp c * (derivOp r) ^ d) := by
  induction b with
  | zero =>
    intro c d
    simp only [weylMulMonom, evalOp_single, one_smul, pow_zero, mul_one, ← mul_assoc, shiftOp_mul]
  | succ b ih =>
    intro c d
    simp only [weylMulMonom, map_add, map_smul, ih]
    have hstep : (derivOp r) ^ (b + 1) = (derivOp r) ^ b * derivOp r := pow_succ _ _
    have hcomm := derivOp_mul_shiftOp r c
    calc (shiftOp a * (derivOp r) ^ b) * (shiftOp c * (derivOp r) ^ (d + 1)) +
          ((c : ℂ) / (r : ℂ)) • ((shiftOp a * (derivOp r) ^ b) * (shiftOp (c - (r : ℤ)) * (derivOp r) ^ d))
        = (shiftOp a * (derivOp r) ^ b) *
            ((shiftOp c * derivOp r + ((c : ℂ) / (r : ℂ)) • shiftOp (c - (r : ℤ))) * (derivOp r) ^ d) := by
            rw [pow_succ', add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
            simp only [mul_assoc]
      _ = (shiftOp a * (derivOp r) ^ b) * ((derivOp r * shiftOp c) * (derivOp r) ^ d) := by
            rw [← hcomm]
      _ = (shiftOp a * (derivOp r) ^ (b + 1)) * (shiftOp c * (derivOp r) ^ d) := by
            rw [hstep]; simp only [mul_assoc]

private lemma evalOp_weylMul (r : ℕ) (P Q : Expansion) :
    evalOp r (weylMul r P Q) = evalOp r P * evalOp r Q := by
  dsimp only [weylMul]
  rw [Finsupp.sum, map_sum]
  have hP : evalOp r P = ∑ a ∈ P.support, P a • (shiftOp a.1 * (derivOp r) ^ a.2) := by
    conv_lhs => rw [← Finsupp.sum_single P, Finsupp.sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => evalOp_single r a.1 a.2 (P a)
  have hQ : evalOp r Q = ∑ b ∈ Q.support, Q b • (shiftOp b.1 * (derivOp r) ^ b.2) := by
    conv_lhs => rw [← Finsupp.sum_single Q, Finsupp.sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => evalOp_single r b.1 b.2 (Q b)
  rw [hP, hQ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, evalOp_weylMulMonom, smul_mul_assoc, mul_smul_comm, mul_smul]

private lemma derivOp_pow_single (r : ℕ) (j : ℕ) :
    ∀ k : ℤ, ((derivOp r) ^ j) (Finsupp.single k 1) =
      Finsupp.single (k - (j : ℤ) * (r : ℤ))
        (∏ m ∈ Finset.range j, (((k - (m : ℤ) * (r : ℤ) : ℤ) : ℂ) / (r : ℂ))) := by
  induction j with
  | zero =>
    intro k
    simp
  | succ j ih =>
    intro k
    rw [pow_succ', Module.End.mul_apply, ih, derivOp_single]
    have hidx : k - (j : ℤ) * (r : ℤ) - (r : ℤ) = k - ((j + 1 : ℕ) : ℤ) * (r : ℤ) := by
      push_cast; ring
    rw [hidx, Finset.prod_range_succ]
    congr 1
    exact mul_comm _ _

private lemma evalOp_injective {r : ℕ} (hr : 0 < r) : Function.Injective (evalOp r) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hPne
  have hsupp_ne : P.support.Nonempty := Finsupp.support_nonempty_iff.mpr hPne
  obtain ⟨p₀, hp₀⟩ := hsupp_ne
  let s : ℤ := p₀.1 - (p₀.2 : ℤ) * (r : ℤ)
  let S : Finset (ℤ × ℕ) := P.support.filter fun p => p.1 - (p.2 : ℤ) * (r : ℤ) = s
  have hS_ne : S.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, rfl⟩⟩
  let jmax : ℕ := (S.image Prod.snd).max' (hS_ne.image Prod.snd)
  have hjmax_mem : jmax ∈ S.image Prod.snd := Finset.max'_mem _ _
  obtain ⟨pmax, hpmaxS, hpmax_snd⟩ := Finset.mem_image.mp hjmax_mem
  have hpmax_supp : pmax ∈ P.support := (Finset.mem_filter.mp hpmaxS).1
  have hpmax_s : pmax.1 - (pmax.2 : ℤ) * (r : ℤ) = s := (Finset.mem_filter.mp hpmaxS).2
  have hpmax_ne : P pmax ≠ 0 := Finsupp.mem_support_iff.mp hpmax_supp
  let fallPoly : ℕ → Polynomial ℂ := fun j =>
    ∏ m ∈ Finset.range j,
      Polynomial.C (1 / (r : ℂ)) * (Polynomial.X - Polynomial.C (((m : ℤ) * (r : ℤ) : ℤ) : ℂ))
  let Q : Polynomial ℂ := ∑ p ∈ S, Polynomial.C (P p) * fallPoly p.2
  have hQ_eval_zero : ∀ k : ℤ, Polynomial.eval (k : ℂ) Q = 0 := by
    intro k
    have hk0 : (evalOp r P) (Finsupp.single k 1) (k + s) = 0 := by
      rw [hP]; simp
    have hP_exp : evalOp r P = ∑ p ∈ P.support, P p • (shiftOp p.1 * (derivOp r) ^ p.2) := by
      conv_lhs => rw [← Finsupp.sum_single P, Finsupp.sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => evalOp_single r p.1 p.2 (P p)
    have hterm_val : ∀ p : ℤ × ℕ,
        (P p • (shiftOp p.1 * (derivOp r) ^ p.2)) (Finsupp.single k 1) (k + s) =
          if p.1 - (p.2 : ℤ) * (r : ℤ) = s then
            P p * Polynomial.eval (k : ℂ) (fallPoly p.2)
          else 0 := by
      intro p
      simp only [LinearMap.smul_apply, Module.End.mul_apply, derivOp_pow_single, shiftOp_single,
        Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      have hidx : (k - (p.2 : ℤ) * (r : ℤ) + p.1 = k + s) ↔ (p.1 - (p.2 : ℤ) * (r : ℤ) = s) := by
        omega
      have heval_fall : Polynomial.eval (k : ℂ) (fallPoly p.2) =
          ∏ m ∈ Finset.range p.2, (((k - (m : ℤ) * (r : ℤ) : ℤ) : ℂ) / (r : ℂ)) := by
        dsimp only [fallPoly]
        rw [Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun m _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
        push_cast
        ring
      rw [← heval_fall]
      by_cases h1 : p.1 - (p.2 : ℤ) * (r : ℤ) = s
      · rw [if_pos (hidx.mpr h1), if_pos h1]
      · rw [if_neg (mt hidx.mp h1), if_neg h1, mul_zero]
    rw [hP_exp, LinearMap.sum_apply, Finsupp.finsetSum_apply] at hk0
    have hsum_eq : ∑ p ∈ P.support,
        (P p • (shiftOp p.1 * (derivOp r) ^ p.2)) (Finsupp.single k 1) (k + s) =
        Polynomial.eval (k : ℂ) Q := by
      dsimp only [Q]
      rw [Polynomial.eval_finsetSum]
      simp_rw [hterm_val, Polynomial.eval_mul, Polynomial.eval_C]
      rw [← Finset.sum_filter]
    rw [← hsum_eq]
    exact hk0
  have hQ_zero : Q = 0 := by
    by_contra hQne
    let rootsSet : Finset ℂ := (Finset.range (Q.natDegree + 1)).image (fun n : ℕ => (n : ℂ))
    have hcard : rootsSet.card = Q.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hsub : rootsSet.val ⊆ Q.roots := by
      intro z hz
      rw [Finset.mem_val, Finset.mem_image] at hz
      obtain ⟨n, _, rfl⟩ := hz
      rw [Polynomial.mem_roots hQne, Polynomial.IsRoot]
      exact hQ_eval_zero (n : ℤ)
    have hle : rootsSet.card ≤ Q.roots.card := by
      have hsub_nd : rootsSet.val ≤ Q.roots :=
        (Multiset.le_iff_subset rootsSet.nodup).mpr hsub
      exact Multiset.card_le_card hsub_nd
    have hdeg := Polynomial.card_roots' Q
    omega
  have hfall_deg : ∀ j : ℕ, (fallPoly j).natDegree = j ∧
      (fallPoly j).coeff j = (1 / (r : ℂ)) ^ j := by
    intro j
    induction j with
    | zero => simp [fallPoly]
    | succ j ih =>
      have hr0 : (1 / (r : ℂ)) ≠ 0 := by
        have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact one_div_ne_zero this
      have hlin : (Polynomial.C (1 / (r : ℂ)) *
          (Polynomial.X - Polynomial.C (((j : ℤ) * (r : ℤ) : ℤ) : ℂ))).natDegree = 1 ∧
          (Polynomial.C (1 / (r : ℂ)) *
          (Polynomial.X - Polynomial.C (((j : ℤ) * (r : ℤ) : ℤ) : ℂ))).leadingCoeff = 1 / (r : ℂ) := by
        have hmon : (Polynomial.X - Polynomial.C (((j : ℤ) * (r : ℤ) : ℤ) : ℂ)).Monic :=
          Polynomial.monic_X_sub_C _
        have hdeg1 : (Polynomial.X - Polynomial.C (((j : ℤ) * (r : ℤ) : ℤ) : ℂ)).natDegree = 1 :=
          Polynomial.natDegree_X_sub_C _
        constructor
        · rw [Polynomial.natDegree_C_mul hr0, hdeg1]
        · rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]
      have hne_j : fallPoly j ≠ 0 := by
        intro h0
        have := ih.2
        rw [h0, Polynomial.coeff_zero] at this
        exact pow_ne_zero j hr0 this.symm
      have hne_lin : Polynomial.C (1 / (r : ℂ)) *
          (Polynomial.X - Polynomial.C (((j : ℤ) * (r : ℤ) : ℤ) : ℂ)) ≠ 0 := by
        intro h0
        have := hlin.2
        rw [h0, Polynomial.leadingCoeff_zero] at this
        exact hr0 this.symm
      have hstep : fallPoly (j + 1) = fallPoly j *
          (Polynomial.C (1 / (r : ℂ)) *
            (Polynomial.X - Polynomial.C (((j : ℤ) * (r : ℤ) : ℤ) : ℂ))) :=
        Finset.prod_range_succ _ j
      rw [hstep]
      have hdeg_prod : (fallPoly j * (Polynomial.C (1 / (r : ℂ)) *
          (Polynomial.X - Polynomial.C (((j : ℤ) * (r : ℤ) : ℤ) : ℂ)))).natDegree = j + 1 := by
        rw [Polynomial.natDegree_mul hne_j hne_lin, ih.1, hlin.1]
      refine ⟨hdeg_prod, ?_⟩
      conv_lhs => rw [← hdeg_prod]
      rw [← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff, ih.1, ih.2, hlin.2, pow_succ]
  have hQ_coeff : Q.coeff jmax = P pmax * (1 / (r : ℂ)) ^ jmax := by
    dsimp only [Q]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single pmax]
    · rw [Polynomial.coeff_C_mul, hpmax_snd, (hfall_deg jmax).2]
    · intro p hpS hne
      have hp_s : p.1 - (p.2 : ℤ) * (r : ℤ) = s := (Finset.mem_filter.mp hpS).2
      have hp_le : p.2 ≤ jmax := Finset.le_max' (S.image Prod.snd) p.2 (Finset.mem_image_of_mem _ hpS)
      have hp_lt : p.2 < jmax := by
        rcases lt_or_eq_of_le hp_le with hlt | heq
        · exact hlt
        · exfalso
          apply hne
          have hp2 : p.2 = pmax.2 := heq.trans hpmax_snd.symm
          apply Prod.ext
          · rw [hp2] at hp_s; omega
          · exact hp2
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hfall_deg p.2).1]; exact hp_lt), mul_zero]
    · intro h; exact absurd hpmaxS h
  rw [hQ_zero, Polynomial.coeff_zero] at hQ_coeff
  have hr0 : (1 / (r : ℂ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  exact mul_ne_zero hpmax_ne (pow_ne_zero jmax hr0) hQ_coeff.symm

private lemma evalOp_genOne (r : ℕ) : evalOp r genOne = 1 := by
  rw [genOne, evalOp_single, one_smul, pow_zero, mul_one, shiftOp_zero]

private lemma evalOp_weylPow (r : ℕ) (P : Expansion) (m : ℕ) :
    evalOp r (weylPow r P m) = (evalOp r P) ^ m := by
  induction m with
  | zero => simp [weylPow, evalOp_genOne]
  | succ m ih => simp [weylPow, evalOp_weylMul, ih, pow_succ]

private lemma shiftOp_pow (c : ℤ) (m : ℕ) : (shiftOp c) ^ m = shiftOp ((m : ℤ) * c) := by
  induction m with
  | zero => simp [shiftOp_zero]
  | succ m ih =>
    rw [pow_succ, ih, shiftOp_mul]
    congr 1
    push_cast
    ring

private lemma part2 : ∀ r : ℕ, 0 < r →
    (∀ P Q R : Expansion, weylMul r (weylMul r P Q) R = weylMul r P (weylMul r Q R)) ∧
    (∀ P : Expansion, weylMul r genOne P = P ∧ weylMul r P genOne = P) ∧
    weylMul r genXRoot genXInvRoot = genOne ∧
    weylMul r genXInvRoot genXRoot = genOne ∧
    weylMul r (genX r) (weylPow r genXInvRoot r) = genOne ∧
    weylMul r (weylPow r genXInvRoot r) (genX r) = genOne ∧
    weylComm r genY (genX r) = genOne ∧
    weylComm r genY genXInvRoot =
      (-(1 : ℂ) / (r : ℂ)) • Finsupp.single (-1 - (r : ℤ), 0) 1 := by
  intro r hr
  have hinj := evalOp_injective hr
  have hhr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q R
    apply hinj
    simp only [evalOp_weylMul, mul_assoc]
  · intro P
    constructor <;> apply hinj <;> simp [evalOp_weylMul, evalOp_genOne]
  · apply hinj
    simp [evalOp_weylMul, evalOp_genOne, genXRoot, genXInvRoot, evalOp_single, shiftOp_mul, shiftOp_zero]
  · apply hinj
    simp [evalOp_weylMul, evalOp_genOne, genXRoot, genXInvRoot, evalOp_single, shiftOp_mul, shiftOp_zero]
  · apply hinj
    simp only [evalOp_weylMul, evalOp_weylPow, evalOp_genOne, genX, genXInvRoot, evalOp_single,
      one_smul, pow_zero, mul_one, shiftOp_pow, shiftOp_mul]
    have : (r : ℤ) + (r : ℤ) * (-1) = 0 := by ring
    rw [this, shiftOp_zero]
  · apply hinj
    simp only [evalOp_weylMul, evalOp_weylPow, evalOp_genOne, genX, genXInvRoot, evalOp_single,
      one_smul, pow_zero, mul_one, shiftOp_pow, shiftOp_mul]
    have : (r : ℤ) * (-1) + (r : ℤ) = 0 := by ring
    rw [this, shiftOp_zero]
  · apply hinj
    simp only [weylComm, map_sub, evalOp_weylMul, evalOp_genOne, genY, genX, evalOp_single,
      one_smul, pow_one, pow_zero, mul_one, shiftOp_zero, one_mul, derivOp_mul_shiftOp]
    simp only [Int.cast_natCast, div_self hhr, one_smul, sub_self, shiftOp_zero]
    abel
  · apply hinj
    simp only [weylComm, map_sub, map_smul, evalOp_weylMul, genY, genXInvRoot, evalOp_single,
      one_smul, pow_one, pow_zero, mul_one, shiftOp_zero, one_mul, derivOp_mul_shiftOp]
    simp only [Int.cast_neg, Int.cast_one]
    abel

/-! ### Section 3: Negative answer to Question 2 and universal counterexample for `n < 0` -/

private lemma part3 :
    (¬ (∀ (r : ℕ) (n : ℤ) (lam mu : ℂ) (A B : Expansion),
      0 < r → n ≠ 0 → lam ≠ 0 → mu ≠ 0 →
      below r A n → below r B (-n) →
      (∃ c : ℂ, c ≠ 0 ∧
        weylComm r (Finsupp.single (-n, 0) mu + B)
          (Finsupp.single (n + (r : ℤ), 1) lam + A) = Finsupp.single (0, 0) c) →
      (∀ (i : ℤ) (j : ℕ), 0 < j → A (i, j) = 0) ∧ B = 0)) ∧
    (∀ (r : ℕ) (n : ℤ) (lam mu : ℂ), 0 < r → n < 0 → lam ≠ 0 → mu ≠ 0 →
      ∃ A B : Expansion,
        below r A n ∧ below r B (-n) ∧
        (∃ c : ℂ, c ≠ 0 ∧
          jac r (Finsupp.single (n + (r : ℤ), 1) lam + A)
            (Finsupp.single (-n, 0) mu + B) = Finsupp.single (0, 0) c) ∧
        (∃ c : ℂ, c ≠ 0 ∧
          weylComm r (Finsupp.single (-n, 0) mu + B)
            (Finsupp.single (n + (r : ℤ), 1) lam + A) = Finsupp.single (0, 0) c) ∧
        B (n + (r : ℤ), 1) ≠ 0) := by
  have huniv : ∀ (r : ℕ) (n : ℤ) (lam mu : ℂ), 0 < r → n < 0 → lam ≠ 0 → mu ≠ 0 →
      ∃ A B : Expansion,
        below r A n ∧ below r B (-n) ∧
        (∃ c : ℂ, c ≠ 0 ∧
          jac r (Finsupp.single (n + (r : ℤ), 1) lam + A)
            (Finsupp.single (-n, 0) mu + B) = Finsupp.single (0, 0) c) ∧
        (∃ c : ℂ, c ≠ 0 ∧
          weylComm r (Finsupp.single (-n, 0) mu + B)
            (Finsupp.single (n + (r : ℤ), 1) lam + A) = Finsupp.single (0, 0) c) ∧
        B (n + (r : ℤ), 1) ≠ 0 := by
    intro r n lam mu hr hn hlam hmu
    let A : Expansion := 0
    let B : Expansion := Finsupp.single (n + (r : ℤ), 1) 1
    refine ⟨A, B, by simp [A, below], ?_, ?_, ?_, by simp [B]⟩
    · intro i j hij
      obtain ⟨he, _⟩ := Finsupp.single_apply_ne_zero.mp hij
      cases he
      omega
    · let c : ℂ := ((n : ℂ) / (r : ℂ)) * lam * mu
      have hc : c ≠ 0 := by
        have hn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
        have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact mul_ne_zero (mul_ne_zero (div_ne_zero hn0 hr0) hlam) hmu
      refine ⟨c, hc, ?_⟩
      simp only [A, B, add_zero, jac]
      rw [Finsupp.sum_single_index (by simp)]
      rw [Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; rw [← Finsupp.single_add]; congr 1; ring)]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      have hself : ((((n + (r : ℤ) : ℤ) : ℂ) * (1 : ℕ) - (1 : ℕ) * ((n + (r : ℤ) : ℤ) : ℂ)) / (r : ℂ)) *
          lam * 1 = 0 := by ring
      have hidx : (n + (r : ℤ) + -n - (r : ℤ), 1 + 0 - 1) = ((0 : ℤ), (0 : ℕ)) := by
        ext <;> simp
      have hval : ((((n + (r : ℤ) : ℤ) : ℂ) * (0 : ℕ) - (1 : ℕ) * ((-n : ℤ) : ℂ)) / (r : ℂ)) *
          lam * mu = c := by
        dsimp only [c]; push_cast; ring
      rw [hself, Finsupp.single_zero, add_zero, hidx, hval]
    · let c : ℂ := ((n : ℂ) / (r : ℂ)) * lam * mu
      have hc : c ≠ 0 := by
        have hn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
        have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact mul_ne_zero (mul_ne_zero (div_ne_zero hn0 hr0) hlam) hmu
      refine ⟨c, hc, ?_⟩
      apply evalOp_injective hr
      simp only [A, B, add_zero, weylComm, map_sub, evalOp_weylMul, map_add, evalOp_single,
        one_smul, pow_zero, pow_one, mul_one]
      have h1 : (mu • shiftOp (-n) + shiftOp (n + (r : ℤ)) * derivOp r) *
          (lam • (shiftOp (n + (r : ℤ)) * derivOp r)) -
          (lam • (shiftOp (n + (r : ℤ)) * derivOp r)) *
          (mu • shiftOp (-n) + shiftOp (n + (r : ℤ)) * derivOp r) =
          (lam * mu) • (shiftOp (-n) * (shiftOp (n + (r : ℤ)) * derivOp r) -
            (shiftOp (n + (r : ℤ)) * derivOp r) * shiftOp (-n)) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
          smul_smul, mul_comm lam mu]
        exact LinearMap.ext fun v => Finsupp.ext fun i => by
          simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
            Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
          ring
      rw [h1]
      have hcomm : shiftOp (-n) * (shiftOp (n + (r : ℤ)) * derivOp r) -
          (shiftOp (n + (r : ℤ)) * derivOp r) * shiftOp (-n) =
          ((n : ℂ) / (r : ℂ)) • shiftOp 0 := by
        have hstep1 : (shiftOp (n + (r : ℤ)) * derivOp r) * shiftOp (-n) =
            shiftOp (n + (r : ℤ)) * (derivOp r * shiftOp (-n)) := mul_assoc _ _ _
        rw [hstep1, derivOp_mul_shiftOp, mul_add, mul_smul_comm, ← mul_assoc, ← mul_assoc,
          shiftOp_mul, shiftOp_mul, shiftOp_mul]
        have heq1 : -n + (n + (r : ℤ)) = n + (r : ℤ) + -n := by omega
        have heq2 : n + (r : ℤ) + (-n - (r : ℤ)) = 0 := by omega
        rw [heq1, heq2, Int.cast_neg, neg_div]
        exact LinearMap.ext fun v => Finsupp.ext fun i => by
          simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
            Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
          ring
      rw [hcomm, smul_smul]
      congr 1
      dsimp only [c]
      ring
  refine ⟨?_, huniv⟩
  intro hall
  obtain ⟨A, B, hA, hB, _, hW, hBne⟩ := huniv 1 (-1) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hzero := (hall 1 (-1) 1 1 A B (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA hB hW).2
  rw [hzero] at hBne
  simp at hBne

/-! ### Section 4: Rigidity in `A_1(ℂ)^{-1/r}` for `n > 0` and `B ∈ ℂ[x^{1/r}, x^{-1/r}]` -/

private def ySlice (P : Expansion) (j : ℕ) : ℤ →₀ ℂ :=
  Finsupp.onFinset (P.support.image Prod.fst) (fun i => P (i, j)) fun i hi =>
    Finset.mem_image.mpr ⟨(i, j), Finsupp.mem_support_iff.mpr hi, rfl⟩

private lemma ySlice_apply (P : Expansion) (j : ℕ) (i : ℤ) : ySlice P j i = P (i, j) := rfl

private def laurentMul (f g : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  f.sum fun a u => g.sum fun b v => Finsupp.single (a + b) (u * v)

private def laurentDeriv (r : ℕ) (f : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  f.sum fun a u => Finsupp.single (a - (r : ℤ)) (((a : ℂ) / (r : ℂ)) * u)

private lemma laurentDeriv_apply (r : ℕ) (f : ℤ →₀ ℂ) (k : ℤ) :
    laurentDeriv r f k = (((k + (r : ℤ) : ℤ) : ℂ) / (r : ℂ)) * f (k + (r : ℤ)) := by
  dsimp only [laurentDeriv]
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  by_cases hmem : k + (r : ℤ) ∈ f.support
  · rw [Finset.sum_eq_single (k + (r : ℤ))]
    · simp
    · intro a _ ha
      rw [Finsupp.single_apply, if_neg (by omega)]
    · intro h; exact absurd hmem h
  · have hf0 : f (k + (r : ℤ)) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hf0, mul_zero]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finsupp.single_apply, if_neg]
    intro heq
    have : a = k + (r : ℤ) := by omega
    subst this
    exact hmem ha

private lemma laurentMul_apply (f g : ℤ →₀ ℂ) (k : ℤ) :
    laurentMul f g k = ∑ a ∈ f.support, f a * g (k - a) := by
  dsimp only [laurentMul]
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  by_cases hmem : k - a ∈ g.support
  · rw [Finset.sum_eq_single (k - a)]
    · simp
    · intro b _ hb
      rw [Finsupp.single_apply, if_neg (by omega)]
    · intro h; exact absurd hmem h
  · have hg0 : g (k - a) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hg0, mul_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finsupp.single_apply, if_neg]
    intro heq
    have : b = k - a := by omega
    subst this
    exact hmem hb

private lemma laurentMul_max {f g : ℤ →₀ ℂ} (hf : f.support.Nonempty) (hg : g.support.Nonempty) :
    laurentMul f g (f.support.max' hf + g.support.max' hg) =
      f (f.support.max' hf) * g (g.support.max' hg) := by
  rw [laurentMul_apply, Finset.sum_eq_single (f.support.max' hf)]
  · simp
  · intro a ha hne
    have hle : a ≤ f.support.max' hf := Finset.le_max' _ _ ha
    have hlt : a < f.support.max' hf := lt_of_le_of_ne hle hne
    have hgt : g.support.max' hg < f.support.max' hf + g.support.max' hg - a := by omega
    have hnot : f.support.max' hf + g.support.max' hg - a ∉ g.support := fun hm =>
      not_lt_of_ge (Finset.le_max' _ _ hm) hgt
    rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
  · intro h; exact absurd (Finset.max'_mem _ hf) h

private lemma laurentMul_min {f g : ℤ →₀ ℂ} (hf : f.support.Nonempty) (hg : g.support.Nonempty) :
    laurentMul f g (f.support.min' hf + g.support.min' hg) =
      f (f.support.min' hf) * g (g.support.min' hg) := by
  rw [laurentMul_apply, Finset.sum_eq_single (f.support.min' hf)]
  · simp
  · intro a ha hne
    have hge : f.support.min' hf ≤ a := Finset.min'_le _ _ ha
    have hgt : f.support.min' hf < a := lt_of_le_of_ne hge hne.symm
    have hlt : f.support.min' hf + g.support.min' hg - a < g.support.min' hg := by omega
    have hnot : f.support.min' hf + g.support.min' hg - a ∉ g.support := fun hm =>
      not_lt_of_ge (Finset.min'_le _ _ hm) hlt
    rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
  · intro h; exact absurd (Finset.min'_mem _ hf) h

private lemma laurentMul_ne_zero {f g : ℤ →₀ ℂ} (hf : f ≠ 0) (hg : g ≠ 0) :
    laurentMul f g ≠ 0 := by
  have hfs : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf
  have hgs : g.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg
  intro h0
  have hval := laurentMul_max hfs hgs
  rw [h0, Finsupp.zero_apply] at hval
  have hf_ne : f (f.support.max' hfs) ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hfs)
  have hg_ne : g (g.support.max' hgs) ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hgs)
  exact mul_ne_zero hf_ne hg_ne hval.symm

private lemma laurentMul_eq_single_zero {f g : ℤ →₀ ℂ} {c : ℂ} (hc : c ≠ 0)
    (hfg : laurentMul f g = Finsupp.single 0 c) :
    (∀ a b : ℤ, f a ≠ 0 → f b ≠ 0 → a = b) ∧ (∀ a b : ℤ, g a ≠ 0 → g b ≠ 0 → a = b) := by
  have hf_ne : f ≠ 0 := by
    intro h0; subst h0; simp [laurentMul] at hfg
    have := congrArg (fun F : ℤ →₀ ℂ => F 0) hfg; simp [hc.symm] at this
  have hg_ne : g ≠ 0 := by
    intro h0; subst h0; simp [laurentMul] at hfg
    have := congrArg (fun F : ℤ →₀ ℂ => F 0) hfg; simp [hc.symm] at this
  have hfs : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf_ne
  have hgs : g.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg_ne
  have hmax_zero : f.support.max' hfs + g.support.max' hgs = 0 := by
    have hval := laurentMul_max hfs hgs
    rw [hfg] at hval
    have hne : Finsupp.single (0 : ℤ) c (f.support.max' hfs + g.support.max' hgs) ≠ 0 := by
      rw [hval]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hfs))
        (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hgs))
    exact (Finsupp.single_apply_ne_zero.mp hne).1
  have hmin_zero : f.support.min' hfs + g.support.min' hgs = 0 := by
    have hval := laurentMul_min hfs hgs
    rw [hfg] at hval
    have hne : Finsupp.single (0 : ℤ) c (f.support.min' hfs + g.support.min' hgs) ≠ 0 := by
      rw [hval]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hfs))
        (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hgs))
    exact (Finsupp.single_apply_ne_zero.mp hne).1
  have hf_le : f.support.min' hfs ≤ f.support.max' hfs := Finset.min'_le _ _ (Finset.max'_mem _ hfs)
  have hg_le : g.support.min' hgs ≤ g.support.max' hgs := Finset.min'_le _ _ (Finset.max'_mem _ hgs)
  have hf_eq : f.support.min' hfs = f.support.max' hfs := by omega
  have hg_eq : g.support.min' hgs = g.support.max' hgs := by omega
  constructor
  · intro a b ha hb
    have ha1 := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr ha)
    have ha2 := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr ha)
    have hb1 := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hb)
    have hb2 := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hb)
    omega
  · intro a b ha hb
    have ha1 := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr ha)
    have ha2 := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr ha)
    have hb1 := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hb)
    have hb2 := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hb)
    omega

private lemma weylMulMonom_shift_d (r : ℕ) (a : ℤ) (b : ℕ) :
    ∀ (c : ℤ) (d : ℕ) (i : ℤ) (j : ℕ),
      weylMulMonom r a b c d (i, j) =
        if d ≤ j then weylMulMonom r a b c 0 (i, j - d) else 0 := by
  induction b with
  | zero =>
    intro c d i j
    simp only [weylMulMonom, Finsupp.single_apply, Prod.mk.injEq]
    by_cases hd : d ≤ j
    · rw [if_pos hd]
      have hiff : (a + c = i ∧ d = j) ↔ (a + c = i ∧ 0 = j - d) := by omega
      simp [hiff]
    · rw [if_neg hd, if_neg]
      intro h; omega
  | succ b ih =>
    intro c d i j
    simp only [weylMulMonom, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [ih c (d + 1) i j, ih (c - (r : ℤ)) d i j]
    by_cases h1 : d + 1 ≤ j
    · have h2 : d ≤ j := by omega
      have h3 : 1 ≤ j - d := by omega
      have h4 : j - (d + 1) = j - d - 1 := by omega
      rw [if_pos h1, if_pos h2, if_pos h2, ih c 1 i (j - d), if_pos h3, h4]
    · by_cases h2 : d ≤ j
      · have h3 : ¬ (1 ≤ j - d) := by omega
        rw [if_neg h1, if_pos h2, if_pos h2, ih c 1 i (j - d), if_neg h3]
      · rw [if_neg h1, if_neg h2, if_neg h2, mul_zero, add_zero]

private lemma weylMulMonom_top_two (r : ℕ) (a : ℤ) (b : ℕ) :
    ∀ (c : ℤ) (i : ℤ),
      (∀ j : ℕ, b < j → weylMulMonom r a b c 0 (i, j) = 0) ∧
      weylMulMonom r a b c 0 (i, b) = (if i = a + c then 1 else 0) ∧
      (1 ≤ b → weylMulMonom r a b c 0 (i, b - 1) =
        if i = a + c - (r : ℤ) then (b : ℂ) * ((c : ℂ) / (r : ℂ)) else 0) := by
  induction b with
  | zero =>
    intro c i
    refine ⟨fun j hj => ?_, ?_, fun h => by omega⟩
    · simp [weylMulMonom, Nat.ne_of_lt hj]
    · simp [weylMulMonom, Finsupp.single_apply, eq_comm]
  | succ b ih =>
    intro c i
    refine ⟨fun j hj => ?_, ?_, fun _ => ?_⟩
    · simp only [weylMulMonom, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [weylMulMonom_shift_d, if_pos (by omega : 1 ≤ j), (ih c i).1 (j - 1) (by omega),
        (ih (c - (r : ℤ)) i).1 j (by omega), mul_zero, add_zero]
    · simp only [weylMulMonom, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [weylMulMonom_shift_d, if_pos (by omega : 1 ≤ b + 1), Nat.add_sub_cancel, (ih c i).2.1,
        (ih (c - (r : ℤ)) i).1 (b + 1) (by omega), mul_zero, add_zero]
    · simp only [weylMulMonom, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.add_sub_cancel]
      rw [weylMulMonom_shift_d]
      rcases eq_or_ne b 0 with rfl | hb
      · rw [if_neg (by omega : ¬ (1 ≤ 0)), zero_add, (ih (c - (r : ℤ)) i).2.1]
        have heq : a + (c - (r : ℤ)) = a + c - (r : ℤ) := by omega
        rw [heq]
        split_ifs <;> simp
      · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
        rw [if_pos hb1, (ih c i).2.2 hb1, (ih (c - (r : ℤ)) i).2.1]
        have heq : a + (c - (r : ℤ)) = a + c - (r : ℤ) := by omega
        rw [heq]
        split_ifs with h
        · push_cast; ring
        · simp

private lemma weylComm_top_slice {r : ℕ} {Q P : Expansion}
    (hQ : ∀ (i : ℤ) (j : ℕ), 0 < j → Q (i, j) = 0)
    {d : ℕ} (hd : 1 ≤ d) (hP : ∀ (i : ℤ) (j : ℕ), d < j → P (i, j) = 0) :
    ySlice (weylComm r Q P) (d - 1) =
      -((d : ℂ) • laurentMul (ySlice P d) (laurentDeriv r (ySlice Q 0))) := by
  ext i
  rw [ySlice_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul]
  dsimp only [weylComm]
  rw [Finsupp.sub_apply]
  have hQP : weylMul r Q P (i, d - 1) =
      ∑ a ∈ Q.support, Q a * P (i - a.1, d - 1) := by
    dsimp only [weylMul]
    rw [Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha2 : a.2 = 0 := by
      by_contra h0
      exact Finsupp.mem_support_iff.mp ha (hQ a.1 a.2 (Nat.pos_of_ne_zero h0))
    rw [Finsupp.sum, Finsupp.finsetSum_apply]
    by_cases hmem : (i - a.1, d - 1) ∈ P.support
    · rw [Finset.sum_eq_single (i - a.1, d - 1)]
      · simp [ha2, weylMulMonom]
      · intro b _ hne
        simp only [ha2, weylMulMonom, Finsupp.smul_single, smul_eq_mul, mul_one,
          Finsupp.single_apply, Prod.mk.injEq]
        rw [if_neg]
        rintro ⟨h1, h2⟩
        apply hne
        exact Prod.ext (by omega) h2
      · intro h; exact absurd hmem h
    · have hP0 : P (i - a.1, d - 1) = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hP0, mul_zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      simp only [ha2, weylMulMonom, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_apply, Prod.mk.injEq]
      rw [if_neg]
      rintro ⟨h1, h2⟩
      have heq : b = (i - a.1, d - 1) := Prod.ext (by omega) h2
      subst heq
      exact hmem hb
  have hPQ : weylMul r P Q (i, d - 1) =
      (∑ a ∈ Q.support, Q a * P (i - a.1, d - 1)) +
      (d : ℂ) * ∑ b ∈ Q.support, P (i - b.1 + (r : ℤ), d) * (((b.1 : ℂ) / (r : ℂ)) * Q b) := by
    dsimp only [weylMul]
    rw [Finsupp.sum, Finsupp.finsetSum_apply]
    have hswap : ∑ x ∈ P.support, (Q.sum fun b v => (P x * v) • weylMulMonom r x.1 x.2 b.1 b.2) (i, d - 1) =
        ∑ b ∈ Q.support, ∑ x ∈ P.support,
          (P x * Q b) * weylMulMonom r x.1 x.2 b.1 0 (i, d - 1) := by
      simp_rw [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun x _ => ?_
      have hb2 : b.2 = 0 := by
        by_contra h0
        exact Finsupp.mem_support_iff.mp hb (hQ b.1 b.2 (Nat.pos_of_ne_zero h0))
      rw [hb2]
    rw [hswap, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsplit_x : ∑ x ∈ P.support, (P x * Q b) * weylMulMonom r x.1 x.2 b.1 0 (i, d - 1) =
        (∑ x ∈ P.support.filter (fun x => x.2 = d - 1),
            (P x * Q b) * weylMulMonom r x.1 x.2 b.1 0 (i, d - 1)) +
        (∑ x ∈ P.support.filter (fun x => x.2 = d),
            (P x * Q b) * weylMulMonom r x.1 x.2 b.1 0 (i, d - 1)) := by
      have hdisj : Disjoint (P.support.filter (fun x => x.2 = d - 1))
          (P.support.filter (fun x => x.2 = d)) := by
        rw [Finset.disjoint_filter]
        intro x _ h1 h2; omega
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        fun x hxP hxnot => ?_
      have hx_le : x.2 ≤ d := by
        by_contra hgt; push Not at hgt
        exact Finsupp.mem_support_iff.mp hxP (hP x.1 x.2 hgt)
      have hx_ne1 : x.2 ≠ d - 1 := fun h => hxnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxP, h⟩))
      have hx_ne2 : x.2 ≠ d := fun h => hxnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxP, h⟩))
      have hx_lt : x.2 < d - 1 := by omega
      rw [(weylMulMonom_top_two r x.1 x.2 b.1 i).1 (d - 1) hx_lt, mul_zero]
    rw [hsplit_x]
    congr 1
    · by_cases hmem : (i - b.1, d - 1) ∈ P.support
      · rw [Finset.sum_eq_single (i - b.1, d - 1)]
        · rw [(weylMulMonom_top_two r (i - b.1) (d - 1) b.1 i).2.1, if_pos (by omega), mul_one, mul_comm]
        · intro x hx hne
          have hx2 : x.2 = d - 1 := (Finset.mem_filter.mp hx).2
          rw [hx2, (weylMulMonom_top_two r x.1 (d - 1) b.1 i).2.1, if_neg]
          · ring
          · intro heq; apply hne; exact Prod.ext (by omega) hx2
        · intro h
          have hmemF : (i - b.1, d - 1) ∈ P.support.filter (fun x => x.2 = d - 1) :=
            Finset.mem_filter.mpr ⟨hmem, rfl⟩
          exact absurd hmemF h
      · have hP0 : P (i - b.1, d - 1) = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [hP0, mul_zero]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx1 : x ∈ P.support := (Finset.mem_filter.mp hx).1
        have hx2 : x.2 = d - 1 := (Finset.mem_filter.mp hx).2
        rw [hx2, (weylMulMonom_top_two r x.1 (d - 1) b.1 i).2.1, if_neg]
        · ring
        · intro heq
          have : x = (i - b.1, d - 1) := Prod.ext (by omega) hx2
          subst this; exact hmem hx1
    · by_cases hmem : (i - b.1 + (r : ℤ), d) ∈ P.support
      · rw [Finset.sum_eq_single (i - b.1 + (r : ℤ), d)]
        · rw [(weylMulMonom_top_two r (i - b.1 + (r : ℤ)) d b.1 i).2.2 hd,
            if_pos (by omega)]
          ring
        · intro x hx hne
          have hx2 : x.2 = d := (Finset.mem_filter.mp hx).2
          rw [hx2, (weylMulMonom_top_two r x.1 d b.1 i).2.2 hd, if_neg]
          · ring
          · intro heq; apply hne; exact Prod.ext (by omega) hx2
        · intro h
          have hmemF : (i - b.1 + (r : ℤ), d) ∈ P.support.filter (fun x => x.2 = d) :=
            Finset.mem_filter.mpr ⟨hmem, rfl⟩
          exact absurd hmemF h
      · have hP0 : P (i - b.1 + (r : ℤ), d) = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [hP0, zero_mul, mul_zero]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx1 : x ∈ P.support := (Finset.mem_filter.mp hx).1
        have hx2 : x.2 = d := (Finset.mem_filter.mp hx).2
        rw [hx2, (weylMulMonom_top_two r x.1 d b.1 i).2.2 hd, if_neg]
        · ring
        · intro heq
          have : x = (i - b.1 + (r : ℤ), d) := Prod.ext (by omega) hx2
          subst this; exact hmem hx1
  have hlaur : laurentMul (ySlice P d) (laurentDeriv r (ySlice Q 0)) i =
      ∑ b ∈ Q.support, P (i - b.1 + (r : ℤ), d) * (((b.1 : ℂ) / (r : ℂ)) * Q b) := by
    rw [laurentMul_apply]
    simp_rw [laurentDeriv_apply, ySlice_apply]
    have h1 : ∑ a ∈ (ySlice P d).support,
        P (a, d) * ((((i - a + (r : ℤ) : ℤ) : ℂ) / (r : ℂ)) * Q (i - a + (r : ℤ), 0)) =
        ∑ a ∈ (ySlice P d).support.filter (fun a => (i - a + (r : ℤ), 0) ∈ Q.support),
          P (a, d) * ((((i - a + (r : ℤ) : ℤ) : ℂ) / (r : ℂ)) * Q (i - a + (r : ℤ), 0)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot => ?_
      have hnotQ : (i - a + (r : ℤ), 0) ∉ Q.support := fun hq =>
        hnot (Finset.mem_filter.mpr ⟨ha, hq⟩)
      rw [Finsupp.notMem_support_iff.mp hnotQ, mul_zero, mul_zero]
    have h2 : ∑ b ∈ Q.support, P (i - b.1 + (r : ℤ), d) * (((b.1 : ℂ) / (r : ℂ)) * Q b) =
        ∑ b ∈ Q.support.filter (fun b => i - b.1 + (r : ℤ) ∈ (ySlice P d).support),
          P (i - b.1 + (r : ℤ), d) * (((b.1 : ℂ) / (r : ℂ)) * Q b) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot => ?_
      have hnotP : i - b.1 + (r : ℤ) ∉ (ySlice P d).support := fun hp =>
        hnot (Finset.mem_filter.mpr ⟨hb, hp⟩)
      have hP0 : ySlice P d (i - b.1 + (r : ℤ)) = 0 := Finsupp.notMem_support_iff.mp hnotP
      rw [ySlice_apply] at hP0
      rw [hP0, zero_mul]
    rw [h1, h2]
    refine Finset.sum_bij (fun a _ => (i - a + (r : ℤ), 0)) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨ha.2, ?_⟩
      have : i - (i - a + (r : ℤ)) + (r : ℤ) = a := by omega
      rw [this]; exact ha.1
    · intro a₁ _ a₂ _ heq
      have hfst : i - a₁ + (r : ℤ) = i - a₂ + (r : ℤ) := congrArg Prod.fst heq
      omega
    · intro b hb
      rw [Finset.mem_filter] at hb
      have hb2 : b.2 = 0 := by
        by_contra h0
        exact Finsupp.mem_support_iff.mp hb.1 (hQ b.1 b.2 (Nat.pos_of_ne_zero h0))
      refine ⟨i - b.1 + (r : ℤ), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨hb.2, ?_⟩
        have heq : (i - (i - b.1 + (r : ℤ)) + (r : ℤ), 0) = b := Prod.ext (by omega) hb2.symm
        rw [heq]; exact hb.1
      · exact Prod.ext (by omega) hb2.symm
    · intro a _
      have : i - (i - a + (r : ℤ)) + (r : ℤ) = a := by omega
      rw [this]
  rw [hQP, hPQ, hlaur]
  ring

private lemma part4 :
    ∀ (r : ℕ) (n : ℤ) (lam mu : ℂ) (A B : Expansion),
      0 < r → 0 < n → lam ≠ 0 → mu ≠ 0 →
      below r A n → below r B (-n) →
      (∀ (i : ℤ) (j : ℕ), 0 < j → B (i, j) = 0) →
      (∃ c : ℂ, c ≠ 0 ∧
        weylComm r (Finsupp.single (-n, 0) mu + B)
          (Finsupp.single (n + (r : ℤ), 1) lam + A) = Finsupp.single (0, 0) c) →
      (∀ (i : ℤ) (j : ℕ), 0 < j → A (i, j) = 0) ∧ B = 0 := by
  intro r n lam mu A B hr hn hlam hmu hA hB hB0 ⟨c, hc, hW⟩
  let Q : Expansion := Finsupp.single (-n, 0) mu + B
  let P : Expansion := Finsupp.single (n + (r : ℤ), 1) lam + A
  have hQ0 : ∀ (i : ℤ) (j : ℕ), 0 < j → Q (i, j) = 0 := by
    intro i j hj
    dsimp only [Q]
    rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (by intro h; have := congrArg Prod.snd h; omega),
      zero_add, hB0 i j hj]
  have hA_lead : A (n + (r : ℤ), 1) = 0 := by
    by_contra hne
    have := hA (n + (r : ℤ)) 1 hne
    omega
  have hB_lead : B (-n, 0) = 0 := by
    by_contra hne
    have := hB (-n) 0 hne
    omega
  have hP_lead : P (n + (r : ℤ), 1) = lam := by
    dsimp only [P]
    rw [Finsupp.add_apply, Finsupp.single_eq_same, hA_lead, add_zero]
  have hQ_lead : Q (-n, 0) = mu := by
    dsimp only [Q]
    rw [Finsupp.add_apply, Finsupp.single_eq_same, hB_lead, add_zero]
  have hDQ_lead : laurentDeriv r (ySlice Q 0) (-n - (r : ℤ)) =
      (((-n : ℤ) : ℂ) / (r : ℂ)) * mu := by
    rw [laurentDeriv_apply, ySlice_apply]
    have hidx : -n - (r : ℤ) + (r : ℤ) = -n := by omega
    rw [hidx, hQ_lead]
  have hDQ_ne : laurentDeriv r (ySlice Q 0) ≠ 0 := by
    intro h0
    have := congrArg (fun f : ℤ →₀ ℂ => f (-n - (r : ℤ))) h0
    rw [hDQ_lead, Finsupp.zero_apply] at this
    have hn0 : ((-n : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (div_ne_zero hn0 hr0) hmu this
  have hP_supp_ne : P.support.Nonempty :=
    ⟨(n + (r : ℤ), 1), Finsupp.mem_support_iff.mpr (by rw [hP_lead]; exact hlam)⟩
  let d : ℕ := (P.support.image Prod.snd).max' (hP_supp_ne.image Prod.snd)
  have hd_ge1 : 1 ≤ d :=
    Finset.le_max' (P.support.image Prod.snd) 1
      (Finset.mem_image.mpr ⟨(n + (r : ℤ), 1),
        Finsupp.mem_support_iff.mpr (by rw [hP_lead]; exact hlam), rfl⟩)
  have hP_le : ∀ (i : ℤ) (j : ℕ), d < j → P (i, j) = 0 := by
    intro i j hj
    by_contra hne
    have hle : j ≤ d := Finset.le_max' (P.support.image Prod.snd) j
      (Finset.mem_image.mpr ⟨(i, j), Finsupp.mem_support_iff.mpr hne, rfl⟩)
    omega
  have hPd_ne : ySlice P d ≠ 0 := by
    obtain ⟨p, hpS, hpd⟩ := Finset.mem_image.mp (Finset.max'_mem (P.support.image Prod.snd) _)
    have hpd' : p.2 = d := hpd
    intro h0
    have := congrArg (fun f : ℤ →₀ ℂ => f p.1) h0
    rw [ySlice_apply, ← hpd', Finsupp.zero_apply] at this
    exact Finsupp.mem_support_iff.mp hpS this
  have htop := weylComm_top_slice (r := r) hQ0 hd_ge1 hP_le
  have hW' : weylComm r Q P = Finsupp.single (0, 0) c := hW
  have hd_eq1 : d = 1 := by
    by_contra hne1
    have hd_ge2 : 2 ≤ d := by omega
    have hlhs : ySlice (weylComm r Q P) (d - 1) = 0 := by
      ext i
      rw [ySlice_apply, hW', Finsupp.single_apply, if_neg]
      · simp
      · intro heq; have := congrArg Prod.snd heq; omega
    rw [hlhs] at htop
    have hprod_ne : laurentMul (ySlice P d) (laurentDeriv r (ySlice Q 0)) ≠ 0 :=
      laurentMul_ne_zero hPd_ne hDQ_ne
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hzero : laurentMul (ySlice P d) (laurentDeriv r (ySlice Q 0)) = 0 := by
      have h1 : (d : ℂ) • laurentMul (ySlice P d) (laurentDeriv r (ySlice Q 0)) = 0 :=
        neg_eq_zero.mp htop.symm
      exact (smul_eq_zero.mp h1).resolve_left hdC
    exact hprod_ne hzero
  rw [hd_eq1] at htop hP_le
  simp only [Nat.sub_self, Nat.cast_one, one_smul] at htop
  have hslice0 : ySlice (weylComm r Q P) 0 = Finsupp.single 0 c := by
    ext i
    rw [ySlice_apply, hW', Finsupp.single_apply, Finsupp.single_apply]
    simp only [Prod.mk.injEq, and_true]
  rw [hslice0] at htop
  have hmul_eq : laurentMul (ySlice P 1) (laurentDeriv r (ySlice Q 0)) = Finsupp.single 0 (-c) := by
    have h1 := congrArg Neg.neg htop
    simp only [neg_neg] at h1
    rw [← h1, Finsupp.single_neg]
  obtain ⟨hP1_uniq, hDQ_uniq⟩ := laurentMul_eq_single_zero (neg_ne_zero.mpr hc) hmul_eq
  constructor
  · intro i j hj
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hgt | rfl
    · have hP0 := hP_le i j hgt
      dsimp only [P] at hP0
      rw [Finsupp.add_apply, Finsupp.single_apply,
        if_neg (by intro h; have := congrArg Prod.snd h; omega), zero_add] at hP0
      exact hP0
    · by_cases hi : i = n + (r : ℤ)
      · subst hi; exact hA_lead
      · by_contra hAne
        have hPne : ySlice P 1 i ≠ 0 := by
          rw [ySlice_apply]
          dsimp only [P]
          rw [Finsupp.add_apply, Finsupp.single_apply,
            if_neg (by intro h; exact hi (congrArg Prod.fst h).symm), zero_add]
          exact hAne
        have hPlam : ySlice P 1 (n + (r : ℤ)) ≠ 0 := by
          rw [ySlice_apply, hP_lead]; exact hlam
        exact hi (hP1_uniq i (n + (r : ℤ)) hPne hPlam)
  · ext ⟨i, j⟩
    rw [Finsupp.zero_apply]
    rcases eq_or_ne j 0 with rfl | hj
    · by_cases hi0 : i = 0
      · subst hi0
        by_contra hne
        have := hB 0 0 hne
        omega
      · by_cases hin : i = -n
        · subst hin; exact hB_lead
        · by_contra hBne
          have hQne : Q (i, 0) ≠ 0 := by
            dsimp only [Q]
            rw [Finsupp.add_apply, Finsupp.single_apply,
              if_neg (by intro h; exact hin (congrArg Prod.fst h).symm), zero_add]
            exact hBne
          have hDQi : laurentDeriv r (ySlice Q 0) (i - (r : ℤ)) ≠ 0 := by
            rw [laurentDeriv_apply, ySlice_apply]
            have hidx : i - (r : ℤ) + (r : ℤ) = i := by omega
            rw [hidx]
            have hiC : (i : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hi0
            have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            exact mul_ne_zero (div_ne_zero hiC hrC) hQne
          have hDQn : laurentDeriv r (ySlice Q 0) (-n - (r : ℤ)) ≠ 0 := by
            rw [hDQ_lead]
            have hnC : ((-n : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
            have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            exact mul_ne_zero (div_ne_zero hnC hrC) hmu
          have heq := hDQ_uniq (i - (r : ℤ)) (-n - (r : ℤ)) hDQi hDQn
          exact hin (by omega)
    · exact hB0 i j (Nat.pos_of_ne_zero hj)

end OMA.Mo335655C2

theorem OMA.solution : type_of% @OMA.S_mo_335655_c2.main :=
  ⟨OMA.Mo335655C2.part1, OMA.Mo335655C2.part2, OMA.Mo335655C2.part3, OMA.Mo335655C2.part4⟩
