import OMAStatements.S_mo_391836_c2
import Mathlib

open MvPolynomial Module
open OMA.S_mo_391836_c2

namespace P391836

section linalg

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- For an endomorphism of finite order, eigenspaces map onto eigenspaces of a quotient. -/
lemma eig_surj (T : End ℂ V) (S : End ℂ W) (q : V →ₗ[ℂ] W) (hq : Function.Surjective q)
    (h : ∀ x, q (T x) = S (q x)) (k : ℕ) (hk : k ≠ 0) (hT : T ^ k = 1) (μ : ℂ) (y : W) (hy : S y = μ • y) :
    ∃ x, T x = μ • x ∧ q x = y := by
  by_cases hy0 : y = 0
  · exact ⟨0, by simp, by simp [hy0]⟩
  obtain ⟨x, rfl⟩ := hq y
  have hpow : ∀ j : ℕ, q ((T ^ j) x) = μ ^ j • q x := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Module.End.mul_apply, h, ih, map_smul, hy, smul_smul, pow_succ]
  have hμ : μ ^ k = 1 := by
    have := hpow k
    rw [hT, Module.End.one_apply] at this
    by_contra hne
    have h2 : (μ ^ k - 1) • q x = 0 := by rw [sub_smul, ← this, one_smul, sub_self]
    exact (smul_eq_zero.1 h2).elim (fun h => hne (sub_eq_zero.1 h)) hy0
  have hμ0 : μ ≠ 0 := by rintro rfl; rw [zero_pow hk] at hμ; exact zero_ne_one hμ
  let z : V := ∑ j ∈ Finset.range k, (μ⁻¹) ^ j • (T ^ j) x
  have hz : T z = μ • z := by
    have e1 : T z = ∑ j ∈ Finset.range k, μ • ((μ⁻¹) ^ (j + 1) • (T ^ (j + 1)) x) := by
      simp only [z, map_sum, map_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, pow_succ' μ⁻¹, ← mul_assoc, mul_inv_cancel₀ hμ0, one_mul, pow_succ' T, Module.End.mul_apply]
    rw [e1, ← Finset.smul_sum]
    congr 1
    have e2 := Finset.sum_range_succ (fun j => (μ⁻¹) ^ j • (T ^ j) x) k
    rw [Finset.sum_range_succ'] at e2
    simp only [pow_zero, inv_pow, hμ, hT, inv_one] at e2
    simp only [z, inv_pow]
    exact add_right_cancel e2
  refine ⟨(k : ℂ)⁻¹ • z, by rw [map_smul, hz, smul_comm], ?_⟩
  have hqz : q z = (k : ℂ) • q x := by
    simp only [z, map_sum, map_smul, hpow, smul_smul]
    rw [Finset.sum_congr rfl fun j _ => by rw [← mul_pow, inv_mul_cancel₀ hμ0, one_pow, one_smul]]
    simp [Nat.cast_smul_eq_nsmul]
  rw [map_smul, hqz, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk), one_smul]

lemma eig_rank [FiniteDimensional ℂ V] (T : End ℂ V) (S : End ℂ W) (q : V →ₗ[ℂ] W) (hq : Function.Surjective q)
    (h : ∀ x, q (T x) = S (q x)) (k : ℕ) (hk : k ≠ 0) (hT : T ^ k = 1) (μ : ℂ) :
    finrank ℂ (End.eigenspace T μ) = finrank ℂ (End.eigenspace S μ) +
      finrank ℂ (End.eigenspace T μ ⊓ LinearMap.ker q : Submodule ℂ V) := by
  let r : End.eigenspace T μ →ₗ[ℂ] W := q.domRestrict _
  have h1 : LinearMap.range r = End.eigenspace S μ := by
    ext y
    rw [End.mem_eigenspace_iff]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      change S (q x) = μ • q x
      rw [← h, End.mem_eigenspace_iff.1 hx, map_smul]
    · intro hy
      obtain ⟨x, hx, rfl⟩ := eig_surj T S q hq h k hk hT μ y hy
      exact ⟨⟨x, End.mem_eigenspace_iff.2 hx⟩, rfl⟩
  have h2 : LinearMap.ker r = (LinearMap.ker q).submoduleOf (End.eigenspace T μ) := rfl
  have h3 := r.finrank_range_add_finrank_ker
  rw [h1, h2] at h3
  rw [← h3]
  congr 1
  have h4 : ((LinearMap.ker q).submoduleOf (End.eigenspace T μ)).map (End.eigenspace T μ).subtype =
      End.eigenspace T μ ⊓ LinearMap.ker q := Submodule.map_comap_subtype _ _
  rw [← h4]
  exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq

lemma eig_const (ν μ : ℂ) : finrank ℂ (End.eigenspace (ν • (1 : End ℂ ℂ)) μ) = if μ = ν then 1 else 0 := by
  split_ifs with h
  · have : End.eigenspace (ν • (1 : End ℂ ℂ)) μ = ⊤ := by
      rw [eq_top_iff]; intro x _; rw [End.mem_eigenspace_iff]; simp [h]
    rw [this, finrank_top, finrank_self]
  · have : End.eigenspace (ν • (1 : End ℂ ℂ)) μ = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rw [End.mem_eigenspace_iff] at hx
      simp only [LinearMap.smul_apply, End.one_apply, smul_eq_mul, mul_eq_mul_right_iff] at hx
      exact hx.resolve_left fun h' => h h'.symm
    rw [this, finrank_bot]

end linalg

section diff

variable {N : ℕ}

/-- `F` along the line `P + s u`. -/
noncomputable def line (P u : Fin (N + 1) → ℂ) (F : MvPolynomial (Fin (N + 1)) ℂ) : Polynomial ℂ :=
  aeval (fun i => Polynomial.C (P i) + Polynomial.X * Polynomial.C (u i)) F

lemma line_eval (P u : Fin (N + 1) → ℂ) (F : MvPolynomial (Fin (N + 1)) ℂ) (s : ℂ) :
    (line P u F).eval s = eval (P + s • u) F := by
  have : ((Polynomial.evalRingHom s).comp (aeval (R := ℂ) (fun i => Polynomial.C (P i) + Polynomial.X * Polynomial.C (u i))).toRingHom)
      = eval (P + s • u) := by
    ext i
    · simp
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, Polynomial.coe_evalRingHom,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, eval_X, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
  exact RingHom.congr_fun this F

lemma line_deriv (P u : Fin (N + 1) → ℂ) (F : MvPolynomial (Fin (N + 1)) ℂ) :
    (line P u F).derivative.eval 0 = dF F P u := by
  have hd : ∀ F, dF F P u = ∑ i, eval P (pderiv i F) * u i := by
    intro F; simp [dF]
  have h0 : ∀ F, (line P u F).eval 0 = eval P F := by intro F; rw [line_eval]; simp
  rw [hd]
  induction F using MvPolynomial.induction_on with
  | C a => simp [line]
  | add a b ha hb =>
    have : line P u (a + b) = line P u a + line P u b := map_add _ _ _
    rw [this, Polynomial.derivative_add, Polynomial.eval_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, add_mul]
  | mul_X a j ha =>
    have : line P u (a * X j) = line P u a * (Polynomial.C (P j) + Polynomial.X * Polynomial.C (u j)) := by
      simp [line]
    rw [this, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, ha, h0]
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul, add_mul, eval_X, Finset.sum_add_distrib]
    have e1 : ∑ i, eval P a * eval P (pderiv i (X j)) * u i = eval P a * u j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; rw [pderiv_X_of_ne hi.symm]; simp
      · simp
    rw [e1, Finset.sum_mul]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    simp only [Polynomial.eval_zero, Polynomial.eval_one]
    rw [add_comm]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring

lemma hom_eval {F : MvPolynomial (Fin (N + 1)) ℂ} {e : ℕ} (hF : F.IsHomogeneous e) (c : ℂ) (x : Fin (N + 1) → ℂ) :
    eval (c • x) F = c ^ e * eval x F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 := hF (mem_support_iff.1 hd)
  have h2 : ∑ i, d i = e := by
    rw [← h1]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h2]
  ring

lemma dF_of_eval (F : MvPolynomial (Fin (N + 1)) ℂ) (P u P' u' : Fin (N + 1) → ℂ) (c : ℂ)
    (h : ∀ s : ℂ, eval (P' + s • u') F = c * eval (P + s • u) F) : dF F P' u' = c * dF F P u := by
  have : line P' u' F = Polynomial.C c * line P u F := by
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_mul, Polynomial.eval_C, line_eval, line_eval, h]
  rw [← line_deriv, ← line_deriv, this, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]

lemma euler {F : MvPolynomial (Fin (N + 1)) ℂ} {e : ℕ} (hF : F.IsHomogeneous e) (P : Fin (N + 1) → ℂ)
    (h0 : eval P F = 0) : dF F P P = 0 := by
  have : line P P F = 0 := by
    apply Polynomial.funext
    intro s
    rw [line_eval, show P + s • P = (1 + s) • P by rw [add_smul, one_smul], hom_eval hF, h0]; simp
  rw [← line_deriv, this]; simp

lemma dF_inv {F : MvPolynomial (Fin (N + 1)) ℂ} {e : ℕ} (hF : F.IsHomogeneous e) (g : End ℂ (Fin (N + 1) → ℂ))
    (χ l : ℂ) (hl : l ≠ 0) (P : Fin (N + 1) → ℂ) (h : g P = l • P) (hχ : ∀ x, eval (g x) F = χ * eval x F)
    (u : Fin (N + 1) → ℂ) : dF F P ((l⁻¹ • g) u) = χ * (l ^ e)⁻¹ * dF F P u := by
  apply dF_of_eval
  intro s
  have : P + s • (l⁻¹ • g) u = l⁻¹ • g (P + s • u) := by
    rw [map_add, h, map_smul, smul_add, smul_smul, inv_mul_cancel₀ hl, one_smul, LinearMap.smul_apply, smul_comm]
  rw [this, hom_eval hF, hχ, inv_pow]; ring

end diff

section main

variable {N e k : ℕ} (F : MvPolynomial (Fin (N + 1)) ℂ) (g : End ℂ (Fin (N + 1) → ℂ)) (χ l : ℂ) (P : Fin (N + 1) → ℂ)
      (h : g P = l • P)

include h in
lemma l_pow (hg : g ^ k = 1) (hP : P ≠ 0) : l ^ k = 1 := by
  have hp : ∀ j : ℕ, (g ^ j) P = l ^ j • P := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ]
  have h1 := hp k
  rw [hg, End.one_apply] at h1
  by_contra hne
  have h2 : (l ^ k - 1) • P = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
  exact (smul_eq_zero.1 h2).elim (fun h => hne (sub_eq_zero.1 h)) hP

include h in
lemma l_ne (hk : k ≠ 0) (hg : g ^ k = 1) (hP : P ≠ 0) : l ≠ 0 := by
  rintro rfl
  have := l_pow g 0 P h hg hP
  rw [zero_pow hk] at this
  exact zero_ne_one this

include h in
lemma T_pow (hg : g ^ k = 1) (hP : P ≠ 0) : (l⁻¹ • g) ^ k = 1 := by
  rw [smul_pow, hg, inv_pow, l_pow g l P h hg hP, inv_one, one_smul]

lemma eig_scale (hl : l ≠ 0) (μ : ℂ) : End.eigenspace (l⁻¹ • g) μ = End.eigenspace g (l * μ) := by
  ext x
  rw [End.mem_eigenspace_iff, End.mem_eigenspace_iff, LinearMap.smul_apply, inv_smul_eq_iff₀ hl, smul_smul]

lemma jac_mk (u) : jac g l P h (Submodule.mkQ _ u) = Submodule.mkQ _ ((l⁻¹ • g) u) := rfl

lemma jac_pow (hg : g ^ k = 1) (hP : P ≠ 0) : (jac g l P h) ^ k = 1 := by
  have hj : ∀ (j : ℕ) u, ((jac g l P h) ^ j) (Submodule.mkQ _ u) = Submodule.mkQ _ (((l⁻¹ • g) ^ j) u) := by
    intro j
    induction j with
    | zero => intro u; rfl
    | succ j ih => intro u; rw [pow_succ, End.mul_apply, jac_mk, ih, pow_succ, End.mul_apply]
  refine LinearMap.ext fun x => ?_
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [hj, T_pow g l P h hg hP]; rfl

/-- Weights on `T_P ℙ^N` are the eigenvalues of `l⁻¹ g`, with one `1` removed. -/
lemma multP_add (hk : k ≠ 0) (hg : g ^ k = 1) (hP : P ≠ 0) (μ : ℂ) :
    multP g l P h μ + (if μ = 1 then 1 else 0) = finrank ℂ (End.eigenspace g (l * μ)) := by
  have hl := l_ne g l P h hk hg hP
  rw [← eig_scale g l hl, eig_rank (l⁻¹ • g) (jac g l P h) (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    (fun x => rfl) k hk (T_pow g l P h hg hP) μ, Submodule.ker_mkQ]
  have hTP : (l⁻¹ • g) P = P := by rw [LinearMap.smul_apply, h, inv_smul_smul₀ hl]
  rw [multP]
  congr 1
  split_ifs with h1
  · have : End.eigenspace (l⁻¹ • g) μ ⊓ Submodule.span ℂ {P} = Submodule.span ℂ {P} := by
      rw [inf_eq_right, Submodule.span_singleton_le_iff_mem, End.mem_eigenspace_iff, hTP, h1, one_smul]
    rw [this, finrank_span_singleton hP]
  · have : End.eigenspace (l⁻¹ • g) μ ⊓ Submodule.span ℂ {P} = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hx1, hx2⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx2
      have hx1' := End.mem_eigenspace_iff.1 hx1
      rw [map_smul, hTP] at hx1'
      have h2 : (μ - 1) • (c • P) = 0 := by rw [sub_smul, ← hx1', one_smul, sub_self]
      exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h1)
    rw [this, finrank_bot]

variable (hF : F.IsHomogeneous e) (h0 : eval P F = 0)

/-- `dF` on `T_P ℙ^N`. -/
noncomputable def dq : TP P →ₗ[ℂ] ℂ := Submodule.liftQ _ (dF F P) (by
  rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; exact euler hF P h0)

lemma ker_dq : LinearMap.ker (dq F P hF h0) = TX F P := Submodule.ker_liftQ _ _ _

include hF h0 in
lemma multX_add (hk : k ≠ 0) (hg : g ^ k = 1) (hP : P ≠ 0) (hχ : ∀ x, eval (g x) F = χ * eval x F)
    (hd : dF F P ≠ 0) (μ : ℂ) :
    multP g l P h μ = multX F g l P h μ + if μ = χ * (l ^ e)⁻¹ then 1 else 0 := by
  have hl := l_ne g l P h hk hg hP
  have hs : Function.Surjective (dq F P hF h0) := by
    intro y
    obtain ⟨x, hx⟩ := LinearMap.surjective hd y
    exact ⟨Submodule.mkQ _ x, hx⟩
  rw [multP, eig_rank (jac g l P h) ((χ * (l ^ e)⁻¹) • (1 : End ℂ ℂ)) (dq F P hF h0) hs ?_ k hk
    (jac_pow g l P h hg hP) μ, ker_dq, eig_const, multX, add_comm]
  intro x
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
  exact dF_inv hF g χ l hl P h hχ u

end main

end P391836

open P391836 in
theorem OMA.solution : type_of% @OMA.S_mo_391836_c2.main := by
  refine ⟨?_, ?_⟩
  · intro N e k F g χ l P h hF hk hg hχ hP h0 hd
    have hl := l_ne g l P h hk hg hP
    have hle := pow_ne_zero e hl
    have hm := multX_add F g χ l P h hF h0 hk hg hP hχ hd
    have h1 := multP_add g l P h hk hg hP 1
    rw [if_pos rfl, mul_one] at h1
    have hm1 := hm 1
    refine ⟨?_, hm, h1, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨(l⁻¹ • g) u, ?_, rfl⟩
      have hu' : dF F P u = 0 := hu
      change dF F P _ = 0
      rw [dF_inv hF g χ l hl P h hχ, hu', mul_zero]
    · intro he
      rw [if_pos (by rw [he, mul_inv_cancel₀ hle])] at hm1
      refine ⟨?_, by omega⟩
      obtain ⟨u, hu1, hu2⟩ := eig_surj (l⁻¹ • g) ((χ * (l ^ e)⁻¹) • (1 : End ℂ ℂ)) (dF F P) (LinearMap.surjective hd)
        (fun x => dF_inv hF g χ l hl P h hχ x) k hk (T_pow g l P h hg hP) 1 1
        (by rw [he, mul_inv_cancel₀ hle, one_smul, one_smul, End.one_apply])
      refine ⟨u, ?_, by rw [hu2]; exact one_ne_zero⟩
      rw [← mul_one l, ← eig_scale g l hl]
      exact End.mem_eigenspace_iff.2 hu1
    · intro he
      rw [if_neg (by intro h'; rw [eq_mul_inv_iff_mul_eq₀ hle, one_mul] at h'; exact he h'.symm)] at hm1
      refine ⟨fun x hx => ?_, by omega⟩
      have h2 := hχ x
      rw [End.mem_eigenspace_iff.1 hx, hom_eval hF] at h2
      have h3 : (l ^ e - χ) * eval x F = 0 := by rw [sub_mul, h2, sub_self]
      exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm he))
  · intro p f t a h hp hf ht ht1 ha hfa hdf
    have hp0 : p ≠ 0 := by omega
    have hsc : ∀ x : Fin 4 → ℂ, scaleW t x = ![t * x 0, x 1, x 2, x 3] := by
      intro x
      ext i
      rw [scaleW, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
      fin_cases i <;> simp
    have hpow : ∀ (j : ℕ) (x : Fin 4 → ℂ), (scaleW t ^ j) x = ![t ^ j * x 0, x 1, x 2, x 3] := by
      intro j
      induction j with
      | zero => intro x; ext i; fin_cases i <;> simp
      | succ j ih =>
        intro x
        rw [pow_succ, End.mul_apply, hsc, ih]
        ext i; fin_cases i <;> simp [pow_succ, mul_assoc]
    have hg : scaleW t ^ p = 1 := by
      refine LinearMap.ext fun x => ?_
      rw [hpow, ht]
      ext i; fin_cases i <;> simp
    have hev : ∀ x : Fin 4 → ℂ, eval x (cover p f) = x 0 ^ p - eval (fun i => x (Fin.succ i)) f := by
      intro x
      simp [cover, eval_rename, Function.comp_def]
    have hF : (cover p f).IsHomogeneous p := (isHomogeneous_X_pow _ _).sub hf.rename_isHomogeneous
    have hχ : ∀ x, eval (scaleW t x) (cover p f) = 1 * eval x (cover p f) := by
      intro x
      rw [hev, hev, hsc]
      have : (fun i : Fin 3 => (![t * x 0, x 1, x 2, x 3] : Fin 4 → ℂ) i.succ) = fun i => x i.succ := by
        ext i; fin_cases i <;> rfl
      rw [this]
      simp [mul_pow, ht]
    have hP : (Fin.cons 0 a : Fin 4 → ℂ) ≠ 0 := by
      intro h'
      apply ha
      ext i
      simpa using congrFun h' i.succ
    have h0 : eval (Fin.cons 0 a : Fin 4 → ℂ) (cover p f) = 0 := by
      rw [hev]; simp [hfa, hp0]
    have hd : dF (cover p f) (Fin.cons 0 a : Fin 4 → ℂ) ≠ 0 := by
      obtain ⟨i, hi⟩ := hdf
      intro h'
      apply hi
      have h2 := LinearMap.congr_fun h' (Pi.single i.succ 1)
      have h3 : eval (Fin.cons 0 a : Fin 4 → ℂ) (pderiv i.succ (cover p f)) = 0 := by
        simpa [dF, Pi.single_apply] using h2
      rw [cover, map_sub, pderiv_rename (Fin.succ_injective _), Derivation.leibniz_pow,
        pderiv_X_of_ne (Fin.succ_ne_zero i).symm, map_sub, eval_rename] at h3
      simpa [Function.comp_def] using h3
    have hm := multX_add (cover p f) (scaleW t) 1 1 _ h hF h0 hp0 hg hP hχ hd
    have hq := multP_add (scaleW t) 1 _ h hp0 hg hP
    have r1 : finrank ℂ (End.eigenspace (scaleW t) (1 * 1)) = 3 := by
      let q : (Fin 4 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 0
      have : End.eigenspace (scaleW t) (1 * 1) = LinearMap.ker q := by
        ext x
        rw [End.mem_eigenspace_iff, LinearMap.mem_ker, hsc, one_mul, one_smul]
        change _ ↔ x 0 = 0
        constructor
        · intro hx
          have h2 : t * x 0 = x 0 := congrFun hx 0
          have h3 : (t - 1) * x 0 = 0 := by rw [sub_mul, h2, one_mul, sub_self]
          exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 ht1)
        · intro hx
          ext i; fin_cases i <;> simp [hx]
      rw [this]
      have h2 := q.finrank_range_add_finrank_ker
      have h3 : LinearMap.range q = ⊤ := LinearMap.range_eq_top.2 (LinearMap.proj_surjective 0)
      rw [h3, finrank_top, finrank_self, finrank_fin_fun] at h2
      omega
    have r2 : finrank ℂ (End.eigenspace (scaleW t) (1 * t)) = 1 := by
      have : End.eigenspace (scaleW t) (1 * t) = Submodule.span ℂ {(Pi.single 0 1 : Fin 4 → ℂ)} := by
        ext x
        rw [End.mem_eigenspace_iff, Submodule.mem_span_singleton, hsc, one_mul]
        constructor
        · intro hx
          have hz : ∀ i : Fin 3, x i.succ = 0 := by
            intro i
            have h2 : x i.succ = t * x i.succ := by
              have := congrFun hx i.succ
              fin_cases i <;> simpa using this
            have h3 : (t - 1) * x i.succ = 0 := by rw [sub_mul, ← h2, one_mul, sub_self]
            exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 ht1)
          refine ⟨x 0, ?_⟩
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp
          · simp [hz j]
        · rintro ⟨c, rfl⟩
          ext i; fin_cases i <;> simp
      rw [this, finrank_span_singleton]
      intro h'
      simpa using congrFun h' 0
    have q1 := hq 1
    have q2 := hq t
    have m1 := hm 1
    have m2 := hm t
    rw [r1, if_pos rfl] at q1
    rw [r2, if_neg ht1] at q2
    rw [one_pow, inv_one, mul_one, if_pos rfl] at m1
    rw [one_pow, inv_one, mul_one, if_neg ht1] at m2
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rw [← ker_dq (cover p f) _ hF h0]
    have h2 := (dq (cover p f) _ hF h0).finrank_range_add_finrank_ker
    have h3 : LinearMap.range (dq (cover p f) _ hF h0) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y
      obtain ⟨x, hx⟩ := LinearMap.surjective hd y
      exact ⟨Submodule.mkQ _ x, hx⟩
    have h4 : finrank ℂ (TP (Fin.cons 0 a : Fin 4 → ℂ)) + 1 = 4 := by
      have h5 := (Submodule.span ℂ {(Fin.cons 0 a : Fin 4 → ℂ)}).finrank_quotient_add_finrank
      rw [finrank_span_singleton hP, finrank_fin_fun] at h5
      exact h5
    rw [h3, finrank_top, finrank_self] at h2
    omega
