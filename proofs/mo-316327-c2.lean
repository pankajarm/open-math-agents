import OMAStatements.S_mo_316327_c2
import Mathlib

namespace OMA.S_mo_316327_c2

open Polynomial

section
variable {R E J : Type} [CommRing R] [AddCommGroup E] [Module R E]

lemma aeval_eig (h : Module.End R E) (x : E) (c : R) (hx : h x = c • x) (p : R[X]) :
    aeval h p x = p.eval c • x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_smul]
  | monomial k a =>
    have : ∀ k : ℕ, (h ^ k) x = c ^ k • x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hx, smul_smul, pow_succ]
    simp [aeval_monomial, this, smul_smul, mul_comm]

variable [Algebra ℚ R]

/-- Lagrange basis polynomial at `0, ..., n`. -/
noncomputable def lb (R : Type) [CommRing R] [Algebra ℚ R] (n : ℕ) (i : Fin (n + 1)) : R[X] :=
  (Lagrange.basis Finset.univ (fun i : Fin (n + 1) => ((i : ℕ) : ℚ)) i).map (algebraMap ℚ R)

lemma inj (n : ℕ) : Set.InjOn (fun i : Fin (n + 1) => ((i : ℕ) : ℚ)) (Finset.univ : Finset (Fin (n + 1))) := by
  intro a _ b _ hab
  simpa [Fin.ext_iff] using hab

lemma lb_sum (n : ℕ) : ∑ i, lb R n i = 1 := by
  have := Lagrange.sum_basis (inj n) Finset.univ_nonempty
  unfold lb
  rw [← Polynomial.map_sum, this, Polynomial.map_one]

lemma lb_eval (n : ℕ) (i k : Fin (n + 1)) : (lb R n i).eval ((k : ℕ) : R) = if i = k then 1 else 0 := by
  have h : ((k : ℕ) : R) = algebraMap ℚ R ((k : ℕ) : ℚ) := by simp
  unfold lb
  rw [h, Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply]
  split_ifs with hik
  · subst hik
    rw [Polynomial.coe_aeval_eq_eval, Lagrange.eval_basis_self (inj n) (Finset.mem_univ _), map_one]
  · have h2 := Lagrange.eval_basis_of_ne (v := fun i : Fin (n + 1) => ((i : ℕ) : ℚ)) hik (Finset.mem_univ k)
    rw [Polynomial.coe_aeval_eq_eval]
    exact (congrArg _ h2).trans (map_zero _)

lemma lb_mul (n : ℕ) (i : Fin (n + 1)) :
    (∏ k : Fin (n + 1), (X - C ((k : ℕ) : R))) ∣ (X - C ((i : ℕ) : R)) * lb R n i := by
  have h1 : ∃ c : ℚ, (X - C ((i : ℕ) : ℚ)) * Lagrange.basis Finset.univ (fun i : Fin (n + 1) => ((i : ℕ) : ℚ)) i
      = C c * ∏ k : Fin (n + 1), (X - C ((k : ℕ) : ℚ)) := by
    refine ⟨∏ k ∈ Finset.univ.erase i, (((i : ℕ) : ℚ) - ((k : ℕ) : ℚ))⁻¹, ?_⟩
    unfold Lagrange.basis Lagrange.basisDivisor
    rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), map_prod]
    ring
  obtain ⟨c, hc⟩ := h1
  refine ⟨C (algebraMap ℚ R c), ?_⟩
  have h2 := congrArg (Polynomial.map (algebraMap ℚ R)) hc
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_prod] at h2
  have h3 : ∀ k : ℕ, algebraMap ℚ R ((k : ℕ) : ℚ) = (k : R) := fun k => map_natCast _ k
  simp only [h3] at h2
  unfold lb
  rw [h2, mul_comm]

lemma decomp_of (h : Module.End R E) (n : ℕ) (hs : SpectrumIn h n) (x : E) :
    ∃! y : Fin (n + 1) → E, (∀ i, h (y i) = ((i : ℕ) : R) • y i) ∧ ∑ i, y i = x := by
  refine ⟨fun i => aeval h (lb R n i) x, ⟨fun i => ?_, ?_⟩, ?_⟩
  · obtain ⟨q, hq⟩ := lb_mul (R := R) n i
    have h1 : aeval h ((X - C ((i : ℕ) : R)) * lb R n i) x = 0 := by
      rw [hq, map_mul]
      have : aeval h (∏ k : Fin (n + 1), (X - C ((k : ℕ) : R))) = 0 := hs
      rw [this]; simp
    rw [map_mul, Module.End.mul_apply] at h1
    simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply] at h1
    exact sub_eq_zero.1 h1
  · have := congrArg (fun p => aeval h p x) (lb_sum (R := R) n)
    simpa [map_sum] using this
  · rintro y ⟨hy, rfl⟩
    ext i
    rw [map_sum]
    simp only [aeval_eig h _ _ (hy _), lb_eval]
    simp

lemma nat_smul_zero {a b : ℕ} (hab : a ≠ b) (x : E) (h : ((a : ℕ) : R) • x = ((b : ℕ) : R) • x) : x = 0 := by
  have h1 : (algebraMap ℚ R ((a : ℚ) - b)) • x = 0 := by
    rw [map_sub, map_natCast, map_natCast, sub_smul, h, sub_self]
  have h2 : ((a : ℚ) - b) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
  have h3 : algebraMap ℚ R (((a : ℚ) - b)⁻¹) • (algebraMap ℚ R ((a : ℚ) - b)) • x = 0 := by rw [h1, smul_zero]
  rwa [smul_smul, ← map_mul, inv_mul_cancel₀ h2, map_one, one_smul] at h3

variable {θ : J → Module.End R E} {n : ℕ}

/-- The system of eigenspaces. -/
noncomputable def toSys (h : Module.End R E) (hs : SpectrumIn h n) (hc : ∀ j : J, h * θ j - θ j * h = -θ j) : HodgeSystem θ n where
  part i := LinearMap.ker (h - ((i : ℕ) : R) • (1 : Module.End R E))
  decomp x := by
    have := decomp_of h n hs x
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] using this
  shift j i x hx := by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero,
      Fin.val_succ, Fin.val_castSucc] at hx ⊢
    have h1 := LinearMap.congr_fun (hc j) x
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply, hx, map_smul] at h1
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]; push_cast; rw [add_smul, one_smul]; abel
  bot j x hx := by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at hx
    have hx' : h x = 0 := by rw [hx]; simp
    have h1 := LinearMap.congr_fun (hc j) x
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply, hx', map_zero, sub_zero] at h1
    have h2 : aeval h (∏ i : Fin (n + 1), (X - C ((i : ℕ) : R))) (θ j x) = 0 := by rw [show aeval h _ = 0 from hs]; simp
    rw [aeval_eig h (θ j x) (-1) (by rw [h1]; simp), Polynomial.eval_prod] at h2
    have h3 : (∏ i : Fin (n + 1), Polynomial.eval (-1) (X - C ((i : ℕ) : R)))
        = algebraMap ℚ R (∏ i : Fin (n + 1), (-1 - ((i : ℕ) : ℚ))) := by simp
    have h4 : (∏ i : Fin (n + 1), (-1 - ((i : ℕ) : ℚ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
      have : (0 : ℚ) ≤ ((i : ℕ) : ℚ) := by positivity
      intro hh; linarith
    rw [h3] at h2
    have h5 := congrArg (fun y => algebraMap ℚ R (∏ i : Fin (n + 1), (-1 - ((i : ℕ) : ℚ)))⁻¹ • y) h2
    simp only [smul_smul, ← map_mul, inv_mul_cancel₀ h4, map_one, one_smul, smul_zero] at h5
    exact h5

/-- The components of an element. -/
noncomputable def comp (D : HodgeSystem θ n) (x : E) : Fin (n + 1) → E := (D.decomp x).choose

lemma comp_mem (D : HodgeSystem θ n) (x : E) (i) : comp D x i ∈ D.part i := (D.decomp x).choose_spec.1.1 i
lemma comp_sum (D : HodgeSystem θ n) (x : E) : ∑ i, comp D x i = x := (D.decomp x).choose_spec.1.2
lemma comp_uniq (D : HodgeSystem θ n) (x : E) (y : Fin (n + 1) → E) (h1 : ∀ i, y i ∈ D.part i) (h2 : ∑ i, y i = x) :
    comp D x = y := ((D.decomp x).choose_spec.2 y ⟨h1, h2⟩).symm

/-- The sum of `i` times the `i`-th projection. -/
noncomputable def toEnd (D : HodgeSystem θ n) : Module.End R E where
  toFun x := ∑ i : Fin (n + 1), ((i : ℕ) : R) • comp D x i
  map_add' x y := by
    rw [comp_uniq D (x + y) (fun i => comp D x i + comp D y i)
      (fun i => add_mem (comp_mem D x i) (comp_mem D y i)) (by rw [Finset.sum_add_distrib, comp_sum, comp_sum])]
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    rw [comp_uniq D (c • x) (fun i => c • comp D x i)
      (fun i => Submodule.smul_mem _ _ (comp_mem D x i)) (by rw [← Finset.smul_sum, comp_sum])]
    simp [Finset.smul_sum, smul_comm c]

lemma toEnd_part (D : HodgeSystem θ n) (i : Fin (n + 1)) (x : E) (hx : x ∈ D.part i) :
    toEnd D x = ((i : ℕ) : R) • x := by
  change ∑ k : Fin (n + 1), ((k : ℕ) : R) • comp D x k = _
  rw [comp_uniq D x (Pi.single i x) (fun k => by
    by_cases hk : k = i
    · subst hk; simpa using hx
    · simp [hk]) (by simp)]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

lemma ext_part (D : HodgeSystem θ n) (f g : Module.End R E) (h : ∀ i, ∀ x ∈ D.part i, f x = g x) : f = g := by
  ext x
  rw [← comp_sum D x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => h i _ (comp_mem D x i)

/-- The grading element of a system. -/
noncomputable def toGr (D : HodgeSystem θ n) : GradingElement θ n where
  h := toEnd D
  spec := by
    refine ext_part D _ _ fun i x hx => ?_
    rw [aeval_eig _ x _ (toEnd_part D i x hx), Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
    simp
  comm j := by
    refine ext_part D _ _ fun i x hx => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply, toEnd_part D i x hx, map_smul]
    refine Fin.cases (fun hx => ?_) (fun k hx => ?_) i hx
    · rw [D.bot j x hx]; simp
    · rw [toEnd_part D _ _ (D.shift j k x hx)]
      simp only [Fin.val_succ, Fin.val_castSucc]
      push_cast; rw [add_smul, one_smul]; abel

lemma HS_ext {D D' : HodgeSystem θ n} (h : D.part = D'.part) : D = D' := by
  cases D; cases D'; cases h; rfl

lemma GE_ext {D D' : GradingElement θ n} (h : D.h = D'.h) : D = D' := by
  cases D; cases D'; cases h; rfl

/-- The bijection. -/
noncomputable def theEquiv : HodgeSystem θ n ≃ GradingElement θ n where
  toFun := toGr
  invFun g := toSys g.h g.spec g.comm
  left_inv D := by
    apply HS_ext
    funext i
    ext x
    change x ∈ LinearMap.ker (toEnd D - ((i : ℕ) : R) • (1 : Module.End R E)) ↔ _
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    refine ⟨fun h => ?_, toEnd_part D i x⟩
    have h1 : (fun k : Fin (n + 1) => ((k : ℕ) : R) • comp D x k) = fun k => ((i : ℕ) : R) • comp D x k := by
      rw [← comp_uniq D (toEnd D x) _ (fun k => Submodule.smul_mem _ _ (comp_mem D x k)) rfl]
      exact comp_uniq D _ _ (fun k => Submodule.smul_mem _ _ (comp_mem D x k))
        (by rw [← Finset.smul_sum, comp_sum, h])
    have h2 : ∀ k, k ≠ i → comp D x k = 0 := fun k hk =>
      nat_smul_zero (R := R) (fun hh => hk (Fin.ext hh)) _ (congrFun h1 k)
    rw [← comp_sum D x, Finset.sum_eq_single i (fun k _ hk => h2 k hk) (by simp)]
    exact comp_mem D x i
  right_inv g := by
    apply GE_ext
    refine ext_part (toSys g.h g.spec g.comm) _ _ fun i x hx => ?_
    change toEnd _ x = _
    rw [toEnd_part _ i x hx]
    have : x ∈ LinearMap.ker (g.h - ((i : ℕ) : R) • (1 : Module.End R E)) := hx
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at this
    exact this.symm

end

theorem mainP : type_of% @main := by
  refine ⟨fun R E J _ _ _ _ θ n => ⟨theEquiv, fun D i x hx => toEnd_part D i x hx⟩, ?_⟩
  intro R E J L _ _ _ _ _ _ _ _ h θ n hc hs
  refine ⟨toSys (LieModule.toEnd R L E h) hs (fun j => ?_), fun i => rfl⟩
  ext x
  have h1 := lie_lie h (θ j) x
  rw [hc, neg_lie] at h1
  exact h1.symm

end OMA.S_mo_316327_c2

theorem OMA.solution : type_of% @OMA.S_mo_316327_c2.main := @OMA.S_mo_316327_c2.mainP
