import OMAStatements.S_mo_262240

open MvPolynomial Set Filter Topology

namespace OMA.P_mo_262240

open OMA.S_mo_262240

/-! ### Step 1: Existence of a nonzero common zero `x₀` of `f` and `g` -/

private lemma eval_smul_of_isHomogeneous {p : Equation} {d : ℕ} (hp : p.IsHomogeneous d)
    (c : ℂ) (x : Point) : eval (c • x) p = c ^ d * eval x p := by
  rw [p.as_sum]
  simp only [map_sum, eval_monomial, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : (∑ i : Fin 5, m i) = d := by
    have h := hp (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private lemma exists_root_binary_homog {p : Equation} {d : ℕ} (hp : p.IsHomogeneous d)
    (hd : 0 < d) (u v : Point) (huv : LinearIndependent ℂ ![u, v]) :
    ∃ x : Point, x ≠ 0 ∧ (∃ a b : ℂ, x = a • u + b • v) ∧ eval x p = 0 := by
  by_cases hu : eval u p = 0
  · refine ⟨u, ?_, ⟨1, 0, by simp⟩, hu⟩
    exact huv.ne_zero 0
  · let q : Polynomial ℂ :=
      eval (fun i => Polynomial.X * Polynomial.C (u i) + Polynomial.C (v i)) (map Polynomial.C p)
    have hq_eval : ∀ t : ℂ, q.eval t = eval (t • u + v) p := by
      intro t
      change Polynomial.evalRingHom t q = eval (t • u + v) p
      dsimp [q]
      rw [eval_map]
      have h : (Polynomial.evalRingHom t).comp (eval₂Hom Polynomial.C
          (fun i => Polynomial.X * Polynomial.C (u i) + Polynomial.C (v i))) =
          eval (t • u + v) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i; simp [Pi.smul_def, smul_eq_mul]; ring
      exact RingHom.congr_fun h p
    have hq_ne_const : q.natDegree ≠ 0 := by
      intro hdeg0
      have hconst : ∀ t : ℂ, q.eval t = q.eval 0 := fun t => by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        simp
      have hlim : Tendsto (fun n : ℕ => eval (u + (((n : ℂ) + 1)⁻¹) • v) p) atTop (𝓝 (eval u p)) := by
        have hcont : Continuous (fun x : Point => eval x p) := p.continuous_eval
        have ht : Tendsto (fun n : ℕ => u + (((n : ℂ) + 1)⁻¹) • v) atTop (𝓝 (u + (0 : ℂ) • v)) := by
          refine tendsto_const_nhds.add (Tendsto.smul ?_ tendsto_const_nhds)
          have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1)
        have ht' : Tendsto (fun n : ℕ => u + (((n : ℂ) + 1)⁻¹) • v) atTop (𝓝 u) := by
          simpa using ht
        exact (hcont.tendsto u).comp ht'
      have hval : ∀ n : ℕ, eval (u + (((n : ℂ) + 1)⁻¹) • v) p =
          (((n : ℂ) + 1)⁻¹) ^ d * q.eval 0 := by
        intro n
        have hne : ((n : ℂ) + 1) ≠ 0 := by
          exact_mod_cast (Nat.succ_ne_zero n)
        have h1 : u + (((n : ℂ) + 1)⁻¹) • v = (((n : ℂ) + 1)⁻¹) • (((n : ℂ) + 1) • u + v) := by
          ext i; simp; field_simp [hne]
        rw [h1, eval_smul_of_isHomogeneous hp, ← hq_eval, hconst]
      have hlim0 : Tendsto (fun n : ℕ => (((n : ℂ) + 1)⁻¹) ^ d * q.eval 0) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 : Tendsto (fun n : ℕ => (((n : ℂ) + 1)⁻¹ : ℂ)) atTop (𝓝 (0 : ℂ)) := by
          simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h1)
        have h3 : Tendsto (fun n : ℕ => ((((n : ℂ) + 1)⁻¹) ^ d) * q.eval 0) atTop (𝓝 ((0 : ℂ) ^ d * q.eval 0)) :=
          (h2.pow d).mul tendsto_const_nhds
        simpa [zero_pow (ne_of_gt hd)] using h3
      have heq0 : eval u p = 0 := tendsto_nhds_unique hlim (by simpa [hval] using hlim0)
      exact hu heq0
    rcases IsAlgClosed.exists_root q (by
      rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hq_ne_const; exact hq_ne_const rfl)]
      exact_mod_cast hq_ne_const) with ⟨t, ht⟩
    refine ⟨t • u + v, ?_, ⟨t, 1, by simp⟩, by rw [← hq_eval]; exact ht⟩
    intro hzero
    have hlin := Fintype.linearIndependent_iff.mp huv ![t, 1] (by simpa [Fin.sum_univ_two] using hzero)
    exact one_ne_zero (hlin 1)

private lemma eval_quadric_add {g : Equation} (hg : g.IsHomogeneous 2) (u v : Point) :
    eval (u + v) g = eval u g + (∑ i : Fin 5, v i * eval u (pderiv i g)) + eval v g := by
  -- Use Taylor expansion of `t ↦ eval (u + t • v) g` (degree 2 polynomial in `t`)!
  -- Even simpler: prove by induction on `g` using `IsHomogeneous.sum` (monomials of degree 2)!
  have hmon : ∀ (m : Fin 5 →₀ ℕ), (∑ i, m i) = 2 →
      eval (u + v) (monomial m (1 : ℂ)) =
        eval u (monomial m 1) + (∑ i : Fin 5, v i * eval u (pderiv i (monomial m 1))) + eval v (monomial m 1) := by
    intro m hm
    -- A monomial of degree 2 is `X a * X b` for some `a, b : Fin 5`.
    have hne : m ≠ 0 := by intro h0; simp [h0] at hm
    rcases Finsupp.ne_iff.mp hne with ⟨a, ha⟩
    have ha_pos : 1 ≤ m a := Nat.pos_of_ne_zero ha
    let m' := m - Finsupp.single a 1
    have hm' : (∑ i, m' i) = 1 := by
      have h1 : m = m' + Finsupp.single a 1 := by
        ext i; by_cases hi : i = a <;> simp [m', hi]; omega
      have h2 : (∑ i, m i) = (∑ i, m' i) + 1 := by
        conv_lhs => rw [h1]
        simp [Finset.sum_add_distrib]
      omega
    have hne' : m' ≠ 0 := by intro h0; simp [h0] at hm'
    rcases Finsupp.ne_iff.mp hne' with ⟨b, hb⟩
    have hb_pos : 1 ≤ m' b := Nat.pos_of_ne_zero hb
    have hm_eq : m = Finsupp.single a 1 + Finsupp.single b 1 := by
      have h1 : m = m' + Finsupp.single a 1 := by
        ext i; by_cases hi : i = a <;> simp [m', hi]; omega
      have h2 : m' = Finsupp.single b 1 := by
        ext i
        by_cases hi : i = b
        · rw [hi]
          have hle : m' b ≤ ∑ j, m' j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
          simp; omega
        · have hle : m' i + m' b ≤ ∑ j, m' j := by
            have := Finset.add_le_sum (f := fun j => m' j) (s := Finset.univ)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ b) hi
            exact this
          simp [hi]; omega
      rw [h1, h2, add_comm]
    have hmon_eq : monomial m (1 : ℂ) = X a * X b := by
      rw [hm_eq, X, X, monomial_mul, one_mul]
    rw [hmon_eq]
    simp only [map_mul, eval_X, Pi.add_apply, Derivation.leibniz, pderiv_X, map_add, smul_eq_mul,
      Finset.mul_sum, Finset.sum_add_distrib]
    have hs1 : ∑ x : Fin 5, v x * (u a * (eval u) (Pi.single (M := fun _ => Equation) x 1 b)) = v b * u a := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro x _ hxb; rw [Pi.single_eq_of_ne (Ne.symm hxb), map_zero, mul_zero, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hs2 : ∑ x : Fin 5, v x * (u b * (eval u) (Pi.single (M := fun _ => Equation) x 1 a)) = v a * u b := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hxa; rw [Pi.single_eq_of_ne (Ne.symm hxa), map_zero, mul_zero, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hs1, hs2]
    ring
  rw [g.as_sum]
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : (∑ i, m i) = 2 := by
    have h := hg (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  have hscal : monomial m (coeff m g) = C (coeff m g) * monomial m (1 : ℂ) := by
    rw [C_mul_monomial, mul_one]
  rw [hscal]
  simp only [map_mul, eval_C, pderiv_C_mul]
  have := hmon m hdeg
  calc coeff m g * eval (u + v) (monomial m 1)
      = coeff m g * (eval u (monomial m 1) + (∑ i : Fin 5, v i * eval u (pderiv i (monomial m 1))) + eval v (monomial m 1)) := by
        rw [this]
    _ = coeff m g * eval u (monomial m 1) +
        (∑ i : Fin 5, v i * (coeff m g * eval u (pderiv i (monomial m 1)))) +
        coeff m g * eval v (monomial m 1) := by
        rw [mul_add, mul_add, Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ => by ring

private lemma exists_common_zero (f g : Equation) (hf : f.IsHomogeneous 3) (hg : g.IsHomogeneous 2) :
    ∃ x : Point, x ≠ 0 ∧ eval x f = 0 ∧ eval x g = 0 := by
  -- Step 1: find `u₁ ≠ 0` with `eval u₁ g = 0`.
  have he01 : LinearIndependent ℂ ![(Pi.single (0 : Fin 5) (1 : ℂ) : Point), (Pi.single (1 : Fin 5) (1 : ℂ) : Point)] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    · have := congrFun hc 0; simpa [Fin.sum_univ_two] using this
    · have := congrFun hc 1; simpa [Fin.sum_univ_two] using this
  rcases exists_root_binary_homog hg (by omega) _ _ he01 with ⟨u₁, hu₁_ne, _, hu₁_g⟩
  -- Step 2: let `H` be the kernel of `v ↦ ∑ i, v i * eval u₁ (pderiv i g)`. `finrank H ≥ 4`.
  let φ : Point →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∑ i : Fin 5, v i * eval u₁ (pderiv i g)
      map_add' := fun v w => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.mul_sum, mul_assoc] }
  have hker_dim : 4 ≤ Module.finrank ℂ (LinearMap.ker φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hdom : Module.finrank ℂ Point = 5 := by simp [Point]
    have hrng : Module.finrank ℂ (LinearMap.range φ) ≤ 1 := by
      calc Module.finrank ℂ (LinearMap.range φ) ≤ Module.finrank ℂ ℂ := Submodule.finrank_le _
        _ = 1 := by simp
    omega
  -- Pick a 2-dim subspace inside `ker φ` independent of `u₁`: since `dim (ker φ) ≥ 4 > 2`,
  -- `ker φ` contains 3 linearly independent vectors, so at least 2 of them together with `u₁` are linearly independent!
  -- Even simpler: `ker φ ⊓ ker (v ↦ inner)` or quotient by `ℂ ∙ u₁` has dimension ≥ 3 ≥ 2!
  have hex_v : ∃ v₁ v₂ : Point, v₁ ∈ LinearMap.ker φ ∧ v₂ ∈ LinearMap.ker φ ∧
      LinearIndependent ℂ ![u₁, v₁, v₂] := by
    let K := LinearMap.ker φ
    -- Pick a linear functional `ψ : Point →ₗ[ℂ] ℂ` with `ψ u₁ = 1`, and intersect `K` with `ker ψ`!
    rcases Function.ne_iff.mp hu₁_ne with ⟨i₀, hi₀⟩
    let ψ : Point →ₗ[ℂ] ℂ := LinearMap.proj i₀
    let K' := K ⊓ LinearMap.ker ψ
    have hK'_dim : 3 ≤ Module.finrank ℂ K' := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq K (LinearMap.ker ψ)
      have hsup : Module.finrank ℂ (↥(K ⊔ LinearMap.ker ψ)) ≤ 5 := by
        calc Module.finrank ℂ (↥(K ⊔ LinearMap.ker ψ)) ≤ Module.finrank ℂ Point := Submodule.finrank_le _
          _ = 5 := by simp [Point]
      have hψ : 4 ≤ Module.finrank ℂ (LinearMap.ker ψ) := by
        have hrk := LinearMap.finrank_range_add_finrank_ker ψ
        have hdom : Module.finrank ℂ Point = 5 := by simp [Point]
        have hrng : Module.finrank ℂ (LinearMap.range ψ) ≤ 1 := by
          calc Module.finrank ℂ (LinearMap.range ψ) ≤ Module.finrank ℂ ℂ := Submodule.finrank_le _
            _ = 1 := by simp
        omega
      dsimp only [K, K'] at h1 hsup ⊢
      omega
    have hK'_basis := Module.finBasis ℂ K'
    have hcard : 3 ≤ Module.finrank ℂ K' := hK'_dim
    let v₁ : Point := (hK'_basis ⟨0, by omega⟩ : Point)
    let v₂ : Point := (hK'_basis ⟨1, by omega⟩ : Point)
    refine ⟨v₁, v₂, (hK'_basis ⟨0, by omega⟩).2.1, (hK'_basis ⟨1, by omega⟩).2.1, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 : c 0 = 0 := by
      have h0 := congrFun hc i₀
      have hv1 : v₁ i₀ = 0 := (hK'_basis ⟨0, by omega⟩).2.2
      have hv2 : v₂ i₀ = 0 := (hK'_basis ⟨1, by omega⟩).2.2
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv1, hv2,
        mul_zero, add_zero, Pi.zero_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_right hi₀
    have hc12 : c 1 • (hK'_basis ⟨0, by omega⟩) + c 2 • (hK'_basis ⟨1, by omega⟩) = 0 := by
      apply Subtype.ext
      simpa [Fin.sum_univ_three, hc0, v₁, v₂] using hc
    have hlin12 := Fintype.linearIndependent_iff.mp hK'_basis.linearIndependent
      (fun j => if j = ⟨0, by omega⟩ then c 1 else if j = ⟨1, by omega⟩ then c 2 else 0)
      (by
        have hsum : ∑ j : Fin (Module.finrank ℂ K'),
            (if j = ⟨0, by omega⟩ then c 1 else if j = ⟨1, by omega⟩ then c 2 else 0) • hK'_basis j =
            c 1 • hK'_basis ⟨0, by omega⟩ + c 2 • hK'_basis ⟨1, by omega⟩ := by
          rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; cases h)]
          · simp
          · intro j _ ⟨hj0, hj1⟩; simp [hj0, hj1]
          · simp
          · simp
        rw [hsum, hc12])
    intro i
    fin_cases i
    · exact hc0
    · simpa using hlin12 ⟨0, by omega⟩
    · simpa [Fin.ext_iff] using hlin12 ⟨1, by omega⟩
  rcases hex_v with ⟨v₁, v₂, hv₁K, hv₂K, huv12⟩
  have hv12 : LinearIndependent ℂ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := Fintype.linearIndependent_iff.mp huv12 ![0, c 0, c 1]
      (by simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hc)
    intro i; fin_cases i
    · exact h 1
    · exact h 2
  -- Step 3: find `u₂ ∈ span {v₁, v₂} \ {0}` with `eval u₂ g = 0`.
  rcases exists_root_binary_homog hg (by omega) v₁ v₂ hv12 with ⟨u₂, hu₂_ne, ⟨a, b, rfl⟩, hu₂_g⟩
  have hu₂K : a • v₁ + b • v₂ ∈ LinearMap.ker φ := Submodule.add_mem _ (Submodule.smul_mem _ _ hv₁K) (Submodule.smul_mem _ _ hv₂K)
  have hu12 : LinearIndependent ℂ ![u₁, a • v₁ + b • v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := Fintype.linearIndependent_iff.mp huv12 ![c 0, c 1 * a, c 1 * b] (by
      have h1 : c 0 • u₁ + c 1 • (a • v₁ + b • v₂) = 0 := by simpa [Fin.sum_univ_two] using hc
      simpa [Fin.sum_univ_three, smul_add, smul_smul, add_assoc] using h1)
    intro i; fin_cases i
    · exact h 0
    · by_contra hc1
      have ha0 : a = 0 := (mul_eq_zero.mp (h 1)).resolve_left hc1
      have hb0 : b = 0 := (mul_eq_zero.mp (h 2)).resolve_left hc1
      exact hu₂_ne (by simp [ha0, hb0])
  -- Step 4: find `x ∈ span {u₁, u₂} \ {0}` with `eval x f = 0`.
  rcases exists_root_binary_homog hf (by omega) u₁ (a • v₁ + b • v₂) hu12 with ⟨x, hx_ne, ⟨s, t, rfl⟩, hx_f⟩
  refine ⟨s • u₁ + t • (a • v₁ + b • v₂), hx_ne, hx_f, ?_⟩
  rw [eval_quadric_add hg, eval_smul_of_isHomogeneous hg, eval_smul_of_isHomogeneous hg, hu₁_g, hu₂_g]
  simp only [mul_zero, zero_add, add_zero]
  have hpderiv_hom : ∀ i : Fin 5, (pderiv i g).IsHomogeneous 1 := fun i => by
    simpa using hg.pderiv
  have hsum : ∑ i : Fin 5, (t • (a • v₁ + b • v₂)) i * eval (s • u₁) (pderiv i g) =
      t * s * φ (a • v₁ + b • v₂) := by
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_smul_of_isHomogeneous (hpderiv_hom i), pow_one]
    ring
  rw [hsum, hu₂K, mul_zero]

/-! ### Step 2: Construct a smooth quintic `w` vanishing at `x₀` -/

private lemma exists_smooth_quintic_vanishing (x₀ : Point) (hx₀ : x₀ ≠ 0) :
    ∃ w : Equation, w.IsHomogeneous 5 ∧ SmoothEquation w ∧ eval x₀ w = 0 := by
  rcases Function.ne_iff.mp hx₀ with ⟨i₀, hi₀⟩
  -- Pick `i₁ ≠ i₀`
  let i₁ : Fin 5 := if i₀ = 0 then 1 else 0
  have hi01 : i₁ ≠ i₀ := by
    dsimp [i₁]; split_ifs with h
    · subst h; decide
    · exact Ne.symm h
  by_cases h1 : x₀ i₁ = 0
  · -- Shear: `w = (X i₁ + X i₀)^5 - X i₀^5 + ∑_{i ∉ {i₀, i₁}} X i^5`?
    -- Wait: if some other `x₀ j ≠ 0`, `∑_{i ∉ {i₀, i₁}} (x₀ i)^5` might be nonzero!
    -- Even better: for ANY `x₀`, let `y_i = X i` for `i ≠ i₁`, and `y_{i₁} = X i₁ + X i₀`!
    -- Then `y_{i₀}(x₀) = x₀ i₀ ≠ 0` and `y_{i₁}(x₀) = x₀ i₁ + x₀ i₀ = x₀ i₀ ≠ 0`!
    -- Choose `c : Fin 5 → ℂ` with all `c i ≠ 0` and `∑ i, c i * (y_i(x₀))^5 = 0`!
    let S : ℂ := ∑ i ∈ Finset.univ.erase i₀, (if i = i₁ then x₀ i₀ else x₀ i) ^ 5
    let c1 : ℂ := if S = 0 then 2 else 1
    let S' : ℂ := ∑ i ∈ Finset.univ.erase i₀, (if i = i₁ then c1 else 1) * (if i = i₁ then x₀ i₀ else x₀ i) ^ 5
    have hS'_ne : S' ≠ 0 := by
      by_cases hS : S = 0
      · have hdiff : S' - S = (x₀ i₀) ^ 5 := by
          dsimp [S', S, c1]
          rw [if_pos hS, ← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single i₁]
          · simp; ring
          · intro j _ hj; simp [hj]
          · intro hi1; exact False.elim (hi1 (Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ _⟩))
        intro h0
        rw [h0, hS, sub_zero] at hdiff
        exact pow_ne_zero 5 hi₀ hdiff.symm
      · have heq : S' = S := by
          dsimp [S', S, c1]; rw [if_neg hS]; refine Finset.sum_congr rfl fun j _ => by simp
        rw [heq]; exact hS
    let c0 : ℂ := -S' / (x₀ i₀) ^ 5
    have hc0_ne : c0 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hS'_ne) (pow_ne_zero 5 hi₀)
    have hc1_ne : c1 ≠ 0 := by dsimp [c1]; split_ifs <;> norm_num
    let w : Equation :=
      C c0 * X i₀ ^ 5 + C c1 * (X i₁ + X i₀) ^ 5 +
        ∑ i ∈ (Finset.univ.erase i₀).erase i₁, X i ^ 5
    have hw_hom : w.IsHomogeneous 5 := by
      refine IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_
      · simpa using (isHomogeneous_C _ _).mul ((isHomogeneous_X _ _).pow 5)
      · simpa using (isHomogeneous_C _ _).mul (((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).pow 5)
      · exact IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_X _ _).pow 5
    have hw_eval : eval x₀ w = 0 := by
      dsimp [w]
      simp only [map_add, map_mul, eval_C, map_pow, eval_X, map_sum, h1, zero_add]
      have hsum : c1 * x₀ i₀ ^ 5 + ∑ i ∈ (Finset.univ.erase i₀).erase i₁, x₀ i ^ 5 = S' := by
        dsimp [S']
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ _⟩)]
        simp only [ite_true]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 : j ≠ i₁ := (Finset.mem_erase.mp hj).1
        simp [hj1]
      rw [add_assoc, hsum]
      dsimp [c0]
      have hi₀' : x₀ i₀ ≠ 0 := hi₀
      have hne : x₀ i₀ ^ 5 ≠ 0 := pow_ne_zero 5 hi₀'
      field_simp [hne, hi₀']
      ring
    have hw_smooth : SmoothEquation w := by
      refine ⟨?_, ?_⟩
      · intro h0
        have := congrArg (eval (Pi.single i₁ 1)) h0
        dsimp [w] at this
        simp only [map_add, map_mul, eval_C, map_pow, eval_X, map_sum, map_zero,
          Pi.single_eq_same, Pi.single_eq_of_ne hi01.symm, add_zero, zero_pow (by norm_num : 5 ≠ 0),
          mul_zero, zero_add, one_pow, mul_one] at this
        have hsum0 : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, ((Pi.single i₁ (1 : ℂ) : Point) i) ^ 5 = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1, zero_pow (by norm_num : 5 ≠ 0)]
        rw [hsum0, add_zero] at this
        exact hc1_ne this
      · intro x hx _
        by_contra hderiv
        push Not at hderiv
        have hderiv_other : ∀ j, j ≠ i₀ → j ≠ i₁ → x j = 0 := by
          intro j hj0 hj1
          have h := hderiv j
          dsimp [w] at h
          simp [pderiv_X, Pi.single_eq_of_ne hj0.symm, Pi.single_eq_of_ne hj1.symm] at h
          have hsum : ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
              5 * (x i ^ 4 * (eval x) (Pi.single (M := fun _ => Equation) j 1 i)) = 5 * x j ^ 4 := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij; rw [Pi.single_eq_of_ne hij, map_zero, mul_zero, mul_zero]
            · intro hj_mem; exact False.elim (hj_mem (Finset.mem_erase.mpr ⟨hj1, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩⟩))
          rw [hsum] at h
          have hx4 : x j ^ 4 = 0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
          exact eq_zero_of_pow_eq_zero hx4
        have hderiv_i1 : x i₁ + x i₀ = 0 := by
          have h := hderiv i₁
          dsimp [w] at h
          simp [pderiv_X, Pi.single_eq_of_ne hi01.symm] at h
          have hsum0 : ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
              5 * (x i ^ 4 * (eval x) (Pi.single (M := fun _ => Equation) i₁ 1 i)) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1, map_zero, mul_zero, mul_zero]
          rw [hsum0, add_zero] at h
          have h4 : (x i₁ + x i₀) ^ 4 = 0 := by
            have hne : c1 * 5 ≠ 0 := mul_ne_zero hc1_ne (by norm_num)
            have : c1 * 5 * (x i₁ + x i₀) ^ 4 = 0 := by linear_combination h
            exact (mul_eq_zero.mp this).resolve_left hne
          exact eq_zero_of_pow_eq_zero h4
        have hderiv_i0 : x i₀ = 0 := by
          have h := hderiv i₀
          dsimp [w] at h
          simp [pderiv_X, Pi.single_eq_of_ne hi01] at h
          have hsum0 : ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
              5 * (x i ^ 4 * (eval x) (Pi.single (M := fun _ => Equation) i₀ 1 i)) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              rw [Pi.single_eq_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, map_zero, mul_zero, mul_zero]
          rw [hsum0, add_zero, hderiv_i1, zero_pow (by norm_num : 4 ≠ 0), mul_zero, mul_zero, add_zero] at h
          have h4 : x i₀ ^ 4 = 0 := by
            have hne : c0 * 5 ≠ 0 := mul_ne_zero hc0_ne (by norm_num)
            have : c0 * 5 * x i₀ ^ 4 = 0 := by linear_combination h
            exact (mul_eq_zero.mp this).resolve_left hne
          exact eq_zero_of_pow_eq_zero h4
        apply hx
        ext j
        by_cases hj0 : j = i₀
        · rw [hj0, hderiv_i0]; rfl
        · by_cases hj1 : j = i₁
          · rw [hj1]; change x i₁ = 0; linear_combination hderiv_i1 - hderiv_i0
          · exact hderiv_other j hj0 hj1
    exact ⟨w, hw_hom, hw_smooth, hw_eval⟩
  · -- `x₀ i₁ ≠ 0` and `x₀ i₀ ≠ 0`: diagonal quintic `∑ c_i X_i^5` works!
    let S : ℂ := ∑ i ∈ Finset.univ.erase i₀, (x₀ i) ^ 5
    let c1 : ℂ := if S = 0 then 2 else 1
    let S' : ℂ := ∑ i ∈ Finset.univ.erase i₀, (if i = i₁ then c1 else 1) * (x₀ i) ^ 5
    have hS'_ne : S' ≠ 0 := by
      by_cases hS : S = 0
      · have hdiff : S' - S = (x₀ i₁) ^ 5 := by
          dsimp [S', S, c1]
          rw [if_pos hS, ← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single i₁]
          · simp; ring
          · intro j _ hj; simp [hj]
          · intro hi1; exact False.elim (hi1 (Finset.mem_erase.mpr ⟨hi01, Finset.mem_univ _⟩))
        intro h0
        rw [h0, hS, sub_zero] at hdiff
        exact pow_ne_zero 5 h1 hdiff.symm
      · have heq : S' = S := by
          dsimp [S', S, c1]; rw [if_neg hS]; refine Finset.sum_congr rfl fun j _ => by simp
        rw [heq]; exact hS
    let c0 : ℂ := -S' / (x₀ i₀) ^ 5
    have hc0_ne : c0 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hS'_ne) (pow_ne_zero 5 hi₀)
    have hc1_ne : c1 ≠ 0 := by dsimp [c1]; split_ifs <;> norm_num
    let c : Fin 5 → ℂ := fun i => if i = i₀ then c0 else if i = i₁ then c1 else 1
    have hc_ne : ∀ i, c i ≠ 0 := fun i => by
      dsimp [c]; split_ifs
      · exact hc0_ne
      · exact hc1_ne
      · exact one_ne_zero
    let w : Equation := ∑ i : Fin 5, C (c i) * X i ^ 5
    have hw_hom : w.IsHomogeneous 5 :=
      IsHomogeneous.sum _ _ _ fun i _ => by
        simpa using (isHomogeneous_C _ _).mul ((isHomogeneous_X _ _).pow 5)
    have hw_eval : eval x₀ w = 0 := by
      dsimp [w]
      simp only [map_sum, map_mul, eval_C, map_pow, eval_X]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hsum : ∑ i ∈ Finset.univ.erase i₀, c i * x₀ i ^ 5 = S' := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [c, (Finset.mem_erase.mp hj).1]
      rw [hsum]
      simp only [c, ite_true]
      dsimp [c0]
      have hi₀' : x₀ i₀ ≠ 0 := hi₀
      have hne : x₀ i₀ ^ 5 ≠ 0 := pow_ne_zero 5 hi₀'
      field_simp [hne, hi₀']
      ring
    have hw_smooth : SmoothEquation w := by
      refine ⟨?_, ?_⟩
      · intro h0
        have := congrArg (eval (Pi.single i₀ 1)) h0
        dsimp [w] at this
        simp only [map_sum, map_mul, eval_C, map_pow, eval_X, map_zero] at this
        rw [Finset.sum_eq_single i₀] at this
        · simp at this; exact hc_ne i₀ this
        · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_pow (by norm_num : 5 ≠ 0), mul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro x hx _
        rcases Function.ne_iff.mp hx with ⟨j, hj⟩
        refine ⟨j, ?_⟩
        dsimp [w]
        simp only [map_sum, Derivation.leibniz, pderiv_C, pderiv_pow, pderiv_X]
        rw [Finset.sum_eq_single j]
        · have hj' : x j ≠ 0 := hj
          simp [Pi.single_eq_same, hc_ne j, hj']
        · intro i _ hij; simp [Pi.single_eq_of_ne hij]
        · intro h; exact False.elim (h (Finset.mem_univ _))
    exact ⟨w, hw_hom, hw_smooth, hw_eval⟩

/-! ### Step 3: Flatness over `Polynomial ℂ` via torsion-freeness -/

private lemma flat_quotient_totalEquation (f g w : Equation)
    (hfib_ne : ∀ t : ℂ, fiber f g w t ≠ 0) :
    Module.Flat (Polynomial ℂ)
      (MvPolynomial (Fin 5) (Polynomial ℂ) ⧸ Ideal.span {totalEquation f g w}) := by
  suffices htf : Module.IsTorsionFree (Polynomial ℂ)
      (MvPolynomial (Fin 5) (Polynomial ℂ) ⧸ Ideal.span {totalEquation f g w}) by
    exact inferInstance
  rw [Module.isTorsionFree_iff_smul_eq_zero]
  intro p x hpx
  rcases Ideal.Quotient.mk_surjective x with ⟨H, rfl⟩
  by_cases hp0 : p = 0
  · exact Or.inl hp0
  · right
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hmem : C p * H ∈ Ideal.span {totalEquation f g w} := by
      have h1 : Ideal.Quotient.mk (Ideal.span {totalEquation f g w}) (C p * H) = 0 := by
        rw [← smul_eq_C_mul]
        exact hpx
      exact Ideal.Quotient.eq_zero_iff_mem.mp h1
    -- Induction on `p.natDegree`
    suffices ∀ (n : ℕ) (p : Polynomial ℂ), p ≠ 0 → p.natDegree ≤ n →
        C p * H ∈ Ideal.span {totalEquation f g w} → H ∈ Ideal.span {totalEquation f g w} by
      exact this p.natDegree p hp0 le_rfl hmem
    intro n
    induction n with
    | zero =>
      intro p hp_ne hdeg hmem
      set c := p.coeff 0
      have hconst : p = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)
      have hc0 : c ≠ 0 := by intro h0; rw [h0, map_zero] at hconst; exact hp_ne hconst
      rw [Ideal.mem_span_singleton] at hmem ⊢
      rcases hmem with ⟨Q, hQ⟩
      refine ⟨C (Polynomial.C c⁻¹) * Q, ?_⟩
      have h1 : C (Polynomial.C c⁻¹) * (C p * H) = H := by
        rw [← mul_assoc, ← map_mul, hconst, ← map_mul, inv_mul_cancel₀ hc0, map_one, map_one, one_mul]
      rw [← h1, hQ]
      ring
    | succ n ih =>
      intro p hp_ne hdeg hmem
      by_cases hdeg0 : p.natDegree = 0
      · exact ih p hp_ne (by omega) hmem
      · rcases IsAlgClosed.exists_root p (by
          rw [Polynomial.degree_eq_natDegree hp_ne]; exact_mod_cast hdeg0) with ⟨t₀, ht₀⟩
        rcases Polynomial.dvd_iff_isRoot.mpr ht₀ with ⟨q, hq⟩
        have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hp_ne hq
        have hq_deg : q.natDegree ≤ n := by
          have h1 : p.natDegree = (Polynomial.X - Polynomial.C t₀).natDegree + q.natDegree := by
            rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero t₀) hq_ne]
          rw [Polynomial.natDegree_X_sub_C] at h1
          omega
        rw [Ideal.mem_span_singleton] at hmem
        rcases hmem with ⟨Q, hQ⟩
        -- Evaluate `hQ` at `t = t₀`!
        have heval_tot : MvPolynomial.map (Polynomial.evalRingHom t₀) (totalEquation f g w) = fiber f g w t₀ := by
          have hid : (Polynomial.evalRingHom t₀).comp Polynomial.C = RingHom.id ℂ := by ext c; simp
          dsimp [totalEquation, fiber]
          simp [MvPolynomial.map_map, hid, MvPolynomial.map_id]
        have heval_Q : MvPolynomial.map (Polynomial.evalRingHom t₀) Q = 0 := by
          have h1 := congrArg (MvPolynomial.map (Polynomial.evalRingHom t₀)) hQ
          rw [Polynomial.IsRoot.def] at ht₀
          simp only [map_mul, map_C, Polynomial.coe_evalRingHom, ht₀, map_zero, zero_mul, heval_tot] at h1
          exact (mul_eq_zero.mp h1.symm).resolve_left (hfib_ne t₀)
        -- Since `map (evalRingHom t₀) Q = 0`, every coefficient of `Q` is divisible by `X - C t₀`!
        have hdvd_Q : C (Polynomial.X - Polynomial.C t₀) ∣ Q := by
          have hcoeff : ∀ m, (Polynomial.X - Polynomial.C t₀) ∣ coeff m Q := fun m => by
            rw [Polynomial.dvd_iff_isRoot]
            have := congrArg (coeff m) heval_Q
            simpa [coeff_map] using this
          choose Q' hQ' using hcoeff
          refine ⟨∑ m ∈ Q.support, monomial m (Q' m), ?_⟩
          apply MvPolynomial.ext
          intro m
          rw [coeff_C_mul, coeff_sum]
          simp only [coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
          split_ifs with hm
          · exact hQ' m
          · push Not at hm
            rw [hm, mul_zero]
        rcases hdvd_Q with ⟨Q', hQ'⟩
        have hqH : C q * H ∈ Ideal.span {totalEquation f g w} := by
          rw [Ideal.mem_span_singleton]
          refine ⟨Q', ?_⟩
          have hne : C (Polynomial.X - Polynomial.C t₀) ≠ (0 : MvPolynomial (Fin 5) (Polynomial ℂ)) := by
            intro h0
            have := congrArg (coeff 0) h0
            simp [Polynomial.X_sub_C_ne_zero t₀] at this
          apply mul_left_cancel₀ hne
          calc C (Polynomial.X - Polynomial.C t₀) * (C q * H)
              = C p * H := by rw [hq, map_mul, mul_assoc]
            _ = totalEquation f g w * (C (Polynomial.X - Polynomial.C t₀) * Q') := by rw [hQ, hQ']
            _ = C (Polynomial.X - Polynomial.C t₀) * (totalEquation f g w * Q') := by ring
        exact ih q hq_ne hq_deg hqH

/-! ### Step 4: Finiteness of singular fibers via compactness + Chevalley + Nullstellensatz -/

private lemma singular_set_bounded (f g w : Equation)
    (hf : f.IsHomogeneous 3) (hg : g.IsHomogeneous 2) (hw : w.IsHomogeneous 5)
    (hw_smooth : SmoothEquation w) :
    ∃ R : ℝ, ∀ t : ℂ, ¬ SmoothEquation (fiber f g w t) → ‖t‖ ≤ R := by
  let S : Set (EuclideanSpace ℂ (Fin 5)) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := by
    refine ⟨EuclideanSpace.single 0 1, ?_⟩
    simp [S]
  let φw : EuclideanSpace ℂ (Fin 5) → ℝ := fun x =>
    ∑ i : Fin 5, ‖eval (fun j => x j) (pderiv i w)‖
  let φfg : EuclideanSpace ℂ (Fin 5) → ℝ := fun x =>
    ∑ i : Fin 5, ‖eval (fun j => x j) (pderiv i (f * g))‖
  have hcont_w : Continuous φw :=
    continuous_finsetSum _ fun i _ =>
      ((pderiv i w).continuous_eval.comp (continuous_pi fun j => (EuclideanSpace.proj j).continuous)).norm
  have hcont_fg : Continuous φfg :=
    continuous_finsetSum _ fun i _ =>
      ((pderiv i (f * g)).continuous_eval.comp (continuous_pi fun j => (EuclideanSpace.proj j).continuous)).norm
  rcases hS_comp.exists_isMinOn hS_ne hcont_w.continuousOn with ⟨x_min, hx_min_mem, hx_min⟩
  rcases hS_comp.exists_isMaxOn hS_ne hcont_fg.continuousOn with ⟨x_max, hx_max_mem, hx_max⟩
  have hmin_pos : 0 < φw x_min := by
    have hx_ne : (fun j => x_min j) ≠ 0 := by
      intro h0
      have hnorm : ‖x_min‖ = 1 := by simpa [S] using hx_min_mem
      have hzero : x_min = 0 := by ext j; exact congrFun h0 j
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    -- Since `w` is smooth and homogeneous of degree 5, `eval x_min w = 0` is NOT needed:
    -- Wait: `SmoothEquation w` only guarantees `∃ i, pderiv i w (x) ≠ 0` WHEN `eval x w = 0`!
    -- Even better: by Euler's identity `5 * w(x) = ∑ x_i ∂_i w(x)`, if `∀ i, ∂_i w(x) = 0`, then `w(x) = 0`,
    -- which contradicts `SmoothEquation w`!!
    have hex_i : ∃ i : Fin 5, eval (fun j => x_min j) (pderiv i w) ≠ 0 := by
      by_contra hall
      push Not at hall
      -- Euler's identity for homogeneous degree 5!
      have heuler : (5 : ℂ) * eval (fun j => x_min j) w =
          ∑ i : Fin 5, x_min i * eval (fun j => x_min j) (pderiv i w) := by
        have h := hw.sum_X_mul_pderiv
        have h1 := congrArg (eval (fun j => x_min j)) h
        rw [map_sum, map_nsmul, nsmul_eq_mul] at h1
        norm_cast at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, eval_X]
      have hw0 : eval (fun j => x_min j) w = 0 := by
        have hsum0 : ∑ i : Fin 5, x_min i * eval (fun j => x_min j) (pderiv i w) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hall i, mul_zero]
        rw [hsum0] at heuler
        exact (mul_eq_zero.mp heuler).resolve_left (by norm_num)
      rcases hw_smooth.2 (fun j => x_min j) hx_ne hw0 with ⟨i, hi⟩
      exact hi (hall i)
    rcases hex_i with ⟨i, hi⟩
    have hpos_i : 0 < ‖eval (fun j => x_min j) (pderiv i w)‖ := norm_pos_iff.mpr hi
    exact lt_of_lt_of_le hpos_i
      (Finset.single_le_sum (f := fun j : Fin 5 => ‖eval (fun k => x_min k) (pderiv j w)‖)
        (fun j _ => norm_nonneg _) (Finset.mem_univ i))
  refine ⟨φfg x_max / φw x_min, fun t ht => ?_⟩
  by_contra hgt
  push Not at hgt
  apply ht
  refine ⟨?_, ?_⟩
  · -- `fiber f g w t ≠ 0` (since `‖t‖ > φfg x_max / φw x_min` implies `t ≠ 0` and `φfg < ‖t‖ * φw`)
    intro h0
    have h1 : ∀ i, eval (fun j => x_min j) (pderiv i (fiber f g w t)) = 0 := fun i => by
      rw [h0, map_zero, map_zero]
    have h2 : ‖t‖ * φw x_min ≤ φfg x_min := by
      dsimp [φw, φfg]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := h1 i
      dsimp [fiber] at hi
      simp only [map_add, pderiv_C_mul, map_mul, eval_C] at hi
      have heq : t * eval (fun j => x_min j) (pderiv i w) = -eval (fun j => x_min j) (pderiv i (f * g)) :=
        eq_neg_of_add_eq_zero_right hi
      exact le_of_eq (by
        calc ‖t‖ * ‖eval (fun j => x_min j) (pderiv i w)‖
            = ‖t * eval (fun j => x_min j) (pderiv i w)‖ := (norm_mul _ _).symm
          _ = ‖eval (fun j => x_min j) (pderiv i (f * g))‖ := by rw [heq, norm_neg])
    have h3 : φfg x_min ≤ φfg x_max := hx_max hx_min_mem
    have h4 : φfg x_max < ‖t‖ * φw x_min := (div_lt_iff₀ hmin_pos).mp hgt
    linarith
  · intro x hx _
    let u : EuclideanSpace ℂ (Fin 5) := WithLp.toLp 2 x
    have hu_ne : u ≠ 0 := by intro h0; apply hx; ext j; exact congrFun (congrArg WithLp.ofLp h0) j
    let c : ℂ := ((‖u‖ : ℝ)⁻¹ : ℂ)
    have hc_ne : c ≠ 0 := by
      simp [c, norm_ne_zero_iff.mpr hu_ne]
    let u₁ : EuclideanSpace ℂ (Fin 5) := c • u
    have hu₁_mem : u₁ ∈ S := by
      simp [S, u₁, norm_smul, c, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
    by_contra hall
    push Not at hall
    have hall1 : ∀ i, eval (fun j => u₁ j) (pderiv i (fiber f g w t)) = 0 := by
      intro i
      have hhom : (pderiv i (fiber f g w t)).IsHomogeneous 4 := by
        have hfib_hom : (fiber f g w t).IsHomogeneous 5 :=
          (hf.mul hg).add ((isHomogeneous_C _ _).mul hw)
        simpa using hfib_hom.pderiv
      have h1 : (fun j => u₁ j) = c • x := rfl
      rw [h1, eval_smul_of_isHomogeneous hhom, hall i, mul_zero]
    have h2 : ‖t‖ * φw u₁ ≤ φfg u₁ := by
      dsimp [φw, φfg]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := hall1 i
      dsimp [fiber] at hi
      simp only [map_add, pderiv_C_mul, map_mul, eval_C] at hi
      have heq : t * eval (fun j => u₁ j) (pderiv i w) = -eval (fun j => u₁ j) (pderiv i (f * g)) :=
        eq_neg_of_add_eq_zero_right hi
      exact le_of_eq (by
        calc ‖t‖ * ‖eval (fun j => u₁ j) (pderiv i w)‖
            = ‖t * eval (fun j => u₁ j) (pderiv i w)‖ := (norm_mul _ _).symm
          _ = ‖eval (fun j => u₁ j) (pderiv i (f * g))‖ := by rw [heq, norm_neg])
    have h3 : φw x_min ≤ φw u₁ := hx_min hu₁_mem
    have h4 : φfg u₁ ≤ φfg x_max := hx_max hu₁_mem
    have h5 : φfg x_max < ‖t‖ * φw x_min := (div_lt_iff₀ hmin_pos).mp hgt
    have h6 : ‖t‖ * φw x_min ≤ ‖t‖ * φw u₁ := mul_le_mul_of_nonneg_left h3 (norm_nonneg t)
    linarith

private lemma constructible_primeSpectrum_poly_finite_or_cofinite
    (T : Set (PrimeSpectrum (Polynomial ℂ))) (hT : IsConstructible T) :
    T.Finite ∨ Tᶜ.Finite := by
  -- Every closed set in `PrimeSpectrum (Polynomial ℂ)` is either finite or `univ`!
  -- Because `Polynomial ℂ` is a PID: any nonzero ideal is `(p)` with finitely many prime divisors!
  have hclosed_fin_or_univ : ∀ C : Set (PrimeSpectrum (Polynomial ℂ)), IsClosed C → C.Finite ∨ C = Set.univ := by
    intro C hC
    rw [PrimeSpectrum.isClosed_iff_zeroLocus_ideal] at hC
    rcases hC with ⟨I, rfl⟩
    by_cases hI : I = ⊥
    · right; simp [hI]
    · left
      let p := Submodule.IsPrincipal.generator I
      have hp_ne : p ≠ 0 := by
        intro h0
        apply hI
        rw [← Submodule.IsPrincipal.span_singleton_generator I]
        change Ideal.span {p} = ⊥
        rw [h0, Ideal.span_singleton_eq_bot]
      have hsub : PrimeSpectrum.zeroLocus (I : Set (Polynomial ℂ)) ⊆
          {q : PrimeSpectrum (Polynomial ℂ) | p ∈ q.asIdeal} := by
        intro q hq
        exact hq (Submodule.IsPrincipal.generator_mem I)
      refine Set.Finite.subset ?_ hsub
      -- Every prime ideal containing `p ≠ 0` is `(f)` for an irreducible factor `f` of `p`!
      classical
      have hfac : ((UniqueFactorizationMonoid.normalizedFactors p).toFinset : Set (Polynomial ℂ)).Finite :=
        Finset.finite_toSet _
      refine (hfac.image (fun f : Polynomial ℂ =>
          if hf : Prime f then (⟨Ideal.span {f}, (Ideal.span_singleton_prime hf.ne_zero).mpr hf⟩ : PrimeSpectrum (Polynomial ℂ))
          else ⟨⊥, Ideal.isPrime_bot⟩)).subset fun q hq => ?_
      have hq_ne : q.asIdeal ≠ ⊥ := by
        intro hbot
        have hq' : p ∈ q.asIdeal := hq
        rw [hbot] at hq'
        exact hp_ne hq'
      let g := Submodule.IsPrincipal.generator q.asIdeal
      have hg_span : Ideal.span {g} = q.asIdeal := Submodule.IsPrincipal.span_singleton_generator q.asIdeal
      have hg_prime : Prime g := by
        have hg_ne : g ≠ 0 := by
          intro h0; rw [h0, Ideal.span_singleton_zero] at hg_span; exact hq_ne hg_span.symm
        exact (Ideal.span_singleton_prime hg_ne).mp (hg_span ▸ q.isPrime)
      have hg_dvd : g ∣ p := by
        have : p ∈ Ideal.span {g} := hg_span.symm ▸ hq
        exact Ideal.mem_span_singleton.mp this
      rcases UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hp_ne hg_prime.irreducible hg_dvd with ⟨f, hf_mem, hfg⟩
      have hf_prime : Prime f := UniqueFactorizationMonoid.prime_of_normalized_factor f hf_mem
      refine ⟨f, Multiset.mem_toFinset.mpr hf_mem, ?_⟩
      dsimp only
      rw [dif_pos hf_prime]
      ext1
      dsimp only
      rw [← hg_span]
      exact Ideal.span_singleton_eq_span_singleton.mpr hfg.symm
  let B : BooleanSubalgebra (Set (PrimeSpectrum (Polynomial ℂ))) :=
    { carrier := {S | S.Finite ∨ Sᶜ.Finite}
      supClosed' := fun {a} ha {b} hb => by
        rcases ha with ha | ha
        · rcases hb with hb | hb
          · exact Or.inl (ha.union hb)
          · exact Or.inr (hb.subset (by change (a ∪ b)ᶜ ⊆ bᶜ; rw [Set.compl_union]; exact Set.inter_subset_right))
        · exact Or.inr (ha.subset (by change (a ∪ b)ᶜ ⊆ aᶜ; rw [Set.compl_union]; exact Set.inter_subset_left))
      infClosed' := fun {a} ha {b} hb => by
        rcases ha with ha | ha
        · exact Or.inl (ha.subset Set.inter_subset_left)
        · rcases hb with hb | hb
          · exact Or.inl (hb.subset Set.inter_subset_right)
          · exact Or.inr (by change (a ∩ b)ᶜ.Finite; rw [Set.compl_inter]; exact ha.union hb)
      bot_mem' := Or.inl (by simp)
      compl_mem' := fun {a} ha => by
        rcases ha with ha | ha
        · exact Or.inr (by simpa using ha)
        · exact Or.inl ha }
  have hle : BooleanSubalgebra.closure {U : Set (PrimeSpectrum (Polynomial ℂ)) | IsOpen U ∧ IsRetrocompact U} ≤ B := by
    rw [BooleanSubalgebra.closure_le]
    intro U hU
    rcases hclosed_fin_or_univ Uᶜ hU.1.isClosed_compl with hfin | huniv
    · exact Or.inr hfin
    · left; rw [← compl_compl U, huniv, compl_univ]; exact Set.finite_empty
  exact hle hT

private lemma comap_quotient_isConstructible {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FinitePresentation R A] (I : Ideal A) (hI : I.FG) :
    IsConstructible (Set.range (PrimeSpectrum.comap (algebraMap R (A ⧸ I)))) := by
  haveI : Algebra.FinitePresentation A (A ⧸ I) := Algebra.FinitePresentation.quotient hI
  have hfp : Algebra.FinitePresentation R (A ⧸ I) := Algebra.FinitePresentation.trans R A (A ⧸ I)
  exact PrimeSpectrum.isConstructible_range_comap (RingHom.finitePresentation_algebraMap.mpr hfp)

set_option maxHeartbeats 400000 in
private lemma singular_set_finite (f g w : Equation)
    (hf : f.IsHomogeneous 3) (hg : g.IsHomogeneous 2) (hw : w.IsHomogeneous 5)
    (hw_smooth : SmoothEquation w)
    (hfib_ne : ∀ t : ℂ, fiber f g w t ≠ 0) :
    {t : ℂ | ¬ SmoothEquation (fiber f g w t)}.Finite := by
  rcases singular_set_bounded f g w hf hg hw hw_smooth with ⟨R, hR⟩
  -- Split into 5 affine charts `x j = 1` (`j : Fin 5`).
  have hsub : {t : ℂ | ¬ SmoothEquation (fiber f g w t)} ⊆
      ⋃ j : Fin 5, {t : ℂ | ∃ x : Point, x j = 1 ∧ ∀ i : Fin 5, eval x (pderiv i (fiber f g w t)) = 0} := by
    intro t ht
    rw [Set.mem_iUnion]
    have hnot : ¬ ∀ x : Point, x ≠ 0 → eval x (fiber f g w t) = 0 →
        ∃ i : Fin 5, eval x (pderiv i (fiber f g w t)) ≠ 0 := by
      intro hall; exact ht ⟨hfib_ne t, hall⟩
    push Not at hnot
    rcases hnot with ⟨x, hx_ne, _, hx_der⟩
    rcases Function.ne_iff.mp hx_ne with ⟨j, hj⟩
    refine ⟨j, (x j)⁻¹ • x, ?_, ?_⟩
    · exact inv_mul_cancel₀ hj
    · intro i
      have hhom : (pderiv i (fiber f g w t)).IsHomogeneous 4 := by
        have hfib_hom : (fiber f g w t).IsHomogeneous 5 :=
          (hf.mul hg).add ((isHomogeneous_C _ _).mul hw)
        simpa using hfib_hom.pderiv
      rw [eval_smul_of_isHomogeneous hhom, hx_der i, mul_zero]
  refine (Set.finite_iUnion fun j : Fin 5 => ?_).subset hsub
  -- For fixed `j : Fin 5`, let `I_j` be the ideal in `MvPolynomial (Fin 5) (Polynomial ℂ)`
  -- generated by `X j - 1` and `pderiv i (totalEquation f g w)` (`i : Fin 5`).
  let gens : Finset (MvPolynomial (Fin 5) (Polynomial ℂ)) :=
    insert (X j - 1) (Finset.univ.image fun i : Fin 5 => pderiv i (totalEquation f g w))
  let Ij : Ideal (MvPolynomial (Fin 5) (Polynomial ℂ)) := Ideal.span (gens : Set _)
  have hconst := comap_quotient_isConstructible (R := Polynomial ℂ) Ij ⟨gens, rfl⟩
  -- Map `t : ℂ` to the prime ideal `Ideal.span {X - C t} : PrimeSpectrum (Polynomial ℂ)`.
  let pt : ℂ → PrimeSpectrum (Polynomial ℂ) := fun t =>
    ⟨Ideal.span {Polynomial.X - Polynomial.C t},
      (Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero t)).mpr (Polynomial.prime_X_sub_C t)⟩
  have hpt_inj : Function.Injective pt := by
    intro t₁ t₂ h12
    have hmem : Polynomial.X - Polynomial.C t₁ ∈ Ideal.span {Polynomial.X - Polynomial.C t₂} := by
      have h := congrArg PrimeSpectrum.asIdeal h12
      change Polynomial.X - Polynomial.C t₁ ∈ (pt t₂).asIdeal
      rw [← h]
      exact Ideal.subset_span rfl
    rw [Ideal.mem_span_singleton] at hmem
    have hroot : (Polynomial.X - Polynomial.C t₁).IsRoot t₂ := Polynomial.dvd_iff_isRoot.mp hmem
    simp [Polynomial.IsRoot] at hroot
    exact (sub_eq_zero.mp hroot).symm
  -- Split `hconst` into finite or cofinite right away!
  rcases constructible_primeSpectrum_poly_finite_or_cofinite _ hconst with hfin | hcofin
  · refine (hfin.preimage hpt_inj.injOn).subset ?_
    rintro t ⟨x, hxj, hx_der⟩
    let ev : MvPolynomial (Fin 5) (Polynomial ℂ) →+* ℂ :=
      eval₂Hom (Polynomial.evalRingHom t) x
    have hev_tot : ∀ i : Fin 5, ev (pderiv i (totalEquation f g w)) = 0 := by
      intro i
      have hcomm : ∀ p : MvPolynomial (Fin 5) (Polynomial ℂ),
          ev p = eval x (MvPolynomial.map (Polynomial.evalRingHom t) p) := fun p => by
        dsimp [ev]; rw [eval_map]
      rw [hcomm]
      have hpd : MvPolynomial.map (Polynomial.evalRingHom t) (pderiv i (totalEquation f g w)) =
          pderiv i (fiber f g w t) := by
        rw [← pderiv_map]
        congr 1
        have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by ext c; simp
        dsimp [totalEquation, fiber]
        simp [MvPolynomial.map_map, hid, MvPolynomial.map_id]
      rw [hpd, hx_der i]
    have hIj_ker : Ij ≤ RingHom.ker ev := by
      rw [Ideal.span_le]
      intro p hp
      simp only [Finset.mem_coe, gens, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with rfl | ⟨i, rfl⟩
      · simp [ev, hxj]
      · exact hev_tot i
    let evQ : (MvPolynomial (Fin 5) (Polynomial ℂ) ⧸ Ij) →+* ℂ := Ideal.Quotient.lift Ij ev hIj_ker
    have hker_prime : (RingHom.ker evQ).IsPrime := RingHom.ker_isPrime evQ
    refine ⟨⟨RingHom.ker evQ, hker_prime⟩, ?_⟩
    ext p
    change algebraMap (Polynomial ℂ) (MvPolynomial (Fin 5) (Polynomial ℂ) ⧸ Ij) p ∈ RingHom.ker evQ ↔
      p ∈ Ideal.span {Polynomial.X - Polynomial.C t}
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot]
    have hmk : algebraMap (Polynomial ℂ) (MvPolynomial (Fin 5) (Polynomial ℂ) ⧸ Ij) p =
        Ideal.Quotient.mk Ij (C p) := rfl
    rw [hmk, show evQ (Ideal.Quotient.mk Ij (C p)) = ev (C p) from Ideal.Quotient.lift_mk _ _ _]
    simp [ev, Polynomial.IsRoot]
  · exfalso
    have hinf : (Set.range (fun n : ℕ => pt ((R + (n : ℝ) + 1 : ℝ) : ℂ))).Infinite := by
      refine Set.infinite_range_of_injective fun m n hmn => ?_
      have h1 : ((R + (m : ℝ) + 1 : ℝ) : ℂ) = ((R + (n : ℝ) + 1 : ℝ) : ℂ) := hpt_inj hmn
      have h2 : R + (m : ℝ) + 1 = R + (n : ℝ) + 1 := Complex.ofReal_injective h1
      exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
    refine hinf (hcofin.subset ?_)
    rintro _ ⟨n, rfl⟩ hmem
    set t : ℂ := ((R + (n : ℝ) + 1 : ℝ) : ℂ)
    have ht : R < ‖t‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hpos : R < R + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact lt_of_lt_of_le hpos (le_abs_self _)
    rcases hmem with ⟨q, hq⟩
    let Q := Ideal.comap (Ideal.Quotient.mk Ij) q.asIdeal
    have hQ_prime : Q.IsPrime := Ideal.comap_isPrime _ _
    have hIj_le : Ij ≤ Q := by
      intro p hp
      change Ideal.Quotient.mk Ij p ∈ q.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
      exact q.asIdeal.zero_mem
    have hXt_mem : C (Polynomial.X - Polynomial.C t) ∈ Q := by
      have hmem_pt : Polynomial.X - Polynomial.C t ∈ (pt t).asIdeal := Ideal.subset_span rfl
      dsimp only at hq
      rw [← hq] at hmem_pt
      exact hmem_pt
    -- Map `Q` to `MvPolynomial (Fin 5) ℂ` via `map (Polynomial.evalRingHom t)`!
    let π : MvPolynomial (Fin 5) (Polynomial ℂ) →+* MvPolynomial (Fin 5) ℂ :=
      map (Polynomial.evalRingHom t)
    have hπ_surj : Function.Surjective π := MvPolynomial.map_surjective _ (Polynomial.eval_surjective t)
    have hker_π_le : RingHom.ker π ≤ Q := by
      intro p hp
      have hcoeff : ∀ m, (Polynomial.X - Polynomial.C t) ∣ coeff m p := fun m => by
        rw [Polynomial.dvd_iff_isRoot]
        have := congrArg (coeff m) hp
        simpa [π, coeff_map] using this
      choose p' hp' using hcoeff
      have hdvd : C (Polynomial.X - Polynomial.C t) ∣ p := by
        refine ⟨∑ m ∈ p.support, monomial m (p' m), ?_⟩
        apply MvPolynomial.ext
        intro m
        rw [coeff_C_mul, coeff_sum]
        simp only [coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
        split_ifs with hm
        · exact hp' m
        · push Not at hm
          rw [hm, mul_zero]
      rcases hdvd with ⟨r, rfl⟩
      exact Q.mul_mem_right r hXt_mem
    let J : Ideal (MvPolynomial (Fin 5) ℂ) := Ideal.map π Q
    have hJ_ne_top : J ≠ ⊤ := by
      intro htop
      have h1 : (1 : MvPolynomial (Fin 5) ℂ) ∈ J := htop ▸ Submodule.mem_top
      rw [Ideal.mem_map_iff_of_surjective π hπ_surj] at h1
      rcases h1 with ⟨u, huQ, hu1⟩
      have hsub_ker : u - 1 ∈ RingHom.ker π := by simp [hu1]
      have h1Q : (1 : MvPolynomial (Fin 5) (Polynomial ℂ)) ∈ Q := by
        have := Q.sub_mem huQ (hker_π_le hsub_ker)
        simpa using this
      exact hQ_prime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1Q isUnit_one)
    -- By Hilbert's Nullstellensatz, `zeroLocus J` is nonempty!
    have hzero_ne : (MvPolynomial.zeroLocus ℂ J).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hrad : J.radical = ⊤ := by
        rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := ℂ) (K := ℂ) (I := J), hempty]
        ext p; simp [MvPolynomial.vanishingIdeal]
      have h1 : (1 : MvPolynomial (Fin 5) ℂ) ∈ J.radical := hrad ▸ Submodule.mem_top
      rcases h1 with ⟨n, hn⟩
      rw [one_pow] at hn
      exact hJ_ne_top (Ideal.eq_top_of_isUnit_mem J hn isUnit_one)
    rcases hzero_ne with ⟨x, hx⟩
    have hxj : x j = 1 := by
      have hmem : X j - 1 ∈ J := by
        have : X j - 1 ∈ Ij := Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        have h1 := Ideal.mem_map_of_mem π (hIj_le this)
        simpa [π] using h1
      have h0 := hx (X j - 1) hmem
      simp only [map_sub, aeval_X, map_one] at h0
      exact sub_eq_zero.mp h0
    have hx_der : ∀ i : Fin 5, eval x (pderiv i (fiber f g w t)) = 0 := by
      intro i
      have hmem : pderiv i (fiber f g w t) ∈ J := by
        have h1 : pderiv i (totalEquation f g w) ∈ Ij :=
          Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        have h2 := Ideal.mem_map_of_mem π (hIj_le h1)
        have hpd : π (pderiv i (totalEquation f g w)) = pderiv i (fiber f g w t) := by
          dsimp [π]; rw [← pderiv_map]; congr 1
          have hid : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by ext c; simp
          dsimp [totalEquation, fiber]; simp [MvPolynomial.map_map, hid, MvPolynomial.map_id]
        rwa [hpd] at h2
      exact hx _ hmem
    -- By Euler's identity, `eval x (fiber f g w t) = 0`, contradicting `SmoothEquation (fiber f g w t)`!
    have hsm : SmoothEquation (fiber f g w t) := by
      by_contra hnsm; linarith [hR t hnsm]
    have hx_ne : x ≠ 0 := by intro h0; rw [h0] at hxj; exact zero_ne_one hxj
    have hfib_hom : (fiber f g w t).IsHomogeneous 5 :=
      (hf.mul hg).add ((isHomogeneous_C _ _).mul hw)
    have hfib0 : eval x (fiber f g w t) = 0 := by
      have heuler : (5 : ℂ) * eval x (fiber f g w t) =
          ∑ i : Fin 5, x i * eval x (pderiv i (fiber f g w t)) := by
        have h1 := congrArg (eval x) hfib_hom.sum_X_mul_pderiv
        rw [map_sum, map_nsmul, nsmul_eq_mul] at h1
        norm_cast at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, eval_X]
      have hsum0 : ∑ i : Fin 5, x i * eval x (pderiv i (fiber f g w t)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hx_der i, mul_zero]
      rw [hsum0] at heuler
      exact (mul_eq_zero.mp heuler).resolve_left (by norm_num)
    rcases hsm.2 x hx_ne hfib0 with ⟨i, hi⟩
    exact hi (hx_der i)

/-! ### Step 5: Assemble the main theorem -/

private lemma main_proof : type_of% @OMA.S_mo_262240.main := by
  intro f g hf hg hfs hgs _htrans
  rcases exists_common_zero f g hf hg with ⟨x₀, hx₀_ne, hx₀_f, hx₀_g⟩
  rcases exists_smooth_quintic_vanishing x₀ hx₀_ne with ⟨w, hw_hom, hw_smooth, hx₀_w⟩
  have hfib_hom : ∀ t : ℂ, (fiber f g w t).IsHomogeneous 5 := fun t =>
    (hf.mul hg).add ((isHomogeneous_C _ _).mul hw_hom)
  have hfib_ne : ∀ t : ℂ, fiber f g w t ≠ 0 := by
    intro t ht0
    by_cases ht : t = 0
    · rw [ht] at ht0
      simp only [fiber, map_zero, zero_mul, add_zero] at ht0
      exact (mul_ne_zero hfs.1 hgs.1) ht0
    · -- `f * g + C t * w = 0`, so `∂_i w = -t⁻¹ * ∂_i (f * g)` vanishes at `x₀`, contradicting `hw_smooth`!
      rcases hw_smooth.2 x₀ hx₀_ne hx₀_w with ⟨i, hi⟩
      have h1 := congrArg (fun p => eval x₀ (pderiv i p)) ht0
      dsimp [fiber] at h1
      simp [Derivation.leibniz, hx₀_f, hx₀_g] at h1
      exact hi (h1.resolve_left ht)
  have hcentral_iff : ∀ x : Point, x ≠ 0 →
      (CentralSingular f g w x ↔ eval x f = 0 ∧ eval x g = 0 ∧ eval x w = 0) := by
    intro x hx
    constructor
    · rintro ⟨hfg0, hder0, hw0⟩
      simp only [fiber, map_zero, zero_mul, add_zero, map_mul] at hfg0
      rcases mul_eq_zero.mp hfg0 with hf0 | hg0
      · refine ⟨hf0, ?_, hw0⟩
        by_contra hgn0
        rcases hfs.2 x hx hf0 with ⟨i, hi⟩
        have h1 := hder0 i
        simp [fiber, Derivation.leibniz, hf0] at h1
        exact hi (h1.resolve_left hgn0)
      · refine ⟨?_, hg0, hw0⟩
        by_contra hfn0
        rcases hgs.2 x hx hg0 with ⟨i, hi⟩
        have h1 := hder0 i
        simp [fiber, Derivation.leibniz, hg0] at h1
        exact hi (h1.resolve_left hfn0)
    · rintro ⟨hf0, hg0, hw0⟩
      refine ⟨?_, ?_, hw0⟩
      · simp [fiber, hf0]
      · intro i
        simp [fiber, Derivation.leibniz, hf0, hg0]
  refine ⟨w, hw_hom, hw_smooth, flat_quotient_totalEquation f g w hfib_ne,
    fun t => ⟨hfib_hom t, hfib_ne t⟩, ?_, singular_set_finite f g w hf hg hw_hom hw_smooth hfib_ne,
    hcentral_iff, ⟨x₀, hx₀_ne, (hcentral_iff x₀ hx₀_ne).mpr ⟨hx₀_f, hx₀_g, hx₀_w⟩⟩⟩
  intro x _
  simp [fiber, mul_eq_zero]

end OMA.P_mo_262240

theorem OMA.solution : type_of% @OMA.S_mo_262240.main :=
  OMA.P_mo_262240.main_proof
