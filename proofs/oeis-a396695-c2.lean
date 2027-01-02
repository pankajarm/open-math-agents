import OMAStatements.S_oeis_a396695_c2

/-
Proof of OMA.S_oeis_a396695_c2.main.
Conjunct (i) and the lemmas up to `parent_main`: the merged proof of oeis-a396695 by @StartupBros
(PR #165134), copied word for word inside the namespace `A396695c2Proof`, its final theorem
renamed `parent_main`.
Conjuncts (ii)-(v): the operator D + v v^T on l^2, its resolvent, and the root of the secular
equation. The route (rank-one resolvent, uniqueness of the root from the limit) is the one of
NOELOO6/lean-conjecture-proofs (Conjectures/PrimeLCM*.lean).
-/

open OMA.S_oeis_a396695_c2

namespace A396695c2Proof

open Matrix in
private lemma spec_eig {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (μ : ℝ)
    (h : μ ∈ spectrum ℝ A) : ∃ v : n → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [← Matrix.spectrum_toEuclideanLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at h
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  refine ⟨x.ofLp, ?_, ?_⟩
  · intro h0
    apply hx.2
    rw [← WithLp.toLp_ofLp 2 x, h0]
    rfl
  · have := hx.apply_eq_smul
    have h2 := congrArg WithLp.ofLp this
    simpa [Matrix.toEuclideanLin_apply] using h2

open Matrix in
private lemma dot_pos {n : Type} [Fintype n] (v : n → ℝ) (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have h1 : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  rcases h1.lt_or_eq with h | h
  · exact h
  · exfalso; exact hv ((dotProduct_self_eq_zero (v := v)).1 h.symm)

open Matrix in
private lemma spec_le {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (B : ℝ)
    (hB : ∀ v : n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ B * (v ⬝ᵥ v)) : ∀ μ ∈ spectrum ℝ A, μ ≤ B := by
  intro μ hμ
  obtain ⟨v, hv0, hv⟩ := spec_eig A μ hμ
  have hpos := dot_pos v hv0
  have := hB v
  rw [hv, dotProduct_smul, smul_eq_mul] at this
  exact le_of_mul_le_mul_right this hpos

open Matrix in
private lemma rayleigh_le {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.IsHermitian) (B : ℝ)
    (hB : ∀ v : n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ B * (v ⬝ᵥ v)) (u : n → ℝ) (hu : u ≠ 0) :
    u ⬝ᵥ (A *ᵥ u) ≤ sSup (spectrum ℝ A) * (u ⬝ᵥ u) := by
  have hne : Nonempty n := by
    by_contra h
    apply hu
    funext i
    exact (h ⟨i⟩).elim
  have hupos := dot_pos u hu
  have hT : (toEuclideanLin A).IsSymmetric := Matrix.isHermitian_iff_isSymmetric.1 hA
  have hev := hT.hasEigenvalue_iSup_of_finiteDimensional
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toEuclideanLin] at hev
  have key : ∀ x : EuclideanSpace ℝ n,
      RCLike.re (inner ℝ (toEuclideanLin A x) x) / ‖x‖ ^ 2 =
        (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) / (x.ofLp ⬝ᵥ x.ofLp) := by
    intro x
    have hn : ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
      have h := real_inner_self_eq_norm_sq x
      rw [← h, EuclideanSpace.inner_eq_star_dotProduct]
      simp
    rw [hn]
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin_apply, dotProduct_comm]
  have hofLp : ∀ x : EuclideanSpace ℝ n, x ≠ 0 → x.ofLp ≠ 0 := by
    intro x hx h0
    apply hx
    rw [← WithLp.toLp_ofLp 2 x, h0]
    rfl
  have hbdd : BddAbove (Set.range fun x : {x : EuclideanSpace ℝ n // x ≠ 0} =>
      RCLike.re (inner ℝ (toEuclideanLin A x) (x : EuclideanSpace ℝ n)) /
        ‖(x : EuclideanSpace ℝ n)‖ ^ 2) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, rfl⟩
    simp only
    rw [key, div_le_iff₀ (dot_pos _ (hofLp _ x.2))]
    exact hB _
  have hu' : (WithLp.toLp 2 u : EuclideanSpace ℝ n) ≠ 0 := by
    intro h0
    apply hu
    have := congrArg WithLp.ofLp h0
    simpa using this
  have h1 := le_ciSup hbdd ⟨WithLp.toLp 2 u, hu'⟩
  simp only at h1
  rw [key] at h1
  simp only [WithLp.ofLp_toLp] at h1
  have hsb : BddAbove (spectrum ℝ A) := ⟨B, spec_le A B hB⟩
  have h2 := le_csSup hsb hev
  rw [← div_le_iff₀ hupos]
  refine h1.trans ?_
  simpa using h2

private noncomputable def P (k : ℕ) : ℝ := (p k : ℝ)

private lemma P_ge (k : ℕ) : (2 : ℝ) ≤ P k := by
  have := (Nat.prime_nth_prime k).two_le
  unfold P p
  exact_mod_cast this

private lemma P_pos (k : ℕ) : (0 : ℝ) < P k := lt_of_lt_of_le (by norm_num) (P_ge k)

private lemma lcm_eq (k l : ℕ) : (1 : ℝ) / ((Nat.lcm (p k) (p l) : ℕ) : ℝ) =
    (1 / P k) * (1 / P l) + if k = l then (P k - 1) / P k ^ 2 else 0 := by
  have hk := (P_pos k).ne'
  by_cases h : k = l
  · subst h
    simp only [Nat.lcm_self, if_true]
    change (1 : ℝ) / P k = _
    field_simp
    ring
  · have hne : p k ≠ p l := fun e => h (Nat.nth_injective Nat.infinite_setOf_prime e)
    have hcop : Nat.Coprime (p k) (p l) :=
      (Nat.coprime_primes (Nat.prime_nth_prime k) (Nat.prime_nth_prime l)).2 hne
    rw [hcop.lcm_eq_mul]
    simp only [h, if_false, add_zero, Nat.cast_mul]
    unfold P
    field_simp

private lemma qL_eq (M : ℕ) (w : Fin M → ℝ) :
    ∑ i : Fin M, ∑ j : Fin M, w i * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) * w j
      = (∑ i : Fin M, (1 / P i) * w i) ^ 2 + ∑ i : Fin M, (P i - 1) / P i ^ 2 * w i ^ 2 := by
  have hv : ∀ i j : Fin M, ((i : ℕ) = (j : ℕ)) ↔ i = j := fun i j => Fin.val_inj
  simp_rw [lcm_eq, hv]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [sq, Finset.sum_mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  · apply Finset.sum_congr rfl; intro i _; ring

private lemma den_pos (x : ℝ) (hx : 1 / 4 < x) (k : ℕ) : 0 < x * P k ^ 2 - P k + 1 := by
  have h2 := P_ge k
  nlinarith [mul_pos (show (0:ℝ) < x - 1 / 4 by linarith) (show (0:ℝ) < P k ^ 2 by positivity),
    sq_nonneg (P k - 2)]

private lemma e_eq (x : ℝ) (k : ℕ) : x - (P k - 1) / P k ^ 2 = (x * P k ^ 2 - P k + 1) / P k ^ 2 := by
  have := (P_pos k).ne'
  field_simp
  ring

private lemma qL_le (x : ℝ) (hx : 1 / 4 < x)
    (hsum : HasSum (fun i : ℕ => 1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1)) 1)
    (M : ℕ) (w : Fin M → ℝ) :
    ∑ i : Fin M, ∑ j : Fin M, w i * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) * w j
      ≤ x * ∑ i : Fin M, w i ^ 2 := by
  rw [qL_eq]
  set e : ℕ → ℝ := fun k => x - (P k - 1) / P k ^ 2 with he
  have epos : ∀ k, 0 < e k := by
    intro k; simp only [he]; rw [e_eq]; exact div_pos (den_pos x hx k) (by have := P_pos k; positivity)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin M => (1 / P i) / Real.sqrt (e i)) (fun i : Fin M => Real.sqrt (e i) * w i)
  have h1 : ∀ i : Fin M, (1 / P i) / Real.sqrt (e i) * (Real.sqrt (e i) * w i) = (1 / P i) * w i := by
    intro i
    have : Real.sqrt (e i) ≠ 0 := (Real.sqrt_pos.2 (epos i)).ne'
    field_simp
  have h2 : ∀ i : Fin M, ((1 / P i) / Real.sqrt (e i)) ^ 2 = 1 / (x * P i ^ 2 - P i + 1) := by
    intro i
    rw [div_pow, Real.sq_sqrt (epos i).le]
    simp only [he]
    rw [e_eq]
    have := (P_pos i).ne'
    have := (den_pos x hx i).ne'
    field_simp
  have h3 : ∀ i : Fin M, (Real.sqrt (e i) * w i) ^ 2 = e i * w i ^ 2 := by
    intro i; rw [mul_pow, Real.sq_sqrt (epos i).le]
  simp only [h1, h2, h3] at hcs
  have hS : ∑ i : Fin M, 1 / (x * P i ^ 2 - P i + 1) ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 1 / (x * P k ^ 2 - P k + 1)) M]
    exact sum_le_hasSum (Finset.range M) (fun k _ => (one_div_pos.2 (den_pos x hx k)).le) hsum
  have hE : 0 ≤ ∑ i : Fin M, e i * w i ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (epos i).le (sq_nonneg _))
  have h4 : (∑ i : Fin M, 1 / P i * w i) ^ 2 ≤ ∑ i : Fin M, e i * w i ^ 2 :=
    hcs.trans (by nlinarith)
  have h5 : ∑ i : Fin M, e i * w i ^ 2 + ∑ i : Fin M, (P i - 1) / P i ^ 2 * w i ^ 2
      = x * ∑ i : Fin M, w i ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; simp only [he]; ring
  linarith

private lemma W_nonneg (N : ℕ) (i j : Fin (Nat.primeCounting N)) : 0 ≤ W N i j := by
  simp only [W, Matrix.of_apply]; exact Nat.cast_nonneg _

private lemma W_le (N : ℕ) (i j : Fin (Nat.primeCounting N)) :
    W N i j ≤ N * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) := by
  simp only [W, Matrix.of_apply]
  rw [mul_one_div]
  exact Nat.cast_div_le

private lemma W_ge (N : ℕ) (i j : Fin (Nat.primeCounting N)) :
    N * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) - 1 ≤ W N i j := by
  simp only [W, Matrix.of_apply]
  rw [mul_one_div, ← Nat.floor_div_eq_div (K := ℝ)]
  exact (Nat.sub_one_lt_floor _).le

private lemma W_herm (N : ℕ) : (W N).IsHermitian := by
  ext i j
  simp [W, Nat.lcm_comm]

open Matrix in
private lemma quad_eq {n : Type} [Fintype n] (A : Matrix n n ℝ) (v : n → ℝ) :
    v ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, v i * A i j * v j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

open Matrix in
private lemma qW_le (x : ℝ) (hx : 1 / 4 < x)
    (hsum : HasSum (fun i : ℕ => 1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1)) 1) (N : ℕ)
    (v : Fin (Nat.primeCounting N) → ℝ) : v ⬝ᵥ (W N *ᵥ v) ≤ (N * x) * (v ⬝ᵥ v) := by
  rw [quad_eq]
  have h1 : ∀ i j, v i * W N i j * v j ≤
      |v i| * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) * |v j| * N := by
    intro i j
    have hw := W_nonneg N i j
    have hl := W_le N i j
    calc v i * W N i j * v j ≤ |v i * W N i j * v j| := le_abs_self _
      _ = |v i| * W N i j * |v j| := by rw [abs_mul, abs_mul, abs_of_nonneg hw]
      _ ≤ |v i| * (N * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ))) * |v j| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)
      _ = _ := by ring
  have h2 := qL_le x hx hsum (Nat.primeCounting N) (fun i => |v i|)
  have h3 : ∑ i, ∑ j, v i * W N i j * v j ≤
      (∑ i : Fin (Nat.primeCounting N), ∑ j : Fin (Nat.primeCounting N),
        |v i| * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) * |v j|) * N := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro j _
    exact h1 i j
  have h4 : ∑ i : Fin (Nat.primeCounting N), |v i| ^ 2 = v ⬝ᵥ v := by
    simp only [dotProduct, sq_abs]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [h4] at h2
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [mul_le_mul_of_nonneg_right h2 hN]

private noncomputable def aa (x : ℝ) (k : ℕ) : ℝ := 1 / (x * P k ^ 2 - P k + 1)

private noncomputable def tt (x : ℝ) (k : ℕ) : ℝ := P k * aa x k

private lemma aa_pos (x : ℝ) (hx : 1 / 4 < x) (k : ℕ) : 0 < aa x k :=
  one_div_pos.2 (den_pos x hx k)

private lemma tt_pos (x : ℝ) (hx : 1 / 4 < x) (k : ℕ) : 0 < tt x k :=
  mul_pos (P_pos k) (aa_pos x hx k)

private lemma sum_ind (M K : ℕ) (hK : K ≤ M) (f : ℕ → ℝ) :
    ∑ i : Fin M, (if (i : ℕ) < K then f i else 0) = ∑ k ∈ Finset.range K, f k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < K then f k else 0) M, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

open Matrix in
private lemma test_lower (x : ℝ) (hx : 1 / 4 < x)
    (hsum : HasSum (fun i : ℕ => 1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1)) 1)
    (N K : ℕ) (hK : K ≤ Nat.primeCounting N) (hK1 : 1 ≤ K) :
    N * ((∑ k ∈ Finset.range K, aa x k) ^ 2 + x * (∑ k ∈ Finset.range K, tt x k ^ 2)
      - ∑ k ∈ Finset.range K, aa x k) - (∑ k ∈ Finset.range K, tt x k) ^ 2
      ≤ lamMax N * (∑ k ∈ Finset.range K, tt x k ^ 2) := by
  set M := Nat.primeCounting N with hM
  set u : Fin M → ℝ := fun i => if (i : ℕ) < K then tt x i else 0 with hu
  have hu0 : u ≠ 0 := by
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp only [hu, Pi.zero_apply] at this
    rw [if_pos (lt_of_lt_of_le Nat.zero_lt_one hK1)] at this
    exact (tt_pos x hx 0).ne' this
  have hunn : ∀ i, 0 ≤ u i := by
    intro i; simp only [hu]; split_ifs
    · exact (tt_pos x hx _).le
    · exact le_refl 0
  have hray := rayleigh_le (W N) (W_herm N) (N * x) (qW_le x hx hsum N) u hu0
  have huu : u ⬝ᵥ u = ∑ k ∈ Finset.range K, tt x k ^ 2 := by
    rw [← sum_ind M K hK]
    simp only [dotProduct]
    apply Finset.sum_congr rfl; intro i _
    simp only [hu]; split_ifs <;> ring
  have hsu : (∑ i, u i) = ∑ k ∈ Finset.range K, tt x k := by
    rw [← sum_ind M K hK]
  have hcu : (∑ i : Fin M, (1 / P i) * u i) = ∑ k ∈ Finset.range K, aa x k := by
    rw [← sum_ind M K hK]
    apply Finset.sum_congr rfl; intro i _
    simp only [hu]; split_ifs
    · simp only [tt]; have := (P_pos i).ne'; field_simp
    · ring
  have hdu : (∑ i : Fin M, (P i - 1) / P i ^ 2 * u i ^ 2) =
      ∑ k ∈ Finset.range K, (x * tt x k ^ 2 - aa x k) := by
    rw [← sum_ind M K hK]
    apply Finset.sum_congr rfl; intro i _
    simp only [hu]; split_ifs
    · simp only [tt, aa]
      have := (P_pos i).ne'
      have := (den_pos x hx i).ne'
      field_simp
      ring
    · ring
  have hlow : ∑ i : Fin M, ∑ j : Fin M, u i * ((N : ℝ) * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) - 1) * u j
      ≤ u ⬝ᵥ (W N *ᵥ u) := by
    rw [quad_eq]
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    apply mul_le_mul_of_nonneg_right _ (hunn j)
    exact mul_le_mul_of_nonneg_left (W_ge N i j) (hunn i)
  have hexp : ∑ i : Fin M, ∑ j : Fin M, u i * ((N : ℝ) * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) - 1) * u j
      = N * (∑ i : Fin M, ∑ j : Fin M, u i * ((1 : ℝ) / ((Nat.lcm (p i) (p j) : ℕ) : ℝ)) * u j)
        - (∑ i, u i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [hexp, qL_eq, hcu, hdu, hsu] at hlow
  rw [huu] at hray
  have hlam : lamMax N = sSup (spectrum ℝ (W N)) := rfl
  rw [hlam]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hlow
  linarith

theorem parent_main : ∀ x : ℝ, 1 / 4 < x →
    HasSum (fun i : ℕ => 1 / (x * (p i : ℝ) ^ 2 - (p i : ℝ) + 1)) 1 →
    Filter.Tendsto (fun N : ℕ => lamMax N / (N : ℝ)) Filter.atTop (nhds x) := by
  intro x hx hsum
  have hupper : ∀ N : ℕ, lamMax N ≤ N * x := by
    intro N
    have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    exact Real.sSup_le (spec_le (W N) (N * x) (qW_le x hx hsum N)) (by nlinarith)
  have hupper' : ∀ N : ℕ, lamMax N / N ≤ x := by
    intro N
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp only [Nat.cast_zero, div_zero]; linarith
    · rw [div_le_iff₀ (by exact_mod_cast h)]; linarith [hupper N]
  rw [tendsto_order]
  refine ⟨fun a ha => ?_,
    fun a ha => Filter.Eventually.of_forall (fun N => lt_of_le_of_lt (hupper' N) ha)⟩
  have hεpos : 0 < x - a := by linarith
  have t0pos := tt_pos x hx 0
  have hS := hsum.tendsto_sum_nat
  have hδ : 0 < (x - a) * tt x 0 ^ 2 / 2 := by positivity
  have hev := (tendsto_order.1 hS).1 (1 - (x - a) * tt x 0 ^ 2 / 2) (by linarith)
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.1 hev
  have hK1 : 1 ≤ max K0 1 := le_max_right _ _
  have hSK : 1 - (x - a) * tt x 0 ^ 2 / 2 < ∑ k ∈ Finset.range (max K0 1), aa x k :=
    hK0 _ (le_max_left _ _)
  have hS1 : ∑ k ∈ Finset.range (max K0 1), aa x k ≤ 1 :=
    sum_le_hasSum (Finset.range (max K0 1)) (fun k _ => (aa_pos x hx k).le) hsum
  have hS0 : 0 ≤ ∑ k ∈ Finset.range (max K0 1), aa x k :=
    Finset.sum_nonneg (fun k _ => (aa_pos x hx k).le)
  have hT : tt x 0 ^ 2 ≤ ∑ k ∈ Finset.range (max K0 1), tt x k ^ 2 :=
    Finset.single_le_sum (f := fun k => tt x k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_range.2 hK1)
  have hTpos : 0 < ∑ k ∈ Finset.range (max K0 1), tt x k ^ 2 :=
    lt_of_lt_of_le (by positivity) hT
  have h1 : ∀ᶠ N : ℕ in Filter.atTop, max K0 1 ≤ Nat.primeCounting N :=
    Nat.tendsto_primeCounting.eventually_ge_atTop _
  have h2 : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ k ∈ Finset.range (max K0 1), tt x k) ^ 2 / (N : ℝ) <
        (x - a) * (∑ k ∈ Finset.range (max K0 1), tt x k ^ 2) / 2 :=
    (tendsto_order.1 (tendsto_const_div_atTop_nhds_zero_nat _)).2 _ (by positivity)
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N := Filter.eventually_ge_atTop 1
  filter_upwards [h1, h2, h3] with N hN1 hN2 hN3
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN3
  have key := test_lower x hx hsum N (max K0 1) hN1 hK1
  rw [div_lt_iff₀ hNpos] at hN2
  rw [lt_div_iff₀ hNpos]
  set S := ∑ k ∈ Finset.range (max K0 1), aa x k with hSdef
  set T := ∑ k ∈ Finset.range (max K0 1), tt x k ^ 2 with hTdef
  set C := (∑ k ∈ Finset.range (max K0 1), tt x k) ^ 2 with hCdef
  set L := lamMax N with hLdef
  have hSS : S * (1 - S) ≤ 1 - S := by nlinarith
  have h1S : 1 - S < (x - a) * T / 2 := by nlinarith
  have e1 := mul_le_mul_of_nonneg_left hSS hNpos.le
  have e2 := mul_lt_mul_of_pos_left h1S hNpos
  have : a * N * T < L * T := by nlinarith
  exact lt_of_mul_lt_mul_right this hTpos.le

/-! ### The operator `D + v vᵀ` on `ell2` -/

open scoped RealInnerProductSpace

noncomputable def vv (i : ℕ) : ℝ := 1 / P i

noncomputable def dd (i : ℕ) : ℝ := (P i - 1) / P i ^ 2

noncomputable def mass (y : ℝ) (i : ℕ) : ℝ := 1 / (y * (p i : ℝ) ^ 2 - (p i : ℝ) + 1)

lemma dd_nonneg (i : ℕ) : 0 ≤ dd i := by
  have := P_ge i
  unfold dd
  apply div_nonneg <;> nlinarith

lemma dd_le (i : ℕ) : dd i ≤ 1 / 4 := by
  have := P_pos i
  unfold dd
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (P i - 2)]

lemma mass_eq (y : ℝ) (i : ℕ) : mass y i = vv i ^ 2 / (y - dd i) := by
  have h := (P_pos i).ne'
  have e : y - dd i = (y * P i ^ 2 - P i + 1) / P i ^ 2 := by
    unfold dd; field_simp; ring
  rw [e, vv, div_pow, one_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 h)]
  rfl

lemma mass_pos {y : ℝ} (hy : 1 / 4 < y) (i : ℕ) : 0 < mass y i :=
  one_div_pos.2 (den_pos y hy i)

lemma vsq_summable : Summable (fun i => vv i ^ 2) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  simpa [vv, P, p, one_div, Function.comp_def] using h

noncomputable def vVec : ell2 := ⟨vv, memℓp_gen (by
  have := vsq_summable
  simpa [Real.norm_eq_abs, sq_abs] using this)⟩

lemma vVec_apply (i : ℕ) : vVec i = vv i := rfl

noncomputable def diagOp (a : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K) (bound : ∀ i, |a i| ≤ K) :
    ell2 →L[ℝ] ell2 :=
  lp.mapCLM 2 (fun i => a i • ContinuousLinearMap.id ℝ ℝ) hK (fun i => by
    refine (norm_smul_le _ _).trans ?_
    calc ‖a i‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ ‖a i‖ * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
      _ ≤ K := by rw [mul_one, Real.norm_eq_abs]; exact bound i)

lemma diagOp_apply (a : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K) (bound : ∀ i, |a i| ≤ K)
    (z : ell2) (i : ℕ) : diagOp a hK bound z i = a i * z i := rfl

noncomputable def Lop : ell2 →L[ℝ] ell2 :=
  diagOp dd (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (fun i => by rw [abs_of_nonneg (dd_nonneg i)]; exact dd_le i) +
    InnerProductSpace.rankOne ℝ vVec vVec

lemma Lop_apply (z : ell2) (i : ℕ) : Lop z i = dd i * z i + ⟪vVec, z⟫ * vv i := rfl

lemma Lop_entries : HasPrimeLcmMatrix Lop := by
  intro i j
  rw [Lop_apply, lp.inner_single_right, lcm_eq, vVec_apply, Real.inner_apply]
  by_cases h : i = j
  · subst h
    simp [lp.single_apply, vv, dd]
    ring
  · simp [lp.single_apply, h, vv]
    ring

lemma single_eq_smul (j : ℕ) (c : ℝ) :
    lp.single 2 j c = c • (lp.single 2 j (1 : ℝ) : ell2) := by
  ext k
  simp [lp.single_apply, Pi.single_apply]

lemma eq_Lop (T : ell2 →L[ℝ] ell2) (hT : HasPrimeLcmMatrix T) : T = Lop := by
  have hcol : ∀ j, T (lp.single 2 j (1 : ℝ)) = Lop (lp.single 2 j (1 : ℝ)) := by
    intro j
    ext i
    rw [hT i j, Lop_entries i j]
  ext1 f
  have hs : HasSum (fun i : ℕ => (lp.single 2 i (f i) : ell2)) f :=
    lp.hasSum_single ENNReal.ofNat_ne_top f
  have h1 := hs.mapL T
  have h2 := hs.mapL Lop
  refine h1.unique ?_
  convert h2 using 1
  funext i
  simp only [Function.comp_def]
  rw [single_eq_smul, map_smul, map_smul, hcol]

/-! ### The resolvent -/

noncomputable def shifted (y : ℝ) : ell2 →L[ℝ] ell2 := algebraMap ℝ (ell2 →L[ℝ] ell2) y - Lop

lemma shifted_apply (y : ℝ) (z : ell2) (i : ℕ) :
    shifted y z i = (y - dd i) * z i - ⟪vVec, z⟫ * vv i := by
  change y * z i - Lop z i = _
  rw [Lop_apply]; ring

noncomputable def invDiag {y c : ℝ} (hc : 0 < c) (gap : ∀ i, c ≤ |y - dd i|) :
    ell2 →L[ℝ] ell2 :=
  diagOp (fun i => 1 / (y - dd i)) (one_div_pos.mpr hc).le fun i => by
    rw [abs_div, abs_one]; exact one_div_le_one_div_of_le hc (gap i)

lemma invDiag_apply {y c : ℝ} (hc : 0 < c) (gap : ∀ i, c ≤ |y - dd i|) (z : ell2) (i : ℕ) :
    invDiag hc gap z i = z i / (y - dd i) := by
  change 1 / (y - dd i) * z i = _; ring

lemma resolvent_inner {y c : ℝ} (hc : 0 < c) (gap : ∀ i, c ≤ |y - dd i|) :
    HasSum (mass y) ⟪vVec, invDiag hc gap vVec⟫ := by
  have e : (fun i => ⟪vVec i, invDiag hc gap vVec i⟫) = mass y := by
    funext i
    rw [invDiag_apply, vVec_apply, Real.inner_apply, mass_eq]
    ring
  rw [← e]
  exact lp.hasSum_inner vVec (invDiag hc gap vVec)

lemma isUnit_iff {y c : ℝ} (hc : 0 < c) (gap : ∀ i, c ≤ |y - dd i|) :
    IsUnit (shifted y) ↔ ⟪vVec, invDiag hc gap vVec⟫ ≠ 1 := by
  set B := invDiag hc gap
  set w := B vVec with hw
  have den (i : ℕ) : y - dd i ≠ 0 := abs_pos.mp (hc.trans_le (gap i))
  have bv (z : ell2) (i : ℕ) : B z i = z i / (y - dd i) := invDiag_apply hc gap z i
  have wv (i : ℕ) : w i = vv i / (y - dd i) := bv vVec i
  have recon (z : ell2) : z = B (shifted y z) + ⟪vVec, z⟫ • w := by
    ext i
    change z i = B (shifted y z) i + ⟪vVec, z⟫ * w i
    rw [bv, wv, shifted_apply]; field_simp [den i]; ring
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  constructor
  · intro hb he
    have kill : shifted y w = 0 := by
      ext i
      rw [shifted_apply, he, wv]
      change _ = (0 : ℝ)
      field_simp [den i]; ring
    have w0 : w = 0 := hb.1 (kill.trans (map_zero _).symm)
    rw [w0, inner_zero_right] at he
    exact zero_ne_one he
  · intro hn
    have h1 : 1 - ⟪vVec, w⟫ ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
    constructor
    · apply (injective_iff_map_eq_zero _).2
      intro z hz
      have eqn := recon z
      rw [hz, map_zero, zero_add] at eqn
      have inn := congrArg (fun a : ell2 => ⟪vVec, a⟫) eqn
      simp only [real_inner_smul_right] at inn
      have t : ⟪vVec, z⟫ = 0 := by
        have : ⟪vVec, z⟫ * (1 - ⟪vVec, w⟫) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right h1
      rw [eqn, t, zero_smul]
    · intro b
      set a := ⟪vVec, B b⟫ / (1 - ⟪vVec, w⟫) with ha
      have coef : ⟪vVec, B b + a • w⟫ = a := by
        rw [inner_add_right, real_inner_smul_right, ha]; field_simp; ring
      refine ⟨B b + a • w, ?_⟩
      ext i
      rw [shifted_apply, coef]
      change (y - dd i) * (B b i + a * w i) - a * vv i = b i
      rw [bv, wv]; field_simp [den i]; ring

lemma spectrum_above {y : ℝ} (hy : 1 / 4 < y) :
    y ∈ spectrum ℝ Lop ↔ HasSum (mass y) 1 := by
  have hc : 0 < y - 1 / 4 := sub_pos.mpr hy
  have gap (i : ℕ) : y - 1 / 4 ≤ |y - dd i| := by
    rw [abs_of_nonneg (by linarith [dd_le i])]; linarith [dd_le i]
  have hi := resolvent_inner hc gap
  have crit := isUnit_iff hc gap
  have inv : y ∉ spectrum ℝ Lop ↔ IsUnit (shifted y) := spectrum.notMem_iff
  constructor
  · intro hm
    have eqn : ⟪vVec, invDiag hc gap vVec⟫ = 1 := by
      by_contra ne; exact (inv.mpr (crit.mpr ne)) hm
    rw [eqn] at hi; exact hi
  · intro hs
    by_contra h
    exact (crit.mp (inv.mp h)) (hi.unique hs)

lemma spectrum_nonneg {y : ℝ} (hm : y ∈ spectrum ℝ Lop) : 0 ≤ y := by
  by_contra! hy
  have hc : 0 < -y := by linarith
  have gap (i : ℕ) : -y ≤ |y - dd i| := by
    rw [abs_of_nonpos (by linarith [dd_nonneg i])]; linarith [dd_nonneg i]
  have hi := resolvent_inner hc gap
  have small : ⟪vVec, invDiag hc gap vVec⟫ ≤ 0 := by
    rw [← hi.tsum_eq]
    apply tsum_nonpos
    intro i
    rw [mass_eq]
    exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [dd_nonneg i])
  exact (spectrum.notMem_iff.mpr ((isUnit_iff hc gap).mpr (by linarith))) hm

/-! ### The root of the secular equation -/

lemma mass_bound {a y : ℝ} (ha : 1 / 4 < a) (hy : a ≤ y) (i : ℕ) :
    mass y i ≤ vv i ^ 2 / (a - 1 / 4) := by
  rw [mass_eq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith [dd_le i])

lemma mass_summable {y : ℝ} (hy : 1 / 4 < y) : Summable (mass y) :=
  Summable.of_nonneg_of_le (fun i => (mass_pos hy i).le) (mass_bound hy le_rfl)
    (vsq_summable.div_const _)

lemma root_unique {x y : ℝ} (hx : 1 / 4 < x) (hy : 1 / 4 < y) (sx : HasSum (mass x) 1)
    (sy : HasSum (mass y) 1) : x = y :=
  tendsto_nhds_unique (parent_main x hx sx) (parent_main y hy sy)

lemma exists_root : ∃ x : ℝ, 1 / 4 < x ∧ HasSum (mass x) 1 := by
  set S := ∑' i, vv i ^ 2 with hS
  have sn : 0 ≤ S := tsum_nonneg (fun _ => sq_nonneg _)
  set B := S + 1 with hB
  have hb : 1 / 2 ≤ B := by linarith
  set F : ℝ → ℝ := fun x => ∑' i, mass x i with hF
  have cont : ContinuousOn F (Set.Icc (1 / 2) B) := by
    apply continuousOn_tsum (u := fun i => vv i ^ 2 / (1 / 2 - 1 / 4))
    · intro i
      have e : (fun x => mass x i) = fun x => vv i ^ 2 / (x - dd i) := funext fun x => mass_eq x i
      rw [e]
      apply continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      intro x hx
      change x - dd i ≠ 0
      have := hx.1
      linarith [dd_le i]
    · exact vsq_summable.div_const _
    · intro i x hx
      rw [Real.norm_eq_abs, abs_of_pos (mass_pos (by linarith [hx.1] : (1 : ℝ) / 4 < x) _)]
      exact mass_bound (by norm_num) hx.1 _
  have hlo : 1 ≤ F (1 / 2) := by
    have h := (mass_summable (by norm_num : (1 : ℝ) / 4 < 1 / 2)).sum_le_tsum ({0} : Finset ℕ)
      (fun i _ => (mass_pos (by norm_num) i).le)
    have h0 : mass (1 / 2) 0 = 1 := by
      simp only [mass, p, Nat.nth_prime_zero_eq_two]; norm_num
    simpa only [Finset.sum_singleton, h0, hF] using h
  have hB' : (1 : ℝ) / 4 < B := by linarith
  have hhi : F B ≤ 1 := by
    have h := (mass_summable hB').tsum_le_tsum (mass_bound hB' le_rfl) (vsq_summable.div_const _)
    rw [tsum_div_const] at h
    refine h.trans ?_
    rw [div_le_one (by linarith)]
    linarith
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hb cont
    (show (1 : ℝ) ∈ Set.Icc (F B) (F (1 / 2)) from ⟨hhi, hlo⟩)
  have good : 1 / 4 < x := by linarith [hx.1]
  refine ⟨x, good, ?_⟩
  have := (mass_summable good).hasSum
  rw [show ∑' i, mass x i = 1 from he] at this
  exact this

lemma spectral_radius {x : ℝ} (hx : 1 / 4 < x) (hs : HasSum (mass x) 1) :
    spectralRadius ℝ Lop = ENNReal.ofReal x := by
  have hm := (spectrum_above hx).mpr hs
  apply le_antisymm
  · apply iSup₂_le
    intro y hy
    have y0 := spectrum_nonneg hy
    have hyx : y ≤ x := by
      by_contra! h
      exact h.ne (root_unique hx (hx.trans h) hs ((spectrum_above (hx.trans h)).mp hy))
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_of_nonneg y0]
    exact ENNReal.ofReal_le_ofReal hyx
  · have x0 : 0 ≤ x := by linarith
    have := le_iSup₂ (f := fun k (_ : k ∈ spectrum ℝ Lop) => (‖k‖₊ : ENNReal)) x hm
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_of_nonneg x0] at this
    exact this

end A396695c2Proof

open A396695c2Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a396695_c2.main := by
  refine ⟨parent_main, ⟨Lop, Lop_entries⟩, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨x, hx, hs⟩ := exists_root
    rw [eq_Lop T hT, spectral_radius hx hs, ENNReal.toReal_ofReal (by linarith)]
    exact parent_main x hx hs
  · obtain ⟨x, hx, hs⟩ := exists_root
    exact ⟨x, ⟨hx, hs⟩, fun y hy => root_unique hy.1 hx hy.2 hs⟩
  · intro x hx hs T hT
    rw [eq_Lop T hT]
    exact spectral_radius hx hs
