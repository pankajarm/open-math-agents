import OMAStatements.S_mo_155363

namespace OMA.S_mo_155363.Sol7

open Matrix

theorem part1 {G X : Type*} [Group G] [TopologicalSpace G] [T2Space G] [ContinuousMul G]
    [MulAction G X] (g : G) (hne : (fixSet (X := X) g).Nonempty)
    (hfin : (fixSet (X := X) g).Finite)
    (hst : ∀ x : X, IsCompact (MulAction.stabilizer G x : Set G)) :
    IsCompact (Subgroup.centralizer ({g} : Set G) : Set G) := by
  obtain ⟨x0, hx0⟩ := hne
  have hx0' : g • x0 = x0 := hx0
  have hclosed : IsClosed (Subgroup.centralizer ({g} : Set G) : Set G) := by
    have : (Subgroup.centralizer ({g} : Set G) : Set G) = {c | g * c = c * g} := by
      ext c; simp [Subgroup.mem_centralizer_iff]
    rw [this]
    exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have hcov : (Subgroup.centralizer ({g} : Set G) : Set G) ⊆
      ⋃ y ∈ fixSet (X := X) g, {c : G | c • x0 = y} := by
    intro c hc
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨c • x0, ?_, rfl⟩
    have hc' : g * c = c * g := by
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff] at hc; simpa using hc
    show g • c • x0 = c • x0
    rw [smul_smul, hc', mul_smul, hx0']
  have hcomp : IsCompact (⋃ y ∈ fixSet (X := X) g, {c : G | c • x0 = y}) := by
    apply hfin.isCompact_biUnion
    intro y _
    by_cases h : ∃ c : G, c • x0 = y
    · obtain ⟨c, rfl⟩ := h
      have : {d : G | d • x0 = c • x0} =
          (fun s => c * s) '' (MulAction.stabilizer G x0 : Set G) := by
        ext d; constructor
        · intro hd
          refine ⟨c⁻¹ * d, ?_, by simp⟩
          show (c⁻¹ * d) • x0 = x0
          rw [Set.mem_setOf_eq] at hd
          rw [mul_smul, hd, inv_smul_smul]
        · rintro ⟨s, hs, rfl⟩
          show (c * s) • x0 = c • x0
          rw [mul_smul, (MulAction.mem_stabilizer_iff.mp hs)]
      rw [this]; exact (hst x0).image (continuous_const.mul continuous_id)
    · push_neg at h
      have : {c : G | c • x0 = y} = ∅ := by ext c; simp [h c]
      rw [this]; exact isCompact_empty
  exact hcomp.of_isClosed_subset hclosed hcov

theorem part2 {K : Type*} [Field K] (h : Matrix (Fin 2) (Fin 2) K) :
    (h.det = 1 ∧ h * !![(0 : K), -1; 1, 0] = !![(0 : K), -1; 1, 0] * h) ↔
      ∃ a b : K, h = !![a, -b; b, a] ∧ a ^ 2 + b ^ 2 = 1 := by
  rw [Matrix.eta_fin_two h]
  generalize h 0 0 = p
  generalize h 0 1 = q
  generalize h 1 0 = r
  generalize h 1 1 = s
  simp [Matrix.mul_fin_two, ← Matrix.ext_iff, Fin.forall_fin_two]
  constructor
  · rintro ⟨hd, ⟨hq, hps⟩, -, -⟩
    subst hq hps
    exact ⟨⟨rfl, rfl⟩, by linear_combination hd⟩
  · rintro ⟨⟨hq, hs⟩, h1⟩
    subst hq hs
    exact ⟨by linear_combination h1, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem part5 {K : Type*} [Field K] (lam : K) (hlam : lam ≠ 0) (hsq : lam ^ 2 ≠ 1)
    (h : Matrix (Fin 2) (Fin 2) K) :
    (h.det = 1 ∧ h * !![lam, 0; 0, lam⁻¹] = !![lam, 0; 0, lam⁻¹] * h) ↔
      ∃ a : K, a ≠ 0 ∧ h = !![a, 0; 0, a⁻¹] := by
  rw [Matrix.eta_fin_two h]
  generalize h 0 0 = p
  generalize h 0 1 = q
  generalize h 1 0 = r
  generalize h 1 1 = s
  simp [Matrix.mul_fin_two, ← Matrix.ext_iff, Fin.forall_fin_two]
  have hinv : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam
  have hl : lam ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hsq
  constructor
  · rintro ⟨hd, ⟨-, hq⟩, hr, -⟩
    have hq' : q * (lam ^ 2 - 1) = 0 := by linear_combination (-lam) * hq + q * hinv
    have hr' : r * (lam ^ 2 - 1) = 0 := by linear_combination lam * hr + r * hinv
    have hq0 : q = 0 := (mul_eq_zero.mp hq').resolve_right hl
    have hr0 : r = 0 := (mul_eq_zero.mp hr').resolve_right hl
    subst hq0 hr0
    have hps : p * s = 1 := by linear_combination hd
    have hp : p ≠ 0 := left_ne_zero_of_mul_eq_one hps
    refine ⟨hp, rfl, rfl, ?_⟩
    field_simp
    linear_combination hps
  · rintro ⟨hp, rfl, rfl, rfl⟩
    refine ⟨by field_simp; ring, ⟨mul_comm _ _, by simp⟩, by simp, mul_comm _ _⟩

theorem part3 {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀)
    (H : ∀ a b : K, v (a ^ 2 + b ^ 2) = max (v (a ^ 2)) (v (b ^ 2)))
    (a b : K) (h1 : a ^ 2 + b ^ 2 = 1) : v a ≤ 1 ∧ v b ≤ 1 := by
  have := H a b
  rw [h1, map_one, map_pow, map_pow] at this
  have ha : v a ^ 2 ≤ 1 := by rw [this]; exact le_max_left _ _
  have hb : v b ^ 2 ≤ 1 := by rw [this]; exact le_max_right _ _
  exact ⟨(pow_le_one_iff two_ne_zero).mp ha, (pow_le_one_iff two_ne_zero).mp hb⟩

theorem part6 {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (pi : K) (hpi : 1 < v pi) (n : ℕ) :
    ∃ h : Matrix (Fin 2) (Fin 2) K,
        h.det = 1 ∧
        (∀ lam : K, h * !![lam, 0; 0, lam⁻¹] = !![lam, 0; 0, lam⁻¹] * h) ∧
        v (pi ^ n) = (v pi) ^ n ∧
        (0 < n → 1 < v (h 0 0)) := by
  have hpi0 : pi ≠ 0 := by
    intro h0; rw [h0, map_zero] at hpi; exact not_lt_zero' hpi
  refine ⟨!![pi ^ n, 0; 0, (pi ^ n)⁻¹], ?_, ?_, map_pow _ _ _, ?_⟩
  · rw [Matrix.det_fin_two_of]
    have : pi ^ n ≠ 0 := pow_ne_zero _ hpi0
    field_simp
    ring
  · intro lam
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    congr 1 <;> ring_nf
  · intro hn
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [map_pow]
    exact one_lt_pow' hpi hn.ne'

theorem part4 {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (a b : ZMod p)
    (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  have hns : ¬ IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; simp [hp]
  by_contra hne
  have ha : a ≠ 0 := by
    intro ha; subst ha
    apply hne; refine ⟨rfl, ?_⟩; simpa using h
  apply hns
  refine ⟨b / a, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero ha ha)]
  linear_combination (-1 : ZMod p) * h

end OMA.S_mo_155363.Sol7

open OMA.S_mo_155363.Sol7 in
theorem OMA.solution : type_of% @OMA.S_mo_155363.main :=
  ⟨fun g => part1 g, fun h => part2 h, fun v H => part3 v H, fun hp => part4 hp,
    fun lam hl hs h => part5 lam hl hs h, fun v pi hpi n => part6 v pi hpi n⟩
