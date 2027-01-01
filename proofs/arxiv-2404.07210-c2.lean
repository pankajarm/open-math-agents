import OMAStatements.S_arxiv_2404_07210_c2
import Mathlib

/-! Proof: more than `m` functions of one layer have a nonzero combination `f` vanishing at the sample points. `f` and
`-f` have the same samples, so the error is at least the norm of `f`, which is bounded below by the power mean inequality. -/

namespace SampProof
open MeasureTheory OMA.S_arxiv_2404_07210_c2
open scoped ENNReal

/-- the block of one coordinate -/
noncomputable def block (s : ℕ) : Finset ℤ :=
  if s = 0 then {0} else Finset.Ico (2 ^ (s - 1)) (2 ^ s) ∪ Finset.Ioc (-2 ^ s) (-2 ^ (s - 1))

lemma block_card (s : ℕ) : (block s).card = 2 ^ s := by
  rcases s with _ | s
  · simp [block]
  · have hp : (0 : ℤ) < 2 ^ s := by positivity
    rw [block, if_neg (Nat.succ_ne_zero s), Finset.card_union_of_disjoint, Int.card_Ico, Int.card_Ioc]
    · simp only [Nat.add_sub_cancel]
      have h1 : (2 : ℤ) ^ (s + 1) - 2 ^ s = ((2 ^ s : ℕ) : ℤ) := by push_cast; ring
      have h2 : -(2 : ℤ) ^ s - -2 ^ (s + 1) = ((2 ^ s : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h2, Int.toNat_natCast, pow_succ]; ring
    · rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Nat.add_sub_cancel, Finset.mem_Ico, Finset.mem_Ioc] at hx hy
      omega

lemma block_dyadic {s : ℕ} {n : ℤ} (h : n ∈ block s) : dyadic n = s := by
  rcases s with _ | s
  · have : n = 0 := by simpa [block] using h
    subst this; rfl
  · rw [block, if_neg (Nat.succ_ne_zero s)] at h
    simp only [Nat.add_sub_cancel, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc] at h
    have e1 : ((2 ^ s : ℕ) : ℤ) = 2 ^ s := by push_cast; rfl
    have e2 : ((2 ^ (s + 1) : ℕ) : ℤ) = 2 ^ (s + 1) := by push_cast; rfl
    rw [← e1, ← e2] at h
    have h1 : 2 ^ s ≤ n.natAbs := by omega
    have h2 : n.natAbs < 2 ^ (s + 1) := by omega
    exact le_antisymm (Nat.size_le.2 h2) (Nat.lt_size.2 h1)

lemma layer_big (d j : ℕ) : ∃ Λ : Finset (Fin d → ℤ), (∀ k ∈ Λ, InLayer j k) ∧
    Λ.card = 2 ^ j * (d + j - 1).choose j := by
  classical
  refine ⟨(Finset.piAntidiag Finset.univ j).biUnion fun s => Fintype.piFinset fun i => block (s i), ?_, ?_⟩
  · intro k hk
    obtain ⟨s, hs, hk⟩ := Finset.mem_biUnion.1 hk
    rw [Finset.mem_piAntidiag] at hs
    rw [InLayer, ← hs.1]
    exact Finset.sum_congr rfl fun i _ => block_dyadic (Fintype.mem_piFinset.1 hk i)
  · rw [Finset.card_biUnion]
    · have : ∀ s ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) j,
          (Fintype.piFinset fun i => block (s i)).card = 2 ^ j := by
        intro s hs
        rw [Finset.mem_piAntidiag] at hs
        rw [Fintype.card_piFinset]
        simp only [block_card]
        rw [Finset.prod_pow_eq_pow_sum, hs.1]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm, ← Finset.map_sym_eq_piAntidiag,
        Finset.card_map, Finset.sym_univ, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
    · intro s _ t _ hst
      refine Finset.disjoint_left.2 ?_
      intro k hk hk'
      apply hst
      funext i
      rw [← block_dyadic (Fintype.mem_piFinset.1 hk i), ← block_dyadic (Fintype.mem_piFinset.1 hk' i)]

lemma vanish {ι Ω : Type} (Λ : Finset ι) (ψ : ι → Ω → ℂ) {m : ℕ} (h : m < Λ.card) (ξ : Fin m → Ω) :
    ∃ c : ι → ℂ, (∀ k ∉ Λ, c k = 0) ∧ (∃ k ∈ Λ, c k ≠ 0) ∧ ∀ i, ∑ k ∈ Λ, c k * ψ k (ξ i) = 0 := by
  classical
  let T : (Λ → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun c i => ∑ k : Λ, c k * ψ k (ξ i)
      map_add' := by intro x y; funext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro r x; funext i; simp [Finset.mul_sum, mul_assoc] }
  have hT : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using h)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hT
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hc0
  refine ⟨fun i => if hi : i ∈ Λ then c ⟨i, hi⟩ else 0, fun k hk => by simp [hk], ⟨k, k.2, by simpa using hk⟩, ?_⟩
  intro i
  have h1 := congrFun (LinearMap.mem_ker.1 hc) i
  rw [← Finset.sum_coe_sort]
  simpa [T] using h1

lemma toLp_sum' {ι Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ψ : ι → Ω → ℂ} (hψ : ∀ k, MemLp (ψ k) 2 μ)
    (c : ι → ℂ) (Λ : Finset ι) : ∃ hm : MemLp (fun x => ∑ k ∈ Λ, c k * ψ k x) 2 μ,
      hm.toLp _ = ∑ k ∈ Λ, c k • (hψ k).toLp (ψ k) := by
  classical
  induction Λ using Finset.induction_on with
  | empty => exact ⟨by simp, by simp; rfl⟩
  | insert k s hk ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : (fun x => ∑ k ∈ insert k s, c k * ψ k x) = c k • ψ k + fun x => ∑ k ∈ s, c k * ψ k x := by
      funext x; simp [Finset.sum_insert hk]
    simp only [e]
    refine ⟨((hψ k).const_smul (c k)).add h1, ?_⟩
    rw [MemLp.toLp_add ((hψ k).const_smul (c k)) h1, h2, Finset.sum_insert hk, MemLp.toLp_const_smul]

lemma norm_sum {ι Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ψ : ι → Ω → ℂ} (hψ : ∀ k, MemLp (ψ k) 2 μ)
    (ho : Orthonormal ℂ (fun k => (hψ k).toLp (ψ k))) (c : ι → ℂ) (Λ : Finset ι) :
    eLpNorm (fun x => ∑ k ∈ Λ, c k * ψ k x) 2 μ = ENNReal.ofReal (√(∑ k ∈ Λ, ‖c k‖ ^ 2)) := by
  obtain ⟨hm, h⟩ := toLp_sum' hψ c Λ
  have h1 : ‖hm.toLp _‖ ^ 2 = ∑ k ∈ Λ, ‖c k‖ ^ 2 := by
    have h2 := ho.inner_sum c c Λ
    rw [← h, inner_self_eq_norm_sq_to_K] at h2
    have h3 : ((‖hm.toLp _‖ ^ 2 : ℝ) : ℂ) = ((∑ k ∈ Λ, ‖c k‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Eq.trans h2 (Finset.sum_congr rfl fun k _ => ?_)
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl
    exact_mod_cast h3
  rw [← h1, Real.sqrt_sq (norm_nonneg _), Lp.norm_toLp, ENNReal.ofReal_toReal hm.2.ne]

/-- power mean bound -/
lemma mean {ι : Type} (Λ : Finset ι) (x : ι → ℝ) (hx : ∀ k, 0 ≤ x k) {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1)
    (hΛ : 0 < Λ.card) :
    (Λ.card : ℝ) ^ (1 / 2 - 1 / β) * (∑ k ∈ Λ, x k ^ β) ^ (1 / β) ≤ √(∑ k ∈ Λ, x k ^ 2) := by
  have hN : (0 : ℝ) < Λ.card := by exact_mod_cast hΛ
  have hp : 1 ≤ 2 / β := by rw [le_div_iff₀ h0]; linarith
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Λ hp (f := fun k => x k ^ β)
    (fun k _ => Real.rpow_nonneg (hx k) _)
  have h2 : ∀ k, (x k ^ β) ^ (2 / β) = x k ^ 2 := by
    intro k
    rw [← Real.rpow_mul (hx k), mul_div_cancel₀ _ h0.ne']
    exact_mod_cast Real.rpow_natCast (x k) 2
  simp only [h2] at h
  have hS : 0 ≤ ∑ k ∈ Λ, x k ^ β := Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hx k) _
  apply Real.le_sqrt_of_sq_le
  have e1 : ((∑ k ∈ Λ, x k ^ β) ^ (1 / β)) ^ 2 = (∑ k ∈ Λ, x k ^ β) ^ (2 / β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]; congr 1; push_cast; ring
  have e2 : ((Λ.card : ℝ) ^ (1 / 2 - 1 / β)) ^ 2 = ((Λ.card : ℝ) ^ (2 / β - 1))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_neg hN.le]; congr 1; push_cast; ring
  rw [mul_pow, e1, e2, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hN _)]
  exact h

lemma recovery_ge {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ} {F : Set (Ω → ℂ)} {p B : ℝ≥0∞} (hp : 1 ≤ p)
    (h : ∀ ξ : Fin m → Ω, ∃ f ∈ F, -f ∈ F ∧ AEStronglyMeasurable f μ ∧ (∀ i, f (ξ i) = 0) ∧ B ≤ eLpNorm f p μ) :
    B ≤ recovery μ m F p := by
  refine le_iInf fun ξ => le_iInf fun M => ?_
  obtain ⟨f, hf, hf', hm, h0, hB⟩ := h ξ
  set R := ⨆ f ∈ F, eLpNorm (f - ⇑(M fun i => f (ξ i))) p μ with hR
  have h1 : eLpNorm (f - ⇑(M 0)) p μ ≤ R := by
    have := le_iSup₂ (f := fun (f : Ω → ℂ) (_ : f ∈ F) => eLpNorm (f - ⇑(M fun i => f (ξ i))) p μ) f hf
    have e : (fun i => f (ξ i)) = 0 := by funext i; exact h0 i
    simpa only [e] using this
  have h2 : eLpNorm (-f - ⇑(M 0)) p μ ≤ R := by
    have := le_iSup₂ (f := fun (f : Ω → ℂ) (_ : f ∈ F) => eLpNorm (f - ⇑(M fun i => f (ξ i))) p μ) (-f) hf'
    have e : (fun i => (-f) (ξ i)) = 0 := by funext i; simp [h0 i]
    simpa only [e] using this
  have hg : AEStronglyMeasurable (⇑(M 0)) μ := Lp.aestronglyMeasurable _
  have h3 : eLpNorm ((2 : ℂ) • f) p μ ≤ R + R := by
    have e : (2 : ℂ) • f = (f - ⇑(M 0)) - (-f - ⇑(M 0)) := by
      funext x; simp; ring
    rw [e]
    exact (eLpNorm_sub_le (hm.sub hg) (hm.neg.sub hg) hp).trans (add_le_add h1 h2)
  rw [eLpNorm_const_smul, ← two_mul] at h3
  have h4 : ‖(2 : ℂ)‖ₑ = 2 := by
    rw [← ofReal_norm]; simp
  rw [h4] at h3
  exact hB.trans ((ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h3)

lemma general {a b β : ℝ} {p : ℝ≥0∞} (h0 : 0 < β) (h1 : β ≤ 1) (hp : 2 ≤ p)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {ψ : (Fin d → ℤ) → Ω → ℂ} (hψ : ∀ k, MemLp (ψ k) 2 μ)
    (ho : Orthonormal ℂ (fun k => (hψ k).toLp (ψ k))) {j m : ℕ} (hm : m < 2 ^ j * (d + j - 1).choose j) :
    ENNReal.ofReal (((m : ℝ) + 1) ^ (1 / 2 - 1 / β) *
          ((2 : ℝ) ^ (-a * j) * (max j 1 : ℝ) ^ (((d : ℝ) - 1) * b))) ≤ recovery μ m (WA a b β ψ) p := by
  classical
  refine recovery_ge (le_trans (by norm_num) hp) fun ξ => ?_
  obtain ⟨Λ', hΛ', hcard⟩ := layer_big d j
  obtain ⟨Λ, hsub, hΛc⟩ := Finset.exists_subset_card_eq (show m + 1 ≤ Λ'.card by omega)
  obtain ⟨c, hc0, ⟨k0, hk0, hck⟩, hc⟩ := vanish Λ ψ (by omega) ξ
  set A : ℝ := (2 : ℝ) ^ (-a * j) * (max j 1 : ℝ) ^ (((d : ℝ) - 1) * b) with hA
  have hApos : 0 < A := by
    have : (0 : ℝ) < ((max j 1 : ℕ) : ℝ) := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_right j 1)
    positivity
  set t : ℝ := ∑ k ∈ Λ, ‖c k‖ ^ β with ht
  have htpos : 0 < t := Finset.sum_pos' (fun k _ => by positivity) ⟨k0, hk0, by positivity⟩
  set r : ℝ := A / t ^ (1 / β) with hr
  have hrpos : 0 < r := by positivity
  let c' : (Fin d → ℤ) → ℂ := fun k => (r : ℂ) * c k
  have hc'0 : ∀ k ∉ Λ, c' k = 0 := fun k hk => by simp [c', hc0 k hk]
  have hn : ∀ k, ‖c' k‖ = r * ‖c k‖ := fun k => by simp [c', abs_of_pos hrpos]
  have hS : ∀ Q : Finset (Fin d → ℤ), ∑ k ∈ Q, ‖c' k‖ ^ β = r ^ β * ∑ k ∈ Q, ‖c k‖ ^ β := by
    intro Q
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hn, Real.mul_rpow hrpos.le (norm_nonneg _)]
  have hpow : ∀ u : ℝ, 0 ≤ u → (r ^ β * u) ^ (1 / β) = r * u ^ (1 / β) := by
    intro u hu
    rw [Real.mul_rpow (by positivity) hu, ← Real.rpow_mul hrpos.le, mul_one_div_cancel h0.ne', Real.rpow_one]
  have htot : (∑ k ∈ Λ, ‖c' k‖ ^ β) ^ (1 / β) = A := by
    rw [hS, hpow _ htpos.le, hr, div_mul_cancel₀ _ (by positivity)]
  let f : Ω → ℂ := fun x => ∑ k ∈ Λ, c' k * ψ k x
  have hmem : ∀ e : ℂ, ‖e‖ = 1 → e • f ∈ WA a b β ψ := by
    intro e he
    refine ⟨fun k => e * c' k, ?_, ?_, ?_⟩
    · exact summable_of_ne_finset_zero (s := Λ) fun k hk => by simp [hc'0 k hk]
    · intro x
      have : (e • f) x = ∑ k ∈ Λ, e * c' k * ψ k x := by
        simp only [f, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      rw [this]
      exact hasSum_sum_of_ne_finset_zero fun k hk => by simp [hc'0 k hk]
    · intro i Q hQ
      have hbd : (0:ℝ) ≤ (2 : ℝ) ^ (-a * i) * (max i 1 : ℝ) ^ (((d : ℝ) - 1) * b) := by positivity
      simp only [norm_mul, he, one_mul]
      have hz : (0:ℝ) ^ β = 0 := Real.zero_rpow h0.ne'
      by_cases hij : i = j
      · subst hij
        rw [← hA, ← htot]
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => by positivity) ?_ (by positivity)
        rw [← Finset.sum_inter_add_sum_sdiff Q Λ]
        rw [Finset.sum_eq_zero (s := Q \ Λ) (fun k hk => by
          rw [hc'0 k (Finset.mem_sdiff.1 hk).2, norm_zero, hz]), add_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun k _ _ => by positivity
      · rw [Finset.sum_eq_zero, Real.zero_rpow (by positivity)]
        · exact hbd
        · intro k hk
          rw [hc'0 k (fun hkΛ => hij ?_), norm_zero, hz]
          exact (hQ k hk).symm.trans (hΛ' k (hsub hkΛ))
  obtain ⟨hfm, -⟩ := toLp_sum' hψ c' Λ
  refine ⟨f, by simpa using hmem 1 (by simp), by simpa using hmem (-1) (by simp), hfm.1, ?_, ?_⟩
  · intro i
    simp only [f, c', mul_assoc, ← Finset.mul_sum, hc i, mul_zero]
  · refine le_trans ?_ (eLpNorm_le_eLpNorm_of_exponent_le hp hfm.1)
    rw [norm_sum hψ ho]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mean Λ (fun k => ‖c' k‖) (fun k => norm_nonneg _) h0 h1 (by omega)
    rw [htot, hΛc] at this
    exact_mod_cast this


/-- normalised Haar measure on the circle, as a one-fold product -/
noncomputable abbrev haar1 : Measure (UnitAddTorus (Fin 1)) :=
  Measure.pi fun _ : Fin 1 => (AddCircle.haarAddCircle : Measure UnitAddCircle)

lemma trig_prob : IsProbabilityMeasure haar1 := inferInstance

lemma trig_memLp (k : Fin 1 → ℤ) : MemLp (⇑(UnitAddTorus.mFourier k)) 2 haar1 :=
  (UnitAddTorus.mFourier k).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma trig_orthonormal : Orthonormal ℂ (fun k => (trig_memLp k).toLp _) := by
  rw [orthonormal_iff_ite]
  intro m n
  have h := (orthonormal_iff_ite.1 (UnitAddTorus.orthonormal_mFourier (d := Fin 1))) m n
  rw [← h, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(trig_memLp m).coeFn_toLp, (trig_memLp n).coeFn_toLp, UnitAddTorus.coeFn_mFourierLp 2 m,
    UnitAddTorus.coeFn_mFourierLp 2 n] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

lemma rate {a β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (ha : 0 ≤ a) {m j : ℕ} (hm : 1 ≤ m) (hj2 : 2 ^ j ≤ 2 * m) (b : ℝ) :
    (2 * (m : ℝ)) ^ (1 / 2 - 1 / β - a) ≤ ((m : ℝ) + 1) ^ (1 / 2 - 1 / β) *
      ((2 : ℝ) ^ (-a * j) * (max j 1 : ℝ) ^ ((((1 : ℕ) : ℝ) - 1) * b)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : (1 : ℝ) / β ≥ 1 := by rw [ge_iff_le, le_div_iff₀ h0]; linarith
  have e : (((1 : ℕ) : ℝ) - 1) * b = 0 := by simp
  rw [e, Real.rpow_zero, mul_one, sub_eq_add_neg _ a, Real.rpow_add (by positivity)]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  · have h4 : ((2 : ℝ) ^ (-a * j)) = ((2 : ℝ) ^ j) ^ (-a) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rw [h4]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hj2) (by linarith)

lemma trig {a b β : ℝ} {p : ℝ≥0∞} (h0 : 0 < β) (h1 : β ≤ 1) (hp : 2 ≤ p) (ha : 0 ≤ a) (m : ℕ) (hm : 1 ≤ m) :
    ENNReal.ofReal ((2 * (m : ℝ)) ^ (1 / 2 - 1 / β - a)) ≤
      recovery (Ω := UnitAddTorus (Fin 1)) haar1 m
        (WA a b β fun k => ⇑(UnitAddTorus.mFourier k)) p := by
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.size m := ⟨_, rfl⟩
  have hj1 : m < 2 ^ j := by rw [hj]; exact Nat.lt_size_self m
  have hj2 : 2 ^ j ≤ 2 * m := by
    have h2 : 0 < j := by rw [hj]; exact Nat.size_pos.2 hm
    have h3 : 2 ^ (j - 1) ≤ m := Nat.lt_size.1 (by omega)
    calc 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
      _ ≤ _ := by omega
  have hj3 : m < 2 ^ j * (1 + j - 1).choose j := by
    rw [Nat.add_sub_cancel_left, Nat.choose_self, mul_one]; exact hj1
  have := trig_prob
  exact le_trans (ENNReal.ofReal_le_ofReal (rate h0 h1 ha hm hj2 b)) (general h0 h1 hp trig_memLp trig_orthonormal hj3)

end SampProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_07210_c2.main := by
  intro a b β p h0 h1 hp
  constructor
  · intro Ω _ μ _ d ψ hψ _ ho j m hm
    exact SampProof.general h0 h1 hp hψ ho hm
  · intro ha m hm
    exact SampProof.trig h0 h1 hp ha m hm
