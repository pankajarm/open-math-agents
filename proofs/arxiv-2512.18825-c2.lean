import OMAStatements.S_arxiv_2512_18825_c2
import Mathlib

namespace WH05D
open OMA.S_arxiv_2512_18825_c2 Polynomial Filter Topology

lemma hom_pow {K : Type} [Field K] (d : ℕ) (P Q : K[X]) : homogeneousEval d (X ^ d) P Q = P ^ d := by
  unfold homogeneousEval
  rw [Finset.sum_eq_single d]
  · simp
  · intro i _ hi; simp [coeff_X_pow, hi]
  · intro h; simp at h

lemma hom_one {K : Type} [Field K] (d : ℕ) (P Q : K[X]) : homogeneousEval d (1 : K[X]) P Q = Q ^ d := by
  unfold homogeneousEval
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; rw [← C_1, coeff_C, if_neg hi]; simp
  · intro h; simp at h

lemma iter_pow {K : Type} [Field K] (d n : ℕ) : iteratePair (X ^ d : K[X]) 1 d n = (X ^ (d ^ n), 1) := by
  induction n with
  | zero => simp [iteratePair]
  | succ n ih =>
    simp only [iteratePair, ih, hom_pow, hom_one, one_pow, ← pow_mul, pow_succ]

lemma fiber_eq {K : Type} [Field K] (d : ℕ) (a b : K) (n : ℕ) :
    fiber (X ^ d) 1 d a b n = C b * X ^ (d ^ n) - C a := by
  simp [fiber, iter_pow]

lemma card_rootSet_le {K L : Type} [Field K] [Field L] [Algebra K L] (F : K[X]) :
    Nat.card (F.rootSet L) ≤ F.natDegree := by
  classical
  unfold rootSet
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  calc (F.aroots L).toFinset.card ≤ Multiset.card (F.aroots L) := Multiset.toFinset_card_le _
    _ ≤ (F.map (algebraMap K L)).natDegree := card_roots' _
    _ ≤ F.natDegree := natDegree_map_le

lemma gal_card {K : Type} [Field K] (N : ℕ) (hN : 0 < N) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.card (C b * X ^ N - C a : K[X]).Gal ≤ N ^ 2 := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  set F : K[X] := C b * X ^ N - C a with hF
  set L := F.SplittingField
  have hdeg : F.natDegree ≤ N := by
    rw [hF]
    refine (natDegree_sub_le _ _).trans ?_
    simp only [natDegree_C, max_le_iff, zero_le, and_true]
    exact natDegree_C_mul_X_pow_le b N
  by_cases hroot : ∃ α, α ∈ F.rootSet L
  · obtain ⟨α, hα⟩ := hroot
    have hF0 : F ≠ 0 := (mem_rootSet.mp hα).1
    have ha' : algebraMap K L a ≠ 0 := (map_ne_zero (algebraMap K L)).mpr ha
    have hb' : algebraMap K L b ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hb
    have hαe : algebraMap K L b * α ^ N = algebraMap K L a := by
      have := (mem_rootSet.mp hα).2
      simp [hF] at this
      linear_combination this
    have hα0 : α ≠ 0 := by
      rintro rfl
      rw [zero_pow hN.ne', mul_zero] at hαe; exact ha' hαe.symm
    have : IsCyclic (rootsOfUnity N L) := rootsOfUnity.isCyclic L N
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity N L)
    have memR : ∀ σ : F.Gal, σ α ∈ F.rootSet L := by
      intro σ
      rw [mem_rootSet] at hα ⊢
      refine ⟨hF0, ?_⟩
      have : aeval (σ α) F = σ (aeval α F) := by
        rw [Polynomial.aeval_algHom_apply]
      rw [this, hα.2, map_zero]
    have memU : ∀ σ : F.Gal, Units.map (σ : L →* L) (g : Lˣ) ∈ rootsOfUnity N L := by
      intro σ
      rw [mem_rootsOfUnity, ← map_pow]
      have := g.2
      rw [mem_rootsOfUnity] at this
      rw [this, map_one]
    let Φ : F.Gal → F.rootSet L × rootsOfUnity N L :=
      fun σ => (⟨σ α, memR σ⟩, ⟨Units.map (σ : L →* L) (g : Lˣ), memU σ⟩)
    have hinj : Function.Injective Φ := by
      intro σ τ h
      simp only [Φ, Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have h2' : σ ((g : Lˣ) : L) = τ ((g : Lˣ) : L) := by
        have := congrArg (fun u : Lˣ => (u : L)) h2
        simpa using this
      apply Polynomial.Gal.ext
      intro x hx
      have hxe : algebraMap K L b * x ^ N = algebraMap K L a := by
        have := (mem_rootSet.mp hx).2
        simp [hF] at this
        linear_combination this
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [zero_pow hN.ne', mul_zero] at hxe; exact ha' hxe.symm
      have hu0 : x / α ≠ 0 := div_ne_zero hx0 hα0
      have huN : (x / α) ^ N = 1 := by
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hα0)]
        have := hxe.trans hαe.symm
        exact mul_left_cancel₀ hb' this
      have hmem : Units.mk0 (x / α) hu0 ∈ rootsOfUnity N L := by
        rw [mem_rootsOfUnity]; ext; simp [huN]
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨_, hmem⟩)
      have hk' : ((g : Lˣ) : L) ^ k = x / α := by
        have := congrArg (fun u : rootsOfUnity N L => ((u : Lˣ) : L)) hk
        simpa [Units.val_zpow_eq_zpow_val] using this
      have hxα : x = α * ((g : Lˣ) : L) ^ k := by rw [hk']; field_simp
      rw [hxα, map_mul, map_mul, map_zpow₀, map_zpow₀, h1, h2']
    have : Finite (F.rootSet L) := Set.Finite.to_subtype (rootSet_finite F L)
    calc Nat.card F.Gal ≤ Nat.card (F.rootSet L × rootsOfUnity N L) :=
          Nat.card_le_card_of_injective Φ hinj
      _ = Nat.card (F.rootSet L) * Nat.card (rootsOfUnity N L) := Nat.card_prod _ _
      _ ≤ N * N := Nat.mul_le_mul ((card_rootSet_le F).trans hdeg) (card_rootsOfUnity L N)
      _ = N ^ 2 := by ring
  · have hsub : ∀ σ τ : F.Gal, σ = τ := fun σ τ =>
      Polynomial.Gal.ext F (fun x hx => absurd ⟨x, hx⟩ hroot)
    have : Nat.card F.Gal ≤ 1 := by
      rw [Finite.card_le_one_iff_subsingleton]; exact ⟨hsub⟩
    calc Nat.card F.Gal ≤ 1 := this
      _ ≤ N ^ 2 := Nat.one_le_pow _ _ hN

lemma tend {K : Type} [Field K] (d : ℕ) (hd : 2 ≤ d) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    Tendsto (fun n : ℕ => levelRatio d n (fiber (X ^ d) 1 d a b n)) atTop (𝓝 0) := by
  set c : ℝ := ((d : ℝ) - 1) / Real.log (d.factorial : ℝ) with hcdef
  have hd1 : (1 : ℝ) < d := by exact_mod_cast hd
  have hc : 0 ≤ c := by
    apply div_nonneg (by linarith)
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd1.le
  have hup : Tendsto (fun n : ℕ => c * (2 * Real.log d) * ((n : ℝ) ^ 1 / (d : ℝ) ^ n)) atTop (𝓝 0) := by
    have := (tendsto_pow_const_div_const_pow_of_one_lt 1 hd1).const_mul (c * (2 * Real.log d))
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
  · intro n
    have hpos : (0 : ℝ) < (d : ℝ) ^ n := by positivity
    have hcard : (1 : ℝ) ≤ (Nat.card (fiber (X ^ d) 1 d a b n).Gal : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
    show 0 ≤ c * (Real.log _ / (d : ℝ) ^ n)
    exact mul_nonneg hc (div_nonneg (Real.log_nonneg hcard) hpos.le)
  · intro n
    have hpos : (0 : ℝ) < (d : ℝ) ^ n := by positivity
    have hdn : 0 < d ^ n := Nat.pow_pos (by omega)
    have hcard0 : (0 : ℝ) < (Nat.card (fiber (X ^ d) 1 d a b n).Gal : ℝ) := by
      exact_mod_cast Nat.card_pos
    have hle : (Nat.card (fiber (X ^ d) 1 d a b n).Gal : ℝ) ≤ ((d : ℝ) ^ n) ^ 2 := by
      rw [fiber_eq]
      exact_mod_cast gal_card (d ^ n) hdn a b ha hb
    have hlog : Real.log (Nat.card (fiber (X ^ d) 1 d a b n).Gal : ℝ) ≤ 2 * (n * Real.log d) := by
      calc Real.log (Nat.card (fiber (X ^ d) 1 d a b n).Gal : ℝ) ≤ Real.log (((d : ℝ) ^ n) ^ 2) :=
            Real.log_le_log hcard0 hle
        _ = 2 * (n * Real.log d) := by rw [Real.log_pow, Real.log_pow]; push_cast; ring
    show c * (Real.log _ / (d : ℝ) ^ n) ≤ c * (2 * Real.log d) * ((n : ℝ) ^ 1 / (d : ℝ) ^ n)
    rw [pow_one]
    calc c * (Real.log (Nat.card (fiber (X ^ d) 1 d a b n).Gal : ℝ) / (d : ℝ) ^ n)
        ≤ c * (2 * (n * Real.log d) / (d : ℝ) ^ n) := by
          apply mul_le_mul_of_nonneg_left _ hc
          exact div_le_div_of_nonneg_right hlog hpos.le
      _ = c * (2 * Real.log d) * ((n : ℝ) / (d : ℝ) ^ n) := by ring

end WH05D

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_18825_c2.main := by
  intro K _ d hd a b ha hb
  refine ⟨WH05D.fiber_eq d a b, fun n => ?_, WH05D.tend d hd a b ha hb⟩
  rw [WH05D.fiber_eq]
  exact WH05D.gal_card (d ^ n) (Nat.pow_pos (by omega)) a b ha hb
