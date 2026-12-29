import OMAStatements.S_mo_301063_c2
import Mathlib

namespace OMA.P_mo_301063_c2

open OMA.S_mo_301063_c2 Module MeasureTheory

open scoped InnerProductSpace

section schur
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma tri (T : End ℂ H) : ∀ (k : ℕ) (z : Fin k → ℂ),
    (∀ μ, {i | z i = μ}.encard ≤ Cardinal.toENat (Module.rank ℂ (T.maxGenEigenspace μ))) →
    ∃ w : Fin k → H, LinearIndependent ℂ w ∧ (∀ i, w i ∈ T.maxGenEigenspace (z i)) ∧
      ∀ i, T (w i) - z i • w i ∈ Submodule.span ℂ (w '' Set.Iio i) := by
  intro k
  induction k with
  | zero =>
    intro z _
    exact ⟨fun i => i.elim0, linearIndependent_empty_type, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro z hz
    set z' : Fin k → ℂ := fun i => z i.castSucc with hz'
    set μ := z (Fin.last k) with hμ
    have him : ∀ ν, (Fin.castSucc '' {i | z' i = ν}) ⊆ {i | z i = ν} := by
      rintro ν _ ⟨i, hi, rfl⟩
      exact hi
    have hcs : ∀ ν, {i | z' i = ν}.encard = (Fin.castSucc '' {i | z' i = ν}).encard := fun ν =>
      ((Fin.castSucc_injective k).encard_image _).symm
    obtain ⟨w, hw, hwG, hwT⟩ := ih z' (fun ν => by
      rw [hcs]; exact (Set.encard_le_encard (him ν)).trans (hz ν))
    set S : Set (Fin k) := {i | z' i = μ} with hS
    set W := Submodule.span ℂ (w '' S) with hW
    set G := T.maxGenEigenspace μ with hG
    set N := T - μ • (1 : End ℂ H) with hN
    have hWG : W ≤ G := by
      rw [hW, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have := hwG i
      rwa [show z' i = μ from hi] at this
    have hnot : ¬ G ≤ W := by
      intro hle
      have h1 : Module.rank ℂ G ≤ Cardinal.mk (w '' S) :=
        (Submodule.rank_mono hle).trans (rank_span_le _)
      have h2 : Cardinal.toENat (Module.rank ℂ G) ≤ S.encard := by
        refine (Cardinal.toENat.monotone' h1).trans ?_
        change (w '' S).encard ≤ _
        exact Set.encard_image_le _ _
      have h3 : S.encard + 1 ≤ {i | z i = μ}.encard := by
        rw [hS, hcs, ← Set.encard_insert_of_notMem (a := Fin.last k)]
        · refine Set.encard_le_encard (Set.insert_subset ?_ (him μ))
          exact hμ.symm
        · rintro ⟨i, _, hi⟩
          exact (Fin.castSucc_lt_last i).ne hi
      have h4 := (h3.trans (hz μ)).trans h2
      have h5 : S.encard ≠ ⊤ := (Set.toFinite S).encard_lt_top.ne
      exact absurd h4 (not_le.mpr (ENat.lt_add_one_iff h5 |>.mpr le_rfl))
    obtain ⟨x, hxG, hxW⟩ := Set.not_subset.mp hnot
    have hex : ∃ n : ℕ, (N ^ n) x ∈ W := by
      obtain ⟨n, hn⟩ := (End.mem_maxGenEigenspace T μ x).mp hxG
      exact ⟨n, by rw [hN, hn]; exact W.zero_mem⟩
    classical
    set n := Nat.find hex with hn
    have hn1 : (N ^ n) x ∈ W := Nat.find_spec hex
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0] at hn1
      exact hxW (by simpa using hn1)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hyW : (N ^ m) x ∉ W := Nat.find_min hex (by omega)
    set y := (N ^ m) x with hy
    have hNy : N y ∈ W := by
      rw [hm, Nat.succ_eq_add_one, pow_succ'] at hn1
      exact hn1
    have hyG : y ∈ G := by
      obtain ⟨j, hj⟩ := (End.mem_maxGenEigenspace T μ x).mp hxG
      refine (End.mem_maxGenEigenspace T μ y).mpr ⟨j, ?_⟩
      rw [hy, ← hN, ← Module.End.mul_apply, ← pow_add, add_comm, pow_add, Module.End.mul_apply,
        hN, hj, map_zero]
    have hyr : y ∉ Submodule.span ℂ (Set.range w) := by
      intro hmem
      have hr : Set.range w = w '' S ∪ w '' Sᶜ := by
        rw [← Set.image_union, Set.union_compl_self, Set.image_univ]
      rw [hr, Submodule.span_union] at hmem
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
      have hb' : b ∈ ⨆ (ν) (_ : ν ≠ μ), T.maxGenEigenspace ν := by
        refine (Submodule.span_le.mpr ?_) hb
        rintro _ ⟨i, hi, rfl⟩
        exact Submodule.mem_iSup_of_mem (z' i) (Submodule.mem_iSup_of_mem hi (hwG i))
      have hbG : b ∈ G := by
        have : b = y - a := by rw [← hab]; abel
        rw [this]
        exact G.sub_mem hyG (hWG ha)
      have h0 := (Submodule.disjoint_def.mp (T.independent_maxGenEigenspace μ)) b hbG hb'
      apply hyW
      rw [← hab, h0, add_zero]
      exact ha
    refine ⟨Fin.snoc w y, ?_, ?_, ?_⟩
    · exact linearIndependent_finSnoc.mpr ⟨hw, hyr⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [-End.mem_maxGenEigenspace] using hyG
      · simpa [-End.mem_maxGenEigenspace] using hwG i
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · have h1 : W ≤ Submodule.span ℂ ((Fin.snoc w y : Fin (k + 1) → H) '' Set.Iio (Fin.last k)) := by
          refine Submodule.span_mono ?_
          rintro _ ⟨i, _, rfl⟩
          exact ⟨i.castSucc, Fin.castSucc_lt_last i, by simp⟩
        have h2 : T y - μ • y = N y := by simp [hN]
        simpa [← hμ, h2] using h1 hNy
      · have h1 : w '' Set.Iio i ⊆ (Fin.snoc w y : Fin (k + 1) → H) '' Set.Iio i.castSucc := by
          rintro _ ⟨j, hj, rfl⟩
          exact ⟨j.castSucc, by simpa using hj, by simp⟩
        simpa using Submodule.span_mono h1 (hwT i)

lemma schur (T : End ℂ H) (k : ℕ) (z : Fin k → ℂ)
    (hz : ∀ μ, {i | z i = μ}.encard ≤ Cardinal.toENat (Module.rank ℂ (T.maxGenEigenspace μ))) :
    ∃ v : Fin k → H, Orthonormal ℂ v ∧ ∀ i, ⟪v i, T (v i)⟫_ℂ = z i := by
  obtain ⟨w, hw, -, hwT⟩ := tri T k z hz
  set g := InnerProductSpace.gramSchmidt ℂ w with hg
  set v := InnerProductSpace.gramSchmidtNormed ℂ w with hv
  have hon : Orthonormal ℂ v := InnerProductSpace.gramSchmidtNormed_orthonormal hw
  refine ⟨v, hon, fun i => ?_⟩
  set U := Submodule.span ℂ (w '' Set.Iio i) with hU
  have hUT : ∀ x ∈ U, T x ∈ U := by
    intro x hx
    have : U ≤ U.comap T := by
      conv_lhs => rw [hU]
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have h1 : T (w j) = (T (w j) - z j • w j) + z j • w j := by abel
      change T (w j) ∈ U
      rw [h1]
      refine U.add_mem (Submodule.span_mono (Set.image_mono ?_) (hwT j))
        (U.smul_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩))
      exact Set.Iio_subset_Iio (le_of_lt hj)
    exact this hx
  have hUv : U = Submodule.span ℂ (v '' Set.Iio i) := by
    rw [hv, InnerProductSpace.span_gramSchmidtNormed, InnerProductSpace.span_gramSchmidt_Iio]
  have hperp : ∀ x ∈ U, ⟪v i, x⟫_ℂ = 0 := by
    intro x hx
    rw [hUv] at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨j, hj, rfl⟩ := h
      exact hon.2 (ne_of_gt hj)
    | zero => simp
    | add x y _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
    | smul a x _ h => rw [inner_smul_right, h, mul_zero]
  have hp : w i - g i ∈ U := by
    rw [hU, ← InnerProductSpace.span_gramSchmidt_Iio ℂ w i]
    have h1 := InnerProductSpace.gramSchmidt_def'' ℂ w i
    rw [← hg] at h1 ⊢
    nth_rewrite 1 [h1]
    rw [add_sub_cancel_left]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_, rfl⟩)
    simpa using hj
  set c : ℂ := ((‖g i‖ : ℂ))⁻¹ with hc
  have hvi : v i = c • g i := rfl
  have key : T (v i) - z i • v i ∈ U := by
    have : T (v i) - z i • v i =
        c • ((T (w i) - z i • w i) - (T (w i - g i) - z i • (w i - g i))) := by
      rw [hvi, map_smul, map_sub]
      module
    rw [this]
    exact U.smul_mem _ (U.sub_mem (hwT i) (U.sub_mem (hUT _ hp) (U.smul_mem _ hp)))
  have h2 := hperp _ key
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hon.1 i] at h2
  have h3 := sub_eq_zero.mp h2
  simpa using h3

end schur

section enum

/-- A family of positive numbers with finitely many members above every positive bound can be
listed in decreasing order. -/
lemma enum {I : Type*} (f : I → ℝ) (hpos : ∀ i, 0 < f i) (hfin : ∀ t, 0 < t → {i | t ≤ f i}.Finite) :
    ∃ β : ℕ → ℝ, Antitone β ∧ (∀ n, 0 ≤ β n) ∧
      ∀ μ, 0 < μ → {n | β n = μ}.encard = {i | f i = μ}.encard := by
  classical
  set c : ℝ → ℕ := fun t => {i | t ≤ f i}.ncard with hc
  have hanti : ∀ s t, 0 < s → s ≤ t → c t ≤ c s := fun s t hs hst =>
    Set.ncard_le_ncard (fun i hi => hst.trans hi) (hfin s hs)
  have hmin : ∀ (t : ℝ) (n : ℕ), 0 < t → n < c t → ∃ i, t ≤ f i ∧ n < c (f i) := by
    intro t n ht hn
    have hne : {i | t ≤ f i}.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      simp only [hc, h, Set.ncard_empty] at hn
      omega
    obtain ⟨i, hi, him⟩ := Set.exists_min_image _ f (hfin t ht) hne
    refine ⟨i, hi, lt_of_lt_of_le hn ?_⟩
    exact Set.ncard_le_ncard (fun j hj => him j hj) (hfin _ (hpos i))
  have hmax : ∀ n, (∃ t, 0 < t ∧ n < c t) →
      ∃ m, (0 < m ∧ n < c m) ∧ ∀ t, 0 < t → n < c t → t ≤ m := by
    rintro n ⟨t0, ht0, hn0⟩
    have hF : ({i | t0 ≤ f i} ∩ {i | n < c (f i)}).Finite := (hfin t0 ht0).inter_of_left _
    obtain ⟨i0, hi0, hi0'⟩ := hmin t0 n ht0 hn0
    obtain ⟨i, hi, him⟩ := Set.exists_max_image _ f hF ⟨i0, hi0, hi0'⟩
    refine ⟨f i, ⟨hpos i, hi.2⟩, fun t ht hnt => ?_⟩
    rcases le_total t t0 with h | h
    · exact h.trans hi.1
    · obtain ⟨j, hj, hj'⟩ := hmin t n ht hnt
      exact hj.trans (him j ⟨h.trans hj, hj'⟩)
  have hex : ∀ n, ∃ m : ℝ, 0 ≤ m ∧ ∀ t, 0 < t → (t ≤ m ↔ n < c t) := by
    intro n
    by_cases h : ∃ t, 0 < t ∧ n < c t
    · obtain ⟨m, ⟨hm0, hm⟩, hm'⟩ := hmax n h
      exact ⟨m, hm0.le, fun t ht => ⟨fun htm => hm.trans_le (hanti t m ht htm), hm' t ht⟩⟩
    · refine ⟨0, le_rfl, fun t ht => ⟨fun h0 => absurd ht (not_lt.mpr h0), fun hn => ?_⟩⟩
      exact absurd ⟨t, ht, hn⟩ h
  choose β hβ0 hβ using hex
  refine ⟨β, ?_, hβ0, ?_⟩
  · intro n n' hnn
    rcases (hβ0 n').eq_or_lt with h | h
    · rw [← h]; exact hβ0 n
    · exact (hβ n _ h).mpr (lt_of_le_of_lt hnn ((hβ n' _ h).mp le_rfl))
  · intro μ hμ
    set c' := {i | μ < f i}.ncard with hc'
    have hfin' : {i | μ < f i}.Finite := (hfin μ hμ).subset fun i (hi : μ < f i) => hi.le
    have hlt : ∀ n, μ < β n ↔ n < c' := by
      intro n
      constructor
      · intro h
        refine lt_of_lt_of_le ((hβ n _ (hμ.trans h)).mp le_rfl) ?_
        exact Set.ncard_le_ncard (fun i hi => lt_of_lt_of_le h hi) hfin'
      · intro h
        have hne : {i | μ < f i}.Nonempty := by
          by_contra h0
          rw [Set.not_nonempty_iff_eq_empty] at h0
          rw [hc', h0, Set.ncard_empty] at h
          omega
        obtain ⟨i, hi, him⟩ := Set.exists_min_image _ f hfin' hne
        refine lt_of_lt_of_le (show μ < f i from hi) ((hβ n _ (hpos i)).mpr (lt_of_lt_of_le h ?_))
        exact Set.ncard_le_ncard (fun j hj => him j hj) (hfin _ (hpos i))
    have h1 : {n | β n = μ} = Set.Ico c' (c μ) := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_Ico]
      rw [← hβ n μ hμ, ← not_lt, ← hlt n, not_lt]
      constructor
      · intro h; exact ⟨h.le, h.ge⟩
      · intro h; exact le_antisymm h.1 h.2
    have h2 : {i | f i = μ} = {i | μ ≤ f i} \ {i | μ < f i} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
      constructor
      · intro h; exact ⟨h.ge, h.le⟩
      · intro h; exact le_antisymm h.2 h.1
    have h3 : {i | f i = μ}.ncard = c μ - c' := by
      have hsub : {i | μ < f i} ⊆ {i | μ ≤ f i} := fun i (hi : μ < f i) => hi.le
      rw [h2, Set.ncard_sdiff hsub hfin']
    have hf3 : {i | f i = μ}.Finite := (hfin μ hμ).subset fun i hi => (show f i = μ from hi).ge
    rw [h1, ← hf3.cast_ncard_eq, h3, ← Finset.coe_Ico, Set.encard_coe_eq_coe_finsetCard,
      Nat.card_Ico]

end enum

section spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma compact_adjoint {A : H →L[ℂ] H} (hA : IsCompactOperator A) :
    IsCompactOperator (ContinuousLinearMap.adjoint A) := by
  set S := ContinuousLinearMap.adjoint A with hS
  have hAS : IsCompactOperator (A ∘L S) := hA.comp_clm S
  have hK := hAS.isCompact_closure_image_closedBall 1
  change IsCompactOperator (S : H →ₗ[ℂ] H)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall (S : H →ₗ[ℂ] H) one_pos]
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  have hTB : TotallyBounded ((A ∘L S : H →L[ℂ] H) '' Metric.closedBall (0 : H) 1) :=
    hK.totallyBounded.subset subset_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨T, hTs, hTf, hT⟩ := Metric.finite_approx_of_totallyBounded hTB (ε ^ 2 / 2) (by positivity)
  have hTs' : ∀ y ∈ T, ∃ x, x ∈ Metric.closedBall (0 : H) 1 ∧ A (S x) = y := fun y hy => hTs hy
  choose! p hp hpT using hTs'
  refine ⟨(fun y => S (p y)) '' T, hTf.image _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hT ⟨x, hx, rfl⟩)
  refine Set.mem_iUnion₂.mpr ⟨S (p y), ⟨y, hy, rfl⟩, ?_⟩
  have hxy' : ‖A (S (x - p y))‖ < ε ^ 2 / 2 := by
    rw [Metric.mem_ball, dist_eq_norm, ← hpT y hy] at hxy
    simpa [map_sub] using hxy
  have hd : ‖x - p y‖ ≤ 2 := by
    have h1 := hp y hy
    rw [mem_closedBall_zero_iff] at h1 hx
    linarith [norm_sub_le x (p y)]
  have h1 : ‖S (x - p y)‖ ^ 2 ≤ ‖A (S (x - p y))‖ * ‖x - p y‖ := by
    have h2 : ⟪A (S (x - p y)), x - p y⟫_ℂ = ((‖S (x - p y)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← hS, inner_self_eq_norm_sq_to_K]
      simp
    have h3 := norm_inner_le_norm (𝕜 := ℂ) (A (S (x - p y))) (x - p y)
    rwa [h2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h3
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖S x - S (p y)‖ < ε
  rw [← map_sub]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  have h4 : ‖A (S (x - p y))‖ * ‖x - p y‖ ≤ ‖A (S (x - p y))‖ * 2 :=
    mul_le_mul_of_nonneg_left hd (norm_nonneg _)
  linarith

omit [CompleteSpace H] in
/-- An infinite orthonormal sequence of eigenvectors with eigenvalues at least `t` is impossible. -/
lemma finite_big {B : H →L[ℂ] H} (hB : IsCompactOperator B) {I : Type*} (f : I → ℝ) (g : I → H)
    (hg : Orthonormal ℂ g) (hBg : ∀ i, B (g i) = (f i : ℂ) • g i) (t : ℝ) (ht : 0 < t) :
    {i | t ≤ f i}.Finite := by
  by_contra hinf
  have hinf : {i | t ≤ f i}.Infinite := hinf
  let u : ℕ ↪ {i | t ≤ f i} := hinf.natEmbedding
  have hK := hB.isCompact_closure_image_closedBall 1
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun n => B (g (u n))) (fun n =>
    subset_closure ⟨g (u n), by simp [hg.1], rfl⟩)
  have hC := hlim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hC t ht
  have h1 := hN (N + 1) (Nat.le_succ N)
  have hne : ((u (φ (N + 1))).1 : I) ≠ (u (φ N)).1 := by
    intro h
    have := hφ.injective (u.injective (Subtype.ext h))
    omega
  set i : I := (u (φ (N + 1))).1 with hi
  set j : I := (u (φ N)).1 with hj
  have hti : t ≤ f i := (u (φ (N + 1))).2
  simp only [Function.comp_apply] at h1
  rw [← hi, ← hj, dist_eq_norm, hBg, hBg] at h1
  have h2 : ⟪g i, (f i : ℂ) • g i - (f j : ℂ) • g j⟫_ℂ = f i := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right, hg.2 hne,
      inner_self_eq_norm_sq_to_K, hg.1]
    simp
  have h3 := norm_inner_le_norm (𝕜 := ℂ) (g i) ((f i : ℂ) • g i - (f j : ℂ) • g j)
  rw [h2, hg.1, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ht.trans_le hti)] at h3
  linarith

/-- The self-adjoint compact operator `B` has a list of eigenvalues. -/
lemma list_exists {B : H →L[ℂ] H} (hB : IsCompactOperator B) (hs : B.IsSymmetric) :
    ∃ β, IsEigenvalueList B β := by
  set E : ℝ → Submodule ℂ H := fun μ => End.eigenspace (B : H →ₗ[ℂ] H) (μ : ℂ) with hE
  have hfd : ∀ μ : {μ : ℝ // 0 < μ}, FiniteDimensional ℂ (E μ) := fun μ =>
    ContinuousLinearMap.finite_dimensional_eigenspace hB (μ.1 : ℂ) (by exact_mod_cast μ.2.ne')
  let I := Σ μ : {μ : ℝ // 0 < μ}, Fin (finrank ℂ (E μ))
  let f : I → ℝ := fun i => i.1.1
  let g : I → H := fun i => (stdOrthonormalBasis ℂ (E i.1) i.2 : H)
  have hgE : ∀ i, g i ∈ E (f i) := fun i => (stdOrthonormalBasis ℂ (E i.1) i.2).2
  have hBg : ∀ i, B (g i) = (f i : ℂ) • g i := fun i => End.mem_eigenspace_iff.mp (hgE i)
  have hg : Orthonormal ℂ g := by
    constructor
    · intro i
      exact (stdOrthonormalBasis ℂ (E i.1)).orthonormal.1 i.2
    · rintro ⟨μ, a⟩ ⟨ν, b⟩ hne
      by_cases h : μ = ν
      · subst h
        have hab : a ≠ b := fun h => hne (by rw [h])
        exact (stdOrthonormalBasis ℂ (E μ)).orthonormal.2 hab
      · have hμν : ((μ.1 : ℝ) : ℂ) ≠ ((ν.1 : ℝ) : ℂ) := fun h' =>
          h (Subtype.ext (by exact_mod_cast h'))
        exact hs.orthogonalFamily_eigenspaces hμν ⟨_, hgE ⟨μ, a⟩⟩ ⟨_, hgE ⟨ν, b⟩⟩
  obtain ⟨β, h1, h2, h3⟩ := enum f (fun i => i.1.2) (finite_big hB f g hg hBg)
  refine ⟨β, h1, h2, fun μ hμ => ?_⟩
  rw [h3 μ hμ]
  have := hfd ⟨μ, hμ⟩
  have h4 : {i : I | f i = μ} = Set.range (fun a : Fin (finrank ℂ (E μ)) => (⟨⟨μ, hμ⟩, a⟩ : I)) := by
    ext ⟨⟨ν, hν⟩, a⟩
    constructor
    · intro h
      have h : ν = μ := h
      subst h
      exact ⟨a, rfl⟩
    · rintro ⟨b, hb⟩
      rw [← hb]
      rfl
  rw [h4, ← Set.image_univ, Function.Injective.encard_image, Set.encard_univ]
  · change _ = Cardinal.toENat (Module.rank ℂ (E μ))
    rw [← finrank_eq_rank]
    simp
  · intro a b hab
    exact eq_of_heq (Sigma.mk.inj hab).2

end spectral

section maximum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Eigenvectors belonging to the entries of an eigenvalue list. -/
lemma vectors {B : H →L[ℂ] H} (hB : IsCompactOperator B) (hs : B.IsSymmetric) {β : ℕ → ℝ}
    (hβ : IsEigenvalueList B β) :
    ∃ e : ℕ → H, (∀ i, 0 < β i → B (e i) = (β i : ℂ) • e i) ∧
      (∀ i, 0 < β i → ‖e i‖ = 1) ∧
      (∀ i j, 0 < β i → 0 < β j → i ≠ j → ⟪e i, e j⟫_ℂ = 0) ∧
      ∀ μ : ℝ, 0 < μ → End.eigenspace (B : H →ₗ[ℂ] H) (μ : ℂ) ≤
        Submodule.span ℂ (e '' {i | β i = μ}) := by
  classical
  set E : ℝ → Submodule ℂ H := fun μ => End.eigenspace (B : H →ₗ[ℂ] H) (μ : ℂ) with hE
  have h1 : ∀ μ : ℝ, ∃ f : ℕ → H, 0 < μ → (∀ i, β i = μ → f i ∈ E μ ∧ ‖f i‖ = 1) ∧
      (∀ i j, β i = μ → β j = μ → i ≠ j → ⟪f i, f j⟫_ℂ = 0) ∧
      E μ ≤ Submodule.span ℂ (f '' {i | β i = μ}) := by
    intro μ
    by_cases hμ : 0 < μ
    swap
    · exact ⟨0, fun h => absurd h hμ⟩
    have hfd : FiniteDimensional ℂ (E μ) :=
      ContinuousLinearMap.finite_dimensional_eigenspace hB (μ : ℂ) (by exact_mod_cast hμ.ne')
    have h2 := hβ.2.2 μ hμ
    change _ = Cardinal.toENat (Module.rank ℂ (E μ)) at h2
    rw [← finrank_eq_rank, map_natCast] at h2
    have hfin : {i | β i = μ}.Finite := Set.finite_of_encard_eq_coe h2
    have : Fintype {i | β i = μ} := hfin.fintype
    have hcard : Fintype.card {i | β i = μ} = Fintype.card (Fin (finrank ℂ (E μ))) := by
      rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at h2
      rw [Fintype.card_fin]
      exact_mod_cast h2
    let q := Fintype.equivOfCardEq hcard
    let b := stdOrthonormalBasis ℂ (E μ)
    let f : ℕ → H := fun i => if h : β i = μ then (b (q ⟨i, h⟩) : H) else 0
    have hf : ∀ i (h : β i = μ), f i = (b (q ⟨i, h⟩) : H) := fun i h => dif_pos h
    refine ⟨f, fun _ => ⟨fun i hi => ?_, fun i j hi hj hij => ?_, ?_⟩⟩
    · rw [hf i hi]
      exact ⟨(b _).2, b.orthonormal.1 _⟩
    · rw [hf i hi, hf j hj]
      refine b.orthonormal.2 (fun h => hij ?_)
      exact congrArg Subtype.val (q.injective h)
    · intro x hx
      have h3 := b.sum_repr ⟨x, hx⟩
      have h4 := congrArg Subtype.val h3
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h4
      rw [← h4]
      refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨(q.symm a).1, (q.symm a).2, ?_⟩
      rw [hf _ (q.symm a).2]
      simp
  choose f hf using h1
  refine ⟨fun i => f (β i) i, fun i hi => ?_, fun i hi => ((hf _ hi).1 i rfl).2, ?_, ?_⟩
  · exact End.mem_eigenspace_iff.mp ((hf _ hi).1 i rfl).1
  · intro i j hi hj hij
    by_cases h : β i = β j
    · have := (hf _ hj).2.1 i j h rfl hij
      simpa [h] using this
    · have hne : ((β i : ℝ) : ℂ) ≠ ((β j : ℝ) : ℂ) := by exact_mod_cast h
      exact hs.orthogonalFamily_eigenspaces hne ⟨_, ((hf _ hi).1 i rfl).1⟩
        ⟨_, ((hf _ hj).1 j rfl).1⟩
  · intro μ hμ
    refine ((hf μ hμ).2.2).trans (Submodule.span_mono ?_)
    rintro _ ⟨i, hi, rfl⟩
    have hi : β i = μ := hi
    exact ⟨i, hi, by simp only [hi]⟩

/-- The quadratic form of `B` is at most `t` off the eigenvectors with eigenvalue above `t`. -/
lemma quad {B : H →L[ℂ] H} (hB : IsCompactOperator B) (hs : B.IsSymmetric) {β : ℕ → ℝ}
    {e : ℕ → H} (h1 : ∀ i, 0 < β i → B (e i) = (β i : ℂ) • e i)
    (h2 : ∀ i, 0 < β i → ‖e i‖ = 1)
    (h3 : ∀ i j, 0 < β i → 0 < β j → i ≠ j → ⟪e i, e j⟫_ℂ = 0)
    (h4 : ∀ μ : ℝ, 0 < μ → End.eigenspace (B : H →ₗ[ℂ] H) (μ : ℂ) ≤
      Submodule.span ℂ (e '' {i | β i = μ}))
    (t : ℝ) (ht : 0 ≤ t) (J : Finset ℕ) (hJ : ∀ j, j ∈ J ↔ t < β j) (v : H) :
    (⟪v, B v⟫_ℂ).re ≤ t * ‖v‖ ^ 2 + ∑ j ∈ J, (β j - t) * ‖⟪e j, v⟫_ℂ‖ ^ 2 := by
  classical
  set E : ℂ → Submodule ℂ H := fun μ => End.eigenspace (B : H →ₗ[ℂ] H) μ with hE
  let C : H → H := fun x => B x - ∑ j ∈ J, ((β j - t : ℝ) : ℂ) • ⟪e j, x⟫_ℂ • e j
  have hCadd : ∀ x y, C (x + y) = C x + C y := by
    intro x y
    simp only [C, map_add, inner_add_right, add_smul, smul_add, Finset.sum_add_distrib]
    abel
  have hC0 : C 0 = 0 := by simp [C]
  have hCq : ∀ x, (⟪x, C x⟫_ℂ).re =
      (⟪x, B x⟫_ℂ).re - ∑ j ∈ J, (β j - t) * ‖⟪e j, x⟫_ℂ‖ ^ 2 := by
    intro x
    simp only [C, inner_sub_right, inner_sum, inner_smul_right, Complex.sub_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.re_ofReal_mul, ← inner_conj_symm x (e j), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  -- `C` acts on each eigenspace of `B` as a number whose real part is at most `t`.
  have hCE : ∀ μ x, x ∈ E μ → ∃ r : ℝ, r ≤ t ∧ C x = (r : ℂ) • x := by
    intro μ x hx
    have hBx : B x = μ • x := End.mem_eigenspace_iff.mp hx
    by_cases hx0 : x = 0
    · exact ⟨0, ht, by rw [hx0, hC0, smul_zero]⟩
    have hreal : (μ.re : ℂ) = μ := by
      have := hs.conj_eigenvalue_eq_self (End.hasEigenvalue_of_hasEigenvector ⟨hx, hx0⟩)
      exact Complex.conj_eq_iff_re.mp this
    have horth : ∀ j ∈ J, β j ≠ μ.re → ⟪e j, x⟫_ℂ = 0 := by
      intro j hj hne
      have hj0 := lt_of_le_of_lt ht ((hJ j).mp hj)
      have hne' : ((β j : ℝ) : ℂ) ≠ μ := by
        rw [← hreal]; exact_mod_cast hne
      exact hs.orthogonalFamily_eigenspaces hne' ⟨e j, End.mem_eigenspace_iff.mpr (h1 j hj0)⟩ ⟨x, hx⟩
    by_cases hμt : t < μ.re
    · refine ⟨t, le_rfl, ?_⟩
      have hμ0 : 0 < μ.re := lt_of_le_of_lt ht hμt
      have hxs : x ∈ Submodule.span ℂ (e '' {i | β i = μ.re}) :=
        h4 _ hμ0 (by rw [hreal]; exact hx)
      have key : ∑ j ∈ J, ((β j - t : ℝ) : ℂ) • ⟪e j, x⟫_ℂ • e j = ((μ.re - t : ℝ) : ℂ) • x := by
        clear horth hBx hx hx0
        induction hxs using Submodule.span_induction with
        | mem x h =>
          obtain ⟨i, hi, rfl⟩ := h
          have hi : β i = μ.re := hi
          have hiJ : i ∈ J := (hJ i).mpr (by rw [hi]; exact hμt)
          have hi0 : 0 < β i := by rw [hi]; exact hμ0
          rw [Finset.sum_eq_single_of_mem i hiJ]
          · rw [inner_self_eq_norm_sq_to_K, h2 i hi0, hi]; simp
          · intro j hj hji
            rw [h3 j i (lt_of_le_of_lt ht ((hJ j).mp hj)) hi0 hji, zero_smul, smul_zero]
        | zero => simp
        | add x y _ _ hx hy =>
          simp only [inner_add_right, add_smul, smul_add, Finset.sum_add_distrib, hx, hy]
        | smul a x _ hx =>
          have : ∀ j, ((β j - t : ℝ) : ℂ) • ⟪e j, a • x⟫_ℂ • e j =
              a • (((β j - t : ℝ) : ℂ) • ⟪e j, x⟫_ℂ • e j) := by
            intro j
            rw [inner_smul_right]
            module
          simp only [this]
          rw [← Finset.smul_sum, hx, smul_comm]
      change B x - _ = _
      rw [key, hBx, ← sub_smul]
      congr 1
      nth_rewrite 1 [← hreal]
      push_cast
      ring
    · refine ⟨μ.re, not_lt.mp hμt, ?_⟩
      change B x - _ = _
      rw [Finset.sum_eq_zero, sub_zero, hBx, hreal]
      intro j hj
      rw [horth j hj (fun h => hμt (h ▸ (hJ j).mp hj)), zero_smul, smul_zero]
  -- hence the claim holds on the algebraic sum of the eigenspaces
  have hsum : ∀ x ∈ ⨆ μ, E μ, (⟪x, C x⟫_ℂ).re ≤ t * ‖x‖ ^ 2 := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := (Submodule.mem_iSup_iff_exists_finsupp E x).mp hx
    choose r hr hrC using fun μ => hCE μ (p μ) (hp μ)
    have hort : ∀ μ ν, μ ≠ ν → ⟪p μ, p ν⟫_ℂ = 0 := fun μ ν h =>
      hs.orthogonalFamily_eigenspaces h ⟨_, hp μ⟩ ⟨_, hp ν⟩
    have hx' : x = ∑ μ ∈ p.support, p μ := hpx.symm
    have hCx : C x = ∑ μ ∈ p.support, (r μ : ℂ) • p μ := by
      have h5 : C (∑ μ ∈ p.support, p μ) = ∑ μ ∈ p.support, C (p μ) :=
        map_sum (AddMonoidHom.mk' C hCadd) _ _
      rw [hx', h5]
      exact Finset.sum_congr rfl fun μ _ => hrC μ
    have h6 : (⟪x, C x⟫_ℂ).re = ∑ μ ∈ p.support, r μ * ‖p μ‖ ^ 2 := by
      rw [hCx, hx', sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rw [inner_sum, Finset.sum_eq_single_of_mem μ hμ, inner_smul_right, Complex.re_ofReal_mul,
        inner_self_eq_norm_sq_to_K]
      · norm_cast
      · intro ν _ hν
        rw [inner_smul_right, hort μ ν hν.symm, mul_zero]
    have h7 : ‖x‖ ^ 2 = ∑ μ ∈ p.support, ‖p μ‖ ^ 2 := by
      have h8 : (⟪x, x⟫_ℂ).re = ∑ μ ∈ p.support, ‖p μ‖ ^ 2 := by
        rw [hx', sum_inner, Complex.re_sum]
        refine Finset.sum_congr rfl fun μ hμ => ?_
        rw [inner_sum, Finset.sum_eq_single_of_mem μ hμ, inner_self_eq_norm_sq_to_K]
        · norm_cast
        · intro ν _ hν
          exact hort μ ν hν.symm
      rw [← h8, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [h6, h7, Finset.mul_sum]
    exact Finset.sum_le_sum fun μ _ => mul_le_mul_of_nonneg_right (hr μ) (by positivity)
  have hdense : Dense ((⨆ μ, E μ : Submodule ℂ H) : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
    exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hB hs
  have hcl : IsClosed {x : H |
      (⟪x, B x⟫_ℂ).re ≤ t * ‖x‖ ^ 2 + ∑ j ∈ J, (β j - t) * ‖⟪e j, x⟫_ℂ‖ ^ 2} := by
    refine isClosed_le ?_ ?_
    · exact Complex.continuous_re.comp (continuous_id.inner B.continuous)
    · fun_prop
  refine hdense.induction (P := fun x => (⟪x, B x⟫_ℂ).re ≤
    t * ‖x‖ ^ 2 + ∑ j ∈ J, (β j - t) * ‖⟪e j, x⟫_ℂ‖ ^ 2) (fun x hx => ?_) hcl v
  have := hsum x hx
  rw [hCq] at this
  linarith

/-- Ky Fan's maximum principle, upper bound. -/
lemma kyfan {B : H →L[ℂ] H} (hB : IsCompactOperator B) (hs : B.IsSymmetric) {β : ℕ → ℝ}
    (hβ : IsEigenvalueList B β) {ι : Type*} [Fintype ι] (v : ι → H) (hv : Orthonormal ℂ v) :
    ∑ i, (⟪v i, B (v i)⟫_ℂ).re ≤ ∑ j ∈ Finset.range (Fintype.card ι), β j := by
  classical
  obtain ⟨e, h1, h2, h3, h4⟩ := vectors hB hs hβ
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hk | hk
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hk
    simp
  set k := Fintype.card ι with hkdef
  set t := β (k - 1) with ht
  have ht0 : 0 ≤ t := hβ.2.1 _
  set J := (Finset.range k).filter fun j => t < β j with hJdef
  have hJ : ∀ j, j ∈ J ↔ t < β j := by
    intro j
    rw [hJdef, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    by_contra hj
    exact absurd (hβ.1 (show k - 1 ≤ j by omega)) (not_le.mpr h)
  have h5 : ∑ i, (⟪v i, B (v i)⟫_ℂ).re ≤
      ∑ i, (t + ∑ j ∈ J, (β j - t) * ‖⟪e j, v i⟫_ℂ‖ ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := quad hB hs h1 h2 h3 h4 t ht0 J hJ (v i)
    rwa [hv.1 i, one_pow, mul_one] at this
  refine h5.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have h6 : ∀ j ∈ J, ∑ i, (β j - t) * ‖⟪e j, v i⟫_ℂ‖ ^ 2 ≤ β j - t := by
    intro j hj
    have hjt := (hJ j).mp hj
    rw [← Finset.mul_sum]
    have h7 := hv.sum_inner_products_le (x := e j) (s := Finset.univ)
    rw [h2 j (lt_of_le_of_lt ht0 hjt), one_pow] at h7
    have h8 : ∑ i, ‖⟪e j, v i⟫_ℂ‖ ^ 2 ≤ 1 := by
      simpa only [norm_inner_symm] using h7
    calc (β j - t) * ∑ i, ‖⟪e j, v i⟫_ℂ‖ ^ 2 ≤ (β j - t) * 1 :=
          mul_le_mul_of_nonneg_left h8 (by linarith)
      _ = β j - t := mul_one _
  have h9 : ∑ j ∈ J, (β j - t) = ∑ j ∈ Finset.range k, (β j - t) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjJ => ?_
    have h10 : β j ≤ t := not_lt.mp fun h => hjJ ((hJ j).mpr h)
    have h11 : t ≤ β j := hβ.1 (by have := Finset.mem_range.mp hj; omega)
    linarith
  have h12 := Finset.sum_le_sum h6
  rw [h9, Finset.sum_sub_distrib] at h12
  simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, ← hkdef] at h12 ⊢
  linarith

end maximum

section conclusion
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma part_symm (A : H →L[ℂ] H) : (selfAdjointPart A).IsSymmetric := by
  intro x y
  change ⟪(1 / 2 : ℂ) • (A x + ContinuousLinearMap.adjoint A x), y⟫_ℂ =
    ⟪x, (1 / 2 : ℂ) • (A y + ContinuousLinearMap.adjoint A y)⟫_ℂ
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, add_comm,
    map_div₀, map_one, map_ofNat]

lemma part_compact {A : H →L[ℂ] H} (hA : IsCompactOperator A) :
    IsCompactOperator (selfAdjointPart A) :=
  (hA.add (compact_adjoint hA)).smul (1 / 2 : ℂ)

lemma part_re (A : H →L[ℂ] H) (x : H) : (⟪x, selfAdjointPart A x⟫_ℂ).re = (⟪x, A x⟫_ℂ).re := by
  change (⟪x, (1 / 2 : ℂ) • (A x + ContinuousLinearMap.adjoint A x)⟫_ℂ).re = _
  rw [inner_smul_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (A x) x, Complex.add_conj]
  rw [show (1 / 2 : ℂ) * ((2 * (⟪x, A x⟫_ℂ).re : ℝ) : ℂ) = ((⟪x, A x⟫_ℂ).re : ℂ) by
    push_cast; ring, Complex.ofReal_re]

lemma list_le {B : H →L[ℂ] H} (hB : IsCompactOperator B) (hs : B.IsSymmetric) {β γ : ℕ → ℝ}
    (hβ : IsEigenvalueList B β) (hγ : IsEigenvalueList B γ) (k : ℕ) :
    ∑ j ∈ Finset.range k, γ j ≤ ∑ j ∈ Finset.range k, β j := by
  classical
  obtain ⟨e, h1, h2, h3, -⟩ := vectors hB hs hγ
  set J := (Finset.range k).filter fun j => 0 < γ j with hJ
  have hJ0 : ∀ j : J, 0 < γ j := fun j => (Finset.mem_filter.mp j.2).2
  have h4 := kyfan hB hs hβ (fun j : J => e j)
    ⟨fun j => h2 _ (hJ0 j), fun i j hij => h3 _ _ (hJ0 i) (hJ0 j) (fun h => hij (Subtype.ext h))⟩
  have h5 : ∑ j ∈ Finset.range k, γ j = ∑ j : J, (⟪e j, B (e j)⟫_ℂ).re := by
    have h6 : ∀ j : J, (⟪e j, B (e j)⟫_ℂ).re = γ j := by
      intro j
      rw [h1 _ (hJ0 j), inner_smul_right, inner_self_eq_norm_sq_to_K, h2 _ (hJ0 j)]
      simp
    simp only [h6]
    rw [Finset.sum_coe_sort J γ]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjJ => ?_).symm
    refine le_antisymm (not_lt.mp fun h => hjJ (Finset.mem_filter.mpr ⟨hj, h⟩)) (hγ.2.1 j)
  rw [h5]
  refine h4.trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hβ.2.1 j
  refine Finset.range_mono ?_
  rw [Fintype.card_coe]
  exact (Finset.card_filter_le _ _).trans (Finset.card_range k).le

lemma list_unique {B : H →L[ℂ] H} (hB : IsCompactOperator B) (hs : B.IsSymmetric) {β γ : ℕ → ℝ}
    (hβ : IsEigenvalueList B β) (hγ : IsEigenvalueList B γ) : γ = β := by
  have h : ∀ k, ∑ j ∈ Finset.range k, γ j = ∑ j ∈ Finset.range k, β j := fun k =>
    le_antisymm (list_le hB hs hβ hγ k) (list_le hB hs hγ hβ k)
  funext n
  have h1 := h (n + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, h n] at h1
  linarith

lemma finite_case {A : H →L[ℂ] H} (hA : IsCompactOperator A) {β : ℕ → ℝ}
    (hβ : IsEigenvalueList (selfAdjointPart A) β) (k : ℕ) (z : Fin k → ℂ)
    (hz : IsEigenvalueFamily A z) : ∑ i, (z i).re ≤ ∑ i ∈ Finset.range k, β i := by
  obtain ⟨v, hv, hvz⟩ := schur (A : H →ₗ[ℂ] H) k z hz
  have h1 := kyfan (part_compact hA) (part_symm A) hβ v hv
  rw [Fintype.card_fin] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h1
  rw [part_re, ← hvz i]
  rfl

lemma infinite_case {A : H →L[ℂ] H} (hA : IsCompactOperator A) {β : ℕ → ℝ}
    (hβ : IsEigenvalueList (selfAdjointPart A) β) (ι : Type) (z : ι → ℂ)
    (hz : IsEigenvalueFamily A z) :
    ∑' i, ENNReal.ofReal (z i).re ≤ ∑' i, ENNReal.ofReal (β i) := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  set J := s.filter fun i => 0 < (z i).re with hJ
  have h1 : ∑ i ∈ s, ENNReal.ofReal (z i).re = ∑ i ∈ J, ENNReal.ofReal (z i).re := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjJ => ?_).symm
    exact ENNReal.ofReal_of_nonpos (not_lt.mp fun h => hjJ (Finset.mem_filter.mpr ⟨hj, h⟩))
  rw [h1, ← ENNReal.ofReal_sum_of_nonneg fun i hi => (Finset.mem_filter.mp hi).2.le]
  let q := J.equivFin.symm
  have h2 : ∑ i ∈ J, (z i).re = ∑ a : Fin J.card, (z (q a)).re := by
    rw [← Finset.sum_coe_sort J fun i => (z i).re]
    exact (Equiv.sum_comp q fun i : J => (z i).re).symm
  have h3 := finite_case hA hβ J.card (fun a => z (q a)) (fun μ => by
    refine le_trans ?_ (hz μ)
    have hinj : Function.Injective fun a => ((q a : J) : ι) :=
      Subtype.val_injective.comp q.injective
    rw [← hinj.encard_image]
    refine Set.encard_le_encard ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ha)
  rw [h2]
  refine (ENNReal.ofReal_le_ofReal h3).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hβ.2.1 i]
  exact ENNReal.sum_le_tsum _

end conclusion

section volterra

open Set Filter Topology

/-- Lebesgue measure on [0,1]. -/
noncomputable abbrev ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- The indicator function of (0,x] in L²[0,1]. -/
noncomputable def chi (x : ℝ) : L2 :=
  indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := x)) (measure_ne_top ν _) (1 : ℂ)

lemma chi_inner (x : ℝ) (f : L2) : ⟪chi x, f⟫_ℂ = ∫ t in Ioc 0 x, f t ∂ν :=
  L2.inner_indicatorConstLp_one _ _ f

lemma chi_inner_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (f : L2) :
    ⟪chi x, f⟫_ℂ = ∫ t in (0 : ℝ)..x, f t := by
  rw [chi_inner, intervalIntegral.integral_of_le hx.1, Measure.restrict_restrict measurableSet_Ioc]
  congr 2
  exact inter_eq_left.mpr fun t ht => ⟨ht.1.le, ht.2.trans hx.2⟩

lemma chi_chi {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ⟪chi x, chi y⟫_ℂ = ((min x y : ℝ) : ℂ) := by
  unfold chi
  rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one]
  congr 1
  rw [measureReal_def, Ioc_inter_Ioc, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (fun t ht => ?_), Real.volume_Ioc]
  · rw [max_self, sub_zero, ENNReal.toReal_ofReal (le_min hx.1 hy.1)]
    rfl
  · rw [max_self] at ht
    exact ⟨ht.1.le, ht.2.trans ((min_le_left _ _).trans hx.2)⟩

lemma chi_sub {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖chi x - chi y‖ ^ 2 = |x - y| := by
  have h : ((‖chi x - chi y‖ ^ 2 : ℝ) : ℂ) = ((|x - y| : ℝ) : ℂ) := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (chi x - chi y)
    have h2 : ((‖chi x - chi y‖ ^ 2 : ℝ) : ℂ) = ⟪chi x - chi y, chi x - chi y⟫_ℂ := by
      rw [h1]; push_cast; rfl
    rw [h2, inner_sub_left, inner_sub_right, inner_sub_right, chi_chi hx hx, chi_chi hx hy,
      chi_chi hy hx, chi_chi hy hy]
    norm_cast
    rcases le_total x y with h | h
    · rw [min_self, min_self, min_eq_left h, min_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [min_self, min_self, min_eq_right h, min_eq_left h, abs_of_nonneg (by linarith)]; ring
  exact_mod_cast h

lemma chi_norm_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ‖chi x‖ ≤ 1 := by
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (chi x)
  rw [chi_chi hx hx, min_self] at h1
  have h2 : ‖chi x‖ ^ 2 = x := by
    have : ((‖chi x‖ ^ 2 : ℝ) : ℂ) = (x : ℂ) := by rw [h1]; push_cast; rfl
    exact_mod_cast this
  have h3 := hx.2
  nlinarith [norm_nonneg (chi x)]

lemma chi_cont : ContinuousOn chi (Icc 0 1) := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun y : ℝ => Real.sqrt |y - x|) (𝓝[Icc 0 1] x) (𝓝 0) := by
    have : Continuous fun y : ℝ => Real.sqrt |y - x| := by fun_prop
    have h2 := (this.tendsto x).mono_left (nhdsWithin_le_nhds (s := Icc (0 : ℝ) 1))
    simpa using h2
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [← chi_sub hy hx, Real.sqrt_sq (norm_nonneg _)]

/-- The primitive of `f` as a function on [0,1], extended by constants. -/
noncomputable def prim (f : L2) : ℝ → ℂ := fun x => ⟪chi (projIcc 0 1 zero_le_one x), f⟫_ℂ

lemma chi_proj_cont : Continuous fun x : ℝ => chi (projIcc 0 1 zero_le_one x) :=
  chi_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x => (projIcc 0 1 _ x).2

lemma prim_cont (f : L2) : Continuous (prim f) := chi_proj_cont.inner continuous_const

lemma prim_eq (f : L2) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : prim f x = ∫ t in (0 : ℝ)..x, f t := by
  unfold prim
  rw [projIcc_of_mem _ hx]
  exact chi_inner_eq hx f

lemma prim_le (f : L2) (x : ℝ) : ‖prim f x‖ ≤ ‖f‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  calc _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (chi_norm_le (projIcc 0 1 _ x).2) (norm_nonneg _)
    _ = _ := one_mul _

lemma bdd_mem {g : ℝ → ℂ} (hg : Continuous g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) : MemLp g 2 ν :=
  MemLp.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)

lemma bdd_norm {f : L2} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ᵐ x ∂ν, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  refine (Lp.norm_le_of_ae_bound hC0 hC).trans (le_of_eq ?_)
  have : measureUnivNNReal ν = 1 := by
    rw [← NNReal.coe_inj]
    simp [measureUnivNNReal]
  rw [this]
  simp

/-- The Volterra operator. -/
noncomputable def V : L2 →L[ℂ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun f => (bdd_mem (prim_cont f) ‖f‖ (prim_le f)).toLp
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        congr 1
        funext x
        exact inner_add_right _ _ _
      map_smul' := fun a f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        congr 1
        funext x
        exact inner_smul_right _ _ _ } 1 (fun f => by
      rw [one_mul]
      refine bdd_norm (norm_nonneg _) ?_
      filter_upwards [(bdd_mem (prim_cont f) ‖f‖ (prim_le f)).coeFn_toLp] with x hx
      change ‖((bdd_mem (prim_cont f) ‖f‖ (prim_le f)).toLp : L2) x‖ ≤ _
      rw [hx]
      exact prim_le f x)

lemma V_prim (f : L2) : V f =ᵐ[ν] prim f := (bdd_mem (prim_cont f) ‖f‖ (prim_le f)).coeFn_toLp

lemma V_ae (f : L2) : V f =ᵐ[ν] fun x => ∫ t in (0 : ℝ)..x, f t := by
  filter_upwards [V_prim f, ae_restrict_mem measurableSet_Icc] with x hx hx1
  rw [hx, prim_eq f hx1]

open BoundedContinuousFunction in
lemma V_compact : IsCompactOperator V := by
  let I := Icc (0 : ℝ) 1
  let R : L2 → (I →ᵇ ℂ) := fun f =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => prim f x, (prim_cont f).comp continuous_subtype_val⟩
  have hR : ∀ f x, R f x = prim f x := fun f x => rfl
  have hTB : TotallyBounded (R '' Metric.closedBall 0 1) := by
    refine (arzela_ascoli (Metric.closedBall (0 : ℂ) 1) (isCompact_closedBall _ _)
      (R '' Metric.closedBall 0 1) ?_ ?_).totallyBounded.subset subset_closure
    · rintro _ x ⟨f, hf, rfl⟩
      rw [mem_closedBall_zero_iff] at hf ⊢
      exact (prim_le f x).trans hf
    · refine Metric.equicontinuous_of_continuity_modulus (fun r => Real.sqrt r) ?_ _ ?_
      · have := Real.continuous_sqrt.tendsto 0
        rwa [Real.sqrt_zero] at this
      · rintro x y ⟨_, f, hf, rfl⟩
        rw [mem_closedBall_zero_iff] at hf
        change dist (prim f x) (prim f y) ≤ _
        unfold prim
        rw [projIcc_of_mem _ x.2, projIcc_of_mem _ y.2, dist_eq_norm, ← inner_sub_left]
        refine (norm_inner_le_norm _ _).trans ?_
        have h1 : ‖chi x - chi y‖ = Real.sqrt (dist x y) := by
          rw [Subtype.dist_eq, Real.dist_eq, ← chi_sub x.2 y.2, Real.sqrt_sq (norm_nonneg _)]
        rw [h1]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hf
  change IsCompactOperator (V : L2 →ₗ[ℂ] L2)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall (V : L2 →ₗ[ℂ] L2) one_pos]
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨T, hTs, hTf, hT⟩ := Metric.finite_approx_of_totallyBounded hTB (ε / 2) (by positivity)
  have hTs' : ∀ y ∈ T, ∃ f, f ∈ Metric.closedBall (0 : L2) 1 ∧ R f = y := fun y hy => hTs hy
  choose! p hp hpT using hTs'
  refine ⟨(fun y => V (p y)) '' T, hTf.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨y, hy, hfy⟩ := mem_iUnion₂.mp (hT ⟨f, hf, rfl⟩)
  refine mem_iUnion₂.mpr ⟨V (p y), ⟨y, hy, rfl⟩, ?_⟩
  rw [Metric.mem_ball, ← hpT y hy] at hfy
  rw [Metric.mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt (bdd_norm (C := ε / 2) (by positivity) ?_) (half_lt_self hε)
  filter_upwards [Lp.coeFn_sub (V f) (V (p y)), V_prim f, V_prim (p y),
    ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 hx
  change ‖(V f - V (p y) : L2) x‖ ≤ _
  rw [h1, Pi.sub_apply, h2, h3, ← dist_eq_norm]
  exact (BoundedContinuousFunction.dist_coe_le_dist (f := R f) (g := R (p y)) ⟨x, hx⟩).trans hfy.le

lemma V_eig (μ : ℂ) (hμ : μ ≠ 0) : ¬ End.HasEigenvalue (V : L2 →ₗ[ℂ] L2) μ := by
  intro h
  obtain ⟨f, hf, hf0⟩ := h.exists_hasEigenvector
  have hVf : V f = μ • f := End.mem_eigenspace_iff.mp hf
  apply hf0
  have h1 : f =ᵐ[ν] fun x => μ⁻¹ * prim f x := by
    have h2 := Lp.coeFn_smul μ f
    rw [← hVf] at h2
    filter_upwards [h2, V_prim f] with x h3 h4
    rw [← h4, h3, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hμ]
  have h2 : ∀ x ∈ Icc (0 : ℝ) 1, prim f x = ∫ t in (0 : ℝ)..x, μ⁻¹ * prim f t := by
    intro x hx
    rw [prim_eq f hx, intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
    refine integral_congr_ae ?_
    refine ae_restrict_of_ae_restrict_of_subset ?_ h1
    exact fun t ht => ⟨ht.1.le, ht.2.trans hx.2⟩
  have hc : Continuous fun t => μ⁻¹ * prim f t := continuous_const.mul (prim_cont f)
  set h : ℝ → ℂ := fun x => ∫ t in (0 : ℝ)..x, μ⁻¹ * prim f t with hh
  have hd : ∀ x, HasDerivAt h (μ⁻¹ * prim f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (-(μ⁻¹ * x)))
      (Complex.exp (-(μ⁻¹ * x)) * (-(μ⁻¹ * 1))) x := fun x =>
    (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul μ⁻¹).neg).cexp
  have hzero : ∀ x ∈ Icc (0 : ℝ) 1, h x = 0 := by
    intro x hx
    have h3 := constant_of_has_deriv_right_zero
      (f := fun x : ℝ => h x * Complex.exp (-(μ⁻¹ * x))) (a := 0) (b := 1)
      (fun x _ => ((hd x).mul (he x)).continuousAt.continuousWithinAt) (fun x hx => by
        have h4 := ((hd x).mul (he x)).hasDerivWithinAt (s := Ici x)
        have h5 : h x = prim f x := (h2 x ⟨hx.1, hx.2.le⟩).symm
        refine h4.congr_deriv ?_
        rw [h5]
        ring) x hx
    have h0 : h 0 = 0 := by simp [hh]
    simp only [h0, zero_mul] at h3
    exact (mul_eq_zero.mp h3).resolve_right (Complex.exp_ne_zero _)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [h1, ae_restrict_mem measurableSet_Icc] with x h3 hx
  rw [h3, h2 x hx]
  change μ⁻¹ * h x = 0
  rw [hzero x hx, mul_zero]

/-- The constant function 1. -/
noncomputable def one : L2 := chi 1

lemma one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

lemma one_one : ⟪one, one⟫_ℂ = 1 := by
  unfold one
  rw [chi_chi one_mem one_mem, min_self, Complex.ofReal_one]

lemma ae_ne (a : ℝ) : ∀ᵐ x ∂ν, x ≠ a := by
  rw [ae_iff]
  simp

lemma one_inner (f : L2) : ⟪one, f⟫_ℂ = ∫ t, f t ∂ν := by
  unfold one
  rw [chi_inner]
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  filter_upwards [ae_ne 0, ae_restrict_mem measurableSet_Icc] with t h1 h2 h3
  exact absurd ⟨lt_of_le_of_ne h2.1 h1.symm, h2.2⟩ h3

lemma V_ind (f : L2) : V f =ᵐ[ν] fun x => ∫ t, (Ioc 0 x).indicator f t ∂ν := by
  filter_upwards [V_prim f, ae_restrict_mem measurableSet_Icc] with x hx hx1
  rw [hx, integral_indicator measurableSet_Ioc, ← chi_inner]
  unfold prim
  rw [projIcc_of_mem _ hx1]

lemma l2_int (f : L2) : Integrable f ν := (Lp.memLp f).integrable (by norm_num)

lemma conj_int (f : L2) : Integrable (fun t => (starRingEnd ℂ) (f t)) ν := by
  have h := Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp (l2_int f)
  exact h

/-- Integration by parts: `V + V*` is the projection onto the constants. -/
lemma V_parts (f g : L2) : ⟪V f, g⟫_ℂ + ⟪f, V g⟫_ℂ = ⟪f, one⟫_ℂ * ⟪one, g⟫_ℂ := by
  set b : ℝ × ℝ → ℂ := fun z => g z.1 * (starRingEnd ℂ) (f z.2) with hb
  have hbi : Integrable b (ν.prod ν) := (l2_int g).mul_prod (conj_int f)
  set S1 : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.2 ≤ z.1} with hS1
  set S2 : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 ≤ z.2} with hS2
  have hm1 : MeasurableSet S1 :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hm2 : MeasurableSet S2 :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  have h1 : ⟪V f, g⟫_ℂ = ∫ z, S1.indicator b z ∂(ν.prod ν) := by
    rw [integral_prod _ (hbi.indicator hm1), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [V_ind f] with x hx
    rw [hx, RCLike.inner_apply, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Ioc 0 x
    · have : (x, t) ∈ S1 := ht
      simp only [indicator_of_mem ht, indicator_of_mem this, hb]
    · have : (x, t) ∉ S1 := ht
      simp only [indicator_of_notMem ht, indicator_of_notMem this, map_zero, mul_zero]
  have h2 : ⟪f, V g⟫_ℂ = ∫ z, S2.indicator b z ∂(ν.prod ν) := by
    rw [integral_prod_symm _ (hbi.indicator hm2), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [V_ind g] with t ht
    rw [ht, RCLike.inner_apply, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Ioc 0 t
    · have : (x, t) ∈ S2 := hx
      simp only [indicator_of_mem hx, indicator_of_mem this, hb]
    · have : (x, t) ∉ S2 := hx
      simp only [indicator_of_notMem hx, indicator_of_notMem this, zero_mul]
  have h3 : ∫ z, (S1.indicator b z + S2.indicator b z) ∂(ν.prod ν) =
      ∫ x, ∫ t, g x * (starRingEnd ℂ) (f t) ∂ν ∂ν := by
    refine (integral_prod _ ((hbi.indicator hm1).add (hbi.indicator hm2))).trans ?_
    refine integral_congr_ae ?_
    filter_upwards [ae_ne 0, ae_restrict_mem measurableSet_Icc] with x hx0 hx
    refine integral_congr_ae ?_
    filter_upwards [ae_ne 0, ae_ne x, ae_restrict_mem measurableSet_Icc] with t ht0 htx ht
    have hx0' := lt_of_le_of_ne hx.1 hx0.symm
    have ht0' := lt_of_le_of_ne ht.1 ht0.symm
    change S1.indicator b (x, t) + S2.indicator b (x, t) = _
    rcases lt_or_gt_of_ne htx with h | h
    · have m1 : (x, t) ∈ S1 := ⟨ht0', h.le⟩
      have m2 : (x, t) ∉ S2 := fun h' => absurd h'.2 (not_le.mpr h)
      simp only [indicator_of_mem m1, indicator_of_notMem m2, add_zero, hb]
    · have m1 : (x, t) ∉ S1 := fun h' => absurd h'.2 (not_le.mpr h)
      have m2 : (x, t) ∈ S2 := ⟨hx0', h.le⟩
      simp only [indicator_of_notMem m1, indicator_of_mem m2, zero_add, hb]
  rw [h1, h2, ← integral_add (hbi.indicator hm1) (hbi.indicator hm2), h3]
  simp only [integral_const_mul, integral_mul_const]
  rw [← inner_conj_symm f one, one_inner f, one_inner g, integral_conj, mul_comm]

lemma V_part (f : L2) : selfAdjointPart V f = ((1 / 2 : ℂ) * ⟪one, f⟫_ℂ) • one := by
  refine ext_inner_left ℂ fun g => ?_
  change ⟪g, (1 / 2 : ℂ) • (V f + ContinuousLinearMap.adjoint V f)⟫_ℂ = _
  rw [inner_smul_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right, add_comm,
    V_parts, inner_smul_right]
  ring

lemma one_ne : one ≠ 0 := by
  intro h
  have := one_one
  rw [h, inner_zero_left] at this
  exact zero_ne_one this

lemma half_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num

lemma part_apply_of_eig {μ : ℂ} {f : L2} (hf : selfAdjointPart V f = μ • f) (hμ : μ ≠ 0) :
    f ∈ Submodule.span ℂ {one} := by
  rw [V_part] at hf
  rw [Submodule.mem_span_singleton]
  refine ⟨μ⁻¹ * ((1 / 2 : ℂ) * ⟪one, f⟫_ℂ), ?_⟩
  rw [mul_smul, hf, inv_smul_smul₀ hμ]

lemma eig_value {μ : ℂ} {f : L2} (hf : selfAdjointPart V f = μ • f) (hf0 : f ≠ 0) (hμ : μ ≠ 0) :
    μ = 1 / 2 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (part_apply_of_eig hf hμ)
  have h1 := congrArg (fun x => ⟪one, x⟫_ℂ) hf
  simp only [V_part, inner_smul_right, one_one, mul_one] at h1
  have hc : c ≠ 0 := fun h => hf0 (by rw [h, zero_smul])
  exact (mul_right_cancel₀ hc h1).symm

lemma part_one : selfAdjointPart V one = (1 / 2 : ℂ) • one := by
  rw [V_part, one_one, mul_one]

lemma part_eig (μ : ℂ) : End.HasEigenvalue (selfAdjointPart V : L2 →ₗ[ℂ] L2) μ ↔
    μ = 0 ∨ μ = 1 / 2 := by
  constructor
  · intro h
    obtain ⟨f, hf, hf0⟩ := h.exists_hasEigenvector
    have hf' : selfAdjointPart V f = μ • f := End.mem_eigenspace_iff.mp hf
    by_cases hμ : μ = 0
    · exact Or.inl hμ
    · exact Or.inr (eig_value hf' hf0 hμ)
  · rintro (rfl | rfl)
    · refine End.hasEigenvalue_of_hasEigenvector
        (x := chi (1 / 2) - (1 / 2 : ℂ) • one) ⟨End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · change selfAdjointPart V _ = _
        rw [V_part, inner_sub_right, inner_smul_right, one_one]
        have : ⟪one, chi (1 / 2)⟫_ℂ = 1 / 2 := by
          unfold one
          rw [chi_chi one_mem half_mem, min_eq_right (by norm_num)]
          norm_num
        rw [this]
        simp
      · intro h
        have h1 : chi (1 / 2) = (1 / 2 : ℂ) • one := sub_eq_zero.mp h
        have h2 := chi_chi half_mem half_mem
        rw [h1, inner_smul_left, inner_smul_right, one_one, min_self, map_div₀, map_one,
          map_ofNat] at h2
        norm_num at h2
    · exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr part_one, one_ne⟩

lemma part_list : IsEigenvalueList (selfAdjointPart V) (fun i => if i = 0 then 1 / 2 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp [hi, hj]
      · simp [hi, hj]
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  · intro i
    change (0 : ℝ) ≤ if i = 0 then 1 / 2 else 0
    split_ifs <;> norm_num
  · intro μ hμ
    by_cases h : μ = 1 / 2
    · have h1 : {i : ℕ | (if i = 0 then (1 / 2 : ℝ) else 0) = μ} = {0} := by
        ext i
        simp only [mem_ofPred_eq, mem_singleton_iff]
        by_cases hi : i = 0
        · simp [hi, h]
        · simp [hi, h]
      have h2 : End.eigenspace (selfAdjointPart V : L2 →ₗ[ℂ] L2) (μ : ℂ) =
          Submodule.span ℂ {one} := by
        apply le_antisymm
        · intro f hf
          exact part_apply_of_eig (End.mem_eigenspace_iff.mp hf) (by exact_mod_cast hμ.ne')
        · rw [Submodule.span_singleton_le_iff_mem, End.mem_eigenspace_iff, h]
          change selfAdjointPart V one = _
          rw [part_one]
          push_cast
          rfl
      rw [h1, h2, encard_singleton, ← finrank_eq_rank, finrank_span_singleton one_ne]
      simp
    · have h1 : {i : ℕ | (if i = 0 then (1 / 2 : ℝ) else 0) = μ} = ∅ := by
        ext i
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        by_cases hi : i = 0
        · rw [if_pos hi]
          exact fun h' => h h'.symm
        · rw [if_neg hi]
          exact hμ.ne
      have h2 : End.eigenspace (selfAdjointPart V : L2 →ₗ[ℂ] L2) (μ : ℂ) = ⊥ := by
        by_contra hne
        rcases (part_eig (μ : ℂ)).mp hne with h' | h'
        · exact hμ.ne' (by exact_mod_cast h')
        · exact h (by
            have : (μ : ℂ) = ((1 / 2 : ℝ) : ℂ) := by rw [h']; push_cast; rfl
            exact_mod_cast this)
      rw [h1, h2, encard_empty, rank_bot, map_zero]

end volterra

end OMA.P_mo_301063_c2

open OMA.P_mo_301063_c2

theorem OMA.solution : type_of% @OMA.S_mo_301063_c2.main := by
  refine ⟨?_, V, V_compact, V_ae, V_eig, part_eig, part_list⟩
  intro H _ _ _ A hA
  refine ⟨?_, fun β hβ => ⟨finite_case hA hβ, infinite_case hA hβ⟩⟩
  obtain ⟨β, hβ⟩ := list_exists (part_compact hA) (part_symm A)
  exact ⟨β, hβ, fun γ hγ => list_unique (part_compact hA) (part_symm A) hβ hγ⟩
