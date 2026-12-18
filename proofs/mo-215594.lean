import OMAStatements.S_mo_215594

open OMA.S_mo_215594
open Filter

namespace OMA_mo_215594

-- ============================================================================
-- Section 1: Real ultralimits
-- ============================================================================

private lemma isUltralim_ultralimReal (ω : Ultrafilter ℕ) (a : ℕ → ℝ)
    (hbd : ∃ C : ℝ, ∀ i, |a i| ≤ C) :
    IsUltralim ω a (ultralimReal ω a) := by
  rcases hbd with ⟨C, hC⟩
  let S : Set ℝ := {t : ℝ | {i : ℕ | t ≤ a i} ∈ (ω : Filter ℕ)}
  have hne : S.Nonempty := by
    refine ⟨-C, ?_⟩
    have huniv : {i : ℕ | -C ≤ a i} = Set.univ := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (abs_le.mp (hC i)).1
    show {i : ℕ | -C ≤ a i} ∈ (ω : Filter ℕ)
    rw [huniv]; exact Filter.univ_mem
  have hbdd : BddAbove S := by
    refine ⟨C, fun t ht => ?_⟩
    by_contra hgt
    push Not at hgt
    have hempty : {i : ℕ | t ≤ a i} = ∅ := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt (abs_le.mp (hC i)).2 hgt
    change {i : ℕ | t ≤ a i} ∈ (ω : Filter ℕ) at ht
    rw [hempty] at ht
    exact ω.empty_notMem ht
  intro ε hε
  have hlt : ultralimReal ω a - ε / 2 < sSup S := by
    dsimp only [ultralimReal]; linarith
  rcases exists_lt_of_lt_csSup hne hlt with ⟨t, htS, hlt_t⟩
  have hlow : {i : ℕ | ultralimReal ω a - ε < a i} ∈ (ω : Filter ℕ) := by
    refine Filter.mem_of_superset htS (fun i hi => ?_)
    simp only [Set.mem_ofPred_eq] at hi ⊢
    linarith
  have hnot_hi : ultralimReal ω a + ε / 2 ∉ S := by
    intro hmem
    have hle : ultralimReal ω a + ε / 2 ≤ sSup S := le_csSup hbdd hmem
    dsimp only [ultralimReal] at hle
    linarith
  have hhi_compl : {i : ℕ | ultralimReal ω a + ε / 2 ≤ a i}ᶜ ∈ (ω : Filter ℕ) :=
    Ultrafilter.compl_mem_iff_notMem.mpr hnot_hi
  have hhi : {i : ℕ | a i < ultralimReal ω a + ε} ∈ (ω : Filter ℕ) := by
    refine Filter.mem_of_superset hhi_compl (fun i hi => ?_)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hi ⊢
    linarith
  refine Filter.mem_of_superset (Filter.inter_mem hlow hhi) (fun i hi => ?_)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hi ⊢
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

private lemma isUltralim_unique (ω : Ultrafilter ℕ) (a : ℕ → ℝ) {L₁ L₂ : ℝ}
    (h1 : IsUltralim ω a L₁) (h2 : IsUltralim ω a L₂) : L₁ = L₂ := by
  by_contra hne
  have hpos : 0 < |L₁ - L₂| / 2 := by positivity
  have hinter := Filter.inter_mem (h1 _ hpos) (h2 _ hpos)
  have hempty : {i : ℕ | |a i - L₁| < |L₁ - L₂| / 2} ∩ {i : ℕ | |a i - L₂| < |L₁ - L₂| / 2} = ∅ := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro ha1 ha2
    have htri : |L₁ - L₂| ≤ |a i - L₁| + |a i - L₂| := by
      have : L₁ - L₂ = -(a i - L₁) + (a i - L₂) := by ring
      rw [this]
      calc |-(a i - L₁) + (a i - L₂)| ≤ |-(a i - L₁)| + |a i - L₂| := abs_add_le _ _
        _ = |a i - L₁| + |a i - L₂| := by rw [abs_neg]
    linarith
  rw [hempty] at hinter
  exact ω.empty_notMem hinter

private lemma isUltralim_const (ω : Ultrafilter ℕ) (c : ℝ) : IsUltralim ω (fun _ => c) c := by
  intro ε hε
  have huniv : {i : ℕ | |c - c| < ε} = Set.univ := by
    ext i; simp [hε]
  rw [huniv]; exact Filter.univ_mem

private lemma isUltralim_le_of_eventually_le (ω : Ultrafilter ℕ) (a : ℕ → ℝ) {L c : ℝ}
    (hL : IsUltralim ω a L) (hle : {i : ℕ | a i ≤ c} ∈ (ω : Filter ℕ)) : L ≤ c := by
  by_contra hgt
  push Not at hgt
  have hpos : 0 < L - c := by linarith
  have hinter := Filter.inter_mem (hL _ hpos) hle
  have hempty : {i : ℕ | |a i - L| < L - c} ∩ {i : ℕ | a i ≤ c} = ∅ := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro ha1 ha2
    have := (abs_lt.mp ha1).1
    linarith
  rw [hempty] at hinter
  exact ω.empty_notMem hinter

-- ============================================================================
-- Section 2: Ultralimit metric space
-- ============================================================================

private lemma boundedSeq_dist_bdd {M : ℕ → Type*} [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (x y : BoundedSeq M p) : ∃ C : ℝ, ∀ i, |dist (x.1 i) (y.1 i)| ≤ C := by
  rcases x.2 with ⟨Cx, hCx⟩
  rcases y.2 with ⟨Cy, hCy⟩
  refine ⟨Cx + Cy, fun i => ?_⟩
  rw [abs_of_nonneg dist_nonneg]
  calc dist (x.1 i) (y.1 i) ≤ dist (x.1 i) (p i) + dist (p i) (y.1 i) := dist_triangle _ _ _
    _ = dist (x.1 i) (p i) + dist (y.1 i) (p i) := by rw [dist_comm (p i)]
    _ ≤ Cx + Cy := add_le_add (hCx i) (hCy i)

private lemma ultralimRel_refl {M : ℕ → Type*} [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) (x : BoundedSeq M p) : UltralimRel M p ω x x := by
  simpa [UltralimRel] using isUltralim_const ω 0

private lemma ultralimRel_symm {M : ℕ → Type*} [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) {x y : BoundedSeq M p} (h : UltralimRel M p ω x y) :
    UltralimRel M p ω y x := by
  intro ε hε
  simpa [dist_comm] using h ε hε

private lemma ultralimRel_trans {M : ℕ → Type*} [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) {x y z : BoundedSeq M p}
    (h1 : UltralimRel M p ω x y) (h2 : UltralimRel M p ω y z) :
    UltralimRel M p ω x z := by
  intro ε hε
  have hpos : 0 < ε / 2 := by linarith
  refine Filter.mem_of_superset (Filter.inter_mem (h1 _ hpos) (h2 _ hpos)) (fun i hi => ?_)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, sub_zero, abs_of_nonneg dist_nonneg] at hi ⊢
  calc dist (x.1 i) (z.1 i) ≤ dist (x.1 i) (y.1 i) + dist (y.1 i) (z.1 i) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hi.1 hi.2
    _ = ε := add_halves ε

private lemma ultralimRel_of_quot_eq {M : ℕ → Type*} [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) {x y : BoundedSeq M p}
    (h : Quot.mk (UltralimRel M p ω) x = Quot.mk (UltralimRel M p ω) y) :
    UltralimRel M p ω x y := by
  let s : Setoid (BoundedSeq M p) :=
    ⟨UltralimRel M p ω, ⟨ultralimRel_refl p ω, ultralimRel_symm p ω, ultralimRel_trans p ω⟩⟩
  exact Quotient.exact (s := s) (show Quotient.mk s x = Quotient.mk s y from h)

private lemma isUltralim_dist_congr {M : ℕ → Type*} [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) {x x' y y' : BoundedSeq M p} {L : ℝ}
    (hx : UltralimRel M p ω x x') (hy : UltralimRel M p ω y y')
    (hL : IsUltralim ω (fun i => dist (x.1 i) (y.1 i)) L) :
    IsUltralim ω (fun i => dist (x'.1 i) (y'.1 i)) L := by
  intro ε hε
  have hpos : 0 < ε / 3 := by linarith
  refine Filter.mem_of_superset
    (Filter.inter_mem (Filter.inter_mem (hx _ hpos) (hy _ hpos)) (hL _ hpos)) (fun i hi => ?_)
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, sub_zero, abs_of_nonneg dist_nonneg] at hi ⊢
  have h1 : dist (x'.1 i) (y'.1 i) ≤ dist (x'.1 i) (x.1 i) + dist (x.1 i) (y.1 i) + dist (y.1 i) (y'.1 i) := by
    linarith [dist_triangle (x'.1 i) (x.1 i) (y'.1 i), dist_triangle (x.1 i) (y.1 i) (y'.1 i)]
  have h2 : dist (x.1 i) (y.1 i) ≤ dist (x.1 i) (x'.1 i) + dist (x'.1 i) (y'.1 i) + dist (y'.1 i) (y.1 i) := by
    linarith [dist_triangle (x.1 i) (x'.1 i) (y.1 i), dist_triangle (x'.1 i) (y'.1 i) (y.1 i)]
  rw [dist_comm (x'.1 i) (x.1 i)] at h1
  rw [dist_comm (y'.1 i) (y.1 i)] at h2
  have hL' := abs_lt.mp hi.2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma isUltralim_ultralimDist {M : ℕ → Type*} [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) (x y : BoundedSeq M p) :
    IsUltralim ω (fun i => dist (x.1 i) (y.1 i))
      (ultralimDist M p ω (Quot.mk _ x) (Quot.mk _ y)) := by
  have hraw : IsUltralim ω (fun i => dist ((Quot.out (Quot.mk (UltralimRel M p ω) x)).1 i)
      ((Quot.out (Quot.mk (UltralimRel M p ω) y)).1 i))
      (ultralimDist M p ω (Quot.mk _ x) (Quot.mk _ y)) :=
    isUltralim_ultralimReal ω _ (boundedSeq_dist_bdd p _ _)
  have hx : UltralimRel M p ω (Quot.out (Quot.mk (UltralimRel M p ω) x)) x :=
    ultralimRel_of_quot_eq p ω (Quot.out_eq _)
  have hy : UltralimRel M p ω (Quot.out (Quot.mk (UltralimRel M p ω) y)) y :=
    ultralimRel_of_quot_eq p ω (Quot.out_eq _)
  exact isUltralim_dist_congr p ω hx hy hraw

private lemma isMetricOn_ultralimDist {M : ℕ → Type*} [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) : IsMetricOn (ultralimDist M p ω) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hx : x = Quot.mk (UltralimRel M p ω) (Quot.out x) := (Quot.out_eq x).symm
    have hL := isUltralim_ultralimDist p ω (Quot.out x) (Quot.out x)
    rw [← hx] at hL
    have h0 : IsUltralim ω (fun i => dist ((Quot.out x).1 i) ((Quot.out x).1 i)) 0 := by
      simpa using isUltralim_const ω 0
    exact isUltralim_unique ω _ hL h0
  · intro x y
    rcases Quot.exists_rep x with ⟨x, rfl⟩
    rcases Quot.exists_rep y with ⟨y, rfl⟩
    have hL : IsUltralim ω (fun i => dist (x.1 i) (y.1 i)) (ultralimDist M p ω (Quot.mk _ x) (Quot.mk _ y)) :=
      isUltralim_ultralimDist p ω x y
    by_contra hneg
    push Not at hneg
    have hpos : 0 < -ultralimDist M p ω (Quot.mk _ x) (Quot.mk _ y) := by linarith
    have hmem := hL _ hpos
    have hempty : {i : ℕ | |dist (x.1 i) (y.1 i) - ultralimDist M p ω (Quot.mk _ x) (Quot.mk _ y)| <
        -ultralimDist M p ω (Quot.mk _ x) (Quot.mk _ y)} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hd : 0 ≤ dist (x.1 i) (y.1 i) := dist_nonneg
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [hempty] at hmem
    exact ω.empty_notMem hmem
  · intro x y
    rcases Quot.exists_rep x with ⟨x, rfl⟩
    rcases Quot.exists_rep y with ⟨y, rfl⟩
    have h1 := isUltralim_ultralimDist p ω x y
    have h2 : IsUltralim ω (fun i => dist (x.1 i) (y.1 i)) (ultralimDist M p ω (Quot.mk _ y) (Quot.mk _ x)) := by
      simpa [dist_comm] using isUltralim_ultralimDist p ω y x
    exact isUltralim_unique ω _ h1 h2
  · intro x y z
    rcases Quot.exists_rep x with ⟨x, rfl⟩
    rcases Quot.exists_rep y with ⟨y, rfl⟩
    rcases Quot.exists_rep z with ⟨z, rfl⟩
    have hxy := isUltralim_ultralimDist p ω x y
    have hyz := isUltralim_ultralimDist p ω y z
    have hxz := isUltralim_ultralimDist p ω x z
    by_contra hgt
    push Not at hgt
    let ε := (ultralimDist M p ω (Quot.mk _ x) (Quot.mk _ z) -
        (ultralimDist M p ω (Quot.mk _ x) (Quot.mk _ y) + ultralimDist M p ω (Quot.mk _ y) (Quot.mk _ z))) / 3
    have hpos : 0 < ε := by dsimp only [ε]; linarith
    have hinter := Filter.inter_mem (Filter.inter_mem (hxy ε hpos) (hyz ε hpos)) (hxz ε hpos)
    have hempty : ({i : ℕ | |dist (x.1 i) (y.1 i) - ultralimDist M p ω (Quot.mk _ x) (Quot.mk _ y)| < ε} ∩
        {i : ℕ | |dist (y.1 i) (z.1 i) - ultralimDist M p ω (Quot.mk _ y) (Quot.mk _ z)| < ε}) ∩
        {i : ℕ | |dist (x.1 i) (z.1 i) - ultralimDist M p ω (Quot.mk _ x) (Quot.mk _ z)| < ε} = ∅ := by
      ext i
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro ⟨h1, h2⟩ h3
      have htri := dist_triangle (x.1 i) (y.1 i) (z.1 i)
      have := (abs_lt.mp h1).2
      have := (abs_lt.mp h2).2
      have := (abs_lt.mp h3).1
      dsimp only [ε] at *; linarith
    rw [hempty] at hinter
    exact ω.empty_notMem hinter
  · intro x y h0
    rcases Quot.exists_rep x with ⟨x, rfl⟩
    rcases Quot.exists_rep y with ⟨y, rfl⟩
    have hL : IsUltralim ω (fun i => dist (x.1 i) (y.1 i)) 0 := by
      simpa [h0] using isUltralim_ultralimDist p ω x y
    exact Quot.sound hL

-- ============================================================================
-- Section 3: Ultrafilter finite-union / infinity helpers
-- ============================================================================

private lemma ultrafilter_mem_fin_iUnion {α : Type*} (ω : Ultrafilter α) {N : ℕ}
    (S : Fin N → Set α) (h : (⋃ j, S j) ∈ (ω : Filter α)) :
    ∃ j : Fin N, S j ∈ (ω : Filter α) := by
  induction N with
  | zero =>
    have hempty : (⋃ j : Fin 0, S j) = ∅ := by ext a; simp
    rw [hempty] at h
    exact absurd h ω.empty_notMem
  | succ N ih =>
    have hsplit : (⋃ j : Fin (N + 1), S j) = S 0 ∪ ⋃ j : Fin N, S j.succ := by
      ext a
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨j, hj⟩
        refine Fin.cases ?_ ?_ j hj
        · intro h0; exact Or.inl h0
        · intro k hk; exact Or.inr ⟨k, hk⟩
      · rintro (h0 | ⟨k, hk⟩)
        · exact ⟨0, h0⟩
        · exact ⟨k.succ, hk⟩
    rw [hsplit] at h
    rcases Ultrafilter.union_mem_iff.mp h with h0 | hrest
    · exact ⟨0, h0⟩
    · rcases ih (fun j => S j.succ) hrest with ⟨k, hk⟩
      exact ⟨k.succ, hk⟩

private lemma ultrafilter_mem_fin_iInter {α : Type*} (ω : Ultrafilter α) {N : ℕ}
    (S : Fin N → Set α) (h : ∀ j, S j ∈ (ω : Filter α)) :
    (⋂ j, S j) ∈ (ω : Filter α) := by
  induction N with
  | zero =>
    have huniv : (⋂ j : Fin 0, S j) = Set.univ := by ext a; simp
    rw [huniv]; exact Filter.univ_mem
  | succ N ih =>
    have hsplit : (⋂ j : Fin (N + 1), S j) = S 0 ∩ ⋂ j : Fin N, S j.succ := by
      ext a
      simp only [Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro ha; exact ⟨ha 0, fun j => ha j.succ⟩
      · rintro ⟨h0, hrest⟩ j
        exact Fin.cases h0 hrest j
    rw [hsplit]
    exact Filter.inter_mem (h 0) (ih (fun j => S j.succ) (fun j => h j.succ))

private lemma exists_gt_of_nonPrincipal {ω : Ultrafilter ℕ} (hnp : IsNonPrincipal ω)
    {A : Set ℕ} (hA : A ∈ (ω : Filter ℕ)) (m : ℕ) : ∃ n ∈ A, m < n := by
  have hfin : {k : ℕ | k ≤ m} ∉ (ω : Filter ℕ) := by
    induction m with
    | zero =>
      have h0 : {k : ℕ | k ≤ 0} = {0} := by ext k; simp
      rw [h0]; exact hnp 0
    | succ m ih =>
      have hsplit : {k : ℕ | k ≤ m + 1} = {k : ℕ | k ≤ m} ∪ {m + 1} := by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; omega
      rw [hsplit]
      intro hmem
      rcases Ultrafilter.union_mem_iff.mp hmem with h1 | h2
      · exact ih h1
      · exact hnp (m + 1) h2
  have hgt : {k : ℕ | m < k} ∈ (ω : Filter ℕ) := by
    have hcompl : {k : ℕ | k ≤ m}ᶜ = {k : ℕ | m < k} := by
      ext k; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [← hcompl]
    exact Ultrafilter.compl_mem_iff_notMem.mpr hfin
  have hinter := Filter.inter_mem hA hgt
  by_contra hnone
  push Not at hnone
  have hempty : A ∩ {k : ℕ | m < k} = ∅ := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    exact hnone k
  rw [hempty] at hinter
  exact ω.empty_notMem hinter

-- ============================================================================
-- Section 4: Pointed GH approximation on a large ω-set & subsequence
-- ============================================================================

private lemma exists_omega_approx_set {M : ℕ → Type*} [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) (hutb : UniformlyTotallyBoundedBalls M p)
    (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε) :
    {i : ℕ | ∃ f : M i → UltralimSpace M p ω,
      IsPointedEpsApprox (ultralimDist M p ω) (p i) (ultralimBasepoint M p ω) R ε f} ∈ (ω : Filter ℕ) := by
  classical
  let dX := ultralimDist M p ω
  let pX := ultralimBasepoint M p ω
  have hmet := isMetricOn_ultralimDist p ω
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  rcases hutb R hR δ hδ with ⟨N, hnet⟩
  choose c hc_ball hc_cover using hnet
  -- Define the ultralimit points q j for each j : Fin N
  let qSeq : Fin N → BoundedSeq M p := fun j => ⟨fun i => c i j, R, fun i => hc_ball i j⟩
  let q : Fin N → UltralimSpace M p ω := fun j => Quot.mk (UltralimRel M p ω) (qSeq j)
  -- For each pair (j1, j2), the set of i where dist(c i j1, c i j2) is within δ of dX(q j1, q j2) is in ω
  have hpair_mem : ∀ j₁ j₂ : Fin N,
      {i : ℕ | |dist (c i j₁) (c i j₂) - dX (q j₁) (q j₂)| < δ} ∈ (ω : Filter ℕ) :=
    fun j₁ j₂ => isUltralim_ultralimDist p ω (qSeq j₁) (qSeq j₂) δ hδ
  have hbase_mem : ∀ j : Fin N,
      {i : ℕ | |dist (c i j) (p i) - dX (q j) pX| < δ} ∈ (ω : Filter ℕ) :=
    fun j => isUltralim_ultralimDist p ω (qSeq j) ⟨p, 0, fun i => (dist_self (p i)).le⟩ δ hδ
  let A_pair : Set ℕ := ⋂ j₁ : Fin N, ⋂ j₂ : Fin N, {i : ℕ | |dist (c i j₁) (c i j₂) - dX (q j₁) (q j₂)| < δ}
  let A_base : Set ℕ := ⋂ j : Fin N, {i : ℕ | |dist (c i j) (p i) - dX (q j) pX| < δ}
  have hA_pair : A_pair ∈ (ω : Filter ℕ) :=
    ultrafilter_mem_fin_iInter ω _ (fun j₁ => ultrafilter_mem_fin_iInter ω _ (fun j₂ => hpair_mem j₁ j₂))
  have hA_base : A_base ∈ (ω : Filter ℕ) :=
    ultrafilter_mem_fin_iInter ω _ hbase_mem
  refine Filter.mem_of_superset (Filter.inter_mem hA_pair hA_base) (fun i hi => ?_)
  have hi_pair : ∀ j₁ j₂ : Fin N, |dist (c i j₁) (c i j₂) - dX (q j₁) (q j₂)| < δ := by
    intro j₁ j₂
    have := hi.1
    simp only [A_pair, Set.mem_iInter, Set.mem_ofPred_eq] at this
    exact this j₁ j₂
  have hi_base : ∀ j : Fin N, |dist (c i j) (p i) - dX (q j) pX| < δ := by
    intro j
    have := hi.2
    simp only [A_base, Set.mem_iInter, Set.mem_ofPred_eq] at this
    exact this j
  -- Define f : M i → UltralimSpace M p ω
  let f : M i → UltralimSpace M p ω := fun x =>
    if x = p i then pX
    else if hx : dist x (p i) ≤ R then q (Classical.choose (hc_cover i x hx))
    else pX
  refine ⟨f, ?_, ?_, ?_⟩
  · -- f (p i) = pX
    simp [f]; rfl
  · -- Distortion on B(p i, R)
    intro x y hx hy
    by_cases hxp : x = p i
    · by_cases hyp : y = p i
      · subst hxp; subst hyp
        simp [f, hmet.1, dist_self]; linarith
      · subst hxp
        have hfy : f y = q (Classical.choose (hc_cover i y hy)) := by simp [f, hyp, hy]
        have hfx : f (p i) = pX := by simp [f]
        rw [hfx, hfy]
        let jy := Classical.choose (hc_cover i y hy)
        have hjy : dist y (c i jy) ≤ δ := Classical.choose_spec (hc_cover i y hy)
        have h1 : |dX (q jy) pX - dist (c i jy) (p i)| < δ := by
          rw [abs_sub_comm]; exact hi_base jy
        have h2 : |dist (c i jy) (p i) - dist y (p i)| ≤ δ := by
          rw [abs_sub_le_iff]
          constructor
          · linarith [dist_triangle (c i jy) y (p i), dist_comm (c i jy) y]
          · linarith [dist_triangle y (c i jy) (p i)]
        rw [hmet.2.2.1 pX (q jy), dist_comm (p i) y]
        have htri : |dX (q jy) pX - dist y (p i)| ≤ |dX (q jy) pX - dist (c i jy) (p i)| + |dist (c i jy) (p i) - dist y (p i)| := by
          have : dX (q jy) pX - dist y (p i) = (dX (q jy) pX - dist (c i jy) (p i)) + (dist (c i jy) (p i) - dist y (p i)) := by ring
          rw [this]; exact abs_add_le _ _
        dsimp [δ] at h1 h2 ⊢; linarith
    · by_cases hyp : y = p i
      · subst hyp
        have hfx : f x = q (Classical.choose (hc_cover i x hx)) := by simp [f, hxp, hx]
        have hfy : f (p i) = pX := by simp [f]
        rw [hfx, hfy]
        let jx := Classical.choose (hc_cover i x hx)
        have hjx : dist x (c i jx) ≤ δ := Classical.choose_spec (hc_cover i x hx)
        have h1 : |dX (q jx) pX - dist (c i jx) (p i)| < δ := by
          rw [abs_sub_comm]; exact hi_base jx
        have h2 : |dist (c i jx) (p i) - dist x (p i)| ≤ δ := by
          rw [abs_sub_le_iff]
          constructor
          · linarith [dist_triangle (c i jx) x (p i), dist_comm (c i jx) x]
          · linarith [dist_triangle x (c i jx) (p i)]
        have htri : |dX (q jx) pX - dist x (p i)| ≤ |dX (q jx) pX - dist (c i jx) (p i)| + |dist (c i jx) (p i) - dist x (p i)| := by
          have : dX (q jx) pX - dist x (p i) = (dX (q jx) pX - dist (c i jx) (p i)) + (dist (c i jx) (p i) - dist x (p i)) := by ring
          rw [this]; exact abs_add_le _ _
        dsimp [δ] at h1 h2 ⊢; linarith
      · have hfx : f x = q (Classical.choose (hc_cover i x hx)) := by simp [f, hxp, hx]
        have hfy : f y = q (Classical.choose (hc_cover i y hy)) := by simp [f, hyp, hy]
        rw [hfx, hfy]
        let jx := Classical.choose (hc_cover i x hx)
        let jy := Classical.choose (hc_cover i y hy)
        have hjx : dist x (c i jx) ≤ δ := Classical.choose_spec (hc_cover i x hx)
        have hjy : dist y (c i jy) ≤ δ := Classical.choose_spec (hc_cover i y hy)
        have h1 : |dX (q jx) (q jy) - dist (c i jx) (c i jy)| < δ := by
          rw [abs_sub_comm]; exact hi_pair jx jy
        have h2 : |dist (c i jx) (c i jy) - dist x y| ≤ 2 * δ := by
          rw [abs_sub_le_iff]
          constructor
          · have := dist_triangle (c i jx) x (c i jy)
            have := dist_triangle x y (c i jy)
            rw [dist_comm (c i jx) x] at *
            linarith
          · have := dist_triangle x (c i jx) y
            have := dist_triangle (c i jx) (c i jy) y
            rw [dist_comm (c i jy) y] at *
            linarith
        have htri : |dX (q jx) (q jy) - dist x y| ≤
            |dX (q jx) (q jy) - dist (c i jx) (c i jy)| + |dist (c i jx) (c i jy) - dist x y| := by
          have : dX (q jx) (q jy) - dist x y =
              (dX (q jx) (q jy) - dist (c i jx) (c i jy)) + (dist (c i jx) (c i jy) - dist x y) := by ring
          rw [this]; exact abs_add_le _ _
        dsimp [δ] at h1 h2 ⊢; linarith
  · -- Surjectivity onto B(pX, R - ε)
    intro z hz
    rcases Quot.exists_rep z with ⟨y, rfl⟩
    have hL_base : IsUltralim ω (fun m => dist (y.1 m) (p m)) (dX (Quot.mk _ y) pX) :=
      isUltralim_ultralimDist p ω y ⟨p, 0, fun m => (dist_self (p m)).le⟩
    have hball_mem : {m : ℕ | dist (y.1 m) (p m) ≤ R} ∈ (ω : Filter ℕ) := by
      refine Filter.mem_of_superset (hL_base ε hε) (fun m hm => ?_)
      simp only [Set.mem_ofPred_eq] at hm ⊢
      have := (abs_lt.mp hm).2
      linarith
    have hcover_union : {m : ℕ | dist (y.1 m) (p m) ≤ R} ⊆ ⋃ j : Fin N, {m : ℕ | dist (y.1 m) (c m j) ≤ δ} := by
      intro m hm
      rcases hc_cover m (y.1 m) hm with ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    have hunion_mem : (⋃ j : Fin N, {m : ℕ | dist (y.1 m) (c m j) ≤ δ}) ∈ (ω : Filter ℕ) :=
      Filter.mem_of_superset hball_mem hcover_union
    rcases ultrafilter_mem_fin_iUnion ω _ hunion_mem with ⟨j₀, hj₀⟩
    have hz_qj0 : dX (Quot.mk _ y) (q j₀) ≤ δ := by
      have hL : IsUltralim ω (fun m => dist (y.1 m) (c m j₀)) (dX (Quot.mk _ y) (q j₀)) :=
        isUltralim_ultralimDist p ω y (qSeq j₀)
      exact isUltralim_le_of_eventually_le ω _ hL hj₀
    refine ⟨c i j₀, hc_ball i j₀, ?_⟩
    by_cases hcp : c i j₀ = p i
    · have hfc : f (c i j₀) = pX := by simp [f, hcp]
      rw [hfc]
      have hqb : dX (q j₀) pX < δ := by
        have h1 := hi_base j₀
        rw [hcp, dist_self, zero_sub, abs_neg, abs_of_nonneg (hmet.2.1 _ _)] at h1
        exact h1
      have htri := hmet.2.2.2.1 (Quot.mk _ y) (q j₀) pX
      dsimp [δ] at hz_qj0 hqb ⊢; linarith
    · have hfc : f (c i j₀) = q (Classical.choose (hc_cover i (c i j₀) (hc_ball i j₀))) := by
        simp [f, hcp, hc_ball i j₀]
      rw [hfc]
      let j₁ := Classical.choose (hc_cover i (c i j₀) (hc_ball i j₀))
      have hj₁ : dist (c i j₀) (c i j₁) ≤ δ := Classical.choose_spec (hc_cover i (c i j₀) (hc_ball i j₀))
      have hpair := hi_pair j₀ j₁
      have hq01 : dX (q j₀) (q j₁) ≤ 2 * δ := by
        have := (abs_lt.mp hpair).1
        linarith
      have htri := hmet.2.2.2.1 (Quot.mk _ y) (q j₀) (q j₁)
      dsimp [δ] at hz_qj0 hq01 ⊢; linarith

private lemma part2_and_3 {M : ℕ → Type*} [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) (hnp : IsNonPrincipal ω) (hutb : UniformlyTotallyBoundedBalls M p) :
    ∃ n : ℕ → ℕ,
      PointedGHConverges M p (ultralimDist M p ω) (ultralimBasepoint M p ω) n ∧
      Set.range n ∉ (ω : Filter ℕ) := by
  -- For each pair (r, s) : ℕ × ℕ, let A r s be the ω-set of indices admitting a (1/(s+1))-approx at scale (r+1).
  let A : ℕ → ℕ → Set ℕ := fun r s =>
    {i : ℕ | ∃ f : M i → UltralimSpace M p ω,
      IsPointedEpsApprox (ultralimDist M p ω) (p i) (ultralimBasepoint M p ω) ((r : ℝ) + 1) (1 / ((s : ℝ) + 1)) f}
  have hA : ∀ r s : ℕ, A r s ∈ (ω : Filter ℕ) := fun r s =>
    exists_omega_approx_set p ω hutb ((r : ℝ) + 1) (1 / ((s : ℝ) + 1)) (by positivity) (by positivity)
  -- Define B k = ⋂ r ≤ k, ⋂ s ≤ k, A r s ∈ ω
  let B : ℕ → Set ℕ := fun k =>
    ⋂ r : Fin (k + 1), ⋂ s : Fin (k + 1), A r.1 s.1
  have hB : ∀ k : ℕ, B k ∈ (ω : Filter ℕ) := fun k =>
    ultrafilter_mem_fin_iInter ω _ (fun r => ultrafilter_mem_fin_iInter ω _ (fun s => hA r.1 s.1))
  -- Build a strictly increasing sequence m : ℕ → ℕ with m k ∈ B k
  have hm_ex : ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ k, m k ∈ B k := by
    let step : ∀ k : ℕ, ℕ → ℕ := fun k prev =>
      Classical.choose (exists_gt_of_nonPrincipal hnp (hB k) prev)
    let m : ℕ → ℕ := Nat.rec (Classical.choose (exists_gt_of_nonPrincipal hnp (hB 0) 0))
      (fun k prev => step (k + 1) prev)
    have hm_gt : ∀ k, m k < m (k + 1) := fun k =>
      (Classical.choose_spec (exists_gt_of_nonPrincipal hnp (hB (k + 1)) (m k))).2
    have hm_B : ∀ k, m k ∈ B k := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (exists_gt_of_nonPrincipal hnp (hB 0) 0)).1
      | succ k => exact (Classical.choose_spec (exists_gt_of_nonPrincipal hnp (hB (k + 1)) (m k))).1
    exact ⟨m, strictMono_nat_of_lt_succ hm_gt, hm_B⟩
  rcases hm_ex with ⟨m, hm_mono, hm_B⟩
  -- Helper: any strictly increasing subsequence n with ∀ k, k ≤ g k and n k = m (g k) converges!
  have hconv : ∀ (g : ℕ → ℕ), StrictMono g → (∀ k, k ≤ g k) →
      PointedGHConverges M p (ultralimDist M p ω) (ultralimBasepoint M p ω) (fun k => m (g k)) := by
    intro g hg_mono hg_le
    refine ⟨hm_mono.comp hg_mono, fun R hR ε hε => ?_⟩
    -- Pick r with R ≤ r + 1 and s with 1 / (s + 1) ≤ ε — wait: we need exact R and ε!
    -- Instead, let's check: does `IsPointedEpsApprox` at scale `r + 1` with `1 / (s + 1)` give it at `R, ε`?
    -- NO! `R` must be exact or we can prove: if `R ≤ r + 1` and `1 / (s + 1) ≤ ε / 2` and `R` is bounded...
    -- WAIT: in `IsPointedEpsApprox`, `∀ q, dX q x₀ ≤ R - ε → ∃ x, dist x y₀ ≤ R ∧ dX q (f x) ≤ ε`!
    -- If `f` is an `ε'`-approx at scale `R'`, we get `dist x y₀ ≤ R'`, which might exceed `R` if `R' > R`!
    -- Instead, if we just take `R' = R`? No, `R` is arbitrary real!
    -- How to get `dist x y₀ ≤ R` from `dX q x₀ ≤ R - ε`?
    -- By the distortion bound on `B(y₀, R')` (with `R' ≥ R`), if `dist x y₀ ≤ R'` and `dX q (f x) ≤ ε'`,
    -- then `dist x y₀ ≤ dX (f x) x₀ + ε' ≤ dX (f x) q + dX q x₀ + ε' ≤ ε' + (R - ε) + ε' = R - ε + 2 * ε' ≤ R`
    -- whenever `2 * ε' ≤ ε`!!
    -- GENIUS!!
    obtain ⟨r, hr⟩ := exists_nat_gt R
    obtain ⟨s, hs⟩ := exists_nat_gt (2 / ε)
    let K := max r s
    refine ⟨K, fun k hk => ?_⟩
    have hgk : K ≤ g k := le_trans hk (hg_le k)
    have hmem : m (g k) ∈ A r s := by
      have := hm_B (g k)
      simp only [B, Set.mem_iInter] at this
      exact this ⟨r, by omega⟩ ⟨s, by omega⟩
    rcases hmem with ⟨f, hf1, hf2, hf3⟩
    have hR_le : R ≤ (r : ℝ) + 1 := by linarith
    have hε'_le : 1 / ((s : ℝ) + 1) ≤ ε / 2 := by
      have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ hs1 (by norm_num : (0 : ℝ) < 2)]
      have h1 : 2 / ε < (s : ℝ) := hs
      have h2 : 2 < (s : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      linarith
    have hε'_pos : (0 : ℝ) < 1 / ((s : ℝ) + 1) := by positivity
    refine ⟨f, hf1, ?_, ?_⟩
    · intro x y hx hy
      exact le_trans (hf2 x y (le_trans hx hR_le) (le_trans hy hR_le)) (by linarith)
    · intro q hq
      have hq' : ultralimDist M p ω q (ultralimBasepoint M p ω) ≤ ((r : ℝ) + 1) - 1 / ((s : ℝ) + 1) := by
        linarith
      rcases hf3 q hq' with ⟨x, hxR', hqx⟩
      have hmet := isMetricOn_ultralimDist p ω
      have hdist_x : dist x (p (m (g k))) ≤ R := by
        have hdist_fx := hf2 x (p (m (g k))) hxR' (by rw [dist_self]; positivity)
        rw [hf1] at hdist_fx
        have h1 := (abs_le.mp hdist_fx).1
        have h2 := hmet.2.2.2.1 (f x) q (ultralimBasepoint M p ω)
        rw [hmet.2.2.1 (f x) q] at h2
        linarith
      exact ⟨x, hdist_x, by linarith⟩
  -- Split m into even and odd subsequences!
  let nEven : ℕ → ℕ := fun k => m (2 * k)
  let nOdd : ℕ → ℕ := fun k => m (2 * k + 1)
  have hEven_conv : PointedGHConverges M p (ultralimDist M p ω) (ultralimBasepoint M p ω) nEven :=
    hconv (fun k => 2 * k) (fun a b h => by dsimp only; omega) (fun k => by omega)
  have hOdd_conv : PointedGHConverges M p (ultralimDist M p ω) (ultralimBasepoint M p ω) nOdd :=
    hconv (fun k => 2 * k + 1) (fun a b h => by dsimp only; omega) (fun k => by omega)
  by_cases hmem : Set.range nEven ∈ (ω : Filter ℕ)
  · refine ⟨nOdd, hOdd_conv, fun hodd => ?_⟩
    have hinter := Filter.inter_mem hmem hodd
    have hempty : Set.range nEven ∩ Set.range nOdd = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨a, rfl⟩ ⟨b, hb⟩
      have hab : 2 * b + 1 = 2 * a := hm_mono.injective hb
      omega
    rw [hempty] at hinter
    exact ω.empty_notMem hinter
  · exact ⟨nEven, hEven_conv, hmem⟩

end OMA_mo_215594

theorem OMA.solution : type_of% @OMA.S_mo_215594.main := by
  intro M _ p ω hnp hutb
  exact ⟨OMA_mo_215594.isMetricOn_ultralimDist p ω,
         OMA_mo_215594.isUltralim_ultralimDist p ω,
         OMA_mo_215594.part2_and_3 p ω hnp hutb⟩
