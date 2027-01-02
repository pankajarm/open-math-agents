import OMAStatements.S_mo_327662_c2

open Filter MeasureTheory Set
open OMA.S_mo_327662_c2

namespace OMA.S_mo_327662_c2_Proof

/-!
## Part 1. Question 2 (Uniqueness of tagged Riemann-sum limits)
Adapted from the upstream proof by `@faddat` (PR #209205).
-/

private lemma part1_uniqueness :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (p : ENNReal) [Fact (1 ≤ p)], p < ⊤ → ∀ (a b : ℝ) (X : ℝ → Lp ℝ p μ)
        (P : ℕ → Partition a b),
        (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, (P n).length i < ε) →
        (∀ tags : (n : ℕ) → (P n).Tags, ∃ I : Lp ℝ p μ,
          Tendsto (fun n => riemannSum X (P n) (tags n)) atTop (nhds I)) →
        ∃ I : Lp ℝ p μ, ∀ tags : (n : ℕ) → (P n).Tags,
          Tendsto (fun n => riemannSum X (P n) (tags n)) atTop (nhds I) := by
  intro Ω _ μ _ p _ hp a b X P hmesh h
  have key : ∀ t1 t2 : (n : ℕ) → (P n).Tags, ∀ I1 I2 : Lp ℝ p μ,
      Tendsto (fun n => riemannSum X (P n) (t1 n)) atTop (nhds I1) →
      Tendsto (fun n => riemannSum X (P n) (t2 n)) atTop (nhds I2) → I1 = I2 := by
    intro t1 t2 I1 I2 h1 h2
    classical
    obtain ⟨J, hJ⟩ := h (fun n => if Even n then t1 n else t2 n)
    have hm1 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      Filter.tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
    have hm2 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
      Filter.tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
    have f1 : Tendsto (fun n => riemannSum X (P (2 * n)) (t1 (2 * n))) atTop (nhds J) :=
      (hJ.comp hm1).congr (fun n => by simp)
    have f2 : Tendsto (fun n => riemannSum X (P (2 * n + 1)) (t2 (2 * n + 1))) atTop (nhds J) :=
      (hJ.comp hm2).congr (fun n => by simp)
    have g1 : Tendsto (fun n => riemannSum X (P (2 * n)) (t1 (2 * n))) atTop (nhds I1) :=
      h1.comp hm1
    have g2 : Tendsto (fun n => riemannSum X (P (2 * n + 1)) (t2 (2 * n + 1))) atTop (nhds I2) :=
      h2.comp hm2
    exact (tendsto_nhds_unique g1 f1).trans (tendsto_nhds_unique f2 g2)
  let t0 : (n : ℕ) → (P n).Tags := fun n i =>
    ⟨(P n).endpoint i.castSucc,
      Set.left_mem_Icc.2 ((P n).increasing.monotone (Fin.castSucc_lt_succ (i := i)).le)⟩
  obtain ⟨I, hI⟩ := h t0
  refine ⟨I, fun tags => ?_⟩
  obtain ⟨I', hI'⟩ := h tags
  rwa [key t0 tags I I' hI hI']

/-!
## Part 2. Partition combinatorics, refinements, and Banach-space convex-combination lemma
-/

private lemma partition_length_pos {a b : ℝ} (P : Partition a b) (i : Fin P.intervals) :
    0 < P.length i :=
  sub_pos.mpr (P.increasing (Fin.castSucc_lt_succ (i := i)))

private lemma partition_sum_length {a b : ℝ} (P : Partition a b) :
    ∑ i : Fin P.intervals, P.length i = b - a := by
  let g : ℕ → ℝ := fun k => if h : k ≤ P.intervals then P.endpoint ⟨k, by omega⟩ else 0
  have hrew : ∑ i : Fin P.intervals, P.length i =
      ∑ i : Fin P.intervals, (g (i.val + 1) - g i.val) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [Partition.length, g]
    rw [dif_pos (by omega : i.val + 1 ≤ P.intervals), dif_pos (by omega : i.val ≤ P.intervals)]
    rfl
  rw [hrew, Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) P.intervals,
    Finset.sum_range_sub g P.intervals]
  dsimp only [g]
  rw [dif_pos (le_refl _), dif_pos (Nat.zero_le _)]
  have hlast : (⟨P.intervals, by omega⟩ : Fin (P.intervals + 1)) = Fin.last P.intervals := rfl
  have hzero : (⟨0, by omega⟩ : Fin (P.intervals + 1)) = 0 := rfl
  rw [hlast, hzero, P.last, P.first]

private lemma partition_intervals_pos {a b : ℝ} (hab : a < b) (P : Partition a b) :
    0 < P.intervals := by
  by_contra h
  have h0 : P.intervals = 0 := by omega
  have hfl : Fin.last P.intervals = (0 : Fin (P.intervals + 1)) := by
    apply Fin.ext; simp [h0]
  have : b = a := by rw [← P.last, hfl, P.first]
  linarith

private lemma partition_endpoint_mem_Icc {a b : ℝ} (P : Partition a b) (k : Fin (P.intervals + 1)) :
    P.endpoint k ∈ Set.Icc a b := by
  refine ⟨?_, ?_⟩
  · calc a = P.endpoint 0 := P.first.symm
      _ ≤ P.endpoint k := P.increasing.monotone (Fin.zero_le k)
  · calc P.endpoint k ≤ P.endpoint (Fin.last P.intervals) := P.increasing.monotone (Fin.le_last k)
      _ = b := P.last

private def partition_leftTags {a b : ℝ} (P : Partition a b) : P.Tags :=
  fun i => ⟨P.endpoint i.castSucc, Set.left_mem_Icc.2 (partition_length_pos P i |> sub_pos.mp).le⟩

private lemma partition_mem_subinterval {a b : ℝ} (hab : a < b) (P : Partition a b) {s : ℝ}
    (hs : s ∈ Set.Icc a b) :
    ∃ i : Fin P.intervals, s ∈ Set.Icc (P.endpoint i.castSucc) (P.endpoint i.succ) := by
  have hpos := partition_intervals_pos hab P
  let S : Finset (Fin (P.intervals + 1)) := Finset.univ.filter (fun k => P.endpoint k ≤ s)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [P.first]; exact hs.1⟩⟩
  let m := S.max' hS
  have hm_le : P.endpoint m ≤ s := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  by_cases hml : m = Fin.last P.intervals
  · have hsb : s = b := le_antisymm hs.2 (by rw [← P.last, ← hml]; exact hm_le)
    refine ⟨⟨P.intervals - 1, by omega⟩, ?_, ?_⟩
    · calc P.endpoint (⟨P.intervals - 1, by omega⟩ : Fin P.intervals).castSucc
          ≤ P.endpoint (Fin.last P.intervals) := P.increasing.monotone (Fin.le_last _)
        _ = b := P.last
        _ = s := hsb.symm
    · have hlast : (⟨P.intervals - 1, by omega⟩ : Fin P.intervals).succ = Fin.last P.intervals := by
        apply Fin.ext; dsimp [Fin.succ, Fin.last]; omega
      rw [hlast, P.last, hsb]
  · have hmlt : m.val < P.intervals := by
      have := m.isLt
      have hne : m.val ≠ P.intervals := fun h => hml (Fin.ext h)
      omega
    let i : Fin P.intervals := ⟨m.val, hmlt⟩
    refine ⟨i, hm_le, ?_⟩
    by_contra hgt
    push Not at hgt
    have hmem : i.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
    have hle := Finset.le_max' S i.succ hmem
    have : m.val + 1 ≤ m.val := hle
    omega

private noncomputable def uniformPartition {a b : ℝ} (hab : a < b) (n : ℕ) : Partition a b where
  intervals := n + 1
  endpoint i := a + (b - a) * (i.val : ℝ) / ((n + 1 : ℕ) : ℝ)
  increasing := by
    intro i j hij
    have hba : 0 < b - a := sub_pos.mpr hab
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hijR : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    have : (b - a) * (i.val : ℝ) / ((n + 1 : ℕ) : ℝ) <
        (b - a) * (j.val : ℝ) / ((n + 1 : ℕ) : ℝ) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hijR hba) hn
    linarith
  first := by simp
  last := by
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp [Fin.last]
    field_simp
    ring

private lemma uniformPartition_length {a b : ℝ} (hab : a < b) (n : ℕ)
    (i : Fin (uniformPartition hab n).intervals) :
    (uniformPartition hab n).length i = (b - a) / ((n + 1 : ℕ) : ℝ) := by
  dsimp only [Partition.length]
  change (a + (b - a) * ((i.val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) -
      (a + (b - a) * (i.val : ℝ) / ((n + 1 : ℕ) : ℝ)) = (b - a) / ((n + 1 : ℕ) : ℝ)
  push_cast
  ring

private lemma uniformPartition_mesh {a b : ℝ} (hab : a < b) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, (uniformPartition hab n).length i < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ε)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn i
  rw [uniformPartition_length]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ hpos]
  have h1 : (b - a) / ε < ((n + 1 : ℕ) : ℝ) := by
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast
    linarith
  have h2 := (div_lt_iff₀ hε).mp h1
  linarith

private noncomputable def commonRefinement {a b : ℝ} (P₁ P₂ : Partition a b) : Partition a b := by
  classical
  let S : Finset ℝ := Finset.univ.image P₁.endpoint ∪ Finset.univ.image P₂.endpoint
  have haS : a ∈ S := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, P₁.first⟩)
  have hbS : b ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last P₁.intervals, Finset.mem_univ _, P₁.last⟩)
  have hcard : 1 ≤ S.card := Finset.one_le_card.mpr ⟨a, haS⟩
  have hmin : ∀ x ∈ S, a ≤ x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
      exact (partition_endpoint_mem_Icc P₁ k).1
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
      exact (partition_endpoint_mem_Icc P₂ k).1
  have hmax : ∀ x ∈ S, x ≤ b := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
      exact (partition_endpoint_mem_Icc P₁ k).2
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h2
      exact (partition_endpoint_mem_Icc P₂ k).2
  let e : Fin (S.card - 1 + 1) ↪o ℝ := S.orderEmbOfFin (by omega)
  refine ⟨S.card - 1, e, e.strictMono, ?_, ?_⟩
  · have he0 : e 0 ∈ S := Finset.orderEmbOfFin_mem S (by omega) 0
    have hle : a ≤ e 0 := hmin _ he0
    have hge : e 0 ≤ a := by
      have hrange : Set.range e = (S : Set ℝ) := Finset.range_orderEmbOfFin S (by omega)
      have haR : a ∈ Set.range e := by rw [hrange]; exact haS
      obtain ⟨k, hk⟩ := haR
      rw [← hk]
      exact e.monotone (Fin.zero_le k)
    exact le_antisymm hge hle
  · have hel : e (Fin.last (S.card - 1)) ∈ S :=
      Finset.orderEmbOfFin_mem S (by omega) (Fin.last (S.card - 1))
    have hle : e (Fin.last (S.card - 1)) ≤ b := hmax _ hel
    have hge : b ≤ e (Fin.last (S.card - 1)) := by
      have hrange : Set.range e = (S : Set ℝ) := Finset.range_orderEmbOfFin S (by omega)
      have hbR : b ∈ Set.range e := by rw [hrange]; exact hbS
      obtain ⟨k, hk⟩ := hbR
      rw [← hk]
      exact e.monotone (Fin.le_last k)
    exact le_antisymm hle hge

private lemma commonRefinement_range {a b : ℝ} (P₁ P₂ : Partition a b) :
    Set.range (commonRefinement P₁ P₂).endpoint =
      Set.range P₁.endpoint ∪ Set.range P₂.endpoint := by
  classical
  dsimp only [commonRefinement]
  rw [Finset.range_orderEmbOfFin]
  ext x
  simp

private lemma commonRefinement_refines_left {a b : ℝ} (P₁ P₂ : Partition a b) :
    (commonRefinement P₁ P₂).Refines P₁ := by
  rw [Partition.Refines, commonRefinement_range]
  exact Set.subset_union_left

private lemma commonRefinement_refines_right {a b : ℝ} (P₁ P₂ : Partition a b) :
    (commonRefinement P₁ P₂).Refines P₂ := by
  rw [Partition.Refines, commonRefinement_range]
  exact Set.subset_union_right

private lemma refinement_index_map {a b : ℝ} {P Q : Partition a b} (hRef : Q.Refines P) :
    ∃ idx : Fin (P.intervals + 1) → Fin (Q.intervals + 1),
      StrictMono idx ∧
      (∀ j, Q.endpoint (idx j) = P.endpoint j) ∧
      idx 0 = 0 ∧
      idx (Fin.last P.intervals) = Fin.last Q.intervals := by
  have hex : ∀ j : Fin (P.intervals + 1), ∃ k : Fin (Q.intervals + 1), Q.endpoint k = P.endpoint j :=
    fun j => hRef ⟨j, rfl⟩
  let idx : Fin (P.intervals + 1) → Fin (Q.intervals + 1) := fun j => Classical.choose (hex j)
  have hspec : ∀ j, Q.endpoint (idx j) = P.endpoint j := fun j => Classical.choose_spec (hex j)
  have hmono : StrictMono idx := by
    intro j₁ j₂ hj
    have hlt : Q.endpoint (idx j₁) < Q.endpoint (idx j₂) := by
      rw [hspec j₁, hspec j₂]; exact P.increasing hj
    exact Q.increasing.lt_iff_lt.mp hlt
  have h0 : idx 0 = 0 := Q.increasing.injective (by rw [hspec 0, P.first, Q.first])
  have hl : idx (Fin.last P.intervals) = Fin.last Q.intervals :=
    Q.increasing.injective (by rw [hspec, P.last, Q.last])
  exact ⟨idx, hmono, hspec, h0, hl⟩

private def refinementK {a b : ℝ} {P Q : Partition a b}
    (idx : Fin (P.intervals + 1) → Fin (Q.intervals + 1))
    (j : Fin P.intervals) : Finset (Fin Q.intervals) :=
  Finset.univ.filter (fun k => (idx j.castSucc).val ≤ k.val ∧ k.val < (idx j.succ).val)

private lemma refinement_subinterval_basic {a b : ℝ} {P Q : Partition a b}
    (idx : Fin (P.intervals + 1) → Fin (Q.intervals + 1))
    (hmono : StrictMono idx) (hspec : ∀ j, Q.endpoint (idx j) = P.endpoint j)
    (h0 : idx 0 = 0) (hl : idx (Fin.last P.intervals) = Fin.last Q.intervals) :
    (∀ j, (refinementK idx j).Nonempty) ∧
    (∀ j k, k ∈ refinementK idx j →
      Set.Icc (Q.endpoint k.castSucc) (Q.endpoint k.succ) ⊆
        Set.Icc (P.endpoint j.castSucc) (P.endpoint j.succ)) ∧
    (∀ j, ∑ k ∈ refinementK idx j, Q.length k = P.length j) ∧
    (∀ k : Fin Q.intervals, ∃ j : Fin P.intervals, k ∈ refinementK idx j) ∧
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin P.intervals)) (refinementK idx) := by
  have hne : ∀ j, (refinementK idx j).Nonempty := by
    intro j
    have hlt : (idx j.castSucc).val < (idx j.succ).val := hmono (Fin.castSucc_lt_succ (i := j))
    have hltQ : (idx j.castSucc).val < Q.intervals :=
      lt_of_lt_of_le hlt (Nat.le_of_lt_succ (idx j.succ).isLt)
    exact ⟨⟨(idx j.castSucc).val, hltQ⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _, hlt⟩⟩
  have hsub : ∀ j k, k ∈ refinementK idx j →
      Set.Icc (Q.endpoint k.castSucc) (Q.endpoint k.succ) ⊆
        Set.Icc (P.endpoint j.castSucc) (P.endpoint j.succ) := by
    intro j k hk x hx
    have hkv := (Finset.mem_filter.mp hk).2
    have h1 : P.endpoint j.castSucc ≤ Q.endpoint k.castSucc := by
      rw [← hspec j.castSucc]; exact Q.increasing.monotone hkv.1
    have h2 : Q.endpoint k.succ ≤ P.endpoint j.succ := by
      rw [← hspec j.succ]; exact Q.increasing.monotone (by show k.val + 1 ≤ (idx j.succ).val; omega)
    exact ⟨h1.trans hx.1, hx.2.trans h2⟩
  have hsum_len : ∀ j, ∑ k ∈ refinementK idx j, Q.length k = P.length j := by
    intro j
    have hlt : (idx j.castSucc).val < (idx j.succ).val := hmono (Fin.castSucc_lt_succ (i := j))
    let a0 := (idx j.castSucc).val
    let b0 := (idx j.succ).val
    have hb0 : b0 ≤ Q.intervals := Nat.le_of_lt_succ (idx j.succ).isLt
    let g : ℕ → ℝ := fun r => if h : a0 + r ≤ Q.intervals then Q.endpoint ⟨a0 + r, by omega⟩ else 0
    have hbij : ∑ k ∈ refinementK idx j, Q.length k =
        ∑ r ∈ Finset.range (b0 - a0), (g (r + 1) - g r) := by
      symm
      apply Finset.sum_bij (fun r hr =>
        ⟨a0 + r, by rw [Finset.mem_range] at hr; dsimp [a0, b0] at hr ⊢; omega⟩)
      · intro r hr
        rw [Finset.mem_range] at hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [a0]; omega, by dsimp [a0, b0]; omega⟩
      · intro r₁ _ r₂ _ h
        have := congrArg Fin.val h; dsimp at this; omega
      · intro k hk
        simp only [refinementK, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨k.val - a0, Finset.mem_range.mpr (by dsimp [a0, b0]; omega), ?_⟩
        apply Fin.ext; dsimp [a0]; omega
      · intro r hr
        rw [Finset.mem_range] at hr
        dsimp only [Partition.length, g]
        rw [dif_pos (by dsimp [a0, b0]; omega), dif_pos (by dsimp [a0, b0]; omega)]
        exact congrArg₂ (· - ·) (congrArg Q.endpoint (Fin.ext (by dsimp [Fin.succ]; omega))) rfl
    rw [hbij, Finset.sum_range_sub g (b0 - a0)]
    dsimp only [g]
    rw [dif_pos (by dsimp [a0, b0]; omega), dif_pos (by dsimp [a0, b0]; omega)]
    have h1 : (⟨a0 + (b0 - a0), by omega⟩ : Fin (Q.intervals + 1)) = idx j.succ := by
      apply Fin.ext; dsimp [a0, b0]; omega
    have h2 : (⟨a0 + 0, by omega⟩ : Fin (Q.intervals + 1)) = idx j.castSucc := rfl
    rw [h1, h2, hspec j.succ, hspec j.castSucc]
    rfl
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin P.intervals)) (refinementK idx) := by
    intro j₁ _ j₂ _ hne_j
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    rcases lt_or_gt_of_ne hne_j with hlt | hgt
    · have : (idx j₁.succ).val ≤ (idx j₂.castSucc).val :=
        hmono.monotone (show j₁.succ ≤ j₂.castSucc by show j₁.val + 1 ≤ j₂.val; omega)
      omega
    · have : (idx j₂.succ).val ≤ (idx j₁.castSucc).val :=
        hmono.monotone (show j₂.succ ≤ j₁.castSucc by show j₂.val + 1 ≤ j₁.val; omega)
      omega
  have hown : ∀ k : Fin Q.intervals, ∃ j : Fin P.intervals, k ∈ refinementK idx j := by
    intro k
    let S : Finset (Fin (P.intervals + 1)) :=
      Finset.univ.filter (fun r => (idx r).val ≤ k.val)
    have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h0]; exact Nat.zero_le _⟩⟩
    let r := S.max' hS
    have hr_le : (idx r).val ≤ k.val := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hr_lt : r.val < P.intervals := by
      by_contra hge
      have hreq : r = Fin.last P.intervals := Fin.ext (by
        have := r.isLt; rw [Fin.val_last]; omega)
      rw [hreq, hl] at hr_le
      have := k.isLt
      rw [Fin.val_last] at hr_le
      omega
    refine ⟨⟨r.val, hr_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_le, ?_⟩⟩
    by_contra hge
    push Not at hge
    have hmem : (⟨r.val, hr_lt⟩ : Fin P.intervals).succ ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
    have hle : ((⟨r.val, hr_lt⟩ : Fin P.intervals).succ).val ≤ r.val := Finset.le_max' S _ hmem
    dsimp [Fin.succ] at hle
    omega
  exact ⟨hne, hsub, hsum_len, hown, hdisj⟩

private lemma refinement_sum_eq {a b : ℝ} {P Q : Partition a b}
    (idx : Fin (P.intervals + 1) → Fin (Q.intervals + 1))
    (hmono : StrictMono idx) (hspec : ∀ j, Q.endpoint (idx j) = P.endpoint j)
    (h0 : idx 0 = 0) (hl : idx (Fin.last P.intervals) = Fin.last Q.intervals)
    {E : Type*} [AddCommMonoid E] (g : Fin Q.intervals → E) :
    ∑ k : Fin Q.intervals, g k = ∑ j : Fin P.intervals, ∑ k ∈ refinementK idx j, g k := by
  obtain ⟨_, _, _, hown, hdisj⟩ := refinement_subinterval_basic idx hmono hspec h0 hl
  have hunion : Finset.univ.biUnion (refinementK idx) = (Finset.univ : Finset (Fin Q.intervals)) := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hown k
  rw [← Finset.sum_biUnion hdisj, hunion]

private lemma refinement_convex_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (f : ℝ → E) {P Q : Partition a b} (hRef : Q.Refines P) (I : E) {ε : ℝ}
    (hP : ∀ t : P.Tags, ‖(∑ j : Fin P.intervals, P.length j • f (t j).val) - I‖ < ε)
    (τ : Q.Tags) :
    ‖(∑ k : Fin Q.intervals, Q.length k • f (τ k).val) - I‖ < ε := by
  classical
  obtain ⟨idx, hmono, hspec, h0, hl⟩ := refinement_index_map hRef
  obtain ⟨hne, hsub, hsum_len, _, _⟩ := refinement_subinterval_basic idx hmono hspec h0 hl
  let K := refinementK idx
  let Choice := (j : Fin P.intervals) → {k : Fin Q.intervals // k ∈ K j}
  have : Nonempty Choice := ⟨fun j => ⟨(hne j).choose, (hne j).choose_spec⟩⟩
  let w : (j : Fin P.intervals) → {k : Fin Q.intervals // k ∈ K j} → ℝ :=
    fun j k => Q.length k.1 / P.length j
  have hw_pos : ∀ j k, 0 < w j k := fun j k =>
    div_pos (partition_length_pos Q k.1) (partition_length_pos P j)
  have hw_sum : ∀ j, ∑ k : {k : Fin Q.intervals // k ∈ K j}, w j k = 1 := by
    intro j
    rw [Finset.univ_eq_attach]
    have hattach : ∑ k ∈ (K j).attach, Q.length k.1 / P.length j =
        ∑ k ∈ K j, Q.length k / P.length j :=
      Finset.sum_attach (K j) (fun k => Q.length k / P.length j)
    rw [show (∑ k ∈ (K j).attach, w j k) = ∑ k ∈ K j, Q.length k / P.length j from hattach,
      ← Finset.sum_div, hsum_len j, div_self (ne_of_gt (partition_length_pos P j))]
  let W : Choice → ℝ := fun c => ∏ j : Fin P.intervals, w j (c j)
  have hW_pos : ∀ c : Choice, 0 < W c := fun c => Finset.prod_pos fun j _ => hw_pos j (c j)
  have hW_sum : ∑ c : Choice, W c = 1 := by
    have hp := Fintype.prod_sum w
    rw [← hp]
    exact Finset.prod_eq_one fun j _ => hw_sum j
  let tagOf : Choice → P.Tags := fun c j => ⟨(τ (c j).1).val, hsub j (c j).1 (c j).2 (τ (c j).1).2⟩
  have hmarg : ∀ (j : Fin P.intervals) (k : {k : Fin Q.intervals // k ∈ K j}),
      ∑ c ∈ Finset.univ.filter (fun c : Choice => c j = k), W c = w j k := by
    intro j k
    let w' : (j' : Fin P.intervals) → {k' : Fin Q.intervals // k' ∈ K j'} → ℝ :=
      fun j' k' => if h : j' = j then (if k' = h ▸ k then w j' k' else 0) else w j' k'
    have hprod_sum := Fintype.prod_sum w'
    have hlhs : ∏ j' : Fin P.intervals, ∑ k' : {k' : Fin Q.intervals // k' ∈ K j'}, w' j' k' = w j k := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hj_val : ∑ k' : {k' : Fin Q.intervals // k' ∈ K j}, w' j k' = w j k := by
        simp [w']
      have hrest : ∏ j' ∈ Finset.univ.erase j, ∑ k' : {k' : Fin Q.intervals // k' ∈ K j'}, w' j' k' = 1 := by
        apply Finset.prod_eq_one
        intro j' hj'
        have hne_j : j' ≠ j := Finset.ne_of_mem_erase hj'
        have : ∀ k', w' j' k' = w j' k' := fun k' => by simp [w', hne_j]
        simp_rw [this]
        exact hw_sum j'
      rw [hj_val, hrest, mul_one]
    rw [hlhs] at hprod_sum
    rw [hprod_sum]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Choice => c j = k)]
    have hzero : ∑ c ∈ Finset.univ.filter (fun c : Choice => ¬ c j = k), ∏ j', w' j' (c j') = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      have hnc : c j ≠ k := (Finset.mem_filter.mp hc).2
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [w', hnc]
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro c hc
    have hcj : c j = k := (Finset.mem_filter.mp hc).2
    apply Finset.prod_congr rfl
    intro j' _
    by_cases hjj : j' = j
    · subst hjj; simp [w', hcj]
    · simp [w', hjj]
  have hconv : ∑ c : Choice, W c • (∑ j : Fin P.intervals, P.length j • f (tagOf c j).val) =
      ∑ k : Fin Q.intervals, Q.length k • f (τ k).val := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm, refinement_sum_eq idx hmono hspec h0 hl (fun k => Q.length k • f (τ k).val)]
    apply Finset.sum_congr rfl
    intro j _
    have hgroup : ∑ c : Choice, W c • (P.length j • f (tagOf c j).val) =
        ∑ k : {k : Fin Q.intervals // k ∈ K j},
          ∑ c ∈ Finset.univ.filter (fun c : Choice => c j = k),
            W c • (P.length j • f (τ k.1).val) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun c : Choice => c j)
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro c hc
      have hcj : c j = k := (Finset.mem_filter.mp hc).2
      dsimp only [tagOf]
      rw [hcj]
    rw [hgroup]
    have hstep : ∑ k : {k : Fin Q.intervals // k ∈ K j},
          ∑ c ∈ Finset.univ.filter (fun c : Choice => c j = k),
            W c • (P.length j • f (τ k.1).val) =
        ∑ k : {k : Fin Q.intervals // k ∈ K j}, Q.length k.1 • f (τ k.1).val := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_smul, hmarg j k, smul_smul]
      dsimp only [w]
      rw [div_mul_cancel₀ _ (ne_of_gt (partition_length_pos P j))]
    rw [hstep, Finset.univ_eq_attach]
    exact Finset.sum_attach (K j) (fun k => Q.length k • f (τ k).val)
  have hdiff : (∑ k : Fin Q.intervals, Q.length k • f (τ k).val) - I =
      ∑ c : Choice, W c • ((∑ j : Fin P.intervals, P.length j • f (tagOf c j).val) - I) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hW_sum, one_smul, hconv]
  rw [hdiff]
  calc
    ‖∑ c : Choice, W c • ((∑ j : Fin P.intervals, P.length j • f (tagOf c j).val) - I)‖
        ≤ ∑ c : Choice, ‖W c • ((∑ j : Fin P.intervals, P.length j • f (tagOf c j).val) - I)‖ :=
          norm_sum_le _ _
    _ = ∑ c : Choice, W c * ‖(∑ j : Fin P.intervals, P.length j • f (tagOf c j).val) - I‖ := by
          apply Finset.sum_congr rfl; intro c _
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hW_pos c)]
    _ < ∑ c : Choice, W c * ε := by
          apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          intro c _
          exact mul_lt_mul_of_pos_left (hP (tagOf c)) (hW_pos c)
    _ = ε := by rw [← Finset.sum_mul, hW_sum, one_mul]

private lemma split_intervals_card_le {a b : ℝ} (P P₀ : Partition a b) :
    (Finset.univ.filter (fun i : Fin P.intervals =>
      ∃ r : Fin (P₀.intervals + 1),
        P.endpoint i.castSucc < P₀.endpoint r ∧ P₀.endpoint r < P.endpoint i.succ)).card ≤
      P₀.intervals + 1 := by
  classical
  let S := Finset.univ.filter (fun i : Fin P.intervals =>
    ∃ r : Fin (P₀.intervals + 1),
      P.endpoint i.castSucc < P₀.endpoint r ∧ P₀.endpoint r < P.endpoint i.succ)
  let pick : {i : Fin P.intervals // i ∈ S} → Fin (P₀.intervals + 1) :=
    fun i => Classical.choose (Finset.mem_filter.mp i.2).2
  have hpick : ∀ i : {i : Fin P.intervals // i ∈ S},
      P.endpoint i.1.castSucc < P₀.endpoint (pick i) ∧
        P₀.endpoint (pick i) < P.endpoint i.1.succ :=
    fun i => Classical.choose_spec (Finset.mem_filter.mp i.2).2
  have hinj : Function.Injective pick := by
    intro i₁ i₂ h
    by_contra hne
    have hne' : i₁.1 ≠ i₂.1 := fun heq => hne (Subtype.ext heq)
    have hp1 := hpick i₁
    have hp2 := hpick i₂
    rw [h] at hp1
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : P.endpoint i₁.1.succ ≤ P.endpoint i₂.1.castSucc :=
        P.increasing.monotone (show i₁.1.succ ≤ i₂.1.castSucc by show i₁.1.val + 1 ≤ i₂.1.val; omega)
      linarith
    · have : P.endpoint i₂.1.succ ≤ P.endpoint i₁.1.castSucc :=
        P.increasing.monotone (show i₂.1.succ ≤ i₁.1.castSucc by show i₂.1.val + 1 ≤ i₁.1.val; omega)
      linarith
  have hle := Fintype.card_le_of_injective pick hinj
  rwa [Fintype.card_coe, Fintype.card_fin] at hle

private lemma darboux_refinement_diff_1D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (f : ℝ → E) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hf : ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ M) (P₀ P : Partition a b)
    (hmesh : ∀ i, P.length i < δ) (tags : P.Tags) :
    ∃ τ : (commonRefinement P P₀).Tags,
      ‖(∑ i : Fin P.intervals, P.length i • f (tags i).val) -
        (∑ k : Fin (commonRefinement P P₀).intervals,
          (commonRefinement P P₀).length k • f (τ k).val)‖ ≤
        ((P₀.intervals + 1 : ℕ) : ℝ) * (2 * M * δ) := by
  classical
  let Q := commonRefinement P P₀
  have hRefP : Q.Refines P := commonRefinement_refines_left P P₀
  obtain ⟨idx, hmono, hspec, h0, hl⟩ := refinement_index_map hRefP
  obtain ⟨_, _, hsum_len, hk_owner, _⟩ := refinement_subinterval_basic idx hmono hspec h0 hl
  let K := refinementK idx
  let τ : Q.Tags := fun k =>
    if h : (tags (hk_owner k).choose).val ∈ Set.Icc (Q.endpoint k.castSucc) (Q.endpoint k.succ)
    then ⟨(tags (hk_owner k).choose).val, h⟩
    else partition_leftTags Q k
  refine ⟨τ, ?_⟩
  let Split := Finset.univ.filter (fun i : Fin P.intervals =>
    ∃ r : Fin (P₀.intervals + 1),
      P.endpoint i.castSucc < P₀.endpoint r ∧ P₀.endpoint r < P.endpoint i.succ)
  have hunsplit : ∀ i : Fin P.intervals, i ∉ Split →
      ∑ k ∈ K i, Q.length k • (f (tags i).val - f (τ k).val) = 0 := by
    intro i hi
    have hno : ¬ ∃ r : Fin (P₀.intervals + 1),
        P.endpoint i.castSucc < P₀.endpoint r ∧ P₀.endpoint r < P.endpoint i.succ := by
      simpa [Split] using hi
    have hidx_eq : (idx i.succ).val = (idx i.castSucc).val + 1 := by
      have hlt : (idx i.castSucc).val < (idx i.succ).val := hmono (Fin.castSucc_lt_succ (i := i))
      by_contra hne_s
      have hgt : (idx i.castSucc).val + 1 < (idx i.succ).val := by omega
      let mid : Fin (Q.intervals + 1) := ⟨(idx i.castSucc).val + 1, by
        have := (idx i.succ).isLt; omega⟩
      have hmid_gt : P.endpoint i.castSucc < Q.endpoint mid := by
        rw [← hspec i.castSucc]; exact Q.increasing (by show (idx i.castSucc).val < (idx i.castSucc).val + 1; omega)
      have hmid_lt : Q.endpoint mid < P.endpoint i.succ := by
        rw [← hspec i.succ]; exact Q.increasing (by show (idx i.castSucc).val + 1 < (idx i.succ).val; omega)
      have hmemR : Q.endpoint mid ∈ Set.range P.endpoint ∪ Set.range P₀.endpoint := by
        rw [← commonRefinement_range]; exact ⟨mid, rfl⟩
      rcases hmemR with ⟨j, hj⟩ | ⟨r, hr⟩
      · rw [← hj] at hmid_gt hmid_lt
        have h1 : i.castSucc < j := P.increasing.lt_iff_lt.mp hmid_gt
        have h2 : j < i.succ := P.increasing.lt_iff_lt.mp hmid_lt
        have : i.val < j.val ∧ j.val < i.val + 1 := ⟨h1, h2⟩
        omega
      · exact hno ⟨r, hr ▸ hmid_gt, hr ▸ hmid_lt⟩
    apply Finset.sum_eq_zero
    intro k hk
    have hk_bounds := (Finset.mem_filter.mp hk).2
    have hk_eq : k.val = (idx i.castSucc).val := by omega
    have hk_cast : k.castSucc = idx i.castSucc := Fin.ext hk_eq
    have hk_succ : k.succ = idx i.succ := Fin.ext (by
      rw [Fin.val_succ]; omega)
    have howner : (hk_owner k).choose = i := by
      have ho := (hk_owner k).choose_spec
      have ho_b := (Finset.mem_filter.mp ho).2
      by_contra hne_o
      rcases lt_or_gt_of_ne hne_o with hlt | hgt
      · have : (idx (hk_owner k).choose.succ).val ≤ (idx i.castSucc).val :=
          hmono.monotone (show (hk_owner k).choose.succ ≤ i.castSucc by show (hk_owner k).choose.val + 1 ≤ i.val; omega)
        omega
      · have : (idx i.succ).val ≤ (idx (hk_owner k).choose.castSucc).val :=
          hmono.monotone (show i.succ ≤ (hk_owner k).choose.castSucc by show i.val + 1 ≤ (hk_owner k).choose.val; omega)
        omega
    have hmem_t : (tags (hk_owner k).choose).val ∈ Set.Icc (Q.endpoint k.castSucc) (Q.endpoint k.succ) := by
      rw [howner, hk_cast, hk_succ, hspec i.castSucc, hspec i.succ]
      exact (tags i).2
    have hτ : (τ k).val = (tags i).val := by
      dsimp only [τ]
      rw [dif_pos hmem_t]
      exact congrArg (fun j => (tags j).val) howner
    rw [hτ, sub_self, smul_zero]
  have hrew : (∑ i : Fin P.intervals, P.length i • f (tags i).val) -
      (∑ k : Fin Q.intervals, Q.length k • f (τ k).val) =
      ∑ i ∈ Split, ∑ k ∈ K i, Q.length k • (f (tags i).val - f (τ k).val) := by
    rw [refinement_sum_eq idx hmono hspec h0 hl (fun k => Q.length k • f (τ k).val),
      ← Finset.sum_sub_distrib]
    have hall : ∑ i : Fin P.intervals,
        (P.length i • f (tags i).val - ∑ k ∈ K i, Q.length k • f (τ k).val) =
        ∑ i : Fin P.intervals, ∑ k ∈ K i, Q.length k • (f (tags i).val - f (τ k).val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hsum_len i, Finset.sum_smul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_sub]
    rw [hall]
    symm
    apply Finset.sum_subset (Finset.subset_univ Split)
    intro i _ hi
    exact hunsplit i hi
  rw [hrew]
  have hbound_i : ∀ i ∈ Split,
      ‖∑ k ∈ K i, Q.length k • (f (tags i).val - f (τ k).val)‖ ≤ 2 * M * δ := by
    intro i _
    have hti : (tags i).val ∈ Set.Icc a b :=
      ⟨(partition_endpoint_mem_Icc P i.castSucc).1.trans (tags i).2.1,
       (tags i).2.2.trans (partition_endpoint_mem_Icc P i.succ).2⟩
    calc
      ‖∑ k ∈ K i, Q.length k • (f (tags i).val - f (τ k).val)‖
          ≤ ∑ k ∈ K i, ‖Q.length k • (f (tags i).val - f (τ k).val)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ K i, Q.length k * (2 * M) := by
            apply Finset.sum_le_sum
            intro k _
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (partition_length_pos Q k)]
            have hτk : (τ k).val ∈ Set.Icc a b :=
              ⟨(partition_endpoint_mem_Icc Q k.castSucc).1.trans (τ k).2.1,
               (τ k).2.2.trans (partition_endpoint_mem_Icc Q k.succ).2⟩
            have hdiff_le : ‖f (tags i).val - f (τ k).val‖ ≤ 2 * M :=
              (norm_sub_le _ _).trans (by linarith [hf _ hti, hf _ hτk])
            exact mul_le_mul_of_nonneg_left hdiff_le (partition_length_pos Q k).le
      _ = P.length i * (2 * M) := by rw [← Finset.sum_mul, hsum_len i]
      _ ≤ δ * (2 * M) := mul_le_mul_of_nonneg_right (hmesh i).le (by linarith)
      _ = 2 * M * δ := by ring
  calc
    ‖∑ i ∈ Split, ∑ k ∈ K i, Q.length k • (f (tags i).val - f (τ k).val)‖
        ≤ ∑ i ∈ Split, ‖∑ k ∈ K i, Q.length k • (f (tags i).val - f (τ k).val)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Split, (2 * M * δ) := Finset.sum_le_sum hbound_i
    _ = (Split.card : ℝ) * (2 * M * δ) := by simp
    _ ≤ ((P₀.intervals + 1 : ℕ) : ℝ) * (2 * M * δ) := by
          have hcard : (Split.card : ℝ) ≤ ((P₀.intervals + 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (split_intervals_card_le P P₀)
          exact mul_le_mul_of_nonneg_right hcard (by nlinarith)

private lemma bounded_of_uniform_partition_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) (f : ℝ → E) (P : Partition a b) (I : E) {ε : ℝ}
    (hP : ∀ t : P.Tags, ‖(∑ j : Fin P.intervals, P.length j • f (t j).val) - I‖ < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc a b, ‖f s‖ ≤ M := by
  classical
  let t0 := partition_leftTags P
  let M : ℝ := Finset.univ.sup'
    (by
      have hpos := partition_intervals_pos hab P
      exact ⟨⟨0, hpos⟩, Finset.mem_univ _⟩)
    (fun j : Fin P.intervals => ‖f (t0 j).val‖ + 2 * ε / P.length j)
  have hM_nn : 0 ≤ M := by
    have hpos := partition_intervals_pos hab P
    have h0 : ‖f (t0 ⟨0, hpos⟩).val‖ + 2 * ε / P.length ⟨0, hpos⟩ ≤ M :=
      Finset.le_sup' (fun j : Fin P.intervals => ‖f (t0 j).val‖ + 2 * ε / P.length j)
        (Finset.mem_univ _)
    have hε_pos : 0 < ε := lt_of_le_of_lt (norm_nonneg _) (hP t0)
    have : 0 ≤ ‖f (t0 ⟨0, hpos⟩).val‖ + 2 * ε / P.length ⟨0, hpos⟩ :=
      add_nonneg (norm_nonneg _) (div_nonneg (by linarith) (partition_length_pos P _).le)
    linarith
  refine ⟨M, hM_nn, fun s hs => ?_⟩
  obtain ⟨j, hj⟩ := partition_mem_subinterval hab P hs
  let ts : P.Tags := fun i => if h : i = j then ⟨s, h ▸ hj⟩ else t0 i
  have hdiff : (∑ i : Fin P.intervals, P.length i • f (ts i).val) -
      (∑ i : Fin P.intervals, P.length i • f (t0 i).val) =
      P.length j • (f s - f (t0 j).val) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · have htsj : (ts j).val = s := by dsimp only [ts]; rw [dif_pos rfl]
      rw [htsj, smul_sub]
    · intro i _ hne
      have htsi : (ts i).val = (t0 i).val := by dsimp only [ts]; rw [dif_neg hne]
      rw [htsi, sub_self]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hnorm_diff : ‖P.length j • (f s - f (t0 j).val)‖ < 2 * ε := by
    rw [← hdiff]
    have h1 := hP ts
    have h2 := hP t0
    have htri : ‖(∑ i : Fin P.intervals, P.length i • f (ts i).val) -
        (∑ i : Fin P.intervals, P.length i • f (t0 i).val)‖ ≤
        ‖(∑ i : Fin P.intervals, P.length i • f (ts i).val) - I‖ +
        ‖(∑ i : Fin P.intervals, P.length i • f (t0 i).val) - I‖ := by
      have heq : (∑ i : Fin P.intervals, P.length i • f (ts i).val) -
          (∑ i : Fin P.intervals, P.length i • f (t0 i).val) =
          ((∑ i : Fin P.intervals, P.length i • f (ts i).val) - I) -
          ((∑ i : Fin P.intervals, P.length i • f (t0 i).val) - I) := by abel
      rw [heq]; exact norm_sub_le _ _
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (partition_length_pos P j)] at hnorm_diff
  have hsub_le : ‖f s - f (t0 j).val‖ ≤ 2 * ε / P.length j :=
    (le_div_iff₀' (partition_length_pos P j)).mpr hnorm_diff.le
  have hfs : ‖f s‖ ≤ ‖f (t0 j).val‖ + 2 * ε / P.length j := by
    have := norm_le_norm_sub_add (f s) (f (t0 j).val)
    linarith
  exact hfs.trans (Finset.le_sup' (fun j' : Fin P.intervals =>
    ‖f (t0 j').val‖ + 2 * ε / P.length j') (Finset.mem_univ j))

/-!
## Part 3. Question 1, 4, 5 equivalences (Conjunct ii)
-/

private lemma seq_imp_refinement {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ENNReal} [Fact (1 ≤ p)] {a b : ℝ} {X : ℝ → Lp ℝ p μ} {I : Lp ℝ p μ}
    (hseq : SeqRiemannInt X a b I) : RefinementRiemannInt X a b I := by
  obtain ⟨P, hmesh, hconv⟩ := hseq
  intro ε hε
  have hex_n : ∃ n : ℕ, ∀ t : (P n).Tags, ‖riemannSum X (P n) t - I‖ < ε := by
    by_contra h
    push Not at h
    let bad : (n : ℕ) → (P n).Tags := fun n => Classical.choose (h n)
    have hbad : ∀ n, ε ≤ ‖riemannSum X (P n) (bad n) - I‖ := fun n => Classical.choose_spec (h n)
    have hlim := Metric.tendsto_atTop.mp (hconv bad) ε hε
    obtain ⟨N, hN⟩ := hlim
    have hlt := hN N (le_refl N)
    rw [dist_eq_norm] at hlt
    linarith [hbad N]
  obtain ⟨n₀, hn₀⟩ := hex_n
  refine ⟨P n₀, fun Q hRef τ => ?_⟩
  exact refinement_convex_bound X hRef I hn₀ τ

private lemma refinement_imp_mesh {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ENNReal} [Fact (1 ≤ p)] {a b : ℝ} (hab : a < b) {X : ℝ → Lp ℝ p μ} {I : Lp ℝ p μ}
    (href : RefinementRiemannInt X a b I) : MeshRiemannInt X a b I := by
  obtain ⟨P₁, hP₁⟩ := href 1 zero_lt_one
  have hP₁_self : ∀ t : P₁.Tags, ‖riemannSum X P₁ t - I‖ < 1 :=
    fun t => hP₁ P₁ (Set.Subset.refl _) t
  obtain ⟨M, hM_nn, hM⟩ := bounded_of_uniform_partition_bound hab X P₁ I hP₁_self
  intro ε hε
  obtain ⟨P₀, hP₀⟩ := href (ε / 2) (half_pos hε)
  let δ : ℝ := ε / (4 * ((P₀.intervals + 1 : ℕ) : ℝ) * (M + 1))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; positivity
  refine ⟨δ, hδ_pos, fun P hmesh tags => ?_⟩
  obtain ⟨τ, hdiff⟩ := darboux_refinement_diff_1D X hM_nn hδ_pos.le hM P₀ P hmesh tags
  have hQ : ‖riemannSum X (commonRefinement P P₀) τ - I‖ < ε / 2 :=
    hP₀ (commonRefinement P P₀) (commonRefinement_refines_right P P₀) τ
  have hdiff_lt : ((P₀.intervals + 1 : ℕ) : ℝ) * (2 * M * δ) < ε / 2 := by
    dsimp only [δ]
    have hpos1 : (0 : ℝ) < ((P₀.intervals + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < M + 1 := by linarith
    have hcalc : ((P₀.intervals + 1 : ℕ) : ℝ) *
        (2 * M * (ε / (4 * ((P₀.intervals + 1 : ℕ) : ℝ) * (M + 1)))) =
        (ε / 2) * (M / (M + 1)) := by
      field_simp
      ring
    rw [hcalc]
    have hfrac : M / (M + 1) < 1 := (div_lt_one hpos2).mpr (by linarith)
    nlinarith
  have htri : ‖riemannSum X P tags - I‖ ≤
      ‖riemannSum X P tags - riemannSum X (commonRefinement P P₀) τ‖ +
      ‖riemannSum X (commonRefinement P P₀) τ - I‖ := by
    have heq : riemannSum X P tags - I =
        (riemannSum X P tags - riemannSum X (commonRefinement P P₀) τ) +
        (riemannSum X (commonRefinement P P₀) τ - I) := by abel
    rw [heq]; exact norm_add_le _ _
  change ‖(∑ i : Fin P.intervals, P.length i • X (tags i).val) -
      (∑ k : Fin (commonRefinement P P₀).intervals,
        (commonRefinement P P₀).length k • X (τ k).val)‖ ≤ _ at hdiff
  change ‖riemannSum X P tags - riemannSum X (commonRefinement P P₀) τ‖ ≤ _ at hdiff
  linarith

private lemma mesh_imp_allSeq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ENNReal} [Fact (1 ≤ p)] {a b : ℝ} {X : ℝ → Lp ℝ p μ} {I : Lp ℝ p μ}
    (hmesh : MeshRiemannInt X a b I) : AllSeqRiemannInt X a b I := by
  intro P hP tags
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hmesh ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hP δ hδ)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  exact hδ' (P n) (hN n hn) (tags n)

private lemma allSeq_imp_seq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ENNReal} [Fact (1 ≤ p)] {a b : ℝ} (hab : a < b) {X : ℝ → Lp ℝ p μ} {I : Lp ℝ p μ}
    (hall : AllSeqRiemannInt X a b I) : SeqRiemannInt X a b I :=
  ⟨uniformPartition hab, uniformPartition_mesh hab, hall (uniformPartition hab) (uniformPartition_mesh hab)⟩

private lemma part2_equivalences :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (p : ENNReal) [Fact (1 ≤ p)], p < ⊤ → ∀ (a b : ℝ), a < b →
        ∀ (X : ℝ → Lp ℝ p μ) (I : Lp ℝ p μ),
          (SeqRiemannInt X a b I ↔ AllSeqRiemannInt X a b I) ∧
          (SeqRiemannInt X a b I ↔ RefinementRiemannInt X a b I) ∧
          (SeqRiemannInt X a b I ↔ MeshRiemannInt X a b I) := by
  intro Ω _ μ _ p _ _ a b hab X I
  have hsr : SeqRiemannInt X a b I → RefinementRiemannInt X a b I := seq_imp_refinement
  have hrm : RefinementRiemannInt X a b I → MeshRiemannInt X a b I := refinement_imp_mesh hab
  have hma : MeshRiemannInt X a b I → AllSeqRiemannInt X a b I := mesh_imp_allSeq
  have has : AllSeqRiemannInt X a b I → SeqRiemannInt X a b I := allSeq_imp_seq hab
  exact ⟨⟨fun h => hma (hrm (hsr h)), has⟩,
    ⟨hsr, fun h => has (hma (hrm h))⟩,
    ⟨fun h => hrm (hsr h), fun h => has (hma h)⟩⟩

/-!
## Part 4. Question 6 positive directions (Boundedness and Lebesgue sufficiency)
-/

private lemma lebesgue_sufficiency {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ENNReal} [Fact (1 ≤ p)] {a b : ℝ} (hab : a < b) (X : ℝ → Lp ℝ p μ)
    (M : ℝ) (hM : ∀ t ∈ Set.Icc a b, ‖X t‖ ≤ M)
    (hnull : volume {t ∈ Set.Icc a b | ¬ ContinuousWithinAt X (Set.Icc a b) t} = 0) :
    ∃ I : Lp ℝ p μ, MeshRiemannInt X a b I := by
  classical
  have hM_nn : 0 ≤ M := (norm_nonneg (X a)).trans (hM a (Set.left_mem_Icc.mpr hab.le))
  let N : Set ℝ := {t ∈ Set.Icc a b | ¬ ContinuousWithinAt X (Set.Icc a b) t}
  -- First prove the Cauchy mesh property
  have hcauchy : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (P₁ P₂ : Partition a b), (∀ i, P₁.length i < δ) → (∀ j, P₂.length j < δ) →
        ∀ (t₁ : P₁.Tags) (t₂ : P₂.Tags), ‖riemannSum X P₁ t₁ - riemannSum X P₂ t₂‖ < ε := by
    intro ε hε
    let η : ℝ := ε / (4 * ((b - a) + M + 1))
    have hη_pos : 0 < η := by
      dsimp only [η]
      have : 0 < (b - a) + M + 1 := by linarith
      positivity
    obtain ⟨U, hNU, hU_open, hU_vol⟩ :=
      Set.exists_isOpen_lt_of_lt N (ENNReal.ofReal η) (by rw [hnull]; exact ENNReal.ofReal_pos.mpr hη_pos)
    have hcont_ball : ∀ t : {t : ℝ // t ∈ Set.Icc a b \ U},
        ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Set.Icc a b, dist s t.1 < r → ‖X s - X t.1‖ < η := by
      intro t
      have hc : ContinuousWithinAt X (Set.Icc a b) t.1 := by
        by_contra hnc
        exact t.2.2 (hNU ⟨t.2.1, hnc⟩)
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hc
      obtain ⟨r, hr, hr'⟩ := hc η hη_pos
      exact ⟨r, hr, fun s hs hdist => by simpa [dist_eq_norm] using hr' hs hdist⟩
    let rOf : {t : ℝ // t ∈ Set.Icc a b \ U} → ℝ := fun t => Classical.choose (hcont_ball t)
    have hrOf : ∀ t, 0 < rOf t ∧ ∀ s ∈ Set.Icc a b, dist s t.1 < rOf t → ‖X s - X t.1‖ < η :=
      fun t => Classical.choose_spec (hcont_ball t)
    let cover : Option {t : ℝ // t ∈ Set.Icc a b \ U} → Set ℝ
      | none => U
      | some t => Metric.ball t.1 (rOf t)
    have hcov_open : ∀ o, IsOpen (cover o) := by
      rintro (_ | t)
      · exact hU_open
      · exact Metric.isOpen_ball
    have hcov_sub : Set.Icc a b ⊆ ⋃ o, cover o := by
      intro x hx
      by_cases hxU : x ∈ U
      · exact Set.mem_iUnion.mpr ⟨none, hxU⟩
      · exact Set.mem_iUnion.mpr ⟨some ⟨x, hx, hxU⟩, Metric.mem_ball_self (hrOf ⟨x, hx, hxU⟩).1⟩
    obtain ⟨δ, hδ_pos, hδ_leb⟩ :=
      lebesgue_number_lemma_of_metric isCompact_Icc hcov_open hcov_sub
    have hstep : ∀ (P Q : Partition a b), Q.Refines P → (∀ i, P.length i < δ) →
        ∀ (tP : P.Tags) (tQ : Q.Tags), ‖riemannSum X P tP - riemannSum X Q tQ‖ < ε / 2 := by
      intro P Q hRef hmeshP tP tQ
      obtain ⟨idx, hmono, hspec, h0, hl⟩ := refinement_index_map hRef
      obtain ⟨_, hsub, hsum_len, _, _⟩ := refinement_subinterval_basic idx hmono hspec h0 hl
      let K := refinementK idx
      have hdiff_eq : riemannSum X P tP - riemannSum X Q tQ =
          ∑ i : Fin P.intervals, ∑ k ∈ K i, Q.length k • (X (tP i).val - X (tQ k).val) := by
        dsimp only [riemannSum]
        rw [refinement_sum_eq idx hmono hspec h0 hl (fun k => Q.length k • X (tQ k).val),
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← hsum_len i, Finset.sum_smul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [smul_sub]
      let Bad : Finset (Fin P.intervals) :=
        Finset.univ.filter (fun i => Set.Ioo (P.endpoint i.castSucc) (P.endpoint i.succ) ⊆ U)
      have hBad_len : ∑ i ∈ Bad, P.length i ≤ η := by
        have hdisj : Set.PairwiseDisjoint (Bad : Set (Fin P.intervals))
            (fun i => Set.Ioo (P.endpoint i.castSucc) (P.endpoint i.succ)) := by
          intro i₁ _ i₂ _ hne
          dsimp only [Function.onFun]
          rw [Set.disjoint_left]
          intro x hx1 hx2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : P.endpoint i₁.succ ≤ P.endpoint i₂.castSucc :=
              P.increasing.monotone (show i₁.succ ≤ i₂.castSucc by show i₁.val + 1 ≤ i₂.val; omega)
            linarith [hx1.2, hx2.1]
          · have : P.endpoint i₂.succ ≤ P.endpoint i₁.castSucc :=
              P.increasing.monotone (show i₂.succ ≤ i₁.castSucc by show i₂.val + 1 ≤ i₁.val; omega)
            linarith [hx2.2, hx1.1]
        have hsubU : (⋃ i ∈ Bad, Set.Ioo (P.endpoint i.castSucc) (P.endpoint i.succ)) ⊆ U := by
          intro x hx
          simp only [Set.mem_iUnion] at hx
          obtain ⟨i, hi, hxi⟩ := hx
          exact (Finset.mem_filter.mp hi).2 hxi
        have hvol_eq : volume (⋃ i ∈ Bad, Set.Ioo (P.endpoint i.castSucc) (P.endpoint i.succ)) =
            ∑ i ∈ Bad, ENNReal.ofReal (P.length i) := by
          rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ioo)]
          apply Finset.sum_congr rfl
          intro i _
          exact Real.volume_Ioo
        have hvol_le : ∑ i ∈ Bad, ENNReal.ofReal (P.length i) ≤ ENNReal.ofReal η := by
          rw [← hvol_eq]
          exact (measure_mono hsubU).trans hU_vol.le
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (partition_length_pos P i).le)] at hvol_le
        exact (ENNReal.ofReal_le_ofReal_iff hη_pos.le).mp hvol_le
      have hgood_bound : ∀ i : Fin P.intervals, i ∉ Bad →
          ‖∑ k ∈ K i, Q.length k • (X (tP i).val - X (tQ k).val)‖ ≤ P.length i * (2 * η) := by
        intro i hi
        have hleft : P.endpoint i.castSucc ∈ Set.Icc a b := partition_endpoint_mem_Icc P i.castSucc
        obtain ⟨o, ho⟩ := hδ_leb (P.endpoint i.castSucc) hleft
        have hIcc_ball : Set.Icc (P.endpoint i.castSucc) (P.endpoint i.succ) ⊆
            Metric.ball (P.endpoint i.castSucc) δ := by
          intro x hx
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
          have : x - P.endpoint i.castSucc ≤ P.length i := sub_le_sub_right hx.2 _
          exact lt_of_le_of_lt this (hmeshP i)
        cases o with
        | none =>
          exfalso
          apply hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Set.Ioo_subset_Icc_self.trans (hIcc_ball.trans ho)⟩
        | some t =>
          calc
            ‖∑ k ∈ K i, Q.length k • (X (tP i).val - X (tQ k).val)‖
                ≤ ∑ k ∈ K i, ‖Q.length k • (X (tP i).val - X (tQ k).val)‖ := norm_sum_le _ _
            _ ≤ ∑ k ∈ K i, Q.length k * (2 * η) := by
                  apply Finset.sum_le_sum
                  intro k hk
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (partition_length_pos Q k)]
                  have hp_mem : (tP i).val ∈ Set.Icc a b :=
                    ⟨(partition_endpoint_mem_Icc P i.castSucc).1.trans (tP i).2.1,
                     (tP i).2.2.trans (partition_endpoint_mem_Icc P i.succ).2⟩
                  have hq_sub := hsub i k hk (tQ k).2
                  have hq_mem : (tQ k).val ∈ Set.Icc a b :=
                    ⟨(partition_endpoint_mem_Icc P i.castSucc).1.trans hq_sub.1,
                     hq_sub.2.trans (partition_endpoint_mem_Icc P i.succ).2⟩
                  have hp_ball : dist (tP i).val t.1 < rOf t :=
                    Metric.mem_ball.mp (ho (hIcc_ball (tP i).2))
                  have hq_ball : dist (tQ k).val t.1 < rOf t :=
                    Metric.mem_ball.mp (ho (hIcc_ball hq_sub))
                  have h1 := (hrOf t).2 (tP i).val hp_mem hp_ball
                  have h2 := (hrOf t).2 (tQ k).val hq_mem hq_ball
                  have htri : ‖X (tP i).val - X (tQ k).val‖ ≤ 2 * η := by
                    have heq : X (tP i).val - X (tQ k).val =
                        (X (tP i).val - X t.1) - (X (tQ k).val - X t.1) := by abel
                    rw [heq]; linarith [norm_sub_le (X (tP i).val - X t.1) (X (tQ k).val - X t.1)]
                  exact mul_le_mul_of_nonneg_left htri (partition_length_pos Q k).le
            _ = P.length i * (2 * η) := by rw [← Finset.sum_mul, hsum_len i]
      have hbad_bound : ∀ i : Fin P.intervals,
          ‖∑ k ∈ K i, Q.length k • (X (tP i).val - X (tQ k).val)‖ ≤ P.length i * (2 * M) := by
        intro i
        have hp_mem : (tP i).val ∈ Set.Icc a b :=
          ⟨(partition_endpoint_mem_Icc P i.castSucc).1.trans (tP i).2.1,
           (tP i).2.2.trans (partition_endpoint_mem_Icc P i.succ).2⟩
        calc
          ‖∑ k ∈ K i, Q.length k • (X (tP i).val - X (tQ k).val)‖
              ≤ ∑ k ∈ K i, ‖Q.length k • (X (tP i).val - X (tQ k).val)‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ K i, Q.length k * (2 * M) := by
                apply Finset.sum_le_sum
                intro k hk
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (partition_length_pos Q k)]
                have hq_mem : (tQ k).val ∈ Set.Icc a b :=
                  ⟨(partition_endpoint_mem_Icc Q k.castSucc).1.trans (tQ k).2.1,
                   (tQ k).2.2.trans (partition_endpoint_mem_Icc Q k.succ).2⟩
                have htri : ‖X (tP i).val - X (tQ k).val‖ ≤ 2 * M :=
                  (norm_sub_le _ _).trans (by linarith [hM _ hp_mem, hM _ hq_mem])
                exact mul_le_mul_of_nonneg_left htri (partition_length_pos Q k).le
          _ = P.length i * (2 * M) := by rw [← Finset.sum_mul, hsum_len i]
      rw [hdiff_eq]
      calc
        ‖∑ i : Fin P.intervals, ∑ k ∈ K i, Q.length k • (X (tP i).val - X (tQ k).val)‖
            ≤ ∑ i : Fin P.intervals, ‖∑ k ∈ K i, Q.length k • (X (tP i).val - X (tQ k).val)‖ :=
              norm_sum_le _ _
        _ = (∑ i ∈ Bad, ‖∑ k ∈ K i, Q.length k • (X (tP i).val - X (tQ k).val)‖) +
            (∑ i ∈ Finset.univ \ Bad, ‖∑ k ∈ K i, Q.length k • (X (tP i).val - X (tQ k).val)‖) := by
              rw [add_comm, Finset.sum_sdiff (Finset.subset_univ Bad)]
        _ ≤ (∑ i ∈ Bad, P.length i * (2 * M)) +
            (∑ i ∈ Finset.univ \ Bad, P.length i * (2 * η)) := by
              apply add_le_add
              · exact Finset.sum_le_sum fun i _ => hbad_bound i
              · exact Finset.sum_le_sum fun i hi => hgood_bound i (Finset.mem_sdiff.mp hi).2
        _ ≤ η * (2 * M) + (b - a) * (2 * η) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
              apply add_le_add
              · exact mul_le_mul_of_nonneg_right hBad_len (by linarith)
              · have hle_ba : ∑ i ∈ Finset.univ \ Bad, P.length i ≤ b - a := by
                  rw [← partition_sum_length P]
                  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun i _ _ => (partition_length_pos P i).le
                exact mul_le_mul_of_nonneg_right hle_ba (by linarith)
        _ < ε / 2 := by
              have hcalc : η * (2 * M) + (b - a) * (2 * η) = 2 * ((b - a) + M) * η := by ring
              rw [hcalc]
              dsimp only [η]
              have hpos : 0 < (b - a) + M + 1 := by linarith
              have h1 : 2 * ((b - a) + M) * (ε / (4 * ((b - a) + M + 1))) =
                  (ε / 2) * (((b - a) + M) / ((b - a) + M + 1)) := by
                field_simp; ring
              rw [h1]
              have hfrac : ((b - a) + M) / ((b - a) + M + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
              nlinarith
    refine ⟨δ, hδ_pos, fun P₁ P₂ h1 h2 t₁ t₂ => ?_⟩
    let Q := commonRefinement P₁ P₂
    let tQ := partition_leftTags Q
    have hA := hstep P₁ Q (commonRefinement_refines_left P₁ P₂) h1 t₁ tQ
    have hB := hstep P₂ Q (commonRefinement_refines_right P₁ P₂) h2 t₂ tQ
    have htri : ‖riemannSum X P₁ t₁ - riemannSum X P₂ t₂‖ ≤
        ‖riemannSum X P₁ t₁ - riemannSum X Q tQ‖ + ‖riemannSum X P₂ t₂ - riemannSum X Q tQ‖ := by
      have heq : riemannSum X P₁ t₁ - riemannSum X P₂ t₂ =
          (riemannSum X P₁ t₁ - riemannSum X Q tQ) - (riemannSum X P₂ t₂ - riemannSum X Q tQ) := by
        abel
      rw [heq]; exact norm_sub_le _ _
    linarith
  -- Completeness of Lp produces the limit I
  let u : ℕ → Lp ℝ p μ := fun n => riemannSum X (uniformPartition hab n) (partition_leftTags _)
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := hcauchy ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (uniformPartition_mesh hab δ hδ)
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    exact hδ' (uniformPartition hab n) (uniformPartition hab m) (hN n hn) (hN m hm) _ _
  obtain ⟨I, hI⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  refine ⟨I, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδ'⟩ := hcauchy (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun P hmeshP tags => ?_⟩
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (uniformPartition_mesh hab δ hδ)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hI (ε / 2) (half_pos hε)
  let n := max N₁ N₂
  have h1 := hδ' P (uniformPartition hab n) hmeshP (hN₁ n (le_max_left _ _)) tags (partition_leftTags _)
  have h2 : ‖u n - I‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₂ n (le_max_right _ _)
  have htri : ‖riemannSum X P tags - I‖ ≤ ‖riemannSum X P tags - u n‖ + ‖u n - I‖ := by
    have heq : riemannSum X P tags - I = (riemannSum X P tags - u n) + (u n - I) := by abel
    rw [heq]; exact norm_add_le _ _
  linarith

private lemma part3_bounded_and_lebesgue :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (p : ENNReal) [Fact (1 ≤ p)], p < ⊤ → ∀ (a b : ℝ), a < b →
        ∀ (X : ℝ → Lp ℝ p μ),
          ((∃ I : Lp ℝ p μ, MeshRiemannInt X a b I) →
            ∃ M : ℝ, ∀ t ∈ Set.Icc a b, ‖X t‖ ≤ M) ∧
          ((∃ M : ℝ, ∀ t ∈ Set.Icc a b, ‖X t‖ ≤ M) →
            volume {t ∈ Set.Icc a b | ¬ ContinuousWithinAt X (Set.Icc a b) t} = 0 →
            ∃ I : Lp ℝ p μ, MeshRiemannInt X a b I) := by
  intro Ω _ μ _ p _ _ a b hab X
  refine ⟨?_, ?_⟩
  · rintro ⟨I, hmesh⟩
    obtain ⟨δ, hδ, hδ'⟩ := hmesh 1 zero_lt_one
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (uniformPartition_mesh hab δ hδ)
    obtain ⟨M, _, hM⟩ := bounded_of_uniform_partition_bound hab X (uniformPartition hab N) I
      (fun t => hδ' (uniformPartition hab N) (hN N (le_refl N)) t)
    exact ⟨M, hM⟩
  · rintro ⟨M, hM⟩ hnull
    exact lebesgue_sufficiency hab X M hM hnull

/-!
## Part 5. Question 6 counterexample and Question 3 Darboux failure (i.i.d. Rademacher process)
-/

private noncomputable def bernHalf : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false

private lemma bernHalf_isProbability : IsProbabilityMeasure bernHalf := by
  constructor
  rw [bernHalf, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one]
  exact ENNReal.inv_two_add_inv_two

private noncomputable def radMeasure : Measure (ℝ → Bool) :=
  Measure.infinitePi (fun _ : ℝ => bernHalf)

private lemma radMeasure_isProbability : IsProbabilityMeasure radMeasure := by
  have : IsProbabilityMeasure bernHalf := bernHalf_isProbability
  have : ∀ _ : ℝ, IsProbabilityMeasure bernHalf := fun _ => bernHalf_isProbability
  constructor
  have h := Measure.infinitePi_map_eval (fun _ : ℝ => bernHalf) (0 : ℝ)
  have h1 : (Measure.map (fun x : ℝ → Bool => x 0) radMeasure) Set.univ = 1 := by
    rw [radMeasure, h, measure_univ]
  rwa [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ, Set.preimage_univ] at h1

private def radSign (b : Bool) : ℝ := if b then 1 else -1

private def radFun (t : ℝ) (ω : ℝ → Bool) : ℝ := radSign (ω t)

private lemma radFun_measurable (t : ℝ) : Measurable (radFun t) :=
  (measurable_of_countable radSign).comp (measurable_pi_apply t)

private lemma radFun_memLp (p : ENNReal) (t : ℝ) : MemLp (radFun t) p radMeasure := by
  have : IsProbabilityMeasure radMeasure := radMeasure_isProbability
  refine MemLp.of_bound (radFun_measurable t).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  unfold radFun radSign
  cases ω t <;> simp

private noncomputable def radX (p : ENNReal) (t : ℝ) : Lp ℝ p radMeasure :=
  (radFun_memLp p t).toLp (radFun t)

private lemma integral_bernHalf (g : Bool → ℝ) :
    ∫ b, g b ∂bernHalf = (g true + g false) / 2 := by
  have h1 : Integrable g ((2⁻¹ : ENNReal) • Measure.dirac true) :=
    Integrable.smul_measure (integrable_dirac (by norm_num)) (by norm_num)
  have h2 : Integrable g ((2⁻¹ : ENNReal) • Measure.dirac false) :=
    Integrable.smul_measure (integrable_dirac (by norm_num)) (by norm_num)
  rw [bernHalf, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private lemma rad_exp_integral (F : Finset ℝ) (w : ℝ → ℝ) :
    ∫ ω, Real.exp (∑ s ∈ F, w s * radFun s ω) ∂radMeasure =
      ∏ s ∈ F, Real.cosh (w s) := by
  have : IsProbabilityMeasure bernHalf := bernHalf_isProbability
  have : ∀ _ : ℝ, IsProbabilityMeasure bernHalf := fun _ => bernHalf_isProbability
  have : IsProbabilityMeasure radMeasure := radMeasure_isProbability
  have hmap : Measure.map F.restrict radMeasure = Measure.pi (fun _ : F => bernHalf) :=
    Measure.infinitePi_map_restrict (fun _ : ℝ => bernHalf)
  let g : (F → Bool) → ℝ := fun x => ∏ s : F, Real.exp (w s.1 * radSign (x s))
  have hcomp : (fun ω : ℝ → Bool => Real.exp (∑ s ∈ F, w s * radFun s ω)) =
      fun ω => g (F.restrict ω) := by
    funext ω
    dsimp only [g, radFun]
    rw [Real.exp_sum, ← Finset.prod_coe_sort F]
    rfl
  have hg_meas : AEStronglyMeasurable g (Measure.map F.restrict radMeasure) :=
    (measurable_of_countable g).aestronglyMeasurable
  rw [hcomp, ← integral_map (Finset.measurable_restrict F).aemeasurable hg_meas, hmap]
  dsimp only [g]
  rw [integral_fintype_prod_eq_prod (fun (s : F) (b : Bool) => Real.exp (w s.1 * radSign b))]
  rw [← Finset.prod_coe_sort F]
  apply Finset.prod_congr rfl
  intro s _
  rw [integral_bernHalf]
  simp only [radSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg, Real.cosh_eq]

private lemma rad_even_moment_bound (m : ℕ) (F : Finset ℝ) (w : ℝ → ℝ) :
    ∫ ω, (∑ s ∈ F, w s * radFun s ω) ^ (2 * m) ∂radMeasure ≤
      2 * ((2 * m).factorial : ℝ) * Real.exp (1 / 2) * (∑ s ∈ F, (w s) ^ 2) ^ m := by
  have : IsProbabilityMeasure radMeasure := radMeasure_isProbability
  let V : ℝ := ∑ s ∈ F, (w s) ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hV0 : V = 0
  · have hw0 : ∀ s ∈ F, w s = 0 := by
      intro s hs
      have hsq0 : (w s) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hV0 s hs
      exact sq_eq_zero_iff.mp hsq0
    have hZ0 : ∀ ω, (∑ s ∈ F, w s * radFun s ω) = 0 := fun ω =>
      Finset.sum_eq_zero fun s hs => by rw [hw0 s hs, zero_mul]
    simp_rw [hZ0]
    cases m with
    | zero =>
      simp only [mul_zero, pow_zero, integral_const, probReal_univ, one_smul, Nat.factorial_zero,
        Nat.cast_one, mul_one]
      have : (1 : ℝ) ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
      linarith
    | succ m =>
      simp only [zero_pow (by omega : 2 * (m + 1) ≠ 0), integral_zero]
      exact mul_nonneg (by positivity) (pow_nonneg hV_nn _)
  · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
    let lam : ℝ := (Real.sqrt V)⁻¹
    have hlam_pos : 0 < lam := inv_pos.mpr (Real.sqrt_pos.mpr hV_pos)
    have hlam_sq : lam ^ 2 * V = 1 := by
      dsimp only [lam]
      rw [inv_pow, Real.sq_sqrt hV_nn, inv_mul_cancel₀ (ne_of_gt hV_pos)]
    let Z : (ℝ → Bool) → ℝ := fun ω => ∑ s ∈ F, w s * radFun s ω
    have hZ_meas : Measurable Z :=
      Finset.measurable_sum F fun s _ => measurable_const.mul (radFun_measurable s)
    have hZ_bd : ∀ ω, |Z ω| ≤ ∑ s ∈ F, |w s| := by
      intro ω
      calc
        |∑ s ∈ F, w s * radFun s ω| ≤ ∑ s ∈ F, |w s * radFun s ω| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s ∈ F, |w s| := by
              apply Finset.sum_congr rfl; intro s _
              rw [abs_mul]; unfold radFun radSign; cases ω s <;> simp
    have hpt : ∀ ω, (lam * Z ω) ^ (2 * m) / ((2 * m).factorial : ℝ) ≤
        Real.exp (lam * Z ω) + Real.exp (-(lam * Z ω)) := by
      intro ω
      have h1 : |lam * Z ω| ^ (2 * m) / ((2 * m).factorial : ℝ) ≤ Real.exp |lam * Z ω| :=
        Real.pow_div_factorial_le_exp |lam * Z ω| (abs_nonneg _) (2 * m)
      have hpow : |lam * Z ω| ^ (2 * m) = (lam * Z ω) ^ (2 * m) := by
        rw [pow_mul, sq_abs, ← pow_mul]
      rw [hpow] at h1
      have h2 : Real.exp |lam * Z ω| ≤ Real.exp (lam * Z ω) + Real.exp (-(lam * Z ω)) := by
        rcases le_or_gt 0 (lam * Z ω) with h | h
        · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(lam * Z ω))]
        · rw [abs_of_neg h]; linarith [Real.exp_pos (lam * Z ω)]
      exact h1.trans h2
    have hint_lhs : Integrable (fun ω => (lam * Z ω) ^ (2 * m) / ((2 * m).factorial : ℝ)) radMeasure := by
      refine Integrable.of_bound ((measurable_const.mul hZ_meas).pow_const _ |>.div_const _).aestronglyMeasurable
        ((lam * ∑ s ∈ F, |w s|) ^ (2 * m) / ((2 * m).factorial : ℝ)) ?_
      refine Filter.Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_pos hlam_pos,
        abs_of_pos (by positivity : (0 : ℝ) < ((2 * m).factorial : ℝ))]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hZ_bd ω) hlam_pos.le) _)
        (by positivity)
    have hint_e1 : Integrable (fun ω => Real.exp (lam * Z ω)) radMeasure := by
      refine Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul hZ_meas)).aestronglyMeasurable
        (Real.exp (lam * ∑ s ∈ F, |w s|)) ?_
      refine Filter.Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul, abs_of_pos hlam_pos]
        exact mul_le_mul_of_nonneg_left (hZ_bd ω) hlam_pos.le))
    have hint_e2 : Integrable (fun ω => Real.exp (-(lam * Z ω))) radMeasure := by
      refine Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul hZ_meas).neg).aestronglyMeasurable
        (Real.exp (lam * ∑ s ∈ F, |w s|)) ?_
      refine Filter.Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (by
        rw [abs_mul, abs_of_pos hlam_pos]
        exact mul_le_mul_of_nonneg_left (hZ_bd ω) hlam_pos.le))
    have hint_le := integral_mono hint_lhs (hint_e1.add hint_e2) hpt
    have he1 : ∫ ω, Real.exp (lam * Z ω) ∂radMeasure = ∏ s ∈ F, Real.cosh (lam * w s) := by
      have hrew : ∀ ω, lam * Z ω = ∑ s ∈ F, (lam * w s) * radFun s ω := fun ω => by
        dsimp only [Z]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
      simp_rw [hrew]
      exact rad_exp_integral F (fun s => lam * w s)
    have he2 : ∫ ω, Real.exp (-(lam * Z ω)) ∂radMeasure = ∏ s ∈ F, Real.cosh (lam * w s) := by
      have hrew : ∀ ω, -(lam * Z ω) = ∑ s ∈ F, (-lam * w s) * radFun s ω := fun ω => by
        dsimp only [Z]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro s _; ring
      simp_rw [hrew]
      rw [rad_exp_integral F (fun s => -lam * w s)]
      apply Finset.prod_congr rfl; intro s _
      rw [neg_mul, Real.cosh_neg]
    have hprod_le : ∏ s ∈ F, Real.cosh (lam * w s) ≤ Real.exp (1 / 2) := by
      calc
        ∏ s ∈ F, Real.cosh (lam * w s)
            ≤ ∏ s ∈ F, Real.exp ((lam * w s) ^ 2 / 2) :=
              Finset.prod_le_prod (fun s _ => (Real.cosh_pos _).le)
                (fun s _ => Real.cosh_le_exp_half_sq _)
        _ = Real.exp (∑ s ∈ F, (lam * w s) ^ 2 / 2) := (Real.exp_sum F _).symm
        _ = Real.exp (1 / 2) := by
              congr 1
              have : ∑ s ∈ F, (lam * w s) ^ 2 / 2 = (lam ^ 2 * V) / 2 := by
                dsimp only [V]
                rw [Finset.mul_sum, Finset.sum_div]
                apply Finset.sum_congr rfl; intro s _; ring
              rw [this, hlam_sq]
    simp only [Pi.add_apply] at hint_le
    rw [integral_add hint_e1 hint_e2, he1, he2] at hint_le
    have hfact_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) := by positivity
    have hpow_lam : lam ^ (2 * m) * V ^ m = 1 := by
      rw [pow_mul, ← mul_pow, hlam_sq, one_pow]
    have hlhs_eq : ∫ ω, (lam * Z ω) ^ (2 * m) / ((2 * m).factorial : ℝ) ∂radMeasure =
        lam ^ (2 * m) / ((2 * m).factorial : ℝ) * ∫ ω, (Z ω) ^ (2 * m) ∂radMeasure := by
      have hrew : ∀ ω, (lam * Z ω) ^ (2 * m) / ((2 * m).factorial : ℝ) =
          (lam ^ (2 * m) / ((2 * m).factorial : ℝ)) * (Z ω) ^ (2 * m) := fun ω => by
        rw [mul_pow]; ring
      simp_rw [hrew, integral_const_mul]
    rw [hlhs_eq] at hint_le
    have hscale : (lam ^ (2 * m) / ((2 * m).factorial : ℝ)) * (∫ ω, (Z ω) ^ (2 * m) ∂radMeasure) ≤
        2 * Real.exp (1 / 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hscale
      (show 0 ≤ ((2 * m).factorial : ℝ) * V ^ m by positivity)
    have hleft : (((2 * m).factorial : ℝ) * V ^ m) *
        ((lam ^ (2 * m) / ((2 * m).factorial : ℝ)) * ∫ ω, (Z ω) ^ (2 * m) ∂radMeasure) =
        ∫ ω, (Z ω) ^ (2 * m) ∂radMeasure := by
      have hne : ((2 * m).factorial : ℝ) ≠ 0 := ne_of_gt hfact_pos
      calc
        (((2 * m).factorial : ℝ) * V ^ m) *
            ((lam ^ (2 * m) / ((2 * m).factorial : ℝ)) * ∫ ω, (Z ω) ^ (2 * m) ∂radMeasure)
            = (lam ^ (2 * m) * V ^ m) * ∫ ω, (Z ω) ^ (2 * m) ∂radMeasure := by
                field_simp
        _ = ∫ ω, (Z ω) ^ (2 * m) ∂radMeasure := by rw [hpow_lam, one_mul]
    rw [hleft] at hmul
    linarith

private lemma radX_mesh_zero (p : ENNReal) [Fact (1 ≤ p)] (hp : p < ⊤) {a b : ℝ} (hab : a < b) :
    MeshRiemannInt (radX p) a b 0 := by
  classical
  have : IsProbabilityMeasure radMeasure := radMeasure_isProbability
  let m : ℕ := Nat.ceil p.toReal + 1
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have hp_le : p ≤ ((2 * m : ℕ) : ENNReal) := by
    have h1 : p.toReal ≤ (2 * m : ℕ) := by
      have hc : p.toReal ≤ (Nat.ceil p.toReal : ℝ) := Nat.le_ceil p.toReal
      have h2 : (Nat.ceil p.toReal : ℝ) ≤ (2 * m : ℕ) := by
        dsimp only [m]; push_cast; linarith
      exact hc.trans h2
    rw [← ENNReal.ofReal_toReal (ne_of_lt hp), ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal h1
  let C : ℝ := (2 * ((2 * m).factorial : ℝ) * Real.exp (1 / 2)) ^ ((2 * m : ℝ)⁻¹)
  have hC_pos : 0 < C := by
    dsimp only [C]
    exact Real.rpow_pos_of_pos
      (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Real.exp_pos _)) _
  intro ε hε
  let δ : ℝ := (ε / (2 * C)) ^ 2 / (2 * (b - a))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hba : 0 < b - a := sub_pos.mpr hab
    positivity
  refine ⟨δ, hδ_pos, fun P hmesh tags => ?_⟩
  rw [sub_zero]
  let F : Finset ℝ := Finset.univ.image (fun i : Fin P.intervals => (tags i).val)
  let w : ℝ → ℝ := fun s =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin P.intervals => (tags i).val = s), P.length i
  have hsum_group : riemannSum (radX p) P tags = ∑ s ∈ F, w s • radX p s := by
    dsimp only [riemannSum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin P.intervals => (tags i).val)
      (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    apply Finset.sum_congr rfl
    intro s _
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin P.intervals => (tags i).val = s),
          P.length i • radX p (tags i).val =
        ∑ i ∈ Finset.univ.filter (fun i : Fin P.intervals => (tags i).val = s),
          P.length i • radX p s := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, ← Finset.sum_smul]
  have hw_le : ∀ s ∈ F, w s ≤ 2 * δ := by
    intro s _
    let S := Finset.univ.filter (fun i : Fin P.intervals => (tags i).val = s)
    have hcard : S.card ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ S.card := by omega
      obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq h3
      let e : Fin 3 ↪o Fin P.intervals := T.orderEmbOfFin hT3
      have h0 : e 0 ∈ S := hTS (Finset.orderEmbOfFin_mem T hT3 0)
      have h1 : e 1 ∈ S := hTS (Finset.orderEmbOfFin_mem T hT3 1)
      have h2 : e 2 ∈ S := hTS (Finset.orderEmbOfFin_mem T hT3 2)
      have hs0 : (tags (e 0)).val = s := (Finset.mem_filter.mp h0).2
      have hs2 : (tags (e 2)).val = s := (Finset.mem_filter.mp h2).2
      have hlt01 : (e 0).val < (e 1).val := e.strictMono (by decide : (0 : Fin 3) < 1)
      have hlt12 : (e 1).val < (e 2).val := e.strictMono (by decide : (1 : Fin 3) < 2)
      have hp1 : P.endpoint (e 0).succ ≤ P.endpoint (e 1).castSucc :=
        P.increasing.monotone (show (e 0).succ ≤ (e 1).castSucc by show (e 0).val + 1 ≤ (e 1).val; omega)
      have hp2 : P.endpoint (e 1).castSucc < P.endpoint (e 1).succ :=
        P.increasing (Fin.castSucc_lt_succ (i := e 1))
      have hp3 : P.endpoint (e 1).succ ≤ P.endpoint (e 2).castSucc :=
        P.increasing.monotone (show (e 1).succ ≤ (e 2).castSucc by show (e 1).val + 1 ≤ (e 2).val; omega)
      have hb0 : s ≤ P.endpoint (e 0).succ := hs0 ▸ (tags (e 0)).2.2
      have hb2 : P.endpoint (e 2).castSucc ≤ s := hs2 ▸ (tags (e 2)).2.1
      linarith
    calc
      w s = ∑ i ∈ S, P.length i := rfl
      _ ≤ ∑ _i ∈ S, δ := Finset.sum_le_sum fun i _ => (hmesh i).le
      _ = (S.card : ℝ) * δ := by simp
      _ ≤ 2 * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hδ_pos.le
  have hw_nn : ∀ s, 0 ≤ w s := fun s => Finset.sum_nonneg fun i _ => (partition_length_pos P i).le
  have hw_sum : ∑ s ∈ F, w s = b - a := by
    rw [← partition_sum_length P]
    exact Finset.sum_fiberwise_of_maps_to (g := fun i : Fin P.intervals => (tags i).val)
      (f := P.length) (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hV_le : ∑ s ∈ F, (w s) ^ 2 ≤ 2 * δ * (b - a) := by
    calc
      ∑ s ∈ F, (w s) ^ 2 ≤ ∑ s ∈ F, (2 * δ) * w s := by
            apply Finset.sum_le_sum; intro s hs
            rw [sq]; exact mul_le_mul_of_nonneg_right (hw_le s hs) (hw_nn s)
      _ = 2 * δ * ∑ s ∈ F, w s := (Finset.mul_sum _ _ _).symm
      _ = 2 * δ * (b - a) := by rw [hw_sum]
  let Z : (ℝ → Bool) → ℝ := fun ω => ∑ s ∈ F, w s * radFun s ω
  have hZ_ae : (∑ s ∈ F, w s • radX p s : Lp ℝ p radMeasure) =ᵐ[radMeasure] Z := by
    have h1 : ∀ (s : Finset ℝ), ((∑ x ∈ s, w x • radX p x : Lp ℝ p radMeasure) : (ℝ → Bool) → ℝ) =ᵐ[radMeasure]
        fun ω => ∑ x ∈ s, ((w x • radX p x : Lp ℝ p radMeasure) : (ℝ → Bool) → ℝ) ω := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ p radMeasure] with ω hω
        simpa only [Finset.sum_empty, Pi.zero_apply] using hω
      | insert x t hx ih =>
        rw [Finset.sum_insert hx]
        filter_upwards [Lp.coeFn_add (w x • radX p x) (∑ y ∈ t, w y • radX p y), ih] with ω hadd hih
        rw [hadd, Pi.add_apply, hih, Finset.sum_insert hx]
    have h2 : ∀ s ∈ F, ((w s • radX p s : Lp ℝ p radMeasure) : (ℝ → Bool) → ℝ) =ᵐ[radMeasure]
        fun ω => w s * radFun s ω := by
      intro s _
      filter_upwards [Lp.coeFn_smul (w s) (radX p s), (radFun_memLp p s).coeFn_toLp] with ω hsm hlp
      rw [hsm, Pi.smul_apply, smul_eq_mul]
      dsimp only [radX]
      rw [hlp]
    have h3 : ∀ᵐ ω ∂radMeasure, ∀ s ∈ F,
        ((w s • radX p s : Lp ℝ p radMeasure) : (ℝ → Bool) → ℝ) ω = w s * radFun s ω :=
      (Filter.eventually_all_finset F).mpr h2
    filter_upwards [h1 F, h3] with ω hω1 hω3
    rw [hω1]
    exact Finset.sum_congr rfl fun s hs => hω3 s hs
  have hZ_meas : Measurable Z :=
    Finset.measurable_sum F fun s _ => measurable_const.mul (radFun_measurable s)
  have hnorm_le : ‖riemannSum (radX p) P tags‖ ≤ (eLpNorm Z ((2 * m : ℕ) : ENNReal) radMeasure).toReal := by
    rw [hsum_group, Lp.norm_def, eLpNorm_congr_ae hZ_ae]
    have hle := eLpNorm_le_eLpNorm_of_exponent_le (μ := radMeasure) hp_le hZ_meas.aestronglyMeasurable
    have hfin : eLpNorm Z ((2 * m : ℕ) : ENNReal) radMeasure ≠ ⊤ := by
      have hmem : MemLp Z ((2 * m : ℕ) : ENNReal) radMeasure := by
        refine MemLp.of_bound hZ_meas.aestronglyMeasurable (∑ s ∈ F, |w s|) ?_
        refine Filter.Eventually.of_forall fun ω => ?_
        rw [Real.norm_eq_abs]
        calc
          |∑ s ∈ F, w s * radFun s ω| ≤ ∑ s ∈ F, |w s * radFun s ω| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ s ∈ F, |w s| := by
                apply Finset.sum_congr rfl; intro s _
                rw [abs_mul]; unfold radFun radSign; cases ω s <;> simp
      exact hmem.eLpNorm_ne_top
    exact ENNReal.toReal_mono hfin hle
  have heLp_2m : (eLpNorm Z ((2 * m : ℕ) : ENNReal) radMeasure).toReal =
      (∫ ω, (Z ω) ^ (2 * m) ∂radMeasure) ^ ((2 * m : ℝ)⁻¹) := by
    have h2m_ne : ((2 * m : ℕ) : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2m_top : ((2 * m : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h2m_ne h2m_top]
    simp only [ENNReal.toReal_natCast, one_div]
    rw [← ENNReal.toReal_rpow]
    have hconv : ∀ ω, ‖Z ω‖ₑ ^ ((2 * m : ℕ) : ℝ) = ENNReal.ofReal ((Z ω) ^ (2 * m)) := by
      intro ω
      rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _),
        pow_mul, sq_abs, ← pow_mul]
    simp_rw [hconv]
    have hint_pow : Integrable (fun ω => (Z ω) ^ (2 * m)) radMeasure := by
      refine Integrable.of_bound (hZ_meas.pow_const _).aestronglyMeasurable
        ((∑ s ∈ F, |w s|) ^ (2 * m)) ?_
      refine Filter.Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        calc
          |∑ s ∈ F, w s * radFun s ω| ≤ ∑ s ∈ F, |w s * radFun s ω| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ s ∈ F, |w s| := by
                apply Finset.sum_congr rfl; intro s _
                rw [abs_mul]; unfold radFun radSign; cases ω s <;> simp) _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_pow
      (Filter.Eventually.of_forall fun ω => by dsimp; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _),
      ENNReal.toReal_ofReal (integral_nonneg fun ω => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)]
    push_cast
    rfl
  have hmom := rad_even_moment_bound m F w
  have hV_nn : 0 ≤ ∑ s ∈ F, (w s) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hroot : (∫ ω, (Z ω) ^ (2 * m) ∂radMeasure) ^ ((2 * m : ℝ)⁻¹) ≤
      C * Real.sqrt (2 * δ * (b - a)) := by
    have h1 : (∫ ω, (Z ω) ^ (2 * m) ∂radMeasure) ^ ((2 * m : ℝ)⁻¹) ≤
        (2 * ((2 * m).factorial : ℝ) * Real.exp (1 / 2) * (∑ s ∈ F, (w s) ^ 2) ^ m) ^ ((2 * m : ℝ)⁻¹) :=
      Real.rpow_le_rpow (integral_nonneg fun ω => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
        hmom (by positivity)
    have h2 : (2 * ((2 * m).factorial : ℝ) * Real.exp (1 / 2) * (∑ s ∈ F, (w s) ^ 2) ^ m) ^ ((2 * m : ℝ)⁻¹) =
        C * Real.sqrt (∑ s ∈ F, (w s) ^ 2) := by
      rw [Real.mul_rpow (by positivity) (pow_nonneg hV_nn _)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hV_nn, Real.sqrt_eq_rpow]
      congr 1
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      field_simp
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV_le) hC_pos.le)
  have hfinal : C * Real.sqrt (2 * δ * (b - a)) = ε / 2 := by
    dsimp only [δ]
    have hba : (b - a) ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    have hcalc : 2 * ((ε / (2 * C)) ^ 2 / (2 * (b - a))) * (b - a) = (ε / (2 * C)) ^ 2 := by
      field_simp
    rw [hcalc, Real.sqrt_sq (by positivity)]
    have hCne : C ≠ 0 := ne_of_gt hC_pos
    field_simp
  linarith

private lemma radX_dist_ge_one (p : ENNReal) [Fact (1 ≤ p)] {t₁ t₂ : ℝ} (hne : t₁ ≠ t₂) :
    1 ≤ ‖radX p t₁ - radX p t₂‖ := by
  classical
  have : IsProbabilityMeasure bernHalf := bernHalf_isProbability
  have : ∀ _ : ℝ, IsProbabilityMeasure bernHalf := fun _ => bernHalf_isProbability
  have : IsProbabilityMeasure radMeasure := radMeasure_isProbability
  have h1p : (1 : ENNReal) ≤ p := Fact.out
  have hdiff_ae : ((radX p t₁ - radX p t₂ : Lp ℝ p radMeasure) : (ℝ → Bool) → ℝ) =ᵐ[radMeasure]
      fun ω => radFun t₁ ω - radFun t₂ ω := by
    filter_upwards [Lp.coeFn_sub (radX p t₁) (radX p t₂), (radFun_memLp p t₁).coeFn_toLp,
      (radFun_memLp p t₂).coeFn_toLp] with ω hsub h1 h2
    rw [hsub, Pi.sub_apply]
    dsimp only [radX]
    rw [h1, h2]
  have hmeas : Measurable (fun ω : ℝ → Bool => radFun t₁ ω - radFun t₂ ω) :=
    (radFun_measurable t₁).sub (radFun_measurable t₂)
  have hl1 : eLpNorm (fun ω => radFun t₁ ω - radFun t₂ ω) 1 radMeasure = 1 := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    let F : Finset ℝ := {t₁, t₂}
    have hmap : Measure.map F.restrict radMeasure = Measure.pi (fun _ : F => bernHalf) :=
      Measure.infinitePi_map_restrict (fun _ : ℝ => bernHalf)
    let g : (F → Bool) → ENNReal := fun x =>
      ‖radSign (x ⟨t₁, by simp [F]⟩) - radSign (x ⟨t₂, by simp [F]⟩)‖ₑ
    have hcomp : (fun ω : ℝ → Bool => ‖radFun t₁ ω - radFun t₂ ω‖ₑ) = fun ω => g (F.restrict ω) := rfl
    rw [hcomp, ← lintegral_map (measurable_of_countable g) (Finset.measurable_restrict F), hmap]
    -- Compute integral over the 2-point product {t₁, t₂} → Bool
    have hcard : F.card = 2 := Finset.card_pair hne
    let e : (F → Bool) ≃ Bool × Bool :=
      { toFun := fun x => (x ⟨t₁, by simp [F]⟩, x ⟨t₂, by simp [F]⟩)
        invFun := fun p s => if s.1 = t₁ then p.1 else p.2
        left_inv := fun x => by
          funext ⟨s, hs⟩
          simp only [F, Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl
          · simp
          · simp [hne.symm]
        right_inv := fun ⟨b₁, b₂⟩ => Prod.ext (by simp) (by simp [hne.symm]) }
    have hpi_eval : ∀ x : F → Bool,
        Measure.pi (fun _ : F => bernHalf) {x} = (4⁻¹ : ENNReal) := by
      intro x
      have hsing : ({x} : Set (F → Bool)) = Set.univ.pi (fun s => {x s}) := by
        ext y; simp [funext_iff]
      rw [hsing, Measure.pi_pi]
      have hbern : ∀ b : Bool, bernHalf {b} = 2⁻¹ := by
        intro b
        cases b <;> simp [bernHalf]
      simp_rw [hbern]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcard, sq,
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    rw [lintegral_fintype]
    simp_rw [hpi_eval]
    rw [← Finset.sum_mul]
    have hsum_g : ∑ x : F → Bool, g x = 4 := by
      rw [← Equiv.sum_comp e.symm]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, g, e, Equiv.coe_fn_symm_mk,
        ↓reduceIte, hne.symm, radSign, Real.enorm_eq_ofReal_abs]
      norm_num
    rw [hsum_g]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hle : (1 : ENNReal) ≤ eLpNorm (fun ω => radFun t₁ ω - radFun t₂ ω) p radMeasure := by
    rw [← hl1]
    exact eLpNorm_le_eLpNorm_of_exponent_le h1p hmeas.aestronglyMeasurable
  rw [Lp.norm_def, eLpNorm_congr_ae hdiff_ae]
  have hfin : eLpNorm (fun ω => radFun t₁ ω - radFun t₂ ω) p radMeasure ≠ ⊤ :=
    ((radFun_memLp p t₁).sub (radFun_memLp p t₂)).eLpNorm_ne_top
  exact (ENNReal.toReal_mono hfin hle).trans_eq' (by simp)

private lemma radX_nowhere_continuous (p : ENNReal) [Fact (1 ≤ p)] {a b : ℝ} (hab : a < b) :
    ∀ t ∈ Set.Icc a b, ¬ ContinuousWithinAt (radX p) (Set.Icc a b) t := by
  intro t ht hc
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hc
  obtain ⟨δ, hδ, hδ'⟩ := hc (1 / 2) (by norm_num)
  let s : ℝ := if t < b then min b (t + δ / 2) else max a (t - δ / 2)
  have hs_mem : s ∈ Set.Icc a b := by
    dsimp only [s]
    split_ifs with hlt
    · exact ⟨by linarith [ht.1, le_min hlt.le (by linarith : t ≤ t + δ / 2)], min_le_left _ _⟩
    · exact ⟨le_max_left _ _, by linarith [ht.2, max_le ht.1 (by linarith : t - δ / 2 ≤ t)]⟩
  have hs_ne : s ≠ t := by
    dsimp only [s]
    split_ifs with hlt
    · have : t < min b (t + δ / 2) := lt_min hlt (by linarith)
      linarith
    · have htb : t = b := le_antisymm ht.2 (le_of_not_gt hlt)
      have : max a (t - δ / 2) < t := max_lt (by linarith) (by linarith)
      linarith
  have hs_dist : dist s t < δ := by
    dsimp only [s]
    rw [Real.dist_eq]
    split_ifs with hlt
    · have h1 : t ≤ min b (t + δ / 2) := le_min hlt.le (by linarith)
      have h2 : min b (t + δ / 2) ≤ t + δ / 2 := min_le_right _ _
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have htb : t = b := le_antisymm ht.2 (le_of_not_gt hlt)
      have h1 : max a (t - δ / 2) ≤ t := max_le ht.1 (by linarith)
      have h2 : t - δ / 2 ≤ max a (t - δ / 2) := le_max_right _ _
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hlt := hδ' hs_mem hs_dist
  rw [dist_eq_norm] at hlt
  linarith [radX_dist_ge_one p hs_ne]

private lemma radX_ae_upper_ge_one (p : ENNReal) [Fact (1 ≤ p)] {u v : ℝ} (huv : u < v)
    (U : Lp ℝ p radMeasure) (hU : ∀ s ∈ Set.Icc u v, radX p s ≤ U) :
    ∀ᵐ ω ∂radMeasure, (1 : ℝ) ≤ U ω := by
  classical
  have : IsProbabilityMeasure bernHalf := bernHalf_isProbability
  have : ∀ _ : ℝ, IsProbabilityMeasure bernHalf := fun _ => bernHalf_isProbability
  have : IsProbabilityMeasure radMeasure := radMeasure_isProbability
  let q : ℕ → ℝ := fun k => u + (v - u) / ((k + 2 : ℕ) : ℝ)
  have hq_mem : ∀ k : ℕ, q k ∈ Set.Icc u v := by
    intro k
    dsimp only [q]
    have hvu : 0 < v - u := sub_pos.mpr huv
    have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
    refine ⟨le_add_of_nonneg_right (div_nonneg hvu.le (by positivity)), ?_⟩
    have : (v - u) / ((k + 2 : ℕ) : ℝ) ≤ v - u :=
      div_le_self hvu.le (by linarith)
    linarith
  have hq_inj : Function.Injective q := by
    intro k₁ k₂ h
    dsimp only [q] at h
    have hvu : (v - u) ≠ 0 := ne_of_gt (sub_pos.mpr huv)
    have h1 : ((k₁ + 2 : ℕ) : ℝ) = ((k₂ + 2 : ℕ) : ℝ) := by
      have h2 : (v - u) / ((k₁ + 2 : ℕ) : ℝ) = (v - u) / ((k₂ + 2 : ℕ) : ℝ) := by linarith
      have hd := (div_eq_div_iff (by positivity) (by positivity)).mp h2
      have := mul_left_cancel₀ hvu (by linarith : (v - u) * ((k₂ + 2 : ℕ) : ℝ) = (v - u) * ((k₁ + 2 : ℕ) : ℝ))
      exact this.symm
    have h2 : k₁ + 2 = k₂ + 2 := Nat.cast_injective h1
    omega
  have hall_le : ∀ᵐ ω ∂radMeasure, ∀ k : ℕ, radFun (q k) ω ≤ U ω := by
    rw [ae_all_iff]
    intro k
    have hle : (radX p (q k) : (ℝ → Bool) → ℝ) ≤ᵐ[radMeasure] (U : (ℝ → Bool) → ℝ) :=
      (Lp.coeFn_le (radX p (q k)) U).mpr (hU (q k) (hq_mem k))
    filter_upwards [hle, (radFun_memLp p (q k)).coeFn_toLp] with ω hω hlp
    dsimp only [radX] at hω
    rwa [hlp] at hω
  have hnull_false : radMeasure {ω : ℝ → Bool | ∀ k : ℕ, ω (q k) = false} = 0 := by
    apply le_antisymm _ bot_le
    apply le_of_forall_pos_le_add
    intro ε hε
    change radMeasure {ω : ℝ → Bool | ∀ k : ℕ, ω (q k) = false} ≤ 0 + ε
    rw [zero_add]
    have hpow : Tendsto (fun N : ℕ => (2⁻¹ : ENNReal) ^ N) atTop (nhds 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    obtain ⟨N, hN⟩ := (hpow.eventually (gt_mem_nhds hε)).exists
    let F : Finset ℝ := (Finset.range N).image q
    have hF_card : F.card = N := by
      rw [Finset.card_image_of_injective _ hq_inj, Finset.card_range]
    have hsub : {ω : ℝ → Bool | ∀ k : ℕ, ω (q k) = false} ⊆
        F.restrict ⁻¹' ({fun _ => false} : Set (F → Bool)) := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      funext ⟨s, hs⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
      exact hω k
    have hmeas_F : radMeasure (F.restrict ⁻¹' ({fun _ => false} : Set (F → Bool))) =
        (2⁻¹ : ENNReal) ^ N := by
      have hmap := Measure.infinitePi_map_restrict (fun _ : ℝ => bernHalf) (I := F)
      rw [← Measure.map_apply (Finset.measurable_restrict F) (measurableSet_singleton _),
        show Measure.map F.restrict radMeasure = Measure.pi (fun _ : F => bernHalf) from hmap]
      have hsing : ({fun _ : F => false} : Set (F → Bool)) = Set.univ.pi (fun _ => {false}) := by
        ext y; simp [funext_iff]
      rw [hsing, Measure.pi_pi]
      have hf : bernHalf {false} = 2⁻¹ := by simp [bernHalf]
      simp_rw [hf]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hF_card]
    exact (measure_mono hsub).trans (hmeas_F.le.trans hN.le)
  have hex_true : ∀ᵐ ω ∂radMeasure, ∃ k : ℕ, ω (q k) = true := by
    rw [ae_iff]
    have heq : {ω : ℝ → Bool | ¬ ∃ k : ℕ, ω (q k) = true} =
        {ω : ℝ → Bool | ∀ k : ℕ, ω (q k) = false} := by
      ext ω; simp
    rw [heq]
    exact hnull_false
  filter_upwards [hall_le, hex_true] with ω hle ⟨k, hk⟩
  have h1 := hle k
  unfold radFun radSign at h1
  rwa [hk, if_pos rfl] at h1

private lemma radX_ae_lower_le_neg_one (p : ENNReal) [Fact (1 ≤ p)] {u v : ℝ} (huv : u < v)
    (L : Lp ℝ p radMeasure) (hL : ∀ s ∈ Set.Icc u v, L ≤ radX p s) :
    ∀ᵐ ω ∂radMeasure, L ω ≤ (-1 : ℝ) := by
  classical
  have : IsProbabilityMeasure bernHalf := bernHalf_isProbability
  have : ∀ _ : ℝ, IsProbabilityMeasure bernHalf := fun _ => bernHalf_isProbability
  have : IsProbabilityMeasure radMeasure := radMeasure_isProbability
  let q : ℕ → ℝ := fun k => u + (v - u) / ((k + 2 : ℕ) : ℝ)
  have hq_mem : ∀ k : ℕ, q k ∈ Set.Icc u v := by
    intro k
    dsimp only [q]
    have hvu : 0 < v - u := sub_pos.mpr huv
    have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
    refine ⟨le_add_of_nonneg_right (div_nonneg hvu.le (by positivity)), ?_⟩
    have : (v - u) / ((k + 2 : ℕ) : ℝ) ≤ v - u := div_le_self hvu.le (by linarith)
    linarith
  have hq_inj : Function.Injective q := by
    intro k₁ k₂ h
    dsimp only [q] at h
    have hvu : (v - u) ≠ 0 := ne_of_gt (sub_pos.mpr huv)
    have h1 : ((k₁ + 2 : ℕ) : ℝ) = ((k₂ + 2 : ℕ) : ℝ) := by
      have h2 : (v - u) / ((k₁ + 2 : ℕ) : ℝ) = (v - u) / ((k₂ + 2 : ℕ) : ℝ) := by linarith
      have hd := (div_eq_div_iff (by positivity) (by positivity)).mp h2
      have := mul_left_cancel₀ hvu (by linarith : (v - u) * ((k₂ + 2 : ℕ) : ℝ) = (v - u) * ((k₁ + 2 : ℕ) : ℝ))
      exact this.symm
    have h2 : k₁ + 2 = k₂ + 2 := Nat.cast_injective h1
    omega
  have hall_le : ∀ᵐ ω ∂radMeasure, ∀ k : ℕ, L ω ≤ radFun (q k) ω := by
    rw [ae_all_iff]
    intro k
    have hle : (L : (ℝ → Bool) → ℝ) ≤ᵐ[radMeasure] (radX p (q k) : (ℝ → Bool) → ℝ) :=
      (Lp.coeFn_le L (radX p (q k))).mpr (hL (q k) (hq_mem k))
    filter_upwards [hle, (radFun_memLp p (q k)).coeFn_toLp] with ω hω hlp
    dsimp only [radX] at hω
    rwa [hlp] at hω
  have hnull_true : radMeasure {ω : ℝ → Bool | ∀ k : ℕ, ω (q k) = true} = 0 := by
    apply le_antisymm _ bot_le
    apply le_of_forall_pos_le_add
    intro ε hε
    change radMeasure {ω : ℝ → Bool | ∀ k : ℕ, ω (q k) = true} ≤ 0 + ε
    rw [zero_add]
    have hpow : Tendsto (fun N : ℕ => (2⁻¹ : ENNReal) ^ N) atTop (nhds 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    obtain ⟨N, hN⟩ := (hpow.eventually (gt_mem_nhds hε)).exists
    let F : Finset ℝ := (Finset.range N).image q
    have hF_card : F.card = N := by
      rw [Finset.card_image_of_injective _ hq_inj, Finset.card_range]
    have hsub : {ω : ℝ → Bool | ∀ k : ℕ, ω (q k) = true} ⊆
        F.restrict ⁻¹' ({fun _ => true} : Set (F → Bool)) := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      funext ⟨s, hs⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
      exact hω k
    have hmeas_F : radMeasure (F.restrict ⁻¹' ({fun _ => true} : Set (F → Bool))) =
        (2⁻¹ : ENNReal) ^ N := by
      have hmap := Measure.infinitePi_map_restrict (fun _ : ℝ => bernHalf) (I := F)
      rw [← Measure.map_apply (Finset.measurable_restrict F) (measurableSet_singleton _),
        show Measure.map F.restrict radMeasure = Measure.pi (fun _ : F => bernHalf) from hmap]
      have hsing : ({fun _ : F => true} : Set (F → Bool)) = Set.univ.pi (fun _ => {true}) := by
        ext y; simp [funext_iff]
      rw [hsing, Measure.pi_pi]
      have hf : bernHalf {true} = 2⁻¹ := by simp [bernHalf]
      simp_rw [hf]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hF_card]
    exact (measure_mono hsub).trans (hmeas_F.le.trans hN.le)
  have hex_false : ∀ᵐ ω ∂radMeasure, ∃ k : ℕ, ω (q k) = false := by
    rw [ae_iff]
    have heq : {ω : ℝ → Bool | ¬ ∃ k : ℕ, ω (q k) = false} =
        {ω : ℝ → Bool | ∀ k : ℕ, ω (q k) = true} := by
      ext ω; simp
    rw [heq]
    exact hnull_true
  filter_upwards [hall_le, hex_false] with ω hle ⟨k, hk⟩
  have h1 := hle k
  unfold radFun radSign at h1
  rwa [hk, if_neg (by decide)] at h1

private lemma part4_counterexample :
    ∀ (p : ENNReal) [Fact (1 ≤ p)], p < ⊤ → ∀ (a b : ℝ), a < b →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : ℝ → Lp ℝ p μ),
        MeshRiemannInt X a b 0 ∧
        (∀ t ∈ Set.Icc a b, ¬ ContinuousWithinAt X (Set.Icc a b) t) ∧
        (∀ (P : Partition a b) (U L : Fin P.intervals → Lp ℝ p μ),
          (∀ (i : Fin P.intervals) (s : ℝ),
            s ∈ Set.Icc (P.endpoint i.castSucc) (P.endpoint i.succ) → X s ≤ U i) →
          (∀ (i : Fin P.intervals) (s : ℝ),
            s ∈ Set.Icc (P.endpoint i.castSucc) (P.endpoint i.succ) → L i ≤ X s) →
          2 * (b - a) ≤
            ‖(∑ i : Fin P.intervals, P.length i • U i) -
              (∑ i : Fin P.intervals, P.length i • L i)‖) := by
  intro p _ hp a b hab
  have : IsProbabilityMeasure radMeasure := radMeasure_isProbability
  refine ⟨ℝ → Bool, inferInstance, radMeasure, radMeasure_isProbability, radX p,
    radX_mesh_zero p hp hab, radX_nowhere_continuous p hab, ?_⟩
  intro P U L hU hL
  let D : Lp ℝ p radMeasure :=
    (∑ i : Fin P.intervals, P.length i • U i) - (∑ i : Fin P.intervals, P.length i • L i)
  have hD_ae : ∀ᵐ ω ∂radMeasure, 2 * (b - a) ≤ D ω := by
    have hU_ae : ∀ᵐ ω ∂radMeasure, ∀ i : Fin P.intervals, (1 : ℝ) ≤ (U i : (ℝ → Bool) → ℝ) ω :=
      ae_all_iff.mpr fun i =>
        radX_ae_upper_ge_one p (P.increasing (Fin.castSucc_lt_succ (i := i))) (U i) (hU i)
    have hL_ae : ∀ᵐ ω ∂radMeasure, ∀ i : Fin P.intervals, (L i : (ℝ → Bool) → ℝ) ω ≤ (-1 : ℝ) :=
      ae_all_iff.mpr fun i =>
        radX_ae_lower_le_neg_one p (P.increasing (Fin.castSucc_lt_succ (i := i))) (L i) (hL i)
    have hsmU : ∀ᵐ ω ∂radMeasure, ∀ i : Fin P.intervals,
        ((P.length i • U i : Lp ℝ p radMeasure) : (ℝ → Bool) → ℝ) ω =
          P.length i * (U i : (ℝ → Bool) → ℝ) ω :=
      ae_all_iff.mpr fun i => by
        filter_upwards [Lp.coeFn_smul (P.length i) (U i)] with ω hω
        rw [hω, Pi.smul_apply, smul_eq_mul]
    have hsmL : ∀ᵐ ω ∂radMeasure, ∀ i : Fin P.intervals,
        ((P.length i • L i : Lp ℝ p radMeasure) : (ℝ → Bool) → ℝ) ω =
          P.length i * (L i : (ℝ → Bool) → ℝ) ω :=
      ae_all_iff.mpr fun i => by
        filter_upwards [Lp.coeFn_smul (P.length i) (L i)] with ω hω
        rw [hω, Pi.smul_apply, smul_eq_mul]
    have hsum_ae : ∀ (f : Fin P.intervals → Lp ℝ p radMeasure) (s : Finset (Fin P.intervals)),
        ((∑ i ∈ s, f i : Lp ℝ p radMeasure) : (ℝ → Bool) → ℝ) =ᵐ[radMeasure]
          fun ω => ∑ i ∈ s, (f i : (ℝ → Bool) → ℝ) ω := by
      intro f s
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ p radMeasure] with ω hω
        simpa only [Finset.sum_empty, Pi.zero_apply] using hω
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ t, f i), ih] with ω hadd hih
        rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
    have hsub_ae := Lp.coeFn_sub (∑ i : Fin P.intervals, P.length i • U i)
      (∑ i : Fin P.intervals, P.length i • L i)
    have hsumU_ae := hsum_ae (fun i : Fin P.intervals => P.length i • U i) Finset.univ
    have hsumL_ae := hsum_ae (fun i : Fin P.intervals => P.length i • L i) Finset.univ
    filter_upwards [hsub_ae, hsumU_ae, hsumL_ae, hU_ae, hL_ae, hsmU, hsmL] with
      ω hsub hsumU hsumL hUω hLω hsU hsL
    dsimp only [D]
    rw [hsub, Pi.sub_apply, hsumU, hsumL, ← Finset.sum_sub_distrib]
    calc
      2 * (b - a) = ∑ i : Fin P.intervals, P.length i * 2 := by
            rw [← Finset.sum_mul, partition_sum_length P]; ring
      _ ≤ ∑ i : Fin P.intervals,
            (((P.length i • U i : Lp ℝ p radMeasure) : (ℝ → Bool) → ℝ) ω -
             ((P.length i • L i : Lp ℝ p radMeasure) : (ℝ → Bool) → ℝ) ω) := by
            apply Finset.sum_le_sum
            intro i _
            rw [hsU i, hsL i]
            have hpos := (partition_length_pos P i).le
            nlinarith [hUω i, hLω i]
  have h1p : (1 : ENNReal) ≤ p := Fact.out
  have hle1 : ENNReal.ofReal (2 * (b - a)) ≤ eLpNorm (D : (ℝ → Bool) → ℝ) 1 radMeasure := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    have hpt : ∀ᵐ ω ∂radMeasure, ENNReal.ofReal (2 * (b - a)) ≤ ‖(D : (ℝ → Bool) → ℝ) ω‖ₑ := by
      filter_upwards [hD_ae] with ω hω
      rw [Real.enorm_eq_ofReal_abs]
      apply ENNReal.ofReal_le_ofReal
      exact hω.trans (le_abs_self _)
    calc
      ENNReal.ofReal (2 * (b - a))
          = ∫⁻ _ω, ENNReal.ofReal (2 * (b - a)) ∂radMeasure := by
              rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ ω, ‖(D : (ℝ → Bool) → ℝ) ω‖ₑ ∂radMeasure := lintegral_mono_ae hpt
  have hlep : ENNReal.ofReal (2 * (b - a)) ≤ eLpNorm (D : (ℝ → Bool) → ℝ) p radMeasure :=
    hle1.trans (eLpNorm_le_eLpNorm_of_exponent_le h1p (Lp.aestronglyMeasurable D))
  change 2 * (b - a) ≤ ‖D‖
  rw [Lp.norm_def]
  have hnn : 0 ≤ 2 * (b - a) := by linarith
  exact (ENNReal.toReal_mono (Lp.eLpNorm_ne_top D) hlep).trans_eq' (ENNReal.toReal_ofReal hnn)

/-!
## Part 6. Several variables: 2D product-partition mesh equivalence and double-sequence convergence
-/

private lemma refinement_convex_bound_2D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} (f : ℝ × ℝ → E)
    {P₁ P₂ : Partition a b} {Q₁ Q₂ : Partition c d}
    (hRefP : P₂.Refines P₁) (hRefQ : Q₂.Refines Q₁) (I : E) {ε : ℝ}
    (hPQ : ∀ t : Partition.Tags2D P₁ Q₁,
      ‖(∑ i : Fin P₁.intervals, ∑ j : Fin Q₁.intervals,
        (P₁.length i * Q₁.length j) • f ((t i j).1.val, (t i j).2.val)) - I‖ < ε)
    (τ : Partition.Tags2D P₂ Q₂) :
    ‖(∑ k : Fin P₂.intervals, ∑ l : Fin Q₂.intervals,
      (P₂.length k * Q₂.length l) • f ((τ k l).1.val, (τ k l).2.val)) - I‖ < ε := by
  classical
  obtain ⟨idxP, hmonoP, hspecP, h0P, hlP⟩ := refinement_index_map hRefP
  obtain ⟨hneP, hsubP, hsumP, _, _⟩ := refinement_subinterval_basic idxP hmonoP hspecP h0P hlP
  obtain ⟨idxQ, hmonoQ, hspecQ, h0Q, hlQ⟩ := refinement_index_map hRefQ
  obtain ⟨hneQ, hsubQ, hsumQ, _, _⟩ := refinement_subinterval_basic idxQ hmonoQ hspecQ h0Q hlQ
  let KP := refinementK idxP
  let KQ := refinementK idxQ
  let Cell := Fin P₁.intervals × Fin Q₁.intervals
  let SubCell : Cell → Type := fun ij => {k : Fin P₂.intervals // k ∈ KP ij.1} × {l : Fin Q₂.intervals // l ∈ KQ ij.2}
  let Choice := (ij : Cell) → SubCell ij
  have : Nonempty Choice := ⟨fun ij => (⟨(hneP ij.1).choose, (hneP ij.1).choose_spec⟩,
    ⟨(hneQ ij.2).choose, (hneQ ij.2).choose_spec⟩)⟩
  let w : (ij : Cell) → SubCell ij → ℝ :=
    fun ij kl => (P₂.length kl.1.1 / P₁.length ij.1) * (Q₂.length kl.2.1 / Q₁.length ij.2)
  have hw_pos : ∀ ij kl, 0 < w ij kl := fun ij kl =>
    mul_pos (div_pos (partition_length_pos P₂ kl.1.1) (partition_length_pos P₁ ij.1))
      (div_pos (partition_length_pos Q₂ kl.2.1) (partition_length_pos Q₁ ij.2))
  have hw_sumP : ∀ i, ∑ k : {k : Fin P₂.intervals // k ∈ KP i}, P₂.length k.1 / P₁.length i = 1 := by
    intro i
    rw [Finset.univ_eq_attach]
    have hattach := Finset.sum_attach (KP i) (fun k => P₂.length k / P₁.length i)
    rw [hattach, ← Finset.sum_div, hsumP i, div_self (ne_of_gt (partition_length_pos P₁ i))]
  have hw_sumQ : ∀ j, ∑ l : {l : Fin Q₂.intervals // l ∈ KQ j}, Q₂.length l.1 / Q₁.length j = 1 := by
    intro j
    rw [Finset.univ_eq_attach]
    have hattach := Finset.sum_attach (KQ j) (fun l => Q₂.length l / Q₁.length j)
    rw [hattach, ← Finset.sum_div, hsumQ j, div_self (ne_of_gt (partition_length_pos Q₁ j))]
  have hw_sum : ∀ ij : Cell, ∑ kl : SubCell ij, w ij kl = 1 := by
    intro ij
    dsimp only [SubCell, w]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hw_sumQ ij.2, mul_one]
    exact hw_sumP ij.1
  let W : Choice → ℝ := fun ch => ∏ ij : Cell, w ij (ch ij)
  have hW_pos : ∀ ch : Choice, 0 < W ch := fun ch => Finset.prod_pos fun ij _ => hw_pos ij (ch ij)
  have hW_sum : ∑ ch : Choice, W ch = 1 := by
    rw [← Fintype.prod_sum w]
    exact Finset.prod_eq_one fun ij _ => hw_sum ij
  let tagOf : Choice → Partition.Tags2D P₁ Q₁ := fun ch i j =>
    (⟨(τ (ch (i, j)).1.1 (ch (i, j)).2.1).1.val, hsubP i _ (ch (i, j)).1.2 (τ _ _).1.2⟩,
     ⟨(τ (ch (i, j)).1.1 (ch (i, j)).2.1).2.val, hsubQ j _ (ch (i, j)).2.2 (τ _ _).2.2⟩)
  have hmarg : ∀ (ij : Cell) (kl : SubCell ij),
      ∑ ch ∈ Finset.univ.filter (fun ch : Choice => ch ij = kl), W ch = w ij kl := by
    intro ij kl
    let w' : (ij' : Cell) → SubCell ij' → ℝ :=
      fun ij' kl' => if h : ij' = ij then (if kl' = h ▸ kl then w ij' kl' else 0) else w ij' kl'
    have hps := Fintype.prod_sum w'
    have hlhs : ∏ ij' : Cell, ∑ kl' : SubCell ij', w' ij' kl' = w ij kl := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ij)]
      have h1 : ∑ kl' : SubCell ij, w' ij kl' = w ij kl := by
        simp only [w', ↓reduceDIte]
        rw [Finset.sum_eq_single kl]
        · simp
        · intro b _ hne; exact if_neg hne
        · intro h; exact absurd (Finset.mem_univ kl) h
      have h2 : ∏ ij' ∈ Finset.univ.erase ij, ∑ kl' : SubCell ij', w' ij' kl' = 1 := by
        apply Finset.prod_eq_one; intro ij' hij'
        have hne : ij' ≠ ij := Finset.ne_of_mem_erase hij'
        have : ∀ kl', w' ij' kl' = w ij' kl' := fun kl' => by simp [w', hne]
        simp_rw [this]
        exact hw_sum ij'
      rw [h1, h2, mul_one]
    rw [hlhs] at hps
    rw [hps]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ch : Choice => ch ij = kl)]
    have hz : ∑ ch ∈ Finset.univ.filter (fun ch : Choice => ¬ ch ij = kl), ∏ ij', w' ij' (ch ij') = 0 := by
      apply Finset.sum_eq_zero; intro ch hch
      apply Finset.prod_eq_zero (Finset.mem_univ ij)
      simp [w', (Finset.mem_filter.mp hch).2]
    rw [hz, add_zero]
    apply Finset.sum_congr rfl; intro ch hch
    have hEq := (Finset.mem_filter.mp hch).2
    apply Finset.prod_congr rfl; intro ij' _
    by_cases h : ij' = ij
    · subst h; simp [w', hEq]
    · simp [w', h]
  have hconv : ∑ ch : Choice, W ch •
        (∑ i : Fin P₁.intervals, ∑ j : Fin Q₁.intervals,
          (P₁.length i * Q₁.length j) • f ((tagOf ch i j).1.val, (tagOf ch i j).2.val)) =
      ∑ k : Fin P₂.intervals, ∑ l : Fin Q₂.intervals,
        (P₂.length k * Q₂.length l) • f ((τ k l).1.val, (τ k l).2.val) := by
    have hcell_lhs : ∀ ch : Choice,
        ∑ i : Fin P₁.intervals, ∑ j : Fin Q₁.intervals,
          (P₁.length i * Q₁.length j) • f ((tagOf ch i j).1.val, (tagOf ch i j).2.val) =
        ∑ ij : Cell,
          (P₁.length ij.1 * Q₁.length ij.2) • f ((tagOf ch ij.1 ij.2).1.val, (tagOf ch ij.1 ij.2).2.val) :=
      fun ch => (Fintype.sum_prod_type (fun ij : Cell =>
        (P₁.length ij.1 * Q₁.length ij.2) • f ((tagOf ch ij.1 ij.2).1.val, (tagOf ch ij.1 ij.2).2.val))).symm
    simp_rw [hcell_lhs, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hrhs : ∑ k : Fin P₂.intervals, ∑ l : Fin Q₂.intervals,
          (P₂.length k * Q₂.length l) • f ((τ k l).1.val, (τ k l).2.val) =
        ∑ ij : Cell, ∑ kl : SubCell ij,
          (P₂.length kl.1.1 * Q₂.length kl.2.1) • f ((τ kl.1.1 kl.2.1).1.val, (τ kl.1.1 kl.2.1).2.val) := by
      rw [refinement_sum_eq idxP hmonoP hspecP h0P hlP]
      have hinner : ∀ i : Fin P₁.intervals,
          ∑ k ∈ KP i, ∑ l : Fin Q₂.intervals,
            (P₂.length k * Q₂.length l) • f ((τ k l).1.val, (τ k l).2.val) =
          ∑ j : Fin Q₁.intervals, ∑ k ∈ KP i, ∑ l ∈ KQ j,
            (P₂.length k * Q₂.length l) • f ((τ k l).1.val, (τ k l).2.val) := by
        intro i
        have hstep : ∑ k ∈ KP i, ∑ l : Fin Q₂.intervals,
              (P₂.length k * Q₂.length l) • f ((τ k l).1.val, (τ k l).2.val) =
            ∑ k ∈ KP i, ∑ j : Fin Q₁.intervals, ∑ l ∈ KQ j,
              (P₂.length k * Q₂.length l) • f ((τ k l).1.val, (τ k l).2.val) :=
          Finset.sum_congr rfl fun k _ => refinement_sum_eq idxQ hmonoQ hspecQ h0Q hlQ _
        rw [hstep, Finset.sum_comm]
      have hall_inner : ∑ i : Fin P₁.intervals, ∑ k ∈ KP i, ∑ l : Fin Q₂.intervals,
            (P₂.length k * Q₂.length l) • f ((τ k l).1.val, (τ k l).2.val) =
          ∑ i : Fin P₁.intervals, ∑ j : Fin Q₁.intervals, ∑ k ∈ KP i, ∑ l ∈ KQ j,
            (P₂.length k * Q₂.length l) • f ((τ k l).1.val, (τ k l).2.val) :=
        Finset.sum_congr rfl fun i _ => hinner i
      rw [hall_inner]
      rw [← Fintype.sum_prod_type (f := fun ij : Cell =>
        ∑ k ∈ KP ij.1, ∑ l ∈ KQ ij.2,
          (P₂.length k * Q₂.length l) • f ((τ k l).1.val, (τ k l).2.val))]
      apply Finset.sum_congr rfl; intro ij _
      dsimp only [SubCell]
      rw [Fintype.sum_prod_type, Finset.univ_eq_attach]
      rw [Finset.sum_attach (KP ij.1) (fun k => ∑ l : {l : Fin Q₂.intervals // l ∈ KQ ij.2},
        (P₂.length k * Q₂.length l.1) • f ((τ k l.1).1.val, (τ k l.1).2.val))]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.univ_eq_attach]
      exact (Finset.sum_attach (KQ ij.2) (fun l =>
        (P₂.length k * Q₂.length l) • f ((τ k l).1.val, (τ k l).2.val))).symm
    rw [hrhs]
    apply Finset.sum_congr rfl
    intro ij _
    rcases ij with ⟨i, j⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ch : Choice => ch (i, j))
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro kl _
    have hcongr : ∑ ch ∈ Finset.univ.filter (fun ch : Choice => ch (i, j) = kl),
          W ch • ((P₁.length i * Q₁.length j) •
            f ((tagOf ch i j).1.val, (tagOf ch i j).2.val)) =
        ∑ ch ∈ Finset.univ.filter (fun ch : Choice => ch (i, j) = kl),
          W ch • ((P₁.length i * Q₁.length j) •
            f ((τ kl.1.1 kl.2.1).1.val, (τ kl.1.1 kl.2.1).2.val)) := by
      apply Finset.sum_congr rfl; intro ch hch
      have hEq : ch (i, j) = kl := (Finset.mem_filter.mp hch).2
      dsimp only [tagOf]
      rw [hEq]
    rw [hcongr, ← Finset.sum_smul, hmarg (i, j) kl, smul_smul]
    dsimp only [w]
    have hscal : P₂.length kl.1.1 / P₁.length i * (Q₂.length kl.2.1 / Q₁.length j) *
        (P₁.length i * Q₁.length j) = P₂.length kl.1.1 * Q₂.length kl.2.1 := by
      have hp1 : P₁.length i ≠ 0 := ne_of_gt (partition_length_pos P₁ i)
      have hq1 : Q₁.length j ≠ 0 := ne_of_gt (partition_length_pos Q₁ j)
      field_simp
    rw [hscal]
  have hdiff : (∑ k : Fin P₂.intervals, ∑ l : Fin Q₂.intervals,
        (P₂.length k * Q₂.length l) • f ((τ k l).1.val, (τ k l).2.val)) - I =
      ∑ ch : Choice, W ch •
        ((∑ i : Fin P₁.intervals, ∑ j : Fin Q₁.intervals,
          (P₁.length i * Q₁.length j) • f ((tagOf ch i j).1.val, (tagOf ch i j).2.val)) - I) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hW_sum, one_smul, hconv]
  rw [hdiff]
  calc
    ‖∑ ch : Choice, W ch •
        ((∑ i : Fin P₁.intervals, ∑ j : Fin Q₁.intervals,
          (P₁.length i * Q₁.length j) • f ((tagOf ch i j).1.val, (tagOf ch i j).2.val)) - I)‖
        ≤ ∑ ch : Choice, ‖W ch •
            ((∑ i : Fin P₁.intervals, ∑ j : Fin Q₁.intervals,
              (P₁.length i * Q₁.length j) • f ((tagOf ch i j).1.val, (tagOf ch i j).2.val)) - I)‖ :=
          norm_sum_le _ _
    _ = ∑ ch : Choice, W ch *
          ‖(∑ i : Fin P₁.intervals, ∑ j : Fin Q₁.intervals,
            (P₁.length i * Q₁.length j) • f ((tagOf ch i j).1.val, (tagOf ch i j).2.val)) - I‖ := by
          apply Finset.sum_congr rfl; intro ch _
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hW_pos ch)]
    _ < ∑ ch : Choice, W ch * ε := by
          apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          intro ch _
          exact mul_lt_mul_of_pos_left (hPQ (tagOf ch)) (hW_pos ch)
    _ = ε := by rw [← Finset.sum_mul, hW_sum, one_mul]

private lemma part5_several_variables :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (p : ENNReal) [Fact (1 ≤ p)], p < ⊤ → ∀ (a b c d : ℝ), a < b → c < d →
        ∀ (X : ℝ × ℝ → Lp ℝ p μ) (I : Lp ℝ p μ)
          (P : ℕ → Partition a b) (Q : ℕ → Partition c d),
          (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, (P n).length i < ε) →
          (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j, (Q n).length j < ε) →
          (∀ tags : (n : ℕ) → Partition.Tags2D (P n) (Q n),
            Tendsto (fun n => riemannSum2D X (P n) (Q n) (tags n)) atTop (nhds I)) →
          (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
            ∀ (P₁ : Partition a b) (Q₁ : Partition c d),
              (∀ i, P₁.length i < δ) → (∀ j, Q₁.length j < δ) →
              ∀ tags : Partition.Tags2D P₁ Q₁, ‖riemannSum2D X P₁ Q₁ tags - I‖ < ε) ∧
          (∀ (P' : ℕ → Partition a b) (P'' : ℕ → Partition c d),
            (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, (P' n).length i < ε) →
            (∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ j, (P'' m).length j < ε) →
            ∀ tags : (n m : ℕ) → Partition.Tags2D (P' n) (P'' m),
              Tendsto (fun nm : ℕ × ℕ => riemannSum2D X (P' nm.1) (P'' nm.2) (tags nm.1 nm.2))
                ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (nhds I)) := by
  classical
  intro Ω _ μ _ p _ _ a b c d hab hcd X I P Q hmeshP hmeshQ hconv
  -- Step 1 - Sequential convergence gives refinement-net convergence in 2D
  have href2D : ∀ ε : ℝ, 0 < ε →
      ∃ (P₀ : Partition a b) (Q₀ : Partition c d),
        ∀ (P₂ : Partition a b) (Q₂ : Partition c d), P₂.Refines P₀ → Q₂.Refines Q₀ →
          ∀ τ : Partition.Tags2D P₂ Q₂, ‖riemannSum2D X P₂ Q₂ τ - I‖ < ε := by
    intro ε hε
    have hex_n : ∃ n : ℕ, ∀ t : Partition.Tags2D (P n) (Q n),
        ‖riemannSum2D X (P n) (Q n) t - I‖ < ε := by
      by_contra h
      push Not at h
      let bad : (n : ℕ) → Partition.Tags2D (P n) (Q n) := fun n => Classical.choose (h n)
      have hbad : ∀ n, ε ≤ ‖riemannSum2D X (P n) (Q n) (bad n) - I‖ :=
        fun n => Classical.choose_spec (h n)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv bad) ε hε
      have hlt := hN N (le_refl N)
      rw [dist_eq_norm] at hlt
      linarith [hbad N]
    obtain ⟨n₀, hn₀⟩ := hex_n
    exact ⟨P n₀, Q n₀, fun P₂ Q₂ hRP hRQ τ =>
      refinement_convex_bound_2D X hRP hRQ I hn₀ τ⟩
  -- Step 2 - Boundedness of X on [a, b] x [c, d]
  obtain ⟨Pb, Qb, hPQ_b⟩ := href2D 1 zero_lt_one
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Set.Icc a b ×ˢ Set.Icc c d, ‖X z‖ ≤ M := by
    let t0 : Partition.Tags2D Pb Qb := fun i j => (partition_leftTags Pb i, partition_leftTags Qb j)
    have hPpos := partition_intervals_pos hab Pb
    have hQpos := partition_intervals_pos hcd Qb
    let M : ℝ := Finset.univ.sup'
      ⟨(⟨0, hPpos⟩, ⟨0, hQpos⟩), Finset.mem_univ _⟩
      (fun ij : Fin Pb.intervals × Fin Qb.intervals =>
        ‖X ((t0 ij.1 ij.2).1.val, (t0 ij.1 ij.2).2.val)‖ + 2 / (Pb.length ij.1 * Qb.length ij.2))
    have hM_nn : 0 ≤ M := by
      have h0 := Finset.le_sup'
        (fun ij : Fin Pb.intervals × Fin Qb.intervals =>
          ‖X ((t0 ij.1 ij.2).1.val, (t0 ij.1 ij.2).2.val)‖ + 2 / (Pb.length ij.1 * Qb.length ij.2))
        (Finset.mem_univ (⟨0, hPpos⟩, ⟨0, hQpos⟩))
      have hpos : 0 < Pb.length ⟨0, hPpos⟩ * Qb.length ⟨0, hQpos⟩ :=
        mul_pos (partition_length_pos Pb _) (partition_length_pos Qb _)
      have : 0 ≤ ‖X ((t0 ⟨0, hPpos⟩ ⟨0, hQpos⟩).1.val, (t0 ⟨0, hPpos⟩ ⟨0, hQpos⟩).2.val)‖ +
          2 / (Pb.length ⟨0, hPpos⟩ * Qb.length ⟨0, hQpos⟩) :=
        add_nonneg (norm_nonneg _) (by positivity)
      linarith
    refine ⟨M, hM_nn, fun ⟨x, y⟩ ⟨hx, hy⟩ => ?_⟩
    obtain ⟨i0, hi0⟩ := partition_mem_subinterval hab Pb hx
    obtain ⟨j0, hj0⟩ := partition_mem_subinterval hcd Qb hy
    let tz : Partition.Tags2D Pb Qb := fun i j =>
      if h : i = i0 ∧ j = j0 then (⟨x, h.1 ▸ hi0⟩, ⟨y, h.2 ▸ hj0⟩) else t0 i j
    have hdiff : riemannSum2D X Pb Qb tz - riemannSum2D X Pb Qb t0 =
        (Pb.length i0 * Qb.length j0) •
          (X (x, y) - X ((t0 i0 j0).1.val, (t0 i0 j0).2.val)) := by
      dsimp only [riemannSum2D]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i0]
      · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j0]
        · simp [tz, smul_sub]
        · intro j _ hne; simp [tz, hne]
        · intro h; exact absurd (Finset.mem_univ j0) h
      · intro i _ hne
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_eq_zero; intro j _
        simp [tz, hne]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have hnorm : ‖(Pb.length i0 * Qb.length j0) •
        (X (x, y) - X ((t0 i0 j0).1.val, (t0 i0 j0).2.val))‖ < 2 := by
      rw [← hdiff]
      have h1 := hPQ_b Pb Qb (Set.Subset.refl _) (Set.Subset.refl _) tz
      have h2 := hPQ_b Pb Qb (Set.Subset.refl _) (Set.Subset.refl _) t0
      have htri : ‖riemannSum2D X Pb Qb tz - riemannSum2D X Pb Qb t0‖ ≤
          ‖riemannSum2D X Pb Qb tz - I‖ + ‖riemannSum2D X Pb Qb t0 - I‖ := by
        have heq : riemannSum2D X Pb Qb tz - riemannSum2D X Pb Qb t0 =
            (riemannSum2D X Pb Qb tz - I) - (riemannSum2D X Pb Qb t0 - I) := by abel
        rw [heq]; exact norm_sub_le _ _
      linarith
    have harea : 0 < Pb.length i0 * Qb.length j0 :=
      mul_pos (partition_length_pos Pb i0) (partition_length_pos Qb j0)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos harea] at hnorm
    have hsub : ‖X (x, y) - X ((t0 i0 j0).1.val, (t0 i0 j0).2.val)‖ ≤
        2 / (Pb.length i0 * Qb.length j0) := (le_div_iff₀' harea).mpr hnorm.le
    have hxle : ‖X (x, y)‖ ≤
        ‖X ((t0 i0 j0).1.val, (t0 i0 j0).2.val)‖ + 2 / (Pb.length i0 * Qb.length j0) := by
      linarith [norm_le_norm_sub_add (X (x, y)) (X ((t0 i0 j0).1.val, (t0 i0 j0).2.val))]
    exact hxle.trans (Finset.le_sup'
      (fun ij : Fin Pb.intervals × Fin Qb.intervals =>
        ‖X ((t0 ij.1 ij.2).1.val, (t0 ij.1 ij.2).2.val)‖ + 2 / (Pb.length ij.1 * Qb.length ij.2))
      (Finset.mem_univ (i0, j0)))
  obtain ⟨M, hM_nn, hM⟩ := hM_ex
  -- Step 3 - 2D mesh condition via common refinement
  have hmesh2D : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (P₁ : Partition a b) (Q₁ : Partition c d),
        (∀ i, P₁.length i < δ) → (∀ j, Q₁.length j < δ) →
        ∀ tags : Partition.Tags2D P₁ Q₁, ‖riemannSum2D X P₁ Q₁ tags - I‖ < ε := by
    intro ε hε
    obtain ⟨P₀, Q₀, hPQ₀⟩ := href2D (ε / 2) (half_pos hε)
    let C : ℝ := ((P₀.intervals + 1 : ℕ) : ℝ) * (d - c) + ((Q₀.intervals + 1 : ℕ) : ℝ) * (b - a)
    have hC_pos : 0 < C := by
      dsimp only [C]
      have h1 : 0 < ((P₀.intervals + 1 : ℕ) : ℝ) * (d - c) := mul_pos (by positivity) (sub_pos.mpr hcd)
      have h2 : 0 < ((Q₀.intervals + 1 : ℕ) : ℝ) * (b - a) := mul_pos (by positivity) (sub_pos.mpr hab)
      linarith
    let δ : ℝ := ε / (4 * C * (M + 1))
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    refine ⟨δ, hδ_pos, fun P₁ Q₁ h1 h2 tags => ?_⟩
    let P₂ := commonRefinement P₁ P₀
    let Q₂ := commonRefinement Q₁ Q₀
    obtain ⟨idxP, hmonoP, hspecP, h0P, hlP⟩ :=
      refinement_index_map (commonRefinement_refines_left P₁ P₀)
    obtain ⟨_, _, hsumP, hk_own, _⟩ := refinement_subinterval_basic idxP hmonoP hspecP h0P hlP
    obtain ⟨idxQ, hmonoQ, hspecQ, h0Q, hlQ⟩ :=
      refinement_index_map (commonRefinement_refines_left Q₁ Q₀)
    obtain ⟨_, _, hsumQ, hl_own, _⟩ := refinement_subinterval_basic idxQ hmonoQ hspecQ h0Q hlQ
    let KP := refinementK idxP
    let KQ := refinementK idxQ
    let τ : Partition.Tags2D P₂ Q₂ := fun k l =>
      let i := (hk_own k).choose
      let j := (hl_own l).choose
      (if hx : (tags i j).1.val ∈ Set.Icc (P₂.endpoint k.castSucc) (P₂.endpoint k.succ)
       then ⟨(tags i j).1.val, hx⟩ else partition_leftTags P₂ k,
       if hy : (tags i j).2.val ∈ Set.Icc (Q₂.endpoint l.castSucc) (Q₂.endpoint l.succ)
       then ⟨(tags i j).2.val, hy⟩ else partition_leftTags Q₂ l)
    let SplitP := Finset.univ.filter (fun i : Fin P₁.intervals =>
      ∃ r : Fin (P₀.intervals + 1),
        P₁.endpoint i.castSucc < P₀.endpoint r ∧ P₀.endpoint r < P₁.endpoint i.succ)
    let SplitQ := Finset.univ.filter (fun j : Fin Q₁.intervals =>
      ∃ r : Fin (Q₀.intervals + 1),
        Q₁.endpoint j.castSucc < Q₀.endpoint r ∧ Q₀.endpoint r < Q₁.endpoint j.succ)
    have hunsplit_cell : ∀ (i : Fin P₁.intervals) (j : Fin Q₁.intervals),
        i ∉ SplitP → j ∉ SplitQ →
        ∑ k ∈ KP i, ∑ l ∈ KQ j,
          (P₂.length k * Q₂.length l) •
            (X ((tags i j).1.val, (tags i j).2.val) - X ((τ k l).1.val, (τ k l).2.val)) = 0 := by
      intro i j hi hj
      have hidxP : (idxP i.succ).val = (idxP i.castSucc).val + 1 := by
        have hlt := hmonoP (Fin.castSucc_lt_succ (i := i))
        by_contra hne
        have hgt : (idxP i.castSucc).val + 1 < (idxP i.succ).val := by omega
        let mid : Fin (P₂.intervals + 1) := ⟨(idxP i.castSucc).val + 1, by
          dsimp [P₂]; have := (idxP i.succ).isLt; omega⟩
        have hm1 : P₁.endpoint i.castSucc < P₂.endpoint mid := by
          rw [← hspecP i.castSucc]
          exact P₂.increasing (show (idxP i.castSucc).val < mid.val by dsimp [mid]; omega)
        have hm2 : P₂.endpoint mid < P₁.endpoint i.succ := by
          rw [← hspecP i.succ]
          exact P₂.increasing (show mid.val < (idxP i.succ).val by dsimp [mid]; omega)
        have hmem : P₂.endpoint mid ∈ Set.range P₁.endpoint ∪ Set.range P₀.endpoint := by
          rw [← commonRefinement_range]; exact ⟨mid, rfl⟩
        rcases hmem with ⟨i', hi'⟩ | ⟨r, hr⟩
        · rw [← hi'] at hm1 hm2
          have h1' := P₁.increasing.lt_iff_lt.mp hm1
          have h2' := P₁.increasing.lt_iff_lt.mp hm2
          have : i.val < i'.val ∧ i'.val < i.val + 1 := ⟨h1', h2'⟩
          omega
        · exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, hr ▸ hm1, hr ▸ hm2⟩⟩)
      have hidxQ : (idxQ j.succ).val = (idxQ j.castSucc).val + 1 := by
        have hlt := hmonoQ (Fin.castSucc_lt_succ (i := j))
        by_contra hne
        have hgt : (idxQ j.castSucc).val + 1 < (idxQ j.succ).val := by omega
        let mid : Fin (Q₂.intervals + 1) := ⟨(idxQ j.castSucc).val + 1, by
          dsimp [Q₂]; have := (idxQ j.succ).isLt; omega⟩
        have hm1 : Q₁.endpoint j.castSucc < Q₂.endpoint mid := by
          rw [← hspecQ j.castSucc]
          exact Q₂.increasing (show (idxQ j.castSucc).val < mid.val by dsimp [mid]; omega)
        have hm2 : Q₂.endpoint mid < Q₁.endpoint j.succ := by
          rw [← hspecQ j.succ]
          exact Q₂.increasing (show mid.val < (idxQ j.succ).val by dsimp [mid]; omega)
        have hmem : Q₂.endpoint mid ∈ Set.range Q₁.endpoint ∪ Set.range Q₀.endpoint := by
          rw [← commonRefinement_range]; exact ⟨mid, rfl⟩
        rcases hmem with ⟨j', hj'⟩ | ⟨r, hr⟩
        · rw [← hj'] at hm1 hm2
          have h1' := Q₁.increasing.lt_iff_lt.mp hm1
          have h2' := Q₁.increasing.lt_iff_lt.mp hm2
          have : j.val < j'.val ∧ j'.val < j.val + 1 := ⟨h1', h2'⟩
          omega
        · exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, hr ▸ hm1, hr ▸ hm2⟩⟩)
      apply Finset.sum_eq_zero; intro k hk
      apply Finset.sum_eq_zero; intro l hl
      have hk_b := (Finset.mem_filter.mp hk).2
      have hl_b := (Finset.mem_filter.mp hl).2
      have hk_eq : k.val = (idxP i.castSucc).val := by omega
      have hl_eq : l.val = (idxQ j.castSucc).val := by omega
      have hownP : (hk_own k).choose = i := by
        have ho := (Finset.mem_filter.mp (hk_own k).choose_spec).2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (idxP (hk_own k).choose.succ).val ≤ (idxP i.castSucc).val :=
            hmonoP.monotone (show (hk_own k).choose.succ ≤ i.castSucc by
              show (hk_own k).choose.val + 1 ≤ i.val; omega)
          omega
        · have : (idxP i.succ).val ≤ (idxP (hk_own k).choose.castSucc).val :=
            hmonoP.monotone (show i.succ ≤ (hk_own k).choose.castSucc by
              show i.val + 1 ≤ (hk_own k).choose.val; omega)
          omega
      have hownQ : (hl_own l).choose = j := by
        have ho := (Finset.mem_filter.mp (hl_own l).choose_spec).2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (idxQ (hl_own l).choose.succ).val ≤ (idxQ j.castSucc).val :=
            hmonoQ.monotone (show (hl_own l).choose.succ ≤ j.castSucc by
              show (hl_own l).choose.val + 1 ≤ j.val; omega)
          omega
        · have : (idxQ j.succ).val ≤ (idxQ (hl_own l).choose.castSucc).val :=
            hmonoQ.monotone (show j.succ ≤ (hl_own l).choose.castSucc by
              show j.val + 1 ≤ (hl_own l).choose.val; omega)
          omega
      have hmx : (tags (hk_own k).choose (hl_own l).choose).1.val ∈
          Set.Icc (P₂.endpoint k.castSucc) (P₂.endpoint k.succ) := by
        rw [hownP, hownQ, show k.castSucc = idxP i.castSucc from Fin.ext hk_eq,
          show k.succ = idxP i.succ from Fin.ext (by rw [Fin.val_succ]; omega),
          hspecP i.castSucc, hspecP i.succ]
        exact (tags i j).1.2
      have hmy : (tags (hk_own k).choose (hl_own l).choose).2.val ∈
          Set.Icc (Q₂.endpoint l.castSucc) (Q₂.endpoint l.succ) := by
        rw [hownP, hownQ, show l.castSucc = idxQ j.castSucc from Fin.ext hl_eq,
          show l.succ = idxQ j.succ from Fin.ext (by rw [Fin.val_succ]; omega),
          hspecQ j.castSucc, hspecQ j.succ]
        exact (tags i j).2.2
      have hτx : (τ k l).1.val = (tags i j).1.val := by
        dsimp only [τ]; rw [dif_pos hmx]
        have hpair : ((hk_own k).choose, (hl_own l).choose) = (i, j) := Prod.ext hownP hownQ
        exact congrArg (fun p : Fin P₁.intervals × Fin Q₁.intervals => (tags p.1 p.2).1.val) hpair
      have hτy : (τ k l).2.val = (tags i j).2.val := by
        dsimp only [τ]; rw [dif_pos hmy]
        have hpair : ((hk_own k).choose, (hl_own l).choose) = (i, j) := Prod.ext hownP hownQ
        exact congrArg (fun p : Fin P₁.intervals × Fin Q₁.intervals => (tags p.1 p.2).2.val) hpair
      rw [hτx, hτy, sub_self, smul_zero]
    have hdiff_2D : riemannSum2D X P₁ Q₁ tags - riemannSum2D X P₂ Q₂ τ =
        ∑ i : Fin P₁.intervals, ∑ j : Fin Q₁.intervals,
          ∑ k ∈ KP i, ∑ l ∈ KQ j,
            (P₂.length k * Q₂.length l) •
              (X ((tags i j).1.val, (tags i j).2.val) - X ((τ k l).1.val, (τ k l).2.val)) := by
      dsimp only [riemannSum2D]
      rw [refinement_sum_eq idxP hmonoP hspecP h0P hlP]
      have hr : ∀ i, ∑ k ∈ KP i, ∑ l : Fin Q₂.intervals,
            (P₂.length k * Q₂.length l) • X ((τ k l).1.val, (τ k l).2.val) =
          ∑ j : Fin Q₁.intervals, ∑ k ∈ KP i, ∑ l ∈ KQ j,
            (P₂.length k * Q₂.length l) • X ((τ k l).1.val, (τ k l).2.val) := by
        intro i
        have hstep : ∑ k ∈ KP i, ∑ l : Fin Q₂.intervals,
              (P₂.length k * Q₂.length l) • X ((τ k l).1.val, (τ k l).2.val) =
            ∑ k ∈ KP i, ∑ j : Fin Q₁.intervals, ∑ l ∈ KQ j,
              (P₂.length k * Q₂.length l) • X ((τ k l).1.val, (τ k l).2.val) :=
          Finset.sum_congr rfl fun k _ => refinement_sum_eq idxQ hmonoQ hspecQ h0Q hlQ _
        rw [hstep, Finset.sum_comm]
      have hall_r : ∑ i : Fin P₁.intervals, ∑ k ∈ KP i, ∑ l : Fin Q₂.intervals,
            (P₂.length k * Q₂.length l) • X ((τ k l).1.val, (τ k l).2.val) =
          ∑ i : Fin P₁.intervals, ∑ j : Fin Q₁.intervals, ∑ k ∈ KP i, ∑ l ∈ KQ j,
            (P₂.length k * Q₂.length l) • X ((τ k l).1.val, (τ k l).2.val) :=
        Finset.sum_congr rfl fun i _ => hr i
      rw [hall_r]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _
      have hprod_len : P₁.length i * Q₁.length j = ∑ k ∈ KP i, ∑ l ∈ KQ j, P₂.length k * Q₂.length l := by
        rw [← hsumP i, ← hsumQ j, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _; rw [Finset.mul_sum]
      rw [hprod_len, Finset.sum_smul]
      simp_rw [Finset.sum_smul]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro l _
      rw [smul_sub]
    have hcell_bd : ∀ i j,
        ‖∑ k ∈ KP i, ∑ l ∈ KQ j,
          (P₂.length k * Q₂.length l) •
            (X ((tags i j).1.val, (tags i j).2.val) - X ((τ k l).1.val, (τ k l).2.val))‖ ≤
        (if i ∈ SplitP ∨ j ∈ SplitQ then P₁.length i * Q₁.length j * (2 * M) else 0) := by
      intro i j
      by_cases hsp : i ∈ SplitP ∨ j ∈ SplitQ
      · rw [if_pos hsp]
        have ht_mem : ((tags i j).1.val, (tags i j).2.val) ∈ Set.Icc a b ×ˢ Set.Icc c d :=
          ⟨⟨(partition_endpoint_mem_Icc P₁ i.castSucc).1.trans (tags i j).1.2.1,
            (tags i j).1.2.2.trans (partition_endpoint_mem_Icc P₁ i.succ).2⟩,
           ⟨(partition_endpoint_mem_Icc Q₁ j.castSucc).1.trans (tags i j).2.2.1,
            (tags i j).2.2.2.trans (partition_endpoint_mem_Icc Q₁ j.succ).2⟩⟩
        calc
          ‖∑ k ∈ KP i, ∑ l ∈ KQ j,
              (P₂.length k * Q₂.length l) •
                (X ((tags i j).1.val, (tags i j).2.val) - X ((τ k l).1.val, (τ k l).2.val))‖
              ≤ ∑ k ∈ KP i, ∑ l ∈ KQ j,
                  ‖(P₂.length k * Q₂.length l) •
                    (X ((tags i j).1.val, (tags i j).2.val) - X ((τ k l).1.val, (τ k l).2.val))‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
          _ ≤ ∑ k ∈ KP i, ∑ l ∈ KQ j, (P₂.length k * Q₂.length l) * (2 * M) := by
                apply Finset.sum_le_sum; intro k _
                apply Finset.sum_le_sum; intro l _
                have hpos := mul_pos (partition_length_pos P₂ k) (partition_length_pos Q₂ l)
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
                have hτ_mem : ((τ k l).1.val, (τ k l).2.val) ∈ Set.Icc a b ×ˢ Set.Icc c d :=
                  ⟨⟨(partition_endpoint_mem_Icc P₂ k.castSucc).1.trans (τ k l).1.2.1,
                    (τ k l).1.2.2.trans (partition_endpoint_mem_Icc P₂ k.succ).2⟩,
                   ⟨(partition_endpoint_mem_Icc Q₂ l.castSucc).1.trans (τ k l).2.2.1,
                    (τ k l).2.2.2.trans (partition_endpoint_mem_Icc Q₂ l.succ).2⟩⟩
                have hle2M : ‖X ((tags i j).1.val, (tags i j).2.val) - X ((τ k l).1.val, (τ k l).2.val)‖ ≤ 2 * M :=
                  (norm_sub_le _ _).trans (by linarith [hM _ ht_mem, hM _ hτ_mem])
                exact mul_le_mul_of_nonneg_left hle2M hpos.le
          _ = P₁.length i * Q₁.length j * (2 * M) := by
                have : ∀ k, ∑ l ∈ KQ j, P₂.length k * Q₂.length l * (2 * M) =
                    P₂.length k * Q₁.length j * (2 * M) := fun k => by
                  rw [← Finset.sum_mul, ← Finset.mul_sum, hsumQ j]
                simp_rw [this]
                rw [← Finset.sum_mul, ← Finset.sum_mul, hsumP i]
      · rw [if_neg hsp]
        push Not at hsp
        rw [hunsplit_cell i j hsp.1 hsp.2, norm_zero]
    have hdiff_bd : ‖riemannSum2D X P₁ Q₁ tags - riemannSum2D X P₂ Q₂ τ‖ ≤ 2 * M * δ * C := by
      rw [hdiff_2D]
      have h1_le : ‖∑ i : Fin P₁.intervals, ∑ j : Fin Q₁.intervals,
            ∑ k ∈ KP i, ∑ l ∈ KQ j,
              (P₂.length k * Q₂.length l) •
                (X ((tags i j).1.val, (tags i j).2.val) - X ((τ k l).1.val, (τ k l).2.val))‖ ≤
          ∑ i : Fin P₁.intervals, ∑ j : Fin Q₁.intervals,
            (if i ∈ SplitP ∨ j ∈ SplitQ then P₁.length i * Q₁.length j * (2 * M) else 0) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hcell_bd i j))
      have h2_le : ∑ i : Fin P₁.intervals, ∑ j : Fin Q₁.intervals,
            (if i ∈ SplitP ∨ j ∈ SplitQ then P₁.length i * Q₁.length j * (2 * M) else 0) ≤
          (∑ i ∈ SplitP, ∑ j : Fin Q₁.intervals, P₁.length i * Q₁.length j * (2 * M)) +
          (∑ i : Fin P₁.intervals, ∑ j ∈ SplitQ, P₁.length i * Q₁.length j * (2 * M)) := by
        have hstep : ∀ i : Fin P₁.intervals,
            (∑ j : Fin Q₁.intervals, if i ∈ SplitP ∨ j ∈ SplitQ then P₁.length i * Q₁.length j * (2 * M) else 0) ≤
            (if i ∈ SplitP then ∑ j : Fin Q₁.intervals, P₁.length i * Q₁.length j * (2 * M) else 0) +
            (∑ j : Fin Q₁.intervals, if j ∈ SplitQ then P₁.length i * Q₁.length j * (2 * M) else 0) := by
          intro i
          by_cases hi : i ∈ SplitP
          · rw [if_pos hi]
            have h1' : (∑ j : Fin Q₁.intervals, if i ∈ SplitP ∨ j ∈ SplitQ then P₁.length i * Q₁.length j * (2 * M) else 0) =
                ∑ j : Fin Q₁.intervals, P₁.length i * Q₁.length j * (2 * M) := by
              apply Finset.sum_congr rfl; intro j _; rw [if_pos (Or.inl hi)]
            rw [h1']
            have hnn : 0 ≤ ∑ j : Fin Q₁.intervals, if j ∈ SplitQ then P₁.length i * Q₁.length j * (2 * M) else 0 := by
              apply Finset.sum_nonneg; intro j _
              split_ifs
              · exact mul_nonneg (mul_nonneg (partition_length_pos P₁ i).le (partition_length_pos Q₁ j).le) (by linarith)
              · exact le_refl 0
            linarith
          · rw [if_neg hi, zero_add]
            apply Finset.sum_le_sum; intro j _
            simp [hi]
        calc
          ∑ i : Fin P₁.intervals, ∑ j : Fin Q₁.intervals,
              (if i ∈ SplitP ∨ j ∈ SplitQ then P₁.length i * Q₁.length j * (2 * M) else 0)
              ≤ ∑ i : Fin P₁.intervals,
                  ((if i ∈ SplitP then ∑ j : Fin Q₁.intervals, P₁.length i * Q₁.length j * (2 * M) else 0) +
                   (∑ j : Fin Q₁.intervals, if j ∈ SplitQ then P₁.length i * Q₁.length j * (2 * M) else 0)) :=
                Finset.sum_le_sum fun i _ => hstep i
          _ = (∑ i ∈ SplitP, ∑ j : Fin Q₁.intervals, P₁.length i * Q₁.length j * (2 * M)) +
              (∑ i : Fin P₁.intervals, ∑ j ∈ SplitQ, P₁.length i * Q₁.length j * (2 * M)) := by
                rw [Finset.sum_add_distrib]
                congr 1
                · rw [← Finset.sum_filter]; simp
                · apply Finset.sum_congr rfl; intro i _
                  rw [← Finset.sum_filter]; simp
      have hA : ∑ i ∈ SplitP, ∑ j : Fin Q₁.intervals, P₁.length i * Q₁.length j * (2 * M) ≤
          ((P₀.intervals + 1 : ℕ) : ℝ) * δ * (d - c) * (2 * M) := by
        have hinner : ∀ i, ∑ j : Fin Q₁.intervals, P₁.length i * Q₁.length j * (2 * M) =
            P₁.length i * (d - c) * (2 * M) := fun i => by
          rw [← Finset.sum_mul, ← Finset.mul_sum, partition_sum_length Q₁]
        simp_rw [hinner]
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have hsp_le : ∑ i ∈ SplitP, P₁.length i ≤ ((P₀.intervals + 1 : ℕ) : ℝ) * δ := by
          calc
            ∑ i ∈ SplitP, P₁.length i ≤ ∑ _i ∈ SplitP, δ := Finset.sum_le_sum fun i _ => (h1 i).le
            _ = (SplitP.card : ℝ) * δ := by simp
            _ ≤ ((P₀.intervals + 1 : ℕ) : ℝ) * δ :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (split_intervals_card_le P₁ P₀)) hδ_pos.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsp_le (sub_pos.mpr hcd).le) (by linarith)
      have hB : ∑ i : Fin P₁.intervals, ∑ j ∈ SplitQ, P₁.length i * Q₁.length j * (2 * M) ≤
          (b - a) * (((Q₀.intervals + 1 : ℕ) : ℝ) * δ) * (2 * M) := by
        rw [Finset.sum_comm]
        have hinner : ∀ j, ∑ i : Fin P₁.intervals, P₁.length i * Q₁.length j * (2 * M) =
            (b - a) * Q₁.length j * (2 * M) := fun j => by
          rw [← Finset.sum_mul, ← Finset.sum_mul, partition_sum_length P₁]
        simp_rw [hinner]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        have hsq_le : ∑ j ∈ SplitQ, Q₁.length j ≤ ((Q₀.intervals + 1 : ℕ) : ℝ) * δ := by
          calc
            ∑ j ∈ SplitQ, Q₁.length j ≤ ∑ _j ∈ SplitQ, δ := Finset.sum_le_sum fun j _ => (h2 j).le
            _ = (SplitQ.card : ℝ) * δ := by simp
            _ ≤ ((Q₀.intervals + 1 : ℕ) : ℝ) * δ :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (split_intervals_card_le Q₁ Q₀)) hδ_pos.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq_le (sub_pos.mpr hab).le) (by linarith)
      have hsum_bd : ((P₀.intervals + 1 : ℕ) : ℝ) * δ * (d - c) * (2 * M) +
          (b - a) * (((Q₀.intervals + 1 : ℕ) : ℝ) * δ) * (2 * M) = 2 * M * δ * C := by
        dsimp only [C]; ring
      linarith
    have hQ₂ := hPQ₀ P₂ Q₂ (commonRefinement_refines_right P₁ P₀)
      (commonRefinement_refines_right Q₁ Q₀) τ
    have hlt_half : 2 * M * δ * C < ε / 2 := by
      dsimp only [δ]
      have hcalc : 2 * M * (ε / (4 * C * (M + 1))) * C = (ε / 2) * (M / (M + 1)) := by
        have hCne : C ≠ 0 := ne_of_gt hC_pos
        have hMne : M + 1 ≠ 0 := by linarith
        field_simp; ring
      rw [hcalc]
      have hfrac : M / (M + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    have htri : ‖riemannSum2D X P₁ Q₁ tags - I‖ ≤
        ‖riemannSum2D X P₁ Q₁ tags - riemannSum2D X P₂ Q₂ τ‖ +
        ‖riemannSum2D X P₂ Q₂ τ - I‖ := by
      have heq : riemannSum2D X P₁ Q₁ tags - I =
          (riemannSum2D X P₁ Q₁ tags - riemannSum2D X P₂ Q₂ τ) +
          (riemannSum2D X P₂ Q₂ τ - I) := by abel
      rw [heq]; exact norm_add_le _ _
    linarith
  refine ⟨hmesh2D, ?_⟩
  intro P' P'' hP' hP'' tags
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hmesh2D ε hε
  have h1 := hP' δ hδ
  have h2 := hP'' δ hδ
  rw [Filter.eventually_prod_iff]
  refine ⟨fun n => ∀ i, (P' n).length i < δ, h1, fun m => ∀ j, (P'' m).length j < δ, h2, ?_⟩
  intro n hn m hm
  rw [dist_eq_norm]
  exact hδ' (P' n) (P'' m) hn hm (tags n m)

end OMA.S_mo_327662_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_327662_c2.main :=
  ⟨OMA.S_mo_327662_c2_Proof.part1_uniqueness,
   OMA.S_mo_327662_c2_Proof.part2_equivalences,
   OMA.S_mo_327662_c2_Proof.part3_bounded_and_lebesgue,
   OMA.S_mo_327662_c2_Proof.part4_counterexample,
   OMA.S_mo_327662_c2_Proof.part5_several_variables⟩
