import OMAStatements.S_mo_500389
import Mathlib

namespace OMA_H_S
open MeasureTheory OMA.S_mo_500389 Set

lemma approx (U : Set ℝ) (hU : IsOpen U) (hf : volume U ≠ ⊤) (δ : ENNReal) (hδ : 0 < δ) :
    ∃ s : Finset (ℚ × ℚ), (⋃ q ∈ s, Ioo (q.1:ℝ) q.2) ⊆ U ∧ volume (U \ ⋃ q ∈ s, Ioo (q.1:ℝ) q.2) < δ := by
  classical
  let S : Set (ℚ × ℚ) := {q | Ioo (q.1:ℝ) q.2 ⊆ U}
  have hS : U = ⋃ q : S, Ioo (q.1.1:ℝ) q.1.2 := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨a, b, hab, h⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hU.mem_nhds hx)
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hab.1
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hab.2
      exact mem_iUnion.2 ⟨⟨(p, r), (Ioo_subset_Ioo hp1.le hr2.le).trans h⟩, hp2, hr1⟩
    · exact iUnion_subset fun q => q.2
  have h1 : volume U = ⨆ t : Finset S, volume (⋃ q ∈ t, Ioo (q.1.1:ℝ) q.1.2) := by
    conv_lhs => rw [hS]
    have e1 : (⋃ q : S, Ioo (q.1.1:ℝ) q.1.2) = ⋃ t : Finset S, ⋃ q ∈ t, Ioo (q.1.1:ℝ) q.1.2 :=
      iUnion_eq_iUnion_finset _
    rw [e1]
    refine Directed.measure_iUnion (Monotone.directed_le ?_)
    intro a b hab
    exact biUnion_subset_biUnion_left hab
  have key : ∃ t : Finset S, volume U < volume (⋃ q ∈ t, Ioo (q.1.1:ℝ) q.1.2) + δ := by
    have h2 : volume U < ⨆ t : Finset S, (volume (⋃ q ∈ t, Ioo (q.1.1:ℝ) q.1.2) + δ) := by
      rw [← ENNReal.iSup_add, ← h1]
      exact ENNReal.lt_add_right hf hδ.ne'
    exact lt_iSup_iff.1 h2
  obtain ⟨t, ht⟩ := key
  refine ⟨t.image Subtype.val, ?_⟩
  have e : (⋃ q ∈ t.image Subtype.val, Ioo (q.1:ℝ) q.2) = ⋃ q ∈ t, Ioo (q.1.1:ℝ) q.1.2 :=
    Finset.set_biUnion_finset_image
  rw [e]
  have hsub : (⋃ q ∈ t, Ioo (q.1.1:ℝ) q.1.2) ⊆ U := iUnion₂_subset fun q _ => q.2
  refine ⟨hsub, ?_⟩
  have hm : MeasurableSet (⋃ q ∈ t, Ioo (q.1.1:ℝ) q.1.2) :=
    t.measurableSet_biUnion fun _ _ => measurableSet_Ioo
  have hfin := ne_top_of_le_ne_top hf (measure_mono (μ := volume) hsub)
  rw [measure_sdiff hsub hm.nullMeasurableSet hfin]
  exact ENNReal.sub_lt_of_lt_add (measure_mono hsub) (by rwa [add_comm])

lemma linked (e : ENNReal) (he : 0 < e) (n : ℕ) : ∃ c : Amoeba e → ℕ, ∀ x : Fin n → Amoeba e,
      (∀ i j, c (x i) = c (x j)) → ∃ V : Amoeba e, ∀ i, (x i).1 ⊆ V.1 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => 0, fun _ _ => ⟨⟨∅, isOpen_empty, by simpa using he⟩, fun i => i.elim0⟩⟩
  by_cases htop : e = ⊤
  · refine ⟨fun _ => 0, fun x _ => ⟨⟨⋃ i, (x i).1, isOpen_iUnion fun i => (x i).2.1, ?_⟩,
      fun i => subset_iUnion (fun i => (x i).1) i⟩⟩
    refine lt_of_le_of_lt (measure_iUnion_fintype_le _ _) ?_
    exact lt_of_lt_of_le (ENNReal.sum_lt_top.2 fun i _ => lt_of_lt_of_le (x i).2.2 le_top) htop.ge
  have H : ∀ U : Amoeba e, ∃ s : Finset (ℚ × ℚ), (⋃ q ∈ s, Ioo (q.1:ℝ) q.2) ⊆ U.1 ∧
      volume (U.1 \ ⋃ q ∈ s, Ioo (q.1:ℝ) q.2) < (e - volume (⋃ q ∈ s, Ioo (q.1:ℝ) q.2)) / n := by
    intro U
    obtain ⟨s, h1, h2⟩ := approx U.1 U.2.1 U.2.2.ne_top ((e - volume U.1) / n)
      (ENNReal.div_pos (tsub_pos_of_lt U.2.2).ne' (ENNReal.natCast_ne_top n))
    exact ⟨s, h1, h2.trans_le (ENNReal.div_le_div_right (tsub_le_tsub_left (measure_mono h1) _) _)⟩
  choose s hs1 hs2 using H
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (Finset (ℚ × ℚ))
  refine ⟨fun U => enc (s U), fun x hx => ?_⟩
  let i0 : Fin n := ⟨0, hn⟩
  let F := ⋃ q ∈ s (x i0), Ioo (q.1:ℝ) q.2
  have hsame : ∀ i, s (x i) = s (x i0) := fun i => henc (hx i i0)
  have hF : volume F < e := lt_of_le_of_lt (measure_mono (hs1 _)) (x i0).2.2
  refine ⟨⟨⋃ i, (x i).1, isOpen_iUnion fun i => (x i).2.1, ?_⟩,
      fun i => subset_iUnion (fun i => (x i).1) i⟩
  have hsub : (⋃ i, (x i).1) ⊆ F ∪ ⋃ i, ((x i).1 \ F) := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    by_cases h : y ∈ F
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.2 ⟨i, hi, h⟩)
  have hsum : ∑ i, volume ((x i).1 \ F) < e - volume F := by
    have : ∑ _i : Fin n, (e - volume F) / n = e - volume F := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_div_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)
    rw [← this]
    refine ENNReal.sum_lt_sum_of_nonempty ⟨i0, Finset.mem_univ _⟩ fun i _ => ?_
    have := hs2 (x i)
    rwa [hsame i] at this
  refine lt_of_le_of_lt ((measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_iUnion_fintype_le _ _)))) ?_
  rw [add_comm]
  exact lt_tsub_iff_right.1 hsum

lemma dense (e : ENNReal) (N : Set ℝ) (hN : volume N = 0) : IsDense {V : Amoeba e | N ⊆ V.1} := by
  intro U
  have : volume (U.1 ∪ N) < e :=
    lt_of_le_of_lt (measure_union_le _ _) (by rw [hN, add_zero]; exact U.2.2)
  obtain ⟨V, h1, h2, h3⟩ := Set.exists_isOpen_lt_of_lt _ _ this
  exact ⟨⟨V, h2, h3⟩, subset_union_right.trans h1, subset_union_left.trans h1⟩

lemma nullU (I : Type) (ax : AmoebaAxiom I) (N : I → Set ℝ) (hN : ∀ i, volume (N i) = 0) :
    volume (⋃ i, N i) = 0 := by
  by_contra h
  let e : ENNReal := min (volume (⋃ i, N i) / 2) 1
  have he : 0 < e := lt_min (ENNReal.half_pos h) zero_lt_one
  have hlt : e < volume (⋃ i, N i) := by
    by_cases ht : volume (⋃ i, N i) = ⊤
    · rw [ht]
      exact lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
    · exact lt_of_le_of_lt (min_le_left _ _) (ENNReal.half_lt_self h ht)
  obtain ⟨G, hne, hdir, hmeet⟩ := ax e he (fun i => {V | N i ⊆ V.1}) (fun i => dense e _ (hN i))
  obtain ⟨T, hT, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun U : G => U.1.1) (fun U => U.1.2.1)
  have : Nonempty G := hne.to_subtype
  have hTne : (insert (Classical.arbitrary G) T).Nonempty := insert_nonempty _ _
  obtain ⟨f, hf⟩ := (hT.insert (Classical.arbitrary G)).exists_eq_range hTne
  have hsub : (⋃ i, N i) ⊆ ⋃ n, (f n).1.1 := by
    refine iUnion_subset fun i => ?_
    obtain ⟨U, hU, hUD⟩ := hmeet i
    intro y hy
    have : y ∈ ⋃ U : G, U.1.1 := mem_iUnion.2 ⟨⟨U, hU⟩, hUD hy⟩
    rw [← hTu] at this
    obtain ⟨V, hV, hyV⟩ := mem_iUnion₂.1 this
    have : V ∈ range f := hf ▸ mem_insert_of_mem _ hV
    obtain ⟨n, rfl⟩ := this
    exact mem_iUnion.2 ⟨n, hyV⟩
  have bound : ∀ n, ∃ W ∈ G, ∀ m ≤ n, (f m).1.1 ⊆ W.1 := by
    intro n
    induction n with
    | zero => exact ⟨(f 0).1, (f 0).2, fun m hm => by rw [Nat.le_zero.1 hm]⟩
    | succ n ih =>
      obtain ⟨W, hW, h1⟩ := ih
      obtain ⟨Z, hZ, z1, z2⟩ := hdir W hW (f (n+1)).1 (f (n+1)).2
      refine ⟨Z, hZ, fun m hm => ?_⟩
      rcases Nat.le_succ_iff.1 hm with h' | h'
      · exact (h1 m h').trans z1
      · rw [h']; exact z2
  have : volume (⋃ n, (f n).1.1) ≤ e := by
    rw [measure_iUnion_eq_iSup_accumulate]
    refine iSup_le fun n => ?_
    obtain ⟨W, _, h1⟩ := bound n
    exact (measure_mono (iUnion₂_subset h1)).trans W.2.2.le
  exact absurd ((measure_mono hsub).trans this) (not_le.2 hlt)

lemma meas (I : Type) (ax : AmoebaAxiom I) (A : I → Set ℝ) (hA : ∀ i, NullMeasurableSet (A i) volume) :
    NullMeasurableSet (⋃ i, A i) volume := by
  obtain ⟨ν, hν, h1, h2⟩ := exists_isFiniteMeasure_absolutelyContinuous (volume : Measure ℝ)
  let T : I → Set ℝ := fun i => toMeasurable volume (A i)
  let f : Set I → ENNReal := fun J => ν (⋃ j ∈ J, T j)
  let S : Set ENNReal := f '' {J | J.Countable}
  have hS : S.Nonempty := ⟨_, ∅, countable_empty, rfl⟩
  obtain ⟨u, _, hu, huS⟩ := exists_seq_tendsto_sSup hS (OrderTop.bddAbove S)
  choose J hJ hJu using huS
  let K := ⋃ n, J n
  have hK : K.Countable := countable_iUnion hJ
  let M := ⋃ j ∈ K, T j
  have hM : MeasurableSet M := MeasurableSet.biUnion hK fun _ _ => measurableSet_toMeasurable _ _
  have hmax : sSup S ≤ ν M := by
    refine le_of_tendsto' hu fun n => ?_
    rw [← hJu n]
    exact measure_mono (biUnion_subset_biUnion_left (subset_iUnion J n))
  have hN : ∀ i, volume (A i \ M) = 0 := by
    intro i
    have hle : ν (M ∪ T i) ≤ ν M := by
      have hmem : ν (M ∪ T i) ∈ S := by
        refine ⟨insert i K, hK.insert i, ?_⟩
        show ν (⋃ j ∈ insert i K, T j) = ν (M ∪ T i)
        rw [biUnion_insert, union_comm]
      exact le_trans (le_sSup hmem) hmax
    have : ν (T i \ M) = 0 := by
      have h3 := measure_add_sdiff (μ := ν) hM.nullMeasurableSet (T i)
      have h4 : ν M + ν (T i \ M) ≤ ν M + 0 := by rw [h3, add_zero]; exact hle
      exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left (measure_ne_top ν M)).1 h4)
    exact measure_mono_null (sdiff_subset_sdiff_left (subset_toMeasurable _ _)) (h1 this)
  refine hM.nullMeasurableSet.congr (Filter.EventuallyEq.symm (ae_eq_set.2 ⟨?_, ?_⟩))
  · have : (⋃ i, A i) \ M = ⋃ i, (A i \ M) := iUnion_sdiff _ _
    rw [this]
    exact nullU I ax _ hN
  · have : M \ (⋃ i, A i) ⊆ ⋃ j ∈ K, (T j \ A j) := by
      rintro y ⟨hy, hn⟩
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
      exact mem_iUnion₂.2 ⟨j, hj, hyj, fun h => hn (mem_iUnion.2 ⟨j, h⟩)⟩
    refine measure_mono_null this ((measure_biUnion_null_iff hK).2 fun j _ => ?_)
    exact (ae_eq_set.1 (hA j).toMeasurable_ae_eq).1

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_500389.main := by
  refine ⟨OMA_H_S.linked, ?_, OMA_H_S.dense, OMA_H_S.meas⟩
  intro e he X R mono uniq
  obtain ⟨c, hc⟩ := OMA_H_S.linked e he 2
  have H : ∀ v : {v | ∃ U n, R U n v}, ∃ U n, R U n v.1 := fun v => v.2
  choose U n h using H
  refine Set.countable_coe_iff.1 (Function.Injective.countable (f := fun v => (n v, c (U v))) ?_)
  intro v w hvw
  simp only [Prod.mk.injEq] at hvw
  obtain ⟨V, hV⟩ := hc ![U v, U w] (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hvw.2])
  have a := mono _ V _ _ (hV 0) (h v)
  have b := mono _ V _ _ (hV 1) (h w)
  rw [← hvw.1] at b
  exact Subtype.ext (uniq _ _ _ _ a b)
