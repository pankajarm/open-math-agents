import OMAStatements.S_arxiv_2106_10559_c2
import Mathlib

open OMA.S_arxiv_2106_10559_c2

namespace Ants

open Filter Set MeasureTheory
open scoped Topology unitInterval

variable {n k : ℕ}

/-! One step of the walk. -/

/-- The vertex reached from `v` with the draw `x`. -/
noncomputable def step (G : Graph n k) (f : Fin n) (w : Fin k → ℕ) (v : Fin n) (x : I) : Fin n :=
  match G.pick f v w x with
  | none => v
  | some e => G.opposite v e

lemma walk_succ (G : Graph n k) (s f : Fin n) (w : Fin k → ℕ) (u : ℕ → I) (t : ℕ) :
    G.walk s f w u (t + 1) = step G f w (G.walk s f w u t) (u t) := rfl

lemma step_food (G : Graph n k) (f : Fin n) (w : Fin k → ℕ) (x : I) : step G f w f x = f := by
  simp [step, Graph.pick]

open Classical in
/-- The comparisons that decide every choice. -/
noncomputable def key (G : Graph n k) (w : Fin k → ℕ) (x : I) : Fin n × Fin k → Prop :=
  fun p => (x : ℝ) * ∑ e ∈ Finset.univ.filter (G.incident p.1), (w e : ℝ) <
    ∑ j ∈ (Finset.univ.filter (G.incident p.1)).filter (· ≤ p.2), (w j : ℝ)

lemma pick_congr (G : Graph n k) (f v : Fin n) (w : Fin k → ℕ) {x y : I}
    (h : key G w x = key G w y) : G.pick f v w x = G.pick f v w y := by
  have h1 : ∀ e, _ = _ := fun e => congrFun h (v, e)
  simp only [key] at h1
  unfold Graph.pick
  simp only [h1]

lemma step_congr (G : Graph n k) (f : Fin n) (w : Fin k → ℕ) (v : Fin n) {x y : I}
    (h : key G w x = key G w y) : step G f w v x = step G f w v y := by
  unfold step; rw [pick_congr G f v w h]

lemma measurable_key_cell (G : Graph n k) (w : Fin k → ℕ) (c : Fin n × Fin k → Prop) :
    MeasurableSet {x : I | key G w x = c} := by
  have : {x : I | key G w x = c} = ⋂ p, {x : I | key G w x p ↔ c p} := by
    ext x; simp [funext_iff]
  rw [this]
  refine MeasurableSet.iInter fun p => ?_
  by_cases hp : c p
  · simp only [hp, iff_true, key]
    exact measurableSet_lt (measurable_subtype_coe.mul_const _) measurable_const
  · simp only [hp, iff_false, key]
    exact (measurableSet_lt (measurable_subtype_coe.mul_const _) measurable_const).compl

lemma pick_incident (G : Graph n k) (f v : Fin n) (w : Fin k → ℕ) (x : I) (e : Fin k)
    (h : G.pick f v w x = some e) : v ≠ f ∧ G.incident v e := by
  classical
  unfold Graph.pick at h
  by_cases hv : v = f
  · simp [hv] at h
  · refine ⟨hv, ?_⟩
    simp only [hv, if_false] at h
    split_ifs at h with h1 h2
    · have h3 := Finset.min'_mem _ h1
      rw [Option.some.inj h] at h3
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 h3).1).2
    · have h3 := Finset.min'_mem _ h2
      rw [Option.some.inj h] at h3
      exact (Finset.mem_filter.1 h3).2

/-- Every edge at `v` is picked on an interval of positive length. -/
lemma pick_pos (G : Graph n k) (f v : Fin n) (w : Fin k → ℕ) (hw : ∀ e, 1 ≤ w e) (hv : v ≠ f)
    (e : Fin k) (he : G.incident v e) :
    0 < (volume : Measure I) {x | G.pick f v w x = some e} := by
  classical
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.filter (G.incident v) := ⟨_, rfl⟩
  have heE : e ∈ E := by rw [hE]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩
  let W : ℝ := ∑ j ∈ E, (w j : ℝ)
  let c : ℝ := ∑ j ∈ E.filter (· < e), (w j : ℝ)
  have hwe : (1 : ℝ) ≤ w e := by exact_mod_cast hw e
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => by positivity
  have hle : ∑ j ∈ E.filter (· ≤ e), (w j : ℝ) = c + w e := by
    have : E.filter (· ≤ e) = insert e (E.filter (· < e)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert, le_iff_lt_or_eq]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl h2
      · rintro (h | h)
        · exact ⟨h ▸ heE, Or.inr h⟩
        · exact ⟨h.1, Or.inl h.2⟩
    rw [this, Finset.sum_insert (by simp)]; ring
  have hcW : c + w e ≤ W := by
    rw [← hle]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => by positivity
  have hW : 0 < W := by linarith
  have hx : c / W ∈ I := ⟨by positivity, (div_le_one hW).2 (by linarith)⟩
  have hy : (c + w e) / W ∈ I := ⟨by positivity, (div_le_one hW).2 hcW⟩
  have hsub : Set.Ico (⟨c / W, hx⟩ : I) ⟨(c + w e) / W, hy⟩ ⊆ {x | G.pick f v w x = some e} := by
    rintro x ⟨h1, h2⟩
    have h1' : c ≤ (x : ℝ) * W := (div_le_iff₀ hW).1 h1
    have h2' : (x : ℝ) * W < c + w e := (lt_div_iff₀ hW).1 h2
    have hmem : e ∈ E.filter (fun e => (x : ℝ) * W < ∑ j ∈ E.filter (· ≤ e), (w j : ℝ)) :=
      Finset.mem_filter.2 ⟨heE, by rw [hle]; exact h2'⟩
    have hmin : ∀ h, (E.filter (fun e => (x : ℝ) * W < ∑ j ∈ E.filter (· ≤ e), (w j : ℝ))).min' h
        = e := by
      intro h
      refine le_antisymm (Finset.min'_le _ _ hmem) (Finset.le_min' _ _ _ fun j hj => ?_)
      by_contra hlt
      push Not at hlt
      have h3 := (Finset.mem_filter.1 hj).2
      have h4 : ∑ i ∈ E.filter (· ≤ j), (w i : ℝ) ≤ c := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨hi.1, hi.2.trans_lt hlt⟩
      linarith
    change G.pick f v w x = some e
    unfold Graph.pick
    simp only [hv, if_false, ← hE]
    rw [dif_pos ⟨e, hmem⟩, hmin]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [unitInterval.volume_Ico, ENNReal.ofReal_pos]
  change 0 < (c + w e) / W - c / W
  rw [← sub_div]
  apply div_pos _ hW
  linarith

/-- A draw whose cell has positive probability. -/
def Good (G : Graph n k) (w : Fin k → ℕ) (x : I) : Prop :=
  0 < (volume : Measure I) {y | key G w y = key G w x}

lemma exists_good (G : Graph n k) (w : Fin k → ℕ) (S : Set I) (hS : 0 < (volume : Measure I) S) :
    ∃ x ∈ S, Good G w x := by
  by_contra hcon
  push Not at hcon
  have hcov : S ⊆ ⋃ c : Fin n × Fin k → Prop, {y | key G w y = c} ∩ S := by
    intro y hy; exact Set.mem_iUnion.2 ⟨key G w y, rfl, hy⟩
  have h0 : (volume : Measure I) (⋃ c : Fin n × Fin k → Prop, {y | key G w y = c} ∩ S) = 0 := by
    refine measure_iUnion_null fun c => ?_
    rcases Set.eq_empty_or_nonempty ({y | key G w y = c} ∩ S) with h | ⟨x, hx, hxS⟩
    · rw [h]; exact measure_empty
    · have h1 := hcon x hxS
      unfold Good at h1
      rw [not_lt, nonpos_iff_eq_zero, show key G w x = c from hx] at h1
      exact measure_mono_null Set.inter_subset_left h1
  exact hS.ne' (measure_mono_null hcov h0)

lemma opposite_of (G : Graph n k) {v v' : Fin n} {e : Fin k}
    (h : G.left e = v ∧ G.right e = v' ∨ G.right e = v ∧ G.left e = v') :
    G.incident v e ∧ G.opposite v e = v' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inl h1, by simp [Graph.opposite, h1, h2]⟩
  · refine ⟨Or.inr h1, ?_⟩
    have : G.left e ≠ v := fun h => G.loopless e (h.trans h1.symm)
    rw [Graph.opposite, if_neg this, h2]

lemma word_from (G : Graph n k) (f : Fin n) (w : Fin k → ℕ) (hw : ∀ e, 1 ≤ w e) (v : Fin n)
    (hc : Relation.ReflTransGen G.adjacent v f) :
    ∃ xs : List I, (∀ x ∈ xs, Good G w x) ∧ xs.foldl (step G f w) v = f := by
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp, rfl⟩
  | @head v v' hvv' _ ih =>
    by_cases hv : v = f
    · exact ⟨[], by simp, hv⟩
    · obtain ⟨e, he⟩ := hvv'
      obtain ⟨hinc, hopp⟩ := opposite_of G he
      obtain ⟨x, hx, hgood⟩ := exists_good G w _ (pick_pos G f v w hw hv e hinc)
      obtain ⟨xs, h1, h2⟩ := ih
      refine ⟨x :: xs, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hgood
        · exact h1 y hy
      · have hx' : G.pick f v w x = some e := hx
        have : step G f w v x = v' := by simp only [step, hx', hopp]
        rw [List.foldl_cons, this, h2]

lemma foldl_food (G : Graph n k) (f : Fin n) (w : Fin k → ℕ) (xs : List I) :
    xs.foldl (step G f w) f = f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, step_food, ih]

/-- One word of draws that leads every vertex to the food. -/
lemma universal_word (G : Graph n k) (f : Fin n) (w : Fin k → ℕ) (hw : ∀ e, 1 ≤ w e)
    (hc : ∀ v v', Relation.ReflTransGen G.adjacent v v') :
    ∃ xs : List I, (∀ x ∈ xs, Good G w x) ∧ ∀ v, xs.foldl (step G f w) v = f := by
  have : ∀ S : Finset (Fin n), ∃ xs : List I, (∀ x ∈ xs, Good G w x) ∧
      ∀ v ∈ S, xs.foldl (step G f w) v = f := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp⟩
    | insert v S _ ih =>
      obtain ⟨xs, h1, h2⟩ := ih
      obtain ⟨ys, h3, h4⟩ := word_from G f w hw (xs.foldl (step G f w) v) (hc _ _)
      refine ⟨xs ++ ys, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact h1 x hx
        · exact h3 x hx
      · intro v' hv'
        rw [List.foldl_append]
        rcases Finset.mem_insert.1 hv' with rfl | hv'
        · exact h4
        · rw [h2 v' hv', foldl_food]
  obtain ⟨xs, h1, h2⟩ := this Finset.univ
  exact ⟨xs, h1, fun v => h2 v (Finset.mem_univ _)⟩

/-! Almost surely every word of positive probability occurs. -/

instance : IsProbabilityMeasure samples := by unfold samples; infer_instance

lemma word_occurs (a N : ℕ) (hN : 1 ≤ N) (C : ℕ → Set I) (hm : ∀ i, MeasurableSet (C i))
    (hp : ∀ i, i < N → 0 < (volume : Measure I) (C i)) :
    ∀ᵐ u ∂samples, ∃ t, ∀ i, i < N → u (a, t + i) ∈ C i := by
  classical
  let T : ℕ → Finset (ℕ × ℕ) := fun m => (Finset.range N).image fun i => (a, m * N + i)
  let c : ℕ × ℕ → Set I := fun p => C (p.2 % N)
  let E : ℕ → Set (ℕ × ℕ → I) := fun m => Set.pi (T m) c
  have hcm : ∀ p, MeasurableSet (c p) := fun p => hm _
  have hE : ∀ m, samples (E m) = ∏ i ∈ Finset.range N, (volume : Measure I) (C i) := by
    intro m
    have h1 : samples (E m) = ∏ p ∈ T m, (volume : Measure I) (c p) :=
      Measure.infinitePi_pi _ fun p _ => hcm p
    rw [h1, Finset.prod_image]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      simp only [c]
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
    · intro i _ j _ hij
      have := congrArg Prod.snd hij
      simpa using this
  have hEm : ∀ m, MeasurableSet (E m) := fun m =>
    MeasurableSet.pi (Finset.countable_toSet _) fun p _ => hcm p
  have hdisj : ∀ m m', m ≠ m' → Disjoint (T m) (T m') := by
    intro m m' hmm
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 hp'
    have hi' := Finset.mem_range.1 hi
    have hj' := Finset.mem_range.1 hj
    have h2 : m' * N + j = m * N + i := congrArg Prod.snd hij
    apply hmm
    have h3 : (m * N + i) / N = m := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi', add_zero]
    have h4 : (m' * N + j) / N = m' := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj', add_zero]
    rw [← h3, ← h4, h2]
  have hind : ProbabilityTheory.iIndepSet E samples := by
    rw [ProbabilityTheory.iIndepSet_iff_meas_biInter hEm]
    intro S
    have h1 : (⋂ m ∈ S, E m) = Set.pi (S.biUnion T : Finset (ℕ × ℕ)) c := by
      ext u
      simp only [E, Set.mem_iInter, Set.mem_pi, Finset.mem_coe, Finset.mem_biUnion]
      constructor
      · rintro h p ⟨m, hm, hp⟩; exact h m hm p hp
      · intro h m hm p hp; exact h p ⟨m, hm, hp⟩
    have h2 : samples (Set.pi (S.biUnion T : Finset (ℕ × ℕ)) c)
        = ∏ p ∈ S.biUnion T, (volume : Measure I) (c p) :=
      Measure.infinitePi_pi _ fun p _ => hcm p
    rw [h1, h2, Finset.prod_biUnion fun m _ m' _ h => hdisj m m' h]
    refine Finset.prod_congr rfl fun m _ => ?_
    exact (Measure.infinitePi_pi _ fun p _ => hcm p).symm
  have hsum : ∑' m, samples (E m) = ⊤ := by
    simp only [hE]
    refine ENNReal.tsum_const_eq_top_of_ne_zero ?_
    rw [Finset.prod_ne_zero_iff]
    exact fun i hi => (hp i (Finset.mem_range.1 hi)).ne'
  have h1 := ProbabilityTheory.measure_limsup_eq_one hEm hind hsum
  have hmeas : MeasurableSet (limsup E atTop) := MeasurableSet.measurableSet_limsup hEm
  have h2 : ∀ᵐ u ∂samples, u ∈ limsup E atTop := by
    rw [← prob_compl_eq_zero_iff hmeas] at h1
    exact h1
  filter_upwards [h2] with u hu
  rw [mem_limsup_iff_frequently_mem] at hu
  obtain ⟨m, hm⟩ := hu.exists
  refine ⟨m * N, fun i hi => ?_⟩
  have h3 := hm (a, m * N + i) (Finset.mem_coe.2
    (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩))
  simp only [c] at h3
  rwa [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, mul_comm] at h3

lemma walk_word (G : Graph n k) (s f : Fin n) (w : Fin k → ℕ) (u : ℕ → I) (xs : List I) :
    ∀ t, (∀ i (h : i < xs.length), key G w (u (t + i)) = key G w xs[i]) →
      G.walk s f w u (t + xs.length) = xs.foldl (step G f w) (G.walk s f w u t) := by
  induction xs with
  | nil => intro t _; rfl
  | cons x xs ih =>
    intro t h
    have h0 := h 0 (by simp)
    have h1 := ih (t + 1) fun i hi => by
      have := h (i + 1) (by simpa using hi)
      simpa [add_assoc, add_comm 1 i] using this
    rw [List.foldl_cons, List.length_cons, ← add_assoc, add_right_comm, h1, walk_succ]
    congr 1
    exact step_congr G f w _ h0

/-- For fixed weights an ant reaches the food almost surely. -/
lemma hits (G : Graph n k) (s f : Fin n) (w : Fin k → ℕ) (hw : ∀ e, 1 ≤ w e)
    (hc : ∀ v v', Relation.ReflTransGen G.adjacent v v') (a : ℕ) :
    ∀ᵐ u ∂samples, ∃ t, G.walk s f w (fun t => u (a, t)) t = f := by
  obtain ⟨xs, h1, h2⟩ := universal_word G f w hw hc
  rcases Nat.eq_zero_or_pos xs.length with h0 | h0
  · refine Eventually.of_forall fun u => ⟨0, ?_⟩
    have := h2 s
    rw [List.length_eq_zero_iff.1 h0] at this
    exact this
  · let C : ℕ → Set I := fun i => {y | key G w y = key G w (xs.getD i 0)}
    filter_upwards [word_occurs a xs.length h0 C (fun i => measurable_key_cell G w _)
      (fun i hi => by
        have h3 := h1 xs[i] (List.getElem_mem hi)
        have h4 : xs.getD i 0 = xs[i] := by simp [List.getD_eq_getElem?_getD, hi]
        simp only [C, h4]; exact h3)] with u hu
    obtain ⟨t, ht⟩ := hu
    refine ⟨t + xs.length, ?_⟩
    rw [walk_word G s f w _ xs t fun i hi => ?_, h2]
    have h3 := ht i hi
    have h4 : xs.getD i 0 = xs[i] := by simp [List.getD_eq_getElem?_getD, hi]
    simp only [C, h4] at h3
    exact h3

/-! Ants cross every separating edge. -/

lemma crosses (G : Graph n k) (s f : Fin n) (w : Fin k → ℕ) (u : ℕ → I) (e : Fin k)
    (he : G.Separates e s f) (h : ∃ t, G.walk s f w u t = f) :
    ∃ t, G.pick f (G.walk s f w u t) w (u t) = some e := by
  by_contra hcon
  push Not at hcon
  have : ∀ t, Relation.ReflTransGen (G.adjacentAvoiding e) s (G.walk s f w u t) := by
    intro t
    induction t with
    | zero => exact Relation.ReflTransGen.refl
    | succ t ih =>
      rw [walk_succ]
      unfold step
      rcases hp : G.pick f (G.walk s f w u t) w (u t) with _ | e'
      · exact ih
      · refine ih.tail ⟨e', fun h => hcon t (by rw [hp, h]), ?_⟩
        have hinc := (pick_incident G f _ w _ e' hp).2
        by_cases hl : G.left e' = G.walk s f w u t
        · left; exact ⟨hl, by simp [Graph.opposite, hl]⟩
        · right
          refine ⟨hinc.resolve_left hl, by simp [Graph.opposite, hl]⟩
  obtain ⟨t, ht⟩ := h
  apply he
  have := this t
  rwa [ht] at this

lemma reinforced_pos (G : Graph n k) (s f : Fin n) (u : ℕ × ℕ → I) (a : ℕ) (e : Fin k) :
    1 ≤ G.reinforced s f u a e := by
  induction a with
  | zero => exact le_rfl
  | succ a ih => exact ih.trans (Nat.le_add_right _ _)

lemma cut_edges (G : Graph n k) (s f : Fin n)
    (hc : ∀ v v', Relation.ReflTransGen G.adjacent v v') :
    ∀ᵐ u ∂samples, ∀ e, G.Separates e s f →
      Tendsto (fun a : ℕ => (G.reinforced s f u a e : ℝ) / a) atTop (𝓝 1) := by
  have h : ∀ᵐ u ∂samples, ∀ (a : ℕ) (w : Fin k → ℕ), (∀ e, 1 ≤ w e) →
      ∃ t, G.walk s f w (fun t => u (a, t)) t = f := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro w
    by_cases hw : ∀ e, 1 ≤ w e
    · filter_upwards [hits G s f w hw hc a] with u hu _ using hu
    · exact Eventually.of_forall fun u h => absurd h hw
  filter_upwards [h] with u hu e he
  have hval : ∀ a, G.reinforced s f u a e = a + 1 := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih =>
      have h1 := crosses G s f (G.reinforced s f u a) (fun t => u (a, t)) e he
        (hu a _ (reinforced_pos G s f u a))
      have h2 : G.reinforced s f u (a + 1) e = G.reinforced s f u a e + 1 := by
        simp only [Graph.reinforced]
        rw [if_pos h1]
      rw [h2, ih]
  simp only [hval]
  have h1 : Tendsto (fun a : ℕ => 1 + 1 / (a : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with a ha
  have : (a : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma all_cut (G : Graph n k) (s f : Fin n)
    (hc : ∀ v v', Relation.ReflTransGen G.adjacent v v') (h : ∀ e, G.Separates e s f) :
    G.ConjectureHolds s f samples := by
  refine ⟨fun _ => 1, ?_, fun _ _ => one_pos⟩
  filter_upwards [cut_edges G s f hc] with u hu e using hu e (h e)

lemma path_sep (L : ℕ) (e : Fin L) : (pathGraph L).Separates e 0 (Fin.last L) := by
  intro h
  have : ∀ v, Relation.ReflTransGen ((pathGraph L).adjacentAvoiding e) 0 v → v.val ≤ e.val := by
    intro v hv
    induction hv with
    | refl => exact Nat.zero_le _
    | tail _ h ih =>
      obtain ⟨e', hne, h⟩ := h
      have hne' : e'.val ≠ e.val := fun h => hne (Fin.ext h)
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 : e'.val ≤ e.val := ih
        change e'.val + 1 ≤ e.val; omega
      · have h1 : e'.val + 1 ≤ e.val := ih
        change e'.val ≤ e.val; omega
  have h1 := this _ h
  have h2 := e.2
  simp at h1
  omega

lemma path_conn (L : ℕ) (v v' : Fin (L + 1)) :
    Relation.ReflTransGen (pathGraph L).adjacent v v' := by
  have h0 : ∀ (m : ℕ) (hm : m < L + 1),
      Relation.ReflTransGen (pathGraph L).adjacent 0 ⟨m, hm⟩ ∧
      Relation.ReflTransGen (pathGraph L).adjacent ⟨m, hm⟩ 0 := by
    intro m
    induction m with
    | zero => intro hm; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact ⟨h1.tail ⟨⟨m, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩,
        h2.head ⟨⟨m, by omega⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
  exact (h0 v.1 v.2).2.trans (h0 v'.1 v'.2).1

end Ants

open Ants in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_10559_c2.main :=
  ⟨fun _ _ G s f _ hc => cut_edges G s f hc, fun _ _ G s f _ hc h => all_cut G s f hc h,
    fun L _ => ⟨path_sep L, all_cut _ _ _ (path_conn L) (path_sep L)⟩⟩
