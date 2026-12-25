import OMAStatements.S_mo_208638
import Mathlib

namespace OMA_H_S
open OMA.S_mo_208638 MeasureTheory

def F (n : ℕ) (x : Cantor) : Cantor := fun i => (if i = n then not else id) (x i)

lemma F_cont (n : ℕ) : Continuous (F n) :=
  continuous_pi fun i => (continuous_of_discreteTopology (f := (if i = n then not else id))).comp (continuous_apply i)

lemma F_F (n : ℕ) (x : Cantor) : F n (F n x) = x := by
  funext i
  by_cases h : i = n <;> simp [F, h]

def Fh (n : ℕ) : Cantor ≃ₜ Cantor where
  toFun := F n
  invFun := F n
  left_inv := F_F n
  right_inv := F_F n
  continuous_toFun := F_cont n
  continuous_invFun := F_cont n

lemma F_map (n : ℕ) : coin.map (F n) = coin := by
  unfold coin F
  rw [Measure.infinitePi_map_pi]
  · congr 1
    funext i
    by_cases h : i = n
    · simp only [h, if_true]
      apply Measure.ext_of_singleton
      intro b
      rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
      have : not ⁻¹' {b} = {!b} := by
        ext a
        cases a <;> cases b <;> simp
      rw [this, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simp
    · simp [h]
  · intro i
    exact measurable_of_finite _

lemma small (S : Set Cantor) (hS : MeasurableSet S) (c : ℕ → ℕ) (hc : Function.Injective c)
    (h1 : ∀ n, ∀ x ∈ S, F (c n) x ∉ S)
    (h2 : ∀ n m, n ≠ m → ∀ x ∈ S, F (c m) (F (c n) x) ∉ S) :
    IsMeagre S ∧ coin S = 0 := by
  constructor
  · obtain ⟨U, hU, hSU⟩ := (hS.baireMeasurableSet).residualEq_isOpen
    have hd : IsMeagre (U \ S) := by
      have : ∀ᶠ x in residual Cantor, x ∉ U \ S := by
        filter_upwards [Filter.eventuallyEq_set.mp hSU] with x hx
        exact fun h => h.2 (hx.mpr h.1)
      exact this
    rcases U.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · have : ∀ᶠ x in residual Cantor, x ∉ S := by
        filter_upwards [Filter.eventuallyEq_set.mp hSU] with x hx
        rw [hx, he]
        simp
      exact this
    · exfalso
      obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU x hx
      obtain ⟨n, hn⟩ : ∃ n, c n ∉ I := by
        by_contra hcon
        push Not at hcon
        exact (Set.infinite_range_of_injective hc)
          (I.finite_toSet.subset (by rintro _ ⟨n, rfl⟩; exact hcon n))
      set V := (I : Set ℕ).pi u with hV
      have hVo : IsOpen V := isOpen_set_pi I.finite_toSet (fun a ha => (hu a ha).1)
      have hVne : V.Nonempty := ⟨x, fun a ha => (hu a ha).2⟩
      have hVd : IsMeagre (V \ S) := hd.mono (Set.diff_subset_diff_left hsub)
      have hVd' : IsMeagre (F (c n) ⁻¹' (V \ S)) :=
        hVd.preimage_of_isOpenMap (F_cont _) (Fh (c n)).isOpenMap
      have : V ⊆ (V \ S) ∪ F (c n) ⁻¹' (V \ S) := by
        intro y hy
        by_cases hyS : y ∈ S
        · refine Or.inr ⟨?_, h1 n y hyS⟩
          intro a ha
          have : a ≠ c n := fun h => hn (h ▸ ha)
          have e : F (c n) y a = y a := by simp [F, this]
          rw [e]
          exact hy a ha
        · exact Or.inl ⟨hy, hyS⟩
      have hm : IsMeagre V := by
        have h3 : IsMeagre ((V \ S) ∪ F (c n) ⁻¹' (V \ S)) := by
          have := Filter.inter_mem hVd hVd'
          rw [← Set.compl_union] at this
          exact this
        exact h3.mono this
      exact not_isMeagre_of_isOpen hVo hVne hm
  · have hdis : Pairwise (Function.onFun Disjoint (fun n => F (c n) ⁻¹' S)) := by
      intro n m hnm
      refine Set.disjoint_left.mpr fun x hn hm => ?_
      have := h2 n m hnm (F (c n) x) hn
      rw [F_F] at this
      exact this hm
    have hm : ∀ n, coin (F (c n) ⁻¹' S) = coin S := by
      intro n
      rw [← Measure.map_apply (F_cont _).measurable hS, F_map]
    have hsum := measure_iUnion (μ := coin) hdis (fun n => (F_cont (c n)).measurable hS)
    simp only [hm] at hsum
    by_contra h0
    rw [ENNReal.tsum_const_eq_top_of_ne_zero h0] at hsum
    have : IsProbabilityMeasure coin := by unfold coin; infer_instance
    exact measure_ne_top coin _ hsum

lemma inter (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (J : Set (Set X)) (hJ : IsSigmaIdeal J) (B : Set X) (g : X → Cantor)
    (hg : AddsCohen J B g ∨ AddsRandom J B g) : Intermediate J B (even ∘ g) := by
  have gm : Measurable g := hg.elim (·.1) (·.1)
  have em : Measurable even := measurable_pi_lambda _ fun n => measurable_pi_apply _
  have key : ∀ C ⊆ B, Cond J C → ∀ S : Set Cantor, IsMeagre S → coin S = 0 → g '' C ⊆ S → False := by
    intro C hCB hC S h1 h2 h3
    apply hC.2
    have : B ∩ g ⁻¹' S ∈ J := hg.elim (fun h => h.2 S h1) (fun h => h.2 S h2)
    have sub : C ⊆ B ∩ g ⁻¹' S := by
      intro x hx
      exact Set.mem_inter (hCB hx) (h3 (Set.mem_image_of_mem g hx))
    exact hJ.mono _ _ sub this
  refine ⟨em.comp gm, fun C hCB hC => ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz⟩
    have hs := small (even ⁻¹' {z}) (em (measurableSet_singleton z)) (fun n => 2 * n)
      (fun a b h => by simpa using h)
      (by
        intro n x hx h
        have a := congrFun (show even x = z from hx) n
        have b := congrFun (show even (F (2*n) x) = z from h) n
        simp [even, F] at a b
        rw [a] at b
        simp at b)
      (by
        intro n m hnm x hx h
        have a := congrFun (show even x = z from hx) n
        have b := congrFun (show even (F (2*m) (F (2*n) x)) = z from h) n
        have e : 2 * n ≠ 2 * m := by omega
        simp [even, F, e] at a b
        rw [a] at b
        simp at b)
    exact key C hCB hC _ hs.1 hs.2 (by rintro _ ⟨x, hx, rfl⟩; exact hz x hx)
  · intro hinj
    have gi : Set.InjOn g C := fun a ha b hb h => hinj ha hb (by simp [h])
    have Sm : MeasurableSet (g '' C) := MeasurableSet.image_of_measurable_injOn hC.1 gm gi
    have ei : Set.InjOn even (g '' C) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
      rw [hinj ha hb h]
    have ev : ∀ n x, even (F (2*n+1) x) = even x := by
      intro n x
      funext k
      have : 2 * k ≠ 2 * n + 1 := by omega
      simp [even, F, this]
    have hs := small (g '' C) Sm (fun n => 2 * n + 1) (fun a b h => by simpa using h)
      (by
        intro n x hx h
        have := congrFun (ei h hx (ev n x)) (2*n+1)
        simp [F] at this)
      (by
        intro n m hnm x hx h
        have := congrFun (ei h hx (by rw [ev, ev])) (2*n+1)
        have e : 2 * n + 1 ≠ 2 * m + 1 := by omega
        simp [F, hnm] at this)
    exact key C hCB hC _ hs.1 hs.2 subset_rfl

lemma polC : PolishSpace Cantor := by
  have : PolishSpace Bool :=
    Topology.IsClosedEmbedding.polishSpace (f := fun b : Bool => cond b (1:ℝ) 0)
      ((continuous_of_discreteTopology).isClosedEmbedding (by
        intro a b h
        cases a <;> cases b <;> simp at h <;> rfl))
  infer_instance

lemma notmin (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (J : Set (Set X)) (hJ : IsSigmaIdeal J) (B : Set X) (g : X → Cantor)
    (hg : AddsCohen J B g ∨ AddsRandom J B g) (hB : Cond J B) : ¬ AddsMinimal J := by
  intro h
  have hi := inter X J hJ B g hg
  obtain ⟨C, hCB, hC, h'⟩ := h B hB _ hi.1
  exact h'.elim (hi.2 C hCB hC).1 (hi.2 C hCB hC).2

end OMA_H_S

open OMA.S_mo_208638 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_208638.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ _ _ _ J hJ B g hg
    exact ⟨OMA_H_S.inter X J hJ B g hg, OMA_H_S.notmin X J hJ B g hg⟩
  · intro H X _ _ _ _ J hJ
    obtain ⟨B, g, hB, hg⟩ := H X J hJ
    exact OMA_H_S.notmin X J hJ.ideal B g hg hB
  · have := OMA_H_S.polC
    refine OMA_H_S.notmin Cantor _ ⟨IsMeagre.empty, fun s t h ht => by
        have h' : IsMeagre t := ht
        exact h'.mono h,
      fun s hs => isMeagre_iUnion hs⟩ Set.univ id (Or.inl ⟨measurable_id, fun N hN => ?_⟩)
      ⟨MeasurableSet.univ, not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty⟩
    simpa using hN
  · have : IsProbabilityMeasure coin := by unfold coin; infer_instance
    have := OMA_H_S.polC
    refine OMA_H_S.notmin Cantor _ ⟨measure_empty, fun s t h ht => measure_mono_null h ht,
      fun s hs => measure_iUnion_null hs⟩ Set.univ id (Or.inr ⟨measurable_id, fun N hN => ?_⟩)
      ⟨MeasurableSet.univ, ?_⟩
    · simpa using hN
    · show coin Set.univ ≠ 0
      simp
