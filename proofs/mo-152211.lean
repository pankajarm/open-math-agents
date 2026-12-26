import OMAStatements.S_mo_152211
import Mathlib

namespace OMA_H_S
open OMA.S_mo_152211 Set Filter Topology

noncomputable def H : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range

noncomputable def B : Set ℝ := range (fun c : ℝ ⧸ H => c.out)

lemma B_eq {x y : ℝ} (hx : x ∈ B) (hy : y ∈ B) (h : -x + y ∈ H) : x = y := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨d, rfl⟩ := hy
  have : (QuotientAddGroup.mk c.out : ℝ ⧸ H) = QuotientAddGroup.mk d.out :=
    QuotientAddGroup.eq.2 h
  simp only [QuotientAddGroup.out_eq'] at this
  rw [this]

lemma notBaire : ¬ BaireMeasurableSet B := by
  intro h
  obtain ⟨U, hU, he⟩ := h.residualEq_isOpen
  have tr : ∀ q : ℝ, Tendsto (fun x : ℝ => x - q) (residual ℝ) (residual ℝ) := fun q =>
    tendsto_residual_of_isOpenMap (by fun_prop) (Homeomorph.subRight q).isOpenMap
  have he' : ∀ᶠ x in residual ℝ, (x ∈ B ↔ x ∈ U) := he.mem_iff
  rcases U.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · have h1 : ∀ᶠ x in residual ℝ, ∀ q : ℚ, x - (q:ℝ) ∉ B := by
      rw [eventually_countable_forall]
      intro q
      apply (tr q).eventually (p := fun y => y ∉ B)
      filter_upwards [he'] with x hx
      rw [hx, h0]
      simp
    obtain ⟨x, hx⟩ := (dense_of_mem_residual h1).nonempty
    have hm : (QuotientAddGroup.mk x : ℝ ⧸ H).out ∈ B := ⟨_, rfl⟩
    have h2 : -(QuotientAddGroup.mk x : ℝ ⧸ H).out + x ∈ H :=
      QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
    obtain ⟨q, hq⟩ := h2
    have hq' : (q:ℝ) = -(QuotientAddGroup.mk x : ℝ ⧸ H).out + x := hq
    apply hx q
    have : x - (q:ℝ) = (QuotientAddGroup.mk x : ℝ ⧸ H).out := by rw [hq']; ring
    rw [this]; exact hm
  · obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU a ha
    obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn hr
    have hW : IsOpen (U ∩ (fun x : ℝ => x - (q:ℝ)) ⁻¹' U) := hU.inter (hU.preimage (by fun_prop))
    have hne : (U ∩ (fun x : ℝ => x - (q:ℝ)) ⁻¹' U).Nonempty := by
      refine ⟨a + q/2, hb ?_, hb ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    have h1 := he'.and ((tr q).eventually he')
    obtain ⟨x, hxW, hx1, hx2⟩ := (dense_of_mem_residual h1).inter_open_nonempty _ hW hne
    have m1 := hx1.2 hxW.1
    have m2 := hx2.2 hxW.2
    have := B_eq m2 m1 ⟨q, by change (q:ℝ) = _; ring⟩
    linarith

noncomputable def X : Set (ℝ × ℕ) := {p | p.2 = 0 ∨ (p.2 = 1 ∧ p.1 ∈ B) ∨ (p.2 = 2 ∧ p.1 ∉ B)}

lemma s0a (x : ℝ) (h : x ∈ B) : sheet X (x, 0) = 0 := by
  classical
  unfold sheet
  simp [X, h]

lemma s0b (x : ℝ) (h : x ∉ B) : sheet X (x, 0) = 1 := by
  classical
  unfold sheet
  simp [X, h]

lemma s1 (x : ℝ) : sheet X (x, 1) = 1 := by
  classical
  unfold sheet; simp

lemma s2 (x : ℝ) : sheet X (x, 2) = 0 := by
  classical
  unfold sheet; simp

noncomputable def f (p : Point X) : ℝ × ℕ := (p.val.1, sheet X p.val)

lemma f_inj : Function.Injective f := by
  rintro ⟨⟨x, m⟩, hp⟩ ⟨⟨y, n⟩, hq⟩ h
  simp only [f, Prod.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have : m = n := by
    rcases hp with hm | ⟨hm, hx⟩ | ⟨hm, hx⟩ <;> rcases hq with hn | ⟨hn, hy⟩ | ⟨hn, hy⟩ <;>
      simp only at hm hn <;> subst hm hn <;> first | rfl | (by_cases hb : x ∈ B <;> simp_all [s0a, s0b, s1, s2])
  subst this
  rfl

noncomputable def g (x : ℝ) : Point X := by
  classical
  exact if h : x ∈ B then ⟨(x, 0), Or.inl rfl⟩ else ⟨(x, 2), Or.inr (Or.inr ⟨rfl, h⟩)⟩

lemma fg (x : ℝ) : f (g x) = (x, 0) := by
  classical
  unfold g
  split_ifs with h
  · simp [f, s0a, h]
  · simp [f, s2]

lemma g_mem (x : ℝ) : (g x).val ∈ slice ↔ x ∈ B := by
  classical
  unfold g
  split_ifs with h <;> simp [slice, h]

lemma range_f : range f = univ ×ˢ Iio 2 := by
  ext ⟨x, n⟩
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨trivial, ?_⟩
    have : sheet X p.val = n := congrArg Prod.snd hp
    rw [mem_Iio, ← this]
    unfold sheet
    split_ifs <;> omega
  · rintro ⟨-, hn⟩
    have : n = 0 ∨ n = 1 := by simp at hn; omega
    rcases this with rfl | rfl
    · exact ⟨g x, fg x⟩
    · by_cases h : x ∈ B
      · exact ⟨⟨(x, 1), Or.inr (Or.inl ⟨rfl, h⟩)⟩, by simp [f, s1]⟩
      · exact ⟨⟨(x, 0), Or.inl rfl⟩, by simp [f, s0b, h]⟩

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_152211.main := by
  open OMA_H_S OMA.S_mo_152211 Set in
  refine ⟨X, fun p hp => Or.inl hp, MetricSpace.induced f f_inj inferInstance, ?_⟩
  letI m : MetricSpace (Point X) := MetricSpace.induced f f_inj inferInstance
  have iso : Isometry f := Isometry.of_dist_eq fun _ _ => rfl
  refine ⟨fun p q => rfl, ?_, ?_, ?_⟩
  · rw [completeSpace_iff_isComplete_range iso.isUniformInducing, range_f]
    exact (isClosed_univ.prod (isClosed_discrete _)).isComplete
  · have := iso.isEmbedding.secondCountableTopology
    infer_instance
  · intro h
    have cg : Continuous g := by
      rw [iso.isEmbedding.continuous_iff]
      have : f ∘ g = fun x => (x, 0) := funext fg
      rw [this]; fun_prop
    have og : IsOpenMap g := by
      intro U hU
      have : g '' U = f ⁻¹' (U ×ˢ {0}) := by
        ext p
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [mem_preimage, fg]; exact ⟨hx, rfl⟩
        · intro hp
          refine ⟨(f p).1, hp.1, f_inj ?_⟩
          rw [fg]
          exact Prod.ext rfl (by simpa using hp.2.symm)
      rw [this]
      exact (hU.prod (isOpen_discrete _)).preimage iso.continuous
    have h2 := h.preimage cg og
    have : g ⁻¹' (Point.val ⁻¹' slice) = B := by
      ext x; exact g_mem x
    rw [this] at h2
    exact notBaire h2
