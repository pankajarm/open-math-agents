import OMAStatements.S_mo_311329
import Mathlib
namespace OMA_H_O
open MeasureTheory OMA.S_mo_311329

def T (B : Set (ℝ × ℝ → ℝ)) : ℕ → Set (ℝ → ℝ)
  | 0 => {id}
  | n+1 => T B n ∪ (fun p : (ℝ × ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) => fun x => p.1 (p.2.1 x, p.2.2 x)) '' (B ×ˢ (T B n ×ˢ T B n))

lemma T_count (B : Set (ℝ × ℝ → ℝ)) (hB : B.Countable) (n : ℕ) : (T B n).Countable := by
  induction n with
  | zero => exact Set.countable_singleton _
  | succ n ih => exact ih.union ((hB.prod (ih.prod ih)).image _)

lemma T_meas (B : Set (ℝ × ℝ → ℝ)) (hB : ∀ F ∈ B, Measurable F) (n : ℕ) : ∀ f ∈ T B n, Measurable f := by
  induction n with
  | zero => intro f hf; have : f = id := hf; subst this; exact measurable_id
  | succ n ih =>
    rintro f (hf | ⟨⟨F, g, h⟩, ⟨hF, hg, hh⟩, rfl⟩)
    · exact ih f hf
    · exact (hB F hF).comp ((ih g hg).prodMk (ih h hh))

lemma T_mono (B : Set (ℝ × ℝ → ℝ)) : Monotone (T B) :=
  monotone_nat_of_le_succ (fun _ => Set.subset_union_left)

lemma gen_sub (B : Set (ℝ × ℝ → ℝ)) (x y : ℝ) (hy : y ∈ Gen B x) : ∃ f ∈ ⋃ n, T B n, y = f x := by
  refine hy {y | ∃ f ∈ ⋃ n, T B n, y = f x} ⟨⟨x, id, Set.mem_iUnion.2 ⟨0, rfl⟩, rfl⟩, ?_⟩
    ⟨id, Set.mem_iUnion.2 ⟨0, rfl⟩, rfl⟩
  rintro F hF _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hf
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hg
  refine ⟨fun x => F (f x, g x), Set.mem_iUnion.2 ⟨max m n + 1, Or.inr ⟨(F, f, g), ⟨hF, ?_, ?_⟩, rfl⟩⟩, rfl⟩
  · exact T_mono B (le_max_left m n) hm
  · exact T_mono B (le_max_right m n) hn

lemma self_gen (B : Set (ℝ × ℝ → ℝ)) (x : ℝ) : x ∈ Gen B x := fun _ _ h => h

lemma gen_model (B : Set (ℝ × ℝ → ℝ)) (x : ℝ) : IsSubmodel B (Gen B x) :=
  ⟨⟨x, self_gen B x⟩, fun F hF _ hu _ hv I hI hx => hI.2 F hF _ (hu I hI hx) _ (hv I hI hx)⟩

lemma null (G : ℝ → ℝ) (hG : Measurable G) (q : ℝ) : ∀ᵐ c : ℝ × ℝ, c.2 ≠ G (c.1 + q * c.2) := by
  have h1 : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.2 + q * p.1)) (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.skew_product (g := fun b a => a + q * b) (MeasurePreserving.id volume)
      (by unfold Function.uncurry; fun_prop)
      (Filter.Eventually.of_forall fun b => (measurePreserving_add_right volume (q * b)).map_eq)
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).comp
    (h1.comp (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))))
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 = G p.1} :=
    measurableSet_eq_fun measurable_snd (hG.comp measurable_fst)
  have h3 : (volume.prod volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.2 = G p.1} = 0 := by
    rw [Measure.measure_prod_null hm]
    refine Filter.Eventually.of_forall fun t => ?_
    have : Prod.mk t ⁻¹' {p : ℝ × ℝ | p.2 = G p.1} = {G t} := by ext; simp
    simp [this]
  have h4 := h2.measure_preimage hm.nullMeasurableSet
  rw [h3] at h4
  rw [ae_iff, Measure.volume_eq_prod]
  convert h4 using 2
  ext c
  simp

lemma ext_max (B : Set (ℝ × ℝ → ℝ)) (c : ℝ × ℝ) (I : Set ℝ) (hI : Omits B c I) :
    ∃ J, I ⊆ J ∧ Maximal (Omits B c) J := by
  refine zorn_subset_nonempty {J | Omits B c J} ?_ I hI
  intro C hC hch hne
  have key : ∀ x ∈ ⋃₀ C, ∀ y ∈ ⋃₀ C, ∃ K ∈ C, x ∈ K ∧ y ∈ K := by
    rintro x ⟨K, hK, hx⟩ y ⟨L, hL, hy⟩
    rcases hch.total hK hL with h | h
    · exact ⟨L, hL, h hx, hy⟩
    · exact ⟨K, hK, hx, h hy⟩
  refine ⟨⋃₀ C, ⟨⟨?_, ?_⟩, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
  · obtain ⟨K, hK⟩ := hne
    obtain ⟨x, hx⟩ := (hC hK).1.1
    exact ⟨x, K, hK, hx⟩
  · intro F hF x hx y hy
    obtain ⟨K, hK, h1, h2⟩ := key x hx y hy
    exact ⟨K, hK, (hC hK).1.2 F hF x h1 y h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨K, hK, h⟩ := key _ h1 _ h2
    exact (hC hK).2 h
end OMA_H_O

open MeasureTheory OMA.S_mo_311329 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_311329.main := by
  intro B hB hm hadd hmul hq
  refine ⟨ext_max B, ?_⟩
  have hc : (⋃ n, T B n).Countable := Set.countable_iUnion (T_count B hB)
  have hae : ∀ᵐ c : ℝ × ℝ, ∀ q : ℚ, ∀ G ∈ ⋃ n, T B n, c.2 ≠ G (c.1 + (q:ℝ) * c.2) := by
    rw [ae_all_iff]
    intro q
    rw [ae_ball_iff hc]
    intro G hG
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hG
    exact null G (T_meas B hm n G hn) q
  filter_upwards [hae] with c hcc
  have A : ∀ q : ℚ, Omits B c (Gen B (c.1 + (q:ℝ) * c.2)) := by
    intro q
    refine ⟨gen_model B _, fun h => ?_⟩
    obtain ⟨f, hf, he⟩ := gen_sub B _ _ h.2
    exact hcc q f hf he
  have D : ∀ q r : ℚ, q ≠ r → ∀ I, IsSubmodel B I → Gen B (c.1 + (q:ℝ) * c.2) ⊆ I →
      Gen B (c.1 + (r:ℝ) * c.2) ⊆ I → c.1 ∈ I ∧ c.2 ∈ I := by
    intro q r hqr I hI h1 h2
    have m1 := h1 (self_gen B _)
    have m2 := h2 (self_gen B _)
    have K : ∀ s : ℚ, (s:ℝ) ∈ I := fun s => hI.2 _ (hq s) _ m1 _ m1
    have ad : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I := hI.2 _ hadd
    have mu : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I := hI.2 _ hmul
    have hne : (q:ℝ) - r ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hqr)
    have b : c.2 ∈ I := by
      have := mu _ (K (q-r)⁻¹) _ (ad _ m1 _ (mu _ (K (-1)) _ m2))
      convert this using 1
      push_cast
      field_simp
      ring
    refine ⟨?_, b⟩
    have := ad _ m1 _ (mu _ (K (-q)) _ b)
    convert this using 1
    push_cast
    ring
  refine ⟨fun q => c.1 + (q:ℝ) * c.2, A, D, ?_, ?_⟩
  · choose J h1 h2 using fun q => ext_max B c _ (A q)
    refine ⟨J, ?_, fun q => ⟨h1 q, h2 q⟩⟩
    intro q r h
    by_contra hne
    exact (h2 q).prop.2 (D q r hne (J q) (h2 q).prop.1 (h1 q) (h ▸ h1 r))
  · rintro ⟨J, hJ, h⟩
    exact hJ.2 (D 0 1 (by norm_num) J hJ.1 (h _ (A 0)) (h _ (A 1)))
