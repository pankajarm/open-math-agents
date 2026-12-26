import OMAStatements.S_mo_476449
import Mathlib

namespace OMA_H_O
open OMA.S_mo_476449 Set MeasureTheory

variable {A : Type}

lemma cut_bits (x : A → ℝ) (t : ℝ) : Bits (cut x t) := by
  intro i
  unfold cut
  split_ifs <;> simp

lemma cut_anti (x : A → ℝ) {s t : ℝ} (h : s ≤ t) : cut x t ≤ cut x s := by
  intro i
  unfold cut
  split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | exact absurd (h.trans h1) h2

lemma bits_finite [Fintype A] : {v : A → ℝ | Bits v}.Finite := by
  have h : ∀ _ : A, ({0, 1} : Set ℝ).Finite := fun _ => Set.toFinite _
  exact (Set.Finite.pi' h).subset (by intro v hv i; simpa using hv i)

lemma profile_bits {W : Type} (Y : A → Set W) (w : W) : Bits (profile Y w) := by
  classical
  intro i
  unfold profile
  by_cases h : w ∈ Y i <;> simp [h]

/-- level sets of a point -/
def Lev (x : A → ℝ) : Set (A → ℝ) := {v | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ v = cut x t}

lemma lev_finite [Fintype A] (x : A → ℝ) : (Lev x).Finite :=
  bits_finite.subset (by rintro v ⟨t, _, _, rfl⟩; exact cut_bits x t)

lemma lev_nonempty (x : A → ℝ) : (Lev x).Nonempty := ⟨_, 1, one_pos, le_rfl, rfl⟩

lemma lev_chain (x : A → ℝ) : IsChain (· ≤ ·) (Lev x) := by
  rintro _ ⟨s, _, _, rfl⟩ _ ⟨t, _, _, rfl⟩ _
  rcases le_total s t with h | h
  · exact Or.inr (cut_anti x h)
  · exact Or.inl (cut_anti x h)

lemma mem_hull_lev [Fintype A] (x : A → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    x ∈ convexHull ℝ (Lev x) := by
  have : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) := ⟨by simp⟩
  have hfun : ∀ i, (fun t => cut x t i) = (Iic (x i)).indicator (fun _ => (1:ℝ)) := by
    intro i; ext t
    simp [cut, Set.indicator_apply]
  have hint : ∀ i, Integrable (fun t => cut x t i) (volume.restrict (Ioc (0:ℝ) 1)) := by
    intro i
    rw [hfun]
    exact (integrable_const _).indicator measurableSet_Iic
  have key := (convex_convexHull ℝ (Lev x)).integral_mem
    (μ := volume.restrict (Ioc (0:ℝ) 1)) (f := fun t => cut x t)
    ((lev_finite x).isClosed_convexHull ℝ)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall
      fun t ht => subset_convexHull ℝ _ ⟨t, ht.1, ht.2, rfl⟩))
    (Integrable.of_eval hint)
  convert key using 1
  ext i
  rw [eval_integral hint, hfun, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have : Iic (x i) ∩ Ioc 0 1 = Ioc 0 (x i) := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    have := (hx i).2
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨b, a⟩
    · rintro ⟨a, b⟩; exact ⟨b, a, b.trans this⟩
  rw [this]
  simp [(hx i).1]

lemma hull_le {V : Set (A → ℝ)} {x : A → ℝ} (hx : x ∈ convexHull ℝ V) (i j : A)
    (h : ∀ v ∈ V, v i ≤ v j) : x i ≤ x j := by
  have hc : Convex ℝ {v : A → ℝ | v i ≤ v j} := by
    intro a ha b hb p q hp hq _
    simp only [mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    nlinarith [mul_le_mul_of_nonneg_left ha hp, mul_le_mul_of_nonneg_left hb hq]
  exact convexHull_min h hc hx

lemma hull_le_c {V : Set (A → ℝ)} {x : A → ℝ} (hx : x ∈ convexHull ℝ V) (i : A) (c : ℝ)
    (h : ∀ v ∈ V, v i ≤ c) : x i ≤ c := by
  have hc : Convex ℝ {v : A → ℝ | v i ≤ c} := by
    intro a ha b hb p q hp hq hpq
    simp only [mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    have : c = p * c + q * c := by rw [← add_mul, hpq, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left ha hp, mul_le_mul_of_nonneg_left hb hq]
  exact convexHull_min h hc hx

lemma hull_ge_c {V : Set (A → ℝ)} {x : A → ℝ} (hx : x ∈ convexHull ℝ V) (i : A) (c : ℝ)
    (h : ∀ v ∈ V, c ≤ v i) : c ≤ x i := by
  have hc : Convex ℝ {v : A → ℝ | c ≤ v i} := by
    intro a ha b hb p q hp hq hpq
    simp only [mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    have : c = p * c + q * c := by rw [← add_mul, hpq, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left ha hp, mul_le_mul_of_nonneg_left hb hq]
  exact convexHull_min h hc hx

lemma hull_box {V : Set (A → ℝ)} (hV : ∀ v ∈ V, Bits v) {x : A → ℝ}
    (hx : x ∈ convexHull ℝ V) (i : A) : 0 ≤ x i ∧ x i ≤ 1 :=
  ⟨hull_ge_c hx i 0 fun v hv => by rcases hV v hv i with h | h <;> simp [h],
   hull_le_c hx i 1 fun v hv => by rcases hV v hv i with h | h <;> simp [h]⟩

/-- The level sets of a point in the hull of a chain belong to the chain. -/
lemma lev_sub (s : Finset (A → ℝ)) (hb : ∀ v ∈ s, Bits v)
    (hc : IsChain (· ≤ ·) (↑s : Set (A → ℝ))) {x : A → ℝ}
    (hx : x ∈ convexHull ℝ (↑s : Set (A → ℝ))) : Lev x ⊆ ↑s := by
  classical
  rintro _ ⟨t, ht0, ht1, rfl⟩
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
  have htot : ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a := fun a ha b hb => hc.total ha hb
  have hxi : ∀ i, x i = ∑ v ∈ s with v i = 1, w v := by
    intro i
    rw [← hwx, Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv => ?_
    rcases hb v hv i with h | h <;> simp [h]
  let S : Finset (A → ℝ) := s.filter fun v => t ≤ ∑ u ∈ s with v ≤ u, w u
  have hsne : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h] at hw1
    · exact h
  have hSne : S.Nonempty := by
    obtain ⟨m, hm⟩ := s.exists_minimal hsne
    refine ⟨m, Finset.mem_filter.2 ⟨hm.1, ?_⟩⟩
    rw [Finset.filter_true_of_mem, hw1]
    · exact ht1
    · intro u hu
      rcases htot m hm.1 u hu with h | h
      · exact h
      · exact hm.2 hu h
  obtain ⟨m, hm⟩ := S.exists_maximal hSne
  have hms := (Finset.mem_filter.1 hm.1).1
  have hmt := (Finset.mem_filter.1 hm.1).2
  have : cut x t = m := by
    ext i
    unfold cut
    rcases hb m hms i with h | h
    · rw [h, if_neg]
      intro hle
      rw [hxi] at hle
      have hne : (s.filter fun v => v i = 1).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        rw [h0, Finset.sum_empty] at hle
        linarith
      obtain ⟨u, hu⟩ := Finset.exists_minimal hne
      have hu1 := Finset.mem_filter.1 hu.1
      have hmu : m ≤ u := by
        rcases htot m hms u hu1.1 with h' | h'
        · exact h'
        · have := h' i
          rw [h, hu1.2] at this
          linarith
      have huS : u ∈ S := by
        refine Finset.mem_filter.2 ⟨hu1.1, hle.trans ?_⟩
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v hv _ => hw0 v (Finset.mem_filter.1 hv).1)
        intro v hv
        have hv1 := Finset.mem_filter.1 hv
        refine Finset.mem_filter.2 ⟨hv1.1, ?_⟩
        rcases htot u hu1.1 v hv1.1 with h' | h'
        · exact h'
        · exact hu.2 hv h'
      have := hm.2 huS hmu i
      rw [h, hu1.2] at this
      linarith
    · rw [h, if_pos]
      rw [hxi]
      refine hmt.trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v hv _ => hw0 v (Finset.mem_filter.1 hv).1)
      intro v hv
      have hv1 := Finset.mem_filter.1 hv
      refine Finset.mem_filter.2 ⟨hv1.1, ?_⟩
      have h2 := hv1.2 i
      rw [h] at h2
      rcases hb v hv1.1 i with h3 | h3
      · rw [h3] at h2; linarith
      · exact h3
  rw [this]
  exact hms

lemma chain_indep (s : Finset (A → ℝ)) (hb : ∀ v ∈ s, Bits v)
    (hc : IsChain (· ≤ ·) (↑s : Set (A → ℝ))) :
    AffineIndependent ℝ ((↑) : s → A → ℝ) := by
  classical
  by_contra h
  obtain ⟨I, x, h1, h2⟩ := Convex.radon_partition h
  have key : ∀ J : Set s, x ∈ convexHull ℝ (((↑) : s → A → ℝ) '' J) →
      Lev x ⊆ ((↑) : s → A → ℝ) '' J := by
    intro J hJ
    have hf : (((↑) : s → A → ℝ) '' J).Finite := (Set.toFinite J).image _
    have hsub : ((↑) : s → A → ℝ) '' J ⊆ ↑s := by rintro _ ⟨v, _, rfl⟩; exact v.2
    have := lev_sub (x := x) hf.toFinset (fun v hv => hb v (hsub (hf.mem_toFinset.1 hv)))
      (by rw [hf.coe_toFinset]; exact hc.mono hsub) (by rw [hf.coe_toFinset]; exact hJ)
    rwa [hf.coe_toFinset] at this
  obtain ⟨v, hv⟩ := lev_nonempty x
  obtain ⟨a, ha, hav⟩ := key I h1 hv
  obtain ⟨b, hb', hbv⟩ := key Iᶜ h2 hv
  have : a = b := Subtype.ext (hav.trans hbv.symm)
  exact hb' (this ▸ ha)

/-- The complex of chains. -/
def cx [Fintype A] (V : Set (A → ℝ)) (hV : ∀ v ∈ V, Bits v) :
    Geometry.SimplicialComplex ℝ (A → ℝ) where
  faces := {s | Face V s}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht => ⟨ht, ?_, ?_⟩⟩
    · exact (Finset.coe_subset.2 hts).trans hs.2.1
    · exact hs.2.2.mono (Finset.coe_subset.2 hts)
  indep := fun {s} hs => chain_indep s (fun v hv => hV v (hs.2.1 hv)) hs.2.2
  inter_subset_convexHull := by
    rintro s t hs ht x ⟨h1, h2⟩
    have h3 := lev_sub s (fun v hv => hV v (hs.2.1 hv)) hs.2.2 h1
    have h4 := lev_sub t (fun v hv => hV v (ht.2.1 hv)) ht.2.2 h2
    exact convexHull_mono (subset_inter h3 h4)
      (mem_hull_lev x (hull_box (fun v hv => hV v (hs.2.1 hv)) h1))

lemma cx_space [Fintype A] (V : Set (A → ℝ)) (hV : ∀ v ∈ V, Bits v) (x : A → ℝ) :
    x ∈ (cx V hV).space ↔ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → cut x t ∈ V := by
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    have hs' : Face V s := hs
    have hb : ∀ v ∈ s, Bits v := fun v hv => hV v (hs'.2.1 hv)
    exact ⟨hull_box hb hx, fun t h0 h1 => hs'.2.1 (lev_sub s hb hs'.2.2 hx ⟨t, h0, h1, rfl⟩)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(lev_finite x).toFinset, ⟨?_, ?_, ?_⟩, ?_⟩
    · simpa using lev_nonempty x
    · rw [Set.Finite.coe_toFinset]
      rintro _ ⟨t, h3, h4, rfl⟩
      exact h2 t h3 h4
    · rw [Set.Finite.coe_toFinset]; exact lev_chain x
    · rw [Set.Finite.coe_toFinset]; exact mem_hull_lev x h1

lemma meet_lem {V : Set (A → ℝ)} (hV : ∀ v ∈ V, Bits v) (hc : ClosedProfiles V)
    (Q : (A → ℝ) → Prop) (h0 : ∃ a ∈ V, Q a) (hQ : ∀ a b, Q a → Q b → Q (a ⊓ b))
    (F : Finset A) (h : ∀ j ∈ F, ∃ a ∈ V, Q a ∧ a j = 0) :
    ∃ a ∈ V, Q a ∧ ∀ j ∈ F, a j = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => obtain ⟨a, h1, h2⟩ := h0; exact ⟨a, h1, h2, by simp⟩
  | insert j F _ ih =>
    obtain ⟨a, ha, qa, ha0⟩ := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    obtain ⟨b, hb, qb, hb0⟩ := h j (Finset.mem_insert_self _ _)
    refine ⟨a ⊓ b, (hc a ha b hb).1, hQ a b qa qb, fun k hk => ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · rcases hV a ha k with h | h <;> simp [h, hb0]
    · rcases hV b hb k with h | h <;> simp [h, ha0 k hk]

lemma cut_mem [Fintype A] {V : Set (A → ℝ)} (hV : ∀ v ∈ V, Bits v) (hc : ClosedProfiles V)
    {x : A → ℝ} (hx : x ∈ convexHull ℝ V) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    cut x t ∈ V := by
  classical
  have hne : V.Nonempty := convexHull_nonempty_iff.1 ⟨x, hx⟩
  let Z : Finset A := Finset.univ.filter fun j => ¬ t ≤ x j
  have hZ : ∀ j, j ∈ Z ↔ ¬ t ≤ x j := by simp [Z]
  have h1 : ∀ i, t ≤ x i → ∃ a ∈ V, a i = 1 ∧ ∀ j ∈ Z, a j = 0 := by
    intro i hi
    refine meet_lem hV hc (fun a => a i = 1) ?_ (fun a b ha hb => by simp [ha, hb]) Z ?_
    · by_contra! h
      have := hull_le_c hx i 0 fun v hv => ((hV v hv i).resolve_right (h v hv)).le
      linarith
    · intro j hj
      by_contra! h
      have := hull_le hx i j fun v hv => by
        rcases hV v hv i with h1 | h1
        · rcases hV v hv j with h2 | h2 <;> simp [h1, h2]
        · rw [h1, (hV v hv j).resolve_left (h v hv h1)]
      exact (hZ j).1 hj (hi.trans this)
  have h2 : ∃ a ∈ V, True ∧ ∀ j ∈ Z, a j = 0 := by
    refine meet_lem hV hc (fun _ => True) ?_ (fun _ _ _ _ => trivial) Z ?_
    · obtain ⟨a, ha⟩ := hne; exact ⟨a, ha, trivial⟩
    · intro j hj
      by_contra! h
      have := hull_ge_c hx j 1 fun v hv => ((hV v hv j).resolve_left (h v hv trivial)).ge
      exact (hZ j).1 hj (ht1.trans this)
  have h3 : ∀ F : Finset A, (∀ i ∈ F, t ≤ x i) →
      ∃ a ∈ V, (∀ i ∈ F, a i = 1) ∧ ∀ j ∈ Z, a j = 0 := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; obtain ⟨a, ha, _, h⟩ := h2; exact ⟨a, ha, by simp, h⟩
    | insert i F _ ih =>
      intro hF
      obtain ⟨a, ha, a1, a0⟩ := ih fun k hk => hF k (Finset.mem_insert_of_mem hk)
      obtain ⟨b, hb, b1, b0⟩ := h1 i (hF i (Finset.mem_insert_self _ _))
      refine ⟨a ⊔ b, (hc a ha b hb).2, fun k hk => ?_, fun j hj => by simp [a0 j hj, b0 j hj]⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rcases hV a ha k with h | h <;> simp [h, b1]
      · rcases hV b hb k with h | h <;> simp [h, a1 k hk]
  obtain ⟨a, ha, a1, a0⟩ := h3 (Finset.univ.filter fun i => t ≤ x i) (by simp)
  have : cut x t = a := by
    ext i
    unfold cut
    split_ifs with h
    · exact (a1 i (by simpa using h)).symm
    · exact (a0 i ((hZ i).2 h)).symm
  rw [this]; exact ha

lemma cx_sub [Fintype A] (V : Set (A → ℝ)) (hV : ∀ v ∈ V, Bits v) :
    (cx V hV).space ⊆ convexHull ℝ V := by
  intro x hx
  obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  exact convexHull_mono (show Face V s from hs).2.1 hx

lemma cx_full [Fintype A] (V : Set (A → ℝ)) (hV : ∀ v ∈ V, Bits v) :
    (cx V hV).space = convexHull ℝ V ↔ ClosedProfiles V := by
  constructor
  · intro h u hu v hv
    have hx : (1/2:ℝ) • u + (1/2:ℝ) • v ∈ (cx V hV).space := by
      rw [h]
      exact convex_convexHull ℝ V (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hv)
        (by norm_num) (by norm_num) (by norm_num)
    have h2 := ((cx_space V hV _).1 hx).2
    have e1 : cut ((1/2:ℝ) • u + (1/2:ℝ) • v) 1 = u ⊓ v := by
      ext i
      rcases hV u hu i with h | h <;> rcases hV v hv i with h' | h' <;>
        norm_num [cut, h, h']
    have e2 : cut ((1/2:ℝ) • u + (1/2:ℝ) • v) (1/2) = u ⊔ v := by
      ext i
      rcases hV u hu i with h | h <;> rcases hV v hv i with h' | h' <;>
        norm_num [cut, h, h']
    rw [← e1, ← e2]
    exact ⟨h2 1 (by norm_num) le_rfl, h2 (1/2) (by norm_num) (by norm_num)⟩
  · intro hc
    refine (cx_sub V hV).antisymm fun x hx => (cx_space V hV x).2 ⟨hull_box hV hx, ?_⟩
    exact fun t h0 h1 => cut_mem hV hc hx h0 h1

lemma cone [Fintype A] (V : Set (A → ℝ)) (hV : ∀ v ∈ V, Bits v) (hne : V.Nonempty)
    (hc : ClosedProfiles V) : ∃ z ∈ V, ∀ s ∈ (cx V hV).faces, ∃ t ∈ (cx V hV).faces,
            ∀ v, v ∈ t ↔ v = z ∨ v ∈ s := by
  classical
  have hf : V.Finite := bits_finite.subset hV
  have hn : hf.toFinset.Nonempty := by simpa using hne
  have hz : hf.toFinset.inf' hn id ∈ V :=
    Finset.inf'_mem V (fun a ha b hb => (hc a ha b hb).1) _ hn id (fun i hi => by simpa using hi)
  have hle : ∀ v ∈ V, hf.toFinset.inf' hn id ≤ v := fun v hv =>
    Finset.inf'_le id (by simpa using hv)
  refine ⟨_, hz, fun s hs => ?_⟩
  have hs' : Face V s := hs
  refine ⟨insert (hf.toFinset.inf' hn id) s, ⟨by simp, ?_, ?_⟩, by simp⟩
  · rw [Finset.coe_insert]; exact insert_subset hz hs'.2.1
  · rw [Finset.coe_insert]
    exact hs'.2.2.insert fun b hb _ => Or.inl (hle b (hs'.2.1 hb))

/-- Pullback of a complex along an injective affine map. -/
def pull (K : Geometry.SimplicialComplex ℝ (A → ℝ)) (e : (A → ℝ) →ᵃ[ℝ] (A → ℝ))
    (he : Function.Injective e) : Geometry.SimplicialComplex ℝ (A → ℝ) where
  faces := {s | s.map ⟨e, he⟩ ∈ K.faces}
  isRelLowerSet_faces := by
    intro s hs
    have h := K.isRelLowerSet_faces hs
    exact ⟨Finset.map_nonempty.1 h.1, fun t hts ht =>
      h.2 (Finset.map_subset_map.2 hts) (Finset.map_nonempty.2 ht)⟩
  indep := by
    intro s hs
    rw [← e.affineIndependent_iff he]
    exact (K.indep hs).comp_embedding
      ⟨fun v : s => (⟨e v, Finset.mem_map_of_mem ⟨e, he⟩ v.2⟩ : s.map ⟨e, he⟩),
        fun a b hab => Subtype.ext (he (congrArg Subtype.val hab))⟩
  inter_subset_convexHull := by
    rintro s t hs ht x ⟨h1, h2⟩
    have key := K.inter_subset_convexHull hs ht
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk] at key
    rw [← image_inter he, ← e.image_convexHull, ← e.image_convexHull, ← e.image_convexHull] at key
    obtain ⟨y, hy, hyx⟩ := key ⟨mem_image_of_mem e h1, mem_image_of_mem e h2⟩
    exact he hyx ▸ hy

lemma pull_space (K : Geometry.SimplicialComplex ℝ (A → ℝ)) (e : (A → ℝ) →ᵃ[ℝ] (A → ℝ))
    (he : Function.Injective e) (hinv : ∀ x, e (e x) = x) (x : A → ℝ) :
    x ∈ (pull K e he).space ↔ e x ∈ K.space := by
  classical
  simp only [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    refine ⟨_, hs, ?_⟩
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk]
    rw [← e.image_convexHull]
    exact mem_image_of_mem e hx
  · rintro ⟨s, hs, hx⟩
    refine ⟨s.map ⟨e, he⟩, ?_, ?_⟩
    · change (s.map ⟨e, he⟩).map ⟨e, he⟩ ∈ K.faces
      have : (s.map ⟨e, he⟩).map ⟨e, he⟩ = s := by
        ext v; simp [hinv]
      rwa [this]
    · simp only [Finset.coe_map, Function.Embedding.coeFn_mk]
      rw [← e.image_convexHull]
      exact ⟨e x, hx, hinv x⟩

/-- Reflection in the coordinate `true`. -/
def refl : (Bool → ℝ) →ᵃ[ℝ] (Bool → ℝ) where
  toFun x i := cond i (1 - x i) (x i)
  linear :=
    { toFun := fun x i => cond i (-x i) (x i)
      map_add' := by intro x y; ext i; cases i <;> simp; ring
      map_smul' := by intro c x; ext i; cases i <;> simp }
  map_vadd' := by intro p v; ext i; cases i <;> simp; ring

lemma refl_apply (x : Bool → ℝ) (i : Bool) : refl x i = cond i (1 - x i) (x i) := rfl

lemma refl_refl (x : Bool → ℝ) : refl (refl x) = x := by
  ext i; cases i <;> simp [refl_apply]

lemma refl_inj : Function.Injective refl := fun a b h => by
  rw [← refl_refl a, h, refl_refl]

lemma refl_bits (x : Bool → ℝ) : Bits (refl x) ↔ Bits x := by
  have h : ∀ x, Bits x → Bits (refl x) := by
    intro x hx i
    rw [refl_apply]
    cases i
    · exact hx false
    · rcases hx true with h | h <;> simp [h]
  exact ⟨fun hx => refl_refl x ▸ h _ hx, h x⟩

lemma refl_square (x : Bool → ℝ) : refl x ∈ Square ↔ x ∈ Square := by
  simp only [Square, mem_setOf_eq, Bool.forall_bool, refl_apply, cond_true, cond_false]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

lemma toy_range : range (profile toy) = {v | Bits v} := by
  classical
  ext v
  constructor
  · rintro ⟨w, rfl⟩; exact profile_bits _ _
  · intro hv
    refine ⟨fun i => decide (v i = 1), ?_⟩
    ext i
    rcases hv i with h | h <;> simp [profile, toy, h]

lemma bits_closed : ClosedProfiles {v : A → ℝ | Bits v} := by
  intro u hu v hv
  constructor <;> intro i <;> rcases hu i with h | h <;> rcases hv i with h' | h' <;>
    simp [h, h']

lemma sing_face {V : Set (A → ℝ)} (v : A → ℝ) : Face V {v} ↔ v ∈ V := by
  simp [Face]

theorem final :
    (∀ (A W : Type) [Fintype A] (Y : A → Set W),
      (∀ i j : A, Y i ⊆ Y j ↔
        ∀ x ∈ convexHull ℝ (Set.range (profile Y)), x i ≤ x j) ∧
      ∃ K : Geometry.SimplicialComplex ℝ (A → ℝ),
        (∀ s, s ∈ K.faces ↔ Face (Set.range (profile Y)) s) ∧
        (∀ x, x ∈ K.space ↔ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
          ∀ t : ℝ, 0 < t → t ≤ 1 → cut x t ∈ Set.range (profile Y)) ∧
        (K.space = convexHull ℝ (Set.range (profile Y)) ↔
          ClosedProfiles (Set.range (profile Y))) ∧
        ((Set.range (profile Y)).Nonempty → ClosedProfiles (Set.range (profile Y)) →
          ∃ z ∈ Set.range (profile Y), ∀ s ∈ K.faces, ∃ t ∈ K.faces,
            ∀ v, v ∈ t ↔ v = z ∨ v ∈ s)) ∧
    convexHull ℝ (Set.range (profile toy)) = Square ∧
    ∃ K L : Geometry.SimplicialComplex ℝ (Bool → ℝ),
      K ≠ L ∧ K.space = Square ∧ L.space = Square ∧
      (∀ v, ({v} : Finset (Bool → ℝ)) ∈ K.faces ↔ Bits v) ∧
      (∀ v, ({v} : Finset (Bool → ℝ)) ∈ L.faces ↔ Bits v) ∧
      (∀ s, s ∈ K.faces ↔ Face (Set.range (profile toy)) s) := by
  classical
  refine ⟨?_, ?_⟩
  · intro A W _ Y
    have hV : ∀ v ∈ range (profile Y), Bits v := by rintro _ ⟨w, rfl⟩; exact profile_bits Y w
    refine ⟨fun i j => ⟨fun h x hx => hull_le hx i j ?_, fun h w hw => ?_⟩,
      cx _ hV, fun s => Iff.rfl, cx_space _ hV, cx_full _ hV, cone _ hV⟩
    · rintro _ ⟨w, rfl⟩
      by_cases h1 : w ∈ Y i
      · simp [profile, h1, h h1]
      · by_cases h2 : w ∈ Y j <;> simp [profile, h1, h2]
    · have := h _ (subset_convexHull ℝ _ ⟨w, rfl⟩)
      by_contra h2
      simp [profile, hw, h2] at this
      linarith
  · rw [toy_range]
    have hV : ∀ v ∈ {v : Bool → ℝ | Bits v}, Bits v := fun v hv => hv
    have hsp : (cx _ hV).space = Square := by
      ext x
      rw [cx_space]
      exact ⟨fun h => h.1, fun h => ⟨h, fun t _ _ => cut_bits x t⟩⟩
    refine ⟨((cx_full _ hV).2 bits_closed).symm.trans hsp, cx _ hV,
      pull (cx _ hV) refl refl_inj, ?_, hsp, ?_, fun v => sing_face v, fun v => ?_,
      fun s => Iff.rfl⟩
    · intro h
      have h1 : ({0, 1} : Finset (Bool → ℝ)) ∈ (cx _ hV).faces := by
        refine ⟨by simp, ?_, ?_⟩
        · intro v hv
          simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff] at hv
          rcases hv with rfl | rfl <;> intro i <;> simp
        · rw [Finset.coe_insert, Finset.coe_singleton]
          exact IsChain.pair zero_le_one
      rw [h] at h1
      have h2 : Face _ (Finset.map ⟨refl, refl_inj⟩ ({0, 1} : Finset (Bool → ℝ))) := h1
      have h3 := h2.2.2.total (x := refl 0) (y := refl 1) (by simp) (by simp)
      rcases h3 with h3 | h3
      · have := h3 true
        simp [refl_apply] at this
        linarith
      · have := h3 false
        simp [refl_apply] at this
        linarith
    · ext x
      rw [pull_space _ _ _ refl_refl, hsp, refl_square]
    · change Face _ (Finset.map ⟨refl, refl_inj⟩ {v}) ↔ _
      rw [Finset.map_singleton, sing_face]
      exact refl_bits v

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_476449.main := OMA_H_O.final
