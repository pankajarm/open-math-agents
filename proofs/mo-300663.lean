import OMAStatements.S_mo_300663

namespace OMA.P_mo_300663

noncomputable section

open OMA.S_mo_300663 Set MeasureTheory

abbrev XSpace : Type := Unit ⊕ Set.Ioc (0 : ℝ) 1

def valOf : XSpace → ℝ
  | Sum.inl _ => 0
  | Sum.inr r => r.1

lemma valOf_nonneg (x : XSpace) : 0 ≤ valOf x := by
  cases x with
  | inl _ => exact le_rfl
  | inr r => exact le_of_lt r.2.1

lemma valOf_le_one (x : XSpace) : valOf x ≤ 1 := by
  cases x with
  | inl _ => exact zero_le_one
  | inr r => exact r.2.2

lemma continuous_valOf : Continuous valOf := by
  refine continuous_sum_dom.mpr ⟨continuous_const, continuous_subtype_val⟩

def intervalOf (c : LittleCube 1) : Set ℝ :=
  Set.Icc (c.1.offset 0) (c.1.offset 0 + c.1.length 0)

lemma intervalOf_subset_Icc (c : LittleCube 1) : intervalOf c ⊆ Set.Icc (0 : ℝ) 1 := by
  intro y hy
  exact ⟨le_trans (c.2 0).1 hy.1, le_trans hy.2 (c.2 0).2⟩

lemma intervalOf_eq_image (c : LittleCube 1) :
    intervalOf c = (fun u : UnitCube 1 => (u 0 : ℝ)) '' range c.point := by
  ext y
  constructor
  · rintro ⟨h1, h2⟩
    have hlen : 0 < c.1.length 0 := c.1.2 0
    let t : ℝ := (y - c.1.offset 0) / c.1.length 0
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h1) hlen.le
    have ht1 : t ≤ 1 := (div_le_one hlen).mpr (sub_le_iff_le_add'.mpr h2)
    let u : UnitCube 1 := fun _ => ⟨t, ht0, ht1⟩
    refine ⟨c.point u, ⟨u, rfl⟩, ?_⟩
    simp only [LittleCube.point, u, t]
    field_simp [hlen.ne']
    ring
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    simp only [LittleCube.point]
    refine ⟨le_add_of_nonneg_right (mul_nonneg (c.1.2 0).le (u 0).2.1), ?_⟩
    exact add_le_add_right (mul_le_of_le_one_right (c.1.2 0).le (u 0).2.2) _

lemma sum_length_le_one {ι : Type} [Fintype ι] (f : Operation 1 ι) :
    ∑ i : ι, (f.1 i).1.length 0 ≤ 1 := by
  have hdisj : Pairwise fun i j : ι => Disjoint (intervalOf (f.1 i)) (intervalOf (f.1 j)) := by
    intro i j hij
    rw [intervalOf_eq_image, intervalOf_eq_image]
    refine Set.disjoint_image_of_injective (fun u v huv => by
      funext k
      fin_cases k
      exact Subtype.ext huv) (f.2 hij)
  have hmeas : ∀ i ∈ (Finset.univ : Finset ι), MeasurableSet (intervalOf (f.1 i)) :=
    fun _ _ => measurableSet_Icc
  have hvol : ∑ i : ι, volume (intervalOf (f.1 i)) ≤ volume (Set.Icc (0 : ℝ) 1) := by
    rw [← measure_biUnion_finset (fun i _ j _ hij => hdisj hij) hmeas]
    exact measure_mono (Set.iUnion₂_subset fun i _ => intervalOf_subset_Icc (f.1 i))
  have hterm : ∀ i : ι, volume (intervalOf (f.1 i)) = ENNReal.ofReal ((f.1 i).1.length 0) := by
    intro i
    rw [intervalOf, Real.volume_Icc, add_sub_cancel_left]
  simp_rw [hterm] at hvol
  have hnn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ (f.1 i).1.length 0 :=
    fun i _ => ((f.1 i).1.2 0).le
  rw [Real.volume_Icc, sub_zero, ← ENNReal.ofReal_sum_of_nonneg hnn] at hvol
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hvol

def actFun {ι : Type} [Finite ι] (f : Operation 1 ι) (x : ι → XSpace) : XSpace :=
  letI := Fintype.ofFinite ι
  if h : ∃ i : ι, (x i).isRight then
    Sum.inr ⟨∑ i : ι, (f.1 i).1.length 0 * valOf (x i), by
      refine ⟨?_, ?_⟩
      · rcases h with ⟨i0, hi0⟩
        have hpos : 0 < (f.1 i0).1.length 0 * valOf (x i0) := by
          cases hx0 : x i0 with
          | inl _ => simp [hx0] at hi0
          | inr r => exact mul_pos ((f.1 i0).1.2 0) r.2.1
        exact Finset.sum_pos' (fun i _ => mul_nonneg ((f.1 i).1.2 0).le (valOf_nonneg (x i)))
          ⟨i0, Finset.mem_univ i0, hpos⟩
      · calc
          ∑ i : ι, (f.1 i).1.length 0 * valOf (x i)
              ≤ ∑ i : ι, (f.1 i).1.length 0 * 1 :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (valOf_le_one (x i)) ((f.1 i).1.2 0).le
          _ = ∑ i : ι, (f.1 i).1.length 0 := by simp
          _ ≤ 1 := sum_length_le_one f⟩
  else
    Sum.inl ()

lemma valOf_actFun {ι : Type} [Fintype ι] (f : Operation 1 ι) (x : ι → XSpace) :
    valOf (actFun f x) = ∑ i : ι, (f.1 i).1.length 0 * valOf (x i) := by
  unfold actFun
  split_ifs with h
  · simp only [valOf]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  · simp only [valOf]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : ¬ (x i).isRight := fun hi => h ⟨i, hi⟩
    cases hx : x i with
    | inl _ => simp
    | inr r => simp [hx] at hnot

lemma isRight_actFun {ι : Type} [Finite ι] (f : Operation 1 ι) (x : ι → XSpace) :
    (actFun f x).isRight ↔ ∃ i : ι, (x i).isRight := by
  unfold actFun
  split_ifs with h <;> simp [h]

lemma continuous_length_zero {ι : Type} (i : ι) :
    Continuous (fun f : Operation 1 ι => (f.1 i).1.length 0) :=
  (continuous_apply 0).comp (continuous_snd.comp
    ((continuous_subtype_val (p := fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) => ∀ k, 0 < p.2 k)).comp
      ((continuous_subtype_val (p := fun c : Cube 1 => ∀ k, 0 ≤ c.offset k ∧ c.offset k + c.length k ≤ 1)).comp
        ((continuous_apply i).comp
          (continuous_subtype_val (p := fun f : ι → LittleCube 1 =>
            Pairwise fun a b => Disjoint (range (f a).point) (range (f b).point)))))))

lemma continuous_actFun {ι : Type} [Finite ι] :
    Continuous (fun p : Operation 1 ι × (ι → XSpace) => actFun p.1 p.2) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [continuous_iff_continuousAt]
  rintro ⟨f, x⟩
  let S : Set (Operation 1 ι × (ι → XSpace)) :=
    {p | ∀ i : ι, (p.2 i).isRight = (x i).isRight}
  have hS_open : IsOpen S := by
    have : S = ⋂ i : ι, (fun p : Operation 1 ι × (ι → XSpace) => p.2 i) ⁻¹'
        {y : XSpace | y.isRight = (x i).isRight} := by
      ext p; simp [S]
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    refine IsOpen.preimage ((continuous_apply i).comp continuous_snd) ?_
    cases hx : x i with
    | inl _ =>
      have hset : {y : XSpace | y.isRight = (Sum.inl () : XSpace).isRight} =
          range (Sum.inl : Unit → XSpace) := by
        ext y; cases y <;> simp
      rw [hset]
      exact isOpen_range_inl
    | inr r =>
      have hset : {y : XSpace | y.isRight = (Sum.inr r : XSpace).isRight} =
          range (Sum.inr : Set.Ioc (0 : ℝ) 1 → XSpace) := by
        ext y; cases y <;> simp
      rw [hset]
      exact isOpen_range_inr
  have hmem : (f, x) ∈ S := fun _ => rfl
  by_cases hx : ∃ i : ι, (x i).isRight
  · have hcont : ContinuousOn (fun p : Operation 1 ι × (ι → XSpace) => actFun p.1 p.2) S := by
      have hsum : Continuous (fun p : Operation 1 ι × (ι → XSpace) =>
          ∑ i : ι, (p.1.1 i).1.length 0 * valOf (p.2 i)) := by
        refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ?_
        · exact (continuous_length_zero i).comp continuous_fst
        · exact continuous_valOf.comp ((continuous_apply i).comp continuous_snd)
      rw [continuousOn_iff_continuous_domRestrict]
      have hval : Continuous (fun q : S =>
          ∑ i : ι, (q.1.1.1 i).1.length 0 * valOf (q.1.2 i)) :=
        hsum.comp continuous_subtype_val
      have hmem_ioc : ∀ q : S,
          ∑ i : ι, (q.1.1.1 i).1.length 0 * valOf (q.1.2 i) ∈ Set.Ioc (0 : ℝ) 1 := by
        intro q
        rcases hx with ⟨i0, hi0⟩
        have hi0' : (q.1.2 i0).isRight := by rw [q.2 i0]; exact hi0
        refine ⟨?_, ?_⟩
        · have hpos : 0 < (q.1.1.1 i0).1.length 0 * valOf (q.1.2 i0) := by
            cases hx0 : q.1.2 i0 with
            | inl _ => simp [hx0] at hi0'
            | inr r => exact mul_pos ((q.1.1.1 i0).1.2 0) r.2.1
          exact Finset.sum_pos' (fun i _ => mul_nonneg ((q.1.1.1 i).1.2 0).le (valOf_nonneg _))
            ⟨i0, Finset.mem_univ i0, hpos⟩
        · calc
            ∑ i : ι, (q.1.1.1 i).1.length 0 * valOf (q.1.2 i)
                ≤ ∑ i : ι, (q.1.1.1 i).1.length 0 * 1 :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (valOf_le_one _) ((q.1.1.1 i).1.2 0).le
            _ = ∑ i : ι, (q.1.1.1 i).1.length 0 := by simp
            _ ≤ 1 := sum_length_le_one q.1.1
      have hcont_g : Continuous (fun q : S =>
          (Sum.inr ⟨∑ i : ι, (q.1.1.1 i).1.length 0 * valOf (q.1.2 i), hmem_ioc q⟩ : XSpace)) :=
        continuous_inr.comp (hval.subtype_mk hmem_ioc)
      refine hcont_g.congr fun q => ?_
      simp only [Set.domRestrict_apply]
      unfold actFun
      have hq : ∃ i : ι, (q.1.2 i).isRight := by
        rcases hx with ⟨i0, hi0⟩; exact ⟨i0, by rw [q.2 i0]; exact hi0⟩
      rw [dif_pos hq]
    exact hcont.continuousAt (hS_open.mem_nhds hmem)
  · have heq : ∀ p ∈ S, actFun p.1 p.2 = Sum.inl () := by
      intro p hp
      unfold actFun
      rw [dif_neg]
      rintro ⟨i, hi⟩
      exact hx ⟨i, by rw [← hp i]; exact hi⟩
    exact (continuousOn_const.congr heq).continuousAt (hS_open.mem_nhds hmem)

lemma eq_of_isRight_valOf {a b : XSpace} (h1 : a.isRight ↔ b.isRight) (h2 : valOf a = valOf b) :
    a = b := by
  cases a with
  | inl u =>
    cases b with
    | inl v => rfl
    | inr r => simp at h1
  | inr r =>
    cases b with
    | inl u => simp at h1
    | inr s =>
      congr 1
      exact Subtype.ext h2

def counterAlg : Algebra 1 XSpace where
  act := actFun
  continuous_act := continuous_actFun
  unit := fun x => by
    apply eq_of_isRight_valOf
    · rw [isRight_actFun]; simp
    · rw [valOf_actFun]
      simp [Operation.unary, LittleCube.ident, Cube.length]
  reindex := fun {ι κ} _ _ f e x => by
    let _ : Fintype ι := Fintype.ofFinite ι
    let _ : Fintype κ := Fintype.ofFinite κ
    apply eq_of_isRight_valOf
    · simp only [isRight_actFun, Function.comp_apply]
      exact ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩
    · rw [valOf_actFun, valOf_actFun]
      exact Fintype.sum_equiv e (fun j => (f.1 (e j)).1.length 0 * valOf (x (e j)))
        (fun i => (f.1 i).1.length 0 * valOf (x i)) (fun _ => rfl)
  comp := fun {ι κ} _ _ f g h x hh => by
    let _ : Fintype ι := Fintype.ofFinite ι
    let _ : ∀ i, Fintype (κ i) := fun i => Fintype.ofFinite (κ i)
    apply eq_of_isRight_valOf
    · simp only [isRight_actFun]
      exact ⟨fun ⟨⟨i, j⟩, hij⟩ => ⟨i, j, hij⟩, fun ⟨i, j, hij⟩ => ⟨⟨i, j⟩, hij⟩⟩
    · simp only [valOf_actFun]
      trans (∑ i : ι, ∑ j : κ i, (h.1 ⟨i, j⟩).1.length 0 * valOf (x ⟨i, j⟩))
      · exact Fintype.sum_sigma (f := fun p : Sigma κ => (h.1 p).1.length 0 * valOf (x p))
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hh ⟨i, j⟩]
        change ((f.1 i).1.length 0 * ((g i).1 j).1.length 0) * valOf (x ⟨i, j⟩) =
          (f.1 i).1.length 0 * (((g i).1 j).1.length 0 * valOf (x ⟨i, j⟩))
        ring

lemma compatible_eq_inl (g : Compatible counterAlg) (c : Cube 1) : g.1 c = Sum.inl () := by
  cases hgc : g.1 c with
  | inl _ => rfl
  | inr r =>
    exfalso
    have hr0 : 0 < r.1 := r.2.1
    have hr1 : r.1 ≤ 1 := r.2.2
    let d : LittleCube 1 :=
      ⟨⟨(fun _ => 0, fun _ => r.1 / 2), fun _ => half_pos hr0⟩, fun _ => by
        simp only [Cube.offset, Cube.length, zero_add]
        exact ⟨le_rfl, by linarith⟩⟩
    have hcompat := g.2 c d
    have hval := congrArg valOf hcompat
    rw [hgc] at hval
    change valOf (actFun (Operation.unary d) (fun _ => g.1 (c.comp d.1))) = r.1 at hval
    rw [valOf_actFun] at hval
    simp only [Fintype.sum_unique, Operation.unary] at hval
    have hle : d.1.length 0 * valOf (g.1 (c.comp d.1)) ≤ d.1.length 0 :=
      mul_le_of_le_one_right (d.1.2 0).le (valOf_le_one _)
    have hlen : d.1.length 0 = r.1 / 2 := rfl
    linarith

lemma subsingleton_compatible : Subsingleton (Compatible counterAlg) := by
  constructor
  intro g1 g2
  apply Subtype.ext
  ext c
  rw [compatible_eq_inl g1 c, compatible_eq_inl g2 c]

end
end OMA.P_mo_300663

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300663.main) := by
  intro hmain
  rcases hmain 1 OMA.P_mo_300663.XSpace OMA.P_mo_300663.counterAlg with ⟨e⟩
  let x0 : OMA.P_mo_300663.XSpace := Sum.inl ()
  let x1 : OMA.P_mo_300663.XSpace := Sum.inr ⟨1, zero_lt_one, le_rfl⟩
  have hsub := OMA.P_mo_300663.subsingleton_compatible
  have heq : e.toFun (e.invFun x0) = e.toFun (e.invFun x1) :=
    congrArg e.toFun (Subsingleton.elim _ _)
  rcases e.right_inv with ⟨H⟩
  have h0 : H (0, x0) = e.toFun (e.invFun x0) := H.map_zero_left x0
  have h1 : H (1, x0) = x0 := H.map_one_left x0
  have h0' : H (0, x1) = e.toFun (e.invFun x1) := H.map_zero_left x1
  have h1' : H (1, x1) = x1 := H.map_one_left x1
  have hcont_left : Continuous (fun y : OMA.P_mo_300663.XSpace => y.isLeft) :=
    continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩
  have hpath0 : (H (0, x0)).isLeft = (H (1, x0)).isLeft := by
    have hc : Continuous (fun t : unitInterval => (H (t, x0)).isLeft) :=
      hcont_left.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
    have hconn : IsPreconnected ((fun t : unitInterval => (H (t, x0)).isLeft) '' Set.univ) :=
      isPreconnected_univ.image _ hc.continuousOn
    exact hconn.subsingleton ⟨0, Set.mem_univ _, rfl⟩ ⟨1, Set.mem_univ _, rfl⟩
  have hpath1 : (H (0, x1)).isLeft = (H (1, x1)).isLeft := by
    have hc : Continuous (fun t : unitInterval => (H (t, x1)).isLeft) :=
      hcont_left.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
    have hconn : IsPreconnected ((fun t : unitInterval => (H (t, x1)).isLeft) '' Set.univ) :=
      isPreconnected_univ.image _ hc.continuousOn
    exact hconn.subsingleton ⟨0, Set.mem_univ _, rfl⟩ ⟨1, Set.mem_univ _, rfl⟩
  rw [h0, h1] at hpath0
  rw [h0', h1', ← heq] at hpath1
  have hcontra : x0.isLeft = x1.isLeft := hpath0.symm.trans hpath1
  simp [x0, x1] at hcontra
