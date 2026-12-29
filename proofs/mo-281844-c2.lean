import OMAStatements.S_mo_281844_c2

/-!
Credit: @pankajarm
The mathematics is due to Albrecht Dold, Partitions of unity in the theory of
fibrations, Annals of Mathematics 78 (1963), 223–255, Theorem 7.8 and
Corollary 7.10, and Tammo tom Dieck, Algebraic Topology (2008), Theorems
14.3.1 and 14.3.2. The present construction uses continuous time radii and
ordered locally finite chart transports to build the lift and its inverse.

The question is MathOverflow 281844. @AndrewG179 #175279 (2026-12-01) gave
the first edition and the collapse example. @nlhoahiep #239590 (2026-12-09)
shortened it and @adamwoodland-personal #333705 (2026-12-22) used a one-point
base. The missing invertible bundle lift was identified in @Tachy's issue
#197334 (2026-12-05), confirmed by @sassmama27 (2026-12-08) and @CydeWeys
(2026-12-12), with the maintainer review dated 2026-12-13.
Only this Lean proof is claimed.
-/

namespace DoldLift

open OMA.S_mo_281844_c2 Set Filter

variable {Z B E : Type*} [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace E]

structure Moves (p : C(E,B)) (a b : Z → B) (F G : Z → E → E) : Prop where
  forward : ∀ z e, p e = a z → p (F z e) = b z
  backward : ∀ z e, p e = b z → p (G z e) = a z
  left : ∀ z e, p e = a z → G z (F z e) = e
  right : ∀ z e, p e = b z → F z (G z e) = e
  contF : Continuous fun y : PB p a => F y.val.1 y.val.2
  contG : Continuous fun y : PB p b => G y.val.1 y.val.2

variable {p : C(E,B)} {a b c : Z → B} {F G U V : Z → E → E}

theorem idMove (p : C(E,B)) (a : Z → B) : Moves p a a (fun _ => id) (fun _ => id) :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl,
    continuous_subtype_val.snd, continuous_subtype_val.snd⟩

theorem Moves.flip (h : Moves p a b F G) : Moves p b a G F :=
  ⟨h.backward, h.forward, h.right, h.left, h.contG, h.contF⟩

theorem Moves.contPair (h : Moves p a b F G) :
    Continuous fun y : PB p a => (⟨(y.val.1, F y.val.1 y.val.2),
      h.forward _ _ y.property⟩ : PB p b) :=
  (continuous_subtype_val.fst.prodMk h.contF).subtype_mk _

theorem Moves.thenMove (h : Moves p a b F G) (k : Moves p b c U V) :
    Moves p a c (fun z e => U z (F z e)) (fun z e => G z (V z e)) := by
  refine ⟨fun z e he => k.forward _ _ (h.forward _ _ he),
    fun z e he => h.backward _ _ (k.backward _ _ he), ?_, ?_,
    k.contF.comp h.contPair, h.contG.comp k.flip.contPair⟩
  · intro z e he
    rw [k.left _ _ (h.forward _ _ he), h.left _ _ he]
  · intro z e he
    rw [h.right _ _ (k.backward _ _ he), k.right _ _ he]

theorem localMoves (h : ∀ z, ∃ b' U V, Moves p a b' U V ∧
    ∀ᶠ w in nhds z, b w = b' w ∧ F w = U w ∧ G w = V w) :
    Moves p a b F G := by
  classical
  constructor
  · intro z e he
    obtain ⟨b',U,V,m,hw⟩ := h z
    rw [hw.self_of_nhds.2.1, hw.self_of_nhds.1]
    exact m.forward _ _ he
  · intro z e he
    obtain ⟨b',U,V,m,hw⟩ := h z
    rw [hw.self_of_nhds.2.2]
    exact m.backward _ _ (he.trans hw.self_of_nhds.1)
  · intro z e he
    obtain ⟨b',U,V,m,hw⟩ := h z
    rw [hw.self_of_nhds.2.1, hw.self_of_nhds.2.2]
    exact m.left _ _ he
  · intro z e he
    obtain ⟨b',U,V,m,hw⟩ := h z
    rw [hw.self_of_nhds.2.1, hw.self_of_nhds.2.2]
    exact m.right _ _ (he.trans hw.self_of_nhds.1)
  · apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨b',U,V,m,hw⟩ := h y.val.1
    apply m.contF.continuousAt.congr
    filter_upwards [continuous_subtype_val.fst.continuousAt.tendsto.eventually hw] with x hx
    exact congrFun hx.2.1.symm _
  · apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨b',U,V,m,hw⟩ := h y.val.1
    let y' : PB p b' := ⟨y.val, y.property.trans hw.self_of_nhds.1⟩
    let k : PB p b → PB p b' := fun x => if h' : b x.val.1 = b' x.val.1 then
      ⟨x.val, x.property.trans h'⟩ else y'
    have eq : ∀ᶠ x in nhds y, (k x).val = x.val ∧ G x.val.1 = V x.val.1 := by
      filter_upwards [continuous_subtype_val.fst.continuousAt.tendsto.eventually hw] with x hx
      exact ⟨by simp [k,hx.1], hx.2.2⟩
    have hk : Tendsto k (nhds y) (nhds y') := by
      apply tendsto_subtype_rng.mpr
      exact continuous_subtype_val.continuousAt.tendsto.congr' (eq.mono fun _ hx => hx.1.symm)
    have hc : ContinuousAt (fun x => V (k x).val.1 (k x).val.2) y :=
      m.contG.continuousAt.comp (show ContinuousAt k y by
        unfold ContinuousAt
        rw [show k y = y' from Subtype.ext eq.self_of_nhds.1]
        exact hk)
    apply hc.congr
    filter_upwards [eq] with x hx
    rw [hx.1,hx.2]

section Ordered

variable {ι : Type*}

def run (w : ι → Z → ℝ) (U : ι → Z → ℝ → E → E) (z : Z) :
    ℝ → List ι → E → E
  | _, [] => id
  | d, i :: l => run w U z (d + w i z) l ∘ U i z d

def back (w : ι → Z → ℝ) (V : ι → Z → ℝ → E → E) (z : Z) :
    ℝ → List ι → E → E
  | _, [] => id
  | d, i :: l => V i z d ∘ back w V z (d + w i z) l

variable {w : ι → Z → ℝ} {P Q : ι → Z → ℝ → E → E} {stage : Z → ℝ → B}

theorem orderedMoves (hw : ∀ i, Continuous (w i)) (hnw : ∀ i z, 0 ≤ w i z)
    (hs : ∀ i (d : Z → ℝ), Continuous d → (∀ z, 0 ≤ d z) →
      Moves p (fun z => stage z (d z)) (fun z => stage z (d z + w i z))
        (fun z => P i z (d z)) (fun z => Q i z (d z)))
    (l : List ι) (d : Z → ℝ) (hd : Continuous d) (hn : ∀ z, 0 ≤ d z) :
    Moves p (fun z => stage z (d z))
      (fun z => stage z (d z + (l.map (fun i => w i z)).sum))
      (fun z => run w P z (d z) l) (fun z => back w Q z (d z) l) := by
  induction l generalizing d with
  | nil => simpa [run, back] using idMove p (fun z => stage z (d z))
  | cons i l ih =>
    have ht := ih (fun z => d z + w i z) (hd.add (hw i))
      (fun z => add_nonneg (hn z) (hnw i z))
    simpa [run, back, Function.comp_def, add_assoc] using (hs i d hd hn).thenMove ht

omit [TopologicalSpace Z] [TopologicalSpace E] in
theorem skipZeros (z : Z) (h : ∀ i d, w i z = 0 → P i z d = id ∧ Q i z d = id)
    (l : List ι) (d : ℝ) :
    run w P z d l = run w P z d (l.filter fun i => decide (w i z ≠ 0)) ∧
    back w Q z d l = back w Q z d (l.filter fun i => decide (w i z ≠ 0)) := by
  induction l generalizing d with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    by_cases hi : w i z = 0
    · simpa [run, back, hi, (h i d hi).1, (h i d hi).2] using ih d
    · simp [run, back, hi, (ih (d + w i z)).1, (ih (d + w i z)).2]

theorem locallyOrdered [LinearOrder ι] (hw : ∀ i, Continuous (w i)) (hnw : ∀ i z, 0 ≤ w i z)
    (hs : ∀ i (d : Z → ℝ), Continuous d → (∀ z, 0 ≤ d z) →
      Moves p (fun z => stage z (d z)) (fun z => stage z (d z + w i z))
        (fun z => P i z (d z)) (fun z => Q i z (d z)))
    (hz : ∀ i z d, w i z = 0 → P i z d = id ∧ Q i z d = id)
    (ht : ∀ z, ∃ s : Finset ι, ∀ᶠ y in nhds z, ∀ i, w i y ≠ 0 → i ∈ s)
    (hend : ∀ z (s : Finset ι), (∀ i, w i z ≠ 0 → i ∈ s) →
      stage z (∑ i ∈ s, w i z) = b z) :
    ∃ F G, Moves p (fun z => stage z 0) b F G ∧
      ∀ z, (∀ i, w i z = 0) → F z = id ∧ G z = id := by
  classical
  choose S hS using ht
  let L := fun z => (S z).sort (· ≤ ·)
  refine ⟨fun z => run w P z 0 (L z), fun z => back w Q z 0 (L z), ?_, ?_⟩
  · apply localMoves
    intro z
    let l := L z
    refine ⟨_, _, _, orderedMoves hw hnw hs l (fun _ => 0) continuous_const
      (fun _ => le_rfl), ?_⟩
    filter_upwards [hS z] with y hy
    have eql : (L y).filter (fun i => decide (w i y ≠ 0)) =
        l.filter (fun i => decide (w i y ≠ 0)) := by
      apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
      · exact (Finset.sortedLT_sort (S y)).pairwise.filter _
      · exact (Finset.sortedLT_sort (S z)).pairwise.filter _
      · intro i
        simp only [List.mem_filter, decide_eq_true_eq, l, L, Finset.mem_sort]
        exact ⟨fun h => ⟨hy i h.2,h.2⟩, fun h => ⟨(hS y).self_of_nhds i h.2,h.2⟩⟩
    have e1 := skipZeros (P := P) (Q := Q) y (fun i d => hz i y d) (L y) 0
    have e2 := skipZeros (P := P) (Q := Q) y (fun i d => hz i y d) l 0
    refine ⟨?_, e1.1.trans (by rw [eql]; exact e2.1.symm),
      e1.2.trans (by rw [eql]; exact e2.2.symm)⟩
    have es := List.sum_toFinset (fun i => w i y) (Finset.sort_nodup (S z) (· ≤ ·))
    rw [Finset.sort_toFinset] at es
    change b y = stage y (0 + ((S z).sort (· ≤ ·) |>.map fun i => w i y).sum)
    rw [zero_add, ← es]
    exact (hend y (S z) hy).symm
  · intro z h
    simpa [h, run, back] using skipZeros (P := P) (Q := Q) z
      (fun i d => hz i z d) (L z) 0

end Ordered


theorem minFamily (f : Z × unitInterval → ℝ) (hf : Continuous f) :
    ∃ m : Z → ℝ, Continuous m ∧ ∀ z, (∀ t, m z ≤ f (z,t)) ∧ ∃ t, m z = f (z,t) := by
  have hmin : ∀ z, ∃ s : unitInterval, ∀ t, f (z,s) ≤ f (z,t) := by
    intro z
    have hc : Continuous (fun t : unitInterval => f (z,t)) :=
      hf.comp (continuous_const.prodMk continuous_id)
    obtain ⟨s,_,hs⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
    exact ⟨s,fun t => hs (mem_univ t)⟩
  choose s hs using hmin
  refine ⟨fun z => f (z,s z), ?_, fun z => ⟨hs z,s z,rfl⟩⟩
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_order.mpr
  constructor
  · intro c hc
    have h : ∀ᶠ w in nhds z, ∀ t : unitInterval, c < f (w,t) := by
      have h' := (isCompact_univ (X := unitInterval)).eventually_forall_of_forall_eventually
        (x₀ := z) (P := fun w t => c < f (w,t))
        (fun t _ => hf.continuousAt.tendsto.eventually_const_lt (hc.trans_le (hs z t)))
      exact h'.mono (fun _ hw t => hw t (mem_univ t))
    exact h.mono (fun w hw => hw (s w))
  · intro c hc
    have h : Continuous (fun w => f (w,s z)) := hf.comp (continuous_id.prodMk continuous_const)
    exact (h.continuousAt.tendsto.eventually_lt_const hc).mono
      (fun w hw => (hs w (s z)).trans_lt hw)

section Radius

variable {ι X : Type*} [TopologicalSpace X]

theorem maxFamily (r : ι → Z → ℝ) (hr : ∀ i, Continuous (r i))
    (hp : ∀ z, ∃ i, 0 < r i z)
    (hf : ∀ z, ∃ s : Finset ι, ∀ᶠ y in nhds z, ∀ i, r i y ≠ 0 → i ∈ s) :
    ∃ m : Z → ℝ, Continuous m ∧ ∀ z, 0 < m z ∧ ∃ i, m z = r i z := by
  have hm : ∀ z, ∃ i, ∀ j, r j z ≤ r i z := by
    intro z
    obtain ⟨s,hs⟩ := hf z
    obtain ⟨k,hk⟩ := hp z
    have hks := hs.self_of_nhds k hk.ne'
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image (fun j => r j z) ⟨k,hks⟩
    refine ⟨i,fun j => ?_⟩
    by_cases hj : r j z = 0
    · rw [hj]
      exact hk.le.trans (hmax k hks)
    · exact hmax j (hs.self_of_nhds j hj)
  choose i hi using hm
  have pos : ∀ z, 0 < r (i z) z := by
    intro z
    obtain ⟨j,hj⟩ := hp z
    exact hj.trans_le (hi z j)
  refine ⟨fun z => r (i z) z, ?_, fun z => ⟨pos z,i z,rfl⟩⟩
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_order.mpr
  constructor
  · intro c hc
    exact ((hr (i z)).continuousAt.tendsto.eventually_const_lt hc).mono
      (fun y hy => hy.trans_le (hi y (i z)))
  · intro c hc
    obtain ⟨s,hs⟩ := hf z
    have h : ∀ᶠ y in nhds z, ∀ j ∈ s, r j y < c :=
      (eventually_all_finset s).mpr (fun j _ =>
        (hr j).continuousAt.tendsto.eventually_lt_const ((hi z j).trans_lt hc))
    filter_upwards [hs,h] with y hy hy'
    exact hy' (i y) (hy _ (pos y).ne')

theorem clearance (H : C(X × unitInterval,B)) (u : PartitionOfUnity ι B) :
    ∃ (r : ι → X × unitInterval → ℝ) (d : X → ℝ),
      (∀ i, Continuous (r i)) ∧ Continuous d ∧ (∀ x, 0 < d x) ∧
      (∀ i x t s, r i (x,t) ≤ u i (H (x,s)) + |(s:ℝ) - t|) ∧
      (∀ x t, ∃ i, 3 * d x ≤ r i (x,t)) := by
  let f := fun (i : ι) (z : (X × unitInterval) × unitInterval) =>
    u i (H (z.1.1,z.2)) + |(z.2 : ℝ) - z.1.2|
  have hc : ∀ i, Continuous (f i) := by
    intro i
    unfold f
    fun_prop
  choose r hr hmin using fun i => minFamily (f i) (hc i)
  have hpos : ∀ z, ∃ i, 0 < r i z := by
    intro z
    obtain ⟨i,hi⟩ := u.exists_pos (mem_univ (H z))
    obtain ⟨s,hs⟩ := (hmin i z).2
    refine ⟨i,?_⟩
    rw [hs]
    change 0 < u i (H (z.1,s)) + |(s:ℝ) - z.2|
    by_cases he : s = z.2
    · subst s
      exact add_pos_of_pos_of_nonneg hi (abs_nonneg _)
    · exact add_pos_of_nonneg_of_pos (u.nonneg _ _)
        (abs_pos.mpr (sub_ne_zero.mpr (fun h => he (Subtype.ext h))))
  have hfin : ∀ z, ∃ s : Finset ι, ∀ᶠ y in nhds z, ∀ i, r i y ≠ 0 → i ∈ s := by
    intro z
    obtain ⟨s,hs⟩ := u.exists_finset_nhds (H z)
    refine ⟨s,?_⟩
    filter_upwards [(H.continuousAt z).tendsto.eventually hs] with y hy
    intro i hi
    apply hy.2
    intro hz
    have hle := (hmin i y).1 y.2
    obtain ⟨t,ht⟩ := (hmin i y).2
    apply hi
    apply le_antisymm
    · simpa [f,hz] using hle
    · rw [ht]
      exact add_nonneg (u.nonneg _ _) (abs_nonneg _)
  obtain ⟨m,hm,hm'⟩ := maxFamily r hr hpos hfin
  obtain ⟨v,hv,hv'⟩ := minFamily m hm
  refine ⟨r, fun x => v x / 3, hr, hv.div_const _, ?_, fun i x t s => (hmin i (x,t)).1 s, ?_⟩
  · intro x
    obtain ⟨t,ht⟩ := (hv' x).2
    change 0 < v x / 3
    rw [ht]
    exact div_pos (hm' (x,t)).1 (by norm_num)
  · intro x t
    obtain ⟨i,hi⟩ := (hm' (x,t)).2
    exact ⟨i,by rw [← hi]; linarith [(hv' x).1 t]⟩

end Radius

section Charts

variable {D : Type*} [TopologicalSpace D]

noncomputable def byChart (e : Bundle.Trivialization D p) (a b : B) (x : E) : E := by
  classical
  exact if a = b then x else e.toOpenPartialHomeomorph.symm (b,(e x).2)

theorem byChart_pair (e : Bundle.Trivialization D p) {x : E} {s t : B}
    (hx : p x = s) (h : s = t ∨ (s ∈ e.baseSet ∧ t ∈ e.baseSet)) :
    p (byChart e s t x) = t ∧ byChart e t s (byChart e s t x) = x := by
  classical
  by_cases he : s = t
  · subst t
    simp [byChart,hx]
  · obtain ⟨hs,ht⟩ := h.resolve_left he
    simp only [byChart, if_neg he, if_neg (Ne.symm he)]
    refine ⟨e.proj_symm_apply' ht, ?_⟩
    rw [e.apply_symm_apply' ht, ← hx]
    exact e.symm_apply_mk_proj (e.mem_source.mpr (hx ▸ hs))

theorem byChart_cont (e : Bundle.Trivialization D p) (_ha : Continuous a) (hb : Continuous b)
    (h : ∀ z, (a z ∈ e.baseSet ∧ b z ∈ e.baseSet) ∨ ∀ᶠ w in nhds z, a w = b w) :
    Continuous fun y : PB p a => byChart e (a y.val.1) (b y.val.1) y.val.2 := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro y
  rcases h y.val.1 with hgood | heq
  · have hs : y.val.2 ∈ e.source := e.mem_source.mpr (y.property ▸ hgood.1)
    have hc : ContinuousAt (fun x : PB p a =>
        e.toOpenPartialHomeomorph.symm (b x.val.1, (e x.val.2).2)) y := by
      apply (e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.mpr hgood.2)).comp
      exact (hb.comp continuous_subtype_val.fst).continuousAt.prodMk
        ((e.toOpenPartialHomeomorph.continuousAt hs).comp
          (f := fun x : PB p a => x.val.2) continuous_subtype_val.snd.continuousAt).snd
    apply hc.congr
    filter_upwards [continuous_subtype_val.snd.continuousAt.eventually_mem
      (e.open_source.mem_nhds hs)] with x hx
    by_cases he : a x.val.1 = b x.val.1
    · rw [byChart, if_pos he, ← he, ← x.property, e.symm_apply_mk_proj hx]
    · simp [byChart,he]
  · apply continuous_subtype_val.snd.continuousAt.congr
    filter_upwards [continuous_subtype_val.fst.continuousAt.tendsto.eventually heq] with x hx
    simp [byChart,hx]

theorem chartMoves (e : Bundle.Trivialization D p) (ha : Continuous a) (hb : Continuous b)
    (h : ∀ z, (a z ∈ e.baseSet ∧ b z ∈ e.baseSet) ∨ ∀ᶠ w in nhds z, a w = b w) :
    Moves p a b (fun z => byChart e (a z) (b z)) (fun z => byChart e (b z) (a z)) := by
  have h' : ∀ z, a z = b z ∨ (a z ∈ e.baseSet ∧ b z ∈ e.baseSet) :=
    fun z => (h z).elim Or.inr (fun he => Or.inl he.self_of_nhds)
  have hrev : ∀ z, (b z ∈ e.baseSet ∧ a z ∈ e.baseSet) ∨ ∀ᶠ w in nhds z, b w = a w :=
    fun z => (h z).elim (fun h0 => Or.inl h0.symm) (fun h0 => Or.inr (h0.mono fun _ he => he.symm))
  have hrev' : ∀ z, b z = a z ∨ (b z ∈ e.baseSet ∧ a z ∈ e.baseSet) :=
    fun z => (hrev z).elim Or.inr (fun he => Or.inl he.self_of_nhds)
  exact ⟨fun z _ he => (byChart_pair e he (h' z)).1,
    fun z _ he => (byChart_pair e he (hrev' z)).1,
    fun z _ he => (byChart_pair e he (h' z)).2,
    fun z _ he => (byChart_pair e he (hrev' z)).2,
    byChart_cont e ha hb h, byChart_cont e hb ha hrev⟩

end Charts


section Steps

variable {ι X D : Type*} [TopologicalSpace X] [TopologicalSpace D]

def clipTime (a b : unitInterval) (v : ℝ) : unitInterval :=
  ⟨min (b : ℝ) (max (a : ℝ) ((a : ℝ) + v)),
    le_min b.property.1 (a.property.1.trans (le_max_left _ _)),
    (min_le_left _ _).trans b.property.2⟩

theorem clipTime_cont {a b : Z → unitInterval} {d : Z → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hd : Continuous d) :
    Continuous fun z => clipTime (a z) (b z) (d z) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  exact (continuous_subtype_val.comp hb).min
    ((continuous_subtype_val.comp ha).max ((continuous_subtype_val.comp ha).add hd))

theorem clipTime_range {a b : unitInterval} (h : (a : ℝ) ≤ b) (v : ℝ) :
    (a : ℝ) ≤ clipTime a b v ∧ (clipTime a b v : ℝ) ≤ b :=
  ⟨le_min h (le_max_left _ _), min_le_left _ _⟩

theorem clipTime_zero {a b : unitInterval} (h : (a : ℝ) ≤ b) : clipTime a b 0 = a :=
  Subtype.ext (by change min (b : ℝ) (max (a : ℝ) ((a : ℝ) + 0)) = a
                  simp [min_eq_right h])

theorem clipTime_end {a b : unitInterval} {v : ℝ} (h : (b : ℝ) ≤ a + v) :
    clipTime a b v = b :=
  Subtype.ext (min_eq_left (h.trans (le_max_right _ _)))

def time (d : X → ℝ) (n : ℕ) (z : X × unitInterval) : unitInterval :=
  clipTime 0 z.2 (n * d z.1)

theorem time_cont {d : X → ℝ} (hd : Continuous d) (n : ℕ) : Continuous (time d n) :=
  clipTime_cont continuous_const continuous_snd (continuous_const.mul (hd.comp continuous_fst))

omit [TopologicalSpace X] in
theorem time_bounds {d : X → ℝ} (hd : ∀ x, 0 < d x) (n : ℕ) (z : X × unitInterval) :
    (time d n z : ℝ) ≤ time d (n+1) z ∧
      (time d (n+1) z : ℝ) ≤ (time d n z : ℝ) + d z.1 := by
  have hd' := hd z.1
  have hn : 0 ≤ (n : ℝ) * d z.1 := mul_nonneg (Nat.cast_nonneg _) hd'.le
  change min (z.2 : ℝ) (max 0 (0 + n * d z.1)) ≤
    min (z.2 : ℝ) (max 0 (0 + ((n + 1 : ℕ) : ℝ) * d z.1)) ∧
    min (z.2 : ℝ) (max 0 (0 + ((n + 1 : ℕ) : ℝ) * d z.1)) ≤
    min (z.2 : ℝ) (max 0 (0 + n * d z.1)) + d z.1
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, zero_add, zero_add,
    max_eq_right hn, max_eq_right (add_nonneg hn hd'.le)]
  refine ⟨min_le_min le_rfl (le_add_of_nonneg_right hd'.le), ?_⟩
  rcases le_total (z.2 : ℝ) ((n : ℝ) * d z.1) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right hd'.le)
  · rw [min_eq_right h]
    exact min_le_right _ _

theorem oneStep (H : C(X × unitInterval,B)) (e : ι → Bundle.Trivialization D p)
    (u : PartitionOfUnity ι B) (hu : u.IsSubordinate fun i => (e i).baseSet)
    (r : ι → X × unitInterval → ℝ) (d : X → ℝ)
    (hr : ∀ i, Continuous (r i)) (hd : Continuous d) (hp : ∀ x, 0 < d x)
    (hmin : ∀ i x t s, r i (x,t) ≤ u i (H (x,s)) + |(s:ℝ) - t|)
    (hmax : ∀ x t, ∃ i, 3 * d x ≤ r i (x,t)) (n : ℕ) :
    ∃ F G, Moves p (fun z => H (z.1, time d n z)) (fun z => H (z.1, time d (n+1) z)) F G ∧
      ∀ z, time d n z = time d (n+1) z → F z = id ∧ G z = id := by
  classical
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let a := time d n
  let b := time d (n+1)
  let point := fun z : X × unitInterval => (z.1,a z)
  let w := fun (i : ι) (z : X × unitInterval) => min ((b z : ℝ) - a z) (max 0 (r i (point z) - 2 * d z.1))
  let stage := fun (z : X × unitInterval) (v : ℝ) => H (z.1,clipTime (a z) (b z) v)
  let P := fun i z v => byChart (e i) (stage z v) (stage z (v+w i z))
  let Q := fun i z v => byChart (e i) (stage z (v+w i z)) (stage z v)
  have ha : Continuous a := time_cont hd n
  have hb : Continuous b := time_cont hd (n+1)
  have hc : Continuous point := continuous_fst.prodMk ha
  have hw : ∀ i, Continuous (w i) := fun i =>
    ((continuous_subtype_val.comp hb).sub (continuous_subtype_val.comp ha)).min
      (continuous_const.max (((hr i).comp hc).sub (continuous_const.mul (hd.comp continuous_fst))))
  have hnw : ∀ i z, 0 ≤ w i z := fun _ z =>
    le_min (sub_nonneg.mpr (time_bounds hp n z).1) (le_max_left _ _)
  have hst : ∀ v : X × unitInterval → ℝ, Continuous v → Continuous (fun z => stage z (v z)) :=
    fun _ hv => H.continuous.comp (continuous_fst.prodMk (clipTime_cont ha hb hv))
  have hzero : ∀ i z v, w i z = 0 → P i z v = id ∧ Q i z v = id := by
    intro i z v h
    have he : byChart (e i) (stage z v) (stage z v) = id := by
      funext x
      simp [byChart]
    simp [P,Q,h,he]
  have hact : ∀ i z, w i z ≠ 0 → u i (H (point z)) ≠ 0 := by
    intro i z h
    have hi : 2 * d z.1 < r i (point z) := by
      have h' : 0 < max 0 (r i (point z) - 2 * d z.1) := (lt_of_le_of_ne (hnw i z) h.symm).trans_le (min_le_right _ _)
      exact sub_pos.mp ((lt_max_iff.mp h').resolve_left (lt_irrefl _))
    have hr' := hmin i z.1 (a z) (a z)
    simp only [sub_self, abs_zero, add_zero] at hr'
    change 2 * d z.1 < r i (z.1,a z) at hi
    change u i (H (z.1,a z)) ≠ 0
    exact (show 0 < u i (H (z.1,a z)) by linarith [hp z.1]).ne'
  have hfin : ∀ z, ∃ s : Finset ι, ∀ᶠ y in nhds z, ∀ i, w i y ≠ 0 → i ∈ s := by
    intro z
    obtain ⟨s,hs⟩ := u.exists_finset_nhds (H (point z))
    refine ⟨s,?_⟩
    filter_upwards [(H.continuous.comp hc).continuousAt.tendsto.eventually hs] with y hy
    exact fun i hi => hy.2 (hact i y hi)
  have hcover : ∀ i z, 2 * d z.1 ≤ r i (point z) → ∀ v, stage z v ∈ (e i).baseSet := by
    intro i z hi v
    let t := clipTime (a z) (b z) v
    have h := time_bounds hp n z
    have ht := clipTime_range h.1 v
    have hdist : |(t : ℝ) - a z| ≤ d z.1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact sub_le_iff_le_add.mpr (ht.2.trans (h.2.trans_eq (add_comm _ _)))
    have h' := hmin i z.1 (a z) t
    have hu' : 0 < u i (H (z.1,t)) := by
      change 2 * d z.1 ≤ r i (z.1,a z) at hi
      linarith [hp z.1]
    exact hu i (subset_closure (show H (z.1,t) ∈ Function.support (u i) from hu'.ne'))
  have hmove : ∀ i (v : X × unitInterval → ℝ), Continuous v → (∀ z, 0 ≤ v z) →
      Moves p (fun z => stage z (v z)) (fun z => stage z (v z + w i z))
        (fun z => P i z (v z)) (fun z => Q i z (v z)) := by
    intro i v hv _
    apply chartMoves (e i) (hst v hv) (hst _ (hv.add (hw i)))
    intro z
    rcases le_or_gt (2 * d z.1) (r i (point z)) with hi | hi
    · exact Or.inl ⟨hcover i z hi _, hcover i z hi _⟩
    · right
      filter_upwards [((hr i).comp hc).continuousAt.eventually_lt
        (continuous_const.mul (hd.comp continuous_fst)).continuousAt hi] with y hy
      change r i (point y) < 2 * d y.1 at hy
      have hy' : w i y = 0 := by
        unfold w
        rw [max_eq_left (sub_nonpos.mpr hy.le),
          min_eq_right (sub_nonneg.mpr (time_bounds hp n y).1)]
      change stage y (v y) = stage y (v y + w i y)
      rw [hy',add_zero]
  have hend : ∀ z (s : Finset ι), (∀ i, w i z ≠ 0 → i ∈ s) →
      stage z (∑ i ∈ s, w i z) = H (z.1,b z) := by
    intro z s hs
    obtain ⟨i,hi⟩ := hmax z.1 (a z)
    have h := time_bounds hp n z
    have hi' : (b z : ℝ) - a z ≤ w i z := by
      apply le_min le_rfl
      apply le_trans _ (le_max_right _ _)
      change (b z : ℝ) - a z ≤ r i (z.1,a z) - 2 * d z.1
      have h' : (b z : ℝ) ≤ a z + d z.1 := h.2
      linarith
    have hsum : (b z : ℝ) - a z ≤ ∑ i ∈ s, w i z := by
      by_cases he : w i z = 0
      · exact (hi'.trans_eq he).trans (Finset.sum_nonneg (fun j _ => hnw j z))
      · exact hi'.trans (Finset.single_le_sum (fun j _ => hnw j z) (hs i he))
    exact congrArg (fun t => H (z.1,t)) (clipTime_end (a := a z) (b := b z) (by linarith))
  obtain ⟨F,G,hm,hid⟩ := locallyOrdered hw hnw hmove hzero hfin hend
  have hstart : (fun z => stage z 0) = (fun z => H (z.1,a z)) := by
    funext z
    exact congrArg (fun t => H (z.1,t)) (clipTime_zero (time_bounds hp n z).1)
  rw [hstart] at hm
  refine ⟨F,G,hm,?_⟩
  intro z hz
  apply hid z
  intro i
  change a z = b z at hz
  simp [w,hz]

end Steps

section Sequence

variable {A : ℕ → Z → B} {T R : ℕ → Z → E → E}

theorem stabilize (h : ∀ n, Moves p (A n) (A (n+1)) (T n) (R n))
    (he : ∀ z, ∃ n : ℕ, ∀ᶠ y in nhds z, ∀ k ≥ n,
      A k y = b y ∧ T k y = id ∧ R k y = id) :
    ∃ F G, Moves p (A 0) b F G ∧
      ∀ z, (∀ n, T n z = id ∧ R n z = id) → F z = id ∧ G z = id := by
  let left : ℕ → Z → E → E := Nat.rec (fun _ => id)
    (fun n f z => T n z ∘ f z)
  let right : ℕ → Z → E → E := Nat.rec (fun _ => id)
    (fun n f z => f z ∘ R n z)
  have hm : ∀ n, Moves p (A 0) (A n) (left n) (right n) := by
    intro n
    induction n with
    | zero => exact idMove p (A 0)
    | succ n ih => exact ih.thenMove (h n)
  have agree : ∀ y n, (∀ k ≥ n, T k y = id ∧ R k y = id) →
      ∀ m ≥ n, left m y = left n y ∧ right m y = right n y := by
    intro y n hy m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨rfl,rfl⟩
    | succ m hnm ih =>
      change T m y ∘ left m y = left n y ∧ right m y ∘ R m y = right n y
      rw [(hy m hnm).1, (hy m hnm).2, Function.id_comp, Function.comp_id]
      exact ih
  choose N hN using he
  refine ⟨fun z => left (N z) z, fun z => right (N z) z, ?_, ?_⟩
  · apply localMoves
    intro z
    refine ⟨_,_,_,hm (N z),?_⟩
    filter_upwards [hN z] with y hy
    refine ⟨(hy _ le_rfl).1.symm,?_⟩
    rcases le_total (N z) (N y) with hl | hl
    · exact agree y (N z) (fun k hk => (hy k hk).2) (N y) hl
    · exact (agree y (N y) (fun k hk => ((hN y).self_of_nhds k hk).2)
        (N z) hl).imp Eq.symm Eq.symm
  · intro z hz
    exact agree z 0 (fun k _ => hz k) (N z) (Nat.zero_le _)

end Sequence

section Completion

variable {ι X D : Type*} [TopologicalSpace X] [TopologicalSpace D]

theorem completeLift (H : C(X × unitInterval,B)) (e : ι → Bundle.Trivialization D p)
    (u : PartitionOfUnity ι B) (hu : u.IsSubordinate fun i => (e i).baseSet)
    (f : C(X,B)) (h0 : ∀ x, H (x,0) = f x) :
    ∃ F G, Moves p (fun z : X × unitInterval => f z.1) H F G ∧
      ∀ x, F (x,0) = id := by
  obtain ⟨r,d,hr,hd,hp,hmin,hmax⟩ := clearance H u
  choose T R hT he using oneStep H e u hu r d hr hd hp hmin hmax
  have hstab : ∀ z : X × unitInterval, ∃ n : ℕ, ∀ᶠ y in nhds z, ∀ k ≥ n,
      H (y.1,time d k y) = H y ∧ T k y = id ∧ R k y = id := by
    intro z
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / d z.1)
    have hl : 1 < (n : ℝ) * d z.1 := (div_lt_iff₀ (hp z.1)).mp hn
    have hc : Continuous (fun y : X × unitInterval => (n : ℝ) * d y.1) :=
      continuous_const.mul (hd.comp continuous_fst)
    refine ⟨n,?_⟩
    filter_upwards [hc.continuousAt.tendsto.eventually_const_lt hl] with y hy
    have ht : ∀ k ≥ n, time d k y = y.2 := by
      intro k hk
      apply clipTime_end
      change (y.2 : ℝ) ≤ 0 + (k : ℝ) * d y.1
      rw [zero_add]
      exact y.2.property.2.trans (hy.le.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (hp y.1).le))
    intro k hk
    exact ⟨by rw [ht k hk], he k y ((ht k hk).trans (ht (k+1) (by omega)).symm)⟩
  obtain ⟨F,G,hm,hid⟩ := stabilize (b := H) hT hstab
  have hstart : (fun z : X × unitInterval => H (z.1,time d 0 z)) = fun z => f z.1 := by
    funext z
    have h : time d 0 z = 0 := by
      simp only [time,Nat.cast_zero,zero_mul]
      exact clipTime_zero z.2.property.1
    rw [h, h0]
  rw [hstart] at hm
  refine ⟨F,G,hm,fun x => (hid (x,0) ?_).1⟩
  intro n
  have ht : ∀ k, time d k (x,0) = 0 := by
    intro k
    apply clipTime_end
    exact add_nonneg le_rfl (mul_nonneg (Nat.cast_nonneg _) (hp x).le)
  exact he n (x,0) ((ht n).trans (ht (n+1)).symm)

end Completion

section Endpoints

variable {X : Type*} [TopologicalSpace X]
variable {f g : C(X,B)} {H : C(X × unitInterval,B)}
variable {A R : X × unitInterval → E → E}

theorem liftResult (h : Moves p (fun z : X × unitInterval => f z.1) H A R)
    (h0 : ∀ x, A (x,0) = id) (h1 : ∀ x, H (x,1) = g x) :
    ∃ (L : C(PB p f × unitInterval, E))
      (θ : PB p f × unitInterval ≃ₜ PB p H)
      (φ : PB p f ≃ₜ PB p g),
      (∀ z, L (z, 0) = z.val.2) ∧
      (∀ z, p (L z) = H (z.1.val.1, z.2)) ∧
      (∀ z, (θ z).val = ((z.1.val.1, z.2), L z)) ∧
      (∀ z, (φ z).val = (z.val.1, L (z, 1))) := by
  let j : PB p f × unitInterval → PB p (fun z : X × unitInterval => f z.1) :=
    fun z => ⟨((z.1.val.1,z.2),z.1.val.2),z.1.property⟩
  have cj : Continuous j :=
    ((continuous_fst.subtype_val.fst.prodMk continuous_snd).prodMk
      continuous_fst.subtype_val.snd).subtype_mk _
  let L : C(PB p f × unitInterval,E) :=
    ⟨fun z => A (z.1.val.1,z.2) z.1.val.2, h.contF.comp cj⟩
  have hL : ∀ z, p (L z) = H (z.1.val.1,z.2) :=
    fun z => h.forward _ _ z.1.property
  let θ : PB p f × unitInterval ≃ₜ PB p H :=
    { toFun := fun z => ⟨((z.1.val.1,z.2), L z), hL z⟩
      invFun := fun y => (⟨(y.val.1.1,R y.val.1 y.val.2), h.backward _ _ y.property⟩, y.val.1.2)
      left_inv := fun z => Prod.ext (Subtype.ext (Prod.ext rfl
        (h.left (z.1.val.1,z.2) z.1.val.2 z.1.property))) rfl
      right_inv := fun y => Subtype.ext (Prod.ext rfl (h.right _ _ y.property))
      continuous_toFun := ((continuous_fst.subtype_val.fst.prodMk continuous_snd).prodMk
        L.continuous).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.fst.fst.prodMk h.contG).subtype_mk
        _).prodMk continuous_subtype_val.fst.snd }
  let k : PB p g → PB p H :=
    fun z => ⟨((z.val.1,1),z.val.2),z.property.trans (h1 z.val.1).symm⟩
  have ck : Continuous k :=
    ((continuous_subtype_val.fst.prodMk continuous_const).prodMk
      continuous_subtype_val.snd).subtype_mk _
  let φ : PB p f ≃ₜ PB p g :=
    { toFun := fun z => ⟨(z.val.1,L (z,1)),(hL (z,1)).trans (h1 _)⟩
      invFun := fun y => ⟨(y.val.1,R (y.val.1,1) y.val.2), h.backward _ _ (k y).property⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl
        (h.left (z.val.1,1) z.val.2 z.property))
      right_inv := fun y => Subtype.ext (Prod.ext rfl (h.right _ _ (k y).property))
      continuous_toFun := (continuous_subtype_val.fst.prodMk
        (L.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.fst.prodMk (h.contG.comp ck)).subtype_mk _ }
  refine ⟨L,θ,φ,?_,hL,fun _ => rfl,fun _ => rfl⟩
  intro z
  change A (z.val.1,0) z.val.2 = z.val.2
  rw [h0]
  rfl

end Endpoints

end DoldLift
open DoldLift

theorem OMA.solution : type_of% @OMA.S_mo_281844_c2.main := by
  intro X B E F ι _ _ _ _ p chart u hu f g H h0 h1
  obtain ⟨A,R,h,hid⟩ := completeLift H chart u hu f h0
  exact liftResult h hid h1
