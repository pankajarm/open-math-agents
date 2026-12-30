import OMAStatements.S_mo_12900_c2
import Mathlib

/-!
Proof of the corrected edition of mo-12900.

Outline. (1) A complete Riemannian manifold is a proper length space, so any two points are joined
by a curve `γ` on `[0, 1]` with `dist (γ s) (γ t) = D * |s - t|` (sections `Seg`, `riem_LS`,
`exists_seg`). (2) In a chart the distance is compared from both sides with the chart norm of the
metric (`Pkg`, `Pkg.dist_le`, `Pkg.lower`), which makes the coordinate curve of such a segment
almost affine at small scales (`Pkg.three_point`); a curve with that property is continuously
differentiable (`Aff.aff`) and here has constant speed (`Pkg.regular`). (3) The segment minimises
the energy among nearby curves with the same end points (`Pkg.energy_min`); differentiating under
the integral (`FV.fv`) and the lemma of du Bois-Reymond (`DBR.dbr`) give the geodesic equation in
Euler-Lagrange form (`Pkg.euler`, `seg_geodesic`). (4) If the distance to `y` has a local minimum
along `f` at `x`, comparing the segment with nearby points of the image gives orthogonality of the
initial velocity to the image of the differential (`ortho`). (5) For a closed image a nearest
point exists because closed balls are compact.
-/

namespace OMA.P_mo_12900_c2
open OMA.S_mo_12900_c2

noncomputable instance instNACG2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup

noncomputable instance instNS2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

section

open Metric Set Filter Topology

namespace Seg

variable {X : Type*} [MetricSpace X]

/-- A length-like property: points at prescribed distance on almost shortest paths. -/
def LS (X : Type*) [MetricSpace X] : Prop :=
  ∀ p q : X, ∀ r : ℝ, 0 ≤ r → r ≤ dist p q → ∀ ε > 0,
    ∃ z, dist p z = r ∧ dist z q ≤ dist p q - r + ε

theorem step_closed (h : LS X) [CompleteSpace X] (p : X) (r : ℝ) (hr : 0 < r)
    (H : ∀ r' < r, IsCompact (closedBall p r')) : IsCompact (closedBall p r) := by
  refine TotallyBounded.isCompact_of_isClosed ?_ isClosed_closedBall
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set δ := min (ε / 4) r with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) hr
  have hδ1 : δ ≤ ε / 4 := min_le_left _ _
  have hδ2 : δ ≤ r := min_le_right _ _
  have hK := H (r - δ) (by linarith)
  obtain ⟨t, htf, ht⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded (ε / 4) (by positivity)
  refine ⟨t, htf, ?_⟩
  intro q hq
  rw [mem_closedBall, dist_comm] at hq
  by_cases hq' : dist p q ≤ r - δ
  · have : q ∈ closedBall p (r - δ) := by rw [mem_closedBall, dist_comm]; exact hq'
    obtain ⟨y, hy, hqy⟩ := mem_iUnion₂.1 (ht this)
    exact mem_iUnion₂.2 ⟨y, hy, ball_subset_ball (by linarith) hqy⟩
  · push Not at hq'
    obtain ⟨z, hz1, hz2⟩ := h p q (r - δ) (by linarith) hq'.le (ε / 4) (by positivity)
    have : z ∈ closedBall p (r - δ) := by rw [mem_closedBall, dist_comm]; exact hz1.le
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht this)
    refine mem_iUnion₂.2 ⟨y, hy, ?_⟩
    rw [mem_ball] at hzy ⊢
    have := dist_triangle q z y
    rw [dist_comm q z] at this
    linarith

theorem step_open (h : LS X) [LocallyCompactSpace X] (p : X) (r : ℝ) (hr : 0 ≤ r)
    (H : IsCompact (closedBall p r)) : ∃ δ > 0, IsCompact (closedBall p (r + δ)) := by
  obtain ⟨K', hK', hsub⟩ := exists_compact_superset H
  obtain ⟨δ, hδ, hth⟩ := H.exists_thickening_subset_open isOpen_interior hsub
  refine ⟨δ / 2, by positivity, hK'.of_isClosed_subset isClosed_closedBall ?_⟩
  intro q hq
  rw [mem_closedBall, dist_comm] at hq
  by_cases hq' : dist p q ≤ r
  · exact interior_subset (hsub (by rw [mem_closedBall, dist_comm]; exact hq'))
  · push Not at hq'
    obtain ⟨z, hz1, hz2⟩ := h p q r hr hq'.le (δ / 4) (by positivity)
    apply interior_subset
    apply hth
    rw [mem_thickening_iff]
    refine ⟨z, by rw [mem_closedBall, dist_comm]; exact hz1.le, ?_⟩
    rw [dist_comm]; linarith

theorem proper_of_LS (h : LS X) [CompleteSpace X] [LocallyCompactSpace X] (p : X) (r : ℝ) :
    IsCompact (closedBall p r) := by
  by_contra hcon
  set S : Set ℝ := {r | 0 ≤ r ∧ ¬ IsCompact (closedBall p r)} with hS
  have hr0 : 0 ≤ r := by
    by_contra hneg
    push Not at hneg
    rw [closedBall_eq_empty.2 hneg] at hcon
    exact hcon isCompact_empty
  have hne : S.Nonempty := ⟨r, hr0, hcon⟩
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1⟩
  set s := sInf S with hs
  have hs0 : 0 ≤ s := le_csInf hne (fun x hx => hx.1)
  have hlt : ∀ r' < s, IsCompact (closedBall p r') := by
    intro r' hr'
    by_cases h0 : 0 ≤ r'
    · by_contra hc
      exact notMem_of_lt_csInf hr' hbdd ⟨h0, hc⟩
    · push Not at h0
      rw [closedBall_eq_empty.2 h0]; exact isCompact_empty
  have hsc : IsCompact (closedBall p s) := by
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0, closedBall_zero]; exact isCompact_singleton
    · exact step_closed h p s h0 hlt
  obtain ⟨δ, hδ, hδc⟩ := step_open h p s hs0 hsc
  obtain ⟨r', hr'S, hr'⟩ := exists_lt_of_csInf_lt hne (show sInf S < s + δ by linarith)
  exact hr'S.2 (hδc.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hr'.le))

theorem exact_point (h : LS X) (hp : ∀ (p : X) (r : ℝ), IsCompact (closedBall p r))
    (a b : X) (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ dist a b) :
    ∃ z, dist a z = r ∧ dist z b = dist a b - r := by
  have hex : ∀ n : ℕ, ∃ z, dist a z = r ∧ dist z b ≤ dist a b - r + 1 / ((n : ℝ) + 1) :=
    fun n => h a b r hr0 hr _ (by positivity)
  choose z hz1 hz2 using hex
  have hmem : ∀ n, z n ∈ closedBall a r := fun n => by
    rw [mem_closedBall, dist_comm]; exact (hz1 n).le
  obtain ⟨w, -, φ, hφ, hlim⟩ := (hp a r).tendsto_subseq hmem
  refine ⟨w, ?_, ?_⟩
  · have : Tendsto (fun n => dist a (z (φ n))) atTop (𝓝 (dist a w)) :=
      (tendsto_const_nhds.dist hlim)
    refine tendsto_nhds_unique this ?_
    simp only [hz1]
    exact tendsto_const_nhds
  · apply le_antisymm
    · have h1 : Tendsto (fun n => dist (z (φ n)) b) atTop (𝓝 (dist w b)) :=
        hlim.dist tendsto_const_nhds
      have h2 : Tendsto (fun n : ℕ => dist a b - r + 1 / (((φ n : ℕ) : ℝ) + 1)) atTop
          (𝓝 (dist a b - r + 0)) := by
        apply Tendsto.add tendsto_const_nhds
        exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      rw [add_zero] at h2
      exact le_of_tendsto_of_tendsto' h1 h2 (fun n => hz2 (φ n))
    · have h1 : dist a w = r := by
        have : Tendsto (fun n => dist a (z (φ n))) atTop (𝓝 (dist a w)) :=
          (tendsto_const_nhds.dist hlim)
        refine tendsto_nhds_unique this ?_
        simp only [hz1]
        exact tendsto_const_nhds
      have := dist_triangle a w b
      linarith

/-- The segment property of a set of points between `p` and `q`. -/
def Phi (p q : X) (S : Set X) : Prop :=
  p ∈ S ∧ q ∈ S ∧ (∀ a ∈ S, dist p a + dist a q = dist p q) ∧
    ∀ a ∈ S, ∀ b ∈ S, dist a b = |dist p a - dist p b|

theorem exists_segment (h : LS X) (hp : ∀ (p : X) (r : ℝ), IsCompact (closedBall p r))
    (p q : X) : ∃ γ : ℝ → X, γ 0 = p ∧ γ 1 = q ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = dist p q * |s - t| := by
  set d := dist p q with hd
  have hd0 : 0 ≤ d := dist_nonneg
  have hbase : Phi p q {p, q} := by
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro a ha
      rcases ha with rfl | rfl <;> simp
    · intro a ha b hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [dist_comm]
  obtain ⟨S, -, hmax⟩ := zorn_subset_nonempty {S | Phi p q S} (by
    intro c hc hchain hne
    refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    obtain ⟨s0, hs0⟩ := hne
    refine ⟨mem_sUnion.2 ⟨s0, hs0, (hc hs0).1⟩, mem_sUnion.2 ⟨s0, hs0, (hc hs0).2.1⟩, ?_, ?_⟩
    · intro a ha
      obtain ⟨s, hs, has⟩ := mem_sUnion.1 ha
      exact (hc hs).2.2.1 a has
    · intro a ha b hb
      obtain ⟨s, hs, has⟩ := mem_sUnion.1 ha
      obtain ⟨s', hs', hbs⟩ := mem_sUnion.1 hb
      rcases hchain.total hs hs' with hle | hle
      · exact (hc hs').2.2.2 a (hle has) b hbs
      · exact (hc hs).2.2.2 a has b (hle hbs)) {p, q} hbase
  have hS : Phi p q S := hmax.prop
  have hmax' : ∀ T, Phi p q T → S ⊆ T → T ⊆ S := fun T hT hST => hmax.le_of_ge hT hST
  -- S is closed
  have hcl : IsClosed S := by
    have hΦ : Phi p q (closure S) := by
      refine ⟨subset_closure hS.1, subset_closure hS.2.1, ?_, ?_⟩
      · have : closure S ⊆ {a | dist p a + dist a q = d} :=
          closure_minimal hS.2.2.1 (isClosed_eq (by fun_prop) continuous_const)
        exact fun a ha => this ha
      · have h1 : ∀ b ∈ S, closure S ⊆ {a | dist a b = |dist p a - dist p b|} := fun b hb =>
          closure_minimal (fun a ha => hS.2.2.2 a ha b hb) (isClosed_eq (by fun_prop) (by fun_prop))
        intro a ha
        have h2 : closure S ⊆ {b | dist a b = |dist p a - dist p b|} :=
          closure_minimal (fun b hb => h1 b hb ha) (isClosed_eq (by fun_prop) (by fun_prop))
        exact fun b hb => h2 hb
    exact closure_subset_iff_isClosed.1 (hmax' _ hΦ subset_closure)
  have hSsub : S ⊆ closedBall p d := by
    intro a ha
    rw [mem_closedBall, dist_comm]
    have := hS.2.2.1 a ha
    have := dist_nonneg (x := a) (y := q)
    linarith
  have hSc : IsCompact S := (hp p d).of_isClosed_subset hcl hSsub
  set I : Set ℝ := (fun a => dist p a) '' S with hI
  have hIc : IsCompact I := hSc.image (by fun_prop)
  have h0I : (0 : ℝ) ∈ I := ⟨p, hS.1, by simp⟩
  have hdI : d ∈ I := ⟨q, hS.2.1, rfl⟩
  have hsurj : ∀ r ∈ Icc (0 : ℝ) d, r ∈ I := by
    intro r hr
    by_contra hrI
    set A := I ∩ Iic r with hA
    set B := I ∩ Ici r with hB
    have hAc : IsCompact A := hIc.inter_right isClosed_Iic
    have hBc : IsCompact B := hIc.inter_right isClosed_Ici
    have hr1 := hAc.sSup_mem ⟨0, h0I, hr.1⟩
    have hr2 := hBc.sInf_mem ⟨d, hdI, hr.2⟩
    set r1 := sSup A
    set r2 := sInf B
    have hr1lt : r1 < r := lt_of_le_of_ne hr1.2 (fun e => hrI (e ▸ hr1.1))
    have hr2gt : r < r2 := lt_of_le_of_ne hr2.2 (fun e => hrI (e ▸ hr2.1))
    obtain ⟨a1, ha1, hda1⟩ := hr1.1
    obtain ⟨a2, ha2, hda2⟩ := hr2.1
    simp only at hda1 hda2
    have hd12 : dist a1 a2 = r2 - r1 := by
      rw [hS.2.2.2 a1 ha1 a2 ha2, hda1, hda2, abs_sub_comm, abs_of_pos (by linarith)]
    obtain ⟨m, hm1, hm2⟩ := exact_point h hp a1 a2 ((r2 - r1) / 2) (by linarith) (by linarith)
    rw [hd12] at hm2
    have hq2 : dist a2 q = d - r2 := by have := hS.2.2.1 a2 ha2; linarith
    have t1 := dist_triangle p a1 m
    have t2 := dist_triangle m a2 q
    have t3 := dist_triangle p m q
    have hpm : dist p m = (r1 + r2) / 2 := by linarith
    have hmq : dist p m + dist m q = d := by linarith
    have hdich : ∀ b ∈ S, dist p b ≤ r1 ∨ r2 ≤ dist p b := by
      intro b hb
      rcases le_total (dist p b) r with hle | hle
      · left; exact le_csSup hAc.bddAbove ⟨⟨b, hb, rfl⟩, hle⟩
      · right; exact csInf_le hBc.bddBelow ⟨⟨b, hb, rfl⟩, hle⟩
    have hbm : ∀ b ∈ S, dist b m = |dist p b - dist p m| := by
      intro b hb
      rcases hdich b hb with hle | hle
      · have e1 : dist b a1 = r1 - dist p b := by
          rw [hS.2.2.2 b hb a1 ha1, hda1, abs_sub_comm, abs_of_nonneg (by linarith)]
        have u1 := dist_triangle b a1 m
        have u2 := dist_triangle p b m
        rw [hpm, abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have e1 : dist b a2 = dist p b - r2 := by
          rw [hS.2.2.2 b hb a2 ha2, hda2, abs_of_nonneg (by linarith)]
        have u1 := dist_triangle b a2 m
        have u2 := dist_triangle p m b
        rw [dist_comm a2 m] at u1
        rw [dist_comm m b] at u2
        rw [hpm, abs_of_nonneg (by linarith)]
        linarith
    have hΦ : Phi p q (insert m S) := by
      refine ⟨mem_insert_of_mem _ hS.1, mem_insert_of_mem _ hS.2.1, ?_, ?_⟩
      · intro a ha
        rcases ha with rfl | ha
        · exact hmq
        · exact hS.2.2.1 a ha
      · intro a ha b hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · simp
        · rw [dist_comm, hbm b hb, abs_sub_comm]
        · exact hbm a ha
        · exact hS.2.2.2 a ha b hb
    have hmS : m ∈ S := hmax' _ hΦ (subset_insert _ _) (mem_insert _ _)
    rcases hdich m hmS with hle | hle <;> rw [hpm] at hle <;> linarith
  have hch : ∀ t : ℝ, ∃ a, t * d ∈ Icc (0 : ℝ) d → a ∈ S ∧ dist p a = t * d := by
    intro t
    by_cases ht : t * d ∈ Icc (0 : ℝ) d
    · obtain ⟨a, ha, hda⟩ := hsurj _ ht
      exact ⟨a, fun _ => ⟨ha, hda⟩⟩
    · exact ⟨p, fun h => absurd h ht⟩
  choose γ hγ using hch
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, t * d ∈ Icc (0 : ℝ) d := fun t ht =>
    ⟨mul_nonneg ht.1 hd0, by nlinarith [ht.2]⟩
  refine ⟨γ, ?_, ?_, ?_⟩
  · have := (hγ 0 (hin 0 (by simp))).2
    rw [zero_mul, dist_eq_zero] at this
    exact this.symm
  · have h1 := hγ 1 (hin 1 (by simp))
    have h2 := hS.2.2.1 _ h1.1
    rw [h1.2, one_mul] at h2
    have : dist (γ 1) q = 0 := by linarith
    exact dist_eq_zero.1 this
  · intro s hs t ht
    have h1 := hγ s (hin s hs)
    have h2 := hγ t (hin t ht)
    rw [hS.2.2.2 _ h1.1 _ h2.1, h1.2, h2.2, ← sub_mul, abs_mul, abs_of_nonneg hd0, mul_comm]

end Seg

end

section

open Set Filter Metric
open scoped Topology

namespace Aff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Difference quotient. -/
noncomputable def q (c : ℝ → F) (s t : ℝ) : F := (t - s)⁻¹ • (c t - c s)

/-- The almost-affine hypothesis. -/
def Hyp (c : ℝ → F) (a b K T0 : ℝ) : Prop :=
  ∀ s m t, a ≤ s → s ≤ m → m ≤ t → t ≤ b → s < t → t - s ≤ T0 →
    ‖(c m - c s) - ((m - s) / (t - s)) • (c t - c s)‖ ≤ K * (t - s) * Real.sqrt (t - s)

variable {c : ℝ → F} {a b K T0 : ℝ}

lemma l1 (H : Hyp c a b K T0) {s m t : ℝ} (has : a ≤ s) (hsm : s < m) (hmt : m ≤ t) (htb : t ≤ b)
    (hT : t - s ≤ T0) : ‖q c s m - q c s t‖ ≤ K * (t - s) * Real.sqrt (t - s) / (m - s) := by
  have hst : s < t := lt_of_lt_of_le hsm hmt
  have h := H s m t has hsm.le hmt htb hst hT
  have hms : 0 < m - s := by linarith
  have hts : 0 < t - s := by linarith
  have e : q c s m - q c s t = (m - s)⁻¹ • ((c m - c s) - ((m - s) / (t - s)) • (c t - c s)) := by
    unfold q
    match_scalars <;> field_simp <;> ring
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hms),
    div_eq_inv_mul (K * (t - s) * Real.sqrt (t - s))]
  exact mul_le_mul_of_nonneg_left h (inv_pos.2 hms).le

lemma l2 (H : Hyp c a b K T0) {s m t : ℝ} (has : a ≤ s) (hsm : s ≤ m) (hmt : m < t) (htb : t ≤ b)
    (hT : t - s ≤ T0) : ‖q c m t - q c s t‖ ≤ K * (t - s) * Real.sqrt (t - s) / (t - m) := by
  have hst : s < t := lt_of_le_of_lt hsm hmt
  have h := H s m t has hsm hmt.le htb hst hT
  have htm : 0 < t - m := by linarith
  have hts : 0 < t - s := by linarith
  have e : q c m t - q c s t =
      -((t - m)⁻¹ • ((c m - c s) - ((m - s) / (t - s)) • (c t - c s))) := by
    unfold q
    match_scalars <;> field_simp <;> ring
  rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htm),
    div_eq_inv_mul (K * (t - s) * Real.sqrt (t - s))]
  exact mul_le_mul_of_nonneg_left h (inv_pos.2 htm).le

lemma l3 (H : Hyp c a b K T0) (hK : 0 ≤ K) {s s' t' t : ℝ} (has : a ≤ s) (hss : s ≤ s')
    (hst : s' < t') (htt : t' ≤ t) (htb : t ≤ b) (hT : t - s ≤ T0) (hhalf : t - s ≤ 2 * (t' - s')) :
    ‖q c s t - q c s' t'‖ ≤ 4 * K * Real.sqrt (t - s) := by
  have h1 := l1 H has (lt_of_le_of_lt hss hst) htt htb hT
  have h2 := l2 H has hss hst (htt.trans htb) (by linarith : t' - s ≤ T0)
  have hτ : 0 < t - s := by linarith
  have hτ' : 0 < t' - s' := by linarith
  have hsq := Real.sqrt_nonneg (t - s)
  have b1 : K * (t - s) * Real.sqrt (t - s) / (t' - s) ≤ 2 * K * Real.sqrt (t - s) := by
    rw [div_le_iff₀ (by linarith)]
    have : K * Real.sqrt (t - s) * (t - s) ≤ K * Real.sqrt (t - s) * (2 * (t' - s)) := by
      gcongr; linarith
    nlinarith
  have b2 : K * (t' - s) * Real.sqrt (t' - s) / (t' - s') ≤ 2 * K * Real.sqrt (t - s) := by
    rw [div_le_iff₀ hτ']
    have hs2 : Real.sqrt (t' - s) ≤ Real.sqrt (t - s) := Real.sqrt_le_sqrt (by linarith)
    have hx : K * (t' - s) * Real.sqrt (t' - s) ≤ K * (t - s) * Real.sqrt (t - s) := by
      gcongr
    have : K * Real.sqrt (t - s) * (t - s) ≤ K * Real.sqrt (t - s) * (2 * (t' - s')) := by
      gcongr
    nlinarith
  calc ‖q c s t - q c s' t'‖ = ‖(q c s t' - q c s t) + (q c s' t' - q c s t')‖ := by
        rw [← norm_neg]; congr 1; abel
    _ ≤ ‖q c s t' - q c s t‖ + ‖q c s' t' - q c s t'‖ := norm_add_le _ _
    _ ≤ _ := by linarith

lemma sqrt_half (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x / 2) ≤ 5 / 7 * Real.sqrt x := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hx]
  linarith

lemma l4 (H : Hyp c a b K T0) (hK : 0 ≤ K) (n : ℕ) : ∀ {s s' t' t : ℝ}, a ≤ s → s ≤ s' →
    s' < t' → t' ≤ t → t ≤ b → t - s ≤ T0 → t - s ≤ 2 ^ n * (t' - s') →
    ‖q c s t - q c s' t'‖ ≤ 14 * K * Real.sqrt (t - s) := by
  induction n with
  | zero =>
    intro s s' t' t has hss hst htt htb hT hn
    have hsq := Real.sqrt_nonneg (t - s)
    refine (l3 H hK has hss hst htt htb hT (by simpa using by linarith)).trans ?_
    nlinarith
  | succ n ih =>
    intro s s' t' t has hss hst htt htb hT hn
    have hsq := Real.sqrt_nonneg (t - s)
    by_cases hc : t - s ≤ 2 * (t' - s')
    · refine (l3 H hK has hss hst htt htb hT hc).trans ?_
      nlinarith
    · push Not at hc
      have hτ : 0 < t - s := by linarith
      set lm := (t - s) / 2 / ((t - s) - (t' - s')) with hlm
      have hden : 0 < (t - s) - (t' - s') := by linarith
      have hlm0 : 0 < lm := by positivity
      have hlm1 : lm < 1 := by
        rw [hlm, div_lt_one hden]; linarith
      set s1 := s + lm * (s' - s) with hs1
      set t1 := t - lm * (t - t') with ht1
      have hlen : t1 - s1 = (t - s) / 2 := by
        have : lm * ((t - s) - (t' - s')) = (t - s) / 2 := by
          rw [hlm]; field_simp
        rw [hs1, ht1]; linarith
      have e1 : s ≤ s1 := by rw [hs1]; nlinarith
      have e2 : s1 ≤ s' := by rw [hs1]; nlinarith
      have e3 : t' ≤ t1 := by rw [ht1]; nlinarith
      have e4 : t1 ≤ t := by rw [ht1]; nlinarith
      have e5 : s1 < t1 := by linarith
      have A := l3 H hK has e1 e5 e4 htb hT (by linarith)
      have B := ih (has.trans e1) e2 hst e3 (e4.trans htb) (by linarith : t1 - s1 ≤ T0)
        (by rw [hlen]; rw [pow_succ] at hn; linarith)
      rw [hlen] at B
      have hh := sqrt_half (t - s) hτ.le
      have B' : 14 * K * Real.sqrt ((t - s) / 2) ≤ 10 * K * Real.sqrt (t - s) := by
        have := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ 14 * K)
        linarith
      calc ‖q c s t - q c s' t'‖ = ‖(q c s t - q c s1 t1) + (q c s1 t1 - q c s' t')‖ := by
            congr 1; abel
        _ ≤ ‖q c s t - q c s1 t1‖ + ‖q c s1 t1 - q c s' t'‖ := norm_add_le _ _
        _ ≤ _ := by linarith

lemma l5 (H : Hyp c a b K T0) (hK : 0 ≤ K) {s s' t' t : ℝ} (has : a ≤ s) (hss : s ≤ s')
    (hst : s' < t') (htt : t' ≤ t) (htb : t ≤ b) (hT : t - s ≤ T0) :
    ‖q c s t - q c s' t'‖ ≤ 14 * K * Real.sqrt (t - s) := by
  have hτ' : 0 < t' - s' := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((t - s) / (t' - s')) (one_lt_two (α := ℝ))
  refine l4 H hK n has hss hst htt htb hT ?_
  rw [div_lt_iff₀ hτ'] at hn
  exact hn.le

/-- Two intervals with a common point. -/
lemma l6 (H : Hyp c a b K T0) (hK : 0 ≤ K) {s1 t1 s2 t2 x : ℝ} (h1a : a ≤ s1) (h1b : t1 ≤ b)
    (h2a : a ≤ s2) (h2b : t2 ≤ b) (h1 : s1 < t1) (h2 : s2 < t2) (hx1 : x ∈ Icc s1 t1)
    (hx2 : x ∈ Icc s2 t2) (hT : (t1 - s1) + (t2 - s2) ≤ T0) :
    ‖q c s1 t1 - q c s2 t2‖ ≤ 28 * K * Real.sqrt ((t1 - s1) + (t2 - s2)) := by
  set s := min s1 s2
  set t := max t1 t2
  have hs1 : s ≤ s1 := min_le_left _ _
  have hs2 : s ≤ s2 := min_le_right _ _
  have ht1 : t1 ≤ t := le_max_left _ _
  have ht2 : t2 ≤ t := le_max_right _ _
  have has : a ≤ s := le_min h1a h2a
  have htb : t ≤ b := max_le h1b h2b
  have hlen : t - s ≤ (t1 - s1) + (t2 - s2) := by
    have hs : s = s1 ∨ s = s2 := min_choice s1 s2
    have ht : t = t1 ∨ t = t2 := max_choice t1 t2
    rcases hs with hs | hs <;> rcases ht with ht | ht <;> rw [hs, ht] <;>
      linarith [hx1.1, hx1.2, hx2.1, hx2.2]
  have A := l5 H hK has hs1 h1 ht1 htb (hlen.trans hT)
  have B := l5 H hK has hs2 h2 ht2 htb (hlen.trans hT)
  have hsq : Real.sqrt (t - s) ≤ Real.sqrt ((t1 - s1) + (t2 - s2)) := Real.sqrt_le_sqrt hlen
  have hsq' := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 14 * K)
  calc ‖q c s1 t1 - q c s2 t2‖ = ‖(q c s t - q c s2 t2) - (q c s t - q c s1 t1)‖ := by
        congr 1; abel
    _ ≤ ‖q c s t - q c s2 t2‖ + ‖q c s t - q c s1 t1‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

end Aff

end

section

open Set Filter Metric
open scoped Topology

namespace Aff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {c : ℝ → F} {a b K T0 : ℝ}

theorem aff (H : Hyp c a b K T0) (hK : 0 ≤ K) (hT : 0 < T0) (hab : a < b) :
    ∃ v : ℝ → F, ContinuousOn v (Icc a b) ∧
      ∀ x ∈ Icc a b, HasDerivWithinAt c (v x) (Icc a b) x := by
  set h0 := min T0 (b - a) / 4 with hh0
  have hh0pos : 0 < h0 := by
    have : 0 < min T0 (b - a) := lt_min hT (by linarith)
    positivity
  have hh0T : 4 * h0 ≤ T0 := by
    have := min_le_left T0 (b - a); rw [hh0]; linarith
  have hh0ab : 4 * h0 ≤ b - a := by
    have := min_le_right T0 (b - a); rw [hh0]; linarith
  set hn : ℕ → ℝ := fun n => h0 / 2 ^ n with hhn
  have hnpos : ∀ n, 0 < hn n := fun n => by positivity
  have hnle : ∀ n, hn n ≤ h0 := fun n => by
    rw [hhn]; exact div_le_self hh0pos.le (one_le_pow₀ (by norm_num))
  have hnmono : ∀ {N n : ℕ}, N ≤ n → hn n ≤ hn N := fun {N n} h => by
    rw [hhn]
    exact div_le_div_of_nonneg_left hh0pos.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) h)
  have hntend : Tendsto hn atTop (𝓝 0) := by
    rw [hhn]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  set u : ℝ → ℕ → F := fun x n =>
    if x + h0 ≤ b then q c x (x + hn n) else q c (x - hn n) x with hu
  -- the n-th interval at x
  have hint : ∀ x ∈ Icc a b, ∀ n, ∃ s t, u x n = q c s t ∧ a ≤ s ∧ t ≤ b ∧ s < t ∧
      x ∈ Icc s t ∧ t - s = hn n ∧ (∀ N, N ≤ n → ∃ s0 t0, u x N = q c s0 t0 ∧ s0 ≤ s ∧ t ≤ t0 ∧
        a ≤ s0 ∧ t0 ≤ b ∧ t0 - s0 = hn N) := by
    intro x hx n
    by_cases hc : x + h0 ≤ b
    · refine ⟨x, x + hn n, by simp [hu, hc], hx.1, by linarith [hnle n], by linarith [hnpos n],
        ⟨le_rfl, by linarith [hnpos n]⟩, by ring, fun N hN => ?_⟩
      exact ⟨x, x + hn N, by simp [hu, hc], le_rfl, by linarith [hnmono hN], hx.1,
        by linarith [hnle N], by ring⟩
    · push Not at hc
      refine ⟨x - hn n, x, by simp [hu, not_le.2 hc], by linarith [hnle n, hx.2], hx.2,
        by linarith [hnpos n], ⟨by linarith [hnpos n], le_rfl⟩, by ring, fun N hN => ?_⟩
      exact ⟨x - hn N, x, by simp [hu, not_le.2 hc], by linarith [hnmono hN], le_rfl,
        by linarith [hnle N, hx.2], hx.2, by ring⟩
  have key1 : ∀ x ∈ Icc a b, ∀ N n, N ≤ n → ‖u x N - u x n‖ ≤ 14 * K * Real.sqrt (hn N) := by
    intro x hx N n hNn
    obtain ⟨s, t, hq, has, htb, hst, hxm, hlen, hN⟩ := hint x hx n
    obtain ⟨s0, t0, hq0, hs0, ht0, has0, ht0b, hlen0⟩ := hN N hNn
    rw [hq, hq0]
    have := l5 H hK has0 hs0 hst ht0 ht0b (by rw [hlen0]; linarith [hnle N])
    rwa [hlen0] at this
  have hsqt : Tendsto (fun N => 28 * K * Real.sqrt (hn N)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => Real.sqrt (hn N)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hntend
    rw [Real.sqrt_zero] at h1
    simpa using h1.const_mul (28 * K)
  have hcau : ∀ x ∈ Icc a b, CauchySeq (u x) := by
    intro x hx
    refine cauchySeq_of_le_tendsto_0 (fun N => 28 * K * Real.sqrt (hn N)) ?_ hsqt
    intro n m N hn' hm'
    rw [dist_eq_norm]
    have h1 := key1 x hx N n hn'
    have h2 := key1 x hx N m hm'
    calc ‖u x n - u x m‖ = ‖(u x N - u x m) - (u x N - u x n)‖ := by congr 1; abel
      _ ≤ ‖u x N - u x m‖ + ‖u x N - u x n‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hlim : ∀ x, ∃ l, x ∈ Icc a b → Tendsto (u x) atTop (𝓝 l) := by
    intro x
    by_cases hx : x ∈ Icc a b
    · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hcau x hx)
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose v hv using hlim
  have key2 : ∀ x ∈ Icc a b, ∀ s t, a ≤ s → t ≤ b → s < t → x ∈ Icc s t → 2 * (t - s) ≤ T0 →
      ‖q c s t - v x‖ ≤ 28 * K * Real.sqrt (2 * (t - s)) := by
    intro x hx s t has htb hst hxm hT2
    have ht : Tendsto (fun n => ‖q c s t - u x n‖) atTop (𝓝 ‖q c s t - v x‖) :=
      (tendsto_const_nhds.sub (hv x hx)).norm
    have hev : ∀ᶠ n in atTop, hn n ≤ t - s :=
      hntend.eventually (Iic_mem_nhds (by linarith))
    refine le_of_tendsto ht (hev.mono (fun n hnn => ?_))
    obtain ⟨s', t', hq, has', htb', hst', hxm', hlen, -⟩ := hint x hx n
    rw [hq]
    have := l6 H hK has htb has' htb' hst hst' hxm hxm' (by rw [hlen]; linarith)
    rw [hlen] at this
    refine this.trans ?_
    have : Real.sqrt (t - s + hn n) ≤ Real.sqrt (2 * (t - s)) :=
      Real.sqrt_le_sqrt (by linarith)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  -- bound for the increment
  have key3 : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, 2 * |y - x| ≤ T0 →
      ‖c y - c x - (y - x) • v x‖ ≤ |y - x| * (28 * K * Real.sqrt (2 * |y - x|)) := by
    intro x hx y hy hT2
    rcases lt_trichotomy y x with hlt | heq | hgt
    · have habs : |y - x| = x - y := by rw [abs_of_neg (by linarith)]; ring
      rw [habs] at hT2 ⊢
      have h := key2 x hx y x hy.1 hx.2 hlt ⟨hlt.le, le_rfl⟩ hT2
      have e : c y - c x - (y - x) • v x = (y - x) • (q c y x - v x) := by
        unfold q
        rw [smul_sub, smul_smul]
        have : (y - x) * (x - y)⁻¹ = -1 := by
          have : x - y ≠ 0 := by linarith
          field_simp
          ring
        rw [this]; simp
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)]
      have : -(y - x) = x - y := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h (by linarith)
    · subst heq; simp
    · have habs : |y - x| = y - x := abs_of_pos (by linarith)
      rw [habs] at hT2 ⊢
      have h := key2 x hx x y hx.1 hy.2 hgt ⟨le_rfl, hgt.le⟩ hT2
      have e : c y - c x - (y - x) • v x = (y - x) • (q c x y - v x) := by
        unfold q
        rw [smul_sub, smul_smul]
        have : (y - x) * (y - x)⁻¹ = 1 := by
          have : y - x ≠ 0 := by linarith
          field_simp
        rw [this]; simp
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_left h (by linarith)
  -- a modulus
  have hmod : ∀ ε > 0, ∃ δ > 0, 2 * δ ≤ T0 ∧ 28 * K * Real.sqrt (2 * δ) ≤ ε := by
    intro ε hε
    refine ⟨min (T0 / 2) (ε ^ 2 / (2 * (28 * K + 1) ^ 2)), lt_min (by positivity) (by positivity),
      by have := min_le_left (T0 / 2) (ε ^ 2 / (2 * (28 * K + 1) ^ 2)); linarith, ?_⟩
    have h1 : 2 * min (T0 / 2) (ε ^ 2 / (2 * (28 * K + 1) ^ 2)) ≤ (ε / (28 * K + 1)) ^ 2 := by
      have := min_le_right (T0 / 2) (ε ^ 2 / (2 * (28 * K + 1) ^ 2))
      have e : (ε / (28 * K + 1)) ^ 2 = 2 * (ε ^ 2 / (2 * (28 * K + 1) ^ 2)) := by
        field_simp
      rw [e]; linarith
    have h2 : Real.sqrt (2 * min (T0 / 2) (ε ^ 2 / (2 * (28 * K + 1) ^ 2))) ≤ ε / (28 * K + 1) :=
      Real.sqrt_le_iff.2 ⟨by positivity, h1⟩
    calc 28 * K * Real.sqrt (2 * min (T0 / 2) (ε ^ 2 / (2 * (28 * K + 1) ^ 2)))
        ≤ 28 * K * (ε / (28 * K + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ε * (28 * K / (28 * K + 1)) := by ring
      _ ≤ ε * 1 := by
        apply mul_le_mul_of_nonneg_left _ hε.le
        rw [div_le_one (by positivity)]; linarith
      _ = ε := mul_one ε
  refine ⟨v, ?_, ?_⟩
  · -- continuity of v
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨δ, hδ, hδT, hδε⟩ := hmod (ε / 4) (by positivity)
    refine ⟨δ, hδ, fun y hy hyx => ?_⟩
    rw [dist_eq_norm]
    rw [Real.dist_eq] at hyx
    rcases eq_or_ne y x with rfl | hne
    · simpa using hε
    have hpos : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hne)
    set s := min x y
    set t := max x y
    have hst : s < t := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le h (le_max_left _ _))
      · exact lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le h (le_max_right _ _))
    have hts : t - s = |y - x| := by
      rcases le_total x y with h | h
      · rw [show s = x from min_eq_left h, show t = y from max_eq_right h, abs_of_nonneg (by linarith)]
      · rw [show s = y from min_eq_right h, show t = x from max_eq_left h, abs_of_nonpos (by linarith)]
        ring
    have has : a ≤ s := le_min hx.1 hy.1
    have htb : t ≤ b := max_le hx.2 hy.2
    have hT2 : 2 * (t - s) ≤ T0 := by rw [hts]; linarith
    have h1 := key2 x hx s t has htb hst ⟨min_le_left _ _, le_max_left _ _⟩ hT2
    have h2 := key2 y hy s t has htb hst ⟨min_le_right _ _, le_max_right _ _⟩ hT2
    have hsq : 28 * K * Real.sqrt (2 * (t - s)) ≤ ε / 4 := by
      refine le_trans ?_ hδε
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.sqrt_le_sqrt (by rw [hts]; linarith)
    calc ‖v y - v x‖ = ‖(q c s t - v x) - (q c s t - v y)‖ := by congr 1; abel
      _ ≤ ‖q c s t - v x‖ + ‖q c s t - v y‖ := norm_sub_le _ _
      _ < ε := by linarith
  · intro x hx
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδT, hδε⟩ := hmod ε hε
    have hmem : Icc a b ∩ ball x δ ∈ 𝓝[Icc a b] x :=
      inter_mem_nhdsWithin _ (ball_mem_nhds x hδ)
    filter_upwards [hmem] with y hy
    have hyx : |y - x| < δ := by
      have := mem_ball.1 hy.2; rwa [Real.dist_eq] at this
    have h := key3 x hx y hy.1 (by linarith)
    refine h.trans ?_
    rw [Real.norm_eq_abs, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    refine le_trans ?_ hδε
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.sqrt_le_sqrt (by linarith)

end Aff

end

section

open Set Filter MeasureTheory Metric
open scoped Topology Interval

namespace FV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option synthInstance.maxHeartbeats 400000 in
/-- Differentiation of the energy of a varied curve under the integral sign. -/
theorem fv {U : Set E} (hU : IsOpen U) {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hG : ContDiffOn ℝ 1 G U)
    {c v ψ ψd : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn c (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hψ : ContinuousOn ψ (Icc a b)) (hψd : ContinuousOn ψd (Icc a b))
    {δ : ℝ} (hδ : 0 < δ) (hmem : ∀ ε : ℝ, |ε| ≤ δ → ∀ t ∈ Icc a b, c t + ε • ψ t ∈ U) :
    HasDerivAt (fun ε : ℝ => ∫ t in a..b, G (c t + ε • ψ t) (v t + ε • ψd t) (v t + ε • ψd t))
      (∫ t in a..b, (fderiv ℝ G (c t) (ψ t) (v t) (v t) + G (c t) (ψd t) (v t)
        + G (c t) (v t) (ψd t))) 0 := by
  set K : Set (ℝ × ℝ) := closedBall (0 : ℝ) δ ×ˢ Icc a b with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hK1 : ∀ z ∈ K, |z.1| ≤ δ := fun z hz => by
    have := hz.1; rwa [mem_closedBall, Real.dist_eq, sub_zero] at this
  have c2 : ContinuousOn (fun z : ℝ × ℝ => c z.2) K := hc.comp continuousOn_snd (fun z hz => hz.2)
  have v2 : ContinuousOn (fun z : ℝ × ℝ => v z.2) K := hv.comp continuousOn_snd (fun z hz => hz.2)
  have ψ2 : ContinuousOn (fun z : ℝ × ℝ => ψ z.2) K := hψ.comp continuousOn_snd (fun z hz => hz.2)
  have ψd2 : ContinuousOn (fun z : ℝ × ℝ => ψd z.2) K :=
    hψd.comp continuousOn_snd (fun z hz => hz.2)
  have hpt : ContinuousOn (fun z : ℝ × ℝ => c z.2 + z.1 • ψ z.2) K :=
    c2.add (continuousOn_fst.smul ψ2)
  have hu : ContinuousOn (fun z : ℝ × ℝ => v z.2 + z.1 • ψd z.2) K :=
    v2.add (continuousOn_fst.smul ψd2)
  have hmaps : MapsTo (fun z : ℝ × ℝ => c z.2 + z.1 • ψ z.2) K U :=
    fun z hz => hmem z.1 (hK1 z hz) z.2 hz.2
  have hG1 : ContinuousOn (fun z : ℝ × ℝ => G (c z.2 + z.1 • ψ z.2)) K :=
    hG.continuousOn.comp hpt hmaps
  have hdG : ContinuousOn (fun z : ℝ × ℝ => fderiv ℝ G (c z.2 + z.1 • ψ z.2)) K :=
    (hG.continuousOn_fderiv_of_isOpen hU le_rfl).comp hpt hmaps
  set F : ℝ → ℝ → ℝ := fun ε t => G (c t + ε • ψ t) (v t + ε • ψd t) (v t + ε • ψd t) with hF
  set F' : ℝ → ℝ → ℝ := fun ε t =>
    fderiv ℝ G (c t + ε • ψ t) (ψ t) (v t + ε • ψd t) (v t + ε • ψd t)
      + G (c t + ε • ψ t) (ψd t) (v t + ε • ψd t) + G (c t + ε • ψ t) (v t + ε • ψd t) (ψd t)
    with hF'
  have hΦ : ContinuousOn (fun z : ℝ × ℝ => F z.1 z.2) K := (hG1.clm_apply hu).clm_apply hu
  have hΦ' : ContinuousOn (fun z : ℝ × ℝ => F' z.1 z.2) K :=
    ((((hdG.clm_apply ψ2).clm_apply hu).clm_apply hu).add ((hG1.clm_apply ψd2).clm_apply hu)).add
      ((hG1.clm_apply hu).clm_apply ψd2)
  have slice : ∀ {Φ : ℝ × ℝ → ℝ}, ContinuousOn Φ K → ∀ ε : ℝ, |ε| ≤ δ →
      ContinuousOn (fun t => Φ (ε, t)) (Icc a b) := by
    intro Φ hΦ ε hε
    refine hΦ.comp (by fun_prop) (fun t ht => ⟨?_, ht⟩)
    rw [mem_closedBall, Real.dist_eq, sub_zero]; exact hε
  obtain ⟨Cb, hCb⟩ := hKc.exists_bound_of_continuousOn hΦ'
  have hIoc : Ι a b = Ioc a b := uIoc_of_le hab
  have hmeas : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc a b) →
      AEStronglyMeasurable f (volume.restrict (Ι a b)) := by
    intro f hf
    rw [hIoc]
    exact (hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hint : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc a b) → IntervalIntegrable f volume a b := by
    intro f hf
    exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (x₀ := (0 : ℝ)) (a := a) (b := b) (bound := fun _ => Cb)
    (s := ball (0 : ℝ) δ) (ball_mem_nhds _ hδ)
    (by
      filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with ε hε
      have hε' : |ε| ≤ δ := by
        rw [mem_ball, Real.dist_eq, sub_zero] at hε; exact hε.le
      exact hmeas (slice hΦ ε hε'))
    (hint (slice hΦ 0 (by simpa using hδ.le)))
    (hmeas (slice hΦ' 0 (by simpa using hδ.le)))
    (by
      refine Eventually.of_forall (fun t ht ε hε => ?_)
      rw [hIoc] at ht
      have hε' : |ε| ≤ δ := by
        rw [mem_ball, Real.dist_eq, sub_zero] at hε; exact hε.le
      exact hCb (ε, t) ⟨by rw [mem_closedBall, Real.dist_eq, sub_zero]; exact hε',
        Ioc_subset_Icc_self ht⟩)
    intervalIntegrable_const
    (by
      refine Eventually.of_forall (fun t ht ε hε => ?_)
      rw [hIoc] at ht
      have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
      have hε' : |ε| ≤ δ := by
        rw [mem_ball, Real.dist_eq, sub_zero] at hε; exact hε.le
      have hptU : c t + ε • ψ t ∈ U := hmem ε hε' t ht'
      have hGd : HasFDerivAt G (fderiv ℝ G (c t + ε • ψ t)) (c t + ε • ψ t) :=
        ((hG.contDiffAt (hU.mem_nhds hptU)).differentiableAt (by norm_num)).hasFDerivAt
      have hp : HasDerivAt (fun ε : ℝ => c t + ε • ψ t) (ψ t) ε := by
        simpa using ((hasDerivAt_id ε).smul_const (ψ t)).const_add (c t)
      have hud : HasDerivAt (fun ε : ℝ => v t + ε • ψd t) (ψd t) ε := by
        simpa using ((hasDerivAt_id ε).smul_const (ψd t)).const_add (v t)
      have h1 : HasDerivAt (fun ε : ℝ => G (c t + ε • ψ t))
          (fderiv ℝ G (c t + ε • ψ t) (ψ t)) ε :=
        hGd.comp_hasDerivAt (f := fun ε : ℝ => c t + ε • ψ t) ε hp
      have h2 := (h1.clm_apply hud).clm_apply hud
      exact h2)
  have e : ∫ t in a..b, F' 0 t = ∫ t in a..b, (fderiv ℝ G (c t) (ψ t) (v t) (v t)
      + G (c t) (ψd t) (v t) + G (c t) (v t) (ψd t)) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp [hF']
  rw [← e]
  exact hdom.2

end FV

end

section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace DBR

noncomputable def clamp (a b t : ℝ) : ℝ := max a (min b t)

lemma clamp_cont (a b : ℝ) : Continuous (clamp a b) := by unfold clamp; fun_prop

lemma clamp_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : clamp a b t ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

lemma clamp_eq {a b t : ℝ} (ht : t ∈ Icc a b) : clamp a b t = t := by
  unfold clamp; rw [min_eq_right ht.2, max_eq_right ht.1]

lemma cont_ext {X : Type*} [TopologicalSpace X] {f : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : Continuous (fun t => f (clamp a b t)) :=
  hf.comp_continuous (clamp_cont a b) (clamp_mem hab)

/-- The lemma of du Bois-Reymond, in the form used for the geodesic equation. -/
theorem dbr {A B : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hA : ContinuousOn A (Icc a b))
    (hB : ContinuousOn B (Icc a b))
    (H : ∀ h h' : ℝ → ℝ, Continuous h' → (∀ t, HasDerivAt h (h' t) t) → h a = 0 → h b = 0 →
      ∫ t in a..b, (h t * A t + 2 * h' t * B t) = 0) :
    ∀ t ∈ Icc a b, HasDerivWithinAt B (A t / 2) (Icc a b) t := by
  set A' : ℝ → ℝ := fun t => A (clamp a b t) with hA'd
  set B' : ℝ → ℝ := fun t => B (clamp a b t) with hB'd
  have hA' : Continuous A' := cont_ext hab.le hA
  have hB' : Continuous B' := cont_ext hab.le hB
  set P : ℝ → ℝ := fun t => ∫ s in a..t, A' s with hPd
  have hP : ∀ t, HasDerivAt P (A' t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hA'.intervalIntegrable _ _)
      (hA'.stronglyMeasurableAtFilter _ _) hA'.continuousAt
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun t => (hP t).continuousAt
  set F : ℝ → ℝ := fun t => 2 * B' t - P t with hFd
  have hF : Continuous F := (continuous_const.mul hB').sub hPc
  set m : ℝ := (∫ t in a..b, F t) / (b - a) with hm
  have hFm : Continuous (fun t => F t - m) := hF.sub continuous_const
  set h : ℝ → ℝ := fun t => ∫ s in a..t, (F s - m) with hhd
  have hh : ∀ t, HasDerivAt h (F t - m) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hFm.intervalIntegrable _ _)
      (hFm.stronglyMeasurableAtFilter _ _) hFm.continuousAt
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun t => (hh t).continuousAt
  have hha : h a = 0 := by simp [hhd]
  have hhb : h b = 0 := by
    simp only [hhd]
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, hm, smul_eq_mul]
    have : b - a ≠ 0 := by linarith
    field_simp
    ring
  have key := H h (fun t => F t - m) hFm hh hha hhb
  have e1 : ∫ t in a..b, (h t * A t + 2 * (F t - m) * B t) =
      ∫ t in a..b, (h t * A' t + 2 * (F t - m) * B' t) :=
    intervalIntegral.integral_congr (fun t ht => by
      rw [uIcc_of_le hab.le] at ht
      simp only [hA'd, hB'd, clamp_eq ht])
  rw [e1] at key
  have ibp : ∫ t in a..b, h t * A' t = h b * P b - h a * P a - ∫ t in a..b, (F t - m) * P t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hh x) (fun x _ => hP x)
      (hFm.intervalIntegrable _ _) (hA'.intervalIntegrable _ _)
  rw [hha, hhb] at ibp
  have c1 : Continuous (fun t => h t * A' t) := hhc.mul hA'
  have c2 : Continuous (fun t => 2 * (F t - m) * B' t) := (continuous_const.mul hFm).mul hB'
  have c3 : Continuous (fun t => (F t - m) * P t) := hFm.mul hPc
  have c4 : Continuous (fun t => m * (F t - m)) := continuous_const.mul hFm
  have hsq : ∫ t in a..b, (F t - m) ^ 2 = 0 := by
    have e2 : ∀ t, (F t - m) ^ 2 =
        (h t * A' t + 2 * (F t - m) * B' t) - h t * A' t - (F t - m) * P t - m * (F t - m) := by
      intro t; simp only [hFd]; ring
    simp_rw [e2]
    have c12 : Continuous (fun t => h t * A' t + 2 * (F t - m) * B' t) := c1.add c2
    have c121 : Continuous (fun t => h t * A' t + 2 * (F t - m) * B' t - h t * A' t) :=
      c12.sub c1
    have c1213 : Continuous
        (fun t => h t * A' t + 2 * (F t - m) * B' t - h t * A' t - (F t - m) * P t) :=
      c121.sub c3
    rw [intervalIntegral.integral_sub (c1213.intervalIntegrable _ _)
        (c4.intervalIntegrable _ _),
      intervalIntegral.integral_sub (c121.intervalIntegrable _ _)
        (c3.intervalIntegrable _ _),
      intervalIntegral.integral_sub (c12.intervalIntegrable _ _)
        (c1.intervalIntegrable _ _), key, ibp, intervalIntegral.integral_const_mul]
    have : ∫ t in a..b, (F t - m) = 0 := hhb
    rw [this]; ring
  have csq : Continuous (fun t => (F t - m) ^ 2) := hFm.pow 2
  have h0 : (fun t => (F t - m) ^ 2) =ᵐ[volume.restrict (Ioc a b)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
      (Eventually.of_forall fun t => sq_nonneg _) (csq.intervalIntegrable _ _)).1 hsq
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at h0
  have hz := Measure.eqOn_Icc_of_ae_eq volume hab.ne h0 csq.continuousOn continuousOn_const
  have hFm' : ∀ t ∈ Icc a b, F t = m := by
    intro t ht
    have := hz ht
    simp only [Pi.zero_apply] at this
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  intro t ht
  have hd : HasDerivAt (fun τ => (P τ + m) / 2) (A' t / 2) t := by
    simpa using ((hP t).add_const m).div_const 2
  have hAt : A' t = A t := by simp only [hA'd, clamp_eq ht]
  rw [hAt] at hd
  refine hd.hasDerivWithinAt.congr (fun τ hτ => ?_) ?_
  · have := hFm' τ hτ
    simp only [hFd, hB'd, clamp_eq hτ] at this
    linarith
  · have := hFm' t ht
    simp only [hFd, hB'd, clamp_eq ht] at this
    linarith

end DBR

end

section

open Bundle Manifold Set Filter
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

set_option synthInstance.maxHeartbeats 400000 in

lemma cm_eq (p : M) {e : E} (he : e ∈ ((extChartAt 𝓘(ℝ, E)) p).target) (u w : E) :
    chartMetric p e u w =
      @inner ℝ (TangentSpace 𝓘(ℝ, E) (((extChartAt 𝓘(ℝ, E)) p).symm e)) _
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ (((extChartAt 𝓘(ℝ, E)) p).symm e) u)
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ (((extChartAt 𝓘(ℝ, E)) p).symm e) w) := by
  have hy : ((extChartAt 𝓘(ℝ, E)) p).symm e ∈ (chartAt E p).source := by
    have := ((extChartAt 𝓘(ℝ, E)) p).map_target he
    simpa [extChartAt_source] using this
  rw [TangentBundle.symmL_trivializationAt hy]
  simp only [chartMetric, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  rw [((extChartAt 𝓘(ℝ, E)) p).right_inv he]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
lemma cm_smooth (p : M) (u w : E) :
    ContDiffOn ℝ ∞ (fun e => chartMetric p e u w) ((extChartAt 𝓘(ℝ, E)) p).target := by
  set T := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p with hT
  have hsec : ∀ u : E, ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun m : M => (⟨m, T.symmL ℝ m u⟩ : TotalSpace E (TangentSpace 𝓘(ℝ, E) (M := M))))
      (chartAt E p).source := by
    intro u
    have h1 := T.contMDiffOn_symmL (IB := 𝓘(ℝ, E)) (n := ∞)
    have h2 : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
        (fun m : M => (⟨m, u⟩ : TotalSpace E (Bundle.Trivial M E))) (chartAt E p).source := by
      intro m hm
      rw [contMDiffWithinAt_totalSpace]
      exact ⟨contMDiffWithinAt_id, by simpa using contMDiffWithinAt_const⟩
    exact ContMDiffOn.clm_bundle_apply h1 h2
  have hin : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun m : M => @inner ℝ (TangentSpace 𝓘(ℝ, E) m) _ (T.symmL ℝ m u) (T.symmL ℝ m w))
      (chartAt E p).source := ContMDiffOn.inner_bundle (hsec u) (hsec w)
  have hcomp := hin.comp (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p) (by
    intro e he
    have := ((extChartAt 𝓘(ℝ, E)) p).map_target he
    simpa [extChartAt_source] using this)
  rw [contMDiffOn_iff_contDiffOn] at hcomp
  exact hcomp.congr (fun e he => cm_eq p he u w)

set_option synthInstance.maxHeartbeats 400000 in

omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] in
lemma cm_add_left (p : M) (e u u' w : E) :
    chartMetric p e (u + u') w = chartMetric p e u w + chartMetric p e u' w := by
  unfold chartMetric
  have h1 := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm e).map_add u u'
  exact (congrArg (fun z => @inner ℝ (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm e)) _ z
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm e w)) h1).trans
    (@inner_add_left ℝ (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm e)) _ _ _ _ _ _)

set_option synthInstance.maxHeartbeats 400000 in
omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] in
lemma cm_smul_left (p : M) (e : E) (c : ℝ) (u w : E) :
    chartMetric p e (c • u) w = c * chartMetric p e u w := by
  unfold chartMetric
  have h1 := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm e).map_smul c u
  exact (congrArg (fun z => @inner ℝ (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm e)) _ z
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm e w)) h1).trans
    (@real_inner_smul_left (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm e)) _ _ _ _ _)

set_option synthInstance.maxHeartbeats 400000 in
omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] in
lemma cm_symm (p : M) (e u w : E) : chartMetric p e u w = chartMetric p e w u := by
  simp only [chartMetric]; exact real_inner_comm _ _

set_option synthInstance.maxHeartbeats 400000 in
/-- The chart metric as a continuous bilinear map. -/
noncomputable def GG (p : M) (e : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (chartMetric p e) (cm_add_left p e) (cm_smul_left p e)
        (fun u w w' => by rw [cm_symm, cm_add_left, cm_symm p e w, cm_symm p e w'])
        (fun c u w => by rw [cm_symm, cm_smul_left, cm_symm p e w, smul_eq_mul]))

set_option synthInstance.maxHeartbeats 400000 in
omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] in
@[simp] lemma GG_apply (p : M) (e u w : E) : GG p e u w = chartMetric p e u w := rfl

set_option synthInstance.maxHeartbeats 400000 in
lemma GG_smooth (p : M) : ContDiffOn ℝ ∞ (GG p) ((extChartAt 𝓘(ℝ, E)) p).target := by
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro w
  exact cm_smooth p u w

set_option synthInstance.maxHeartbeats 400000 in

lemma len_formula (p : M) (η : ℝ → E) {a b : ℝ} (hab : a < b)
    (hη : ContDiffOn ℝ 1 η (Icc a b)) (hmaps : ∀ t ∈ Icc a b, η t ∈ ((extChartAt 𝓘(ℝ, E)) p).target) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (((extChartAt 𝓘(ℝ, E)) p).symm ∘ η) (Icc a b) ∧
    pathELength 𝓘(ℝ, E) (((extChartAt 𝓘(ℝ, E)) p).symm ∘ η) a b =
      ∫⁻ t in Icc a b, ENNReal.ofReal (Real.sqrt
        (chartMetric p (η t) (derivWithin η (Icc a b) t) (derivWithin η (Icc a b) t))) := by
  have η_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Icc a b) := contMDiffOn_iff_contDiffOn.2 hη
  have hσ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (((extChartAt 𝓘(ℝ, E)) p).symm ∘ η) (Icc a b) :=
    (contMDiffOn_extChartAt_symm p).comp η_smooth hmaps
  refine ⟨hσ, ?_⟩
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  apply MeasureTheory.setLIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (((extChartAt 𝓘(ℝ, E)) p).symm ∘ η) (Icc a b) t =
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E)) p).symm (range 𝓘(ℝ, E)) (η t)) ∘L
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η (Icc a b) t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hmaps t ht)
    · exact η_smooth.mdifferentiableOn one_ne_zero t ht
    · exact fun s hs => extChartAt_target_subset_range p (hmaps s hs)
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc hab t ht
  have h2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (((extChartAt 𝓘(ℝ, E)) p).symm ∘ η) (Icc a b) t 1 =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E)) p).symm (η t)) (derivWithin η (Icc a b) t) := by
    rw [h1]
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ, mfderivWithin_eq_fderivWithin]
    rfl
  rw [h2, ← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

end

section

open Bundle Manifold Set Filter Metric
open scoped ContDiff Topology NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

set_option synthInstance.maxHeartbeats 400000 in

lemma cm_lower_point (p : M) {e : E} (he : e ∈ ((extChartAt 𝓘(ℝ, E)) p).target) :
    ∃ lam > 0, ∀ w : E, lam * ‖w‖ ^ 2 ≤ chartMetric p e w w := by
  set T := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p with hT
  have hy : ((extChartAt 𝓘(ℝ, E)) p).symm e ∈ T.baseSet := by
    have := ((extChartAt 𝓘(ℝ, E)) p).map_target he
    simpa [extChartAt_source, hT] using this
  set y := ((extChartAt 𝓘(ℝ, E)) p).symm e with hy'
  let B := T.continuousLinearMapAt ℝ y
  refine ⟨1 / (‖B‖ + 1) ^ 2, by positivity, fun w => ?_⟩
  rw [cm_eq p he]
  have h1 : B (T.symmL ℝ y w) = w := T.continuousLinearMapAt_symmL hy w
  have h2 : ‖w‖ ≤ (‖B‖ + 1) * ‖T.symmL ℝ y w‖ := by
    calc ‖w‖ = ‖B (T.symmL ℝ y w)‖ := by rw [h1]
      _ ≤ ‖B‖ * ‖T.symmL ℝ y w‖ := B.le_opNorm _
      _ ≤ _ := by gcongr; linarith
  rw [real_inner_self_eq_norm_sq]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have h3 := norm_nonneg w
  have h4 := norm_nonneg (T.symmL ℝ y w)
  have h5 := norm_nonneg B
  nlinarith [mul_self_le_mul_self h3 h2]

set_option synthInstance.maxHeartbeats 400000 in
lemma local_pkg (p : M) {e0 : E} (he0 : e0 ∈ ((extChartAt 𝓘(ℝ, E)) p).target) :
    ∃ ρ > 0, ∃ lam > 0, ∃ C > 0, closedBall e0 (2 * ρ) ⊆ ((extChartAt 𝓘(ℝ, E)) p).target ∧
      (∀ e ∈ closedBall e0 (2 * ρ), ∀ w : E, lam * ‖w‖ ^ 2 ≤ chartMetric p e w w) ∧
      (∀ e ∈ closedBall e0 (2 * ρ), ∀ e' ∈ closedBall e0 (2 * ρ), ∀ w : E,
        |chartMetric p e w w - chartMetric p e' w w| ≤ C * ‖e - e'‖ * ‖w‖ ^ 2) ∧
      (∀ e ∈ closedBall e0 (2 * ρ), ∀ w : E, chartMetric p e w w ≤ C * ‖w‖ ^ 2) := by
  have hopen : IsOpen ((extChartAt 𝓘(ℝ, E)) p).target := isOpen_extChartAt_target p
  have hG : ContDiffAt ℝ 1 (GG p) e0 :=
    ((GG_smooth p).contDiffAt (hopen.mem_nhds he0)).of_le (by norm_cast)
  obtain ⟨K, t, ht, hK⟩ := hG.exists_lipschitzOnWith
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem ht (hopen.mem_nhds he0))
  obtain ⟨l0, hl0, hlow⟩ := cm_lower_point p he0
  set ρ := min (r / 2) (l0 / (4 * ((K : ℝ) + 1))) with hρ
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ1 : 2 * ρ ≤ r := by have := min_le_left (r / 2) (l0 / (4 * ((K : ℝ) + 1))); linarith
  have hρ2 : (K : ℝ) * (2 * ρ) ≤ l0 / 2 := by
    have h := min_le_right (r / 2) (l0 / (4 * ((K : ℝ) + 1)))
    have h' : ρ * (4 * ((K : ℝ) + 1)) ≤ l0 := by
      rw [← le_div_iff₀ (by positivity)]; exact h
    nlinarith
  have hsub : closedBall e0 (2 * ρ) ⊆ t ∩ ((extChartAt 𝓘(ℝ, E)) p).target :=
    (closedBall_subset_closedBall hρ1).trans hrt
  have hlip : ∀ e ∈ closedBall e0 (2 * ρ), ∀ e' ∈ closedBall e0 (2 * ρ), ∀ w : E,
      |chartMetric p e w w - chartMetric p e' w w| ≤ K * ‖e - e'‖ * ‖w‖ ^ 2 := by
    intro e he e' he' w
    have h1 := hK.dist_le_mul e (hsub he).1 e' (hsub he').1
    rw [dist_eq_norm, dist_eq_norm] at h1
    have h2 : chartMetric p e w w - chartMetric p e' w w = (GG p e - GG p e') w w := by simp
    rw [h2, ← Real.norm_eq_abs]
    calc ‖(GG p e - GG p e') w w‖ ≤ ‖GG p e - GG p e'‖ * ‖w‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ (K * ‖e - e'‖) * ‖w‖ * ‖w‖ := by gcongr
      _ = K * ‖e - e'‖ * ‖w‖ ^ 2 := by ring
  have hc0 : e0 ∈ closedBall e0 (2 * ρ) := mem_closedBall_self (by positivity)
  refine ⟨ρ, hρ0, l0 / 2, by positivity, K + 2 * ‖GG p e0‖ + 1, by positivity, fun e he => (hsub he).2,
    ?_, ?_, ?_⟩
  · intro e he w
    have h1 := hlip e he e0 hc0 w
    have h2 := hlow w
    have h3 : ‖e - e0‖ ≤ 2 * ρ := by rw [← dist_eq_norm]; exact mem_closedBall.1 he
    have h4 : (K : ℝ) * ‖e - e0‖ * ‖w‖ ^ 2 ≤ l0 / 2 * ‖w‖ ^ 2 := by
      have : (K : ℝ) * ‖e - e0‖ ≤ l0 / 2 := le_trans (by gcongr) hρ2
      gcongr
    have := abs_le.1 h1
    linarith [this.1]
  · intro e he e' he' w
    refine (hlip e he e' he' w).trans ?_
    have := norm_nonneg (GG p e0)
    gcongr
    linarith
  · intro e he w
    have h1 := hlip e he e0 hc0 w
    have h3 : ‖e - e0‖ ≤ 2 * ρ := by rw [← dist_eq_norm]; exact mem_closedBall.1 he
    have h5 : chartMetric p e0 w w ≤ ‖GG p e0‖ * ‖w‖ ^ 2 := by
      have := ContinuousLinearMap.le_opNorm₂ (GG p e0) w w
      rw [GG_apply, Real.norm_eq_abs] at this
      have h' := le_abs_self (chartMetric p e0 w w)
      nlinarith
    have h4 : (K : ℝ) * ‖e - e0‖ * ‖w‖ ^ 2 ≤ K * 1 * ‖w‖ ^ 2 ∨ True := Or.inr trivial
    have h6 : (K : ℝ) * ‖e - e0‖ ≤ l0 / 2 := le_trans (by gcongr) hρ2
    have := abs_le.1 h1
    have h7 := hlow w
    have hw := sq_nonneg ‖w‖
    have h8 := mul_le_mul_of_nonneg_right h6 hw
    have h9 := norm_nonneg (GG p e0)
    nlinarith [this.2]

end

section

open Bundle Manifold Set Filter Metric MeasureTheory
open scoped ContDiff Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

set_option synthInstance.maxHeartbeats 400000 in

/-- Local bounds for the chart metric on a closed ball of the chart at `p`. -/
structure Pkg (p : M) (e0 : E) (ρ lam C : ℝ) : Prop where
  ρpos : 0 < ρ
  lampos : 0 < lam
  Cpos : 0 < C
  sub : closedBall e0 (2 * ρ) ⊆ ((extChartAt 𝓘(ℝ, E)) p).target
  low : ∀ e ∈ closedBall e0 (2 * ρ), ∀ w : E, lam * ‖w‖ ^ 2 ≤ chartMetric p e w w
  lip : ∀ e ∈ closedBall e0 (2 * ρ), ∀ e' ∈ closedBall e0 (2 * ρ), ∀ w : E,
    |chartMetric p e w w - chartMetric p e' w w| ≤ C * ‖e - e'‖ * ‖w‖ ^ 2
  up : ∀ e ∈ closedBall e0 (2 * ρ), ∀ w : E, chartMetric p e w w ≤ C * ‖w‖ ^ 2

set_option synthInstance.maxHeartbeats 400000 in
lemma exists_pkg (p : M) {e0 : E} (he0 : e0 ∈ ((extChartAt 𝓘(ℝ, E)) p).target) :
    ∃ ρ lam C, Pkg p e0 ρ lam C := by
  obtain ⟨ρ, h1, lam, h2, C, h3, h4, h5, h6, h7⟩ := local_pkg p he0
  exact ⟨ρ, lam, C, h1, h2, h3, h4, h5, h6, h7⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- The chart norm. -/
noncomputable def cN (p : M) (e w : E) : ℝ := Real.sqrt (chartMetric p e w w)

set_option synthInstance.maxHeartbeats 400000 in
omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] in
lemma cm_nonneg (p : M) (e w : E) : 0 ≤ chartMetric p e w w := by
  unfold chartMetric; exact real_inner_self_nonneg

set_option synthInstance.maxHeartbeats 400000 in
omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] in
lemma cN_nonneg (p : M) (e w : E) : 0 ≤ cN p e w := Real.sqrt_nonneg _

set_option synthInstance.maxHeartbeats 400000 in
omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] in
lemma cN_sq (p : M) (e w : E) : cN p e w ^ 2 = chartMetric p e w w :=
  Real.sq_sqrt (cm_nonneg p e w)

set_option synthInstance.maxHeartbeats 400000 in
omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] in
lemma cm_add_right (p : M) (e u w w' : E) :
    chartMetric p e u (w + w') = chartMetric p e u w + chartMetric p e u w' := by
  rw [cm_symm, cm_add_left, cm_symm p e w, cm_symm p e w']

set_option synthInstance.maxHeartbeats 400000 in
omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] in
lemma cm_smul_right (p : M) (e : E) (c : ℝ) (u w : E) :
    chartMetric p e u (c • w) = c * chartMetric p e u w := by
  rw [cm_symm, cm_smul_left, cm_symm p e w]

set_option synthInstance.maxHeartbeats 400000 in
omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] in
/-- Cauchy-Schwarz for the chart metric. -/
lemma cm_cs (p : M) (e u w : E) : |chartMetric p e u w| ≤ cN p e u * cN p e w := by
  have h : ∀ x : ℝ, 0 ≤ chartMetric p e w w * (x * x) + 2 * chartMetric p e u w * x
      + chartMetric p e u u := by
    intro x
    have := cm_nonneg p e (u + x • w)
    simp only [cm_add_left, cm_add_right, cm_smul_left, cm_smul_right, cm_symm p e w u] at this
    nlinarith
  have hd := discrim_le_zero h
  rw [discrim] at hd
  have h2 : chartMetric p e u w ^ 2 ≤ (cN p e u * cN p e w) ^ 2 := by
    rw [mul_pow, cN_sq, cN_sq]; nlinarith
  exact abs_le_of_sq_le_sq h2 (mul_nonneg (cN_nonneg _ _ _) (cN_nonneg _ _ _))

namespace Pkg

variable {p : M} {e0 : E} {ρ lam C : ℝ}

set_option synthInstance.maxHeartbeats 400000 in
lemma norm_le (P : Pkg p e0 ρ lam C) {e : E} (he : e ∈ closedBall e0 (2 * ρ)) (w : E) :
    ‖w‖ ≤ cN p e w / Real.sqrt lam := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 P.lampos)]
  have h := P.low e he w
  have : (‖w‖ * Real.sqrt lam) ^ 2 ≤ cN p e w ^ 2 := by
    rw [mul_pow, Real.sq_sqrt P.lampos.le, cN_sq]; linarith
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq this (cN_nonneg _ _ _))

set_option synthInstance.maxHeartbeats 400000 in
/-- Comparison of the chart norms at two points. -/
lemma cN_le (P : Pkg p e0 ρ lam C) {e e' : E} (he : e ∈ closedBall e0 (2 * ρ))
    (he' : e' ∈ closedBall e0 (2 * ρ)) (w : E) :
    cN p e w ≤ (1 + C / lam * ‖e - e'‖) * cN p e' w := by
  have h1 := P.lip e he e' he' w
  have h2 := P.low e' he' w
  have h3 : chartMetric p e w w ≤ (1 + C / lam * ‖e - e'‖) * chartMetric p e' w w := by
    have hx : C * ‖e - e'‖ * ‖w‖ ^ 2 ≤ C / lam * ‖e - e'‖ * chartMetric p e' w w := by
      have : C * ‖e - e'‖ * ‖w‖ ^ 2 = C / lam * ‖e - e'‖ * (lam * ‖w‖ ^ 2) := by
        field_simp [P.lampos.ne']
      rw [this]
      have := P.Cpos
      have := P.lampos
      gcongr
    have := (abs_le.1 h1).2
    linarith
  have hk : 0 ≤ C / lam * ‖e - e'‖ := by
    have := P.Cpos; have := P.lampos; positivity
  have h4 : cN p e w ^ 2 ≤ ((1 + C / lam * ‖e - e'‖) * cN p e' w) ^ 2 := by
    rw [mul_pow, cN_sq, cN_sq]
    have hm := cm_nonneg p e' w
    have h5 : (1 + C / lam * ‖e - e'‖) ≤ (1 + C / lam * ‖e - e'‖) ^ 2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 hm
    linarith
  exact (le_abs_self _).trans
    (abs_le_of_sq_le_sq h4 (mul_nonneg (by linarith) (cN_nonneg _ _ _)))

end Pkg

end

section

open Bundle Manifold Set Filter Metric MeasureTheory
open scoped ContDiff Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

set_option synthInstance.maxHeartbeats 400000 in

/-- The distance is at most the chart length of a `C^1` curve in the chart. -/
lemma edist_le_len (p : M) (η : ℝ → E) {a b : ℝ} (hab : a < b)
    (hη : ContDiffOn ℝ 1 η (Icc a b)) (hmaps : ∀ t ∈ Icc a b, η t ∈ ((extChartAt 𝓘(ℝ, E)) p).target) :
    edist (((extChartAt 𝓘(ℝ, E)) p).symm (η a)) (((extChartAt 𝓘(ℝ, E)) p).symm (η b)) ≤
      ∫⁻ t in Icc a b, ENNReal.ofReal (cN p (η t) (derivWithin η (Icc a b) t)) := by
  obtain ⟨hσ, hlen⟩ := len_formula p η hab hη hmaps
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E)) (((extChartAt 𝓘(ℝ, E)) p).symm (η a)) (((extChartAt 𝓘(ℝ, E)) p).symm (η b))]
  exact (riemannianEDist_le_pathELength hσ rfl rfl hab.le).trans_eq hlen

namespace Pkg

variable {p : M} {e0 : E} {ρ lam C : ℝ}

set_option synthInstance.maxHeartbeats 400000 in
/-- Upper comparison: the distance is at most the chart norm, up to a factor close to one. -/
lemma dist_le (P : Pkg p e0 ρ lam C) {e1 e2 : E} (h1 : e1 ∈ ball e0 ρ) (h2 : e2 ∈ ball e0 ρ) :
    dist (((extChartAt 𝓘(ℝ, E)) p).symm e1) (((extChartAt 𝓘(ℝ, E)) p).symm e2) ≤
      (1 + C / lam * ‖e2 - e1‖) * cN p e1 (e2 - e1) := by
  set u := e2 - e1 with hu
  set η : ℝ → E := fun t => e1 + t • u with hη
  have hηd : ∀ t : ℝ, HasDerivAt η u t := by
    intro t
    have := ((hasDerivAt_id t).smul_const u).const_add e1
    simpa [hη] using this
  have hηc : ContDiff ℝ 1 η := by
    rw [hη]; fun_prop
  have hsubb : ball e0 ρ ⊆ closedBall e0 (2 * ρ) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [P.ρpos]))
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ ball e0 ρ := fun t ht =>
    (convex_ball e0 ρ).add_smul_sub_mem h1 h2 ht
  have hk : 0 ≤ C / lam := by have := P.Cpos; have := P.lampos; positivity
  have hB : 0 ≤ (1 + C / lam * ‖e2 - e1‖) * cN p e1 u :=
    mul_nonneg (by positivity) (cN_nonneg _ _ _)
  have hle := edist_le_len p η zero_lt_one hηc.contDiffOn (fun t ht => P.sub (hsubb (hmem t ht)))
  have hη0 : η 0 = e1 := by simp [hη]
  have hη1 : η 1 = e2 := by simp [hη, hu]
  rw [hη0, hη1] at hle
  have hbound : ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (cN p (η t) (derivWithin η (Icc 0 1) t)) ≤
      ENNReal.ofReal ((1 + C / lam * ‖e2 - e1‖) * cN p e1 u) := by
    calc _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((1 + C / lam * ‖e2 - e1‖) * cN p e1 u) := by
          apply setLIntegral_mono' measurableSet_Icc (fun t ht => ?_)
          apply ENNReal.ofReal_le_ofReal
          rw [(hηd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
          refine (P.cN_le (hsubb (hmem t ht)) (hsubb h1) u).trans ?_
          gcongr
          · exact cN_nonneg _ _ _
          · have : η t - e1 = t • u := by simp [hη]
            rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
            calc t * ‖u‖ ≤ 1 * ‖u‖ := by gcongr; exact ht.2
              _ = ‖e2 - e1‖ := by rw [one_mul]
      _ = _ := by simp
  have := hle.trans hbound
  rw [edist_dist] at this
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 this

end Pkg

end

section

open Bundle Manifold Set Filter Metric MeasureTheory
open scoped ContDiff Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

namespace Pkg

variable {p : M} {e0 : E} {ρ lam C : ℝ}

set_option synthInstance.maxHeartbeats 400000 in
/-- Estimates for a path in `M` that stays in the image of a small chart ball. -/
lemma stay_est (P : Pkg p e0 ρ lam C) {e1 : E} {R ℓ t1 : ℝ} (ht1 : 0 < t1)
    (hsubR : closedBall e1 R ⊆ closedBall e0 (2 * ρ)) (he1 : e1 ∈ closedBall e0 (2 * ρ))
    (hR : 0 ≤ R)
    {σ : ℝ → M} (hσ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 σ) (hσ0 : σ 0 = ((extChartAt 𝓘(ℝ, E)) p).symm e1)
    (hstay : ∀ t ∈ Icc 0 t1, σ t ∈ ((extChartAt 𝓘(ℝ, E)) p).symm '' closedBall e1 R)
    (hlen : pathELength 𝓘(ℝ, E) σ 0 t1 < ENNReal.ofReal ℓ) :
    ‖(extChartAt 𝓘(ℝ, E)) p (σ t1) - e1‖ < ℓ / Real.sqrt lam ∧
      cN p e1 ((extChartAt 𝓘(ℝ, E)) p (σ t1) - e1) ≤ (1 + C / lam * R) * ℓ := by
  set η : ℝ → E := fun t => (extChartAt 𝓘(ℝ, E)) p (σ t) with hηdef
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 P.lampos
  have hk : 0 ≤ C / lam := by have := P.Cpos; have := P.lampos; positivity
  have hℓ : 0 < ℓ := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 h)] at hlen
    exact not_lt_zero hlen
  -- σ t is in the chart source and η t is in the ball
  have hηmem : ∀ t ∈ Icc 0 t1, η t ∈ closedBall e1 R ∧ ((extChartAt 𝓘(ℝ, E)) p).symm (η t) = σ t := by
    intro t ht
    obtain ⟨e', he', hee⟩ := hstay t ht
    have het : e' ∈ ((extChartAt 𝓘(ℝ, E)) p).target := P.sub (hsubR he')
    have : η t = e' := by
      simp only [hηdef]; rw [← hee, ((extChartAt 𝓘(ℝ, E)) p).right_inv het]
    rw [this]
    exact ⟨he', hee⟩
  have hsrc : ∀ t ∈ Icc 0 t1, σ t ∈ (chartAt E p).source := by
    intro t ht
    obtain ⟨e', he', hee⟩ := hstay t ht
    have het : e' ∈ ((extChartAt 𝓘(ℝ, E)) p).target := P.sub (hsubR he')
    have := ((extChartAt 𝓘(ℝ, E)) p).map_target het
    rw [hee] at this
    simpa [extChartAt_source] using this
  have hηC : ContDiffOn ℝ 1 η (Icc 0 t1) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact contMDiffOn_extChartAt.comp (I' := 𝓘(ℝ, E)) (t := (chartAt E p).source)
      hσ.contMDiffOn hsrc
  have hη0 : η 0 = e1 := by
    simp only [hηdef, hσ0]
    exact ((extChartAt 𝓘(ℝ, E)) p).right_inv (P.sub he1)
  have htar : ∀ t ∈ Icc 0 t1, η t ∈ ((extChartAt 𝓘(ℝ, E)) p).target := fun t ht => P.sub (hsubR (hηmem t ht).1)
  -- the length of σ in the chart
  have hcongr : pathELength 𝓘(ℝ, E) σ 0 t1 = pathELength 𝓘(ℝ, E) (((extChartAt 𝓘(ℝ, E)) p).symm ∘ η) 0 t1 :=
    pathELength_congr (fun t ht => ((hηmem t ht).2).symm)
  have hlen' : ∫⁻ t in Icc 0 t1, ENNReal.ofReal (cN p (η t) (derivWithin η (Icc 0 t1) t)) <
      ENNReal.ofReal ℓ := by
    rw [hcongr, (len_formula p η ht1 hηC htar).2] at hlen
    exact hlen
  constructor
  · -- displacement in the model norm
    have h1 := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hηC ht1.le
    have h2 : ∫⁻ t in Icc 0 t1, ‖derivWithin η (Icc 0 t1) t‖ₑ ≤
        ENNReal.ofReal (1 / Real.sqrt lam) *
          ∫⁻ t in Icc 0 t1, ENNReal.ofReal (cN p (η t) (derivWithin η (Icc 0 t1) t)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_mono' measurableSet_Icc (fun t ht => ?_)
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have := P.norm_le (hsubR (hηmem t ht).1) (derivWithin η (Icc 0 t1) t)
      rw [div_eq_inv_mul, ← one_div] at this
      exact this
    have h3 : ENNReal.ofReal (1 / Real.sqrt lam) *
          ∫⁻ t in Icc 0 t1, ENNReal.ofReal (cN p (η t) (derivWithin η (Icc 0 t1) t)) <
        ENNReal.ofReal (1 / Real.sqrt lam) * ENNReal.ofReal ℓ := by
      exact ENNReal.mul_lt_mul_right (by simp [hsl]) ENNReal.ofReal_ne_top hlen'
    have h4 := (h1.trans h2).trans_lt h3
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), hη0] at h4
    have h5 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h4
    rw [one_div, inv_mul_eq_div] at h5
    exact h5
  · -- displacement in the chart norm at e1
    set u0 := η t1 - e1 with hu0
    set ψ : ℝ → ℝ := fun t => GG p e1 u0 (η t) with hψ
    have hψC : ContDiffOn ℝ 1 ψ (Icc 0 t1) := (GG p e1 u0).contDiff.comp_contDiffOn hηC
    have h1 := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hψC ht1.le
    have hder : ∀ t ∈ Icc 0 t1, derivWithin ψ (Icc 0 t1) t =
        chartMetric p e1 u0 (derivWithin η (Icc 0 t1) t) := by
      intro t ht
      have hd := (hηC.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      have h' : HasDerivWithinAt ψ (GG p e1 u0 (derivWithin η (Icc 0 t1) t)) (Icc 0 t1) t :=
        (GG p e1 u0).hasFDerivAt.comp_hasDerivWithinAt t hd
      rw [h'.derivWithin (uniqueDiffOn_Icc ht1 t ht)]
      rfl
    have h2 : ∫⁻ t in Icc 0 t1, ‖derivWithin ψ (Icc 0 t1) t‖ₑ ≤
        ENNReal.ofReal (cN p e1 u0 * (1 + C / lam * R)) *
          ∫⁻ t in Icc 0 t1, ENNReal.ofReal (cN p (η t) (derivWithin η (Icc 0 t1) t)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_mono' measurableSet_Icc (fun t ht => ?_)
      rw [hder t ht, ← ofReal_norm, ← ENNReal.ofReal_mul
        (mul_nonneg (cN_nonneg _ _ _) (by positivity))]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.norm_eq_abs]
      refine (cm_cs p e1 u0 _).trans ?_
      rw [mul_assoc]
      gcongr
      · exact cN_nonneg _ _ _
      · refine (P.cN_le he1 (hsubR (hηmem t ht).1) _).trans ?_
        gcongr
        · exact cN_nonneg _ _ _
        · rw [← dist_eq_norm, dist_comm]; exact mem_closedBall.1 (hηmem t ht).1
    have h3 : ψ t1 - ψ 0 = cN p e1 u0 ^ 2 := by
      simp only [hψ, hη0]
      rw [← ContinuousLinearMap.map_sub, GG_apply, cN_sq]
    have h4 := h1.trans h2
    rw [h3, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h4
    have h5 : ENNReal.ofReal (cN p e1 u0 ^ 2) ≤
        ENNReal.ofReal (cN p e1 u0 * (1 + C / lam * R)) * ENNReal.ofReal ℓ :=
      h4.trans (by gcongr)
    rw [← ENNReal.ofReal_mul (mul_nonneg (cN_nonneg _ _ _) (by positivity))] at h5
    have h6 := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg (cN_nonneg _ _ _) (by positivity)) hℓ.le)).1 h5
    rcases (cN_nonneg p e1 u0).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have : cN p e1 u0 * cN p e1 u0 ≤ cN p e1 u0 * ((1 + C / lam * R) * ℓ) := by
        nlinarith
      exact le_of_mul_le_mul_left this h0

end Pkg

end

section

open Bundle Manifold Set Filter Metric MeasureTheory
open scoped ContDiff Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

namespace Pkg

variable {p : M} {e0 : E} {ρ lam C : ℝ}

set_option synthInstance.maxHeartbeats 400000 in
/-- Lower comparison: the chart norm is at most the distance, up to a factor close to one. -/
lemma lower (P : Pkg p e0 ρ lam C) {e1 e2 : E} (h1 : e1 ∈ ball e0 ρ)
    (h2 : e2 ∈ ((extChartAt 𝓘(ℝ, E)) p).target) {ℓ : ℝ}
    (hd : dist (((extChartAt 𝓘(ℝ, E)) p).symm e1) (((extChartAt 𝓘(ℝ, E)) p).symm e2) < ℓ) (hℓ : 2 * ℓ / Real.sqrt lam ≤ ρ) :
    ‖e2 - e1‖ < ℓ / Real.sqrt lam ∧
      cN p e1 (e2 - e1) ≤ (1 + C / lam * (2 * ℓ / Real.sqrt lam)) * ℓ := by
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 P.lampos
  have hℓ0 : 0 < ℓ := lt_of_le_of_lt dist_nonneg hd
  set R := 2 * ℓ / Real.sqrt lam with hR
  have hR0 : 0 < R := by positivity
  have hRlt : ℓ / Real.sqrt lam < R := by
    rw [hR]; exact div_lt_div_of_pos_right (by linarith) hsl
  have he1 : e1 ∈ closedBall e0 (2 * ρ) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [P.ρpos]))) h1
  have hsubR : closedBall e1 R ⊆ closedBall e0 (2 * ρ) := by
    intro e he
    rw [mem_closedBall] at he ⊢
    have := mem_ball.1 h1
    have := dist_triangle e e1 e0
    linarith
  have hed : riemannianEDist 𝓘(ℝ, E) (((extChartAt 𝓘(ℝ, E)) p).symm e1) (((extChartAt 𝓘(ℝ, E)) p).symm e2) < ENNReal.ofReal ℓ := by
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E)), edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hℓ0).2 hd
  obtain ⟨σ, hσ0, hσ1, hσ, hlen, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hed (zero_lt_one' ℝ)
  set u : Set M := ((extChartAt 𝓘(ℝ, E)) p).symm '' closedBall e1 R with hu
  set v : Set M := ((extChartAt 𝓘(ℝ, E)) p).symm '' ball e1 R with hv
  have hcont : ContinuousOn ((extChartAt 𝓘(ℝ, E)) p).symm (closedBall e1 R) :=
    (continuousOn_extChartAt_symm p).mono (hsubR.trans P.sub)
  have hucl : IsClosed u := ((isCompact_closedBall e1 R).image_of_continuousOn hcont).isClosed
  have hvu : v ⊆ u := image_mono ball_subset_closedBall
  have hvopen : IsOpen v := by
    have hbt : ball e1 R ⊆ ((extChartAt 𝓘(ℝ, E)) p).target := ball_subset_closedBall.trans (hsubR.trans P.sub)
    have : v = ((extChartAt 𝓘(ℝ, E)) p).source ∩ ((extChartAt 𝓘(ℝ, E)) p) ⁻¹' ball e1 R := by
      rw [hv]; exact ((extChartAt 𝓘(ℝ, E)) p).symm_image_eq_source_inter_preimage hbt
    rw [this]
    exact (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      isOpen_ball
  have hstay : Icc (0 : ℝ) 1 ⊆ σ ⁻¹' u := by
    have hclosed : IsClosed (σ ⁻¹' u ∩ Icc (0 : ℝ) 1) :=
      (hucl.preimage hσ.continuous).inter isClosed_Icc
    apply hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    · show σ 0 ∈ u
      rw [hσ0]; exact mem_image_of_mem _ (mem_closedBall_self hR0.le)
    · rintro t1 ⟨ht10, ht11⟩ hsub
      suffices σ t1 ∈ v from
        hσ.continuous.continuousWithinAt <| mem_of_superset (hvopen.mem_nhds this) hvu
      rcases ht10.eq_or_lt with rfl | ht1pos
      · rw [hσ0]; exact mem_image_of_mem _ (mem_ball_self hR0)
      · have hl : pathELength 𝓘(ℝ, E) σ 0 t1 < ENNReal.ofReal ℓ :=
          (pathELength_mono le_rfl ht11.le).trans_lt hlen
        have hest := (P.stay_est ht1pos hsubR he1 hR0.le hσ hσ0 (fun t ht => hsub ht) hl).1
        obtain ⟨e', he', hee⟩ := hsub (right_mem_Icc.2 ht1pos.le)
        have het : e' ∈ ((extChartAt 𝓘(ℝ, E)) p).target := P.sub (hsubR he')
        have hphi : (extChartAt 𝓘(ℝ, E)) p (σ t1) = e' := by
          have : σ t1 = ((extChartAt 𝓘(ℝ, E)) p).symm e' := hee.symm
          rw [this, ((extChartAt 𝓘(ℝ, E)) p).right_inv het]
        rw [hphi] at hest
        refine ⟨e', ?_, hee⟩
        rw [mem_ball, dist_eq_norm]
        exact hest.trans hRlt
  have hfin := P.stay_est (zero_lt_one' ℝ) hsubR he1 hR0.le hσ hσ0 (fun t ht => hstay ht) hlen
  have hphi : (extChartAt 𝓘(ℝ, E)) p (σ 1) = e2 := by rw [hσ1, ((extChartAt 𝓘(ℝ, E)) p).right_inv h2]
  rw [hphi] at hfin
  exact hfin

end Pkg

end

section

open Bundle Manifold Set Filter Metric MeasureTheory
open scoped ContDiff Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

namespace Pkg

variable {p : M} {e0 : E} {ρ lam C : ℝ}

set_option synthInstance.maxHeartbeats 400000 in
/-- The constant of the two-sided comparison. -/
noncomputable def kap (lam C : ℝ) : ℝ := C / lam * (2 / Real.sqrt lam)

set_option synthInstance.maxHeartbeats 400000 in
lemma kap_pos (P : Pkg p e0 ρ lam C) : 0 < kap lam C := by
  have := P.Cpos; have := P.lampos
  have := Real.sqrt_pos.2 P.lampos
  unfold kap; positivity

set_option synthInstance.maxHeartbeats 400000 in
/-- Lower comparison with the distance itself. -/
lemma lower' (P : Pkg p e0 ρ lam C) {e1 e2 : E} (h1 : e1 ∈ ball e0 ρ)
    (h2 : e2 ∈ ((extChartAt 𝓘(ℝ, E)) p).target) {D : ℝ} (hD : D = dist (((extChartAt 𝓘(ℝ, E)) p).symm e1) (((extChartAt 𝓘(ℝ, E)) p).symm e2))
    (hsmall : 4 * D / Real.sqrt lam < ρ) :
    ‖e2 - e1‖ ≤ D / Real.sqrt lam ∧ cN p e1 (e2 - e1) ≤ (1 + kap lam C * D) * D := by
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 P.lampos
  have hD0 : 0 ≤ D := hD ▸ dist_nonneg
  have key : ∀ ℓ, D < ℓ → 2 * ℓ / Real.sqrt lam ≤ ρ →
      ‖e2 - e1‖ < ℓ / Real.sqrt lam ∧
        cN p e1 (e2 - e1) ≤ (1 + C / lam * (2 * ℓ / Real.sqrt lam)) * ℓ :=
    fun ℓ hℓ hρ => P.lower h1 h2 (hD ▸ hℓ) hρ
  -- a right neighbourhood of D where key applies
  have hev : ∀ᶠ ℓ in 𝓝[>] D, 2 * ℓ / Real.sqrt lam ≤ ρ := by
    have hc : ContinuousAt (fun ℓ : ℝ => 2 * ℓ / Real.sqrt lam) D := by fun_prop
    have hlt : 2 * D / Real.sqrt lam < ρ := by
      have : 2 * D / Real.sqrt lam ≤ 4 * D / Real.sqrt lam := by gcongr; linarith
      linarith
    have := hc.eventually (gt_mem_nhds hlt)
    exact (this.filter_mono nhdsWithin_le_nhds).mono (fun ℓ h => h.le)
  have hev2 : ∀ᶠ ℓ in 𝓝[>] D, D < ℓ := self_mem_nhdsWithin
  constructor
  · have ht : Tendsto (fun ℓ : ℝ => ℓ / Real.sqrt lam) (𝓝[>] D) (𝓝 (D / Real.sqrt lam)) :=
      (Continuous.tendsto (by fun_prop) D).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto ht ((hev.and hev2).mono (fun ℓ h => (key ℓ h.2 h.1).1.le))
  · have ht : Tendsto (fun ℓ : ℝ => (1 + C / lam * (2 * ℓ / Real.sqrt lam)) * ℓ) (𝓝[>] D)
        (𝓝 ((1 + C / lam * (2 * D / Real.sqrt lam)) * D)) :=
      (Continuous.tendsto (by fun_prop) D).mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto ht ((hev.and hev2).mono (fun ℓ h => (key ℓ h.2 h.1).2))
    have he : (1 + C / lam * (2 * D / Real.sqrt lam)) * D = (1 + kap lam C * D) * D := by
      unfold kap; ring
    rw [he] at this
    exact this

end Pkg

end

section

open Bundle Manifold Set Filter Metric MeasureTheory
open scoped ContDiff Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

set_option synthInstance.maxHeartbeats 400000 in

/-- A piece of a shortest segment, read in the chart at `p`, inside a small ball. -/
structure LSeg (p : M) (e0 : E) (ρ : ℝ) (c : ℝ → E) (a b L : ℝ) : Prop where
  hab : a < b
  L0 : 0 ≤ L
  mem : ∀ t ∈ Icc a b, c t ∈ ball e0 ρ
  dist : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
    dist (((extChartAt 𝓘(ℝ, E)) p).symm (c s)) (((extChartAt 𝓘(ℝ, E)) p).symm (c t)) = L * |s - t|

set_option synthInstance.maxHeartbeats 400000 in
omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)] in
lemma cm_quad_identity (p : M) (e A B : E) (σ : ℝ) :
    chartMetric p e (A - σ • B) (A - σ • B) =
      (1 - σ) * chartMetric p e A A + σ * chartMetric p e (B - A) (B - A)
        - σ * (1 - σ) * chartMetric p e B B := by
  have hs : ∀ X Y : E, X - Y = X + (-1 : ℝ) • Y := fun X Y => by simp [sub_eq_add_neg]
  rw [hs A, hs B]
  simp only [cm_add_left, cm_add_right, cm_smul_left, cm_smul_right, cm_symm p e B A]
  ring

set_option synthInstance.maxHeartbeats 400000 in
lemma poly_bound (al x ℓ : ℝ) (hal0 : 0 ≤ al) (hal1 : al ≤ 1) (hx0 : 0 ≤ x) (hK : x ≤ 1) :
    (1 - al) * ((1 + x) * (al * ℓ)) ^ 2 + al * ((1 + x) ^ 2 * ((1 - al) * ℓ)) ^ 2
      - al * (1 - al) * ((1 - x) * ℓ) ^ 2 ≤ 5 * x * ℓ ^ 2 := by
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have hx3 : x ^ 3 ≤ x := by nlinarith [pow_nonneg hx0 2]
  have hx4 : x ^ 4 ≤ x := by nlinarith [pow_nonneg hx0 3, pow_nonneg hx0 2]
  have h14 : (1 + x) ^ 4 ≤ 1 + 15 * x := by
    have : (1 + x) ^ 4 = 1 + 4 * x + 6 * x ^ 2 + 4 * x ^ 3 + x ^ 4 := by ring
    rw [this]; linarith
  have h12 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := by
    have h1 : 1 ≤ (1 + x) ^ 2 := by nlinarith
    have : (1 + x) ^ 4 = (1 + x) ^ 2 * (1 + x) ^ 2 := by ring
    rw [this]; nlinarith
  have hbr : (1 + x) ^ 2 * al + (1 + x) ^ 4 * (1 - al) - (1 - x) ^ 2 ≤ 17 * x := by
    have := mul_nonneg hal0 (sub_nonneg.2 h12)
    nlinarith
  have ha4 : al * (1 - al) ≤ 1 / 4 := by nlinarith [sq_nonneg (al - 1 / 2)]
  have ha40 : 0 ≤ al * (1 - al) := mul_nonneg hal0 (by linarith)
  have hy0 : 0 ≤ ℓ ^ 2 := sq_nonneg ℓ
  show (1 - al) * ((1 + x) * (al * ℓ)) ^ 2 + al * ((1 + x) ^ 2 * ((1 - al) * ℓ)) ^ 2
      - al * (1 - al) * ((1 - x) * ℓ) ^ 2 ≤ 5 * x * ℓ ^ 2
  have hfin : (1 - al) * ((1 + x) * (al * ℓ)) ^ 2 + al * ((1 + x) ^ 2 * ((1 - al) * ℓ)) ^ 2
      - al * (1 - al) * ((1 - x) * ℓ) ^ 2 ≤ 5 * x * ℓ ^ 2 := by
    have e : (1 - al) * ((1 + x) * (al * ℓ)) ^ 2 + al * ((1 + x) ^ 2 * ((1 - al) * ℓ)) ^ 2
        - al * (1 - al) * ((1 - x) * ℓ) ^ 2 =
        (al * (1 - al) * ℓ ^ 2) * ((1 + x) ^ 2 * al + (1 + x) ^ 4 * (1 - al) - (1 - x) ^ 2) := by
      ring
    rw [e]
    have h1 : (al * (1 - al) * ℓ ^ 2) * ((1 + x) ^ 2 * al + (1 + x) ^ 4 * (1 - al) - (1 - x) ^ 2)
        ≤ (al * (1 - al) * ℓ ^ 2) * (17 * x) :=
      mul_le_mul_of_nonneg_left hbr (mul_nonneg ha40 hy0)
    have h2 : (al * (1 - al) * ℓ ^ 2) * (17 * x) ≤ (1 / 4 * ℓ ^ 2) * (17 * x) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right ha4 hy0
    have h3 : 0 ≤ x * ℓ ^ 2 := mul_nonneg hx0 hy0
    linarith
  exact hfin

namespace Pkg

variable {p : M} {e0 : E} {ρ lam C : ℝ}

set_option synthInstance.maxHeartbeats 400000 in
/-- Two-sided comparison along a segment, centred at one of its points. -/
lemma centered (P : Pkg p e0 ρ lam C) {c : ℝ → E} {a b L : ℝ} (S : LSeg p e0 ρ c a b L)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hsmall : 4 * (L * |s - t|) / Real.sqrt lam < ρ) (hK : kap lam C * L * |s - t| ≤ 1) :
    ‖c t - c s‖ ≤ L * |s - t| / Real.sqrt lam ∧
    cN p (c s) (c t - c s) ≤ (1 + kap lam C * L * |s - t|) * (L * |s - t|) ∧
    (1 - kap lam C * L * |s - t|) * (L * |s - t|) ≤ cN p (c s) (c t - c s) := by
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 P.lampos
  have hsubb : ball e0 ρ ⊆ closedBall e0 (2 * ρ) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [P.ρpos]))
  have hD := (S.dist s hs t ht).symm
  have hlow := P.lower' (S.mem s hs) (P.sub (hsubb (S.mem t ht))) hD hsmall
  set D := L * |s - t| with hDdef
  have hD0 : 0 ≤ D := mul_nonneg S.L0 (abs_nonneg _)
  refine ⟨hlow.1, ?_, ?_⟩
  · have := hlow.2
    rwa [show kap lam C * D = kap lam C * L * |s - t| by rw [hDdef]; ring] at this
  · have hup := P.dist_le (S.mem s hs) (S.mem t ht)
    rw [← hD] at hup
    have hk : 0 ≤ C / lam := by have := P.Cpos; have := P.lampos; positivity
    have hx : C / lam * ‖c t - c s‖ ≤ kap lam C * L * |s - t| := by
      have h1 : C / lam * ‖c t - c s‖ ≤ C / lam * (D / Real.sqrt lam) :=
        mul_le_mul_of_nonneg_left hlow.1 hk
      have h2 : C / lam * (D / Real.sqrt lam) ≤ kap lam C * L * |s - t| := by
        unfold kap
        have : C / lam * (2 / Real.sqrt lam) * L * |s - t| = 2 * (C / lam * (D / Real.sqrt lam)) := by
          rw [hDdef]; ring
        rw [this]
        have : 0 ≤ C / lam * (D / Real.sqrt lam) := by positivity
        linarith
      exact h1.trans h2
    set x := kap lam C * L * |s - t| with hxdef
    have hx0 : 0 ≤ x := by
      have := P.kap_pos; rw [hxdef]; have := S.L0; positivity
    have hN := cN_nonneg p (c s) (c t - c s)
    have h3 : D ≤ (1 + x) * cN p (c s) (c t - c s) :=
      hup.trans (mul_le_mul_of_nonneg_right (by linarith) hN)
    nlinarith

set_option synthInstance.maxHeartbeats 400000 in
/-- The three-point estimate: a segment is almost affine in the chart. -/
lemma three_point (P : Pkg p e0 ρ lam C) {c : ℝ → E} {a b L : ℝ} (S : LSeg p e0 ρ c a b L)
    {s m t : ℝ} (has : a ≤ s) (hsm : s ≤ m) (hmt : m ≤ t) (htb : t ≤ b) (hst : s < t)
    (hsmall : 4 * (L * (t - s)) / Real.sqrt lam < ρ) (hK : kap lam C * L * (t - s) ≤ 1) :
    lam * ‖(c m - c s) - ((m - s) / (t - s)) • (c t - c s)‖ ^ 2 ≤
      5 * (kap lam C * L) * L ^ 2 * (t - s) ^ 3 := by
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 P.lampos
  have hsubb : ball e0 ρ ⊆ closedBall e0 (2 * ρ) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [P.ρpos]))
  have hτ : 0 < t - s := by linarith
  have hsI : s ∈ Icc a b := ⟨has, by linarith⟩
  have hmI : m ∈ Icc a b := ⟨by linarith, by linarith⟩
  have htI : t ∈ Icc a b := ⟨by linarith, htb⟩
  have hkp := P.kap_pos
  have hL := S.L0
  set τ := t - s with hτdef
  set x := kap lam C * L * τ with hxdef
  set ℓ := L * τ with hℓdef
  set al := (m - s) / τ with haldef
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hℓ0 : 0 ≤ ℓ := by rw [hℓdef]; positivity
  have hal0 : 0 ≤ al := by rw [haldef]; exact div_nonneg (by linarith) hτ.le
  have hal1 : al ≤ 1 := by rw [haldef, div_le_one hτ]; linarith
  have hms : m - s = al * τ := by rw [haldef]; field_simp
  have htm : t - m = (1 - al) * τ := by rw [haldef]; field_simp; ring
  have abs_sm : |s - m| = al * τ := by rw [abs_sub_comm, abs_of_nonneg (by linarith), hms]
  have abs_st : |s - t| = τ := by rw [abs_sub_comm, abs_of_pos hτ]
  have abs_mt : |m - t| = (1 - al) * τ := by rw [abs_sub_comm, abs_of_nonneg (by linarith), htm]
  have hατ : al * τ ≤ τ := by nlinarith
  have hβτ : (1 - al) * τ ≤ τ := by nlinarith
  have hατ0 : 0 ≤ al * τ := by positivity
  have hβτ0 : 0 ≤ (1 - al) * τ := mul_nonneg (by linarith) hτ.le
  -- the three centred estimates
  have c1 := P.centered S hsI hmI (by
      rw [abs_sm]
      have : 4 * (L * (al * τ)) / Real.sqrt lam ≤ 4 * (L * τ) / Real.sqrt lam := by gcongr
      linarith) (by
      rw [abs_sm]
      have : kap lam C * L * (al * τ) ≤ kap lam C * L * τ := by gcongr
      linarith)
  have c2 := P.centered S hsI htI (by rw [abs_st]; exact hsmall) (by rw [abs_st]; exact hK)
  have c3 := P.centered S hmI htI (by
      rw [abs_mt]
      have : 4 * (L * ((1 - al) * τ)) / Real.sqrt lam ≤ 4 * (L * τ) / Real.sqrt lam := by gcongr
      linarith) (by
      rw [abs_mt]
      have : kap lam C * L * ((1 - al) * τ) ≤ kap lam C * L * τ := by gcongr
      linarith)
  rw [abs_sm] at c1
  rw [abs_st] at c2
  rw [abs_mt] at c3
  set A := c m - c s with hA
  set B := c t - c s with hB
  have hBA : B - A = c t - c m := by rw [hA, hB]; abel
  have hNA0 := cN_nonneg p (c s) A
  have hNB0 := cN_nonneg p (c s) B
  have hNC0 := cN_nonneg p (c s) (B - A)
  -- QA
  have hQA : cN p (c s) A ≤ (1 + x) * (al * ℓ) := by
    refine c1.2.1.trans ?_
    have e1 : L * (al * τ) = al * ℓ := by rw [hℓdef]; ring
    rw [e1]
    have : kap lam C * L * (al * τ) ≤ x := by rw [hxdef]; gcongr
    have h0 : 0 ≤ al * ℓ := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) h0
  -- QB
  have hQB : (1 - x) * ℓ ≤ cN p (c s) B := c2.2.2
  -- QC
  have hQC : cN p (c s) (B - A) ≤ (1 + x) ^ 2 * ((1 - al) * ℓ) := by
    rw [hBA]
    have h1 := P.cN_le (hsubb (S.mem s hsI)) (hsubb (S.mem m hmI)) (c t - c m)
    have hk : 0 ≤ C / lam := by have := P.Cpos; have := P.lampos; positivity
    have h2 : C / lam * ‖c s - c m‖ ≤ x := by
      rw [← norm_neg, neg_sub]
      have h3 : C / lam * ‖c m - c s‖ ≤ C / lam * (L * (al * τ) / Real.sqrt lam) :=
        mul_le_mul_of_nonneg_left c1.1 hk
      have h4 : C / lam * (L * (al * τ) / Real.sqrt lam) ≤ x := by
        have e : x = 2 * (C / lam * (L * τ / Real.sqrt lam)) := by
          rw [hxdef]; unfold kap; ring
        rw [e]
        have h5 : C / lam * (L * (al * τ) / Real.sqrt lam) ≤ C / lam * (L * τ / Real.sqrt lam) := by
          gcongr
        have h6 : 0 ≤ C / lam * (L * τ / Real.sqrt lam) := by positivity
        linarith
      exact h3.trans h4
    have h7 : cN p (c m) (c t - c m) ≤ (1 + x) * ((1 - al) * ℓ) := by
      refine c3.2.1.trans ?_
      have e1 : L * ((1 - al) * τ) = (1 - al) * ℓ := by rw [hℓdef]; ring
      rw [e1]
      have : kap lam C * L * ((1 - al) * τ) ≤ x := by rw [hxdef]; gcongr
      have h0 : 0 ≤ (1 - al) * ℓ := mul_nonneg (by linarith) hℓ0
      exact mul_le_mul_of_nonneg_right (by linarith) h0
    have h8 := cN_nonneg p (c m) (c t - c m)
    calc cN p (c s) (c t - c m) ≤ (1 + C / lam * ‖c s - c m‖) * cN p (c m) (c t - c m) := h1
      _ ≤ (1 + x) * ((1 + x) * ((1 - al) * ℓ)) := by
        apply mul_le_mul (by linarith) h7 h8 (by linarith)
      _ = _ := by ring
  -- squares
  have sA : chartMetric p (c s) A A ≤ ((1 + x) * (al * ℓ)) ^ 2 := by
    rw [← cN_sq]; exact pow_le_pow_left₀ hNA0 hQA 2
  have sC : chartMetric p (c s) (B - A) (B - A) ≤ ((1 + x) ^ 2 * ((1 - al) * ℓ)) ^ 2 := by
    rw [← cN_sq]; exact pow_le_pow_left₀ hNC0 hQC 2
  have sB : ((1 - x) * ℓ) ^ 2 ≤ chartMetric p (c s) B B := by
    rw [← cN_sq]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hℓ0) hQB 2
  have hid := cm_quad_identity p (c s) A B al
  have hlow := P.low (c s) (hsubb (S.mem s hsI)) (A - al • B)
  have hfin := poly_bound al x ℓ hal0 hal1 hx0 hK
  have ha40 : 0 ≤ al * (1 - al) := mul_nonneg hal0 (by linarith)
  have hQe : chartMetric p (c s) (A - al • B) (A - al • B) ≤ 5 * x * ℓ ^ 2 := by
    rw [hid]
    have t1 : (1 - al) * chartMetric p (c s) A A ≤ (1 - al) * ((1 + x) * (al * ℓ)) ^ 2 :=
      mul_le_mul_of_nonneg_left sA (by linarith)
    have t2 : al * chartMetric p (c s) (B - A) (B - A) ≤
        al * ((1 + x) ^ 2 * ((1 - al) * ℓ)) ^ 2 := mul_le_mul_of_nonneg_left sC hal0
    have t3 : al * (1 - al) * ((1 - x) * ℓ) ^ 2 ≤ al * (1 - al) * chartMetric p (c s) B B :=
      mul_le_mul_of_nonneg_left sB ha40
    linarith
  have e5 : 5 * x * ℓ ^ 2 = 5 * (kap lam C * L) * L ^ 2 * τ ^ 3 := by
    rw [hxdef, hℓdef]; ring
  linarith

end Pkg

end

section

open Bundle Manifold Set Filter Metric MeasureTheory
open scoped ContDiff Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

set_option synthInstance.maxHeartbeats 400000 in

omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] in
lemma cN_smul (p : M) (e : E) (r : ℝ) (w : E) : cN p e (r • w) = |r| * cN p e w := by
  unfold cN
  rw [cm_smul_left, cm_smul_right, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg r),
    Real.sqrt_mul_self_eq_abs]

set_option synthInstance.maxHeartbeats 400000 in
omit [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] in
lemma cN_continuous (p : M) (e : E) : Continuous (fun w : E => cN p e w) := by
  unfold cN
  have : Continuous (fun w : E => GG p e w w) := by fun_prop
  exact Real.continuous_sqrt.comp this

namespace Pkg

variable {p : M} {e0 : E} {ρ lam C : ℝ}

set_option synthInstance.maxHeartbeats 400000 in
/-- A scale below which the centred estimates hold. -/
lemma exists_scale (P : Pkg p e0 ρ lam C) {L : ℝ} (hL : 0 ≤ L) :
    ∃ T0 > 0, ∀ τ, 0 ≤ τ → τ ≤ T0 →
      4 * (L * τ) / Real.sqrt lam < ρ ∧ kap lam C * L * τ ≤ 1 := by
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 P.lampos
  have hk := P.kap_pos
  have hρ := P.ρpos
  refine ⟨min (ρ * Real.sqrt lam / (8 * (L + 1))) (1 / (kap lam C * (L + 1))),
    lt_min (by positivity) (by positivity), fun τ hτ0 hτ => ?_⟩
  have h1 : τ ≤ ρ * Real.sqrt lam / (8 * (L + 1)) := hτ.trans (min_le_left _ _)
  have h2 : τ ≤ 1 / (kap lam C * (L + 1)) := hτ.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h1 h2
  constructor
  · rw [div_lt_iff₀ hsl]
    nlinarith [mul_nonneg hL hτ0]
  · nlinarith [mul_nonneg hk.le hτ0]

set_option synthInstance.maxHeartbeats 400000 in
/-- A local segment is continuously differentiable in the chart, with constant chart speed. -/
lemma regular (P : Pkg p e0 ρ lam C) {c : ℝ → E} {a b L : ℝ} (S : LSeg p e0 ρ c a b L) :
    ∃ v : ℝ → E, ContinuousOn v (Icc a b) ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt c (v x) (Icc a b) x) ∧
      ∀ x ∈ Icc a b, cN p (c x) (v x) = L := by
  obtain ⟨T0, hT0, hsc⟩ := P.exists_scale S.L0
  have hkp := P.kap_pos
  have hL := S.L0
  set K := Real.sqrt (5 * (kap lam C * L) * L ^ 2 / lam) with hKdef
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hKsq : K ^ 2 = 5 * (kap lam C * L) * L ^ 2 / lam :=
    Real.sq_sqrt (by have := P.lampos; positivity)
  have hH : Aff.Hyp c a b K T0 := by
    intro s m t has hsm hmt htb hst hT
    have hτ : 0 < t - s := by linarith
    obtain ⟨h1, h2⟩ := hsc (t - s) hτ.le hT
    have h3 := P.three_point S has hsm hmt htb hst h1 h2
    have hsq : 0 ≤ Real.sqrt (t - s) := Real.sqrt_nonneg _
    have h4 : ‖(c m - c s) - ((m - s) / (t - s)) • (c t - c s)‖ ^ 2 ≤
        (K * (t - s) * Real.sqrt (t - s)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hτ.le, hKsq]
      have hlam := P.lampos
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlam]
      nlinarith
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h4 (by positivity))
  obtain ⟨v, hvc, hvd⟩ := Aff.aff hH hK0 hT0 S.hab
  refine ⟨v, hvc, hvd, fun x hx => ?_⟩
  -- a sequence in the interval converging to x
  set d : ℝ := if x < b then b - x else a - x with hd
  have hd0 : d ≠ 0 := by
    rw [hd]; split_ifs with h
    · linarith
    · have : x = b := le_antisymm hx.2 (not_lt.1 h)
      have := S.hab; linarith
  set y : ℕ → ℝ := fun n => x + d / ((n : ℝ) + 2) with hy
  have hyI : ∀ n, y n ∈ Icc a b := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [hy, hd]
    split_ifs with h
    · have h2 : (b - x) / ((n : ℝ) + 2) ≤ b - x := div_le_self (by linarith) h1
      have h3 : 0 ≤ (b - x) / ((n : ℝ) + 2) := div_nonneg (by linarith) hn.le
      exact ⟨by linarith [hx.1], by linarith⟩
    · have h2 : (x - a) / ((n : ℝ) + 2) ≤ x - a := div_le_self (by linarith [hx.1]) h1
      have h3 : 0 ≤ (x - a) / ((n : ℝ) + 2) := div_nonneg (by linarith [hx.1]) hn.le
      have e : (a - x) / ((n : ℝ) + 2) = -((x - a) / ((n : ℝ) + 2)) := by ring
      rw [e]
      exact ⟨by linarith, by linarith [hx.2]⟩
  have hyne : ∀ n, y n ≠ x := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    simp only [hy]
    intro h
    have : d / ((n : ℝ) + 2) = 0 := by linarith
    rcases div_eq_zero_iff.1 this with h | h
    · exact hd0 h
    · linarith
  have hτt : Tendsto (fun n : ℕ => d / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hyt : Tendsto y atTop (𝓝 x) := by
    have := (tendsto_const_nhds (x := x)).add hτt
    simpa [hy] using this
  have hyt' : Tendsto y atTop (𝓝[Icc a b \ {x}] x) :=
    tendsto_nhdsWithin_iff.2 ⟨hyt, Eventually.of_forall (fun n => ⟨hyI n, hyne n⟩)⟩
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.1 (hvd x hx)).comp hyt'
  have hN : Tendsto (fun n => cN p (c x) (slope c x (y n))) atTop (𝓝 (cN p (c x) (v x))) :=
    ((cN_continuous p (c x)).tendsto _).comp hslope
  -- the bounds
  have habs : Tendsto (fun n : ℕ => |d / ((n : ℝ) + 2)|) atTop (𝓝 0) := by
    simpa using hτt.abs
  have hev : ∀ᶠ n : ℕ in atTop, |d / ((n : ℝ) + 2)| ≤ T0 := habs.eventually (Iic_mem_nhds hT0)
  have hlo : Tendsto (fun n : ℕ => (1 - kap lam C * L * |d / ((n : ℝ) + 2)|) * L) atTop
      (𝓝 ((1 - kap lam C * L * 0) * L)) :=
    (tendsto_const_nhds.sub (habs.const_mul _)).mul_const _
  have hhi : Tendsto (fun n : ℕ => (1 + kap lam C * L * |d / ((n : ℝ) + 2)|) * L) atTop
      (𝓝 ((1 + kap lam C * L * 0) * L)) :=
    (tendsto_const_nhds.add (habs.const_mul _)).mul_const _
  simp only [mul_zero, sub_zero, add_zero, one_mul] at hlo hhi
  have hbd : ∀ᶠ n : ℕ in atTop, (1 - kap lam C * L * |d / ((n : ℝ) + 2)|) * L ≤
        cN p (c x) (slope c x (y n)) ∧
      cN p (c x) (slope c x (y n)) ≤ (1 + kap lam C * L * |d / ((n : ℝ) + 2)|) * L := by
    filter_upwards [hev] with n hn
    have hτ : |x - y n| = |d / ((n : ℝ) + 2)| := by
      simp only [hy]; rw [abs_sub_comm]; congr 1; ring
    have hτpos : 0 < |d / ((n : ℝ) + 2)| := by
      rw [← hτ]; exact abs_pos.2 (sub_ne_zero.2 (hyne n).symm)
    obtain ⟨h1, h2⟩ := hsc _ hτpos.le hn
    have hc := P.centered S hx (hyI n) (by rw [hτ]; exact h1) (by rw [hτ]; exact h2)
    rw [hτ] at hc
    have hsl : slope c x (y n) = (y n - x)⁻¹ • (c (y n) - c x) := by
      rw [slope_def_module]
    have hyx : |(y n - x)⁻¹| = |d / ((n : ℝ) + 2)|⁻¹ := by
      rw [abs_inv, ← hτ, abs_sub_comm]
    rw [hsl, cN_smul, hyx]
    constructor
    · rw [le_inv_mul_iff₀ hτpos]
      have := hc.2.2
      nlinarith
    · rw [inv_mul_le_iff₀ hτpos]
      have := hc.2.1
      nlinarith
  have h1 := le_of_tendsto_of_tendsto hlo hN (hbd.mono (fun n h => h.1))
  have h2 := le_of_tendsto_of_tendsto hN hhi (hbd.mono (fun n h => h.2))
  exact le_antisymm h2 h1

end Pkg

end

section

open Bundle Manifold Set Filter Metric MeasureTheory
open scoped ContDiff Topology NNReal ENNReal

set_option synthInstance.maxHeartbeats 400000 in

/-- A function on an interval with a continuous derivative is of class C^1. -/
lemma c1_of_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f f' : ℝ → F} {a b : ℝ}
    (hab : a < b) (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hc : ContinuousOn f' (Icc a b)) : ContDiffOn ℝ 1 f (Icc a b) := by
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have h1 : ((0 : WithTop ℕ∞) + 1) = 1 := zero_add 1
  rw [← h1, contDiffOn_succ_iff_derivWithin hu]
  refine ⟨fun x hx => (hd x hx).differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hc.congr (fun x hx => (hd x hx).derivWithin (hu x hx))

set_option synthInstance.maxHeartbeats 400000 in
lemma lint_conv {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h0 : ∀ t ∈ Icc a b, 0 ≤ f t) :
    ∫⁻ t in Icc a b, ENNReal.ofReal (f t) = ENNReal.ofReal (∫ t in a..b, f t) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall h0))]

set_option synthInstance.maxHeartbeats 400000 in
/-- Cauchy-Schwarz for a continuous function on an interval. -/
lemma cs_int {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2 := by
  have hint : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc a b) → IntervalIntegrable g volume a b := by
    intro g hg
    exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab.le])
  set m : ℝ := (∫ t in a..b, f t) / (b - a) with hm
  have h0 : 0 ≤ ∫ t in a..b, (f t - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun u _ => sq_nonneg _)
  have c1 : ContinuousOn (fun t => f t ^ 2) (Icc a b) := hf.pow 2
  have c2 : ContinuousOn (fun t => 2 * m * f t) (Icc a b) := continuousOn_const.mul hf
  have c12 : ContinuousOn (fun t => f t ^ 2 - 2 * m * f t) (Icc a b) := c1.sub c2
  have e : ∀ t, (f t - m) ^ 2 = f t ^ 2 - 2 * m * f t + m ^ 2 := fun t => by ring
  simp_rw [e] at h0
  rw [intervalIntegral.integral_add (hint c12) intervalIntegrable_const,
    intervalIntegral.integral_sub (hint c1) (hint c2), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at h0
  have hba : 0 < b - a := by linarith
  have hI : ∫ t in a..b, f t = m * (b - a) := by rw [hm]; field_simp
  rw [hI] at h0 ⊢
  nlinarith

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

namespace Pkg

variable {p : M} {e0 : E} {ρ lam C : ℝ}

set_option synthInstance.maxHeartbeats 400000 in
/-- The energy of a varied curve is at least the energy of the segment. -/
lemma energy_min (P : Pkg p e0 ρ lam C) {c : ℝ → E} {a b L : ℝ} (S : LSeg p e0 ρ c a b L)
    {v : ℝ → E} (hvc : ContinuousOn v (Icc a b))
    (hvd : ∀ x ∈ Icc a b, HasDerivWithinAt c (v x) (Icc a b) x)
    (hsp : ∀ x ∈ Icc a b, cN p (c x) (v x) = L)
    {ψ ψd : ℝ → E} (hψd : ContinuousOn ψd (Icc a b))
    (hψ : ∀ x ∈ Icc a b, HasDerivWithinAt ψ (ψd x) (Icc a b) x)
    (ha : ψ a = 0) (hb : ψ b = 0) (hsm : ∀ t ∈ Icc a b, ‖ψ t‖ ≤ ρ) :
    ∫ t in a..b, GG p (c t) (v t) (v t) ≤ ∫ t in a..b, GG p (c t + ψ t) (v t + ψd t) (v t + ψd t) := by
  have hab := S.hab
  have hsubb : ∀ t ∈ Icc a b, c t + ψ t ∈ closedBall e0 (2 * ρ) := by
    intro t ht
    have h1 := S.mem t ht
    rw [mem_ball, dist_eq_norm] at h1
    rw [mem_closedBall, dist_eq_norm]
    have : c t + ψ t - e0 = (c t - e0) + ψ t := by abel
    rw [this]
    have := norm_add_le (c t - e0) (ψ t)
    have := hsm t ht
    linarith
  have hmaps : ∀ t ∈ Icc a b, c t + ψ t ∈ ((extChartAt 𝓘(ℝ, E)) p).target := fun t ht => P.sub (hsubb t ht)
  set η : ℝ → E := fun t => c t + ψ t with hη
  have hηd : ∀ x ∈ Icc a b, HasDerivWithinAt η (v x + ψd x) (Icc a b) x :=
    fun x hx => (hvd x hx).add (hψ x hx)
  have hcc : ContinuousOn c (Icc a b) := fun x hx => (hvd x hx).continuousWithinAt
  have hηc : ContinuousOn η (Icc a b) := fun x hx => (hηd x hx).continuousWithinAt
  have hud : ContinuousOn (fun t => v t + ψd t) (Icc a b) := hvc.add hψd
  have hη1 : ContDiffOn ℝ 1 η (Icc a b) := c1_of_deriv hab hηd hud
  have hlen := edist_le_len p η hab hη1 hmaps
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hGη : ContinuousOn (fun t => GG p (η t)) (Icc a b) :=
    (GG_smooth p).continuousOn.comp hηc hmaps
  have hquad : ContinuousOn (fun t => GG p (η t) (v t + ψd t) (v t + ψd t)) (Icc a b) :=
    (hGη.clm_apply hud).clm_apply hud
  have hfN : ContinuousOn (fun t => cN p (η t) (v t + ψd t)) (Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn hquad
  have e1 : ∫⁻ t in Icc a b, ENNReal.ofReal (cN p (η t) (derivWithin η (Icc a b) t)) =
      ∫⁻ t in Icc a b, ENNReal.ofReal (cN p (η t) (v t + ψd t)) :=
    MeasureTheory.setLIntegral_congr_fun measurableSet_Icc
      (fun t ht => by rw [(hηd t ht).derivWithin (hu t ht)])
  rw [e1, lint_conv hab.le hfN (fun t _ => cN_nonneg _ _ _)] at hlen
  have hηa : η a = c a := by simp [hη, ha]
  have hηb : η b = c b := by simp [hη, hb]
  rw [hηa, hηb, edist_dist, S.dist a (left_mem_Icc.2 hab.le) b (right_mem_Icc.2 hab.le)] at hlen
  have hint0 : 0 ≤ ∫ t in a..b, cN p (η t) (v t + ψd t) :=
    intervalIntegral.integral_nonneg hab.le (fun t _ => cN_nonneg _ _ _)
  have hlen' := (ENNReal.ofReal_le_ofReal_iff hint0).1 hlen
  have habs : |a - b| = b - a := by rw [abs_sub_comm, abs_of_pos (by linarith)]
  rw [habs] at hlen'
  have hcs := cs_int hab hfN
  have e2 : ∫ t in a..b, cN p (η t) (v t + ψd t) ^ 2 =
      ∫ t in a..b, GG p (c t + ψ t) (v t + ψd t) (v t + ψd t) :=
    intervalIntegral.integral_congr (fun t _ => by simp only [cN_sq, GG_apply, hη])
  rw [e2] at hcs
  have e3 : ∫ t in a..b, GG p (c t) (v t) (v t) = L ^ 2 * (b - a) := by
    have : ∫ t in a..b, GG p (c t) (v t) (v t) = ∫ t in a..b, L ^ 2 :=
      intervalIntegral.integral_congr (fun t ht => by
        rw [uIcc_of_le hab.le] at ht
        simp only [GG_apply, ← cN_sq, hsp t ht])
    rw [this, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [e3]
  have hba : 0 < b - a := by linarith
  have hL := S.L0
  have h5 : (L * (b - a)) ^ 2 ≤ (∫ t in a..b, cN p (η t) (v t + ψd t)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlen' 2
  have h6 : (b - a) * (L ^ 2 * (b - a)) ≤
      (b - a) * ∫ t in a..b, GG p (c t + ψ t) (v t + ψd t) (v t + ψd t) := by nlinarith
  exact le_of_mul_le_mul_left h6 hba

set_option synthInstance.maxHeartbeats 400000 in
/-- The geodesic equation in Euler-Lagrange form for a local segment in a chart. -/
lemma euler (P : Pkg p e0 ρ lam C) {c : ℝ → E} {a b L : ℝ} (S : LSeg p e0 ρ c a b L)
    {v : ℝ → E} (hvc : ContinuousOn v (Icc a b))
    (hvd : ∀ x ∈ Icc a b, HasDerivWithinAt c (v x) (Icc a b) x)
    (hsp : ∀ x ∈ Icc a b, cN p (c x) (v x) = L) (w : E) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ => GG p (c τ) (v τ) w)
      (fderiv ℝ (GG p) (c t) w (v t) (v t) / 2) (Icc a b) t := by
  have hab := S.hab
  have hU : IsOpen ((extChartAt 𝓘(ℝ, E)) p).target := isOpen_extChartAt_target p
  have hcc : ContinuousOn c (Icc a b) := fun x hx => (hvd x hx).continuousWithinAt
  have hsubb : ball e0 ρ ⊆ closedBall e0 (2 * ρ) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [P.ρpos]))
  have hmaps : MapsTo c (Icc a b) ((extChartAt 𝓘(ℝ, E)) p).target := fun t ht => P.sub (hsubb (S.mem t ht))
  have hG1 : ContDiffOn ℝ 1 (GG p) ((extChartAt 𝓘(ℝ, E)) p).target := (GG_smooth p).of_le (by simp)
  have hGc : ContinuousOn (fun t => GG p (c t)) (Icc a b) := hG1.continuousOn.comp hcc hmaps
  have hdGc : ContinuousOn (fun t => fderiv ℝ (GG p) (c t)) (Icc a b) :=
    (hG1.continuousOn_fderiv_of_isOpen hU le_rfl).comp hcc hmaps
  have hA : ContinuousOn (fun t => fderiv ℝ (GG p) (c t) w (v t) (v t)) (Icc a b) :=
    ((hdGc.clm_apply continuousOn_const).clm_apply hvc).clm_apply hvc
  have hB : ContinuousOn (fun t => GG p (c t) (v t) w) (Icc a b) :=
    (hGc.clm_apply hvc).clm_apply continuousOn_const
  refine DBR.dbr hab hA hB (fun h h' hh'c hhd hha hhb => ?_)
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun t => (hhd t).continuousAt
  obtain ⟨Hb, hHb⟩ := isCompact_Icc.exists_bound_of_continuousOn (hhc.continuousOn (s := Icc a b))
  have hHb0 : 0 ≤ Hb := (norm_nonneg _).trans (hHb a (left_mem_Icc.2 hab.le))
  set δ : ℝ := ρ / (Hb * ‖w‖ + 1) with hδ
  have hden : 0 < Hb * ‖w‖ + 1 := by positivity
  have hδ0 : 0 < δ := div_pos P.ρpos hden
  set ψ : ℝ → E := fun t => h t • w with hψ
  set ψd : ℝ → E := fun t => h' t • w with hψd
  have hψc : Continuous ψ := hhc.smul continuous_const
  have hψdc : Continuous ψd := hh'c.smul continuous_const
  have hsm : ∀ ε : ℝ, |ε| ≤ δ → ∀ t ∈ Icc a b, ‖ε • ψ t‖ ≤ ρ := by
    intro ε hε t ht
    simp only [hψ, norm_smul, Real.norm_eq_abs]
    have h1 := hHb t ht
    rw [Real.norm_eq_abs] at h1
    have h2 : |ε| * (|h t| * ‖w‖) ≤ δ * (Hb * ‖w‖) :=
      mul_le_mul hε (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (by positivity) hδ0.le
    have h3 : δ * (Hb * ‖w‖) ≤ ρ := by
      rw [hδ, div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith [P.ρpos]
    linarith
  have hfv := FV.fv hU hG1 hab.le hcc hvc hψc.continuousOn hψdc.continuousOn hδ0
    (fun ε hε t ht => P.sub (by
      have h1 := S.mem t ht
      rw [mem_ball, dist_eq_norm] at h1
      rw [mem_closedBall, dist_eq_norm]
      have : c t + ε • ψ t - e0 = (c t - e0) + ε • ψ t := by abel
      rw [this]
      have := norm_add_le (c t - e0) (ε • ψ t)
      have := hsm ε hε t ht
      linarith))
  have hmin : IsLocalMin (fun ε : ℝ => ∫ t in a..b,
      GG p (c t + ε • ψ t) (v t + ε • ψd t) (v t + ε • ψd t)) 0 := by
    have hball : ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := ball_mem_nhds _ hδ0
    filter_upwards [hball] with ε hε
    have hε' : |ε| ≤ δ := by
      rw [mem_ball, Real.dist_eq, sub_zero] at hε; exact hε.le
    have := P.energy_min S hvc hvd hsp (ψ := fun t => ε • ψ t) (ψd := fun t => ε • ψd t)
      (hψdc.continuousOn.const_smul ε)
      (fun x hx => by
        have := ((hhd x).smul_const w).const_smul ε
        exact this.hasDerivWithinAt)
      (by simp [hψ, hha]) (by simp [hψ, hhb]) (hsm ε hε')
    simpa using this
  have hz := hmin.hasDerivAt_eq_zero hfv
  rw [← hz]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  simp only [hψ, hψd, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, GG_apply,
    cm_smul_left, cm_smul_right, cm_symm p (c t) w (v t)]
  ring

end Pkg

end

section

open Bundle Manifold Set Filter Metric MeasureTheory
open scoped ContDiff Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M]

set_option synthInstance.maxHeartbeats 400000 in

include E in
/-- A Riemannian manifold has points at prescribed distance on almost shortest paths. -/
lemma riem_LS : Seg.LS M := by
  intro p q r hr0 hr ε hε
  have hlt : riemannianEDist 𝓘(ℝ, E) p q < ENNReal.ofReal (dist p q + ε) := by
    rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E)) p q, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  obtain ⟨γ, h0, h1, hγ, hlen, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hlt (zero_lt_one : (0 : ℝ) < 1)
  have hγc : Continuous γ := hγ.continuous
  have hg : ContinuousOn (fun t => dist p (γ t)) (Icc (0 : ℝ) 1) :=
    (continuous_const.dist hγc).continuousOn
  have hr' : r ∈ Icc (dist p (γ 0)) (dist p (γ 1)) := by
    rw [h0, h1, dist_self]; exact ⟨hr0, hr⟩
  obtain ⟨t0, ht0, hrt⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg hr'
  refine ⟨γ t0, hrt, ?_⟩
  have e1 : edist p (γ t0) ≤ pathELength 𝓘(ℝ, E) γ 0 t0 := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E)) p (γ t0)]
    exact riemannianEDist_le_pathELength hγ.contMDiffOn h0 rfl ht0.1
  have e2 : edist (γ t0) q ≤ pathELength 𝓘(ℝ, E) γ t0 1 := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E)) (γ t0) q]
    exact riemannianEDist_le_pathELength hγ.contMDiffOn rfl h1 ht0.2
  have e3 := pathELength_add (I := 𝓘(ℝ, E)) (γ := γ) ht0.1 ht0.2
  have e4 : edist p (γ t0) + edist (γ t0) q < ENNReal.ofReal (dist p q + ε) :=
    (add_le_add e1 e2).trans_lt (e3 ▸ hlen)
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)] at e4
  simp only at hrt
  linarith

set_option synthInstance.maxHeartbeats 400000 in
include E in
/-- In a complete Riemannian manifold any two points are joined by a shortest segment. -/
lemma exists_seg [CompleteSpace M] (p q : M) : ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = q ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = dist p q * |s - t| := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  exact Seg.exists_segment (riem_LS (E := E)) (fun p r => Seg.proper_of_LS (riem_LS (E := E)) p r) p q

set_option synthInstance.maxHeartbeats 400000 in
include E in
lemma compact_ball [CompleteSpace M] (p : M) (r : ℝ) : IsCompact (closedBall p r) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  exact Seg.proper_of_LS (riem_LS (E := E)) p r

set_option synthInstance.maxHeartbeats 400000 in
lemma seg_cont {γ : ℝ → M} {D : ℝ}
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = D * |s - t|) :
    ContinuousOn γ (Icc (0 : ℝ) 1) := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun s : ℝ => D * |s - t|) (𝓝[Icc (0 : ℝ) 1] t) (𝓝 (D * |t - t|)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact (continuous_const.mul ((continuous_id.sub continuous_const).abs)).tendsto t
  simp only [sub_self, abs_zero, mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hγ s hs t ht]

set_option synthInstance.maxHeartbeats 400000 in
/-- Local regularity of a shortest segment, read in a chart. -/
lemma seg_local {γ : ℝ → M} {D : ℝ} (hD : 0 ≤ D)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = D * |s - t|)
    {t0 : ℝ} (ht0 : t0 ∈ Icc (0 : ℝ) 1) (p : M) (hp : γ t0 ∈ (chartAt E p).source) :
    ∃ v : ℝ → E, ∃ δ > 0,
      (∀ τ ∈ Icc (0 : ℝ) 1, |τ - t0| ≤ δ →
        HasDerivWithinAt (fun σ => (extChartAt 𝓘(ℝ, E)) p (γ σ)) (v τ) (Icc 0 1) τ ∧ cN p ((extChartAt 𝓘(ℝ, E)) p (γ τ)) (v τ) = D) ∧
      ∀ w : E, HasDerivWithinAt (fun τ => GG p ((extChartAt 𝓘(ℝ, E)) p (γ τ)) (v τ) w)
        (fderiv ℝ (GG p) ((extChartAt 𝓘(ℝ, E)) p (γ t0)) w (v t0) (v t0) / 2)
        (Icc 0 1 ∩ Icc (t0 - δ) (t0 + δ)) t0 := by
  set c : ℝ → E := fun σ => (extChartAt 𝓘(ℝ, E)) p (γ σ) with hc
  have hsrc : ((extChartAt 𝓘(ℝ, E)) p).source = (chartAt E p).source := extChartAt_source 𝓘(ℝ, E) p
  have he0 : c t0 ∈ ((extChartAt 𝓘(ℝ, E)) p).target := ((extChartAt 𝓘(ℝ, E)) p).map_source (by rw [hsrc]; exact hp)
  obtain ⟨ρ, lam, C, P⟩ := exists_pkg p he0
  have hγc := seg_cont hγ
  have hcw : ContinuousWithinAt c (Icc 0 1) t0 :=
    (continuousAt_extChartAt' (I := 𝓘(ℝ, E)) (by rw [hsrc]; exact hp)).comp_continuousWithinAt (hγc t0 ht0)
  have hS1 : {σ | γ σ ∈ (chartAt E p).source} ∈ 𝓝[Icc (0 : ℝ) 1] t0 :=
    (hγc t0 ht0) ((chartAt E p).open_source.mem_nhds hp)
  have hS2 : {σ | c σ ∈ ball (c t0) ρ} ∈ 𝓝[Icc (0 : ℝ) 1] t0 :=
    hcw (ball_mem_nhds _ P.ρpos)
  obtain ⟨δ2, hδ2, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hS1 hS2)
  set δ : ℝ := δ2 / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  set a2 : ℝ := max 0 (t0 - 2 * δ) with ha2
  set b2 : ℝ := min 1 (t0 + 2 * δ) with hb2
  have ha2t : a2 ≤ t0 := max_le ht0.1 (by linarith)
  have htb2 : t0 ≤ b2 := le_min ht0.2 (by linarith)
  have ha20 : 0 ≤ a2 := le_max_left _ _
  have hb21 : b2 ≤ 1 := min_le_left _ _
  have hab2 : a2 < b2 := by
    rcases lt_or_eq_of_le ht0.2 with h | h
    · exact lt_of_le_of_lt ha2t (lt_min h (by linarith))
    · refine lt_of_lt_of_le (max_lt (by linarith) (by linarith)) htb2
  have hin : ∀ t ∈ Icc a2 b2, t ∈ Icc (0 : ℝ) 1 ∧ |t - t0| ≤ 2 * δ := by
    intro t ht
    have h1 : t0 - 2 * δ ≤ t := (le_max_right _ _).trans ht.1
    have h2 : t ≤ t0 + 2 * δ := ht.2.trans (min_le_right _ _)
    exact ⟨⟨ha20.trans ht.1, ht.2.trans hb21⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hgood : ∀ t ∈ Icc a2 b2, γ t ∈ (chartAt E p).source ∧ c t ∈ ball (c t0) ρ := by
    intro t ht
    obtain ⟨h1, h2⟩ := hin t ht
    exact hsub ⟨by rw [mem_ball, Real.dist_eq]; linarith, h1⟩
  have S : LSeg p (c t0) ρ c a2 b2 D := by
    refine ⟨hab2, hD, fun t ht => (hgood t ht).2, fun s hs t ht => ?_⟩
    have e1 : ((extChartAt 𝓘(ℝ, E)) p).symm (c s) = γ s := ((extChartAt 𝓘(ℝ, E)) p).left_inv (by rw [hsrc]; exact (hgood s hs).1)
    have e2 : ((extChartAt 𝓘(ℝ, E)) p).symm (c t) = γ t := ((extChartAt 𝓘(ℝ, E)) p).left_inv (by rw [hsrc]; exact (hgood t ht).1)
    rw [e1, e2]
    exact hγ s (hin s hs).1 t (hin t ht).1
  obtain ⟨v, hvc, hvd, hsp⟩ := P.regular S
  have hmemJ : ∀ τ ∈ Icc (0 : ℝ) 1, |τ - t0| ≤ δ → τ ∈ Icc a2 b2 := by
    intro τ hτ hτδ
    obtain ⟨h1, h2⟩ := abs_le.1 hτδ
    exact ⟨max_le hτ.1 (by linarith), le_min hτ.2 (by linarith)⟩
  refine ⟨v, δ, hδ0, fun τ hτ hτδ => ⟨?_, hsp τ (hmemJ τ hτ hτδ)⟩, fun w => ?_⟩
  · refine (hvd τ (hmemJ τ hτ hτδ)).mono_of_mem_nhdsWithin ?_
    rw [mem_nhdsWithin]
    refine ⟨Ioo (τ - δ) (τ + δ), isOpen_Ioo, ⟨by linarith, by linarith⟩, fun σ hσ => ?_⟩
    obtain ⟨h1, h2⟩ := abs_le.1 hτδ
    exact ⟨max_le hσ.2.1 (by linarith [hσ.1.1]), le_min hσ.2.2 (by linarith [hσ.1.2])⟩
  · refine (P.euler S hvc hvd hsp w t0 ⟨ha2t, htb2⟩).mono (fun σ hσ => ?_)
    exact ⟨max_le hσ.1.1 (by linarith [hσ.2.1]), le_min hσ.1.2 (by linarith [hσ.2.2])⟩

end

section

open Bundle Manifold Set Filter Metric MeasureTheory
open scoped ContDiff Topology NNReal ENNReal

set_option synthInstance.maxHeartbeats 400000 in

lemma tendsto_clm_apply {X F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {l : Filter X} {f : X → F →L[ℝ] G} {g : X → F}
    {A : F →L[ℝ] G} {b : F} (hf : Tendsto f l (𝓝 A)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x => f x (g x)) l (𝓝 (A b)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := G)).continuous.tendsto (A, b)).comp
    (hf.prodMk_nhds hg)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

set_option synthInstance.maxHeartbeats 400000 in

lemma symmL_self (p : M) (u : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ p u = u := by
  have h := (tangentBundleCore 𝓘(ℝ, E) M).trivializationAt_symmL (R := ℝ) (b₀ := p) (b := p)
    (FiberBundle.mem_baseSet_trivializationAt' p)
  have h2 : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ p =
      (tangentBundleCore 𝓘(ℝ, E) M).coordChange (achart E p) (achart E p) p := h
  rw [h2]
  exact (tangentBundleCore 𝓘(ℝ, E) M).coordChange_self (achart E p) p (mem_chart_source E p) u

set_option synthInstance.maxHeartbeats 400000 in
lemma inner_symmL_aux (p q : M) (h : q = p) (u w : E) :
    @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ q u)
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ q w) =
    @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ u w := by
  subst h
  have h1 := symmL_self q u
  have h2 := symmL_self q w
  exact congrArg₂ (fun a b : E => @inner ℝ (TangentSpace 𝓘(ℝ, E) q) _ a b) h1 h2

set_option synthInstance.maxHeartbeats 400000 in
lemma cm_base (p : M) (u w : E) :
    chartMetric p (extChartAt 𝓘(ℝ, E) p p) u w = @inner ℝ (TangentSpace 𝓘(ℝ, E) p) _ u w :=
  (cm_eq p (mem_extChartAt_target p) u w).trans
    (inner_symmL_aux p _ (extChartAt_to_inv p) u w)

variable [IsRiemannianManifold 𝓘(ℝ, E) M]

set_option synthInstance.maxHeartbeats 400000 in
/-- A shortest segment is a geodesic. -/
lemma seg_geodesic {γ : ℝ → M} {D : ℝ} (hD : 0 ≤ D)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = D * |s - t|) :
    IsGeodesicOn01 (E := E) γ := by
  refine ⟨seg_cont hγ, fun t0 ht0 p hp => ?_⟩
  obtain ⟨v, δ, hδ, h1, h2⟩ := seg_local hD hγ ht0 p hp
  set c : ℝ → E := fun σ => (extChartAt 𝓘(ℝ, E)) p (γ σ) with hc
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hdw : ∀ τ ∈ Icc (0 : ℝ) 1 ∩ Icc (t0 - δ) (t0 + δ), derivWithin c (Icc 0 1) τ = v τ :=
    fun τ hτ => ((h1 τ hτ.1 (abs_le.2 ⟨by linarith [hτ.2.1], by linarith [hτ.2.2]⟩)).1).derivWithin
      (hu τ hτ.1)
  have ht0J : t0 ∈ Icc (0 : ℝ) 1 ∩ Icc (t0 - δ) (t0 + δ) :=
    ⟨ht0, by constructor <;> linarith⟩
  refine ⟨(h1 t0 ht0 (by simp [hδ.le])).1.differentiableWithinAt, fun w => ?_⟩
  have hJ : Icc (0 : ℝ) 1 ∩ Icc (t0 - δ) (t0 + δ) ∈ 𝓝[Icc (0 : ℝ) 1] t0 :=
    inter_mem_nhdsWithin _ (Icc_mem_nhds (by linarith) (by linarith))
  have key := ((h2 w).congr (f₁ := fun τ => chartMetric p (c τ) (derivWithin c (Icc 0 1) τ) w)
    (fun τ hτ => by rw [hdw τ hτ]; rfl) (by rw [hdw t0 ht0J]; rfl)).mono_of_mem_nhdsWithin hJ
  have hsrc : ((extChartAt 𝓘(ℝ, E)) p).source = (chartAt E p).source := extChartAt_source 𝓘(ℝ, E) p
  have hct : c t0 ∈ ((extChartAt 𝓘(ℝ, E)) p).target := ((extChartAt 𝓘(ℝ, E)) p).map_source (by rw [hsrc]; exact hp)
  have hGd : HasFDerivAt (GG p) (fderiv ℝ (GG p) (c t0)) (c t0) :=
    (((GG_smooth p).contDiffAt ((isOpen_extChartAt_target p).mem_nhds hct)).differentiableAt
      (by simp)).hasFDerivAt
  have hpd : HasDerivAt (fun s : ℝ => c t0 + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (c t0)
  have h1' : HasDerivAt (fun s : ℝ => GG p (c t0 + s • w)) (fderiv ℝ (GG p) (c t0) w) 0 :=
    hGd.comp_hasDerivAt_of_eq (f := fun s : ℝ => c t0 + s • w) 0 hpd (by simp)
  have h2' := (h1'.clm_apply (hasDerivAt_const (0 : ℝ) (v t0))).clm_apply
    (hasDerivAt_const (0 : ℝ) (v t0))
  have h3 : HasDerivAt (fun s : ℝ => chartMetric p (c t0 + s • w) (v t0) (v t0))
      (fderiv ℝ (GG p) (c t0) w (v t0) (v t0)) 0 := by
    have hz0 : chartMetric p (c t0) (v t0) 0 = 0 := by
      simpa using cm_smul_right p (c t0) 0 (v t0) (v t0)
    simpa [hz0] using h2'
  have e : 1 / 2 * deriv (fun s : ℝ => chartMetric p (c t0 + s • w)
      (derivWithin c (Icc 0 1) t0) (derivWithin c (Icc 0 1) t0)) 0 =
      fderiv ℝ (GG p) (c t0) w (v t0) (v t0) / 2 := by
    rw [hdw t0 ht0J, h3.deriv]; ring
  rw [e]
  exact key

set_option synthInstance.maxHeartbeats 400000 in
/-- First variation at the endpoint: a segment to a point where the distance to `y` has a
local minimum along `f` starts orthogonally to the image of the differential. -/
lemma ortho {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {N : Type} [TopologicalSpace N] [ChartedSpace E' N] (f : N → M) (x : N)
    (hf : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E) f x) (y : M)
    (hmin : ∀ᶠ x' in 𝓝 x, dist y (f x) ≤ dist y (f x'))
    {γ : ℝ → M} (h0 : γ 0 = f x) (h1 : γ 1 = y)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = dist (f x) y * |s - t|)
    {v0 : E} (hv : HasDerivWithinAt (fun σ => (extChartAt 𝓘(ℝ, E)) (f x) (γ σ)) v0 (Icc 0 1) 0)
    (hsp : cN (f x) ((extChartAt 𝓘(ℝ, E)) (f x) (f x)) v0 = dist (f x) y) (w : E') :
    chartMetric (f x) ((extChartAt 𝓘(ℝ, E)) (f x) (f x)) v0 (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) f x w) = 0 := by
  set p : M := f x with hp
  set e0 : E := (extChartAt 𝓘(ℝ, E)) p p with he0
  set D : ℝ := dist p y with hDd
  set u : E := mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) f x w with hu
  have he0t : e0 ∈ ((extChartAt 𝓘(ℝ, E)) p).target := mem_extChartAt_target p
  obtain ⟨ρ, lam, C, P⟩ := exists_pkg p he0t
  set c : ℝ → E := fun σ => (extChartAt 𝓘(ℝ, E)) p (γ σ) with hc
  set ψx : E' := extChartAt 𝓘(ℝ, E') x x with hψx
  set σ : ℝ → N := fun s => (extChartAt 𝓘(ℝ, E') x).symm (ψx + s • w) with hσ
  set β : ℝ → E := fun s => (extChartAt 𝓘(ℝ, E)) p (f (σ s)) with hβ
  have hσ0 : σ 0 = x := by simp [hσ, hψx]
  have hc0 : c 0 = e0 := by simp [hc, h0, he0, hp]
  have hβ0 : β 0 = e0 := by simp only [hβ, hσ0, he0, hp]
  have hsrc : ((extChartAt 𝓘(ℝ, E)) p).source = (chartAt E p).source := extChartAt_source 𝓘(ℝ, E) p
  -- the derivative of `β`
  have hfd : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, E') 𝓘(ℝ, E) x f)
      (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) f x) ψx := by
    have := hf.hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ] at this
    exact this.hasFDerivAt Filter.univ_mem
  have hlin : HasDerivAt (fun s : ℝ => ψx + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add ψx
  have hβd : HasDerivAt β u 0 :=
    hfd.comp_hasDerivAt_of_eq (f := fun s : ℝ => ψx + s • w) 0 hlin (by simp)
  have hσc : ContinuousAt σ 0 := by
    have h1 : ContinuousAt (extChartAt 𝓘(ℝ, E') x).symm (ψx + (0 : ℝ) • w) := by
      simpa [hψx] using continuousAt_extChartAt_symm (I := 𝓘(ℝ, E')) x
    exact ContinuousAt.comp (f := fun s : ℝ => ψx + s • w) h1 (by fun_prop)
  have hγc := seg_cont hγ
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hγ0 : γ 0 ∈ (chartAt E p).source := by rw [h0]; exact mem_chart_source E p
  have hcw : ContinuousWithinAt c (Icc 0 1) 0 :=
    (continuousAt_extChartAt' (I := 𝓘(ℝ, E)) (by rw [hsrc]; exact hγ0)).comp_continuousWithinAt
      (hγc 0 h01)
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 0 :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self)
  have hle' : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1 \ {0}] 0 :=
    nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one)
      (fun t ht => ⟨Ioc_subset_Icc_self ht, ne_of_gt ht.1⟩))
  have hle'' : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ (fun t ht => ne_of_gt ht)
  -- the key inequality for every `lam'`
  have key : ∀ l : ℝ, D ≤ cN p e0 (v0 - l • u) := by
    intro l
    have hmul : HasDerivAt (fun τ : ℝ => l * τ) l 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul l
    have hβl : HasDerivAt (fun τ : ℝ => β (l * τ)) (l • u) 0 :=
      HasDerivAt.scomp_of_eq (h := fun τ : ℝ => l * τ) 0 hβd hmul (by simp)
    have hmc : ContinuousAt (fun τ : ℝ => l * τ) 0 := hmul.continuousAt
    have hσl : Tendsto (fun τ : ℝ => σ (l * τ)) (𝓝 0) (𝓝 x) := by
      have : ContinuousAt (fun τ : ℝ => σ (l * τ)) 0 :=
        ContinuousAt.comp (g := σ) (f := fun τ : ℝ => l * τ) (by simpa using hσc) hmc
      simpa [ContinuousAt, hσ0] using this
    set z : ℝ → E := fun τ => τ⁻¹ • (c τ - β (l * τ)) with hz
    have hz1 : Tendsto (slope c 0) (𝓝[>] 0) (𝓝 v0) :=
      (hasDerivWithinAt_iff_tendsto_slope.1 hv).mono_left hle'
    have hz2 : Tendsto (slope (fun τ : ℝ => β (l * τ)) 0) (𝓝[>] 0) (𝓝 (l • u)) :=
      (hasDerivAt_iff_tendsto_slope.1 hβl).mono_left hle''
    have hzt : Tendsto z (𝓝[>] 0) (𝓝 (v0 - l • u)) := by
      refine (hz1.sub hz2).congr (fun τ => ?_)
      simp only [slope_def_module, hz, sub_zero, mul_zero, hc0, hβ0, ← smul_sub]
      congr 1; abel
    have hid : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    have hdiff : Tendsto (fun τ : ℝ => c τ - β (l * τ)) (𝓝[>] 0) (𝓝 0) := by
      have := hid.smul hzt
      rw [zero_smul] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ0 : τ ≠ 0 := ne_of_gt hτ
      simp only [hz, smul_smul, mul_inv_cancel₀ hτ0, one_smul]
    have hβt : Tendsto (fun τ : ℝ => β (l * τ)) (𝓝[>] 0) (𝓝 e0) := by
      have := hβl.continuousAt.tendsto
      simp only [mul_zero, hβ0] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    have hGt : Tendsto (fun τ : ℝ => GG p (β (l * τ))) (𝓝[>] 0) (𝓝 (GG p e0)) :=
      (((GG_smooth p).continuousOn.continuousAt
        ((isOpen_extChartAt_target p).mem_nhds he0t)).tendsto).comp hβt
    have hqt : Tendsto (fun τ : ℝ => GG p (β (l * τ)) (z τ) (z τ)) (𝓝[>] 0)
        (𝓝 (GG p e0 (v0 - l • u) (v0 - l • u))) :=
      tendsto_clm_apply (tendsto_clm_apply hGt hzt) hzt
    have hcNt : Tendsto (fun τ : ℝ => cN p (β (l * τ)) (z τ)) (𝓝[>] 0)
        (𝓝 (cN p e0 (v0 - l • u))) :=
      (Real.continuous_sqrt.tendsto _).comp hqt
    have hfac : Tendsto (fun τ : ℝ => 1 + C / lam * ‖c τ - β (l * τ)‖) (𝓝[>] 0)
        (𝓝 (1 + C / lam * ‖(0 : E)‖)) :=
      tendsto_const_nhds.add (hdiff.norm.const_mul _)
    have hrhs := hfac.mul hcNt
    simp only [norm_zero, mul_zero, add_zero, one_mul] at hrhs
    refine ge_of_tendsto hrhs ?_
    -- eventual conditions
    have ev1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Icc (0 : ℝ) 1 ∧ γ τ ∈ (chartAt E p).source ∧
        c τ ∈ ball e0 ρ := by
      have a1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Icc (0 : ℝ) 1 :=
        mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self
      have a2 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), γ τ ∈ (chartAt E p).source :=
        hle ((hγc 0 h01) ((chartAt E p).open_source.mem_nhds hγ0))
      have a3 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), c τ ∈ ball e0 ρ :=
        hle (hcw (by rw [hc0]; exact ball_mem_nhds _ P.ρpos))
      filter_upwards [a1, a2, a3] with τ b1 b2 b3 using ⟨b1, b2, b3⟩
    have ev2 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), dist y (f x) ≤ dist y (f (σ (l * τ))) ∧
        f (σ (l * τ)) ∈ (chartAt E p).source ∧ β (l * τ) ∈ ball e0 ρ := by
      have a1 : ∀ᶠ τ in 𝓝 (0 : ℝ), dist y (f x) ≤ dist y (f (σ (l * τ))) := hσl.eventually hmin
      have a2 : ∀ᶠ τ in 𝓝 (0 : ℝ), f (σ (l * τ)) ∈ (chartAt E p).source :=
        (hf.continuousAt.tendsto.comp hσl).eventually
          ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))
      have a3 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), β (l * τ) ∈ ball e0 ρ :=
        hβt.eventually (ball_mem_nhds _ P.ρpos)
      filter_upwards [nhdsWithin_le_nhds a1, nhdsWithin_le_nhds a2, a3] with τ b1 b2 b3
        using ⟨b1, b2, b3⟩
    filter_upwards [ev1, ev2, self_mem_nhdsWithin] with τ ⟨b1, b2, b3⟩ ⟨d1, d2, d3⟩ hτ
    have hτ0 : (0 : ℝ) < τ := hτ
    have e1 : ((extChartAt 𝓘(ℝ, E)) p).symm (c τ) = γ τ := ((extChartAt 𝓘(ℝ, E)) p).left_inv (by rw [hsrc]; exact b2)
    have e2 : ((extChartAt 𝓘(ℝ, E)) p).symm (β (l * τ)) = f (σ (l * τ)) := ((extChartAt 𝓘(ℝ, E)) p).left_inv (by rw [hsrc]; exact d2)
    have hd := P.dist_le d3 b3
    rw [e1, e2] at hd
    have h3 : dist (γ τ) y = D * (1 - τ) := by
      have := hγ τ b1 1 ⟨zero_le_one, le_rfl⟩
      rw [h1, abs_of_nonpos (by linarith [b1.2])] at this
      rw [this]; ring
    have h4 : D * τ ≤ dist (f (σ (l * τ))) (γ τ) := by
      have t1 : dist y (f (σ (l * τ))) ≤ dist y (γ τ) + dist (γ τ) (f (σ (l * τ))) :=
        dist_triangle _ _ _
      have t2 : dist y (f x) = D := by rw [hDd, dist_comm]
      rw [dist_comm y (γ τ), h3, dist_comm (γ τ)] at t1
      linarith
    have h5 : cN p (β (l * τ)) (z τ) = τ⁻¹ * cN p (β (l * τ)) (c τ - β (l * τ)) := by
      simp only [hz]
      rw [cN_smul, abs_of_pos (inv_pos.2 hτ0)]
    rw [h5]
    have h6 : D * τ ≤ (1 + C / lam * ‖c τ - β (l * τ)‖) * cN p (β (l * τ)) (c τ - β (l * τ)) :=
      h4.trans hd
    have h7 : D = τ⁻¹ * (D * τ) := by field_simp
    rw [h7]
    calc τ⁻¹ * (D * τ) ≤ τ⁻¹ * ((1 + C / lam * ‖c τ - β (l * τ)‖) *
          cN p (β (l * τ)) (c τ - β (l * τ))) :=
          mul_le_mul_of_nonneg_left h6 (inv_pos.2 hτ0).le
      _ = _ := by ring
  -- expand the square
  set A : ℝ := chartMetric p e0 v0 u with hA
  set B : ℝ := chartMetric p e0 u u with hB
  have hB0 : 0 ≤ B := cm_nonneg p e0 u
  have hD0 : 0 ≤ D := dist_nonneg
  have hvv : chartMetric p e0 v0 v0 = D ^ 2 := by rw [← cN_sq, hsp]
  have hq : ∀ l : ℝ, 2 * l * A ≤ l ^ 2 * B := by
    intro l
    have h := key l
    have h2 : D ^ 2 ≤ cN p e0 (v0 - l • u) ^ 2 := pow_le_pow_left₀ hD0 h 2
    rw [cN_sq] at h2
    have hs : v0 - l • u = v0 + (-l) • u := by simp [sub_eq_add_neg]
    rw [hs] at h2
    simp only [cm_add_left, cm_add_right, cm_smul_left, cm_smul_right, cm_symm p e0 u v0,
      hvv] at h2
    nlinarith
  have h := hq (A / (B + 1))
  have hB1 : 0 < B + 1 := by linarith
  set t : ℝ := A / (B + 1) with ht
  have hA' : A = t * (B + 1) := by rw [ht]; field_simp
  rw [hA'] at h
  have ht0 : t = 0 := by
    have : t ^ 2 * (B + 2) ≤ 0 := by nlinarith
    have h2 : t ^ 2 ≤ 0 := by
      by_contra hne
      push Not at hne
      nlinarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h2 (sq_nonneg t))
  rw [hA', ht0, zero_mul]

end

section

open Bundle Manifold Set Filter Metric MeasureTheory
open scoped ContDiff Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {N : Type} [TopologicalSpace N] [ChartedSpace E' N]

set_option synthInstance.maxHeartbeats 400000 in

/-- The local-minimum criterion. -/
lemma reaches_of_min (f : N → M) (x : N) (hf : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E) f x) (y : M)
    (hmin : ∀ᶠ x' in 𝓝 x, dist y (f x) ≤ dist y (f x')) :
    NormalExpReaches (E := E) (E' := E') f x y := by
  obtain ⟨γ, h0, h1, hγ⟩ := exists_seg (E := E) (f x) y
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hγ0 : γ 0 ∈ (chartAt E (f x)).source := by rw [h0]; exact mem_chart_source E (f x)
  obtain ⟨v, δ, hδ, hloc, -⟩ := seg_local dist_nonneg hγ h01 (f x) hγ0
  obtain ⟨hvd, hsp⟩ := hloc 0 h01 (by simp [hδ.le])
  rw [h0] at hsp
  refine ⟨v 0, fun w => ?_, γ, seg_geodesic dist_nonneg hγ, h0, h1, ?_⟩
  · have := ortho f x hf y hmin h0 h1 hγ hvd hsp w
    exact (cm_base (f x) (v 0) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) f x w)).symm.trans this
  · refine ⟨(seg_cont hγ) 0 h01, ?_⟩
    have hvd' : HasDerivWithinAt (fun σ => (extChartAt 𝓘(ℝ, E)) (γ 0) (γ σ)) (v 0) (Icc 0 1) 0 := by
      rw [h0]; exact hvd
    have h2 := hvd'.hasFDerivWithinAt
    simp only [mfld_simps]
    exact h2

set_option synthInstance.maxHeartbeats 400000 in
theorem solution_aux : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {N : Type} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N] [Nonempty N]
    (f : N → M), ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ f →
    (∀ (x : N) (y : M), (∀ᶠ x' in 𝓝 x, dist y (f x) ≤ dist y (f x')) →
      NormalExpReaches (E := E) (E' := E') f x y) ∧
    (IsClosed (Set.range f) → ∀ y : M, ∃ x : N, NormalExpReaches (E := E) (E' := E') f x y) := by
  intro E _ _ _ M _ _ _ _ _ _ _ E' _ _ N _ _ _ _ f hf
  have hfd : ∀ x, MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E) f x :=
    fun x => (hf x).mdifferentiableAt (by simp)
  refine ⟨fun x y hmin => reaches_of_min f x (hfd x) y hmin, fun hcl y => ?_⟩
  have : ProperSpace M := ⟨fun p r => compact_ball (E := E) p r⟩
  obtain ⟨z, ⟨x, rfl⟩, hz⟩ := hcl.exists_infDist_eq_dist (range_nonempty f) y
  refine ⟨x, reaches_of_min f x (hfd x) y (Eventually.of_forall (fun x' => ?_))⟩
  rw [← hz]
  exact Metric.infDist_le_dist_of_mem (mem_range_self x')

end

end OMA.P_mo_12900_c2

theorem OMA.solution : type_of% @OMA.S_mo_12900_c2.main := by
  exact OMA.P_mo_12900_c2.solution_aux
