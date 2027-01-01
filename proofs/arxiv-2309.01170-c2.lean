import OMAStatements.S_arxiv_2309_01170_c2
import Mathlib

/-! Proof: the facet areas of a box are products of side lengths, and that system is solved explicitly; the second part uses
the cross `[-2,2] × [-1,1] ∪ [-1,1] × [-2,2]` and its convex hull, an octagon. -/

namespace HeisProof
open MeasureTheory OMA.S_arxiv_2309_01170_c2

variable {n : ℕ}

/-- symplectic form -/
def om (z w : Hor n) : ℝ := ∑ l, (z (.inr l) * w (.inl l) - z (.inl l) * w (.inr l))

lemma om_self (z : Hor n) : om z z = 0 := by simp [om, mul_comm]
lemma om_add_right (z w w' : Hor n) : om z (w + w') = om z w + om z w' := by
  simp only [om, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma om_add_left (z w w' : Hor n) : om (z + w) w' = om z w' + om w w' := by
  simp only [om, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma om_smul_right (r : ℝ) (z w : Hor n) : om z (r • w) = r * om z w := by
  simp only [om, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma om_neg_left (z w : Hor n) : om (-z) w = -om z w := by
  simp only [om, Pi.neg_apply, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma mul_eq (g h : Heis n) : mul g h = (g.1 + h.1, g.2 + h.2 + (1 / 2) * om g.1 h.1) := rfl

/-- two points of one horizontal plane that lie on a common horizontal line -/
lemma key (g : Heis n) (z z' : Hor n) (h : mul g (z', 0) ∈ plane (mul g (z, 0))) (r : ℝ) :
    om z z' = 0 ∧ mul (mul g (z, 0)) (dil r (mul (inv (mul g (z, 0))) (mul g (z', 0)))) =
      mul g ((1 - r) • z + r • z', 0) := by
  obtain ⟨w, hw⟩ := h
  simp only [mul_eq, Prod.mk.injEq] at hw
  obtain ⟨h1, h2⟩ := hw
  have h3 : z' = z + w := by
    have : g.1 + z' = g.1 + (z + w) := by rw [h1]; abel
    exact add_left_cancel this
  have h4 : om z w = 0 := by
    rw [h3, om_add_right, om_add_left] at h2; linarith
  have h5 : om z z' = 0 := by rw [h3, om_add_right, om_self, h4, add_zero]
  refine ⟨h5, ?_⟩
  have hw' : -(g.1 + z) + (g.1 + z') = w := by rw [h3]; abel
  have e0 : mul (inv (mul g (z, 0))) (mul g (z', 0)) = (w, 0) := by
    simp only [mul_eq, inv, Prod.mk.injEq]
    refine ⟨hw', ?_⟩
    rw [h3]
    simp only [om_neg_left, om_add_right, om_add_left, om_self, h4]
    have : om z g.1 = - om g.1 z := by
      simp only [om, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; ring
  rw [e0]
  simp only [mul_eq, dil, Prod.mk.injEq]
  have e1 : (1 - r) • z + r • z' = z + r • w := by rw [h3]; module
  refine ⟨by rw [e1]; abel, ?_⟩
  rw [e1, om_add_right, om_add_left, om_smul_right, om_smul_right, h4]; ring

lemma hconvex_place (g : Heis n) (K : Set (Hor n))
    (hK : ∀ z ∈ K, ∀ z' ∈ K, om z z' = 0 → ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 - r) • z + r • z' ∈ K) :
    HConvex (place g K) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨⟨z', hz', rfl⟩, hp⟩ r hr
  obtain ⟨h1, h2⟩ := key g z z' hp r
  simp only
  rw [h2]
  exact ⟨_, hK z hz z' hz' h1 r hr, rfl⟩

lemma box_convex (a : Hor n) {z z' : Hor n} (hz : z ∈ box a) (hz' : z' ∈ box a) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (1 - r) • z + r • z' ∈ box a := by
  intro i
  have h1 := abs_le.1 (hz i)
  have h2 := abs_le.1 (hz' i)
  obtain ⟨h0, h3⟩ := hr
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [abs_le]
  constructor <;> nlinarith

lemma facet_eq (a : Hor n) (ha : ∀ i, 0 < a i) (i : Fin n ⊕ Fin n) (s : ℝ) (hs : |s| = 1) :
    facet a i s = ENNReal.ofReal (∏ j : {j // j ≠ i}, a j) := by
  have : (fun (z : Hor n) (j : {j // j ≠ i}) => z j) '' {z ∈ box a | z i = s * a i / 2} =
      Set.pi Set.univ fun j : {j // j ≠ i} => Set.Icc (-(a j / 2)) (a j / 2) := by
    ext y
    constructor
    · rintro ⟨z, ⟨hz, -⟩, rfl⟩ j -
      exact abs_le.1 (hz j)
    · intro hy
      refine ⟨fun j => if h : j = i then s * a i / 2 else y ⟨j, h⟩, ⟨fun j => ?_, by simp⟩, ?_⟩
      · by_cases h : j = i
        · subst h
          simp only [dif_pos]
          rw [abs_div, abs_mul, hs, one_mul, abs_of_pos (ha j)]; simp
        · simp only [dif_neg h]
          exact abs_le.2 (hy ⟨j, h⟩ trivial)
      · funext j; simp [j.2]
  rw [facet, this, Set.pi_univ_Icc, Real.volume_Icc_pi, ENNReal.ofReal_prod_of_nonneg (f := fun j : {j // j ≠ i} => a j)
    fun j _ => (ha j).le]
  exact Finset.prod_congr rfl fun j _ => by congr 1; ring

lemma prod_split (a : Hor n) (i : Fin n ⊕ Fin n) : a i * ∏ j : {j // j ≠ i}, a j = ∏ j, a j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  exact (Finset.prod_subtype _ (by simp) _).symm

/-- the mass at `e_k` of a combination of point masses at `± e_i` -/
lemma mass (u v : Fin n ⊕ Fin n → ENNReal) (k : Fin n ⊕ Fin n) :
    (∑ i, (u i • Measure.dirac (Pi.single i (1 : ℝ) : Hor n) + v i • Measure.dirac (Pi.single i (-1 : ℝ) : Hor n)))
      {Pi.single k (1 : ℝ)} = u k := by
  have h1 : ∀ i, (Pi.single i (1 : ℝ) : Hor n) = Pi.single k 1 ↔ i = k := by
    intro i
    constructor
    · intro h
      by_contra hik
      have := congrFun h i
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hik] at this
      exact one_ne_zero this
    · rintro rfl; rfl
  have h2 : ∀ i, ¬ (Pi.single i (-1 : ℝ) : Hor n) = Pi.single k 1 := by
    intro i h
    have := congrFun h i
    rw [Pi.single_eq_same] at this
    by_cases hik : i = k
    · subst hik; rw [Pi.single_eq_same] at this; norm_num at this
    · rw [Pi.single_eq_of_ne hik] at this; norm_num at this
  rw [Measure.finsetSum_apply]
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, smul_eq_mul, Set.indicator_apply,
    Set.mem_singleton_iff, h1, h2, Pi.one_apply]
  simp

lemma surface_iff (a c : Hor n) (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 < c i) :
    surface a = ∑ i, ENNReal.ofReal (c i) • (Measure.dirac (Pi.single i 1) + Measure.dirac (Pi.single i (-1))) ↔
      ∀ i, ∏ j, a j = a i * c i := by
  have hp : ∀ i : Fin n ⊕ Fin n, 0 < ∏ j : {j // j ≠ i}, a j := fun i => Finset.prod_pos fun j _ => ha j
  constructor
  · intro h k
    have h1 := congrArg (fun m : Measure (Hor n) => m {Pi.single k (1 : ℝ)}) h
    simp only [surface, smul_add] at h1
    rw [mass, mass, facet_eq a ha k 1 (by simp), ENNReal.ofReal_eq_ofReal_iff (hp k).le (hc k).le] at h1
    rw [← prod_split a k, h1]
  · intro h
    rw [surface]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∏ j : {j // j ≠ i}, a j = c i := by
      have := h i
      rw [← prod_split a i] at this
      exact mul_left_cancel₀ (ha i).ne' this
    rw [facet_eq a ha i 1 (by simp), facet_eq a ha i (-1) (by simp), h1, smul_add]

lemma solve (c : Hor n) (hn : 1 ≤ n) (hc : ∀ i, 0 < c i) :
    ∃! a : Hor n, (∀ i, 0 < a i) ∧ ∀ i, ∏ j, a j = a i * c i := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card (Fin n ⊕ Fin n) = m + 1 ∧ m ≠ 0 := by
    refine ⟨n + n - 1, ?_, by omega⟩
    simp; omega
  have hP : 0 < ∏ i, c i := Finset.prod_pos fun i _ => hc i
  have main : ∀ V : ℝ, 0 < V → (V = ∏ i, V / c i ↔ V ^ m = ∏ i, c i) := by
    intro V hV
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hm.1, eq_div_iff hP.ne', pow_succ, mul_comm]
    exact ⟨fun h => (mul_right_cancel₀ hV.ne' h).symm, fun h => by rw [h]⟩
  set V := (∏ i, c i) ^ ((m : ℝ)⁻¹) with hV
  have hVp : 0 < V := Real.rpow_pos_of_pos hP _
  have hVm : V ^ m = ∏ i, c i := Real.rpow_inv_natCast_pow hP.le hm.2
  refine ⟨fun i => V / c i, ⟨fun i => div_pos hVp (hc i), fun i => ?_⟩, ?_⟩
  · rw [← (main V hVp).2 hVm, div_mul_cancel₀ _ (hc i).ne']
  · rintro b ⟨hb, hb'⟩
    have hW : 0 < ∏ j, b j := Finset.prod_pos fun i _ => hb i
    have h1 : ∀ i, b i = (∏ j, b j) / c i := fun i => by rw [hb' i, mul_div_cancel_right₀ _ (hc i).ne']
    have h2 : (∏ j, b j) = ∏ i, (∏ j, b j) / c i := Finset.prod_congr rfl fun i _ => h1 i
    have h3 := (main _ hW).1 h2
    have h4 : ∏ j, b j = V := (pow_left_inj₀ hW.le hVp.le hm.2).1 (h3.trans hVm.symm)
    funext i
    rw [h1 i, h4]

/-! ### the cross and the octagon -/

/-- the rectangle `|x| ≤ p`, `|y| ≤ q` -/
def rect (p q : ℝ) : Set (Hor 1) := {z | |z (.inl 0)| ≤ p ∧ |z (.inr 0)| ≤ q}
/-- the cross -/
def cross : Set (Hor 1) := rect 2 1 ∪ rect 1 2
/-- its convex hull -/
def octagon : Set (Hor 1) := rect 2 2 ∩ {z | |z (.inl 0)| + |z (.inr 0)| ≤ 3}

lemma comb_abs {x y r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : |(1 - r) * x + r * y| ≤ (1 - r) * |x| + r * |y| := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hr.2), abs_of_nonneg hr.1]

lemma rect_convex {p q : ℝ} {z z' : Hor 1} (hz : z ∈ rect p q) (hz' : z' ∈ rect p q) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : (1 - r) • z + r • z' ∈ rect p q := by
  obtain ⟨h1, h2⟩ := hz
  obtain ⟨h3, h4⟩ := hz'
  have h5 := hr.1
  have h6 := hr.2
  refine ⟨(comb_abs hr).trans ?_, (comb_abs hr).trans ?_⟩ <;> nlinarith

lemma octagon_convex {z z' : Hor 1} (hz : z ∈ octagon) (hz' : z' ∈ octagon) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : (1 - r) • z + r • z' ∈ octagon := by
  refine ⟨rect_convex hz.1 hz'.1 hr, (add_le_add (comb_abs hr) (comb_abs hr)).trans ?_⟩
  have h1 : |z (.inl 0)| + |z (.inr 0)| ≤ 3 := hz.2
  have h2 : |z' (.inl 0)| + |z' (.inr 0)| ≤ 3 := hz'.2
  have h5 := hr.1
  have h6 := hr.2
  nlinarith

lemma comparable {x y x' y' : ℝ} (h : y * x' = x * y') : (|x| ≤ |x'| ∧ |y| ≤ |y'|) ∨ (|x'| ≤ |x| ∧ |y'| ≤ |y|) := by
  have h' : |y| * |x'| = |x| * |y'| := by rw [← abs_mul, ← abs_mul, h]
  have a1 := abs_nonneg x
  have a2 := abs_nonneg y
  have a3 := abs_nonneg x'
  have a4 := abs_nonneg y'
  rcases le_total |x| |x'| with h1 | h1 <;> rcases le_total |y| |y'| with h2 | h2
  · exact .inl ⟨h1, h2⟩
  · rcases eq_or_lt_of_le h1 with h3 | h3
    · exact .inr ⟨h3.ge, h2⟩
    · rcases eq_or_lt_of_le h2 with h4 | h4
      · exact .inl ⟨h1, h4.ge⟩
      · exfalso; nlinarith
  · rcases eq_or_lt_of_le h1 with h3 | h3
    · exact .inl ⟨h3.ge, h2⟩
    · rcases eq_or_lt_of_le h2 with h4 | h4
      · exact .inr ⟨h1, h4.ge⟩
      · exfalso; nlinarith
  · exact .inr ⟨h1, h2⟩

lemma cross_line {z z' : Hor 1} (hz : z ∈ cross) (hz' : z' ∈ cross) (h : om z z' = 0) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : (1 - r) • z + r • z' ∈ cross := by
  have h1 : z (.inr 0) * z' (.inl 0) = z (.inl 0) * z' (.inr 0) := by
    simp only [om, Fin.sum_univ_one] at h; linarith
  have h2 : (z ∈ rect 2 1 ∧ z' ∈ rect 2 1) ∨ (z ∈ rect 1 2 ∧ z' ∈ rect 1 2) := by
    rcases comparable h1 with ⟨a, b⟩ | ⟨a, b⟩
    · rcases hz' with h3 | h3
      · exact .inl ⟨⟨a.trans h3.1, b.trans h3.2⟩, h3⟩
      · exact .inr ⟨⟨a.trans h3.1, b.trans h3.2⟩, h3⟩
    · rcases hz with h3 | h3
      · exact .inl ⟨h3, ⟨a.trans h3.1, b.trans h3.2⟩⟩
      · exact .inr ⟨h3, ⟨a.trans h3.1, b.trans h3.2⟩⟩
  rcases h2 with h3 | h3
  · exact .inl (rect_convex h3.1 h3.2 hr)
  · exact .inr (rect_convex h3.1 h3.2 hr)

lemma rect_closed (p q : ℝ) : IsClosed (rect p q) := by
  have h1 : IsClosed {z : Hor 1 | |z (.inl 0)| ≤ p} := isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {z : Hor 1 | |z (.inr 0)| ≤ q} := isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

lemma rect_compact (p q : ℝ) : IsCompact (rect p q) := by
  refine (isCompact_univ_pi (X := fun _ : Fin 1 ⊕ Fin 1 => ℝ)
    (fun _ => isCompact_Icc (a := -(max p q)) (b := max p q))).of_isClosed_subset (rect_closed p q) ?_
  rintro z ⟨h1, h2⟩ i -
  rcases i with i | i
  · rw [Subsingleton.elim i 0]; exact abs_le.1 (h1.trans (le_max_left _ _))
  · rw [Subsingleton.elim i 0]; exact abs_le.1 (h2.trans (le_max_right _ _))

lemma cross_sub : cross ⊆ octagon := by
  rintro z (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨⟨h1, h2.trans (by norm_num)⟩, (add_le_add h1 h2).trans (by norm_num)⟩
  · exact ⟨⟨h1.trans (by norm_num), h2⟩, (add_le_add h1 h2).trans (by norm_num)⟩

lemma cross_int : (interior cross).Nonempty := by
  refine ⟨0, mem_interior.2 ⟨Metric.ball 0 1, ?_, Metric.isOpen_ball, by simp⟩⟩
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have h : ∀ i, |z i| ≤ 1 := fun i => (norm_le_pi_norm z i).trans hz.le
  exact .inl ⟨(h _).trans (by norm_num), h _⟩

lemma octagon_compact : IsCompact octagon :=
  (rect_compact 2 2).inter_right (isClosed_le (by fun_prop) continuous_const)

lemma signed (v : ℝ) (p : ℝ) (hp : 0 ≤ p) : ∃ x : ℝ, |x| = p ∧ x * v = p * |v| := by
  rcases le_total 0 v with h | h
  · exact ⟨p, abs_of_nonneg hp, by rw [abs_of_nonneg h]⟩
  · exact ⟨-p, by rw [abs_neg, abs_of_nonneg hp], by rw [abs_of_nonpos h]; ring⟩

lemma support_eq (v : Hor 1) : support cross v = support octagon v := by
  have hcont : Continuous fun z : Hor 1 => ∑ i, z i * v i := by fun_prop
  have hbdd : BddAbove ((fun z : Hor 1 => ∑ i, z i * v i) '' octagon) := (octagon_compact.image hcont).bddAbove
  have hne : cross.Nonempty := cross_int.mono interior_subset
  refine le_antisymm (csSup_le_csSup hbdd (hne.image _) (Set.image_mono cross_sub)) ?_
  refine csSup_le ((hne.mono cross_sub).image _) ?_
  rintro _ ⟨z, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
  have h3' : |z (.inl 0)| + |z (.inr 0)| ≤ 3 := h3
  have hb := hbdd.mono (Set.image_mono cross_sub)
  have e : ∀ w : Hor 1, ∑ i, w i * v i = w (.inl 0) * v (.inl 0) + w (.inr 0) * v (.inr 0) := by
    intro w; simp [Fintype.sum_sum_type]
  have i1 : z (.inl 0) * v (.inl 0) ≤ |z (.inl 0)| * |v (.inl 0)| := by rw [← abs_mul]; exact le_abs_self _
  have i2 : z (.inr 0) * v (.inr 0) ≤ |z (.inr 0)| * |v (.inr 0)| := by rw [← abs_mul]; exact le_abs_self _
  have a1 := abs_nonneg (v (.inl 0))
  have a2 := abs_nonneg (v (.inr 0))
  have a3 := abs_nonneg (z (.inl 0))
  have a4 := abs_nonneg (z (.inr 0))
  rcases le_total |v (.inr 0)| |v (.inl 0)| with h | h
  · obtain ⟨x, hx, hx'⟩ := signed (v (.inl 0)) 2 (by norm_num)
    obtain ⟨y, hy, hy'⟩ := signed (v (.inr 0)) 1 (by norm_num)
    refine le_trans ?_ (le_csSup hb ⟨Sum.elim (fun _ => x) (fun _ => y), .inl ⟨hx.le, hy.le⟩, rfl⟩)
    simp only [e, Sum.elim_inl, Sum.elim_inr, hx', hy']
    nlinarith
  · obtain ⟨x, hx, hx'⟩ := signed (v (.inl 0)) 1 (by norm_num)
    obtain ⟨y, hy, hy'⟩ := signed (v (.inr 0)) 2 (by norm_num)
    refine le_trans ?_ (le_csSup hb ⟨Sum.elim (fun _ => x) (fun _ => y), .inr ⟨hx.le, hy.le⟩, rfl⟩)
    simp only [e, Sum.elim_inl, Sum.elim_inr, hx', hy']
    nlinarith

lemma not_sub : ¬ octagon ⊆ cross := by
  intro h
  have h1 : (fun _ => 3 / 2 : Hor 1) ∈ cross := h ⟨⟨by norm_num [abs_of_pos], by norm_num [abs_of_pos]⟩, by
    simp only [Set.mem_ofPred_eq]; norm_num [abs_of_pos]⟩
  rcases h1 with ⟨-, h2⟩ | ⟨h2, -⟩ <;> norm_num [abs_of_pos] at h2

end HeisProof

open HeisProof OMA.S_arxiv_2309_01170_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01170_c2.main := by
  refine ⟨fun n c hn hc => ⟨?_, fun a g => ⟨?_, ?_⟩⟩, cross, octagon, ?_, octagon_compact, cross_int,
    cross_int.mono (interior_mono cross_sub), ?_, ?_, support_eq, cross_sub, not_sub⟩
  · obtain ⟨a, ⟨h1, h2⟩, h3⟩ := solve c hn hc
    exact ⟨a, ⟨h1, (surface_iff a c h1 hc).2 h2⟩, fun b hb => h3 b ⟨hb.1, (surface_iff b c hb.1 hc).1 hb.2⟩⟩
  · rintro _ ⟨z, -, rfl⟩
    exact ⟨z, rfl⟩
  · exact hconvex_place g _ fun z hz z' hz' _ r hr => box_convex a hz hz' hr
  · exact (rect_compact 2 1).union (rect_compact 1 2)
  · exact hconvex_place 0 _ fun z hz z' hz' h r hr => cross_line hz hz' h hr
  · exact hconvex_place 0 _ fun z hz z' hz' _ r hr => octagon_convex hz hz' hr
