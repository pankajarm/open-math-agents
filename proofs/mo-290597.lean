import OMAStatements.S_mo_290597
import Mathlib

namespace OMA.W3008

open OMA.S_mo_290597

variable {n : ℕ}

def bv (i : Fin n) : Point n := fun j => if i = j then (1 : ℝ) else 0

def D2 (g : Point n → ℝ) (x v : Point n) (ε : ℝ) : ℝ :=
  g (x + ε • v) + g (x - ε • v) - 2 * g x

lemma aff_add (f : Form n) (x w : Point n) : f (x + w) = f x + f.linear w := by
  have h := f.map_vadd x w
  rw [vadd_eq_add, vadd_eq_add] at h
  rw [add_comm x w, h, add_comm]

lemma aff_sub (f : Form n) (x w : Point n) : f (x - w) = f x - f.linear w := by
  rw [sub_eq_add_neg, aff_add, map_neg, ← sub_eq_add_neg]

lemma aff_zero (f : Form n) (x : Point n) : f x = f 0 + f.linear x := by
  rw [← aff_add, zero_add]

lemma lin_coord (g : Point n →ₗ[ℝ] ℝ) (z : Point n) : g z = ∑ i, z i * g (bv i) := by
  rw [LinearMap.pi_apply_eq_sum_univ]
  rfl

lemma D2_affine (f : Form n) (x v : Point n) (ε : ℝ) : D2 f x v ε = 0 := by
  unfold D2
  rw [aff_add, aff_sub]
  ring

lemma D2_min_le (l r : Form n) (x v : Point n) (ε : ℝ) :
    D2 (fun y => min (l y) (r y)) x v ε ≤ 0 := by
  unfold D2
  simp only [aff_add, aff_sub]
  rcases le_total (l x) (r x) with h | h
  · rw [min_eq_left h]
    have h1 := min_le_left (l x + l.linear (ε • v)) (r x + r.linear (ε • v))
    have h2 := min_le_left (l x - l.linear (ε • v)) (r x - r.linear (ε • v))
    linarith
  · rw [min_eq_right h]
    have h1 := min_le_right (l x + l.linear (ε • v)) (r x + r.linear (ε • v))
    have h2 := min_le_right (l x - l.linear (ε • v)) (r x - r.linear (ε • v))
    linarith

lemma D2_min_neg (l r : Form n) (x v : Point n) (ε : ℝ) (hε : 0 < ε) (hx : l x = r x)
    (hv : l.linear v ≠ r.linear v) : D2 (fun y => min (l y) (r y)) x v ε < 0 := by
  unfold D2
  simp only [aff_add, aff_sub, map_smul, smul_eq_mul, hx, min_self]
  rcases lt_or_gt_of_ne hv with h | h
  · have e1 : min (r x + ε * l.linear v) (r x + ε * r.linear v) = r x + ε * l.linear v :=
      min_eq_left (by nlinarith)
    have e2 : min (r x - ε * l.linear v) (r x - ε * r.linear v) = r x - ε * r.linear v :=
      min_eq_right (by nlinarith)
    rw [e1, e2]
    nlinarith
  · have e1 : min (r x + ε * l.linear v) (r x + ε * r.linear v) = r x + ε * r.linear v :=
      min_eq_right (by nlinarith)
    have e2 : min (r x - ε * l.linear v) (r x - ε * r.linear v) = r x - ε * l.linear v :=
      min_eq_left (by nlinarith)
    rw [e1, e2]
    nlinarith

section value

variable {ι : Type} [Fintype ι] [Nonempty ι]

lemma value_le (p : ι → Form n) (x : Point n) (i : ι) : value p x ≤ p i x :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma value_mem (p : ι → Form n) (x : Point n) : ∃ i, p i x = value p x := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image fun i => p i x) (Finset.univ_nonempty.image _))
  exact ⟨i, hi⟩

lemma value_eq_of (p : ι → Form n) (x : Point n) (E : ℝ) (h1 : ∀ i, E ≤ p i x)
    (h2 : ∃ i, p i x = E) : value p x = E := by
  obtain ⟨i, hi⟩ := h2
  refine le_antisymm (hi ▸ value_le p x i) ?_
  apply Finset.le_min'
  intro y hy
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
  exact h1 j

lemma local_affine (p : ι → Form n) (x v : Point n)
    (h : ∀ i j, p i x = value p x → p j x = value p x → (p i).linear = (p j).linear) :
    ∃ ε > 0, D2 (value p) x v ε = 0 := by
  obtain ⟨i0, hi0⟩ := value_mem p x
  have heq : ∀ i, p i x = value p x → p i = p i0 := by
    intro i hi
    have hl := h i i0 hi hi0
    ext y
    have e1 := aff_add (p i) x (y - x)
    have e2 := aff_add (p i0) x (y - x)
    rw [add_sub_cancel] at e1 e2
    rw [e1, e2, hl, hi, hi0]
  have hev : ∀ᶠ t in nhds (0 : ℝ), ∀ i, value p x < p i x →
      p i0 (x + t • v) < p i (x + t • v) := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : value p x < p i x
    · have hcont : Continuous (fun t : ℝ => p i (x + t • v) - p i0 (x + t • v)) := by
        simp only [aff_add, map_smul, smul_eq_mul]
        fun_prop
      have h0 : (0 : ℝ) < (fun t : ℝ => p i (x + t • v) - p i0 (x + t • v)) 0 := by
        simp only [zero_smul, add_zero]
        linarith
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds h0)] with t ht
      intro _
      linarith
    · exact Filter.Eventually.of_forall (fun t h' => absurd h' hi)
  have hneg : Filter.Tendsto (fun t : ℝ => -t) (nhds 0) (nhds 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have hev2 := hev.and (hneg.eventually hev)
  obtain ⟨ε, hε, hεpos⟩ :=
    ((hev2.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  have hval : ∀ t : ℝ, (∀ i, value p x < p i x → p i0 (x + t • v) < p i (x + t • v)) →
      value p (x + t • v) = p i0 (x + t • v) := by
    intro t ht
    apply value_eq_of
    · intro i
      by_cases hi : value p x < p i x
      · exact (ht i hi).le
      · have : p i x = value p x := le_antisymm (not_lt.mp hi) (value_le p x i)
        rw [heq i this]
    · exact ⟨i0, rfl⟩
  refine ⟨ε, hεpos, ?_⟩
  unfold D2
  have hm : x - ε • v = x + (-ε) • v := by rw [neg_smul, ← sub_eq_add_neg]
  rw [hval ε hε.1, hm, hval (-ε) hε.2, aff_add, aff_add, ← hi0]
  simp only [map_smul, smul_eq_mul]
  ring

end value

lemma lin_eq_zero_of (g : Point n →ₗ[ℝ] ℝ) (h : ∀ i, g (bv i) = 0) : g = 0 := by
  refine LinearMap.ext (fun z => ?_)
  rw [lin_coord]
  simp [h]

lemma cover {τ : Type} (T : Finset τ) (ψ : τ → Form n) (φ : Form n) (m : Fin n)
    (hm : φ.linear (bv m) ≠ 0)
    (hcov : ∀ y, φ y = 0 → ∃ t ∈ T, ψ t y = 0) :
    ∃ t ∈ T, ∀ y, φ y = 0 → ψ t y = 0 := by
  set α := φ.linear (bv m) with hα
  let proj : Point n → Point n := fun z => z - (φ z / α) • bv m
  have hproj : ∀ z, φ (proj z) = 0 := by
    intro z
    simp only [proj]
    rw [aff_sub, map_smul, smul_eq_mul, ← hα]
    field_simp
    ring
  have hprojy : ∀ y, φ y = 0 → proj y = y := by
    intro y hy
    simp [proj, hy]
  let c0 : τ → ℝ := fun t => ψ t 0 - (φ 0 / α) * (ψ t).linear (bv m)
  let ci : τ → Fin n → ℝ := fun t i => (ψ t).linear (bv i) - (φ.linear (bv i) / α) * (ψ t).linear (bv m)
  have hg : ∀ t z, ψ t (proj z) = c0 t + ∑ i, z i * ci t i := by
    intro t z
    simp only [proj, c0, ci]
    rw [aff_sub, aff_zero (ψ t) z, map_smul, smul_eq_mul, aff_zero φ z, lin_coord (ψ t).linear z,
      lin_coord φ.linear z]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [add_div, Finset.sum_div]
    have : ∑ i, z i * (φ.linear (bv i) / α * (ψ t).linear (bv m)) =
        (∑ i, z i * φ.linear (bv i) / α) * (ψ t).linear (bv m) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [this]
    ring
  let P : τ → MvPolynomial (Fin n) ℝ := fun t =>
    MvPolynomial.C (c0 t) + ∑ i, MvPolynomial.C (ci t i) * MvPolynomial.X i
  have hP : ∀ t z, MvPolynomial.eval z (P t) = ψ t (proj z) := by
    intro t z
    rw [hg]
    simp only [P, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have hQ : (∏ t ∈ T, P t) = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_prod, map_zero]
    obtain ⟨t, ht, hz⟩ := hcov (proj z) (hproj z)
    exact Finset.prod_eq_zero ht (by rw [hP, hz])
  obtain ⟨t, ht, hPt⟩ := Finset.prod_eq_zero_iff.mp hQ
  refine ⟨t, ht, fun y hy => ?_⟩
  have := hP t y
  rw [hPt, map_zero, hprojy y hy] at this
  exact this.symm

lemma proportional (ψ φ : Form n) (m : Fin n) (hm : φ.linear (bv m) ≠ 0)
    (h : ∀ y, φ y = 0 → ψ y = 0) :
    ∀ y, ψ y = (ψ.linear (bv m) / φ.linear (bv m)) * φ y := by
  intro y
  set α := φ.linear (bv m)
  have hy : y = (y - (φ y / α) • bv m) + (φ y / α) • bv m := by abel
  have h0 : φ (y - (φ y / α) • bv m) = 0 := by
    rw [aff_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  conv_lhs => rw [hy]
  rw [aff_add, h _ h0, map_smul, smul_eq_mul]
  field_simp
  ring

section kinks

variable {ι : Type} [Fintype ι] [Nonempty ι]

lemma D2_sum {k : ℕ} (l r : Fin k → Form n) (f : Point n → ℝ)
    (hrep : ∀ x, f x = ∑ j, min (l j x) (r j x)) (x v : Point n) (ε : ℝ) :
    D2 f x v ε = ∑ j, D2 (fun y => min (l j y) (r j y)) x v ε := by
  unfold D2
  rw [hrep, hrep, hrep, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

lemma kink (p : ι → Form n) {k : ℕ} (l r : Fin k → Form n)
    (hrep : ∀ x, value p x = ∑ j, min (l j x) (r j x)) (j : Fin k)
    (hj : (l j).linear ≠ (r j).linear) :
    ∃ a b : ι, ∃ c : ℝ, c ≠ 0 ∧ ∀ y, p a y - p b y = c * (l j y - r j y) := by
  classical
  set φ : Form n := l j - r j with hφ
  have hφy : ∀ y, φ y = l j y - r j y := fun y => rfl
  have hφl : ∀ w, φ.linear w = (l j).linear w - (r j).linear w := fun w => rfl
  obtain ⟨m, hm⟩ : ∃ m, φ.linear (bv m) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hj
    have h0 := lin_eq_zero_of φ.linear hcon
    refine LinearMap.ext (fun w => ?_)
    have := congrArg (fun g => g w) h0
    simp only [hφl, LinearMap.zero_apply] at this
    linarith
  let T : Finset (ι × ι) := Finset.univ.filter (fun ab => (p ab.1).linear ≠ (p ab.2).linear)
  let ψ : ι × ι → Form n := fun ab => p ab.1 - p ab.2
  have hcov : ∀ y, φ y = 0 → ∃ t ∈ T, ψ t y = 0 := by
    intro y hy
    by_contra hcon
    push Not at hcon
    have hloc : ∀ i i', p i y = value p y → p i' y = value p y → (p i).linear = (p i').linear := by
      intro i i' hi hi'
      by_contra hne
      have hmem : (i, i') ∈ T := by simp [T, hne]
      apply hcon (i, i') hmem
      simp [ψ, hi, hi']
    obtain ⟨ε, hε, hD⟩ := local_affine p y (bv m) hloc
    rw [D2_sum l r (value p) hrep] at hD
    have hneg : D2 (fun z => min (l j z) (r j z)) y (bv m) ε < 0 := by
      apply D2_min_neg _ _ _ _ _ hε
      · rw [hφy] at hy
        linarith
      · intro he
        apply hm
        rw [hφl, he, sub_self]
    have hrest : ∑ j' ∈ Finset.univ.erase j, D2 (fun z => min (l j' z) (r j' z)) y (bv m) ε ≤ 0 :=
      Finset.sum_nonpos (fun j' _ => D2_min_le _ _ _ _ _)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hD
    linarith
  obtain ⟨t, ht, hvan⟩ := cover T ψ φ m hm hcov
  have hprop := proportional (ψ t) φ m hm hvan
  refine ⟨t.1, t.2, (ψ t).linear (bv m) / φ.linear (bv m), ?_, fun y => ?_⟩
  · intro hc
    have htT : (p t.1).linear ≠ (p t.2).linear := (Finset.mem_filter.mp ht).2
    apply htT
    have hz : ∀ y, ψ t y = 0 := fun y => by rw [hprop y, hc, zero_mul]
    refine LinearMap.ext (fun w => ?_)
    have e := aff_zero (ψ t) w
    rw [hz, hz] at e
    have : (ψ t).linear w = (p t.1).linear w - (p t.2).linear w := rfl
    linarith
  · have := hprop y
    simp only [ψ] at this
    exact this

lemma min_split (L R : ℝ) : min L R = R + min (L - R) 0 := by
  rcases le_total L R with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, min_eq_right (by linarith)]
    ring

lemma term_decomp (p : ι → Form n) {k : ℕ} (l r : Fin k → Form n)
    (hrep : ∀ x, value p x = ∑ j, min (l j x) (r j x)) (j : Fin k) :
    ∃ (h : ι × ι) (ω κ : ℝ), 0 ≤ ω ∧
      ∀ x, min (l j x) (r j x) = r j x + κ + ω * hinge p h x := by
  by_cases hj : (l j).linear = (r j).linear
  · refine ⟨⟨Classical.arbitrary ι, Classical.arbitrary ι⟩, 0, min (l j 0 - r j 0) 0, le_rfl,
      fun x => ?_⟩
    have e1 := aff_zero (l j) x
    have e2 := aff_zero (r j) x
    rw [min_split, e1, e2, hj]
    ring_nf
  · obtain ⟨a, b, c, hc, hab⟩ := kink p l r hrep j hj
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · refine ⟨(b, a), -1 / c, 0, ?_, fun x => ?_⟩
      · rw [neg_div]
        exact neg_nonneg.mpr (le_of_lt (one_div_neg.mpr hneg))
      · rw [min_split]
        simp only [hinge]
        have hx := hab x
        have : l j x - r j x = (p b x - p a x) / (-c) := by
          field_simp
          linarith
        rw [this]
        have hpc : 0 < -c := by linarith
        rcases le_total (p b x - p a x) 0 with h | h
        · rw [min_eq_left h, min_eq_left (div_nonpos_of_nonpos_of_nonneg h hpc.le)]
          field_simp
          ring
        · rw [min_eq_right h, min_eq_right (div_nonneg h hpc.le)]
          ring
    · refine ⟨(a, b), 1 / c, 0, le_of_lt (one_div_pos.mpr hpos), fun x => ?_⟩
      rw [min_split]
      simp only [hinge]
      have hx := hab x
      have : l j x - r j x = (p a x - p b x) / c := by
        field_simp
        linarith
      rw [this]
      rcases le_total (p a x - p b x) 0 with h | h
      · rw [min_eq_left h, min_eq_left (div_nonpos_of_nonpos_of_nonneg h hpos.le)]
        field_simp
        ring
      · rw [min_eq_right h, min_eq_right (div_nonneg h hpos.le)]
        ring

lemma decomp (p : ι → Form n) {k : ℕ} (l r : Fin k → Form n)
    (hrep : ∀ x, value p x = ∑ j, min (l j x) (r j x)) :
    ∃ (b : ℝ) (u : Fin n → ℝ) (w : ι × ι → ℝ), (∀ h, 0 ≤ w h) ∧
      ∀ x, value p x = b + (∑ i, u i * x i) + ∑ h, w h * hinge p h x := by
  classical
  choose hh ω κ hω hdec using term_decomp p l r hrep
  refine ⟨∑ j, (r j 0 + κ j), fun i => ∑ j, (r j).linear (bv i),
    fun h => ∑ j, if hh j = h then ω j else 0, ?_, ?_⟩
  · intro h
    apply Finset.sum_nonneg
    intro j _
    split_ifs
    · exact hω j
    · exact le_rfl
  · intro x
    rw [hrep x]
    simp_rw [hdec]
    have hr : ∀ j, r j x = r j 0 + ∑ i, x i * (r j).linear (bv i) := by
      intro j
      rw [aff_zero (r j) x, lin_coord]
    have hh' : ∑ h, (∑ j, if hh j = h then ω j else 0) * hinge p h x =
        ∑ j, ω j * hinge p (hh j) x := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [ite_mul]
    have hu : ∑ i, (∑ j, (r j).linear (bv i)) * x i = ∑ j, ∑ i, x i * (r j).linear (bv i) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
      ring
    rw [hh', hu]
    simp_rw [hr]
    simp only [Finset.sum_add_distrib]
    ring

lemma exists_span (p : ι → Form n) :
    ∃ s : Finset (Point n), Submodule.span ℝ (features p '' (↑s : Set (Point n))) =
      Submodule.span ℝ (Set.range (features p)) := by
  classical
  obtain ⟨B, hBsub, hBspan, hBli⟩ := exists_linearIndependent ℝ (Set.range (features p))
  have hfin : B.Finite := hBli.setFinite
  let g : Features n ι → Point n := fun b => if h : b ∈ Set.range (features p) then h.choose else 0
  have hg : ∀ b ∈ B, features p (g b) = b := by
    intro b hb
    have h := hBsub hb
    simp only [g, dif_pos h]
    exact h.choose_spec
  refine ⟨hfin.toFinset.image g, ?_⟩
  rw [← hBspan]
  congr 1
  ext b
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image] at hx
    obtain ⟨b', hb', rfl⟩ := hx
    rw [hg b' hb']
    exact hb'
  · intro hb
    refine ⟨g b, ?_, hg b hb⟩
    simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image]
    exact ⟨b, hb, rfl⟩

noncomputable def affOf (b : ℝ) (u : Fin n → ℝ) : Form n where
  toFun x := b + ∑ i, u i * x i
  linear :=
    { toFun := fun x => ∑ i, u i * x i
      map_add' := by
        intro x y
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring }
  map_vadd' := by
    intro x v
    simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring

lemma affOf_apply (b : ℝ) (u : Fin n → ℝ) (x : Point n) : affOf b u x = b + ∑ i, u i * x i :=
  rfl

lemma factorable_of (p : ι → Form n) (b : ℝ) (u : Fin n → ℝ) (w : ι × ι → ℝ)
    (hw : ∀ h, 0 ≤ w h)
    (heq : ∀ x, value p x = b + (∑ i, u i * x i) + ∑ h, w h * hinge p h x) :
    BinomialFactorable (value p) := by
  classical
  let K := Fintype.card (ι × ι)
  let e : ι × ι ≃ Fin K := Fintype.equivFin (ι × ι)
  let l : Fin (K + 1) → Form n :=
    Fin.cons (affOf b u) (fun i => w (e.symm i) • (p (e.symm i).1 - p (e.symm i).2))
  let r : Fin (K + 1) → Form n := Fin.cons (affOf b u) (fun _ => 0)
  refine ⟨K + 1, l, r, fun x => ?_⟩
  rw [Fin.sum_univ_succ, heq x]
  simp only [l, r, Fin.cons_zero, Fin.cons_succ, min_self, affOf_apply]
  have hterm : ∀ i : Fin K, min ((w (e.symm i) • (p (e.symm i).1 - p (e.symm i).2)) x)
      ((0 : Form n) x) = w (e.symm i) * hinge p (e.symm i) x := by
    intro i
    simp only [AffineMap.coe_smul, AffineMap.coe_sub, AffineMap.coe_zero, Pi.smul_apply,
      Pi.sub_apply, Pi.zero_apply, smul_eq_mul, hinge]
    have hwi := hw (e.symm i)
    rcases le_total (p (e.symm i).1 x - p (e.symm i).2 x) 0 with h | h
    · rw [min_eq_left h, min_eq_left (mul_nonpos_of_nonneg_of_nonpos hwi h)]
    · rw [min_eq_right h, min_eq_right (mul_nonneg hwi h), mul_zero]
  simp only [hterm]
  rw [Equiv.sum_comp e.symm (fun h => w h * hinge p h x)]

lemma eq_of_span (p : ι → Form n) (s : Finset (Point n))
    (hs : Submodule.span ℝ (features p '' (↑s : Set (Point n))) =
      Submodule.span ℝ (Set.range (features p)))
    (b : ℝ) (u : Fin n → ℝ) (w : ι × ι → ℝ)
    (heq : ∀ x ∈ s, value p x = b + (∑ i, u i * x i) + ∑ h, w h * hinge p h x) :
    ∀ x, value p x = b + (∑ i, u i * x i) + ∑ h, w h * hinge p h x := by
  let Λ : Features n ι →ₗ[ℝ] ℝ :=
    LinearMap.proj (Sum.inr none) - b • LinearMap.proj (Sum.inl none) -
      (∑ i, u i • LinearMap.proj (Sum.inl (some i))) -
      ∑ h, w h • LinearMap.proj (Sum.inr (some h))
  have hΛ : ∀ x, Λ (features p x) =
      value p x - (b + (∑ i, u i * x i) + ∑ h, w h * hinge p h x) := by
    intro x
    simp only [Λ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, features, smul_eq_mul]
    ring
  have hsub : features p '' (↑s : Set (Point n)) ⊆ (LinearMap.ker Λ : Set (Features n ι)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hΛ, heq x hx, sub_self]
  have hle := Submodule.span_le.mpr hsub
  rw [hs] at hle
  intro x
  have hx : features p x ∈ LinearMap.ker Λ := hle (Submodule.subset_span ⟨x, rfl⟩)
  rw [LinearMap.mem_ker, hΛ] at hx
  linarith

lemma partA (p : ι → Form n) :
    ∃ s : Finset (Point n),
      Submodule.span ℝ (features p '' (↑s : Set (Point n))) =
        Submodule.span ℝ (Set.range (features p)) ∧
      (BinomialFactorable (value p) ↔
        ∃ (b : ℝ) (u : Fin n → ℝ) (w : ι × ι → ℝ),
          (∀ h, 0 ≤ w h) ∧
          ∀ x ∈ s, value p x = b + (∑ i, u i * x i) + ∑ h, w h * hinge p h x) := by
  obtain ⟨s, hs⟩ := exists_span p
  refine ⟨s, hs, ⟨fun hfac => ?_, fun ⟨b, u, w, hw, heq⟩ => ?_⟩⟩
  · obtain ⟨k, l, r, hrep⟩ := hfac
    obtain ⟨b, u, w, hw, heq⟩ := decomp p l r hrep
    exact ⟨b, u, w, hw, fun x _ => heq x⟩
  · exact factorable_of p b u w hw (eq_of_span p s hs b u w heq)

end kinks

end OMA.W3008
namespace OMA.W3008

open OMA.S_mo_290597

lemma affsum_apply {n : ℕ} (s : Finset (Fin n)) (F : Fin n → Form n) (x : Point n) :
    (∑ k ∈ s, F k) x = ∑ k ∈ s, F k x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AffineMap.coe_add, Pi.add_apply, ih]

lemma monomial_apply {n : ℕ} (a : Fin n → ℕ) (c : ℝ) (x : Point n) :
    monomial a c x = c + ∑ k, (a k : ℝ) * x k := by
  simp only [monomial, AffineMap.coe_add, Pi.add_apply, AffineMap.const_apply, affsum_apply,
    AffineMap.coe_smul, Pi.smul_apply, AffineMap.proj_apply, smul_eq_mul]

lemma monomial_linear {n : ℕ} (a : Fin n → ℕ) (c : ℝ) (x : Point n) :
    (monomial a c).linear x = ∑ k, (a k : ℝ) * x k := by
  have h1 := aff_zero (monomial a c) x
  rw [monomial_apply, monomial_apply] at h1
  simp at h1
  linarith

def aP : Fin 8 → Fin 3 → ℕ :=
  ![![4, 3, 2], ![3, 3, 3], ![4, 2, 3], ![3, 2, 4], ![3, 4, 2], ![2, 4, 3], ![3, 3, 3], ![2, 3, 4]]

def aQ : Fin 9 → Fin 3 → ℕ :=
  ![![5, 2, 2], ![6, 1, 2], ![6, 2, 1], ![1, 6, 2], ![2, 5, 2], ![2, 6, 1], ![1, 2, 6], ![2, 1, 6],
    ![2, 2, 5]]

noncomputable def PP : Fin 8 → Form 3 := fun i => monomial (aP i) ((fun _ : Fin 8 => (0 : ℝ)) i)

noncomputable def QQ : Fin 9 → Form 3 := fun i => monomial (aQ i) ((fun _ : Fin 9 => (0 : ℝ)) i)

lemma PP_apply (i : Fin 8) (x : Point 3) :
    PP i x = (aP i 0 : ℝ) * x 0 + (aP i 1 : ℝ) * x 1 + (aP i 2 : ℝ) * x 2 := by
  simp [PP, monomial_apply, Fin.sum_univ_three]

lemma QQ_apply (i : Fin 9) (x : Point 3) :
    QQ i x = (aQ i 0 : ℝ) * x 0 + (aQ i 1 : ℝ) * x 1 + (aQ i 2 : ℝ) * x 2 := by
  simp [QQ, monomial_apply, Fin.sum_univ_three]

lemma value_PP (x : Point 3) : value PP x =
    2 * (x 0 + x 1 + x 2) + min (x 0) (x 1) + min (x 1) (x 2) + min (x 0) (x 2) := by
  apply value_eq_of
  · intro i
    have := min_le_left (x 0) (x 1)
    have := min_le_right (x 0) (x 1)
    have := min_le_left (x 1) (x 2)
    have := min_le_right (x 1) (x 2)
    have := min_le_left (x 0) (x 2)
    have := min_le_right (x 0) (x 2)
    fin_cases i <;> simp [PP_apply, aP] <;> linarith
  · rcases le_total (x 0) (x 1) with h01 | h01 <;>
    rcases le_total (x 1) (x 2) with h12 | h12 <;>
    rcases le_total (x 0) (x 2) with h02 | h02
    · exact ⟨0, by simp [PP_apply, aP, min_eq_left h01, min_eq_left h12, min_eq_left h02]; ring⟩
    · exact ⟨1, by simp [PP_apply, aP, min_eq_left h01, min_eq_left h12, min_eq_right h02]; ring⟩
    · exact ⟨2, by simp [PP_apply, aP, min_eq_left h01, min_eq_right h12, min_eq_left h02]; ring⟩
    · exact ⟨3, by simp [PP_apply, aP, min_eq_left h01, min_eq_right h12, min_eq_right h02]; ring⟩
    · exact ⟨4, by simp [PP_apply, aP, min_eq_right h01, min_eq_left h12, min_eq_left h02]; ring⟩
    · exact ⟨5, by simp [PP_apply, aP, min_eq_right h01, min_eq_left h12, min_eq_right h02]; ring⟩
    · exact ⟨6, by simp [PP_apply, aP, min_eq_right h01, min_eq_right h12, min_eq_left h02]; ring⟩
    · exact ⟨7, by simp [PP_apply, aP, min_eq_right h01, min_eq_right h12, min_eq_right h02]; ring⟩

def Pd (x : Point 3) : Prop := x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 0 ≠ x 2

lemma lin_ne {n : ℕ} (a b : Fin n → ℕ) (t : Fin n) (h : a t ≠ b t) :
    (monomial a 0).linear ≠ (monomial b 0).linear := by
  intro hab
  have := congrArg (fun L => L (bv t)) hab
  simp only [monomial_linear, bv] at this
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
  exact h (by exact_mod_cast this)

set_option maxHeartbeats 1000000 in
lemma bend_PP_imp (x : Point 3) (h : x ∈ Bend PP) : ¬ Pd x := by
  obtain ⟨i, j, hlin, heq, hmin⟩ := h
  rintro ⟨h01, h12, h02⟩
  apply hlin
  suffices hs : aP i = aP j by
    show (monomial (aP i) 0).linear = (monomial (aP j) 0).linear
    rw [hs]
  rcases lt_or_gt_of_ne h01 with h01 | h01 <;> rcases lt_or_gt_of_ne h12 with h12 | h12 <;>
    rcases lt_or_gt_of_ne h02 with h02 | h02
  · have ci := hmin 0
    have cj : PP j x ≤ PP 0 x := heq ▸ ci
    have k1 : aP i = aP 0 := by
      fin_cases i <;> first | rfl | (exfalso; simp [PP_apply, aP] at ci <;> linarith)
    have k2 : aP j = aP 0 := by
      fin_cases j <;> first | rfl | (exfalso; simp [PP_apply, aP] at cj <;> linarith)
    rw [k1, k2]
  · exfalso
    linarith
  · have ci := hmin 2
    have cj : PP j x ≤ PP 2 x := heq ▸ ci
    have k1 : aP i = aP 2 := by
      fin_cases i <;> first | rfl | (exfalso; simp [PP_apply, aP] at ci <;> linarith)
    have k2 : aP j = aP 2 := by
      fin_cases j <;> first | rfl | (exfalso; simp [PP_apply, aP] at cj <;> linarith)
    rw [k1, k2]
  · have ci := hmin 3
    have cj : PP j x ≤ PP 3 x := heq ▸ ci
    have k1 : aP i = aP 3 := by
      fin_cases i <;> first | rfl | (exfalso; simp [PP_apply, aP] at ci <;> linarith)
    have k2 : aP j = aP 3 := by
      fin_cases j <;> first | rfl | (exfalso; simp [PP_apply, aP] at cj <;> linarith)
    rw [k1, k2]
  · have ci := hmin 4
    have cj : PP j x ≤ PP 4 x := heq ▸ ci
    have k1 : aP i = aP 4 := by
      fin_cases i <;> first | rfl | (exfalso; simp [PP_apply, aP] at ci <;> linarith)
    have k2 : aP j = aP 4 := by
      fin_cases j <;> first | rfl | (exfalso; simp [PP_apply, aP] at cj <;> linarith)
    rw [k1, k2]
  · have ci := hmin 5
    have cj : PP j x ≤ PP 5 x := heq ▸ ci
    have k1 : aP i = aP 5 := by
      fin_cases i <;> first | rfl | (exfalso; simp [PP_apply, aP] at ci <;> linarith)
    have k2 : aP j = aP 5 := by
      fin_cases j <;> first | rfl | (exfalso; simp [PP_apply, aP] at cj <;> linarith)
    rw [k1, k2]
  · exfalso
    linarith
  · have ci := hmin 7
    have cj : PP j x ≤ PP 7 x := heq ▸ ci
    have k1 : aP i = aP 7 := by
      fin_cases i <;> first | rfl | (exfalso; simp [PP_apply, aP] at ci <;> linarith)
    have k2 : aP j = aP 7 := by
      fin_cases j <;> first | rfl | (exfalso; simp [PP_apply, aP] at cj <;> linarith)
    rw [k1, k2]

set_option maxHeartbeats 1000000 in
lemma bend_QQ_imp (x : Point 3) (h : x ∈ Bend QQ) : ¬ Pd x := by
  obtain ⟨i, j, hlin, heq, hmin⟩ := h
  rintro ⟨h01, h12, h02⟩
  apply hlin
  suffices hs : aQ i = aQ j by
    show (monomial (aQ i) 0).linear = (monomial (aQ j) 0).linear
    rw [hs]
  rcases lt_or_gt_of_ne h01 with h01 | h01 <;> rcases lt_or_gt_of_ne h12 with h12 | h12 <;>
    rcases lt_or_gt_of_ne h02 with h02 | h02
  · have ci := hmin 2
    have cj : QQ j x ≤ QQ 2 x := heq ▸ ci
    have k1 : aQ i = aQ 2 := by
      fin_cases i <;> first | rfl | (exfalso; simp [QQ_apply, aQ] at ci <;> linarith)
    have k2 : aQ j = aQ 2 := by
      fin_cases j <;> first | rfl | (exfalso; simp [QQ_apply, aQ] at cj <;> linarith)
    rw [k1, k2]
  · exfalso
    linarith
  · have ci := hmin 1
    have cj : QQ j x ≤ QQ 1 x := heq ▸ ci
    have k1 : aQ i = aQ 1 := by
      fin_cases i <;> first | rfl | (exfalso; simp [QQ_apply, aQ] at ci <;> linarith)
    have k2 : aQ j = aQ 1 := by
      fin_cases j <;> first | rfl | (exfalso; simp [QQ_apply, aQ] at cj <;> linarith)
    rw [k1, k2]
  · have ci := hmin 7
    have cj : QQ j x ≤ QQ 7 x := heq ▸ ci
    have k1 : aQ i = aQ 7 := by
      fin_cases i <;> first | rfl | (exfalso; simp [QQ_apply, aQ] at ci <;> linarith)
    have k2 : aQ j = aQ 7 := by
      fin_cases j <;> first | rfl | (exfalso; simp [QQ_apply, aQ] at cj <;> linarith)
    rw [k1, k2]
  · have ci := hmin 5
    have cj : QQ j x ≤ QQ 5 x := heq ▸ ci
    have k1 : aQ i = aQ 5 := by
      fin_cases i <;> first | rfl | (exfalso; simp [QQ_apply, aQ] at ci <;> linarith)
    have k2 : aQ j = aQ 5 := by
      fin_cases j <;> first | rfl | (exfalso; simp [QQ_apply, aQ] at cj <;> linarith)
    rw [k1, k2]
  · have ci := hmin 3
    have cj : QQ j x ≤ QQ 3 x := heq ▸ ci
    have k1 : aQ i = aQ 3 := by
      fin_cases i <;> first | rfl | (exfalso; simp [QQ_apply, aQ] at ci <;> linarith)
    have k2 : aQ j = aQ 3 := by
      fin_cases j <;> first | rfl | (exfalso; simp [QQ_apply, aQ] at cj <;> linarith)
    rw [k1, k2]
  · exfalso
    linarith
  · have ci := hmin 6
    have cj : QQ j x ≤ QQ 6 x := heq ▸ ci
    have k1 : aQ i = aQ 6 := by
      fin_cases i <;> first | rfl | (exfalso; simp [QQ_apply, aQ] at ci <;> linarith)
    have k2 : aQ j = aQ 6 := by
      fin_cases j <;> first | rfl | (exfalso; simp [QQ_apply, aQ] at cj <;> linarith)
    rw [k1, k2]

lemma bend_PP_rev (x : Point 3) (h : ¬ Pd x) : x ∈ Bend PP := by
  simp only [Pd, not_and_or, not_not] at h
  rcases h with h | h | h
  · rcases le_or_gt (x 0) (x 2) with hc | hc
    · refine ⟨0, 4, lin_ne (aP 0) (aP 4) 0 (by decide), ?_, ?_⟩
      · simp [PP_apply, aP] <;> linarith
      · intro k
        fin_cases k <;> simp [PP_apply, aP] <;> linarith
    · refine ⟨3, 7, lin_ne (aP 3) (aP 7) 0 (by decide), ?_, ?_⟩
      · simp [PP_apply, aP] <;> linarith
      · intro k
        fin_cases k <;> simp [PP_apply, aP] <;> linarith
  · rcases le_or_gt (x 0) (x 1) with hc | hc
    · refine ⟨0, 2, lin_ne (aP 0) (aP 2) 1 (by decide), ?_, ?_⟩
      · simp [PP_apply, aP] <;> linarith
      · intro k
        fin_cases k <;> simp [PP_apply, aP] <;> linarith
    · refine ⟨5, 7, lin_ne (aP 5) (aP 7) 1 (by decide), ?_, ?_⟩
      · simp [PP_apply, aP] <;> linarith
      · intro k
        fin_cases k <;> simp [PP_apply, aP] <;> linarith
  · rcases le_or_gt (x 0) (x 1) with hc | hc
    · refine ⟨2, 3, lin_ne (aP 2) (aP 3) 0 (by decide), ?_, ?_⟩
      · simp [PP_apply, aP] <;> linarith
      · intro k
        fin_cases k <;> simp [PP_apply, aP] <;> linarith
    · refine ⟨4, 5, lin_ne (aP 4) (aP 5) 0 (by decide), ?_, ?_⟩
      · simp [PP_apply, aP] <;> linarith
      · intro k
        fin_cases k <;> simp [PP_apply, aP] <;> linarith

lemma bend_QQ_rev (x : Point 3) (h : ¬ Pd x) : x ∈ Bend QQ := by
  simp only [Pd, not_and_or, not_not] at h
  rcases h with h | h | h
  · rcases le_or_gt (x 0) (x 2) with hc | hc
    · refine ⟨2, 5, lin_ne (aQ 2) (aQ 5) 0 (by decide), ?_, ?_⟩
      · simp [QQ_apply, aQ] <;> linarith
      · intro k
        fin_cases k <;> simp [QQ_apply, aQ] <;> linarith
    · refine ⟨6, 7, lin_ne (aQ 6) (aQ 7) 0 (by decide), ?_, ?_⟩
      · simp [QQ_apply, aQ] <;> linarith
      · intro k
        fin_cases k <;> simp [QQ_apply, aQ] <;> linarith
  · rcases le_or_gt (x 0) (x 1) with hc | hc
    · refine ⟨1, 2, lin_ne (aQ 1) (aQ 2) 1 (by decide), ?_, ?_⟩
      · simp [QQ_apply, aQ] <;> linarith
      · intro k
        fin_cases k <;> simp [QQ_apply, aQ] <;> linarith
    · refine ⟨3, 6, lin_ne (aQ 3) (aQ 6) 1 (by decide), ?_, ?_⟩
      · simp [QQ_apply, aQ] <;> linarith
      · intro k
        fin_cases k <;> simp [QQ_apply, aQ] <;> linarith
  · rcases le_or_gt (x 1) (x 0) with hc | hc
    · refine ⟨3, 5, lin_ne (aQ 3) (aQ 5) 0 (by decide), ?_, ?_⟩
      · simp [QQ_apply, aQ] <;> linarith
      · intro k
        fin_cases k <;> simp [QQ_apply, aQ] <;> linarith
    · refine ⟨1, 7, lin_ne (aQ 1) (aQ 7) 0 (by decide), ?_, ?_⟩
      · simp [QQ_apply, aQ] <;> linarith
      · intro k
        fin_cases k <;> simp [QQ_apply, aQ] <;> linarith

lemma bend_eq : Bend PP = Bend QQ := by
  ext x
  constructor
  · intro h
    by_cases hp : Pd x
    · exact absurd hp (bend_PP_imp x h)
    · exact bend_QQ_rev x hp
  · intro h
    by_cases hp : Pd x
    · exact absurd hp (bend_QQ_imp x h)
    · exact bend_PP_rev x hp

lemma factorable_PP : BinomialFactorable (value PP) := by
  refine ⟨3, ![monomial ![3, 2, 2] 0, AffineMap.proj 1, AffineMap.proj 0],
    ![monomial ![2, 3, 2] 0, AffineMap.proj 2, AffineMap.proj 2], fun x => ?_⟩
  have e0 : monomial ![3, 2, 2] 0 x = 3 * x 0 + 2 * x 1 + 2 * x 2 := by
    simp [monomial_apply, Fin.sum_univ_three]
  have e1 : monomial ![2, 3, 2] 0 x = 2 * x 0 + 3 * x 1 + 2 * x 2 := by
    simp [monomial_apply, Fin.sum_univ_three]
  rw [Fin.sum_univ_three]
  show value PP x = min (monomial ![3, 2, 2] 0 x) (monomial ![2, 3, 2] 0 x) +
    min (x 1) (x 2) + min (x 0) (x 2)
  have m : min (3 * x 0 + 2 * x 1 + 2 * x 2) (2 * x 0 + 3 * x 1 + 2 * x 2) =
      2 * (x 0 + x 1 + x 2) + min (x 0) (x 1) := by
    rcases le_total (x 0) (x 1) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, min_eq_right (by linarith)]
      ring
  rw [value_PP, e0, e1, m]

noncomputable def pt (s t r : ℝ) : Point 3 := ![s, t, r]

lemma QQ_pt (i : Fin 9) (s t r : ℝ) :
    QQ i (pt s t r) = (aQ i 0 : ℝ) * s + (aQ i 1 : ℝ) * t + (aQ i 2 : ℝ) * r := by
  rw [QQ_apply]
  simp [pt]

lemma hinge_pt (i j : Fin 9) (s t r : ℝ) :
    hinge QQ (i, j) (pt s t r) = min ((aQ i 0 : ℝ) * s + (aQ i 1 : ℝ) * t + (aQ i 2 : ℝ) * r -
      ((aQ j 0 : ℝ) * s + (aQ j 1 : ℝ) * t + (aQ j 2 : ℝ) * r)) 0 := by
  unfold hinge
  rw [QQ_pt, QQ_pt]

lemma sum_pt (u : Fin 3 → ℝ) (s t r : ℝ) :
    ∑ i, u i * pt s t r i = u 0 * s + u 1 * t + u 2 * r := by
  simp [Fin.sum_univ_three, pt]

lemma trich (m k : ℕ) : (m : ℝ) - k = 0 ∨ 1 ≤ (m : ℝ) - k ∨ (m : ℝ) - k ≤ -1 := by
  rcases lt_trichotomy m k with h | h | h
  · right; right
    have : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith
  · left
    rw [h, sub_self]
  · right; left
    have : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith

lemma aQ_bd (i : Fin 9) (k : Fin 3) : (1 : ℝ) ≤ aQ i k ∧ (aQ i k : ℝ) ≤ 6 := by
  have h1 : 1 ≤ aQ i k := by
    revert i k
    decide
  have h2 : aQ i k ≤ 6 := by
    revert i k
    decide
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma key (d e X1 X2 X3 Y1 Y2 Y3 : ℝ) (hd : d = 0 ∨ 1 ≤ d ∨ d ≤ -1) (he1 : -1 ≤ e)
    (he2 : e ≤ 1) (h1 : X1 = d + e) (h2 : X2 = d - e) (h3 : X3 = d) (h4 : Y1 = -d + e)
    (h5 : Y2 = -d - e) (h6 : Y3 = -d) :
    min X1 0 + min X2 0 - 2 * min X3 0 = min Y1 0 + min Y2 0 - 2 * min Y3 0 := by
  subst h1 h2 h3 h4 h5 h6
  rcases hd with hd | hd | hd <;> simp only [min_def] <;> split_ifs <;> linarith

lemma hk (i j : Fin 9) :
    hinge QQ (i, j) (pt (1 / 20) (-1 / 20) 1) + hinge QQ (i, j) (pt (-1 / 20) (1 / 20) 1) -
        2 * hinge QQ (i, j) (pt 0 0 1) =
      hinge QQ (i, j) (pt (1 / 20) (-1 / 20) (-1)) + hinge QQ (i, j) (pt (-1 / 20) (1 / 20) (-1)) -
        2 * hinge QQ (i, j) (pt 0 0 (-1)) := by
  simp only [hinge_pt]
  have hd := trich (aQ i 2) (aQ j 2)
  have b0 := aQ_bd i 0
  have b1 := aQ_bd i 1
  have c0 := aQ_bd j 0
  have c1 := aQ_bd j 1
  exact key ((aQ i 2 : ℝ) - aQ j 2)
    ((((aQ i 0 : ℝ) - aQ j 0) - ((aQ i 1 : ℝ) - aQ j 1)) / 20) _ _ _ _ _ _ hd
    (by linarith) (by linarith) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

lemma vQ1 : value QQ (pt (1 / 20) (-1 / 20) 1) = 4 / 5 := by
  apply value_eq_of
  · intro i
    fin_cases i <;> simp [QQ_pt, aQ] <;> norm_num
  · exact ⟨5, by simp [QQ_pt, aQ] <;> norm_num⟩

lemma vQ2 : value QQ (pt (-1 / 20) (1 / 20) 1) = 4 / 5 := by
  apply value_eq_of
  · intro i
    fin_cases i <;> simp [QQ_pt, aQ] <;> norm_num
  · exact ⟨2, by simp [QQ_pt, aQ] <;> norm_num⟩

lemma vQ3 : value QQ (pt 0 0 1) = 1 := by
  apply value_eq_of
  · intro i
    fin_cases i <;> simp [QQ_pt, aQ] <;> norm_num
  · exact ⟨2, by simp [QQ_pt, aQ] <;> norm_num⟩

lemma vQ4 : value QQ (pt (1 / 20) (-1 / 20) (-1)) = -121 / 20 := by
  apply value_eq_of
  · intro i
    fin_cases i <;> simp [QQ_pt, aQ] <;> norm_num
  · exact ⟨6, by simp [QQ_pt, aQ] <;> norm_num⟩

lemma vQ5 : value QQ (pt (-1 / 20) (1 / 20) (-1)) = -121 / 20 := by
  apply value_eq_of
  · intro i
    fin_cases i <;> simp [QQ_pt, aQ] <;> norm_num
  · exact ⟨7, by simp [QQ_pt, aQ] <;> norm_num⟩

lemma vQ6 : value QQ (pt 0 0 (-1)) = -6 := by
  apply value_eq_of
  · intro i
    fin_cases i <;> simp [QQ_pt, aQ] <;> norm_num
  · exact ⟨6, by simp [QQ_pt, aQ] <;> norm_num⟩

lemma not_factorable_QQ : ¬ BinomialFactorable (value QQ) := by
  rintro ⟨k, l, r, hrep⟩
  obtain ⟨b, u, w, -, hdec⟩ := decomp QQ l r hrep
  have e1 := hdec (pt (1 / 20) (-1 / 20) 1)
  have e2 := hdec (pt (-1 / 20) (1 / 20) 1)
  have e3 := hdec (pt 0 0 1)
  have e4 := hdec (pt (1 / 20) (-1 / 20) (-1))
  have e5 := hdec (pt (-1 / 20) (1 / 20) (-1))
  have e6 := hdec (pt 0 0 (-1))
  rw [vQ1, sum_pt] at e1
  rw [vQ2, sum_pt] at e2
  rw [vQ3, sum_pt] at e3
  rw [vQ4, sum_pt] at e4
  rw [vQ5, sum_pt] at e5
  rw [vQ6, sum_pt] at e6
  have hS : (∑ h, w h * hinge QQ h (pt (1 / 20) (-1 / 20) 1)) +
      (∑ h, w h * hinge QQ h (pt (-1 / 20) (1 / 20) 1)) -
      2 * (∑ h, w h * hinge QQ h (pt 0 0 1)) =
      (∑ h, w h * hinge QQ h (pt (1 / 20) (-1 / 20) (-1))) +
      (∑ h, w h * hinge QQ h (pt (-1 / 20) (1 / 20) (-1))) -
      2 * (∑ h, w h * hinge QQ h (pt 0 0 (-1))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨i, j⟩ -
    have := hk i j
    linear_combination (w (i, j)) * this
  linarith

end OMA.W3008

theorem OMA.solution : type_of% @OMA.S_mo_290597.main := by
  refine ⟨fun n ι _ _ a c _ => ?_, ?_⟩
  · intro p
    exact OMA.W3008.partA p
  · refine ⟨9, 7, 8, OMA.W3008.aP, OMA.W3008.aQ, fun _ => 0, fun _ => 0, by decide, by decide,
      ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [Fin.sum_univ_three, OMA.W3008.aP]
    · intro i
      fin_cases i <;> simp [Fin.sum_univ_three, OMA.W3008.aQ]
    · show OMA.S_mo_290597.Bend OMA.W3008.PP = OMA.S_mo_290597.Bend OMA.W3008.QQ ∧
        OMA.S_mo_290597.BinomialFactorable (OMA.S_mo_290597.value OMA.W3008.PP) ∧
        ¬ OMA.S_mo_290597.BinomialFactorable (OMA.S_mo_290597.value OMA.W3008.QQ)
      exact ⟨OMA.W3008.bend_eq, OMA.W3008.factorable_PP, OMA.W3008.not_factorable_QQ⟩
