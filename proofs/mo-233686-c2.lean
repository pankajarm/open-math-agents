import OMAStatements.S_mo_233686_c2
import Mathlib

namespace P233686
open MeasureTheory

/-- Multiplication by `a ≠ 0` as a real continuous linear equivalence. -/
noncomputable def mulE (a : ℂ) (ha : a ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  ((LinearEquiv.smulOfNeZero ℂ ℂ a ha).restrictScalars ℝ).toContinuousLinearEquiv

lemma mulE_apply (a : ℂ) (ha : a ≠ 0) (z : ℂ) : mulE a ha z = a * z := rfl

variable (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]

lemma covol (a : ℂ) (ha : a ≠ 0) :
    ZLattice.covolume (ZLattice.comap ℝ L (mulE a ha).toLinearMap) = ZLattice.covolume L / Complex.normSq a := by
  have hdet : LinearMap.det ((mulE a ha : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Complex.normSq a := by
    rw [← Algebra.norm_complex_apply, Algebra.norm_apply]; rfl
  have hn : 0 < Complex.normSq a := Complex.normSq_pos.2 ha
  have hm : Measure.map (mulE a ha) (volume : Measure ℂ) =
      ENNReal.ofReal |(Complex.normSq a)⁻¹| • (volume : Measure ℂ) := by
    have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ)
      (f := ((mulE a ha : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (by rw [hdet]; exact hn.ne')
    rw [hdet] at this; exact this
  have : (Measure.map (mulE a ha) (volume : Measure ℂ)).IsAddHaarMeasure :=
    (mulE a ha).isAddHaarMeasure_map volume
  rw [ZLattice.covolume_comap L (Measure.map (mulE a ha) volume) volume
    ⟨(mulE a ha).continuous.measurable, rfl⟩]
  have hF (μ : Measure ℂ) := ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) μ
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L _ (hF _),
    ZLattice.covolume_eq_measure_fundamentalDomain L _ (hF _), hm, Measure.real, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.2 hn), Measure.real]
  field_simp

lemma card_ker (a : ℂ) (ha : a ≠ 0) (hL : ∀ z ∈ L, a * z ∈ L) :
    (Nat.card ((ZLattice.comap ℝ L (mulE a ha).toLinearMap).toAddSubgroup.map L.mkQ.toAddMonoidHom) : ℝ) =
      Complex.normSq a := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex' L (ZLattice.comap ℝ L (mulE a ha).toLinearMap)
    (fun z hz => hL z hz)
  rw [covol L a ha] at h
  have hc := ZLattice.covolume_pos L (volume : Measure ℂ)
  have hn : 0 < Complex.normSq a := Complex.normSq_pos.2 ha
  have hk : L.mkQ.toAddMonoidHom.ker = L.toAddSubgroup := by
    ext z; simp
  rw [← AddSubgroup.relIndex_ker, hk, ← h]
  field_simp

lemma e_ne (e : ℂ) (he : (fun z => e * z) '' (L : Set ℂ) = L) : e ≠ 0 := by
  rintro rfl
  have h1 : (L : Set ℂ) ⊆ {0} := by rw [← he]; rintro _ ⟨z, -, rfl⟩; simp
  have h2 : Submodule.span ℝ (L : Set ℂ) = ⊤ := IsZLattice.span_top
  have h3 : Submodule.span ℝ (L : Set ℂ) = ⊥ := Submodule.span_eq_bot.2 fun x hx => h1 hx
  rw [h3] at h2
  exact bot_ne_top h2

lemma e_norm (e : ℂ) (he : (fun z => e * z) '' (L : Set ℂ) = L) : Complex.normSq e = 1 := by
  have h0 := e_ne L e he
  have h1 : ZLattice.comap ℝ L (mulE e h0).toLinearMap = L := by
    ext z
    change e * z ∈ L ↔ z ∈ L
    constructor
    · intro hz
      have : e * z ∈ (fun z => e * z) '' (L : Set ℂ) := by rw [he]; exact hz
      obtain ⟨w, hw, h⟩ := this
      rwa [← mul_left_cancel₀ h0 h]
    · intro hz
      have : e * z ∈ (fun z => e * z) '' (L : Set ℂ) := ⟨z, hz, rfl⟩
      rw [he] at this; exact this
  have h2 := covol L e h0
  rw [h1] at h2
  have hc := ZLattice.covolume_pos L (volume : Measure ℂ)
  have hn : 0 < Complex.normSq e := Complex.normSq_pos.2 h0
  rw [eq_div_iff hn.ne'] at h2
  exact mul_left_cancel₀ hc.ne' (h2.trans (mul_one _).symm)

lemma prim (e : ℂ) (n : ℕ) (hn : 0 < n) (h : e ^ n = 1) (h' : ∀ m, 0 < m → m < n → e ^ m ≠ 1) :
    IsPrimitiveRoot e n := by
  refine IsPrimitiveRoot.mk_of_lt e hn h h'

lemma classify (e : ℂ) (h1 : Complex.normSq e = 1) (hne : e ≠ 1) (k : ℕ) (hk : (k : ℝ) = Complex.normSq (1 - e)) :
    (IsPrimitiveRoot e 2 ∧ k = 4) ∨ (IsPrimitiveRoot e 3 ∧ k = 3) ∨
    (IsPrimitiveRoot e 4 ∧ k = 2) ∨ (IsPrimitiveRoot e 6 ∧ k = 1) := by
  have h2 : (k : ℝ) = 2 - 2 * e.re := by
    rw [hk]; rw [Complex.normSq_apply] at *; simp; linarith
  have hpos : 0 < k := by
    have : (0 : ℝ) < k := by rw [hk]; exact Complex.normSq_pos.2 (sub_ne_zero.2 hne.symm)
    exact_mod_cast this
  have hle : k ≤ 4 := by
    have : (k : ℝ) ≤ 4 := by rw [Complex.normSq_apply] at h1; nlinarith [mul_self_nonneg e.im]
    exact_mod_cast this
  have hquad : e ^ 2 = (2 - k : ℂ) * e - 1 := by
    rw [Complex.normSq_apply] at h1
    apply Complex.ext
    · simp [pow_two]; rw [h2]; linarith
    · simp [pow_two]; rw [h2]; ring
  interval_cases k
  · refine Or.inr (Or.inr (Or.inr ⟨?_, rfl⟩))
    have q : e ^ 2 = e - 1 := by rw [hquad]; push_cast; ring
    have c3 : e ^ 3 = -1 := by linear_combination (e + 1) * q
    have e0 : e ≠ 0 := by rintro rfl; norm_num at q
    refine prim e 6 (by norm_num) (by linear_combination (e ^ 3 - 1) * c3) fun m hm0 hm => ?_
    interval_cases m
    · simpa using hne
    · rw [q]; intro h
      have : e = 2 := by linear_combination h
      rw [this] at q; norm_num at q
    · rw [c3]; norm_num
    · intro h
      have : e = -1 := by linear_combination (-1 : ℂ) * h + e * c3
      rw [this] at q; norm_num at q
    · intro h
      have : e ^ 2 = -1 := by linear_combination (-1 : ℂ) * h + e ^ 2 * c3
      rw [this] at q
      exact e0 (by linear_combination -q)
  · refine Or.inr (Or.inr (Or.inl ⟨?_, rfl⟩))
    have q : e ^ 2 = -1 := by rw [hquad]; push_cast; ring
    refine prim e 4 (by norm_num) (by linear_combination (e ^ 2 - 1) * q) fun m hm0 hm => ?_
    interval_cases m
    · simpa using hne
    · rw [q]; norm_num
    · intro h
      have : e = -1 := by linear_combination (-1 : ℂ) * h + e * q
      rw [this] at q; norm_num at q
  · refine Or.inr (Or.inl ⟨?_, rfl⟩)
    have q : e ^ 2 = -e - 1 := by rw [hquad]; push_cast; ring
    refine prim e 3 (by norm_num) (by linear_combination (e - 1) * q) fun m hm0 hm => ?_
    interval_cases m
    · simpa using hne
    · rw [q]; intro h
      have : e = -2 := by linear_combination (-1 : ℂ) * h
      rw [this] at q; norm_num at q
  · refine Or.inl ⟨?_, rfl⟩
    have q : (e + 1) ^ 2 = 0 := by
      have : e ^ 2 = -2 * e - 1 := by rw [hquad]; push_cast; ring
      linear_combination this
    have : e = -1 := eq_neg_of_add_eq_zero_left (pow_eq_zero_iff two_ne_zero |>.1 q)
    refine prim e 2 (by norm_num) (by rw [this]; norm_num) fun m hm0 hm => ?_
    interval_cases m
    simpa using hne

lemma fixcard (e b : ℂ) (he : (fun z => e * z) '' (L : Set ℂ) = L) (hne : e ≠ 1) (g : ℂ ⧸ L → ℂ ⧸ L)
    (hg : ∀ z, g (Submodule.Quotient.mk z) = Submodule.Quotient.mk (e * z + b)) :
    (Nat.card {q | g q = q} : ℝ) = Complex.normSq (1 - e) := by
  have ha : 1 - e ≠ 0 := sub_ne_zero.2 hne.symm
  have hL : ∀ z ∈ L, (1 - e) * z ∈ L := fun z hz => by
    have : e * z ∈ (fun z => e * z) '' (L : Set ℂ) := ⟨z, hz, rfl⟩
    rw [he] at this
    rw [sub_mul, one_mul]; exact sub_mem hz this
  rw [← card_ker L (1 - e) ha hL]
  congr 1
  have hz0 : (1 - e) * (b / (1 - e)) = b := by field_simp
  generalize b / (1 - e) = z0 at hz0
  refine Nat.card_congr ((Equiv.subRight (Submodule.Quotient.mk z0 : ℂ ⧸ L)).subtypeEquiv fun q => ?_)
  induction q using Submodule.Quotient.induction_on with | _ z =>
  change g (Submodule.Quotient.mk z) = Submodule.Quotient.mk z ↔ _
  rw [hg, eq_comm, Submodule.Quotient.eq]
  constructor
  · intro h
    refine ⟨z - z0, ?_, rfl⟩
    change (1 - e) * (z - z0) ∈ L
    convert h using 1
    linear_combination -hz0
  · rintro ⟨w, hw, h⟩
    replace hw : (1 - e) * w ∈ L := hw
    replace h : (Submodule.Quotient.mk w : ℂ ⧸ L) = Submodule.Quotient.mk (z - z0) := h
    rw [Submodule.Quotient.eq] at h
    have := sub_mem hw (hL _ h)
    convert this using 1
    linear_combination hz0

end P233686

open P233686 in
theorem OMA.solution : type_of% @OMA.S_mo_233686_c2.main := by
  intro L _ _ S C φ t f fC e b hφ he hf
  refine ⟨fun s hs => by rw [← hφ, hs], fun c hc => ?_⟩
  have hmem (q : ℂ ⧸ L) : φ (t c q) = c := (t c q).2
  have hsurj (s : S) (hs : φ s = c) : ∃ z : ℂ, (t c (Submodule.Quotient.mk z) : S) = s := by
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective L ((t c).symm ⟨s, hs⟩)
    exact ⟨z, by rw [hz]; simp⟩
  have hinj (q q' : ℂ ⧸ L) : (t c q : S) = t c q' ↔ q = q' := by
    rw [Subtype.coe_inj, (t c).injective.eq_iff]
  refine ⟨fun h1 hb => ?_, fun h1 hb => ?_, fun hne => ?_⟩
  · ext s
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨z, rfl⟩ := hsurj s h
    rw [hf c hc, hinj, Submodule.Quotient.eq, h1]
    simpa using hb
  · ext s
    refine ⟨fun ⟨h, h'⟩ => ?_, fun h => h.elim⟩
    obtain ⟨z, rfl⟩ := hsurj s h
    rw [hf c hc, hinj, Submodule.Quotient.eq, h1] at h'
    exact hb (by simpa using h')
  · let g : ℂ ⧸ L → ℂ ⧸ L := fun q => (t c).symm ⟨f (t c q), by rw [hφ, hmem, hc]⟩
    have hgt (q) : (t c (g q) : S) = f (t c q) := by simp [g]
    have hg (z : ℂ) : g (Submodule.Quotient.mk z) = Submodule.Quotient.mk (e c * z + b c) := by
      rw [← hinj, hgt, hf c hc]
    have hcard : Nat.card {s | φ s = c ∧ f s = s} = Nat.card {q | g q = q} := by
      refine (Nat.card_congr (Equiv.ofBijective
        (fun q : {q | g q = q} => (⟨t c q.1, hmem _, by rw [← hgt, q.2]⟩ : {s | φ s = c ∧ f s = s})) ⟨?_, ?_⟩)).symm
      · intro q q' h
        exact Subtype.ext ((hinj _ _).1 (congrArg (fun w : {s | φ s = c ∧ f s = s} => (w : S)) h))
      · rintro ⟨s, hs, hs'⟩
        obtain ⟨z, rfl⟩ := hsurj s hs
        exact ⟨⟨Submodule.Quotient.mk z, (hinj _ _).1 (by rw [hgt, hs'])⟩, rfl⟩
    have h := fixcard L (e c) (b c) (he c hc) hne g hg
    rw [hcard]
    refine ⟨by rw [h, Complex.normSq_eq_norm_sq], ?_⟩
    exact classify (e c) (e_norm L (e c) (he c hc)) hne _ h
