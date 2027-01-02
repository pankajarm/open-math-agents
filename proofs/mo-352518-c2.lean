import OMAStatements.S_mo_352518_c2
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

open OMA.S_mo_352518_c2 MvPolynomial

noncomputable section

variable {d : ℕ}

private lemma inbox {p : Plane} (hp : p.totalDegree ≤ d) {m : Exp}
    (h : m ∈ p.support) : m ∈ box d := by
  apply Finset.mem_Iic.mpr
  intro i
  exact (le_degreeOf_of_mem_support i h).trans ((degreeOf_le_totalDegree p i).trans hp)

private lemma coef (u : Vars d → ℂ) (b : Bool) (m : ↥(box d)) :
    coeff m.val (map (eval u) (factor d b)) = u (some (b,false,m)) := by
  rw [coeff_map, factor, coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial, if_pos rfl, eval_X]
  · intro n _ h
    rw [coeff_monomial, if_neg (fun e => h (Subtype.ext e))]
  · simp

private lemma rebuild (u : Vars d → ℂ) (b : Bool) (p : Plane) (hp : p.totalDegree ≤ d)
    (h : ∀ m : ↥(box d), u (some (b,false,m)) = coeff m.val p) :
    map (eval u) (factor d b) = p := by
  ext m
  by_cases hm : m ∈ box d
  · exact (coef u b ⟨m,hm⟩).trans (h _)
  rw [coeff_map, factor, coeff_sum, Finset.sum_eq_zero, map_zero]
  · exact (notMem_support_iff.mp (mt (inbox hp) hm)).symm
  · intro n _
    rw [coeff_monomial, if_neg (show n.val ≠ m from fun e => hm (e ▸ n.property))]

private lemma unit_zero {p : Plane} (hd : p.totalDegree = 0) (hp : p ≠ 0) : IsUnit p := by
  rw [totalDegree_eq_zero_iff_eq_C.mp hd] at *
  exact IsUnit.map C (isUnit_iff_ne_zero.mpr (by intro h; rw [h, map_zero] at hp; contradiction))

private lemma evalCond (u : Vars d → ℂ) (b : Bool) :
    eval u (condition d b) =
      (∑ m : ↥(box d), if m.val = 0 then 0 else
        u (some (b,false,m)) * u (some (b,true,m))) - 1 := by
  rw [condition, map_sub, map_one, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  split <;> simp

private lemma nonunit (u : Vars d → ℂ) (b : Bool) (h : eval u (condition d b) = 0) :
    ¬ IsUnit (map (eval u) (factor d b)) := by
  intro hu
  have hc := totalDegree_eq_zero_iff_eq_C.mp (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  rw [evalCond, Finset.sum_eq_zero] at h
  · simp at h
  intro m _
  split
  · rfl
  next hm =>
    rw [← coef u b m, hc, coeff_C, if_neg (Ne.symm hm), zero_mul]

private lemma witness (p : Plane) (h : ¬IsUnit p) (hp : p ≠ 0) (hd : p.totalDegree ≤ d) :
    ∃ w : ↥(box d) → ℂ,
    (∑ m : ↥(box d), if m.val = 0 then 0 else coeff m.val p * w m) = 1 := by
  have ex : ∃ m : ↥(box d), m.val ≠ 0 ∧ coeff m.val p ≠ 0 := by
    by_contra! he
    apply h
    refine unit_zero (totalDegree_eq_zero_iff_eq_C.mpr ?_) hp
    ext m
    rw [coeff_C]
    split
    next e => rw [e]
    next e =>
      by_contra hj
      exact hj (he ⟨m,inbox hd (mem_support_iff.mpr hj)⟩ (Ne.symm e))
  obtain ⟨n, hn, hn'⟩ := ex
  refine ⟨fun m => if n = m then (coeff n.val p)⁻¹ else 0, ?_⟩
  rw [Finset.sum_eq_single n]
  · simp [hn, hn']
  · intro m _ hm
    simp [Ne.symm hm]
  · simp

private lemma system_iff (f : Plane) (u : Vars f.totalDegree → ℂ) :
    u ∈ zeroLocus ℂ (systemIdeal f) ↔
      (∀ b, eval u (condition f.totalDegree b) = 0) ∧
      map (eval u) (factor f.totalDegree false) * map (eval u) (factor f.totalDegree true) =
        f + C (u none) := by
  have h : (eval u).comp C = RingHom.id ℂ := by ext z; exact eval_C _
  have he : map (eval u) (differencePoly f) =
      map (eval u) (factor f.totalDegree false) * map (eval u) (factor f.totalDegree true) -
        (f + C (u none)) := by
    rw [differencePoly, map_sub, map_mul, map_add, map_map, h, map_id, map_C, eval_X]
  rw [← sub_eq_zero, ← he]
  have ker : u ∈ zeroLocus ℂ (systemIdeal f) ↔ systemIdeal f ≤ RingHom.ker (eval u) := by
    simp only [mem_zeroLocus_iff, aeval_eq_eval]
    rfl
  rw [ker, systemIdeal, Ideal.span_le]
  constructor
  · intro hh
    refine ⟨fun b => hh (Or.inl ⟨b,rfl⟩), ?_⟩
    ext m
    rw [coeff_zero, coeff_map]
    by_cases hm : m ∈ (differencePoly f).support
    · exact hh (Or.inr ⟨m,hm,rfl⟩)
    rw [notMem_support_iff.mp hm, map_zero]
  · rintro ⟨hc,hm⟩ _ (⟨b,rfl⟩|⟨m,_,rfl⟩)
    · exact hc b
    rw [SetLike.mem_coe, RingHom.mem_ker, ← coeff_map, hm, coeff_zero]

private lemma shifted (f : Plane) (z : ℂ) : (f + C z).totalDegree = f.totalDegree := by
  apply le_antisymm
  · simpa using totalDegree_add f (C z)
  · have h := totalDegree_sub (f + C z) (C z)
    rw [add_sub_cancel_right] at h
    simpa using h

private lemma degree_pos {p : Plane} (h : Irreducible p) : 0 < p.totalDegree :=
  Nat.pos_of_ne_zero (fun e => h.not_isUnit (unit_zero e h.ne_zero))

private lemma bad {f : Plane} (hd : 0 < f.totalDegree) (z : ℂ) :
    ¬ Irreducible (f + C z) ↔ ∃ u ∈ zeroLocus ℂ (systemIdeal f), u none = z := by
  have hn : f + C z ≠ 0 := by
    intro he
    rw [← shifted f z, he, totalDegree_zero] at hd
    exact Nat.lt_irrefl _ hd
  have hnu : ¬ IsUnit (f + C z) := fun h =>
    hd.ne ((isUnit_iff_totalDegree_of_isReduced.mp h).2.symm.trans (shifted f z))
  constructor
  · rw [irreducible_iff]
    intro h
    have h' := not_and.mp h hnu
    push Not at h'
    obtain ⟨p,q,hpq,hp,hq⟩ := h'
    have hn' : p ≠ 0 ∧ q ≠ 0 := mul_ne_zero_iff.mp (hpq ▸ hn : p * q ≠ 0)
    have e := shifted f z
    rw [hpq, totalDegree_mul_of_isDomain hn'.1 hn'.2] at e
    have dp : p.totalDegree ≤ f.totalDegree := by omega
    have dq : q.totalDegree ≤ f.totalDegree := by omega
    obtain ⟨a,ha⟩ := witness p hp hn'.1 dp
    obtain ⟨b,hb⟩ := witness q hq hn'.2 dq
    let u : Vars f.totalDegree → ℂ
      | none => z
      | some (false,false,m) => coeff m.val p
      | some (true,false,m) => coeff m.val q
      | some (false,true,m) => a m
      | some (true,true,m) => b m
    refine ⟨u, (system_iff f u).mpr ⟨?_,?_⟩, rfl⟩
    · intro t
      rw [evalCond, sub_eq_zero]
      cases t
      · exact ha
      · exact hb
    rw [rebuild u false p dp (by intro; rfl), rebuild u true q dq (by intro; rfl)]
    exact hpq.symm
  · rintro ⟨u,hu,rfl⟩ hr
    obtain ⟨hc,he⟩ := (system_iff f u).mp hu
    exact (hr.isUnit_or_isUnit he.symm).elim (nonunit _ _ (hc false)) (nonunit _ _ (hc true))

private lemma points {ι : Type} [Finite ι] (I : Ideal (MvPolynomial ι ℂ)) :
    (zeroLocus ℂ I).Nonempty ↔ I ≠ ⊤ := by
  constructor
  · rintro ⟨u,hu⟩ rfl
    have h := (mem_zeroLocus_iff.mp hu) 1 (by simp)
    simp at h
  intro h
  by_contra he
  apply h
  rw [← Ideal.radical_eq_top, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  exact (Ideal.eq_top_iff_one _).mpr (mem_vanishingIdeal_iff.mpr (fun u hu => (he ⟨u,hu⟩).elim))

private lemma elim_eval (f : Plane) (u : Vars f.totalDegree → ℂ) (g : Polynomial ℂ) :
    aeval u (Polynomial.aeval (X none : Params f.totalDegree) g) = g.eval (u none) := by
  rw [← Polynomial.aeval_algHom_apply, aeval_X]
  simp [Polynomial.aeval_def]

private lemma bad_finite {f : Plane} (hd : 0 < f.totalDegree) :
    {z : ℂ | ¬ Irreducible (f + C z)}.Finite ↔ elimination f ≠ ⊥ := by
  classical
  constructor
  · intro ht
    let g := ∏ z ∈ ht.toFinset, (Polynomial.X - Polynomial.C z)
    have hg : g ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun z _ => Polynomial.X_sub_C_ne_zero z)
    have h : Polynomial.aeval (X none : Params f.totalDegree) g ∈ (systemIdeal f).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
      intro u hu
      rw [elim_eval]
      unfold g
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero (ht.mem_toFinset.mpr ((bad hd (u none)).mpr ⟨u,hu,rfl⟩))
      simp
    obtain ⟨n,hn⟩ := h
    have hmem : g ^ n ∈ elimination f := by
      rw [elimination, Ideal.mem_comap, map_pow]
      exact hn
    intro he
    rw [he, Ideal.mem_bot] at hmem
    exact pow_ne_zero n hg hmem
  intro h
  obtain ⟨g,hg,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  apply (Polynomial.finite_setOfPred_isRoot hne).subset
  intro z hz
  obtain ⟨u,hu,rfl⟩ := (bad hd z).mp hz
  exact (elim_eval f u g).symm.trans (mem_zeroLocus_iff.mp hu _ hg)

open Topology Filter

private def pt (z : ℂ) : PrimeSpectrum (Polynomial ℂ) :=
  ⟨RingHom.ker (Polynomial.evalRingHom z), RingHom.ker_isPrime _⟩

private def eta : PrimeSpectrum (Polynomial ℂ) := ⟨⊥,inferInstance⟩

private lemma basic (p : Polynomial ℂ) :
    ∀ᶠ z in cofinite, pt z ∈ PrimeSpectrum.basicOpen p ↔ eta ∈ PrimeSpectrum.basicOpen p := by
  simp only [PrimeSpectrum.mem_basicOpen, pt, eta, Ideal.mem_bot, RingHom.mem_ker,
    Polynomial.coe_evalRingHom]
  by_cases h : p = 0
  · simp [h]
  simpa [h, Filter.eventually_cofinite, Polynomial.IsRoot] using
    Polynomial.finite_setOfPred_isRoot h

private lemma either_side (s : Set (PrimeSpectrum (Polynomial ℂ))) (hs : IsConstructible s) :
    ∀ᶠ z in cofinite, pt z ∈ s ↔ eta ∈ s := by
  induction s, hs using IsConstructible.induction_of_isTopologicalBasis
      (fun p : Polynomial ℂ => (PrimeSpectrum.basicOpen p : Set (PrimeSpectrum (Polynomial ℂ))))
      (PrimeSpectrum.isTopologicalBasis_basic_opens (R := Polynomial ℂ)) (fun p : Polynomial ℂ => PrimeSpectrum.isCompact_basicOpen p) with
  | sdiff p t ht =>
    have h : ∀ᶠ z in cofinite, ∀ q ∈ t,
        pt z ∈ PrimeSpectrum.basicOpen q ↔ eta ∈ PrimeSpectrum.basicOpen q :=
      (eventually_all_finite ht).mpr (fun q _ => basic q)
    filter_upwards [basic p, h] with z hz he
    simp only [Set.mem_sdiff, Set.mem_iUnion]
    exact and_congr hz (not_congr (exists_congr fun q =>
      exists_congr fun hq => he q hq))
  | union _ _ _ _ h k =>
    filter_upwards [h,k] with z h1 h2
    exact or_congr h1 h2

private lemma proj (f : Plane) : ∃ s : Set (PrimeSpectrum (Polynomial ℂ)), IsConstructible s ∧
    ∀ z, pt z ∈ s ↔ ∃ u ∈ zeroLocus ℂ (systemIdeal f), u none = z := by
  let I := systemIdeal f
  let φ := (Ideal.Quotient.mkₐ ℂ I).comp
    (Polynomial.aeval (X none : Params f.totalDegree))
  have fp : φ.toRingHom.FinitePresentation := by
    apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (Polynomial ℂ))
    have e : φ.toRingHom.comp (algebraMap ℂ (Polynomial ℂ)) =
        algebraMap ℂ (Params f.totalDegree ⧸ I) := RingHom.ext φ.commutes
    rw [e, RingHom.finiteType_algebraMap]
    infer_instance
  refine ⟨_,PrimeSpectrum.isConstructible_range_comap fp,?_⟩
  intro z
  constructor
  · rintro ⟨y,hy⟩
    let J := Ideal.comap (Ideal.Quotient.mk I) y.asIdeal
    have hJ : J ≠ ⊤ := (inferInstance : J.IsPrime).ne_top
    obtain ⟨u,hu⟩ := (points J).mpr hJ
    have key : Polynomial.X - Polynomial.C z ∈ (PrimeSpectrum.comap φ.toRingHom y).asIdeal := by
      rw [hy]
      change Polynomial.eval z _ = 0
      simp
    have rel : X none - C z ∈ J := by
      change Polynomial.aeval (X none : Params f.totalDegree)
        (Polynomial.X - Polynomial.C z) ∈ J at key
      simpa using key
    have ee := mem_zeroLocus_iff.mp hu _ rel
    refine ⟨u, mem_zeroLocus_iff.mpr (fun p hp => mem_zeroLocus_iff.mp hu p ?_), ?_⟩
    · change Ideal.Quotient.mk I p ∈ y.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
      exact y.asIdeal.zero_mem
    · simpa [sub_eq_zero] using ee
  · rintro ⟨u,hu,rfl⟩
    let ψ := Ideal.Quotient.lift I (aeval u : Params f.totalDegree →ₐ[ℂ] ℂ).toRingHom
      (mem_zeroLocus_iff.mp hu)
    refine ⟨⟨RingHom.ker ψ, RingHom.ker_isPrime _⟩, ?_⟩
    apply PrimeSpectrum.ext
    ext g
    change aeval u (Polynomial.aeval (X none : Params f.totalDegree) g) = 0 ↔
      g.eval (u none) = 0
    rw [elim_eval]

theorem OMA.solution : type_of% @OMA.S_mo_352518_c2.main := by
  intro f
  have pos (z : ℂ) (h : Irreducible (f + C z)) : 0 < f.totalDegree := by
    simpa only [shifted] using degree_pos h
  have cofin : {z : ℂ | Irreducible (f + C z)}.Infinite →
      {z : ℂ | ¬Irreducible (f + C z)}.Finite := by
    intro hi
    obtain ⟨a,ha⟩ := hi.nonempty
    obtain ⟨s,hs,h⟩ := proj f
    have e (z) : pt z ∈ s ↔ ¬Irreducible (f + C z) := (h z).trans (bad (pos a ha) z).symm
    have ev := either_side s hs
    simp_rw [e] at ev
    by_cases hη : eta ∈ s
    · have hfin := eventually_cofinite.mp (ev.mono fun z hz => hz.mpr hη)
      exact (hi (by simpa using hfin)).elim
    have hv := eventually_cofinite.mp (ev.mono fun z hz ir => hη (hz.mp ir))
    simpa using hv
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,cofin⟩
  · intro hall
    have hd := pos 0 (hall 0)
    refine ⟨hd, Classical.byContradiction fun h => ?_⟩
    obtain ⟨u,hu⟩ := (points _).mpr h
    exact (bad hd _).mpr ⟨u,hu,rfl⟩ (hall _)
  · rintro ⟨hd,ht⟩ z
    by_contra h
    obtain ⟨u,hu,_⟩ := (bad hd z).mp h
    exact (points _).mp ⟨u,hu⟩ ht
  · intro hi
    obtain ⟨z,hz⟩ := hi.nonempty
    exact ⟨pos z hz,(bad_finite (pos z hz)).mp (cofin hi)⟩
  · rintro ⟨hd,he⟩
    exact ((bad_finite hd).mpr he).infinite_compl.mono (fun _ hz => not_not.mp hz)

end
