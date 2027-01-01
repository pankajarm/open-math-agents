import OMAStatements.S_mo_361926_c2
open Set

theorem OMA.solution : type_of% @OMA.S_mo_361926_c2.main := by
  intro X M _ _ _ _ b h φ cb ib rb ch compact cφ zero act mono
  have fixedtime (a : ℝ) : Continuous (φ a) :=
    cφ.comp (continuous_const.prodMk continuous_id)
  have up (z : M) : h z < h (φ 1 z) := by
    simpa only [zero] using mono z (show (0 : ℝ) < 1 from zero_lt_one)
  have down (z : M) : h (φ (-1) z) < h z := by
    simpa only [zero] using mono z (show (-1 : ℝ) < 0 from neg_lt_zero.mpr zero_lt_one)
  have hit (y : M) (hy : h y ∈ Icc (0 : ℝ) 1) (r : unitInterval) :
      ∃ t, h (φ t y) = r.val := by
    let F := fun t => φ t y
    have cf : Continuous F := cφ.comp (continuous_id.prodMk continuous_const)
    apply mem_range_of_exists_le_of_exists_ge (ch.comp cf)
    · by_contra! nh
      have sub : F '' Iic 0 ⊆ h ⁻¹' Icc 0 1 := by
        rintro _ ⟨t, ht, rfl⟩
        have le : h (φ t y) ≤ h (φ 0 y) := (mono y).monotone ht
        rw [zero] at le
        exact ⟨r.property.1.trans (nh t).le, le.trans hy.2⟩
      have maps : MapsTo (φ (-1)) (F '' Iic 0) (F '' Iic 0) := by
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨-1 + t, mem_Iic.mpr (add_nonpos (neg_nonpos.mpr zero_le_one) (mem_Iic.mp ht)), (act _ _ _).symm⟩
      obtain ⟨z,hz,hm⟩ := (compact.closure_of_subset sub).exists_isMinOn
        ⟨F 0, subset_closure ⟨0,mem_Iic.mpr le_rfl,rfl⟩⟩ ch.continuousOn
      exact (down z).not_ge (hm (maps.closure (fixedtime _) hz))
    · by_contra! nh
      have sub : F '' Ici 0 ⊆ h ⁻¹' Icc 0 1 := by
        rintro _ ⟨t, ht, rfl⟩
        have le : h (φ 0 y) ≤ h (φ t y) := (mono y).monotone ht
        rw [zero] at le
        exact ⟨hy.1.trans le, (nh t).le.trans r.property.2⟩
      have maps : MapsTo (φ 1) (F '' Ici 0) (F '' Ici 0) := by
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨1 + t, mem_Ici.mpr (add_nonneg zero_le_one (mem_Ici.mp ht)), (act _ _ _).symm⟩
      obtain ⟨z,hz,hm⟩ := (compact.closure_of_subset sub).exists_isMaxOn
        ⟨F 0, subset_closure ⟨0,mem_Ici.mpr le_rfl,rfl⟩⟩ ch.continuousOn
      exact (up z).not_ge (hm (maps.closure (fixedtime _) hz))
  have base (x : X) : h (b x) = 0 := by
    have hmem : b x ∈ range b := ⟨x,rfl⟩
    rwa [rb] at hmem
  let P := X × unitInterval
  have point (p : P) := hit (b p.1) (by rw [base]; exact ⟨le_rfl, zero_le_one⟩) p.2
  let τ := fun p => Classical.choose (point p)
  have time (p : P) : h (φ (τ p) (b p.1)) = p.2.val := Classical.choose_spec (point p)
  have ct : Continuous τ := by
    apply OrderTopology.continuous_iff.mpr
    intro a
    have c1 : Continuous (fun p : P => h (φ a (b p.1))) :=
      ch.comp ((fixedtime a).comp (cb.comp continuous_fst))
    have c2 : Continuous (fun p : P => p.2.val) := continuous_subtype_val.comp continuous_snd
    constructor
    · convert isOpen_lt c1 c2 using 1
      ext p
      change a < τ p ↔ h (φ a (b p.1)) < p.2.val
      rw [← time p]
      exact (mono _).lt_iff_lt.symm
    · convert isOpen_lt c2 c1 using 1
      ext p
      change τ p < a ↔ p.2.val < h (φ a (b p.1))
      rw [← time p]
      exact (mono _).lt_iff_lt.symm
  let f : P → (h ⁻¹' Icc 0 1) := fun p => ⟨φ (τ p) (b p.1), by
    change h (φ (τ p) (b p.1)) ∈ Icc 0 1
    rw [time]
    exact p.2.property⟩
  have inj : Function.Injective f := by
    intro p q e
    have he : φ (τ p) (b p.1) = φ (τ q) (b q.1) := congrArg Subtype.val e
    have hq : b p.1 = φ (-τ p + τ q) (b q.1) := by
      rw [← act, ← he, act, neg_add_cancel, zero]
    apply Prod.ext
    · apply ib
      have hh : -τ p + τ q = 0 := by
        apply (mono (b q.1)).injective
        change h (φ (-τ p + τ q) (b q.1)) = h (φ 0 (b q.1))
        rw [← hq, zero, base, base]
      rw [hq, hh, zero]
    · apply Subtype.ext
      rw [← time p, ← time q, he]
  have sur : Function.Surjective f := by
    intro z
    obtain ⟨t,ht⟩ := hit z.val z.property 0
    have hmem : φ t z.val ∈ range b := by rw [rb]; exact ht
    obtain ⟨x,hx⟩ := hmem
    let p : P := (x,⟨h z.val,z.property⟩)
    have back : φ (-t) (b p.1) = z.val := by
      change φ (-t) (b x) = z.val
      rw [hx, act, neg_add_cancel, zero]
    have eq : τ p = -t := (mono _).injective ((time p).trans (congrArg h back.symm))
    refine ⟨p, Subtype.ext ?_⟩
    change φ (τ p) (b p.1) = z.val
    rwa [eq]
  have cf : Continuous f :=
    (cφ.comp (ct.prodMk (cb.comp continuous_fst))).subtype_mk _
  refine ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨inj,sur⟩) cf, ?_, time, fun p => ⟨τ p,rfl⟩⟩
  intro x
  have hz : τ (x,0) = 0 := by
    apply (mono (b x)).injective
    change h (φ (τ (x,0)) (b x)) = h (φ 0 (b x))
    rw [zero, base]
    exact time (x,0)
  change φ (τ (x,0)) (b x) = b x
  rw [hz, zero]
