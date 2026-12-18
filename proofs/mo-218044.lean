import OMAStatements.S_mo_218044

open Set Bundle OMA.S_mo_218044

namespace OMA_mo_218044

private lemma readsSections_of_trivialization {X Z F : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace F]
    {projection : Z → X} (e : Trivialization F projection) :
    ReadsSections e := by
  constructor
  · intro s hs
    constructor
    · intro hcont
      have hmaps : MapsTo s e.baseSet e.source := by
        intro x hx
        rw [e.mem_source, hs x hx]
        exact hx
      exact continuous_snd.comp_continuousOn (e.toOpenPartialHomeomorph.continuousOn.comp hcont hmaps)
    · intro hcont
      have hpair : ContinuousOn (fun x => (x, (e (s x)).2)) e.baseSet :=
        continuousOn_id.prodMk hcont
      have hmaps : MapsTo (fun x => (x, (e (s x)).2)) e.baseSet e.target := by
        intro x hx
        rw [e.mem_target]
        exact hx
      have hcomp : ContinuousOn (fun x => e.toOpenPartialHomeomorph.symm (x, (e (s x)).2)) e.baseSet :=
        e.toOpenPartialHomeomorph.continuousOn_symm.comp hpair hmaps
      refine hcomp.congr ?_
      intro x hx
      have hsx : s x ∈ e.source := by
        rw [e.mem_source, hs x hx]
        exact hx
      have hfst : (e (s x)).1 = x := (e.proj_toFun (s x) hsx).trans (hs x hx)
      have hpair_eq : (x, (e (s x)).2) = e (s x) := by
        ext
        · exact hfst.symm
        · rfl
      dsimp only
      rw [hpair_eq]
      exact (e.left_inv hsx).symm
  · intro f
    refine ⟨fun x => e.toOpenPartialHomeomorph.symm (x, f x), ?_, ?_⟩
    · intro x hx
      have hmem : (x, f x) ∈ e.target := by
        rw [e.mem_target]
        exact hx
      have hright : e (e.toOpenPartialHomeomorph.symm (x, f x)) = (x, f x) :=
        e.right_inv hmem
      have hsrc : e.toOpenPartialHomeomorph.symm (x, f x) ∈ e.source :=
        e.map_target hmem
      refine ⟨?_, hright⟩
      have hproj : (e (e.toOpenPartialHomeomorph.symm (x, f x))).1 =
          projection (e.toOpenPartialHomeomorph.symm (x, f x)) := e.proj_toFun _ hsrc
      rw [hright] at hproj
      exact hproj.symm
    · intro t ht x hx
      have hmem : (x, f x) ∈ e.target := by
        rw [e.mem_target]
        exact hx
      have htsrc : t x ∈ e.source := by
        rw [e.mem_source, (ht x hx).1]
        exact hx
      have hssrc : e.toOpenPartialHomeomorph.symm (x, f x) ∈ e.source :=
        e.map_target hmem
      apply e.injOn htsrc hssrc
      exact ((ht x hx).2).trans (e.right_inv hmem).symm

end OMA_mo_218044

theorem OMA.solution : type_of% @OMA.S_mo_218044.main := by
  intro M V ι _ _ _ T E B hbase hidx hB hcc
  have hbase_i : ∀ i, E.baseSet i = T.baseSet i := fun i => congrFun hbase i
  have hidx_x : ∀ x, E.indexAt x = T.indexAt x := fun x => congrFun hidx x
  have hcoord_fst : ∀ i (p : E.TotalSpace), p.1 ∈ T.baseSet i →
      (T.localTriv i (anchor T E p)).2 = (E.localTriv i p).2.1 := by
    intro i p hp
    have hmem : p.1 ∈ T.baseSet (T.indexAt p.1) ∩ T.baseSet i :=
      ⟨T.mem_baseSet_at p.1, hp⟩
    have h1 := (hcc (T.indexAt p.1) i p.1 hmem p.2).1
    change T.coordChange (T.indexAt p.1) i p.1 p.2.1 =
      (E.coordChange (E.indexAt p.1) i p.1 p.2).1
    rw [hidx_x p.1]
    exact h1.symm
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: ReadsSections for E.localTriv i and construction of e : Trivialization (Cov V) (anchor T E)
    intro i
    refine ⟨OMA_mo_218044.readsSections_of_trivialization (E.localTriv i), ?_⟩
    let toF : E.TotalSpace → T.TotalSpace × Cov V :=
      fun p => (anchor T E p, (E.localTriv i p).2.2)
    let invF : T.TotalSpace × Cov V → E.TotalSpace :=
      fun q => (E.localTriv i).toOpenPartialHomeomorph.symm (q.1.1, ((T.localTriv i q.1).2, q.2))
    have hEsrc : (E.localTriv i).source = E.proj ⁻¹' T.baseSet i := by
      rw [(E.localTriv i).source_eq]
      change E.proj ⁻¹' E.baseSet i = E.proj ⁻¹' T.baseSet i
      rw [hbase_i i]
    have hTsrc : (T.localTriv i).source = T.proj ⁻¹' T.baseSet i :=
      (T.localTriv i).source_eq
    have hleft : ∀ p ∈ E.proj ⁻¹' T.baseSet i, invF (toF p) = p := by
      intro p hp
      dsimp only [invF, toF]
      have hpE : p ∈ (E.localTriv i).source := by rw [hEsrc]; exact hp
      have hfst : (T.localTriv i (anchor T E p)).2 = (E.localTriv i p).2.1 := hcoord_fst i p hp
      have heq : (p.1, ((T.localTriv i (anchor T E p)).2, (E.localTriv i p).2.2)) = E.localTriv i p := by
        rw [hfst]
        have hproj : (E.localTriv i p).1 = p.1 := (E.localTriv i).proj_toFun p hpE
        exact Prod.ext hproj.symm (Prod.eta (E.localTriv i p).2)
      change (E.localTriv i).toOpenPartialHomeomorph.symm
        (p.1, ((T.localTriv i (anchor T E p)).2, (E.localTriv i p).2.2)) = p
      rw [heq]
      exact (E.localTriv i).left_inv hpE
    have hright : ∀ q ∈ (T.proj ⁻¹' T.baseSet i) ×ˢ (univ : Set (Cov V)), toF (invF q) = q := by
      intro q hq
      dsimp only [toF, invF]
      have hq1 : q.1.1 ∈ T.baseSet i := hq.1
      have hmemE : (q.1.1, ((T.localTriv i q.1).2, q.2)) ∈ (E.localTriv i).target := by
        rw [(E.localTriv i).target_eq]
        exact ⟨by rw [← hbase_i i] at hq1; exact hq1, trivial⟩
      set p := (E.localTriv i).toOpenPartialHomeomorph.symm (q.1.1, ((T.localTriv i q.1).2, q.2))
      have hpE : p ∈ (E.localTriv i).source := (E.localTriv i).map_target hmemE
      have hpEval : E.localTriv i p = (q.1.1, ((T.localTriv i q.1).2, q.2)) :=
        (E.localTriv i).right_inv hmemE
      have hp1 : p.1 = q.1.1 := by
        have h : (E.localTriv i p).1 = p.1 := (E.localTriv i).proj_toFun p hpE
        rw [hpEval] at h
        exact h.symm
      have hpT : p.1 ∈ T.baseSet i := by rw [hp1]; exact hq1
      have hanc_eq : anchor T E p = q.1 := by
        have hsrc1 : anchor T E p ∈ (T.localTriv i).source := by
          rw [hTsrc]; exact hpT
        have hsrc2 : q.1 ∈ (T.localTriv i).source := by
          rw [hTsrc]; exact hq1
        apply (T.localTriv i).injOn hsrc1 hsrc2
        apply Prod.ext
        · rw [(T.localTriv i).proj_toFun _ hsrc1, (T.localTriv i).proj_toFun _ hsrc2]
          exact hp1
        · change (T.localTriv i (anchor T E p)).2 = (T.localTriv i q.1).2
          rw [hcoord_fst i p hpT, hpEval]
      apply Prod.ext
      · exact hanc_eq
      · rw [hpEval]
    have hcont_toF : ContinuousOn toF (E.proj ⁻¹' T.baseSet i) := by
      have hcontE : ContinuousOn (E.localTriv i) (E.proj ⁻¹' T.baseSet i) := by
        rw [← hEsrc]; exact (E.localTriv i).continuousOn
      have hcont_snd : ContinuousOn (fun p => (E.localTriv i p).2.2) (E.proj ⁻¹' T.baseSet i) :=
        continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hcontE)
      have hcont_anc : ContinuousOn (anchor T E) (E.proj ⁻¹' T.baseSet i) := by
        have hpair : ContinuousOn (fun p => (p.1, (E.localTriv i p).2.1)) (E.proj ⁻¹' T.baseSet i) :=
          (E.continuous_proj.continuousOn).prodMk
            (continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn hcontE))
        have hmaps : MapsTo (fun p => (p.1, (E.localTriv i p).2.1))
            (E.proj ⁻¹' T.baseSet i) (T.localTriv i).target := by
          intro p hp
          rw [(T.localTriv i).target_eq]
          exact ⟨hp, trivial⟩
        have hcomp := (T.localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp hpair hmaps
        refine hcomp.congr ?_
        intro p hp
        have hsrc : anchor T E p ∈ (T.localTriv i).source := by
          rw [hTsrc]; exact hp
        have heq : (p.1, (E.localTriv i p).2.1) = T.localTriv i (anchor T E p) := by
          apply Prod.ext
          · exact ((T.localTriv i).proj_toFun _ hsrc).symm
          · exact (hcoord_fst i p hp).symm
        dsimp only [Function.comp_apply]
        rw [heq]
        exact ((T.localTriv i).left_inv hsrc).symm
      exact hcont_anc.prodMk hcont_snd
    have hcont_invF : ContinuousOn invF ((T.proj ⁻¹' T.baseSet i) ×ˢ (univ : Set (Cov V))) := by
      have hcontT : ContinuousOn (fun q : T.TotalSpace × Cov V => T.localTriv i q.1)
          ((T.proj ⁻¹' T.baseSet i) ×ˢ univ) := by
        refine (T.localTriv i).continuousOn.comp continuous_fst.continuousOn ?_
        intro q hq
        rw [hTsrc]
        exact hq.1
      have hpair : ContinuousOn
          (fun q : T.TotalSpace × Cov V => (q.1.1, ((T.localTriv i q.1).2, q.2)))
          ((T.proj ⁻¹' T.baseSet i) ×ˢ univ) :=
        ((T.continuous_proj.comp continuous_fst).continuousOn).prodMk
          ((continuous_snd.comp_continuousOn hcontT).prodMk continuous_snd.continuousOn)
      have hmaps : MapsTo
          (fun q : T.TotalSpace × Cov V => (q.1.1, ((T.localTriv i q.1).2, q.2)))
          ((T.proj ⁻¹' T.baseSet i) ×ˢ univ) (E.localTriv i).target := by
        intro q hq
        rw [(E.localTriv i).target_eq]
        exact ⟨by change q.1.1 ∈ E.baseSet i; rw [hbase_i i]; exact hq.1, trivial⟩
      exact (E.localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp hpair hmaps
    let e : Trivialization (Cov V) (anchor T E) :=
      { toFun := toF
        invFun := invF
        source := E.proj ⁻¹' T.baseSet i
        target := (T.proj ⁻¹' T.baseSet i) ×ˢ univ
        map_source' := fun p hp => ⟨hp, trivial⟩
        map_target' := fun q hq => by
          have hmemE : (q.1.1, ((T.localTriv i q.1).2, q.2)) ∈ (E.localTriv i).target := by
            rw [(E.localTriv i).target_eq]
            exact ⟨by change q.1.1 ∈ E.baseSet i; rw [hbase_i i]; exact hq.1, trivial⟩
          have hpE : invF q ∈ (E.localTriv i).source := (E.localTriv i).map_target hmemE
          rw [hEsrc] at hpE
          exact hpE
        left_inv' := hleft
        right_inv' := hright
        open_source := (T.isOpen_baseSet i).preimage E.continuous_proj
        open_target := ((T.isOpen_baseSet i).preimage T.continuous_proj).prod isOpen_univ
        continuousOn_toFun := hcont_toF
        continuousOn_invFun := hcont_invF
        baseSet := T.proj ⁻¹' T.baseSet i
        open_baseSet := (T.isOpen_baseSet i).preimage T.continuous_proj
        source_eq := rfl
        target_eq := rfl
        proj_toFun := fun _ _ => rfl }
    refine ⟨e, rfl, OMA_mo_218044.readsSections_of_trivialization e, ?_⟩
    intro p hp
    exact ⟨hcoord_fst i p hp, rfl⟩
  · -- Part 2: Coordinate change formula and invariance of ξ(v)
    intro i j p hp
    have hpE : p.1 ∈ E.baseSet (E.indexAt p.1) ∧ p.1 ∈ E.baseSet i ∧ p.1 ∈ E.baseSet j :=
      ⟨E.mem_baseSet_at p.1, by rw [hbase_i i]; exact hp.1, by rw [hbase_i j]; exact hp.2⟩
    have hba : (E.localTriv j p).2 = E.coordChange i j p.1 (E.localTriv i p).2 := by
      change E.coordChange (E.indexAt p.1) j p.1 p.2 =
        E.coordChange i j p.1 (E.coordChange (E.indexAt p.1) i p.1 p.2)
      exact (E.coordChange_comp (E.indexAt p.1) i j p.1 ⟨⟨hpE.1, hpE.2.1⟩, hpE.2.2⟩ p.2).symm
    have hcc_a := hcc i j p.1 hp (E.localTriv i p).2
    refine ⟨?_, ?_⟩
    · intro w
      rw [hba]
      exact hcc_a.2 w
    · rw [hba, hcc_a.1, hcc_a.2 (E.localTriv i p).2.1, hB i j p.1 hp (E.localTriv i p).2.1, add_zero]
  · -- Part 3: Section of E → M cannot be a section of E → TM via T.proj unless V is subsingleton
    intro s _ hinv ⟨x⟩
    refine ⟨fun v w => ?_⟩
    have hv : anchor T E (s x) = ⟨x, v⟩ := hinv ⟨x, v⟩
    have hw : anchor T E (s x) = ⟨x, w⟩ := hinv ⟨x, w⟩
    have heq : (⟨x, v⟩ : T.TotalSpace) = ⟨x, w⟩ := hv.symm.trans hw
    cases heq; rfl
