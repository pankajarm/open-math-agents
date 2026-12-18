import OMAStatements.S_mo_509414

namespace OMA.P_mo_509414

open FirstOrder OMA.S_mo_509414

private lemma not_basicAxioms (M : SmallSetStructure) (h : BasicAxioms M) : False := by
  let U := M.dualProject M.emptySet M.emptySet
  have hU : ∀ a, M.mem a U := fun a => by
    rw [(h.dualProject M.emptySet M.emptySet).2]
    intro b hb
    exact ((h.emptySet.2 _).mp hb).elim
  let E := M.equalityTable U
  let T := M.membershipTable U
  let D := M.inter E T
  let S := M.project D
  have hS : ∀ a, M.mem a S ↔ M.mem a a := fun a => by
    rw [(h.project D).2]
    constructor
    · rintro ⟨b, hb⟩
      rw [(h.inter E T).2] at hb
      rcases ((h.equalityTable U).2 _).mp hb.1 with ⟨c, hc, _⟩
      rcases ((h.membershipTable U).2 _).mp hb.2 with ⟨x, y, hxy, hmem, _⟩
      have h1 := h.orderedPairInjective _ _ _ _ hc
      have h2 := h.orderedPairInjective _ _ _ _ hxy
      rw [← h2.1, ← h2.2, h1.1, h1.2] at hmem
      rw [h1.1]; exact hmem
    · intro haa
      refine ⟨a, ?_⟩
      rw [(h.inter E T).2]
      exact ⟨((h.equalityTable U).2 _).mpr ⟨a, rfl, hU a⟩,
        ((h.membershipTable U).2 _).mpr ⟨a, a, rfl, haa, hU a⟩⟩
  let R := M.pseudocomplement S M.emptySet U
  have hR : ∀ a, M.mem a R ↔ ¬ M.mem a a := fun a => by
    rw [(h.pseudocomplement S M.emptySet U).2]
    constructor
    · rintro ⟨himp, _⟩ haa
      exact (h.emptySet.2 a).mp (himp ((hS a).mpr haa))
    · intro hnaa
      exact ⟨fun haS => (hnaa ((hS a).mp haS)).elim, hU a⟩
  have hRR := hR R
  tauto

private abbrev zfModel : SetStructure where
  Carrier := ZFSet.{0}
  atom := fun _ => False
  mem := fun a b => a ∈ b

private lemma zfModel_isZFA : IsZFA zfModel := by
  refine
    { atomsEmpty := fun _ ha => ha.elim
      extensionality := fun a b _ _ h => ZFSet.ext h
      emptySet := ⟨(∅ : ZFSet.{0}), fun h => h, fun z hz => (ZFSet.notMem_empty z hz).elim⟩
      pairing := fun a b => ⟨({a, b} : ZFSet.{0}), fun h => h, fun z => ZFSet.mem_pair⟩
      union := fun a _ => ⟨ZFSet.sUnion a, fun h => h, fun z => ZFSet.mem_sUnion⟩
      powerSet := fun a _ => ⟨ZFSet.powerset a, fun h => h, fun z => by
        change z ∈ ZFSet.powerset a ↔ _
        rw [ZFSet.mem_powerset]
        exact ⟨fun h => ⟨fun hf => hf, fun w hw => h hw⟩, fun h w hw => h.2 w hw⟩⟩
      infinity := ⟨ZFSet.omega, fun h => h,
        ⟨(∅ : ZFSet.{0}), ⟨fun h => h, fun z hz => (ZFSet.notMem_empty z hz).elim⟩, ZFSet.omega_zero⟩,
        fun a ha => ⟨insert a a,
          ⟨fun h => h, fun z => by
            change z ∈ insert a a ↔ _
            rw [ZFSet.mem_insert_iff]
            exact or_comm⟩,
          ZFSet.omega_succ ha⟩⟩
      separation := fun n φ v a _ =>
        ⟨ZFSet.sep (fun z => zfModel.realize φ (fun x => x.elim z v)) a,
          fun h => h, fun z => ZFSet.mem_sep⟩
      foundation := fun a ⟨z, hz⟩ => by
        have hne : a ≠ (∅ : ZFSet.{0}) := fun h0 => ZFSet.notMem_empty z (h0 ▸ hz)
        rcases ZFSet.regularity a hne with ⟨b, hba, hdisj⟩
        refine ⟨b, hba, fun w hwa hwb => ?_⟩
        have hmem : w ∈ a ∩ b := ZFSet.mem_inter.mpr ⟨hwa, hwb⟩
        rw [hdisj] at hmem
        exact ZFSet.notMem_empty w hmem
      replacement := fun n φ v a _ huniq => by
        classical
        let f : ZFSet.{0} → ZFSet.{0} := fun x =>
          if h : ∃ y, zfModel.realize φ (replacementAssignment v x y) then
            Classical.choose h
          else ∅
        let b : ZFSet.{0} := ZFSet.mk ⟨a.out.Type, fun i => (f (ZFSet.mk (a.out.Func i))).out⟩
        refine ⟨b, fun h => h, fun y => ?_⟩
        change y ∈ b ↔ ∃ x, x ∈ a ∧ zfModel.realize φ (replacementAssignment v x y)
        have hmem_b : y ∈ b ↔ ∃ i : a.out.Type, f (ZFSet.mk (a.out.Func i)) = y := by
          constructor
          · intro hyb
            have hyb' : ZFSet.mk y.out ∈
                ZFSet.mk ⟨a.out.Type, fun i => (f (ZFSet.mk (a.out.Func i))).out⟩ := by
              simpa only [ZFSet.mk_out] using hyb
            rcases (ZFSet.mk_mem_iff).mp hyb' with ⟨i, hi⟩
            refine ⟨i, ?_⟩
            have h1 : ZFSet.mk y.out = ZFSet.mk (f (ZFSet.mk (a.out.Func i))).out :=
              Quotient.sound hi
            simpa only [ZFSet.mk_out] using h1.symm
          · rintro ⟨i, rfl⟩
            have h1 : ZFSet.mk (f (ZFSet.mk (a.out.Func i))).out ∈ b :=
              (ZFSet.mk_mem_iff).mpr ⟨i, PSet.Equiv.refl _⟩
            simpa only [ZFSet.mk_out] using h1
        have hmem_a : ∀ x : ZFSet.{0}, x ∈ a ↔ ∃ i : a.out.Type, ZFSet.mk (a.out.Func i) = x := fun x => by
          constructor
          · intro hxa
            have hxa' : ZFSet.mk x.out ∈ ZFSet.mk a.out := by
              simpa only [ZFSet.mk_out] using hxa
            rcases (ZFSet.mk_mem_iff).mp hxa' with ⟨i, hi⟩
            refine ⟨i, ?_⟩
            have h1 : ZFSet.mk x.out = ZFSet.mk (a.out.Func i) := Quotient.sound hi
            simpa only [ZFSet.mk_out] using h1.symm
          · rintro ⟨i, rfl⟩
            have h1 : ZFSet.mk (a.out.Func i) ∈ ZFSet.mk a.out :=
              (ZFSet.mk_mem_iff).mpr ⟨i, PSet.Equiv.refl _⟩
            simpa only [ZFSet.mk_out] using h1
        rw [hmem_b]
        constructor
        · rintro ⟨i, rfl⟩
          have hxa : ZFSet.mk (a.out.Func i) ∈ a := (hmem_a _).mpr ⟨i, rfl⟩
          refine ⟨ZFSet.mk (a.out.Func i), hxa, ?_⟩
          have hex : ∃ y, zfModel.realize φ (replacementAssignment v (ZFSet.mk (a.out.Func i)) y) :=
            (huniq _ hxa).exists
          simpa [f, hex] using Classical.choose_spec hex
        · rintro ⟨x, hxa, hφ⟩
          rcases (hmem_a x).mp hxa with ⟨i, rfl⟩
          refine ⟨i, ?_⟩
          have hex : ∃ y, zfModel.realize φ (replacementAssignment v (ZFSet.mk (a.out.Func i)) y) :=
            ⟨y, hφ⟩
          have hspec : zfModel.realize φ (replacementAssignment v (ZFSet.mk (a.out.Func i)) (f (ZFSet.mk (a.out.Func i)))) := by
            simpa [f, hex] using Classical.choose_spec hex
          exact (huniq _ hxa).unique hspec hφ }

private lemma not_satisfies_falsum : ¬ zfModel.satisfies (⊥ : baseLanguage.Sentence) := by
  simp [SetStructure.satisfies, SetStructure.realize]

end OMA.P_mo_509414

theorem OMA.solution : type_of% @OMA.S_mo_509414.main := by
  refine ⟨?_, fun Extra => ?_⟩
  · intro hcons
    have hbot := hcons (⊥ : OMA.S_mo_509414.baseLanguage.Sentence)
      (fun M hM => (OMA.P_mo_509414.not_basicAxioms M hM.1.toBasicAxioms).elim)
      OMA.P_mo_509414.zfModel OMA.P_mo_509414.zfModel_isZFA.toIsZermelo
    exact OMA.P_mo_509414.not_satisfies_falsum hbot
  · intro hcons
    have hbot := hcons (⊥ : OMA.S_mo_509414.baseLanguage.Sentence)
      (fun M hM => (OMA.P_mo_509414.not_basicAxioms M hM.1.toBasicAxioms).elim)
      OMA.P_mo_509414.zfModel OMA.P_mo_509414.zfModel_isZFA
    exact OMA.P_mo_509414.not_satisfies_falsum hbot
