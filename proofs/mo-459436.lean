import OMAStatements.S_mo_459436
import Mathlib

open OMA.S_mo_459436 in
theorem OMA.solution : type_of% @OMA.S_mo_459436.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R V1 V0 W1 W0 _ _ _ _ _ _ _ _ _ dX dY f1 f0 hcomm
    have hc : ∀ v : V1, f0 (dX v) = dY (f1 v) := fun v => LinearMap.congr_fun hcomm v
    -- element characterisations
    have hNinj : Function.Injective (hNeg1Map dX dY f1 f0 hcomm) ↔
        ∀ v : V1, dX v = 0 → f1 v = 0 → v = 0 := by
      constructor
      · intro h v hv hfv
        have h0 : (hNeg1Map dX dY f1 f0 hcomm) ⟨v, hv⟩ = 0 := Subtype.ext (by exact hfv)
        have := h (by rw [h0, map_zero] : (hNeg1Map dX dY f1 f0 hcomm) ⟨v, hv⟩ =
          (hNeg1Map dX dY f1 f0 hcomm) 0)
        exact congrArg Subtype.val this
      · intro h
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        rintro ⟨v, hv⟩ hz
        exact Subtype.ext (h v hv (congrArg Subtype.val hz))
    have hNsurj : Function.Surjective (hNeg1Map dX dY f1 f0 hcomm) ↔
        ∀ w : W1, dY w = 0 → ∃ v : V1, dX v = 0 ∧ f1 v = w := by
      constructor
      · intro h w hw
        obtain ⟨⟨v, hv⟩, hvw⟩ := h ⟨w, hw⟩
        exact ⟨v, hv, congrArg Subtype.val hvw⟩
      · intro h ⟨w, hw⟩
        obtain ⟨v, hv, hvw⟩ := h w hw
        exact ⟨⟨v, hv⟩, Subtype.ext hvw⟩
    have hZinj : Function.Injective (hZeroMap dX dY f1 f0 hcomm) ↔
        ∀ u : V0, f0 u ∈ LinearMap.range dY → u ∈ LinearMap.range dX := by
      constructor
      · intro h u hu
        have h0 : (hZeroMap dX dY f1 f0 hcomm) (Submodule.Quotient.mk u) = 0 := by
          rw [hZeroMap, Submodule.mapQ_apply]
          exact (Submodule.Quotient.mk_eq_zero _).2 hu
        have := h (by rw [h0, map_zero] :
          (hZeroMap dX dY f1 f0 hcomm) (Submodule.Quotient.mk u) =
            (hZeroMap dX dY f1 f0 hcomm) 0)
        exact (Submodule.Quotient.mk_eq_zero _).1 this
      · intro h
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro q hq
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range dX) q
        rw [hZeroMap, Submodule.mapQ_apply] at hq
        exact (Submodule.Quotient.mk_eq_zero _).2
          (h u ((Submodule.Quotient.mk_eq_zero _).1 hq))
    have hZsurj : Function.Surjective (hZeroMap dX dY f1 f0 hcomm) ↔
        ∀ y : W0, ∃ u : V0, f0 u - y ∈ LinearMap.range dY := by
      constructor
      · intro h y
        obtain ⟨q, hq⟩ := h (Submodule.Quotient.mk y)
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range dX) q
        rw [hZeroMap, Submodule.mapQ_apply] at hq
        exact ⟨u, (Submodule.Quotient.eq _).1 hq⟩
      · intro h q
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range dY) q
        obtain ⟨u, hu⟩ := h y
        refine ⟨Submodule.Quotient.mk u, ?_⟩
        rw [hZeroMap, Submodule.mapQ_apply]
        exact (Submodule.Quotient.eq _).2 hu
    -- membership facts
    have hmemk1 : ∀ v : V1, v ∈ LinearMap.ker (fiberMap1 dX f1) ↔ dX v = 0 ∧ f1 v = 0 := by
      intro v
      constructor
      · intro hv
        have : (dX v, f1 v) = ((0 : V0), (0 : W1)) := hv
        exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
      · rintro ⟨h1, h2⟩
        show (dX v, f1 v) = 0
        rw [h1, h2]; rfl
    have hmemk0 : ∀ p : V0 × W1, p ∈ LinearMap.ker (fiberMap0 dY f0) ↔ f0 p.1 = dY p.2 := by
      intro p
      constructor
      · intro hp
        have : f0 p.1 - dY p.2 = 0 := hp
        exact sub_eq_zero.1 this
      · intro hp
        show f0 p.1 - dY p.2 = 0
        rw [hp, sub_self]
    have hmemr1 : ∀ p : V0 × W1, p ∈ LinearMap.range (fiberMap1 dX f1) ↔
        ∃ v : V1, dX v = p.1 ∧ f1 v = p.2 := by
      intro p
      constructor
      · rintro ⟨v, hv⟩
        exact ⟨v, congrArg Prod.fst hv, congrArg Prod.snd hv⟩
      · rintro ⟨v, h1, h2⟩
        exact ⟨v, by show (dX v, f1 v) = p; rw [h1, h2]⟩
    have hA : LinearMap.ker (fiberMap1 dX f1) = ⊥ ↔
        Function.Injective (hNeg1Map dX dY f1 f0 hcomm) := by
      rw [hNinj]
      constructor
      · intro h v hv hfv
        have : v ∈ LinearMap.ker (fiberMap1 dX f1) := (hmemk1 v).2 ⟨hv, hfv⟩
        rw [h] at this
        exact this
      · intro h
        rw [Submodule.eq_bot_iff]
        intro v hv
        obtain ⟨h1, h2⟩ := (hmemk1 v).1 hv
        exact h v h1 h2
    have hB : LinearMap.ker (fiberMap0 dY f0) = LinearMap.range (fiberMap1 dX f1) ↔
        (Function.Surjective (hNeg1Map dX dY f1 f0 hcomm) ∧
          Function.Injective (hZeroMap dX dY f1 f0 hcomm)) := by
      rw [hNsurj, hZinj]
      constructor
      · intro h
        constructor
        · intro w hw
          have hmem : ((0 : V0), w) ∈ LinearMap.ker (fiberMap0 dY f0) := by
            rw [hmemk0]
            simp [hw]
          rw [h, hmemr1] at hmem
          obtain ⟨v, h1, h2⟩ := hmem
          exact ⟨v, h1, h2⟩
        · intro u hu
          obtain ⟨w, hw⟩ := hu
          have hmem : (u, w) ∈ LinearMap.ker (fiberMap0 dY f0) := by
            rw [hmemk0]; exact hw.symm
          rw [h, hmemr1] at hmem
          obtain ⟨v, h1, _⟩ := hmem
          exact ⟨v, h1⟩
      · rintro ⟨hs, hi⟩
        apply le_antisymm
        · intro p hp
          rw [hmemk0] at hp
          have hu : f0 p.1 ∈ LinearMap.range dY := ⟨p.2, hp.symm⟩
          obtain ⟨v, hv⟩ := hi p.1 hu
          have hdy : dY (p.2 - f1 v) = 0 := by
            rw [map_sub, ← hp, ← hv, hc]
            exact sub_self _
          obtain ⟨v', hv'1, hv'2⟩ := hs (p.2 - f1 v) hdy
          rw [hmemr1]
          refine ⟨v + v', ?_, ?_⟩
          · rw [map_add, hv'1, add_zero, hv]
          · rw [map_add, hv'2]
            abel
        · intro p hp
          rw [hmemr1] at hp
          obtain ⟨v, h1, h2⟩ := hp
          rw [hmemk0, ← h1, ← h2, hc]
    have hC : LinearMap.range (fiberMap0 dY f0) = ⊤ ↔
        Function.Surjective (hZeroMap dX dY f1 f0 hcomm) := by
      rw [hZsurj]
      constructor
      · intro h y
        have : y ∈ LinearMap.range (fiberMap0 dY f0) := by rw [h]; trivial
        obtain ⟨p, hp⟩ := this
        have hp' : f0 p.1 - dY p.2 = y := hp
        exact ⟨p.1, ⟨p.2, by rw [← hp']; abel⟩⟩
      · intro h
        rw [eq_top_iff]
        intro y _
        obtain ⟨u, w, hw⟩ := h y
        exact ⟨(u, w), by show f0 u - dY w = y; rw [hw]; abel⟩
    refine ⟨?_, hA, hB, ?_, ?_⟩
    · ext v
      simp only [LinearMap.zero_apply, LinearMap.coe_comp, Function.comp_apply]
      show f0 (dX v) - dY (f1 v) = 0
      rw [hc]; exact sub_self _
    · constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨hs, hi⟩ := hB.1 h2
        exact ⟨⟨hA.1 h1, hs⟩, hi⟩
      · rintro ⟨⟨hinj, hs⟩, hi⟩
        exact ⟨hA.2 hinj, hB.2 ⟨hs, hi⟩⟩
    · constructor
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨hs, hi⟩ := hB.1 h2
        exact ⟨⟨hA.1 h1, hs⟩, hi, hC.1 h3⟩
      · rintro ⟨⟨hinj, hs⟩, hi, hsu⟩
        exact ⟨hA.2 hinj, hB.2 ⟨hs, hi⟩, hC.2 hsu⟩
  · intro R _ _ dX dY f1 f0 hcomm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b _
      exact Subtype.ext (Subsingleton.elim _ _)
    · intro a b _
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range dX) a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range dX) b
      exact congrArg _ (Subsingleton.elim x y)
    · intro h
      have hmem : (1 : R) ∈ LinearMap.ker dY := Subsingleton.elim _ _
      obtain ⟨v, hv⟩ := h ⟨1, hmem⟩
      have h1 : f1 v.1 = 1 := congrArg Subtype.val hv
      have h2 : f1 v.1 = 0 := rfl
      exact one_ne_zero (h1.symm.trans h2)
    · intro h
      have hmem : ((0 : PUnit), (1 : R)) ∈ LinearMap.ker (fiberMap0 dY f0) :=
        Subsingleton.elim _ _
      rw [h] at hmem
      obtain ⟨v, hv⟩ := hmem
      have h1 : f1 v = 1 := congrArg Prod.snd hv
      have h2 : f1 v = 0 := rfl
      exact one_ne_zero (h1.symm.trans h2)
  · intro R _ _ dX dY f1 f0 hcomm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b
      exact ⟨0, Subtype.ext (Subsingleton.elim _ _)⟩
    · intro a b _
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range dX) a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range dX) b
      exact congrArg _ (Subsingleton.elim x y)
    · intro h
      have h1 : (1 : R) ∈ LinearMap.ker dX := Subsingleton.elim _ _
      have h2 : (⟨1, h1⟩ : LinearMap.ker dX) = 0 := h (Subtype.ext (Subsingleton.elim _ _))
      exact one_ne_zero (congrArg Subtype.val h2)
    · intro h
      have hmem : (1 : R) ∈ LinearMap.ker (fiberMap1 dX f1) := Subsingleton.elim _ _
      rw [h] at hmem
      simp at hmem
  · intro R _ _ dX dY f1 f0 hcomm
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro a b _
      exact Subtype.ext (Subsingleton.elim _ _)
    · intro b
      exact ⟨0, Subtype.ext (Subsingleton.elim _ _)⟩
    · intro h
      have hsub : ∀ a b, (hZeroMap dX dY f1 f0 hcomm) a = (hZeroMap dX dY f1 f0 hcomm) b := by
        intro a b
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range dX) a
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range dX) b
        rw [hZeroMap, Submodule.mapQ_apply, Submodule.mapQ_apply]
      have h2 : (Submodule.Quotient.mk (1 : R) : R ⧸ LinearMap.range dX) =
          Submodule.Quotient.mk 0 := h (hsub _ _)
      rw [Submodule.Quotient.eq] at h2
      obtain ⟨u, hu⟩ := h2
      have h3 : dX u = 0 := rfl
      rw [h3, sub_zero] at hu
      exact one_ne_zero hu.symm
    · intro h
      have hmem : ((1 : R), (0 : PUnit)) ∈ LinearMap.ker (fiberMap0 dY f0) :=
        Subsingleton.elim _ _
      rw [h] at hmem
      obtain ⟨v, hv⟩ := hmem
      have h1 : dX v = 1 := congrArg Prod.fst hv
      have h2 : dX v = 0 := rfl
      exact one_ne_zero (h1.symm.trans h2)
