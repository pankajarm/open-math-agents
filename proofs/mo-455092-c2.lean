import OMAStatements.S_mo_455092_c2

/-!
Proof of `OMA.S_mo_455092_c2.main`.
Credit: @pankajarm; parent statement statements/mo-455092.lean by @Aryan-Poonacha (pull request 110122);
parent proof proofs/mo-455092.lean by @pramakaisar (pull request 137741).
-/

namespace OMA.S_mo_455092_c2

noncomputable section

open MeasureTheory Set Filter Topology

/-! ### Part 1: Discrete group characterization, finite counting formula, and parent main -/

private lemma conj_npow {G : Type*} [Group G] [TopologicalSpace G] {a b : G}
    (h : G ≃ₜ G) (hh : ∀ x : G, h (a * x) = b * h x) :
    ∀ (n : ℕ) (x : G), h (a ^ n * x) = b ^ n * h x
  | 0, x => by simp
  | n + 1, x => by
      rw [pow_succ', mul_assoc, hh, conj_npow h hh n x, ← mul_assoc, ← pow_succ']

private lemma conj_zpow {G : Type*} [Group G] [TopologicalSpace G] {a b : G}
    (h : G ≃ₜ G) (hh : ∀ x : G, h (a * x) = b * h x) (z : ℤ) (x : G) :
    h (a ^ z * x) = b ^ z * h x := by
  cases z with
  | ofNat n =>
      simpa using conj_npow h hh n x
  | negSucc n =>
      have h1 := conj_npow h hh (n + 1) (a ^ (Int.negSucc n) * x)
      have hcancel : a ^ (n + 1) * (a ^ (Int.negSucc n) * x) = x := by
        rw [← mul_assoc, zpow_negSucc, mul_inv_cancel, one_mul]
      rw [hcancel] at h1
      have h2 := congrArg ((b ^ (n + 1))⁻¹ * ·) h1
      rw [← mul_assoc, inv_mul_cancel, one_mul] at h2
      change h (a ^ Int.negSucc n * x) = b ^ Int.negSucc n * h x
      rw [zpow_negSucc b n]
      exact h2.symm

private lemma conj_symm {G : Type*} [Group G] [TopologicalSpace G] {a b : G}
    (h : G ≃ₜ G) (hh : ∀ x : G, h (a * x) = b * h x) :
    ∀ y : G, h.symm (b * y) = a * h.symm y := by
  intro y
  apply h.injective
  rw [Homeomorph.apply_symm_apply, hh, Homeomorph.apply_symm_apply]

private lemma orderOf_eq_of_topConj {G : Type*} [Group G] [TopologicalSpace G] {a b : G}
    (h : topConj G a b) : orderOf a = orderOf b := by
  obtain ⟨e, he⟩ := h
  rw [orderOf_eq_orderOf_iff]
  intro n
  constructor
  · intro han
    have h1 := conj_npow e he n 1
    rw [han, one_mul] at h1
    exact mul_right_cancel (b := e 1) (by simpa using h1.symm)
  · intro hbn
    have h1 := conj_npow e.symm (conj_symm e he) n 1
    rw [hbn, one_mul] at h1
    exact mul_right_cancel (b := e.symm 1) (by simpa using h1.symm)

private lemma zpow_eq_one_iff_of_orderOf_eq {G : Type*} [Group G] {a b : G}
    (hord : orderOf a = orderOf b) (z : ℤ) : a ^ z = 1 ↔ b ^ z = 1 := by
  by_cases h0 : orderOf a = 0
  · have h0b : orderOf b = 0 := hord ▸ h0
    have hna : ¬ IsOfFinOrder a := fun hf => (orderOf_pos_iff.mpr hf).ne' h0
    have hnb : ¬ IsOfFinOrder b := fun hf => (orderOf_pos_iff.mpr hf).ne' h0b
    have hza : a ^ z = 1 ↔ z = 0 := by
      constructor
      · intro hz
        by_contra hz0
        have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
        have hpow : a ^ z.natAbs = 1 := by
          cases z with
          | ofNat n => simpa using hz
          | negSucc n =>
              rw [zpow_negSucc, inv_eq_one] at hz
              simpa using hz
        exact hna (isOfFinOrder_iff_pow_eq_one.mpr ⟨z.natAbs, hpos, hpow⟩)
      · rintro rfl; simp
    have hzb : b ^ z = 1 ↔ z = 0 := by
      constructor
      · intro hz
        by_contra hz0
        have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
        have hpow : b ^ z.natAbs = 1 := by
          cases z with
          | ofNat n => simpa using hz
          | negSucc n =>
              rw [zpow_negSucc, inv_eq_one] at hz
              simpa using hz
        exact hnb (isOfFinOrder_iff_pow_eq_one.mpr ⟨z.natAbs, hpos, hpow⟩)
      · rintro rfl; simp
    exact hza.trans hzb.symm
  · rw [← orderOf_dvd_iff_zpow_eq_one, ← orderOf_dvd_iff_zpow_eq_one, hord]

private lemma discrete_topConj_iff (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (a b : G) :
    topConj G a b ↔
      orderOf a = orderOf b ∧
      Nonempty ((G ⧸ Subgroup.zpowers a) ≃ (G ⧸ Subgroup.zpowers b)) := by
  constructor
  · intro h
    refine ⟨orderOf_eq_of_topConj h, ?_⟩
    obtain ⟨e, he⟩ := h
    have he' := conj_symm e he
    let toF : (G ⧸ Subgroup.zpowers a) → (G ⧸ Subgroup.zpowers b) :=
      Quotient.lift (fun x : G => QuotientGroup.mk (s := Subgroup.zpowers b) (e x⁻¹)⁻¹) (by
        intro x y hrel
        have hmem : x⁻¹ * y ∈ Subgroup.zpowers a := QuotientGroup.leftRel_apply.mp hrel
        obtain ⟨k, hk⟩ := hmem
        dsimp only at hk
        have hyx : y⁻¹ = a ^ (-k) * x⁻¹ := by
          rw [zpow_neg, hk]
          group
        have hey := conj_zpow e he (-k) x⁻¹
        rw [← hyx] at hey
        apply QuotientGroup.eq.mpr
        refine ⟨k, ?_⟩
        dsimp only
        rw [hey]
        group)
    let invF : (G ⧸ Subgroup.zpowers b) → (G ⧸ Subgroup.zpowers a) :=
      Quotient.lift (fun x : G => QuotientGroup.mk (s := Subgroup.zpowers a) (e.symm x⁻¹)⁻¹) (by
        intro x y hrel
        have hmem : x⁻¹ * y ∈ Subgroup.zpowers b := QuotientGroup.leftRel_apply.mp hrel
        obtain ⟨k, hk⟩ := hmem
        dsimp only at hk
        have hyx : y⁻¹ = b ^ (-k) * x⁻¹ := by
          rw [zpow_neg, hk]
          group
        have hey := conj_zpow e.symm he' (-k) x⁻¹
        rw [← hyx] at hey
        apply QuotientGroup.eq.mpr
        refine ⟨k, ?_⟩
        dsimp only
        rw [hey]
        group)
    refine ⟨{ toFun := toF, invFun := invF, left_inv := ?_, right_inv := ?_ }⟩
    · intro c
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
      show QuotientGroup.mk (s := Subgroup.zpowers a) (e.symm ((e x⁻¹)⁻¹)⁻¹)⁻¹ =
        QuotientGroup.mk (s := Subgroup.zpowers a) x
      simp
    · intro c
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
      show QuotientGroup.mk (s := Subgroup.zpowers b) (e ((e.symm x⁻¹)⁻¹)⁻¹)⁻¹ =
        QuotientGroup.mk (s := Subgroup.zpowers b) x
      simp
  · rintro ⟨hord, ⟨e⟩⟩
    let rA : (G ⧸ Subgroup.zpowers a) → G := fun c => (Quotient.out c)⁻¹
    let rB : (G ⧸ Subgroup.zpowers b) → G := fun c => (Quotient.out c)⁻¹
    have hexA : ∀ x : G, ∃ k : ℤ, x = a ^ k * rA (QuotientGroup.mk (s := Subgroup.zpowers a) x⁻¹) := by
      intro x
      have hq : QuotientGroup.mk (s := Subgroup.zpowers a)
            (Quotient.out (QuotientGroup.mk (s := Subgroup.zpowers a) x⁻¹)) =
          QuotientGroup.mk (s := Subgroup.zpowers a) x⁻¹ := Quotient.out_eq _
      have hmem : (Quotient.out (QuotientGroup.mk (s := Subgroup.zpowers a) x⁻¹))⁻¹ * x⁻¹ ∈
          Subgroup.zpowers a := QuotientGroup.eq.mp hq
      obtain ⟨k, hk⟩ := hmem
      dsimp only at hk
      refine ⟨-k, ?_⟩
      change x = a ^ (-k) * (Quotient.out (QuotientGroup.mk (s := Subgroup.zpowers a) x⁻¹))⁻¹
      rw [zpow_neg, hk]
      group
    have hexB : ∀ y : G, ∃ k : ℤ, y = b ^ k * rB (QuotientGroup.mk (s := Subgroup.zpowers b) y⁻¹) := by
      intro y
      have hq : QuotientGroup.mk (s := Subgroup.zpowers b)
            (Quotient.out (QuotientGroup.mk (s := Subgroup.zpowers b) y⁻¹)) =
          QuotientGroup.mk (s := Subgroup.zpowers b) y⁻¹ := Quotient.out_eq _
      have hmem : (Quotient.out (QuotientGroup.mk (s := Subgroup.zpowers b) y⁻¹))⁻¹ * y⁻¹ ∈
          Subgroup.zpowers b := QuotientGroup.eq.mp hq
      obtain ⟨k, hk⟩ := hmem
      dsimp only at hk
      refine ⟨-k, ?_⟩
      change y = b ^ (-k) * (Quotient.out (QuotientGroup.mk (s := Subgroup.zpowers b) y⁻¹))⁻¹
      rw [zpow_neg, hk]
      group
    choose kA hkA using hexA
    choose kB hkB using hexB
    let f : G → G := fun x => b ^ (kA x) * rB (e (QuotientGroup.mk (s := Subgroup.zpowers a) x⁻¹))
    let g : G → G := fun y => a ^ (kB y) * rA (e.symm (QuotientGroup.mk (s := Subgroup.zpowers b) y⁻¹))
    have hf_spec : ∀ (c : G ⧸ Subgroup.zpowers a) (k : ℤ),
        f (a ^ k * rA c) = b ^ k * rB (e c) := by
      intro c k
      set x := a ^ k * rA c
      have hc : QuotientGroup.mk (s := Subgroup.zpowers a) x⁻¹ = c := by
        have h1 : x⁻¹ = Quotient.out c * a ^ (-k) := by
          simp only [x, rA, mul_inv_rev, inv_inv, zpow_neg]
        rw [h1]
        have h2 : QuotientGroup.mk (s := Subgroup.zpowers a) (Quotient.out c * a ^ (-k)) =
            QuotientGroup.mk (s := Subgroup.zpowers a) (Quotient.out c) := by
          apply QuotientGroup.eq.mpr
          refine ⟨k, ?_⟩
          dsimp only
          group
        exact h2.trans (Quotient.out_eq c)
      have hkx := hkA x
      rw [hc] at hkx
      have hdiff : a ^ (kA x - k) = 1 := by
        rw [zpow_sub]
        have heq : a ^ (kA x) * rA c = a ^ k * rA c := hkx.symm
        have hpow : a ^ (kA x) = a ^ k := mul_right_cancel heq
        rw [hpow, mul_inv_cancel]
      have hdiffb : b ^ (kA x - k) = 1 := (zpow_eq_one_iff_of_orderOf_eq hord _).mp hdiff
      have hbpow : b ^ (kA x) = b ^ k := by
        rw [zpow_sub] at hdiffb
        exact eq_of_mul_inv_eq_one hdiffb
      dsimp only [f]
      rw [hc, hbpow]
    have hg_spec : ∀ (d : G ⧸ Subgroup.zpowers b) (k : ℤ),
        g (b ^ k * rB d) = a ^ k * rA (e.symm d) := by
      intro d k
      set y := b ^ k * rB d
      have hd : QuotientGroup.mk (s := Subgroup.zpowers b) y⁻¹ = d := by
        have h1 : y⁻¹ = Quotient.out d * b ^ (-k) := by
          simp only [y, rB, mul_inv_rev, inv_inv, zpow_neg]
        rw [h1]
        have h2 : QuotientGroup.mk (s := Subgroup.zpowers b) (Quotient.out d * b ^ (-k)) =
            QuotientGroup.mk (s := Subgroup.zpowers b) (Quotient.out d) := by
          apply QuotientGroup.eq.mpr
          refine ⟨k, ?_⟩
          dsimp only
          group
        exact h2.trans (Quotient.out_eq d)
      have hky := hkB y
      rw [hd] at hky
      have hdiff : b ^ (kB y - k) = 1 := by
        rw [zpow_sub]
        have heq : b ^ (kB y) * rB d = b ^ k * rB d := hky.symm
        have hpow : b ^ (kB y) = b ^ k := mul_right_cancel heq
        rw [hpow, mul_inv_cancel]
      have hdiffa : a ^ (kB y - k) = 1 := (zpow_eq_one_iff_of_orderOf_eq hord _).mpr hdiff
      have hapow : a ^ (kB y) = a ^ k := by
        rw [zpow_sub] at hdiffa
        exact eq_of_mul_inv_eq_one hdiffa
      dsimp only [g]
      rw [hd, hapow]
    let hEq : G ≃ G :=
      { toFun := f
        invFun := g
        left_inv := fun x => by
          conv_lhs => rw [hkA x]
          rw [hf_spec, hg_spec, Equiv.symm_apply_apply, ← hkA x]
        right_inv := fun y => by
          conv_lhs => rw [hkB y]
          rw [hg_spec, hf_spec, Equiv.apply_symm_apply, ← hkB y] }
    refine ⟨{ toEquiv := hEq
              continuous_toFun := continuous_of_discreteTopology
              continuous_invFun := continuous_of_discreteTopology }, fun x => ?_⟩
    change f (a * x) = b * f x
    conv_lhs => rw [hkA x]
    have hmul : a * (a ^ kA x * rA (QuotientGroup.mk (s := Subgroup.zpowers a) x⁻¹)) =
        a ^ (1 + kA x) * rA (QuotientGroup.mk (s := Subgroup.zpowers a) x⁻¹) := by
      rw [zpow_add, zpow_one, mul_assoc]
    rw [hmul, hf_spec, zpow_add, zpow_one, mul_assoc]

private lemma finite_discrete_char_and_card (G : Type) [Group G] [Fintype G] [DecidableEq G]
    [TopologicalSpace G] [DiscreteTopology G] (a : G) :
    (∀ b : G, topConj G a b ↔ orderOf b = orderOf a) ∧
    Nat.card {b : G // topConj G a b} =
      (Finset.univ.filter (fun b : G => orderOf b = orderOf a)).card := by
  have hiff : ∀ b : G, topConj G a b ↔ orderOf b = orderOf a := by
    intro b
    rw [discrete_topConj_iff]
    constructor
    · rintro ⟨hord, _⟩; exact hord.symm
    · intro hord
      refine ⟨hord.symm, ?_⟩
      have hcard_a : Nat.card (Subgroup.zpowers a) = orderOf a := Nat.card_zpowers a
      have hcard_b : Nat.card (Subgroup.zpowers b) = orderOf b := Nat.card_zpowers b
      have hpos : 0 < orderOf a := orderOf_pos a
      have hlag_a := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers a)
      have hlag_b := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers b)
      rw [hcard_a] at hlag_a
      rw [hcard_b, hord] at hlag_b
      have hq_eq : Nat.card (G ⧸ Subgroup.zpowers a) = Nat.card (G ⧸ Subgroup.zpowers b) :=
        Nat.eq_of_mul_eq_mul_right hpos (hlag_a.symm.trans hlag_b)
      classical
      have : Fintype (G ⧸ Subgroup.zpowers a) := Fintype.ofFinite _
      have : Fintype (G ⧸ Subgroup.zpowers b) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hq_eq
      exact ⟨Fintype.equivOfCardEq hq_eq⟩
  refine ⟨hiff, ?_⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma parent_main_proof :
    ¬ ∀ (G : Type) [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
      (a : G), ∃ C : Subgroup G,
        Nonempty ({b : G // ∃ h : G ≃ₜ G, ∀ x : G, h (a * x) = b * h x} ≃ ↥C) := by
  intro H
  let : TopologicalSpace (Multiplicative (ZMod 3)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 3)) := ⟨rfl⟩
  obtain ⟨C, ⟨e⟩⟩ := H (Multiplicative (ZMod 3)) (Multiplicative.ofAdd (1 : ZMod 3))
  have hcard := (finite_discrete_char_and_card (Multiplicative (ZMod 3))
    (Multiplicative.ofAdd (1 : ZMod 3))).2
  have hord1 : orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm0 hm3 => ?_⟩
    interval_cases m <;> decide
  have hfilt : (Finset.univ.filter (fun b : Multiplicative (ZMod 3) =>
      orderOf b = orderOf (Multiplicative.ofAdd (1 : ZMod 3)))).card = 2 := by
    rw [hord1]
    have hmem : ∀ b : Multiplicative (ZMod 3), orderOf b = 3 ↔ b ≠ 1 := by
      intro b
      constructor
      · intro hb h1; subst h1; simp at hb
      · intro hb
        have hb12 : b = Multiplicative.ofAdd (1 : ZMod 3) ∨
            b = Multiplicative.ofAdd (2 : ZMod 3) := by
          revert hb; revert b; decide
        rcases hb12 with rfl | rfl
        · exact hord1
        · rw [orderOf_eq_iff (by norm_num)]
          refine ⟨by decide, fun m hm0 hm3 => ?_⟩
          interval_cases m <;> decide
    have hfeq : Finset.univ.filter (fun b : Multiplicative (ZMod 3) => orderOf b = 3) =
        Finset.univ.filter (fun b : Multiplicative (ZMod 3) => b ≠ 1) := by
      ext b; simp [hmem]
    rw [hfeq]
    decide
  rw [hfilt] at hcard
  have hC : Nat.card C = 2 := by
    rw [← Nat.card_congr e]
    exact hcard
  have hdvd := Subgroup.card_subgroup_dvd_card C
  rw [hC, Nat.card_eq_fintype_card] at hdvd
  have h3 : Fintype.card (Multiplicative (ZMod 3)) = 3 := by decide
  rw [h3] at hdvd
  omega

/-! ### Part 2: Analyticity and universal measurability in compact metrizable groups -/

private lemma polishSpace_continuousMap_compact {G : Type} [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] :
    PolishSpace C(G, G) := by
  let : MetricSpace G := TopologicalSpace.metrizableSpaceMetric G
  have : CompleteSpace G := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  have : TopologicalSpace.SeparableSpace C(G, G) := ContinuousMap.instSeparableSpace
  have : CompleteSpace C(G, G) := by
    let e := ContinuousMap.equivBoundedOfCompact G G
    have hiso : Isometry e := Isometry.of_dist_eq fun f g =>
      (BoundedContinuousFunction.dist_toContinuousMap (e f) (e g)).symm
    have hcont : Continuous e.symm :=
      (Isometry.of_dist_eq fun f g => BoundedContinuousFunction.dist_toContinuousMap f g).continuous
    refine ⟨fun {F} hF => ?_⟩
    obtain ⟨y, hy⟩ := CompleteSpace.complete (hF.map hiso.uniformContinuous)
    refine ⟨e.symm y, ?_⟩
    have h1 : Tendsto e.symm (Filter.map e F) (𝓝 (e.symm y)) := (hcont.tendsto y).comp hy
    rw [tendsto_map'_iff] at h1
    have h2 : Tendsto (fun x : C(G, G) => x) F (𝓝 (e.symm y)) := by
      simpa [Function.comp_def, Equiv.symm_apply_apply] using h1
    exact Filter.tendsto_id'.mp h2
  exact inferInstance

private lemma analyticSet_conjClass {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    (a : G) :
    AnalyticSet (conjClass G a) := by
  let : MetricSpace G := TopologicalSpace.metrizableSpaceMetric G
  have : CompleteSpace G := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  have : PolishSpace G := inferInstance
  have : PolishSpace C(G, G) := polishSpace_continuousMap_compact
  let E : Set (G × C(G, G) × C(G, G)) :=
    {p | (∀ x : G, p.2.2 (p.2.1 x) = x) ∧
         (∀ x : G, p.2.1 (p.2.2 x) = x) ∧
         (∀ x : G, p.2.1 (a * x) = p.1 * p.2.1 x)}
  have hE_closed : IsClosed E := by
    have h1 : IsClosed {p : G × C(G, G) × C(G, G) | ∀ x : G, p.2.2 (p.2.1 x) = x} := by
      have : {p : G × C(G, G) × C(G, G) | ∀ x : G, p.2.2 (p.2.1 x) = x} =
          ⋂ x : G, {p : G × C(G, G) × C(G, G) | p.2.2 (p.2.1 x) = x} := by
        ext p; simp
      rw [this]
      refine isClosed_iInter fun x => isClosed_eq ?_ continuous_const
      have hfx : Continuous (fun p : G × C(G, G) × C(G, G) => p.2.1 x) :=
        (continuous_eval_const x).comp (continuous_fst.comp continuous_snd)
      have hpair : Continuous (fun p : G × C(G, G) × C(G, G) => (p.2.2, p.2.1 x)) :=
        (continuous_snd.comp continuous_snd).prodMk hfx
      exact continuous_eval.comp hpair
    have h2 : IsClosed {p : G × C(G, G) × C(G, G) | ∀ x : G, p.2.1 (p.2.2 x) = x} := by
      have : {p : G × C(G, G) × C(G, G) | ∀ x : G, p.2.1 (p.2.2 x) = x} =
          ⋂ x : G, {p : G × C(G, G) × C(G, G) | p.2.1 (p.2.2 x) = x} := by
        ext p; simp
      rw [this]
      refine isClosed_iInter fun x => isClosed_eq ?_ continuous_const
      have hgx : Continuous (fun p : G × C(G, G) × C(G, G) => p.2.2 x) :=
        (continuous_eval_const x).comp (continuous_snd.comp continuous_snd)
      have hpair : Continuous (fun p : G × C(G, G) × C(G, G) => (p.2.1, p.2.2 x)) :=
        (continuous_fst.comp continuous_snd).prodMk hgx
      exact continuous_eval.comp hpair
    have h3 : IsClosed {p : G × C(G, G) × C(G, G) | ∀ x : G, p.2.1 (a * x) = p.1 * p.2.1 x} := by
      have : {p : G × C(G, G) × C(G, G) | ∀ x : G, p.2.1 (a * x) = p.1 * p.2.1 x} =
          ⋂ x : G, {p : G × C(G, G) × C(G, G) | p.2.1 (a * x) = p.1 * p.2.1 x} := by
        ext p; simp
      rw [this]
      refine isClosed_iInter fun x => isClosed_eq ?_ ?_
      · exact (continuous_eval_const (a * x)).comp (continuous_fst.comp continuous_snd)
      · exact continuous_fst.mul
          ((continuous_eval_const x).comp (continuous_fst.comp continuous_snd))
    exact h1.inter (h2.inter h3)
  have himg : Prod.fst '' E = conjClass G a := by
    ext b
    constructor
    · rintro ⟨⟨b', f, g⟩, ⟨hgf, hfg, hconj⟩, rfl⟩
      exact ⟨{ toFun := f, invFun := g, left_inv := hgf, right_inv := hfg,
               continuous_toFun := f.continuous, continuous_invFun := g.continuous }, hconj⟩
    · rintro ⟨h, hh⟩
      exact ⟨⟨b, ⟨h, h.continuous⟩, ⟨h.symm, h.symm.continuous⟩⟩,
        ⟨fun x => h.symm_apply_apply x, fun x => h.apply_symm_apply x, hh⟩, rfl⟩
  rw [← himg, image_eq_range]
  have : PolishSpace E := hE_closed.polishSpace
  exact analyticSet_range_of_polishSpace (continuous_fst.comp continuous_subtype_val)

private lemma outer_measure_iUnion_monotone {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A : ℕ → Set α} (hmono : Monotone A) :
    μ (⋃ n, A n) = ⨆ n, μ (A n) := by
  let B : ℕ → Set α := fun n => ⋂ k ≥ n, toMeasurable μ (A k)
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => measurableSet_toMeasurable μ (A k)
  have hB_mono : Monotone B := by
    intro m n hmn x hx
    simp only [B, mem_iInter] at hx ⊢
    intro k hkn
    exact hx k (le_trans hmn hkn)
  have hAB : ∀ n, A n ⊆ B n := by
    intro n x hx
    simp only [B, mem_iInter]
    intro k hnk
    exact subset_toMeasurable μ (A k) (hmono hnk hx)
  have hμB : ∀ n, μ (B n) = μ (A n) := by
    intro n
    apply le_antisymm
    · calc μ (B n) ≤ μ (toMeasurable μ (A n)) := measure_mono (fun x hx => by
              simp only [B, mem_iInter] at hx; exact hx n le_rfl)
        _ = μ (A n) := measure_toMeasurable (A n)
    · exact measure_mono (hAB n)
  apply le_antisymm
  · calc μ (⋃ n, A n) ≤ μ (⋃ n, B n) := measure_mono (iUnion_mono hAB)
      _ = ⨆ n, μ (B n) := hB_mono.measure_iUnion
      _ = ⨆ n, μ (A n) := by simp_rw [hμB]
  · exact iSup_le fun n => measure_mono (subset_iUnion A n)

private lemma analyticSet_exists_compact_ge {α : Type*} [MetricSpace α] [MeasurableSpace α]
    [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : (ℕ → ℕ) → α} (hf : Continuous f) {r : ENNReal} (hr : r < μ (range f)) :
    ∃ K : Set α, IsCompact K ∧ K ⊆ range f ∧ r ≤ μ K := by
  let State (m : ℕ) :=
    { p : Fin m → ℕ // r < μ (f '' {x : ℕ → ℕ | ∀ i : Fin m, x i.1 ≤ p i}) }
  have step : ∀ (m : ℕ) (st : State m),
      ∃ t : ℕ, r < μ (f '' {x : ℕ → ℕ | ∀ i : Fin (m + 1), x i.1 ≤ Fin.snoc (α := fun _ => ℕ) st.1 t i}) := by
    intro m st
    let C : ℕ → Set α := fun t =>
      f '' {x : ℕ → ℕ | (∀ i : Fin m, x i.1 ≤ st.1 i) ∧ x m ≤ t}
    have hC_mono : Monotone C := by
      intro t1 t2 ht y hy
      rcases hy with ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨x, ⟨hx1, le_trans hx2 ht⟩, rfl⟩
    have hC_union : (⋃ t : ℕ, C t) = f '' {x : ℕ → ℕ | ∀ i : Fin m, x i.1 ≤ st.1 i} := by
      ext y
      simp only [mem_iUnion, mem_image, C]
      constructor
      · rintro ⟨t, x, ⟨hx1, _⟩, rfl⟩
        exact ⟨x, hx1, rfl⟩
      · rintro ⟨x, hx1, rfl⟩
        exact ⟨x m, x, ⟨hx1, le_rfl⟩, rfl⟩
    have hsup : r < ⨆ t : ℕ, μ (C t) := by
      rw [← outer_measure_iUnion_monotone μ hC_mono, hC_union]
      exact st.2
    obtain ⟨t, ht⟩ := lt_iSup_iff.mp hsup
    refine ⟨t, ?_⟩
    have hset : {x : ℕ → ℕ | ∀ i : Fin (m + 1), x i.1 ≤ Fin.snoc (α := fun _ => ℕ) st.1 t i} =
        {x : ℕ → ℕ | (∀ i : Fin m, x i.1 ≤ st.1 i) ∧ x m ≤ t} := by
      ext x
      simp only [mem_ofPred_eq]
      constructor
      · intro hx
        refine ⟨fun i => ?_, ?_⟩
        · have hi := hx i.castSucc
          simpa [Fin.snoc_castSucc] using hi
        · have hm := hx (Fin.last m)
          simpa [Fin.snoc_last] using hm
      · rintro ⟨hx1, hx2⟩ i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [Fin.snoc_last] using hx2
        · simpa [Fin.snoc_castSucc] using hx1 j
    rwa [hset]
  let seq : ∀ m : ℕ, State m :=
    Nat.rec
      ⟨Fin.elim0, by
        have : {x : ℕ → ℕ | ∀ i : Fin 0, x i.1 ≤ Fin.elim0 i} = Set.univ := by
          ext x; simp
        rwa [this, image_univ]⟩
      (fun m st => ⟨Fin.snoc st.1 (Classical.choose (step m st)),
        Classical.choose_spec (step m st)⟩)
  let k : ℕ → ℕ := fun m => (seq (m + 1)).1 (Fin.last m)
  have hseq_eq : ∀ (m : ℕ) (i : Fin m), (seq m).1 i = k i.1 := by
    intro m
    induction m with
    | zero => intro i; exact i.elim0
    | succ m ih =>
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rfl
        · change (Fin.snoc (α := fun _ => ℕ) (seq m).1 (Classical.choose (step m (seq m))) j.castSucc) = k j.1
          rw [Fin.snoc_castSucc, ih j]
  have hbound : ∀ m : ℕ, r < μ (f '' {x : ℕ → ℕ | ∀ i < m, x i ≤ k i}) := by
    intro m
    have hset : {x : ℕ → ℕ | ∀ i : Fin m, x i.1 ≤ (seq m).1 i} =
        {x : ℕ → ℕ | ∀ i < m, x i ≤ k i} := by
      ext x
      simp only [mem_ofPred_eq]
      constructor
      · intro hx i hi
        have := hx ⟨i, hi⟩
        rwa [hseq_eq m ⟨i, hi⟩] at this
      · intro hx i
        rw [hseq_eq m i]
        exact hx i.1 i.2
    rw [← hset]
    exact (seq m).2
  let Q : Set (ℕ → ℕ) := Set.pi Set.univ (fun i => Set.Iic (k i))
  have hQ_compact : IsCompact Q := isCompact_univ_pi fun i => (Set.finite_le_nat (k i)).isCompact
  let K : Set α := f '' Q
  have hK_compact : IsCompact K := hQ_compact.image hf
  refine ⟨K, hK_compact, image_subset_range f Q, ?_⟩
  have hopen : ∀ U : Set α, IsOpen U → K ⊆ U → r ≤ μ U := by
    intro U hU hKU
    have hex_m : ∃ m : ℕ, f '' {x : ℕ → ℕ | ∀ i < m, x i ≤ k i} ⊆ U := by
      by_contra hno
      push Not at hno
      have hex_x : ∀ m : ℕ, ∃ x : ℕ → ℕ, (∀ i < m, x i ≤ k i) ∧ f x ∉ U := by
        intro m
        obtain ⟨y, ⟨x, hx, rfl⟩, hyU⟩ := Set.not_subset.mp (hno m)
        exact ⟨x, hx, hyU⟩
      choose x hx_le hx_not using hex_x
      let y : ℕ → (ℕ → ℕ) := fun m i => if i < m then x m i else 0
      have hy_mem : ∀ m : ℕ, y m ∈ Q := by
        intro m i _
        dsimp only [y, Set.mem_Iic]
        split_ifs with hlt
        · exact hx_le m i hlt
        · exact Nat.zero_le _
      obtain ⟨z, hzQ, φ, hφ_mono, hφ_tend⟩ := hQ_compact.tendsto_subseq hy_mem
      have hx_tend : Tendsto (fun n => x (φ n)) atTop (𝓝 z) := by
        rw [tendsto_pi_nhds]
        intro i
        have hi_tend : Tendsto (fun n => y (φ n) i) atTop (𝓝 (z i)) :=
          (tendsto_pi_nhds.mp hφ_tend) i
        refine hi_tend.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop i] with n hn
        have hlt : i < φ n := lt_of_lt_of_le hn (hφ_mono.id_le n)
        simp [y, hlt]
      have hfx_tend : Tendsto (fun n => f (x (φ n))) atTop (𝓝 (f z)) :=
        (hf.tendsto z).comp hx_tend
      have hfzU : f z ∈ U := hKU ⟨z, hzQ, rfl⟩
      have hev : ∀ᶠ n in atTop, f (x (φ n)) ∈ U := hfx_tend.eventually (hU.mem_nhds hfzU)
      obtain ⟨n, hn⟩ := hev.exists
      exact hx_not (φ n) hn
    obtain ⟨m, hm⟩ := hex_m
    exact le_trans (le_of_lt (hbound m)) (measure_mono hm)
  rw [Set.measure_eq_iInf_isOpen K μ]
  exact le_iInf fun U => le_iInf fun hKU => le_iInf fun hU => hopen U hU hKU

private lemma analyticSet_nullMeasurableSet {α : Type*} [MetricSpace α] [MeasurableSpace α]
    [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ] {s : Set α} (hs : AnalyticSet s) :
    NullMeasurableSet s μ := by
  by_cases h0 : μ s = 0
  · exact NullMeasurableSet.of_null h0
  · rw [AnalyticSet] at hs
    rcases hs with rfl | ⟨f, hf, rfl⟩
    · exact MeasurableSet.empty.nullMeasurableSet
    · have hfin : μ (range f) ≠ ⊤ := measure_ne_top μ _
      have hex_seq : ∀ n : ℕ, ∃ K : Set α, IsCompact K ∧ K ⊆ range f ∧
          μ (range f) - ((n : ENNReal) + 1)⁻¹ ≤ μ K := by
        intro n
        by_cases hle : μ (range f) ≤ ((n : ENNReal) + 1)⁻¹
        · refine ⟨∅, isCompact_empty, empty_subset _, ?_⟩
          rw [tsub_eq_zero_of_le hle]
          exact zero_le
        · have hlt : μ (range f) - ((n : ENNReal) + 1)⁻¹ < μ (range f) := by
            refine ENNReal.sub_lt_self hfin h0 ?_
            exact ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
          exact analyticSet_exists_compact_ge μ hf hlt
      choose K hK_comp hK_sub hK_ge using hex_seq
      let B : Set α := ⋃ n : ℕ, K n
      have hB_meas : MeasurableSet B :=
        MeasurableSet.iUnion fun n => (hK_comp n).isClosed.measurableSet
      have hB_sub : B ⊆ range f := iUnion_subset hK_sub
      have hB_eq : μ B = μ (range f) := by
        apply le_antisymm (measure_mono hB_sub)
        have hle_all : ∀ n : ℕ, μ (range f) ≤ μ B + ((n : ENNReal) + 1)⁻¹ := by
          intro n
          have h1 : μ (range f) - ((n : ENNReal) + 1)⁻¹ ≤ μ B :=
            le_trans (hK_ge n) (measure_mono (subset_iUnion K n))
          exact tsub_le_iff_right.mp h1
        have htend : Tendsto (fun n : ℕ => μ B + ((n : ENNReal) + 1)⁻¹) atTop (𝓝 (μ B + 0)) := by
          refine tendsto_const_nhds.add ?_
          rw [← ENNReal.inv_top, tendsto_inv_iff]
          simpa using ENNReal.tendsto_nat_nhds_top.add (tendsto_const_nhds (x := (1 : ENNReal)))
        rw [add_zero] at htend
        exact ge_of_tendsto htend (Eventually.of_forall hle_all)
      have hdiff_zero : μ (range f \ B) = 0 := by
        have hsub : range f \ B ⊆ toMeasurable μ (range f) \ B :=
          Set.sdiff_subset_sdiff_left (subset_toMeasurable μ (range f))
        have hT : μ (toMeasurable μ (range f) \ B) = 0 := by
          rw [measure_sdiff (hB_sub.trans (subset_toMeasurable μ (range f))) hB_meas.nullMeasurableSet
            (measure_ne_top μ B), measure_toMeasurable, hB_eq, tsub_self]
        exact measure_mono_null hsub hT
      have hae : range f =ᵐ[μ] B := by
        rw [ae_eq_set]
        refine ⟨hdiff_zero, ?_⟩
        rw [Set.sdiff_eq_empty.mpr hB_sub, measure_empty]
      exact ⟨B, hB_meas, hae⟩

private lemma compact_metrizable_measurability (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] (a : G) :
    AnalyticSet (conjClass G a) ∧ NullMeasurableSet (conjClass G a) μ := by
  have han : AnalyticSet (conjClass G a) := analyticSet_conjClass a
  refine ⟨han, ?_⟩
  let : MetricSpace G := TopologicalSpace.metrizableSpaceMetric G
  exact analyticSet_nullMeasurableSet μ han

/-! ### Part 3: Haar measure helpers and finite group examples -/

private lemma haar_measure_of_coset_partition {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 1 ≤ m) {S : Set G} (hS : MeasurableSet S)
    (g : Fin m → G)
    (hdisj : Pairwise fun i j => Disjoint ((g i * ·) '' S) ((g j * ·) '' S))
    (hcover : (⋃ i : Fin m, (g i * ·) '' S) = Set.univ) :
    μ S = (m : ENNReal)⁻¹ := by
  have hmeas_tr : ∀ i : Fin m, MeasurableSet ((g i * ·) '' S) := by
    intro i
    have hpre : (g i * ·) '' S = ((g i)⁻¹ * ·) ⁻¹' S := by
      ext x
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨s, hs, rfl⟩; simpa using hs
      · intro hx; exact ⟨(g i)⁻¹ * x, hx, by simp⟩
    rw [hpre]
    exact hS.preimage (continuous_const_mul _).measurable
  have hinv : ∀ i : Fin m, μ ((g i * ·) '' S) = μ S := by
    intro i
    have hpre : (g i * ·) '' S = ((g i)⁻¹ * ·) ⁻¹' S := by
      ext x
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨s, hs, rfl⟩; simpa using hs
      · intro hx; exact ⟨(g i)⁻¹ * x, hx, by simp⟩
    rw [hpre, MeasureTheory.measure_preimage_mul]
  have hsum : (m : ENNReal) * μ S = 1 := by
    calc (m : ENNReal) * μ S = ∑ _i : Fin m, μ S := by simp
      _ = ∑ i : Fin m, μ ((g i * ·) '' S) := by simp_rw [hinv]
      _ = ∑' i : Fin m, μ ((g i * ·) '' S) := (tsum_fintype _).symm
      _ = μ (⋃ i : Fin m, (g i * ·) '' S) :=
          (measure_iUnion (fun i j hij => hdisj hij) hmeas_tr).symm
      _ = μ Set.univ := by rw [hcover]
      _ = 1 := measure_univ
  have hm0 : (m : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmtop : (m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top m
  calc μ S = (m : ENNReal)⁻¹ * ((m : ENNReal) * μ S) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hm0 hmtop, one_mul]
    _ = (m : ENNReal)⁻¹ := by rw [hsum, mul_one]

private lemma finite_haar_inv_n (n : ℕ) (hn : 1 ≤ n) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : TopologicalSpace G)
      (_ : IsTopologicalGroup G) (_ : DiscreteTopology G)
      (_ : MeasurableSpace G) (_ : BorelSpace G)
      (μ : Measure G) (_ : Measure.IsHaarMeasure μ)
      (_ : IsProbabilityMeasure μ) (a : G),
      μ (conjClass G a) = (n : ENNReal)⁻¹ := by
  have : NeZero n := ⟨by omega⟩
  let : TopologicalSpace (Multiplicative (ZMod n)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod n)) := ⟨rfl⟩
  have : IsTopologicalGroup (Multiplicative (ZMod n)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let : MeasurableSpace (Multiplicative (ZMod n)) := borel (Multiplicative (ZMod n))
  have : BorelSpace (Multiplicative (ZMod n)) := ⟨rfl⟩
  let K0 : TopologicalSpace.PositiveCompacts (Multiplicative (ZMod n)) :=
    { carrier := Set.univ
      isCompact' := isCompact_univ
      interior_nonempty' := by simp }
  let μ : Measure (Multiplicative (ZMod n)) := Measure.haarMeasure K0
  have : Measure.IsHaarMeasure μ := Measure.isHaarMeasure_haarMeasure K0
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  refine ⟨Multiplicative (ZMod n), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, μ, inferInstance, inferInstance, 1, ?_⟩
  have hclass : conjClass (Multiplicative (ZMod n)) 1 = {1} := by
    ext b
    simp only [conjClass, mem_ofPred_eq, mem_singleton_iff]
    rw [(finite_discrete_char_and_card (Multiplicative (ZMod n)) 1).1 b, orderOf_one,
      orderOf_eq_one_iff]
  rw [hclass]
  let g : Fin n → Multiplicative (ZMod n) := fun i => Multiplicative.ofAdd (i.1 : ZMod n)
  refine haar_measure_of_coset_partition μ hn (MeasurableSet.singleton 1) g ?_ ?_
  · intro i j hij
    simp only [image_singleton, mul_one, disjoint_singleton]
    intro heq
    apply hij
    apply Fin.ext
    have h1 : (i.1 : ZMod n) = (j.1 : ZMod n) := Multiplicative.ofAdd.injective heq
    have h2 := (ZMod.natCast_eq_natCast_iff' i.1 j.1 n).mp h1
    rwa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h2
  · ext x
    simp only [mem_iUnion, image_singleton, mul_one, mem_singleton_iff, mem_univ, iff_true]
    refine ⟨⟨(Multiplicative.toAdd x).val, ZMod.val_lt _⟩, ?_⟩
    simp [g]

private lemma finite_haar_one_sub_inv_p (p : ℕ) (hp : Nat.Prime p) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : TopologicalSpace G)
      (_ : IsTopologicalGroup G) (_ : DiscreteTopology G)
      (_ : MeasurableSpace G) (_ : BorelSpace G)
      (μ : Measure G) (_ : Measure.IsHaarMeasure μ)
      (_ : IsProbabilityMeasure μ) (a : G),
      μ (conjClass G a) = 1 - (p : ENNReal)⁻¹ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let : TopologicalSpace (Multiplicative (ZMod p)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod p)) := ⟨rfl⟩
  have : IsTopologicalGroup (Multiplicative (ZMod p)) :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let : MeasurableSpace (Multiplicative (ZMod p)) := borel (Multiplicative (ZMod p))
  have : BorelSpace (Multiplicative (ZMod p)) := ⟨rfl⟩
  let K0 : TopologicalSpace.PositiveCompacts (Multiplicative (ZMod p)) :=
    { carrier := Set.univ
      isCompact' := isCompact_univ
      interior_nonempty' := by simp }
  let μ : Measure (Multiplicative (ZMod p)) := Measure.haarMeasure K0
  have : Measure.IsHaarMeasure μ := Measure.isHaarMeasure_haarMeasure K0
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let a : Multiplicative (ZMod p) := Multiplicative.ofAdd (1 : ZMod p)
  refine ⟨Multiplicative (ZMod p), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, μ, inferInstance, inferInstance, a, ?_⟩
  have hord_ne1 : ∀ b : Multiplicative (ZMod p), b ≠ 1 → orderOf b = p := by
    intro b hb
    have hcard : Fintype.card (Multiplicative (ZMod p)) = p := by
      simp [ZMod.card p]
    have hdvd0 : orderOf b ∣ Fintype.card (Multiplicative (ZMod p)) := orderOf_dvd_card
    have hdvd : orderOf b ∣ p := by rwa [hcard] at hdvd0
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hb
    · exact hp'
  have ha_ne1 : a ≠ 1 := by
    intro h
    have h1 : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective h
    have : Fact (Nat.Prime p) := ⟨hp⟩
    exact one_ne_zero h1
  have hclass : conjClass (Multiplicative (ZMod p)) a = Set.univ \ {1} := by
    ext b
    simp only [conjClass, mem_ofPred_eq, Set.mem_sdiff, mem_univ, mem_singleton_iff, true_and]
    rw [(finite_discrete_char_and_card (Multiplicative (ZMod p)) a).1 b,
      hord_ne1 a ha_ne1]
    constructor
    · intro hb h1; subst h1; simp at hb; exact hp.ne_one hb.symm
    · exact hord_ne1 b
  rw [hclass, measure_sdiff (subset_univ _) (MeasurableSet.singleton 1).nullMeasurableSet
    (measure_ne_top μ _), measure_univ]
  congr 1
  let g : Fin p → Multiplicative (ZMod p) := fun i => Multiplicative.ofAdd (i.1 : ZMod p)
  refine haar_measure_of_coset_partition μ hp.one_le (MeasurableSet.singleton 1) g ?_ ?_
  · intro i j hij
    simp only [image_singleton, mul_one, disjoint_singleton]
    intro heq
    apply hij
    apply Fin.ext
    have h1 : (i.1 : ZMod p) = (j.1 : ZMod p) := Multiplicative.ofAdd.injective heq
    have h2 := (ZMod.natCast_eq_natCast_iff' i.1 j.1 p).mp h1
    rwa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h2
  · ext x
    simp only [mem_iUnion, image_singleton, mul_one, mem_singleton_iff, mem_univ, iff_true]
    refine ⟨⟨(Multiplicative.toAdd x).val, ZMod.val_lt _⟩, ?_⟩
    simp [g]

/-! ### Part 4: Infinite compact metrizable examples via p-adic integers -/

private lemma padicInt_norm_eq_zpow {p : ℕ} [Fact (Nat.Prime p)] {x : ℤ_[p]} (hx : x ≠ 0) :
    ‖x‖ = (p : ℝ) ^ (-(x.valuation : ℤ)) := by
  conv_lhs => rw [PadicInt.unitCoeff_spec hx]
  have hu : ‖(PadicInt.unitCoeff hx : ℤ_[p])‖ = 1 :=
    PadicInt.isUnit_iff.mp (PadicInt.unitCoeff hx).isUnit
  rw [norm_mul, hu, one_mul, PadicInt.norm_p_pow]

private lemma padicInt_toZModPow_eq_iff {p : ℕ} [Fact (Nat.Prime p)] (k : ℕ) (x y : ℤ_[p]) :
    PadicInt.toZModPow k x = PadicInt.toZModPow k y ↔ ∃ d : ℤ_[p], x - y = (p : ℤ_[p]) ^ k * d := by
  have h1 : PadicInt.toZModPow k x = PadicInt.toZModPow k y ↔
      x - y ∈ RingHom.ker (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)) := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
  rw [h1, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  rfl

private lemma padicInt_toZModPow_continuous {p : ℕ} [Fact (Nat.Prime p)] (k : ℕ) :
    Continuous (PadicInt.toZModPow k : ℤ_[p] → ZMod (p ^ k)) := by
  rw [continuous_discrete_rng]
  intro c
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rw [Metric.mem_nhds_iff]
  refine ⟨(p : ℝ) ^ (-(k : ℤ)), zpow_pos (Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos) _, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hsub_dvd : (p : ℤ_[p]) ^ k ∣ y - x := by
    by_cases hyx : y - x = 0
    · rw [hyx]; exact dvd_zero _
    · have hv : k ≤ (y - x).valuation := by
        have hnorm : ‖y - x‖ = (p : ℝ) ^ (-((y - x).valuation : ℤ)) :=
          padicInt_norm_eq_zpow hyx
        rw [hnorm] at hy
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
        have hlt : -((y - x).valuation : ℤ) < -(k : ℤ) :=
          (zpow_lt_zpow_iff_right₀ hp1).mp hy
        omega
      rw [PadicInt.unitCoeff_spec hyx]
      refine ⟨(PadicInt.unitCoeff hyx : ℤ_[p]) * (p : ℤ_[p]) ^ ((y - x).valuation - k), ?_⟩
      calc (PadicInt.unitCoeff hyx : ℤ_[p]) * (p : ℤ_[p]) ^ (y - x).valuation
          = (PadicInt.unitCoeff hyx : ℤ_[p]) * ((p : ℤ_[p]) ^ k * (p : ℤ_[p]) ^ ((y - x).valuation - k)) := by
              rw [← pow_add, Nat.add_sub_of_le hv]
        _ = (p : ℤ_[p]) ^ k * ((PadicInt.unitCoeff hyx : ℤ_[p]) * (p : ℤ_[p]) ^ ((y - x).valuation - k)) := by
              ring
  have hEq : PadicInt.toZModPow k y = PadicInt.toZModPow k x :=
    (padicInt_toZModPow_eq_iff k y x).mpr hsub_dvd
  rw [mem_preimage, mem_singleton_iff, hEq]
  exact hx

private lemma padicInt_dense_nat {p : ℕ} [Fact (Nat.Prime p)] (x : ℤ_[p]) :
    x ∈ closure (Set.range (fun n : ℕ => (n : ℤ_[p]))) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have htend : Tendsto (fun m : ℕ => ((p : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  let n : ℕ := (PadicInt.toZModPow m x).val
  refine ⟨(n : ℤ_[p]), ⟨n, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hmod : PadicInt.toZModPow m x = PadicInt.toZModPow m (n : ℤ_[p]) := by
    have : NeZero (p ^ m) := ⟨pow_ne_zero m (Fact.out : Nat.Prime p).ne_zero⟩
    rw [map_natCast]
    simp [n]
  obtain ⟨d, hd⟩ := (padicInt_toZModPow_eq_iff m x (n : ℤ_[p])).mp hmod
  rw [hd, norm_mul, PadicInt.norm_p_pow]
  have hd1 : ‖d‖ ≤ 1 := PadicInt.norm_le_one d
  have hpow : (p : ℝ) ^ (-(m : ℤ)) = ((p : ℝ)⁻¹) ^ m := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  calc (p : ℝ) ^ (-(m : ℤ)) * ‖d‖ ≤ (p : ℝ) ^ (-(m : ℤ)) * 1 :=
        mul_le_mul_of_nonneg_left hd1 (by positivity)
    _ = ((p : ℝ)⁻¹) ^ m := by rw [mul_one, hpow]
    _ < ε := hm

private lemma padicInt_orbit_closure {p : ℕ} [Fact (Nat.Prime p)] (k : ℕ) (u : ℤ_[p]ˣ) (y : ℤ_[p]) :
    closure (Set.range (fun z : ℤ => y + (z : ℤ_[p]) * ((u : ℤ_[p]) * (p : ℤ_[p]) ^ k))) =
      {w : ℤ_[p] | PadicInt.toZModPow k w = PadicInt.toZModPow k y} := by
  have hclosed : IsClosed {w : ℤ_[p] | PadicInt.toZModPow k w = PadicInt.toZModPow k y} :=
    isClosed_eq (padicInt_toZModPow_continuous k) continuous_const
  apply subset_antisymm
  · refine closure_minimal ?_ hclosed
    rintro _ ⟨z, rfl⟩
    simp only [mem_ofPred_eq, map_add, map_mul, map_pow]
    have hpk : PadicInt.toZModPow k ((p : ℤ_[p]) ^ k) = 0 := by
      have : (p : ℤ_[p]) ^ k ∈ Ideal.span {(p : ℤ_[p]) ^ k} := Ideal.subset_span rfl
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker] at this
      exact this
    rw [← map_pow, hpk, mul_zero, mul_zero, add_zero]
  · intro w hw
    obtain ⟨d, hd⟩ := (padicInt_toZModPow_eq_iff k w y).mp hw
    have hw_eq : w = y + (d * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * ((u : ℤ_[p]) * (p : ℤ_[p]) ^ k) := by
      have h1 : w = y + (p : ℤ_[p]) ^ k * d := eq_add_of_sub_eq' hd
      rw [h1]
      have hu : ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (u : ℤ_[p]) = 1 := Units.inv_mul u
      calc y + (p : ℤ_[p]) ^ k * d
          = y + d * (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (u : ℤ_[p])) * (p : ℤ_[p]) ^ k := by
              rw [hu, mul_one, mul_comm d]
        _ = y + (d * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * ((u : ℤ_[p]) * (p : ℤ_[p]) ^ k) := by ring
    have hmem := padicInt_dense_nat (d * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
    have hcont : Continuous (fun t : ℤ_[p] => y + t * ((u : ℤ_[p]) * (p : ℤ_[p]) ^ k)) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have himg := image_closure_subset_closure_image hcont ⟨d * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), hmem, hw_eq.symm⟩
    refine closure_mono ?_ himg
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨(n : ℤ), by simp⟩

private lemma infinite_haar_padicInt (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    ∃ (G : Type) (_ : Group G) (_ : Infinite G) (_ : TopologicalSpace G)
      (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G)
      (_ : SecondCountableTopology G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (μ : Measure G) (_ : Measure.IsHaarMeasure μ)
      (_ : IsProbabilityMeasure μ) (a : G),
      μ (conjClass G a) = ((p - 1 : ℕ) : ENNReal) / ((p : ENNReal) ^ (k + 1)) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let : TopologicalSpace (Multiplicative ℤ_[p]) := inferInstanceAs (TopologicalSpace ℤ_[p])
  have : CompactSpace (Multiplicative ℤ_[p]) := inferInstanceAs (CompactSpace ℤ_[p])
  have : T2Space (Multiplicative ℤ_[p]) := inferInstanceAs (T2Space ℤ_[p])
  have : SecondCountableTopology (Multiplicative ℤ_[p]) :=
    inferInstanceAs (SecondCountableTopology ℤ_[p])
  have htopAdd : IsTopologicalAddGroup ℤ_[p] := inferInstance
  have : IsTopologicalGroup (Multiplicative ℤ_[p]) :=
    { continuous_mul := htopAdd.continuous_add
      continuous_inv := htopAdd.continuous_neg }
  let : MeasurableSpace (Multiplicative ℤ_[p]) := borel (Multiplicative ℤ_[p])
  have : BorelSpace (Multiplicative ℤ_[p]) := ⟨rfl⟩
  have : Infinite (Multiplicative ℤ_[p]) :=
    Infinite.of_injective (fun n : ℕ => Multiplicative.ofAdd (n : ℤ_[p]))
      (fun m n h => Nat.cast_injective (Multiplicative.ofAdd.injective h))
  let K0 : TopologicalSpace.PositiveCompacts (Multiplicative ℤ_[p]) :=
    { carrier := Set.univ
      isCompact' := isCompact_univ
      interior_nonempty' := by simp }
  let μ : Measure (Multiplicative ℤ_[p]) := Measure.haarMeasure K0
  have : Measure.IsHaarMeasure μ := Measure.isHaarMeasure_haarMeasure K0
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let a : Multiplicative ℤ_[p] := Multiplicative.ofAdd ((p : ℤ_[p]) ^ k)
  refine ⟨Multiplicative ℤ_[p], inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, μ,
    inferInstance, inferInstance, a, ?_⟩
  let Pk : ℕ → Set (Multiplicative ℤ_[p]) := fun r =>
    {x | PadicInt.toZModPow r (Multiplicative.toAdd x) = 0}
  have hPk_meas : ∀ r : ℕ, MeasurableSet (Pk r) := by
    intro r
    have hcl : IsClosed (Pk r) :=
      isClosed_eq (f := fun x : Multiplicative ℤ_[p] => PadicInt.toZModPow r (Multiplicative.toAdd x))
        (padicInt_toZModPow_continuous r) continuous_const
    exact hcl.measurableSet
  have hclass : conjClass (Multiplicative ℤ_[p]) a = Pk k \ Pk (k + 1) := by
    ext x
    set bx : ℤ_[p] := Multiplicative.toAdd x
    constructor
    · rintro ⟨h, hh⟩
      have hbx_ne0 : bx ≠ 0 := by
        intro h0
        have ha_ne1 : a ≠ 1 := by
          intro ha1
          have hpk0 : (p : ℤ_[p]) ^ k = 0 := Multiplicative.ofAdd.injective ha1
          exact pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero) hpk0
        have hx1 : x = 1 := by
          simpa [bx] using congrArg Multiplicative.ofAdd h0
        rw [hx1] at hh
        have h1 := hh 1
        simp only [mul_one, one_mul] at h1
        exact ha_ne1 (h.injective h1)
      let m : ℕ := bx.valuation
      let u : ℤ_[p]ˣ := PadicInt.unitCoeff hbx_ne0
      have hbx_eq : bx = (u : ℤ_[p]) * (p : ℤ_[p]) ^ m := PadicInt.unitCoeff_spec hbx_ne0
      let hAdd : ℤ_[p] ≃ₜ ℤ_[p] := h
      let orbA (y : ℤ_[p]) : Set ℤ_[p] :=
        closure (Set.range (fun z : ℤ => y + (z : ℤ_[p]) * ((1 : ℤ_[p]ˣ) * (p : ℤ_[p]) ^ k)))
      let orbB (y : ℤ_[p]) : Set ℤ_[p] :=
        closure (Set.range (fun z : ℤ => y + (z : ℤ_[p]) * ((u : ℤ_[p]) * (p : ℤ_[p]) ^ m)))
      have hmap_orb : ∀ y : ℤ_[p], hAdd '' orbA y = orbB (hAdd y) := by
        intro y
        have hAdd_conj : ∀ z : ℤ, ∀ w : ℤ_[p],
            hAdd (w + (z : ℤ_[p]) * (p : ℤ_[p]) ^ k) =
              hAdd w + (z : ℤ_[p]) * bx := by
          intro z w
          have hz := conj_zpow h hh z (Multiplicative.ofAdd w)
          have hpowA : a ^ z = Multiplicative.ofAdd ((z : ℤ_[p]) * (p : ℤ_[p]) ^ k) := by
            change (Multiplicative.ofAdd ((p : ℤ_[p]) ^ k)) ^ z = _
            rw [← ofAdd_zsmul, zsmul_eq_mul]
          have hpowB : x ^ z = Multiplicative.ofAdd ((z : ℤ_[p]) * bx) := by
            change (Multiplicative.ofAdd bx) ^ z = _
            rw [← ofAdd_zsmul, zsmul_eq_mul]
          rw [hpowA, hpowB] at hz
          change hAdd ((z : ℤ_[p]) * (p : ℤ_[p]) ^ k + w) = (z : ℤ_[p]) * bx + hAdd w at hz
          simpa [add_comm] using hz
        dsimp only [orbA, orbB]
        rw [Homeomorph.image_closure hAdd]
        congr 1
        ext w
        simp only [mem_image, mem_range]
        constructor
        · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
          refine ⟨z, ?_⟩
          rw [← hbx_eq]
          simpa using (hAdd_conj z y).symm
        · rintro ⟨z, rfl⟩
          refine ⟨y + (z : ℤ_[p]) * ((1 : ℤ_[p]ˣ) * (p : ℤ_[p]) ^ k), ⟨z, rfl⟩, ?_⟩
          rw [← hbx_eq]
          simpa using hAdd_conj z y
      have hcardA : Nat.card (Set.range orbA) = p ^ k := by
        have hbi : Function.Bijective (fun c : ZMod (p ^ k) =>
            (⟨{w : ℤ_[p] | PadicInt.toZModPow k w = c}, by
              have hsurj : ∃ y : ℤ_[p], PadicInt.toZModPow k y = c :=
                ⟨(c.val : ℤ_[p]), by
                  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
                  simp⟩
              obtain ⟨y, hy⟩ := hsurj
              exact ⟨y, by dsimp only [orbA]; rw [padicInt_orbit_closure k 1 y, hy]⟩⟩ : Set.range orbA)) := by
          constructor
          · intro c1 c2 hEq
            have hset : {w : ℤ_[p] | PadicInt.toZModPow k w = c1} =
                {w : ℤ_[p] | PadicInt.toZModPow k w = c2} := congrArg Subtype.val hEq
            have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
            have hc1 : (c1.val : ℤ_[p]) ∈ {w : ℤ_[p] | PadicInt.toZModPow k w = c1} := by simp
            rw [hset] at hc1
            simpa using hc1
          · rintro ⟨S, y, rfl⟩
            refine ⟨PadicInt.toZModPow k y, Subtype.ext ?_⟩
            dsimp only [orbA]
            exact (padicInt_orbit_closure k 1 y).symm
        rw [← Nat.card_congr (Equiv.ofBijective _ hbi), Nat.card_eq_fintype_card]
        have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
        exact ZMod.card (p ^ k)
      have hcardB : Nat.card (Set.range orbB) = p ^ m := by
        have hbi : Function.Bijective (fun c : ZMod (p ^ m) =>
            (⟨{w : ℤ_[p] | PadicInt.toZModPow m w = c}, by
              have hsurj : ∃ y : ℤ_[p], PadicInt.toZModPow m y = c :=
                ⟨(c.val : ℤ_[p]), by
                  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
                  simp⟩
              obtain ⟨y, hy⟩ := hsurj
              exact ⟨y, by dsimp only [orbB]; rw [padicInt_orbit_closure m u y, hy]⟩⟩ : Set.range orbB)) := by
          constructor
          · intro c1 c2 hEq
            have hset : {w : ℤ_[p] | PadicInt.toZModPow m w = c1} =
                {w : ℤ_[p] | PadicInt.toZModPow m w = c2} := congrArg Subtype.val hEq
            have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
            have hc1 : (c1.val : ℤ_[p]) ∈ {w : ℤ_[p] | PadicInt.toZModPow m w = c1} := by simp
            rw [hset] at hc1
            simpa using hc1
          · rintro ⟨S, y, rfl⟩
            refine ⟨PadicInt.toZModPow m y, Subtype.ext ?_⟩
            dsimp only [orbB]
            exact (padicInt_orbit_closure m u y).symm
        rw [← Nat.card_congr (Equiv.ofBijective _ hbi), Nat.card_eq_fintype_card]
        have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
        exact ZMod.card (p ^ m)
      have hcard_eq : Nat.card (Set.range orbA) = Nat.card (Set.range orbB) := by
        refine Nat.card_congr
          { toFun := fun S => ⟨hAdd '' S.1, by
              obtain ⟨y, hy⟩ := S.2
              refine ⟨hAdd y, ?_⟩
              rw [← hy]
              exact (hmap_orb y).symm⟩
            invFun := fun T => ⟨hAdd.symm '' T.1, by
              obtain ⟨w, hw⟩ := T.2
              refine ⟨hAdd.symm w, ?_⟩
              have h1 := hmap_orb (hAdd.symm w)
              simp only [Homeomorph.apply_symm_apply] at h1
              rw [← hw, ← h1]
              ext z
              simp only [mem_image, exists_exists_and_eq_and, Homeomorph.symm_apply_apply,
                exists_eq_right]⟩
            left_inv := fun S => Subtype.ext (by
              ext z
              simp only [mem_image, exists_exists_and_eq_and, Homeomorph.symm_apply_apply,
                exists_eq_right])
            right_inv := fun T => Subtype.ext (by
              ext z
              simp only [mem_image, exists_exists_and_eq_and, Homeomorph.apply_symm_apply,
                exists_eq_right]) }
      rw [hcardA, hcardB] at hcard_eq
      have hkm : k = m := Nat.pow_right_injective hp.two_le hcard_eq
      rw [← hkm] at hbx_eq
      refine ⟨?_, ?_⟩
      · change PadicInt.toZModPow k bx = 0
        rw [← map_zero (PadicInt.toZModPow k)]
        rw [padicInt_toZModPow_eq_iff]
        exact ⟨(u : ℤ_[p]), by rw [sub_zero, hbx_eq, mul_comm]⟩
      · intro hkp1
        change PadicInt.toZModPow (k + 1) bx = 0 at hkp1
        rw [← map_zero (PadicInt.toZModPow (k + 1)), padicInt_toZModPow_eq_iff] at hkp1
        obtain ⟨d, hd⟩ := hkp1
        rw [sub_zero, hbx_eq, pow_succ] at hd
        have hpk0 : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
        have hu_dvd : (u : ℤ_[p]) = (p : ℤ_[p]) * d := by
          apply mul_right_cancel₀ hpk0
          calc (u : ℤ_[p]) * (p : ℤ_[p]) ^ k = (p : ℤ_[p]) ^ k * (p : ℤ_[p]) * d := hd
            _ = (p : ℤ_[p]) * d * (p : ℤ_[p]) ^ k := by ring
        have h1 : (1 : ℤ_[p]) = (p : ℤ_[p]) * (d * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by
          calc (1 : ℤ_[p]) = (u : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := (Units.mul_inv u).symm
            _ = (p : ℤ_[p]) * d * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by rw [hu_dvd]
            _ = (p : ℤ_[p]) * (d * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by ring
        have hnorm := congrArg norm h1
        rw [norm_one, norm_mul, PadicInt.norm_p] at hnorm
        have hle : (p : ℝ)⁻¹ * ‖d * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
        linarith
    · rintro ⟨hk, hkp1⟩
      change PadicInt.toZModPow k bx = 0 at hk
      change PadicInt.toZModPow (k + 1) bx ≠ 0 at hkp1
      rw [← map_zero (PadicInt.toZModPow k), padicInt_toZModPow_eq_iff] at hk
      obtain ⟨d, hd⟩ := hk
      rw [sub_zero] at hd
      have hd_unit : IsUnit d := by
        rw [PadicInt.isUnit_iff]
        by_contra hlt1
        have hnorm_lt : ‖d‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one d) hlt1
        have hp_dvd_d : (p : ℤ_[p]) ∣ d := by
          by_cases hd0 : d = 0
          · rw [hd0]; exact dvd_zero _
          · have hv : 1 ≤ d.valuation := by
              have hnorm := padicInt_norm_eq_zpow hd0
              rw [hnorm] at hnorm_lt
              have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
              have : -(d.valuation : ℤ) < 0 :=
                (zpow_lt_zpow_iff_right₀ hp1).mp (by rwa [zpow_zero])
              omega
            rw [PadicInt.unitCoeff_spec hd0]
            refine ⟨(PadicInt.unitCoeff hd0 : ℤ_[p]) * (p : ℤ_[p]) ^ (d.valuation - 1), ?_⟩
            calc (PadicInt.unitCoeff hd0 : ℤ_[p]) * (p : ℤ_[p]) ^ d.valuation
                = (PadicInt.unitCoeff hd0 : ℤ_[p]) * ((p : ℤ_[p]) ^ 1 * (p : ℤ_[p]) ^ (d.valuation - 1)) := by
                    rw [← pow_add, Nat.add_sub_of_le hv]
              _ = (p : ℤ_[p]) * ((PadicInt.unitCoeff hd0 : ℤ_[p]) * (p : ℤ_[p]) ^ (d.valuation - 1)) := by
                    ring
        obtain ⟨e, rfl⟩ := hp_dvd_d
        apply hkp1
        rw [← map_zero (PadicInt.toZModPow (k + 1)), padicInt_toZModPow_eq_iff]
        exact ⟨e, by rw [sub_zero, hd, pow_succ]; ring⟩
      obtain ⟨u, rfl⟩ := hd_unit
      let hAdd : ℤ_[p] ≃ₜ ℤ_[p] :=
        { toFun := fun y => (u : ℤ_[p]) * y
          invFun := fun y => ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * y
          left_inv := fun y => by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
          right_inv := fun y => by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
          continuous_toFun := continuous_const.mul continuous_id
          continuous_invFun := continuous_const.mul continuous_id }
      refine ⟨hAdd, fun y => ?_⟩
      change (u : ℤ_[p]) * ((p : ℤ_[p]) ^ k + Multiplicative.toAdd y) =
        bx + (u : ℤ_[p]) * Multiplicative.toAdd y
      rw [mul_add, hd, mul_comm (u : ℤ_[p])]
  have hμPk : ∀ r : ℕ, μ (Pk r) = ((p ^ r : ℕ) : ENNReal)⁻¹ := by
    intro r
    have hr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
    have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    let g : Fin (p ^ r) → Multiplicative ℤ_[p] := fun i => Multiplicative.ofAdd (i.1 : ℤ_[p])
    refine haar_measure_of_coset_partition μ hr_pos (hPk_meas r) g ?_ ?_
    · intro i j hij
      rw [Set.disjoint_left]
      rintro y ⟨s1, hs1, rfl⟩ ⟨s2, hs2, hEq⟩
      apply hij
      apply Fin.ext
      change PadicInt.toZModPow r (Multiplicative.toAdd s1) = 0 at hs1
      change PadicInt.toZModPow r (Multiplicative.toAdd s2) = 0 at hs2
      have h1 : PadicInt.toZModPow r ((i.1 : ℤ_[p]) + Multiplicative.toAdd s1) =
          PadicInt.toZModPow r ((j.1 : ℤ_[p]) + Multiplicative.toAdd s2) :=
        congrArg (fun z => PadicInt.toZModPow r (Multiplicative.toAdd z)) hEq.symm
      simp only [map_add, map_natCast, hs1, hs2, add_zero] at h1
      have h2 := (ZMod.natCast_eq_natCast_iff' i.1 j.1 (p ^ r)).mp h1
      rwa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h2
    · ext y
      simp only [mem_iUnion, mem_image, mem_univ, iff_true]
      let c := PadicInt.toZModPow r (Multiplicative.toAdd y)
      refine ⟨⟨c.val, ZMod.val_lt c⟩,
        Multiplicative.ofAdd (Multiplicative.toAdd y - (c.val : ℤ_[p])), ?_, ?_⟩
      · change PadicInt.toZModPow r (Multiplicative.toAdd y - (c.val : ℤ_[p])) = 0
        simp [c]
      · change Multiplicative.ofAdd ((c.val : ℤ_[p]) + (Multiplicative.toAdd y - (c.val : ℤ_[p]))) = y
        simp
  have hsub : Pk (k + 1) ⊆ Pk k := by
    intro y hy
    change PadicInt.toZModPow (k + 1) (Multiplicative.toAdd y) = 0 at hy
    change PadicInt.toZModPow k (Multiplicative.toAdd y) = 0
    rw [← PadicInt.cast_toZModPow k (k + 1) (Nat.le_succ k), hy, ZMod.cast_zero]
  rw [hclass, measure_sdiff hsub (hPk_meas (k + 1)).nullMeasurableSet (measure_ne_top μ _),
    hμPk k, hμPk (k + 1)]
  have hp0 : (p : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hptop : (p : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hpk1_0 : (p : ENNReal) ^ (k + 1) ≠ 0 := pow_ne_zero _ hp0
  have hcast_k : ((p ^ k : ℕ) : ENNReal) = (p : ENNReal) ^ k := by push_cast; rfl
  have hcast_k1 : ((p ^ (k + 1) : ℕ) : ENNReal) = (p : ENNReal) ^ (k + 1) := by push_cast; rfl
  rw [hcast_k, hcast_k1]
  have hmul_eq : ((p : ENNReal) ^ k)⁻¹ = (p : ENNReal) / (p : ENNReal) ^ (k + 1) := by
    rw [div_eq_mul_inv, pow_succ', ENNReal.mul_inv (Or.inl hp0) (Or.inl hptop), ← mul_assoc,
      ENNReal.mul_inv_cancel hp0 hptop, one_mul]
  rw [hmul_eq, show ((p : ENNReal) ^ (k + 1))⁻¹ = 1 / (p : ENNReal) ^ (k + 1) by rw [one_div],
    ← ENNReal.sub_div (fun _ _ => hpk1_0)]
  congr 1
  have hp1 : 1 ≤ p := hp.one_le
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hp1
  rw [hq, Nat.add_sub_cancel]
  push_cast
  rw [ENNReal.add_sub_cancel_right ENNReal.one_ne_top]

private noncomputable def padicSplitHomeo {p : ℕ} [Fact (Nat.Prime p)] (r : ℕ) :
    (ZMod (p ^ r) × ℤ_[p]) ≃ₜ ℤ_[p] := by
  have hp : Nat.Prime p := Fact.out
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hbij : Function.Bijective (fun q : ZMod (p ^ r) × ℤ_[p] =>
      (q.1.val : ℤ_[p]) + (p : ℤ_[p]) ^ r * q.2) := by
    constructor
    · rintro ⟨c1, x1⟩ ⟨c2, x2⟩ hEq
      have hmod := congrArg (PadicInt.toZModPow r) hEq
      have hpk : PadicInt.toZModPow r ((p : ℤ_[p]) ^ r) = 0 := by
        have : (p : ℤ_[p]) ^ r ∈ Ideal.span {(p : ℤ_[p]) ^ r} := Ideal.subset_span rfl
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker] at this
        exact this
      simp only [map_add, map_mul, map_natCast, hpk, zero_mul, add_zero, ZMod.natCast_zmod_val] at hmod
      subst hmod
      have hx : (p : ℤ_[p]) ^ r * x1 = (p : ℤ_[p]) ^ r * x2 := add_left_cancel hEq
      have hpr0 : (p : ℤ_[p]) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.ne_zero)
      exact Prod.ext rfl (mul_left_cancel₀ hpr0 hx)
    · intro z
      let c := PadicInt.toZModPow r z
      have hmod : PadicInt.toZModPow r z = PadicInt.toZModPow r (c.val : ℤ_[p]) := by
        simp [c]
      obtain ⟨d, hd⟩ := (padicInt_toZModPow_eq_iff r z (c.val : ℤ_[p])).mp hmod
      refine ⟨(c, d), ?_⟩
      exact (eq_add_of_sub_eq' hd).symm
  have hcont : Continuous (fun q : ZMod (p ^ r) × ℤ_[p] =>
      (q.1.val : ℤ_[p]) + (p : ℤ_[p]) ^ r * q.2) := by
    have h1 : Continuous (fun c : ZMod (p ^ r) => (c.val : ℤ_[p])) := continuous_of_discreteTopology
    exact (h1.comp continuous_fst).add (continuous_const.mul continuous_snd)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij) hcont

private lemma padicSq_conj {p : ℕ} [Fact (Nat.Prime p)] (y : ℤ_[p] × ℤ_[p]) (hy : y ≠ (0, 0)) :
    ∃ h : (ℤ_[p] × ℤ_[p]) ≃ₜ (ℤ_[p] × ℤ_[p]),
      ∀ x : ℤ_[p] × ℤ_[p], h ((1, 0) + x) = y + h x := by
  have hstep1 : ∀ r : ℕ, ∃ h : (ℤ_[p] × ℤ_[p]) ≃ₜ (ℤ_[p] × ℤ_[p]),
      ∀ x : ℤ_[p] × ℤ_[p], h ((1, 0) + x) = ((p : ℤ_[p]) ^ r, 0) + h x := by
    intro r
    let Φ := padicSplitHomeo (p := p) r
    have hΦ_apply : ∀ (c : ZMod (p ^ r)) (t : ℤ_[p]),
        Φ (c, t) = (c.val : ℤ_[p]) + (p : ℤ_[p]) ^ r * t := fun _ _ => rfl
    let swap12 : (ℤ_[p] × (ZMod (p ^ r) × ℤ_[p])) ≃ₜ ((ZMod (p ^ r) × ℤ_[p]) × ℤ_[p]) :=
      { toFun := fun q => ((q.2.1, q.1), q.2.2)
        invFun := fun q => (q.1.2, (q.1.1, q.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          (((continuous_fst.comp continuous_snd).prodMk continuous_fst).prodMk
            (continuous_snd.comp continuous_snd))
        continuous_invFun :=
          ((continuous_snd.comp continuous_fst).prodMk
            ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) }
    let h : (ℤ_[p] × ℤ_[p]) ≃ₜ (ℤ_[p] × ℤ_[p]) :=
      ((Homeomorph.refl ℤ_[p]).prodCongr Φ.symm).trans
        (swap12.trans (Φ.prodCongr (Homeomorph.refl ℤ_[p])))
    refine ⟨h, fun ⟨x1, x2⟩ => ?_⟩
    dsimp [h, swap12]
    ext
    · simp only [hΦ_apply, Homeomorph.refl_apply, id_eq]; ring
    · simp
  have hstep2 : ∃ (r : ℕ) (L : (ℤ_[p] × ℤ_[p]) ≃ₜ (ℤ_[p] × ℤ_[p])),
      (∀ u v : ℤ_[p] × ℤ_[p], L (u + v) = L u + L v) ∧ L ((p : ℤ_[p]) ^ r, 0) = y := by
    have hcase : ∀ (a b : ℤ_[p]), a ≠ 0 → (b = 0 ∨ a.valuation ≤ b.valuation) →
        ∃ (r : ℕ) (L : (ℤ_[p] × ℤ_[p]) ≃ₜ (ℤ_[p] × ℤ_[p])),
          (∀ u v : ℤ_[p] × ℤ_[p], L (u + v) = L u + L v) ∧ L ((p : ℤ_[p]) ^ r, 0) = (a, b) := by
      intro a b ha hle
      let r := a.valuation
      let u := PadicInt.unitCoeff ha
      have ha_eq : a = (u : ℤ_[p]) * (p : ℤ_[p]) ^ r := PadicInt.unitCoeff_spec ha
      have hex_w : ∃ w : ℤ_[p], b = w * (p : ℤ_[p]) ^ r := by
        rcases hle with rfl | hv
        · exact ⟨0, by simp⟩
        · by_cases hb0 : b = 0
          · exact ⟨0, by simp [hb0]⟩
          · rw [PadicInt.unitCoeff_spec hb0]
            refine ⟨(PadicInt.unitCoeff hb0 : ℤ_[p]) * (p : ℤ_[p]) ^ (b.valuation - r), ?_⟩
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hv]
      obtain ⟨w, hw⟩ := hex_w
      let L : (ℤ_[p] × ℤ_[p]) ≃ₜ (ℤ_[p] × ℤ_[p]) :=
        { toFun := fun q => ((u : ℤ_[p]) * q.1, q.2 + w * q.1)
          invFun := fun q => (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * q.1, q.2 - w * (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * q.1))
          left_inv := fun ⟨q1, q2⟩ => by
            ext <;> dsimp
            · rw [← mul_assoc, Units.inv_mul, one_mul]
            · rw [← mul_assoc ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), Units.inv_mul, one_mul,
                add_sub_cancel_right]
          right_inv := fun ⟨q1, q2⟩ => by
            ext <;> dsimp
            · rw [← mul_assoc, Units.mul_inv, one_mul]
            · rw [sub_add_cancel]
          continuous_toFun :=
            (continuous_const.mul continuous_fst).prodMk
              (continuous_snd.add (continuous_const.mul continuous_fst))
          continuous_invFun :=
            (continuous_const.mul continuous_fst).prodMk
              (continuous_snd.sub (continuous_const.mul (continuous_const.mul continuous_fst))) }
      refine ⟨r, L, fun ⟨u1, u2⟩ ⟨v1, v2⟩ => ?_, ?_⟩
      · ext <;> dsimp [L] <;> ring
      · ext <;> dsimp [L]
        · exact ha_eq.symm
        · rw [zero_add, hw]
    by_cases hy1 : y.1 = 0
    · have hy2 : y.2 ≠ 0 := fun h => hy (Prod.ext hy1 h)
      obtain ⟨r, L, hLadd, hLval⟩ := hcase y.2 y.1 hy2 (Or.inl hy1)
      let sw := Homeomorph.prodComm ℤ_[p] ℤ_[p]
      refine ⟨r, L.trans sw, fun u v => ?_, ?_⟩
      · simp [sw, hLadd]
      · simp [sw, hLval]
    · by_cases hy2 : y.2 = 0
      · exact hcase y.1 y.2 hy1 (Or.inl hy2)
      · by_cases hle : y.1.valuation ≤ y.2.valuation
        · exact hcase y.1 y.2 hy1 (Or.inr hle)
        · obtain ⟨r, L, hLadd, hLval⟩ := hcase y.2 y.1 hy2 (Or.inr (le_of_not_ge hle))
          let sw := Homeomorph.prodComm ℤ_[p] ℤ_[p]
          refine ⟨r, L.trans sw, fun u v => ?_, ?_⟩
          · simp [sw, hLadd]
          · simp [sw, hLval]
  obtain ⟨r, L, hLadd, hLval⟩ := hstep2
  obtain ⟨h1, hh1⟩ := hstep1 r
  refine ⟨h1.trans L, fun x => ?_⟩
  simp only [Homeomorph.trans_apply, hh1 x, hLadd, hLval]

private noncomputable abbrev InvNBase (n p : ℕ) [Fact (Nat.Prime p)] := ZMod n × (ℤ_[p] × ℤ_[p])

private lemma infinite_haar_inv_n (n : ℕ) (hn : 1 ≤ n) :
    ∃ (G : Type) (_ : Group G) (_ : Infinite G) (_ : TopologicalSpace G)
      (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G)
      (_ : SecondCountableTopology G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (μ : Measure G) (_ : Measure.IsHaarMeasure μ)
      (_ : IsProbabilityMeasure μ) (a : G),
      μ (conjClass G a) = (n : ENNReal)⁻¹ := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes (n + 1)
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp_ndvd : ¬ (p ∣ n) := by
    intro hdvd
    have hle : p ≤ n := Nat.le_of_dvd (by omega) hdvd
    omega
  let : TopologicalSpace (ZMod n) := ⊥
  have : DiscreteTopology (ZMod n) := ⟨rfl⟩
  have : CompactSpace (ZMod n) := Finite.compactSpace
  have : T2Space (ZMod n) := inferInstance
  have : SecondCountableTopology (ZMod n) := inferInstance
  have : IsTopologicalAddGroup (ZMod n) :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  let : TopologicalSpace (Multiplicative (InvNBase n p)) :=
    inferInstanceAs (TopologicalSpace (InvNBase n p))
  have : CompactSpace (Multiplicative (InvNBase n p)) :=
    inferInstanceAs (CompactSpace (InvNBase n p))
  have : T2Space (Multiplicative (InvNBase n p)) :=
    inferInstanceAs (T2Space (InvNBase n p))
  have : SecondCountableTopology (Multiplicative (InvNBase n p)) :=
    inferInstanceAs (SecondCountableTopology (InvNBase n p))
  have htopBase : IsTopologicalAddGroup (InvNBase n p) := inferInstance
  have : IsTopologicalGroup (Multiplicative (InvNBase n p)) :=
    { continuous_mul := htopBase.continuous_add
      continuous_inv := htopBase.continuous_neg }
  let : MeasurableSpace (Multiplicative (InvNBase n p)) := borel (Multiplicative (InvNBase n p))
  have : BorelSpace (Multiplicative (InvNBase n p)) := ⟨rfl⟩
  have : Infinite (Multiplicative (InvNBase n p)) :=
    Infinite.of_injective (fun m : ℕ => Multiplicative.ofAdd ((0 : ZMod n), ((m : ℤ_[p]), (0 : ℤ_[p]))))
      (fun m1 m2 h => by
        have h1 := Multiplicative.ofAdd.injective h
        have h2 := congrArg (fun q : InvNBase n p => q.2.1) h1
        exact Nat.cast_injective h2)
  let K0 : TopologicalSpace.PositiveCompacts (Multiplicative (InvNBase n p)) :=
    { carrier := Set.univ
      isCompact' := isCompact_univ
      interior_nonempty' := by simp }
  let μ : Measure (Multiplicative (InvNBase n p)) := Measure.haarMeasure K0
  have : Measure.IsHaarMeasure μ := Measure.isHaarMeasure_haarMeasure K0
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let a : Multiplicative (InvNBase n p) := Multiplicative.ofAdd ((0 : ZMod n), ((1 : ℤ_[p]), (0 : ℤ_[p])))
  refine ⟨Multiplicative (InvNBase n p), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, μ,
    inferInstance, inferInstance, a, ?_⟩
  let Slice0 : Set (Multiplicative (InvNBase n p)) := {x | (Multiplicative.toAdd x).1 = 0}
  have hSlice0_meas : MeasurableSet Slice0 := by
    have hcl : IsClosed Slice0 :=
      isClosed_eq (f := fun x : Multiplicative (InvNBase n p) => (Multiplicative.toAdd x).1)
        continuous_fst continuous_const
    exact hcl.measurableSet
  have hclass : conjClass (Multiplicative (InvNBase n p)) a = Slice0 \ {1} := by
    ext x
    set bx : InvNBase n p := Multiplicative.toAdd x
    constructor
    · rintro ⟨h, hh⟩
      have hx_ne1 : x ≠ 1 := by
        intro hx1
        subst hx1
        have h1 := hh 1
        simp only [mul_one, one_mul] at h1
        have ha1 : a = 1 := h.injective h1
        have h01 : ((0 : ZMod n), ((1 : ℤ_[p]), (0 : ℤ_[p]))) = (0, (0, 0)) :=
          Multiplicative.ofAdd.injective ha1
        have := congrArg (fun q : InvNBase n p => q.2.1) h01
        exact one_ne_zero this
      refine ⟨?_, hx_ne1⟩
      change bx.1 = 0
      by_contra hr0
      let r : ZMod n := bx.1
      let d : ℕ := addOrderOf r
      have hd_pos : 0 < d := addOrderOf_pos r
      have hd_ne1 : d ≠ 1 := fun h1 => hr0 (by
        have h0 := addOrderOf_nsmul_eq_zero r
        change d • r = 0 at h0
        rw [h1, one_nsmul] at h0
        exact h0)
      have hd_ge2 : 2 ≤ d := by omega
      have hd_dvd_n : d ∣ n := by
        have hcard : Fintype.card (ZMod n) = n := ZMod.card n
        exact hcard ▸ addOrderOf_dvd_card
      have hp_ndvd_d : ¬ (p ∣ d) := fun hpd => hp_ndvd (dvd_trans hpd hd_dvd_n)
      let H : AddSubgroup (ZMod n) := AddSubgroup.zmultiples r
      let qout : (ZMod n ⧸ H) → ZMod n := Quotient.out
      let U0 : Set (Multiplicative (InvNBase n p)) :=
        {g | ∃ c : ZMod n ⧸ H, (Multiplicative.toAdd g).1 = qout c}
      have hU0_open : IsOpen U0 := by
        have hU0_eq : U0 = (fun g : Multiplicative (InvNBase n p) => (Multiplicative.toAdd g).1) ⁻¹' Set.range qout := by
          ext g
          simp only [U0, mem_ofPred_eq, mem_preimage, mem_range, eq_comm]
        rw [hU0_eq]
        exact (isOpen_discrete _).preimage continuous_fst
      have hU0_ne : U0.Nonempty := by
        refine ⟨Multiplicative.ofAdd (qout 0, (0, 0)), ⟨0, rfl⟩⟩
      have hU0_cycle : ∀ (g : Multiplicative (InvNBase n p)) (m : ℕ),
          g ∈ U0 → x ^ m * g ∈ U0 → d ∣ m := by
        intro g m hg hmg
        rcases hg with ⟨c1, hc1⟩
        rcases hmg with ⟨c2, hc2⟩
        have hadd : (Multiplicative.toAdd (x ^ m * g)).1 = (m : ℕ) • r + (Multiplicative.toAdd g).1 := by
          change ((m • bx) + Multiplicative.toAdd g).1 = _
          rfl
        rw [hc1, hc2] at hadd
        have hc_eq : c2 = c1 := by
          rw [← Quotient.out_eq c2, ← Quotient.out_eq c1]
          change QuotientAddGroup.mk (s := H) (qout c2) = QuotientAddGroup.mk (s := H) (qout c1)
          rw [QuotientAddGroup.eq]
          refine ⟨-(m : ℤ), ?_⟩
          dsimp only
          rw [neg_zsmul, natCast_zsmul, hadd]
          abel
        rw [hc_eq] at hadd
        have hmr0 : m • r = 0 := by
          have : m • r + qout c1 = 0 + qout c1 := by simpa using hadd.symm
          exact add_right_cancel this
        exact addOrderOf_dvd_of_nsmul_eq_zero hmr0
      let V0 : Set (Multiplicative (InvNBase n p)) := h ⁻¹' U0
      have hV0_open : IsOpen V0 := hU0_open.preimage h.continuous
      obtain ⟨g0, hg0⟩ := hU0_ne
      let v0 : Multiplicative (InvNBase n p) := h.symm g0
      have hv0_mem : v0 ∈ V0 := by
        change h (h.symm g0) ∈ U0
        simpa using hg0
      let b0 : InvNBase n p := Multiplicative.toAdd v0
      have hline : Continuous (fun t : ℤ_[p] =>
          (Multiplicative.ofAdd (b0.1, (b0.2.1 + t, b0.2.2)) : Multiplicative (InvNBase n p))) := by
        change Continuous (fun t : ℤ_[p] => (b0.1, (b0.2.1 + t, b0.2.2)))
        exact continuous_const.prodMk ((continuous_const.add continuous_id).prodMk continuous_const)
      have h0_mem : (0 : ℤ_[p]) ∈ (fun t : ℤ_[p] =>
          (Multiplicative.ofAdd (b0.1, (b0.2.1 + t, b0.2.2)) : Multiplicative (InvNBase n p))) ⁻¹' V0 := by
        simpa [b0] using hv0_mem
      have hnhds : (fun t : ℤ_[p] =>
          (Multiplicative.ofAdd (b0.1, (b0.2.1 + t, b0.2.2)) : Multiplicative (InvNBase n p))) ⁻¹' V0 ∈
          𝓝 (0 : ℤ_[p]) := (hV0_open.preimage hline).mem_nhds h0_mem
      rw [Metric.mem_nhds_iff] at hnhds
      obtain ⟨ε, hε, hball⟩ := hnhds
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have htend : Tendsto (fun j : ℕ => ((p : ℝ)⁻¹) ^ j) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
      obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds hε)).exists
      have hpk_ball : (p : ℤ_[p]) ^ j ∈ Metric.ball (0 : ℤ_[p]) ε := by
        rw [Metric.mem_ball, dist_zero_right, PadicInt.norm_p_pow, zpow_neg, zpow_natCast, ← inv_pow]
        exact hj
      have hmem_V0 : Multiplicative.ofAdd (b0.1, (b0.2.1 + (p : ℤ_[p]) ^ j, b0.2.2)) ∈ V0 :=
        hball hpk_ball
      have hpow_eq : a ^ (p ^ j) * v0 =
          Multiplicative.ofAdd (b0.1, (b0.2.1 + (p : ℤ_[p]) ^ j, b0.2.2)) := by
        change Multiplicative.ofAdd ((p ^ j) • ((0 : ZMod n), ((1 : ℤ_[p]), (0 : ℤ_[p]))) + b0) = _
        congr 1
        rcases b0 with ⟨b1, b21, b22⟩
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, nsmul_eq_mul, mul_one,
          Nat.cast_pow, add_comm, add_zero]
      rw [← hpow_eq] at hmem_V0
      have hmem_U0 : x ^ (p ^ j) * g0 ∈ U0 := by
        have hconj := conj_npow h hh (p ^ j) v0
        have hhv0 : h v0 = g0 := h.apply_symm_apply g0
        rw [hhv0] at hconj
        rw [← hconj]
        exact hmem_V0
      have hd_dvd_pj : d ∣ p ^ j := hU0_cycle g0 (p ^ j) hg0 hmem_U0
      let q : ℕ := d.minFac
      have hq_prime : Nat.Prime q := Nat.minFac_prime hd_ne1
      have hq_dvd_d : q ∣ d := Nat.minFac_dvd d
      have hq_dvd_p : q ∣ p := hq_prime.dvd_of_dvd_pow (dvd_trans hq_dvd_d hd_dvd_pj)
      have hq_eq_p : q = p := (hp.eq_one_or_self_of_dvd q hq_dvd_p).resolve_left hq_prime.ne_one
      rw [hq_eq_p] at hq_dvd_d
      exact hp_ndvd_d hq_dvd_d
    · rintro ⟨hr0, hx_ne1⟩
      change bx.1 = 0 at hr0
      have hy_ne0 : bx.2 ≠ (0, 0) := by
        intro h0
        apply hx_ne1
        have hbx0 : bx = (0, (0, 0)) := Prod.ext hr0 h0
        have h1 : (1 : Multiplicative (InvNBase n p)) = Multiplicative.ofAdd (0, (0, 0)) := rfl
        rw [h1]
        simpa [bx] using congrArg Multiplicative.ofAdd hbx0
      obtain ⟨hK, hhK⟩ := padicSq_conj bx.2 hy_ne0
      let h : (Multiplicative (InvNBase n p)) ≃ₜ (Multiplicative (InvNBase n p)) :=
        (Homeomorph.refl (ZMod n)).prodCongr hK
      refine ⟨h, fun g => ?_⟩
      change ((0 : ZMod n) + (Multiplicative.toAdd g).1, hK ((1, 0) + (Multiplicative.toAdd g).2)) =
        (bx.1 + (Multiplicative.toAdd g).1, bx.2 + hK (Multiplicative.toAdd g).2)
      rw [hr0, hhK]
  have hμSlice0 : μ Slice0 = (n : ENNReal)⁻¹ := by
    let g : Fin n → Multiplicative (InvNBase n p) :=
      fun i => Multiplicative.ofAdd ((i.1 : ZMod n), ((0 : ℤ_[p]), (0 : ℤ_[p])))
    refine haar_measure_of_coset_partition μ hn hSlice0_meas g ?_ ?_
    · intro i j hij
      rw [Set.disjoint_left]
      rintro y ⟨s1, hs1, rfl⟩ ⟨s2, hs2, hEq⟩
      apply hij
      apply Fin.ext
      have h1 := congrArg (fun z => (Multiplicative.toAdd z).1) hEq.symm
      change (i.1 : ZMod n) + (Multiplicative.toAdd s1).1 =
        (j.1 : ZMod n) + (Multiplicative.toAdd s2).1 at h1
      change (Multiplicative.toAdd s1).1 = 0 at hs1
      change (Multiplicative.toAdd s2).1 = 0 at hs2
      rw [hs1, hs2, add_zero, add_zero] at h1
      have h2 := (ZMod.natCast_eq_natCast_iff' i.1 j.1 n).mp h1
      rwa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h2
    · ext y
      simp only [mem_iUnion, mem_image, mem_univ, iff_true]
      let c := (Multiplicative.toAdd y).1
      refine ⟨⟨c.val, ZMod.val_lt c⟩,
        Multiplicative.ofAdd ((0 : ZMod n), (Multiplicative.toAdd y).2), rfl, ?_⟩
      change Multiplicative.ofAdd ((c.val : ZMod n) + 0, ((0, 0) + (Multiplicative.toAdd y).2)) = y
      have hz : ((0 : ℤ_[p]), (0 : ℤ_[p])) + (Multiplicative.toAdd y).2 = (Multiplicative.toAdd y).2 :=
        zero_add _
      simp [c, hz]
  have hμ1 : μ ({1} : Set (Multiplicative (InvNBase n p))) = 0 := by
    by_contra hne0
    have hfin : μ ({1} : Set (Multiplicative (InvNBase n p))) ≠ ⊤ := measure_ne_top μ _
    have hpt : ∀ x : Multiplicative (InvNBase n p), μ ({x} : Set (Multiplicative (InvNBase n p))) =
        μ ({1} : Set (Multiplicative (InvNBase n p))) := by
      intro x
      have hpre : ({x} : Set (Multiplicative (InvNBase n p))) = (fun z => x⁻¹ * z) ⁻¹' {1} := by
        ext y; simp only [mem_singleton_iff, mem_preimage, inv_mul_eq_one, eq_comm]
      rw [hpre]
      exact MeasureTheory.measure_preimage_mul μ x⁻¹ {1}
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hne0)
    let f : Fin m ↪ Multiplicative (InvNBase n p) :=
      ⟨fun i => Multiplicative.ofAdd ((0 : ZMod n), ((i.1 : ℤ_[p]), (0 : ℤ_[p]))),
       fun i j h => Fin.ext (Nat.cast_injective
         (congrArg (fun q : InvNBase n p => q.2.1) (Multiplicative.ofAdd.injective h)))⟩
    have hle1 : (m : ENNReal) * μ ({1} : Set (Multiplicative (InvNBase n p))) ≤ 1 := by
      calc (m : ENNReal) * μ ({1} : Set (Multiplicative (InvNBase n p)))
          = ∑ _i : Fin m, μ ({1} : Set (Multiplicative (InvNBase n p))) := by simp
        _ = ∑ i : Fin m, μ ({f i} : Set (Multiplicative (InvNBase n p))) := by simp_rw [hpt]
        _ = ∑' i : Fin m, μ ({f i} : Set (Multiplicative (InvNBase n p))) := (tsum_fintype _).symm
        _ = μ (⋃ i : Fin m, ({f i} : Set (Multiplicative (InvNBase n p)))) :=
            (measure_iUnion (fun i j hij => disjoint_singleton.mpr (fun h => hij (f.injective h)))
              (fun _ => MeasurableSet.singleton _)).symm
        _ ≤ μ Set.univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    have hgt1 : 1 < (m : ENNReal) * μ ({1} : Set (Multiplicative (InvNBase n p))) := by
      calc (1 : ENNReal) = μ ({1} : Set (Multiplicative (InvNBase n p))) *
            (μ ({1} : Set (Multiplicative (InvNBase n p))))⁻¹ :=
            (ENNReal.mul_inv_cancel hne0 hfin).symm
        _ < μ ({1} : Set (Multiplicative (InvNBase n p))) * (m : ENNReal) :=
            ENNReal.mul_lt_mul_right hne0 hfin hm
        _ = (m : ENNReal) * μ ({1} : Set (Multiplicative (InvNBase n p))) := mul_comm _ _
    exact not_lt_of_ge hle1 hgt1
  have h1_mem : (1 : Multiplicative (InvNBase n p)) ∈ Slice0 := rfl
  rw [hclass, measure_sdiff (singleton_subset_iff.mpr h1_mem)
    (MeasurableSet.singleton 1).nullMeasurableSet (measure_ne_top μ _),
    hμSlice0, hμ1, tsub_zero]

end

end OMA.S_mo_455092_c2

open OMA.S_mo_455092_c2

theorem OMA.solution : type_of% @OMA.S_mo_455092_c2.main :=
  ⟨parent_main_proof,
   ⟨discrete_topConj_iff, finite_discrete_char_and_card⟩,
   compact_metrizable_measurability,
   ⟨fun n hn => ⟨finite_haar_inv_n n hn, infinite_haar_inv_n n hn⟩,
    fun p hp => ⟨finite_haar_one_sub_inv_p p hp, fun k => infinite_haar_padicInt p hp k⟩⟩⟩
