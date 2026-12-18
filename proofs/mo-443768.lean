import OMAStatements.S_mo_443768
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace OMA_mo_443768

open OMA.S_mo_443768 Classical

private lemma p1Rel_equiv {K : Type} [Field K] : Equivalence (@p1Rel K _) where
  refl u := ⟨1, one_ne_zero, by simp, by simp⟩
  symm := by
    rintro u v ⟨c, hc, h1, h2⟩
    refine ⟨c⁻¹, inv_ne_zero hc, ?_, ?_⟩
    · rw [h1, inv_mul_cancel_left₀ hc]
    · rw [h2, inv_mul_cancel_left₀ hc]
  trans := by
    rintro u v w ⟨c1, hc1, h1, h2⟩ ⟨c2, hc2, g1, g2⟩
    refine ⟨c1 * c2, mul_ne_zero hc1 hc2, ?_, ?_⟩
    · rw [h1, g1, mul_assoc]
    · rw [h2, g2, mul_assoc]

private lemma p2Rel_equiv {K : Type} [Field K] : Equivalence (@p2Rel K _) where
  refl u := ⟨1, one_ne_zero, by simp, by simp, by simp⟩
  symm := by
    rintro u v ⟨c, hc, h1, h2, h3⟩
    refine ⟨c⁻¹, inv_ne_zero hc, ?_, ?_, ?_⟩
    · rw [h1, inv_mul_cancel_left₀ hc]
    · rw [h2, inv_mul_cancel_left₀ hc]
    · rw [h3, inv_mul_cancel_left₀ hc]
  trans := by
    rintro u v w ⟨c1, hc1, h1, h2, h3⟩ ⟨c2, hc2, g1, g2, g3⟩
    refine ⟨c1 * c2, mul_ne_zero hc1 hc2, ?_, ?_, ?_⟩
    · rw [h1, g1, mul_assoc]
    · rw [h2, g2, mul_assoc]
    · rw [h3, g3, mul_assoc]

private lemma p1_eq_iff {K : Type} [Field K]
    (u v : { p : K × K // p.1 ≠ 0 ∨ p.2 ≠ 0 }) :
    Quot.mk p1Rel u = Quot.mk p1Rel v ↔ p1Rel u v := by
  constructor
  · intro h
    let f : P1 K → Prop := Quot.lift (p1Rel u) (fun _ _ hab =>
      propext ⟨fun h1 => p1Rel_equiv.trans h1 hab,
        fun h1 => p1Rel_equiv.trans h1 (p1Rel_equiv.symm hab)⟩)
    exact (congrArg f h).mp (p1Rel_equiv.refl u)
  · exact Quot.sound

private lemma p2_eq_iff {K : Type} [Field K]
    (u v : { p : K × K × K // p.1 ≠ 0 ∨ p.2.1 ≠ 0 ∨ p.2.2 ≠ 0 }) :
    Quot.mk p2Rel u = Quot.mk p2Rel v ↔ p2Rel u v := by
  constructor
  · intro h
    let f : P2 K → Prop := Quot.lift (p2Rel u) (fun _ _ hab =>
      propext ⟨fun h1 => p2Rel_equiv.trans h1 hab,
        fun h1 => p2Rel_equiv.trans h1 (p2Rel_equiv.symm hab)⟩)
    exact (congrArg f h).mp (p2Rel_equiv.refl u)
  · exact Quot.sound

private lemma part1 (K : Type) [Field K] (p : ConeA1 K) :
    (p.1.2.1 = 0 ∧ p.1.1 = 0 ∧ -(2 * p.1.2.2) = 0) ↔ p = coneOrigin K := by
  constructor
  · rintro ⟨hy, hx, _⟩
    have hz2 : p.1.2.2 * p.1.2.2 = 0 := by
      rw [← p.2, hx, zero_mul]
    have hz : p.1.2.2 = 0 := mul_self_eq_zero.mp hz2
    apply Subtype.ext
    exact Prod.ext hx (Prod.ext hy hz)
  · rintro rfl
    simp [coneOrigin]

private lemma part2 (K : Type) [Field K] (p : StrictTransform K) :
    p.1.1.1 * p.1.1.2.1 = p.1.1.2.2 * p.1.1.2.2 := by
  obtain ⟨v, _, h1, h2, h3, h4⟩ := p.2
  rcases v.2 with hv0 | hv1 | hv2
  · have hmul : (p.1.1.1 * p.1.1.2.1 - p.1.1.2.2 * p.1.1.2.2) * (v.1.1 * v.1.1) = 0 := by
      have h : p.1.1.1 * (p.1.1.2.1 * v.1.1) * v.1.1 - (p.1.1.2.2 * v.1.1) * (p.1.1.2.2 * v.1.1) = 0 := by
        rw [← h1, ← h2]
        have : p.1.1.1 * (p.1.1.1 * v.1.2.1) * v.1.1 - (p.1.1.1 * v.1.2.2) * (p.1.1.1 * v.1.2.2) =
            p.1.1.1 * p.1.1.1 * (v.1.1 * v.1.2.1 - v.1.2.2 * v.1.2.2) := by ring
        rw [this, h4, sub_self, mul_zero]
      calc (p.1.1.1 * p.1.1.2.1 - p.1.1.2.2 * p.1.1.2.2) * (v.1.1 * v.1.1)
          = p.1.1.1 * (p.1.1.2.1 * v.1.1) * v.1.1 - (p.1.1.2.2 * v.1.1) * (p.1.1.2.2 * v.1.1) := by ring
        _ = 0 := h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hv0 hv0))
  · have hmul : (p.1.1.1 * p.1.1.2.1 - p.1.1.2.2 * p.1.1.2.2) * (v.1.2.1 * v.1.2.1) = 0 := by
      have h : (p.1.1.1 * v.1.2.1) * p.1.1.2.1 * v.1.2.1 - (p.1.1.2.2 * v.1.2.1) * (p.1.1.2.2 * v.1.2.1) = 0 := by
        rw [h1, ← h3]
        have : (p.1.1.2.1 * v.1.1) * p.1.1.2.1 * v.1.2.1 - (p.1.1.2.1 * v.1.2.2) * (p.1.1.2.1 * v.1.2.2) =
            p.1.1.2.1 * p.1.1.2.1 * (v.1.1 * v.1.2.1 - v.1.2.2 * v.1.2.2) := by ring
        rw [this, h4, sub_self, mul_zero]
      calc (p.1.1.1 * p.1.1.2.1 - p.1.1.2.2 * p.1.1.2.2) * (v.1.2.1 * v.1.2.1)
          = (p.1.1.1 * v.1.2.1) * p.1.1.2.1 * v.1.2.1 - (p.1.1.2.2 * v.1.2.1) * (p.1.1.2.2 * v.1.2.1) := by ring
        _ = 0 := h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hv1 hv1))
  · have hmul : (p.1.1.1 * p.1.1.2.1 - p.1.1.2.2 * p.1.1.2.2) * (v.1.2.2 * v.1.2.2) = 0 := by
      have h : (p.1.1.1 * v.1.2.2) * (p.1.1.2.1 * v.1.2.2) - p.1.1.2.2 * p.1.1.2.2 * (v.1.2.2 * v.1.2.2) = 0 := by
        rw [h2, h3]
        have : (p.1.1.2.2 * v.1.1) * (p.1.1.2.2 * v.1.2.1) - p.1.1.2.2 * p.1.1.2.2 * (v.1.2.2 * v.1.2.2) =
            p.1.1.2.2 * p.1.1.2.2 * (v.1.1 * v.1.2.1 - v.1.2.2 * v.1.2.2) := by ring
        rw [this, h4, sub_self, mul_zero]
      calc (p.1.1.1 * p.1.1.2.1 - p.1.1.2.2 * p.1.1.2.2) * (v.1.2.2 * v.1.2.2)
          = (p.1.1.1 * v.1.2.2) * (p.1.1.2.1 * v.1.2.2) - p.1.1.2.2 * p.1.1.2.2 * (v.1.2.2 * v.1.2.2) := by ring
        _ = 0 := h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hv2 hv2))

private lemma conic_v0_or_v1 {K : Type} [Field K]
    (v : { w : K × K × K // w.1 ≠ 0 ∨ w.2.1 ≠ 0 ∨ w.2.2 ≠ 0 })
    (h4 : v.1.1 * v.1.2.1 = v.1.2.2 * v.1.2.2) : v.1.1 ≠ 0 ∨ v.1.2.1 ≠ 0 := by
  rcases v.2 with h0 | h1 | h2
  · exact Or.inl h0
  · exact Or.inr h1
  · by_contra h
    push_neg at h
    rw [h.1, zero_mul] at h4
    exact h2 (mul_self_eq_zero.mp h4.symm)

private def fromBundleAux {K : Type} [Field K] : (K × K) ⊕ (K × K) → StrictTransform K
  | Sum.inl (x, t) =>
      ⟨((x, x * t * t, x * t), Quot.mk p2Rel ⟨(1, t * t, t), Or.inl one_ne_zero⟩),
        ⟨⟨(1, t * t, t), Or.inl one_ne_zero⟩, rfl, by ring, by ring, by ring, by ring⟩⟩
  | Sum.inr (y, s) =>
      ⟨((y * s * s, y, y * s), Quot.mk p2Rel ⟨(s * s, 1, s), Or.inr (Or.inl one_ne_zero)⟩),
        ⟨⟨(s * s, 1, s), Or.inr (Or.inl one_ne_zero)⟩, rfl, by ring, by ring, by ring, by ring⟩⟩

private def fromBundle {K : Type} [Field K] : O_P1_neg2 K → StrictTransform K :=
  Quot.lift fromBundleAux (by
    rintro u v ⟨x, t, ht, rfl, rfl⟩
    apply Subtype.ext
    apply Prod.ext
    · dsimp only [fromBundleAux]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · field_simp [ht]
      · ring
      · field_simp [ht]
    · dsimp only [fromBundleAux]
      apply Quot.sound
      refine ⟨t * t, mul_ne_zero ht ht, ?_, ?_, ?_⟩
      · field_simp [ht]
      · ring
      · field_simp [ht])

private noncomputable def toBundle {K : Type} [Field K] (p : StrictTransform K) : O_P1_neg2 K :=
  let v := Classical.choose p.2
  if v.1.1 ≠ 0 then
    Quot.mk glueRel (Sum.inl (p.1.1.1, v.1.2.2 / v.1.1))
  else
    Quot.mk glueRel (Sum.inr (p.1.1.2.1, v.1.2.2 / v.1.2.1))

private lemma fromBundle_toBundle {K : Type} [Field K] (p : StrictTransform K) :
    fromBundle (toBundle p) = p := by
  classical
  dsimp only [toBundle]
  generalize_proofs hp
  set v := Classical.choose hp
  obtain ⟨hvq, h1, h2, h3, h4⟩ := Classical.choose_spec hp
  split_ifs with hv0
  · apply Subtype.ext
    apply Prod.ext
    · dsimp only [fromBundle, fromBundleAux]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · have hv1 : v.1.2.1 = v.1.2.2 * v.1.2.2 / v.1.1 := by
          field_simp [hv0]; rw [mul_comm, h4]; ring
        have hy : p.1.1.2.1 = p.1.1.1 * v.1.2.1 / v.1.1 := by
          field_simp [hv0]; exact h1.symm
        rw [hy, hv1]; field_simp [hv0]
      · field_simp [hv0]; rw [h2]; ring
    · dsimp only [fromBundle, fromBundleAux]
      refine (Quot.sound (b := v) ?_).trans hvq
      refine ⟨v.1.1⁻¹, inv_ne_zero hv0, ?_, ?_, ?_⟩
      · field_simp [hv0]
      · field_simp [hv0]; exact (by rw [sq]; exact h4.symm)
      · field_simp [hv0]
  · have hv1 : v.1.2.1 ≠ 0 := (conic_v0_or_v1 v h4).resolve_left hv0
    have hv0_eq : v.1.1 = 0 := not_not.mp hv0
    have hv2_eq : v.1.2.2 = 0 := by
      rw [hv0_eq, zero_mul] at h4
      exact mul_self_eq_zero.mp h4.symm
    apply Subtype.ext
    apply Prod.ext
    · dsimp only [fromBundle, fromBundleAux]
      rw [hv2_eq, zero_div]
      have hx : p.1.1.1 = 0 := by
        rw [hv0_eq, mul_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right hv1
      have hz : p.1.1.2.2 = 0 := by
        rw [hv2_eq, mul_zero] at h3
        exact (mul_eq_zero.mp h3.symm).resolve_right hv1
      exact Prod.ext (by simp [hx]) (Prod.ext rfl (by simp [hz]))
    · dsimp only [fromBundle, fromBundleAux]
      refine (Quot.sound (b := v) ?_).trans hvq
      refine ⟨v.1.2.1⁻¹, inv_ne_zero hv1, ?_, ?_, ?_⟩
      · dsimp only; rw [hv0_eq, hv2_eq]; simp
      · dsimp only; field_simp [hv1]
      · dsimp only; rw [hv2_eq]; simp

private lemma toBundle_fromBundle {K : Type} [Field K] (q : O_P1_neg2 K) :
    toBundle (fromBundle q) = q := by
  classical
  induction q using Quot.ind with
  | _ u =>
    rcases u with ⟨x, t⟩ | ⟨y, s⟩
    · dsimp only [toBundle]
      generalize_proofs hp
      set v := Classical.choose hp
      obtain ⟨hvq, _, _, _, _⟩ := Classical.choose_spec hp
      have hrel : p2Rel v ⟨(1, t * t, t), Or.inl one_ne_zero⟩ := (p2_eq_iff _ _).mp hvq
      obtain ⟨c, hc, hc1, hc2, hc3⟩ := hrel
      have hv0 : v.1.1 ≠ 0 := by rw [hc1, mul_one]; exact hc
      rw [if_pos hv0]
      have ht : v.1.2.2 / v.1.1 = t := by
        rw [hc3, hc1, mul_one, mul_div_cancel_left₀ t hc]
      rw [ht]
      rfl
    · dsimp only [toBundle]
      generalize_proofs hp
      set v := Classical.choose hp
      obtain ⟨hvq, _, _, _, _⟩ := Classical.choose_spec hp
      have hrel : p2Rel v ⟨(s * s, 1, s), Or.inr (Or.inl one_ne_zero)⟩ := (p2_eq_iff _ _).mp hvq
      obtain ⟨c, hc, hc1, hc2, hc3⟩ := hrel
      by_cases hs : s = 0
      · have hv0 : ¬ v.1.1 ≠ 0 := by simp [hc1, hs]
        rw [if_neg hv0]
        have hs' : v.1.2.2 / v.1.2.1 = 0 := by simp [hc3, hs]
        rw [hs', hs]
        rfl
      · have hv0 : v.1.1 ≠ 0 := by
          rw [hc1]
          exact mul_ne_zero hc (mul_ne_zero hs hs)
        rw [if_pos hv0]
        have hratio : v.1.2.2 / v.1.1 = s⁻¹ := by
          rw [hc3, hc1]
          field_simp [hc, hs]
        rw [hratio]
        apply Quot.sound
        refine ⟨y * s * s, s⁻¹, inv_ne_zero hs, rfl, ?_⟩
        simp only [Sum.inr.injEq, Prod.mk.injEq, inv_inv, and_true]
        field_simp [hs]

private lemma part3 (K : Type) [Field K] :
    ∃ (toB : StrictTransform K → O_P1_neg2 K)
      (fromB : O_P1_neg2 K → StrictTransform K),
      (∀ p, fromB (toB p) = p) ∧
      (∀ q, toB (fromB q) = q) ∧
      (∀ x t : K,
        (fromB (Quot.mk glueRel (Sum.inl (x, t)))).1.1 = (x, x * t * t, x * t)) ∧
      (∀ y s : K,
        (fromB (Quot.mk glueRel (Sum.inr (y, s)))).1.1 = (y * s * s, y, y * s)) ∧
      (∀ p, IsZeroSection (toB p) ↔ p.1.1 = (0, 0, 0)) := by
  refine ⟨toBundle, fromBundle, fromBundle_toBundle, toBundle_fromBundle,
    fun _ _ => rfl, fun _ _ => rfl, fun p => ?_⟩
  constructor
  · rintro (⟨t, ht⟩ | ⟨s, hs⟩)
    · have h := congrArg (fun z => (fromBundle z).1.1) ht
      rw [fromBundle_toBundle] at h
      simpa [fromBundle, fromBundleAux] using h
    · have h := congrArg (fun z => (fromBundle z).1.1) hs
      rw [fromBundle_toBundle] at h
      simpa [fromBundle, fromBundleAux] using h
  · intro hp0
    classical
    dsimp only [toBundle]
    set v := Classical.choose p.2
    split_ifs with hv0
    · left
      refine ⟨v.1.2.2 / v.1.1, ?_⟩
      rw [hp0]
    · right
      refine ⟨v.1.2.2 / v.1.2.1, ?_⟩
      rw [hp0]

private def fromP1Aux {K : Type} [Field K]
    (u : { p : K × K // p.1 ≠ 0 ∨ p.2 ≠ 0 }) :
    { p : StrictTransform K // p.1.1 = (0, 0, 0) } :=
  have hv : u.1.1 * u.1.1 ≠ 0 ∨ u.1.2 * u.1.2 ≠ 0 ∨ u.1.1 * u.1.2 ≠ 0 := by
    rcases u.2 with ha | hb
    · exact Or.inl (mul_ne_zero ha ha)
    · exact Or.inr (Or.inl (mul_ne_zero hb hb))
  ⟨⟨((0, 0, 0), Quot.mk p2Rel ⟨(u.1.1 * u.1.1, u.1.2 * u.1.2, u.1.1 * u.1.2), hv⟩),
    ⟨⟨(u.1.1 * u.1.1, u.1.2 * u.1.2, u.1.1 * u.1.2), hv⟩, rfl,
      by simp, by simp, by simp, by ring⟩⟩, rfl⟩

private def fromP1 {K : Type} [Field K] :
    P1 K → { p : StrictTransform K // p.1.1 = (0, 0, 0) } :=
  Quot.lift fromP1Aux (by
    rintro u v ⟨c, hc, h1, h2⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp only [fromP1Aux]
      apply Quot.sound
      refine ⟨c * c, mul_ne_zero hc hc, ?_, ?_, ?_⟩
      · dsimp only; rw [h1]; ring
      · dsimp only; rw [h2]; ring
      · dsimp only; rw [h1, h2]; ring)

private noncomputable def toP1 {K : Type} [Field K]
    (e : { p : StrictTransform K // p.1.1 = (0, 0, 0) }) : P1 K :=
  let v := Classical.choose e.1.2
  if hv0 : v.1.1 ≠ 0 then
    Quot.mk p1Rel ⟨(v.1.1, v.1.2.2), Or.inl hv0⟩
  else
    Quot.mk p1Rel ⟨(v.1.2.2, v.1.2.1),
      Or.inr ((conic_v0_or_v1 v (Classical.choose_spec e.1.2).2.2.2.2).resolve_left hv0)⟩

private lemma part4 (K : Type) [Field K] :
    ∃ (toP : { p : StrictTransform K // p.1.1 = (0, 0, 0) } → P1 K)
      (fromP : P1 K → { p : StrictTransform K // p.1.1 = (0, 0, 0) }),
      (∀ e, fromP (toP e) = e) ∧
      (∀ u, toP (fromP u) = u) ∧
      (∀ (a b : K) (h : a ≠ 0 ∨ b ≠ 0),
        ∃ hv : a * a ≠ 0 ∨ b * b ≠ 0 ∨ a * b ≠ 0,
          (fromP (Quot.mk p1Rel ⟨(a, b), h⟩)).1.1.2 =
            Quot.mk p2Rel ⟨(a * a, b * b, a * b), hv⟩) := by
  classical
  refine ⟨toP1, fromP1, ?_, ?_, ?_⟩
  · intro e
    dsimp only [toP1]
    generalize_proofs hp
    set v := Classical.choose hp
    obtain ⟨hvq, _, _, _, h4⟩ := Classical.choose_spec hp
    split_ifs with hv0
    · apply Subtype.ext; apply Subtype.ext
      apply Prod.ext e.2.symm
      dsimp only [fromP1, fromP1Aux]
      refine (Quot.sound ?_).trans hvq
      exact ⟨v.1.1, hv0, rfl, h4.symm, rfl⟩
    · have hv1 : v.1.2.1 ≠ 0 := (conic_v0_or_v1 v h4).resolve_left hv0
      apply Subtype.ext; apply Subtype.ext
      apply Prod.ext e.2.symm
      dsimp only [fromP1, fromP1Aux]
      refine (Quot.sound ?_).trans hvq
      exact ⟨v.1.2.1, hv1, by dsimp only; rw [← h4, mul_comm], rfl, by ring⟩
  · intro u
    induction u using Quot.ind with
    | _ u =>
      rcases u with ⟨⟨a, b⟩, hab⟩
      dsimp only [toP1]
      generalize_proofs hp
      set v := Classical.choose hp
      obtain ⟨hvq, _, _, _, h4⟩ := Classical.choose_spec hp
      have hrel : p2Rel v ⟨(a * a, b * b, a * b), _⟩ := (p2_eq_iff _ _).mp hvq
      obtain ⟨c, hc, hc1, hc2, hc3⟩ := hrel
      split_ifs with hv0
      · have ha : a ≠ 0 := by
          intro ha0
          exact hv0 (hc1.trans (by simp [ha0]))
        apply Quot.sound
        refine ⟨c * a, mul_ne_zero hc ha, ?_, ?_⟩
        · refine hc1.trans ?_; dsimp only; ring
        · refine hc3.trans ?_; dsimp only; ring
      · have ha : a = 0 := by
          by_contra ha0
          exact hv0 (fun h0 => mul_ne_zero hc (mul_ne_zero ha0 ha0) (hc1.symm.trans h0))
        have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
        apply Quot.sound
        refine ⟨c * b, mul_ne_zero hc hb, ?_, ?_⟩
        · refine hc3.trans ?_; dsimp only; rw [ha]; ring
        · refine hc2.trans ?_; dsimp only; ring
  · intro a b h
    have hv : a * a ≠ 0 ∨ b * b ≠ 0 ∨ a * b ≠ 0 := by
      rcases h with ha | hb
      · exact Or.inl (mul_ne_zero ha ha)
      · exact Or.inr (Or.inl (mul_ne_zero hb hb))
    exact ⟨hv, rfl⟩

private lemma part5 (K : Type) [Field K] :
    ∃ lift : { q : ConeA1 K // q ≠ coneOrigin K } → StrictTransform K,
      (∀ q, (lift q).1.1 = q.1.1) ∧
      (∀ p : StrictTransform K, p.1.1 ≠ (0, 0, 0) →
        ∀ q : { q : ConeA1 K // q ≠ coneOrigin K }, q.1.1 = p.1.1 → lift q = p) := by
  let lift : { q : ConeA1 K // q ≠ coneOrigin K } → StrictTransform K := fun q =>
    have hne : q.1.1.1 ≠ 0 ∨ q.1.1.2.1 ≠ 0 ∨ q.1.1.2.2 ≠ 0 := by
      by_contra h
      push_neg at h
      apply q.2
      apply Subtype.ext
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
    ⟨(q.1.1, Quot.mk p2Rel ⟨q.1.1, hne⟩),
      ⟨⟨q.1.1, hne⟩, rfl, by ring, by ring, by ring, q.1.2⟩⟩
  refine ⟨lift, fun _ => rfl, fun p hp q hqp => ?_⟩
  apply Subtype.ext
  apply Prod.ext hqp
  obtain ⟨v, hvq, h1, h2, h3, h4⟩ := p.2
  rw [← hvq]
  dsimp only [lift]
  apply Quot.sound
  have hq : q.1.1.1 = p.1.1.1 ∧ q.1.1.2.1 = p.1.1.2.1 ∧ q.1.1.2.2 = p.1.1.2.2 := by
    exact ⟨congrArg Prod.fst hqp, congrArg (fun t => t.2.1) hqp, congrArg (fun t => t.2.2) hqp⟩
  rcases hq with ⟨hq1, hq2, hq3⟩
  dsimp only [p2Rel]
  rw [hq1, hq2, hq3]
  rcases v.2 with hv0 | hv1 | hv2
  · have hx : p.1.1.1 ≠ 0 := by
      intro hx0
      rw [hx0, zero_mul] at h1 h2
      have hy0 : p.1.1.2.1 = 0 := (mul_eq_zero.mp h1.symm).resolve_right hv0
      have hz0 : p.1.1.2.2 = 0 := (mul_eq_zero.mp h2.symm).resolve_right hv0
      exact hp (Prod.ext hx0 (Prod.ext hy0 hz0))
    refine ⟨p.1.1.1 / v.1.1, div_ne_zero hx hv0, ?_, ?_, ?_⟩
    · field_simp [hv0]
    · field_simp [hv0]; exact h1.symm
    · field_simp [hv0]; exact h2.symm
  · have hy : p.1.1.2.1 ≠ 0 := by
      intro hy0
      rw [hy0, zero_mul] at h1 h3
      have hx0 : p.1.1.1 = 0 := (mul_eq_zero.mp h1).resolve_right hv1
      have hz0 : p.1.1.2.2 = 0 := (mul_eq_zero.mp h3.symm).resolve_right hv1
      exact hp (Prod.ext hx0 (Prod.ext hy0 hz0))
    refine ⟨p.1.1.2.1 / v.1.2.1, div_ne_zero hy hv1, ?_, ?_, ?_⟩
    · field_simp [hv1]; exact h1
    · field_simp [hv1]
    · field_simp [hv1]; exact h3.symm
  · have hz : p.1.1.2.2 ≠ 0 := by
      intro hz0
      rw [hz0, zero_mul] at h2 h3
      have hx0 : p.1.1.1 = 0 := (mul_eq_zero.mp h2).resolve_right hv2
      have hy0 : p.1.1.2.1 = 0 := (mul_eq_zero.mp h3).resolve_right hv2
      exact hp (Prod.ext hx0 (Prod.ext hy0 hz0))
    refine ⟨p.1.1.2.2 / v.1.2.2, div_ne_zero hz hv2, ?_, ?_, ?_⟩
    · field_simp [hv2]; exact h2
    · field_simp [hv2]; exact h3
    · field_simp [hv2]

private lemma part6 (K : Type) [Field K] (t : K) (ht : t ≠ 0) :
    (t * t) * (-(t⁻¹ * t⁻¹)) = -1 := by
  field_simp [ht]

private lemma part7 (K : Type) [Field K] (a b : K) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ hv : a * a ≠ 0 ∨ b * b ≠ 0 ∨ a * b ≠ 0,
      ∀ lam : K,
        StrictTransformProp (lam * (a * a), lam * (b * b), lam * (a * b))
          (Quot.mk p2Rel ⟨(a * a, b * b, a * b), hv⟩) := by
  have hv : a * a ≠ 0 ∨ b * b ≠ 0 ∨ a * b ≠ 0 := by
    rcases h with ha | hb
    · exact Or.inl (mul_ne_zero ha ha)
    · exact Or.inr (Or.inl (mul_ne_zero hb hb))
  exact ⟨hv, fun lam => ⟨⟨(a * a, b * b, a * b), hv⟩, rfl, by ring, by ring, by ring, by ring⟩⟩

end OMA_mo_443768

theorem OMA.solution : type_of% @OMA.S_mo_443768.main := by
  intro K _
  exact ⟨OMA_mo_443768.part1 K, OMA_mo_443768.part2 K, OMA_mo_443768.part3 K,
    OMA_mo_443768.part4 K, OMA_mo_443768.part5 K, OMA_mo_443768.part6 K,
    OMA_mo_443768.part7 K⟩
