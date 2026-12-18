import OMAStatements.S_mo_175779
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

namespace OMA.S_mo_175779_Proof

open OMA.S_mo_175779

private lemma part1 (K X : Type) [Field K] (s0 s1 : X → K) :
    (∀ x : X, (s0 x ≠ 0 ∨ s1 x ≠ 0) → ∃! p : P1 K, inPencilGraph s0 s1 x p) ∧
    (∀ x : X, (s0 x = 0 ∧ s1 x = 0) → ∀ p : P1 K, inPencilGraph s0 s1 x p) := by
  constructor
  · intro x hx
    have hne : (-s1 x, s0 x) ≠ (0, 0) := by
      intro h
      rcases Prod.mk.inj h with ⟨h1, h0⟩
      rcases hx with hs0 | hs1
      · exact hs0 h0
      · exact hs1 (neg_eq_zero.mp h1)
    let p0 : P1 K := Quotient.mk (p1Setoid K) ⟨(-s1 x, s0 x), hne⟩
    refine ⟨p0, ?_, ?_⟩
    · change (-s1 x) * s0 x + s0 x * s1 x = 0
      ring
    · intro p hp
      obtain ⟨⟨⟨t0, t1⟩, ht⟩, rfl⟩ := Quotient.exists_rep p
      change t0 * s0 x + t1 * s1 x = 0 at hp
      apply Quotient.sound
      rcases hx with hs0 | hs1
      · have ht1 : t1 ≠ 0 := by
          intro h1
          rw [h1, zero_mul, add_zero] at hp
          have ht0 : t0 = 0 := (mul_eq_zero.mp hp).resolve_right hs0
          exact ht (Prod.ext ht0 h1)
        refine ⟨s0 x * t1⁻¹, mul_ne_zero hs0 (inv_ne_zero ht1), ?_, ?_⟩
        · dsimp only
          have h0 : t0 * s0 x = -(t1 * s1 x) := eq_neg_of_add_eq_zero_left hp
          calc
            s0 x * t1⁻¹ * t0 = t1⁻¹ * (t0 * s0 x) := by ring
            _ = t1⁻¹ * (-(t1 * s1 x)) := by rw [h0]
            _ = -(t1⁻¹ * t1 * s1 x) := by ring
            _ = -s1 x := by rw [inv_mul_cancel₀ ht1, one_mul]
        · dsimp only
          rw [mul_assoc, inv_mul_cancel₀ ht1, mul_one]
      · have ht0 : t0 ≠ 0 := by
          intro h0
          rw [h0, zero_mul, zero_add] at hp
          have ht1 : t1 = 0 := (mul_eq_zero.mp hp).resolve_right hs1
          exact ht (Prod.ext h0 ht1)
        refine ⟨(-s1 x) * t0⁻¹, mul_ne_zero (neg_ne_zero.mpr hs1) (inv_ne_zero ht0), ?_, ?_⟩
        · dsimp only
          rw [mul_assoc, inv_mul_cancel₀ ht0, mul_one]
        · dsimp only
          have h1 : t1 * s1 x = -(t0 * s0 x) := eq_neg_of_add_eq_zero_right hp
          calc
            (-s1 x) * t0⁻¹ * t1 = -(t0⁻¹ * (t1 * s1 x)) := by ring
            _ = -(t0⁻¹ * (-(t0 * s0 x))) := by rw [h1]
            _ = t0⁻¹ * t0 * s0 x := by ring
            _ = s0 x := by rw [inv_mul_cancel₀ ht0, one_mul]
  · intro x ⟨h0, h1⟩ p
    obtain ⟨⟨⟨t0, t1⟩, ht⟩, rfl⟩ := Quotient.exists_rep p
    change t0 * s0 x + t1 * s1 x = 0
    rw [h0, h1, mul_zero, mul_zero, add_zero]

private lemma part2 (K X : Type) [Field K] (s0 s1 : X → K) :
    (∀ x : X, (s0 x = 0 ∧ s1 x = 0) → ∀ p : P1 K, inPencilGraph s0 s1 x p) ∧
    (∀ (x : X) (p1 p2 : P1 K),
      p1 ≠ p2 → inPencilGraph s0 s1 x p1 → inPencilGraph s0 s1 x p2 →
      s0 x = 0 ∧ s1 x = 0) := by
  refine ⟨(part1 K X s0 s1).2, ?_⟩
  intro x p1 p2 hne hp1 hp2
  by_contra hnb
  have hor : s0 x ≠ 0 ∨ s1 x ≠ 0 := by
    by_cases h0 : s0 x = 0
    · right; intro h1; exact hnb ⟨h0, h1⟩
    · exact Or.inl h0
  rcases (part1 K X s0 s1).1 x hor with ⟨p, _, huniq⟩
  exact hne ((huniq p1 hp1).trans (huniq p2 hp2).symm)

private lemma part3 (K V : Type) [Field K] [DecidableEq K] [Nonempty V]
    (s0x s1x : K) (ds0 ds1 : V → K) :
    ((s0x ≠ 0 ∨ s1x ≠ 0) →
      ∀ t0 t1 : K, (t0, t1) ≠ (0, 0) →
        pencilJacobianNonzero s0x s1x ds0 ds1 t0 t1) ∧
    ((s0x = 0 ∧ s1x = 0) →
      ((∀ t0 t1 : K, (t0, t1) ≠ (0, 0) →
          pencilJacobianNonzero s0x s1x ds0 ds1 t0 t1) ↔
        (∀ a b : K, (∀ v : V, a * ds0 v + b * ds1 v = 0) → a = 0 ∧ b = 0))) := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  constructor
  · intro hor t0 t1 _ hall
    rcases hor with hs0 | hs1
    · have h0 := hall v0 0 0
      have h1 := hall v0 1 0
      have : s0x = 0 := by
        calc
          s0x = (t0 * ds0 v0 + t1 * ds1 v0 + 1 * s0x + 0 * s1x) -
                (t0 * ds0 v0 + t1 * ds1 v0 + 0 * s0x + 0 * s1x) := by ring
          _ = 0 - 0 := by rw [h1, h0]
          _ = 0 := sub_self 0
      exact hs0 this
    · have h0 := hall v0 0 0
      have h1 := hall v0 0 1
      have : s1x = 0 := by
        calc
          s1x = (t0 * ds0 v0 + t1 * ds1 v0 + 0 * s0x + 1 * s1x) -
                (t0 * ds0 v0 + t1 * ds1 v0 + 0 * s0x + 0 * s1x) := by ring
          _ = 0 - 0 := by rw [h1, h0]
          _ = 0 := sub_self 0
      exact hs1 this
  · rintro ⟨rfl, rfl⟩
    constructor
    · intro h a b hab
      by_contra hne
      have hpair : (a, b) ≠ (0, 0) := fun hp => hne (Prod.mk.inj hp)
      apply h a b hpair
      intro v u0 u1
      rw [mul_zero, mul_zero, add_zero, add_zero]
      exact hab v
    · intro h t0 t1 hpair hall
      have h0 : t0 = 0 ∧ t1 = 0 := h t0 t1 (fun v => by
        have hv := hall v 0 0
        simpa using hv)
      exact hpair (Prod.ext h0.1 h0.2)

private noncomputable def p1EquivOption (K : Type) [Field K] [DecidableEq K] :
    P1 K ≃ Option K :=
  { toFun := fun p =>
      Quotient.liftOn p
        (fun t => if t.1.2 = 0 then none else some (t.1.1 * t.1.2⁻¹))
        (by
          rintro ⟨⟨u0, u1⟩, hu⟩ ⟨⟨v0, v1⟩, hv⟩ ⟨c, hc, h0, h1⟩
          dsimp only at h0 h1 ⊢
          by_cases hu1 : u1 = 0
          · have hv1 : v1 = 0 := by rw [← h1, hu1, mul_zero]
            simp [hu1, hv1]
          · have hv1 : v1 ≠ 0 := by rw [← h1]; exact mul_ne_zero hc hu1
            simp only [hu1, hv1, ↓reduceIte, Option.some.injEq]
            rw [← h0, ← h1, mul_inv, mul_comm c⁻¹ u1⁻¹]
            calc
              u0 * u1⁻¹ = (c * c⁻¹) * (u0 * u1⁻¹) := by rw [mul_inv_cancel₀ hc, one_mul]
              _ = c * u0 * (u1⁻¹ * c⁻¹) := by ring)
    invFun := fun o =>
      match o with
      | none => Quotient.mk (p1Setoid K) ⟨(1, 0), by simp⟩
      | some a => Quotient.mk (p1Setoid K) ⟨(a, 1), by simp⟩
    left_inv := fun p => by
      obtain ⟨⟨⟨t0, t1⟩, ht⟩, rfl⟩ := Quotient.exists_rep p
      dsimp only
      by_cases ht1 : t1 = 0
      · simp only [Quotient.liftOn_mk, ht1, ↓reduceIte]
        apply Quotient.sound
        have ht0 : t0 ≠ 0 := fun h0 => ht (Prod.ext h0 ht1)
        refine ⟨t0, ht0, ?_, ?_⟩ <;> simp [ht1]
      · simp only [Quotient.liftOn_mk, ht1, ↓reduceIte]
        apply Quotient.sound
        refine ⟨t1, ht1, ?_, ?_⟩
        · dsimp only; rw [mul_comm, mul_assoc, inv_mul_cancel₀ ht1, mul_one]
        · simp
    right_inv := fun o => by
      cases o with
      | none => simp [Quotient.liftOn_mk]
      | some a => simp [Quotient.liftOn_mk] }

private lemma part4 (K X : Type) [Field K] [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
    (s0 s1 : X → K) :
    ∃ (instP1 : Fintype (P1 K))
      (instD : Fintype (PencilGraph s0 s1))
      (instB : Fintype (BaseLocus s0 s1)),
      @Fintype.card (P1 K) instP1 = Fintype.card K + 1 ∧
      @Fintype.card (PencilGraph s0 s1) instD =
        Fintype.card X + Fintype.card K * @Fintype.card (BaseLocus s0 s1) instB := by
  classical
  let eP1 : P1 K ≃ Option K := p1EquivOption K
  let instP1 : Fintype (P1 K) := Fintype.ofEquiv (Option K) eP1.symm
  let instB : Fintype (BaseLocus s0 s1) := inferInstance
  let NonBase := { x : X // ¬(s0 x = 0 ∧ s1 x = 0) }
  have huniq : ∀ x : NonBase, ∃! p : P1 K, inPencilGraph s0 s1 x.1 p := by
    intro ⟨x, hx⟩
    have hor : s0 x ≠ 0 ∨ s1 x ≠ 0 := by
      by_cases h0 : s0 x = 0
      · right; intro h1; exact hx ⟨h0, h1⟩
      · exact Or.inl h0
    exact (part1 K X s0 s1).1 x hor
  let eD : PencilGraph s0 s1 ≃ NonBase ⊕ (BaseLocus s0 s1 × P1 K) :=
    { toFun := fun ⟨⟨x, p⟩, hp⟩ =>
        if h : s0 x = 0 ∧ s1 x = 0 then Sum.inr (⟨x, h⟩, p)
        else Sum.inl ⟨x, h⟩
      invFun := fun z =>
        match z with
        | Sum.inl x => ⟨(x.1, (huniq x).choose), (huniq x).choose_spec.1⟩
        | Sum.inr (⟨x, hx⟩, p) => ⟨(x, p), (part1 K X s0 s1).2 x hx p⟩
      left_inv := fun ⟨⟨x, p⟩, hp⟩ => by
        dsimp only
        by_cases h : s0 x = 0 ∧ s1 x = 0
        · simp [h]
        · simp only [dif_neg h]
          apply Subtype.ext
          dsimp only
          exact Prod.ext rfl ((huniq ⟨x, h⟩).choose_spec.2 p hp).symm
      right_inv := fun z => by
        cases z with
        | inl x => simp [x.2]
        | inr xp =>
          rcases xp with ⟨⟨x, hx⟩, p⟩
          simp [hx] }
  let instD : Fintype (PencilGraph s0 s1) :=
    @Fintype.ofEquiv _ _ (@instFintypeSum _ _ _ (@instFintypeProd _ _ instB instP1)) eD.symm
  refine ⟨instP1, instD, instB, ?_, ?_⟩
  · have h1 : @Fintype.card (P1 K) instP1 = Fintype.card (Option K) :=
      Fintype.card_congr eP1
    rw [h1, Fintype.card_option]
  · have hP1 : @Fintype.card (P1 K) instP1 = Fintype.card K + 1 := by
      have h1 : @Fintype.card (P1 K) instP1 = Fintype.card (Option K) :=
        Fintype.card_congr eP1
      rw [h1, Fintype.card_option]
    have hD : @Fintype.card (PencilGraph s0 s1) instD =
        Fintype.card NonBase + @Fintype.card (BaseLocus s0 s1) instB * @Fintype.card (P1 K) instP1 := by
      have h1 : @Fintype.card (PencilGraph s0 s1) instD =
          @Fintype.card (NonBase ⊕ (BaseLocus s0 s1 × P1 K))
            (@instFintypeSum _ _ _ (@instFintypeProd _ _ instB instP1)) :=
        Fintype.card_congr eD
      rw [h1, Fintype.card_sum, Fintype.card_prod]
    have hX : Fintype.card NonBase + @Fintype.card (BaseLocus s0 s1) instB = Fintype.card X := by
      have hsum := Fintype.card_subtype_compl (fun x : X => s0 x = 0 ∧ s1 x = 0)
      change Fintype.card NonBase = Fintype.card X - @Fintype.card (BaseLocus s0 s1) instB at hsum
      have hle : @Fintype.card (BaseLocus s0 s1) instB ≤ Fintype.card X :=
        Fintype.card_subtype_le _
      omega
    rw [hD, hP1]
    have hring : Fintype.card NonBase + @Fintype.card (BaseLocus s0 s1) instB * (Fintype.card K + 1) =
        (Fintype.card NonBase + @Fintype.card (BaseLocus s0 s1) instB) +
          Fintype.card K * @Fintype.card (BaseLocus s0 s1) instB := by ring
    rw [hring, hX]

end OMA.S_mo_175779_Proof

theorem OMA.solution : type_of% @OMA.S_mo_175779.main :=
  ⟨OMA.S_mo_175779_Proof.part1,
   OMA.S_mo_175779_Proof.part2,
   OMA.S_mo_175779_Proof.part3,
   OMA.S_mo_175779_Proof.part4⟩
