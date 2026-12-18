import OMAStatements.S_mo_245414
import Mathlib
-- Credit: @pankajarm

namespace OMA.X245414

open OMA.S_mo_245414

theorem lAct_mul {G : Type} [Group G] (P : SubgroupData G) (g h : G) (x : CosetSpace P) :
    lAct g (lAct h x) = lAct (g * h) x := by
  revert x; refine Quot.ind ?_; intro y
  show qCoset P (g * (h * y)) = qCoset P (g * h * y)
  rw [mul_assoc]

theorem lAct_one {G : Type} [Group G] (P : SubgroupData G) (x : CosetSpace P) :
    lAct 1 x = x := by
  revert x; refine Quot.ind ?_; intro y
  show qCoset P (1 * y) = Quot.mk _ y
  rw [one_mul]; rfl

theorem bstable_iff {G : Type} [Group G] (B P : SubgroupData G) (X : CosetSpace P → Prop)
    (hX : BStable B P X) (b : G) (hb : B.mem b) (x : CosetSpace P) :
    X (lAct b x) ↔ X x := by
  constructor
  · intro h
    have := hX b⁻¹ (B.inv_mem hb) _ h
    rwa [lAct_mul, inv_mul_cancel, lAct_one] at this
  · intro h; exact hX b hb x h

theorem tripleA {G : Type} [Group G] (B P : SubgroupData G)
      (X1 X2 X3 : CosetSpace P → Prop) (h1 : BStable B P X1) (h2 : BStable B P X2)
      (h3 : BStable B P X3) (g1 g2 g3 h b1 b2 b3 : G)
      (hb1 : B.mem b1) (hb2 : B.mem b2) (hb3 : B.mem b3) :
      ∀ x : CosetSpace P,
        TripleInter X1 X2 X3 (h * g1 * b1) (h * g2 * b2) (h * g3 * b3) (lAct h x) ↔
          TripleInter X1 X2 X3 g1 g2 g3 x := by
  have key : ∀ (X : CosetSpace P → Prop), BStable B P X → ∀ g b : G, B.mem b →
      ∀ x, X (lAct (h * g * b)⁻¹ (lAct h x)) ↔ X (lAct g⁻¹ x) := by
    intro X hX g b hb x
    rw [lAct_mul]
    have e : (h * g * b)⁻¹ * h = b⁻¹ * g⁻¹ := by group
    rw [e, ← lAct_mul]
    exact bstable_iff B P X hX _ (B.inv_mem hb) _
  intro x
  unfold TripleInter
  rw [key X1 h1 g1 b1 hb1, key X2 h2 g2 b2 hb2, key X3 h3 g3 b3 hb3]

theorem genNE {G : Type} [Group G] (P : SubgroupData G)
    (X1 X2 X3 : CosetSpace P → Prop) (g1 g2 g3 k1 k2 k3 hh : G)
    (H : ∀ x : CosetSpace P,
      TripleInter X1 X2 X3 k1 k2 k3 (lAct hh x) ↔ TripleInter X1 X2 X3 g1 g2 g3 x) :
    (NonEmptyLocus X1 X2 X3 k1 k2 k3 ↔ NonEmptyLocus X1 X2 X3 g1 g2 g3) := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨lAct hh⁻¹ y, ?_⟩
    rw [← H, lAct_mul, mul_inv_cancel, lAct_one]; exact hy
  · rintro ⟨y, hy⟩
    exact ⟨lAct hh y, (H y).2 hy⟩

theorem part1 {G : Type} [Group G] (B P : SubgroupData G)
      (X1 X2 X3 : CosetSpace P → Prop) (h1 : BStable B P X1) (h2 : BStable B P X2)
      (h3 : BStable B P X3) (g1 g2 g3 h b1 b2 b3 : G)
      (hb1 : B.mem b1) (hb2 : B.mem b2) (hb3 : B.mem b3) :
      (∀ x : CosetSpace P,
        TripleInter X1 X2 X3 (h * g1 * b1) (h * g2 * b2) (h * g3 * b3) (lAct h x) ↔
          TripleInter X1 X2 X3 g1 g2 g3 x) ∧
      (NonEmptyLocus X1 X2 X3 (h * g1 * b1) (h * g2 * b2) (h * g3 * b3) ↔
        NonEmptyLocus X1 X2 X3 g1 g2 g3) ∧
      (NonEmptyLocus X1 X2 X3 g1 g2 g3 ↔
        NonEmptyLocus X1 X2 X3 1 (g1⁻¹ * g2) (g1⁻¹ * g3)) := by
  have A := tripleA B P X1 X2 X3 h1 h2 h3 g1 g2 g3 h b1 b2 b3 hb1 hb2 hb3
  refine ⟨A, genNE P X1 X2 X3 g1 g2 g3 _ _ _ h A, ?_⟩
  have A' := tripleA B P X1 X2 X3 h1 h2 h3 g1 g2 g3 g1⁻¹ 1 1 1 B.one_mem B.one_mem B.one_mem
  simp only [mul_one] at A'
  rw [inv_mul_cancel] at A'
  exact (genNE P X1 X2 X3 g1 g2 g3 _ _ _ g1⁻¹ A').symm

theorem part2 {G : Type} [Group G] (P : SubgroupData G)
      (X1 X2 X3 : CosetSpace P → Prop) :
      (∀ g1 g2 g3 : G,
        NonEmptyLocus X1 X2 X3 g1 g2 g3 ↔ IncidenceImage X1 X2 X3 g1 g2 g3) ∧
      ((∃ x1, X1 x1) → (∃ x2, X2 x2) → (∃ x3, X3 x3) →
        ∃ g1 g2 g3 : G, NonEmptyLocus X1 X2 X3 g1 g2 g3) := by
  refine ⟨fun g1 g2 g3 => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, hx⟩
    revert x; refine Quot.ind ?_; intro y
    rintro ⟨e1, e2, e3⟩
    refine ⟨y, g1⁻¹ * y, g2⁻¹ * y, g3⁻¹ * y, e1, e2, e3, ?_, ?_, ?_⟩ <;> group
  · rintro ⟨x, y1, y2, y3, e1, e2, e3, rfl, rfl, rfl⟩
    refine ⟨qCoset P x, ?_, ?_, ?_⟩
    · show X1 (qCoset P ((x * y1⁻¹)⁻¹ * x))
      rwa [show (x * y1⁻¹)⁻¹ * x = y1 by group]
    · show X2 (qCoset P ((x * y2⁻¹)⁻¹ * x))
      rwa [show (x * y2⁻¹)⁻¹ * x = y2 by group]
    · show X3 (qCoset P ((x * y3⁻¹)⁻¹ * x))
      rwa [show (x * y3⁻¹)⁻¹ * x = y3 by group]
  · rintro ⟨x1, hx1⟩ ⟨x2, hx2⟩ ⟨x3, hx3⟩
    revert hx1 hx2 hx3
    revert x1 x2 x3
    refine Quot.ind ?_; intro y1
    refine Quot.ind ?_; intro y2
    refine Quot.ind ?_; intro y3 h1 h2 h3
    refine ⟨y1⁻¹, y2⁻¹, y3⁻¹, qCoset P 1, ?_, ?_, ?_⟩
    · show X1 (qCoset P (y1⁻¹⁻¹ * 1)); rwa [inv_inv, mul_one]
    · show X2 (qCoset P (y2⁻¹⁻¹ * 1)); rwa [inv_inv, mul_one]
    · show X3 (qCoset P (y3⁻¹⁻¹ * 1)); rwa [inv_inv, mul_one]

theorem part3 {G W : Type} [Group G] (P : SubgroupData G) (D : BruhatDecomp P W)
      (w1 w2 w3 : W) (g1 g2 g3 : G) (x : CosetSpace P) :
      TripleInter (schubertVar D w1) (schubertVar D w2) (schubertVar D w3) g1 g2 g3 x →
      ∃ v1 v2 v3 : W,
        D.le v1 w1 ∧ D.le v2 w2 ∧ D.le v3 w3 ∧
        TripleInter (D.cell v1) (D.cell v2) (D.cell v3) g1 g2 g3 x ∧
        ∀ u1 u2 u3 : W,
          TripleInter (D.cell u1) (D.cell u2) (D.cell u3) g1 g2 g3 x →
          u1 = v1 ∧ u2 = v2 ∧ u3 = v3 := by
  rintro ⟨⟨v1, l1, c1⟩, ⟨v2, l2, c2⟩, ⟨v3, l3, c3⟩⟩
  refine ⟨v1, v2, v3, l1, l2, l3, ⟨c1, c2, c3⟩, ?_⟩
  rintro u1 u2 u3 ⟨d1, d2, d3⟩
  exact ⟨D.cell_disjoint d1 c1, D.cell_disjoint d2 c2, D.cell_disjoint d3 c3⟩

def idGL (K : Type) [Field K] : GL3 K where
  toFun := fun v => v
  invFun := fun v => v
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_zero := rfl
  map_smul := fun _ _ => rfl
  map_add := fun _ _ => rfl

def swXZ (K : Type) [Field K] : GL3 K where
  toFun := fun v => (v.2.2, v.2.1, v.1)
  invFun := fun v => (v.2.2, v.2.1, v.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_zero := rfl
  map_smul := fun _ _ => rfl
  map_add := fun _ _ => rfl

def swYZ (K : Type) [Field K] : GL3 K where
  toFun := fun v => (v.1, v.2.2, v.2.1)
  invFun := fun v => (v.1, v.2.2, v.2.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_zero := rfl
  map_smul := fun _ _ => rfl
  map_add := fun _ _ => rfl

def firstZero (K : Type) [Field K] : ProjPlane K → Prop :=
  Quot.lift (fun v => v.1.1 = 0) fun u v ⟨c, hc, h1, _, _⟩ =>
    propext ⟨fun hu => by rw [h1, hu, mul_zero], fun hv => by
      rw [hv] at h1
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact absurd h hc
      · exact h⟩

theorem part4 (K : Type) [Field K] :
      (∃ g1 g2 g3 : GL3 K, ∀ p : ProjPlane K, ¬ lineTripleInter g1 g2 g3 p) ∧
      (∃ g1 g2 g3 : GL3 K, ∃ p0 : ProjPlane K,
        lineTripleInter g1 g2 g3 p0 ∧ ∀ p : ProjPlane K, lineTripleInter g1 g2 g3 p → p = p0) ∧
      (∃ g1 g2 g3 : GL3 K, ∃ p1 p2 : ProjPlane K,
        p1 ≠ p2 ∧ lineTripleInter g1 g2 g3 p1 ∧ lineTripleInter g1 g2 g3 p2 ∧
        ∀ p : ProjPlane K, lineTripleInter g1 g2 g3 p ↔ schubertLine K p) := by
  refine ⟨⟨idGL K, swXZ K, swYZ K, ?_⟩, ⟨idGL K, swXZ K, idGL K, ?_⟩,
    ⟨idGL K, idGL K, idGL K, ?_⟩⟩
  · refine Quot.ind ?_; intro v
    rintro ⟨h1, h2, h3⟩
    change v.1.2.2 = 0 at h1
    change v.1.1 = 0 at h2
    change v.1.2.1 = 0 at h3
    rcases v with ⟨⟨a, b, c⟩, hv⟩
    simp only at h1 h2 h3
    subst h1 h2 h3
    exact hv rfl
  · have hne : ((0 : K), (1 : K), (0 : K)) ≠ (0, 0, 0) := by
      intro h; simp at h
    refine ⟨mkP2 ⟨(0, 1, 0), hne⟩, ⟨rfl, rfl, rfl⟩, fun p => ?_⟩
    revert p; refine Quot.ind ?_; intro v
    rintro ⟨h1, h2, _⟩
    change v.1.2.2 = 0 at h1
    change v.1.1 = 0 at h2
    rcases v with ⟨⟨a, b, c⟩, hv⟩
    simp only at h1 h2
    subst h1 h2
    have hb : b ≠ 0 := by
      intro hb; subst hb; exact hv rfl
    symm
    apply Quot.sound
    refine ⟨b, hb, ?_, ?_, ?_⟩ <;> simp
  · have hne1 : ((1 : K), (0 : K), (0 : K)) ≠ (0, 0, 0) := by
      intro h; simp at h
    have hne2 : ((0 : K), (1 : K), (0 : K)) ≠ (0, 0, 0) := by
      intro h; simp at h
    refine ⟨mkP2 ⟨(1, 0, 0), hne1⟩, mkP2 ⟨(0, 1, 0), hne2⟩, ?_, ⟨rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl⟩, ?_⟩
    · intro h
      have := congrArg (firstZero K) h
      change ((1 : K) = 0) = ((0 : K) = 0) at this
      simp at this
    · refine Quot.ind ?_; intro v
      exact ⟨fun h => h.1, fun h => ⟨h, h, h⟩⟩

end OMA.X245414

theorem OMA.solution : type_of% @OMA.S_mo_245414.main :=
  ⟨fun B P X1 X2 X3 h1 h2 h3 g1 g2 g3 h b1 b2 b3 hb1 hb2 hb3 =>
      OMA.X245414.part1 B P X1 X2 X3 h1 h2 h3 g1 g2 g3 h b1 b2 b3 hb1 hb2 hb3,
    fun P X1 X2 X3 => OMA.X245414.part2 P X1 X2 X3,
    fun P D w1 w2 w3 g1 g2 g3 x => OMA.X245414.part3 P D w1 w2 w3 g1 g2 g3 x,
    fun K _ => OMA.X245414.part4 K⟩
