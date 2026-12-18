import OMAStatements.S_mo_420403

open OMA.S_mo_420403

namespace OMA.P_mo_420403

private lemma add_add_add_comm_z {Z : Type} [AddCommGroup Z] (a b c d : Z) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, add_assoc, ← add_assoc b c d, add_comm b c, add_assoc c b d]

private lemma add_sub_cancel_r {Z : Type} [AddCommGroup Z] (a b : Z) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

private lemma sub_self_eq_zero {Z : Type} [AddCommGroup Z] (a : Z) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

private lemma neg_add_eq {Z : Type} [AddCommGroup Z] (a b : Z) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b),
      add_neg_cancel, add_zero, add_neg_cancel]
  have h2 := congrArg (fun x => -(a + b) + x) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

private lemma neg_neg_eq {Z : Type} [AddCommGroup Z] (a : Z) : -(-a) = a := by
  have h : -a + a = 0 := neg_add_cancel a
  have h2 := congrArg (fun x => -(-a) + x) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

private lemma neg_sub_eq {Z : Type} [AddCommGroup Z] (a b : Z) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add_eq, neg_neg_eq, add_comm, ← sub_eq_add_neg]

private lemma eq_sub_of_add_eq {Z : Type} [AddCommGroup Z] {a b c : Z} (h : a + b = c) :
    a = c - b := by
  rw [← h, add_sub_cancel_r]

private lemma sub_eq_zero_of_eq {Z : Type} [AddCommGroup Z] {a b : Z} (h : a = b) : a - b = 0 := by
  rw [h, sub_self_eq_zero]

private lemma mul_right_cancel_g {G : Type} [Group G] {a b c : G} (h : a * c = b * c) : a = b := by
  have h2 := congrArg (fun x => x * c⁻¹) h
  rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_one] at h2
  exact h2

private lemma central_map_zero {Z G : Type} [AddCommGroup Z] [Group G] {ι : Z → G}
    (hι : IsCentralKernel ι) : ι 0 = 1 := by
  have h : ι 0 * ι 0 = 1 * ι 0 := by
    rw [← hι.1 0 0, add_zero, one_mul]
  exact mul_right_cancel_g h

private lemma central_map_neg {Z G : Type} [AddCommGroup Z] [Group G] {ι : Z → G}
    (hι : IsCentralKernel ι) (z : Z) : ι (-z) = (ι z)⁻¹ := by
  have h : ι (-z) * ι z = (ι z)⁻¹ * ι z := by
    rw [← hι.1 (-z) z, neg_add_cancel, central_map_zero hι, inv_mul_cancel]
  exact mul_right_cancel_g h

private lemma cechDiff2_eq_zero_of_obstruction {I Z G : Type} [AddCommGroup Z] [Group G]
    {ι : Z → G} {g : I → I → G} {α : I → I → I → Z}
    (hι : IsCentralKernel ι) (hobs : HasLiftingObstruction ι g α) (i j k l : I) :
    cechDiff2 α i j k l = 0 := by
  have h1 : (g i j * g j k) * g k l = ι (α i j k + α i k l) * g i l := by
    rw [hobs i j k, mul_assoc, hobs i k l, ← mul_assoc, ← hι.1]
  have h2 : g i j * (g j k * g k l) = ι (α j k l + α i j l) * g i l := by
    rw [hobs j k l, ← mul_assoc, ← hι.2.2 (α j k l) (g i j), mul_assoc, hobs i j l,
      ← mul_assoc, ← hι.1]
  rw [mul_assoc] at h1
  have h3 : ι (α i j k + α i k l) = ι (α j k l + α i j l) :=
    mul_right_cancel_g (h1.symm.trans h2)
  have h4 : α i j k + α i k l = α j k l + α i j l := hι.2.1 _ _ h3
  unfold cechDiff2
  rw [sub_eq_add_neg, sub_eq_add_neg]
  have hre : α j k l + -α i k l + α i j l + -α i j k =
      (α j k l + α i j l) + -(α i j k + α i k l) := by
    rw [neg_add_eq, add_assoc (α j k l + -α i k l), add_add_add_comm_z,
      add_comm (-α i k l) (-α i j k)]
  rw [hre, ← h4, add_neg_cancel]

private lemma cechDiff2_cechDiff1_clean {I Z : Type} [AddCommGroup Z] (c : I → I → Z) (i j k l : I) :
    cechDiff2 (cechDiff1 c) i j k l = 0 := by
  unfold cechDiff2 cechDiff1
  -- (A - B + C) - (A - D + E) + (B - D + F) - (C - E + F) = 0
  have hgen : ∀ A B C D E F : Z,
      (A - B + C) - (A - D + E) + (B - D + F) - (C - E + F) = 0 := by
    intro A B C D E F
    simp only [sub_eq_add_neg, neg_add_eq, neg_neg_eq]
    have h1 : (A + -B + C) + (-A + D + -E) = (-B + D) + (C + -E) := by
      rw [add_add_add_comm_z (A + -B) C (-A + D) (-E), add_add_add_comm_z A (-B) (-A) D,
        add_neg_cancel, zero_add]
    have h2 : (B + -D + F) + (-C + E + -F) = (B + -D) + (-C + E) := by
      rw [add_assoc (B + -D) F, ← add_assoc F (-C + E) (-F), add_comm F (-C + E),
        add_assoc (-C + E) F (-F), add_neg_cancel, add_zero]
    rw [add_assoc (A + -B + C + (-A + D + -E)), h1, h2,
      add_add_add_comm_z (-B + D) (C + -E) (B + -D) (-C + E),
      add_add_add_comm_z (-B) D B (-D), neg_add_cancel, add_neg_cancel, add_zero, zero_add,
      add_add_add_comm_z C (-E) (-C) E, add_neg_cancel, neg_add_cancel, add_zero]
  exact hgen (c k l) (c j l) (c j k) (c i l) (c i k) (c i j)

theorem proof : type_of% @OMA.S_mo_420403.main := by
  intro I Z G₁ G₂ _ _ _ ι₁ ι₂ g h α β hι₁ hι₂ hobs₁ hobs₂
  refine ⟨⟨cechDiff2_eq_zero_of_obstruction hι₁ hobs₁,
           cechDiff2_eq_zero_of_obstruction hι₂ hobs₂,
           cechDiff2_cechDiff1_clean⟩, ?_, ?_, ?_, ?_⟩
  · -- (2) Shifting local lifts by c
    intro c
    have hshift : HasLiftingObstruction ι₁ (fun i j => ι₁ (c i j) * g i j)
        (fun i j k => α i j k + cechDiff1 c i j k) := by
      intro i j k
      have h1 : (ι₁ (c i j) * g i j) * (ι₁ (c j k) * g j k) =
          ι₁ (c i j + c j k + α i j k) * g i k := by
        rw [mul_assoc (ι₁ (c i j)) (g i j), ← mul_assoc (g i j) (ι₁ (c j k)),
          ← hι₁.2.2 (c j k) (g i j), mul_assoc (ι₁ (c j k)) (g i j),
          hobs₁ i j k, ← mul_assoc (ι₁ (c j k)) (ι₁ (α i j k)),
          ← mul_assoc (ι₁ (c i j)), ← mul_assoc (ι₁ (c i j)),
          ← hι₁.1, ← hι₁.1]
      have h2 : ι₁ (α i j k + cechDiff1 c i j k) * (ι₁ (c i k) * g i k) =
          ι₁ (c i j + c j k + α i j k) * g i k := by
        rw [← mul_assoc, ← hι₁.1]
        congr 2
        unfold cechDiff1
        rw [sub_eq_add_neg]
        rw [add_assoc (α i j k) (c j k + -c i k + c i j), add_assoc (c j k + -c i k),
          add_comm (c i j) (c i k), add_assoc (c j k) (-c i k) (c i k + c i j),
          ← add_assoc (-c i k) (c i k) (c i j), neg_add_cancel, zero_add,
          add_comm (α i j k), add_comm (c j k) (c i j)]
      exact h1.trans h2.symm
    refine ⟨hshift, ⟨c, fun i j k => ?_⟩⟩
    dsimp only
    rw [add_comm (α i j k), add_sub_cancel_r]
  · -- (3) Equivalence relation
    refine ⟨⟨fun _ _ => 0, fun i j k => ?_⟩, ?_, ?_⟩
    · unfold cechDiff1
      rw [sub_self_eq_zero, sub_self_eq_zero, zero_add]
    · rintro ⟨c, hc⟩
      refine ⟨fun i j => -c i j, fun i j k => ?_⟩
      rw [← neg_sub_eq, hc i j k]
      unfold cechDiff1
      simp only [sub_eq_add_neg, neg_add_eq, neg_neg_eq]
    · rintro γ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
      refine ⟨fun i j => c₁ i j + c₂ i j, fun i j k => ?_⟩
      have hsum : α i j k - γ i j k = (α i j k - β i j k) + (β i j k - γ i j k) := by
        simp only [sub_eq_add_neg]
        rw [add_assoc (α i j k) (-β i j k), ← add_assoc (-β i j k) (β i j k),
          neg_add_cancel, zero_add]
      rw [hsum, hc₁ i j k, hc₂ i j k]
      unfold cechDiff1
      simp only [sub_eq_add_neg, neg_add_eq]
      rw [add_add_add_comm_z (c₁ j k + -c₁ i k) (c₁ i j) (c₂ j k + -c₂ i k) (c₂ i j),
        add_add_add_comm_z (c₁ j k) (-c₁ i k) (c₂ j k) (-c₂ i k)]
  · -- (4) Spin-map equivalence for 2-torsion Z
    intro h2
    have hneg_eq : ∀ z : Z, -z = z := fun z => by
      have h := h2 z
      have h' := congrArg (fun x => -z + x) h
      rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h'
      exact h'.symm
    constructor
    · rintro ⟨ε, hε⟩
      refine ⟨ε, fun i j k => ?_⟩
      obtain ⟨d, hd₁, hd₂⟩ := hε i j k
      have hd_eq : d = β i j k := hι₂.2.1 _ _ (mul_right_cancel_g (hd₂.symm.trans (hobs₂ i j k)))
      subst hd_eq
      have h1 : (ι₁ (ε i j) * g i j) * (ι₁ (ε j k) * g j k) =
          ι₁ (ε i j + ε j k + α i j k) * g i k := by
        rw [mul_assoc (ι₁ (ε i j)) (g i j), ← mul_assoc (g i j) (ι₁ (ε j k)),
          ← hι₁.2.2 (ε j k) (g i j), mul_assoc (ι₁ (ε j k)) (g i j),
          hobs₁ i j k, ← mul_assoc (ι₁ (ε j k)) (ι₁ (α i j k)),
          ← mul_assoc (ι₁ (ε i j)), ← mul_assoc (ι₁ (ε i j)),
          ← hι₁.1, ← hι₁.1]
      have h2' : ι₁ (β i j k) * (ι₁ (ε i k) * g i k) = ι₁ (β i j k + ε i k) * g i k := by
        rw [← mul_assoc, ← hι₁.1]
      have heq : ε i j + ε j k + α i j k = β i j k + ε i k :=
        hι₁.2.1 _ _ (mul_right_cancel_g (h1.symm.trans (hd₁.trans h2')))
      unfold cechDiff1
      rw [sub_eq_add_neg, sub_eq_add_neg, hneg_eq, hneg_eq]
      have h3 := congrArg (fun x => x + (ε i j + ε j k + β i j k)) heq
      -- Simplify LHS = α i j k + β i j k, RHS = ε j k + ε i k + ε i j
      have hlhs : ε i j + ε j k + α i j k + (ε i j + ε j k + β i j k) = α i j k + β i j k := by
        rw [add_assoc (ε i j + ε j k) (α i j k), add_comm (α i j k) (ε i j + ε j k + β i j k),
          ← add_assoc (ε i j + ε j k) (ε i j + ε j k + β i j k),
          ← add_assoc (ε i j + ε j k) (ε i j + ε j k), h2, zero_add, add_comm (β i j k)]
      have hrhs : β i j k + ε i k + (ε i j + ε j k + β i j k) = ε j k + ε i k + ε i j := by
        rw [add_comm (ε i j + ε j k) (β i j k), ← add_assoc (β i j k + ε i k) (β i j k),
          add_comm (β i j k) (ε i k), add_assoc (ε i k) (β i j k) (β i j k),
          h2, add_zero, add_comm (ε i j) (ε j k), ← add_assoc, add_comm (ε i k) (ε j k)]
      rw [hlhs, hrhs] at h3
      exact h3
    · rintro ⟨ε, hε⟩
      refine ⟨ε, fun i j k => ⟨β i j k, ?_, hobs₂ i j k⟩⟩
      have h1 : (ι₁ (ε i j) * g i j) * (ι₁ (ε j k) * g j k) =
          ι₁ (ε i j + ε j k + α i j k) * g i k := by
        rw [mul_assoc (ι₁ (ε i j)) (g i j), ← mul_assoc (g i j) (ι₁ (ε j k)),
          ← hι₁.2.2 (ε j k) (g i j), mul_assoc (ι₁ (ε j k)) (g i j),
          hobs₁ i j k, ← mul_assoc (ι₁ (ε j k)) (ι₁ (α i j k)),
          ← mul_assoc (ι₁ (ε i j)), ← mul_assoc (ι₁ (ε i j)),
          ← hι₁.1, ← hι₁.1]
      rw [h1, ← mul_assoc, ← hι₁.1]
      congr 2
      have hα := hε i j k
      unfold cechDiff1 at hα
      rw [sub_eq_add_neg, sub_eq_add_neg, hneg_eq, hneg_eq] at hα
      have h3 := congrArg (fun x => x + (ε i j + ε j k + β i j k)) hα
      have hlhs : α i j k + β i j k + (ε i j + ε j k + β i j k) = ε i j + ε j k + α i j k := by
        rw [add_comm (ε i j + ε j k) (β i j k), ← add_assoc (α i j k + β i j k) (β i j k),
          add_assoc (α i j k) (β i j k) (β i j k), h2, add_zero, add_comm (α i j k)]
      have hrhs : ε j k + ε i k + ε i j + (ε i j + ε j k + β i j k) = β i j k + ε i k := by
        rw [add_assoc (ε j k) (ε i k) (ε i j), add_comm (ε j k) (ε i k + ε i j),
          add_assoc (ε i k) (ε i j) (ε j k), add_assoc (ε i k) (ε i j + ε j k),
          ← add_assoc (ε i j + ε j k) (ε i j + ε j k), h2, zero_add, add_comm (ε i k)]
      rw [hlhs, hrhs] at h3
      exact h3
  · -- (5) Special case β = 0
    intro h2
    have hneg_eq : ∀ z : Z, -z = z := fun z => by
      have h := h2 z
      have h' := congrArg (fun x => -z + x) h
      rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h'
      exact h'.symm
    constructor
    · rintro ⟨ε, hε⟩
      refine ⟨ε, fun i j k => ?_⟩
      have h1 : (ι₁ (ε i j) * g i j) * (ι₁ (ε j k) * g j k) =
          ι₁ (ε i j + ε j k + α i j k) * g i k := by
        rw [mul_assoc (ι₁ (ε i j)) (g i j), ← mul_assoc (g i j) (ι₁ (ε j k)),
          ← hι₁.2.2 (ε j k) (g i j), mul_assoc (ι₁ (ε j k)) (g i j),
          hobs₁ i j k, ← mul_assoc (ι₁ (ε j k)) (ι₁ (α i j k)),
          ← mul_assoc (ι₁ (ε i j)), ← mul_assoc (ι₁ (ε i j)),
          ← hι₁.1, ← hι₁.1]
      have heq : ε i j + ε j k + α i j k = ε i k :=
        hι₁.2.1 _ _ (mul_right_cancel_g (h1.symm.trans (hε i j k)))
      unfold cechDiff1
      rw [sub_eq_add_neg, sub_eq_add_neg, hneg_eq, hneg_eq, add_zero]
      have h3 := congrArg (fun x => x + (ε i j + ε j k)) heq
      rw [add_assoc (ε i j + ε j k) (α i j k), add_comm (α i j k) (ε i j + ε j k),
        ← add_assoc (ε i j + ε j k) (ε i j + ε j k), h2, zero_add] at h3
      rw [h3, add_comm (ε i j) (ε j k), ← add_assoc, add_comm (ε i k) (ε j k)]
    · rintro ⟨ε, hε⟩
      refine ⟨ε, fun i j k => ?_⟩
      have h1 : (ι₁ (ε i j) * g i j) * (ι₁ (ε j k) * g j k) =
          ι₁ (ε i j + ε j k + α i j k) * g i k := by
        rw [mul_assoc (ι₁ (ε i j)) (g i j), ← mul_assoc (g i j) (ι₁ (ε j k)),
          ← hι₁.2.2 (ε j k) (g i j), mul_assoc (ι₁ (ε j k)) (g i j),
          hobs₁ i j k, ← mul_assoc (ι₁ (ε j k)) (ι₁ (α i j k)),
          ← mul_assoc (ι₁ (ε i j)), ← mul_assoc (ι₁ (ε i j)),
          ← hι₁.1, ← hι₁.1]
      rw [h1]
      congr 2
      have hα := hε i j k
      unfold cechDiff1 at hα
      rw [sub_eq_add_neg, sub_eq_add_neg, hneg_eq, hneg_eq, add_zero] at hα
      rw [hα, add_assoc (ε j k) (ε i k) (ε i j), add_comm (ε j k) (ε i k + ε i j),
        add_assoc (ε i k) (ε i j) (ε j k), add_comm (ε i j + ε j k) (ε i k + (ε i j + ε j k)),
        add_assoc (ε i k) (ε i j + ε j k), h2, add_zero]

end OMA.P_mo_420403

theorem OMA.solution : type_of% @OMA.S_mo_420403.main :=
  OMA.P_mo_420403.proof
