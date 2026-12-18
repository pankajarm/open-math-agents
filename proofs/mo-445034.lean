import OMAStatements.S_mo_445034
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace OMA.S_mo_445034.Proof

/-! ### Explicit 15-point integer trefoil configuration -/

private def trefoilP : Fin 15 → Pt3
  | ⟨0, _⟩  => ⟨91, -111, -75⟩
  | ⟨1, _⟩  => ⟨289, 24, -85⟩
  | ⟨2, _⟩  => ⟨273, 225, 21⟩
  | ⟨3, _⟩  => ⟨63, 278, 126⟩
  | ⟨4, _⟩  => ⟨-98, 115, 118⟩
  | ⟨5, _⟩  => ⟨-142, -23, -75⟩
  | ⟨6, _⟩  => ⟨-124, -262, -85⟩
  | ⟨7, _⟩  => ⟨58, -349, 21⟩
  | ⟨8, _⟩  => ⟨209, -194, 126⟩
  | ⟨9, _⟩  => ⟨148, 28, 118⟩
  | ⟨10, _⟩ => ⟨51, 135, -75⟩
  | ⟨11, _⟩ => ⟨-165, 238, -85⟩
  | ⟨12, _⟩ => ⟨-331, 124, 21⟩
  | ⟨13, _⟩ => ⟨-272, -84, 126⟩
  | ⟨14, _⟩ => ⟨-50, -142, 118⟩

private lemma trefoilP_nn :
    ∀ i j : Fin 15, j ≠ i → j ≠ cycNext i → j ≠ cycPrev i →
      distSq (trefoilP i) (trefoilP (cycNext i)) < distSq (trefoilP i) (trefoilP j) ∧
      distSq (trefoilP i) (trefoilP (cycPrev i)) < distSq (trefoilP i) (trefoilP j) := by
  decide

private lemma trefoilP_realizes : Realizes3ArcTrefoil trefoilP := by
  have h0 : transverseOverXY (trefoilP 13) (trefoilP (cycNext 13))
      (trefoilP 5) (trefoilP (cycNext 5)) := by
    dsimp only [transverseOverXY]; decide
  have h1 : transverseOverXY (trefoilP 3) (trefoilP (cycNext 3))
      (trefoilP 10) (trefoilP (cycNext 10)) := by
    dsimp only [transverseOverXY]; decide
  have h2 : transverseOverXY (trefoilP 8) (trefoilP (cycNext 8))
      (trefoilP 0) (trefoilP (cycNext 0)) := by
    dsimp only [transverseOverXY]; decide
  have hcross : ∀ i j : Fin 15, nonAdjEdge i j →
      closedSegIntersectXY (trefoilP i) (trefoilP (cycNext i))
        (trefoilP j) (trefoilP (cycNext j)) →
      (i = 13 ∧ j = 5) ∨ (i = 5 ∧ j = 13) ∨
      (i = 3 ∧ j = 10) ∨ (i = 10 ∧ j = 3) ∨
      (i = 8 ∧ j = 0) ∨ (i = 0 ∧ j = 8) := by
    dsimp only [nonAdjEdge, closedSegIntersectXY, onSegXY]; decide
  refine ⟨?_, ⟨13, by decide⟩, ⟨3, by decide⟩, ⟨8, by decide⟩,
    ⟨0, by decide⟩, ⟨5, by decide⟩, ⟨10, by decide⟩, ?_⟩
  · refine ⟨by decide, by dsimp only [onSegXY]; decide, ?_⟩
    intro i j hna hint
    rcases hcross i j hna hint with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h0
    · exact Or.inr h0
    · exact Or.inl h1
    · exact Or.inr h1
    · exact Or.inl h2
    · exact Or.inr h2
  · refine ⟨by decide, by decide, by decide, by decide, by decide,
      h0, h1, h2, hcross, ?_⟩
    refine ⟨fun i => i, by dsimp only [IsFox3Coloring]; decide, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩

/-! ### `OrderedWeight` sum helpers and `IsUniqueShortestTour` -/

private def weightAddCommMonoid (W : OrderedWeight) : AddCommMonoid W.α :=
  { zero := W.zero
    add := W.add
    add_assoc := W.add_assoc
    zero_add := W.zero_add
    add_zero := fun a => (W.add_comm a W.zero).trans (W.zero_add a)
    add_comm := W.add_comm
    nsmul := fun n a => Nat.rec W.zero (fun _ acc => W.add acc a) n
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl }

private lemma sumFinAux_eq_sum (W : OrderedWeight) :
    ∀ (k n : ℕ) (h : k ≤ n) (f : Fin n → W.α),
      sumFinAux W k n h f =
        @Finset.sum (Fin k) W.α (weightAddCommMonoid W) Finset.univ
          (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩)
  | 0, _, _, _ => rfl
  | k + 1, n, h, f => by
    letI : AddCommMonoid W.α := weightAddCommMonoid W
    simp only [sumFinAux, Fin.sum_univ_castSucc]
    rw [sumFinAux_eq_sum W k n (Nat.le_of_succ_le h) f]
    rfl

private lemma sumFinAux_perm (W : OrderedWeight) {n : ℕ} (π : Perm n) (f : Fin n → W.α) :
    sumFinAux W n n (Nat.le_refl n) (fun k => f (π.toFun k)) =
    sumFinAux W n n (Nat.le_refl n) f := by
  letI : AddCommMonoid W.α := weightAddCommMonoid W
  rw [sumFinAux_eq_sum, sumFinAux_eq_sum]
  let e : Fin n ≃ Fin n :=
    { toFun := π.toFun
      invFun := π.invFun
      left_inv := π.left_inv
      right_inv := π.right_inv }
  exact Equiv.sum_comp e f

private lemma sumFinAux_add (W : OrderedWeight) :
    ∀ (k n : ℕ) (h : k ≤ n) (f g : Fin n → W.α),
      W.add (sumFinAux W k n h f) (sumFinAux W k n h g) =
      sumFinAux W k n h (fun i => W.add (f i) (g i))
  | 0, _, _, _, _ => W.zero_add W.zero
  | k + 1, n, h, f, g => by
    letI : AddCommMonoid W.α := weightAddCommMonoid W
    simp only [sumFinAux]
    rw [← sumFinAux_add W k n (Nat.le_of_succ_le h) f g]
    change (sumFinAux W k n _ f + f ⟨k, h⟩) + (sumFinAux W k n _ g + g ⟨k, h⟩) =
      (sumFinAux W k n _ f + sumFinAux W k n _ g) + (f ⟨k, h⟩ + g ⟨k, h⟩)
    abel

private lemma sumFinAux_le (W : OrderedWeight) :
    ∀ (k n : ℕ) (h : k ≤ n) (f g : Fin n → W.α),
      (∀ i : Fin n, W.le (f i) (g i)) →
      W.le (sumFinAux W k n h f) (sumFinAux W k n h g)
  | 0, _, _, _, _, _ => W.le_refl W.zero
  | k + 1, n, h, f, g, hfg =>
    W.add_le_add _ _ _ _
      (sumFinAux_le W k n (Nat.le_of_succ_le h) f g hfg)
      (hfg ⟨k, h⟩)

private lemma sumFinAux_lt (W : OrderedWeight) :
    ∀ (k n : ℕ) (h : k ≤ n) (f g : Fin n → W.α),
      (∀ i : Fin n, W.le (f i) (g i)) →
      (∃ i : Fin n, i.val < k ∧ W.lt (f i) (g i)) →
      W.lt (sumFinAux W k n h f) (sumFinAux W k n h g)
  | 0, _, _, _, _, _, ⟨_, hi, _⟩ => by omega
  | k + 1, n, h, f, g, hfg, ⟨i, hi, hlt⟩ => by
    by_cases hik : i.val < k
    · exact W.lt_of_lt_of_le _ _ _
        (W.add_lt_add_right _ _ _ (sumFinAux_lt W k n (Nat.le_of_succ_le h) f g hfg ⟨i, hik, hlt⟩))
        (W.add_le_add _ _ _ _ (W.le_refl _) (hfg ⟨k, h⟩))
    · have hieq : i = ⟨k, h⟩ := Fin.ext (by dsimp; omega)
      subst hieq
      exact W.lt_of_le_of_lt _ _ _
        (W.add_le_add _ _ _ _ (sumFinAux_le W k n (Nat.le_of_succ_le h) f g hfg) (W.le_refl _))
        (W.add_lt_add_left _ _ _ hlt)

private lemma distSq_comm (p q : Pt3) : distSq p q = distSq q p := by
  simp only [distSq]
  have hx : (p.x - q.x).natAbs = (q.x - p.x).natAbs := by
    rw [← Int.natAbs_neg, neg_sub]
  have hy : (p.y - q.y).natAbs = (q.y - p.y).natAbs := by
    rw [← Int.natAbs_neg, neg_sub]
  have hz : (p.z - q.z).natAbs = (q.z - p.z).natAbs := by
    rw [← Int.natAbs_neg, neg_sub]
  rw [hx, hy, hz]

private lemma cycNext_prev_15 (i : Fin 15) : cycNext (cycPrev i) = i := by
  fin_cases i <;> decide

private lemma cycPrev_next_15 (i : Fin 15) : cycPrev (cycNext i) = i := by
  fin_cases i <;> decide

private lemma double_tourLength (W : OrderedWeight) (P : Fin 15 → Pt3) (π : Perm 15) :
    W.add (tourLength W P π) (tourLength W P π) =
    sumFinAux W 15 15 (Nat.le_refl 15) (fun v =>
      W.add (W.w (distSq (P v) (P (π.toFun (cycNext (π.invFun v))))))
            (W.w (distSq (P v) (P (π.toFun (cycPrev (π.invFun v))))))) := by
  unfold tourLength
  let πInv : Perm 15 :=
    { toFun := π.invFun
      invFun := π.toFun
      left_inv := π.right_inv
      right_inv := π.left_inv }
  let πPrev : Perm 15 :=
    { toFun := fun v => cycPrev (π.invFun v)
      invFun := fun k => π.toFun (cycNext k)
      left_inv := fun v => by simp [cycNext_prev_15, π.right_inv]
      right_inv := fun k => by simp [π.left_inv, cycPrev_next_15] }
  have h1 : sumFinAux W 15 15 (Nat.le_refl 15)
      (fun k => W.w (distSq (P (π.toFun k)) (P (π.toFun (cycNext k))))) =
      sumFinAux W 15 15 (Nat.le_refl 15)
      (fun v => W.w (distSq (P v) (P (π.toFun (cycNext (π.invFun v)))))) := by
    rw [← sumFinAux_perm W πInv]
    congr 1; funext v
    simp only [πInv, π.right_inv]
  have h2 : sumFinAux W 15 15 (Nat.le_refl 15)
      (fun k => W.w (distSq (P (π.toFun k)) (P (π.toFun (cycNext k))))) =
      sumFinAux W 15 15 (Nat.le_refl 15)
      (fun v => W.w (distSq (P v) (P (π.toFun (cycPrev (π.invFun v)))))) := by
    rw [← sumFinAux_perm W πPrev]
    congr 1; funext v
    simp only [πPrev, cycNext_prev_15, π.right_inv, distSq_comm]
  conv_lhs =>
    arg 2
    rw [h1]
  conv_lhs =>
    arg 3
    rw [h2]
  exact sumFinAux_add W 15 15 (Nat.le_refl 15) _ _

private lemma pair_le_of_nn (W : OrderedWeight) (v u₁ u₂ : Fin 15)
    (hne : u₁ ≠ u₂) (h1 : u₁ ≠ v) (h2 : u₂ ≠ v) :
    W.le (W.add (W.w (distSq (trefoilP v) (trefoilP (cycNext v))))
                (W.w (distSq (trefoilP v) (trefoilP (cycPrev v)))))
         (W.add (W.w (distSq (trefoilP v) (trefoilP u₁)))
                (W.w (distSq (trefoilP v) (trefoilP u₂)))) ∧
    ((u₁ ≠ cycNext v ∧ u₁ ≠ cycPrev v) →
      W.lt (W.add (W.w (distSq (trefoilP v) (trefoilP (cycNext v))))
                  (W.w (distSq (trefoilP v) (trefoilP (cycPrev v)))))
           (W.add (W.w (distSq (trefoilP v) (trefoilP u₁)))
                  (W.w (distSq (trefoilP v) (trefoilP u₂))))) := by
  have hlt_out : ∀ u : Fin 15, u ≠ v → u ≠ cycNext v → u ≠ cycPrev v →
      W.lt (W.w (distSq (trefoilP v) (trefoilP (cycNext v)))) (W.w (distSq (trefoilP v) (trefoilP u))) ∧
      W.lt (W.w (distSq (trefoilP v) (trefoilP (cycPrev v)))) (W.w (distSq (trefoilP v) (trefoilP u))) :=
    fun u huv h1' h2' =>
      ⟨W.w_strictMono _ _ (trefoilP_nn v u huv h1' h2').1,
       W.w_strictMono _ _ (trefoilP_nn v u huv h1' h2').2⟩
  by_cases hu1n : u₁ = cycNext v
  · subst hu1n
    refine ⟨?_, fun h => absurd rfl h.1⟩
    by_cases hu2p : u₂ = cycPrev v
    · subst hu2p; exact W.le_refl _
    · exact W.add_le_add _ _ _ _ (W.le_refl _) (W.le_of_lt _ _ (hlt_out u₂ h2 hne.symm hu2p).2)
  · by_cases hu1p : u₁ = cycPrev v
    · subst hu1p
      refine ⟨?_, fun h => absurd rfl h.2⟩
      rw [W.add_comm (W.w (distSq (trefoilP v) (trefoilP (cycPrev v))))]
      by_cases hu2n : u₂ = cycNext v
      · subst hu2n; exact W.le_refl _
      · exact W.add_le_add _ _ _ _ (W.le_of_lt _ _ (hlt_out u₂ h2 hu2n hne.symm).1) (W.le_refl _)
    · -- u₁ is strictly outside {cycNext v, cycPrev v}
      have hlt : W.lt (W.add (W.w (distSq (trefoilP v) (trefoilP (cycNext v))))
                             (W.w (distSq (trefoilP v) (trefoilP (cycPrev v)))))
                      (W.add (W.w (distSq (trefoilP v) (trefoilP u₁)))
                             (W.w (distSq (trefoilP v) (trefoilP u₂)))) := by
        by_cases hu2p : u₂ = cycPrev v
        · subst hu2p
          exact W.add_lt_add_right _ _ _ (hlt_out u₁ h1 hu1n hu1p).1
        · by_cases hu2n : u₂ = cycNext v
          · subst hu2n
            rw [W.add_comm (W.w (distSq (trefoilP v) (trefoilP u₁)))]
            exact W.add_lt_add_left _ _ _ (hlt_out u₁ h1 hu1n hu1p).2
          · exact W.lt_of_lt_of_le _ _ _
              (W.add_lt_add_right _ _ _ (hlt_out u₁ h1 hu1n hu1p).1)
              (W.add_le_add _ _ _ _ (W.le_refl _) (W.le_of_lt _ _ (hlt_out u₂ h2 hu2n hu2p).2))
      exact ⟨W.le_of_lt _ _ hlt, fun _ => hlt⟩

private lemma trefoilP_unique_shortest : IsUniqueShortestTour trefoilP := by
  intro W π
  have hne_step : ∀ v : Fin 15,
      π.toFun (cycNext (π.invFun v)) ≠ π.toFun (cycPrev (π.invFun v)) ∧
      π.toFun (cycNext (π.invFun v)) ≠ v ∧
      π.toFun (cycPrev (π.invFun v)) ≠ v := by
    intro v
    have hinj : Function.Injective π.toFun := Function.LeftInverse.injective π.left_inv
    have hnp : ∀ k : Fin 15, cycNext k ≠ cycPrev k ∧ cycNext k ≠ k ∧ cycPrev k ≠ k := by decide
    refine ⟨fun h => (hnp (π.invFun v)).1 (hinj h),
            fun h => (hnp (π.invFun v)).2.1 (hinj (h.trans (π.right_inv v).symm)),
            fun h => (hnp (π.invFun v)).2.2 (hinj (h.trans (π.right_inv v).symm))⟩
  have hle_all : ∀ v : Fin 15,
      W.le (W.add (W.w (distSq (trefoilP v) (trefoilP (cycNext v))))
                  (W.w (distSq (trefoilP v) (trefoilP (cycPrev v)))))
           (W.add (W.w (distSq (trefoilP v) (trefoilP (π.toFun (cycNext (π.invFun v))))))
                  (W.w (distSq (trefoilP v) (trefoilP (π.toFun (cycPrev (π.invFun v))))))) :=
    fun v => (pair_le_of_nn W v _ _ (hne_step v).1 (hne_step v).2.1 (hne_step v).2.2).1
  constructor
  · apply W.le_of_double_le
    rw [double_tourLength W trefoilP (permId 15), double_tourLength W trefoilP π]
    exact sumFinAux_le W 15 15 (Nat.le_refl 15) _ _ hle_all
  · intro hnot
    apply W.lt_of_double_lt
    rw [double_tourLength W trefoilP (permId 15), double_tourLength W trefoilP π]
    apply sumFinAux_lt W 15 15 (Nat.le_refl 15) _ _ hle_all
    unfold isCanonicalCycle at hnot
    push_neg at hnot
    rcases hnot with ⟨k, hk1, hk2⟩
    refine ⟨π.toFun k, (π.toFun k).isLt, ?_⟩
    have h := (pair_le_of_nn W (π.toFun k) _ _ (hne_step (π.toFun k)).1
      (hne_step (π.toFun k)).2.1 (hne_step (π.toFun k)).2.2).2
    rw [π.left_inv] at h ⊢
    exact h ⟨hk1, hk2⟩

end OMA.S_mo_445034.Proof

theorem OMA.solution : type_of% @OMA.S_mo_445034.main := by
  refine ⟨⟨OMA.S_mo_445034.Proof.trefoilP,
           OMA.S_mo_445034.Proof.trefoilP_unique_shortest,
           OMA.S_mo_445034.Proof.trefoilP_realizes⟩,
          by decide, by decide, by decide, ?_, ?_⟩
  · intro o
    rintro ⟨c, _, a, b, hab⟩
    exact hab (congr_arg c (Subsingleton.elim a b))
  · intro o0 o1
    rintro ⟨c, hc, a, b, hab⟩
    have h1 := hc ⟨o0, ⟨0, by decide⟩, ⟨1, by decide⟩⟩ (by simp)
    have hc0 : (c 0).val < 3 := (c 0).isLt
    have hc1 : (c 1).val < 3 := (c 1).isLt
    have heq : c 0 = c 1 := by
      apply Fin.ext
      fin_cases o0 <;> simp at h1 <;> omega
    fin_cases a <;> fin_cases b <;> simp_all
