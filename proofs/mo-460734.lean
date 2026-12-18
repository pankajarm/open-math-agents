import OMAStatements.S_mo_460734

open OMA.S_mo_460734

namespace OMA_mo_460734

-- ============================================================================
-- Section 0: Tensor & Module Helpers
-- ============================================================================

private lemma tensorMap_comp {R : CommRing} {M1 M2 M3 N1 N2 N3 : RMod R}
    (f2 : RModHom M2 M3) (f1 : RModHom M1 M2)
    (g2 : RModHom N2 N3) (g1 : RModHom N1 N2)
    (t : (modTensor M1 N1).carrier) :
    (tensorMap f2 g2).toFun ((tensorMap f1 g1).toFun t) =
      (tensorMap
        { toFun := fun x => f2.toFun (f1.toFun x)
          map_add := fun x y => by rw [f1.map_add, f2.map_add]
          map_smul := fun r x => by rw [f1.map_smul, f2.map_smul] }
        { toFun := fun y => g2.toFun (g1.toFun y)
          map_add := fun x y => by rw [g1.map_add, g2.map_add]
          map_smul := fun r x => by rw [g1.map_smul, g2.map_smul] }).toFun t := by
  revert t
  refine Quot.ind (fun l => ?_)
  apply congrArg (Quot.mk (TensorRel M3 N3))
  induction l with
  | nil => rfl
  | cons p rest ih => exact congrArg (List.cons _) ih

private lemma tensorMap_id {R : CommRing} {M N : RMod R}
    (f : RModHom M M) (g : RModHom N N)
    (hf : ∀ x, f.toFun x = x) (hg : ∀ y, g.toFun y = y)
    (t : (modTensor M N).carrier) :
    (tensorMap f g).toFun t = t := by
  revert t
  refine Quot.ind (fun l => ?_)
  apply congrArg (Quot.mk (TensorRel M N))
  induction l with
  | nil => rfl
  | cons p rest ih =>
    exact congrArg₂ List.cons (Prod.ext (hf p.1) (hg p.2)) ih

private lemma tensorMap_congr {R : CommRing} {M1 M2 N1 N2 : RMod R}
    {f1 f2 : RModHom M1 M2} {g1 g2 : RModHom N1 N2}
    (hf : ∀ x, f1.toFun x = f2.toFun x) (hg : ∀ y, g1.toFun y = g2.toFun y)
    (t : (modTensor M1 N1).carrier) :
    (tensorMap f1 g1).toFun t = (tensorMap f2 g2).toFun t := by
  revert t
  refine Quot.ind (fun l => ?_)
  apply congrArg (Quot.mk (TensorRel M2 N2))
  induction l with
  | nil => rfl
  | cons p rest ih =>
    exact congrArg₂ List.cons (Prod.ext (hf p.1) (hg p.2)) ih

-- ============================================================================
-- Section 1: Part 1 — Universal Property Criterion
-- ============================================================================

private lemma part1 (R : CommRing) (S : CoalgInvSys R) (L : LimCoalgStruct S)
    (hinj : ∀ a b t1 t2, tensorLimCmp S a b t1 = tensorLimCmp S a b t2 → t1 = t2)
    (D : GradedCoalg R) (cone : CoalgCone S D) :
    ∃ u : GradedCoalgHom D L.toGradedCoalg,
      (∀ i d x, ((u.degMap d).toFun x).1 i = ((cone.leg i).degMap d).toFun x) ∧
      (∀ v : GradedCoalgHom D L.toGradedCoalg,
        (∀ i d x, ((v.degMap d).toFun x).1 i = ((cone.leg i).degMap d).toFun x) →
        ∀ d x, (v.degMap d).toFun x = (u.degMap d).toFun x) := by
  let uDeg : (d : Nat) → RModHom (D.deg d) (invLimMod S d) := fun d => {
    toFun := fun x => ⟨fun i => ((cone.leg i).degMap d).toFun x, fun i => cone.compat i d x⟩
    map_add := fun x y => Subtype.ext (funext fun i => ((cone.leg i).degMap d).map_add x y)
    map_smul := fun r x => Subtype.ext (funext fun i => ((cone.leg i).degMap d).map_smul r x)
  }
  let u : GradedCoalgHom D L.toGradedCoalg := {
    degMap := uDeg
    map_comul := fun a b x => by
      apply hinj a b
      apply Subtype.ext; funext i
      change (tensorMap (invLimProj S a i) (invLimProj S b i)).toFun
          ((tensorMap (uDeg a) (uDeg b)).toFun ((D.comul a b).toFun x)) =
        (tensorMap (invLimProj S a i) (invLimProj S b i)).toFun
          ((L.comul a b).toFun ((uDeg (a + b)).toFun x))
      rw [L.compat_comul i a b ((uDeg (a + b)).toFun x)]
      rw [tensorMap_comp]
      have hcongr : (tensorMap
          { toFun := fun z => (invLimProj S a i).toFun ((uDeg a).toFun z)
            map_add := fun x y => by rw [(uDeg a).map_add, (invLimProj S a i).map_add]
            map_smul := fun r x => by rw [(uDeg a).map_smul, (invLimProj S a i).map_smul] }
          { toFun := fun z => (invLimProj S b i).toFun ((uDeg b).toFun z)
            map_add := fun x y => by rw [(uDeg b).map_add, (invLimProj S b i).map_add]
            map_smul := fun r x => by rw [(uDeg b).map_smul, (invLimProj S b i).map_smul] }).toFun
          ((D.comul a b).toFun x) =
        (tensorMap ((cone.leg i).degMap a) ((cone.leg i).degMap b)).toFun ((D.comul a b).toFun x) :=
        tensorMap_congr (fun _ => rfl) (fun _ => rfl) _
      rw [hcongr]
      exact (cone.leg i).map_comul a b x
    map_counit := fun x => by
      change L.counit ((uDeg 0).toFun x) = D.counit x
      rw [L.compat_counit]
      exact (cone.leg 0).map_counit x
  }
  refine ⟨u, fun _ _ _ => rfl, fun v hv d x => ?_⟩
  exact Subtype.ext (funext fun i => hv i d x)

-- ============================================================================
-- Section 2: Part 2 — Degreewise Stabilization
-- ============================================================================

private def liftUp {R : CommRing} {S : CoalgInvSys R}
    (stab : DegreewiseStabilization S) (d K : Nat) (hK : stab.bound d ≤ K)
    (y : ((S.obj K).deg d).carrier) : (k : Nat) → ((S.obj (K + k)).deg d).carrier
  | 0 => y
  | k + 1 => (stab.inv d (K + k) (Nat.le_trans hK (Nat.le_add_right K k))).toFun (liftUp stab d K hK y k)

private def pushDown {R : CommRing} {S : CoalgInvSys R}
    (d K : Nat) (y : ((S.obj K).deg d).carrier) : (k : Nat) → k ≤ K → ((S.obj (K - k)).deg d).carrier
  | 0, _ => y
  | k + 1, hk =>
    have hstep : K - (k + 1) + 1 = K - k := by omega
    ((S.step (K - (k + 1))).degMap d).toFun (hstep ▸ pushDown d K y k (by omega))

private lemma liftUp_add {R : CommRing} {S : CoalgInvSys R}
    (stab : DegreewiseStabilization S) (d K : Nat) (hK : stab.bound d ≤ K)
    (y1 y2 : ((S.obj K).deg d).carrier) (k : Nat) :
    liftUp stab d K hK (((S.obj K).deg d).add y1 y2) k =
      ((S.obj (K + k)).deg d).add (liftUp stab d K hK y1 k) (liftUp stab d K hK y2 k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [liftUp, ih, (stab.inv d (K + k) _).map_add]; rfl

private lemma liftUp_smul {R : CommRing} {S : CoalgInvSys R}
    (stab : DegreewiseStabilization S) (d K : Nat) (hK : stab.bound d ≤ K)
    (r : R.carrier) (y : ((S.obj K).deg d).carrier) (k : Nat) :
    liftUp stab d K hK (((S.obj K).deg d).smul r y) k =
      ((S.obj (K + k)).deg d).smul r (liftUp stab d K hK y k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [liftUp, ih, (stab.inv d (K + k) _).map_smul]; rfl

private lemma pushDown_add {R : CommRing} {S : CoalgInvSys R}
    (d K : Nat) (y1 y2 : ((S.obj K).deg d).carrier) (k : Nat) (hk : k ≤ K) :
    pushDown d K (((S.obj K).deg d).add y1 y2) k hk =
      ((S.obj (K - k)).deg d).add (pushDown d K y1 k hk) (pushDown d K y2 k hk) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pushDown]
    rw [ih (by omega)]
    have hstep : K - (k + 1) + 1 = K - k := by omega
    have hcast : ∀ {a b : Nat} (h : a = b) (u v : ((S.obj a).deg d).carrier),
        h ▸ ((S.obj a).deg d).add u v = ((S.obj b).deg d).add (h ▸ u) (h ▸ v) := by
      intro a b h u v; cases h; rfl
    rw [hcast hstep.symm, ((S.step (K - (k + 1))).degMap d).map_add]

private lemma pushDown_smul {R : CommRing} {S : CoalgInvSys R}
    (d K : Nat) (r : R.carrier) (y : ((S.obj K).deg d).carrier) (k : Nat) (hk : k ≤ K) :
    pushDown d K (((S.obj K).deg d).smul r y) k hk =
      ((S.obj (K - k)).deg d).smul r (pushDown d K y k hk) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pushDown]
    rw [ih (by omega)]
    have hstep : K - (k + 1) + 1 = K - k := by omega
    have hcast : ∀ {a b : Nat} (h : a = b) (u : ((S.obj a).deg d).carrier),
        h ▸ ((S.obj a).deg d).smul r u = ((S.obj b).deg d).smul r (h ▸ u) := by
      intro a b h u; cases h; rfl
    rw [hcast hstep.symm, ((S.step (K - (k + 1))).degMap d).map_smul]

private def liftAtLevel {R : CommRing} {S : CoalgInvSys R}
    (stab : DegreewiseStabilization S) (d K : Nat) (hK : stab.bound d ≤ K)
    (y : ((S.obj K).deg d).carrier) (i : Nat) : ((S.obj i).deg d).carrier :=
  if h : K ≤ i then
    (Nat.add_sub_of_le h) ▸ liftUp stab d K hK y (i - K)
  else
    (by omega : K - (K - i) = i) ▸ pushDown d K y (K - i) (by omega)

private lemma liftAtLevel_at_K {R : CommRing} {S : CoalgInvSys R}
    (stab : DegreewiseStabilization S) (d K : Nat) (hK : stab.bound d ≤ K)
    (y : ((S.obj K).deg d).carrier) :
    liftAtLevel stab d K hK y K = y := by
  unfold liftAtLevel
  rw [dif_pos (Nat.le_refl K)]
  have htr : ∀ (m : Nat) (hm : m = 0) (heq : K + m = K),
      heq ▸ liftUp stab d K hK y m = y := by
    intro m hm heq; cases hm; rfl
  exact htr (K - K) (Nat.sub_self K) (Nat.add_sub_of_le (Nat.le_refl K))

private lemma liftAtLevel_compat {R : CommRing} {S : CoalgInvSys R}
    (stab : DegreewiseStabilization S) (d K : Nat) (hK : stab.bound d ≤ K)
    (y : ((S.obj K).deg d).carrier) (i : Nat) :
    ((S.step i).degMap d).toFun (liftAtLevel stab d K hK y (i + 1)) =
      liftAtLevel stab d K hK y i := by
  by_cases h1 : K ≤ i
  · have h2 : K ≤ i + 1 := Nat.le_succ_of_le h1
    unfold liftAtLevel
    rw [dif_pos h2, dif_pos h1]
    have hsub : i + 1 - K = (i - K) + 1 := by omega
    have hmain : ∀ (m : Nat) (hm : K + m = i) (hm1 : K + (m + 1) = i + 1),
        ((S.step i).degMap d).toFun (hm1 ▸ liftUp stab d K hK y (m + 1)) =
          hm ▸ liftUp stab d K hK y m := by
      intro m hm hm1
      cases hm
      exact stab.right_inv d (K + m) (Nat.le_trans hK (Nat.le_add_right K m)) (liftUp stab d K hK y m)
    have htr : ∀ (a b : Nat) (hab : a = b) (ha : K + a = i + 1) (hb : K + b = i + 1),
        ha ▸ liftUp stab d K hK y a = hb ▸ liftUp stab d K hK y b := by
      intro a b hab ha hb; cases hab; rfl
    rw [htr (i + 1 - K) ((i - K) + 1) hsub (Nat.add_sub_of_le h2) (by omega)]
    exact hmain (i - K) (Nat.add_sub_of_le h1) (by omega)
  · by_cases h2 : K ≤ i + 1
    · have hKi : K = i + 1 := by omega
      subst hKi
      rw [liftAtLevel_at_K]
      unfold liftAtLevel
      rw [dif_neg (by omega : ¬ (i + 1 ≤ i))]
      have h1 : i + 1 - i = 1 := by omega
      have hcast : ∀ (k : Nat) (hk : k = 1) (hk' : k ≤ i + 1) (hi : i + 1 - k = i),
          hi ▸ pushDown d (i + 1) y k hk' = ((S.step i).degMap d).toFun y := by
        intro k hk hk' hi
        cases hk
        rfl
      exact (hcast (i + 1 - i) h1 (by omega) (by omega)).symm
    · unfold liftAtLevel
      rw [dif_neg h2, dif_neg h1]
      have hsub : K - i = (K - (i + 1)) + 1 := by omega
      have hmain : ∀ (k : Nat) (hk1 : k + 1 ≤ K) (hi1 : K - k = i + 1) (hi : K - (k + 1) = i),
          ((S.step i).degMap d).toFun (hi1 ▸ pushDown d K y k (by omega)) =
            hi ▸ pushDown d K y (k + 1) hk1 := by
        intro k hk1 hi1 hi
        cases hi
        rfl
      have htr : ∀ (a b : Nat) (hab : a = b) (ha1 : a ≤ K) (hb1 : b ≤ K) (ha : K - a = i) (hb : K - b = i),
          ha ▸ pushDown d K y a ha1 = hb ▸ pushDown d K y b hb1 := by
        intro a b hab ha1 hb1 ha hb; cases hab; rfl
      rw [htr (K - i) ((K - (i + 1)) + 1) hsub (by omega) (by omega) (by omega) (by omega)]
      exact hmain (K - (i + 1)) (by omega) (by omega) (by omega)

private def stabSection {R : CommRing} {S : CoalgInvSys R}
    (stab : DegreewiseStabilization S) (d K : Nat) (hK : stab.bound d ≤ K) :
    RModHom ((S.obj K).deg d) (invLimMod S d) where
  toFun y := ⟨liftAtLevel stab d K hK y, liftAtLevel_compat stab d K hK y⟩
  map_add y1 y2 := Subtype.ext (funext fun i => by
    change liftAtLevel stab d K hK (((S.obj K).deg d).add y1 y2) i =
      ((S.obj i).deg d).add (liftAtLevel stab d K hK y1 i) (liftAtLevel stab d K hK y2 i)
    unfold liftAtLevel
    by_cases h : K ≤ i
    · rw [dif_pos h, dif_pos h, dif_pos h, liftUp_add]
      have hcast : ∀ {a b : Nat} (hab : a = b) (u v : ((S.obj a).deg d).carrier),
          hab ▸ ((S.obj a).deg d).add u v = ((S.obj b).deg d).add (hab ▸ u) (hab ▸ v) := by
        intro a b hab u v; cases hab; rfl
      exact hcast (Nat.add_sub_of_le h) _ _
    · rw [dif_neg h, dif_neg h, dif_neg h, pushDown_add]
      have hcast : ∀ {a b : Nat} (hab : a = b) (u v : ((S.obj a).deg d).carrier),
          hab ▸ ((S.obj a).deg d).add u v = ((S.obj b).deg d).add (hab ▸ u) (hab ▸ v) := by
        intro a b hab u v; cases hab; rfl
      exact hcast (by omega : K - (K - i) = i) _ _)
  map_smul r y := Subtype.ext (funext fun i => by
    change liftAtLevel stab d K hK (((S.obj K).deg d).smul r y) i =
      ((S.obj i).deg d).smul r (liftAtLevel stab d K hK y i)
    unfold liftAtLevel
    by_cases h : K ≤ i
    · rw [dif_pos h, dif_pos h, liftUp_smul]
      have hcast : ∀ {a b : Nat} (hab : a = b) (u : ((S.obj a).deg d).carrier),
          hab ▸ ((S.obj a).deg d).smul r u = ((S.obj b).deg d).smul r (hab ▸ u) := by
        intro a b hab u; cases hab; rfl
      exact hcast (Nat.add_sub_of_le h) _
    · rw [dif_neg h, dif_neg h, pushDown_smul]
      have hcast : ∀ {a b : Nat} (hab : a = b) (u : ((S.obj a).deg d).carrier),
          hab ▸ ((S.obj a).deg d).smul r u = ((S.obj b).deg d).smul r (hab ▸ u) := by
        intro a b hab u; cases hab; rfl
      exact hcast (by omega : K - (K - i) = i) _)

private lemma stab_seq_eq_of_eq_at_K {R : CommRing} {S : CoalgInvSys R}
    (stab : DegreewiseStabilization S) (d K : Nat) (hK : stab.bound d ≤ K)
    (x y : (invLimMod S d).carrier) (heq : x.1 K = y.1 K) : x = y := by
  apply Subtype.ext; funext i
  by_cases h : K ≤ i
  · have hup : ∀ m, x.1 (K + m) = y.1 (K + m) := by
      intro m
      induction m with
      | zero => exact heq
      | succ m ih =>
        have hstep : ((S.step (K + m)).degMap d).toFun (x.1 (K + m + 1)) =
            ((S.step (K + m)).degMap d).toFun (y.1 (K + m + 1)) := by
          rw [x.2, y.2]; exact ih
        have hinv := congrArg (stab.inv d (K + m) (Nat.le_trans hK (Nat.le_add_right K m))).toFun hstep
        rw [stab.left_inv, stab.left_inv] at hinv
        exact hinv
    have htr : ∀ {a b : Nat} (hab : a = b), x.1 a = y.1 a → x.1 b = y.1 b := by
      intro a b hab h; cases hab; exact h
    exact htr (Nat.add_sub_of_le h) (hup (i - K))
  · have hdown : ∀ k, k ≤ K → x.1 (K - k) = y.1 (K - k) := by
      intro k hk
      induction k with
      | zero => exact heq
      | succ k ih =>
        have hstep : K - (k + 1) + 1 = K - k := by omega
        have hx := x.2 (K - (k + 1))
        have hy := y.2 (K - (k + 1))
        rw [← hx, ← hy]
        have htr : ∀ {a b : Nat} (hab : a = b), x.1 a = y.1 a → x.1 b = y.1 b := by
          intro a b hab h; cases hab; exact h
        rw [htr hstep.symm (ih (by omega))]
    have htr : ∀ {a b : Nat} (hab : a = b), x.1 a = y.1 a → x.1 b = y.1 b := by
      intro a b hab h; cases hab; exact h
    exact htr (by omega : K - (K - i) = i) (hdown (K - i) (by omega))

private lemma stabSection_left_inv {R : CommRing} {S : CoalgInvSys R}
    (stab : DegreewiseStabilization S) (d K : Nat) (hK : stab.bound d ≤ K)
    (x : (invLimMod S d).carrier) :
    (stabSection stab d K hK).toFun ((invLimProj S d K).toFun x) = x := by
  apply stab_seq_eq_of_eq_at_K stab d K hK
  exact liftAtLevel_at_K stab d K hK (x.1 K)

private lemma stabSection_right_inv {R : CommRing} {S : CoalgInvSys R}
    (stab : DegreewiseStabilization S) (d K : Nat) (hK : stab.bound d ≤ K)
    (y : ((S.obj K).deg d).carrier) :
    (invLimProj S d K).toFun ((stabSection stab d K hK).toFun y) = y :=
  liftAtLevel_at_K stab d K hK y

private lemma stab_tensor_seq_eq_of_eq_at_K {R : CommRing} {S : CoalgInvSys R}
    (stab : DegreewiseStabilization S) (a b K : Nat)
    (ha : stab.bound a ≤ K) (hb : stab.bound b ≤ K)
    (x y : invLimTensorCarrier S a b) (heq : x.1 K = y.1 K) : x = y := by
  apply Subtype.ext; funext i
  by_cases h : K ≤ i
  · have hup : ∀ m, x.1 (K + m) = y.1 (K + m) := by
      intro m
      induction m with
      | zero => exact heq
      | succ m ih =>
        have hstep : (tensorMap ((S.step (K + m)).degMap a) ((S.step (K + m)).degMap b)).toFun (x.1 (K + m + 1)) =
            (tensorMap ((S.step (K + m)).degMap a) ((S.step (K + m)).degMap b)).toFun (y.1 (K + m + 1)) := by
          rw [x.2, y.2]; exact ih
        have hinv := congrArg
          (tensorMap (stab.inv a (K + m) (Nat.le_trans ha (Nat.le_add_right K m)))
                     (stab.inv b (K + m) (Nat.le_trans hb (Nat.le_add_right K m)))).toFun hstep
        rw [tensorMap_comp, tensorMap_comp] at hinv
        rw [tensorMap_id _ _ (stab.left_inv a (K + m) _) (stab.left_inv b (K + m) _),
            tensorMap_id _ _ (stab.left_inv a (K + m) _) (stab.left_inv b (K + m) _)] at hinv
        exact hinv
    have htr : ∀ {p q : Nat} (hpq : p = q), x.1 p = y.1 p → x.1 q = y.1 q := by
      intro p q hpq h; cases hpq; exact h
    exact htr (Nat.add_sub_of_le h) (hup (i - K))
  · have hdown : ∀ k, k ≤ K → x.1 (K - k) = y.1 (K - k) := by
      intro k hk
      induction k with
      | zero => exact heq
      | succ k ih =>
        have hstep : K - (k + 1) + 1 = K - k := by omega
        rw [← x.2 (K - (k + 1)), ← y.2 (K - (k + 1))]
        have htr : ∀ {p q : Nat} (hpq : p = q), x.1 p = y.1 p → x.1 q = y.1 q := by
          intro p q hpq h; cases hpq; exact h
        rw [htr hstep.symm (ih (by omega))]
    have htr : ∀ {p q : Nat} (hpq : p = q), x.1 p = y.1 p → x.1 q = y.1 q := by
      intro p q hpq h; cases hpq; exact h
    exact htr (by omega : K - (K - i) = i) (hdown (K - i) (by omega))

private lemma part2 (R : CommRing) (S : CoalgInvSys R) (stab : DegreewiseStabilization S) :
    (∀ a b,
      (∀ t1 t2, tensorLimCmp S a b t1 = tensorLimCmp S a b t2 → t1 = t2) ∧
      (∀ y, ∃ t, tensorLimCmp S a b t = y)) ∧
    Nonempty (LimCoalgStruct S) := by
  let K : Nat → Nat → Nat := fun a b => max (stab.bound a) (stab.bound b)
  let invCmp : (a b : Nat) → invLimTensorCarrier S a b → (modTensor (invLimMod S a) (invLimMod S b)).carrier :=
    fun a b y =>
      (tensorMap (stabSection stab a (K a b) (Nat.le_max_left _ _))
                 (stabSection stab b (K a b) (Nat.le_max_right _ _))).toFun (y.1 (K a b))
  have hleft : ∀ a b t, invCmp a b (tensorLimCmp S a b t) = t := by
    intro a b t
    dsimp only [invCmp, tensorLimCmp]
    rw [tensorMap_comp]
    exact tensorMap_id _ _ (stabSection_left_inv stab a (K a b) _) (stabSection_left_inv stab b (K a b) _) t
  have hright : ∀ a b y, tensorLimCmp S a b (invCmp a b y) = y := by
    intro a b y
    apply stab_tensor_seq_eq_of_eq_at_K stab a b (K a b) (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    dsimp only [invCmp, tensorLimCmp]
    rw [tensorMap_comp]
    exact tensorMap_id _ _ (stabSection_right_inv stab a (K a b) _) (stabSection_right_inv stab b (K a b) _) (y.1 (K a b))
  have hbij : ∀ a b,
      (∀ t1 t2, tensorLimCmp S a b t1 = tensorLimCmp S a b t2 → t1 = t2) ∧
      (∀ y, ∃ t, tensorLimCmp S a b t = y) := fun a b =>
    ⟨fun t1 t2 h => by rw [← hleft a b t1, ← hleft a b t2, h], fun y => ⟨invCmp a b y, hright a b y⟩⟩
  refine ⟨hbij, ⟨{
    comul := fun a b => {
      toFun := fun x => invCmp a b (invLimComulRaw S a b x)
      map_add := fun x y => by
        dsimp only [invCmp, invLimComulRaw]
        change (tensorMap _ _).toFun (((S.obj (K a b)).comul a b).toFun
            (((S.obj (K a b)).deg (a + b)).add (x.1 (K a b)) (y.1 (K a b)))) = _
        rw [((S.obj (K a b)).comul a b).map_add, (tensorMap _ _).map_add]
      map_smul := fun r x => by
        dsimp only [invCmp, invLimComulRaw]
        change (tensorMap _ _).toFun (((S.obj (K a b)).comul a b).toFun
            (((S.obj (K a b)).deg (a + b)).smul r (x.1 (K a b)))) = _
        rw [((S.obj (K a b)).comul a b).map_smul, (tensorMap _ _).map_smul]
    }
    counit := fun x => (S.obj 0).counit (x.1 0)
    counit_add := fun x y => (S.obj 0).counit_add (x.1 0) (y.1 0)
    counit_smul := fun r x => (S.obj 0).counit_smul r (x.1 0)
    counit_zero := (S.obj 0).counit_zero
    left_counit := fun d x => by
      have hcounit_eq : ∀ i (z : (invLimMod S 0).carrier), (S.obj i).counit (z.1 i) = (S.obj 0).counit (z.1 0) := by
        intro i z
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [← ih, ← (S.step i).map_counit (z.1 (i + 1)), z.2 i]
      apply Subtype.ext; funext i
      -- Compute leftCounitAction at level i using compat_comul
      have hnat : ∀ (t : (modTensor (invLimMod S 0) (invLimMod S d)).carrier),
          (leftCounitAction (fun z : (invLimMod S 0).carrier => (S.obj 0).counit (z.1 0))
            (fun x y => (S.obj 0).counit_add (x.1 0) (y.1 0))
            (fun r x => (S.obj 0).counit_smul r (x.1 0))
            (S.obj 0).counit_zero t).1 i =
            leftCounitAction (S.obj i).counit (S.obj i).counit_add (S.obj i).counit_smul (S.obj i).counit_zero
              ((tensorMap (invLimProj S 0 i) (invLimProj S d i)).toFun t) := by
        refine Quot.ind (fun l => ?_)
        induction l with
        | nil => rfl
        | cons p rest ih =>
          exact congrArg₂ ((S.obj i).deg d).add
            (congrArg (fun r => ((S.obj i).deg d).smul r (p.2.1 i)) (hcounit_eq i p.1).symm) ih
      rw [hnat]
      have hcompat : (tensorMap (invLimProj S 0 i) (invLimProj S d i)).toFun
          (invCmp 0 d (invLimComulRaw S 0 d ((Nat.zero_add d).symm ▸ x))) =
          ((S.obj i).comul 0 d).toFun ((Nat.zero_add d).symm ▸ (x.1 i)) := by
        have h1 : (tensorMap (invLimProj S 0 i) (invLimProj S d i)).toFun
            (invCmp 0 d (invLimComulRaw S 0 d ((Nat.zero_add d).symm ▸ x))) =
            ((S.obj i).comul 0 d).toFun (((Nat.zero_add d).symm ▸ x).1 i) :=
          congrArg (fun seq => seq.1 i) (hright 0 d (invLimComulRaw S 0 d ((Nat.zero_add d).symm ▸ x)))
        have hcast : ∀ {a b : Nat} (hab : a = b) (u : (invLimMod S a).carrier),
            (hab ▸ u).1 i = hab ▸ (u.1 i) := by
          intro a b hab u; cases hab; rfl
        exact Eq.trans h1 (congrArg ((S.obj i).comul 0 d).toFun (hcast (Nat.zero_add d).symm x))
      rw [hcompat]
      exact (S.obj i).left_counit d (x.1 i)
    right_counit := fun d x => by
      have hcounit_eq : ∀ i (z : (invLimMod S 0).carrier), (S.obj i).counit (z.1 i) = (S.obj 0).counit (z.1 0) := by
        intro i z
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [← ih, ← (S.step i).map_counit (z.1 (i + 1)), z.2 i]
      apply Subtype.ext; funext i
      have hnat : ∀ (t : (modTensor (invLimMod S d) (invLimMod S 0)).carrier),
          (rightCounitAction (fun z : (invLimMod S 0).carrier => (S.obj 0).counit (z.1 0))
            (fun x y => (S.obj 0).counit_add (x.1 0) (y.1 0))
            (fun r x => (S.obj 0).counit_smul r (x.1 0))
            (S.obj 0).counit_zero t).1 i =
            rightCounitAction (S.obj i).counit (S.obj i).counit_add (S.obj i).counit_smul (S.obj i).counit_zero
              ((tensorMap (invLimProj S d i) (invLimProj S 0 i)).toFun t) := by
        refine Quot.ind (fun l => ?_)
        induction l with
        | nil => rfl
        | cons p rest ih =>
          exact congrArg₂ ((S.obj i).deg d).add
            (congrArg (fun r => ((S.obj i).deg d).smul r (p.1.1 i)) (hcounit_eq i p.2).symm) ih
      rw [hnat]
      have hcompat : (tensorMap (invLimProj S d i) (invLimProj S 0 i)).toFun
          (invCmp d 0 (invLimComulRaw S d 0 x)) = ((S.obj i).comul d 0).toFun (x.1 i) :=
        congrArg (fun seq => seq.1 i) (hright d 0 (invLimComulRaw S d 0 x))
      rw [hcompat]
      exact (S.obj i).right_counit d (x.1 i)
    compat_comul := fun i a b x =>
      congrArg (fun seq => seq.1 i) (hright a b (invLimComulRaw S a b x))
    compat_counit := fun _ => rfl
  }⟩⟩

-- ============================================================================
-- Section 3: Part 3 — Surjective Mittag-Leffler Counterexample over 𝔽₂
-- ============================================================================

private def f2BoolMod : RMod f2Ring where
  carrier := Bool
  zero := false
  add := xor
  neg x := x
  smul := and
  add_comm a b := by cases a <;> cases b <;> rfl
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_neg_cancel a := by cases a <;> rfl
  smul_add r a b := by cases r <;> cases a <;> cases b <;> rfl
  add_smul r s a := by cases r <;> cases s <;> cases a <;> rfl
  mul_smul r s a := by cases r <;> cases s <;> cases a <;> rfl
  one_smul a := by cases a <;> rfl

private def f2VecMod (n : Nat) : RMod f2Ring where
  carrier := Fin n → Bool
  zero := fun _ => false
  add u v := fun j => xor (u j) (v j)
  neg u := u
  smul r u := fun j => and r (u j)
  add_comm u v := funext fun j => by cases u j <;> cases v j <;> rfl
  add_assoc u v w := funext fun j => by dsimp only; cases u j <;> cases v j <;> cases w j <;> rfl
  zero_add u := funext fun j => by cases u j <;> rfl
  add_neg_cancel u := funext fun j => by cases u j <;> rfl
  smul_add r u v := funext fun j => by dsimp only; cases r <;> cases u j <;> cases v j <;> rfl
  add_smul r s u := funext fun j => by dsimp only; cases r <;> cases s <;> cases u j <;> rfl
  mul_smul r s u := funext fun j => by dsimp only; cases r <;> cases s <;> cases u j <;> rfl
  one_smul u := funext fun j => by cases u j <;> rfl

private def f2UnitMod : RMod f2Ring where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_comm _ _ := rfl
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_neg_cancel _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

private def basisF2 (n : Nat) (j : Fin n) : Fin n → Bool :=
  fun k => decide (k = j)

private def idTensorList (n : Nat) : List ((f2VecMod n).carrier × (f2VecMod n).carrier) :=
  (List.finRange n).map (fun j => (basisF2 n j, basisF2 n j))

private lemma modTensor_add_self_f2 {M N : RMod f2Ring}
    (l : List (M.carrier × N.carrier)) :
    (modTensor M N).add (Quot.mk (TensorRel M N) l) (Quot.mk (TensorRel M N) l) =
      (modTensor M N).zero := by
  have h : ∀ x : (modTensor M N).carrier, (modTensor M N).add x x = (modTensor M N).zero := by
    intro x
    have h1 : (modTensor M N).smul (f2Ring.add f2Ring.one f2Ring.one) x =
        (modTensor M N).add ((modTensor M N).smul f2Ring.one x) ((modTensor M N).smul f2Ring.one x) :=
      (modTensor M N).add_smul f2Ring.one f2Ring.one x
    rw [(modTensor M N).one_smul] at h1
    change (modTensor M N).smul f2Ring.zero x = (modTensor M N).add x x at h1
    rw [← h1]
    have h0 : (modTensor M N).smul f2Ring.zero x = (modTensor M N).zero := by
      have h2 : (modTensor M N).add ((modTensor M N).smul f2Ring.zero x) ((modTensor M N).smul f2Ring.zero x) =
          (modTensor M N).add ((modTensor M N).smul f2Ring.zero x) (modTensor M N).zero := by
        rw [← (modTensor M N).add_smul, f2Ring.zero_add,
            (modTensor M N).add_comm _ (modTensor M N).zero, (modTensor M N).zero_add]
      have h3 := congrArg ((modTensor M N).add ((modTensor M N).neg ((modTensor M N).smul f2Ring.zero x))) h2
      rw [← (modTensor M N).add_assoc, ← (modTensor M N).add_assoc,
          (modTensor M N).add_comm ((modTensor M N).neg _), (modTensor M N).add_neg_cancel,
          (modTensor M N).zero_add, (modTensor M N).zero_add] at h3
      exact h3
    exact h0
  exact h _

private lemma modTensor_smul_false {M N : RMod f2Ring} (t : (modTensor M N).carrier) :
    (modTensor M N).smul f2Ring.zero t = (modTensor M N).zero := by
  have h2 : (modTensor M N).add ((modTensor M N).smul f2Ring.zero t) ((modTensor M N).smul f2Ring.zero t) =
      (modTensor M N).add ((modTensor M N).smul f2Ring.zero t) (modTensor M N).zero := by
    rw [← (modTensor M N).add_smul, f2Ring.zero_add,
        (modTensor M N).add_comm _ (modTensor M N).zero, (modTensor M N).zero_add]
  have h3 := congrArg ((modTensor M N).add ((modTensor M N).neg ((modTensor M N).smul f2Ring.zero t))) h2
  rw [← (modTensor M N).add_assoc, ← (modTensor M N).add_assoc,
      (modTensor M N).add_comm ((modTensor M N).neg _), (modTensor M N).add_neg_cancel,
      (modTensor M N).zero_add, (modTensor M N).zero_add] at h3
  exact h3

private def cexDeg (i : Nat) : Nat → RMod f2Ring
  | 0 => f2BoolMod
  | 1 => f2VecMod i
  | 2 => f2BoolMod
  | _ + 3 => f2UnitMod

private def cexComul (i : Nat) : (a b : Nat) →
    RModHom (cexDeg i (a + b)) (modTensor (cexDeg i a) (cexDeg i b))
  | 0, b => {
      toFun := fun x => Quot.mk (TensorRel (cexDeg i 0) (cexDeg i b)) [(true, (Nat.zero_add b) ▸ x)]
      map_add := fun x y => by
        have hcast : ∀ {p q : Nat} (h : p = q) (u v : (cexDeg i p).carrier),
            h ▸ (cexDeg i p).add u v = (cexDeg i q).add (h ▸ u) (h ▸ v) := by
          intro p q h u v; cases h; rfl
        rw [hcast (Nat.zero_add b)]
        exact Quot.sound (TensorRel.add_right (M := cexDeg i 0) (N := cexDeg i b) true _ _ [])
      map_smul := fun r x => by
        have hcast : ∀ {p q : Nat} (h : p = q) (u : (cexDeg i p).carrier),
            h ▸ (cexDeg i p).smul r u = (cexDeg i q).smul r (h ▸ u) := by
          intro p q h u; cases h; rfl
        rw [hcast (Nat.zero_add b)]
        exact (Quot.sound (TensorRel.smul_left (M := cexDeg i 0) (N := cexDeg i b) r true _ [])).symm
    }
  | a + 1, 0 => {
      toFun := fun x => Quot.mk (TensorRel (cexDeg i (a + 1)) (cexDeg i 0)) [(x, true)]
      map_add := fun x y => Quot.sound (TensorRel.add_left (M := cexDeg i (a + 1)) (N := cexDeg i 0) x y true [])
      map_smul := fun _ _ => rfl
    }
  | 1, 1 => {
      toFun := fun b => match (b : Bool) with
        | true => Quot.mk (TensorRel (f2VecMod i) (f2VecMod i)) (idTensorList i)
        | false => (modTensor (f2VecMod i) (f2VecMod i)).zero
      map_add := fun x y => by
        cases x <;> cases y
        · exact ((modTensor (f2VecMod i) (f2VecMod i)).zero_add _).symm
        · exact ((modTensor (f2VecMod i) (f2VecMod i)).zero_add _).symm
        · exact ((modTensor (f2VecMod i) (f2VecMod i)).add_comm _ _).trans
            ((modTensor (f2VecMod i) (f2VecMod i)).zero_add _) |>.symm
        · exact (modTensor_add_self_f2 (idTensorList i)).symm
      map_smul := fun r x => by
        cases r <;> cases x
        · exact (modTensor_smul_false _).symm
        · exact (modTensor_smul_false _).symm
        · exact ((modTensor (f2VecMod i) (f2VecMod i)).one_smul _).symm
        · exact ((modTensor (f2VecMod i) (f2VecMod i)).one_smul _).symm
    }
  | 1, b + 2 => {
      toFun := fun _ => (modTensor (cexDeg i 1) (cexDeg i (b + 2))).zero
      map_add := fun _ _ => ((modTensor _ _).zero_add _).symm
      map_smul := fun r _ => by
        cases r
        · exact (modTensor_smul_false _).symm
        · exact ((modTensor _ _).one_smul _).symm
    }
  | a + 2, b + 1 => {
      toFun := fun _ => (modTensor (cexDeg i (a + 2)) (cexDeg i (b + 1))).zero
      map_add := fun _ _ => ((modTensor _ _).zero_add _).symm
      map_smul := fun r _ => by
        cases r
        · exact (modTensor_smul_false _).symm
        · exact ((modTensor _ _).one_smul _).symm
    }

private def cexObj (i : Nat) : GradedCoalg f2Ring where
  deg := cexDeg i
  comul := cexComul i
  counit b := b
  counit_add _ _ := rfl
  counit_smul _ _ := rfl
  counit_zero := rfl
  left_counit d x := by
    change (cexDeg i d).add ((cexDeg i d).smul f2Ring.one ((Nat.zero_add d) ▸ ((Nat.zero_add d).symm ▸ x)))
        (cexDeg i d).zero = x
    have hcast : ∀ {a b : Nat} (h1 : a = b) (h2 : b = a) (u : (cexDeg i b).carrier),
        h1 ▸ (h2 ▸ u) = u := by
      intro a b h1 h2 u; cases h1; rfl
    rw [hcast (Nat.zero_add d) (Nat.zero_add d).symm x, (cexDeg i d).one_smul, (cexDeg i d).add_comm, (cexDeg i d).zero_add]
  right_counit d x := by
    cases d with
    | zero =>
      cases x <;> rfl
    | succ d =>
      change (cexDeg i (d + 1)).add ((cexDeg i (d + 1)).smul f2Ring.one x) (cexDeg i (d + 1)).zero = x
      rw [(cexDeg i (d + 1)).one_smul, (cexDeg i (d + 1)).add_comm, (cexDeg i (d + 1)).zero_add]

private def cexStepDeg (i : Nat) : (d : Nat) → RModHom (cexDeg (i + 1) d) (cexDeg i d)
  | 0 => { toFun := id, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  | 1 => { toFun := fun v j => v j.castSucc, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  | 2 => { toFun := id, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  | _ + 3 => { toFun := id, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }

private lemma tensorMap_zero {R : CommRing} {M1 M2 N1 N2 : RMod R}
    (f : RModHom M1 M2) (g : RModHom N1 N2) :
    (tensorMap f g).toFun (modTensor M1 N1).zero = (modTensor M2 N2).zero := rfl

private lemma cexStep_map_idTensorList (i : Nat) :
    (tensorMap (cexStepDeg i 1) (cexStepDeg i 1)).toFun
      (Quot.mk (TensorRel (f2VecMod (i + 1)) (f2VecMod (i + 1))) (idTensorList (i + 1))) =
      Quot.mk (TensorRel (f2VecMod i) (f2VecMod i)) (idTensorList i) := by
  have hlist : (idTensorList (i + 1)).map (fun p : (f2VecMod (i + 1)).carrier × (f2VecMod (i + 1)).carrier =>
      ((cexStepDeg i 1).toFun p.1, (cexStepDeg i 1).toFun p.2)) =
      idTensorList i ++ [((f2VecMod i).zero, (f2VecMod i).zero)] := by
    unfold idTensorList
    rw [List.finRange_succ_last, List.map_append, List.map_append]
    apply congrArg₂ List.append
    · rw [List.map_map, List.map_map]
      refine List.map_congr_left fun j _ => ?_
      apply Prod.ext <;> funext k <;> simp [cexStepDeg, basisF2, Fin.castSucc_inj]
    · simp only [List.map_cons, List.map_nil]
      apply congrArg (fun x => [x])
      have hne : ∀ j : Fin i, j.castSucc ≠ Fin.last i := fun j h =>
        Nat.ne_of_lt j.2 (congrArg Fin.val h)
      apply Prod.ext <;> funext j <;> simp [cexStepDeg, basisF2, hne j, f2VecMod]
  have hdrop : ∀ l : List ((f2VecMod i).carrier × (f2VecMod i).carrier),
      Quot.mk (TensorRel (f2VecMod i) (f2VecMod i)) (l ++ [((f2VecMod i).zero, (f2VecMod i).zero)]) =
      Quot.mk (TensorRel (f2VecMod i) (f2VecMod i)) l := by
    intro l
    induction l with
    | nil => exact Quot.sound (TensorRel.zero_left _ [])
    | cons a t ih =>
      have : Quot.mk (TensorRel (f2VecMod i) (f2VecMod i)) (a :: (t ++ [((f2VecMod i).zero, (f2VecMod i).zero)])) =
          (modTensor (f2VecMod i) (f2VecMod i)).add
            (Quot.mk (TensorRel (f2VecMod i) (f2VecMod i)) [a])
            (Quot.mk (TensorRel (f2VecMod i) (f2VecMod i)) (t ++ [((f2VecMod i).zero, (f2VecMod i).zero)])) := rfl
      rw [List.cons_append, this, ih]
      rfl
  exact Eq.trans (congrArg (Quot.mk (TensorRel (f2VecMod i) (f2VecMod i))) hlist) (hdrop _)

private def cexStep (i : Nat) : GradedCoalgHom (cexObj (i + 1)) (cexObj i) where
  degMap := cexStepDeg i
  map_comul a b x := by
    cases a with
    | zero =>
      change Quot.mk _ [(true, (cexStepDeg i b).toFun ((Nat.zero_add b) ▸ x))] =
        Quot.mk _ [(true, (Nat.zero_add b) ▸ ((cexStepDeg i (0 + b)).toFun x))]
      have hcast : ∀ {p q : Nat} (h : p = q) (u : (cexDeg (i + 1) p).carrier),
          (cexStepDeg i q).toFun (h ▸ u) = h ▸ ((cexStepDeg i p).toFun u) := by
        intro p q h u; cases h; rfl
      rw [hcast (Nat.zero_add b) x]
    | succ a =>
      cases b with
      | zero => rfl
      | succ b =>
        cases a with
        | zero =>
          cases b with
          | zero =>
            cases x with
            | false => rfl
            | true => exact cexStep_map_idTensorList i
          | succ b => rfl
        | succ a => cases b <;> rfl
  map_counit _ := rfl

private def cexSys : CoalgInvSys f2Ring where
  obj := cexObj
  step := cexStep

-- Bilinear evaluation of a tensor in (f2VecMod n) ⊗ (f2VecMod n) against (x, y) ∈ 𝔽₂ⁿ × 𝔽₂ⁿ
private def dotF2 (n : Nat) (u v : Fin n → Bool) : Bool :=
  (List.finRange n).foldr (fun j acc => xor (and (u j) (v j)) acc) false

private lemma dotF2_zero_left (n : Nat) (v : Fin n → Bool) :
    dotF2 n (f2VecMod n).zero v = false := by
  unfold dotF2
  induction (List.finRange n) with
  | nil => rfl
  | cons a t ih => rw [List.foldr_cons, ih]; rfl

private lemma dotF2_zero_right (n : Nat) (u : Fin n → Bool) :
    dotF2 n u (f2VecMod n).zero = false := by
  unfold dotF2
  induction (List.finRange n) with
  | nil => rfl
  | cons a t ih => rw [List.foldr_cons, ih]; cases u a <;> rfl

private lemma dotF2_add_left (n : Nat) (u1 u2 v : Fin n → Bool) :
    dotF2 n ((f2VecMod n).add u1 u2) v = xor (dotF2 n u1 v) (dotF2 n u2 v) := by
  unfold dotF2
  induction (List.finRange n) with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, ih]
    dsimp only [f2VecMod]
    cases u1 a <;> cases u2 a <;> cases v a <;> cases List.foldr (fun j acc => xor (u1 j && v j) acc) false t <;>
      cases List.foldr (fun j acc => xor (u2 j && v j) acc) false t <;> rfl

private lemma dotF2_add_right (n : Nat) (u v1 v2 : Fin n → Bool) :
    dotF2 n u ((f2VecMod n).add v1 v2) = xor (dotF2 n u v1) (dotF2 n u v2) := by
  unfold dotF2
  induction (List.finRange n) with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, ih]
    dsimp only [f2VecMod]
    cases u a <;> cases v1 a <;> cases v2 a <;> cases List.foldr (fun j acc => xor (u j && v1 j) acc) false t <;>
      cases List.foldr (fun j acc => xor (u j && v2 j) acc) false t <;> rfl

private lemma dotF2_smul_left (n : Nat) (r : Bool) (u v : Fin n → Bool) :
    dotF2 n ((f2VecMod n).smul r u) v = and r (dotF2 n u v) := by
  cases r
  · exact dotF2_zero_left n v
  · exact congrArg (fun w => dotF2 n w v) ((f2VecMod n).one_smul u)

private lemma dotF2_smul_right (n : Nat) (r : Bool) (u v : Fin n → Bool) :
    dotF2 n u ((f2VecMod n).smul r v) = and r (dotF2 n u v) := by
  cases r
  · exact dotF2_zero_right n u
  · exact congrArg (fun w => dotF2 n u w) ((f2VecMod n).one_smul v)

private def evalTensorF2 (n : Nat) (x y : Fin n → Bool) :
    (modTensor (f2VecMod n) (f2VecMod n)).carrier → Bool :=
  Quot.lift
    (fun l => l.foldr (fun p acc => xor (and (dotF2 n p.1 x) (dotF2 n p.2 y)) acc) false)
    (by
      intro l1 l2 h
      induction h with
      | swap a b p q =>
        induction p with
        | nil =>
          simp only [List.nil_append, List.foldr_cons]
          cases (dotF2 n a.1 x && dotF2 n a.2 y) <;> cases (dotF2 n b.1 x && dotF2 n b.2 y) <;>
            cases List.foldr (fun p acc => xor (dotF2 n p.1 x && dotF2 n p.2 y) acc) false q <;> rfl
        | cons u t ih =>
          simp only [List.cons_append, List.foldr_cons, ih]
      | add_left m1 m2 v l =>
        have h1 : dotF2 n ((f2VecMod n).add m1 m2) x = xor (dotF2 n m1 x) (dotF2 n m2 x) :=
          dotF2_add_left n m1 m2 x
        change xor (dotF2 n ((f2VecMod n).add m1 m2) x && dotF2 n v y) _ =
          xor (dotF2 n m1 x && dotF2 n v y) (xor (dotF2 n m2 x && dotF2 n v y) _)
        rw [h1]
        cases dotF2 n m1 x <;> cases dotF2 n m2 x <;> cases dotF2 n v y <;>
          cases List.foldr (fun p acc => xor (dotF2 n p.1 x && dotF2 n p.2 y) acc) false l <;> rfl
      | add_right m v1 v2 l =>
        have h1 : dotF2 n ((f2VecMod n).add v1 v2) y = xor (dotF2 n v1 y) (dotF2 n v2 y) :=
          dotF2_add_left n v1 v2 y
        change xor (dotF2 n m x && dotF2 n ((f2VecMod n).add v1 v2) y) _ =
          xor (dotF2 n m x && dotF2 n v1 y) (xor (dotF2 n m x && dotF2 n v2 y) _)
        rw [h1]
        cases dotF2 n m x <;> cases dotF2 n v1 y <;> cases dotF2 n v2 y <;>
          cases List.foldr (fun p acc => xor (dotF2 n p.1 x && dotF2 n p.2 y) acc) false l <;> rfl
      | smul_left r m v l =>
        have h1 : dotF2 n ((f2VecMod n).smul r m) x = and r (dotF2 n m x) := dotF2_smul_left n r m x
        have h2 : dotF2 n ((f2VecMod n).smul r v) y = and r (dotF2 n v y) := dotF2_smul_left n r v y
        change xor (dotF2 n ((f2VecMod n).smul r m) x && dotF2 n v y) _ =
          xor (dotF2 n m x && dotF2 n ((f2VecMod n).smul r v) y) _
        rw [h1, h2]
        cases r <;> cases dotF2 n m x <;> cases dotF2 n v y <;> rfl
      | zero_left v l =>
        change xor (dotF2 n (f2VecMod n).zero x && dotF2 n v y) _ = _
        rw [dotF2_zero_left, Bool.false_and, Bool.false_xor]
      | zero_right m l =>
        change xor (dotF2 n m x && dotF2 n (f2VecMod n).zero y) _ = _
        rw [dotF2_zero_left, Bool.and_false, Bool.false_xor]
      | cong_cons a _ ih =>
        simp only [List.foldr_cons, ih])

private lemma dotF2_basis (n : Nat) (j : Fin n) (x : Fin n → Bool) :
    dotF2 n (basisF2 n j) x = x j := by
  unfold dotF2 basisF2
  have hfold : ∀ (l : List (Fin n)), l.Nodup →
      l.foldr (fun k acc => xor (decide (k = j) && x k) acc) false = if j ∈ l then x j else false := by
    intro l hnd
    induction l with
    | nil => rfl
    | cons a t ih =>
      rcases List.nodup_cons.mp hnd with ⟨hat, ht⟩
      simp only [List.foldr_cons, ih ht, List.mem_cons]
      by_cases haj : a = j
      · subst haj
        simp [hat]
      · have hne : j ≠ a := Ne.symm haj
        simp [haj, hne]
  rw [hfold (List.finRange n) (List.nodup_finRange n), if_pos (List.mem_finRange j)]

private lemma evalTensorF2_id (n : Nat) (x : Fin n → Bool) (j0 : Fin n) :
    evalTensorF2 n x (basisF2 n j0)
      (Quot.mk (TensorRel (f2VecMod n) (f2VecMod n)) (idTensorList n)) = x j0 := by
  change ((List.finRange n).map (fun j => (basisF2 n j, basisF2 n j))).foldr
      (fun p acc => xor (dotF2 n p.1 x && dotF2 n p.2 (basisF2 n j0)) acc) false = x j0
  rw [List.foldr_map]
  have hfold : ∀ (l : List (Fin n)), l.Nodup →
      l.foldr (fun j acc => xor (dotF2 n (basisF2 n j) x && dotF2 n (basisF2 n j) (basisF2 n j0)) acc) false =
      if j0 ∈ l then x j0 else false := by
    intro l hnd
    induction l with
    | nil => rfl
    | cons a t ih =>
      rcases List.nodup_cons.mp hnd with ⟨hat, ht⟩
      rw [List.foldr_cons, ih ht]
      simp only [List.mem_cons, dotF2_basis]
      by_cases haj : a = j0
      · subst haj
        simp [basisF2, hat]
      · have hne : j0 ≠ a := Ne.symm haj
        simp [basisF2, haj, hne]
  rw [hfold (List.finRange n) (List.nodup_finRange n), if_pos (List.mem_finRange j0)]

-- Elementary linear algebra over 𝔽₂: r linear functionals on 𝔽₂^(r+1) have a nonzero common kernel vector!
private lemma exists_nonzero_orth_f2 :
    ∀ (r : Nat) (us : List (Fin (r + 1) → Bool)), us.length ≤ r →
      ∃ x : Fin (r + 1) → Bool, (∃ j : Fin (r + 1), x j = true) ∧
        ∀ u ∈ us, dotF2 (r + 1) u x = false := by
  -- Prove for general n > us.length by induction on us.length (Gaussian elimination over 𝔽₂!)
  have hgen : ∀ (k n : Nat) (us : List (Fin n → Bool)), us.length = k → k < n →
      ∃ x : Fin n → Bool, (∃ j : Fin n, x j = true) ∧
        ∀ u ∈ us, dotF2 n u x = false := by
    intro k
    induction k with
    | zero =>
      intro n us hlen hlt
      cases us with
      | nil =>
        exact ⟨fun _ => true, ⟨⟨0, hlt⟩, rfl⟩, fun _ h => nomatch h⟩
      | cons _ _ => exact absurd hlen (by simp)
    | succ k ih =>
      intro n us hlen hlt
      cases us with
      | nil => exact absurd hlen (by simp)
      | cons u rest =>
        -- Check if u is identically false
        by_cases hu0 : ∀ j : Fin n, u j = false
        · have hrest_len : rest.length = k := by simp at hlen; omega
          rcases ih n rest hrest_len (by omega) with ⟨x, hnz, horth⟩
          refine ⟨x, hnz, fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · have : v = (f2VecMod n).zero := funext hu0
            rw [this, dotF2_zero_left]
          · exact horth v hv'
        · -- Pick j0 with u j0 = true
          have hj0_ex : ∃ j0 : Fin n, u j0 = true :=
            Classical.byContradiction fun h => hu0 fun j => by
              cases hj : u j
              · rfl
              · exact absurd ⟨j, hj⟩ h
          rcases hj0_ex with ⟨j0, hj0⟩
          -- Eliminate coordinate j0 from all v ∈ rest:
          -- v' := if v j0 then v + u else v; then v' j0 = false!
          -- Project v' to Fin (n - 1) by skipping j0.
          have hn1 : n = (n - 1) + 1 := by omega
          cases n with
          | zero => omega
          | succ m =>
            let ins : Fin m → Fin (m + 1) := fun i =>
              if i.1 < j0.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
            have hins_ne : ∀ i : Fin m, ins i ≠ j0 := by
              intro i h
              have hval := congrArg Fin.val h
              dsimp only [ins] at hval
              split at hval <;> (dsimp only at hval; omega)
            have hins_inj : ∀ i1 i2 : Fin m, ins i1 = ins i2 → i1 = i2 := by
              intro i1 i2 h
              have hval := congrArg Fin.val h
              dsimp only [ins] at hval
              split at hval <;> split at hval <;> (dsimp only at hval; apply Fin.ext; omega)
            let proj : (Fin (m + 1) → Bool) → (Fin m → Bool) := fun v i =>
              let v' := if v j0 then (f2VecMod (m + 1)).add v u else v
              v' (ins i)
            let rest' := rest.map proj
            have hlen' : rest'.length = k := by simp [rest'] at hlen ⊢; omega
            rcases ih m rest' hlen' (by omega) with ⟨y, ⟨i0, hi0⟩, horth'⟩
            let baseSum : Fin (m + 1) → Bool :=
              (List.finRange m).foldr (fun i acc =>
                if y i then (f2VecMod (m + 1)).add (basisF2 (m + 1) (ins i)) acc else acc)
                (f2VecMod (m + 1)).zero
            let x : Fin (m + 1) → Bool :=
              if dotF2 (m + 1) u baseSum then (f2VecMod (m + 1)).add (basisF2 (m + 1) j0) baseSum
              else baseSum
            -- Compute dotF2 (m + 1) v baseSum = dotF2 m (fun i => v (ins i)) y
            have hdot_base : ∀ v : Fin (m + 1) → Bool,
                dotF2 (m + 1) v baseSum = dotF2 m (fun i => v (ins i)) y := by
              intro v
              have hcomm : ∀ w1 w2, dotF2 (m + 1) w1 w2 = dotF2 (m + 1) w2 w1 := by
                intro w1 w2
                unfold dotF2
                induction (List.finRange (m + 1)) with
                | nil => rfl
                | cons b tb ihb => simp only [List.foldr_cons, ihb, Bool.and_comm]
              have hfold : ∀ L : List (Fin m),
                  dotF2 (m + 1) v (L.foldr (fun i acc =>
                    if y i then (f2VecMod (m + 1)).add (basisF2 (m + 1) (ins i)) acc else acc)
                    (f2VecMod (m + 1)).zero) =
                  L.foldr (fun i acc => xor (v (ins i) && y i) acc) false := by
                intro L
                induction L with
                | nil => exact dotF2_zero_right (m + 1) v
                | cons a t iht =>
                  change dotF2 (m + 1) v (if y a = true then (f2VecMod (m + 1)).add (basisF2 (m + 1) (ins a)) _ else _) =
                    xor (v (ins a) && y a) (t.foldr (fun i acc => xor (v (ins i) && y i) acc) false)
                  cases hy : y a
                  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_xor, iht]
                  · simp only [↓reduceIte, Bool.and_true]
                    rw [dotF2_add_right, hcomm, dotF2_basis, iht]
              exact hfold (List.finRange m)
            have hdot_j0 : ∀ v : Fin (m + 1) → Bool,
                dotF2 (m + 1) v (basisF2 (m + 1) j0) = v j0 := by
              intro v
              have hcomm : ∀ w1 w2, dotF2 (m + 1) w1 w2 = dotF2 (m + 1) w2 w1 := by
                intro w1 w2
                unfold dotF2
                induction (List.finRange (m + 1)) with
                | nil => rfl
                | cons b tb ihb => simp only [List.foldr_cons, ihb, Bool.and_comm]
              rw [hcomm, dotF2_basis]
            have hdot_u : dotF2 (m + 1) u x = false := by
              dsimp only [x]
              cases hdu : dotF2 (m + 1) u baseSum
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact hdu
              · simp only [↓reduceIte]; rw [dotF2_add_right, hdot_j0, hj0, hdu]; rfl
            -- Check x (ins i0) = true!
            have hx_ins : x (ins i0) = true := by
              have hbase_ins : baseSum (ins i0) = true := by
                have h1 := hdot_base (basisF2 (m + 1) (ins i0))
                rw [dotF2_basis] at h1
                have hfun : (fun i => basisF2 (m + 1) (ins i0) (ins i)) = basisF2 m i0 := by
                  funext i
                  unfold basisF2
                  have hinj : ins i = ins i0 ↔ i = i0 := ⟨hins_inj i i0, fun h => by rw [h]⟩
                  simp [hinj]
                rw [hfun, dotF2_basis] at h1
                rw [h1, hi0]
              dsimp only [x]
              cases dotF2 (m + 1) u baseSum
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact hbase_ins
              · simp only [↓reduceIte, f2VecMod, basisF2, hins_ne i0, decide_false, Bool.false_xor, hbase_ins]
            refine ⟨x, ⟨ins i0, hx_ins⟩, fun v hv => ?_⟩
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact hdot_u
            · have hv_orth := horth' (proj v) (List.mem_map_of_mem hv')
              dsimp only [proj] at hv_orth
              cases hvj : v j0
              · simp only [hvj, Bool.false_eq_true, ↓reduceIte] at hv_orth
                dsimp only [x]
                cases dotF2 (m + 1) u baseSum
                · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hdot_base, hv_orth]
                · simp only [↓reduceIte]; rw [dotF2_add_right, hdot_j0, hvj, hdot_base, hv_orth]; rfl
              · simp only [hvj, ↓reduceIte] at hv_orth
                let vu : Fin (m + 1) → Bool := (f2VecMod (m + 1)).add v u
                have hvu : dotF2 (m + 1) vu x = false := by
                  have hvu_j0 : vu j0 = false := by
                    simp [vu, f2VecMod, hvj, hj0]
                  dsimp only [x]
                  cases dotF2 (m + 1) u baseSum
                  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hdot_base vu]; exact hv_orth
                  · simp only [↓reduceIte]; rw [dotF2_add_right, hdot_j0 vu, hvu_j0, hdot_base vu, hv_orth]; rfl
                change dotF2 (m + 1) ((f2VecMod (m + 1)).add v u) x = false at hvu
                rw [dotF2_add_left, hdot_u, Bool.xor_false] at hvu
                exact hvu
  intro r us hle
  exact hgen us.length (r + 1) us rfl (Nat.lt_succ_of_le hle)

private lemma part3 :
    ∃ S : CoalgInvSys f2Ring,
      (∀ i d y, ∃ x, ((S.step i).degMap d).toFun x = y) ∧
      (∃ ω : (invLimMod S 2).carrier,
        ∀ t : (modTensor (invLimMod S 1) (invLimMod S 1)).carrier,
          tensorLimCmp S 1 1 t ≠ invLimComulRaw S 1 1 ω) ∧
      (LimCoalgStruct S → False) := by
  have hnot_in_img :
      ∃ ω : (invLimMod cexSys 2).carrier,
        ∀ t : (modTensor (invLimMod cexSys 1) (invLimMod cexSys 1)).carrier,
          tensorLimCmp cexSys 1 1 t ≠ invLimComulRaw cexSys 1 1 ω := by
    let ω : (invLimMod cexSys 2).carrier := ⟨fun _ => true, fun _ => rfl⟩
    refine ⟨ω, ?_⟩
    refine Quot.ind (fun l h => ?_)
    let r := l.length
    let n := r + 1
    let us : List (Fin n → Bool) := l.map (fun p => p.1.1 n)
    have hlen : us.length ≤ r := Nat.le_of_eq (List.length_map _)
    rcases exists_nonzero_orth_f2 r us hlen with ⟨x, ⟨j0, hj0⟩, horth⟩
    have hAtN := congrArg (fun seq => evalTensorF2 n x (basisF2 n j0) (seq.1 n)) h
    have hLHS : evalTensorF2 n x (basisF2 n j0)
        ((tensorLimCmp cexSys 1 1 (Quot.mk _ l)).1 n) = false := by
      change (l.map (fun p => (p.1.1 n, p.2.1 n))).foldr
          (fun p acc => xor (dotF2 n p.1 x && dotF2 n p.2 (basisF2 n j0)) acc) false = false
      rw [List.foldr_map]
      have hfold : ∀ (l' : List ((invLimMod cexSys 1).carrier × (invLimMod cexSys 1).carrier)),
          (∀ p ∈ l', dotF2 n (p.1.1 n) x = false) →
          l'.foldr (fun p acc => xor (dotF2 n (p.1.1 n) x && dotF2 n (p.2.1 n) (basisF2 n j0)) acc) false = false := by
        intro l' hl'
        induction l' with
        | nil => rfl
        | cons a t ih =>
          simp only [List.foldr_cons, hl' a List.mem_cons_self, Bool.false_and, Bool.false_xor]
          exact ih (fun p hp => hl' p (List.mem_cons_of_mem a hp))
      exact hfold l (fun p hp => horth (p.1.1 n) (List.mem_map_of_mem hp))
    have hRHS : evalTensorF2 n x (basisF2 n j0) ((invLimComulRaw cexSys 1 1 ω).1 n) = true := by
      dsimp only [invLimComulRaw, cexSys, cexObj, cexComul, ω]
      rw [evalTensorF2_id, hj0]
    rw [hLHS, hRHS] at hAtN
    exact Bool.noConfusion hAtN
  refine ⟨cexSys, ?_, hnot_in_img, ?_⟩
  · -- Surjectivity of cexStep in every degree
    intro i d y
    cases d with
    | zero => exact ⟨y, rfl⟩
    | succ d =>
      cases d with
      | zero =>
        let y' : Fin i → Bool := y
        refine ⟨fun j => if h : j.1 < i then y' ⟨j.1, h⟩ else false, ?_⟩
        funext j
        change (if h : j.1 < i then y' ⟨j.1, h⟩ else false) = y' j
        rw [dif_pos j.2]
      | succ d =>
        cases d with
        | zero => exact ⟨y, rfl⟩
        | succ _ => exact ⟨y, rfl⟩
  · -- LimCoalgStruct cexSys → False
    intro L
    rcases hnot_in_img with ⟨ω, hω⟩
    exact hω ((L.comul 1 1).toFun ω) (Subtype.ext (funext fun i => L.compat_comul i 1 1 ω))

end OMA_mo_460734

theorem OMA.solution : type_of% @OMA.S_mo_460734.main := by
  exact ⟨OMA_mo_460734.part1, OMA_mo_460734.part2, OMA_mo_460734.part3⟩
