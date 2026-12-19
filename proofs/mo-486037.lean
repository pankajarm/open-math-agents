import OMAStatements.S_mo_486037
import Mathlib

-- Credit: @pankajarm

open ComplexConjugate

namespace OMA.S_mo_486037


theorem quotHomotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s : Setoid X}
    (f g : C(Quotient s, Y)) (H : unitInterval × X → Y) (hH : Continuous H)
    (h0 : ∀ x, H (0, x) = f (Quotient.mk s x)) (h1 : ∀ x, H (1, x) = g (Quotient.mk s x))
    (hinv : ∀ t x y, x ≈ y → H (t, x) = H (t, y)) : f.Homotopic g := by
  let G : unitInterval × Quotient s → Y := fun p =>
    Quotient.lift (fun x => H (p.1, x)) (fun x y h => hinv p.1 x y h) p.2
  have hG : Continuous G := by
    apply (isQuotientMap_quotient_mk' (s := s)).continuous_lift_prod_right
    exact hH
  exact ⟨{ toFun := G, continuous_toFun := hG,
           map_zero_left := fun q => by
             induction q using Quotient.inductionOn with | h x => exact h0 x
           map_one_left := fun q => by
             induction q using Quotient.inductionOn with | h x => exact h1 x }⟩

noncomputable def sigmaHom {X Y : ℕ → Type} [∀ k, TopologicalSpace (X k)]
    [∀ k, TopologicalSpace (Y k)] (f g : ∀ k, C(X k, Y k)) (H : ∀ k, (f k).Homotopy (g k)) :
    ContinuousMap.Homotopy (⟨fun p => ⟨p.1, f p.1 p.2⟩,
        continuous_sigma fun k => continuous_sigmaMk.comp (f k).continuous⟩ :
        C(Σ k, X k, Σ k, Y k))
      ⟨fun p => ⟨p.1, g p.1 p.2⟩, continuous_sigma fun k => continuous_sigmaMk.comp (g k).continuous⟩ where
  toFun p := ⟨p.2.1, H p.2.1 (p.1, p.2.2)⟩
  continuous_toFun := by
    let D : (Σ k, X k × unitInterval) → Σ k, Y k := fun q => ⟨q.1, H q.1 (q.2.2, q.2.1)⟩
    have hD : Continuous D := continuous_sigma fun k =>
      continuous_sigmaMk.comp ((H k).continuous.comp continuous_swap)
    have : (fun p : unitInterval × (Σ k, X k) => (⟨p.2.1, H p.2.1 (p.1, p.2.2)⟩ : Σ k, Y k)) =
        D ∘ (Homeomorph.sigmaProdDistrib (X := X) (Y := unitInterval)) ∘ Prod.swap := by
      funext ⟨t, ⟨k, x⟩⟩; rfl
    rw [this]
    exact hD.comp ((Homeomorph.sigmaProdDistrib).continuous.comp continuous_swap)
  map_zero_left p := by
    obtain ⟨k, x⟩ := p
    show (⟨k, H k (0, x)⟩ : Σ k, Y k) = ⟨k, f k x⟩
    rw [ContinuousMap.Homotopy.apply_zero]
  map_one_left p := by
    obtain ⟨k, x⟩ := p
    show (⟨k, H k (1, x)⟩ : Σ k, Y k) = ⟨k, g k x⟩
    rw [ContinuousMap.Homotopy.apply_one]

noncomputable def sigmaHE {X Y : ℕ → Type} [∀ k, TopologicalSpace (X k)]
    [∀ k, TopologicalSpace (Y k)] (e : ∀ k, ContinuousMap.HomotopyEquiv (X k) (Y k)) :
    ContinuousMap.HomotopyEquiv (Σ k, X k) (Σ k, Y k) where
  toFun := ⟨fun p => ⟨p.1, (e p.1).toFun p.2⟩,
    continuous_sigma fun k => continuous_sigmaMk.comp (e k).toFun.continuous⟩
  invFun := ⟨fun p => ⟨p.1, (e p.1).invFun p.2⟩,
    continuous_sigma fun k => continuous_sigmaMk.comp (e k).invFun.continuous⟩
  left_inv := by
    have := sigmaHom (fun k => ((e k).invFun.comp (e k).toFun)) (fun k => ContinuousMap.id _)
      (fun k => (e k).left_inv.some)
    exact ⟨this⟩
  right_inv := by
    have := sigmaHom (fun k => ((e k).toFun.comp (e k).invFun)) (fun k => ContinuousMap.id _)
      (fun k => (e k).right_inv.some)
    exact ⟨this⟩

def sigmaHomeo {X Y : ℕ → Type} [∀ k, TopologicalSpace (X k)]
    [∀ k, TopologicalSpace (Y k)] (e : ∀ k, X k ≃ₜ Y k) : (Σ k, X k) ≃ₜ (Σ k, Y k) where
  toEquiv := Equiv.sigmaCongrRight (fun k => (e k).toEquiv)
  continuous_toFun := continuous_sigma fun k => continuous_sigmaMk.comp (e k).continuous
  continuous_invFun := continuous_sigma fun k => continuous_sigmaMk.comp (e k).symm.continuous

/-! Part 2 -/

theorem s0_lab (b : sphereZero.carrier) (h : b ≠ sphereZero.base) : b = true := by
  revert b h
  show ∀ b : Bool, b ≠ false → b = true
  decide

theorem tnb : ∀ x : sphereZero.carrier, x = true → x ≠ sphereZero.base := by
  show ∀ b : Bool, b = true → b ≠ false
  decide

def labConfFwd (n k : ℕ) : LabeledUnorderedConf n sphereZero k → UnorderedConf n k :=
  Quotient.lift (fun p => Quotient.mk (confPermSetoid n k) ⟨p.val.1, p.property.1⟩)
    (fun p q ⟨σ, h1, _⟩ => Quotient.sound ⟨σ, h1⟩)

def labConfBwd (n k : ℕ) : UnorderedConf n k → LabeledUnorderedConf n sphereZero k :=
  Quotient.lift (fun p => Quotient.mk (labeledPermSetoid n sphereZero k)
      ⟨(p.val, fun _ => true), p.property, fun _ => tnb _ rfl⟩)
    (fun p q ⟨σ, h1⟩ => Quotient.sound ⟨σ, h1, fun _ => rfl⟩)

def labConfHomeo (n k : ℕ) : LabeledUnorderedConf n sphereZero k ≃ₜ UnorderedConf n k where
  toFun := labConfFwd n k
  invFun := labConfBwd n k
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h p =>
      apply Quotient.sound
      refine ⟨Equiv.refl _, fun _ => rfl, fun i => ?_⟩
      exact (s0_lab _ (p.property.2 i)).symm
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h p => rfl
  continuous_toFun := by
    apply Continuous.quotient_lift
    exact continuous_quotient_mk'.comp
      (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _)
  continuous_invFun := by
    apply Continuous.quotient_lift
    exact continuous_quotient_mk'.comp
      (Continuous.subtype_mk (Continuous.prodMk continuous_subtype_val continuous_const) _)

def labSegFwd (m k : ℕ) : LabeledBoundedUnorderedConf m sphereZero k → BoundedUnorderedConf m k :=
  Quotient.lift (fun p => Quotient.mk (boundedPermSetoid m k)
      ⟨(p.val.1, p.val.2.1), p.property.1, p.property.2.1, p.property.2.2.1⟩)
    (fun p q ⟨hL, σ, h1, _⟩ => Quotient.sound ⟨hL, σ, h1⟩)

def labSegBwd (m k : ℕ) : BoundedUnorderedConf m k → LabeledBoundedUnorderedConf m sphereZero k :=
  Quotient.lift (fun p => Quotient.mk (labeledBoundedPermSetoid m sphereZero k)
      ⟨(p.val.1, p.val.2, fun _ => true), p.property.1, p.property.2.1, p.property.2.2,
        fun _ => tnb _ rfl⟩)
    (fun p q ⟨hL, σ, h1⟩ => Quotient.sound ⟨hL, σ, h1, fun _ => rfl⟩)

def labSegHomeo (m k : ℕ) : LabeledBoundedUnorderedConf m sphereZero k ≃ₜ BoundedUnorderedConf m k where
  toFun := labSegFwd m k
  invFun := labSegBwd m k
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h p =>
      apply Quotient.sound
      refine ⟨rfl, Equiv.refl _, fun _ => rfl, fun i => ?_⟩
      exact (s0_lab _ (p.property.2.2.2 i)).symm
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h p => rfl
  continuous_toFun := by
    apply Continuous.quotient_lift
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
    exact Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.quotient_lift
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
    exact Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
      (Continuous.prodMk (continuous_snd.comp continuous_subtype_val) continuous_const)

theorem part2 : (∀ n : ℕ, Nonempty (LabeledConfSpace n sphereZero ≃ₜ ConfSpace n)) ∧
     (∀ m : ℕ, ∃ Φ : LabeledSegalMonoid m sphereZero ≃ₜ SegalMonoid m,
       Φ (labeledSegalOne m sphereZero) = segalOne m ∧
       ∀ a b : LabeledSegalMonoid m sphereZero,
         Φ (labeledSegalMul a b) = segalMul (Φ a) (Φ b)) := by
  refine ⟨fun n => ⟨sigmaHomeo (fun k => labConfHomeo n k)⟩, fun m =>
    ⟨sigmaHomeo (fun k => labSegHomeo m k), rfl, ?_⟩⟩
  rintro ⟨ka, qa⟩ ⟨kb, qb⟩
  induction qa using Quotient.inductionOn with
  | h pa =>
  induction qb using Quotient.inductionOn with
  | h pb => rfl

/-! Monoid laws -/

theorem seg_eq {m k k' : ℕ} (h : k = k') (p : BoundedOrderedConf m k)
    (p' : BoundedOrderedConf m k') (hL : p.val.1 = p'.val.1)
    (hx : ∀ i, p.val.2 i = p'.val.2 (Fin.cast h i)) :
    (⟨k, Quotient.mk _ p⟩ : SegalMonoid m) = ⟨k', Quotient.mk _ p'⟩ := by
  subst h
  congr 1
  exact Quotient.sound ⟨hL, Equiv.refl _, fun i => by simpa using hx i⟩

theorem shift_shift {m : ℕ} (a b : ℝ) (v : Fin (m + 1) → ℝ) :
    shiftFirstCoord a (shiftFirstCoord b v) = shiftFirstCoord (a + b) v := by
  funext c
  by_cases hc : c = 0
  · subst hc; simp [shiftFirstCoord]; ring
  · simp [shiftFirstCoord, hc]

theorem shift_zero {m : ℕ} (v : Fin (m + 1) → ℝ) : shiftFirstCoord 0 v = v := by
  funext c
  by_cases hc : c = 0
  · subst hc; simp [shiftFirstCoord]
  · simp [shiftFirstCoord, hc]

theorem seg_assoc (m : ℕ) (a b c : SegalMonoid m) :
    segalMul (segalMul a b) c = segalMul a (segalMul b c) := by
  obtain ⟨ka, qa⟩ := a
  obtain ⟨kb, qb⟩ := b
  obtain ⟨kc, qc⟩ := c
  induction qa using Quotient.inductionOn with
  | h pa =>
  induction qb using Quotient.inductionOn with
  | h pb =>
  induction qc using Quotient.inductionOn with
  | h pc =>
  apply seg_eq (Nat.add_assoc ka kb kc)
  · simp [concatBounded]; ring
  · intro i
    refine Fin.addCases (fun i1 => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i0 => ?_) (fun j0 => ?_) i1
      · have : Fin.cast (Nat.add_assoc ka kb kc) (Fin.castAdd kc (Fin.castAdd kb i0)) =
            Fin.castAdd (kb + kc) i0 := Fin.ext (by simp)
        rw [this]
        show Fin.addCases (motive := fun _ => Fin (m + 1) → ℝ)
          (Fin.addCases (motive := fun _ => Fin (m + 1) → ℝ) pa.val.2
            (fun j => shiftFirstCoord pa.val.1 (pb.val.2 j)))
          (fun j => shiftFirstCoord (pa.val.1 + pb.val.1) (pc.val.2 j))
          (Fin.castAdd kc (Fin.castAdd kb i0)) =
          Fin.addCases (motive := fun _ => Fin (m + 1) → ℝ) pa.val.2
          (fun j => shiftFirstCoord pa.val.1 (Fin.addCases (motive := fun _ => Fin (m + 1) → ℝ)
            pb.val.2 (fun j => shiftFirstCoord pb.val.1 (pc.val.2 j)) j))
          (Fin.castAdd (kb + kc) i0)
        rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]
      · have : Fin.cast (Nat.add_assoc ka kb kc) (Fin.castAdd kc (Fin.natAdd ka j0)) =
            Fin.natAdd ka (Fin.castAdd kc j0) := Fin.ext (by simp)
        rw [this]
        show Fin.addCases (motive := fun _ => Fin (m + 1) → ℝ)
          (Fin.addCases (motive := fun _ => Fin (m + 1) → ℝ) pa.val.2
            (fun j => shiftFirstCoord pa.val.1 (pb.val.2 j)))
          (fun j => shiftFirstCoord (pa.val.1 + pb.val.1) (pc.val.2 j))
          (Fin.castAdd kc (Fin.natAdd ka j0)) =
          Fin.addCases (motive := fun _ => Fin (m + 1) → ℝ) pa.val.2
          (fun j => shiftFirstCoord pa.val.1 (Fin.addCases (motive := fun _ => Fin (m + 1) → ℝ)
            pb.val.2 (fun j => shiftFirstCoord pb.val.1 (pc.val.2 j)) j))
          (Fin.natAdd ka (Fin.castAdd kc j0))
        rw [Fin.addCases_left, Fin.addCases_right, Fin.addCases_right, Fin.addCases_left]
    · have : Fin.cast (Nat.add_assoc ka kb kc) (Fin.natAdd (ka + kb) j) =
          Fin.natAdd ka (Fin.natAdd kb j) := Fin.ext (by simp; ring)
      rw [this]
      show Fin.addCases (motive := fun _ => Fin (m + 1) → ℝ)
          (Fin.addCases (motive := fun _ => Fin (m + 1) → ℝ) pa.val.2
            (fun j => shiftFirstCoord pa.val.1 (pb.val.2 j)))
          (fun j => shiftFirstCoord (pa.val.1 + pb.val.1) (pc.val.2 j))
          (Fin.natAdd (ka + kb) j) =
          Fin.addCases (motive := fun _ => Fin (m + 1) → ℝ) pa.val.2
          (fun j => shiftFirstCoord pa.val.1 (Fin.addCases (motive := fun _ => Fin (m + 1) → ℝ)
            pb.val.2 (fun j => shiftFirstCoord pb.val.1 (pc.val.2 j)) j))
          (Fin.natAdd ka (Fin.natAdd kb j))
      rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right, shift_shift]

theorem seg_one_mul (m : ℕ) (a : SegalMonoid m) : segalMul (segalOne m) a = a := by
  obtain ⟨k, q⟩ := a
  induction q using Quotient.inductionOn with
  | h p =>
  apply seg_eq (Nat.zero_add k)
  · simp [concatBounded, segalOne]
  · intro i
    refine Fin.addCases (fun i0 => Fin.elim0 i0) (fun j => ?_) i
    have : Fin.cast (Nat.zero_add k) (Fin.natAdd 0 j) = j := Fin.ext (by simp)
    rw [this]
    simp only [concatBounded, Fin.addCases_right, segalOne, shift_zero]

theorem seg_mul_one (m : ℕ) (a : SegalMonoid m) : segalMul a (segalOne m) = a := by
  obtain ⟨k, q⟩ := a
  induction q using Quotient.inductionOn with
  | h p =>
  apply seg_eq (Nat.add_zero k)
  · simp [concatBounded, segalOne]
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j0 => Fin.elim0 j0) i
    have : Fin.cast (Nat.add_zero k) (Fin.castAdd 0 j) = j := Fin.ext (by simp)
    rw [this]
    exact Fin.addCases_left (motive := fun _ => Fin (m + 1) → ℝ) (m := k) (n := 0) (left := p.val.2)
      (right := fun j => shiftFirstCoord p.val.1 (Fin.elim0 j)) j

/-! Part 1: homotopy equivalence C'_{m+1} ≃ C_{m+1} -/

def Ssum {m k : ℕ} (x : Fin k → Fin (m + 1) → ℝ) : ℝ := ∑ i, |x i 0|

theorem Ssum_nonneg {m k : ℕ} (x : Fin k → Fin (m + 1) → ℝ) : 0 ≤ Ssum x :=
  Finset.sum_nonneg (fun i _ => abs_nonneg _)

theorem abs_le_Ssum {m k : ℕ} (x : Fin k → Fin (m + 1) → ℝ) (i : Fin k) : |x i 0| ≤ Ssum x :=
  Finset.single_le_sum (f := fun i => |x i 0|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem Ssum_perm {m k : ℕ} (x y : Fin k → Fin (m + 1) → ℝ) (σ : Equiv.Perm (Fin k))
    (h : ∀ i, x (σ i) = y i) : Ssum x = Ssum y := by
  unfold Ssum
  rw [← Equiv.sum_comp σ (fun i => |x i 0|)]
  simp [h]

theorem Ssum_cont (m k : ℕ) : Continuous (fun x : Fin k → Fin (m + 1) → ℝ => Ssum x) := by
  unfold Ssum
  fun_prop

theorem shift_cont (m : ℕ) :
    Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) => shiftFirstCoord p.1 p.2) := by
  apply continuous_pi
  intro j
  by_cases hj : j = 0
  · subst hj; simp only [shiftFirstCoord, if_true]; fun_prop
  · simp only [shiftFirstCoord, hj, if_false]; fun_prop

theorem shift_inj {m : ℕ} (a : ℝ) : Function.Injective (shiftFirstCoord (m := m) a) := by
  intro v w h
  funext c
  have := congrFun h c
  by_cases hc : c = 0
  · subst hc; simp only [shiftFirstCoord, if_true] at this; linarith
  · simpa [shiftFirstCoord, hc] using this

theorem shift_apply0 {m : ℕ} (a : ℝ) (v : Fin (m + 1) → ℝ) : shiftFirstCoord a v 0 = v 0 + a := by
  simp [shiftFirstCoord]

def fwdB (m k : ℕ) : BoundedUnorderedConf m k → UnorderedConf (m + 1) k :=
  Quotient.lift (fun p => Quotient.mk (confPermSetoid (m + 1) k) ⟨p.val.2, p.property.2.1⟩)
    (fun _ _ ⟨_, s, h⟩ => Quotient.sound ⟨s, h⟩)

theorem fwdB_cont (m k : ℕ) : Continuous (fwdB m k) := by
  apply Continuous.quotient_lift
  exact continuous_quotient_mk'.comp
    (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)

def hRaw {m k : ℕ} (t L : ℝ) (x : Fin k → Fin (m + 1) → ℝ) : ℝ × (Fin k → Fin (m + 1) → ℝ) :=
  ((1 - t) * (2 * Ssum x + 2) + t * L, fun i => shiftFirstCoord ((1 - t) * (Ssum x + 1)) (x i))

theorem hRaw_prop {m k : ℕ} (t L : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : Fin k → Fin (m + 1) → ℝ)
    (hL : 0 ≤ L) (hx : Function.Injective x) (hb : ∀ i, 0 < x i 0 ∧ x i 0 < L ∨ t = 0) :
    0 ≤ (hRaw t L x).1 ∧ Function.Injective (hRaw t L x).2 ∧
      ∀ i, 0 < (hRaw t L x).2 i 0 ∧ (hRaw t L x).2 i 0 < (hRaw t L x).1 := by
  have hS := Ssum_nonneg x
  refine ⟨?_, ?_, fun i => ?_⟩
  · simp only [hRaw]; nlinarith
  · intro i j h
    exact hx (shift_inj _ h)
  · simp only [hRaw, shift_apply0]
    have h1 := abs_le_Ssum x i
    have h2 := neg_abs_le (x i 0)
    have h3 := le_abs_self (x i 0)
    rcases hb i with ⟨hp, hq⟩ | ht
    · constructor
      · nlinarith
      · rcases eq_or_lt_of_le ht1 with h | h
        · subst h; nlinarith
        · nlinarith
    · subst ht; constructor <;> nlinarith

def bwdRaw {m k : ℕ} (x : OrderedConf (m + 1) k) : BoundedOrderedConf m k :=
  ⟨hRaw 0 0 x.val, hRaw_prop 0 0 le_rfl zero_le_one x.val le_rfl x.property (fun _ => Or.inr rfl)⟩

def bwdB (m k : ℕ) : UnorderedConf (m + 1) k → BoundedUnorderedConf m k :=
  Quotient.lift (fun x => Quotient.mk (boundedPermSetoid m k) (bwdRaw x))
    (fun x y ⟨s, h⟩ => Quotient.sound ⟨by simp [bwdRaw, hRaw, Ssum_perm x.val y.val s h], s,
      fun i => by simp [bwdRaw, hRaw, Ssum_perm x.val y.val s h, h]⟩)

theorem hRaw_cont (m k : ℕ) : Continuous (fun p : ℝ × ℝ × (Fin k → Fin (m + 1) → ℝ) =>
    hRaw p.1 p.2.1 p.2.2) := by
  unfold hRaw
  have hS := Ssum_cont m k
  refine Continuous.prodMk (by fun_prop) (continuous_pi fun i => ?_)
  exact (shift_cont m).comp (Continuous.prodMk (by fun_prop) (by fun_prop))

theorem bwdB_cont (m k : ℕ) : Continuous (bwdB m k) := by
  apply Continuous.quotient_lift
  refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
  exact (hRaw_cont m k).comp (Continuous.prodMk continuous_const
    (Continuous.prodMk continuous_const continuous_subtype_val))

noncomputable def segHE (m k : ℕ) :
    ContinuousMap.HomotopyEquiv (BoundedUnorderedConf m k) (UnorderedConf (m + 1) k) where
  toFun := ⟨fwdB m k, fwdB_cont m k⟩
  invFun := ⟨bwdB m k, bwdB_cont m k⟩
  left_inv := by
    refine quotHomotopic _ _ (fun p => Quotient.mk (boundedPermSetoid m k)
      ⟨hRaw p.1.val p.2.val.1 p.2.val.2, hRaw_prop _ _ p.1.2.1 p.1.2.2 _ p.2.property.1
        p.2.property.2.1 (fun i => Or.inl (p.2.property.2.2 i))⟩) ?_ ?_ ?_ ?_
    · refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
      exact (hRaw_cont m k).comp (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
        (Continuous.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
    · intro x
      show _ = Quotient.mk _ (bwdRaw ⟨x.val.2, x.property.2.1⟩)
      congr 1
      apply Subtype.ext
      simp [bwdRaw, hRaw]
    · intro x
      show _ = Quotient.mk _ x
      congr 1
      apply Subtype.ext
      simp only [hRaw, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, shift_zero]
    · rintro t x y ⟨hL, s, h⟩
      apply Quotient.sound
      have hS := Ssum_perm x.val.2 y.val.2 s h
      refine ⟨by simp [hRaw, hS, hL], s, fun i => ?_⟩
      simp [hRaw, hS, h]
  right_inv := by
    have hSc := Ssum_cont m k
    refine quotHomotopic _ _ (fun p => Quotient.mk (confPermSetoid (m + 1) k)
      ⟨fun i => shiftFirstCoord ((1 - p.1.val) * (Ssum p.2.val + 1)) (p.2.val i),
        fun i j h => p.2.property (shift_inj _ h)⟩) ?_ ?_ ?_ ?_
    · refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
      refine continuous_pi fun i => ?_
      refine (shift_cont m).comp (Continuous.prodMk ?_ ?_)
      · have h1 : Continuous (fun p : unitInterval × OrderedConf (m + 1) k => Ssum p.2.val) :=
          hSc.comp (continuous_subtype_val.comp continuous_snd)
        have h2 : Continuous (fun p : unitInterval × OrderedConf (m + 1) k => (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        exact (continuous_const.sub h2).mul (h1.add continuous_const)
      · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    · intro x
      rfl
    · intro x
      show _ = Quotient.mk _ x
      congr 1
      apply Subtype.ext
      funext i
      simp only [Set.Icc.coe_one, sub_self, zero_mul, shift_zero]
    · rintro t x y ⟨s, h⟩
      apply Quotient.sound
      have hS := Ssum_perm x.val y.val s h
      exact ⟨s, fun i => by simp [hS, h]⟩

theorem part1 (m : ℕ) : Nonempty (ContinuousMap.HomotopyEquiv (SegalMonoid m) (ConfSpace (m + 1))) :=
  ⟨sigmaHE (fun k => segHE m k)⟩

/-! Part 3: C_{1,k} is contractible -/

noncomputable def rk {k : ℕ} (x : Fin k → Fin 1 → ℝ) (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun j => x j 0 < x i 0)).card

theorem rk_lt_rk {k : ℕ} (x : Fin k → Fin 1 → ℝ) (i j : Fin k) (h : x i 0 < x j 0) :
    rk x i < rk x j := by
  unfold rk
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simp [h], by simp⟩
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    linarith

theorem rk_lt_k {k : ℕ} (x : Fin k → Fin 1 → ℝ) (i : Fin k) : rk x i < k := by
  unfold rk
  calc _ < (Finset.univ : Finset (Fin k)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
        exact ⟨i, Finset.mem_univ _, by simp⟩
    _ = k := by simp

theorem val_ne_of_inj {k : ℕ} (x : Fin k → Fin 1 → ℝ) (hx : Function.Injective x) (i j : Fin k)
    (hij : i ≠ j) : x i 0 ≠ x j 0 := by
  intro h
  apply hij
  apply hx
  funext c
  have : c = 0 := Subsingleton.elim _ _
  subst this
  exact h

theorem rk_inj {k : ℕ} (x : Fin k → Fin 1 → ℝ) (hx : Function.Injective x) :
    Function.Injective (rk x) := by
  intro i j h
  by_contra hij
  rcases lt_or_gt_of_ne (val_ne_of_inj x hx i j hij) with h1 | h1
  · have := rk_lt_rk x i j h1; omega
  · have := rk_lt_rk x j i h1; omega

theorem rk_perm {k : ℕ} (x y : Fin k → Fin 1 → ℝ) (s : Equiv.Perm (Fin k))
    (h : ∀ i, x (s i) = y i) (i : Fin k) : rk x (s i) = rk y i := by
  unfold rk
  symm
  apply Finset.card_bij (fun j _ => s j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [h, h]; exact hj
  · intro a _ b _ hab; exact s.injective hab
  · intro j hj
    refine ⟨s.symm j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [← h, ← h]; simpa using hj

theorem rk_cont {k : ℕ} (i : Fin k) :
    Continuous (fun x : OrderedConf 1 k => (rk x.val i : ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro x0
  have hev : ∀ᶠ x in nhds x0, rk x.val i = rk x0.val i := by
    have hj : ∀ j : Fin k, ∀ᶠ x in nhds x0,
        (x.val j 0 < x.val i 0 ↔ x0.val j 0 < x0.val i 0) := by
      intro j
      have cj : Continuous (fun x : OrderedConf 1 k => x.val j 0) :=
        (continuous_apply 0).comp ((continuous_apply j).comp continuous_subtype_val)
      have ci : Continuous (fun x : OrderedConf 1 k => x.val i 0) :=
        (continuous_apply 0).comp ((continuous_apply i).comp continuous_subtype_val)
      by_cases hji : j = i
      · subst hji; exact Filter.Eventually.of_forall (fun x => by simp)
      · rcases lt_or_gt_of_ne (val_ne_of_inj x0.val x0.property j i hji) with h1 | h1
        · exact (cj.continuousAt.eventually_lt ci.continuousAt h1).mono
            (fun x hx => by simp [hx, h1])
        · exact (ci.continuousAt.eventually_lt cj.continuousAt h1).mono
            (fun x hx => by simp [not_lt.2 hx.le, not_lt.2 h1.le])
    rw [← Filter.eventually_all] at hj
    refine hj.mono (fun x hx => ?_)
    unfold rk
    congr 1
    exact Finset.filter_congr (fun j _ => hx j)
  exact (continuousAt_const (y := (rk x0.val i : ℝ))).congr (hev.mono fun x hx => by simp [hx])

noncomputable def hC {k : ℕ} (t : ℝ) (x : Fin k → Fin 1 → ℝ) : Fin k → Fin 1 → ℝ :=
  fun i _ => (1 - t) * x i 0 + t * (rk x i : ℝ)

theorem hC_inj {k : ℕ} (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : Fin k → Fin 1 → ℝ)
    (hx : Function.Injective x) : Function.Injective (hC t x) := by
  intro i j h
  by_contra hij
  have h0 := congrFun h 0
  simp only [hC] at h0
  have key : ∀ a b : Fin k, x a 0 < x b 0 →
      (1 - t) * x a 0 + t * (rk x a : ℝ) < (1 - t) * x b 0 + t * (rk x b : ℝ) := by
    intro a b hab
    have hr : (rk x a : ℝ) < rk x b := by exact_mod_cast rk_lt_rk x a b hab
    rcases eq_or_lt_of_le ht1 with h1 | h1
    · subst h1; linarith
    · nlinarith
  rcases lt_or_gt_of_ne (val_ne_of_inj x hx i j hij) with h1 | h1
  · have := key i j h1; linarith
  · have := key j i h1; linarith

noncomputable def c0 (k : ℕ) : UnorderedConf 1 k :=
  Quotient.mk _ ⟨fun i _ => (i : ℝ), by
    intro i j h
    have := congrFun h 0
    simp only [Nat.cast_inj] at this
    exact Fin.ext this⟩

theorem hC_one {k : ℕ} (x : OrderedConf 1 k) :
    Quotient.mk (confPermSetoid 1 k) ⟨hC 1 x.val, hC_inj 1 zero_le_one le_rfl x.val x.property⟩ =
      c0 k := by
  let ρ : Fin k → Fin k := fun i => ⟨rk x.val i, rk_lt_k x.val i⟩
  have hρ : Function.Injective ρ := fun i j h => rk_inj x.val x.property (congrArg Fin.val h)
  let e := Equiv.ofBijective ρ (Finite.injective_iff_bijective.mp hρ)
  apply Quotient.sound
  refine ⟨e.symm, fun i => ?_⟩
  funext c
  have h1 : (e (e.symm i)).val = i.val := by rw [e.apply_symm_apply]
  show (1 - 1) * x.val (e.symm i) 0 + 1 * (rk x.val (e.symm i) : ℝ) = (i : ℝ)
  have h2 : rk x.val (e.symm i) = i.val := h1
  rw [h2]; ring

noncomputable def part3HE (k : ℕ) : ContinuousMap.HomotopyEquiv (UnorderedConf 1 k) PUnit where
  toFun := ContinuousMap.const _ PUnit.unit
  invFun := ContinuousMap.const _ (c0 k)
  left_inv := by
    refine quotHomotopic _ _ (fun p => Quotient.mk (confPermSetoid 1 k)
      ⟨hC (1 - p.1.val) p.2.val, hC_inj _ (by linarith [p.1.2.2]) (by linarith [p.1.2.1])
        p.2.val p.2.property⟩) ?_ ?_ ?_ ?_
    · refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
      refine continuous_pi fun i => continuous_pi fun _ => ?_
      simp only [hC]
      have h1 := (rk_cont i).comp (continuous_snd (X := unitInterval) (Y := OrderedConf 1 k))
      have h2 : Continuous (fun p : unitInterval × OrderedConf 1 k => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have h3 : Continuous (fun p : unitInterval × OrderedConf 1 k => p.2.val i 0) :=
        (continuous_apply 0).comp ((continuous_apply i).comp
          (continuous_subtype_val.comp continuous_snd))
      exact ((continuous_const.sub (continuous_const.sub h2)).mul h3).add
        ((continuous_const.sub h2).mul h1)
    · intro x
      show _ = c0 k
      rw [← hC_one x]
      congr 2
      simp
    · intro x
      show _ = Quotient.mk _ x
      congr 1
      apply Subtype.ext
      funext i c
      have : c = 0 := Subsingleton.elim _ _
      subst this
      simp [hC]
    · rintro t x y ⟨s, h⟩
      apply Quotient.sound
      refine ⟨s, fun i => ?_⟩
      funext c
      simp only [hC]
      rw [rk_perm x.val y.val s h i, h]
  right_inv := by
    have : (ContinuousMap.const (UnorderedConf 1 k) PUnit.unit).comp
        (ContinuousMap.const PUnit (c0 k)) = ContinuousMap.id PUnit := by
      ext x
    rw [this]

theorem part3 : ∀ k : ℕ, Nonempty (ContinuousMap.HomotopyEquiv (UnorderedConf 1 k) PUnit) :=
  fun k => ⟨part3HE k⟩

/-! Part 4: C_{2,2} ≃ S^1 -/

def toC (p : Fin 2 → ℝ) : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I

def ofC (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]

theorem ofC_toC (p : Fin 2 → ℝ) : ofC (toC p) = p := by
  funext i; fin_cases i <;> simp [ofC, toC]

theorem toC_ofC (z : ℂ) : toC (ofC z) = z := by
  apply Complex.ext <;> simp [ofC, toC]

theorem ofC_inj {a b : ℂ} (h : ofC a = ofC b) : a = b := by
  rw [← toC_ofC a, h, toC_ofC]

theorem toC_cont : Continuous toC := by unfold toC; fun_prop

theorem ofC_cont : Continuous ofC := by
  apply continuous_pi
  intro i
  fin_cases i
  · show Continuous fun z : ℂ => z.re
    exact Complex.continuous_re
  · show Continuous fun z : ℂ => z.im
    exact Complex.continuous_im

def dC (x : Fin 2 → Fin 2 → ℝ) : ℂ := toC (x 0) - toC (x 1)

theorem dC_ne (x : OrderedConf 2 2) : dC x.val ≠ 0 := by
  intro h
  have h1 : toC (x.val 0) = toC (x.val 1) := sub_eq_zero.1 h
  have h2 : x.val 0 = x.val 1 := by rw [← ofC_toC (x.val 0), h1, ofC_toC]
  exact absurd (x.property h2) (by decide)

theorem dC_cont : Continuous (fun x : OrderedConf 2 2 => dC x.val) := by
  unfold dC
  exact (toC_cont.comp ((continuous_apply 0).comp continuous_subtype_val)).sub
    (toC_cont.comp ((continuous_apply 1).comp continuous_subtype_val))

theorem perm2 : ∀ s : Equiv.Perm (Fin 2), s = 1 ∨ s = Equiv.swap 0 1 := by decide

theorem inj2 {α : Type*} (f : Fin 2 → α) (h : f 0 ≠ f 1) : Function.Injective f := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h
  · exact absurd hij.symm h
  · rfl

noncomputable def Fraw (x : OrderedConf 2 2) : Circle := Circle.ofConjDivSelf (dC x.val) (dC_ne x)

theorem Fraw_coe (x : OrderedConf 2 2) : (Fraw x : ℂ) = conj (dC x.val) / dC x.val := rfl

theorem Fraw_resp (x y : OrderedConf 2 2)
    (h : ∃ s : Equiv.Perm (Fin 2), ∀ i, x.val (s i) = y.val i) : Fraw x = Fraw y := by
  obtain ⟨s, hs⟩ := h
  rcases perm2 s with rfl | rfl
  · have : x = y := Subtype.ext (funext fun i => by simpa using hs i)
    rw [this]
  · apply Circle.ext
    have h0 := hs 0
    have h1 := hs 1
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h0 h1
    rw [Fraw_coe, Fraw_coe]
    have : dC y.val = - dC x.val := by
      simp only [dC, ← h0, ← h1]; ring
    rw [this, map_neg, neg_div_neg_eq]

noncomputable def Fq : UnorderedConf 2 2 → Circle := Quotient.lift Fraw Fraw_resp

theorem Fraw_cont : Continuous Fraw := by
  apply continuous_induced_rng.2
  show Continuous (fun x : OrderedConf 2 2 => conj (dC x.val) / dC x.val)
  exact (Complex.continuous_conj.comp dC_cont).div dC_cont dC_ne

theorem Fq_cont : Continuous Fq := Continuous.quotient_lift Fraw_cont Fraw_resp

theorem circ_ne (u : Circle) : (u : ℂ) ≠ 0 := by
  intro h
  have := Circle.norm_coe u
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem circ_mul_conj (u : Circle) : (u : ℂ) * conj (u : ℂ) = 1 := by
  rw [Complex.mul_conj', Circle.norm_coe]; simp

def qraw (u : Circle) : OrderedConf 2 2 :=
  ⟨![ofC (conj (u : ℂ)), ofC (-conj (u : ℂ))], inj2 _ (by
    intro h
    have h' : conj (u : ℂ) = -conj (u : ℂ) := ofC_inj h
    have h2 : conj (u : ℂ) = 0 := by linear_combination h' / 2
    exact circ_ne u (by simpa using h2))⟩

def qC (u : Circle) : UnorderedConf 2 2 := Quotient.mk _ (qraw u)

theorem qC_neg (u : Circle) : qC (-u) = qC u := by
  apply Quotient.sound
  refine ⟨Equiv.swap 0 1, fun i => ?_⟩
  fin_cases i <;> simp [qraw]

theorem qC_sq (u v : Circle) (h : u * u = v * v) : qC u = qC v := by
  have h' : ((u : ℂ) - v) * ((u : ℂ) + v) = 0 := by
    have := congrArg (fun w : Circle => (w : ℂ)) h
    simp only [Circle.coe_mul] at this
    linear_combination this
  rcases mul_eq_zero.1 h' with h1 | h1
  · rw [Circle.ext (sub_eq_zero.1 h1)]
  · have : u = -v := Circle.ext (by simp only [Circle.coe_neg]; linear_combination h1)
    rw [this, qC_neg]

theorem qC_cont : Continuous qC := by
  refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
  apply continuous_pi
  intro i
  fin_cases i
  · show Continuous fun u : Circle => ofC (conj (u : ℂ))
    exact ofC_cont.comp (Complex.continuous_conj.comp continuous_subtype_val)
  · show Continuous fun u : Circle => ofC (-conj (u : ℂ))
    exact ofC_cont.comp ((Complex.continuous_conj.comp continuous_subtype_val).neg)

theorem sq_surj (z : Circle) : ∃ u : Circle, u * u = z := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (n := 2) (by norm_num)
  have hn : ‖w‖ = 1 := by
    have h1 : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, hw, Circle.norm_coe]
    have h2 := norm_nonneg w
    nlinarith
  refine ⟨⟨w, mem_sphere_zero_iff_norm.2 hn⟩, Circle.ext ?_⟩
  show w * w = (z : ℂ)
  rw [← hw]; ring

noncomputable def Gq (z : Circle) : UnorderedConf 2 2 := qC (sq_surj z).choose

theorem Gq_sq (u : Circle) : Gq (u * u) = qC u := qC_sq _ _ (sq_surj (u * u)).choose_spec

theorem Gq_cont : Continuous Gq := by
  have hs : Continuous (fun u : Circle => u * u) := continuous_id.mul continuous_id
  have hQ : Topology.IsQuotientMap (fun u : Circle => u * u) :=
    IsClosedMap.isQuotientMap (hs.isClosedMap) hs (fun z => sq_surj z)
  rw [hQ.continuous_iff]
  have : (Gq ∘ fun u : Circle => u * u) = qC := funext Gq_sq
  rw [this]
  exact qC_cont

theorem Fq_qC (u : Circle) : Fq (qC u) = u * u := by
  apply Circle.ext
  show conj (dC (qraw u).val) / dC (qraw u).val = (u : ℂ) * u
  have hd : dC (qraw u).val = 2 * conj (u : ℂ) := by
    simp only [dC, qraw, Matrix.cons_val_zero, Matrix.cons_val_one, toC_ofC]
    ring
  have hu := circ_mul_conj u
  have hc : conj (u : ℂ) ≠ 0 := by
    intro h; rw [h, mul_zero] at hu; exact zero_ne_one hu
  rw [hd, div_eq_iff (mul_ne_zero two_ne_zero hc)]
  simp only [map_mul, Complex.conj_conj, map_ofNat]
  linear_combination (-2 * (u : ℂ)) * hu

theorem Fq_Gq (z : Circle) : Fq (Gq z) = z := by
  obtain ⟨u, rfl⟩ := sq_surj z
  rw [Gq_sq, Fq_qC]

noncomputable def Kf (t : ℝ) (x : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i => ofC ((t : ℂ) * toC (x i) +
    (1 - (t : ℂ)) * ((2 * toC (x i) - toC (x 0) - toC (x 1)) / (‖dC x‖ : ℂ)))

theorem Kf_inj (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : OrderedConf 2 2) :
    Function.Injective (Kf t x.val) := by
  apply inj2
  intro h
  have h' := ofC_inj h
  have hd := dC_ne x
  have hN : (0 : ℝ) < ‖dC x.val‖ := norm_pos_iff.2 hd
  have hNc : (‖dC x.val‖ : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have key : dC x.val * (((t + 2 * (1 - t) / ‖dC x.val‖ : ℝ)) : ℂ) = 0 := by
    push_cast
    simp only [dC] at h' ⊢
    field_simp
    field_simp at h'
    linear_combination h'
  rcases mul_eq_zero.1 key with h1 | h1
  · exact hd h1
  · have h2 : (0 : ℝ) < t + 2 * (1 - t) / ‖dC x.val‖ := by
      rcases eq_or_lt_of_le ht0 with h3 | h3
      · subst h3; simp only [zero_add, sub_zero]; positivity
      · have : 0 ≤ 2 * (1 - t) / ‖dC x.val‖ := by
          apply div_nonneg <;> linarith
        linarith
    exact h2.ne' (by exact_mod_cast h1)

theorem part4 : Nonempty (ContinuousMap.HomotopyEquiv (UnorderedConf 2 2) Circle) := by
  refine ⟨{ toFun := ⟨Fq, Fq_cont⟩, invFun := ⟨Gq, Gq_cont⟩, left_inv := ?_, right_inv := ?_ }⟩
  · refine quotHomotopic _ _ (fun p => Quotient.mk (confPermSetoid 2 2)
      ⟨Kf p.1.val p.2.val, Kf_inj _ p.1.2.1 p.1.2.2 p.2⟩) ?_ ?_ ?_ ?_
    · refine continuous_quotient_mk'.comp (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
      have ht : Continuous (fun p : unitInterval × OrderedConf 2 2 => ((p.1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
      have hx : ∀ j, Continuous (fun p : unitInterval × OrderedConf 2 2 => toC (p.2.val j)) :=
        fun j => toC_cont.comp ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
      have hn : Continuous (fun p : unitInterval × OrderedConf 2 2 => ((‖dC p.2.val‖ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_norm.comp (dC_cont.comp continuous_snd))
      exact ofC_cont.comp ((ht.mul (hx i)).add ((continuous_const.sub ht).mul
        ((((continuous_const.mul (hx i)).sub (hx 0)).sub (hx 1)).div hn
          (fun p => by exact_mod_cast (norm_pos_iff.2 (dC_ne p.2)).ne'))))
    · intro x
      have hd := dC_ne x
      have hN : (0 : ℝ) < ‖dC x.val‖ := norm_pos_iff.2 hd
      have hNc : (‖dC x.val‖ : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      let v : Circle := ⟨conj (dC x.val) / (‖dC x.val‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hN.le,
            div_self hN.ne'])⟩
      have hv : Fraw x = v * v := by
        apply Circle.ext
        show conj (dC x.val) / dC x.val =
          (conj (dC x.val) / (‖dC x.val‖ : ℂ)) * (conj (dC x.val) / (‖dC x.val‖ : ℂ))
        have hm := Complex.mul_conj' (dC x.val)
        field_simp
        linear_combination (-1 * conj (dC x.val)) * hm
      show _ = Gq (Fraw x)
      rw [hv, Gq_sq]
      apply congrArg (Quotient.mk _)
      apply Subtype.ext
      funext i
      revert i
      rw [Fin.forall_fin_two]
      have hvc : conj (v : ℂ) = dC x.val / (‖dC x.val‖ : ℂ) := by
        show conj (conj (dC x.val) / (‖dC x.val‖ : ℂ)) = _
        rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
      constructor
      · show ofC _ = ofC (conj (v : ℂ))
        rw [hvc]
        congr 1
        simp only [Set.Icc.coe_zero, Complex.ofReal_zero, zero_mul, zero_add, sub_zero, one_mul, dC]
        ring
      · show ofC _ = ofC (-conj (v : ℂ))
        rw [hvc]
        congr 1
        simp only [Set.Icc.coe_zero, Complex.ofReal_zero, zero_mul, zero_add, sub_zero, one_mul, dC]
        ring
    · intro x
      show _ = Quotient.mk _ x
      congr 1
      apply Subtype.ext
      funext i
      simp [Kf, ofC_toC]
    · rintro t x y ⟨s, hs⟩
      rcases perm2 s with rfl | rfl
      · have : x = y := Subtype.ext (funext fun i => by simpa using hs i)
        rw [this]
      · apply Quotient.sound
        refine ⟨Equiv.swap 0 1, fun i => ?_⟩
        have h0 := hs 0
        have h1 := hs 1
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h0 h1
        have hn : ‖dC y.val‖ = ‖dC x.val‖ := by
          simp only [dC, ← h0, ← h1]; exact norm_sub_rev _ _
        revert i
        rw [Fin.forall_fin_two]
        constructor
        · simp only [Kf, Equiv.swap_apply_left]
          rw [hn, ← h0, ← h1]
          congr 1; ring
        · simp only [Kf, Equiv.swap_apply_right]
          rw [hn, ← h0, ← h1]
          congr 1; ring
  · have : (ContinuousMap.mk Fq Fq_cont).comp (ContinuousMap.mk Gq Gq_cont) =
        ContinuousMap.id Circle := by
      ext z
      exact congrArg (fun w : Circle => (w : ℂ)) (Fq_Gq z)
    rw [this]

theorem solution_aux : type_of% @main :=
  ⟨fun m => ⟨seg_assoc m, seg_one_mul m, seg_mul_one m, part1 m⟩, part2, part3, part4⟩

end OMA.S_mo_486037

theorem OMA.solution : type_of% @OMA.S_mo_486037.main := OMA.S_mo_486037.solution_aux
