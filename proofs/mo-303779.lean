import OMAStatements.S_mo_303779
import Mathlib
-- Credit: @pankajarm

namespace OMA.X303

open OMA.S_mo_303779

instance qvecAdd (V : QVec) : Add V.Carrier := ⟨V.add⟩
instance qvecZero (V : QVec) : Zero V.Carrier := ⟨V.zero⟩
instance qvecNeg (V : QVec) : Neg V.Carrier := ⟨V.neg⟩

instance qvecACG (V : QVec) : AddCommGroup V.Carrier where
  add_assoc := V.add_assoc
  zero_add := V.zero_add
  add_zero := V.add_zero
  add_comm := V.add_comm
  neg_add_cancel := V.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem vadd (V : QVec) (a b : V.Carrier) : V.add a b = a + b := rfl
theorem vzero (V : QVec) : V.zero = 0 := rfl
theorem vneg (V : QVec) (a : V.Carrier) : V.neg a = -a := rfl
theorem vsub (V : QVec) (a b : V.Carrier) : qSub V a b = a - b := (sub_eq_add_neg a b).symm

theorem hadd {V W : QVec} (f : QHom V W) (a b : V.Carrier) : f.toFun (a + b) = f.toFun a + f.toFun b :=
  f.map_add a b

theorem hzero {V W : QVec} (f : QHom V W) : f.toFun 0 = 0 := by
  have h := f.map_add 0 0
  rw [vadd, vadd, add_zero] at h
  have : f.toFun 0 + f.toFun 0 = f.toFun 0 + 0 := by rw [← h, add_zero]
  exact add_left_cancel this

theorem hneg {V W : QVec} (f : QHom V W) (a : V.Carrier) : f.toFun (-a) = -f.toFun a := by
  have h := f.map_add (-a) a
  rw [vadd, vadd, neg_add_cancel, hzero] at h
  exact (neg_eq_of_add_eq_zero_left h.symm).symm

theorem hsub {V W : QVec} (f : QHom V W) (a b : V.Carrier) : f.toFun (a - b) = f.toFun a - f.toFun b := by
  rw [sub_eq_add_neg, hadd, hneg, ← sub_eq_add_neg]

end OMA.X303

namespace OMA.X303

open OMA.S_mo_303779

theorem oneSubT_eq (D : GenCyclicData) (n : Nat) (x : (D.C n).Carrier) :
    oneSubT D n x = x - (D.t n).toFun x := vsub _ _ _

theorem dEven (D : GenCyclicData) (n : Nat) (xi : TotCC D (n + 1)) (p q : Nat) (h : p + q = n)
    (hp : p % 2 = 0) :
    deltaCC D n xi p q h = (D.b q).toFun (xi p (q + 1) (by omega)) +
      ((xi (p + 1) q (by omega)) - (D.t q).toFun (xi (p + 1) q (by omega))) := by
  unfold deltaCC
  rw [hp]
  rfl

theorem dOdd (D : GenCyclicData) (n : Nat) (xi : TotCC D (n + 1)) (p q : Nat) (h : p + q = n)
    (hp : p % 2 = 1) :
    deltaCC D n xi p q h = -(D.b' q).toFun (xi p (q + 1) (by omega)) +
      (D.norm q).toFun (xi (p + 1) q (by omega)) := by
  unfold deltaCC
  rw [hp]
  rfl

end OMA.X303

namespace OMA.X303

open OMA.S_mo_303779

theorem ax_tb' (D : GenCyclicData) (n : Nat) (x : (D.C (n + 1)).Carrier) :
    (D.b n).toFun x = (D.b' n).toFun x - (D.t n).toFun ((D.b' n).toFun x) + (D.b n).toFun ((D.t (n + 1)).toFun x) := by
  have := D.one_sub_t_b' n x
  rw [vsub, vsub, hsub] at this
  rw [this]; abel

theorem ax_tN (D : GenCyclicData) (n : Nat) (x : (D.C n).Carrier) :
    (D.t n).toFun ((D.norm n).toFun x) = (D.norm n).toFun x := by
  have := D.one_sub_t_norm n x
  rw [vsub, vzero, sub_eq_zero] at this
  exact this.symm

theorem ax_Nt (D : GenCyclicData) (n : Nat) (x : (D.C n).Carrier) :
    (D.norm n).toFun ((D.t n).toFun x) = (D.norm n).toFun x := by
  have := D.norm_one_sub_t n x
  rw [vsub, vzero, hsub, sub_eq_zero] at this
  exact this.symm

theorem ax_bb (D : GenCyclicData) (n : Nat) (x : (D.C (n + 2)).Carrier) :
    (D.b n).toFun ((D.b (n + 1)).toFun x) = 0 := D.b_sq n x

theorem ax_b'b' (D : GenCyclicData) (n : Nat) (x : (D.C (n + 2)).Carrier) :
    (D.b' n).toFun ((D.b' (n + 1)).toFun x) = 0 := D.b'_sq n x

theorem dd_zero (D : GenCyclicData) (n : Nat) (x : TotCC D (n + 2)) :
    deltaCC D n (deltaCC D (n + 1) x) = totCCZero D n := by
  funext p q h
  show _ = (0 : (D.C q).Carrier)
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · have hp1 : (p + 1) % 2 = 1 := by omega
    rw [dEven _ _ _ _ _ _ hp, dEven _ _ _ _ _ _ hp, dOdd _ _ _ _ _ _ hp1]
    simp only [hadd, hsub, hneg, ax_bb, ax_tN]
    rw [ax_tb' D q (x (p + 1) (q + 1) (by omega))]
    abel
  · have hp1 : (p + 1) % 2 = 0 := by omega
    rw [dOdd _ _ _ _ _ _ hp, dOdd _ _ _ _ _ _ hp, dEven _ _ _ _ _ _ hp1]
    simp only [hadd, hsub, hneg, ax_b'b', ax_Nt, D.b'_norm]
    abel

end OMA.X303

namespace OMA.X303

open OMA.S_mo_303779

theorem vsmul_neg (V : QVec) (r : Rat) (a : V.Carrier) : V.smul r (-a) = -V.smul r a := by
  have h := V.smul_add r (-a) a
  rw [vadd, vadd, neg_add_cancel] at h
  have h0 : V.smul r 0 = 0 := by
    have h2 := V.smul_add r 0 0
    rw [vadd, vadd, add_zero] at h2
    have : V.smul r 0 + V.smul r 0 = V.smul r 0 + 0 := by rw [← h2, add_zero]
    exact add_left_cancel this
  rw [h0] at h
  exact (neg_eq_of_add_eq_zero_left h.symm).symm

theorem vsmul_add (V : QVec) (r : Rat) (a b : V.Carrier) : V.smul r (a + b) = V.smul r a + V.smul r b :=
  V.smul_add r a b

theorem vsmul_sub (V : QVec) (r : Rat) (a b : V.Carrier) : V.smul r (a - b) = V.smul r a - V.smul r b := by
  rw [sub_eq_add_neg, vsmul_add, vsmul_neg, ← sub_eq_add_neg]

theorem hsmul {V W : QVec} (f : QHom V W) (r : Rat) (a : V.Carrier) : f.toFun (V.smul r a) = W.smul r (f.toFun a) :=
  f.map_smul r a

theorem p1_add (D : GenCyclicData) (n : Nat) (x y : TotCC D (n + 1)) :
    deltaCC D n (totCCAdd D (n + 1) x y) = totCCAdd D n (deltaCC D n x) (deltaCC D n y) := by
  funext p q h
  show _ = deltaCC D n x p q h + deltaCC D n y p q h
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · rw [dEven _ _ _ _ _ _ hp, dEven _ _ _ _ _ _ hp, dEven _ _ _ _ _ _ hp]
    simp only [totCCAdd, vadd, hadd]
    abel
  · rw [dOdd _ _ _ _ _ _ hp, dOdd _ _ _ _ _ _ hp, dOdd _ _ _ _ _ _ hp]
    simp only [totCCAdd, vadd, hadd]
    abel

theorem p1_smul (D : GenCyclicData) (n : Nat) (r : Rat) (x : TotCC D (n + 1)) :
    deltaCC D n (totCCSmul D (n + 1) r x) = totCCSmul D n r (deltaCC D n x) := by
  funext p q h
  show _ = (D.C q).smul r (deltaCC D n x p q h)
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · rw [dEven _ _ _ _ _ _ hp, dEven _ _ _ _ _ _ hp]
    simp only [totCCSmul, hsmul, vsmul_add, vsmul_sub]
  · rw [dOdd _ _ _ _ _ _ hp, dOdd _ _ _ _ _ _ hp]
    simp only [totCCSmul, hsmul, vsmul_add, vsmul_neg]

theorem p1_shift (D : GenCyclicData) (n : Nat) (x : TotCC D (n + 3)) :
    shiftCC D n (deltaCC D (n + 2) x) = deltaCC D n (shiftCC D (n + 1) x) := by
  funext p q h
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · have hp2 : (p + 2) % 2 = 0 := by omega
    show deltaCC D (n + 2) x (p + 2) q _ = _
    rw [dEven _ _ _ _ _ _ hp2, dEven _ _ _ _ _ _ hp]
    rfl
  · have hp2 : (p + 2) % 2 = 1 := by omega
    show deltaCC D (n + 2) x (p + 2) q _ = _
    rw [dOdd _ _ _ _ _ _ hp2, dOdd _ _ _ _ _ _ hp]
    rfl

theorem part1 : ∀ (D : GenCyclicData) (n : Nat),
      (∀ x y : TotCC D (n + 1),
        deltaCC D n (totCCAdd D (n + 1) x y) =
          totCCAdd D n (deltaCC D n x) (deltaCC D n y)) ∧
      (∀ (r : Rat) (x : TotCC D (n + 1)),
        deltaCC D n (totCCSmul D (n + 1) r x) =
          totCCSmul D n r (deltaCC D n x)) ∧
      (∀ x : TotCC D (n + 2),
        deltaCC D n (deltaCC D (n + 1) x) = totCCZero D n) ∧
      (∀ x y : TotCC D (n + 2),
        shiftCC D n (totCCAdd D (n + 2) x y) =
          totCCAdd D n (shiftCC D n x) (shiftCC D n y)) ∧
      (∀ (r : Rat) (x : TotCC D (n + 2)),
        shiftCC D n (totCCSmul D (n + 2) r x) =
          totCCSmul D n r (shiftCC D n x)) ∧
      (∀ x : TotCC D (n + 3),
        shiftCC D n (deltaCC D (n + 2) x) =
          deltaCC D n (shiftCC D (n + 1) x)) := fun D n =>
  ⟨p1_add D n, p1_smul D n, dd_zero D n, fun _ _ => rfl, fun _ _ => rfl, p1_shift D n⟩

end OMA.X303

namespace OMA.X303

open OMA.S_mo_303779

theorem stT (D : GenCyclicData) (n : Nat) (x : (D.C n).Carrier) :
    sigmaTilde D n x = (D.lamInv n).toFun ((D.sigma n).toFun x) := rfl

theorem lamN (D : GenCyclicData) (n : Nat) (z : (D.C n).Carrier) :
    (D.lamInv n).toFun ((D.norm n).toFun z) = z - oneSubT D n (sigmaTilde D n z) := by
  have := D.one_sub_t_sigmaTilde n z
  rw [vsub, vsub] at this
  rw [oneSubT_eq, stT, this]; abel

theorem stOT (D : GenCyclicData) (n : Nat) (z : (D.C n).Carrier) :
    sigmaTilde D n (oneSubT D n z) = z - (D.lamInv n).toFun ((D.norm n).toFun z) := by
  have := D.sigmaTilde_one_sub_t n z
  rw [vsub, vsub] at this
  rw [oneSubT_eq, stT, this]

theorem kerN (D : GenCyclicData) (n : Nat) (z : (D.C n).Carrier) (hz : (D.norm n).toFun z = 0) :
    z = oneSubT D n (sigmaTilde D n z) := by
  have := lamN D n z
  rw [hz, hzero] at this
  rw [eq_sub_iff_add_eq, zero_add] at this
  exact this.symm

theorem kerT (D : GenCyclicData) (n : Nat) (y : (D.C n).Carrier) (hy : oneSubT D n y = 0) :
    y = (D.lamInv n).toFun ((D.norm n).toFun y) := by
  have := stOT D n y
  rw [hy, stT, hzero, hzero] at this
  rw [eq_sub_iff_add_eq, zero_add] at this
  exact this.symm

theorem otLin (D : GenCyclicData) (n : Nat) (a b : (D.C n).Carrier) :
    oneSubT D n (a + b) = oneSubT D n a + oneSubT D n b := by
  simp only [oneSubT_eq, hadd]; abel

theorem otNeg (D : GenCyclicData) (n : Nat) (a : (D.C n).Carrier) :
    oneSubT D n (-a) = -oneSubT D n a := by
  simp only [oneSubT_eq, hneg]; abel

theorem stLin (D : GenCyclicData) (n : Nat) (a b : (D.C n).Carrier) :
    sigmaTilde D n (a + b) = sigmaTilde D n a + sigmaTilde D n b := by
  simp only [stT, hadd]

theorem stNeg (D : GenCyclicData) (n : Nat) (a : (D.C n).Carrier) :
    sigmaTilde D n (-a) = -sigmaTilde D n a := by
  simp only [stT, hneg]

theorem stZero (D : GenCyclicData) (n : Nat) : sigmaTilde D n 0 = 0 := by
  simp only [stT, hzero]

/-- `(1 - t) ∘ b' = b ∘ (1 - t)` -/
theorem otb' (D : GenCyclicData) (n : Nat) (x : (D.C (n + 1)).Carrier) :
    (D.b n).toFun (oneSubT D (n + 1) x) = oneSubT D n ((D.b' n).toFun x) := by
  have := D.one_sub_t_b' n x
  exact this.symm

theorem eS (D : GenCyclicData) (n : Nat) (x : (D.C (n + 2)).Carrier) :
    explicitS D n x = -(D.lamInv n).toFun ((D.b' n).toFun (sigmaTilde D (n + 1) ((D.b (n + 1)).toFun x))) := rfl

theorem S_add (D : GenCyclicData) (n : Nat) (x y : (D.C (n + 2)).Carrier) :
    explicitS D n (x + y) = explicitS D n x + explicitS D n y := by
  simp only [eS, hadd, stLin]; abel

theorem p2_cycle (D : GenCyclicData) (n : Nat) (x : (D.C (n + 2)).Carrier)
    (hx : IsCyclicCycle D (n + 2) x) : IsCyclicCycle D n (explicitS D n x) := by
  cases n with
  | zero => trivial
  | succ m =>
    obtain ⟨w, hw⟩ := hx
    -- y' = b' w lies in ker (1 - t)
    have hy' : oneSubT D (m + 1) ((D.b' (m + 1)).toFun w) = 0 := by
      rw [← otb', ← hw]; exact ax_bb D _ _
    have ey' := kerT D _ _ hy'
    set u := (D.b m).toFun ((D.lamInv (m + 1)).toFun ((D.b' (m + 1)).toFun w)) with hu
    have hNu : (D.norm m).toFun u = 0 := by
      rw [hu, ← D.b'_norm, D.norm_lamInv_comm, ← ey']
      exact ax_b'b' D _ _
    have eu := kerN D m u hNu
    set z := (D.b (m + 1)).toFun ((D.lamInv (m + 2)).toFun w) with hz
    -- b (lamInv N z) = - (1-t) b' σ̃ z
    have ez : (D.b m).toFun ((D.lamInv (m + 1)).toFun ((D.norm (m + 1)).toFun z)) =
        -oneSubT D m ((D.b' m).toFun (sigmaTilde D (m + 1) z)) := by
      rw [lamN, hsub, otb', hz, ax_bb, zero_sub]
    refine ⟨-(sigmaTilde D m u) - (D.b' m).toFun (sigmaTilde D (m + 1) z), ?_⟩
    have k1 : (D.b' (m + 1)).toFun ((D.lamInv (m + 2)).toFun ((D.norm (m + 2)).toFun w)) =
        (D.norm (m + 1)).toFun z := by
      rw [← D.norm_lamInv_comm, D.b'_norm]
    have eS' : explicitS D (m + 1) x = -(D.lamInv (m + 1)).toFun ((D.b' (m + 1)).toFun w) +
        (D.lamInv (m + 1)).toFun ((D.norm (m + 1)).toFun z) := by
      rw [eS, hw, stOT, hsub, k1, hsub]; abel
    rw [eS', hadd, hneg, ez, ← hu]
    conv_lhs => rw [eu]
    simp only [otLin, otNeg, sub_eq_add_neg]

end OMA.X303

namespace OMA.X303

open OMA.S_mo_303779

theorem k_b'lamN (D : GenCyclicData) (n : Nat) (y : (D.C (n + 1)).Carrier) :
    (D.b' n).toFun ((D.lamInv (n + 1)).toFun ((D.norm (n + 1)).toFun y)) =
      (D.norm n).toFun ((D.b n).toFun ((D.lamInv (n + 1)).toFun y)) := by
  rw [← D.norm_lamInv_comm, D.b'_norm]

theorem p2_bdry (D : GenCyclicData) (n : Nat) (x : (D.C (n + 2)).Carrier)
    (hx : IsCyclicBoundary D (n + 2) x) : IsCyclicBoundary D n (explicitS D n x) := by
  obtain ⟨u, v, rfl⟩ := hx
  set z := (D.b n).toFun ((D.lamInv (n + 1)).toFun ((D.b' (n + 1)).toFun v)) with hz
  refine ⟨(D.lamInv (n + 1)).toFun ((D.b' (n + 1)).toFun v), -(sigmaTilde D n z), ?_⟩
  rw [vadd, vadd, S_add, eS, eS, ax_bb, stZero, hzero, hzero, otb', stOT, hsub, ax_b'b',
    k_b'lamN, ← hz, zero_sub, hneg, neg_neg, lamN, otNeg]
  abel

theorem S_smul (D : GenCyclicData) (n : Nat) (r : Rat) (x : (D.C (n + 2)).Carrier) :
    explicitS D n ((D.C (n + 2)).smul r x) = (D.C n).smul r (explicitS D n x) := by
  simp only [eS, stT, hsmul, vsmul_neg]

theorem part2 : ∀ (D : GenCyclicData) (n : Nat),
      (∀ x y : (D.C (n + 2)).Carrier,
        explicitS D n ((D.C (n + 2)).add x y) =
          (D.C n).add (explicitS D n x) (explicitS D n y)) ∧
      (∀ (r : Rat) (x : (D.C (n + 2)).Carrier),
        explicitS D n ((D.C (n + 2)).smul r x) =
          (D.C n).smul r (explicitS D n x)) ∧
      (∀ x : (D.C (n + 2)).Carrier,
        IsCyclicCycle D (n + 2) x → IsCyclicCycle D n (explicitS D n x)) ∧
      (∀ x : (D.C (n + 2)).Carrier,
        IsCyclicBoundary D (n + 2) x → IsCyclicBoundary D n (explicitS D n x)) := fun D n =>
  ⟨S_add D n, S_smul D n, p2_cycle D n, p2_bdry D n⟩

theorem part3a : ∀ (D : GenCyclicData) (n : Nat) (xi : TotCC D (n + 2)),
      deltaCC D (n + 1) xi = totCCZero D (n + 1) →
      IsCyclicCycle D (n + 2) (xi 0 (n + 2) (Nat.zero_add (n + 2))) ∧
      IsCyclicCycle D n (shiftCC D n xi 0 n (Nat.zero_add n)) ∧
      CyclicHomologous D n
        (explicitS D n (xi 0 (n + 2) (Nat.zero_add (n + 2))))
        (shiftCC D n xi 0 n (Nat.zero_add n)) := by
  intro D n xi H
  have H' : ∀ p q (h : p + q = n + 1), deltaCC D (n + 1) xi p q h = 0 := fun p q h =>
    congrFun (congrFun (congrFun H p) q) h
  set X0 := xi 0 (n + 2) (Nat.zero_add (n + 2)) with hX0
  set X1 := xi 1 (n + 1) (by omega) with hX1
  set X2 := xi 2 n (by omega) with hX2
  have h01 : (D.b (n + 1)).toFun X0 = oneSubT D (n + 1) (-X1) := by
    have := H' 0 (n + 1) (by omega)
    rw [dEven _ _ _ _ _ _ (by norm_num)] at this
    rw [otNeg, oneSubT_eq]
    exact eq_neg_of_add_eq_zero_left this
  have h10 : (D.b' n).toFun X1 = (D.norm n).toFun X2 := by
    have := H' 1 n (by omega)
    rw [dOdd _ _ _ _ _ _ (by norm_num)] at this
    rw [neg_add_eq_zero] at this
    exact this
  refine ⟨⟨-X1, h01⟩, ?_, ?_⟩
  · cases n with
    | zero => trivial
    | succ m =>
      have := H' 2 m (by omega)
      rw [dEven _ _ _ _ _ _ (by norm_num)] at this
      refine ⟨-(xi 3 m (by omega)), ?_⟩
      rw [otNeg, oneSubT_eq]
      exact eq_neg_of_add_eq_zero_left this
  · set z := (D.b n).toFun ((D.lamInv (n + 1)).toFun X1) with hz
    refine ⟨-((D.lamInv (n + 1)).toFun X1), sigmaTilde D n z - sigmaTilde D n X2, ?_⟩
    show qSub (D.C n) (explicitS D n X0) X2 = _
    rw [vsub, vadd, eS, h01, stOT]
    simp only [hneg, hsub, hadd, h10, k_b'lamN, ← hz]
    rw [lamN, lamN]
    simp only [otLin, otNeg, sub_eq_add_neg, hadd, hneg]
    abel

end OMA.X303

namespace OMA.X303

open OMA.S_mo_303779

theorem vsmul_zero_left (V : QVec) (a : V.Carrier) : V.smul 0 a = 0 := by
  have h := V.add_smul 0 0 a
  rw [add_zero, vadd] at h
  have : V.smul 0 a + V.smul 0 a = V.smul 0 a + 0 := by rw [← h, add_zero]
  exact add_left_cancel this

theorem vneg_smul (V : QVec) (r : Rat) (a : V.Carrier) : -(V.smul r a) = V.smul (-r) a := by
  have h := V.add_smul r (-r) a
  rw [add_neg_cancel, vsmul_zero_left, vadd] at h
  exact (neg_eq_of_add_eq_zero_right h.symm)

theorem lamInvScal (D : GenCyclicData)
    (hl : ∀ (m : Nat) (z : (D.C m).Carrier),
        (D.lam m).toFun z = (D.C m).smul (Int.ofNat (m + 1) : Rat) z)
    (m : Nat) (z : (D.C m).Carrier) :
    (D.lamInv m).toFun z = (D.C m).smul ((Int.ofNat (m + 1) : Rat))⁻¹ z := by
  have h1 := D.lam_lamInv m z
  rw [hl] at h1
  have hc : ((Int.ofNat (m + 1) : Rat)) ≠ 0 := by
    have : ((Int.ofNat (m + 1) : Int) : Rat) = ((m + 1 : Nat) : Rat) := rfl
    rw [this]; exact_mod_cast Nat.succ_ne_zero m
  conv_rhs => rw [← h1, ← (D.C m).mul_smul, inv_mul_cancel₀ hc, (D.C m).one_smul]

theorem part3b : ∀ (D : GenCyclicData) (n : Nat),
      (∀ (m : Nat) (z : (D.C m).Carrier),
        (D.lam m).toFun z = (D.C m).smul (Int.ofNat (m + 1) : Rat) z) →
      ∀ x : (D.C (n + 2)).Carrier,
        explicitS D n x =
          (D.C n).smul (-(((Int.ofNat (n + 2) : Rat) * (Int.ofNat (n + 1) : Rat))⁻¹))
            ((D.b' n).toFun ((D.sigma (n + 1)).toFun ((D.b (n + 1)).toFun x))) := by
  intro D n hl x
  rw [eS, stT, lamInvScal D hl, lamInvScal D hl, hsmul, ← (D.C n).mul_smul, vneg_smul]
  congr 1
  have e1 : ((Int.ofNat (n + 1 + 1) : Int) : Rat) = ((Int.ofNat (n + 2) : Int) : Rat) := rfl
  rw [e1, mul_inv, mul_comm]

theorem part4 : ∀ (D : GenCyclicData) (sp : DifferentialSplitting D) (n : Nat) (x : (D.C (n + 2)).Carrier),
      explicitS D n x =
        (D.C n).neg ((D.lamInv n).toFun
          ((D.C n).add
            ((D.C n).add
              ((sp.b'Alg n).toFun (sigmaTilde D (n + 1) ((sp.bAlg (n + 1)).toFun x)))
              ((sp.b'Alg n).toFun (sigmaTilde D (n + 1) ((sp.bHi (n + 1)).toFun x))))
            ((D.C n).add
              ((sp.b'Hi n).toFun (sigmaTilde D (n + 1) ((sp.bAlg (n + 1)).toFun x)))
              ((sp.b'Hi n).toFun (sigmaTilde D (n + 1) ((sp.bHi (n + 1)).toFun x)))))) := by
  intro D sp n x
  rw [eS, sp.b_eq, vadd, stLin, sp.b'_eq]
  simp only [vadd, vneg, hadd, add_assoc]

end OMA.X303

namespace OMA.X303

open OMA.S_mo_303779

def V2 : QVec where
  Carrier := Rat × Rat
  zero := (0, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1, -x.2)
  smul r x := (r * x.1, r * x.2)
  add_assoc a b c := by ext <;> simp only [] <;> ring
  add_comm a b := by ext <;> simp only [] <;> ring
  zero_add a := by ext <;> simp only [] <;> ring
  add_zero a := by ext <;> simp only [] <;> ring
  add_left_neg a := by ext <;> simp only [] <;> ring
  one_smul a := by ext <;> simp only [] <;> ring
  mul_smul r s a := by ext <;> simp only [] <;> ring
  smul_add r a b := by ext <;> simp only [] <;> ring
  add_smul r s a := by ext <;> simp only [] <;> ring

def M2 (a b c d : Rat) : QHom V2 V2 where
  toFun x := (a * x.1 + b * x.2, c * x.1 + d * x.2)
  map_add x y := by
    show ((_, _) : Rat × Rat) = (_, _)
    refine Prod.ext ?_ ?_ <;> simp only [V2] <;> ring
  map_smul r x := by
    show ((_, _) : Rat × Rat) = (_, _)
    refine Prod.ext ?_ ?_ <;> simp only [V2] <;> ring

theorem M2_apply (a b c d : Rat) (x : V2.Carrier) :
    (M2 a b c d).toFun x = ((a * x.1 + b * x.2, c * x.1 + d * x.2) : Rat × Rat) := rfl

theorem M2_fst (a b c d : Rat) (x : V2.Carrier) :
    ((M2 a b c d).toFun x).1 = a * x.1 + b * x.2 := rfl
theorem M2_snd (a b c d : Rat) (x : V2.Carrier) :
    ((M2 a b c d).toFun x).2 = c * x.1 + d * x.2 := rfl
theorem sub_fst (x y : V2.Carrier) : (qSub V2 x y).1 = x.1 - y.1 := by
  show x.1 + -y.1 = _; ring
theorem sub_snd (x y : V2.Carrier) : (qSub V2 x y).2 = x.2 - y.2 := by
  show x.2 + -y.2 = _; ring
theorem zero_fst : (V2.zero).1 = 0 := rfl
theorem zero_snd : (V2.zero).2 = 0 := rfl

def tF : Nat → QHom V2 V2
  | 1 => M2 1 0 0 0
  | _ => M2 1 0 0 1

def lamF : Nat → QHom V2 V2
  | 1 => M2 1 0 0 2
  | _ => M2 1 0 0 1

def lamInvF : Nat → QHom V2 V2
  | 1 => M2 1 0 0 (1/2)
  | _ => M2 1 0 0 1

def sigmaF : Nat → QHom V2 V2
  | 1 => M2 0 0 0 2
  | _ => M2 0 0 0 0

def bF : Nat → QHom V2 V2
  | 1 => M2 0 0 (-1) 0
  | _ => M2 0 0 0 0

def b'F : Nat → QHom V2 V2
  | 0 => M2 0 1 0 0
  | _ => M2 0 0 0 0

theorem v2ext {x y : V2.Carrier} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := Prod.ext h1 h2

theorem v2add (x y : V2.Carrier) : V2.add x y = ((x.1 + y.1, x.2 + y.2) : Rat × Rat) := rfl
theorem v2neg (x : V2.Carrier) : V2.neg x = ((-x.1, -x.2) : Rat × Rat) := rfl
theorem v2zero : V2.zero = ((0, 0) : Rat × Rat) := rfl
def Dex : GenCyclicData where
  C _ := V2
  b := bF
  b' := b'F
  t := tF
  norm := tF
  lam := lamF
  lamInv := lamInvF
  sigma := sigmaF
  b_sq n x := by
    rcases n with _ | _ | n <;> apply v2ext <;>
      simp only [bF, M2_fst, M2_snd, sub_fst, sub_snd, zero_fst, zero_snd] <;> ring
  b'_sq n x := by
    rcases n with _ | _ | n <;> apply v2ext <;>
      simp only [b'F, M2_fst, M2_snd, sub_fst, sub_snd, zero_fst, zero_snd] <;> ring
  one_sub_t_b' n x := by
    rcases n with _ | _ | n <;> apply v2ext <;>
      simp only [bF, b'F, tF, M2_fst, M2_snd, sub_fst, sub_snd, zero_fst, zero_snd] <;> ring
  b'_norm n x := by
    rcases n with _ | _ | n <;> apply v2ext <;>
      simp only [bF, b'F, tF, M2_fst, M2_snd, sub_fst, sub_snd, zero_fst, zero_snd] <;> ring
  one_sub_t_norm n x := by
    rcases n with _ | _ | n <;> apply v2ext <;>
      simp only [tF, M2_fst, M2_snd, sub_fst, sub_snd, zero_fst, zero_snd] <;> ring
  norm_one_sub_t n x := by
    rcases n with _ | _ | n <;> apply v2ext <;>
      simp only [tF, M2_fst, M2_snd, sub_fst, sub_snd, zero_fst, zero_snd] <;> ring
  lam_lamInv n x := by
    rcases n with _ | _ | n <;> apply v2ext <;>
      simp only [lamF, lamInvF, M2_fst, M2_snd, sub_fst, sub_snd, zero_fst, zero_snd] <;> ring
  lamInv_lam n x := by
    rcases n with _ | _ | n <;> apply v2ext <;>
      simp only [lamF, lamInvF, M2_fst, M2_snd, sub_fst, sub_snd, zero_fst, zero_snd] <;> ring
  norm_lamInv_comm n x := by
    rcases n with _ | _ | n <;> apply v2ext <;>
      simp only [tF, lamInvF, M2_fst, M2_snd, sub_fst, sub_snd, zero_fst, zero_snd] <;> ring
  one_sub_t_sigmaTilde n x := by
    rcases n with _ | _ | n <;> apply v2ext <;>
      simp only [tF, lamInvF, sigmaF, M2_fst, M2_snd, sub_fst, sub_snd, zero_fst, zero_snd] <;> ring
  sigmaTilde_one_sub_t n x := by
    rcases n with _ | _ | n <;> apply v2ext <;>
      simp only [tF, lamInvF, sigmaF, M2_fst, M2_snd, sub_fst, sub_snd, zero_fst, zero_snd] <;> ring

end OMA.X303

namespace OMA.X303

open OMA.S_mo_303779

def spEx : DifferentialSplitting Dex where
  bAlg n := match n with
    | 1 => M2 1 0 (-1) 0
    | _ => M2 1 0 0 0
  bHi _ := M2 (-1) 0 0 0
  b'Alg n := b'F n
  b'Hi _ := M2 0 0 0 0
  b_eq n x := by
    rcases n with _ | _ | n <;> apply v2ext <;>
      simp only [Dex, bF, M2, V2] <;> ring
  b'_eq n x := by
    rcases n with _ | n <;> apply v2ext <;>
      simp only [Dex, b'F, M2, V2] <;> ring

def xiEx : TotCC Dex 2 := fun p _ _ =>
  match p with
  | 0 => ((1 : Rat), (0 : Rat))
  | 1 => ((0 : Rat), (1 : Rat))
  | _ => ((1 : Rat), (0 : Rat))

theorem dA1 (n : Nat) (x y : (Dex.C n).Carrier) : (x + y).1 = x.1 + y.1 := rfl
theorem dA2 (n : Nat) (x y : (Dex.C n).Carrier) : (x + y).2 = x.2 + y.2 := rfl
theorem dN1 (n : Nat) (x : (Dex.C n).Carrier) : (-x).1 = -x.1 := rfl
theorem dN2 (n : Nat) (x : (Dex.C n).Carrier) : (-x).2 = -x.2 := rfl
theorem dS1 (n : Nat) (x y : (Dex.C n).Carrier) : (x - y).1 = x.1 - y.1 := by
  show x.1 + -y.1 = _; ring
theorem dS2 (n : Nat) (x y : (Dex.C n).Carrier) : (x - y).2 = x.2 - y.2 := by
  show x.2 + -y.2 = _; ring
theorem dZ1 (n : Nat) : ((0 : (Dex.C n).Carrier)).1 = 0 := rfl
theorem dZ2 (n : Nat) : ((0 : (Dex.C n).Carrier)).2 = 0 := rfl
theorem dQ1 (n : Nat) (x y : (Dex.C n).Carrier) : (qSub (Dex.C n) x y).1 = x.1 - y.1 := by
  show x.1 + -y.1 = _; ring
theorem dQ2 (n : Nat) (x y : (Dex.C n).Carrier) : (qSub (Dex.C n) x y).2 = x.2 - y.2 := by
  show x.2 + -y.2 = _; ring
theorem dAd1 (n : Nat) (x y : (Dex.C n).Carrier) : ((Dex.C n).add x y).1 = x.1 + y.1 := rfl
theorem dAd2 (n : Nat) (x y : (Dex.C n).Carrier) : ((Dex.C n).add x y).2 = x.2 + y.2 := rfl
theorem dNe1 (n : Nat) (x : (Dex.C n).Carrier) : ((Dex.C n).neg x).1 = -x.1 := rfl
theorem dNe2 (n : Nat) (x : (Dex.C n).Carrier) : ((Dex.C n).neg x).2 = -x.2 := rfl
theorem dZe1 (n : Nat) : ((Dex.C n).zero).1 = 0 := rfl
theorem dZe2 (n : Nat) : ((Dex.C n).zero).2 = 0 := rfl
theorem dM1 (m n : Nat) (a b c d : Rat) (x : (Dex.C m).Carrier) :
    (@QHom.toFun (Dex.C m) (Dex.C n) (M2 a b c d) x).1 = a * x.1 + b * x.2 := rfl
theorem dM2 (m n : Nat) (a b c d : Rat) (x : (Dex.C m).Carrier) :
    (@QHom.toFun (Dex.C m) (Dex.C n) (M2 a b c d) x).2 = c * x.1 + d * x.2 := rfl
theorem dxb (n : Nat) : Dex.b n = bF n := rfl
theorem dxb' (n : Nat) : Dex.b' n = b'F n := rfl
theorem dxt (n : Nat) : Dex.t n = tF n := rfl
theorem dxN (n : Nat) : Dex.norm n = tF n := rfl
theorem dxL (n : Nat) : Dex.lamInv n = lamInvF n := rfl
theorem dxs (n : Nat) : Dex.sigma n = sigmaF n := rfl
theorem dbA (n : Nat) : spEx.bAlg (n + 2) = M2 1 0 0 0 := rfl
theorem dbA1 : spEx.bAlg 1 = M2 1 0 (-1) 0 := rfl
theorem dbH (n : Nat) : spEx.bHi n = M2 (-1) 0 0 0 := rfl
theorem xi0 (q : Nat) (h : 0 + q = 2) : (xiEx 0 q h : Rat × Rat) = (1, 0) := rfl
theorem xi1 (q : Nat) (h : 1 + q = 2) : (xiEx 1 q h : Rat × Rat) = (0, 1) := rfl
theorem xi2 (q : Nat) (h : 2 + q = 2) : (xiEx 2 q h : Rat × Rat) = (1, 0) := rfl

theorem dM1' (m n : Nat) (a b c d : Rat) (x : Rat × Rat) :
    (@QHom.toFun (Dex.C m) (Dex.C n) (M2 a b c d) x).1 = a * x.1 + b * x.2 := rfl
theorem dM2' (m n : Nat) (a b c d : Rat) (x : Rat × Rat) :
    (@QHom.toFun (Dex.C m) (Dex.C n) (M2 a b c d) x).2 = c * x.1 + d * x.2 := rfl
theorem dA1' (n : Nat) (x y : Rat × Rat) : (@HAdd.hAdd (Dex.C n).Carrier (Dex.C n).Carrier (Dex.C n).Carrier _ x y).1 = x.1 + y.1 := rfl
theorem dA2' (n : Nat) (x y : Rat × Rat) : (@HAdd.hAdd (Dex.C n).Carrier (Dex.C n).Carrier (Dex.C n).Carrier _ x y).2 = x.2 + y.2 := rfl
theorem dS1' (n : Nat) (x y : Rat × Rat) : (@HSub.hSub (Dex.C n).Carrier (Dex.C n).Carrier (Dex.C n).Carrier _ x y).1 = x.1 - y.1 := by
  show x.1 + -y.1 = _; ring
theorem dS2' (n : Nat) (x y : Rat × Rat) : (@HSub.hSub (Dex.C n).Carrier (Dex.C n).Carrier (Dex.C n).Carrier _ x y).2 = x.2 - y.2 := by
  show x.2 + -y.2 = _; ring
theorem dN1' (n : Nat) (x : Rat × Rat) : (@Neg.neg (Dex.C n).Carrier _ x).1 = -x.1 := rfl
theorem dN2' (n : Nat) (x : Rat × Rat) : (@Neg.neg (Dex.C n).Carrier _ x).2 = -x.2 := rfl
theorem dAd1' (n : Nat) (x y : Rat × Rat) : ((Dex.C n).add x y).1 = x.1 + y.1 := rfl
theorem dAd2' (n : Nat) (x y : Rat × Rat) : ((Dex.C n).add x y).2 = x.2 + y.2 := rfl
theorem dNe1' (n : Nat) (x : Rat × Rat) : ((Dex.C n).neg x).1 = -x.1 := rfl
theorem dNe2' (n : Nat) (x : Rat × Rat) : ((Dex.C n).neg x).2 = -x.2 := rfl
theorem dQ1' (n : Nat) (x y : Rat × Rat) : (qSub (Dex.C n) x y).1 = x.1 - y.1 := by
  show x.1 + -y.1 = _; ring
theorem dQ2' (n : Nat) (x y : Rat × Rat) : (qSub (Dex.C n) x y).2 = x.2 - y.2 := by
  show x.2 + -y.2 = _; ring
theorem dXa1 (n : Nat) (x : Rat × Rat) (y : (Dex.C n).Carrier) : (@HAdd.hAdd (Dex.C n).Carrier (Dex.C n).Carrier (Dex.C n).Carrier _ x y).1 = x.1 + y.1 := rfl
theorem dXa2 (n : Nat) (x : Rat × Rat) (y : (Dex.C n).Carrier) : (@HAdd.hAdd (Dex.C n).Carrier (Dex.C n).Carrier (Dex.C n).Carrier _ x y).2 = x.2 + y.2 := rfl
theorem dXb1 (n : Nat) (x : (Dex.C n).Carrier) (y : Rat × Rat) : (@HAdd.hAdd (Dex.C n).Carrier (Dex.C n).Carrier (Dex.C n).Carrier _ x y).1 = x.1 + y.1 := rfl
theorem dXb2 (n : Nat) (x : (Dex.C n).Carrier) (y : Rat × Rat) : (@HAdd.hAdd (Dex.C n).Carrier (Dex.C n).Carrier (Dex.C n).Carrier _ x y).2 = x.2 + y.2 := rfl
theorem dXc1 (n : Nat) (x : Rat × Rat) (y : (Dex.C n).Carrier) : (@HSub.hSub (Dex.C n).Carrier (Dex.C n).Carrier (Dex.C n).Carrier _ x y).1 = x.1 - y.1 := by
  show x.1 + -y.1 = _; ring
theorem dXc2 (n : Nat) (x : Rat × Rat) (y : (Dex.C n).Carrier) : (@HSub.hSub (Dex.C n).Carrier (Dex.C n).Carrier (Dex.C n).Carrier _ x y).2 = x.2 - y.2 := by
  show x.2 + -y.2 = _; ring
theorem dXd1 (n : Nat) (x : (Dex.C n).Carrier) (y : Rat × Rat) : (@HSub.hSub (Dex.C n).Carrier (Dex.C n).Carrier (Dex.C n).Carrier _ x y).1 = x.1 - y.1 := by
  show x.1 + -y.1 = _; ring
theorem dXd2 (n : Nat) (x : (Dex.C n).Carrier) (y : Rat × Rat) : (@HSub.hSub (Dex.C n).Carrier (Dex.C n).Carrier (Dex.C n).Carrier _ x y).2 = x.2 - y.2 := by
  show x.2 + -y.2 = _; ring
theorem dXe1 (n : Nat) (x : Rat × Rat) (y : (Dex.C n).Carrier) : (qSub (Dex.C n) x y).1 = x.1 - y.1 := by
  show x.1 + -y.1 = _; ring
theorem dYe1 (n : Nat) (x : Rat × Rat) (y : (Dex.C n).Carrier) : ((Dex.C n).add x y).1 = x.1 + y.1 := rfl
theorem dXe2 (n : Nat) (x : Rat × Rat) (y : (Dex.C n).Carrier) : (qSub (Dex.C n) x y).2 = x.2 - y.2 := by
  show x.2 + -y.2 = _; ring
theorem dYe2 (n : Nat) (x : Rat × Rat) (y : (Dex.C n).Carrier) : ((Dex.C n).add x y).2 = x.2 + y.2 := rfl
theorem dXf1 (n : Nat) (x : (Dex.C n).Carrier) (y : Rat × Rat) : (qSub (Dex.C n) x y).1 = x.1 - y.1 := by
  show x.1 + -y.1 = _; ring
theorem dYf1 (n : Nat) (x : (Dex.C n).Carrier) (y : Rat × Rat) : ((Dex.C n).add x y).1 = x.1 + y.1 := rfl
theorem dXf2 (n : Nat) (x : (Dex.C n).Carrier) (y : Rat × Rat) : (qSub (Dex.C n) x y).2 = x.2 - y.2 := by
  show x.2 + -y.2 = _; ring
theorem dYf2 (n : Nat) (x : (Dex.C n).Carrier) (y : Rat × Rat) : ((Dex.C n).add x y).2 = x.2 + y.2 := rfl

theorem xiS (p q : Nat) (h : p + q = 2) :
    (xiEx p q h : Rat × Rat) = if p = 1 then ((0 : Rat), (1 : Rat)) else ((1 : Rat), (0 : Rat)) := by
  rcases p with _ | _ | p <;> rfl

theorem shx : (shiftCC Dex 0 xiEx 0 0 rfl : Rat × Rat) = ((1 : Rat), (0 : Rat)) := rfl

theorem part5 : ∃ (D : GenCyclicData) (sp : DifferentialSplitting D) (xi : TotCC D 2),
      (∃ z : (D.C 2).Carrier, (sp.bHi 1).toFun z ≠ (D.C 1).zero) ∧
      deltaCC D 1 xi = totCCZero D 1 ∧
      ¬ IsCyclicBoundary D 0 (shiftCC D 0 xi 0 0 rfl) ∧
      explicitS D 0 (xi 0 2 rfl) = shiftCC D 0 xi 0 0 rfl ∧
      (∀ w : (D.C 1).Carrier,
        (sp.bAlg 1).toFun (xi 0 2 rfl) ≠ oneSubT D 1 w) ∧
      ¬ CyclicHomologous D 0 (rawS D 0 (xi 0 2 rfl)) (shiftCC D 0 xi 0 0 rfl) := by
  refine ⟨Dex, spEx, xiEx, ⟨((1 : Rat), (0 : Rat)), ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg Prod.fst h
    simp only [dA1, dA2, dN1, dN2, dS1, dS2, dZ1, dZ2, dQ1, dQ2, dAd1, dAd2, dNe1, dNe2, dZe1, dZe2, dM1, dM2, dM1', dM2', dA1', dA2', dS1', dS2', dN1', dN2', dAd1', dAd2', dNe1', dNe2', dQ1', dQ2', dXa1, dXa2, dXb1, dXb2, dXc1, dXc2, dXd1, dXd2, dXe1, dYe1, dXe2, dYe2, dXf1, dYf1, dXf2, dYf2, dxb, dxb', dxt, dxN, dxL, dxs, dbA1, dbH, xiS, bF, b'F, tF, lamInvF, sigmaF, oneSubT_eq, totCCZero, rawS, stT] at h1
    norm_num at h1
  · funext p q h
    rcases p with _ | _ | p
    · obtain rfl : q = 1 := by omega
      rw [dEven Dex 1 xiEx 0 1 h (by norm_num)]
      apply v2ext <;> simp only [dA1, dA2, dN1, dN2, dS1, dS2, dZ1, dZ2, dQ1, dQ2, dAd1, dAd2, dNe1, dNe2, dZe1, dZe2, dM1, dM2, dM1', dM2', dA1', dA2', dS1', dS2', dN1', dN2', dAd1', dAd2', dNe1', dNe2', dQ1', dQ2', dXa1, dXa2, dXb1, dXb2, dXc1, dXc2, dXd1, dXd2, dXe1, dYe1, dXe2, dYe2, dXf1, dYf1, dXf2, dYf2, dxb, dxb', dxt, dxN, dxL, dxs, dbA1, dbH, xiS, bF, b'F, tF, lamInvF, sigmaF, oneSubT_eq, totCCZero, rawS, stT] <;> norm_num
    · obtain rfl : q = 0 := by omega
      rw [dOdd Dex 1 xiEx 1 0 h (by norm_num)]
      apply v2ext <;> simp only [dA1, dA2, dN1, dN2, dS1, dS2, dZ1, dZ2, dQ1, dQ2, dAd1, dAd2, dNe1, dNe2, dZe1, dZe2, dM1, dM2, dM1', dM2', dA1', dA2', dS1', dS2', dN1', dN2', dAd1', dAd2', dNe1', dNe2', dQ1', dQ2', dXa1, dXa2, dXb1, dXb2, dXc1, dXc2, dXd1, dXd2, dXe1, dYe1, dXe2, dYe2, dXf1, dYf1, dXf2, dYf2, dxb, dxb', dxt, dxN, dxL, dxs, dbA1, dbH, xiS, bF, b'F, tF, lamInvF, sigmaF, oneSubT_eq, totCCZero, rawS, stT] <;> norm_num
    · omega
  · rintro ⟨u, v, h⟩
    rw [shx] at h
    have h1 := congrArg Prod.fst h
    simp only [dA1, dA2, dN1, dN2, dS1, dS2, dZ1, dZ2, dQ1, dQ2, dAd1, dAd2, dNe1, dNe2, dZe1, dZe2, dM1, dM2, dM1', dM2', dA1', dA2', dS1', dS2', dN1', dN2', dAd1', dAd2', dNe1', dNe2', dQ1', dQ2', dXa1, dXa2, dXb1, dXb2, dXc1, dXc2, dXd1, dXd2, dXe1, dYe1, dXe2, dYe2, dXf1, dYf1, dXf2, dYf2, dxb, dxb', dxt, dxN, dxL, dxs, dbA1, dbH, xiS, bF, b'F, tF, lamInvF, sigmaF, oneSubT_eq, totCCZero, rawS, stT] at h1
    norm_num at h1
  · rw [eS, shx]
    apply v2ext <;> simp only [dA1, dA2, dN1, dN2, dS1, dS2, dZ1, dZ2, dQ1, dQ2, dAd1, dAd2, dNe1, dNe2, dZe1, dZe2, dM1, dM2, dM1', dM2', dA1', dA2', dS1', dS2', dN1', dN2', dAd1', dAd2', dNe1', dNe2', dQ1', dQ2', dXa1, dXa2, dXb1, dXb2, dXc1, dXc2, dXd1, dXd2, dXe1, dYe1, dXe2, dYe2, dXf1, dYf1, dXf2, dYf2, dxb, dxb', dxt, dxN, dxL, dxs, dbA1, dbH, xiS, bF, b'F, tF, lamInvF, sigmaF, oneSubT_eq, totCCZero, rawS, stT] <;> norm_num
  · intro w h
    have h1 := congrArg Prod.fst h
    simp only [dA1, dA2, dN1, dN2, dS1, dS2, dZ1, dZ2, dQ1, dQ2, dAd1, dAd2, dNe1, dNe2, dZe1, dZe2, dM1, dM2, dM1', dM2', dA1', dA2', dS1', dS2', dN1', dN2', dAd1', dAd2', dNe1', dNe2', dQ1', dQ2', dXa1, dXa2, dXb1, dXb2, dXc1, dXc2, dXd1, dXd2, dXe1, dYe1, dXe2, dYe2, dXf1, dYf1, dXf2, dYf2, dxb, dxb', dxt, dxN, dxL, dxs, dbA1, dbH, xiS, bF, b'F, tF, lamInvF, sigmaF, oneSubT_eq, totCCZero, rawS, stT] at h1
    norm_num at h1
  · rintro ⟨u, v, h⟩
    rw [shx] at h
    have h1 := congrArg Prod.fst h
    simp only [dA1, dA2, dN1, dN2, dS1, dS2, dZ1, dZ2, dQ1, dQ2, dAd1, dAd2, dNe1, dNe2, dZe1, dZe2, dM1, dM2, dM1', dM2', dA1', dA2', dS1', dS2', dN1', dN2', dAd1', dAd2', dNe1', dNe2', dQ1', dQ2', dXa1, dXa2, dXb1, dXb2, dXc1, dXc2, dXd1, dXd2, dXe1, dYe1, dXe2, dYe2, dXf1, dYf1, dXf2, dYf2, dxb, dxb', dxt, dxN, dxL, dxs, dbA1, dbH, xiS, bF, b'F, tF, lamInvF, sigmaF, oneSubT_eq, totCCZero, rawS, stT] at h1
    norm_num at h1

end OMA.X303

theorem OMA.solution : type_of% @OMA.S_mo_303779.main :=
  ⟨OMA.X303.part1, OMA.X303.part2, OMA.X303.part3a, OMA.X303.part3b, OMA.X303.part4,
    OMA.X303.part5⟩
