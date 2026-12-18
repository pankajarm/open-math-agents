import OMAStatements.S_mo_303779

open OMA.S_mo_303779

namespace OMA.P_mo_303779

/-! ### Section 1: Basic `QVec` and `QHom` algebra -/

private lemma qvec_add_right_neg (V : QVec) (a : V.Carrier) : V.add a (V.neg a) = V.zero := by
  rw [V.add_comm, V.add_left_neg]

private lemma qvec_zero_smul (V : QVec) (a : V.Carrier) : V.smul 0 a = V.zero := by
  have h : V.add (V.smul 0 a) (V.smul 0 a) = V.smul 0 a := by
    rw [← V.add_smul, Rat.add_zero]
  have h2 := congrArg (V.add (V.neg (V.smul 0 a))) h
  rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h2
  exact h2

private lemma qvec_smul_zero (V : QVec) (r : Rat) : V.smul r V.zero = V.zero := by
  have h : V.add (V.smul r V.zero) (V.smul r V.zero) = V.smul r V.zero := by
    rw [← V.smul_add, V.add_zero]
  have h2 := congrArg (V.add (V.neg (V.smul r V.zero))) h
  rw [← V.add_assoc, V.add_left_neg, V.zero_add] at h2
  exact h2

private lemma qvec_neg_eq_neg_one_smul (V : QVec) (a : V.Carrier) :
    V.neg a = V.smul (-1) a := by
  have h : V.add (V.smul (-1) a) a = V.zero := by
    calc V.add (V.smul (-1) a) a
        = V.add (V.smul (-1) a) (V.smul 1 a) := by rw [V.one_smul]
      _ = V.smul (-1 + 1) a := (V.add_smul (-1) 1 a).symm
      _ = V.smul 0 a := by rw [Rat.add_comm, Rat.add_neg_cancel]
      _ = V.zero := qvec_zero_smul V a
  calc V.neg a
      = V.add (V.neg a) V.zero := (V.add_zero _).symm
    _ = V.add (V.neg a) (V.add a (V.smul (-1) a)) := by rw [V.add_comm a, h]
    _ = V.add (V.add (V.neg a) a) (V.smul (-1) a) := (V.add_assoc _ _ _).symm
    _ = V.add V.zero (V.smul (-1) a) := by rw [V.add_left_neg]
    _ = V.smul (-1) a := V.zero_add _

private lemma qvec_neg_add (V : QVec) (a b : V.Carrier) :
    V.neg (V.add a b) = V.add (V.neg a) (V.neg b) := by
  rw [qvec_neg_eq_neg_one_smul, qvec_neg_eq_neg_one_smul, qvec_neg_eq_neg_one_smul, V.smul_add]

private lemma qvec_neg_smul (V : QVec) (r : Rat) (a : V.Carrier) :
    V.neg (V.smul r a) = V.smul r (V.neg a) := by
  rw [qvec_neg_eq_neg_one_smul, qvec_neg_eq_neg_one_smul, ← V.mul_smul, ← V.mul_smul, Rat.mul_comm]

private lemma qvec_neg_neg (V : QVec) (a : V.Carrier) :
    V.neg (V.neg a) = a := by
  rw [qvec_neg_eq_neg_one_smul, qvec_neg_eq_neg_one_smul, ← V.mul_smul]
  have h : (-1 : Rat) * (-1 : Rat) = 1 := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.one_mul]
  rw [h, V.one_smul]

private lemma qvec_add_four (V : QVec) (a b c d : V.Carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  calc V.add (V.add a b) (V.add c d)
      = V.add a (V.add b (V.add c d)) := V.add_assoc ..
    _ = V.add a (V.add (V.add b c) d) := by rw [← V.add_assoc b c d]
    _ = V.add a (V.add (V.add c b) d) := by rw [V.add_comm b c]
    _ = V.add a (V.add c (V.add b d)) := by rw [V.add_assoc c b d]
    _ = V.add (V.add a c) (V.add b d) := (V.add_assoc ..).symm

private lemma qvec_neg_zero (V : QVec) : V.neg V.zero = V.zero := by
  rw [qvec_neg_eq_neg_one_smul, qvec_smul_zero]

private lemma qvec_add_eq_zero_iff (V : QVec) (a b : V.Carrier) :
    V.add a b = V.zero ↔ a = V.neg b := by
  constructor
  · intro h
    calc a = V.add a V.zero := (V.add_zero a).symm
      _ = V.add a (V.add b (V.neg b)) := by rw [qvec_add_right_neg]
      _ = V.add (V.add a b) (V.neg b) := (V.add_assoc _ _ _).symm
      _ = V.add V.zero (V.neg b) := by rw [h]
      _ = V.neg b := V.zero_add _
  · intro h; rw [h, V.add_left_neg]

private lemma qvec_sub_eq_zero_iff (V : QVec) (a b : V.Carrier) :
    qSub V a b = V.zero ↔ a = b := by
  rw [qSub, qvec_add_eq_zero_iff, qvec_neg_neg]

private lemma qhom_map_zero {V W : QVec} (f : QHom V W) : f.toFun V.zero = W.zero := by
  rw [← qvec_zero_smul V V.zero, f.map_smul, qvec_zero_smul]

private lemma qhom_map_neg {V W : QVec} (f : QHom V W) (a : V.Carrier) :
    f.toFun (V.neg a) = W.neg (f.toFun a) := by
  rw [qvec_neg_eq_neg_one_smul, qvec_neg_eq_neg_one_smul, f.map_smul]

private lemma qhom_map_sub {V W : QVec} (f : QHom V W) (a b : V.Carrier) :
    f.toFun (qSub V a b) = qSub W (f.toFun a) (f.toFun b) := by
  rw [qSub, qSub, f.map_add, qhom_map_neg]

private lemma oneSubT_add (D : GenCyclicData) (n : Nat) (x y : (D.C n).Carrier) :
    oneSubT D n ((D.C n).add x y) = (D.C n).add (oneSubT D n x) (oneSubT D n y) := by
  simp only [oneSubT, qSub, (D.t n).map_add, qvec_neg_add]
  let V := D.C n
  calc V.add (V.add x y) (V.add (V.neg ((D.t n).toFun x)) (V.neg ((D.t n).toFun y)))
      = V.add x (V.add y (V.add (V.neg ((D.t n).toFun x)) (V.neg ((D.t n).toFun y)))) := V.add_assoc ..
    _ = V.add x (V.add (V.neg ((D.t n).toFun x)) (V.add y (V.neg ((D.t n).toFun y)))) := by
        rw [← V.add_assoc y, V.add_comm y, V.add_assoc]
    _ = V.add (V.add x (V.neg ((D.t n).toFun x))) (V.add y (V.neg ((D.t n).toFun y))) := (V.add_assoc ..).symm

private lemma oneSubT_smul (D : GenCyclicData) (n : Nat) (r : Rat) (x : (D.C n).Carrier) :
    oneSubT D n ((D.C n).smul r x) = (D.C n).smul r (oneSubT D n x) := by
  simp only [oneSubT, qSub, (D.t n).map_smul, qvec_neg_smul, (D.C n).smul_add]

private lemma oneSubT_neg (D : GenCyclicData) (n : Nat) (x : (D.C n).Carrier) :
    oneSubT D n ((D.C n).neg x) = (D.C n).neg (oneSubT D n x) := by
  rw [qvec_neg_eq_neg_one_smul, qvec_neg_eq_neg_one_smul, oneSubT_smul]

private lemma oneSubT_zero (D : GenCyclicData) (n : Nat) :
    oneSubT D n (D.C n).zero = (D.C n).zero := by
  simp only [oneSubT, qSub, qhom_map_zero, qvec_neg_zero, (D.C n).add_zero]

private lemma sigmaTilde_add (D : GenCyclicData) (n : Nat) (x y : (D.C n).Carrier) :
    sigmaTilde D n ((D.C n).add x y) = (D.C n).add (sigmaTilde D n x) (sigmaTilde D n y) := by
  simp only [sigmaTilde, (D.sigma n).map_add, (D.lamInv n).map_add]

private lemma sigmaTilde_smul (D : GenCyclicData) (n : Nat) (r : Rat) (x : (D.C n).Carrier) :
    sigmaTilde D n ((D.C n).smul r x) = (D.C n).smul r (sigmaTilde D n x) := by
  simp only [sigmaTilde, (D.sigma n).map_smul, (D.lamInv n).map_smul]

private lemma sigmaTilde_neg (D : GenCyclicData) (n : Nat) (x : (D.C n).Carrier) :
    sigmaTilde D n ((D.C n).neg x) = (D.C n).neg (sigmaTilde D n x) := by
  simp only [sigmaTilde, qhom_map_neg]

private lemma sigmaTilde_zero (D : GenCyclicData) (n : Nat) :
    sigmaTilde D n (D.C n).zero = (D.C n).zero := by
  simp only [sigmaTilde, qhom_map_zero]

/-! ### Section 2: Part 1 — Cyclic bicomplex and shift map -/

private lemma part1 (D : GenCyclicData) (n : Nat) :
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
        deltaCC D n (shiftCC D (n + 1) x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- deltaCC additive
    intro x y
    funext p q h
    simp only [deltaCC, totCCAdd]
    let V := D.C q
    cases p % 2 with
    | zero =>
      simp only [(D.b q).map_add, oneSubT_add]
      exact qvec_add_four V ..
    | succ k =>
      simp only [(D.b' q).map_add, qvec_neg_add, (D.norm q).map_add]
      exact qvec_add_four V ..
  · -- deltaCC smul
    intro r x
    funext p q h
    simp only [deltaCC, totCCSmul]
    cases p % 2 with
    | zero =>
      simp only [(D.b q).map_smul, oneSubT_smul, (D.C q).smul_add]
    | succ k =>
      simp only [(D.b' q).map_smul, qvec_neg_smul, (D.norm q).map_smul, (D.C q).smul_add]
  · -- deltaCC ∘ deltaCC = 0
    intro x
    funext p q h
    simp only [deltaCC, totCCZero]
    let V := D.C q
    cases hp : p % 2 with
    | zero =>
      have hp1 : (p + 1) % 2 = 1 := by omega
      simp only [hp1]
      rw [(D.b q).map_add, D.b_sq q, V.zero_add, oneSubT_add, oneSubT_neg]
      have h1 : ∀ z, oneSubT D q ((D.norm q).toFun z) = V.zero := D.one_sub_t_norm q
      rw [h1, V.add_zero]
      have h2 : ∀ z, (D.b q).toFun (oneSubT D (q + 1) z) = oneSubT D q ((D.b' q).toFun z) :=
        fun z => (D.one_sub_t_b' q z).symm
      rw [h2, qvec_add_right_neg]
    | succ k =>
      have hp1 : (p + 1) % 2 = 0 := by omega
      simp only [hp1]
      rw [(D.b' q).map_add, qhom_map_neg, D.b'_sq q, qvec_neg_zero, V.zero_add,
          (D.norm q).map_add]
      have h1 : ∀ z, (D.norm q).toFun (oneSubT D q z) = V.zero := D.norm_one_sub_t q
      rw [h1, V.add_zero, D.b'_norm q, V.add_left_neg]
  · -- shiftCC additive
    intro x y; funext p q h; rfl
  · -- shiftCC smul
    intro r x; funext p q h; rfl
  · -- shiftCC commutes with deltaCC
    intro x
    funext p q h
    simp only [shiftCC, deltaCC]
    have hp : (p + 2) % 2 = p % 2 := by omega
    rw [hp]

/-! ### Section 3: Part 2 — `explicitS` is well-defined on `H^lambda` -/

private lemma part2 (D : GenCyclicData) (n : Nat) :
    (∀ x y : (D.C (n + 2)).Carrier,
      explicitS D n ((D.C (n + 2)).add x y) =
        (D.C n).add (explicitS D n x) (explicitS D n y)) ∧
    (∀ (r : Rat) (x : (D.C (n + 2)).Carrier),
      explicitS D n ((D.C (n + 2)).smul r x) =
        (D.C n).smul r (explicitS D n x)) ∧
    (∀ x : (D.C (n + 2)).Carrier,
      IsCyclicCycle D (n + 2) x → IsCyclicCycle D n (explicitS D n x)) ∧
    (∀ x : (D.C (n + 2)).Carrier,
      IsCyclicBoundary D (n + 2) x → IsCyclicBoundary D n (explicitS D n x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [explicitS, (D.b (n + 1)).map_add, sigmaTilde_add, (D.b' n).map_add,
      (D.lamInv n).map_add, qvec_neg_add]
  · intro r x
    simp only [explicitS, (D.b (n + 1)).map_smul, sigmaTilde_smul, (D.b' n).map_smul,
      (D.lamInv n).map_smul, qvec_neg_smul]
  · intro x hx
    cases n with
    | zero => trivial
    | succ m =>
      rcases hx with ⟨w, hw⟩
      let u := (D.b' (m + 1)).toFun (sigmaTilde D (m + 2) ((D.b (m + 2)).toFun x))
      have hu_oneSubT : oneSubT D (m + 1) u = (D.C (m + 1)).zero := by
        change oneSubT D (m + 1) ((D.b' (m + 1)).toFun (sigmaTilde D (m + 2) ((D.b (m + 2)).toFun x))) = _
        rw [oneSubT, D.one_sub_t_b', sigmaTilde, D.one_sub_t_sigmaTilde]
        rw [qhom_map_sub, D.b_sq (m + 1), hw]
        have hnw : (D.norm (m + 2)).toFun (oneSubT D (m + 2) w) = (D.C (m + 2)).zero :=
          D.norm_one_sub_t (m + 2) w
        rw [hnw, qhom_map_zero, qhom_map_zero, qSub, qvec_neg_zero, (D.C (m + 1)).add_zero]
      have hu_eq : u = (D.norm (m + 1)).toFun ((D.lamInv (m + 1)).toFun u) := by
        have h1 : sigmaTilde D (m + 1) (oneSubT D (m + 1) u) = (D.C (m + 1)).zero := by
          rw [hu_oneSubT, sigmaTilde_zero]
        rw [sigmaTilde, oneSubT, D.sigmaTilde_one_sub_t] at h1
        have h2 := (qvec_sub_eq_zero_iff (D.C (m + 1)) _ _).mp h1
        rw [← D.norm_lamInv_comm] at h2
        exact h2
      have hN_zero : (D.norm m).toFun ((D.b m).toFun (explicitS D (m + 1) x)) = (D.C m).zero := by
        change (D.norm m).toFun ((D.b m).toFun ((D.C (m + 1)).neg ((D.lamInv (m + 1)).toFun u))) = _
        rw [qhom_map_neg, qhom_map_neg, ← D.b'_norm m, ← hu_eq]
        change (D.C m).neg ((D.b' m).toFun ((D.b' (m + 1)).toFun _)) = _
        rw [D.b'_sq m, qvec_neg_zero]
      refine ⟨sigmaTilde D m ((D.b m).toFun (explicitS D (m + 1) x)), ?_⟩
      have hst := D.one_sub_t_sigmaTilde m ((D.b m).toFun (explicitS D (m + 1) x))
      rw [hN_zero, qhom_map_zero] at hst
      change oneSubT D m (sigmaTilde D m ((D.b m).toFun (explicitS D (m + 1) x))) =
        (D.C m).add ((D.b m).toFun (explicitS D (m + 1) x)) ((D.C m).neg (D.C m).zero) at hst
      rw [qvec_neg_zero, (D.C m).add_zero] at hst
      exact hst.symm
  · intro x ⟨u, v, hx⟩
    have hbx : (D.b (n + 1)).toFun x = oneSubT D (n + 1) ((D.b' (n + 1)).toFun v) := by
      rw [hx, (D.b (n + 1)).map_add, D.b_sq (n + 1), (D.C (n + 1)).zero_add]
      exact (D.one_sub_t_b' (n + 1) v).symm
    have hst : sigmaTilde D (n + 1) ((D.b (n + 1)).toFun x) =
        qSub (D.C (n + 1)) ((D.b' (n + 1)).toFun v)
          ((D.norm (n + 1)).toFun ((D.lamInv (n + 1)).toFun ((D.b' (n + 1)).toFun v))) := by
      rw [hbx, sigmaTilde, oneSubT, D.sigmaTilde_one_sub_t, D.norm_lamInv_comm]
    let z := (D.b n).toFun ((D.lamInv (n + 1)).toFun ((D.b' (n + 1)).toFun v))
    have hexp : explicitS D n x = (D.lamInv n).toFun ((D.norm n).toFun z) := by
      rw [explicitS, hst, qhom_map_sub, D.b'_sq n, D.b'_norm n]
      rw [qSub, (D.C n).zero_add, qhom_map_neg, qvec_neg_neg]
    have hstz := D.one_sub_t_sigmaTilde n z
    -- (1 - t) (sigmaTilde z) = z - lamInv (N z), so lamInv (N z) = z + (1 - t) (- sigmaTilde z)
    refine ⟨(D.lamInv (n + 1)).toFun ((D.b' (n + 1)).toFun v), (D.C n).neg (sigmaTilde D n z), ?_⟩
    rw [hexp, oneSubT_neg]
    change (D.lamInv n).toFun ((D.norm n).toFun z) =
      (D.C n).add z ((D.C n).neg (oneSubT D n (sigmaTilde D n z)))
    rw [oneSubT, sigmaTilde, hstz, qSub, qvec_neg_add, qvec_neg_neg,
        ← (D.C n).add_assoc, qvec_add_right_neg, (D.C n).zero_add]

/-! ### Section 4: Part 3 — Agreement with `S_CC` and Loday 2.2.7 specialization -/

private lemma part3a (D : GenCyclicData) (n : Nat) (xi : TotCC D (n + 2))
    (hcyc : deltaCC D (n + 1) xi = totCCZero D (n + 1)) :
    IsCyclicCycle D (n + 2) (xi 0 (n + 2) (Nat.zero_add (n + 2))) ∧
    IsCyclicCycle D n (shiftCC D n xi 0 n (Nat.zero_add n)) ∧
    CyclicHomologous D n
      (explicitS D n (xi 0 (n + 2) (Nat.zero_add (n + 2))))
      (shiftCC D n xi 0 n (Nat.zero_add n)) := by
  let x := xi 0 (n + 2) (Nat.zero_add (n + 2))
  let y := xi 1 (n + 1) (by omega)
  let z := xi 2 n (by omega)
  have h01 : (D.C (n + 1)).add ((D.b (n + 1)).toFun x) (oneSubT D (n + 1) y) = (D.C (n + 1)).zero := by
    have h := congrFun (congrFun (congrFun hcyc 0) (n + 1)) (Nat.zero_add (n + 1))
    simpa [deltaCC, totCCZero] using h
  have hbx : (D.b (n + 1)).toFun x = oneSubT D (n + 1) ((D.C (n + 1)).neg y) := by
    rw [oneSubT_neg]
    exact (qvec_add_eq_zero_iff (D.C (n + 1)) _ _).mp h01
  have h10 : (D.C n).add ((D.C n).neg ((D.b' n).toFun y)) ((D.norm n).toFun z) = (D.C n).zero := by
    have h := congrFun (congrFun (congrFun hcyc 1) n) (by omega)
    simpa [deltaCC, totCCZero] using h
  have hb'y : (D.b' n).toFun y = (D.norm n).toFun z := by
    have h := (qvec_add_eq_zero_iff (D.C n) _ _).mp ((D.C n).add_comm _ _ ▸ h10)
    rw [qvec_neg_neg] at h
    exact h.symm
  refine ⟨⟨(D.C (n + 1)).neg y, hbx⟩, ?_, ?_⟩
  · -- shiftCC D n xi 0 n _ is a cyclic cycle
    cases n with
    | zero => trivial
    | succ m =>
      have h2m : (D.C m).add ((D.b m).toFun z) (oneSubT D m (xi 3 m (by omega))) = (D.C m).zero := by
        have h := congrFun (congrFun (congrFun hcyc 2) m) (by omega)
        simpa [deltaCC, totCCZero] using h
      refine ⟨(D.C m).neg (xi 3 m (by omega)), ?_⟩
      rw [oneSubT_neg]
      exact (qvec_add_eq_zero_iff (D.C m) _ _).mp h2m
  · -- CyclicHomologous D n (explicitS D n x) z
    have hst : sigmaTilde D (n + 1) ((D.b (n + 1)).toFun x) =
        qSub (D.C (n + 1)) ((D.C (n + 1)).neg y)
          ((D.norm (n + 1)).toFun ((D.lamInv (n + 1)).toFun ((D.C (n + 1)).neg y))) := by
      rw [hbx, sigmaTilde, oneSubT, D.sigmaTilde_one_sub_t, D.norm_lamInv_comm]
    let u := (D.lamInv (n + 1)).toFun y
    have hexp : explicitS D n x =
        (D.C n).add ((D.lamInv n).toFun ((D.norm n).toFun z))
          ((D.C n).neg ((D.lamInv n).toFun ((D.norm n).toFun ((D.b n).toFun u)))) := by
      rw [explicitS, hst, qhom_map_sub, qhom_map_neg, hb'y, qhom_map_neg, qhom_map_neg,
          qhom_map_neg, D.b'_norm n, qSub, qvec_neg_neg, (D.lamInv n).map_add, qhom_map_neg,
          qvec_neg_add, qvec_neg_neg]
    have hdiff : qSub (D.C n) (explicitS D n x) z =
        (D.C n).add ((D.b n).toFun ((D.C (n + 1)).neg u))
          (oneSubT D n (qSub (D.C n) (sigmaTilde D n ((D.b n).toFun u)) (sigmaTilde D n z))) := by
      rw [qSub, qSub, hexp, qhom_map_neg, oneSubT_add, oneSubT_neg]
      have h1 : oneSubT D n (sigmaTilde D n ((D.b n).toFun u)) =
          qSub (D.C n) ((D.b n).toFun u) ((D.lamInv n).toFun ((D.norm n).toFun ((D.b n).toFun u))) :=
        D.one_sub_t_sigmaTilde n ((D.b n).toFun u)
      have h2 : oneSubT D n (sigmaTilde D n z) =
          qSub (D.C n) z ((D.lamInv n).toFun ((D.norm n).toFun z)) :=
        D.one_sub_t_sigmaTilde n z
      rw [h1, h2]
      let V := D.C n
      let A := (D.lamInv n).toFun ((D.norm n).toFun z)
      let B := (D.lamInv n).toFun ((D.norm n).toFun ((D.b n).toFun u))
      let C := (D.b n).toFun u
      change V.add (V.add A (V.neg B)) (V.neg z) =
        V.add (V.neg C) (V.add (V.add C (V.neg B)) (V.neg (V.add z (V.neg A))))
      rw [qvec_neg_add, qvec_neg_neg, ← V.add_assoc (V.neg C), ← V.add_assoc (V.neg C),
          V.add_left_neg, V.zero_add, V.add_comm (V.neg z) A, ← V.add_assoc,
          V.add_comm (V.neg B) A]
    exact ⟨(D.C (n + 1)).neg u, qSub (D.C n) (sigmaTilde D n ((D.b n).toFun u)) (sigmaTilde D n z), hdiff⟩

private lemma part3b (D : GenCyclicData) (n : Nat)
    (hlam : ∀ (m : Nat) (z : (D.C m).Carrier),
      (D.lam m).toFun z = (D.C m).smul (Int.ofNat (m + 1) : Rat) z)
    (x : (D.C (n + 2)).Carrier) :
    explicitS D n x =
      (D.C n).smul (-(((Int.ofNat (n + 2) : Rat) * (Int.ofNat (n + 1) : Rat))⁻¹))
        ((D.b' n).toFun ((D.sigma (n + 1)).toFun ((D.b (n + 1)).toFun x))) := by
  have hinv : ∀ (m : Nat) (y : (D.C m).Carrier),
      (D.lamInv m).toFun y = (D.C m).smul ((Int.ofNat (m + 1) : Rat)⁻¹) y := by
    intro m y
    have hne : (Int.ofNat (m + 1) : Rat) ≠ 0 := by
      intro h; have h0 := congrArg Rat.num h; cases h0
    have h1 : (D.C m).smul (Int.ofNat (m + 1) : Rat) ((D.lamInv m).toFun y) = y := by
      rw [← hlam m, D.lam_lamInv]
    calc (D.lamInv m).toFun y
        = (D.C m).smul 1 ((D.lamInv m).toFun y) := ((D.C m).one_smul _).symm
      _ = (D.C m).smul (((Int.ofNat (m + 1) : Rat)⁻¹) * (Int.ofNat (m + 1) : Rat))
            ((D.lamInv m).toFun y) := by rw [Rat.inv_mul_cancel _ hne]
      _ = (D.C m).smul ((Int.ofNat (m + 1) : Rat)⁻¹)
            ((D.C m).smul (Int.ofNat (m + 1) : Rat) ((D.lamInv m).toFun y)) := (D.C m).mul_smul ..
      _ = (D.C m).smul ((Int.ofNat (m + 1) : Rat)⁻¹) y := by rw [h1]
  rw [explicitS, sigmaTilde, hinv (n + 1), (D.b' n).map_smul, hinv n,
      qvec_neg_eq_neg_one_smul, ← (D.C n).mul_smul, ← (D.C n).mul_smul]
  congr 1
  have hne1 : (Int.ofNat (n + 1) : Rat) ≠ 0 := by
    intro h; have h0 := congrArg Rat.num h; cases h0
  have hne2 : (Int.ofNat (n + 2) : Rat) ≠ 0 := by
    intro h; have h0 := congrArg Rat.num h; cases h0
  have hmul_inv : ((Int.ofNat (n + 2) : Rat) * (Int.ofNat (n + 1) : Rat))⁻¹ =
      (Int.ofNat (n + 1) : Rat)⁻¹ * (Int.ofNat (n + 2) : Rat)⁻¹ := by
    have hne12 : (Int.ofNat (n + 2) : Rat) * (Int.ofNat (n + 1) : Rat) ≠ 0 := by
      intro h
      have h1 := congrArg (· * (Int.ofNat (n + 1) : Rat)⁻¹) h
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne1, Rat.mul_one, Rat.zero_mul] at h1
      exact hne2 h1
    have hprod : ((Int.ofNat (n + 2) : Rat) * (Int.ofNat (n + 1) : Rat)) *
        ((Int.ofNat (n + 1) : Rat)⁻¹ * (Int.ofNat (n + 2) : Rat)⁻¹) = 1 := by
      calc ((Int.ofNat (n + 2) : Rat) * (Int.ofNat (n + 1) : Rat)) *
            ((Int.ofNat (n + 1) : Rat)⁻¹ * (Int.ofNat (n + 2) : Rat)⁻¹)
          = (Int.ofNat (n + 2) : Rat) * (((Int.ofNat (n + 1) : Rat) * (Int.ofNat (n + 1) : Rat)⁻¹) *
              (Int.ofNat (n + 2) : Rat)⁻¹) := by
            rw [Rat.mul_assoc, Rat.mul_assoc]
        _ = (Int.ofNat (n + 2) : Rat) * (1 * (Int.ofNat (n + 2) : Rat)⁻¹) := by
            rw [Rat.mul_inv_cancel _ hne1]
        _ = (Int.ofNat (n + 2) : Rat) * (Int.ofNat (n + 2) : Rat)⁻¹ := by rw [Rat.one_mul]
        _ = 1 := Rat.mul_inv_cancel _ hne2
    calc ((Int.ofNat (n + 2) : Rat) * (Int.ofNat (n + 1) : Rat))⁻¹
        = ((Int.ofNat (n + 2) : Rat) * (Int.ofNat (n + 1) : Rat))⁻¹ * 1 := (Rat.mul_one _).symm
      _ = ((Int.ofNat (n + 2) : Rat) * (Int.ofNat (n + 1) : Rat))⁻¹ *
          (((Int.ofNat (n + 2) : Rat) * (Int.ofNat (n + 1) : Rat)) *
            ((Int.ofNat (n + 1) : Rat)⁻¹ * (Int.ofNat (n + 2) : Rat)⁻¹)) := by rw [hprod]
      _ = (((Int.ofNat (n + 2) : Rat) * (Int.ofNat (n + 1) : Rat))⁻¹ *
            ((Int.ofNat (n + 2) : Rat) * (Int.ofNat (n + 1) : Rat))) *
          ((Int.ofNat (n + 1) : Rat)⁻¹ * (Int.ofNat (n + 2) : Rat)⁻¹) := (Rat.mul_assoc ..).symm
      _ = 1 * ((Int.ofNat (n + 1) : Rat)⁻¹ * (Int.ofNat (n + 2) : Rat)⁻¹) := by
          rw [Rat.inv_mul_cancel _ hne12]
      _ = (Int.ofNat (n + 1) : Rat)⁻¹ * (Int.ofNat (n + 2) : Rat)⁻¹ := Rat.one_mul _
  rw [hmul_inv, Rat.mul_assoc, Rat.neg_mul, Rat.one_mul]

/-! ### Section 5: Part 4 — 4-term dg / A_infty splitting -/

private lemma part4 (D : GenCyclicData) (sp : DifferentialSplitting D) (n : Nat)
    (x : (D.C (n + 2)).Carrier) :
    explicitS D n x =
      (D.C n).neg ((D.lamInv n).toFun
        ((D.C n).add
          ((D.C n).add
            ((sp.b'Alg n).toFun (sigmaTilde D (n + 1) ((sp.bAlg (n + 1)).toFun x)))
            ((sp.b'Alg n).toFun (sigmaTilde D (n + 1) ((sp.bHi (n + 1)).toFun x))))
          ((D.C n).add
            ((sp.b'Hi n).toFun (sigmaTilde D (n + 1) ((sp.bAlg (n + 1)).toFun x)))
            ((sp.b'Hi n).toFun (sigmaTilde D (n + 1) ((sp.bHi (n + 1)).toFun x)))))) := by
  rw [explicitS, sp.b_eq (n + 1) x, sigmaTilde_add, sp.b'_eq n,
      (sp.b'Alg n).map_add, (sp.b'Hi n).map_add]

/-! ### Section 6: Part 5 — Concrete dg cyclic complex witness over `Rat` -/

private def ratQVec : QVec where
  Carrier := Rat
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_zero := Rat.add_zero
  add_left_neg := fun a => by rw [Rat.add_comm]; exact Rat.add_neg_cancel a
  one_smul := Rat.one_mul
  mul_smul := Rat.mul_assoc
  smul_add := Rat.mul_add
  add_smul := Rat.add_mul

private def rat2QVec : QVec where
  Carrier := Rat × Rat
  zero := (0, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  neg := fun p => (-p.1, -p.2)
  smul := fun r p => (r * p.1, r * p.2)
  add_assoc := fun a b c => Prod.ext (Rat.add_assoc _ _ _) (Rat.add_assoc _ _ _)
  add_comm := fun a b => Prod.ext (Rat.add_comm _ _) (Rat.add_comm _ _)
  zero_add := fun a => Prod.ext (Rat.zero_add _) (Rat.zero_add _)
  add_zero := fun a => Prod.ext (Rat.add_zero _) (Rat.add_zero _)
  add_left_neg := fun a => Prod.ext (by change -a.1 + a.1 = 0; rw [Rat.add_comm]; exact Rat.add_neg_cancel _)
                                    (by change -a.2 + a.2 = 0; rw [Rat.add_comm]; exact Rat.add_neg_cancel _)
  one_smul := fun a => Prod.ext (Rat.one_mul _) (Rat.one_mul _)
  mul_smul := fun r s a => Prod.ext (Rat.mul_assoc _ _ _) (Rat.mul_assoc _ _ _)
  smul_add := fun r a b => Prod.ext (Rat.mul_add _ _ _) (Rat.mul_add _ _ _)
  add_smul := fun r s a => Prod.ext (Rat.add_mul _ _ _) (Rat.add_mul _ _ _)

private def qhomZero (V W : QVec) : QHom V W where
  toFun := fun _ => W.zero
  map_add := fun _ _ => (W.add_zero W.zero).symm
  map_smul := fun r _ => (qvec_smul_zero W r).symm

private def qhomId (V : QVec) : QHom V V where
  toFun := id
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

private def qhomScale (V : QVec) (c : Rat) : QHom V V where
  toFun := fun x => V.smul c x
  map_add := fun a b => V.smul_add c a b
  map_smul := fun r a => by rw [← V.mul_smul, Rat.mul_comm, V.mul_smul]

private def witB : (n : Nat) → QHom rat2QVec rat2QVec
  | 1 =>
    { toFun := fun x => ((-2 : Rat) * x.1, 0)
      map_add := fun a b => Prod.ext (Rat.mul_add _ _ _) (Rat.add_zero 0).symm
      map_smul := fun r a => Prod.ext
        (by change (-2 : Rat) * (r * a.1) = r * ((-2 : Rat) * a.1)
            rw [← Rat.mul_assoc, Rat.mul_comm (-2 : Rat) r, Rat.mul_assoc]) (Rat.mul_zero r).symm }
  | _ => qhomZero rat2QVec rat2QVec

private def witB' : (n : Nat) → QHom rat2QVec rat2QVec
  | 0 =>
    { toFun := fun p => ((2 : Rat) * p.1, 0)
      map_add := fun a b => Prod.ext (Rat.mul_add _ _ _) (Rat.add_zero 0).symm
      map_smul := fun r a => Prod.ext
        (by change (2 : Rat) * (r * a.1) = r * ((2 : Rat) * a.1)
            rw [← Rat.mul_assoc, Rat.mul_comm (2 : Rat) r, Rat.mul_assoc]) (Rat.mul_zero r).symm }
  | _ => qhomZero rat2QVec rat2QVec

private def witT : (n : Nat) → QHom rat2QVec rat2QVec
  | 1 =>
    { toFun := fun p => (-p.1, p.2)
      map_add := fun a b => Prod.ext (by change -(a.1 + b.1) = -a.1 + -b.1; rw [Rat.neg_add]) rfl
      map_smul := fun r a => Prod.ext (by change -(r * a.1) = r * -a.1; rw [Rat.mul_neg]) rfl }
  | _ => qhomId rat2QVec

private def witNorm : (n : Nat) → QHom rat2QVec rat2QVec
  | 0 => qhomScale rat2QVec 2
  | 1 =>
    { toFun := fun p => (0, (2 : Rat) * p.2)
      map_add := fun a b => Prod.ext (Rat.add_zero 0).symm (Rat.mul_add _ _ _)
      map_smul := fun r a => Prod.ext (Rat.mul_zero r).symm
        (by change (2 : Rat) * (r * a.2) = r * ((2 : Rat) * a.2)
            rw [← Rat.mul_assoc, Rat.mul_comm (2 : Rat) r, Rat.mul_assoc]) }
  | _ => qhomId rat2QVec

private def witLam : (n : Nat) → QHom rat2QVec rat2QVec
  | 0 => qhomScale rat2QVec 2
  | 1 => qhomScale rat2QVec 2
  | _ => qhomId rat2QVec

private def witLamInv : (n : Nat) → QHom rat2QVec rat2QVec
  | 0 => qhomScale rat2QVec (1 / 2)
  | 1 => qhomScale rat2QVec (1 / 2)
  | _ => qhomId rat2QVec

private def witSigma : (n : Nat) → QHom rat2QVec rat2QVec
  | 1 =>
    { toFun := fun p => (p.1, 0)
      map_add := fun _ _ => Prod.ext rfl (Rat.add_zero 0).symm
      map_smul := fun r _ => Prod.ext rfl (Rat.mul_zero r).symm }
  | _ => qhomZero rat2QVec rat2QVec

private lemma rat_two_ne_zero : (2 : Rat) ≠ 0 := fun h => by cases congrArg Rat.num h

private lemma rat_half_mul_two_eq_one : (1 / 2 : Rat) * (2 : Rat) = 1 := by
  rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel _ rat_two_ne_zero]

private lemma rat_half_mul_two (x : Rat) : (1 / 2 : Rat) * ((2 : Rat) * x) = x := by
  rw [← Rat.mul_assoc, rat_half_mul_two_eq_one, Rat.one_mul]

private lemma rat_two_mul_half (x : Rat) : (2 : Rat) * ((1 / 2 : Rat) * x) = x := by
  rw [← Rat.mul_assoc, Rat.mul_comm (2 : Rat), rat_half_mul_two_eq_one, Rat.one_mul]

private lemma rat_sub_neg_self (x : Rat) : x + -(-x) = (2 : Rat) * x := by
  rw [Rat.neg_neg]
  have h : (2 : Rat) = 1 + 1 := Rat.intCast_add 1 1
  rw [h, Rat.add_mul, Rat.one_mul]

private def witD : GenCyclicData where
  C := fun _ => rat2QVec
  b := witB
  b' := witB'
  t := witT
  norm := witNorm
  lam := witLam
  lamInv := witLamInv
  sigma := witSigma
  b_sq := fun n x => by
    match n with
    | 0 => rfl
    | 1 => exact Prod.ext (Rat.mul_zero _) rfl
    | _ + 2 => rfl
  b'_sq := fun n x => by
    match n with
    | 0 => exact Prod.ext (Rat.mul_zero _) rfl
    | 1 => rfl
    | _ + 2 => rfl
  one_sub_t_b' := fun n x => by
    match n with
    | 0 => exact Prod.ext (Rat.add_neg_cancel _) (Rat.add_neg_cancel _)
    | 1 =>
      exact Prod.ext
        (by change (0 : Rat) + -(0 : Rat) = (-2 : Rat) * (x.1 + -x.1)
            rw [Rat.add_neg_cancel, Rat.add_neg_cancel, Rat.mul_zero])
        (by change (0 : Rat) + -(0 : Rat) = 0; exact Rat.add_neg_cancel 0)
    | _ + 2 => exact Prod.ext (Rat.add_neg_cancel _) (Rat.add_neg_cancel _)
  b'_norm := fun n x => by
    match n with
    | 0 => exact Prod.ext (by change (2 : Rat) * 0 = (2 : Rat) * 0; rfl) (Rat.mul_zero _).symm
    | 1 => exact Prod.ext rfl (Rat.mul_zero _).symm
    | _ + 2 => rfl
  one_sub_t_norm := fun n x => by
    match n with
    | 0 => exact Prod.ext (Rat.add_neg_cancel _) (Rat.add_neg_cancel _)
    | 1 => exact Prod.ext (by change (0 : Rat) + -(-(0 : Rat)) = 0; rw [Rat.neg_neg, Rat.add_zero]) (Rat.add_neg_cancel _)
    | _ + 2 => exact Prod.ext (Rat.add_neg_cancel _) (Rat.add_neg_cancel _)
  norm_one_sub_t := fun n x => by
    match n with
    | 0 => exact Prod.ext (by change (2 : Rat) * (x.1 + -x.1) = 0; rw [Rat.add_neg_cancel, Rat.mul_zero])
                          (by change (2 : Rat) * (x.2 + -x.2) = 0; rw [Rat.add_neg_cancel, Rat.mul_zero])
    | 1 => exact Prod.ext rfl (by change (2 : Rat) * (x.2 + -x.2) = 0; rw [Rat.add_neg_cancel, Rat.mul_zero])
    | _ + 2 => exact Prod.ext (Rat.add_neg_cancel _) (Rat.add_neg_cancel _)
  lam_lamInv := fun n x => by
    match n with
    | 0 => exact Prod.ext (rat_two_mul_half x.1) (rat_two_mul_half x.2)
    | 1 => exact Prod.ext (rat_two_mul_half x.1) (rat_two_mul_half x.2)
    | _ + 2 => rfl
  lamInv_lam := fun n x => by
    match n with
    | 0 => exact Prod.ext (rat_half_mul_two x.1) (rat_half_mul_two x.2)
    | 1 => exact Prod.ext (rat_half_mul_two x.1) (rat_half_mul_two x.2)
    | _ + 2 => rfl
  norm_lamInv_comm := fun n x => by
    match n with
    | 0 =>
      exact Prod.ext
        (by change (2 : Rat) * ((1 / 2 : Rat) * x.1) = (1 / 2 : Rat) * ((2 : Rat) * x.1); rw [rat_two_mul_half, rat_half_mul_two])
        (by change (2 : Rat) * ((1 / 2 : Rat) * x.2) = (1 / 2 : Rat) * ((2 : Rat) * x.2); rw [rat_two_mul_half, rat_half_mul_two])
    | 1 =>
      exact Prod.ext
        (Rat.mul_zero _).symm
        (by change (2 : Rat) * ((1 / 2 : Rat) * x.2) = (1 / 2 : Rat) * ((2 : Rat) * x.2); rw [rat_two_mul_half, rat_half_mul_two])
    | _ + 2 => rfl
  one_sub_t_sigmaTilde := fun n x => by
    match n with
    | 0 =>
      exact Prod.ext
        (by change (1 / 2 : Rat) * 0 + -((1 / 2 : Rat) * 0) = x.1 + -((1 / 2 : Rat) * ((2 : Rat) * x.1))
            rw [rat_half_mul_two, Rat.add_neg_cancel, Rat.add_neg_cancel])
        (by change (1 / 2 : Rat) * 0 + -((1 / 2 : Rat) * 0) = x.2 + -((1 / 2 : Rat) * ((2 : Rat) * x.2))
            rw [rat_half_mul_two, Rat.add_neg_cancel, Rat.add_neg_cancel])
    | 1 =>
      exact Prod.ext
        (by change (1 / 2 : Rat) * x.1 + -(-((1 / 2 : Rat) * x.1)) = x.1 + -((1 / 2 : Rat) * 0)
            rw [rat_sub_neg_self, rat_two_mul_half, Rat.mul_zero]; exact (Rat.add_zero _).symm)
        (by change (1 / 2 : Rat) * 0 + -((1 / 2 : Rat) * 0) = x.2 + -((1 / 2 : Rat) * ((2 : Rat) * x.2))
            rw [rat_half_mul_two, Rat.add_neg_cancel, Rat.add_neg_cancel])
    | _ + 2 =>
      exact Prod.ext
        (by change (0 : Rat) + -(0 : Rat) = x.1 + -x.1; rw [Rat.add_neg_cancel, Rat.add_neg_cancel])
        (by change (0 : Rat) + -(0 : Rat) = x.2 + -x.2; rw [Rat.add_neg_cancel, Rat.add_neg_cancel])
  sigmaTilde_one_sub_t := fun n x => by
    match n with
    | 0 =>
      exact Prod.ext
        (by change (1 / 2 : Rat) * 0 = x.1 + -((1 / 2 : Rat) * ((2 : Rat) * x.1))
            rw [rat_half_mul_two, Rat.add_neg_cancel, Rat.mul_zero])
        (by change (1 / 2 : Rat) * 0 = x.2 + -((1 / 2 : Rat) * ((2 : Rat) * x.2))
            rw [rat_half_mul_two, Rat.add_neg_cancel, Rat.mul_zero])
    | 1 =>
      exact Prod.ext
        (by change (1 / 2 : Rat) * (x.1 + -(-x.1)) = x.1 + -((1 / 2 : Rat) * 0)
            rw [rat_sub_neg_self, rat_half_mul_two, Rat.mul_zero]; exact (Rat.add_zero _).symm)
        (by change (1 / 2 : Rat) * 0 = x.2 + -((1 / 2 : Rat) * ((2 : Rat) * x.2))
            rw [rat_half_mul_two, Rat.add_neg_cancel, Rat.mul_zero])
    | _ + 2 =>
      exact Prod.ext
        (by change (0 : Rat) = x.1 + -x.1; rw [Rat.add_neg_cancel])
        (by change (0 : Rat) = x.2 + -x.2; rw [Rat.add_neg_cancel])

private def witBAlg1 : QHom rat2QVec rat2QVec where
  toFun := fun x => ((-2 : Rat) * x.1, x.1)
  map_add := fun a b => Prod.ext (Rat.mul_add _ _ _) rfl
  map_smul := fun r a => Prod.ext
    (by change (-2 : Rat) * (r * a.1) = r * ((-2 : Rat) * a.1)
        rw [← Rat.mul_assoc, Rat.mul_comm (-2 : Rat) r, Rat.mul_assoc]) rfl

private def witBHi1 : QHom rat2QVec rat2QVec where
  toFun := fun x => (0, -x.1)
  map_add := fun a b => Prod.ext (Rat.add_zero 0).symm (by change -(a.1 + b.1) = -a.1 + -b.1; rw [Rat.neg_add])
  map_smul := fun r a => Prod.ext (Rat.mul_zero r).symm (by change -(r * a.1) = r * -a.1; rw [Rat.mul_neg])

private def witSp : DifferentialSplitting witD where
  bAlg := fun n => match n with | 1 => witBAlg1 | n => witB n
  bHi := fun n => match n with | 1 => witBHi1 | _ => qhomZero rat2QVec rat2QVec
  b'Alg := witB'
  b'Hi := fun _ => qhomZero rat2QVec rat2QVec
  b_eq := fun n x => by
    match n with
    | 0 => exact (rat2QVec.add_zero _).symm
    | 1 => exact Prod.ext (Rat.add_zero _).symm (Rat.add_neg_cancel x.1).symm
    | _ + 2 => exact (rat2QVec.add_zero _).symm
  b'_eq := fun _ _ => (rat2QVec.add_zero _).symm

private def witXi : TotCC witD 2 :=
  fun p q _ =>
    match p, q with
    | 0, 2 => ((1 : Rat), (0 : Rat))
    | 1, 1 => ((1 : Rat), (0 : Rat))
    | 2, 0 => ((1 : Rat), (0 : Rat))
    | _, _ => ((0 : Rat), (0 : Rat))

private lemma part5 :
    ∃ (D : GenCyclicData) (sp : DifferentialSplitting D) (xi : TotCC D 2),
      (∃ z : (D.C 2).Carrier, (sp.bHi 1).toFun z ≠ (D.C 1).zero) ∧
      deltaCC D 1 xi = totCCZero D 1 ∧
      ¬ IsCyclicBoundary D 0 (shiftCC D 0 xi 0 0 rfl) ∧
      explicitS D 0 (xi 0 2 rfl) = shiftCC D 0 xi 0 0 rfl ∧
      (∀ w : (D.C 1).Carrier,
        (sp.bAlg 1).toFun (xi 0 2 rfl) ≠ oneSubT D 1 w) ∧
      ¬ CyclicHomologous D 0 (rawS D 0 (xi 0 2 rfl)) (shiftCC D 0 xi 0 0 rfl) := by
  refine ⟨witD, witSp, witXi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨((1 : Rat), (0 : Rat)), ?_⟩
    intro h
    have h2 : (-1 : Rat) = 0 := congrArg Prod.snd h
    have hnum := congrArg Rat.num h2
    cases hnum
  · funext p q h
    match p, q with
    | 0, 1 =>
      exact Prod.ext
        (by change (-2 : Rat) * 1 + (1 + -(-(1 : Rat))) = 0
            rw [Rat.mul_one, rat_sub_neg_self, Rat.mul_one, Rat.add_comm]; exact Rat.add_neg_cancel 2)
        (by change (0 : Rat) + (0 + -(0 : Rat)) = 0
            rw [Rat.add_neg_cancel, Rat.add_zero])
    | 1, 0 =>
      exact Prod.ext
        (by change -((2 : Rat) * 1) + (2 : Rat) * 1 = 0
            rw [Rat.add_comm]; exact Rat.add_neg_cancel _)
        (by change -(0 : Rat) + (2 : Rat) * 0 = 0
            rw [Rat.mul_zero, Rat.add_zero]; rfl)
    | _ + 2, _ => omega
    | 0, 0 => omega
    | 0, _ + 2 => omega
    | 1, _ + 1 => omega
  · rintro ⟨u, v, hv⟩
    have h1 : (1 : Rat) = 0 + (v.1 + -v.1) := congrArg Prod.fst hv
    rw [Rat.add_neg_cancel, Rat.add_zero] at h1
    have hnum := congrArg Rat.num h1
    cases hnum
  · exact Prod.ext
      (by change -((1 / 2 : Rat) * ((2 : Rat) * ((1 / 2 : Rat) * ((-2 : Rat) * 1)))) = 1
          rw [Rat.mul_one, rat_two_mul_half, Rat.mul_neg, Rat.neg_neg]
          exact rat_half_mul_two_eq_one)
      (by change -((1 / 2 : Rat) * 0) = 0
          rw [Rat.mul_zero]; rfl)
  · intro w hw
    have h2 : (1 : Rat) = w.2 + -w.2 := congrArg Prod.snd hw
    rw [Rat.add_neg_cancel] at h2
    have hnum := congrArg Rat.num h2
    cases hnum
  · rintro ⟨u, v, hv⟩
    have h1 : -((2 : Rat) * ((-2 : Rat) * 1)) + -(1 : Rat) = 0 + (v.1 + -v.1) := congrArg Prod.fst hv
    rw [Rat.add_neg_cancel, Rat.add_zero, Rat.mul_one, Rat.mul_neg, Rat.neg_neg] at h1
    have h4 : (2 : Rat) * (2 : Rat) = (3 : Rat) + (1 : Rat) := by
      have h1' : (2 : Rat) * (2 : Rat) = ((2 * 2 : Int) : Rat) := (Rat.intCast_mul 2 2).symm
      have h2' : (3 : Rat) + (1 : Rat) = ((3 + 1 : Int) : Rat) := (Rat.intCast_add 3 1).symm
      rw [h1', h2']; rfl
    rw [h4, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h1
    have hnum := congrArg Rat.num h1
    cases hnum

end OMA.P_mo_303779

theorem OMA.solution : type_of% @OMA.S_mo_303779.main := by
  exact ⟨OMA.P_mo_303779.part1, OMA.P_mo_303779.part2,
    OMA.P_mo_303779.part3a, OMA.P_mo_303779.part3b,
    OMA.P_mo_303779.part4, OMA.P_mo_303779.part5⟩
