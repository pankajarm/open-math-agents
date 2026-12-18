import OMAStatements.S_mo_288338

namespace OMA_mo_288338

open OMA.S_mo_288338

/-! ### `F2Space` algebraic helpers -/

private theorem f2_add_zero (V : F2Space) (a : V.Carrier) : V.add a V.zero = a := by
  rw [V.add_comm, V.zero_add]

private theorem f2_add_eq_zero_iff (V : F2Space) (a b : V.Carrier) :
    V.add a b = V.zero ↔ a = b := by
  constructor
  · intro h
    calc a = V.add a V.zero := (f2_add_zero V a).symm
      _ = V.add a (V.add b b) := by rw [V.add_self]
      _ = V.add (V.add a b) b := (V.add_assoc a b b).symm
      _ = b := by rw [h, V.zero_add]
  · intro h; rw [h, V.add_self]

private theorem f2_add_eq_iff (V : F2Space) (a b c : V.Carrier) :
    V.add a b = c ↔ a = V.add b c := by
  constructor
  · intro h
    calc a = V.add a V.zero := (f2_add_zero V a).symm
      _ = V.add a (V.add b b) := by rw [V.add_self]
      _ = V.add (V.add a b) b := (V.add_assoc a b b).symm
      _ = V.add b c := by rw [h, V.add_comm]
  · intro h
    rw [h, V.add_comm b c, V.add_assoc, V.add_self, f2_add_zero]

private theorem f2_add4_rearrange (V : F2Space) (a b c d : V.Carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, ← V.add_assoc b c d, V.add_comm b c, V.add_assoc c b d, ← V.add_assoc]

private theorem f2Smul_add (V : F2Space) (c : Bool) (x y : V.Carrier) :
    f2Smul V c (V.add x y) = V.add (f2Smul V c x) (f2Smul V c y) := by
  cases c with
  | false => exact (V.zero_add V.zero).symm
  | true => rfl

/-! ### Part 1: Alternation and Commutativity Cocycle Criteria -/

private theorem part1a (V : F2Space) (I : Type) (S : RybaAxisSystem V I)
    (lam : I → V.Carrier → V.Carrier) (t : I) :
    rybaMul S lam t t = V.zero ↔
    lam t (S.axis t) = f2Smul V (S.form.B (S.axis t) (S.axis t)) (S.axis t) := by
  dsimp only [rybaMul]
  rw [S.axis_fixed t, V.add_self, V.zero_add, V.add_comm]
  exact f2_add_eq_zero_iff V _ _

private theorem part1b (V : F2Space) (I : Type) (S : RybaAxisSystem V I)
    (lam : I → V.Carrier → V.Carrier) (t t' : I) :
    rybaMul S lam t t' = rybaMul S lam t' t ↔
    V.add (lam t (S.axis t')) (lam t' (S.axis t)) =
      V.add (V.add (V.add (S.act t (S.axis t')) (S.act t' (S.axis t)))
                   (V.add (S.axis t') (S.axis t)))
            (f2Smul V (S.form.B (S.axis t') (S.axis t)) (V.add (S.axis t) (S.axis t'))) := by
  dsimp only [rybaMul]
  rw [← f2_add_eq_zero_iff V, f2_add4_rearrange V]
  rw [f2_add_eq_zero_iff V]
  rw [f2_add4_rearrange V (V.add (S.act t (S.axis t')) (S.axis t')) _ _ _,
      f2_add4_rearrange V (S.act t (S.axis t')) (S.axis t') (S.act t' (S.axis t)) (S.axis t),
      S.form.symm (S.axis t) (S.axis t'), ← f2Smul_add V]
  exact eq_comm

/-! ### Part 2: Exact Vanishing Criterion for `lam = 0` -/

private theorem part2 (V : F2Space) (I : Type) (S : RybaAxisSystem V I) :
    ((∀ t, rybaMul S (zeroLam V I) t t = V.zero) ∧
     (∀ t t', rybaMul S (zeroLam V I) t t' = rybaMul S (zeroLam V I) t' t)) ↔
    ((∀ t, f2Smul V (S.form.B (S.axis t) (S.axis t)) (S.axis t) = V.zero) ∧
     (∀ t t',
       (S.form.B (S.axis t) (S.axis t') = false →
         V.add (S.act t (S.axis t')) (S.axis t') = V.add (S.act t' (S.axis t)) (S.axis t)) ∧
       (S.form.B (S.axis t) (S.axis t') = true →
         S.act t (S.axis t') = S.act t' (S.axis t)))) := by
  constructor
  · rintro ⟨halt, hcomm⟩
    refine ⟨fun t => ((part1a V I S (zeroLam V I) t).mp (halt t)).symm, fun t t' => ?_⟩
    have hc := (part1b V I S (zeroLam V I) t t').mp (hcomm t t')
    dsimp only [zeroLam] at hc
    rw [V.add_self, S.form.symm (S.axis t') (S.axis t)] at hc
    constructor
    · intro hf
      rw [hf] at hc
      simp only [f2Smul, Bool.false_eq_true, ↓reduceIte] at hc
      rw [f2_add_zero] at hc
      have h1 := (f2_add_eq_zero_iff V _ _).mp hc.symm
      rw [← f2_add_eq_zero_iff V, f2_add4_rearrange V] at h1
      exact (f2_add_eq_zero_iff V _ _).mp h1
    · intro ht
      rw [ht] at hc
      simp only [f2Smul, ↓reduceIte] at hc
      rw [V.add_comm (S.axis t) (S.axis t'), V.add_assoc, V.add_self, f2_add_zero] at hc
      exact (f2_add_eq_zero_iff V _ _).mp hc.symm
  · rintro ⟨hiso, hrel⟩
    refine ⟨fun t => (part1a V I S (zeroLam V I) t).mpr (hiso t).symm, fun t t' => ?_⟩
    apply (part1b V I S (zeroLam V I) t t').mpr
    dsimp only [zeroLam]
    rw [V.add_self, S.form.symm (S.axis t') (S.axis t)]
    cases hB : S.form.B (S.axis t) (S.axis t') with
    | false =>
      simp only [f2Smul, Bool.false_eq_true, ↓reduceIte]
      rw [f2_add_zero]
      have h1 := (hrel t t').1 hB
      rw [f2_add4_rearrange V, h1, V.add_self]
    | true =>
      simp only [f2Smul, ↓reduceIte]
      have h1 := (hrel t t').2 hB
      rw [h1, V.add_self, V.zero_add, V.add_comm (S.axis t) (S.axis t'), V.add_self]

/-! ### Part 3: Concrete `S_3` (3A-type, `lam = 0`) Realization on `F_2^3` -/

private theorem extMul_3 (M : Fin 3 → Fin 3 → (Fin 3 → Bool)) (x y : Fin 3 → Bool) (i : Fin 3) :
    extMul M x y i =
      xor (xor (xor false
            (xor (xor (xor false (f2Smul (f2VecSpace 3) (and (x ⟨0, by decide⟩) (y ⟨0, by decide⟩)) (M ⟨0, by decide⟩ ⟨0, by decide⟩) i))
                      (f2Smul (f2VecSpace 3) (and (x ⟨0, by decide⟩) (y ⟨1, by decide⟩)) (M ⟨0, by decide⟩ ⟨1, by decide⟩) i))
                 (f2Smul (f2VecSpace 3) (and (x ⟨0, by decide⟩) (y ⟨2, by decide⟩)) (M ⟨0, by decide⟩ ⟨2, by decide⟩) i)))
            (xor (xor (xor false (f2Smul (f2VecSpace 3) (and (x ⟨1, by decide⟩) (y ⟨0, by decide⟩)) (M ⟨1, by decide⟩ ⟨0, by decide⟩) i))
                      (f2Smul (f2VecSpace 3) (and (x ⟨1, by decide⟩) (y ⟨1, by decide⟩)) (M ⟨1, by decide⟩ ⟨1, by decide⟩) i))
                 (f2Smul (f2VecSpace 3) (and (x ⟨1, by decide⟩) (y ⟨2, by decide⟩)) (M ⟨1, by decide⟩ ⟨2, by decide⟩) i)))
          (xor (xor (xor false (f2Smul (f2VecSpace 3) (and (x ⟨2, by decide⟩) (y ⟨0, by decide⟩)) (M ⟨2, by decide⟩ ⟨0, by decide⟩) i))
                    (f2Smul (f2VecSpace 3) (and (x ⟨2, by decide⟩) (y ⟨1, by decide⟩)) (M ⟨2, by decide⟩ ⟨1, by decide⟩) i))
               (f2Smul (f2VecSpace 3) (and (x ⟨2, by decide⟩) (y ⟨2, by decide⟩)) (M ⟨2, by decide⟩ ⟨2, by decide⟩) i)) := rfl

private theorem fin3_elim {P : Fin 3 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ x : Fin 3, P x := by
  rintro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

private theorem s3_M3_table (a b i : Fin 3) :
    rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3)) a b i = decide (a.val ≠ b.val) := by
  revert a b i
  refine fin3_elim ?_ ?_ ?_ <;> refine fin3_elim ?_ ?_ ?_ <;> refine fin3_elim ?_ ?_ ?_ <;> rfl

private theorem extMul_s3_eq (x y : Fin 3 → Bool) (i : Fin 3) :
    extMul (rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3))) x y i =
      xor (and (x ⟨0, by decide⟩) (xor (y ⟨1, by decide⟩) (y ⟨2, by decide⟩)))
        (xor (and (x ⟨1, by decide⟩) (xor (y ⟨0, by decide⟩) (y ⟨2, by decide⟩)))
             (and (x ⟨2, by decide⟩) (xor (y ⟨0, by decide⟩) (y ⟨1, by decide⟩)))) := by
  rw [extMul_3 (rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3)))]
  have hf : ∀ (c : Bool) (a b : Fin 3),
      f2Smul (f2VecSpace 3) c (rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3)) a b) i =
      and c (decide (a.val ≠ b.val)) := by
    intro c a b; cases c
    · rfl
    · exact s3_M3_table a b i
  simp only [hf]
  cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;>
  cases y ⟨0, by decide⟩ <;> cases y ⟨1, by decide⟩ <;> cases y ⟨2, by decide⟩ <;> rfl

private theorem part3 :
    let M3 := rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3))
    (∀ x y, extMul M3 x y = extMul M3 y x) ∧
    (∀ x, extMul M3 x x = (f2VecSpace 3).zero) ∧
    (∀ t x y, s3System.act t (extMul M3 x y) = extMul M3 (s3System.act t x) (s3System.act t y)) ∧
    (∀ x y z, extMul M3 (extMul M3 x y) z = (f2VecSpace 3).zero) ∧
    (M3 ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ (f2VecSpace 3).zero) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y; funext i; rw [extMul_s3_eq, extMul_s3_eq]
    cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;>
    cases y ⟨0, by decide⟩ <;> cases y ⟨1, by decide⟩ <;> cases y ⟨2, by decide⟩ <;> rfl
  · intro x; funext i; rw [extMul_s3_eq]
    cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;> rfl
  · intro t x y; funext i
    change extMul (rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3))) x y (s3Swap t i) =
      extMul (rybaMul s3System (zeroLam (f2VecSpace 3) (Fin 3)))
        (fun j => x (s3Swap t j)) (fun j => y (s3Swap t j)) i
    rw [extMul_s3_eq, extMul_s3_eq]
    rcases t with ⟨tv, htv⟩
    match tv, htv with
    | 0, _ | 1, _ | 2, _ =>
      dsimp only [s3Swap]
      cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;>
      cases y ⟨0, by decide⟩ <;> cases y ⟨1, by decide⟩ <;> cases y ⟨2, by decide⟩ <;> rfl
  · intro x y z; funext i
    rw [extMul_s3_eq, extMul_s3_eq, extMul_s3_eq, extMul_s3_eq]
    generalize xor (and (x ⟨0, by decide⟩) (xor (y ⟨1, by decide⟩) (y ⟨2, by decide⟩)))
      (xor (and (x ⟨1, by decide⟩) (xor (y ⟨0, by decide⟩) (y ⟨2, by decide⟩)))
           (and (x ⟨2, by decide⟩) (xor (y ⟨0, by decide⟩) (y ⟨1, by decide⟩)))) = c
    cases c <;> cases z ⟨0, by decide⟩ <;> cases z ⟨1, by decide⟩ <;> cases z ⟨2, by decide⟩ <;> rfl
  · intro h
    have h0 := congrFun h ⟨0, by decide⟩
    exact Bool.noConfusion h0

/-! ### Part 4: Concrete `D_8` (4A-type) Realization on `F_2^4` -/

private theorem extMul_4 (M : Fin 4 → Fin 4 → (Fin 4 → Bool)) (x y : Fin 4 → Bool) (i : Fin 4) :
    extMul M x y i =
      xor (xor (xor (xor false
            (xor (xor (xor (xor false (f2Smul (f2VecSpace 4) (and (x ⟨0, by decide⟩) (y ⟨0, by decide⟩)) (M ⟨0, by decide⟩ ⟨0, by decide⟩) i))
                           (f2Smul (f2VecSpace 4) (and (x ⟨0, by decide⟩) (y ⟨1, by decide⟩)) (M ⟨0, by decide⟩ ⟨1, by decide⟩) i))
                      (f2Smul (f2VecSpace 4) (and (x ⟨0, by decide⟩) (y ⟨2, by decide⟩)) (M ⟨0, by decide⟩ ⟨2, by decide⟩) i))
                 (f2Smul (f2VecSpace 4) (and (x ⟨0, by decide⟩) (y ⟨3, by decide⟩)) (M ⟨0, by decide⟩ ⟨3, by decide⟩) i)))
            (xor (xor (xor (xor false (f2Smul (f2VecSpace 4) (and (x ⟨1, by decide⟩) (y ⟨0, by decide⟩)) (M ⟨1, by decide⟩ ⟨0, by decide⟩) i))
                           (f2Smul (f2VecSpace 4) (and (x ⟨1, by decide⟩) (y ⟨1, by decide⟩)) (M ⟨1, by decide⟩ ⟨1, by decide⟩) i))
                      (f2Smul (f2VecSpace 4) (and (x ⟨1, by decide⟩) (y ⟨2, by decide⟩)) (M ⟨1, by decide⟩ ⟨2, by decide⟩) i))
                 (f2Smul (f2VecSpace 4) (and (x ⟨1, by decide⟩) (y ⟨3, by decide⟩)) (M ⟨1, by decide⟩ ⟨3, by decide⟩) i)))
            (xor (xor (xor (xor false (f2Smul (f2VecSpace 4) (and (x ⟨2, by decide⟩) (y ⟨0, by decide⟩)) (M ⟨2, by decide⟩ ⟨0, by decide⟩) i))
                           (f2Smul (f2VecSpace 4) (and (x ⟨2, by decide⟩) (y ⟨1, by decide⟩)) (M ⟨2, by decide⟩ ⟨1, by decide⟩) i))
                      (f2Smul (f2VecSpace 4) (and (x ⟨2, by decide⟩) (y ⟨2, by decide⟩)) (M ⟨2, by decide⟩ ⟨2, by decide⟩) i))
                 (f2Smul (f2VecSpace 4) (and (x ⟨2, by decide⟩) (y ⟨3, by decide⟩)) (M ⟨2, by decide⟩ ⟨3, by decide⟩) i)))
          (xor (xor (xor (xor false (f2Smul (f2VecSpace 4) (and (x ⟨3, by decide⟩) (y ⟨0, by decide⟩)) (M ⟨3, by decide⟩ ⟨0, by decide⟩) i))
                         (f2Smul (f2VecSpace 4) (and (x ⟨3, by decide⟩) (y ⟨1, by decide⟩)) (M ⟨3, by decide⟩ ⟨1, by decide⟩) i))
                    (f2Smul (f2VecSpace 4) (and (x ⟨3, by decide⟩) (y ⟨2, by decide⟩)) (M ⟨3, by decide⟩ ⟨2, by decide⟩) i))
               (f2Smul (f2VecSpace 4) (and (x ⟨3, by decide⟩) (y ⟨3, by decide⟩)) (M ⟨3, by decide⟩ ⟨3, by decide⟩) i)) := by
  unfold extMul
  simp only [extMul.loopX, extMul.loopX.loopY, f2VecSpace,
    dif_pos (by decide : 0 < 4), dif_pos (by decide : 1 < 4),
    dif_pos (by decide : 2 < 4), dif_pos (by decide : 3 < 4)]

private theorem fin4_elim {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) :
    ∀ x : Fin 4, P x := by
  rintro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

private theorem d8_M4_table (a b i : Fin 4) :
    rybaMul d8System d8DirectLam a b i = decide (a.val % 2 ≠ b.val % 2) := by
  revert a b i
  refine fin4_elim ?_ ?_ ?_ ?_ <;> refine fin4_elim ?_ ?_ ?_ ?_ <;> refine fin4_elim ?_ ?_ ?_ ?_ <;> rfl

private theorem extMul_d8_eq (x y : Fin 4 → Bool) (i : Fin 4) :
    extMul (rybaMul d8System d8DirectLam) x y i =
      xor (and (xor (x ⟨0, by decide⟩) (x ⟨2, by decide⟩))
               (xor (y ⟨1, by decide⟩) (y ⟨3, by decide⟩)))
          (and (xor (x ⟨1, by decide⟩) (x ⟨3, by decide⟩))
               (xor (y ⟨0, by decide⟩) (y ⟨2, by decide⟩))) := by
  rw [extMul_4 (rybaMul d8System d8DirectLam)]
  have hf : ∀ (c : Bool) (a b : Fin 4),
      f2Smul (f2VecSpace 4) c (rybaMul d8System d8DirectLam a b) i =
      and c (decide (a.val % 2 ≠ b.val % 2)) := by
    intro c a b; cases c
    · rfl
    · exact d8_M4_table a b i
  simp only [hf]
  cases x ⟨0, by decide⟩ <;> cases x ⟨1, by decide⟩ <;> cases x ⟨2, by decide⟩ <;> cases x ⟨3, by decide⟩ <;>
  cases y ⟨0, by decide⟩ <;> cases y ⟨1, by decide⟩ <;> cases y ⟨2, by decide⟩ <;> cases y ⟨3, by decide⟩ <;> rfl

private theorem part4 :
    (∃ t t' : Fin 4,
      rybaMul d8System (zeroLam (f2VecSpace 4) (Fin 4)) t t' ≠
      rybaMul d8System (zeroLam (f2VecSpace 4) (Fin 4)) t' t) ∧
    (let M4 := rybaMul d8System d8DirectLam
     (∀ x y, extMul M4 x y = extMul M4 y x) ∧
     (∀ x, extMul M4 x x = (f2VecSpace 4).zero) ∧
     (∀ t x y, d8System.act t (extMul M4 x y) = extMul M4 (d8System.act t x) (d8System.act t y)) ∧
     (∀ x y z, extMul M4 (extMul M4 x y) z = (f2VecSpace 4).zero) ∧
     (M4 ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ (f2VecSpace 4).zero)) := by
  refine ⟨⟨⟨0, by decide⟩, ⟨1, by decide⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h2 := congrFun h ⟨2, by decide⟩
    exact Bool.noConfusion h2
  · intro x y; funext i; rw [extMul_d8_eq, extMul_d8_eq]
    generalize xor (x ⟨0, by decide⟩) (x ⟨2, by decide⟩) = a
    generalize xor (x ⟨1, by decide⟩) (x ⟨3, by decide⟩) = b
    generalize xor (y ⟨0, by decide⟩) (y ⟨2, by decide⟩) = c
    generalize xor (y ⟨1, by decide⟩) (y ⟨3, by decide⟩) = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  · intro x; funext i; rw [extMul_d8_eq]
    generalize xor (x ⟨0, by decide⟩) (x ⟨2, by decide⟩) = a
    generalize xor (x ⟨1, by decide⟩) (x ⟨3, by decide⟩) = b
    cases a <;> cases b <;> rfl
  · intro t x y; funext i
    change extMul (rybaMul d8System d8DirectLam) x y (d8Refl t i) =
      extMul (rybaMul d8System d8DirectLam)
        (fun j => x (d8Refl t j)) (fun j => y (d8Refl t j)) i
    rw [extMul_d8_eq, extMul_d8_eq]
    rcases t with ⟨tv, htv⟩
    match tv, htv with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      dsimp only [d8Refl]
      have hcomm : ∀ a b : Bool, xor a b = xor b a := by intro a b; cases a <;> cases b <;> rfl
      try rw [hcomm (x ⟨3, by decide⟩) (x ⟨1, by decide⟩)]
      try rw [hcomm (y ⟨3, by decide⟩) (y ⟨1, by decide⟩)]
      try rw [hcomm (x ⟨2, by decide⟩) (x ⟨0, by decide⟩)]
      try rw [hcomm (y ⟨2, by decide⟩) (y ⟨0, by decide⟩)]
      try rfl
  · intro x y z; funext i
    rw [extMul_d8_eq, extMul_d8_eq, extMul_d8_eq, extMul_d8_eq, extMul_d8_eq]
    generalize xor (and (xor (x ⟨0, by decide⟩) (x ⟨2, by decide⟩))
                        (xor (y ⟨1, by decide⟩) (y ⟨3, by decide⟩)))
                   (and (xor (x ⟨1, by decide⟩) (x ⟨3, by decide⟩))
                        (xor (y ⟨0, by decide⟩) (y ⟨2, by decide⟩))) = c
    cases c <;> rfl
  · intro h
    have h0 := congrFun h ⟨0, by decide⟩
    exact Bool.noConfusion h0

end OMA_mo_288338

theorem OMA.solution : type_of% @OMA.S_mo_288338.main :=
  ⟨OMA_mo_288338.part1a, OMA_mo_288338.part1b, OMA_mo_288338.part2,
   OMA_mo_288338.part3, OMA_mo_288338.part4⟩
