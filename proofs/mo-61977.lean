import OMAStatements.S_mo_61977

open OMA.S_mo_61977

namespace OMA.P_mo_61977

/-! ### Basic commutative ring and R-module helpers -/

section RingHelpers

variable {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}

lemma r_add_assoc (hR : IsCommRing R z o add neg mul) (a b c : R) :
    add (add a b) c = add a (add b c) := hR.1 a b c

lemma r_add_comm (hR : IsCommRing R z o add neg mul) (a b : R) :
    add a b = add b a := hR.2.1 a b

lemma r_zero_add (hR : IsCommRing R z o add neg mul) (a : R) :
    add z a = a := hR.2.2.1 a

lemma r_add_zero (hR : IsCommRing R z o add neg mul) (a : R) :
    add a z = a := by rw [r_add_comm hR, r_zero_add hR]

lemma r_neg_add (hR : IsCommRing R z o add neg mul) (a : R) :
    add (neg a) a = z := hR.2.2.2.1 a

lemma r_add_neg (hR : IsCommRing R z o add neg mul) (a : R) :
    add a (neg a) = z := by rw [r_add_comm hR, r_neg_add hR]

lemma r_mul_assoc (hR : IsCommRing R z o add neg mul) (a b c : R) :
    mul (mul a b) c = mul a (mul b c) := hR.2.2.2.2.1 a b c

lemma r_mul_comm (hR : IsCommRing R z o add neg mul) (a b : R) :
    mul a b = mul b a := hR.2.2.2.2.2.1 a b

lemma r_one_mul (hR : IsCommRing R z o add neg mul) (a : R) :
    mul o a = a := hR.2.2.2.2.2.2.1 a

lemma r_mul_one (hR : IsCommRing R z o add neg mul) (a : R) :
    mul a o = a := by rw [r_mul_comm hR, r_one_mul hR]

lemma r_left_distrib (hR : IsCommRing R z o add neg mul) (a b c : R) :
    mul a (add b c) = add (mul a b) (mul a c) := hR.2.2.2.2.2.2.2 a b c

lemma r_right_distrib (hR : IsCommRing R z o add neg mul) (a b c : R) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  rw [r_mul_comm hR, r_left_distrib hR, r_mul_comm hR c a, r_mul_comm hR c b]

lemma r_add_left_cancel (hR : IsCommRing R z o add neg mul) {a b c : R}
    (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← r_add_assoc hR, ← r_add_assoc hR, r_neg_add hR, r_zero_add hR, r_zero_add hR] at h1
  exact h1

lemma r_neg_eq_of_add_eq_zero (hR : IsCommRing R z o add neg mul) {a b : R}
    (h : add a b = z) : b = neg a :=
  r_add_left_cancel hR (h.trans (r_add_neg hR a).symm)

lemma r_neg_neg (hR : IsCommRing R z o add neg mul) (a : R) : neg (neg a) = a :=
  (r_neg_eq_of_add_eq_zero hR (r_neg_add hR a)).symm

lemma r_neg_zero (hR : IsCommRing R z o add neg mul) : neg z = z :=
  (r_neg_eq_of_add_eq_zero hR (r_zero_add hR z)).symm

lemma r_neg_add_distrib (hR : IsCommRing R z o add neg mul) (a b : R) :
    neg (add a b) = add (neg a) (neg b) := by
  symm
  apply r_neg_eq_of_add_eq_zero hR
  rw [r_add_assoc hR, ← r_add_assoc hR b, r_add_comm hR b (neg a), r_add_assoc hR,
    r_add_neg hR, r_add_zero hR, r_add_neg hR]

lemma r_mul_zero (hR : IsCommRing R z o add neg mul) (a : R) : mul a z = z := by
  have h : add (mul a z) (mul a z) = add (mul a z) z := by
    rw [← r_left_distrib hR, r_zero_add hR, r_add_zero hR]
  exact r_add_left_cancel hR h

lemma r_zero_mul (hR : IsCommRing R z o add neg mul) (a : R) : mul z a = z := by
  rw [r_mul_comm hR, r_mul_zero hR]

lemma r_mul_neg (hR : IsCommRing R z o add neg mul) (a b : R) :
    mul a (neg b) = neg (mul a b) := by
  apply r_neg_eq_of_add_eq_zero hR
  rw [← r_left_distrib hR, r_add_neg hR, r_mul_zero hR]

lemma r_neg_mul (hR : IsCommRing R z o add neg mul) (a b : R) :
    mul (neg a) b = neg (mul a b) := by
  rw [r_mul_comm hR, r_mul_neg hR, r_mul_comm hR]

lemma r_sub_eq_zero_iff (hR : IsCommRing R z o add neg mul) (a b : R) :
    add a (neg b) = z ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun t => add t b) h
    rw [r_add_assoc hR, r_neg_add hR, r_add_zero hR, r_zero_add hR] at h1
    exact h1
  · intro h; subst h; exact r_add_neg hR a

lemma rpow_ne_zero (hD : IsIntegralDomain R z o add neg mul) {a : R} (ha : a ≠ z) :
    ∀ n : Nat, rpow o mul a n ≠ z
  | 0 => hD.2.1
  | n + 1 => fun h => by
    rcases hD.2.2 _ _ h with h1 | h2
    · exact rpow_ne_zero hD ha n h1
    · exact ha h2

end RingHelpers

section ModHelpers

variable {R M : Type} {z o : R} {addR : R → R → R} {negR : R → R} {mulR : R → R → R}
  {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}

lemma m_add_assoc (hM : IsRModule R o addR mulR M zM addM negM smulM) (u v w : M) :
    addM (addM u v) w = addM u (addM v w) := hM.1 u v w

lemma m_add_comm (hM : IsRModule R o addR mulR M zM addM negM smulM) (u v : M) :
    addM u v = addM v u := hM.2.1 u v

lemma m_zero_add (hM : IsRModule R o addR mulR M zM addM negM smulM) (u : M) :
    addM zM u = u := hM.2.2.1 u

lemma m_add_zero (hM : IsRModule R o addR mulR M zM addM negM smulM) (u : M) :
    addM u zM = u := by rw [m_add_comm hM, m_zero_add hM]

lemma m_neg_add (hM : IsRModule R o addR mulR M zM addM negM smulM) (u : M) :
    addM (negM u) u = zM := hM.2.2.2.1 u

lemma m_add_neg (hM : IsRModule R o addR mulR M zM addM negM smulM) (u : M) :
    addM u (negM u) = zM := by rw [m_add_comm hM, m_neg_add hM]

lemma m_smul_add (hM : IsRModule R o addR mulR M zM addM negM smulM) (a : R) (u v : M) :
    smulM a (addM u v) = addM (smulM a u) (smulM a v) := hM.2.2.2.2.1 a u v

lemma m_add_smul (hM : IsRModule R o addR mulR M zM addM negM smulM) (a b : R) (u : M) :
    smulM (addR a b) u = addM (smulM a u) (smulM b u) := hM.2.2.2.2.2.1 a b u

lemma m_mul_smul (hM : IsRModule R o addR mulR M zM addM negM smulM) (a b : R) (u : M) :
    smulM (mulR a b) u = smulM a (smulM b u) := hM.2.2.2.2.2.2.1 a b u

lemma m_one_smul (hM : IsRModule R o addR mulR M zM addM negM smulM) (u : M) :
    smulM o u = u := hM.2.2.2.2.2.2.2 u

lemma m_add_left_cancel (hM : IsRModule R o addR mulR M zM addM negM smulM) {u v w : M}
    (h : addM u v = addM u w) : v = w := by
  have h1 := congrArg (addM (negM u)) h
  rw [← m_add_assoc hM, ← m_add_assoc hM, m_neg_add hM, m_zero_add hM, m_zero_add hM] at h1
  exact h1

lemma m_neg_eq_of_add_eq_zero (hM : IsRModule R o addR mulR M zM addM negM smulM) {u v : M}
    (h : addM u v = zM) : v = negM u :=
  m_add_left_cancel hM (h.trans (m_add_neg hM u).symm)

lemma m_neg_add_distrib (hM : IsRModule R o addR mulR M zM addM negM smulM) (u v : M) :
    negM (addM u v) = addM (negM u) (negM v) := by
  symm
  apply m_neg_eq_of_add_eq_zero hM
  rw [m_add_assoc hM, ← m_add_assoc hM v, m_add_comm hM v (negM u), m_add_assoc hM,
    m_add_neg hM, m_add_zero hM, m_add_neg hM]

lemma m_smul_zero (hM : IsRModule R o addR mulR M zM addM negM smulM) (a : R) :
    smulM a zM = zM := by
  have h : addM (smulM a zM) (smulM a zM) = addM (smulM a zM) zM := by
    rw [← m_smul_add hM, m_zero_add hM, m_add_zero hM]
  exact m_add_left_cancel hM h

lemma m_zero_smul (hR : IsCommRing R z o addR negR mulR)
    (hM : IsRModule R o addR mulR M zM addM negM smulM) (u : M) :
    smulM z u = zM := by
  have h : addM (smulM z u) (smulM z u) = addM (smulM z u) zM := by
    rw [← m_add_smul hM, r_zero_add hR, m_add_zero hM]
  exact m_add_left_cancel hM h

lemma m_neg_smul (hR : IsCommRing R z o addR negR mulR)
    (hM : IsRModule R o addR mulR M zM addM negM smulM) (a : R) (u : M) :
    smulM (negR a) u = negM (smulM a u) := by
  apply m_neg_eq_of_add_eq_zero hM
  rw [← m_add_smul hM, r_add_neg hR, m_zero_smul hR hM]

lemma m_map_zero_of_add {f : M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM)
    (hadd : ∀ u v, f (addM u v) = addM (f u) (f v)) : f zM = zM := by
  have h : addM (f zM) (f zM) = addM (f zM) zM := by
    rw [← hadd, m_zero_add hM, m_add_zero hM]
  exact m_add_left_cancel hM h

lemma m_map_neg_of_add {f : M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM)
    (hadd : ∀ u v, f (addM u v) = addM (f u) (f v)) (u : M) : f (negM u) = negM (f u) := by
  apply m_neg_eq_of_add_eq_zero hM
  rw [← hadd, m_add_neg hM, m_map_zero_of_add hM hadd]

end ModHelpers

/-! ### Part 1: General Lie-Algebraic Quantum Drinfeld-Sokolov / Whittaker Reduction -/

lemma part1
    (R g M : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
    (addg : g → g → g) (smulg : R → g → g) (br : g → g → g)
    (zM : M) (addM : M → M → M) (negM : M → M) (smulM : R → M → M)
    (act : g → M → M) (m : g → Prop) (chi : g → R)
    (hR : IsCommRing R z o addR negR mulR)
    (hL : IsLieModule o addR mulR addg smulg br zM addM negM smulM act) :
    IsWhittakerVec smulM act m chi zM ∧
    (∀ u v, IsWhittakerVec smulM act m chi u → IsWhittakerVec smulM act m chi v →
            IsWhittakerVec smulM act m chi (addM u v)) ∧
    (∀ a u, IsWhittakerVec smulM act m chi u →
            IsWhittakerVec smulM act m chi (smulM a u)) ∧
    (∀ (N : Type) (addN : N → N → N) (smulN : R → N → N) (actN : g → N → N) (phi : M → N),
       IsLieModuleHom addM smulM act addN smulN actN phi →
       ∀ v, IsWhittakerVec smulM act m chi v → IsWhittakerVec smulN actN m chi (phi v)) ∧
    (∀ (C : M → M), IsLieModuleHom addM smulM act addM smulM act C →
       ∀ v, IsWhittakerVec smulM act m chi v → IsWhittakerVec smulM act m chi (C v)) ∧
    (∀ (v : M), IsWhittakerVec smulM act m chi v →
       ∀ (x : g), m x → ∀ (n : Nat), iterOp (act x) n v = smulM (rpow o mulR (chi x) n) v) ∧
    (IsIntegralDomain R z o addR negR mulR →
     (∀ (c : R) (w : M), smulM c w = zM → c = z ∨ w = zM) →
     (∀ (v : M) (x : g) (n : Nat),
        m x → chi x ≠ z → IsWhittakerVec smulM act m chi v →
        iterOp (act x) n v = zM → v = zM) ∧
     (∀ (eta : g → R) (x : g) (v : M),
        m x → chi x ≠ eta x →
        IsWhittakerVec smulM act m chi v →
        IsWhittakerVec smulM act m eta v → v = zM)) := by
  have hM := hL.1
  have hact_add := hL.2.2.2.1
  have hact_smul := hL.2.2.2.2.1
  have h_iter : ∀ (v : M), IsWhittakerVec smulM act m chi v →
      ∀ (x : g), m x → ∀ (n : Nat), iterOp (act x) n v = smulM (rpow o mulR (chi x) n) v := by
    intro v hv x hx n
    induction n with
    | zero => exact (m_one_smul hM v).symm
    | succ k ih =>
      simp only [iterOp, rpow]
      rw [ih, hact_smul, hv x hx, ← m_mul_smul hM, r_mul_comm hR]
  refine ⟨?_, ?_, ?_, ?_, ?_, h_iter, ?_⟩
  · intro x _
    rw [m_map_zero_of_add hM (hact_add x), m_smul_zero hM]
  · intro u v hu hv x hx
    rw [hact_add, hu x hx, hv x hx, ← m_smul_add hM]
  · intro a u hu x hx
    rw [hact_smul, hu x hx, ← m_mul_smul hM, r_mul_comm hR, m_mul_smul hM]
  · intro N addN smulN actN phi hphi v hv x hx
    rw [← hphi.2 x v, hv x hx, hphi.1.2]
  · intro C hC v hv x hx
    rw [← hC.2 x v, hv x hx, hC.1.2]
  · intro hD htf
    refine ⟨?_, ?_⟩
    · intro v x n hx hchi hv hnil
      rw [h_iter v hv x hx n] at hnil
      rcases htf _ _ hnil with h0 | hv0
      · exact False.elim (rpow_ne_zero hD hchi n h0)
      · exact hv0
    · intro eta x v hx hne hv1 hv2
      have heq : smulM (chi x) v = smulM (eta x) v := (hv1 x hx).symm.trans (hv2 x hx)
      have h0 : smulM (addR (chi x) (negR (eta x))) v = zM := by
        rw [m_add_smul hM, m_neg_smul hR hM, heq, m_add_neg hM]
      rcases htf _ _ h0 with hsub | hv0
      · exact False.elim (hne ((r_sub_eq_zero_iff hR (chi x) (eta x)).mp hsub))
      · exact hv0

/-! ### Part 2: `sl_2(R)` Lie Algebra & Casimir Centrality -/

lemma sl2_isRModule {R : Type} {z o : R} {addR : R → R → R} {negR : R → R} {mulR : R → R → R}
    (hR : IsCommRing R z o addR negR mulR) :
    IsRModule R o addR mulR (Sl2 R) (sl2Zero z) (sl2Add addR) (sl2Neg negR) (sl2Smul mulR) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ⟨a3, b3, c3⟩
    simp only [sl2Add, r_add_assoc hR]; rfl
  · intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
    simp only [sl2Add, r_add_comm hR]; rfl
  · intro ⟨a, b, c⟩
    simp only [sl2Add, sl2Zero, r_zero_add hR]; rfl
  · intro ⟨a, b, c⟩
    simp only [sl2Add, sl2Neg, sl2Zero, r_neg_add hR]; rfl
  · intro r ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
    simp only [sl2Smul, sl2Add, r_left_distrib hR]; rfl
  · intro r s ⟨a, b, c⟩
    simp only [sl2Smul, sl2Add, r_right_distrib hR]; rfl
  · intro r s ⟨a, b, c⟩
    simp only [sl2Smul, r_mul_assoc hR]; rfl
  · intro ⟨a, b, c⟩
    simp only [sl2Smul, r_one_mul hR]; rfl

lemma r_add4 {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}
    (hR : IsCommRing R z o add neg mul) (a b c d : R) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [r_add_assoc hR, ← r_add_assoc hR b, r_add_comm hR b c, r_add_assoc hR, ← r_add_assoc hR]

lemma sl2_isLieAlgebra {R : Type} {z o : R} {addR : R → R → R} {negR : R → R} {mulR : R → R → R}
    (hR : IsCommRing R z o addR negR mulR) :
    IsLieAlgebra R o addR mulR (Sl2 R)
      (sl2Zero z) (sl2Add addR) (sl2Neg negR) (sl2Smul mulR) (sl2Bracket addR negR mulR) := by
  refine ⟨sl2_isRModule hR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ⟨a3, b3, c3⟩
    simp only [sl2Bracket, sl2Add]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only; rw [r_right_distrib hR, r_right_distrib hR, r_neg_add_distrib hR, r_add4 hR (mulR b1 a3), r_add4 hR]
    · dsimp only; rw [r_right_distrib hR, r_right_distrib hR, r_neg_add_distrib hR, r_add4 hR]
    · dsimp only; rw [r_right_distrib hR, r_right_distrib hR, r_neg_add_distrib hR, r_add4 hR (mulR c1 b3), r_add4 hR]
  · intro r ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
    simp only [sl2Bracket, sl2Smul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only; rw [r_mul_assoc hR, r_mul_assoc hR, ← r_mul_neg hR, ← r_left_distrib hR, ← r_left_distrib hR]
    · dsimp only; rw [r_mul_assoc hR, r_mul_assoc hR, ← r_mul_neg hR, ← r_left_distrib hR]
    · dsimp only; rw [r_mul_assoc hR, r_mul_assoc hR, ← r_mul_neg hR, ← r_left_distrib hR, ← r_left_distrib hR]
  · intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ⟨a3, b3, c3⟩
    simp only [sl2Bracket, sl2Add]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only; rw [r_left_distrib hR, r_left_distrib hR, r_neg_add_distrib hR, r_add4 hR (mulR b1 a2), r_add4 hR]
    · dsimp only; rw [r_left_distrib hR, r_left_distrib hR, r_neg_add_distrib hR, r_add4 hR]
    · dsimp only; rw [r_left_distrib hR, r_left_distrib hR, r_neg_add_distrib hR, r_add4 hR (mulR c1 b2), r_add4 hR]
  · intro r ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
    have hswap : ∀ u v : R, mulR u (mulR r v) = mulR r (mulR u v) := fun u v => by
      rw [← r_mul_assoc hR, r_mul_comm hR u r, r_mul_assoc hR]
    simp only [sl2Bracket, sl2Smul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only; rw [hswap, hswap, ← r_mul_neg hR, ← r_left_distrib hR, ← r_left_distrib hR]
    · dsimp only; rw [hswap, hswap, ← r_mul_neg hR, ← r_left_distrib hR]
    · dsimp only; rw [hswap, hswap, ← r_mul_neg hR, ← r_left_distrib hR, ← r_left_distrib hR]
  · intro ⟨a, b, c⟩
    simp only [sl2Bracket, sl2Zero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [r_mul_comm hR a b, r_add_neg hR, r_zero_add hR]
    · rw [r_mul_comm hR c a, r_add_neg hR]
    · rw [r_mul_comm hR b c, r_add_neg hR, r_zero_add hR]
  · -- Jacobi identity for sl_2(R)
    intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ⟨a3, b3, c3⟩
    -- Prove componentwise using a small cancel-pair helper
    have h_pair : ∀ x y : R, addR x (addR (negR x) y) = y := fun x y => by
      rw [← r_add_assoc hR, r_add_neg hR, r_zero_add hR]
    have h_two_mul : ∀ x y : R, mulR x (addR y y) = addR (mulR x y) (mulR x y) :=
      fun x y => r_left_distrib hR x y y
    have h_mul_two : ∀ x y : R, mulR (addR x x) y = addR (mulR x y) (mulR x y) :=
      fun x y => r_right_distrib hR x x y
    have h_jac_e : ∀ (a1 b1 c1 a2 b2 c2 a3 b3 c3 : R),
        addR (addR (mulR b1 (addR (addR (mulR b2 a3) (negR (mulR a2 b3))) (addR (mulR b2 a3) (negR (mulR a2 b3)))))
                   (negR (mulR a1 (addR (mulR a2 c3) (negR (mulR c2 a3))))))
          (addR (addR (mulR b2 (addR (addR (mulR b3 a1) (negR (mulR a3 b1))) (addR (mulR b3 a1) (negR (mulR a3 b1)))))
                      (negR (mulR a2 (addR (mulR a3 c1) (negR (mulR c3 a1))))))
                (addR (mulR b3 (addR (addR (mulR b1 a2) (negR (mulR a1 b2))) (addR (mulR b1 a2) (negR (mulR a1 b2)))))
                      (negR (mulR a3 (addR (mulR a1 c2) (negR (mulR c1 a2))))))) = z := by
      intro a1 b1 c1 a2 b2 c2 a3 b3 c3
      -- Separate the b*b*a terms (which cancel in pairs) and a*a*c terms (which cancel in pairs)!
      have hB : ∀ x y w : R, addR (addR (mulR b1 (mulR b2 a3)) (negR (mulR b1 (mulR a2 b3))))
          (addR (addR (mulR b2 (mulR b3 a1)) (negR (mulR b2 (mulR a3 b1))))
                (addR (mulR b3 (mulR b1 a2)) (negR (mulR b3 (mulR a1 b2))))) = z := by
        intro _ _ _
        have e1 : mulR b1 (mulR a2 b3) = mulR b3 (mulR b1 a2) := by
          rw [← r_mul_assoc hR, r_mul_comm hR (mulR b1 a2) b3]
        have e2 : mulR b2 (mulR a3 b1) = mulR b1 (mulR b2 a3) := by
          rw [← r_mul_assoc hR, r_mul_comm hR (mulR b2 a3) b1]
        have e3 : mulR b3 (mulR a1 b2) = mulR b2 (mulR b3 a1) := by
          rw [← r_mul_assoc hR, r_mul_comm hR (mulR b3 a1) b2]
        rw [e1, e2, e3]
        -- Now we have (x - y) + ((w - x) + (y - w)) = 0
        have hcyc : ∀ u v w : R, addR (addR u (negR v)) (addR (addR w (negR u)) (addR v (negR w))) = z := by
          intro u v w
          rw [r_add_comm hR v (negR w), r_add4 hR w (negR u) (negR w) v, r_add_neg hR, r_zero_add hR,
              r_add_comm hR (negR u) v, r_add4 hR u (negR v) v (negR u), r_add_comm hR u v,
              r_add_comm hR (negR v) (negR u), ← r_neg_add_distrib hR, r_add_comm hR v u, r_add_neg hR]
        exact hcyc _ _ _
      have hC : addR (negR (addR (mulR a1 (mulR a2 c3)) (negR (mulR a1 (mulR c2 a3)))))
          (addR (negR (addR (mulR a2 (mulR a3 c1)) (negR (mulR a2 (mulR c3 a1)))))
                (negR (addR (mulR a3 (mulR a1 c2)) (negR (mulR a3 (mulR c1 a2)))))) = z := by
        have e1 : mulR a1 (mulR c2 a3) = mulR a3 (mulR a1 c2) := by
          rw [← r_mul_assoc hR, r_mul_comm hR (mulR a1 c2) a3]
        have e2 : mulR a2 (mulR c3 a1) = mulR a1 (mulR a2 c3) := by
          rw [← r_mul_assoc hR, r_mul_comm hR (mulR a2 c3) a1]
        have e3 : mulR a3 (mulR c1 a2) = mulR a2 (mulR a3 c1) := by
          rw [← r_mul_assoc hR, r_mul_comm hR (mulR a3 c1) a2]
        rw [e1, e2, e3]
        have hcyc : ∀ u v w : R, addR (negR (addR u (negR v))) (addR (negR (addR w (negR u))) (negR (addR v (negR w)))) = z := by
          intro u v w
          rw [r_neg_add_distrib hR, r_neg_add_distrib hR, r_neg_add_distrib hR,
            r_neg_neg hR, r_neg_neg hR, r_neg_neg hR,
            r_add_comm hR (negR v) w, r_add4 hR (negR w) u w (negR v), r_neg_add hR, r_zero_add hR,
            r_add_comm hR u (negR v), r_add4 hR (negR u) v (negR v) u, r_add_comm hR (negR u) (negR v),
            r_add_comm hR v u, ← r_neg_add_distrib hR, r_add_comm hR v u, r_neg_add hR]
        exact hcyc _ _ _
      -- Expand using left_distrib and group into (hB + hB) + hC = 0!
      have hexp : ∀ x y : R, mulR x (addR (addR y y) (addR y y)) = mulR x (addR (addR y y) (addR y y)) := fun _ _ => rfl
      rw [r_left_distrib hR b1, r_left_distrib hR b1, r_mul_neg hR b1,
          r_left_distrib hR b2, r_left_distrib hR b2, r_mul_neg hR b2,
          r_left_distrib hR b3, r_left_distrib hR b3, r_mul_neg hR b3,
          r_left_distrib hR a1, r_mul_neg hR a1,
          r_left_distrib hR a2, r_mul_neg hR a2,
          r_left_distrib hR a3, r_mul_neg hR a3]
      have hgrp : ∀ p1 q1 p2 q2 p3 q3 : R,
          addR (addR (addR p1 p1) q1) (addR (addR (addR p2 p2) q2) (addR (addR p3 p3) q3)) =
          addR (addR (addR p1 (addR p2 p3)) (addR p1 (addR p2 p3))) (addR q1 (addR q2 q3)) := by
        intro p1 q1 p2 q2 p3 q3
        rw [r_add4 hR (addR p2 p2) q2 (addR p3 p3) q3,
            r_add4 hR (addR p1 p1) q1 (addR (addR p2 p2) (addR p3 p3)) (addR q2 q3),
            r_add4 hR p2 p2 p3 p3, r_add4 hR p1 p1 (addR p2 p3) (addR p2 p3)]
      rw [hgrp, hB z z z, r_zero_add hR, hC, r_zero_add hR]
    simp only [sl2Bracket, sl2Add, sl2Zero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have h := h_jac_e a1 b1 c1 a2 b2 c2 a3 b3 c3
      have hsum : ∀ u v w : R, addR (addR u u) (addR (addR v v) (addR w w)) =
          addR (addR u (addR v w)) (addR u (addR v w)) := by
        intro u v w
        rw [r_add4 hR v v w w, r_add4 hR u u (addR v w) (addR v w)]
      rw [hsum, h, r_zero_add hR]
    · -- h-component of Jacobi: [x, [y, z]]_h + cyclic = 0
      -- Each term is a1 * 2*(c2*b3 - b2*c3) - c1 * 2*(b2*a3 - a2*b3)
      -- Every product a_i b_j c_k appears once with +2 and once with -2!
      have h_jac_h : ∀ (a1 b1 c1 a2 b2 c2 a3 b3 c3 : R),
          addR (addR (mulR a1 (addR (mulR c2 b3) (negR (mulR b2 c3))))
                     (negR (mulR c1 (addR (mulR b2 a3) (negR (mulR a2 b3))))))
            (addR (addR (mulR a2 (addR (mulR c3 b1) (negR (mulR b3 c1))))
                        (negR (mulR c2 (addR (mulR b3 a1) (negR (mulR a3 b1))))))
                  (addR (mulR a3 (addR (mulR c1 b2) (negR (mulR b1 c2))))
                        (negR (mulR c3 (addR (mulR b1 a2) (negR (mulR a1 b2))))))) = z := by
        intro a1 b1 c1 a2 b2 c2 a3 b3 c3
        rw [r_left_distrib hR a1, r_mul_neg hR a1, r_left_distrib hR c1, r_mul_neg hR c1,
            r_left_distrib hR a2, r_mul_neg hR a2, r_left_distrib hR c2, r_mul_neg hR c2,
            r_left_distrib hR a3, r_mul_neg hR a3, r_left_distrib hR c3, r_mul_neg hR c3,
            r_neg_add_distrib hR, r_neg_add_distrib hR, r_neg_add_distrib hR,
            r_neg_neg hR, r_neg_neg hR, r_neg_neg hR]
        -- 6 pairs of cancelling terms:
        have e1 : mulR c1 (mulR b2 a3) = mulR a3 (mulR c1 b2) := by
          rw [← r_mul_assoc hR, r_mul_comm hR (mulR c1 b2) a3]
        have e2 : mulR c1 (mulR a2 b3) = mulR a2 (mulR b3 c1) := by
          rw [← r_mul_assoc hR, r_mul_comm hR c1 a2, r_mul_assoc hR, r_mul_comm hR c1 b3]
        have e3 : mulR c2 (mulR b3 a1) = mulR a1 (mulR c2 b3) := by
          rw [← r_mul_assoc hR, r_mul_comm hR (mulR c2 b3) a1]
        have e4 : mulR c2 (mulR a3 b1) = mulR a3 (mulR b1 c2) := by
          rw [← r_mul_assoc hR, r_mul_comm hR c2 a3, r_mul_assoc hR, r_mul_comm hR c2 b1]
        have e5 : mulR c3 (mulR b1 a2) = mulR a2 (mulR c3 b1) := by
          rw [← r_mul_assoc hR, r_mul_comm hR (mulR c3 b1) a2]
        have e6 : mulR c3 (mulR a1 b2) = mulR a1 (mulR b2 c3) := by
          rw [← r_mul_assoc hR, r_mul_comm hR c3 a1, r_mul_assoc hR, r_mul_comm hR c3 b2]
        rw [e1, e2, e3, e4, e5, e6]
        have h6 : ∀ u1 u2 u3 u4 u5 u6 : R,
            addR (addR (addR u1 (negR u2)) (addR (negR u3) u4))
              (addR (addR (addR u5 (negR u4)) (addR (negR u1) u6))
                    (addR (addR u3 (negR u6)) (addR (negR u5) u2))) = z := by
          intro u1 u2 u3 u4 u5 u6
          have hpair : ∀ a b : R, addR (addR a (negR b)) (addR b (negR a)) = z := fun a b => by
            rw [r_add4 hR, r_add_comm hR (negR b) (negR a), ← r_neg_add_distrib hR, r_add_neg hR]
          have hstep1 : addR (addR (addR u5 (negR u4)) (addR (negR u1) u6))
              (addR (addR u3 (negR u6)) (addR (negR u5) u2)) =
              addR (addR u2 (negR u1)) (addR u3 (negR u4)) := by
            rw [r_add4 hR (addR u5 (negR u4)) (addR (negR u1) u6) (addR u3 (negR u6)) (addR (negR u5) u2),
                r_add4 hR u5 (negR u4) u3 (negR u6),
                r_add4 hR (negR u1) u6 (negR u5) u2,
                r_add4 hR (addR u5 u3) (addR (negR u4) (negR u6)) (addR (negR u1) (negR u5)) (addR u6 u2),
                r_add4 hR u5 u3 (negR u1) (negR u5)]
            have hl : addR (addR u5 (negR u1)) (addR u3 (negR u5)) = addR (negR u1) u3 := by
              rw [r_add_comm hR u3 (negR u5), r_add4 hR u5 (negR u1) (negR u5) u3,
                  r_add_neg hR, r_zero_add hR]
            have hr : addR (addR (negR u4) (negR u6)) (addR u6 u2) = addR (negR u4) u2 := by
              rw [r_add_comm hR (negR u4) (negR u6), r_add4 hR (negR u6) (negR u4) u6 u2,
                  r_neg_add hR, r_zero_add hR]
            rw [hl, hr, r_add_comm hR (negR u4) u2, r_add4 hR (negR u1) u3 u2 (negR u4),
                r_add_comm hR (negR u1) u2]
          rw [hstep1, r_add4 hR, r_add_comm hR (negR u3) u4, hpair u1 u2, hpair u4 u3, r_zero_add hR]
        exact h6 _ _ _ _ _ _
      have h2 := h_jac_h a1 b1 c1 a2 b2 c2 a3 b3 c3
      dsimp only
      rw [h_two_mul a1, h_two_mul c1, h_two_mul a2, h_two_mul c2, h_two_mul a3, h_two_mul c3,
          r_neg_add_distrib hR, r_neg_add_distrib hR, r_neg_add_distrib hR,
          r_add4 hR (mulR a1 _) (mulR a1 _), r_add4 hR (mulR a2 _) (mulR a2 _), r_add4 hR (mulR a3 _) (mulR a3 _)]
      have hsum : ∀ u v w : R, addR (addR u u) (addR (addR v v) (addR w w)) =
          addR (addR u (addR v w)) (addR u (addR v w)) := by
        intro u v w; rw [r_add4 hR v v w w, r_add4 hR u u (addR v w) (addR v w)]
      rw [hsum, h2, r_zero_add hR]
    · -- f-component of Jacobi: identical to e-component with (a, b, c) -> (c, -b, a)!
      have h := h_jac_e c1 (negR b1) a1 c2 (negR b2) a2 c3 (negR b3) a3
      have hsum : ∀ u v w : R, addR (addR u u) (addR (addR v v) (addR w w)) =
          addR (addR u (addR v w)) (addR u (addR v w)) := fun u v w => by
        rw [r_add4 hR v v w w, r_add4 hR u u (addR v w) (addR v w)]
      dsimp only
      rw [hsum]
      have hterm : ∀ (y1 z1 x2 y2 z2 x3 y3 z3 : R),
          addR (mulR z1 (addR (mulR x2 z3) (negR (mulR z2 x3))))
               (negR (mulR y1 (addR (addR (mulR z2 y3) (negR (mulR y2 z3))) (addR (mulR z2 y3) (negR (mulR y2 z3)))))) =
          addR (mulR (negR y1) (addR (addR (mulR (negR y2) z3) (negR (mulR z2 (negR y3)))) (addR (mulR (negR y2) z3) (negR (mulR z2 (negR y3))))))
               (negR (mulR z1 (addR (mulR z2 x3) (negR (mulR x2 z3))))) := by
        intro y1 z1 x2 y2 z2 x3 y3 z3
        rw [r_add_comm hR (mulR z1 _)]
        congr 1
        · rw [r_neg_mul hR y1, r_neg_mul hR y2, r_mul_neg hR z2, r_neg_neg hR,
              r_add_comm hR (negR (mulR y2 z3))]
        · rw [← r_mul_neg hR z1, r_neg_add_distrib hR, r_neg_neg hR, r_add_comm hR]
      rw [hterm, hterm, hterm, h, r_zero_add hR]

lemma sl2_triple {R : Type} {z o : R} {addR : R → R → R} {negR : R → R} {mulR : R → R → R}
    (hR : IsCommRing R z o addR negR mulR) :
    sl2Bracket addR negR mulR (sl2H z o) (sl2E z o) = sl2Add addR (sl2E z o) (sl2E z o) ∧
    sl2Bracket addR negR mulR (sl2H z o) (sl2F z o) = sl2Neg negR (sl2Add addR (sl2F z o) (sl2F z o)) ∧
    sl2Bracket addR negR mulR (sl2E z o) (sl2F z o) = sl2H z o := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [sl2Bracket, sl2H, sl2E, sl2Add,
      r_one_mul hR, r_zero_mul hR, r_neg_zero hR, r_add_zero hR]; rfl
  · simp only [sl2Bracket, sl2H, sl2F, sl2Add, sl2Neg,
      r_one_mul hR, r_zero_mul hR, r_neg_zero hR, r_add_zero hR, r_zero_add hR, r_neg_add_distrib hR]; rfl
  · simp only [sl2Bracket, sl2E, sl2F, sl2H,
      r_one_mul hR, r_zero_mul hR, r_neg_zero hR, r_add_zero hR]; rfl

lemma m_add4 {R M : Type} {o : R} {addR mulR : R → R → R}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) (a b c d : M) :
    addM (addM a b) (addM c d) = addM (addM a c) (addM b d) := by
  rw [m_add_assoc hM, ← m_add_assoc hM b, m_add_comm hM b c, m_add_assoc hM, ← m_add_assoc hM]

lemma m_sub_eq_iff {R M : Type} {o : R} {addR mulR : R → R → R}
    {zM : M} {addM : M → M → M} {negM : M → M} {smulM : R → M → M}
    (hM : IsRModule R o addR mulR M zM addM negM smulM) (a b c : M) :
    addM a (negM b) = c ↔ a = addM b c := by
  constructor
  · intro h
    have h1 := congrArg (addM b) h
    rw [m_add_comm hM b (addM a (negM b)), m_add_assoc hM, m_neg_add hM, m_add_zero hM] at h1
    exact h1
  · intro h; subst h
    rw [m_add_comm hM b c, m_add_assoc hM, m_add_neg hM, m_add_zero hM]

lemma part2
    (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
    (hR : IsCommRing R z o addR negR mulR) :
    IsLieAlgebra R o addR mulR (Sl2 R)
      (sl2Zero z) (sl2Add addR) (sl2Neg negR) (sl2Smul mulR) (sl2Bracket addR negR mulR) ∧
    sl2Bracket addR negR mulR (sl2H z o) (sl2E z o) = sl2Add addR (sl2E z o) (sl2E z o) ∧
    sl2Bracket addR negR mulR (sl2H z o) (sl2F z o) = sl2Neg negR (sl2Add addR (sl2F z o) (sl2F z o)) ∧
    sl2Bracket addR negR mulR (sl2E z o) (sl2F z o) = sl2H z o ∧
    (∀ (M : Type) (zM : M) (addM : M → M → M) (negM : M → M) (smulM : R → M → M)
       (act : Sl2 R → M → M),
       IsLieModule o addR mulR (sl2Add addR) (sl2Smul mulR) (sl2Bracket addR negR mulR)
         zM addM negM smulM act →
       (∀ v, sl2Casimir z o addM act v = sl2CasimirAlt z o addM negM act v) ∧
       IsLieModuleHom addM smulM act addM smulM act (sl2Casimir z o addM act) ∧
       (∀ (m : Sl2 R → Prop) (chi : Sl2 R → R) (v : M),
         IsWhittakerVec smulM act m chi v →
         IsWhittakerVec smulM act m chi (sl2Casimir z o addM act v))) := by
  have htr := sl2_triple hR
  refine ⟨sl2_isLieAlgebra hR, htr.1, htr.2.1, htr.2.2, ?_⟩
  intro M zM addM negM smulM act hL
  have hM := hL.1
  have hact_addL := hL.2.1
  have hact_smulL := hL.2.2.1
  have hact_addR := hL.2.2.2.1
  have hact_smulR := hL.2.2.2.2.1
  have hact_br := hL.2.2.2.2.2
  let E := sl2E z o
  let H := sl2H z o
  let F := sl2F z o
  have h_he : ∀ v, act H (act E v) = addM (act E (act H v)) (addM (act E v) (act E v)) := by
    intro v
    have h1 := hact_br H E v
    rw [htr.1, hact_addL] at h1
    exact (m_sub_eq_iff hM _ _ _).mp h1.symm
  have h_hf : ∀ v, act H (act F v) = addM (act F (act H v)) (negM (addM (act F v) (act F v))) := by
    intro v
    have h1 := hact_br H F v
    have hneg_act : act (sl2Neg negR (sl2Add addR F F)) v = negM (addM (act F v) (act F v)) := by
      have hneg_eq : sl2Neg negR (sl2Add addR F F) = sl2Smul mulR (negR o) (sl2Add addR F F) := by
        simp only [sl2Neg, sl2Smul, sl2Add, r_neg_mul hR, r_one_mul hR]; rfl
      rw [hneg_eq, hact_smulL, m_neg_smul hR hM, m_one_smul hM, hact_addL]
    rw [htr.2.1, hneg_act] at h1
    exact (m_sub_eq_iff hM _ _ _).mp h1.symm
  have h_ef : ∀ v, act E (act F v) = addM (act F (act E v)) (act H v) := by
    intro v
    have h1 := hact_br E F v
    rw [htr.2.2] at h1
    exact (m_sub_eq_iff hM _ _ _).mp h1.symm
  have h_alt : ∀ v, sl2Casimir z o addM act v = sl2CasimirAlt z o addM negM act v := by
    intro v
    simp only [sl2Casimir, sl2CasimirAlt]
    rw [h_ef v]
    have h4 : ∀ a b : M,
        addM (addM (addM a b) (addM a b)) (addM (addM a b) (addM a b)) =
        addM (addM (addM a a) (addM a a)) (addM (addM b b) (addM b b)) := by
      intro a b
      rw [m_add4 hM a b a b, m_add4 hM (addM a a) (addM b b) (addM a a) (addM b b)]
    rw [h4, m_add_assoc hM (addM (addM (act F (act E v)) (act F (act E v))) (addM (act F (act E v)) (act F (act E v))))]
    congr 1
    rw [m_add_comm hM (addM (addM (act H v) (act H v)) (addM (act H v) (act H v))),
        m_add_assoc hM (act H (act H v)),
        m_add_comm hM (negM (addM (act H v) (act H v))),
        m_add_assoc hM (addM (act H v) (act H v)),
        m_add_neg hM, m_add_zero hM]
  have h_hom : IsLieModuleHom addM smulM act addM smulM act (sl2Casimir z o addM act) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro u v
      simp only [sl2Casimir, hact_addR]
      rw [m_add4 hM (act (sl2F z o) (act (sl2E z o) u)) (act (sl2F z o) (act (sl2E z o) v)),
          m_add4 hM (addM (act (sl2F z o) (act (sl2E z o) u)) (act (sl2F z o) (act (sl2E z o) u))),
          m_add4 hM (act (sl2H z o) u) (act (sl2H z o) v),
          m_add4 hM (act (sl2H z o) (act (sl2H z o) u)) (act (sl2H z o) (act (sl2H z o) v)),
          m_add4 hM]
    · intro a u
      simp only [sl2Casimir, hact_smulR, m_smul_add hM]
    · intro x v
      -- Decompose x = x.1 * E + x.2.1 * H + x.2.2 * F
      have hx : x = sl2Add addR (sl2Smul mulR x.1 E)
          (sl2Add addR (sl2Smul mulR x.2.1 H) (sl2Smul mulR x.2.2 F)) := by
        rcases x with ⟨a, b, c⟩
        simp only [E, H, F, sl2E, sl2H, sl2F, sl2Add, sl2Smul,
          r_mul_one hR, r_mul_zero hR, r_zero_add hR, r_add_zero hR]; rfl
      have hcommE : ∀ w, sl2Casimir z o addM act (act E w) = act E (sl2Casimir z o addM act w) := by
        intro w
        -- Use Omega' on LHS (4 e f e + h^2 e - 2 h e) and Omega on RHS (4 e f e + e h^2 + 2 e h)
        rw [h_alt (act E w)]
        simp only [sl2CasimirAlt, sl2Casimir, hact_addR]
        congr 1
        -- Show h^2 e - 2 h e = e h^2 + 2 e h
        -- h e = e h + 2 e, so h^2 e = h (e h + 2 e) = (e h + 2 e) h + 2 (e h + 2 e) = e h^2 + 4 e h + 4 e
        -- Subtract 2 h e = 2 e h + 4 e -> e h^2 + 2 e h!
        have h1 : act H (act H (act E w)) =
            addM (addM (act E (act H (act H w))) (addM (act E (act H w)) (act E (act H w))))
              (addM (addM (act E (act H w)) (act E (act H w)))
                    (addM (addM (act E w) (act E w)) (addM (act E w) (act E w)))) := by
          rw [h_he w, hact_addR, hact_addR, h_he (act H w), h_he w,
              m_add4 hM (act E (act H w)) (addM (act E w) (act E w))]
        have h2 : addM (act H (act E w)) (act H (act E w)) =
            addM (addM (act E (act H w)) (act E (act H w)))
                 (addM (addM (act E w) (act E w)) (addM (act E w) (act E w))) := by
          rw [h_he w, m_add4 hM]
        rw [h1, h2, m_add_assoc hM, m_add_neg hM, m_add_zero hM]
      have hcommH : ∀ w, sl2Casimir z o addM act (act H w) = act H (sl2Casimir z o addM act w) := by
        intro w
        simp only [sl2Casimir, hact_addR]
        have hfeH : act F (act E (act H w)) = act H (act F (act E w)) := by
          -- h (f e w) = (f h - 2 f) e w = f (h e w) - 2 f e w = f (e h + 2 e) w - 2 f e w = f e h w!
          rw [h_hf (act E w), h_he w, hact_addR, hact_addR, m_add_assoc hM, m_add_neg hM, m_add_zero hM]
        rw [hfeH]
      have hcommF : ∀ w, sl2Casimir z o addM act (act F w) = act F (sl2Casimir z o addM act w) := by
        intro w
        -- Use Omega on LHS (4 f e f + h^2 f + 2 h f) and Omega' on RHS (4 f e f + f h^2 - 2 f h)
        rw [h_alt w]
        simp only [sl2Casimir, sl2CasimirAlt, hact_addR, m_map_neg_of_add hM (hact_addR F)]
        congr 1
        -- h f = f h - 2 f, so h^2 f = f h^2 - 4 f h + 4 f; add 2 h f = 2 f h - 4 f -> f h^2 - 2 f h!
        have h1 : act H (act H (act F w)) =
            addM (addM (act F (act H (act H w))) (negM (addM (act F (act H w)) (act F (act H w)))))
              (negM (addM (addM (act F (act H w)) (act F (act H w)))
                          (negM (addM (addM (act F w) (act F w)) (addM (act F w) (act F w)))))) := by
          rw [h_hf w, hact_addR, m_map_neg_of_add hM (hact_addR H), hact_addR,
              h_hf (act H w), h_hf w, m_add4 hM (act F (act H w)) (negM (addM (act F w) (act F w))),
              ← m_neg_add_distrib hM]
        have h2 : addM (act H (act F w)) (act H (act F w)) =
            addM (addM (act F (act H w)) (act F (act H w)))
                 (negM (addM (addM (act F w) (act F w)) (addM (act F w) (act F w)))) := by
          rw [h_hf w, m_add4 hM, ← m_neg_add_distrib hM]
        rw [h1, h2, m_add_assoc hM, m_neg_add hM, m_add_zero hM]
      have hlin_add : ∀ u1 u2, sl2Casimir z o addM act (addM u1 u2) =
          addM (sl2Casimir z o addM act u1) (sl2Casimir z o addM act u2) := by
        intro u1 u2; simp only [sl2Casimir, hact_addR]
        rw [m_add4 hM (act (sl2F z o) (act (sl2E z o) u1)) (act (sl2F z o) (act (sl2E z o) u2)),
            m_add4 hM (addM (act (sl2F z o) (act (sl2E z o) u1)) (act (sl2F z o) (act (sl2E z o) u1))),
            m_add4 hM (act (sl2H z o) u1) (act (sl2H z o) u2),
            m_add4 hM (act (sl2H z o) (act (sl2H z o) u1)) (act (sl2H z o) (act (sl2H z o) u2)),
            m_add4 hM]
      have hlin_smul : ∀ a u, sl2Casimir z o addM act (smulM a u) =
          smulM a (sl2Casimir z o addM act u) := by
        intro a u; simp only [sl2Casimir, hact_smulR, m_smul_add hM]
      rw [hx, hact_addL, hact_addL, hact_smulL, hact_smulL, hact_smulL,
          hact_addL, hact_addL, hact_smulL, hact_smulL, hact_smulL,
          hlin_add, hlin_add, hlin_smul, hlin_smul, hlin_smul, hcommE, hcommH, hcommF]
  refine ⟨h_alt, h_hom, ?_⟩
  intro m chi v hv
  exact (part1 R (Sl2 R) M z o addR negR mulR (sl2Add addR) (sl2Smul mulR) (sl2Bracket addR negR mulR)
    zM addM negM smulM act m chi hR hL).2.2.2.2.1 (sl2Casimir z o addM act) h_hom v hv

/-! ### Part 3: Standard `sl_2` Whittaker Modules `M_{chi, omega}` on `Poly R z` -/

section PolyHelpers

variable {R : Type} {z o : R} {add : R → R → R} {neg : R → R} {mul : R → R → R}

lemma polyCoeff_add (hR : IsCommRing R z o add neg mul) (p q : List R) (n : Nat) :
    polyCoeff z (polyAddList add p q) n = add (polyCoeff z p n) (polyCoeff z q n) := by
  induction p generalizing q n with
  | nil => simp only [polyAddList, polyCoeff, r_zero_add hR]
  | cons a p ih =>
    cases q with
    | nil => simp only [polyAddList, polyCoeff, r_add_zero hR]
    | cons b q =>
      cases n with
      | zero => rfl
      | succ k => exact ih q k

lemma polyCoeff_neg (hR : IsCommRing R z o add neg mul) (p : List R) (n : Nat) :
    polyCoeff z (polyNegList neg p) n = neg (polyCoeff z p n) := by
  induction p generalizing n with
  | nil => simp only [polyNegList, polyCoeff, r_neg_zero hR]
  | cons a p ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k

lemma polyCoeff_smul (hR : IsCommRing R z o add neg mul) (c : R) (p : List R) (n : Nat) :
    polyCoeff z (polySmulList mul c p) n = mul c (polyCoeff z p n) := by
  induction p generalizing n with
  | nil => simp only [polySmulList, polyCoeff, r_mul_zero hR]
  | cons a p ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k

lemma polyCoeff_single (a : R) (n : Nat) :
    polyCoeff z [a] n = match n with | 0 => a | _ + 1 => z := by
  cases n <;> rfl

lemma polyRel_refl (p : List R) : PolyRel z p p := fun _ => rfl
lemma polyRel_symm {p q : List R} (h : PolyRel z p q) : PolyRel z q p := fun n => (h n).symm
lemma polyRel_trans {p q r : List R} (h1 : PolyRel z p q) (h2 : PolyRel z q r) : PolyRel z p r :=
  fun n => (h1 n).trans (h2 n)

lemma polyRel_add (hR : IsCommRing R z o add neg mul) {p1 p2 q1 q2 : List R}
    (hp : PolyRel z p1 p2) (hq : PolyRel z q1 q2) :
    PolyRel z (polyAddList add p1 q1) (polyAddList add p2 q2) := fun n => by
  rw [polyCoeff_add hR, polyCoeff_add hR, hp n, hq n]

lemma polyRel_neg (hR : IsCommRing R z o add neg mul) {p q : List R} (h : PolyRel z p q) :
    PolyRel z (polyNegList neg p) (polyNegList neg q) := fun n => by
  rw [polyCoeff_neg hR, polyCoeff_neg hR, h n]

lemma polyRel_smul (hR : IsCommRing R z o add neg mul) (c : R) {p q : List R} (h : PolyRel z p q) :
    PolyRel z (polySmulList mul c p) (polySmulList mul c q) := fun n => by
  rw [polyCoeff_smul hR, polyCoeff_smul hR, h n]

lemma polyRel_cons_zero {p q : List R} (h : PolyRel z p q) : PolyRel z (z :: p) (z :: q) := fun n => by
  cases n with
  | zero => rfl
  | succ k => exact h k

lemma polyShiftList_zero_all (hR : IsCommRing R z o add neg mul) (t : R) (p : List R)
    (hp : PolyRel z p []) : PolyRel z (polyShiftList z add mul t p) [] := by
  induction p with
  | nil => exact polyRel_refl []
  | cons a p ih =>
    have ha : a = z := hp 0
    have hp' : PolyRel z p [] := fun n => hp (n + 1)
    have hq := ih hp'
    intro n
    simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR]
    rw [hq n]
    cases n with
    | zero => simp only [polyCoeff, ha, r_mul_zero hR, r_zero_add hR]
    | succ k => simp only [polyCoeff, hq k, r_mul_zero hR, r_zero_add hR]

lemma polyShiftList_add (hR : IsCommRing R z o add neg mul) (t : R) (p q : List R) :
    PolyRel z (polyShiftList z add mul t (polyAddList add p q))
              (polyAddList add (polyShiftList z add mul t p) (polyShiftList z add mul t q)) := by
  induction p generalizing q with
  | nil =>
    intro n; simp only [polyAddList, polyShiftList]
  | cons a p ih =>
    cases q with
    | nil =>
      intro n; simp only [polyAddList, polyShiftList, polyCoeff_add hR, polyCoeff, r_add_zero hR]
    | cons b q =>
      intro n
      simp only [polyAddList, polyShiftList, polyCoeff_add hR, polyCoeff_smul hR]
      have hih := ih q
      rw [hih n, polyCoeff_add hR, r_left_distrib hR]
      cases n with
      | zero =>
        simp only [polyCoeff, r_add_zero hR, r_add4 hR]
      | succ k =>
        simp only [polyCoeff, hih k, polyCoeff_add hR, r_zero_add hR, r_add4 hR]

lemma polyShiftList_smul (hR : IsCommRing R z o add neg mul) (t c : R) (p : List R) :
    PolyRel z (polyShiftList z add mul t (polySmulList mul c p))
              (polySmulList mul c (polyShiftList z add mul t p)) := by
  induction p with
  | nil =>
    intro n; simp only [polySmulList, polyShiftList, polyCoeff]
  | cons a p ih =>
    intro n
    simp only [polySmulList, polyShiftList, polyCoeff_add hR, polyCoeff_smul hR]
    cases n with
    | zero =>
      simp only [polyCoeff, ih 0, polyCoeff_smul hR, r_left_distrib hR, r_mul_zero hR]
      rw [← r_mul_assoc hR t c, r_mul_comm hR t c, r_mul_assoc hR c t]
    | succ k =>
      simp only [polyCoeff, ih (k + 1), ih k, polyCoeff_smul hR, r_left_distrib hR, r_mul_zero hR]
      rw [← r_mul_assoc hR t c, r_mul_comm hR t c, r_mul_assoc hR c t]

lemma polyShiftList_rel (hR : IsCommRing R z o add neg mul) (t : R) {p q : List R}
    (h : PolyRel z p q) : PolyRel z (polyShiftList z add mul t p) (polyShiftList z add mul t q) := by
  have hsub : PolyRel z (polyAddList add p (polyNegList neg q)) [] := fun n => by
    rw [polyCoeff_add hR, polyCoeff_neg hR, h n, r_add_neg hR]; rfl
  have hsh := polyShiftList_zero_all hR t _ hsub
  have hlin := polyShiftList_add hR t p (polyNegList neg q)
  have hneg : PolyRel z (polyNegList neg q) (polySmulList mul (neg o) q) := fun n => by
    rw [polyCoeff_neg hR, polyCoeff_smul hR, r_neg_mul hR, r_one_mul hR]
  have hsh_neg : PolyRel z (polyShiftList z add mul t (polyNegList neg q))
      (polyNegList neg (polyShiftList z add mul t q)) := by
    have h1 : PolyRel z (polyAddList add (polyNegList neg q) q) [] := fun n => by
      rw [polyCoeff_add hR, polyCoeff_neg hR, r_neg_add hR]; rfl
    have h2 := polyShiftList_zero_all hR t _ h1
    have h3 := polyShiftList_add hR t (polyNegList neg q) q
    intro n
    have h4 : add (polyCoeff z (polyShiftList z add mul t (polyNegList neg q)) n)
        (polyCoeff z (polyShiftList z add mul t q) n) = z := by
      rw [← polyCoeff_add hR, ← h3 n, h2 n]; rfl
    rw [polyCoeff_neg hR, r_add_comm hR] at *
    exact r_neg_eq_of_add_eq_zero hR h4
  intro n
  have h5 : add (polyCoeff z (polyShiftList z add mul t p) n)
      (neg (polyCoeff z (polyShiftList z add mul t q) n)) = z := by
    rw [← polyCoeff_neg hR, ← hsh_neg n, ← polyCoeff_add hR, ← hlin n, hsh n]; rfl
  exact (r_sub_eq_zero_iff hR _ _).mp h5

lemma polyShiftList_zero (hR : IsCommRing R z o add neg mul) (p : List R) :
    PolyRel z (polyShiftList z add mul z p) p := by
  induction p with
  | nil => exact polyRel_refl []
  | cons a p ih =>
    intro n
    simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR, r_zero_mul hR, r_zero_add hR]
    cases n with
    | zero => simp only [polyCoeff, r_add_zero hR]
    | succ k => simp only [polyCoeff, r_zero_add hR, ih k]

lemma polyShiftList_cons_zero (hR : IsCommRing R z o add neg mul) (t : R) (p : List R) :
    PolyRel z (polyShiftList z add mul t (z :: p))
              (polyAddList add (polySmulList mul t (polyShiftList z add mul t p))
                               (z :: polyShiftList z add mul t p)) := fun n => by
  simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR]
  cases n with
  | zero => simp only [polyCoeff, r_zero_add hR]
  | succ k => simp only [polyCoeff, r_zero_add hR]

lemma polyShiftList_comp (hR : IsCommRing R z o add neg mul) (t s : R) (p : List R) :
    PolyRel z (polyShiftList z add mul t (polyShiftList z add mul s p))
              (polyShiftList z add mul (add t s) p) := by
  induction p with
  | nil => exact polyRel_refl []
  | cons a p ih =>
    have h1 := polyShiftList_add hR t [a]
      (polyAddList add (polySmulList mul s (polyShiftList z add mul s p)) (z :: polyShiftList z add mul s p))
    have h2 := polyShiftList_add hR t
      (polySmulList mul s (polyShiftList z add mul s p)) (z :: polyShiftList z add mul s p)
    have h3 := polyShiftList_smul hR t s (polyShiftList z add mul s p)
    have h4 := polyShiftList_cons_zero hR t (polyShiftList z add mul s p)
    intro n
    simp only [polyShiftList] at h1 ⊢
    rw [h1 n, polyCoeff_add hR, h2 n, polyCoeff_add hR (polyShiftList z add mul t (polySmulList mul s (polyShiftList z add mul s p))),
        h3 n, h4 n]
    simp only [polyCoeff_add hR, polyCoeff_smul hR]
    rw [ih n]
    have hsingle : add (mul t (polyCoeff z [] n)) (polyCoeff z [z] n) = z := by
      cases n with
      | zero => simp only [polyCoeff, r_mul_zero hR, r_add_zero hR]
      | succ k => simp only [polyCoeff, r_mul_zero hR, r_zero_add hR]
    rw [hsingle, r_add_zero hR, r_right_distrib hR t s]
    cases n with
    | zero =>
      simp only [polyCoeff]
      rw [← r_add_assoc hR (mul s _), r_add_comm hR (mul s _)]
    | succ k =>
      simp only [polyCoeff, ih k]
      rw [← r_add_assoc hR (mul s _), r_add_comm hR (mul s _)]

lemma polyCoeff_shift_deg (hR : IsCommRing R z o add neg mul) (t : R) (p : List R) :
    ∀ d : Nat, (∀ k, d < k → polyCoeff z p k = z) →
      (∀ k, d < k → polyCoeff z (polyShiftList z add mul t p) k = z) ∧
      polyCoeff z (polyShiftList z add mul t p) d = polyCoeff z p d ∧
      (∀ d', d = d' + 1 →
        polyCoeff z (polyShiftList z add mul t p) d' =
          add (polyCoeff z p d') (mul (natMul z add d o) (mul t (polyCoeff z p d)))) := by
  induction p with
  | nil =>
    intro d _
    refine ⟨fun _ _ => rfl, rfl, fun d' _ => ?_⟩
    simp only [polyShiftList, polyCoeff, r_mul_zero hR, r_zero_add hR]
  | cons a p ih =>
    intro d hd
    cases d with
    | zero =>
      have hp0 : PolyRel z p [] := fun k => hd (k + 1) (Nat.zero_lt_succ k)
      have hq0 := polyShiftList_zero_all hR t p hp0
      refine ⟨fun k hk => ?_, ?_, fun _ h => by cases h⟩
      · cases k with
        | zero => omega
        | succ k' =>
          simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff,
            hq0 (k' + 1), hq0 k', r_mul_zero hR, r_zero_add hR]
      · simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff,
          hq0 0, r_mul_zero hR, r_zero_add hR, r_add_zero hR]
    | succ d' =>
      have hd' : ∀ k, d' < k → polyCoeff z p k = z := fun k hk => hd (k + 1) (Nat.succ_lt_succ hk)
      rcases ih d' hd' with ⟨hgt, htop, hsub⟩
      refine ⟨fun k hk => ?_, ?_, fun d0 hd0 => ?_⟩
      · cases k with
        | zero => omega
        | succ k' =>
          have hk' : d' < k' := Nat.lt_of_succ_lt_succ hk
          simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff,
            hgt (k' + 1) (Nat.lt_trans hk' (Nat.lt_succ_self k')), hgt k' hk',
            r_mul_zero hR, r_zero_add hR]
      · simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff,
          hgt (d' + 1) (Nat.lt_succ_self d'), htop, r_mul_zero hR, r_zero_add hR]
      · have heq : d0 = d' := Nat.succ.inj hd0.symm
        subst heq
        cases d0 with
        | zero =>
          simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff, htop,
            natMul, r_zero_add hR, r_add_zero hR, r_one_mul hR]
        | succ d'' =>
          simp only [polyShiftList, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff, htop,
            hsub d'' rfl, natMul, r_zero_add hR, r_right_distrib hR, r_one_mul hR,
            r_add_comm hR (mul t _), ← r_add_assoc hR]

lemma exists_top_deg (p : List R) (hne : ¬ PolyRel z p []) :
    ∃ d : Nat, polyCoeff z p d ≠ z ∧ ∀ k, d < k → polyCoeff z p k = z := by
  induction p with
  | nil => exact False.elim (hne (polyRel_refl []))
  | cons a p ih =>
    by_cases hp : PolyRel z p []
    · refine ⟨0, ?_, fun k hk => ?_⟩
      · intro ha
        apply hne
        intro n
        cases n with
        | zero => exact ha
        | succ k => exact hp k
      · cases k with
        | zero => omega
        | succ k' => exact hp k'
    · rcases ih hp with ⟨d, hd, hgt⟩
      refine ⟨d + 1, hd, fun k hk => ?_⟩
      cases k with
      | zero => omega
      | succ k' => exact hgt k' (Nat.lt_of_succ_lt_succ hk)

end PolyHelpers

lemma part3
    (R : Type) (z o : R) (addR : R → R → R) (negR : R → R) (mulR : R → R → R)
    (chi omega inv4chi : R)
    (hD : IsIntegralDomain R z o addR negR mulR)
    (hchar : ∀ n : Nat, 0 < n → natMul z addR n o ≠ z)
    (hinv : mulR (addR (addR o o) (addR o o)) (mulR chi inv4chi) = o) :
    ∃ (zP : Poly R z) (addP : Poly R z → Poly R z → Poly R z) (negP : Poly R z → Poly R z)
      (smulP : R → Poly R z → Poly R z) (actP : Sl2 R → Poly R z → Poly R z),
      (zP = Quot.mk (PolyRel z) []) ∧
      (∀ p q, addP (Quot.mk (PolyRel z) p) (Quot.mk (PolyRel z) q) =
              Quot.mk (PolyRel z) (polyAddList addR p q)) ∧
      (∀ a p, smulP a (Quot.mk (PolyRel z) p) =
              Quot.mk (PolyRel z) (polySmulList mulR a p)) ∧
      (∀ x p, actP x (Quot.mk (PolyRel z) p) =
              Quot.mk (PolyRel z) (whitActList z o addR negR mulR chi omega inv4chi x p)) ∧
      IsLieModule o addR mulR (sl2Add addR) (sl2Smul mulR) (sl2Bracket addR negR mulR)
        zP addP negP smulP actP ∧
      (∀ p, sl2Casimir z o addP actP p = smulP omega p) ∧
      (∀ (chiMap : Sl2 R → R),
         chiMap (sl2E z o) = chi →
         IsLieChar z addR mulR (sl2Add addR) (sl2Smul mulR) (sl2Bracket addR negR mulR)
           (fun x => x.2.1 = z ∧ x.2.2 = z) chiMap →
         (∀ p, IsWhittakerVec smulP actP (fun x => x.2.1 = z ∧ x.2.2 = z) chiMap p ↔
               ∃ a : R, p = Quot.mk (PolyRel z) [a])) ∧
      (∀ (etaMap : Sl2 R → R),
         etaMap (sl2E z o) ≠ chi →
         IsLieChar z addR mulR (sl2Add addR) (sl2Smul mulR) (sl2Bracket addR negR mulR)
           (fun x => x.2.1 = z ∧ x.2.2 = z) etaMap →
         (∀ p, IsWhittakerVec smulP actP (fun x => x.2.1 = z ∧ x.2.2 = z) etaMap p →
               p = zP)) := by
  have hR := hD.1
  let zP : Poly R z := Quot.mk (PolyRel z) []
  let addP : Poly R z → Poly R z → Poly R z :=
    Quot.lift (fun p => Quot.lift (fun q => Quot.mk (PolyRel z) (polyAddList addR p q))
      (fun q1 q2 hq => Quot.sound (polyRel_add hR (polyRel_refl p) hq)))
      (fun p1 p2 hp => funext fun q => by
        induction q using Quot.ind with | _ q0 =>
        exact Quot.sound (polyRel_add hR hp (polyRel_refl q0)))
  let negP : Poly R z → Poly R z :=
    Quot.lift (fun p => Quot.mk (PolyRel z) (polyNegList negR p))
      (fun _ _ hp => Quot.sound (polyRel_neg hR hp))
  let smulP : R → Poly R z → Poly R z :=
    fun a => Quot.lift (fun p => Quot.mk (PolyRel z) (polySmulList mulR a p))
      (fun _ _ hp => Quot.sound (polyRel_smul hR a hp))
  have hwhitE_rel : ∀ {p q}, PolyRel z p q →
      PolyRel z (whitEList z addR negR mulR o chi p) (whitEList z addR negR mulR o chi q) :=
    fun h => polyRel_smul hR chi (polyShiftList_rel hR _ h)
  have hwhitH_rel : ∀ {p q}, PolyRel z p q → PolyRel z (whitHList z p) (whitHList z q) :=
    fun h => polyRel_cons_zero h
  have hwhitF_rel : ∀ {p q}, PolyRel z p q →
      PolyRel z (whitFList z o addR negR mulR omega inv4chi p) (whitFList z o addR negR mulR omega inv4chi q) :=
    fun h =>
      let hq := polyShiftList_rel hR (addR o o) h
      polyRel_smul hR inv4chi (polyRel_add hR (polyRel_smul hR omega hq)
        (polyRel_neg hR (polyRel_add hR (polyRel_cons_zero (polyRel_cons_zero hq))
          (polyRel_smul hR (addR o o) (polyRel_cons_zero hq)))))
  have hwhitAct_rel : ∀ x {p q}, PolyRel z p q →
      PolyRel z (whitActList z o addR negR mulR chi omega inv4chi x p)
                (whitActList z o addR negR mulR chi omega inv4chi x q) :=
    fun x _ _ h => polyRel_add hR (polyRel_smul hR x.1 (hwhitE_rel h))
      (polyRel_add hR (polyRel_smul hR x.2.1 (hwhitH_rel h)) (polyRel_smul hR x.2.2 (hwhitF_rel h)))
  let actP : Sl2 R → Poly R z → Poly R z :=
    fun x => Quot.lift (fun p => Quot.mk (PolyRel z) (whitActList z o addR negR mulR chi omega inv4chi x p))
      (fun _ _ hp => Quot.sound (hwhitAct_rel x hp))
  -- Helper: PolyRel z p q ↔ Quot.mk (PolyRel z) p = Quot.mk (PolyRel z) q
  have hquot_eq : ∀ p q : List R, Quot.mk (PolyRel z) p = Quot.mk (PolyRel z) q → PolyRel z p q := by
    intro p q h n
    let evalCoeff : Poly R z → R := Quot.lift (fun l => polyCoeff z l n) (fun _ _ hrel => hrel n)
    exact congrArg evalCoeff h
  -- R-module axioms on Poly R z
  have hPMod : IsRModule R o addR mulR (Poly R z) zP addP negP smulP := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v w
      induction u using Quot.ind with | _ p =>
      induction v using Quot.ind with | _ q =>
      induction w using Quot.ind with | _ r =>
      exact Quot.sound fun n => by simp only [polyCoeff_add hR, r_add_assoc hR]
    · intro u v
      induction u using Quot.ind with | _ p =>
      induction v using Quot.ind with | _ q =>
      exact Quot.sound fun n => by simp only [polyCoeff_add hR, r_add_comm hR]
    · intro u
      induction u using Quot.ind with | _ p =>
      exact Quot.sound fun n => by simp only [polyCoeff_add hR, polyCoeff, r_zero_add hR]
    · intro u
      induction u using Quot.ind with | _ p =>
      exact Quot.sound fun n => by simp only [polyCoeff_add hR, polyCoeff_neg hR, polyCoeff, r_neg_add hR]
    · intro a u v
      induction u using Quot.ind with | _ p =>
      induction v using Quot.ind with | _ q =>
      exact Quot.sound fun n => by simp only [polyCoeff_smul hR, polyCoeff_add hR, r_left_distrib hR]
    · intro a b u
      induction u using Quot.ind with | _ p =>
      exact Quot.sound fun n => by simp only [polyCoeff_smul hR, polyCoeff_add hR, r_right_distrib hR]
    · intro a b u
      induction u using Quot.ind with | _ p =>
      exact Quot.sound fun n => by simp only [polyCoeff_smul hR, r_mul_assoc hR]
    · intro u
      induction u using Quot.ind with | _ p =>
      exact Quot.sound fun n => by simp only [polyCoeff_smul hR, r_one_mul hR]
  -- Basis actions on Quot.mk (PolyRel z) p
  have hactE : ∀ p, actP (sl2E z o) (Quot.mk (PolyRel z) p) =
      Quot.mk (PolyRel z) (whitEList z addR negR mulR o chi p) := fun p =>
    Quot.sound fun n => by
      simp only [whitActList, sl2E, polyCoeff_add hR, polyCoeff_smul hR,
        r_one_mul hR, r_zero_mul hR, r_zero_add hR, r_add_zero hR]
  have hactH : ∀ p, actP (sl2H z o) (Quot.mk (PolyRel z) p) =
      Quot.mk (PolyRel z) (whitHList z p) := fun p =>
    Quot.sound fun n => by
      simp only [whitActList, sl2H, polyCoeff_add hR, polyCoeff_smul hR,
        r_one_mul hR, r_zero_mul hR, r_zero_add hR, r_add_zero hR]
  have hactF : ∀ p, actP (sl2F z o) (Quot.mk (PolyRel z) p) =
      Quot.mk (PolyRel z) (whitFList z o addR negR mulR omega inv4chi p) := fun p =>
    Quot.sound fun n => by
      simp only [whitActList, sl2F, polyCoeff_add hR, polyCoeff_smul hR,
        r_one_mul hR, r_zero_mul hR, r_zero_add hR]
  -- Core sl_2 commutation relations on Poly R z
  let two := addR o o
  let negTwo := negR two
  have h_he : ∀ p, addP (actP (sl2H z o) (actP (sl2E z o) (Quot.mk (PolyRel z) p)))
      (negP (actP (sl2E z o) (actP (sl2H z o) (Quot.mk (PolyRel z) p)))) =
      addP (actP (sl2E z o) (Quot.mk (PolyRel z) p)) (actP (sl2E z o) (Quot.mk (PolyRel z) p)) := by
    intro p
    rw [hactE, hactH, hactH, hactE]
    apply Quot.sound
    intro n
    simp only [whitHList, whitEList, polyCoeff_add hR, polyCoeff_neg hR, polyCoeff_smul hR]
    have hsh := polyShiftList_cons_zero hR negTwo p n
    rw [hsh, polyCoeff_add hR, polyCoeff_smul hR, r_left_distrib hR,
        r_neg_add_distrib hR (mulR chi (mulR negTwo _))]
    have h1 : negR (mulR chi (mulR negTwo (polyCoeff z (polyShiftList z addR mulR negTwo p) n))) =
        addR (mulR chi (polyCoeff z (polyShiftList z addR mulR negTwo p) n))
             (mulR chi (polyCoeff z (polyShiftList z addR mulR negTwo p) n)) := by
      rw [← r_mul_neg hR chi, ← r_neg_mul hR negTwo, r_neg_neg hR, r_right_distrib hR o o,
        r_one_mul hR, r_left_distrib hR]
    rw [h1, r_add_comm hR (addR _ _), ← r_add_assoc hR]
    cases n with
    | zero => simp only [polyCoeff, r_mul_zero hR, r_neg_zero hR, r_zero_add hR]; rfl
    | succ k =>
      dsimp only [negTwo, two]
      simp only [polyCoeff, polyCoeff_smul hR, r_add_neg hR, r_zero_add hR]
  have h_hf : ∀ p, addP (actP (sl2H z o) (actP (sl2F z o) (Quot.mk (PolyRel z) p)))
      (negP (actP (sl2F z o) (actP (sl2H z o) (Quot.mk (PolyRel z) p)))) =
      negP (addP (actP (sl2F z o) (Quot.mk (PolyRel z) p)) (actP (sl2F z o) (Quot.mk (PolyRel z) p))) := by
    intro p
    rw [hactF, hactH, hactH, hactF]
    apply Quot.sound
    intro n
    simp only [whitHList, whitFList, polyCoeff_add hR, polyCoeff_neg hR, polyCoeff_smul hR]
    have hsh := polyShiftList_cons_zero hR two p
    -- q' = shift(2, z::p) = 2*q + z::q
    -- LHS = z::(inv4chi * num(q)) - inv4chi * num(2*q + z::q) = -inv4chi * 2 * num(q) = -(f(p) + f(p))!
    have hnum_lin : ∀ k,
        polyCoeff z (polyAddList addR (polySmulList mulR omega (polyShiftList z addR mulR two (z :: p)))
          (polyNegList negR (polyAddList addR (z :: z :: polyShiftList z addR mulR two (z :: p))
            (polySmulList mulR two (z :: polyShiftList z addR mulR two (z :: p)))))) k =
        addR (mulR two (polyCoeff z (polyAddList addR (polySmulList mulR omega (polyShiftList z addR mulR two p))
          (polyNegList negR (polyAddList addR (z :: z :: polyShiftList z addR mulR two p)
            (polySmulList mulR two (z :: polyShiftList z addR mulR two p))))) k))
          (polyCoeff z (z :: polyAddList addR (polySmulList mulR omega (polyShiftList z addR mulR two p))
            (polyNegList negR (polyAddList addR (z :: z :: polyShiftList z addR mulR two p)
              (polySmulList mulR two (z :: polyShiftList z addR mulR two p))))) k) := by
      intro k
      simp only [polyCoeff_add hR, polyCoeff_neg hR, polyCoeff_smul hR, hsh k]
      cases k with
      | zero =>
        simp only [polyCoeff, r_mul_zero hR, r_zero_add hR, r_neg_zero hR, r_add_zero hR]
        rw [← r_mul_assoc hR omega two, r_mul_comm hR omega two, r_mul_assoc hR two omega]
      | succ k' =>
        simp only [polyCoeff, hsh k', polyCoeff_add hR, polyCoeff_smul hR]
        cases k' with
        | zero =>
          simp only [polyCoeff, polyCoeff_neg hR, polyCoeff_add hR, polyCoeff_smul hR,
            r_mul_zero hR, r_zero_add hR, r_add_zero hR, r_neg_zero hR,
            r_left_distrib hR]
          rw [← r_mul_assoc hR omega two, r_mul_comm hR omega two, r_mul_assoc hR two omega,
              r_mul_neg hR two, r_add_assoc hR, r_add_comm hR (mulR omega _), ← r_add_assoc hR]
        | succ k'' =>
          simp only [polyCoeff, hsh k'', polyCoeff_neg hR, polyCoeff_add hR, polyCoeff_smul hR,
            r_left_distrib hR, r_neg_add_distrib hR, r_mul_neg hR two]
          rw [← r_mul_assoc hR omega two, r_mul_comm hR omega two, r_mul_assoc hR two omega,
              r_add4 hR (negR _), r_add4 hR]
    have hnum_n := hnum_lin n
    dsimp only [two] at hnum_n ⊢
    simp only [polyCoeff_add hR, polyCoeff_neg hR, polyCoeff_smul hR] at hnum_n ⊢
    rw [hnum_n]
    rw [r_left_distrib hR inv4chi, r_neg_add_distrib hR, r_add_comm hR (negR (mulR inv4chi (mulR two _))),
        ← r_add_assoc hR]
    have hcancel : addR (polyCoeff z (z :: polySmulList mulR inv4chi
        (polyAddList addR (polySmulList mulR omega (polyShiftList z addR mulR two p))
          (polyNegList negR (polyAddList addR (z :: z :: polyShiftList z addR mulR two p)
            (polySmulList mulR two (z :: polyShiftList z addR mulR two p)))))) n)
      (negR (mulR inv4chi (polyCoeff z (z :: polyAddList addR (polySmulList mulR omega (polyShiftList z addR mulR two p))
        (polyNegList negR (polyAddList addR (z :: z :: polyShiftList z addR mulR two p)
          (polySmulList mulR two (z :: polyShiftList z addR mulR two p))))) n))) = z := by
      cases n with
      | zero => simp only [polyCoeff, r_mul_zero hR, r_neg_zero hR, r_zero_add hR]
      | succ k => simp only [polyCoeff, polyCoeff_smul hR, r_add_neg hR]
    rw [hcancel, r_zero_add hR, r_right_distrib hR o o, r_one_mul hR, r_left_distrib hR inv4chi,
        r_neg_add_distrib hR]
  -- 4 f(e(p)) = (omega - x^2 - 2x) * p(x), hence sl2Casimir p = omega * p!
  have h4fe : ∀ p,
      let fe := actP (sl2F z o) (actP (sl2E z o) (Quot.mk (PolyRel z) p))
      addP (addP fe fe) (addP fe fe) =
      Quot.mk (PolyRel z) (polyAddList addR (polySmulList mulR omega p)
        (polyNegList negR (polyAddList addR (z :: z :: p) (polySmulList mulR two (z :: p))))) := by
    intro p
    rw [hactE, hactF]
    apply Quot.sound
    intro n
    simp only [whitFList, whitEList]
    have hsh1 : PolyRel z (polyShiftList z addR mulR two (polySmulList mulR chi (polyShiftList z addR mulR negTwo p)))
        (polySmulList mulR chi p) :=
      polyRel_trans (polyShiftList_smul hR two chi _)
        (polyRel_smul hR chi (polyRel_trans (polyShiftList_comp hR two negTwo p)
          (by rw [r_add_neg hR]; exact polyShiftList_zero hR p)))
    have hq_rel : PolyRel z (polyAddList addR
          (polySmulList mulR omega (polyShiftList z addR mulR two (polySmulList mulR chi (polyShiftList z addR mulR negTwo p))))
          (polyNegList negR (polyAddList addR
            (z :: z :: polyShiftList z addR mulR two (polySmulList mulR chi (polyShiftList z addR mulR negTwo p)))
            (polySmulList mulR two (z :: polyShiftList z addR mulR two (polySmulList mulR chi (polyShiftList z addR mulR negTwo p)))))))
        (polySmulList mulR chi (polyAddList addR (polySmulList mulR omega p)
          (polyNegList negR (polyAddList addR (z :: z :: p) (polySmulList mulR two (z :: p)))))) := by
      intro k
      simp only [polyCoeff_add hR, polyCoeff_neg hR, polyCoeff_smul hR, hsh1 k]
      rw [r_left_distrib hR chi, r_mul_neg hR chi, r_left_distrib hR chi,
          ← r_mul_assoc hR omega chi, r_mul_comm hR omega chi, r_mul_assoc hR chi omega]
      cases k with
      | zero => simp only [polyCoeff, r_mul_zero hR]
      | succ k' =>
        simp only [polyCoeff, hsh1 k', polyCoeff_smul hR, ← r_mul_assoc hR two chi, r_mul_comm hR two chi, r_mul_assoc hR chi two]
        cases k' with
        | zero => simp only [polyCoeff, r_mul_zero hR]
        | succ k'' => simp only [polyCoeff, hsh1 k'', polyCoeff_smul hR]
    have hq_n := hq_rel n
    dsimp only [two, negTwo] at hq_n ⊢
    simp only [polyCoeff_add hR, polyCoeff_smul hR] at hq_n ⊢
    rw [hq_n]
    have h4mul : ∀ t : R, addR (addR t t) (addR t t) = mulR (addR two two) t := fun t => by
      simp only [two, r_right_distrib hR, r_one_mul hR]
    rw [h4mul, ← r_mul_assoc hR, ← r_mul_assoc hR, r_mul_assoc hR (addR two two),
        r_mul_comm hR inv4chi chi, hinv, r_one_mul hR]
  have hcas : ∀ p : Poly R z, sl2Casimir z o addP actP p = smulP omega p := by
    intro p
    induction p using Quot.ind with | _ l =>
    simp only [sl2Casimir]
    rw [h4fe l, hactH l, hactH (whitHList z l)]
    apply Quot.sound
    intro n
    simp only [whitHList, polyCoeff_add hR, polyCoeff_neg hR, polyCoeff_smul hR]
    rw [r_add_assoc hR, r_right_distrib hR o o, r_one_mul hR, r_neg_add_distrib hR,
        r_add4 hR (negR _) (negR _), r_neg_add hR, r_neg_add hR, r_zero_add hR, r_add_zero hR]
  -- 4 e(f(p)) = (omega - x^2 + 2x) * p(x), hence [e, f](p) = h(p)!
  have h_ef : ∀ p, addP (actP (sl2E z o) (actP (sl2F z o) (Quot.mk (PolyRel z) p)))
      (negP (actP (sl2F z o) (actP (sl2E z o) (Quot.mk (PolyRel z) p)))) =
      actP (sl2H z o) (Quot.mk (PolyRel z) p) := by
    intro p
    rw [hactF, hactE, hactE, hactF, hactH]
    apply Quot.sound
    intro n
    -- Both e(f(p)) and f(e(p)) have factor chi * inv4chi; their difference is chi * inv4chi * 4 * (z :: p) = z :: p!
    simp only [whitEList, whitFList, whitHList]
    have hsh_fe : PolyRel z (polyShiftList z addR mulR two (polySmulList mulR chi (polyShiftList z addR mulR negTwo p)))
        (polySmulList mulR chi p) :=
      polyRel_trans (polyShiftList_smul hR two chi _)
        (polyRel_smul hR chi (polyRel_trans (polyShiftList_comp hR two negTwo p)
          (by rw [r_add_neg hR]; exact polyShiftList_zero hR p)))
    have hsh_ef : PolyRel z (polyShiftList z addR mulR negTwo (polyShiftList z addR mulR two p)) p :=
      polyRel_trans (polyShiftList_comp hR negTwo two p) (by rw [r_neg_add hR]; exact polyShiftList_zero hR p)
    -- Compute shift(negTwo, num(shift(two, p))) = (omega - (x - 2)^2 - 2(x - 2)) * p = (omega - x^2 + 2x) * p!
    have hsh_num : PolyRel z
        (polyShiftList z addR mulR negTwo (polyAddList addR (polySmulList mulR omega (polyShiftList z addR mulR two p))
          (polyNegList negR (polyAddList addR (z :: z :: polyShiftList z addR mulR two p)
            (polySmulList mulR two (z :: polyShiftList z addR mulR two p))))))
        (polyAddList addR (polySmulList mulR omega p)
          (polyAddList addR (polyNegList negR (z :: z :: p)) (polySmulList mulR two (z :: p)))) := by
      let q := polyShiftList z addR mulR two p
      have h1 := polyShiftList_add hR negTwo (polySmulList mulR omega q)
        (polyNegList negR (polyAddList addR (z :: z :: q) (polySmulList mulR two (z :: q))))
      have h2 := polyShiftList_smul hR negTwo omega q
      have h3 : PolyRel z (polyShiftList z addR mulR negTwo (polyNegList negR (polyAddList addR (z :: z :: q) (polySmulList mulR two (z :: q)))))
          (polyNegList negR (polyShiftList z addR mulR negTwo (polyAddList addR (z :: z :: q) (polySmulList mulR two (z :: q))))) := by
        have ha : PolyRel z (polyNegList negR (polyAddList addR (z :: z :: q) (polySmulList mulR two (z :: q))))
            (polySmulList mulR (negR o) (polyAddList addR (z :: z :: q) (polySmulList mulR two (z :: q)))) := fun k => by
          rw [polyCoeff_neg hR, polyCoeff_smul hR, r_neg_mul hR, r_one_mul hR]
        exact polyRel_trans (polyShiftList_rel hR negTwo ha)
          (polyRel_trans (polyShiftList_smul hR negTwo (negR o) _) fun k => by
            rw [polyCoeff_smul hR, polyCoeff_neg hR, r_neg_mul hR, r_one_mul hR])
      have h4 := polyShiftList_add hR negTwo (z :: z :: q) (polySmulList mulR two (z :: q))
      have h5 := polyShiftList_smul hR negTwo two (z :: q)
      have h6 := polyShiftList_cons_zero hR negTwo q
      have h7 := polyRel_trans (polyShiftList_cons_zero hR negTwo (z :: q))
        (polyRel_add hR (polyRel_smul hR negTwo h6) (polyRel_cons_zero h6))
      intro k
      rw [h1 k, polyCoeff_add hR, h2 k, h3 k, polyCoeff_neg hR, h4 k, polyCoeff_add hR,
          h5 k, h7 k, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff_smul hR, polyCoeff_smul hR,
          h6 k, polyCoeff_add hR, polyCoeff_smul hR, polyCoeff_add hR, polyCoeff_add hR,
          polyCoeff_neg hR, polyCoeff_smul hR, polyCoeff_smul hR, hsh_ef k]
      congr 1
      -- Simplify -(((-2)*((-2)*p_k + (z::p)_k) + (z::((-2)*p + z::p))_k) + 2*((-2)*p_k + (z::p)_k))
      -- Note (-2)*((-2)*p_k) + 2*((-2)*p_k) = 4*p_k - 4*p_k = 0!
      have h_inner : addR (addR (mulR negTwo (addR (mulR negTwo (polyCoeff z p k)) (polyCoeff z (z :: polyShiftList z addR mulR negTwo q) k)))
            (polyCoeff z (z :: polyAddList addR (polySmulList mulR negTwo (polyShiftList z addR mulR negTwo q)) (z :: polyShiftList z addR mulR negTwo q)) k))
          (mulR two (addR (mulR negTwo (polyCoeff z p k)) (polyCoeff z (z :: polyShiftList z addR mulR negTwo q) k))) =
          addR (polyCoeff z (z :: z :: p) k) (negR (mulR two (polyCoeff z (z :: p) k))) := by
        have hz1 : polyCoeff z (z :: polyShiftList z addR mulR negTwo q) k = polyCoeff z (z :: p) k :=
          polyRel_cons_zero hsh_ef k
        have hz2 : polyCoeff z (z :: polyAddList addR (polySmulList mulR negTwo (polyShiftList z addR mulR negTwo q))
            (z :: polyShiftList z addR mulR negTwo q)) k =
            addR (mulR negTwo (polyCoeff z (z :: p) k)) (polyCoeff z (z :: z :: p) k) := by
          cases k with
          | zero => simp only [polyCoeff, r_mul_zero hR, r_zero_add hR]
          | succ k' =>
            simp only [polyCoeff, polyCoeff_add hR, polyCoeff_smul hR]
            cases k' with
            | zero => rw [hsh_ef 0]; rfl
            | succ k'' => simp only [polyCoeff]; rw [hsh_ef (k'' + 1), hsh_ef k'']
        rw [hz1, hz2]
        have hcancel2 : ∀ u : R, addR (mulR negTwo u) (mulR two u) = z := fun u => by
          rw [r_neg_mul hR, r_neg_add hR]
        rw [r_add_assoc hR, r_add_comm hR (addR (mulR negTwo _) _), ← r_add_assoc hR,
            hcancel2, r_zero_add hR, r_add_comm hR, r_neg_mul hR]
      rw [h_inner, r_neg_add_distrib hR, r_neg_neg hR]
    have h_ef_k := polyRel_smul hR chi (polyRel_trans (polyShiftList_smul hR negTwo inv4chi _) (polyRel_smul hR inv4chi hsh_num)) n
    simp only [polyCoeff_add hR, polyCoeff_neg hR, polyCoeff_smul hR] at h_ef_k ⊢
    rw [h_ef_k]
    -- Similarly simplify f(e(p)) at n:
    have h_fe_k : polyCoeff z (polySmulList mulR inv4chi
        (polyAddList addR (polySmulList mulR omega (polyShiftList z addR mulR two (polySmulList mulR chi (polyShiftList z addR mulR negTwo p))))
          (polyNegList negR (polyAddList addR (z :: z :: polyShiftList z addR mulR two (polySmulList mulR chi (polyShiftList z addR mulR negTwo p)))
            (polySmulList mulR two (z :: polyShiftList z addR mulR two (polySmulList mulR chi (polyShiftList z addR mulR negTwo p)))))))) n =
        mulR chi (mulR inv4chi (addR (mulR omega (polyCoeff z p n))
          (negR (addR (polyCoeff z (z :: z :: p) n) (mulR two (polyCoeff z (z :: p) n)))))) := by
      simp only [polyCoeff_smul hR, polyCoeff_add hR, polyCoeff_neg hR, hsh_fe n]
      rw [← r_mul_assoc hR chi inv4chi, r_mul_comm hR chi inv4chi, r_mul_assoc hR inv4chi chi]
      congr 1
      rw [r_left_distrib hR chi, r_mul_neg hR chi, r_left_distrib hR chi,
          ← r_mul_assoc hR omega chi, r_mul_comm hR omega chi, r_mul_assoc hR chi omega]
      cases n with
      | zero => simp only [polyCoeff, r_mul_zero hR]
      | succ k =>
        simp only [polyCoeff, hsh_fe k, polyCoeff_smul hR, ← r_mul_assoc hR two chi, r_mul_comm hR two chi, r_mul_assoc hR chi two]
        cases k with
        | zero => simp only [polyCoeff, r_mul_zero hR]
        | succ k' => simp only [polyCoeff, hsh_fe k', polyCoeff_smul hR]
    simp only [polyCoeff_smul hR, polyCoeff_add hR, polyCoeff_neg hR] at h_fe_k
    dsimp only [two, negTwo] at h_fe_k ⊢
    rw [h_fe_k, ← r_mul_neg hR chi, ← r_left_distrib hR chi, ← r_mul_neg hR inv4chi, ← r_left_distrib hR inv4chi]
    have hdiff : addR (addR (mulR omega (polyCoeff z p n)) (addR (negR (polyCoeff z (z :: z :: p) n)) (mulR two (polyCoeff z (z :: p) n))))
        (negR (addR (mulR omega (polyCoeff z p n)) (negR (addR (polyCoeff z (z :: z :: p) n) (mulR two (polyCoeff z (z :: p) n)))))) =
        mulR (addR two two) (polyCoeff z (z :: p) n) := by
      rw [r_neg_add_distrib hR, r_neg_neg hR, r_add4 hR, r_add_neg hR, r_zero_add hR,
          r_add4 hR, r_neg_add hR, r_zero_add hR, r_right_distrib hR two two]
    rw [hdiff, ← r_mul_assoc hR, ← r_mul_assoc hR, r_mul_comm hR (mulR chi inv4chi) (addR two two),
        hinv, r_one_mul hR]
  -- Assemble IsLieModule for actP on Poly R z
  have hPLie : IsLieModule o addR mulR (sl2Add addR) (sl2Smul mulR) (sl2Bracket addR negR mulR)
      zP addP negP smulP actP := by
    have hact_addL : ∀ x y v, actP (sl2Add addR x y) v = addP (actP x v) (actP y v) := by
      intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ v
      induction v using Quot.ind with | _ p =>
      exact Quot.sound fun n => by
        simp only [whitActList, sl2Add, polyCoeff_add hR, polyCoeff_smul hR, r_right_distrib hR]
        rw [r_add4 hR (mulR b1 _), r_add4 hR]
    have hact_smulL : ∀ a x v, actP (sl2Smul mulR a x) v = smulP a (actP x v) := by
      intro a ⟨a1, b1, c1⟩ v
      induction v using Quot.ind with | _ p =>
      exact Quot.sound fun n => by
        simp only [whitActList, sl2Smul, polyCoeff_add hR, polyCoeff_smul hR,
          r_left_distrib hR, r_mul_assoc hR]
    have hact_addR : ∀ x u v, actP x (addP u v) = addP (actP x u) (actP x v) := by
      intro x u v
      induction u using Quot.ind with | _ p =>
      induction v using Quot.ind with | _ q =>
      exact Quot.sound fun n => by
        simp only [whitActList, whitEList, whitHList, whitFList,
          polyCoeff_add hR, polyCoeff_smul hR, polyCoeff_neg hR]
        rw [polyShiftList_add hR (negR (addR o o)) p q n, polyShiftList_add hR (addR o o) p q n,
            polyCoeff_add hR, polyCoeff_add hR]
        cases n with
        | zero =>
          simp only [polyCoeff, r_mul_zero hR, r_zero_add hR, r_add_zero hR, r_neg_zero hR,
            r_left_distrib hR, r_add4 hR]
        | succ k =>
          have hFk := polyShiftList_add hR (addR o o) p q k
          simp only [polyCoeff, hFk, polyCoeff_add hR, r_left_distrib hR, r_neg_add_distrib hR]
          cases k with
          | zero =>
            simp only [polyCoeff, r_mul_zero hR, r_zero_add hR, r_neg_zero hR]
            have hadd8 : ∀ a1 b1 a2 b2 a3 b3 a4 b4 : R,
                addR (addR a1 b1) (addR (addR a2 b2) (addR (addR a3 b3) (addR a4 b4))) =
                addR (addR a1 (addR a2 (addR a3 a4))) (addR b1 (addR b2 (addR b3 b4))) := fun a1 b1 a2 b2 a3 b3 a4 b4 => by
              rw [r_add4 hR a3 b3 a4 b4, r_add4 hR a2 b2, r_add4 hR a1 b1]
            exact hadd8 _ _ _ _ _ _ _ _
          | succ k' =>
            have hFk' := polyShiftList_add hR (addR o o) p q k'
            simp only [polyCoeff, hFk', polyCoeff_add hR, r_left_distrib hR, r_neg_add_distrib hR]
            have hadd10 : ∀ a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : R,
                addR (addR a1 b1) (addR (addR a2 b2) (addR (addR a3 b3) (addR (addR a4 b4) (addR a5 b5)))) =
                addR (addR a1 (addR a2 (addR a3 (addR a4 a5)))) (addR b1 (addR b2 (addR b3 (addR b4 b5)))) :=
              fun a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 => by
                rw [r_add4 hR a4 b4 a5 b5, r_add4 hR a3 b3, r_add4 hR a2 b2, r_add4 hR a1 b1]
            exact hadd10 _ _ _ _ _ _ _ _ _ _
    have hact_smulR : ∀ a x v, actP x (smulP a v) = smulP a (actP x v) := by
      intro a x v
      induction v using Quot.ind with | _ p =>
      exact Quot.sound fun n => by
        simp only [whitActList, whitEList, whitHList, whitFList,
          polyCoeff_add hR, polyCoeff_smul hR, polyCoeff_neg hR,
          r_left_distrib hR, r_mul_neg hR]
        rw [polyShiftList_smul hR (negR (addR o o)) a p n, polyShiftList_smul hR (addR o o) a p n,
            polyCoeff_smul hR, polyCoeff_smul hR]
        have hswap : ∀ u v w : R, mulR u (mulR v w) = mulR v (mulR u w) := fun u v w => by
          rw [← r_mul_assoc hR, r_mul_comm hR u v, r_mul_assoc hR]
        rw [hswap chi a, hswap x.1 a, hswap omega a, hswap inv4chi a, hswap x.2.2 a]
        cases n with
        | zero => simp only [polyCoeff, r_mul_zero hR]
        | succ k =>
          have hFk := polyShiftList_smul hR (addR o o) a p k
          simp only [polyCoeff, hFk, polyCoeff_smul hR, hswap (addR o o) a, hswap x.2.1 a, hswap inv4chi a, hswap x.2.2 a]
          cases k with
          | zero => simp only [polyCoeff, r_mul_zero hR]
          | succ k' =>
            have hFk' := polyShiftList_smul hR (addR o o) a p k'
            simp only [polyCoeff, hFk', polyCoeff_smul hR, hswap inv4chi a, hswap x.2.2 a]
    refine ⟨hPMod, hact_addL, hact_smulL, hact_addR, hact_smulR, ?_⟩
    -- Bracket relation by bilinearity from the 3 basis pairs (E, H, F)
    intro x y v
    induction v using Quot.ind with | _ p =>
    have hbr_basis : ∀ (u w : Sl2 R) (q : Poly R z),
        (u = sl2E z o ∨ u = sl2H z o ∨ u = sl2F z o) →
        (w = sl2E z o ∨ w = sl2H z o ∨ w = sl2F z o) →
        actP (sl2Bracket addR negR mulR u w) q = addP (actP u (actP w q)) (negP (actP w (actP u q))) := by
      intro u w q hu hw
      have htr := sl2_triple hR
      have hself : ∀ s : Sl2 R, actP (sl2Bracket addR negR mulR s s) q =
          addP (actP s (actP s q)) (negP (actP s (actP s q))) := by
        intro s
        have h0 : sl2Bracket addR negR mulR s s = sl2Zero z := (sl2_isLieAlgebra hR).2.2.2.2.2.1 s
        rw [h0, m_add_neg hPMod]
        have hz0 : sl2Zero z = sl2Smul mulR z s := by
          simp only [sl2Zero, sl2Smul, r_zero_mul hR]; rfl
        rw [hz0, hact_smulL, m_zero_smul hR hPMod]
      have hskew : ∀ s t : Sl2 R,
          actP (sl2Bracket addR negR mulR s t) q =
            addP (actP s (actP t q)) (negP (actP t (actP s q))) →
          actP (sl2Bracket addR negR mulR t s) q =
            addP (actP t (actP s q)) (negP (actP s (actP t q))) := by
        intro s t hst
        have hneg_br : sl2Bracket addR negR mulR t s = sl2Smul mulR (negR o) (sl2Bracket addR negR mulR s t) := by
          rcases s with ⟨a1, b1, c1⟩; rcases t with ⟨a2, b2, c2⟩
          simp only [sl2Bracket, sl2Smul, r_neg_mul hR, r_one_mul hR, r_neg_add_distrib hR, r_neg_neg hR]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · rw [r_mul_comm hR b2 a1, r_mul_comm hR a2 b1, r_add_comm hR (mulR a1 b2)]
          · rw [r_mul_comm hR a2 c1, r_mul_comm hR c2 a1, r_add_comm hR (mulR c1 a2)]
          · rw [r_mul_comm hR c2 b1, r_mul_comm hR b2 c1, r_add_comm hR (mulR b1 c2)]
        rw [hneg_br, hact_smulL, m_neg_smul hR hPMod, m_one_smul hPMod, hst,
            m_neg_add_distrib hPMod, m_add_comm hPMod]
        congr 1
        exact (m_neg_eq_of_add_eq_zero hPMod (m_neg_add hPMod _)).symm
      rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
      · exact hself _
      · apply hskew; induction q using Quot.ind with | _ l =>
        rw [htr.1]; exact (hact_addL (sl2E z o) (sl2E z o) (Quot.mk (PolyRel z) l)).trans (h_he l).symm
      · induction q using Quot.ind with | _ l => rw [htr.2.2]; exact (h_ef l).symm
      · induction q using Quot.ind with | _ l =>
        rw [htr.1]; exact (hact_addL (sl2E z o) (sl2E z o) (Quot.mk (PolyRel z) l)).trans (h_he l).symm
      · exact hself _
      · induction q using Quot.ind with | _ l =>
        rw [htr.2.1]
        have hneg_eq : sl2Neg negR (sl2Add addR (sl2F z o) (sl2F z o)) =
            sl2Smul mulR (negR o) (sl2Add addR (sl2F z o) (sl2F z o)) := by
          simp only [sl2Neg, sl2Smul, sl2Add, sl2F, r_neg_mul hR, r_one_mul hR]; rfl
        let ql : Poly R z := Quot.mk (PolyRel z) l
        change actP _ ql = addP (actP (sl2H z o) (actP (sl2F z o) ql)) (negP (actP (sl2F z o) (actP (sl2H z o) ql)))
        rw [hneg_eq]
        exact ((hact_smulL (negR o) _ ql).trans (m_neg_smul hR hPMod o (actP (sl2Add addR (sl2F z o) (sl2F z o)) ql))).trans
          ((congrArg negP ((m_one_smul hPMod _).trans (hact_addL (sl2F z o) (sl2F z o) ql))).trans (h_hf l).symm)
      · apply hskew; induction q using Quot.ind with | _ l => rw [htr.2.2]; exact (h_ef l).symm
      · apply hskew; induction q using Quot.ind with | _ l =>
        rw [htr.2.1]
        have hneg_eq : sl2Neg negR (sl2Add addR (sl2F z o) (sl2F z o)) =
            sl2Smul mulR (negR o) (sl2Add addR (sl2F z o) (sl2F z o)) := by
          simp only [sl2Neg, sl2Smul, sl2Add, sl2F, r_neg_mul hR, r_one_mul hR]; rfl
        let ql : Poly R z := Quot.mk (PolyRel z) l
        change actP _ ql = addP (actP (sl2H z o) (actP (sl2F z o) ql)) (negP (actP (sl2F z o) (actP (sl2H z o) ql)))
        rw [hneg_eq]
        exact ((hact_smulL (negR o) _ ql).trans (m_neg_smul hR hPMod o (actP (sl2Add addR (sl2F z o) (sl2F z o)) ql))).trans
          ((congrArg negP ((m_one_smul hPMod _).trans (hact_addL (sl2F z o) (sl2F z o) ql))).trans (h_hf l).symm)
      · exact hself _
    -- Expand x and y in the basis (E, H, F) using bilinearity of sl2Bracket and actP
    have hLA := sl2_isLieAlgebra hR
    have hbr_gen : ∀ (u w : Sl2 R) (q : Poly R z),
        (∀ b : Sl2 R, (b = sl2E z o ∨ b = sl2H z o ∨ b = sl2F z o) →
          actP (sl2Bracket addR negR mulR u b) q = addP (actP u (actP b q)) (negP (actP b (actP u q)))) →
        actP (sl2Bracket addR negR mulR u w) q = addP (actP u (actP w q)) (negP (actP w (actP u q))) := by
      intro u ⟨a, b, c⟩ q hu
      have hw : (a, b, c) = sl2Add addR (sl2Smul mulR a (sl2E z o))
          (sl2Add addR (sl2Smul mulR b (sl2H z o)) (sl2Smul mulR c (sl2F z o))) := by
        simp only [sl2E, sl2H, sl2F, sl2Add, sl2Smul, r_mul_one hR, r_mul_zero hR, r_zero_add hR, r_add_zero hR]
      rw [hw, hLA.2.2.2.1, hLA.2.2.2.1, hLA.2.2.2.2.1, hLA.2.2.2.2.1, hLA.2.2.2.2.1,
          hact_addL, hact_addL, hact_smulL, hact_smulL, hact_smulL,
          hu _ (Or.inl rfl), hu _ (Or.inr (Or.inl rfl)), hu _ (Or.inr (Or.inr rfl)),
          hact_addL, hact_addL, hact_smulL, hact_smulL, hact_smulL,
          hact_addR, hact_addR, hact_smulR, hact_smulR, hact_smulR,
          hact_addL, hact_addL, hact_smulL, hact_smulL, hact_smulL,
          m_neg_add_distrib hPMod, m_neg_add_distrib hPMod,
          m_smul_add hPMod, m_smul_add hPMod, m_smul_add hPMod]
      have hsmul_neg : ∀ r (m : Poly R z), smulP r (negP m) = negP (smulP r m) := fun r m => by
        apply m_neg_eq_of_add_eq_zero hPMod
        rw [← m_smul_add hPMod, m_add_neg hPMod, m_smul_zero hPMod]
      simp only [hsmul_neg]
      rw [m_add4 hPMod (smulP b _) _ (smulP c _), m_add4 hPMod]
    let q0 : Poly R z := Quot.mk (PolyRel z) p
    change actP (sl2Bracket addR negR mulR x y) q0 = addP (actP x (actP y q0)) (negP (actP y (actP x q0)))
    apply hbr_gen x y q0
    intro b hb
    -- Now expand x in the basis (E, H, F)
    rcases x with ⟨a1, b1, c1⟩
    have hx : (a1, b1, c1) = sl2Add addR (sl2Smul mulR a1 (sl2E z o))
        (sl2Add addR (sl2Smul mulR b1 (sl2H z o)) (sl2Smul mulR c1 (sl2F z o))) := by
      simp only [sl2E, sl2H, sl2F, sl2Add, sl2Smul, r_mul_one hR, r_mul_zero hR, r_zero_add hR, r_add_zero hR]
    rw [hx, hLA.2.1, hLA.2.1, hLA.2.2.1, hLA.2.2.1, hLA.2.2.1]
    simp only [hact_addL, hact_smulL, hact_addR, hact_smulR,
      hbr_basis _ _ _ (Or.inl rfl) hb, hbr_basis _ _ _ (Or.inr (Or.inl rfl)) hb,
      hbr_basis _ _ _ (Or.inr (Or.inr rfl)) hb,
      m_neg_add_distrib hPMod, m_smul_add hPMod]
    have hsmul_neg : ∀ r (m : Poly R z), smulP r (negP m) = negP (smulP r m) := fun r m => by
      apply m_neg_eq_of_add_eq_zero hPMod
      rw [← m_smul_add hPMod, m_add_neg hPMod, m_smul_zero hPMod]
    simp only [hsmul_neg]
    have h_inner := m_add4 hPMod
      (smulP b1 (actP (sl2H z o) (actP b q0))) (negP (smulP b1 (actP b (actP (sl2H z o) q0))))
      (smulP c1 (actP (sl2F z o) (actP b q0))) (negP (smulP c1 (actP b (actP (sl2F z o) q0))))
    have h_outer := m_add4 hPMod
      (smulP a1 (actP (sl2E z o) (actP b q0))) (negP (smulP a1 (actP b (actP (sl2E z o) q0))))
      (addP (smulP b1 (actP (sl2H z o) (actP b q0))) (smulP c1 (actP (sl2F z o) (actP b q0))))
      (addP (negP (smulP b1 (actP b (actP (sl2H z o) q0)))) (negP (smulP c1 (actP b (actP (sl2F z o) q0)))))
    exact (congrArg (addP (addP (smulP a1 (actP (sl2E z o) (actP b q0))) (negP (smulP a1 (actP b (actP (sl2E z o) q0)))))) h_inner).trans h_outer
  -- Useful non-vanishing facts: chi ≠ z and negTwo ≠ z
  have hchi_ne : chi ≠ z := fun h => by
    rw [h, r_zero_mul hR, r_mul_zero hR] at hinv
    exact hD.2.1 hinv.symm
  have hnegTwo_ne : negTwo ≠ z := fun h => by
    have h2 : two = z := by rw [← r_neg_neg hR two]; exact (congrArg negR h).trans (r_neg_zero hR)
    have hnat2 : natMul z addR 2 o = two := by simp only [natMul, r_zero_add hR, two]
    exact hchar 2 (by omega) (hnat2.trans h2)
  refine ⟨zP, addP, negP, smulP, actP, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    hPLie, hcas, ?_, ?_⟩
  · -- Matching character: Wh_chi ↔ constant polynomial
    intro chiMap hchiMap hcharMap p
    induction p using Quot.ind with | _ l =>
    constructor
    · intro hwhit
      have he := hwhit (sl2E z o) ⟨rfl, rfl⟩
      rw [hchiMap, hactE] at he
      have hrel := hquot_eq _ _ he
      -- Show ∀ k ≥ 1, polyCoeff z l k = z
      have hconst : ∀ k, 0 < k → polyCoeff z l k = z := by
        intro k hk
        by_cases hne : PolyRel z l []
        · exact hne k
        · rcases exists_top_deg l hne with ⟨d, hd_ne, hd_gt⟩
          cases d with
          | zero => exact hd_gt k hk
          | succ d' =>
            exfalso
            have hdeg := (polyCoeff_shift_deg hR negTwo l (d' + 1) hd_gt).2.2 d' rfl
            have hrel_d' := hrel d'
            simp only [whitEList, polyCoeff_smul hR] at hrel_d'
            have hshift_eq : polyCoeff z (polyShiftList z addR mulR negTwo l) d' = polyCoeff z l d' := by
              have hsub : mulR chi (addR (polyCoeff z (polyShiftList z addR mulR negTwo l) d') (negR (polyCoeff z l d'))) = z := by
                rw [r_left_distrib hR, r_mul_neg hR, hrel_d', r_add_neg hR]
              rcases hD.2.2 _ _ hsub with h0 | h1
              · exact False.elim (hchi_ne h0)
              · exact (r_sub_eq_zero_iff hR _ _).mp h1
            rw [hdeg] at hshift_eq
            have hterm0 : mulR (natMul z addR (d' + 1) o) (mulR negTwo (polyCoeff z l (d' + 1))) = z := by
              have := r_add_left_cancel hR (hshift_eq.trans (r_add_zero hR _).symm)
              exact this
            rcases hD.2.2 _ _ hterm0 with h1 | h2
            · exact hchar (d' + 1) (Nat.zero_lt_succ d') h1
            · rcases hD.2.2 _ _ h2 with h3 | h4
              · exact hnegTwo_ne h3
              · exact hd_ne h4
      refine ⟨polyCoeff z l 0, Quot.sound fun n => ?_⟩
      cases n with
      | zero => rfl
      | succ k => exact hconst (k + 1) (Nat.zero_lt_succ k)
    · rintro ⟨a, ha⟩
      rw [ha]
      intro ⟨x1, x2, x3⟩ ⟨hx2, hx3⟩
      dsimp at hx2 hx3
      rw [hx2, hx3]
      have hx_eq : (x1, z, z) = sl2Smul mulR x1 (sl2E z o) := by
        simp only [sl2Smul, sl2E, r_mul_one hR, r_mul_zero hR]
      rw [hx_eq, hcharMap.2.1 x1 (sl2E z o) ⟨rfl, rfl⟩, hchiMap]
      have h1 : actP (sl2Smul mulR x1 (sl2E z o)) (Quot.mk (PolyRel z) [a]) =
          smulP x1 (actP (sl2E z o) (Quot.mk (PolyRel z) [a])) :=
        hPLie.2.2.1 x1 (sl2E z o) (Quot.mk (PolyRel z) [a])
      have h2 : smulP (mulR x1 chi) (Quot.mk (PolyRel z) [a]) =
          smulP x1 (smulP chi (Quot.mk (PolyRel z) [a])) :=
        m_mul_smul hPMod x1 chi (Quot.mk (PolyRel z) [a])
      rw [h1, h2, hactE]
      apply Quot.sound
      intro n
      simp only [whitEList, polyShiftList, polyAddList, polySmulList]
      cases n with
      | zero => simp only [polyCoeff, r_add_zero hR]
      | succ k => simp only [polyCoeff]
  · -- Mismatched character: Wh_eta = {0}
    intro etaMap heta_ne _ p hwhit
    induction p using Quot.ind with | _ l =>
    have he := hwhit (sl2E z o) ⟨rfl, rfl⟩
    rw [hactE] at he
    have hrel := hquot_eq _ _ he
    by_cases hne : PolyRel z l []
    · exact Quot.sound hne
    · exfalso
      rcases exists_top_deg l hne with ⟨d, hd_ne, hd_gt⟩
      have htop := (polyCoeff_shift_deg hR (negR (addR o o)) l d hd_gt).2.1
      have hrel_d := hrel d
      simp only [whitEList, polyCoeff_smul hR, htop] at hrel_d
      have hsub : mulR (addR (etaMap (sl2E z o)) (negR chi)) (polyCoeff z l d) = z := by
        rw [r_right_distrib hR, r_neg_mul hR, ← hrel_d, r_add_neg hR]
      rcases hD.2.2 _ _ hsub with h0 | h1
      · exact heta_ne ((r_sub_eq_zero_iff hR _ _).mp h0)
      · exact hd_ne h1

end OMA.P_mo_61977

theorem OMA.solution : type_of% @OMA.S_mo_61977.main :=
  ⟨OMA.P_mo_61977.part1, OMA.P_mo_61977.part2, OMA.P_mo_61977.part3⟩
