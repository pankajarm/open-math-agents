import OMAStatements.S_mo_63484

open OMA.S_mo_63484

/-! ### Basic `SymplecticModule` abelian group & bilinear form helpers -/

private lemma sm_add_zero (V : SymplecticModule) (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

private lemma sm_neg_add (V : SymplecticModule) (x : V.Carrier) : V.add (V.neg x) x = V.zero := by
  rw [V.add_comm, V.add_neg]

private lemma sm_neg_zero (V : SymplecticModule) : V.neg V.zero = V.zero := by
  have h := V.add_neg V.zero
  rwa [V.zero_add] at h

private lemma sm_neg_neg (V : SymplecticModule) (x : V.Carrier) : V.neg (V.neg x) = x := by
  have h1 : V.add (V.neg (V.neg x)) (V.add (V.neg x) x) = V.add (V.neg (V.neg x)) V.zero := by
    rw [sm_neg_add]
  rw [sm_add_zero, ← V.add_assoc, sm_neg_add, V.zero_add] at h1
  exact h1.symm

private lemma sm_neg_add_distrib (V : SymplecticModule) (x y : V.Carrier) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  have h : V.add (V.add x y) (V.add (V.neg x) (V.neg y)) = V.zero := by
    rw [V.add_assoc, ← V.add_assoc y (V.neg x) (V.neg y), V.add_comm y (V.neg x),
      V.add_assoc (V.neg x) y (V.neg y), V.add_neg, sm_add_zero, V.add_neg]
  have h2 : V.add (V.neg (V.add x y)) (V.add (V.add x y) (V.add (V.neg x) (V.neg y))) =
      V.add (V.neg (V.add x y)) V.zero := congrArg (V.add (V.neg (V.add x y))) h
  rw [← V.add_assoc, sm_neg_add, V.zero_add, sm_add_zero] at h2
  exact h2.symm

private lemma sm_omega_zero_right (V : SymplecticModule) (x : V.Carrier) :
    V.omega x V.zero = 0 := by
  have h := V.omega_add_right x V.zero V.zero
  rw [V.zero_add] at h
  omega

private lemma sm_omega_sub_right (V : SymplecticModule) (x y z : V.Carrier) :
    V.omega x (smSub V y z) = V.omega x y - V.omega x z := by
  unfold smSub
  rw [V.omega_add_right, V.omega_neg_right]
  omega

private lemma sm_omega_sub_left (V : SymplecticModule) (x y z : V.Carrier) :
    V.omega (smSub V x y) z = V.omega x z - V.omega y z := by
  unfold smSub
  rw [V.omega_add_left, V.omega_neg_left]
  omega

private lemma auto_map_zero {V : SymplecticModule} (A : SymplecticAuto V) :
    A.toFun V.zero = V.zero := by
  have h := A.map_add V.zero V.zero
  rw [V.zero_add] at h
  have h2 := congrArg (V.add (V.neg (A.toFun V.zero))) h
  rw [sm_neg_add, ← V.add_assoc, sm_neg_add, V.zero_add] at h2
  exact h2.symm

private lemma auto_map_neg {V : SymplecticModule} (A : SymplecticAuto V) (x : V.Carrier) :
    A.toFun (V.neg x) = V.neg (A.toFun x) := by
  have h := A.map_add x (V.neg x)
  rw [V.add_neg, auto_map_zero] at h
  have h2 := congrArg (V.add (V.neg (A.toFun x))) h
  rw [sm_add_zero, ← V.add_assoc, sm_neg_add, V.zero_add] at h2
  exact h2.symm

private lemma auto_inv_map_omega {V : SymplecticModule} (A : SymplecticAuto V) (x y : V.Carrier) :
    V.omega (A.invFun x) (A.invFun y) = V.omega x y :=
  (autoInv A).map_omega x y

private lemma kernel_add_eq {V : SymplecticModule} {A B : SymplecticAuto V}
    {u : V.Carrier × V.Carrier} (hu : InMeyerKernel A B u) :
    V.add u.1 u.2 = V.add (A.invFun u.1) (B.toFun u.2) := by
  unfold InMeyerKernel smSub at hu
  have h1 : V.add (V.add (V.add (A.invFun u.1) (V.neg u.1)) (V.add (B.toFun u.2) (V.neg u.2)))
      (V.add u.1 u.2) = V.add V.zero (V.add u.1 u.2) :=
    congrArg (fun z => V.add z (V.add u.1 u.2)) hu
  rw [V.zero_add] at h1
  have h2 : V.add (V.add (V.add (A.invFun u.1) (V.neg u.1)) (V.add (B.toFun u.2) (V.neg u.2)))
      (V.add u.1 u.2) = V.add (A.invFun u.1) (B.toFun u.2) := by
    calc V.add (V.add (V.add (A.invFun u.1) (V.neg u.1)) (V.add (B.toFun u.2) (V.neg u.2))) (V.add u.1 u.2)
        = V.add (V.add (V.add (A.invFun u.1) (V.neg u.1)) u.1)
            (V.add (V.add (B.toFun u.2) (V.neg u.2)) u.2) := by
          rw [V.add_assoc, ← V.add_assoc (V.add (B.toFun u.2) (V.neg u.2)) u.1 u.2,
              V.add_comm (V.add (B.toFun u.2) (V.neg u.2)) u.1,
              V.add_assoc u.1 (V.add (B.toFun u.2) (V.neg u.2)) u.2,
              ← V.add_assoc (V.add (A.invFun u.1) (V.neg u.1)) u.1 _]
      _ = V.add (A.invFun u.1) (B.toFun u.2) := by
          rw [V.add_assoc (A.invFun u.1), sm_neg_add, sm_add_zero,
              V.add_assoc (B.toFun u.2), sm_neg_add, sm_add_zero]
  rw [h2] at h1
  exact h1.symm

private lemma kernel_sub_eq {V : SymplecticModule} {A B : SymplecticAuto V}
    {u : V.Carrier × V.Carrier} (hu : InMeyerKernel A B u) :
    smSub V u.1 (A.invFun u.1) = smSub V (B.toFun u.2) u.2 := by
  simp only [InMeyerKernel, smSub] at hu ⊢
  have h1 : V.add (V.add u.1 (V.neg (A.invFun u.1)))
      (V.add (V.add (A.invFun u.1) (V.neg u.1)) (V.add (B.toFun u.2) (V.neg u.2))) =
      V.add (V.add u.1 (V.neg (A.invFun u.1))) V.zero :=
    congrArg (V.add (V.add u.1 (V.neg (A.invFun u.1)))) hu
  rw [sm_add_zero, ← V.add_assoc] at h1
  have hcancel : V.add (V.add u.1 (V.neg (A.invFun u.1))) (V.add (A.invFun u.1) (V.neg u.1)) = V.zero := by
    rw [V.add_assoc, ← V.add_assoc (V.neg (A.invFun u.1)) (A.invFun u.1) (V.neg u.1),
        sm_neg_add, V.zero_add, V.add_neg]
  rw [hcancel, V.zero_add] at h1
  exact h1.symm

private lemma kernel_omega_B {V : SymplecticModule} {A B : SymplecticAuto V}
    {v : V.Carrier × V.Carrier} (hv : InMeyerKernel A B v) (z : V.Carrier) :
    V.omega z (B.toFun v.2) = V.omega z (V.add v.1 v.2) - V.omega z (A.invFun v.1) := by
  have h := congrArg (V.omega z) (kernel_add_eq hv)
  rw [V.omega_add_right z (A.invFun v.1) (B.toFun v.2)] at h
  omega

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_63484.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Symmetry of meyerForm on K(A, B)
    intro V A B u v hu hv
    unfold meyerForm
    rw [sm_omega_sub_right, sm_omega_sub_right]
    have h1 : V.omega (V.add u.1 u.2) (B.toFun v.2) =
        V.omega (A.invFun u.1) (B.toFun v.2) + V.omega u.2 v.2 := by
      rw [kernel_add_eq hu, V.omega_add_left, B.map_omega]
    have h2 : V.omega (A.invFun u.1) (B.toFun v.2) =
        V.omega (A.invFun u.1) (V.add v.1 v.2) - V.omega u.1 v.1 := by
      rw [kernel_omega_B hv, auto_inv_map_omega]
    have h3 : V.omega (smSub V u.1 (A.invFun u.1)) (V.add v.1 v.2) =
        V.omega (smSub V (B.toFun u.2) u.2) (V.add v.1 v.2) := by
      rw [kernel_sub_eq hu]
    rw [sm_omega_sub_left, sm_omega_sub_left] at h3
    have h4 : V.omega (V.add u.1 u.2) v.2 = V.omega u.1 v.2 + V.omega u.2 v.2 :=
      V.omega_add_left _ _ _
    have h5 : V.omega u.1 (V.add v.1 v.2) = V.omega u.1 v.1 + V.omega u.1 v.2 :=
      V.omega_add_right _ _ _
    have hskew1 := V.omega_skew (B.toFun u.2) (V.add v.1 v.2)
    have hskew2 := V.omega_skew u.2 (V.add v.1 v.2)
    omega
  · -- Part 2: Bi-additivity
    intro V B u₁ u₂ v₁ v₂
    constructor
    · unfold meyerForm
      have hrearr : V.add (V.add u₁.1 u₂.1) (V.add u₁.2 u₂.2) =
          V.add (V.add u₁.1 u₁.2) (V.add u₂.1 u₂.2) := by
        rw [V.add_assoc, ← V.add_assoc u₂.1 u₁.2 u₂.2, V.add_comm u₂.1 u₁.2,
            V.add_assoc u₁.2 u₂.1 u₂.2, ← V.add_assoc u₁.1 u₁.2]
      rw [hrearr, V.omega_add_left]
    · unfold meyerForm
      rw [sm_omega_sub_right, sm_omega_sub_right, sm_omega_sub_right,
          B.map_add, V.omega_add_right, V.omega_add_right]
      omega
  · -- Part 3: Conjugation invariance
    intro V P A B u v hu
    constructor
    · simp only [InMeyerKernel, autoConj, autoComp, autoInv, smSub] at hu ⊢
      rw [P.left_inv, P.left_inv]
      have h1 : V.add (P.toFun (A.invFun u.1)) (V.neg (P.toFun u.1)) =
          P.toFun (V.add (A.invFun u.1) (V.neg u.1)) := by
        rw [P.map_add, auto_map_neg]
      have h2 : V.add (P.toFun (B.toFun u.2)) (V.neg (P.toFun u.2)) =
          P.toFun (V.add (B.toFun u.2) (V.neg u.2)) := by
        rw [P.map_add, auto_map_neg]
      rw [h1, h2, ← P.map_add, hu, auto_map_zero]
    · unfold meyerForm autoConj autoComp autoInv smSub
      dsimp only
      rw [P.left_inv, ← P.map_add, ← auto_map_neg, ← P.map_add, P.map_omega]
  · -- Part 4: Inversion skew-symmetry
    intro V A B u v hu hv
    constructor
    · simp only [InMeyerKernel, autoInv] at hu ⊢
      rw [V.add_comm]
      exact hu
    · unfold meyerForm autoInv
      dsimp only
      rw [V.add_comm u.2 u.1, sm_omega_sub_right, sm_omega_sub_right]
      have h := congrArg (V.omega (V.add u.1 u.2)) (kernel_sub_eq hv)
      rw [sm_omega_sub_right, sm_omega_sub_right] at h
      omega
  · -- Part 5: Vanishing for A = I, B = I, B = A⁻¹
    intro V A B u v
    refine ⟨?_, ?_, ?_⟩
    · intro hv
      unfold InMeyerKernel autoId smSub at hv
      dsimp only at hv
      rw [V.add_neg, V.zero_add] at hv
      have hneg : V.add v.2 (V.neg (B.toFun v.2)) = V.zero := by
        have h := congrArg V.neg hv
        rw [sm_neg_add_distrib, sm_neg_neg, sm_neg_zero, V.add_comm] at h
        exact h
      unfold meyerForm smSub
      rw [hneg, sm_omega_zero_right]
    · unfold meyerForm autoId smSub
      dsimp only
      rw [V.add_neg, sm_omega_zero_right]
    · intro hu
      have hfix : A.invFun (V.add u.1 u.2) = V.add u.1 u.2 := by
        have h := kernel_add_eq hu
        unfold autoInv at h
        dsimp only at h
        rw [← A.inv_map_add] at h
        exact h.symm
      unfold meyerForm autoInv
      dsimp only
      rw [sm_omega_sub_right]
      have h2 := auto_inv_map_omega A (V.add u.1 u.2) v.2
      rw [hfix] at h2
      omega
  · -- Part 6: Direct sum additivity
    intro V₁ V₂ B₁ B₂ x₁ y₁ x₂ y₂ x₁' y₁' x₂' y₂'
    rfl
