import OMAStatements.S_mo_104127

open OMA.S_mo_104127

namespace OMA.S_mo_104127.Proof

/-! ### Basic lemmas for `GrpStruct` and `AbGrpStruct` -/

private lemma ab_mul_one {Ac : Type} (A : AbGrpStruct Ac) (a : Ac) : A.mul a A.one = a := by
  rw [A.mul_comm, A.one_mul]

private lemma ab_mul_inv_cancel {Ac : Type} (A : AbGrpStruct Ac) (a : Ac) :
    A.mul a (A.inv a) = A.one := by
  rw [A.mul_comm, A.inv_mul_cancel]

private lemma ab_inv_one {Ac : Type} (A : AbGrpStruct Ac) : A.inv A.one = A.one := by
  have h := A.inv_mul_cancel A.one
  rwa [ab_mul_one] at h

private lemma ab_inv_inv {Ac : Type} (A : AbGrpStruct Ac) (a : Ac) : A.inv (A.inv a) = a := by
  calc A.inv (A.inv a) = A.mul (A.inv (A.inv a)) A.one := (ab_mul_one A _).symm
    _ = A.mul (A.inv (A.inv a)) (A.mul (A.inv a) a) := by rw [A.inv_mul_cancel]
    _ = A.mul (A.mul (A.inv (A.inv a)) (A.inv a)) a := (A.mul_assoc _ _ _).symm
    _ = A.mul A.one a := by rw [A.inv_mul_cancel]
    _ = a := A.one_mul a

private lemma ab_inv_mul {Ac : Type} (A : AbGrpStruct Ac) (a b : Ac) :
    A.inv (A.mul a b) = A.mul (A.inv a) (A.inv b) := by
  have h : A.mul (A.mul (A.inv a) (A.inv b)) (A.mul a b) = A.one := by
    calc A.mul (A.mul (A.inv a) (A.inv b)) (A.mul a b)
        = A.mul (A.inv a) (A.mul (A.inv b) (A.mul a b)) := A.mul_assoc _ _ _
      _ = A.mul (A.inv a) (A.mul (A.inv b) (A.mul b a)) := by rw [A.mul_comm a b]
      _ = A.mul (A.inv a) (A.mul (A.mul (A.inv b) b) a) := by rw [A.mul_assoc]
      _ = A.mul (A.inv a) (A.mul A.one a) := by rw [A.inv_mul_cancel]
      _ = A.mul (A.inv a) a := by rw [A.one_mul]
      _ = A.one := A.inv_mul_cancel a
  calc A.inv (A.mul a b)
      = A.mul A.one (A.inv (A.mul a b)) := (A.one_mul _).symm
    _ = A.mul (A.mul (A.mul (A.inv a) (A.inv b)) (A.mul a b)) (A.inv (A.mul a b)) := by rw [h]
    _ = A.mul (A.mul (A.inv a) (A.inv b)) (A.mul (A.mul a b) (A.inv (A.mul a b))) := A.mul_assoc _ _ _
    _ = A.mul (A.mul (A.inv a) (A.inv b)) A.one := by rw [ab_mul_inv_cancel]
    _ = A.mul (A.inv a) (A.inv b) := ab_mul_one A _

private lemma ab_eq_of_mul_inv_eq_one {Ac : Type} (A : AbGrpStruct Ac) {a b : Ac}
    (h : A.mul a (A.inv b) = A.one) : a = b := by
  calc a = A.mul a A.one := (ab_mul_one A a).symm
    _ = A.mul a (A.mul (A.inv b) b) := by rw [A.inv_mul_cancel]
    _ = A.mul (A.mul a (A.inv b)) b := (A.mul_assoc _ _ _).symm
    _ = A.mul A.one b := by rw [h]
    _ = b := A.one_mul b

private lemma ab_mul_four_swap {Ac : Type} (A : AbGrpStruct Ac) (a b c d : Ac) :
    A.mul (A.mul a b) (A.mul c d) = A.mul (A.mul a c) (A.mul b d) := by
  calc A.mul (A.mul a b) (A.mul c d)
      = A.mul a (A.mul b (A.mul c d)) := A.mul_assoc _ _ _
    _ = A.mul a (A.mul (A.mul b c) d) := by rw [A.mul_assoc]
    _ = A.mul a (A.mul (A.mul c b) d) := by rw [A.mul_comm b c]
    _ = A.mul a (A.mul c (A.mul b d)) := by rw [A.mul_assoc]
    _ = A.mul (A.mul a c) (A.mul b d) := (A.mul_assoc _ _ _).symm

private lemma grp_hom_map_one {Hc Qc : Type} {H : GrpStruct Hc} {Q : GrpStruct Qc}
    (φ : GrpHom H Q) : φ.toFun H.one = Q.one := by
  have h1 : φ.toFun H.one = Q.mul (φ.toFun H.one) (φ.toFun H.one) := by
    have := φ.map_mul H.one H.one
    rwa [H.one_mul] at this
  calc φ.toFun H.one
      = Q.mul (Q.inv (φ.toFun H.one)) (Q.mul (φ.toFun H.one) (φ.toFun H.one)) := by
        rw [← Q.mul_assoc, Q.inv_mul_cancel, Q.one_mul]
    _ = Q.mul (Q.inv (φ.toFun H.one)) (φ.toFun H.one) := by rw [← h1]
    _ = Q.one := Q.inv_mul_cancel _

/-! ### Operations on `NormCocycle3` and `NormCochain2` -/

private def cocycleOne {Qc Ac : Type} (Q : GrpStruct Qc) (A : AbGrpStruct Ac) :
    NormCocycle3 Q A where
  f _ _ _ := A.one
  norm1 _ _ := rfl
  norm2 _ _ := rfl
  norm3 _ _ := rfl
  cocycle _ _ _ _ := by simp [A.one_mul]

private def cocycleMul {Qc Ac : Type} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}
    (ω₁ ω₂ : NormCocycle3 Q A) : NormCocycle3 Q A where
  f x y z := A.mul (ω₁.f x y z) (ω₂.f x y z)
  norm1 y z := by rw [ω₁.norm1, ω₂.norm1, A.one_mul]
  norm2 x z := by rw [ω₁.norm2, ω₂.norm2, A.one_mul]
  norm3 x y := by rw [ω₁.norm3, ω₂.norm3, A.one_mul]
  cocycle x y z w := by
    rw [ab_mul_four_swap A (ω₁.f y z w), ab_mul_four_swap A (A.mul (ω₁.f y z w) _),
      ω₁.cocycle, ω₂.cocycle, ab_mul_four_swap A]

private def cocycleInv {Qc Ac : Type} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}
    (ω : NormCocycle3 Q A) : NormCocycle3 Q A where
  f x y z := A.inv (ω.f x y z)
  norm1 y z := by rw [ω.norm1, ab_inv_one]
  norm2 x z := by rw [ω.norm2, ab_inv_one]
  norm3 x y := by rw [ω.norm3, ab_inv_one]
  cocycle x y z w := by
    rw [← ab_inv_mul, ← ab_inv_mul, ← ab_inv_mul, ω.cocycle]

private def cochainOne {Qc Ac : Type} (Q : GrpStruct Qc) (A : AbGrpStruct Ac) :
    NormCochain2 Q A where
  g _ _ := A.one
  norm1 _ := rfl
  norm2 _ := rfl

private def cochainMul {Qc Ac : Type} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}
    (η₁ η₂ : NormCochain2 Q A) : NormCochain2 Q A where
  g x y := A.mul (η₁.g x y) (η₂.g x y)
  norm1 y := by rw [η₁.norm1, η₂.norm1, A.one_mul]
  norm2 x := by rw [η₁.norm2, η₂.norm2, A.one_mul]

private def cochainInv {Qc Ac : Type} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}
    (η : NormCochain2 Q A) : NormCochain2 Q A where
  g x y := A.inv (η.g x y)
  norm1 y := by rw [η.norm1, ab_inv_one]
  norm2 x := by rw [η.norm2, ab_inv_one]

private lemma coboundary3_one {Qc Ac : Type} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}
    (x y z : Qc) : coboundary3 (cochainOne Q A) x y z = A.one := by
  simp only [coboundary3, cochainOne, ab_inv_one, A.one_mul]

private lemma coboundary3_mul {Qc Ac : Type} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}
    (η₁ η₂ : NormCochain2 Q A) (x y z : Qc) :
    coboundary3 (cochainMul η₁ η₂) x y z =
      A.mul (coboundary3 η₁ x y z) (coboundary3 η₂ x y z) := by
  simp only [coboundary3, cochainMul, ab_inv_mul]
  rw [ab_mul_four_swap A (η₁.g y z), ab_mul_four_swap A (η₁.g x (Q.mul y z)),
    ab_mul_four_swap A]

private lemma coboundary3_inv {Qc Ac : Type} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}
    (η : NormCochain2 Q A) (x y z : Qc) :
    coboundary3 (cochainInv η) x y z = A.inv (coboundary3 η x y z) := by
  simp only [coboundary3, cochainInv, ab_inv_mul]

private lemma h3Rel_mul_left {Qc Ac : Type} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}
    {ω₁ ω₂ : NormCocycle3 Q A} (ω₃ : NormCocycle3 Q A) (h : H3Rel Q A ω₁ ω₂) :
    H3Rel Q A (cocycleMul ω₁ ω₃) (cocycleMul ω₂ ω₃) := by
  rcases h with ⟨η, hη⟩
  refine ⟨η, fun x y z => ?_⟩
  simp only [cocycleMul, ab_inv_mul]
  rw [ab_mul_four_swap A, ab_mul_inv_cancel, ab_mul_one, hη]

private lemma h3Rel_mul_right {Qc Ac : Type} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}
    (ω₁ : NormCocycle3 Q A) {ω₂ ω₃ : NormCocycle3 Q A} (h : H3Rel Q A ω₂ ω₃) :
    H3Rel Q A (cocycleMul ω₁ ω₂) (cocycleMul ω₁ ω₃) := by
  rcases h with ⟨η, hη⟩
  refine ⟨η, fun x y z => ?_⟩
  simp only [cocycleMul, ab_inv_mul]
  rw [ab_mul_four_swap A, ab_mul_inv_cancel, A.one_mul, hη]

private lemma h3Rel_inv {Qc Ac : Type} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}
    {ω₁ ω₂ : NormCocycle3 Q A} (h : H3Rel Q A ω₁ ω₂) :
    H3Rel Q A (cocycleInv ω₁) (cocycleInv ω₂) := by
  rcases h with ⟨η, hη⟩
  refine ⟨cochainInv η, fun x y z => ?_⟩
  simp only [cocycleInv, coboundary3_inv]
  rw [← ab_inv_mul, hη]

private lemma h3_mk_eq_of_pointwise {Qc Ac : Type} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}
    {ω₁ ω₂ : NormCocycle3 Q A} (h : ∀ x y z, ω₁.f x y z = ω₂.f x y z) :
    Quot.mk (H3Rel Q A) ω₁ = Quot.mk (H3Rel Q A) ω₂ := by
  apply Quot.sound
  refine ⟨cochainOne Q A, fun x y z => ?_⟩
  rw [h, ab_mul_inv_cancel, coboundary3_one]

/-! ### Abelian group structure on `H3 Q A` -/

private def h3Grp {Qc Ac : Type} (Q : GrpStruct Qc) (A : AbGrpStruct Ac) :
    AbGrpStruct (H3 Q A) where
  mul := Quot.lift
    (fun ω₁ => Quot.lift
      (fun ω₂ => Quot.mk (H3Rel Q A) (cocycleMul ω₁ ω₂))
      (fun _ _ h => Quot.sound (h3Rel_mul_right ω₁ h)))
    (fun _ _ h => funext fun c => Quot.inductionOn c (fun ω₃ => Quot.sound (h3Rel_mul_left ω₃ h)))
  one := Quot.mk (H3Rel Q A) (cocycleOne Q A)
  inv := Quot.lift
    (fun ω => Quot.mk (H3Rel Q A) (cocycleInv ω))
    (fun _ _ h => Quot.sound (h3Rel_inv h))
  mul_assoc := fun a b c =>
    Quot.inductionOn a fun _ => Quot.inductionOn b fun _ => Quot.inductionOn c fun _ =>
      h3_mk_eq_of_pointwise (fun _ _ _ => A.mul_assoc _ _ _)
  one_mul := fun a =>
    Quot.inductionOn a fun _ => h3_mk_eq_of_pointwise (fun _ _ _ => A.one_mul _)
  mul_comm := fun a b =>
    Quot.inductionOn a fun _ => Quot.inductionOn b fun _ =>
      h3_mk_eq_of_pointwise (fun _ _ _ => A.mul_comm _ _)
  inv_mul_cancel := fun a =>
    Quot.inductionOn a fun _ => h3_mk_eq_of_pointwise (fun _ _ _ => A.inv_mul_cancel _)

/-! ### Pullback homomorphism -/

private def cocyclePullback {Hc Qc Ac : Type} {H : GrpStruct Hc} {Q : GrpStruct Qc}
    {A : AbGrpStruct Ac} (φ : GrpHom H Q) (ω : NormCocycle3 Q A) : NormCocycle3 H A where
  f x y z := ω.f (φ.toFun x) (φ.toFun y) (φ.toFun z)
  norm1 y z := by rw [grp_hom_map_one, ω.norm1]
  norm2 x z := by rw [grp_hom_map_one, ω.norm2]
  norm3 x y := by rw [grp_hom_map_one, ω.norm3]
  cocycle x y z w := by
    simp only [φ.map_mul]
    exact ω.cocycle (φ.toFun x) (φ.toFun y) (φ.toFun z) (φ.toFun w)

private def h3Pullback {Hc Qc Ac : Type} {H : GrpStruct Hc} {Q : GrpStruct Qc}
    {A : AbGrpStruct Ac} (φ : GrpHom H Q) : AbHom (h3Grp Q A) (h3Grp H A) where
  toFun := Quot.lift
    (fun ω => Quot.mk (H3Rel H A) (cocyclePullback φ ω))
    (fun ω₁ ω₂ ⟨η, hη⟩ => by
      apply Quot.sound
      let η' : NormCochain2 H A :=
        { g := fun x y => η.g (φ.toFun x) (φ.toFun y)
          norm1 := fun y => by rw [grp_hom_map_one, η.norm1]
          norm2 := fun x => by rw [grp_hom_map_one, η.norm2] }
      refine ⟨η', fun x y z => ?_⟩
      simp only [cocyclePullback, coboundary3, η', φ.map_mul]
      exact hη (φ.toFun x) (φ.toFun y) (φ.toFun z))
  map_mul := fun a b =>
    Quot.inductionOn a fun _ => Quot.inductionOn b fun _ =>
      h3_mk_eq_of_pointwise (fun _ _ _ => rfl)

/-! ### Conjugacy invariance of `h3Pullback` -/

/-- The explicit 2-cochain homotopy `η_g(x, y) = ω(c x, c y, g) · ω(c x, g, y)⁻¹ · ω(g, x, y)`
    proving `ω` and `Ad_g^* ω` are cohomologous in `H³(Q, A)`. -/
private lemma conj_pullback_eq {Hc Qc Ac : Type} {H : GrpStruct Hc} {Q : GrpStruct Qc}
    {A : AbGrpStruct Ac} (φ ψ : GrpHom H Q) (g : Qc)
    (hconj : ∀ h : Hc, ψ.toFun h = Q.mul (Q.mul g (φ.toFun h)) (Q.inv g))
    (c : H3 Q A) : (h3Pullback φ).toFun c = (h3Pullback ψ).toFun c := by
  refine Quot.inductionOn c fun ω => ?_
  apply Quot.sound
  let η : NormCochain2 H A :=
    { g := fun x y =>
        A.mul (A.mul (ω.f (ψ.toFun x) (ψ.toFun y) g) (A.inv (ω.f (ψ.toFun x) g (φ.toFun y))))
              (ω.f g (φ.toFun x) (φ.toFun y))
      norm1 := fun y => by
        rw [grp_hom_map_one ψ, grp_hom_map_one φ, ω.norm1, ω.norm1, ω.norm2,
          ab_inv_one, A.one_mul, A.one_mul]
      norm2 := fun x => by
        rw [grp_hom_map_one ψ, grp_hom_map_one φ, ω.norm2, ω.norm3, ω.norm3,
          ab_inv_one, A.one_mul, A.one_mul] }
  refine ⟨η, fun x y z => ?_⟩
  -- Abbreviate images under φ and ψ.
  let fx := φ.toFun x
  let fy := φ.toFun y
  let fz := φ.toFun z
  let px := ψ.toFun x
  let py := ψ.toFun y
  let pz := ψ.toFun z
  have hpxg : Q.mul px g = Q.mul g fx := by
    dsimp only [px, fx]; rw [hconj x, Q.mul_assoc, Q.inv_mul_cancel, Q.mul_one]
  have hpyg : Q.mul py g = Q.mul g fy := by
    dsimp only [py, fy]; rw [hconj y, Q.mul_assoc, Q.inv_mul_cancel, Q.mul_one]
  have hpzg : Q.mul pz g = Q.mul g fz := by
    dsimp only [pz, fz]; rw [hconj z, Q.mul_assoc, Q.inv_mul_cancel, Q.mul_one]
  -- Four 3-cocycle pentagon identities:
  have e1 := ω.cocycle px py pz g
  have e2 := ω.cocycle px py g fz
  have e3 := ω.cocycle px g fy fz
  have e4 := ω.cocycle g fx fy fz
  rw [hpzg] at e1
  rw [hpyg] at e2
  rw [hpxg] at e3
  -- From e1, e2, e3, e4, deduce the coboundary identity in the abelian group A.
  -- Name the 14 terms for clean cancellation!
  let w_xyz := ω.f fx fy fz
  let w_pxpypz := ω.f px py pz
  let a1 := ω.f py pz g
  let a2 := ω.f px (Q.mul py pz) g
  let a3 := ω.f (Q.mul px py) pz g
  let b1 := ω.f py g fz
  let b2 := ω.f px (Q.mul g fy) fz
  let b3 := ω.f px py g
  let b4 := ω.f px py (Q.mul g fz)
  let b5 := ω.f (Q.mul px py) g fz
  let c1 := ω.f g fy fz
  let c2 := ω.f px g fy
  let c3 := ω.f px g (Q.mul fy fz)
  let c4 := ω.f (Q.mul g fx) fy fz
  let d2 := ω.f g (Q.mul fx fy) fz
  let d3 := ω.f g fx fy
  let d4 := ω.f g fx (Q.mul fy fz)
  -- e1 : (a1 * a2) * w_pxpypz = b4 * a3
  -- e2 : (b1 * b2) * b3 = b4 * b5
  -- e3 : (c1 * b2) * c2 = c3 * c4
  -- e4 : (w_xyz * d2) * d3 = d4 * c4
  -- Note coboundary3 η x y z = (η y z * (η (xy) z)⁻¹) * (η x (yz) * (η x y)⁻¹)
  -- where:
  --   η y z    = (a1 * b1⁻¹) * c1
  --   η (xy) z = (a3 * b5⁻¹) * d2
  --   η x (yz) = (a2 * c3⁻¹) * d4
  --   η x y    = (b3 * c2⁻¹) * d3
  -- Goal: w_xyz * w_pxpypz⁻¹ = coboundary3 η x y z.
  -- Equivalently, (w_xyz * w_pxpypz⁻¹) * (coboundary3 η x y z)⁻¹ = 1, or directly:
  have hgoal : A.mul w_xyz (A.inv w_pxpypz) =
      A.mul (A.mul (A.mul (A.mul a1 (A.inv b1)) c1)
                   (A.inv (A.mul (A.mul a3 (A.inv b5)) d2)))
            (A.mul (A.mul (A.mul a2 (A.inv c3)) d4)
                   (A.inv (A.mul (A.mul b3 (A.inv c2)) d3))) := by
    -- Express each ratio from e1..e4:
    -- Step 1: multiply e1⁻¹ * e2:
    --   (b4 * a3) * ((b1 * b2) * b3) = ((a1 * a2) * w_pxpypz) * (b4 * b5)
    -- Cancel b4:
    have h12 : A.mul a3 (A.mul (A.mul b1 b2) b3) = A.mul (A.mul (A.mul a1 a2) w_pxpypz) b5 := by
      have h : A.mul (A.mul b4 a3) (A.mul (A.mul b1 b2) b3) =
               A.mul (A.mul (A.mul a1 a2) w_pxpypz) (A.mul b4 b5) := by
        rw [← e1, e2]
      have h' : A.mul b4 (A.mul a3 (A.mul (A.mul b1 b2) b3)) =
                A.mul b4 (A.mul (A.mul (A.mul a1 a2) w_pxpypz) b5) := by
        calc A.mul b4 (A.mul a3 (A.mul (A.mul b1 b2) b3))
            = A.mul (A.mul b4 a3) (A.mul (A.mul b1 b2) b3) := (A.mul_assoc _ _ _).symm
          _ = A.mul (A.mul (A.mul a1 a2) w_pxpypz) (A.mul b4 b5) := h
          _ = A.mul (A.mul b4 b5) (A.mul (A.mul a1 a2) w_pxpypz) := A.mul_comm _ _
          _ = A.mul b4 (A.mul b5 (A.mul (A.mul a1 a2) w_pxpypz)) := A.mul_assoc _ _ _
          _ = A.mul b4 (A.mul (A.mul (A.mul a1 a2) w_pxpypz) b5) := by rw [A.mul_comm b5]
      calc A.mul a3 (A.mul (A.mul b1 b2) b3)
          = A.mul (A.inv b4) (A.mul b4 (A.mul a3 (A.mul (A.mul b1 b2) b3))) := by
            rw [← A.mul_assoc (A.inv b4), A.inv_mul_cancel, A.one_mul]
        _ = A.mul (A.inv b4) (A.mul b4 (A.mul (A.mul (A.mul a1 a2) w_pxpypz) b5)) := by rw [h']
        _ = A.mul (A.mul (A.mul a1 a2) w_pxpypz) b5 := by
            rw [← A.mul_assoc (A.inv b4), A.inv_mul_cancel, A.one_mul]
    -- Step 2: from e3 and e4, cancel c4:
    --   e3 : (c1 * b2) * c2 = c3 * c4
    --   e4 : (w_xyz * d2) * d3 = d4 * c4
    --   so ((w_xyz * d2) * d3) * c3 = d4 * ((c1 * b2) * c2)
    have h34 : A.mul (A.mul (A.mul w_xyz d2) d3) c3 = A.mul d4 (A.mul (A.mul c1 b2) c2) := by
      have h : A.mul (A.mul (A.mul w_xyz d2) d3) (A.mul c3 c4) =
               A.mul (A.mul d4 c4) (A.mul (A.mul c1 b2) c2) := by
        rw [← e3, e4]
      have h' : A.mul c4 (A.mul (A.mul (A.mul w_xyz d2) d3) c3) =
                A.mul c4 (A.mul d4 (A.mul (A.mul c1 b2) c2)) := by
        calc A.mul c4 (A.mul (A.mul (A.mul w_xyz d2) d3) c3)
            = A.mul (A.mul (A.mul w_xyz d2) d3) (A.mul c3 c4) := by
              rw [A.mul_comm c4, A.mul_assoc]
          _ = A.mul (A.mul d4 c4) (A.mul (A.mul c1 b2) c2) := h
          _ = A.mul (A.mul c4 d4) (A.mul (A.mul c1 b2) c2) := by rw [A.mul_comm d4 c4]
          _ = A.mul c4 (A.mul d4 (A.mul (A.mul c1 b2) c2)) := A.mul_assoc _ _ _
      calc A.mul (A.mul (A.mul w_xyz d2) d3) c3
          = A.mul (A.inv c4) (A.mul c4 (A.mul (A.mul (A.mul w_xyz d2) d3) c3)) := by
            rw [← A.mul_assoc, A.inv_mul_cancel, A.one_mul]
        _ = A.mul (A.inv c4) (A.mul c4 (A.mul d4 (A.mul (A.mul c1 b2) c2))) := by rw [h']
        _ = A.mul d4 (A.mul (A.mul c1 b2) c2) := by
            rw [← A.mul_assoc, A.inv_mul_cancel, A.one_mul]
    -- Step 3: combine h12 and h34 to cancel b2!
    -- h12 : b2 * (a3 * (b1 * b3)) = (a1 * a2 * w_pxpypz) * b5
    -- h34 : (w_xyz * d2 * d3) * c3 = b2 * (d4 * (c1 * c2))
    have h12' : A.mul b2 (A.mul a3 (A.mul b1 b3)) = A.mul (A.mul (A.mul a1 a2) w_pxpypz) b5 := by
      rw [← h12]
      calc A.mul b2 (A.mul a3 (A.mul b1 b3))
          = A.mul (A.mul b2 a3) (A.mul b1 b3) := (A.mul_assoc _ _ _).symm
        _ = A.mul (A.mul a3 b2) (A.mul b1 b3) := by rw [A.mul_comm b2 a3]
        _ = A.mul a3 (A.mul b2 (A.mul b1 b3)) := A.mul_assoc _ _ _
        _ = A.mul a3 (A.mul (A.mul b2 b1) b3) := by rw [A.mul_assoc]
        _ = A.mul a3 (A.mul (A.mul b1 b2) b3) := by rw [A.mul_comm b2 b1]
    have h34' : A.mul (A.mul (A.mul w_xyz d2) d3) c3 = A.mul b2 (A.mul d4 (A.mul c1 c2)) := by
      rw [h34]
      calc A.mul d4 (A.mul (A.mul c1 b2) c2)
          = A.mul d4 (A.mul (A.mul b2 c1) c2) := by rw [A.mul_comm c1 b2]
        _ = A.mul d4 (A.mul b2 (A.mul c1 c2)) := by rw [A.mul_assoc]
        _ = A.mul (A.mul d4 b2) (A.mul c1 c2) := (A.mul_assoc _ _ _).symm
        _ = A.mul (A.mul b2 d4) (A.mul c1 c2) := by rw [A.mul_comm d4 b2]
        _ = A.mul b2 (A.mul d4 (A.mul c1 c2)) := A.mul_assoc _ _ _
    -- Multiply h34' by (a3 * (b1 * b3)) and substitute h12':
    have hcomb : A.mul (A.mul (A.mul (A.mul w_xyz d2) d3) c3) (A.mul a3 (A.mul b1 b3)) =
        A.mul (A.mul (A.mul (A.mul a1 a2) w_pxpypz) b5) (A.mul d4 (A.mul c1 c2)) := by
      calc A.mul (A.mul (A.mul (A.mul w_xyz d2) d3) c3) (A.mul a3 (A.mul b1 b3))
          = A.mul (A.mul b2 (A.mul d4 (A.mul c1 c2))) (A.mul a3 (A.mul b1 b3)) := by rw [h34']
        _ = A.mul (A.mul b2 (A.mul a3 (A.mul b1 b3))) (A.mul d4 (A.mul c1 c2)) := by
            rw [A.mul_assoc, A.mul_comm (A.mul d4 (A.mul c1 c2)), ← A.mul_assoc]
        _ = A.mul (A.mul (A.mul (A.mul a1 a2) w_pxpypz) b5) (A.mul d4 (A.mul c1 c2)) := by rw [h12']
    -- Now solve for w_xyz * w_pxpypz⁻¹ by multiplying both sides by the inverses of (d2, d3, c3, a3, b1, b3, w_pxpypz)!
    let D := A.mul (A.mul (A.mul d2 d3) c3) (A.mul a3 (A.mul b1 b3))
    let N := A.mul (A.mul (A.mul a1 a2) b5) (A.mul d4 (A.mul c1 c2))
    have hDN : A.mul w_xyz D = A.mul w_pxpypz N := by
      have hL : A.mul (A.mul (A.mul (A.mul w_xyz d2) d3) c3) (A.mul a3 (A.mul b1 b3)) =
          A.mul w_xyz D := by
        dsimp only [D]; simp only [A.mul_assoc]
      have hR : A.mul (A.mul (A.mul (A.mul a1 a2) w_pxpypz) b5) (A.mul d4 (A.mul c1 c2)) =
          A.mul w_pxpypz N := by
        dsimp only [N]
        calc A.mul (A.mul (A.mul (A.mul a1 a2) w_pxpypz) b5) (A.mul d4 (A.mul c1 c2))
            = A.mul (A.mul (A.mul w_pxpypz (A.mul a1 a2)) b5) (A.mul d4 (A.mul c1 c2)) := by
              rw [A.mul_comm (A.mul a1 a2) w_pxpypz]
          _ = A.mul w_pxpypz (A.mul (A.mul (A.mul a1 a2) b5) (A.mul d4 (A.mul c1 c2))) := by
              simp only [A.mul_assoc]
      rw [← hL, ← hR]; exact hcomb
    have hratio : A.mul w_xyz (A.inv w_pxpypz) = A.mul N (A.inv D) := by
      calc A.mul w_xyz (A.inv w_pxpypz)
          = A.mul (A.mul w_xyz (A.inv w_pxpypz)) (A.mul D (A.inv D)) := by
            rw [ab_mul_inv_cancel, ab_mul_one]
        _ = A.mul (A.mul w_xyz D) (A.mul (A.inv w_pxpypz) (A.inv D)) := ab_mul_four_swap A _ _ _ _
        _ = A.mul (A.mul w_pxpypz N) (A.mul (A.inv w_pxpypz) (A.inv D)) := by rw [hDN]
        _ = A.mul (A.mul w_pxpypz (A.inv w_pxpypz)) (A.mul N (A.inv D)) := ab_mul_four_swap A _ _ _ _
        _ = A.mul N (A.inv D) := by rw [ab_mul_inv_cancel, A.one_mul]
    rw [hratio]
    -- Show A.mul N (A.inv D) equals the expanded coboundary!
    have hRHS :
        A.mul (A.mul (A.mul (A.mul a1 (A.inv b1)) c1)
                     (A.inv (A.mul (A.mul a3 (A.inv b5)) d2)))
              (A.mul (A.mul (A.mul a2 (A.inv c3)) d4)
                     (A.inv (A.mul (A.mul b3 (A.inv c2)) d3))) =
        A.mul N (A.inv D) := by
      -- Group positive terms into N and inverse terms into A.inv D:
      have h1 : A.mul (A.mul (A.mul a1 (A.inv b1)) c1)
                      (A.inv (A.mul (A.mul a3 (A.inv b5)) d2)) =
                A.mul (A.mul (A.mul a1 b5) c1)
                      (A.inv (A.mul (A.mul b1 a3) d2)) := by
        simp only [ab_inv_mul, ab_inv_inv]
        rw [ab_mul_four_swap A (A.mul a1 (A.inv b1)) c1 (A.mul (A.inv a3) b5) (A.inv d2)]
        rw [A.mul_comm (A.inv a3) b5, ab_mul_four_swap A a1 (A.inv b1) b5 (A.inv a3)]
        rw [ab_mul_four_swap A (A.mul a1 b5) (A.mul (A.inv b1) (A.inv a3)) c1 (A.inv d2)]
      have h2 : A.mul (A.mul (A.mul a2 (A.inv c3)) d4)
                      (A.inv (A.mul (A.mul b3 (A.inv c2)) d3)) =
                A.mul (A.mul (A.mul a2 c2) d4)
                      (A.inv (A.mul (A.mul c3 b3) d3)) := by
        simp only [ab_inv_mul, ab_inv_inv]
        rw [ab_mul_four_swap A (A.mul a2 (A.inv c3)) d4 (A.mul (A.inv b3) c2) (A.inv d3)]
        rw [A.mul_comm (A.inv b3) c2, ab_mul_four_swap A a2 (A.inv c3) c2 (A.inv b3)]
        rw [ab_mul_four_swap A (A.mul a2 c2) (A.mul (A.inv c3) (A.inv b3)) d4 (A.inv d3)]
      rw [h1, h2, ab_mul_four_swap A, ← ab_inv_mul]
      congr 1
      · dsimp only [N]
        calc A.mul (A.mul (A.mul a1 b5) c1) (A.mul (A.mul a2 c2) d4)
            = A.mul (A.mul (A.mul a1 b5) (A.mul a2 c2)) (A.mul c1 d4) := ab_mul_four_swap A _ _ _ _
          _ = A.mul (A.mul (A.mul a1 a2) (A.mul b5 c2)) (A.mul c1 d4) := by
              rw [ab_mul_four_swap A a1 b5 a2 c2]
          _ = A.mul (A.mul (A.mul a1 a2) b5) (A.mul c2 (A.mul c1 d4)) := by
              simp only [A.mul_assoc]
          _ = A.mul (A.mul (A.mul a1 a2) b5) (A.mul d4 (A.mul c1 c2)) := by
              congr 1
              calc A.mul c2 (A.mul c1 d4)
                  = A.mul (A.mul c1 d4) c2 := A.mul_comm _ _
                _ = A.mul (A.mul d4 c1) c2 := by rw [A.mul_comm c1 d4]
                _ = A.mul d4 (A.mul c1 c2) := A.mul_assoc _ _ _
      · congr 1
        dsimp only [D]
        calc A.mul (A.mul (A.mul b1 a3) d2) (A.mul (A.mul c3 b3) d3)
            = A.mul (A.mul (A.mul b1 a3) (A.mul c3 b3)) (A.mul d2 d3) := ab_mul_four_swap A _ _ _ _
          _ = A.mul (A.mul d2 d3) (A.mul (A.mul b1 a3) (A.mul c3 b3)) := A.mul_comm _ _
          _ = A.mul (A.mul d2 d3) (A.mul (A.mul a3 b1) (A.mul c3 b3)) := by rw [A.mul_comm b1 a3]
          _ = A.mul (A.mul d2 d3) (A.mul (A.mul c3 b3) (A.mul a3 b1)) := by
              rw [A.mul_comm (A.mul a3 b1)]
          _ = A.mul (A.mul (A.mul d2 d3) c3) (A.mul b3 (A.mul a3 b1)) := by
              simp only [A.mul_assoc]
          _ = A.mul (A.mul (A.mul d2 d3) c3) (A.mul a3 (A.mul b1 b3)) := by
              congr 1
              calc A.mul b3 (A.mul a3 b1)
                  = A.mul (A.mul a3 b1) b3 := A.mul_comm _ _
                _ = A.mul a3 (A.mul b1 b3) := A.mul_assoc _ _ _
    exact hRHS.symm
  show A.mul (ω.f fx fy fz) (A.inv (ω.f px py pz)) = coboundary3 η x y z
  simp only [coboundary3, η, φ.map_mul, ψ.map_mul]
  exact hgoal

private lemma part1 {Hc Qc Ac : Type} (H : GrpStruct Hc) (Q : GrpStruct Qc) (A : AbGrpStruct Ac) :
    ∃ (h3Q : AbGrpStruct (H3 Q A))
      (h3H : AbGrpStruct (H3 H A))
      (pullback : GrpHom H Q → AbHom h3Q h3H),
      (∀ ω₁ ω₂ : NormCocycle3 Q A,
        ∃ ω₃ : NormCocycle3 Q A,
          (∀ x y z : Qc, ω₃.f x y z = A.mul (ω₁.f x y z) (ω₂.f x y z)) ∧
          h3Q.mul (Quot.mk (H3Rel Q A) ω₁) (Quot.mk (H3Rel Q A) ω₂) =
            Quot.mk (H3Rel Q A) ω₃) ∧
      (∀ ω₁ ω₂ : NormCocycle3 H A,
        ∃ ω₃ : NormCocycle3 H A,
          (∀ x y z : Hc, ω₃.f x y z = A.mul (ω₁.f x y z) (ω₂.f x y z)) ∧
          h3H.mul (Quot.mk (H3Rel H A) ω₁) (Quot.mk (H3Rel H A) ω₂) =
            Quot.mk (H3Rel H A) ω₃) ∧
      (∀ (φ : GrpHom H Q) (ω : NormCocycle3 Q A),
        ∃ ω' : NormCocycle3 H A,
          (∀ x y z : Hc, ω'.f x y z = ω.f (φ.toFun x) (φ.toFun y) (φ.toFun z)) ∧
          (pullback φ).toFun (Quot.mk (H3Rel Q A) ω) = Quot.mk (H3Rel H A) ω') ∧
      (∀ (φ ψ : GrpHom H Q) (g : Qc),
        (∀ h : Hc, ψ.toFun h = Q.mul (Q.mul g (φ.toFun h)) (Q.inv g)) →
        ∀ c : H3 Q A, (pullback φ).toFun c = (pullback ψ).toFun c) :=
  ⟨h3Grp Q A, h3Grp H A, h3Pullback,
   fun ω₁ ω₂ => ⟨cocycleMul ω₁ ω₂, fun _ _ _ => rfl, rfl⟩,
   fun ω₁ ω₂ => ⟨cocycleMul ω₁ ω₂, fun _ _ _ => rfl, rfl⟩,
   fun φ ω => ⟨cocyclePullback φ ω, fun _ _ _ => rfl, rfl⟩,
   fun φ ψ g hconj c => conj_pullback_eq φ ψ g hconj c⟩

/-! ### Part 2: `H³(ℤ/2, A) ≅ A[2]` and two-class dichotomy -/

private def torsGrp {Ac : Type} (A : AbGrpStruct Ac) : AbGrpStruct (TwoTorsion A) where
  mul x y := ⟨A.mul x.1 y.1, by rw [ab_mul_four_swap A, x.2, y.2, A.one_mul]⟩
  one := ⟨A.one, A.one_mul A.one⟩
  inv x := ⟨A.inv x.1, by rw [← ab_inv_mul, x.2, ab_inv_one]⟩
  mul_assoc x y z := Subtype.ext (A.mul_assoc x.1 y.1 z.1)
  one_mul x := Subtype.ext (A.one_mul x.1)
  mul_comm x y := Subtype.ext (A.mul_comm x.1 y.1)
  inv_mul_cancel x := Subtype.ext (A.inv_mul_cancel x.1)

private def z2CocycleOfTors {Ac : Type} (A : AbGrpStruct Ac) (a : TwoTorsion A) :
    NormCocycle3 z2Grp A where
  f x y z := if x && y && z then a.1 else A.one
  norm1 _ _ := rfl
  norm2 x _ := by cases x <;> rfl
  norm3 x y := by cases x <;> cases y <;> rfl
  cocycle x y z w := by
    cases x <;> cases y <;> cases z <;> cases w <;>
      simp [z2Grp, A.one_mul, ab_mul_one, a.2]

private lemma z2_cocycle_sq {Ac : Type} {A : AbGrpStruct Ac} (ω : NormCocycle3 z2Grp A) :
    A.mul (ω.f true true true) (ω.f true true true) = A.one := by
  have h := ω.cocycle true true true true
  change A.mul (A.mul (ω.f true true true) (ω.f true z2Grp.one true)) (ω.f true true true) =
    A.mul (ω.f true true z2Grp.one) (ω.f z2Grp.one true true) at h
  rw [ω.norm2, ω.norm3, ω.norm1, ab_mul_one, A.one_mul] at h
  exact h

private lemma z2_coboundary_ttt {Ac : Type} {A : AbGrpStruct Ac} (η : NormCochain2 z2Grp A) :
    coboundary3 η true true true = A.one := by
  change A.mul (A.mul (η.g true true) (A.inv (η.g z2Grp.one true)))
               (A.mul (η.g true z2Grp.one) (A.inv (η.g true true))) = A.one
  rw [η.norm1, η.norm2, ab_inv_one, ab_mul_one, A.one_mul, ab_mul_inv_cancel]

private lemma part2 {Ac : Type} (A : AbGrpStruct Ac) :
    ∃ (h3Z2 : AbGrpStruct (H3 z2Grp A))
      (tGrp : AbGrpStruct (TwoTorsion A))
      (toTors : AbHom h3Z2 tGrp)
      (ofTors : AbHom tGrp h3Z2),
      (∀ x y : TwoTorsion A, (tGrp.mul x y).1 = A.mul x.1 y.1) ∧
      tGrp.one.1 = A.one ∧
      (∀ ω : NormCocycle3 z2Grp A,
        (toTors.toFun (Quot.mk (H3Rel z2Grp A) ω)).1 = ω.f true true true) ∧
      (∀ c : H3 z2Grp A, ofTors.toFun (toTors.toFun c) = c) ∧
      (∀ a : TwoTorsion A, toTors.toFun (ofTors.toFun a) = a) ∧
      (∀ ζ : Ac, ζ ≠ A.one → A.mul ζ ζ = A.one →
        (∀ a : Ac, A.mul a a = A.one → a = A.one ∨ a = ζ) →
        ∃ c0 c1 : H3 z2Grp A, c0 ≠ c1 ∧ ∀ c : H3 z2Grp A, c = c0 ∨ c = c1) := by
  let toTors : AbHom (h3Grp z2Grp A) (torsGrp A) :=
    { toFun := Quot.lift
        (fun ω => ⟨ω.f true true true, z2_cocycle_sq ω⟩)
        (fun ω₁ ω₂ ⟨η, hη⟩ => Subtype.ext (ab_eq_of_mul_inv_eq_one A (by
          rw [hη true true true, z2_coboundary_ttt η])))
      map_mul := fun a b =>
        Quot.inductionOn a fun _ => Quot.inductionOn b fun _ => Subtype.ext rfl }
  let ofTors : AbHom (torsGrp A) (h3Grp z2Grp A) :=
    { toFun := fun a => Quot.mk (H3Rel z2Grp A) (z2CocycleOfTors A a)
      map_mul := fun a b => h3_mk_eq_of_pointwise (fun x y z => by
        cases x <;> cases y <;> cases z <;> simp [z2CocycleOfTors, cocycleMul, torsGrp, A.one_mul]) }
  have hleft : ∀ c : H3 z2Grp A, ofTors.toFun (toTors.toFun c) = c := fun c =>
    Quot.inductionOn c fun ω => h3_mk_eq_of_pointwise (fun x y z => by
      cases x <;> cases y <;> cases z
      · exact (ω.norm1 false false).symm
      · exact (ω.norm1 false true).symm
      · exact (ω.norm1 true false).symm
      · exact (ω.norm1 true true).symm
      · exact (ω.norm2 true false).symm
      · exact (ω.norm2 true true).symm
      · exact (ω.norm3 true true).symm
      · rfl)
  have hright : ∀ a : TwoTorsion A, toTors.toFun (ofTors.toFun a) = a := fun a =>
    Subtype.ext rfl
  refine ⟨h3Grp z2Grp A, torsGrp A, toTors, ofTors,
    fun _ _ => rfl, rfl, fun _ => rfl, hleft, hright, ?_⟩
  intro ζ hζne hζsq huniq
  let t0 : TwoTorsion A := ⟨A.one, A.one_mul A.one⟩
  let t1 : TwoTorsion A := ⟨ζ, hζsq⟩
  refine ⟨ofTors.toFun t0, ofTors.toFun t1, ?_, ?_⟩
  · intro heq
    have := congrArg (fun c => (toTors.toFun c).1) heq
    exact hζne this.symm
  · intro c
    rcases huniq (toTors.toFun c).1 (toTors.toFun c).2 with h0 | h1
    · left
      have ht : toTors.toFun c = t0 := Subtype.ext h0
      rw [← hleft c, ht]
    · right
      have ht : toTors.toFun c = t1 := Subtype.ext h1
      rw [← hleft c, ht]

end OMA.S_mo_104127.Proof

theorem OMA.solution : type_of% @OMA.S_mo_104127.main :=
  ⟨OMA.S_mo_104127.Proof.part1,
   OMA.S_mo_104127.Proof.part2⟩

