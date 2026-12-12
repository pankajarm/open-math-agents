import OMAStatements.S_mo_473188
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_473188

theorem p473_zero_mul (R : RingStruct) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  have h : R.add (R.mul R.zero a) (R.mul R.zero a) = R.mul R.zero a := by
    rw [← R.right_distrib, R.zero_add]
  calc R.mul R.zero a = R.add (R.add (R.neg (R.mul R.zero a)) (R.mul R.zero a)) (R.mul R.zero a) := by
        rw [R.add_left_neg, R.zero_add]
    _ = R.add (R.neg (R.mul R.zero a)) (R.add (R.mul R.zero a) (R.mul R.zero a)) := R.add_assoc _ _ _
    _ = R.zero := by rw [h, R.add_left_neg]

theorem p473_mul_zero (R : RingStruct) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  calc R.mul a R.zero = R.add (R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero)) (R.mul a R.zero) := by
        rw [R.add_left_neg, R.zero_add]
    _ = R.add (R.neg (R.mul a R.zero)) (R.add (R.mul a R.zero) (R.mul a R.zero)) := R.add_assoc _ _ _
    _ = R.zero := by rw [h, R.add_left_neg]

instance p473Z (R : RingStruct) : Zero R.Carrier := ⟨R.zero⟩
instance p473A (R : RingStruct) : Add R.Carrier := ⟨R.add⟩
instance p473N (R : RingStruct) : Neg R.Carrier := ⟨R.neg⟩
instance p473M (R : RingStruct) : Mul R.Carrier := ⟨R.mul⟩
instance p473O (R : RingStruct) : One R.Carrier := ⟨R.one⟩
instance p473MZ {R : RingStruct} (M : LeftMod R) : Zero M.Carrier := ⟨M.zero⟩
instance p473MA {R : RingStruct} (M : LeftMod R) : Add M.Carrier := ⟨M.add⟩
instance p473MN {R : RingStruct} (M : LeftMod R) : Neg M.Carrier := ⟨M.neg⟩
instance p473MS {R : RingStruct} (M : LeftMod R) : SMul R.Carrier M.Carrier := ⟨M.smul⟩

instance p473Ring (R : RingStruct) : Ring R.Carrier where
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_comm := R.add_comm
  neg_add_cancel := R.add_left_neg
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  left_distrib := R.left_distrib
  right_distrib := R.right_distrib
  zero_mul := p473_zero_mul R
  mul_zero := p473_mul_zero R
  nsmul := nsmulRec
  zsmul := zsmulRec

instance p473ACG {R : RingStruct} (M : LeftMod R) : AddCommGroup M.Carrier where
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := M.add_zero
  add_comm := M.add_comm
  neg_add_cancel := M.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem p473_self {G : Type} [AddCommGroup G] (t : G) (h : t + t = t) : t = 0 := by
  have : t + t = t + 0 := by rw [add_zero]; exact h
  exact add_left_cancel this

instance p473Mod {R : RingStruct} (M : LeftMod R) : Module R.Carrier M.Carrier where
  one_smul := M.one_smul
  mul_smul := M.mul_smul
  smul_add := M.smul_add
  add_smul := M.add_smul
  smul_zero r := p473_self (M.smul r M.zero) (by
    show M.add (M.smul r M.zero) (M.smul r M.zero) = M.smul r M.zero
    rw [← M.smul_add, M.add_zero])
  zero_smul x := p473_self (M.smul R.zero x) (by
    show M.add (M.smul R.zero x) (M.smul R.zero x) = M.smul R.zero x
    rw [← M.add_smul, R.add_zero])

theorem p473_ringFinSum (R : RingStruct) (n : Nat) (f : Fin n → R.Carrier) :
    ringFinSum R n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ← ih]
    rfl

theorem p473_modFinSum (R : RingStruct) (M : LeftMod R) (n : Nat) (f : Fin n → M.Carrier) :
    modFinSum R M n f = ∑ i, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ← ih]
    rfl

def p473Hom {R : RingStruct} {M N : LeftMod R} (h : ModHom R M N) : M.Carrier →+ N.Carrier :=
  AddMonoidHom.mk' h.toFun (fun a b => h.map_add a b)

theorem p473_hom_sum {R : RingStruct} {M N : LeftMod R} (h : ModHom R M N) {ι : Type}
    (s : Finset ι) (c : ι → M.Carrier) : h.toFun (∑ i ∈ s, c i) = ∑ i ∈ s, h.toFun (c i) :=
  map_sum (p473Hom h) c s

theorem p473_hom_smul {R : RingStruct} {M N : LeftMod R} (h : ModHom R M N) (r : R.Carrier)
    (x : M.Carrier) : h.toFun (r • x) = r • h.toFun x := h.map_smul r x

def p473c {R : RingStruct} {M : LeftMod R} (h : ModHom R M (regLeftMod R)) (x : M.Carrier) :
    R.Carrier := h.toFun x

theorem p473c_smul {R : RingStruct} {M : LeftMod R} (h : ModHom R M (regLeftMod R))
    (r : R.Carrier) (x : M.Carrier) : p473c h (r • x) = r * p473c h x := h.map_smul r x

theorem p473c_sum {R : RingStruct} {M : LeftMod R} (h : ModHom R M (regLeftMod R)) {ι : Type}
    (s : Finset ι) (c : ι → M.Carrier) : p473c h (∑ i ∈ s, c i) = ∑ i ∈ s, p473c h (c i) :=
  map_sum (p473Hom h) c s

theorem p473_hs (R : RingStruct) (M : LeftMod R) (B : DualBasis R M) (f : ModHom R M M) :
    hsTrace R M B f = hh0Mk R (ringFinSum R B.rank (fun i => p473c (B.coord i) (f.toFun (B.basis i)))) :=
  rfl

theorem p473_recon {R : RingStruct} {M : LeftMod R} (B : DualBasis R M) (m : M.Carrier) :
    ∑ i, p473c (B.coord i) m • B.basis i = m := by
  rw [← p473_modFinSum]; exact B.recon m

def p473K (R : RingStruct) : AddSubgroup R.Carrier :=
  AddSubgroup.closure {x | ∃ a b : R.Carrier, x = a * b - b * a}

theorem p473_rel_of_eq {R : RingStruct} {a b : R.Carrier} (h : a = b) : HH0Rel R a b :=
  h ▸ HH0Rel.refl a

theorem p473_K {R : RingStruct} (x : R.Carrier) (hx : x ∈ p473K R) :
    ∀ c, HH0Rel R (x + c) c := by
  refine AddSubgroup.closure_induction (p := fun x _ => ∀ c, HH0Rel R (x + c) c) ?_ ?_ ?_ ?_ hx
  · intro x hx
    obtain ⟨a, b, rfl⟩ := hx
    intro c
    have e1 : a * b - b * a + c = R.add (R.mul a b) (-(b * a) + c) := by
      rw [sub_eq_add_neg, add_assoc]; rfl
    have e2 : R.add (R.mul b a) (-(b * a) + c) = c := by
      show b * a + (-(b * a) + c) = c
      rw [← add_assoc, add_neg_cancel, zero_add]
    rw [e1]
    exact HH0Rel.trans (HH0Rel.add_congr (HH0Rel.comm a b) (HH0Rel.refl _)) (p473_rel_of_eq e2)
  · intro c; exact p473_rel_of_eq (zero_add c)
  · intro x y _ _ hx hy c
    rw [add_assoc]
    exact HH0Rel.trans (hx (y + c)) (hy c)
  · intro x _ hx c
    have := hx (-x + c)
    rw [← add_assoc, add_neg_cancel, zero_add] at this
    exact HH0Rel.symm this

theorem p473_mk_eq {R : RingStruct} (a b : R.Carrier) (h : a - b ∈ p473K R) :
    hh0Mk R a = hh0Mk R b := by
  apply Quot.sound
  have := p473_K _ h b
  rwa [sub_add_cancel] at this

theorem p473_cyc (R : RingStruct) (M N : LeftMod R) (BM : DualBasis R M) (BN : DualBasis R N)
    (f : ModHom R M N) (g : ModHom R N M) :
    hh0Mk R (ringFinSum R BN.rank (fun j => p473c (BN.coord j) (f.toFun (g.toFun (BN.basis j))))) =
    hh0Mk R (ringFinSum R BM.rank (fun i => p473c (BM.coord i) (g.toFun (f.toFun (BM.basis i))))) := by
  apply p473_mk_eq
  rw [p473_ringFinSum, p473_ringFinSum]
  have hL : ∀ j, p473c (BN.coord j) (f.toFun (g.toFun (BN.basis j))) =
      ∑ i, p473c (BM.coord i) (g.toFun (BN.basis j)) *
        p473c (BN.coord j) (f.toFun (BM.basis i)) := by
    intro j
    conv_lhs => rw [← p473_recon BM (g.toFun (BN.basis j))]
    rw [p473_hom_sum, p473c_sum]
    congr 1; funext i
    rw [p473_hom_smul, p473c_smul]
  have hR : ∀ i, p473c (BM.coord i) (g.toFun (f.toFun (BM.basis i))) =
      ∑ j, p473c (BN.coord j) (f.toFun (BM.basis i)) *
        p473c (BM.coord i) (g.toFun (BN.basis j)) := by
    intro i
    conv_lhs => rw [← p473_recon BN (f.toFun (BM.basis i))]
    rw [p473_hom_sum, p473c_sum]
    congr 1; funext j
    rw [p473_hom_smul, p473c_smul]
  simp only [hL, hR]
  rw [Finset.sum_comm (f := fun i j => p473c (BN.coord j) (f.toFun (BM.basis i)) *
        p473c (BM.coord i) (g.toFun (BN.basis j)))]
  rw [← Finset.sum_sub_distrib]
  apply AddSubgroup.sum_mem
  intro j _
  rw [← Finset.sum_sub_distrib]
  apply AddSubgroup.sum_mem
  intro i _
  exact AddSubgroup.subset_closure ⟨_, _, rfl⟩

theorem p473_hom_zero {R : RingStruct} {M N : LeftMod R} (h : ModHom R M N) :
    h.toFun M.zero = N.zero := map_zero (p473Hom h)

theorem p473_part2 (R : RingStruct) (M : LeftMod R) (B B' : DualBasis R M)
    (f g : ModHom R M M) :
    hsTrace R M B (modHomZero R M M) = hh0Zero R ∧
      hsTrace R M B (modHomAdd R f g) =
        hh0Add R (hsTrace R M B f) (hsTrace R M B g) ∧
      hsTrace R M B f = hsTrace R M B' f := by
  refine ⟨?_, ?_, ?_⟩
  · rw [p473_hs]
    unfold hh0Zero
    congr 1
    rw [p473_ringFinSum]
    apply Finset.sum_eq_zero
    intro i _
    exact p473_hom_zero (B.coord i)
  · rw [p473_hs, p473_hs, p473_hs]
    show _ = hh0Mk R (R.add _ _)
    congr 1
    rw [p473_ringFinSum, p473_ringFinSum, p473_ringFinSum]
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans Finset.sum_add_distrib
    exact (B.coord i).map_add _ _
  · exact p473_cyc R M M B' B (modHomId R M) f

theorem p473_part1 (A B : CochainComplex) (φ : CochainMap A B)
    (hA : SupportedNonNeg A) (hB : SupportedNonPos B) (n : Int) (hn : n ≠ 0)
    (c : Cohom A n) : cohomMap φ n c = cohomZero B n := by
  rcases lt_or_gt_of_ne hn with h | h
  · rw [hA n h c]
    show Quot.mk _ _ = Quot.mk _ _
    congr 1
    exact Subtype.ext (φ.f n).map_zero
  · exact hB n h _

def p473tr (x : Mat2) : Int := x.a + x.d

theorem p473_tr_rel (x y : mat2Ring.Carrier) (h : HH0Rel mat2Ring x y) : p473tr x = p473tr y := by
  induction h with
  | refl a => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_congr _ _ ih1 ih2 =>
    simp only [p473tr, mat2Ring] at *
    omega
  | comm a b =>
    simp only [p473tr, mat2Ring]
    ring

theorem p473_part3 : (∃ x y : mat2Ring.Carrier, mat2Ring.mul x y ≠ mat2Ring.mul y x) ∧
      hsTrace mat2Ring (regLeftMod mat2Ring) mat2RegDualBasis
        (modHomId mat2Ring (regLeftMod mat2Ring)) ≠ hh0Zero mat2Ring := by
  refine ⟨⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ?_⟩, ?_⟩
  · intro h
    have := congrArg Mat2.a h
    simp [mat2Ring] at this
  · intro h
    have := congrArg (Quot.lift p473tr p473_tr_rel) h
    simp [hsTrace, hh0Zero, hh0Mk, ringFinSum, mat2RegDualBasis, modHomId, p473tr,
      mat2Ring] at this

theorem p473_zero_group (G : AbGroup) (h : G = zeroAbGroup) (a b : G.Carrier) : a = b := by
  subst h; rfl

theorem p473_vanish (k n : Int) (hn : n ≠ k) : CohomVanishesAt (singleDegComplex k) n := by
  intro c
  induction c using Quot.ind with
  | mk x =>
    show Quot.mk _ x = Quot.mk _ _
    congr 1
    apply Subtype.ext
    apply p473_zero_group ((singleDegComplex k).obj n)
    show (if n = k then intAbGroup else zeroAbGroup) = zeroAbGroup
    rw [if_neg hn]

theorem p473_cast_zero (G : AbGroup) (e : G = intAbGroup) :
    cast (congrArg AbGroup.Carrier e) G.zero = (0 : Int) := by
  subst e; rfl

theorem p473_cast_sub (G : AbGroup) (e : G = intAbGroup) (a b : G.Carrier)
    (h : G.add a (G.neg b) = G.zero) :
    cast (congrArg AbGroup.Carrier e) a = cast (congrArg AbGroup.Carrier e) b := by
  subst e
  have h' : @HAdd.hAdd Int Int Int _ a (@Neg.neg Int _ b) = 0 := h
  show @Eq Int a b
  omega

theorem p473_rec_zero (k m n : Int) (h : m = n) :
    h ▸ ((singleDegComplex k).obj m).zero = ((singleDegComplex k).obj n).zero := by
  subst h; rfl

theorem p473_nonzero (k : Int) : ∃ c : Cohom (singleDegComplex k) k,
    cohomMap (idCochainMap (singleDegComplex k)) k c ≠ cohomZero (singleDegComplex k) k := by
  have e : (singleDegComplex k).obj k = intAbGroup := if_pos rfl
  let F : Cocycle (singleDegComplex k) k → Int := fun y => cast (congrArg AbGroup.Carrier e) y.1
  have hF : ∀ y z, CoboundaryRel (singleDegComplex k) k y z → F y = F z := by
    intro y z ⟨w, hw⟩
    apply p473_cast_sub _ e
    rw [← hw]
    exact p473_rec_zero k _ _ _
  refine ⟨Quot.mk _ ⟨cast (congrArg AbGroup.Carrier e).symm (1 : Int), rfl⟩, ?_⟩
  intro h
  have key : F ⟨cast (congrArg AbGroup.Carrier e).symm (1 : Int), rfl⟩ =
      F ⟨((singleDegComplex k).obj k).zero, ((singleDegComplex k).d k).map_zero⟩ :=
    congrArg (Quot.lift F hF) h
  have h1 : F ⟨cast (congrArg AbGroup.Carrier e).symm (1 : Int), rfl⟩ = 1 :=
    (cast_cast _ _ _).trans (cast_eq _ _)
  have h0 : F ⟨((singleDegComplex k).obj k).zero, ((singleDegComplex k).d k).map_zero⟩ = 0 :=
    p473_cast_zero _ e
  rw [h1, h0] at key
  exact absurd key (by decide)

theorem p473_sol : type_of% @OMA.S_mo_473188.main := by
  refine ⟨p473_part1, p473_part2, ?_, p473_part3, ⟨?_, p473_nonzero (-1)⟩, ?_, p473_nonzero 1⟩
  · intro R M N BM BN f g
    exact p473_cyc R M N BM BN f g
  · intro n hn
    exact p473_vanish (-1) n (by omega)
  · intro n hn
    exact p473_vanish 1 n (by omega)

end OMA.S_mo_473188

theorem OMA.solution : type_of% @OMA.S_mo_473188.main := OMA.S_mo_473188.p473_sol
