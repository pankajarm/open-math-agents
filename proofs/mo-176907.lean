import OMAStatements.S_mo_176907
import Mathlib
-- Credit: @pankajarm

namespace OMA.X183w1A
open OMA.S_mo_176907

instance acgInst (G : AbGrp) : AddCommGroup G.car where
  zero := G.zero
  add := G.add
  neg := G.neg
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := G.add_zero
  neg_add_cancel := fun x => by
    show G.add (G.neg x) x = G.zero
    rw [G.add_comm]; exact G.add_neg_cancel x
  add_comm := G.add_comm
  nsmul := fun n x => G.nsmul n x
  zsmul := fun k x => G.zsmul k x
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

@[simp] theorem add_eq (G : AbGrp) (x y : G.car) : G.add x y = x + y := rfl
@[simp] theorem zero_eq (G : AbGrp) : G.zero = 0 := rfl
@[simp] theorem neg_eq (G : AbGrp) (x : G.car) : G.neg x = -x := rfl
@[simp] theorem sub_eq (G : AbGrp) (x y : G.car) : G.sub x y = x - y := by
  rw [sub_eq_add_neg]; rfl

theorem nsmul_eq (G : AbGrp) (n : ℕ) (x : G.car) : G.nsmul n x = n • x := by
  induction n with
  | zero => simp [AbGrp.nsmul]
  | succ n ih => simp [AbGrp.nsmul, ih, succ_nsmul]

@[simp] theorem zsmul_eq (G : AbGrp) (k : ℤ) (x : G.car) : G.zsmul k x = k • x := by
  cases k with
  | ofNat n => simp [AbGrp.zsmul, nsmul_eq]
  | negSucc n => simp [AbGrp.zsmul, nsmul_eq, negSucc_zsmul]

def homOf {G H : AbGrp} (f : G.car → H.car) (hf : IsAddHom G H f) : G.car →+ H.car :=
  AddMonoidHom.mk' f hf

theorem hom_zsmul {G H : AbGrp} (f : G.car → H.car) (hf : IsAddHom G H f) (k : ℤ) (x : G.car) :
    f (k • x) = k • f x := map_zsmul (homOf f hf) k x

theorem hom_sub {G H : AbGrp} (f : G.car → H.car) (hf : IsAddHom G H f) (x y : G.car) :
    f (x - y) = f x - f y := map_sub (homOf f hf) x y

theorem hom_zero {G H : AbGrp} (f : G.car → H.car) (hf : IsAddHom G H f) :
    f 0 = 0 := map_zero (homOf f hf)

theorem p1a (A : AssocAlg) (M : Bimodule A) (d : C2 A M) : b1 (b2 d) = M.ab.zero := by
  induction d with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨k, m, a, b⟩ := x
    simp only [b2, b1, zsmul_eq, sub_eq, add_eq, zero_eq] at ih ⊢
    rw [ih, M.rsmul_mul, M.lsmul_mul, M.bimod_assoc]
    simp only [neg_smul, smul_sub]
    abel

theorem p1b (A : AssocAlg) (M : Bimodule A) (e : C3 A M) (N : AbGrp)
    (f : M.ab.car → A.ab.car → N.car) : eval1 N f (b2 (b3 e)) = N.zero := by
  induction e with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨k, m, a, b, c⟩ := x
    simp only [b3, b2, eval1, zsmul_eq, add_eq, zero_eq] at ih ⊢
    rw [ih]
    simp only [M.rsmul_mul, M.lsmul_mul, M.bimod_assoc, A.mul_assoc, neg_smul]
    abel

theorem p1c (A : AssocAlg) (M : Bimodule A) (N : AbGrp) (phi : M.ab.car → N.car)
    (hphi : IsAddHom M.ab N phi) :
    ((∀ c : C1 A M, phi (b1 c) = N.zero) ↔ IsTrace N phi) := by
  constructor
  · intro h
    refine ⟨hphi, fun m a => ?_⟩
    have := h [(1, m, a)]
    simp only [b1, zsmul_eq, sub_eq, add_eq, zero_eq, one_smul, add_zero] at this
    rw [hom_sub phi hphi] at this
    exact sub_eq_zero.mp this
  · rintro ⟨-, ht⟩ c
    induction c with
    | nil => exact hom_zero phi hphi
    | cons x rest ih =>
      obtain ⟨k, m, a⟩ := x
      simp only [b1, zsmul_eq, sub_eq, add_eq, zero_eq] at ih ⊢
      have hphi' : ∀ x y, phi (x + y) = phi x + phi y := hphi
      rw [hphi', ih, hom_zsmul phi hphi, hom_sub phi hphi, ht]
      simp

theorem p2a (A : AssocAlg) (M : Bimodule A) (hM : M.IsSym) (c : C1 A M) :
    b1 c = M.ab.zero := by
  induction c with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨k, m, a⟩ := x
    simp only [b1, zsmul_eq, sub_eq, add_eq, zero_eq] at ih ⊢
    rw [ih, hM]; simp

theorem p2b (A : AssocAlg) (M : Bimodule A) (hM : M.IsSym) (N : AbGrp)
    (omega : M.ab.car → A.ab.car → N.car) (hb : IsBiAdd N omega) :
    ((∀ d : C2 A M, eval1 N omega (b2 d) = N.zero) ↔ IsKahler1Form N omega) := by
  constructor
  · intro h
    refine ⟨hb, fun m a b => ?_⟩
    have := h [(1, m, a, b)]
    simp only [b2, eval1, zsmul_eq, add_eq, zero_eq, one_smul, add_zero, neg_smul] at this
    rw [hM] at this
    simp only [add_eq]
    rw [← sub_eq_zero, ← neg_eq_zero, ← this]
    abel
  · rintro ⟨-, hl⟩ d
    induction d with
    | nil => rfl
    | cons x rest ih =>
      obtain ⟨k, m, a, b⟩ := x
      simp only [b2, eval1, zsmul_eq, add_eq, zero_eq] at ih hl ⊢
      rw [ih, hl, hM]
      simp only [neg_smul, smul_add]
      abel

theorem p2c (A : AssocAlg) (M : Bimodule A) (hM : M.IsSym) (N : AbGrp)
    (eta : M.ab.car → A.ab.car → A.ab.car → N.car) (he : IsKahler2Form N eta)
    (e : C3 A M) : eval2 N eta (b3 e) = N.zero := by
  obtain ⟨-, -, h1, h2⟩ := he
  induction e with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨k, m, a, b, c⟩ := x
    simp only [b3, eval2, zsmul_eq, add_eq, zero_eq] at ih h1 h2 ⊢
    rw [ih, h1, h2, hM]
    simp only [neg_smul, smul_add]
    abel

theorem antisymm (A : AssocAlg) (M : Bimodule A) (N : AbGrp)
    (eta : M.ab.car → A.ab.car → A.ab.car → N.car) (he : IsKahler2Form N eta)
    (m : M.ab.car) (a b : A.ab.car) : eta m b a = - eta m a b := by
  obtain ⟨⟨-, h2, h3⟩, halt, -, -⟩ := he
  have := halt m (A.ab.add a b)
  rw [h2, h3, h3, halt, halt] at this
  simp only [add_eq, zero_eq] at this
  rw [eq_neg_iff_add_eq_zero, ← this]
  abel

theorem p2d (A : AssocAlg) (M : Bimodule A) (hA : A.IsComm) (hM : M.IsSym)
    (m : M.ab.car) (a b : A.ab.car) :
    InZ2 (sh2 (A := A) (M := M) m a b) ∧
      ∀ (N : AbGrp) (eta : M.ab.car → A.ab.car → A.ab.car → N.car),
        IsKahler2Form N eta →
        eval2 N eta (sh2 (A := A) (M := M) m a b) = N.add (eta m a b) (eta m a b) := by
  constructor
  · intro N f _
    simp only [sh2, b2, eval1, zsmul_eq, add_eq, zero_eq]
    rw [hM, hM, hA b a]
    simp only [neg_smul, neg_neg, one_smul]
    abel
  · intro N eta he
    simp only [sh2, eval2, zsmul_eq, add_eq, zero_eq]
    rw [antisymm A M N eta he]
    simp

theorem part1 : part1_complex_and_hh0 :=
  ⟨p1a, p1b, p1c⟩

theorem part2 : part2_hh1_hh2_hkr := fun A M hA hM =>
  ⟨p2a A M hM, p2b A M hM, p2c A M hM, p2d A M hA hM⟩

theorem polyComm : poly2Alg.IsComm := by
  intro p q
  cases p; cases q
  show Poly2.mk _ _ _ _ = Poly2.mk _ _ _ _
  congr 1 <;> ring

theorem polySym : (regularBimod poly2Alg).IsSym := fun a m => polyComm a m

theorem omegaK : IsKahler1Form (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp omegaX := by
  refine ⟨⟨fun m1 m2 a => ?_, fun m a1 a2 => ?_⟩, fun m a b => ?_⟩
  · show (m1.a + m2.a) * a.b = m1.a * a.b + m2.a * a.b
    ring
  · show m.a * (a1.b + a2.b) = m.a * a1.b + m.a * a2.b
    ring
  · show m.a * (a.a * b.b + a.b * b.a) = (m.a * a.a) * b.b + (m.a * b.a) * a.b
    ring

theorem etaK : IsKahler2Form (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp etaXY := by
  refine ⟨⟨fun m1 m2 a b => ?_, fun m a1 a2 b => ?_, fun m a b1 b2 => ?_⟩,
    fun m a => ?_, fun m a b c => ?_, fun m a b c => ?_⟩
  · show (m1.a + m2.a) * (a.b * b.c - a.c * b.b) =
      m1.a * (a.b * b.c - a.c * b.b) + m2.a * (a.b * b.c - a.c * b.b)
    ring
  · show m.a * ((a1.b + a2.b) * b.c - (a1.c + a2.c) * b.b) =
      m.a * (a1.b * b.c - a1.c * b.b) + m.a * (a2.b * b.c - a2.c * b.b)
    ring
  · show m.a * (a.b * (b1.c + b2.c) - a.c * (b1.b + b2.b)) =
      m.a * (a.b * b1.c - a.c * b1.b) + m.a * (a.b * b2.c - a.c * b2.b)
    ring
  · show m.a * (a.b * a.c - a.c * a.b) = 0
    ring
  · show m.a * ((a.a * b.b + a.b * b.a) * c.c - (a.a * b.c + a.c * b.a) * c.b) =
      (m.a * a.a) * (b.b * c.c - b.c * c.b) + (m.a * b.a) * (a.b * c.c - a.c * c.b)
    ring
  · show m.a * (a.b * (b.a * c.c + b.c * c.a) - a.c * (b.a * c.b + b.b * c.a)) =
      (m.a * b.a) * (a.b * c.c - a.c * c.b) + (m.a * c.a) * (a.b * b.c - a.c * b.b)
    ring

theorem matTraceT : IsTrace (A := mat2Alg) (M := regularBimod mat2Alg) intAbGrp matTrace := by
  refine ⟨fun x y => ?_, fun m a => ?_⟩
  · show (x.m11 + y.m11) + (x.m22 + y.m22) = (x.m11 + x.m22) + (y.m11 + y.m22)
    ring
  · show (m.m11 * a.m11 + m.m12 * a.m21) + (m.m21 * a.m12 + m.m22 * a.m22) =
      (a.m11 * m.m11 + a.m12 * m.m21) + (a.m21 * m.m12 + a.m22 * m.m22)
    ring

theorem part3 : part3_witnesses := by
  have hb1 := p2a poly2Alg (regularBimod poly2Alg) polySym
  have hk1 := (p2b poly2Alg (regularBimod poly2Alg) polySym intAbGrp omegaX omegaK.1).2 omegaK
  have hk2 := p2c poly2Alg (regularBimod poly2Alg) polySym intAbGrp etaXY etaK
  have hsh := p2d poly2Alg (regularBimod poly2Alg) polyComm polySym poly2Alg.one polyX polyY
  refine ⟨polyComm, polySym, omegaK, hb1 _, ?_, etaK, hsh.1, ?_, ?_, ?_, ?_, matTraceT, ?_⟩
  · rintro ⟨d, hd⟩
    have h1 := hd intAbGrp omegaX omegaK.1
    rw [hk1 d] at h1
    have h2 : eval1 (A := poly2Alg) (M := regularBimod poly2Alg) intAbGrp omegaX [(1, poly2Alg.one, polyX)] = (1 : ℤ) := rfl
    rw [h2] at h1
    exact absurd h1 (show (1 : ℤ) ≠ 0 by decide)
  · rw [hsh.2 intAbGrp etaXY etaK]
    rfl
  · rintro ⟨e, he⟩
    have h1 := he intAbGrp etaXY etaK.1
    rw [hk2 e, hsh.2 intAbGrp etaXY etaK] at h1
    exact absurd h1 (show (2 : ℤ) ≠ 0 by decide)
  · intro h
    have h2 := congrArg Mat2.m11 (h matE12 matE21)
    exact absurd h2 (by decide)
  · intro h
    have h2 := congrArg Mat2.m11 h
    exact absurd h2 (by decide)
  · intro c hc
    have h1 := (p1c mat2Alg (regularBimod mat2Alg) intAbGrp matTrace matTraceT.1).2 matTraceT c
    rw [hc] at h1
    exact absurd h1 (show (2 : ℤ) ≠ 0 by decide)

end OMA.X183w1A

theorem OMA.solution : type_of% @OMA.S_mo_176907.main :=
  ⟨OMA.X183w1A.part1, OMA.X183w1A.part2, OMA.X183w1A.part3⟩
