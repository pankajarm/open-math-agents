import OMAStatements.S_mo_261749
import Mathlib.Tactic

open OMA.S_mo_261749

theorem W20d_ext {k : Type} [CommRing k] {A : AssocAlg k} {f g : DualElem A}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

theorem W20_dz {k : Type} [CommRing k] {A : AssocAlg k} (f : DualElem A) :
    f.toFun A.zero = 0 := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  linear_combination -h

theorem W20_ff {k : Type} [CommRing k] (A : AssocAlg k) (x y : A.Carrier × DualElem A) :
    frobForm A x y = y.2.toFun x.1 + x.2.toFun y.1 := by
  show y.2.toFun (A.mul A.one x.1) + x.2.toFun (A.mul y.1 A.one) = _
  rw [A.one_mul, A.mul_one]

theorem W20_p1 {k : Type} [CommRing k] (A : AssocAlg k) :
    (∀ x y, frobForm A x y = frobForm A y x) ∧
      (∀ x y z, frobForm A (trivMul A x y) z = frobForm A x (trivMul A y z)) ∧
      (∀ c x y, frobForm A ((trivialExt A).smul c x) y = c * frobForm A x y) ∧
      (∀ x y z, frobForm A ((trivialExt A).add x y) z = frobForm A x z + frobForm A y z) ∧
      (DualSeparates A →
        ∀ x, (∀ y, frobForm A x y = 0) → x = (trivialExt A).zero) := by
  refine ⟨fun x y => by rw [W20_ff, W20_ff, add_comm], fun x y z => ?_, fun c x y => ?_,
    fun x y z => ?_, ?_⟩
  · have h := (trivialExt A).mul_assoc x y z
    show frobTrace A (trivMul A (trivMul A x y) z) = frobTrace A (trivMul A x (trivMul A y z))
    exact congrArg (frobTrace A) h
  · show y.2.toFun (A.mul A.one (A.smul c x.1)) + c * x.2.toFun (A.mul y.1 A.one) =
      c * (y.2.toFun (A.mul A.one x.1) + x.2.toFun (A.mul y.1 A.one))
    rw [A.one_mul, A.one_mul, A.mul_one, y.2.map_smul]; ring
  · show z.2.toFun (A.mul A.one (A.add x.1 y.1)) +
        (x.2.toFun (A.mul z.1 A.one) + y.2.toFun (A.mul z.1 A.one)) =
      (z.2.toFun (A.mul A.one x.1) + x.2.toFun (A.mul z.1 A.one)) +
        (z.2.toFun (A.mul A.one y.1) + y.2.toFun (A.mul z.1 A.one))
    rw [A.one_mul, A.one_mul, A.one_mul, A.mul_one, z.2.map_add]; ring
  · intro hsep x hx
    obtain ⟨a, f⟩ := x
    have ha : a = A.zero := hsep a (fun g => by
      have := hx (A.zero, g)
      rw [W20_ff] at this
      simpa [W20_dz] using this)
    have hf : f = dualZero A := W20d_ext (fun b => by
      have := hx (b, dualZero A)
      rw [W20_ff] at this
      show f.toFun b = 0
      simpa [dualZero] using this)
    rw [ha, hf]; rfl

theorem W20_lcancel {k : Type} [CommRing k] {Λ : AssocAlg k} (M : LeftMod Λ) {x : M.Carrier}
    (h : M.add x x = x) : x = M.zero := by
  have h2 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, M.neg_add_cancel, M.zero_add] at h2
  exact h2

theorem W20_actz {k : Type} [CommRing k] {Λ : AssocAlg k} (M : LeftMod Λ) (r : Λ.Carrier) :
    M.act r M.zero = M.zero :=
  W20_lcancel M (by rw [← M.act_add, M.zero_add])

theorem W20_zact {k : Type} [CommRing k] {Λ : AssocAlg k} (M : LeftMod Λ) (x : M.Carrier) :
    M.act Λ.zero x = M.zero :=
  W20_lcancel M (by rw [← M.add_act, Λ.zero_add])

theorem W20_homz {k : Type} [CommRing k] {Λ : AssocAlg k} {M N : LeftMod Λ} (f : ModHom M N) :
    f.toFun M.zero = N.zero :=
  W20_lcancel N (by rw [← f.map_add, M.zero_add])

theorem W20_p2 {k : Type} [CommRing k] (Λ : AssocAlg k) (e : Λ.Carrier) (he : Λ.mul e e = e)
    (M E : LeftMod Λ) (ses : ShortExactSeq M E (projMod Λ e)) : IsSplit ses := by
  obtain ⟨e0, he0⟩ := ses.proj_surjective ⟨e, he⟩
  refine ⟨⟨fun x => E.act x.1 e0, fun x y => E.add_act x.1 y.1 e0,
    fun r x => E.mul_act r x.1 e0⟩, fun n => ?_⟩
  show ses.proj.toFun (E.act n.1 e0) = n
  rw [ses.proj.map_act, he0]
  exact Subtype.ext n.2

theorem W20_rigid {k : Type} [CommRing k] {Λ : AssocAlg k} (N : LeftMod Λ) (n₀ : N.Carrier)
    (ε : Λ.Carrier) (L : N.Carrier → Λ.Carrier) (D D' : Λ.Carrier)
    (hLadd : ∀ x y, L (N.add x y) = Λ.add (L x) (L y))
    (hLlift : ∀ x, N.act (L x) n₀ = x) (hε : N.act ε n₀ = n₀)
    (hmul : ∀ r x, ∃ c c' : k,
      Λ.mul r (L x) = Λ.add (L (N.act r x)) (Λ.add (Λ.smul c D) (Λ.smul c' D')))
    (hkill : ∀ (E : LeftMod Λ) (ses : ShortExactSeq N E N) (e : E.Carrier),
      ses.proj.toFun e = n₀ →
      E.act D (E.act ε e) = E.zero ∧ E.act D' (E.act ε e) = E.zero) :
    IsRigid N := by
  intro E ses
  obtain ⟨e, he⟩ := ses.proj_surjective n₀
  obtain ⟨k1, k2⟩ := hkill E ses e he
  have hsm : ∀ (c : k) (X : Λ.Carrier), E.act X (E.act ε e) = E.zero →
      E.act (Λ.smul c X) (E.act ε e) = E.zero := by
    intro c X hX
    have : Λ.smul c X = Λ.mul (Λ.smul c Λ.one) X := by rw [Λ.smul_mul_left, Λ.one_mul]
    rw [this, E.mul_act, hX, W20_actz]
  refine ⟨⟨fun x => E.act (L x) (E.act ε e), fun x y => by rw [hLadd, E.add_act],
    fun r x => ?_⟩, fun x => ?_⟩
  · obtain ⟨c, c', h⟩ := hmul r x
    show E.act (L (N.act r x)) (E.act ε e) = E.act r (E.act (L x) (E.act ε e))
    rw [← E.mul_act r (L x), h, E.add_act, E.add_act, hsm c D k1, hsm c' D' k2, E.zero_add,
      E.add_comm, E.zero_add]
  · show ses.proj.toFun (E.act (L x) (E.act ε e)) = x
    rw [ses.proj.map_act, ses.proj.map_act, he, hε, hLlift]

theorem W20_kill1 {k : Type} [CommRing k] {Λ : AssocAlg k} {N E : LeftMod Λ}
    (ses : ShortExactSeq N E N) (y : E.Carrier) (u : Λ.Carrier)
    (hy : ses.proj.toFun y = N.zero) (hu : E.act u y = y)
    (hN : ∀ m, N.act u m = m → m = N.zero) : y = E.zero := by
  obtain ⟨m, rfl⟩ := (ses.exact y).1 hy
  rw [← ses.inj.map_act] at hu
  have h1 := ses.inj_injective _ _ hu
  rw [hN m h1, W20_homz]

theorem W20_kill2 {k : Type} [CommRing k] {Λ : AssocAlg k} {N E : LeftMod Λ}
    (ses : ShortExactSeq N E N) (y : E.Carrier) (u v : Λ.Carrier)
    (hy : ses.proj.toFun y = N.zero) (hu : E.act u y = y) (hv : E.act v y = E.zero)
    (hN : ∀ m, N.act u m = m → N.act v m = N.zero → m = N.zero) : y = E.zero := by
  obtain ⟨m, rfl⟩ := (ses.exact y).1 hy
  rw [← ses.inj.map_act] at hu hv
  have h1 := ses.inj_injective _ _ hu
  have h2 := ses.inj_injective _ _ (hv.trans (W20_homz ses.inj).symm)
  rw [hN m h1 h2, W20_homz]

theorem W20_a1fexp {k : Type} [CommRing k] (f : DualElem (pathAlgA1 k)) (x : k) :
    f.toFun x = x * f.toFun (1 : k) := by
  have h := f.map_smul x (1 : k)
  have e : (pathAlgA1 k).smul x (1 : k) = x := mul_one x
  rw [e] at h
  exact h

def W20_E1m (k : Type) [CommRing k] : LeftMod (trivialExt (pathAlgA1 k)) where
  Carrier := k × k
  zero := (0, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1, -x.2)
  act r x := ((show k from r.1) * x.1, r.2.toFun (1 : k) * x.1 + (show k from r.1) * x.2)
  add_assoc _ _ _ := Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm _ _ := Prod.ext (add_comm _ _) (add_comm _ _)
  zero_add _ := Prod.ext (zero_add _) (zero_add _)
  neg_add_cancel _ := Prod.ext (neg_add_cancel _) (neg_add_cancel _)
  act_add r x y := by
    obtain ⟨a, f⟩ := r
    change k at a
    simp only [Prod.mk.injEq]
    constructor <;> ring
  add_act r s x := by
    obtain ⟨a, f⟩ := r
    obtain ⟨b, g⟩ := s
    change k at a b
    simp only [trivialExt, pathAlgA1, dualAdd, Prod.mk.injEq]
    constructor <;> ring
  mul_act r s x := by
    obtain ⟨a, f⟩ := r
    obtain ⟨b, g⟩ := s
    change k at a b
    simp only [trivialExt, trivMul, pathAlgA1, dualAdd, dualLeftAct, dualRightAct,
      Prod.mk.injEq, one_mul, mul_one]
    rw [W20_a1fexp g a, W20_a1fexp f b]
    constructor <;> ring
  one_act x := by
    obtain ⟨x1, x2⟩ := x
    simp only [trivialExt, pathAlgA1, dualZero]
    simp

def W20_ses1 (k : Type) [CommRing k] : ShortExactSeq (simpleA1 k) (W20_E1m k) (simpleA1 k) where
  inj :=
    { toFun := fun v => ((0 : k), v)
      map_add := fun x y => by
        simp only [W20_E1m, simpleA1, Prod.mk.injEq]
        simp
      map_act := fun r x => by
        obtain ⟨a, f⟩ := r
        change k at a
        simp only [W20_E1m, simpleA1, Prod.mk.injEq]
        simp }
  proj :=
    { toFun := fun x => Prod.fst x
      map_add := fun _ _ => rfl
      map_act := fun _ _ => rfl }
  inj_injective x y h := congrArg Prod.snd h
  proj_surjective n := ⟨(n, (0 : k)), rfl⟩
  exact e := by
    constructor
    · intro h
      exact ⟨Prod.snd e, Prod.ext h.symm rfl⟩
    · rintro ⟨m, rfl⟩
      rfl

theorem W20_p3 (k : Type) [CommRing k] (h1 : (1 : k) ≠ 0) :
    DualSeparates (pathAlgA1 k) ∧ ¬ IsRigid (simpleA1 k) := by
  refine ⟨fun a ha => ha ⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl⟩, fun h => ?_⟩
  obtain ⟨s, hs⟩ := h (W20_E1m k) (W20_ses1 k)
  let ε : (trivialExt (pathAlgA1 k)).Carrier :=
    ((0 : k), ⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl⟩)
  have hm := s.map_act ε (1 : k)
  have hz : (simpleA1 k).act ε (1 : k) = (simpleA1 k).zero := by
    show (0 : k) * 1 = 0
    simp
  rw [hz, W20_homz] at hm
  have h3 := congrArg Prod.snd hm
  have hs1 : Prod.fst (s.toFun (1 : k)) = 1 := hs (1 : k)
  change (0 : k) = 1 * Prod.fst (s.toFun (1 : k)) + 0 * Prod.snd (s.toFun (1 : k)) at h3
  rw [hs1] at h3
  simp at h3
  exact h1 h3.symm

def W20_D {k : Type} [CommRing k] (a b c : k) : DualElem (pathAlgA2 k) where
  toFun x := a * x.a0 + b * x.a1 + c * x.a2
  map_add x y := by
    show a * (x.a0 + y.a0) + b * (x.a1 + y.a1) + c * (x.a2 + y.a2) =
      (a * x.a0 + b * x.a1 + c * x.a2) + (a * y.a0 + b * y.a1 + c * y.a2)
    ring
  map_smul r x := by
    show a * (r * x.a0) + b * (r * x.a1) + c * (r * x.a2) = r * (a * x.a0 + b * x.a1 + c * x.a2)
    ring

def W20_c0 {k : Type} [CommRing k] (f : DualElem (pathAlgA2 k)) : k := f.toFun (⟨1, 0, 0⟩ : ElemA2 k)
def W20_c1 {k : Type} [CommRing k] (f : DualElem (pathAlgA2 k)) : k := f.toFun (⟨0, 1, 0⟩ : ElemA2 k)
def W20_c2 {k : Type} [CommRing k] (f : DualElem (pathAlgA2 k)) : k := f.toFun (⟨0, 0, 1⟩ : ElemA2 k)

theorem W20_fexp {k : Type} [CommRing k] (f : DualElem (pathAlgA2 k)) (x : ElemA2 k) :
    f.toFun x = x.a0 * W20_c0 f + x.a1 * W20_c1 f + x.a2 * W20_c2 f := by
  obtain ⟨a, b, c⟩ := x
  have hx : (pathAlgA2 k).add ((pathAlgA2 k).add ((pathAlgA2 k).smul a (⟨1, 0, 0⟩ : ElemA2 k))
      ((pathAlgA2 k).smul b (⟨0, 1, 0⟩ : ElemA2 k))) ((pathAlgA2 k).smul c (⟨0, 0, 1⟩ : ElemA2 k)) =
      (⟨a, b, c⟩ : ElemA2 k) := by
    show (⟨a * 1 + b * 0 + c * 0, a * 0 + b * 1 + c * 0, a * 0 + b * 0 + c * 1⟩ : ElemA2 k) =
      ⟨a, b, c⟩
    congr 1 <;> ring
  have hX := congrArg f.toFun hx
  have h := f.map_add ((pathAlgA2 k).add ((pathAlgA2 k).smul a (⟨1, 0, 0⟩ : ElemA2 k))
      ((pathAlgA2 k).smul b (⟨0, 1, 0⟩ : ElemA2 k))) ((pathAlgA2 k).smul c (⟨0, 0, 1⟩ : ElemA2 k))
  have h' := f.map_add ((pathAlgA2 k).smul a (⟨1, 0, 0⟩ : ElemA2 k))
      ((pathAlgA2 k).smul b (⟨0, 1, 0⟩ : ElemA2 k))
  have s1 : f.toFun ((pathAlgA2 k).smul a (⟨1, 0, 0⟩ : ElemA2 k)) = a * W20_c0 f :=
    f.map_smul a _
  have s2 : f.toFun ((pathAlgA2 k).smul b (⟨0, 1, 0⟩ : ElemA2 k)) = b * W20_c1 f :=
    f.map_smul b _
  have s3 : f.toFun ((pathAlgA2 k).smul c (⟨0, 0, 1⟩ : ElemA2 k)) = c * W20_c2 f :=
    f.map_smul c _
  show f.toFun (⟨a, b, c⟩ : ElemA2 k) = a * W20_c0 f + b * W20_c1 f + c * W20_c2 f
  linear_combination -hX + h + h' + s1 + s2 + s3

theorem W20_lext {k : Type} [CommRing k] {r s : (trivialExt (pathAlgA2 k)).Carrier}
    (h0 : r.1.a0 = s.1.a0) (h1 : r.1.a1 = s.1.a1) (h2 : r.1.a2 = s.1.a2)
    (hd : ∀ z : ElemA2 k, r.2.toFun z = s.2.toFun z) : r = s := by
  obtain ⟨⟨a0, a1, a2⟩, f⟩ := r
  obtain ⟨⟨b0, b1, b2⟩, g⟩ := s
  have hfg : f = g := W20d_ext hd
  simp only at h0 h1 h2
  subst h0 h1 h2 hfg
  rfl

section W20s
variable {k : Type} [CommRing k]
theorem W20s_m0 (x y : (trivialExt (pathAlgA2 k)).Carrier) :
    ((trivialExt (pathAlgA2 k)).mul x y).1.a0 = x.1.a0 * y.1.a0 := rfl
theorem W20s_m1 (x y : (trivialExt (pathAlgA2 k)).Carrier) :
    ((trivialExt (pathAlgA2 k)).mul x y).1.a1 = x.1.a1 * y.1.a1 := rfl
theorem W20s_m2 (x y : (trivialExt (pathAlgA2 k)).Carrier) :
    ((trivialExt (pathAlgA2 k)).mul x y).1.a2 = x.1.a2 * y.1.a0 + x.1.a1 * y.1.a2 := rfl
theorem W20s_md (x y : (trivialExt (pathAlgA2 k)).Carrier) (z : ElemA2 k) :
    ((trivialExt (pathAlgA2 k)).mul x y).2.toFun z =
      y.2.toFun ((pathAlgA2 k).mul z x.1) + x.2.toFun ((pathAlgA2 k).mul y.1 z) := rfl
theorem W20s_Am (x y : ElemA2 k) :
    (pathAlgA2 k).mul x y = (⟨x.a0 * y.a0, x.a1 * y.a1, x.a2 * y.a0 + x.a1 * y.a2⟩ : ElemA2 k) := rfl
theorem W20s_a0 (x y : (trivialExt (pathAlgA2 k)).Carrier) :
    ((trivialExt (pathAlgA2 k)).add x y).1.a0 = x.1.a0 + y.1.a0 := rfl
theorem W20s_a1 (x y : (trivialExt (pathAlgA2 k)).Carrier) :
    ((trivialExt (pathAlgA2 k)).add x y).1.a1 = x.1.a1 + y.1.a1 := rfl
theorem W20s_a2 (x y : (trivialExt (pathAlgA2 k)).Carrier) :
    ((trivialExt (pathAlgA2 k)).add x y).1.a2 = x.1.a2 + y.1.a2 := rfl
theorem W20s_ad (x y : (trivialExt (pathAlgA2 k)).Carrier) (z : ElemA2 k) :
    ((trivialExt (pathAlgA2 k)).add x y).2.toFun z = x.2.toFun z + y.2.toFun z := rfl
theorem W20s_s0 (c : k) (x : (trivialExt (pathAlgA2 k)).Carrier) :
    ((trivialExt (pathAlgA2 k)).smul c x).1.a0 = c * x.1.a0 := rfl
theorem W20s_s1 (c : k) (x : (trivialExt (pathAlgA2 k)).Carrier) :
    ((trivialExt (pathAlgA2 k)).smul c x).1.a1 = c * x.1.a1 := rfl
theorem W20s_s2 (c : k) (x : (trivialExt (pathAlgA2 k)).Carrier) :
    ((trivialExt (pathAlgA2 k)).smul c x).1.a2 = c * x.1.a2 := rfl
theorem W20s_sd (c : k) (x : (trivialExt (pathAlgA2 k)).Carrier) (z : ElemA2 k) :
    ((trivialExt (pathAlgA2 k)).smul c x).2.toFun z = c * x.2.toFun z := rfl
theorem W20s_z0 : (trivialExt (pathAlgA2 k)).zero.1.a0 = 0 := rfl
theorem W20s_z1 : (trivialExt (pathAlgA2 k)).zero.1.a1 = 0 := rfl
theorem W20s_z2 : (trivialExt (pathAlgA2 k)).zero.1.a2 = 0 := rfl
theorem W20s_zd (z : ElemA2 k) : (trivialExt (pathAlgA2 k)).zero.2.toFun z = 0 := rfl
theorem W20s_D (a b c : k) (z : ElemA2 k) :
    (W20_D a b c).toFun z = a * z.a0 + b * z.a1 + c * z.a2 := rfl
theorem W20s_dz (z : ElemA2 k) : (dualZero (pathAlgA2 k)).toFun z = 0 := rfl
theorem W20s_S1 (r : (trivialExt (pathAlgA2 k)).Carrier) (v : k) :
    (simpleA2_1 k).act r v = r.1.a0 * v := rfl
theorem W20s_S2 (r : (trivialExt (pathAlgA2 k)).Carrier) (v : k) :
    (simpleA2_2 k).act r v = r.1.a1 * v := rfl
theorem W20s_U12 (r : (trivialExt (pathAlgA2 k)).Carrier) (x : k × k) :
    (uniserial12 k).act r x = (r.1.a0 * x.1, r.1.a2 * x.1 + r.1.a1 * x.2) := rfl
theorem W20s_U21 (r : (trivialExt (pathAlgA2 k)).Carrier) (x : k × k) :
    (uniserial21 k).act r x = (r.1.a1 * x.1, r.2.toFun (⟨0, 0, 1⟩ : ElemA2 k) * x.1 + r.1.a0 * x.2) :=
  rfl
end W20s

def W20_e1 (k : Type) [CommRing k] : (trivialExt (pathAlgA2 k)).Carrier :=
  ((⟨1, 0, 0⟩ : ElemA2 k), dualZero (pathAlgA2 k))
def W20_e2 (k : Type) [CommRing k] : (trivialExt (pathAlgA2 k)).Carrier :=
  ((⟨0, 1, 0⟩ : ElemA2 k), dualZero (pathAlgA2 k))
def W20_al (k : Type) [CommRing k] : (trivialExt (pathAlgA2 k)).Carrier :=
  ((⟨0, 0, 1⟩ : ElemA2 k), dualZero (pathAlgA2 k))
def W20_d1 (k : Type) [CommRing k] : (trivialExt (pathAlgA2 k)).Carrier :=
  ((⟨0, 0, 0⟩ : ElemA2 k), W20_D 1 0 0)
def W20_d2 (k : Type) [CommRing k] : (trivialExt (pathAlgA2 k)).Carrier :=
  ((⟨0, 0, 0⟩ : ElemA2 k), W20_D 0 1 0)
def W20_d3 (k : Type) [CommRing k] : (trivialExt (pathAlgA2 k)).Carrier :=
  ((⟨0, 0, 0⟩ : ElemA2 k), W20_D 0 0 1)

theorem W20_pr1 (k : Type) [CommRing k] :
    (trivialExt (pathAlgA2 k)).mul (W20_e2 k) (W20_al k) = W20_al k ∧
    (trivialExt (pathAlgA2 k)).mul (W20_d3 k) (W20_al k) = W20_d1 k ∧
    (trivialExt (pathAlgA2 k)).mul (W20_e1 k) (W20_d3 k) = W20_d3 k ∧
    (trivialExt (pathAlgA2 k)).mul (W20_al k) (W20_d3 k) = W20_d2 k ∧
    (trivialExt (pathAlgA2 k)).mul (W20_al k) (W20_d1 k) = (trivialExt (pathAlgA2 k)).zero ∧
    (trivialExt (pathAlgA2 k)).mul (W20_e1 k) (W20_d1 k) = W20_d1 k ∧
    (trivialExt (pathAlgA2 k)).mul (W20_d3 k) (W20_d2 k) = (trivialExt (pathAlgA2 k)).zero ∧
    (trivialExt (pathAlgA2 k)).mul (W20_e2 k) (W20_d2 k) = W20_d2 k ∧
    (trivialExt (pathAlgA2 k)).mul (idemA2_1 k) (idemA2_1 k) = idemA2_1 k ∧
    (trivialExt (pathAlgA2 k)).mul (idemA2_2 k) (idemA2_2 k) = idemA2_2 k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  apply W20_lext <;> (try intro z) <;>
  simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul,
    dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, idemA2_1, idemA2_2] <;> ring

theorem W20_rS1 (k : Type) [CommRing k] : IsRigid (simpleA2_1 k) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := W20_pr1 k
  apply W20_rigid (simpleA2_1 k) (1 : k) (W20_e1 k)
    (fun v => ((⟨v, 0, 0⟩ : ElemA2 k), dualZero (pathAlgA2 k))) (W20_al k) (W20_d1 k)
  · intro x y
    change k at x y
    apply W20_lext <;> (try intro z) <;> simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21] <;> ring
  · intro x
    change k at x
    simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21] <;> ring
  · simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21] <;> ring
  · intro r x
    obtain ⟨⟨r0, r1, r2⟩, f⟩ := r
    change k at x
    refine ⟨r2 * x, x * W20_c0 f, ?_⟩
    apply W20_lext <;> (try intro z) <;> simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21] <;> (try simp only [W20_fexp]) <;> ring
  · intro E ses e he
    have hal : E.act (W20_al k) (E.act (W20_e1 k) e) = E.zero := by
      apply W20_kill1 ses _ (W20_e2 k)
      · rw [ses.proj.map_act, ses.proj.map_act, he]
        simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21] <;> ring
      · rw [← E.mul_act (W20_e2 k) (W20_al k), p1]
      · intro m hm
        change k at m
        simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21] at hm ⊢
        linear_combination -hm
    refine ⟨hal, ?_⟩
    rw [← p2, E.mul_act, hal, W20_actz]

theorem W20_rS2 (k : Type) [CommRing k] : IsRigid (simpleA2_2 k) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := W20_pr1 k
  apply W20_rigid (simpleA2_2 k) (1 : k) (W20_e2 k)
    (fun v => ((⟨0, v, 0⟩ : ElemA2 k), dualZero (pathAlgA2 k))) (W20_d2 k) (W20_d3 k)
  · intro x y
    change k at x y
    apply W20_lext <;> (try intro z) <;> simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21] <;> ring
  · intro x
    change k at x
    simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21] <;> ring
  · simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21] <;> ring
  · intro r x
    obtain ⟨⟨r0, r1, r2⟩, f⟩ := r
    change k at x
    refine ⟨x * W20_c1 f, x * W20_c2 f, ?_⟩
    apply W20_lext <;> (try intro z) <;> simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21] <;> (try simp only [W20_fexp]) <;> ring
  · intro E ses e he
    have hd3 : E.act (W20_d3 k) (E.act (W20_e2 k) e) = E.zero := by
      apply W20_kill1 ses _ (W20_e1 k)
      · rw [ses.proj.map_act, ses.proj.map_act, he]
        simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21] <;> ring
      · rw [← E.mul_act (W20_e1 k) (W20_d3 k), p3]
      · intro m hm
        change k at m
        simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21] at hm ⊢
        linear_combination -hm
    refine ⟨?_, hd3⟩
    rw [← p4, E.mul_act, hd3, W20_actz]

theorem W20_rU12 (k : Type) [CommRing k] : IsRigid (uniserial12 k) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := W20_pr1 k
  apply W20_rigid (uniserial12 k) ((1 : k), (0 : k)) (W20_e1 k)
    (fun x => ((⟨Prod.fst x, 0, Prod.snd x⟩ : ElemA2 k), dualZero (pathAlgA2 k)))
    (W20_d1 k) (W20_d1 k)
  · intro x y
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    apply W20_lext <;> (try intro z) <;> simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21] <;> ring
  · intro x
    obtain ⟨x1, x2⟩ := x
    simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21, Prod.mk.injEq]
    constructor <;> ring
  · simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21, Prod.mk.injEq]
    constructor <;> ring
  · intro r x
    obtain ⟨⟨r0, r1, r2⟩, f⟩ := r
    obtain ⟨x1, x2⟩ := x
    refine ⟨x1 * W20_c0 f + x2 * W20_c2 f, 0, ?_⟩
    apply W20_lext <;> (try intro z) <;> simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21] <;> (try simp only [W20_fexp]) <;> ring
  · intro E ses e he
    have hd1 : E.act (W20_d1 k) (E.act (W20_e1 k) e) = E.zero := by
      apply W20_kill2 ses _ (W20_e1 k) (W20_al k)
      · rw [ses.proj.map_act, ses.proj.map_act, he]
        simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21, Prod.mk.injEq]
        constructor <;> ring
      · rw [← E.mul_act (W20_e1 k) (W20_d1 k), p6]
      · rw [← E.mul_act (W20_al k) (W20_d1 k), p5, W20_zact]
      · intro m h1 h2
        obtain ⟨m1, m2⟩ := m
        simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21, Prod.mk.injEq] at h1 h2 ⊢
        obtain ⟨h1a, h1b⟩ := h1
        obtain ⟨h2a, h2b⟩ := h2
        constructor
        · linear_combination h2b
        · linear_combination -h1b
    exact ⟨hd1, hd1⟩

theorem W20_rU21 (k : Type) [CommRing k] : IsRigid (uniserial21 k) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := W20_pr1 k
  apply W20_rigid (uniserial21 k) ((1 : k), (0 : k)) (W20_e2 k)
    (fun x => ((⟨0, Prod.fst x, 0⟩ : ElemA2 k), W20_D 0 0 (Prod.snd x)))
    (W20_d2 k) (W20_d2 k)
  · intro x y
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    apply W20_lext <;> (try intro z) <;> simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21] <;> ring
  · intro x
    obtain ⟨x1, x2⟩ := x
    simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21, Prod.mk.injEq]
    constructor <;> ring
  · simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21, Prod.mk.injEq]
    constructor <;> ring
  · intro r x
    obtain ⟨⟨r0, r1, r2⟩, f⟩ := r
    obtain ⟨x1, x2⟩ := x
    refine ⟨x2 * r2 + x1 * W20_c1 f, 0, ?_⟩
    apply W20_lext <;> (try intro z) <;> simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21] <;> (try simp only [W20_fexp]) <;> ring
  · intro E ses e he
    have hd2 : E.act (W20_d2 k) (E.act (W20_e2 k) e) = E.zero := by
      apply W20_kill2 ses _ (W20_e2 k) (W20_d3 k)
      · rw [ses.proj.map_act, ses.proj.map_act, he]
        simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21, Prod.mk.injEq]
        constructor <;> ring
      · rw [← E.mul_act (W20_e2 k) (W20_d2 k), p8]
      · rw [← E.mul_act (W20_d3 k) (W20_d2 k), p7, W20_zact]
      · intro m h1 h2
        obtain ⟨m1, m2⟩ := m
        simp only [trivialExt, trivMul, pathAlgA2, dualAdd, dualLeftAct, dualRightAct, dualSmul, dualZero, W20_D, W20_e1, W20_e2, W20_al, W20_d1, W20_d2, W20_d3, simpleA2_1, simpleA2_2, uniserial12, uniserial21, Prod.mk.injEq] at h1 h2 ⊢
        obtain ⟨h1a, h1b⟩ := h1
        obtain ⟨h2a, h2b⟩ := h2
        constructor
        · linear_combination h2b
        · linear_combination -h1b
    exact ⟨hd2, hd2⟩

theorem W20_sep2 (k : Type) [CommRing k] : DualSeparates (pathAlgA2 k) := by
  intro a ha
  have h0 := ha (W20_D 1 0 0)
  have h1 := ha (W20_D 0 1 0)
  have h2 := ha (W20_D 0 0 1)
  obtain ⟨a0, a1, a2⟩ := a
  simp only [W20_D] at h0 h1 h2
  show (⟨a0, a1, a2⟩ : ElemA2 k) = ⟨0, 0, 0⟩
  have e0 : a0 = 0 := by linear_combination h0
  have e1 : a1 = 0 := by linear_combination h1
  have e2 : a2 = 0 := by linear_combination h2
  rw [e0, e1, e2]

theorem OMA.solution : type_of% @OMA.S_mo_261749.main := by
  refine ⟨fun k _ A => W20_p1 A, fun k _ Λ e he M E ses => W20_p2 Λ e he M E ses,
    fun k _ h1 => W20_p3 k h1, fun k _ => ⟨W20_sep2 k, W20_rS1 k, W20_rS2 k, W20_rU12 k,
    W20_rU21 k, fun E ses => W20_p2 _ _ (W20_pr1 k).2.2.2.2.2.2.2.2.1 _ E ses,
    fun E ses => W20_p2 _ _ (W20_pr1 k).2.2.2.2.2.2.2.2.2 _ E ses⟩⟩
