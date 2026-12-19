import OMAStatements.S_mo_235470
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_235470

namespace OMA.P235

section GH
variable {A B : Type} [Group A] [Group B]

@[simp] theorem gh_mul (f : GroupHom A B) (x y : A) : f.toFun (x * y) = f.toFun x * f.toFun y :=
  f.map_mul x y

@[simp] theorem gh_one (f : GroupHom A B) : f.toFun 1 = 1 := by
  have h := f.map_mul 1 1
  rw [one_mul] at h
  simpa using h

@[simp] theorem gh_inv (f : GroupHom A B) (x : A) : f.toFun x⁻¹ = (f.toFun x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← f.map_mul, inv_mul_cancel, gh_one]

def cHom : GroupHom A B := ⟨fun _ => 1, fun _ _ => (mul_one 1).symm⟩

end GH

def cm {G : Type} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹


structure QD (G : Type) [Group G] where
  P : G → Prop
  Bm : G → Prop
  p1 : P 1
  pm : ∀ {x y}, P x → P y → P (x * y)
  pi : ∀ {x}, P x → P x⁻¹
  b1 : Bm 1
  bm : ∀ {x y}, Bm x → Bm y → Bm (x * y)
  bi : ∀ {x}, Bm x → Bm x⁻¹
  bn : ∀ {z x}, P z → Bm x → Bm (z * x * z⁻¹)

namespace QD
variable {G : Type} [Group G] (D : QD G)

def rel : {a // D.P a} → {a // D.P a} → Prop := fun x y => D.Bm (x.1⁻¹ * y.1)

def Zs : Subgroup G where
  carrier := {x | D.P x}
  one_mem' := D.p1
  mul_mem' := D.pm
  inv_mem' := D.pi

def Bs : Subgroup G where
  carrier := {x | D.Bm x}
  one_mem' := D.b1
  mul_mem' := D.bm
  inv_mem' := D.bi

def K : Subgroup D.Zs := D.Bs.subgroupOf D.Zs

instance K_normal : D.K.Normal := ⟨fun n hn g => by
  rw [K, Subgroup.mem_subgroupOf] at hn ⊢
  exact D.bn g.2 hn⟩

def eqv : Quot D.rel ≃ D.Zs ⧸ D.K where
  toFun := Quot.lift (fun x => ((⟨x.1, x.2⟩ : D.Zs) : D.Zs ⧸ D.K)) (by
    intro a b h
    apply QuotientGroup.eq.mpr
    rw [K, Subgroup.mem_subgroupOf]
    exact h)
  invFun := fun q => Quotient.liftOn' q (fun z => Quot.mk D.rel ⟨z.1, z.2⟩) (by
    intro a b h
    apply Quot.sound
    have := QuotientGroup.leftRel_apply.mp h
    rw [K, Subgroup.mem_subgroupOf] at this
    exact this)
  left_inv := by intro q; induction q using Quot.ind; rfl
  right_inv := by intro q; induction q using QuotientGroup.induction_on; rfl

abbrev grp : Group (Quot D.rel) := D.eqv.group

theorem mul_mk (x y : {a // D.P a}) :
    D.grp.mul (Quot.mk _ x) (Quot.mk _ y) = Quot.mk D.rel ⟨x.1 * y.1, D.pm x.2 y.2⟩ := rfl

theorem one_eq : D.grp.one = Quot.mk D.rel ⟨1, D.p1⟩ := rfl

theorem mk_eq (x y : {a // D.P a}) : Quot.mk D.rel x = Quot.mk D.rel y ↔ D.Bm (x.1⁻¹ * y.1) := by
  constructor
  · intro h
    have h2 := congrArg D.eqv h
    have h3 := QuotientGroup.eq.mp h2
    rw [K, Subgroup.mem_subgroupOf] at h3
    exact h3
  · intro h; exact Quot.sound h

theorem mk_eq_one (x : {a // D.P a}) : Quot.mk D.rel x = D.grp.one ↔ D.Bm x.1 := by
  rw [one_eq, mk_eq]
  constructor
  · intro h; have := D.bi h; simpa using this
  · intro h; have := D.bi h; simpa using this

theorem comm (h : ∀ x y, D.P x → D.P y → D.Bm ((x * y)⁻¹ * (y * x))) (u v : Quot D.rel) :
    D.grp.mul u v = D.grp.mul v u := by
  induction u using Quot.ind with | _ x => ?_
  induction v using Quot.ind with | _ y => ?_
  rw [mul_mk, mul_mk]
  exact Quot.sound (h _ _ x.2 y.2)

def hom {G' : Type} [Group G'] (E : QD G') (φ : {a // D.P a} → {b // E.P b})
    (hB : ∀ x y, D.Bm (x.1⁻¹ * y.1) → E.Bm ((φ x).1⁻¹ * (φ y).1))
    (hm : ∀ x y, (φ ⟨x.1 * y.1, D.pm x.2 y.2⟩).1 = (φ x).1 * (φ y).1) :
    @GroupHom (Quot D.rel) (Quot E.rel) D.grp E.grp :=
  @GroupHom.mk _ _ D.grp E.grp
  (Quot.lift (fun x => Quot.mk E.rel (φ x)) (fun x y h => (E.mk_eq _ _).mpr (hB x y h))) (by
    intro u v
    induction u using Quot.ind
    induction v using Quot.ind
    exact congrArg _ (Subtype.ext (hm _ _)))

theorem hom_mk {G' : Type} [Group G'] (E : QD G') (φ : {a // D.P a} → {b // E.P b}) hB hm
    (x : {a // D.P a}) : @GroupHom.toFun _ _ D.grp E.grp (D.hom E φ hB hm) (Quot.mk _ x) = Quot.mk _ (φ x) := rfl

end QD

section Faces
variable (S : SimplicialGroup)

theorem ds00 {k : ℕ} {h1 : 0 ≤ k + 1} {h2 : 0 ≤ k} (a : S.G k) :
    (S.d k 0 h1).toFun ((S.s k 0 h2).toFun a) = a := S.d_s_eq k 0 h2 a
theorem ds10 {k : ℕ} {h1 : 1 ≤ k + 1} {h2 : 0 ≤ k} (a : S.G k) :
    (S.d k 1 h1).toFun ((S.s k 0 h2).toFun a) = a := S.d_s_succ k 0 h2 a
theorem dsS0 {k i : ℕ} {h1 : i + 2 ≤ k + 2} {h2 : 0 ≤ k + 1} (a : S.G (k + 1)) :
    (S.d (k + 1) (i + 2) h1).toFun ((S.s (k + 1) 0 h2).toFun a) =
      (S.s k 0 (Nat.zero_le k)).toFun ((S.d k (i + 1) (by omega)).toFun a) :=
  S.d_s_gt k (i + 2) 0 h1 h2 (by omega) a
theorem d0s1 {k : ℕ} {h1 : 0 ≤ k + 2} {h2 : 1 ≤ k + 1} (a : S.G (k + 1)) :
    (S.d (k + 1) 0 h1).toFun ((S.s (k + 1) 1 h2).toFun a) =
      (S.s k 0 (Nat.zero_le k)).toFun ((S.d k 0 (Nat.zero_le (k + 1))).toFun a) :=
  S.d_s_lt k 0 1 (by omega) h2 (by omega) a
theorem d1s1 {k : ℕ} {h1 : 1 ≤ k + 2} {h2 : 1 ≤ k + 1} (a : S.G (k + 1)) :
    (S.d (k + 1) 1 h1).toFun ((S.s (k + 1) 1 h2).toFun a) = a := S.d_s_eq (k + 1) 1 h2 a
theorem d2s1 {k : ℕ} {h1 : 2 ≤ k + 2} {h2 : 1 ≤ k + 1} (a : S.G (k + 1)) :
    (S.d (k + 1) 2 h1).toFun ((S.s (k + 1) 1 h2).toFun a) = a := S.d_s_succ (k + 1) 1 h2 a
theorem dS3s1 {k i : ℕ} {h1 : i + 3 ≤ k + 2} {h2 : 1 ≤ k + 1} (a : S.G (k + 1)) :
    (S.d (k + 1) (i + 3) h1).toFun ((S.s (k + 1) 1 h2).toFun a) =
      (S.s k 1 (by omega)).toFun ((S.d k (i + 2) (by omega)).toFun a) :=
  S.d_s_gt k (i + 3) 1 h1 h2 (by omega) a
theorem d0s2 {k : ℕ} {h1 : 0 ≤ k + 3} {h2 : 2 ≤ k + 2} (a : S.G (k + 2)) :
    (S.d (k + 2) 0 h1).toFun ((S.s (k + 2) 2 h2).toFun a) =
      (S.s (k + 1) 1 (by omega)).toFun ((S.d (k + 1) 0 (by omega)).toFun a) :=
  S.d_s_lt (k + 1) 0 2 (by omega) h2 (by omega) a
theorem d1s2 {k : ℕ} {h1 : 1 ≤ k + 3} {h2 : 2 ≤ k + 2} (a : S.G (k + 2)) :
    (S.d (k + 2) 1 h1).toFun ((S.s (k + 2) 2 h2).toFun a) =
      (S.s (k + 1) 1 (by omega)).toFun ((S.d (k + 1) 1 (by omega)).toFun a) :=
  S.d_s_lt (k + 1) 1 2 (by omega) h2 (by omega) a
theorem d2s2 {k : ℕ} {h1 : 2 ≤ k + 3} {h2 : 2 ≤ k + 2} (a : S.G (k + 2)) :
    (S.d (k + 2) 2 h1).toFun ((S.s (k + 2) 2 h2).toFun a) = a := S.d_s_eq (k + 2) 2 h2 a
theorem d3s2 {k : ℕ} {h1 : 3 ≤ k + 3} {h2 : 2 ≤ k + 2} (a : S.G (k + 2)) :
    (S.d (k + 2) 3 h1).toFun ((S.s (k + 2) 2 h2).toFun a) = a := S.d_s_succ (k + 2) 2 h2 a
theorem dS4s2 {k i : ℕ} {h1 : i + 4 ≤ k + 3} {h2 : 2 ≤ k + 2} (a : S.G (k + 2)) :
    (S.d (k + 2) (i + 4) h1).toFun ((S.s (k + 2) 2 h2).toFun a) =
      (S.s (k + 1) 2 (by omega)).toFun ((S.d (k + 1) (i + 3) (by omega)).toFun a) :=
  S.d_s_gt (k + 1) (i + 4) 2 h1 h2 (by omega) a
theorem d0d0 {k : ℕ} {h1 : 0 ≤ k + 1} {h2 : 0 ≤ k + 2} (x : S.G (k + 2)) :
    (S.d k 0 h1).toFun ((S.d (k + 1) 0 h2).toFun x) =
      (S.d k 0 h1).toFun ((S.d (k + 1) 1 (by omega)).toFun x) :=
  (S.d_d k 0 1 h1 (by omega) (by omega) x).symm
theorem dSd0 {k i : ℕ} {h1 : i + 1 ≤ k + 1} {h2 : 0 ≤ k + 2} (x : S.G (k + 2)) :
    (S.d k (i + 1) h1).toFun ((S.d (k + 1) 0 h2).toFun x) =
      (S.d k 0 (by omega)).toFun ((S.d (k + 1) (i + 2) (by omega)).toFun x) :=
  (S.d_d k 0 (i + 2) (by omega) (by omega) (by omega) x).symm

end Faces

section Moore
variable (S : SimplicialGroup)

theorem mm_one (n : ℕ) : mooreMem S n 1 := by
  cases n with
  | zero => trivial
  | succ k => intro i hi; exact gh_one _

theorem mm_mul {n : ℕ} {x y : S.G n} (hx : mooreMem S n x) (hy : mooreMem S n y) :
    mooreMem S n (x * y) := by
  cases n with
  | zero => trivial
  | succ k => intro i hi; rw [gh_mul, hx i hi, hy i hi, one_mul]

theorem mm_inv {n : ℕ} {x : S.G n} (hx : mooreMem S n x) : mooreMem S n x⁻¹ := by
  cases n with
  | zero => trivial
  | succ k => intro i hi; rw [gh_inv, hx i hi, inv_one]

theorem bd_conj {n : ℕ} (g x : S.G n) (hx : mooreBoundaryMem S n x) :
    mooreBoundaryMem S n (g * x * g⁻¹) := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨(S.s n 0 (Nat.zero_le n)).toFun g * y * ((S.s n 0 (Nat.zero_le n)).toFun g)⁻¹, ?_, ?_⟩
  · intro i hi
    rcases i with _ | i
    · simp only [gh_mul, gh_inv]
      rw [ds10, hy 0 hi]; group
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [gh_mul, gh_inv]
      rw [dsS0, hy (i + 1) hi]; group
  · simp only [gh_mul, gh_inv]
    rw [ds00]

theorem bd_one (n : ℕ) : mooreBoundaryMem S n 1 := ⟨1, mm_one S _, gh_one _⟩

theorem bd_mul {n : ℕ} {x y : S.G n} (hx : mooreBoundaryMem S n x) (hy : mooreBoundaryMem S n y) :
    mooreBoundaryMem S n (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a * b, mm_mul S ha hb, gh_mul _ _ _⟩

theorem bd_inv {n : ℕ} {x : S.G n} (hx : mooreBoundaryMem S n x) : mooreBoundaryMem S n x⁻¹ := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨a⁻¹, mm_inv S ha, gh_inv _ _⟩

theorem bd_mm {n : ℕ} {x : S.G n} (hx : mooreBoundaryMem S n x) : mooreMem S n x := by
  obtain ⟨y, hy, rfl⟩ := hx
  cases n with
  | zero => trivial
  | succ k =>
    intro i hi
    rw [dSd0, hy (i + 1) (by omega), gh_one]

theorem bd_cyc {n : ℕ} {x : S.G n} (hx : mooreBoundaryMem S n x) : mooreCycleMem S n x := by
  cases n with
  | zero => trivial
  | succ k =>
    refine ⟨bd_mm S hx, ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    rw [d0d0, hy 0 (by omega), gh_one]

theorem cyc_one (n : ℕ) : mooreCycleMem S n 1 := by
  cases n with
  | zero => trivial
  | succ k => exact ⟨mm_one S _, gh_one _⟩

theorem cyc_mul {n : ℕ} {x y : S.G n} (hx : mooreCycleMem S n x) (hy : mooreCycleMem S n y) :
    mooreCycleMem S n (x * y) := by
  cases n with
  | zero => trivial
  | succ k => exact ⟨mm_mul S hx.1 hy.1, by rw [gh_mul, hx.2, hy.2, one_mul]⟩

theorem cyc_inv {n : ℕ} {x : S.G n} (hx : mooreCycleMem S n x) : mooreCycleMem S n x⁻¹ := by
  cases n with
  | zero => trivial
  | succ k => exact ⟨mm_inv S hx.1, by rw [gh_inv, hx.2, inv_one]⟩


theorem peif {k : ℕ} (a b : S.G (k + 1)) (ha : mooreMem S (k + 1) a) (hb : mooreMem S (k + 1) b) :
    mooreBoundaryMem S (k + 1)
      (cm ((S.s k 0 (Nat.zero_le k)).toFun ((S.d k 0 (Nat.zero_le (k + 1))).toFun a)) b * cm b a) := by
  refine ⟨cm ((S.s (k + 1) 1 (by omega)).toFun a) ((S.s (k + 1) 0 (by omega)).toFun b) *
      cm ((S.s (k + 1) 0 (by omega)).toFun b) ((S.s (k + 1) 0 (by omega)).toFun a), ?_, ?_⟩
  · intro i hi
    rcases i with _ | _ | i
    · simp only [cm, gh_mul, gh_inv]
      rw [d1s1, ds10, ds10]; group
    · simp only [cm, gh_mul, gh_inv]
      rw [d2s1, dsS0, dsS0, ha 0 (by omega), hb 0 (by omega)]; simp
    · simp only [cm, gh_mul, gh_inv]
      rw [dS3s1, dsS0, dsS0, ha (i + 1) (by omega)]; simp
  · simp only [cm, gh_mul, gh_inv]
    rw [d0s1, ds00, ds00]

theorem d0_mm {k : ℕ} {x : S.G (k + 1)} (hx : mooreMem S (k + 1) x) :
    mooreMem S k ((S.d k 0 (Nat.zero_le (k + 1))).toFun x) :=
  bd_mm S ⟨x, hx, rfl⟩

theorem cm_mm {n : ℕ} (g h : S.G n) (hh : mooreMem S n h) : mooreMem S n (cm g h) := by
  cases n with
  | zero => trivial
  | succ k => intro i hi; simp only [cm, gh_mul, gh_inv]; rw [hh i hi]; group

theorem peif2 {k : ℕ} (y : S.G (k + 2)) (e : S.G (k + 1)) (hy : mooreMem S (k + 2) y)
    (he : mooreMem S (k + 1) e) :
    mooreBoundaryMem S (k + 2)
      (cm ((S.s (k + 1) 0 (by omega)).toFun ((S.d (k + 1) 0 (by omega)).toFun y))
          ((S.s (k + 1) 0 (by omega)).toFun e) *
        (cm y ((S.s (k + 1) 0 (by omega)).toFun e))⁻¹ *
        (cm ((S.s (k + 1) 1 (by omega)).toFun ((S.d (k + 1) 0 (by omega)).toFun y))
          ((S.s (k + 1) 0 (by omega)).toFun e))⁻¹) := by
  refine ⟨cm ((S.s (k + 2) 1 (by omega)).toFun y)
        ((S.s (k + 2) 0 (by omega)).toFun ((S.s (k + 1) 0 (by omega)).toFun e)) *
      (cm ((S.s (k + 2) 0 (by omega)).toFun y)
        ((S.s (k + 2) 0 (by omega)).toFun ((S.s (k + 1) 0 (by omega)).toFun e)))⁻¹ *
      (cm ((S.s (k + 2) 2 (by omega)).toFun y)
        ((S.s (k + 2) 0 (by omega)).toFun ((S.s (k + 1) 0 (by omega)).toFun e)))⁻¹, ?_, ?_⟩
  · intro i hi
    rcases i with _ | _ | _ | i
    · simp only [cm, gh_mul, gh_inv]
      rw [d1s1, ds10, ds10, d1s2, hy 0 (by omega)]; simp
    · simp only [cm, gh_mul, gh_inv]
      rw [d2s1, dsS0, dsS0, ds10, d2s2, hy 0 (by omega)]; simp
    · simp only [cm, gh_mul, gh_inv]
      rw [dS3s1, dsS0, dsS0, dsS0, d3s2, hy 1 (by omega), he 0 (by omega)]; simp
    · simp only [cm, gh_mul, gh_inv]
      rw [dS3s1, dsS0, dsS0, dsS0, dS4s2, hy (i + 2) (by omega), he (i + 1) (by omega)]; simp
  · simp only [cm, gh_mul, gh_inv]
    rw [d0s1, ds00, ds00, d0s2]

theorem peif3 {k : ℕ} (h e : S.G (k + 1)) (hh : mooreMem S (k + 1) h)
    (he : mooreMem S (k + 1) e) :
    mooreMem S (k + 2)
      ((cm ((S.s (k + 1) 1 (by omega)).toFun h) ((S.s (k + 1) 0 (by omega)).toFun e))⁻¹ *
        cm ((S.s (k + 1) 0 (by omega)).toFun h) ((S.s (k + 1) 0 (by omega)).toFun e)) := by
  intro i hi
  rcases i with _ | _ | i
  · simp only [cm, gh_mul, gh_inv]
    rw [d1s1, ds10, ds10]; group
  · simp only [cm, gh_mul, gh_inv]
    rw [d2s1, dsS0, dsS0, hh 0 (by omega), he 0 (by omega)]; simp
  · simp only [cm, gh_mul, gh_inv]
    rw [dS3s1, dsS0, dsS0, hh (i + 1) (by omega), he (i + 1) (by omega)]; simp

end Moore

theorem sp_cm {G : Type} [Group G] (P : SubgroupP G) {a b : G} (ha : P.mem a) (hb : P.mem b) :
    P.mem (cm a b) :=
  P.mul_mem (P.mul_mem (P.mul_mem ha hb) (P.inv_mem ha)) (P.inv_mem hb)

section Rel
variable (S : SimplicialGroup) (H : SimplicialSubgroup S)

theorem rc_one (n : ℕ) : relCycleMem S H n 1 :=
  ⟨mm_one S _, by rw [gh_one]; exact (H.sub n).one_mem⟩

theorem rc_mul {n : ℕ} {x y : S.G (n + 1)} (hx : relCycleMem S H n x) (hy : relCycleMem S H n y) :
    relCycleMem S H n (x * y) :=
  ⟨mm_mul S hx.1 hy.1, by rw [gh_mul]; exact (H.sub n).mul_mem hx.2 hy.2⟩

theorem rc_inv {n : ℕ} {x : S.G (n + 1)} (hx : relCycleMem S H n x) : relCycleMem S H n x⁻¹ :=
  ⟨mm_inv S hx.1, by rw [gh_inv]; exact (H.sub n).inv_mem hx.2⟩

theorem rb_one (n : ℕ) : relBoundaryMem S H n 1 :=
  ⟨1, 1, bd_one S _, mm_one S _, (H.sub _).one_mem, (one_mul 1).symm⟩

theorem rb_mul {n : ℕ} {x y : S.G (n + 1)} (hx : relBoundaryMem S H n x)
    (hy : relBoundaryMem S H n y) : relBoundaryMem S H n (x * y) := by
  obtain ⟨b1, h1, hb1, hm1, hH1, rfl⟩ := hx
  obtain ⟨b2, h2, hb2, hm2, hH2, rfl⟩ := hy
  refine ⟨b1 * (h1 * b2 * h1⁻¹), h1 * h2, bd_mul S hb1 (bd_conj S _ _ hb2), mm_mul S hm1 hm2,
    (H.sub _).mul_mem hH1 hH2, by group⟩

theorem rb_inv {n : ℕ} {x : S.G (n + 1)} (hx : relBoundaryMem S H n x) :
    relBoundaryMem S H n x⁻¹ := by
  obtain ⟨b, h, hb, hm, hH, rfl⟩ := hx
  refine ⟨h⁻¹ * b⁻¹ * h⁻¹⁻¹, h⁻¹, bd_conj S _ _ (bd_inv S hb), mm_inv S hm,
    (H.sub _).inv_mem hH, by group⟩

theorem rb_rc {n : ℕ} {x : S.G (n + 1)} (hx : relBoundaryMem S H n x) : relCycleMem S H n x := by
  obtain ⟨b, h, hb, hm, hH, rfl⟩ := hx
  refine ⟨mm_mul S (bd_mm S hb) hm, ?_⟩
  rw [gh_mul, (bd_cyc S hb).2, one_mul]
  exact H.d_closed _ _ _ _ hH

theorem rb_conj {n : ℕ} {z x : S.G (n + 1)} (hz : relCycleMem S H n z)
    (hx : relBoundaryMem S H n x) : relBoundaryMem S H n (z * x * z⁻¹) := by
  obtain ⟨b, h, hb, hm, hH, rfl⟩ := hx
  have W := peif S z h hz.1 hm
  set c := (S.s n 0 (Nat.zero_le n)).toFun ((S.d n 0 (Nat.zero_le (n + 1))).toFun z)
  have hc : (H.sub (n + 1)).mem c := H.s_closed _ _ _ _ hz.2
  refine ⟨z * b * z⁻¹ * (cm c h * cm h z)⁻¹, cm c h * h,
    bd_mul S (bd_conj S _ _ hb) (bd_inv S W), mm_mul S (cm_mm S _ _ hm) hm,
    (H.sub _).mul_mem (sp_cm _ hc hH) hH, ?_⟩
  simp only [cm]; group

theorem rb_comm {k : ℕ} {x y : S.G (k + 2)} (hx : relCycleMem S H (k + 1) x)
    (hy : relCycleMem S H (k + 1) y) : relBoundaryMem S H (k + 1) ((x * y)⁻¹ * (y * x)) := by
  have ha := rc_inv S H hx
  have hb := rc_inv S H hy
  set a := x⁻¹
  set b := y⁻¹
  have W := peif S a b ha.1 hb.1
  set e := (S.d (k + 1) 0 (Nat.zero_le (k + 2))).toFun a with he_def
  have heN : mooreMem S (k + 1) e := d0_mm S ha.1
  have P := peif2 S b e hb.1 heN
  set hb' := (S.d (k + 1) 0 (Nat.zero_le (k + 2))).toFun b
  have hbN : mooreMem S (k + 1) hb' := d0_mm S hb.1
  have E := peif3 S hb' e hbN heN
  set c := (S.s (k + 1) 0 (Nat.zero_le (k + 1))).toFun e
  set A := cm ((S.s (k + 1) 0 (Nat.zero_le (k + 1))).toFun hb') c
  set B := cm ((S.s (k + 1) 1 (by omega)).toFun hb') c
  have hcH : (H.sub (k + 2)).mem c := H.s_closed _ _ _ _ ha.2
  have hbH : (H.sub (k + 1)).mem hb' := hb.2
  have hAH : (H.sub (k + 2)).mem A := sp_cm _ (H.s_closed _ _ _ _ hbH) hcH
  have hBH : (H.sub (k + 2)).mem B := sp_cm _ (H.s_closed _ _ _ _ hbH) hcH
  refine ⟨(B⁻¹ * (A * (cm b c)⁻¹ * B⁻¹)⁻¹ * B⁻¹⁻¹) *
      ((B⁻¹ * A) * (cm c b * cm b a) * (B⁻¹ * A)⁻¹), B⁻¹ * A,
    bd_mul S (bd_conj S _ _ (bd_inv S P)) (bd_conj S _ _ W), E,
    (H.sub _).mul_mem ((H.sub _).inv_mem hBH) hAH, ?_⟩
  simp only [a, b, cm]; group

end Rel

def absQD (S : SimplicialGroup) (n : ℕ) : QD (S.G n) where
  P := mooreCycleMem S n
  Bm := mooreBoundaryMem S n
  p1 := cyc_one S n
  pm := cyc_mul S
  pi := cyc_inv S
  b1 := bd_one S n
  bm := bd_mul S
  bi := bd_inv S
  bn := fun _ hx => bd_conj S _ _ hx

def relQD (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : ℕ) : QD (S.G (n + 1)) where
  P := relCycleMem S H n
  Bm := relBoundaryMem S H n
  p1 := rc_one S H n
  pm := rc_mul S H
  pi := rc_inv S H
  b1 := rb_one S H n
  bm := rb_mul S H
  bi := rb_inv S H
  bn := rb_conj S H

abbrev gPi (S : SimplicialGroup) (n : ℕ) : Group (OMA.S_mo_235470.PiType S n) := (absQD S n).grp
abbrev gRel (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : ℕ) : Group (PiRelType S H n) :=
  (relQD S H n).grp

theorem abs_comm (S : SimplicialGroup) (k : ℕ) (u v : OMA.S_mo_235470.PiType S (k + 1)) :
    (gPi S (k + 1)).mul u v = (gPi S (k + 1)).mul v u := by
  apply QD.comm
  intro x y hx hy
  change mooreCycleMem S (k + 1) x at hx
  change mooreCycleMem S (k + 1) y at hy
  change mooreBoundaryMem S (k + 1) _
  have ha := cyc_inv S hx
  have hb := cyc_inv S hy
  have W := peif S x⁻¹ y⁻¹ ha.1 hb.1
  rw [ha.2, gh_one] at W
  have e : (x * y)⁻¹ * (y * x) = cm 1 y⁻¹ * cm y⁻¹ x⁻¹ := by simp only [cm]; group
  rw [e]; exact W

theorem part1 : ∀ (S : SimplicialGroup),
      (∀ (n : Nat) (z x : S.G n),
        mooreMem S n z → mooreBoundaryMem S n x → mooreBoundaryMem S n (z * x * z⁻¹)) ∧
      (∀ (n : Nat),
        ∃ (grpZ : Group {a : S.G n // mooreCycleMem S n a})
          (grpPi : Group (OMA.S_mo_235470.PiType S n)),
          (∀ x y : {a : S.G n // mooreCycleMem S n a}, (grpZ.mul x y).1 = x.1 * y.1) ∧
          @IsInducedGroupOp _ _ grpZ (piMk S n) grpPi ∧
          (n ≥ 1 → ∀ u v : OMA.S_mo_235470.PiType S n, grpPi.mul u v = grpPi.mul v u)) := by
  intro S
  refine ⟨fun n z x _ hx => bd_conj S z x hx, fun n => ?_⟩
  refine ⟨subgroupGroup ⟨mooreCycleMem S n, cyc_one S n, cyc_mul S, cyc_inv S⟩, gPi S n,
    fun x y => rfl, ⟨rfl, fun x y => rfl⟩, ?_⟩
  intro hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact abs_comm S k

section Sub
variable (S : SimplicialGroup) (H : SimplicialSubgroup S)

theorem mmT {n : ℕ} (y : (subSimplicialGroup S H).G n) :
    mooreMem (subSimplicialGroup S H) n y ↔ mooreMem S n y.1 := by
  cases n with
  | zero => exact Iff.rfl
  | succ k =>
    constructor
    · intro h i hi; exact congrArg Subtype.val (h i hi)
    · intro h i hi; exact Subtype.ext (h i hi)

theorem bdT {n : ℕ} (x : (subSimplicialGroup S H).G n) :
    mooreBoundaryMem (subSimplicialGroup S H) n x ↔
      ∃ y : S.G (n + 1), (H.sub (n + 1)).mem y ∧ mooreMem S (n + 1) y ∧
        (S.d n 0 (Nat.zero_le (n + 1))).toFun y = x.1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.1, y.2, (mmT S H y).mp hy, rfl⟩
  · rintro ⟨y, hyH, hy, he⟩
    exact ⟨⟨y, hyH⟩, (mmT S H ⟨y, hyH⟩).mpr hy, Subtype.ext he⟩

theorem cycT {n : ℕ} (x : (subSimplicialGroup S H).G n) :
    mooreCycleMem (subSimplicialGroup S H) n x ↔ mooreCycleMem S n x.1 := by
  cases n with
  | zero => exact Iff.rfl
  | succ k =>
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(mmT S H x).mp h1, congrArg Subtype.val h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(mmT S H x).mpr h1, Subtype.ext h2⟩

abbrev gH (n : ℕ) : Group (OMA.S_mo_235470.PiType (subSimplicialGroup S H) n) :=
  gPi (subSimplicialGroup S H) n

def iM (n : ℕ) : @GroupHom (OMA.S_mo_235470.PiType (subSimplicialGroup S H) n)
    (OMA.S_mo_235470.PiType S n) (gH S H n) (gPi S n) :=
  (absQD (subSimplicialGroup S H) n).hom (absQD S n) (fun x => ⟨x.1.1, (cycT S H x.1).mp x.2⟩)
    (fun x y h => by
      obtain ⟨z, _, hz, he⟩ := (bdT S H _).mp h
      exact ⟨z, hz, he⟩)
    (fun x y => rfl)

def jM (n : ℕ) : @GroupHom (OMA.S_mo_235470.PiType S (n + 1)) (PiRelType S H n)
    (gPi S (n + 1)) (gRel S H n) :=
  (absQD S (n + 1)).hom (relQD S H n)
    (fun x => ⟨x.1, x.2.1, by rw [x.2.2]; exact (H.sub n).one_mem⟩)
    (fun x y h => ⟨x.1⁻¹ * y.1, 1, h, mm_one S _, (H.sub _).one_mem, (mul_one _).symm⟩)
    (fun x y => rfl)

theorem d0_cycT {n : ℕ} (x : S.G (n + 1)) (hx : relCycleMem S H n x) :
    mooreCycleMem (subSimplicialGroup S H) n ⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun x, hx.2⟩ :=
  (cycT S H _).mpr (bd_cyc S ⟨x, hx.1, rfl⟩)

def dM (n : ℕ) : @GroupHom (PiRelType S H n) (OMA.S_mo_235470.PiType (subSimplicialGroup S H) n)
    (gRel S H n) (gH S H n) :=
  (relQD S H n).hom (absQD (subSimplicialGroup S H) n)
    (fun x => ⟨⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun x.1, x.2.2⟩, d0_cycT S H x.1 x.2⟩)
    (fun x y h => by
      obtain ⟨b, hh, hb, hm, hH, he⟩ := h
      apply (bdT S H _).mpr
      refine ⟨hh, hH, hm, ?_⟩
      have h1 : (S.d n 0 (Nat.zero_le (n + 1))).toFun hh =
          ((S.d n 0 (Nat.zero_le (n + 1))).toFun x.1)⁻¹ * (S.d n 0 (Nat.zero_le (n + 1))).toFun y.1 := by
        rw [show hh = b⁻¹ * (x.1⁻¹ * y.1) by rw [he]; group, gh_mul, gh_inv, (bd_cyc S hb).2,
          inv_one, one_mul, gh_mul, gh_inv]
      exact h1)
    (fun x y => Subtype.ext (gh_mul _ _ _))

end Sub

theorem bdT_one (S : SimplicialGroup) (H : SimplicialSubgroup S) {n : ℕ}
    (x : (subSimplicialGroup S H).G n) (hx : x.1 = 1) :
    mooreBoundaryMem (subSimplicialGroup S H) n x :=
  (bdT S H x).mpr ⟨1, (H.sub _).one_mem, mm_one S _, by rw [gh_one, hx]⟩

theorem part2 : ∀ (S : SimplicialGroup) (H : SimplicialSubgroup S),
      ∃ (grpPiS : ∀ n, Group (OMA.S_mo_235470.PiType S n))
        (grpPiH : ∀ n, Group (OMA.S_mo_235470.PiType (subSimplicialGroup S H) n))
        (grpPiRel : ∀ n, Group (PiRelType S H n))
        (iMap : ∀ n, @GroupHom (OMA.S_mo_235470.PiType (subSimplicialGroup S H) n) (OMA.S_mo_235470.PiType S n) (grpPiH n) (grpPiS n))
        (jMap : ∀ n, @GroupHom (OMA.S_mo_235470.PiType S (n + 1)) (PiRelType S H n) (grpPiS (n + 1)) (grpPiRel n))
        (dMap : ∀ n, @GroupHom (PiRelType S H n) (OMA.S_mo_235470.PiType (subSimplicialGroup S H) n) (grpPiRel n) (grpPiH n)),
        (∀ (n : Nat) (z x : S.G (n + 1)),
          relCycleMem S H n z → relBoundaryMem S H n x → relBoundaryMem S H n (z * x * z⁻¹)) ∧
        (∀ (n : Nat) (x y : {a : S.G (n + 1) // relCycleMem S H n a}),
          ∃ hxy : relCycleMem S H n (x.1 * y.1),
            (grpPiRel n).mul (piRelMk S H n x) (piRelMk S H n y) = piRelMk S H n ⟨x.1 * y.1, hxy⟩) ∧
        (∀ (n : Nat) (x : {a : (subSimplicialGroup S H).G n // mooreCycleMem (subSimplicialGroup S H) n a}),
          ∃ hx : mooreCycleMem S n x.1.1,
            (iMap n).toFun (piMk (subSimplicialGroup S H) n x) = piMk S n ⟨x.1.1, hx⟩) ∧
        (∀ (n : Nat) (x : {a : S.G (n + 1) // mooreCycleMem S (n + 1) a}),
          ∃ hx : relCycleMem S H n x.1,
            (jMap n).toFun (piMk S (n + 1) x) = piRelMk S H n ⟨x.1, hx⟩) ∧
        (∀ (n : Nat) (x : {a : S.G (n + 1) // relCycleMem S H n a}),
          ∃ hx : mooreCycleMem (subSimplicialGroup S H) n ⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun x.1, x.2.2⟩,
            (dMap n).toFun (piRelMk S H n x) =
              piMk (subSimplicialGroup S H) n ⟨⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun x.1, x.2.2⟩, hx⟩) ∧
        (∀ (n : Nat), n ≥ 1 → ∀ u v : PiRelType S H n,
          (grpPiRel n).mul u v = (grpPiRel n).mul v u) ∧
        (∀ (n : Nat) (x : OMA.S_mo_235470.PiType S (n + 1)),
          (∃ y, (iMap (n + 1)).toFun y = x) ↔ (jMap n).toFun x = (grpPiRel n).one) ∧
        (∀ (n : Nat) (x : PiRelType S H n),
          (∃ y, (jMap n).toFun y = x) ↔ (dMap n).toFun x = (grpPiH n).one) ∧
        (∀ (n : Nat) (x : OMA.S_mo_235470.PiType (subSimplicialGroup S H) n),
          (∃ y, (dMap n).toFun y = x) ↔ (iMap n).toFun x = (grpPiS n).one) := by
  intro S H
  refine ⟨gPi S, gH S H, gRel S H, iM S H, jM S H, dM S H, fun n z x hz hx => rb_conj S H hz hx,
    fun n x y => ⟨_, rfl⟩, fun n x => ⟨_, rfl⟩, fun n x => ⟨_, rfl⟩, fun n x => ⟨_, rfl⟩,
    ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact QD.comm (relQD S H (k + 1)) (fun x y hx hy => rb_comm S H hx hy)
  · intro n x
    constructor
    · rintro ⟨y, rfl⟩
      induction y using Quot.ind with | _ y => ?_
      apply (QD.mk_eq_one (relQD S H n) _).mpr
      exact ⟨1, y.1.1, bd_one S _, ((cycT S H _).mp y.2).1, y.1.2, (one_mul _).symm⟩
    · induction x using Quot.ind with | _ x => ?_
      intro h
      obtain ⟨b, hh, hb, hm, hH, he⟩ := (QD.mk_eq_one (relQD S H n) _).mp h
      have hcyc : mooreCycleMem S (n + 1) hh := by
        refine ⟨hm, ?_⟩
        rw [show hh = b⁻¹ * x.1 by rw [he]; group, gh_mul, gh_inv, (bd_cyc S hb).2, x.2.2]
        simp
      refine ⟨Quot.mk _ ⟨⟨hh, hH⟩, (cycT S H _).mpr hcyc⟩, ?_⟩
      apply (QD.mk_eq (absQD S (n + 1)) _ _).mpr
      show mooreBoundaryMem S (n + 1) (hh⁻¹ * x.1)
      rw [show hh⁻¹ * x.1 = hh⁻¹ * b * hh⁻¹⁻¹ by rw [he]; group]
      exact bd_conj S _ _ hb
  · intro n x
    constructor
    · rintro ⟨y, rfl⟩
      induction y using Quot.ind with | _ y => ?_
      apply (QD.mk_eq_one (absQD (subSimplicialGroup S H) n) _).mpr
      exact bdT_one S H _ y.2.2
    · induction x using Quot.ind with | _ x => ?_
      intro h
      obtain ⟨hh, hH, hm, he⟩ := (bdT S H _).mp ((QD.mk_eq_one (absQD (subSimplicialGroup S H) n) _).mp h)
      have hcyc : mooreCycleMem S (n + 1) (x.1 * hh⁻¹) := by
        refine ⟨mm_mul S x.2.1 (mm_inv S hm), ?_⟩
        rw [gh_mul, gh_inv, he]
        exact mul_inv_cancel _
      refine ⟨Quot.mk _ ⟨x.1 * hh⁻¹, hcyc⟩, ?_⟩
      apply (QD.mk_eq (relQD S H n) _ _).mpr
      show relBoundaryMem S H n ((x.1 * hh⁻¹)⁻¹ * x.1)
      exact ⟨1, hh, bd_one S _, hm, hH, by group⟩
  · intro n x
    constructor
    · rintro ⟨y, rfl⟩
      induction y using Quot.ind with | _ y => ?_
      apply (QD.mk_eq_one (absQD S n) _).mpr
      exact ⟨y.1, y.2.1, rfl⟩
    · induction x using Quot.ind with | _ x => ?_
      intro h
      obtain ⟨y, hy, he⟩ := (QD.mk_eq_one (absQD S n) _).mp h
      have hrc : relCycleMem S H n y := ⟨hy, by rw [he]; exact x.1.2⟩
      refine ⟨Quot.mk _ ⟨y, hrc⟩, ?_⟩
      exact congrArg (Quot.mk _) (Subtype.ext (Subtype.ext he))

section P3c
variable {S A : SimplicialGroup} (q : SimplicialHom S A)

theorem q_mm {n : ℕ} {x : S.G n} (hx : mooreMem S n x) : mooreMem A n ((q.level n).toFun x) := by
  cases n with
  | zero => trivial
  | succ k => intro i hi; rw [← q.comm_d, hx i hi, gh_one]

theorem q_bd {n : ℕ} {x : S.G n} (hx : mooreBoundaryMem S n x) :
    mooreBoundaryMem A n ((q.level n).toFun x) := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨_, q_mm q hy, (q.comm_d _ _ _ _).symm⟩

theorem q_rc (H : SimplicialSubgroup S) {n : ℕ} {x : S.G (n + 1)} (hx : relCycleMem S H n x) :
    relCycleMem A (imageSubgroup q H) n ((q.level (n + 1)).toFun x) :=
  ⟨q_mm q hx.1, ⟨_, hx.2, q.comm_d _ _ _ _⟩⟩

theorem q_rb (H : SimplicialSubgroup S) {n : ℕ} {x : S.G (n + 1)} (hx : relBoundaryMem S H n x) :
    relBoundaryMem A (imageSubgroup q H) n ((q.level (n + 1)).toFun x) := by
  obtain ⟨b, h, hb, hm, hH, rfl⟩ := hx
  exact ⟨_, _, q_bd q hb, q_mm q hm, ⟨h, hH, rfl⟩, gh_mul _ _ _⟩

def hR (H : SimplicialSubgroup S) (n : ℕ) :
    @GroupHom (PiRelType S H n) (PiRelType A (imageSubgroup q H) n) (gRel S H n)
      (gRel A (imageSubgroup q H) n) :=
  (relQD S H n).hom (relQD A (imageSubgroup q H) n) (fun x => ⟨_, q_rc q H x.2⟩)
    (fun x y h => by
      have := q_rb q H h
      rw [gh_mul, gh_inv] at this
      exact this)
    (fun x y => gh_mul _ _ _)

end P3c

theorem it_face (S : SimplicialGroup) (g : S.G 0) :
    ∀ (k i : ℕ) (hi : i ≤ k + 1), (S.d k i hi).toFun (iterS0 S (k + 1) g) = iterS0 S k g := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rcases i with _ | _ | i
    · exact ds00 S _
    · exact ds10 S _
    · omega
  | succ m ih =>
    intro i hi
    rcases i with _ | _ | i
    · exact ds00 S _
    · exact ds10 S _
    · show (S.d (m + 1) (i + 2) hi).toFun ((S.s (m + 1) 0 (Nat.zero_le _)).toFun (iterS0 S (m + 1) g)) = _
      rw [dsS0, ih (i + 1) (by omega)]
      rfl

theorem it_mem (S : SimplicialGroup) (H : SimplicialSubgroup S) (g : S.G 0) (hg : (H.sub 0).mem g) :
    ∀ k, (H.sub k).mem (iterS0 S k g) := by
  intro k
  induction k with
  | zero => exact hg
  | succ m ih => exact H.s_closed _ _ _ _ ih

theorem part3c : ∀ (S A : SimplicialGroup) (q : SimplicialHom S A) (H : SimplicialSubgroup S),
       IsSimplicialAbelian A →
       let Hb := imageSubgroup q H
       ∃ (grpPiS : ∀ n, Group (OMA.S_mo_235470.PiType S n))
         (grpPiH : ∀ n, Group (OMA.S_mo_235470.PiType (subSimplicialGroup S H) n))
         (grpPiRel : ∀ n, Group (PiRelType S H n))
         (grpPiA : ∀ n, Group (OMA.S_mo_235470.PiType A n))
         (grpPiHb : ∀ n, Group (OMA.S_mo_235470.PiType (subSimplicialGroup A Hb) n))
         (grpPiRelA : ∀ n, Group (PiRelType A Hb n))
         (iS : ∀ n, @GroupHom (OMA.S_mo_235470.PiType (subSimplicialGroup S H) n) (OMA.S_mo_235470.PiType S n) (grpPiH n) (grpPiS n))
         (jS : ∀ n, @GroupHom (OMA.S_mo_235470.PiType S (n + 1)) (PiRelType S H n) (grpPiS (n + 1)) (grpPiRel n))
         (dS : ∀ n, @GroupHom (PiRelType S H n) (OMA.S_mo_235470.PiType (subSimplicialGroup S H) n) (grpPiRel n) (grpPiH n))
         (iA : ∀ n, @GroupHom (OMA.S_mo_235470.PiType (subSimplicialGroup A Hb) n) (OMA.S_mo_235470.PiType A n) (grpPiHb n) (grpPiA n))
         (jA : ∀ n, @GroupHom (OMA.S_mo_235470.PiType A (n + 1)) (PiRelType A Hb n) (grpPiA (n + 1)) (grpPiRelA n))
         (dA : ∀ n, @GroupHom (PiRelType A Hb n) (OMA.S_mo_235470.PiType (subSimplicialGroup A Hb) n) (grpPiRelA n) (grpPiHb n))
         (hAbs : ∀ n, @GroupHom (OMA.S_mo_235470.PiType S n) (OMA.S_mo_235470.PiType A n) (grpPiS n) (grpPiA n))
         (hSub : ∀ n, @GroupHom (OMA.S_mo_235470.PiType (subSimplicialGroup S H) n) (OMA.S_mo_235470.PiType (subSimplicialGroup A Hb) n) (grpPiH n) (grpPiHb n))
         (hRel : ∀ n, @GroupHom (PiRelType S H n) (PiRelType A Hb n) (grpPiRel n) (grpPiRelA n)),
         (∀ (n : Nat) (x : {a : S.G (n + 1) // relCycleMem S H n a}),
           ∃ hqx : relCycleMem A Hb n ((q.level (n + 1)).toFun x.1),
             (hRel n).toFun (piRelMk S H n x) =
               piRelMk A Hb n ⟨(q.level (n + 1)).toFun x.1, hqx⟩) ∧
         (∀ n x, (hAbs n).toFun ((iS n).toFun x) = (iA n).toFun ((hSub n).toFun x)) ∧
         (∀ n x, (hRel n).toFun ((jS n).toFun x) = (jA n).toFun ((hAbs (n + 1)).toFun x)) ∧
         (∀ n x, (hSub n).toFun ((dS n).toFun x) = (dA n).toFun ((hRel n).toFun x)) ∧
         (∀ (n : Nat) (g : S.G 0) (_ : (H.sub 0).mem g)
           (x : {a : S.G (n + 1) // relCycleMem S H n a}),
           let gS := iterS0 S (n + 1) g
           ∃ hconj : relCycleMem S H n (gS * x.1 * gS⁻¹),
             (hRel n).toFun (piRelMk S H n ⟨gS * x.1 * gS⁻¹, hconj⟩) =
               (hRel n).toFun (piRelMk S H n x)) := by
  intro S A q H hA
  refine ⟨gPi S, gH S H, gRel S H, gPi A, gH A _, gRel A _,
    fun n => @cHom _ _ (gH S H n) (gPi S n), fun n => @cHom _ _ (gPi S (n + 1)) (gRel S H n),
    fun n => @cHom _ _ (gRel S H n) (gH S H n), fun n => @cHom _ _ (gH A _ n) (gPi A n),
    fun n => @cHom _ _ (gPi A (n + 1)) (gRel A _ n), fun n => @cHom _ _ (gRel A _ n) (gH A _ n),
    fun n => @cHom _ _ (gPi S n) (gPi A n), fun n => @cHom _ _ (gH S H n) (gH A _ n),
    hR q H, fun n x => ⟨_, rfl⟩, fun n x => rfl, fun n x => @gh_one _ _ (gRel S H n) (gRel A _ n) _,
    fun n x => rfl, ?_⟩
  intro n g hg x
  have hconj : relCycleMem S H n (iterS0 S (n + 1) g * x.1 * (iterS0 S (n + 1) g)⁻¹) := by
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [gh_mul, gh_mul, gh_inv, it_face, x.2.1 i hi]; group
    · rw [gh_mul, gh_mul, gh_inv, it_face]
      exact (H.sub n).mul_mem ((H.sub n).mul_mem (it_mem S H g hg n) x.2.2)
        ((H.sub n).inv_mem (it_mem S H g hg n))
  refine ⟨hconj, ?_⟩
  apply congrArg (Quot.mk _)
  apply Subtype.ext
  show (q.level (n + 1)).toFun (iterS0 S (n + 1) g * x.1 * (iterS0 S (n + 1) g)⁻¹) =
    (q.level (n + 1)).toFun x.1
  rw [gh_mul, gh_mul, gh_inv, hA _ ((q.level (n + 1)).toFun (iterS0 S (n + 1) g))]
  group

section P3b
variable (A : SimplicialGroup) (B : SimplicialSubgroup A)

def chQD (hA : IsSimplicialAbelian A) (n : ℕ) : QD (A.G n) where
  P := mooreMem A n
  Bm := (B.sub n).mem
  p1 := mm_one A n
  pm := mm_mul A
  pi := mm_inv A
  b1 := (B.sub n).one_mem
  bm := (B.sub n).mul_mem
  bi := (B.sub n).inv_mem
  bn := fun {z x} _ hx => by
    rw [hA n z x, mul_assoc, mul_inv_cancel, mul_one]; exact hx

abbrev gC (hA : IsSimplicialAbelian A) (n : ℕ) : Group (RelMooreChain A B n) := (chQD A B hA n).grp

def bdC (hA : IsSimplicialAbelian A) (n : ℕ) :
    @GroupHom (RelMooreChain A B (n + 1)) (RelMooreChain A B n) (gC A B hA (n + 1)) (gC A B hA n) :=
  (chQD A B hA (n + 1)).hom (chQD A B hA n) (fun x => ⟨_, d0_mm A x.2⟩)
    (fun x y h => by
      have := B.d_closed n 0 (Nat.zero_le _) _ h
      rw [gh_mul, gh_inv] at this
      exact this)
    (fun x y => gh_mul _ _ _)

theorem bdC_mk (hA : IsSimplicialAbelian A) (n : ℕ) (x : {a : A.G (n + 1) // mooreMem A (n + 1) a}) :
    @GroupHom.toFun _ _ (gC A B hA (n + 1)) (gC A B hA n) (bdC A B hA n) (Quot.mk _ x) =
      Quot.mk _ ⟨_, d0_mm A x.2⟩ := rfl

theorem out_rc (hA : IsSimplicialAbelian A) (n : ℕ) (c : RelMooreChain A B (n + 1))
    (hc : @GroupHom.toFun _ _ (gC A B hA (n + 1)) (gC A B hA n) (bdC A B hA n) c = (gC A B hA n).one) :
    relCycleMem A B n (Quot.out c).1 := by
  refine ⟨(Quot.out c).2, ?_⟩
  rw [← Quot.out_eq c, bdC_mk] at hc
  exact (QD.mk_eq_one (chQD A B hA n) _).mp hc

noncomputable def projC (hA : IsSimplicialAbelian A) (n : ℕ)
    (c : {c : RelMooreChain A B (n + 1) //
      @GroupHom.toFun _ _ (gC A B hA (n + 1)) (gC A B hA n) (bdC A B hA n) c = (gC A B hA n).one}) :
    PiRelType A B n :=
  Quot.mk _ ⟨_, out_rc A B hA n c.1 c.2⟩

theorem projC_mk (hA : IsSimplicialAbelian A) (n : ℕ) (x : {a : A.G (n + 1) // mooreMem A (n + 1) a})
    (hc) (hx : relCycleMem A B n x.1) :
    projC A B hA n ⟨Quot.mk _ x, hc⟩ = Quot.mk _ ⟨x.1, hx⟩ := by
  apply Quot.sound
  have h1 : Quot.mk (relChainRel A B (n + 1)) (Quot.out (Quot.mk (relChainRel A B (n + 1)) x)) =
      Quot.mk _ x := Quot.out_eq _
  have h2 := (QD.mk_eq (chQD A B hA (n + 1)) _ _).mp h1
  exact ⟨1, _, bd_one A _, mm_mul A (mm_inv A (Quot.out (Quot.mk (relChainRel A B (n + 1)) x)).2) x.2, h2, (one_mul _).symm⟩

theorem part3b : ∀ (A : SimplicialGroup) (B : SimplicialSubgroup A), IsSimplicialAbelian A →
       ∃ (grpC : ∀ n, Group (RelMooreChain A B n))
         (bd : ∀ n, @GroupHom (RelMooreChain A B (n + 1)) (RelMooreChain A B n) (grpC (n + 1)) (grpC n))
         (grpRel : ∀ n, Group (PiRelType A B n)),
         (∀ n (x : {a : A.G (n + 1) // mooreMem A (n + 1) a}),
           ∃ hdx : mooreMem A n ((A.d n 0 (Nat.zero_le (n + 1))).toFun x.1),
             (bd n).toFun (relChainMk A B (n + 1) x) =
               relChainMk A B n ⟨(A.d n 0 (Nat.zero_le (n + 1))).toFun x.1, hdx⟩) ∧
         (∀ n (x : RelMooreChain A B (n + 2)), (bd n).toFun ((bd (n + 1)).toFun x) = (grpC n).one) ∧
         (∀ n, IsRelMooreHomology A B n (grpC (n + 1)) (grpC n) (grpC (n + 2))
                 (bd n) (bd (n + 1)) (PiRelType A B n) (grpRel n)) := by
  intro A B hA
  refine ⟨gC A B hA, bdC A B hA, gRel A B, fun n x => ⟨_, rfl⟩, ?_, ?_⟩
  · intro n x
    induction x using Quot.ind with | _ x => ?_
    apply (QD.mk_eq_one (chQD A B hA n) _).mpr
    show (B.sub n).mem ((A.d n 0 _).toFun ((A.d (n + 1) 0 _).toFun x.1))
    rw [d0d0, x.2 0 (by omega), gh_one]
    exact (B.sub n).one_mem
  · intro n
    refine ⟨projC A B hA n, ?_, ?_, ?_, ?_⟩
    · exact projC_mk A B hA n ⟨1, mm_one A _⟩ _ (rc_one A B n)
    · rintro ⟨c1, h1⟩ ⟨c2, h2⟩
      induction c1 using Quot.ind with | _ x => ?_
      induction c2 using Quot.ind with | _ y => ?_
      have hx := out_rc A B hA n _ h1
      have hy := out_rc A B hA n _ h2
      rw [projC_mk A B hA n x h1 ⟨x.2, by
        have := (QD.mk_eq_one (chQD A B hA n) _).mp h1; exact this⟩]
      rw [projC_mk A B hA n y h2 ⟨y.2, by
        have := (QD.mk_eq_one (chQD A B hA n) _).mp h2; exact this⟩]
      exact projC_mk A B hA n ⟨x.1 * y.1, mm_mul A x.2 y.2⟩ _ _
    · intro m
      induction m using Quot.ind with | _ z => ?_
      refine ⟨⟨Quot.mk _ ⟨z.1, z.2.1⟩, (QD.mk_eq_one (chQD A B hA n) _).mpr z.2.2⟩, ?_⟩
      exact projC_mk A B hA n _ _ z.2
    · rintro ⟨c, hc⟩
      induction c using Quot.ind with | _ z => ?_
      have hz : relCycleMem A B n z.1 := ⟨z.2, (QD.mk_eq_one (chQD A B hA n) _).mp hc⟩
      rw [projC_mk A B hA n z hc hz]
      constructor
      · intro h
        obtain ⟨b, hh, ⟨y, hy, hyb⟩, hm, hH, he⟩ := (QD.mk_eq_one (relQD A B n) _).mp h
        refine ⟨Quot.mk _ ⟨y, hy⟩, ?_⟩
        apply (QD.mk_eq (chQD A B hA (n + 1)) _ _).mpr
        show (B.sub (n + 1)).mem (((A.d (n + 1) 0 _).toFun y)⁻¹ * z.1)
        rw [hyb, he, ← mul_assoc, inv_mul_cancel, one_mul]
        exact hH
      · rintro ⟨y, hy⟩
        induction y using Quot.ind with | _ w => ?_
        have h2 := (QD.mk_eq (chQD A B hA (n + 1)) _ _).mp hy
        apply (QD.mk_eq_one (relQD A B n) _).mpr
        exact ⟨_, _, ⟨w.1, w.2, rfl⟩, mm_mul A (mm_inv A (d0_mm A w.2)) z.2, h2, by group⟩

end P3b

section P3a
variable (S : SimplicialGroup)

def toMH {X Y : Type} [Group X] [Group Y] (f : GroupHom X Y) : X →* Y :=
  MonoidHom.mk' f.toFun f.map_mul

def abMap {X Y : Type} [Group X] [Group Y] (f : GroupHom X Y) :
    GroupHom (Abelianization X) (Abelianization Y) :=
  ⟨Abelianization.map (toMH f), fun x y => map_mul _ x y⟩

theorem abMap_of {X Y : Type} [Group X] [Group Y] (f : GroupHom X Y) (x : X) :
    (abMap f).toFun (Abelianization.of x) = Abelianization.of (f.toFun x) := rfl

theorem ab_ext {X Y : Type} [Group X] {f g : Abelianization X → Y}
    (h : ∀ x, f (Abelianization.of x) = g (Abelianization.of x)) : ∀ y, f y = g y := by
  intro y
  induction y using QuotientGroup.induction_on with | _ x => exact h x

def abS : SimplicialGroup where
  G := fun n => Abelianization (S.G n)
  grp := fun _ => inferInstance
  d := fun n i hi => abMap (S.d n i hi)
  s := fun n i hi => abMap (S.s n i hi)
  d_d := fun n i j hi hj hij => ab_ext (fun x => congrArg Abelianization.of (S.d_d n i j hi hj hij x))
  s_s := fun n i j hi hj hij => ab_ext (fun x => congrArg Abelianization.of (S.s_s n i j hi hj hij x))
  d_s_lt := fun m i j hi hj hij =>
    ab_ext (fun x => congrArg Abelianization.of (S.d_s_lt m i j hi hj hij x))
  d_s_eq := fun n j hj => ab_ext (fun x => congrArg Abelianization.of (S.d_s_eq n j hj x))
  d_s_succ := fun n j hj => ab_ext (fun x => congrArg Abelianization.of (S.d_s_succ n j hj x))
  d_s_gt := fun m i j hi hj hij =>
    ab_ext (fun x => congrArg Abelianization.of (S.d_s_gt m i j hi hj hij x))

def abQ : SimplicialHom S (abS S) where
  level := fun n => ⟨Abelianization.of, fun x y => map_mul _ x y⟩
  comm_d := fun _ _ _ _ => rfl
  comm_s := fun _ _ _ _ => rfl

abbrev cgOf (C : SimplicialGroup) (hC : IsSimplicialAbelian C) (n : ℕ) : CommGroup (C.G n) :=
  { C.grp n with mul_comm := hC n }

def liftL (C : SimplicialGroup) (hC : IsSimplicialAbelian C) (f : SimplicialHom S C) (n : ℕ) :
    GroupHom (Abelianization (S.G n)) (C.G n) :=
  letI := cgOf C hC n
  ⟨Abelianization.lift (MonoidHom.mk' (f.level n).toFun (f.level n).map_mul),
    fun x y => map_mul _ x y⟩

theorem liftL_of (C : SimplicialGroup) (hC : IsSimplicialAbelian C) (f : SimplicialHom S C) (n : ℕ)
    (x : S.G n) : (liftL S C hC f n).toFun (Abelianization.of x) = (f.level n).toFun x := by
  let := cgOf C hC n
  exact Abelianization.lift_apply_of _ x

theorem part3a : ∀ (S : SimplicialGroup), ∃ (A : SimplicialGroup) (q : SimplicialHom S A),
    IsAbelianization S A q := by
  intro S
  refine ⟨abS S, abQ S, fun n (x y : Abelianization (S.G n)) => mul_comm x y, ?_⟩
  intro C hC f
  refine ⟨⟨⟨liftL S C hC f, ?_, ?_⟩, fun n x => liftL_of S C hC f n x⟩, ?_⟩
  · intro n i hi
    apply ab_ext
    intro x
    show (liftL S C hC f n).toFun (Abelianization.of ((S.d n i hi).toFun x)) =
      (C.d n i hi).toFun ((liftL S C hC f (n + 1)).toFun (Abelianization.of x))
    rw [liftL_of, liftL_of, f.comm_d]
  · intro n i hi
    apply ab_ext
    intro x
    show (liftL S C hC f (n + 1)).toFun (Abelianization.of ((S.s n i hi).toFun x)) =
      (C.s n i hi).toFun ((liftL S C hC f n).toFun (Abelianization.of x))
    rw [liftL_of, liftL_of, f.comm_s]
  · intro g1 g2 h n
    exact ab_ext (fun x => h n x)

end P3a

section P4
variable (X : SimplicialSet)

def RS (n : ℕ) : Set (FreeGroup (X.S (n + 1))) :=
  Set.range (fun y : X.S n => FreeGroup.of (X.s n 0 (Nat.zero_le n) y))

abbrev LG (n : ℕ) : Type := FreeGroup (X.S (n + 1)) ⧸ Subgroup.normalClosure (RS X n)

def tau (n : ℕ) (x : X.S (n + 1)) : LG X n := QuotientGroup.mk (FreeGroup.of x)

theorem tau_s0 (n : ℕ) (y : X.S n) : tau X n (X.s n 0 (Nat.zero_le n) y) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨y, rfl⟩)

theorem tau_s0' (n : ℕ) (h : 0 ≤ n) (y : X.S n) : tau X n (X.s n 0 h y) = 1 := tau_s0 X n y

def liftG {n : ℕ} {K : Type} [Group K] (f : X.S (n + 1) → K)
    (hf : ∀ y, f (X.s n 0 (Nat.zero_le n) y) = 1) : LG X n →* K :=
  QuotientGroup.lift _ (FreeGroup.lift f) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨y, rfl⟩
    simp [MonoidHom.mem_ker, hf])

theorem liftG_tau {n : ℕ} {K : Type} [Group K] (f : X.S (n + 1) → K) hf (x : X.S (n + 1)) :
    liftG X f hf (tau X n x) = f x := by
  simp [liftG, tau]

theorem LG_ext {n : ℕ} {K : Type} [Group K] {φ ψ : LG X n →* K}
    (h : ∀ x, φ (tau X n x) = ψ (tau X n x)) : φ = ψ :=
  QuotientGroup.monoidHom_ext _ (FreeGroup.ext_hom _ _ h)

theorem Xd0s0 {k : ℕ} {h1 : 0 ≤ k + 1} {h2 : 0 ≤ k} (y : X.S k) : X.d k 0 h1 (X.s k 0 h2 y) = y :=
  X.d_s_eq k 0 h2 y
theorem Xd1s0 {k : ℕ} {h1 : 1 ≤ k + 1} {h2 : 0 ≤ k} (y : X.S k) : X.d k 1 h1 (X.s k 0 h2 y) = y :=
  X.d_s_succ k 0 h2 y
theorem XdSs0 {k i : ℕ} {h1 : i + 2 ≤ k + 2} {h2 : 0 ≤ k + 1} (y : X.S (k + 1)) :
    X.d (k + 1) (i + 2) h1 (X.s (k + 1) 0 h2 y) = X.s k 0 (Nat.zero_le k) (X.d k (i + 1) (by omega) y) :=
  X.d_s_gt k (i + 2) 0 h1 h2 (by omega) y
theorem XsS0 {n i : ℕ} {h1 : i + 1 ≤ n + 1} {h2 : 0 ≤ n} (y : X.S n) :
    X.s (n + 1) (i + 1) h1 (X.s n 0 h2 y) = X.s (n + 1) 0 (Nat.zero_le _) (X.s n i (by omega) y) :=
  (X.s_s n 0 i h2 (by omega) (Nat.zero_le _) y).symm

def fgen (n i : ℕ) (hi : i ≤ n + 1) : X.S (n + 2) → LG X n :=
  match i, hi with
  | 0, _ => fun x => tau X n (X.d (n + 1) 1 (by omega) x) * (tau X n (X.d (n + 1) 0 (by omega) x))⁻¹
  | i + 1, hi => fun x => tau X n (X.d (n + 1) (i + 2) (by omega) x)

theorem fgen_s0 (n i : ℕ) (hi : i ≤ n + 1) (y : X.S (n + 1)) :
    fgen X n i hi (X.s (n + 1) 0 (Nat.zero_le _) y) = 1 := by
  rcases i with _ | i
  · show tau X n _ * (tau X n _)⁻¹ = 1
    rw [Xd1s0, Xd0s0, mul_inv_cancel]
  · show tau X n _ = 1
    rw [XdSs0, tau_s0]

def dG (n i : ℕ) (hi : i ≤ n + 1) : LG X (n + 1) →* LG X n :=
  liftG X (fgen X n i hi) (fgen_s0 X n i hi)

def sG (n i : ℕ) (hi : i ≤ n) : LG X n →* LG X (n + 1) :=
  liftG X (fun x => tau X (n + 1) (X.s (n + 1) (i + 1) (by omega) x)) (by
    intro y
    rw [XsS0, tau_s0])

theorem dG_tau0 (n : ℕ) (hi : 0 ≤ n + 1) (x : X.S (n + 2)) :
    dG X n 0 hi (tau X (n + 1) x) =
      tau X n (X.d (n + 1) 1 (by omega) x) * (tau X n (X.d (n + 1) 0 (by omega) x))⁻¹ := by
  rw [dG, liftG_tau]; rfl

theorem dG_tauS (n i : ℕ) (hi : i + 1 ≤ n + 1) (x : X.S (n + 2)) :
    dG X n (i + 1) hi (tau X (n + 1) x) = tau X n (X.d (n + 1) (i + 2) (by omega) x) := by
  rw [dG, liftG_tau]; rfl

theorem sG_tau (n i : ℕ) (hi : i ≤ n) (x : X.S (n + 1)) :
    sG X n i hi (tau X n x) = tau X (n + 1) (X.s (n + 1) (i + 1) (by omega) x) := by
  rw [sG, liftG_tau]


theorem Xd1d2 {n : ℕ} {h1 : 1 ≤ n + 1} {h2 : 2 ≤ n + 2} (x : X.S (n + 2)) :
    X.d n 1 h1 (X.d (n + 1) 2 h2 x) = X.d n 1 h1 (X.d (n + 1) 1 (by omega) x) :=
  X.d_d n 1 2 h1 h2 (by omega) x
theorem Xd0d2 {n : ℕ} {h1 : 0 ≤ n + 1} {h2 : 2 ≤ n + 2} (x : X.S (n + 2)) :
    X.d n 0 h1 (X.d (n + 1) 2 h2 x) = X.d n 1 (by omega) (X.d (n + 1) 0 (by omega) x) :=
  X.d_d n 0 2 h1 h2 (by omega) x
theorem Xd0d1 {n : ℕ} {h1 : 0 ≤ n + 1} {h2 : 1 ≤ n + 2} (x : X.S (n + 2)) :
    X.d n 0 h1 (X.d (n + 1) 1 h2 x) = X.d n 0 h1 (X.d (n + 1) 0 (by omega) x) :=
  X.d_d n 0 1 h1 h2 (by omega) x
theorem Xd1dS {n j : ℕ} {h1 : 1 ≤ n + 1} {h2 : j + 3 ≤ n + 2} (x : X.S (n + 2)) :
    X.d n 1 h1 (X.d (n + 1) (j + 3) h2 x) = X.d n (j + 2) (by omega) (X.d (n + 1) 1 (by omega) x) :=
  X.d_d n 1 (j + 3) h1 h2 (by omega) x
theorem Xd0dS {n j : ℕ} {h1 : 0 ≤ n + 1} {h2 : j + 3 ≤ n + 2} (x : X.S (n + 2)) :
    X.d n 0 h1 (X.d (n + 1) (j + 3) h2 x) = X.d n (j + 2) (by omega) (X.d (n + 1) 0 (by omega) x) :=
  X.d_d n 0 (j + 3) h1 h2 (by omega) x
theorem XdSdS {n i j : ℕ} (hij : i ≤ j) {h1 : i + 2 ≤ n + 1} {h2 : j + 3 ≤ n + 2} (x : X.S (n + 2)) :
    X.d n (i + 2) h1 (X.d (n + 1) (j + 3) h2 x) =
      X.d n (j + 2) (by omega) (X.d (n + 1) (i + 2) (by omega) x) :=
  X.d_d n (i + 2) (j + 3) h1 h2 (by omega) x
theorem Xd1sS {m j : ℕ} {h1 : 1 ≤ m + 2} {h2 : j + 2 ≤ m + 1} (x : X.S (m + 1)) :
    X.d (m + 1) 1 h1 (X.s (m + 1) (j + 2) h2 x) = X.s m (j + 1) (by omega) (X.d m 1 (by omega) x) :=
  X.d_s_lt m 1 (j + 2) (by omega) h2 (by omega) x
theorem Xd0sS {m j : ℕ} {h1 : 0 ≤ m + 2} {h2 : j + 1 ≤ m + 1} (x : X.S (m + 1)) :
    X.d (m + 1) 0 h1 (X.s (m + 1) (j + 1) h2 x) = X.s m j (by omega) (X.d m 0 (by omega) x) :=
  X.d_s_lt m 0 (j + 1) (by omega) h2 (by omega) x
theorem XdSsS {m i j : ℕ} (hij : i < j) {h1 : i + 2 ≤ m + 2} {h2 : j + 2 ≤ m + 1} (x : X.S (m + 1)) :
    X.d (m + 1) (i + 2) h1 (X.s (m + 1) (j + 2) h2 x) =
      X.s m (j + 1) (by omega) (X.d m (i + 2) (by omega) x) :=
  X.d_s_lt m (i + 2) (j + 2) (by omega) h2 (by omega) x
theorem Xd1s1 {n : ℕ} {h1 : 1 ≤ n + 2} {h2 : 1 ≤ n + 1} (x : X.S (n + 1)) :
    X.d (n + 1) 1 h1 (X.s (n + 1) 1 h2 x) = x := X.d_s_eq (n + 1) 1 h2 x
theorem Xd0s1 {n : ℕ} {h1 : 0 ≤ n + 2} {h2 : 1 ≤ n + 1} (x : X.S (n + 1)) :
    X.d (n + 1) 0 h1 (X.s (n + 1) 1 h2 x) = X.s n 0 (Nat.zero_le n) (X.d n 0 (by omega) x) :=
  X.d_s_lt n 0 1 (by omega) h2 (by omega) x
theorem XdeqS {n j : ℕ} {h1 : j + 2 ≤ n + 2} {h2 : j + 2 ≤ n + 1} (x : X.S (n + 1)) :
    X.d (n + 1) (j + 2) h1 (X.s (n + 1) (j + 2) h2 x) = x := X.d_s_eq (n + 1) (j + 2) h2 x
theorem XdsuccS {n j : ℕ} {h1 : j + 2 ≤ n + 2} {h2 : j + 1 ≤ n + 1} (x : X.S (n + 1)) :
    X.d (n + 1) (j + 2) h1 (X.s (n + 1) (j + 1) h2 x) = x := X.d_s_succ (n + 1) (j + 1) h2 x
theorem XdgtS {m i j : ℕ} (hij : j + 2 < i + 3) {h1 : i + 3 ≤ m + 2} {h2 : j + 1 ≤ m + 1}
    (x : X.S (m + 1)) :
    X.d (m + 1) (i + 3) h1 (X.s (m + 1) (j + 1) h2 x) =
      X.s m (j + 1) (by omega) (X.d m (i + 2) (by omega) x) :=
  X.d_s_gt m (i + 3) (j + 1) h1 h2 (by omega) x

theorem GDD01 (n : ℕ) {h1 h2 h3 h4} (g : LG X (n + 2)) :
    dG X n 0 h1 (dG X (n + 1) 1 h2 g) = dG X n 0 h3 (dG X (n + 1) 0 h4 g) := by
  have : (dG X n 0 h1).comp (dG X (n + 1) 1 h2) = (dG X n 0 h3).comp (dG X (n + 1) 0 h4) := by
    apply LG_ext; intro x
    simp only [MonoidHom.comp_apply]
    rw [dG_tauS X (n + 1) 0, dG_tau0, dG_tau0, map_mul, map_inv, dG_tau0, dG_tau0]
    rw [Xd1d2, Xd0d2, Xd0d1]; group
  exact DFunLike.congr_fun this g

theorem GDD0S (n j : ℕ) {h1 h2 h3 h4} (g : LG X (n + 2)) :
    dG X n 0 h1 (dG X (n + 1) (j + 2) h2 g) = dG X n (j + 1) h3 (dG X (n + 1) 0 h4 g) := by
  have : (dG X n 0 h1).comp (dG X (n + 1) (j + 2) h2) =
      (dG X n (j + 1) h3).comp (dG X (n + 1) 0 h4) := by
    apply LG_ext; intro x
    simp only [MonoidHom.comp_apply]
    rw [dG_tauS X (n + 1) (j + 1), dG_tau0, dG_tau0, map_mul, map_inv, dG_tauS, dG_tauS]
    rw [Xd1dS, Xd0dS]
  exact DFunLike.congr_fun this g

theorem GDDSS (n i j : ℕ) (hij : i ≤ j) {h1 h2 h3 h4} (g : LG X (n + 2)) :
    dG X n (i + 1) h1 (dG X (n + 1) (j + 2) h2 g) = dG X n (j + 1) h3 (dG X (n + 1) (i + 1) h4 g) := by
  have : (dG X n (i + 1) h1).comp (dG X (n + 1) (j + 2) h2) =
      (dG X n (j + 1) h3).comp (dG X (n + 1) (i + 1) h4) := by
    apply LG_ext; intro x
    simp only [MonoidHom.comp_apply]
    rw [dG_tauS X (n + 1) (j + 1), dG_tauS, dG_tauS, dG_tauS]
    rw [XdSdS X hij]
  exact DFunLike.congr_fun this g

theorem GSS (n i j : ℕ) (hij : i ≤ j) {h1 h2 h3 h4} (g : LG X n) :
    sG X (n + 1) i h1 (sG X n j h2 g) = sG X (n + 1) (j + 1) h3 (sG X n i h4 g) := by
  have : (sG X (n + 1) i h1).comp (sG X n j h2) = (sG X (n + 1) (j + 1) h3).comp (sG X n i h4) := by
    apply LG_ext; intro x
    simp only [MonoidHom.comp_apply]
    rw [sG_tau, sG_tau, sG_tau, sG_tau]
    rw [X.s_s (n + 1) (i + 1) (j + 1) (by omega) (by omega) (by omega)]
  exact DFunLike.congr_fun this g

theorem GDSlt0 (m j : ℕ) {h1 h2 h3 h4} (g : LG X (m + 1)) :
    dG X (m + 1) 0 h1 (sG X (m + 1) (j + 1) h2 g) = sG X m j h3 (dG X m 0 h4 g) := by
  have : (dG X (m + 1) 0 h1).comp (sG X (m + 1) (j + 1) h2) = (sG X m j h3).comp (dG X m 0 h4) := by
    apply LG_ext; intro x
    simp only [MonoidHom.comp_apply]
    rw [sG_tau, dG_tau0, dG_tau0, map_mul, map_inv, sG_tau, sG_tau]
    rw [Xd1sS, Xd0sS]
  exact DFunLike.congr_fun this g

theorem GDSltS (m i j : ℕ) (hij : i < j) {h1 h2 h3 h4} (g : LG X (m + 1)) :
    dG X (m + 1) (i + 1) h1 (sG X (m + 1) (j + 1) h2 g) = sG X m j h3 (dG X m (i + 1) h4 g) := by
  have : (dG X (m + 1) (i + 1) h1).comp (sG X (m + 1) (j + 1) h2) =
      (sG X m j h3).comp (dG X m (i + 1) h4) := by
    apply LG_ext; intro x
    simp only [MonoidHom.comp_apply]
    rw [sG_tau, dG_tauS, dG_tauS, sG_tau]
    rw [XdSsS X hij]
  exact DFunLike.congr_fun this g

theorem GDSeq0 (n : ℕ) {h1 h2} (g : LG X n) : dG X n 0 h1 (sG X n 0 h2 g) = g := by
  have : (dG X n 0 h1).comp (sG X n 0 h2) = MonoidHom.id _ := by
    apply LG_ext; intro x
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    rw [sG_tau, dG_tau0, Xd1s1, Xd0s1, tau_s0, inv_one, mul_one]
  exact DFunLike.congr_fun this g

theorem GDSeqS (n j : ℕ) {h1 h2} (g : LG X n) : dG X n (j + 1) h1 (sG X n (j + 1) h2 g) = g := by
  have : (dG X n (j + 1) h1).comp (sG X n (j + 1) h2) = MonoidHom.id _ := by
    apply LG_ext; intro x
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    rw [sG_tau, dG_tauS, XdeqS]
  exact DFunLike.congr_fun this g

theorem GDSsucc (n j : ℕ) {h1 h2} (g : LG X n) : dG X n (j + 1) h1 (sG X n j h2 g) = g := by
  have : (dG X n (j + 1) h1).comp (sG X n j h2) = MonoidHom.id _ := by
    apply LG_ext; intro x
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    rw [sG_tau, dG_tauS, XdsuccS]
  exact DFunLike.congr_fun this g

theorem GDSgt (m i j : ℕ) (hij : j + 1 < i + 2) {h1 h2 h3 h4} (g : LG X (m + 1)) :
    dG X (m + 1) (i + 2) h1 (sG X (m + 1) j h2 g) = sG X m j h3 (dG X m (i + 1) h4 g) := by
  have : (dG X (m + 1) (i + 2) h1).comp (sG X (m + 1) j h2) = (sG X m j h3).comp (dG X m (i + 1) h4) := by
    apply LG_ext; intro x
    simp only [MonoidHom.comp_apply]
    rw [sG_tau, dG_tauS X (m + 1) (i + 1), dG_tauS, sG_tau]
    rw [XdgtS X (by omega)]
  exact DFunLike.congr_fun this g

def GX : SimplicialGroup where
  G := LG X
  grp := fun _ => inferInstance
  d := fun n i hi => ⟨dG X n i hi, fun a b => map_mul _ a b⟩
  s := fun n i hi => ⟨sG X n i hi, fun a b => map_mul _ a b⟩
  d_d := by
    intro n i j hi hj hij x
    rcases i with _ | i
    · rcases j with _ | _ | j
      · omega
      · exact GDD01 X n x
      · exact GDD0S X n j x
    · rcases j with _ | _ | j
      · omega
      · omega
      · exact GDDSS X n i j (by omega) x
  s_s := by
    intro n i j hi hj hij x
    exact GSS X n i j hij x
  d_s_lt := by
    intro m i j hi hj hij x
    rcases i with _ | i
    · rcases j with _ | j
      · omega
      · exact GDSlt0 X m j x
    · rcases j with _ | j
      · omega
      · exact GDSltS X m i j (by omega) x
  d_s_eq := by
    intro n j hj x
    rcases j with _ | j
    · exact GDSeq0 X n x
    · exact GDSeqS X n j x
  d_s_succ := by
    intro n j hj x
    exact GDSsucc X n j x
  d_s_gt := by
    intro m i j hi hj hij x
    rcases i with _ | _ | i
    · omega
    · omega
    · exact GDSgt X m i j (by omega) x

theorem GX_kan : IsKanLoopGroup X (GX X) (tau X) := by
  refine ⟨fun n y => tau_s0 X n y, fun n x => dG_tau0 X n _ x, fun n i hi x => dG_tauS X n i _ x,
    fun n i hi x => sG_tau X n i hi x, ?_⟩
  intro n K _ f hf
  refine ⟨⟨⟨liftG X f hf, fun a b => map_mul _ a b⟩, fun x => liftG_tau X f hf x⟩, ?_⟩
  intro φ₁ φ₂ h g
  have : toMH φ₁ = toMH φ₂ := LG_ext X h
  exact DFunLike.congr_fun this g

def iotaL (K : SimplicialSubset X) (n : ℕ) : LG (subSimplicialSet X K) n →* LG X n :=
  liftG (subSimplicialSet X K) (fun k => tau X n k.1) (fun y => tau_s0 X n y.1)

theorem iotaL_tau (K : SimplicialSubset X) (n : ℕ) (k : (subSimplicialSet X K).S (n + 1)) :
    iotaL X K n (tau (subSimplicialSet X K) n k) = tau X n k.1 := liftG_tau _ _ _ k

def iota (K : SimplicialSubset X) : SimplicialHom (GX (subSimplicialSet X K)) (GX X) where
  level := fun n => ⟨iotaL X K n, fun a b => map_mul _ a b⟩
  comm_d := by
    intro n i hi g
    have : (iotaL X K n).comp (dG _ n i hi) = (dG X n i hi).comp (iotaL X K (n + 1)) := by
      apply LG_ext
      intro x
      simp only [MonoidHom.comp_apply]
      rw [iotaL_tau]
      rcases i with _ | i
      · rw [dG_tau0, dG_tau0, map_mul, map_inv, iotaL_tau, iotaL_tau]; rfl
      · rw [dG_tauS, dG_tauS, iotaL_tau]; rfl
    exact DFunLike.congr_fun this g
  comm_s := by
    intro n i hi g
    have : (iotaL X K (n + 1)).comp (sG _ n i hi) = (sG X n i hi).comp (iotaL X K n) := by
      apply LG_ext
      intro x
      simp only [MonoidHom.comp_apply]
      rw [iotaL_tau, sG_tau, sG_tau, iotaL_tau]; rfl
    exact DFunLike.congr_fun this g

theorem part4 : ∀ (X : SimplicialSet) (K : SimplicialSubset X),
      ∃ (GX : SimplicialGroup) (τX : ∀ n, X.S (n + 1) → GX.G n)
        (GK : SimplicialGroup) (τK : ∀ n, (subSimplicialSet X K).S (n + 1) → GK.G n)
        (ι : SimplicialHom GK GX),
        IsKanLoopGroup X GX τX ∧
        IsKanLoopGroup (subSimplicialSet X K) GK τK ∧
        (∀ n (k : (subSimplicialSet X K).S (n + 1)),
          (ι.level n).toFun (τK n k) = τX n k.1) := by
  intro X K
  exact ⟨GX X, tau X, GX (subSimplicialSet X K), tau (subSimplicialSet X K), iota X K,
    GX_kan X, GX_kan (subSimplicialSet X K), fun n k => iotaL_tau X K n k⟩

end P4

end OMA.P235

theorem OMA.solution : type_of% @OMA.S_mo_235470.main :=
  ⟨OMA.P235.part1, OMA.P235.part2, ⟨OMA.P235.part3a, OMA.P235.part3b, OMA.P235.part3c⟩,
    OMA.P235.part4⟩
