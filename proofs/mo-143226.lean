import OMAStatements.S_mo_143226
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.NormNum

open OMA.S_mo_143226

instance W20i_add (G : AbGrp) : Add G.carrier := ⟨G.add⟩
instance W20i_zero (G : AbGrp) : Zero G.carrier := ⟨G.zero⟩
instance W20i_neg (G : AbGrp) : Neg G.carrier := ⟨G.neg⟩

instance W20i_acg (G : AbGrp) : AddCommGroup G.carrier where
  add := G.add
  zero := G.zero
  neg := G.neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := fun a => by
    show G.add a G.zero = a
    rw [G.add_comm]; exact G.zero_add a
  neg_add_cancel := G.add_left_neg
  add_comm := G.add_comm

theorem W20_add (G : AbGrp) (a b : G.carrier) : G.add a b = a + b := rfl
theorem W20_neg (G : AbGrp) (a : G.carrier) : G.neg a = -a := rfl
theorem W20_zero (G : AbGrp) : G.zero = (0 : G.carrier) := rfl
theorem W20_sub (G : AbGrp) (a b : G.carrier) : G.sub a b = a - b := (sub_eq_add_neg a b).symm

theorem W20_mneg {G H : AbGrp} (f : G.carrier → H.carrier)
    (hf : ∀ a b, f (G.add a b) = H.add (f a) (f b)) (a : G.carrier) : f (-a) = -f a :=
  map_neg (AddMonoidHom.mk' f hf) a
theorem W20_msub {G H : AbGrp} (f : G.carrier → H.carrier)
    (hf : ∀ a b, f (G.add a b) = H.add (f a) (f b)) (a b : G.carrier) : f (a - b) = f a - f b :=
  map_sub (AddMonoidHom.mk' f hf) a b
theorem W20_mzero {G H : AbGrp} (f : G.carrier → H.carrier)
    (hf : ∀ a b, f (G.add a b) = H.add (f a) (f b)) : f 0 = 0 :=
  map_zero (AddMonoidHom.mk' f hf)

theorem W20_d0_add (A : CurvedDGA) (a b : A.A₀.carrier) : A.d₀ (a + b) = A.d₀ a + A.d₀ b := A.d₀_add a b
theorem W20_d0_neg (A : CurvedDGA) (a : A.A₀.carrier) : A.d₀ (-a) = -A.d₀ a := W20_mneg _ A.d₀_add a
theorem W20_d0_sub (A : CurvedDGA) (a b : A.A₀.carrier) : A.d₀ (a - b) = A.d₀ a - A.d₀ b := W20_msub _ A.d₀_add a b
theorem W20_d0_zero (A : CurvedDGA) : A.d₀ 0 = 0 := W20_mzero _ A.d₀_add

theorem W20_d1_add (A : CurvedDGA) (a b : A.A₁.carrier) : A.d₁ (a + b) = A.d₁ a + A.d₁ b := A.d₁_add a b
theorem W20_d1_neg (A : CurvedDGA) (a : A.A₁.carrier) : A.d₁ (-a) = -A.d₁ a := W20_mneg _ A.d₁_add a
theorem W20_d1_sub (A : CurvedDGA) (a b : A.A₁.carrier) : A.d₁ (a - b) = A.d₁ a - A.d₁ b := W20_msub _ A.d₁_add a b
theorem W20_d1_zero (A : CurvedDGA) : A.d₁ 0 = 0 := W20_mzero _ A.d₁_add

theorem W20_m00_addl (A : CurvedDGA) (a b : A.A₀.carrier) (c : A.A₀.carrier) : A.mul₀₀ (a + b) c = A.mul₀₀ a c + A.mul₀₀ b c := A.mul₀₀_add_l a b c
theorem W20_m00_negl (A : CurvedDGA) (a : A.A₀.carrier) (c : A.A₀.carrier) : A.mul₀₀ (-a) c = -A.mul₀₀ a c := W20_mneg (fun x => A.mul₀₀ x c) (fun x y => A.mul₀₀_add_l x y c) a
theorem W20_m00_subl (A : CurvedDGA) (a b : A.A₀.carrier) (c : A.A₀.carrier) : A.mul₀₀ (a - b) c = A.mul₀₀ a c - A.mul₀₀ b c := W20_msub (fun x => A.mul₀₀ x c) (fun x y => A.mul₀₀_add_l x y c) a b
theorem W20_m00_zerol (A : CurvedDGA) (c : A.A₀.carrier) : A.mul₀₀ 0 c = 0 := W20_mzero (fun x => A.mul₀₀ x c) (fun x y => A.mul₀₀_add_l x y c)
theorem W20_m00_addr (A : CurvedDGA) (a : A.A₀.carrier) (b c : A.A₀.carrier) : A.mul₀₀ a (b + c) = A.mul₀₀ a b + A.mul₀₀ a c := A.mul₀₀_add_r a b c
theorem W20_m00_negr (A : CurvedDGA) (a : A.A₀.carrier) (c : A.A₀.carrier) : A.mul₀₀ a (-c) = -A.mul₀₀ a c := W20_mneg (fun x => A.mul₀₀ a x) (fun x y => A.mul₀₀_add_r a x y) c
theorem W20_m00_subr (A : CurvedDGA) (a : A.A₀.carrier) (b c : A.A₀.carrier) : A.mul₀₀ a (b - c) = A.mul₀₀ a b - A.mul₀₀ a c := W20_msub (fun x => A.mul₀₀ a x) (fun x y => A.mul₀₀_add_r a x y) b c
theorem W20_m00_zeror (A : CurvedDGA) (a : A.A₀.carrier) : A.mul₀₀ a 0 = 0 := W20_mzero (fun x => A.mul₀₀ a x) (fun x y => A.mul₀₀_add_r a x y)

theorem W20_m01_addl (A : CurvedDGA) (a b : A.A₀.carrier) (c : A.A₁.carrier) : A.mul₀₁ (a + b) c = A.mul₀₁ a c + A.mul₀₁ b c := A.mul₀₁_add_l a b c
theorem W20_m01_negl (A : CurvedDGA) (a : A.A₀.carrier) (c : A.A₁.carrier) : A.mul₀₁ (-a) c = -A.mul₀₁ a c := W20_mneg (fun x => A.mul₀₁ x c) (fun x y => A.mul₀₁_add_l x y c) a
theorem W20_m01_subl (A : CurvedDGA) (a b : A.A₀.carrier) (c : A.A₁.carrier) : A.mul₀₁ (a - b) c = A.mul₀₁ a c - A.mul₀₁ b c := W20_msub (fun x => A.mul₀₁ x c) (fun x y => A.mul₀₁_add_l x y c) a b
theorem W20_m01_zerol (A : CurvedDGA) (c : A.A₁.carrier) : A.mul₀₁ 0 c = 0 := W20_mzero (fun x => A.mul₀₁ x c) (fun x y => A.mul₀₁_add_l x y c)
theorem W20_m01_addr (A : CurvedDGA) (a : A.A₀.carrier) (b c : A.A₁.carrier) : A.mul₀₁ a (b + c) = A.mul₀₁ a b + A.mul₀₁ a c := A.mul₀₁_add_r a b c
theorem W20_m01_negr (A : CurvedDGA) (a : A.A₀.carrier) (c : A.A₁.carrier) : A.mul₀₁ a (-c) = -A.mul₀₁ a c := W20_mneg (fun x => A.mul₀₁ a x) (fun x y => A.mul₀₁_add_r a x y) c
theorem W20_m01_subr (A : CurvedDGA) (a : A.A₀.carrier) (b c : A.A₁.carrier) : A.mul₀₁ a (b - c) = A.mul₀₁ a b - A.mul₀₁ a c := W20_msub (fun x => A.mul₀₁ a x) (fun x y => A.mul₀₁_add_r a x y) b c
theorem W20_m01_zeror (A : CurvedDGA) (a : A.A₀.carrier) : A.mul₀₁ a 0 = 0 := W20_mzero (fun x => A.mul₀₁ a x) (fun x y => A.mul₀₁_add_r a x y)

theorem W20_m10_addl (A : CurvedDGA) (a b : A.A₁.carrier) (c : A.A₀.carrier) : A.mul₁₀ (a + b) c = A.mul₁₀ a c + A.mul₁₀ b c := A.mul₁₀_add_l a b c
theorem W20_m10_negl (A : CurvedDGA) (a : A.A₁.carrier) (c : A.A₀.carrier) : A.mul₁₀ (-a) c = -A.mul₁₀ a c := W20_mneg (fun x => A.mul₁₀ x c) (fun x y => A.mul₁₀_add_l x y c) a
theorem W20_m10_subl (A : CurvedDGA) (a b : A.A₁.carrier) (c : A.A₀.carrier) : A.mul₁₀ (a - b) c = A.mul₁₀ a c - A.mul₁₀ b c := W20_msub (fun x => A.mul₁₀ x c) (fun x y => A.mul₁₀_add_l x y c) a b
theorem W20_m10_zerol (A : CurvedDGA) (c : A.A₀.carrier) : A.mul₁₀ 0 c = 0 := W20_mzero (fun x => A.mul₁₀ x c) (fun x y => A.mul₁₀_add_l x y c)
theorem W20_m10_addr (A : CurvedDGA) (a : A.A₁.carrier) (b c : A.A₀.carrier) : A.mul₁₀ a (b + c) = A.mul₁₀ a b + A.mul₁₀ a c := A.mul₁₀_add_r a b c
theorem W20_m10_negr (A : CurvedDGA) (a : A.A₁.carrier) (c : A.A₀.carrier) : A.mul₁₀ a (-c) = -A.mul₁₀ a c := W20_mneg (fun x => A.mul₁₀ a x) (fun x y => A.mul₁₀_add_r a x y) c
theorem W20_m10_subr (A : CurvedDGA) (a : A.A₁.carrier) (b c : A.A₀.carrier) : A.mul₁₀ a (b - c) = A.mul₁₀ a b - A.mul₁₀ a c := W20_msub (fun x => A.mul₁₀ a x) (fun x y => A.mul₁₀_add_r a x y) b c
theorem W20_m10_zeror (A : CurvedDGA) (a : A.A₁.carrier) : A.mul₁₀ a 0 = 0 := W20_mzero (fun x => A.mul₁₀ a x) (fun x y => A.mul₁₀_add_r a x y)

theorem W20_m11_addl (A : CurvedDGA) (a b : A.A₁.carrier) (c : A.A₁.carrier) : A.mul₁₁ (a + b) c = A.mul₁₁ a c + A.mul₁₁ b c := A.mul₁₁_add_l a b c
theorem W20_m11_negl (A : CurvedDGA) (a : A.A₁.carrier) (c : A.A₁.carrier) : A.mul₁₁ (-a) c = -A.mul₁₁ a c := W20_mneg (fun x => A.mul₁₁ x c) (fun x y => A.mul₁₁_add_l x y c) a
theorem W20_m11_subl (A : CurvedDGA) (a b : A.A₁.carrier) (c : A.A₁.carrier) : A.mul₁₁ (a - b) c = A.mul₁₁ a c - A.mul₁₁ b c := W20_msub (fun x => A.mul₁₁ x c) (fun x y => A.mul₁₁_add_l x y c) a b
theorem W20_m11_zerol (A : CurvedDGA) (c : A.A₁.carrier) : A.mul₁₁ 0 c = 0 := W20_mzero (fun x => A.mul₁₁ x c) (fun x y => A.mul₁₁_add_l x y c)
theorem W20_m11_addr (A : CurvedDGA) (a : A.A₁.carrier) (b c : A.A₁.carrier) : A.mul₁₁ a (b + c) = A.mul₁₁ a b + A.mul₁₁ a c := A.mul₁₁_add_r a b c
theorem W20_m11_negr (A : CurvedDGA) (a : A.A₁.carrier) (c : A.A₁.carrier) : A.mul₁₁ a (-c) = -A.mul₁₁ a c := W20_mneg (fun x => A.mul₁₁ a x) (fun x y => A.mul₁₁_add_r a x y) c
theorem W20_m11_subr (A : CurvedDGA) (a : A.A₁.carrier) (b c : A.A₁.carrier) : A.mul₁₁ a (b - c) = A.mul₁₁ a b - A.mul₁₁ a c := W20_msub (fun x => A.mul₁₁ a x) (fun x y => A.mul₁₁_add_r a x y) b c
theorem W20_m11_zeror (A : CurvedDGA) (a : A.A₁.carrier) : A.mul₁₁ a 0 = 0 := W20_mzero (fun x => A.mul₁₁ a x) (fun x y => A.mul₁₁_add_r a x y)

theorem W20_f0_add {A B : CurvedDGA} (f : CurvedMor A B) (a b : A.A₀.carrier) : f.f₀ (a + b) = f.f₀ a + f.f₀ b := f.f₀_add a b
theorem W20_f0_neg {A B : CurvedDGA} (f : CurvedMor A B) (a : A.A₀.carrier) : f.f₀ (-a) = -f.f₀ a := W20_mneg _ f.f₀_add a
theorem W20_f0_sub {A B : CurvedDGA} (f : CurvedMor A B) (a b : A.A₀.carrier) : f.f₀ (a - b) = f.f₀ a - f.f₀ b := W20_msub _ f.f₀_add a b
theorem W20_f0_zero {A B : CurvedDGA} (f : CurvedMor A B) : f.f₀ 0 = 0 := W20_mzero _ f.f₀_add

theorem W20_f1_add {A B : CurvedDGA} (f : CurvedMor A B) (a b : A.A₁.carrier) : f.f₁ (a + b) = f.f₁ a + f.f₁ b := f.f₁_add a b
theorem W20_f1_neg {A B : CurvedDGA} (f : CurvedMor A B) (a : A.A₁.carrier) : f.f₁ (-a) = -f.f₁ a := W20_mneg _ f.f₁_add a
theorem W20_f1_sub {A B : CurvedDGA} (f : CurvedMor A B) (a b : A.A₁.carrier) : f.f₁ (a - b) = f.f₁ a - f.f₁ b := W20_msub _ f.f₁_add a b
theorem W20_f1_zero {A B : CurvedDGA} (f : CurvedMor A B) : f.f₁ 0 = 0 := W20_mzero _ f.f₁_add

theorem W20_ext {A B : CurvedDGA} {f g : CurvedMor A B} (h0 : f.f₀ = g.f₀) (h1 : f.f₁ = g.f₁)
    (hc : f.c = g.c) : f = g := by
  cases f; cases g; dsimp only at h0 h1 hc; subst h0 h1 hc; rfl

def W20_id (A : CurvedDGA) : CurvedMor A A where
  f₀ := fun a => a
  f₁ := fun x => x
  c := A.A₁.zero
  f₀_add := fun _ _ => rfl
  f₁_add := fun _ _ => rfl
  map_mul₀₀ := fun _ _ => rfl
  map_mul₀₁ := fun _ _ => rfl
  map_mul₁₀ := fun _ _ => rfl
  map_mul₁₁ := fun _ _ => rfl
  compat_d₀ := by intro a; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]
  compat_d₁ := by intro a; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]
  compat_m₀ := by simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]

def W20_comp {A B C : CurvedDGA} (g : CurvedMor B C) (f : CurvedMor A B) : CurvedMor A C where
  f₀ := fun a => g.f₀ (f.f₀ a)
  f₁ := fun x => g.f₁ (f.f₁ x)
  c := C.A₁.add g.c (g.f₁ f.c)
  f₀_add := fun a b => by simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]
  f₁_add := fun a b => by simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]
  map_mul₀₀ := fun a b => by simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]
  map_mul₀₁ := fun a b => by simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]
  map_mul₁₀ := fun a b => by simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]
  map_mul₁₁ := fun a b => by simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]
  compat_d₀ := by intro a; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]; abel
  compat_d₁ := by intro a; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]; abel
  compat_m₀ := by simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]; abel

def W20_inv {A B : CurvedDGA} (f : CurvedMor A B) (g₀ : B.A₀.carrier → A.A₀.carrier)
    (g₁ : B.A₁.carrier → A.A₁.carrier) (h0l : ∀ a, g₀ (f.f₀ a) = a) (h0r : ∀ b, f.f₀ (g₀ b) = b)
    (h1l : ∀ x, g₁ (f.f₁ x) = x) (h1r : ∀ y, f.f₁ (g₁ y) = y) : CurvedMor B A where
  f₀ := g₀
  f₁ := g₁
  c := A.A₁.neg (g₁ f.c)
  f₀_add := fun a b => by
    rw [← h0l (g₀ (B.A₀.add a b)), ← h0l (A.A₀.add (g₀ a) (g₀ b))]
    congr 1; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self, h0r]
  f₁_add := fun a b => by
    rw [← h1l (g₁ (B.A₁.add a b)), ← h1l (A.A₁.add (g₁ a) (g₁ b))]
    congr 1; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self, h1r]
  map_mul₀₀ := fun a b => by
    rw [← h0l (g₀ (B.mul₀₀ a b)), ← h0l (A.mul₀₀ (g₀ a) (g₀ b))]
    congr 1; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self, h0r]
  map_mul₀₁ := fun a b => by
    rw [← h1l (g₁ (B.mul₀₁ a b)), ← h1l (A.mul₀₁ (g₀ a) (g₁ b))]
    congr 1; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self, h0r, h1r]
  map_mul₁₀ := fun a b => by
    rw [← h1l (g₁ (B.mul₁₀ a b)), ← h1l (A.mul₁₀ (g₁ a) (g₀ b))]
    congr 1; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self, h0r, h1r]
  map_mul₁₁ := fun a b => by
    rw [← h0l (g₀ (B.mul₁₁ a b)), ← h0l (A.mul₁₁ (g₁ a) (g₁ b))]
    congr 1; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self, h0r, h1r]
  compat_d₀ := by
    intro a
    rw [← h1l (g₁ (B.d₀ a)), ← h1l (A.A₁.add _ _)]
    congr 1; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self, h0r, h1r]; abel
  compat_d₁ := by
    intro a
    rw [← h0l (g₀ (B.d₁ a)), ← h0l (A.A₀.add _ _)]
    congr 1; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self, h0r, h1r]; abel
  compat_m₀ := by
    rw [← h0l (g₀ B.m₀), ← h0l (A.A₀.add _ _)]
    congr 1; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self, h0r, h1r]; abel

theorem W20_iso_of_bij {A B : CurvedDGA} (f : CurvedMor A B) (g₀ : B.A₀.carrier → A.A₀.carrier)
    (g₁ : B.A₁.carrier → A.A₁.carrier) (h0l : ∀ a, g₀ (f.f₀ a) = a) (h0r : ∀ b, f.f₀ (g₀ b) = b)
    (h1l : ∀ x, g₁ (f.f₁ x) = x) (h1r : ∀ y, f.f₁ (g₁ y) = y) :
    IsCurvedIso f (W20_id A) (W20_id B) W20_comp W20_comp := by
  unfold IsCurvedIso
  refine ⟨W20_inv f g₀ g₁ h0l h0r h1l h1r, ?_, ?_⟩
  · apply W20_ext
    · funext a; exact h0l a
    · funext a; exact h1l a
    · show A.A₁.add (A.A₁.neg (g₁ f.c)) (g₁ f.c) = A.A₁.zero
      exact A.A₁.add_left_neg _
  · apply W20_ext
    · funext a; exact h0r a
    · funext a; exact h1r a
    · show B.A₁.add f.c (f.f₁ (A.A₁.neg (g₁ f.c))) = B.A₁.zero
      simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self, h1r]; abel

def W20_tw (A : CurvedDGA) (c : A.A₁.carrier) : CurvedDGA where
  A₀ := A.A₀
  A₁ := A.A₁
  m₀ := A.A₀.add (A.A₀.add A.m₀ (A.d₁ c)) (A.mul₁₁ c c)
  d₀ := fun a => A.A₁.add (A.d₀ a) (A.A₁.sub (A.mul₁₀ c a) (A.mul₀₁ a c))
  d₁ := fun x => A.A₀.add (A.d₁ x) (A.A₀.add (A.mul₁₁ c x) (A.mul₁₁ x c))
  mul₀₀ := A.mul₀₀
  mul₀₁ := A.mul₀₁
  mul₁₀ := A.mul₁₀
  mul₁₁ := A.mul₁₁
  d₀_add := by intro a b; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]; abel
  d₁_add := by intro a b; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]; abel
  mul₀₀_add_l := A.mul₀₀_add_l
  mul₀₀_add_r := A.mul₀₀_add_r
  mul₀₁_add_l := A.mul₀₁_add_l
  mul₀₁_add_r := A.mul₀₁_add_r
  mul₁₀_add_l := A.mul₁₀_add_l
  mul₁₀_add_r := A.mul₁₀_add_r
  mul₁₁_add_l := A.mul₁₁_add_l
  mul₁₁_add_r := A.mul₁₁_add_r
  assoc₀₀₀ := A.assoc₀₀₀
  assoc₀₀₁ := A.assoc₀₀₁
  assoc₀₁₀ := A.assoc₀₁₀
  assoc₀₁₁ := A.assoc₀₁₁
  assoc₁₀₀ := A.assoc₁₀₀
  assoc₁₀₁ := A.assoc₁₀₁
  assoc₁₁₀ := A.assoc₁₁₀
  assoc₁₁₁ := A.assoc₁₁₁
  bianchi := by simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]; abel
  sq₀ := by intro a; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]; abel
  sq₁ := by intro a; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]; abel
  leib₀₀ := by intro a b; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]; abel
  leib₀₁ := by intro a b; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]; abel
  leib₁₀ := by intro a b; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]; abel
  leib₁₁ := by intro a b; simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]; abel

def W20_twm (A : CurvedDGA) (c : A.A₁.carrier) : CurvedMor (W20_tw A c) A where
  f₀ := fun a => a
  f₁ := fun x => x
  c := c
  f₀_add := fun _ _ => rfl
  f₁_add := fun _ _ => rfl
  map_mul₀₀ := fun _ _ => rfl
  map_mul₀₁ := fun _ _ => rfl
  map_mul₁₀ := fun _ _ => rfl
  map_mul₁₁ := fun _ _ => rfl
  compat_d₀ := fun _ => rfl
  compat_d₁ := fun _ => rfl
  compat_m₀ := rfl

theorem W20_hh0 {A B : CurvedDGA} (f : CurvedMor A B) (s0 : ∀ b, ∃ a, f.f₀ a = b)
    (s1 : ∀ y, ∃ x, f.f₁ x = y) (a : CurvedHH0 A) :
    B.d₀ (f.f₀ a.1) = B.A₁.zero ∧
    (∀ b : B.A₀.carrier, B.mul₀₀ (f.f₀ a.1) b = B.mul₀₀ b (f.f₀ a.1)) ∧
    (∀ y : B.A₁.carrier, B.mul₀₁ (f.f₀ a.1) y = B.mul₁₀ y (f.f₀ a.1)) := by
  obtain ⟨a, ha0, ha1, ha2⟩ := a
  have hc : ∀ y : B.A₁.carrier, B.mul₀₁ (f.f₀ a) y = B.mul₁₀ y (f.f₀ a) := by
    intro y
    obtain ⟨x, rfl⟩ := s1 y
    rw [← f.map_mul₀₁, ← f.map_mul₁₀, ha2]
  refine ⟨?_, ?_, hc⟩
  · have h := f.compat_d₀ a
    rw [ha0, hc] at h
    simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self] at h
    simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]
    rw [h]
  · intro b
    obtain ⟨x, rfl⟩ := s0 b
    rw [← f.map_mul₀₀, ← f.map_mul₀₀, ha1]

abbrev W20_Z : AbGrp where
  carrier := ℤ
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := fun a b c => Int.add_assoc a b c
  zero_add := fun a => Int.zero_add a
  add_comm := fun a b => Int.add_comm a b
  add_left_neg := fun a => by show -a + a = 0; omega

def W20_ex (m : ℤ) : CurvedDGA where
  A₀ := W20_Z
  A₁ := W20_Z
  m₀ := m
  d₀ := fun _ => (0 : ℤ)
  d₁ := fun x => x
  mul₀₀ := fun _ _ => (0 : ℤ)
  mul₀₁ := fun _ _ => (0 : ℤ)
  mul₁₀ := fun _ _ => (0 : ℤ)
  mul₁₁ := fun _ _ => (0 : ℤ)
  d₀_add := fun _ _ => by show (0 : ℤ) = 0 + 0; omega
  d₁_add := fun _ _ => rfl
  mul₀₀_add_l := fun _ _ _ => by show (0 : ℤ) = 0 + 0; omega
  mul₀₀_add_r := fun _ _ _ => by show (0 : ℤ) = 0 + 0; omega
  mul₀₁_add_l := fun _ _ _ => by show (0 : ℤ) = 0 + 0; omega
  mul₀₁_add_r := fun _ _ _ => by show (0 : ℤ) = 0 + 0; omega
  mul₁₀_add_l := fun _ _ _ => by show (0 : ℤ) = 0 + 0; omega
  mul₁₀_add_r := fun _ _ _ => by show (0 : ℤ) = 0 + 0; omega
  mul₁₁_add_l := fun _ _ _ => by show (0 : ℤ) = 0 + 0; omega
  mul₁₁_add_r := fun _ _ _ => by show (0 : ℤ) = 0 + 0; omega
  assoc₀₀₀ := fun _ _ _ => rfl
  assoc₀₀₁ := fun _ _ _ => rfl
  assoc₀₁₀ := fun _ _ _ => rfl
  assoc₀₁₁ := fun _ _ _ => rfl
  assoc₁₀₀ := fun _ _ _ => rfl
  assoc₁₀₁ := fun _ _ _ => rfl
  assoc₁₁₀ := fun _ _ _ => rfl
  assoc₁₁₁ := fun _ _ _ => rfl
  bianchi := rfl
  sq₀ := fun _ => by show (0 : ℤ) = 0 + -0; omega
  sq₁ := fun _ => by show (0 : ℤ) = 0 + -0; omega
  leib₀₀ := fun _ _ => by show (0 : ℤ) = 0 + 0; omega
  leib₀₁ := fun _ _ => by show (0 : ℤ) = 0 + 0; omega
  leib₁₀ := fun _ _ => by show (0 : ℤ) = 0 + -0; omega
  leib₁₁ := fun _ _ => by show (0 : ℤ) = 0 + -0; omega

def W20_exm : CurvedMor (W20_ex 0) (W20_ex 1) where
  f₀ := fun a => a
  f₁ := fun x => x
  c := (-1 : ℤ)
  f₀_add := fun _ _ => rfl
  f₁_add := fun _ _ => rfl
  map_mul₀₀ := fun _ _ => rfl
  map_mul₀₁ := fun _ _ => rfl
  map_mul₁₀ := fun _ _ => rfl
  map_mul₁₁ := fun _ _ => rfl
  compat_d₀ := fun _ => by show (0 : ℤ) = 0 + (0 + -0); omega
  compat_d₁ := fun x => by show (x : ℤ) = x + (0 + 0); simp
  compat_m₀ := by show (0 : ℤ) = 1 + -1 + 0; omega

theorem OMA.solution : type_of% @OMA.S_mo_143226.main := by
  refine ⟨W20_id, @W20_comp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B f
    constructor
    · apply W20_ext
      · rfl
      · rfl
      · show B.A₁.add B.A₁.zero f.c = f.c
        exact B.A₁.zero_add _
    · apply W20_ext
      · rfl
      · rfl
      · show B.A₁.add f.c (f.f₁ A.A₁.zero) = f.c
        simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]
  · intro A B C D h g f
    apply W20_ext
    · rfl
    · rfl
    · show D.A₁.add (D.A₁.add h.c (h.f₁ g.c)) (h.f₁ (g.f₁ f.c)) =
        D.A₁.add h.c (h.f₁ (C.A₁.add g.c (g.f₁ f.c)))
      simp only [W20_add, W20_neg, W20_zero, W20_sub, W20_d0_add, W20_d0_neg, W20_d0_sub, W20_d0_zero, W20_d1_add, W20_d1_neg, W20_d1_sub, W20_d1_zero, W20_m00_addl, W20_m00_addr, W20_m00_negl, W20_m00_negr, W20_m00_subl, W20_m00_subr, W20_m00_zerol, W20_m00_zeror, W20_m01_addl, W20_m01_addr, W20_m01_negl, W20_m01_negr, W20_m01_subl, W20_m01_subr, W20_m01_zerol, W20_m01_zeror, W20_m10_addl, W20_m10_addr, W20_m10_negl, W20_m10_negr, W20_m10_subl, W20_m10_subr, W20_m10_zerol, W20_m10_zeror, W20_m11_addl, W20_m11_addr, W20_m11_negl, W20_m11_negr, W20_m11_subl, W20_m11_subr, W20_m11_zerol, W20_m11_zeror, W20_f0_add, W20_f0_neg, W20_f0_sub, W20_f0_zero, W20_f1_add, W20_f1_neg, W20_f1_sub, W20_f1_zero, CurvedDGA.assoc₀₀₀, CurvedDGA.assoc₀₀₁, CurvedDGA.assoc₀₁₀, CurvedDGA.assoc₀₁₁, CurvedDGA.assoc₁₀₀, CurvedDGA.assoc₁₀₁, CurvedDGA.assoc₁₁₀, CurvedDGA.assoc₁₁₁, CurvedDGA.bianchi, CurvedDGA.sq₀, CurvedDGA.sq₁, CurvedDGA.leib₀₀, CurvedDGA.leib₀₁, CurvedDGA.leib₁₀, CurvedDGA.leib₁₁, CurvedMor.map_mul₀₀, CurvedMor.map_mul₀₁, CurvedMor.map_mul₁₀, CurvedMor.map_mul₁₁, CurvedMor.compat_d₀, CurvedMor.compat_d₁, CurvedMor.compat_m₀, neg_neg, neg_zero, add_zero, zero_add, sub_zero, sub_self]; abel
  · intro A B f
    constructor
    · intro hf
      unfold IsCurvedIso at hf
      obtain ⟨g, h1, h2⟩ := hf
      refine ⟨⟨g.f₀, fun a => ?_, fun b => ?_⟩, ⟨g.f₁, fun a => ?_, fun b => ?_⟩⟩
      · exact congrFun (congrArg CurvedMor.f₀ h1) a
      · exact congrFun (congrArg CurvedMor.f₀ h2) b
      · exact congrFun (congrArg CurvedMor.f₁ h1) a
      · exact congrFun (congrArg CurvedMor.f₁ h2) b
    · rintro ⟨⟨g₀, h0l, h0r⟩, ⟨g₁, h1l, h1r⟩⟩
      exact W20_iso_of_bij f g₀ g₁ h0l h0r h1l h1r
  · intro A c
    refine ⟨W20_tw A c, W20_twm A c, ?_, rfl, rfl⟩
    exact W20_iso_of_bij (W20_twm A c) (fun a => a) (fun x => x) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
  · intro A B f hf
    unfold IsCurvedIso at hf
    obtain ⟨g, h1, h2⟩ := hf
    have e0l : ∀ a, g.f₀ (f.f₀ a) = a := fun a => congrFun (congrArg CurvedMor.f₀ h1) a
    have e0r : ∀ b, f.f₀ (g.f₀ b) = b := fun b => congrFun (congrArg CurvedMor.f₀ h2) b
    have e1l : ∀ a, g.f₁ (f.f₁ a) = a := fun a => congrFun (congrArg CurvedMor.f₁ h1) a
    have e1r : ∀ b, f.f₁ (g.f₁ b) = b := fun b => congrFun (congrArg CurvedMor.f₁ h2) b
    refine ⟨fun a => ⟨f.f₀ a.1, W20_hh0 f (fun b => ⟨g.f₀ b, e0r b⟩) (fun y => ⟨g.f₁ y, e1r y⟩) a⟩,
      fun b => ⟨g.f₀ b.1, W20_hh0 g (fun a => ⟨f.f₀ a, e0l a⟩) (fun x => ⟨f.f₁ x, e1l x⟩) b⟩,
      fun a => ?_, fun b => ?_⟩
    · exact Subtype.ext (e0l a.1)
    · exact Subtype.ext (e0r b.1)
  · refine ⟨W20_ex 0, W20_ex 1, W20_exm, ?_, rfl, ?_⟩
    · exact W20_iso_of_bij W20_exm (fun a => a) (fun x => x) (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl)
    · show (1 : ℤ) ≠ 0
      omega
