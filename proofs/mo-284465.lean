import OMAStatements.S_mo_284465
import Mathlib

namespace OMA_H_O
open CategoryTheory OMA.S_mo_284465

instance f3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

structure Q where
  a : ZMod 3
  b : ZMod 3
  u : ZMod 3
  v : ZMod 3
  c : ZMod 3
  z1 : ZMod 3
  z2 : ZMod 3
  z3 : ZMod 3
  z4 : ZMod 3
  z5 : ZMod 3

lemma Qe {x y : Q} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.u = y.u) (h4 : x.v = y.v)
    (h5 : x.c = y.c) (h6 : x.z1 = y.z1) (h7 : x.z2 = y.z2) (h8 : x.z3 = y.z3)
    (h9 : x.z4 = y.z4) (h10 : x.z5 = y.z5) : x = y := by
  cases x; cases y; simp_all

instance : Mul Q := ⟨fun x y => ⟨x.a+y.a, x.b+y.b, x.u+y.u, x.v+y.v, x.c+y.c,
  x.z1+y.z1+(x.a*y.b-x.u*y.v), x.z2+y.z2+x.a*y.u, x.z3+y.z3+x.a*y.v,
  x.z4+y.z4+x.b*y.u, x.z5+y.z5+x.b*y.v⟩⟩
instance : One Q := ⟨⟨0,0,0,0,0,0,0,0,0,0⟩⟩
instance : Inv Q := ⟨fun x => ⟨-x.a,-x.b,-x.u,-x.v,-x.c,
  -x.z1+(x.a*x.b-x.u*x.v), -x.z2+x.a*x.u, -x.z3+x.a*x.v, -x.z4+x.b*x.u, -x.z5+x.b*x.v⟩⟩
lemma mul_d (x y : Q) : x * y = ⟨x.a+y.a, x.b+y.b, x.u+y.u, x.v+y.v, x.c+y.c,
  x.z1+y.z1+(x.a*y.b-x.u*y.v), x.z2+y.z2+x.a*y.u, x.z3+y.z3+x.a*y.v,
  x.z4+y.z4+x.b*y.u, x.z5+y.z5+x.b*y.v⟩ := rfl
lemma one_d : (1 : Q) = ⟨0,0,0,0,0,0,0,0,0,0⟩ := rfl
lemma inv_d (x : Q) : x⁻¹ = ⟨-x.a,-x.b,-x.u,-x.v,-x.c,
  -x.z1+(x.a*x.b-x.u*x.v), -x.z2+x.a*x.u, -x.z3+x.a*x.v, -x.z4+x.b*x.u, -x.z5+x.b*x.v⟩ := rfl

instance : Group Q := Group.ofLeftAxioms
  (by intro x y z; simp only [mul_d]; apply Qe <;> dsimp only <;> ring)
  (by intro x; simp only [mul_d, one_d]; apply Qe <;> dsimp only <;> ring)
  (by intro x; simp only [mul_d, one_d, inv_d]; apply Qe <;> dsimp only <;> ring)

instance : Finite Q := Finite.of_injective
  (fun x : Q => (x.a,x.b,x.u,x.v,x.c,x.z1,x.z2,x.z3,x.z4,x.z5)) (by
    intro x y h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
    apply Qe <;> assumption)

lemma three : (3 : ZMod 3) = 0 := by decide

lemma cube (x : Q) : x ^ (3:ℤ) = 1 := by
  have : x ^ (3:ℤ) = x * x * x := by
    rw [show (3:ℤ) = ((3:ℕ):ℤ) by norm_num, zpow_natCast, pow_succ, pow_two]
  rw [this]
  simp only [mul_d, one_d]
  apply Qe <;> dsimp only
  · linear_combination x.a * three
  · linear_combination x.b * three
  · linear_combination x.u * three
  · linear_combination x.v * three
  · linear_combination x.c * three
  · linear_combination (x.z1 + (x.a*x.b-x.u*x.v)) * three
  · linear_combination (x.z2 + x.a*x.u) * three
  · linear_combination (x.z3 + x.a*x.v) * three
  · linear_combination (x.z4 + x.b*x.u) * three
  · linear_combination (x.z5 + x.b*x.v) * three

lemma comm_m (x y : Q) (h : x * y = y * x) : x.a*y.b - x.b*y.a = 0 := by
  simp only [mul_d, Q.mk.injEq] at h
  obtain ⟨-,-,-,-,-,h1,h2,h3,h4,h5⟩ := h
  have : (x.a*y.b - x.b*y.a)^2 = 0 := by
    linear_combination (x.a*y.b - x.b*y.a) * h1 + (x.b*y.v-x.v*y.b) * h2 - (x.b*y.u-x.u*y.b)*h3
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

def L (l m n : ZMod 3) : Q →* Multiplicative (ZMod 3) where
  toFun g := Multiplicative.ofAdd (l*g.a+m*g.b+n*g.c)
  map_one' := by simp [one_d]
  map_mul' x y := by
    rw [← ofAdd_add]; congr 1; simp only [mul_d]; ring

lemma L_z (l m n : ZMod 3) (x y : Q) (i j : ℤ) :
    l*(x^i*y^j).a+m*(x^i*y^j).b+n*(x^i*y^j).c
      = i*(l*x.a+m*x.b+n*x.c) + j*(l*y.a+m*y.b+n*y.c) := by
  have h : L l m n (x^i*y^j) = (L l m n x)^i * (L l m n y)^j := by simp
  have h2 := congrArg Multiplicative.toAdd h
  rw [toAdd_mul, toAdd_zpow, toAdd_zpow, zsmul_eq_mul, zsmul_eq_mul] at h2
  exact h2

lemma zp1 (x : Q) (i : ℤ) (h : (i : ZMod 3) = 1) : x ^ i = x := by
  have : ((i - 1 : ℤ) : ZMod 3) = 0 := by push_cast; rw [h]; ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (i-1) 3).1 this
  have e : i = 1 + 3 * k := by push_cast at hk; linarith
  rw [e, zpow_add, zpow_mul, cube]; simp
lemma zp0 (x : Q) (i : ℤ) (h : (i : ZMod 3) = 0) : x ^ i = 1 := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd i 3).1 h
  have e : i = 3 * k := by push_cast at hk; linarith
  rw [e, zpow_mul, cube]; simp

lemma detz (x y z : Q) (i j k l : ℤ) (hxy : x * y = y * x)
    (h1 : z * x = x^i*y^j * z) (h2 : z * y = x^k*y^l * z) :
    x.a*(y.b*z.c-y.c*z.b) - x.b*(y.a*z.c-y.c*z.a) + x.c*(y.a*z.b-y.b*z.a) = 0 := by
  by_contra hD
  set D := x.a*(y.b*z.c-y.c*z.b) - x.b*(y.a*z.c-y.c*z.a) + x.c*(y.a*z.b-y.b*z.a) with hDd
  have A1 := L_z 1 0 0 x y i j
  have B1 := L_z 0 1 0 x y i j
  have C1 := L_z 0 0 1 x y i j
  have A2 := L_z 1 0 0 x y k l
  have B2 := L_z 0 1 0 x y k l
  have C2 := L_z 0 0 1 x y k l
  have a1 := congrArg Q.a h1
  have b1 := congrArg Q.b h1
  have c1 := congrArg Q.c h1
  have a2 := congrArg Q.a h2
  have b2 := congrArg Q.b h2
  have c2 := congrArg Q.c h2
  rw [mul_d, mul_d (x^i*y^j)] at a1 b1 c1
  rw [mul_d, mul_d (x^k*y^l)] at a2 b2 c2
  dsimp only at a1 b1 c1 a2 b2 c2
  have a1' : x.a = i*x.a+j*y.a := by linear_combination a1 + A1
  have b1' : x.b = i*x.b+j*y.b := by linear_combination b1 + B1
  have c1' : x.c = i*x.c+j*y.c := by linear_combination c1 + C1
  have a2' : y.a = k*x.a+l*y.a := by linear_combination a2 + A2
  have b2' : y.b = k*x.b+l*y.b := by linear_combination b2 + B2
  have c2' : y.c = k*x.c+l*y.c := by linear_combination c2 + C2
  have hi : ((i:ZMod 3) - 1) * D = 0 := by
    rw [hDd]
    linear_combination -(y.b*z.c-y.c*z.b)*a1' + (y.a*z.c-y.c*z.a)*b1' - (y.a*z.b-y.b*z.a)*c1'
  have hj : (j:ZMod 3) * D = 0 := by
    rw [hDd]
    linear_combination (x.b*z.c-x.c*z.b)*a1' - (x.a*z.c-x.c*z.a)*b1' + (x.a*z.b-x.b*z.a)*c1'
  have hk : (k:ZMod 3) * D = 0 := by
    rw [hDd]
    linear_combination -(y.b*z.c-y.c*z.b)*a2' + (y.a*z.c-y.c*z.a)*b2' - (y.a*z.b-y.b*z.a)*c2'
  have hl : ((l:ZMod 3) - 1) * D = 0 := by
    rw [hDd]
    linear_combination (x.b*z.c-x.c*z.b)*a2' - (x.a*z.c-x.c*z.a)*b2' + (x.a*z.b-x.b*z.a)*c2'
  have hi' := sub_eq_zero.1 ((mul_eq_zero.1 hi).resolve_right hD)
  have hj' := (mul_eq_zero.1 hj).resolve_right hD
  have hk' := (mul_eq_zero.1 hk).resolve_right hD
  have hl' := sub_eq_zero.1 ((mul_eq_zero.1 hl).resolve_right hD)
  rw [zp1 x i hi', zp0 y j hj', mul_one] at h1
  rw [zp0 x k hk', zp1 y l hl', one_mul] at h2
  have e1 := comm_m _ _ hxy
  have e2 := comm_m _ _ h1
  have e3 := comm_m _ _ h2
  apply hD
  rw [hDd]
  linear_combination z.c * e1 + y.c * e2 - x.c * e3

lemma rel {T : Type} [Group T] (a b c : T → ZMod 3)
    (ha : ∀ g h, a (g*h) = a g + a h) (hb : ∀ g h, b (g*h) = b g + b h)
    (hc : ∀ g h, c (g*h) = c g + c h) (l m n : ZMod 3)
    (h0 : ¬ (l = 0 ∧ m = 0 ∧ n = 0)) (hr : ∀ g, l * a g + m * b g + n * c g = 0) :
    ∃ F : T → T → ZMod 3, ∀ g h k,
      a g * b h * c k = F h k - F (g*h) k + F g (h*k) - F g h := by
  by_cases hn : n = 0
  · by_cases hm : m = 0
    · have hl : l ≠ 0 := fun h => h0 ⟨h, hm, hn⟩
      obtain ⟨p, q, hp⟩ : ∃ p q, ∀ g, a g = p * b g + q * c g :=
        ⟨-(m/l), -(n/l), fun g => by field_simp; linear_combination hr g⟩
      refine ⟨fun g h => p*((b g)^2*c h) + q*(c g*c h*b h-(c g)^2*b h), fun g h k => ?_⟩
      simp only [hb, hc, hp]
      linear_combination (p*b g*b h*c k - q*c g*c h*b k) * three
    · obtain ⟨p, q, hp⟩ : ∃ p q, ∀ g, b g = p * a g + q * c g :=
        ⟨-(l/m), -(n/m), fun g => by field_simp; linear_combination hr g⟩
      refine ⟨fun g h => p*((a g)^2*c h) - q*(a g*(c h)^2), fun g h k => ?_⟩
      simp only [ha, hc, hp]
      linear_combination (p*a g*a h*c k + q*a g*c h*c k) * three
  · obtain ⟨p, q, hp⟩ : ∃ p q, ∀ g, c g = p * a g + q * b g :=
      ⟨-(l/n), -(m/n), fun g => by field_simp; linear_combination hr g⟩
    refine ⟨fun g h => p*(a g*a h*b h-(a g)^2*b h) - q*(a g*(b h)^2), fun g h k => ?_⟩
    simp only [ha, hb, hp]
    linear_combination (q*a g*b h*b k - p*a g*a h*b k) * three

lemma inl_dec {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ} (v : Fin 2 → ℤ) :
    (SemidirectProduct.inl (Multiplicative.ofAdd v) : MappingTorusGroup γ) =
      (SemidirectProduct.inl (Multiplicative.ofAdd ![1,0]))^(v 0) *
      (SemidirectProduct.inl (Multiplicative.ofAdd ![0,1]))^(v 1) := by
  rw [← MonoidHom.map_zpow, ← MonoidHom.map_zpow, ← MonoidHom.map_mul, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
  congr 2
  ext i; fin_cases i <;> simp

lemma inl_conj {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ} (v : Fin 2 → ℤ) :
    (SemidirectProduct.inr (Multiplicative.ofAdd 1) : MappingTorusGroup γ) *
      SemidirectProduct.inl (Multiplicative.ofAdd v) =
    SemidirectProduct.inl (Multiplicative.ofAdd (Matrix.SpecialLinearGroup.toLin' γ v)) *
      SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
  have h := SemidirectProduct.inl_aut (φ := mappingTorusAction γ) (Multiplicative.ofAdd 1)
    (Multiplicative.ofAdd v)
  have e : mappingTorusAction γ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd (Matrix.SpecialLinearGroup.toLin' γ v) := by
    simp [mappingTorusAction]
  rw [e] at h
  rw [h]; simp

lemma cob (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (φ : MappingTorusGroup γ →* Q) :
    ∃ F : MappingTorusGroup γ → MappingTorusGroup γ → ZMod 3, ∀ g h k,
      (φ g).a * (φ h).b * (φ k).c = F h k - F (g*h) k + F g (h*k) - F g h := by
  set X : MappingTorusGroup γ := SemidirectProduct.inl (Multiplicative.ofAdd ![1,0]) with hX
  set Y : MappingTorusGroup γ := SemidirectProduct.inl (Multiplicative.ofAdd ![0,1]) with hY
  set Z : MappingTorusGroup γ := SemidirectProduct.inr (Multiplicative.ofAdd 1) with hZ
  have hXY : X * Y = Y * X := by rw [hX, hY, ← MonoidHom.map_mul, ← MonoidHom.map_mul, mul_comm]
  have h1 := inl_conj (γ := γ) ![1,0]
  have h2 := inl_conj (γ := γ) ![0,1]
  rw [inl_dec (Matrix.SpecialLinearGroup.toLin' γ _)] at h1 h2
  have h1' := congrArg φ h1
  have h2' := congrArg φ h2
  simp only [map_mul, map_zpow] at h1' h2'
  have hD := detz (φ X) (φ Y) (φ Z) _ _ _ _ (by rw [← map_mul, hXY, map_mul]) h1' h2'
  have hdet : (!![(φ X).a, (φ X).b, (φ X).c; (φ Y).a, (φ Y).b, (φ Y).c;
      (φ Z).a, (φ Z).b, (φ Z).c]).det = 0 := by
    rw [Matrix.det_fin_three]; simp; linear_combination hD
  obtain ⟨w, hw, hM⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have r0 := congrFun hM 0
  have r1 := congrFun hM 1
  have r2 := congrFun hM 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at r0 r1 r2
  refine rel (fun g => (φ g).a) (fun g => (φ g).b) (fun g => (φ g).c)
    (fun g h => by simp only [map_mul, mul_d]) (fun g h => by simp only [map_mul, mul_d])
    (fun g h => by simp only [map_mul, mul_d]) (w 0) (w 1) (w 2) ?_ ?_
  · rintro ⟨a, b, c⟩
    apply hw; ext i; fin_cases i <;> simp [a, b, c]
  · intro g
    have k0 : L (w 0) (w 1) (w 2) (φ X) = 1 := by
      change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
      congr 1; linear_combination r0
    have k1 : L (w 0) (w 1) (w 2) (φ Y) = 1 := by
      change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
      congr 1; linear_combination r1
    have k2 : L (w 0) (w 1) (w 2) (φ Z) = 1 := by
      change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
      congr 1; linear_combination r2
    have hg : g = X^(g.left.toAdd 0) * Y^(g.left.toAdd 1) * Z^(g.right.toAdd) := by
      rw [hX, hY, ← inl_dec, hZ, ← MonoidHom.map_zpow, ← ofAdd_zsmul]
      simp
    have : L (w 0) (w 1) (w 2) (φ g) = 1 := by
      rw [hg]; simp only [map_mul, map_zpow, k0, k1, k2, one_zpow, mul_one]
    exact congrArg Multiplicative.toAdd this

lemma nocob {U : Type} [AddCommGroup U] (ι : ZMod 3 →+ U) (hι : Function.Injective ι)
    (η : Q → Q → U)
    (E : ∀ g h k : Q, ι (g.a * h.b * k.c) = η h k - η (g*h) k + η g (h*k) - η g h) : False := by
  let w : Q := ⟨0,0,0,0,1,0,0,0,0,0⟩
  have wc : ∀ g : Q, w * g = g * w := by
    intro g; simp only [w, mul_d]; apply Qe <;> dsimp only <;> ring
  let μ : Q → U := fun g => η w g - η g w
  have hμ : ∀ g h : Q, μ (g*h) = μ g + μ h + ι (g.a*h.b) := by
    intro g h
    have e1 := E w g h
    have e2 := E g w h
    have e3 := E g h w
    have i1 : w.a * g.b * h.c = 0 := by simp [w]
    have i2 : g.a * w.b * h.c = 0 := by simp [w]
    have i3 : g.a * h.b * w.c = g.a * h.b := by simp [w]
    rw [i1, map_zero, wc g] at e1
    rw [i2, map_zero, wc h] at e2
    rw [i3] at e3
    rw [e3]
    have := congrArg₂ (· - ·) e1 e2
    simp only [sub_zero] at this
    rw [← sub_eq_zero]
    rw [eq_comm] at this
    rw [← this]
    simp only [μ]; abel
  let e1 : Q := ⟨1,0,0,0,0,0,0,0,0,0⟩
  let e2 : Q := ⟨0,1,0,0,0,0,0,0,0,0⟩
  let e3 : Q := ⟨0,0,1,0,0,0,0,0,0,0⟩
  let e4 : Q := ⟨0,0,0,1,0,0,0,0,0,0⟩
  let z : Q := ⟨0,0,0,0,0,1,0,0,0,0⟩
  let z' : Q := ⟨0,0,0,0,0,-1,0,0,0,0⟩
  have h1 : e1 * e2 = z * (e2 * e1) := by simp [e1, e2, z, mul_d]
  have h2 : e3 * e4 = z' * (e4 * e3) := by simp [e3, e4, z', mul_d]
  have h3 : z * z' = 1 := by simp [z, z', mul_d, one_d]
  have k1 := congrArg μ h1
  have k2 := congrArg μ h2
  have k3 := congrArg μ h3
  have k4 : μ 1 = 0 := by
    have t := hμ 1 1
    have i : (1:Q).a * (1:Q).b = 0 := by simp [one_d]
    rw [mul_one, i, map_zero, add_zero] at t
    simpa using t
  simp only [hμ] at k1 k2 k3
  simp [e1, e2, e3, e4, z, z', one_d] at k1 k2 k3
  have m1 : μ z = ι 1 := by
    have : μ z = (μ z + (μ e2 + μ e1)) - (μ e1 + μ e2) := by abel
    rw [this]; simp only [z, e1, e2]; rw [← k1]; abel
  have m2 : μ z' = 0 := by
    have : μ z' = (μ z' + (μ e4 + μ e3)) - (μ e3 + μ e4) := by abel
    rw [this]; simp only [z', e3, e4]; rw [← k2]; abel
  have m3 : μ z + μ z' = 0 := by
    simp only [z, z']; rw [k3]; exact k4
  rw [m1, m2, add_zero] at m3
  have := hι (m3.trans (map_zero ι).symm)
  exact absurd this (by decide)

lemma d2 {G : Type} [Group G] (f : (Fin 2 → G) → AddCircle (1:ℝ)) (g : Fin 3 → G) :
    (groupCohomology.inhomogeneousCochains (trivialU1 G)).d 2 3 f g =
      f ![g 1, g 2] - f ![g 0 * g 1, g 2] + f ![g 0, g 1 * g 2] - f ![g 0, g 1] := by
  rw [groupCohomology.inhomogeneousCochains.d_def]
  rw [inhomogeneousCochains.d_hom_apply]
  have e0 : (fun i : Fin 2 => g i.succ) = ![g 1, g 2] := by
    ext i; fin_cases i <;> rfl
  have e1 : Fin.contractNth (0 : Fin 3) (· * ·) g = ![g 0 * g 1, g 2] := by
    ext i; fin_cases i <;> rfl
  have e2 : Fin.contractNth (1 : Fin 3) (· * ·) g = ![g 0, g 1 * g 2] := by
    ext i; fin_cases i <;> rfl
  have e3 : Fin.contractNth (2 : Fin 3) (· * ·) g = ![g 0, g 1] := by
    ext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_three, e0, e1, e2, e3]
  simp
  abel

noncomputable def ff : (Fin 3 → Q) → AddCircle (1:ℝ) :=
  fun x => (ZMod.toAddCircle (N := 3)) ((x 0).a * (x 1).b * (x 2).c)

lemma ff_c : inhomogeneousCochains.d (trivialU1 Q) 3 ff = 0 := by
  funext g
  rw [inhomogeneousCochains.d_hom_apply]
  rw [Fin.sum_univ_four]
  have e1 : Fin.contractNth (0 : Fin 4) (· * ·) g = ![g 0 * g 1, g 2, g 3] := by
    ext i; fin_cases i <;> rfl
  have e2 : Fin.contractNth (1 : Fin 4) (· * ·) g = ![g 0, g 1 * g 2, g 3] := by
    ext i; fin_cases i <;> rfl
  have e3 : Fin.contractNth (2 : Fin 4) (· * ·) g = ![g 0, g 1, g 2 * g 3] := by
    ext i; fin_cases i <;> rfl
  have e4 : Fin.contractNth (3 : Fin 4) (· * ·) g = ![g 0, g 1, g 2] := by
    ext i; fin_cases i <;> rfl
  have e0 : (fun i : Fin 3 => g i.succ) = ![g 1, g 2, g 3] := by
    ext i; fin_cases i <;> rfl
  rw [e0, e1, e2, e3, e4]
  simp [ff, mul_d, add_mul, mul_add]
  abel_nf
  rfl

lemma pi_zero (K : CochainComplex (ModuleCat ℤ) ℕ) (x : K.cycles 3) :
    K.homologyπ 3 x = 0 ↔ ∃ y : K.X 2, K.d 2 3 y = K.iCycles 3 x := by
  have hinj : Function.Injective (K.iCycles 3) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hi : ∀ y, K.iCycles 3 (K.toCycles 2 3 y) = K.d 2 3 y := fun y => by
    rw [← ConcreteCategory.comp_apply, K.toCycles_i]
  have ex : (ShortComplex.mk (K.toCycles 2 3) (K.homologyπ 3) (by simp)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel 2 3 (by simp))
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 ex x h
    exact ⟨y, by rw [← hi]; exact congrArg _ hy⟩
  · rintro ⟨y, hy⟩
    have : K.toCycles 2 3 y = x := hinj (by rw [hi, hy])
    rw [← this, ← ConcreteCategory.comp_apply, K.toCycles_comp_homologyπ]; rfl

end OMA_H_O

open OMA_H_O OMA.S_mo_284465 CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284465.main) := by
  intro H
  have key := H Q (groupCohomology.π (trivialU1 Q) 3 (groupCohomology.cocyclesMk ff ff_c)) 0 ?_
  · replace key := (pi_zero _ _).1 key
    obtain ⟨y, hy⟩ := key
    rw [groupCohomology.iCocycles_mk] at hy
    refine nocob (ZMod.toAddCircle (N := 3)) (ZMod.toAddCircle_injective 3)
      (fun g h => y ![g, h]) (fun g h k => ?_)
    have := congrFun hy ![g, h, k]
    rw [d2] at this
    exact this.symm
  · intro γ φ
    rw [map_zero]
    let C := groupCohomology.cochainsMap (A := trivialU1 Q) (B := trivialU1 (MappingTorusGroup γ))
      φ (Rep.ofHom ⟨LinearMap.id, fun _ => by simp⟩)
    obtain ⟨F, hF⟩ := cob γ φ
    refine Eq.trans (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality C 3)
      (groupCohomology.cocyclesMk ff ff_c)) ((pi_zero _ _).2
        ⟨fun x => (ZMod.toAddCircle (N := 3)) (F (x 0) (x 1)), ?_⟩)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i C 3)
      (groupCohomology.cocyclesMk ff ff_c)).symm
    refine Eq.trans ?_ (congrArg (C.f 3) (groupCohomology.iCocycles_mk ff ff_c)).symm
    funext g
    rw [d2]
    have := congrArg (ZMod.toAddCircle (N := 3)) (hF (g 0) (g 1) (g 2))
    simp only [map_sub, map_add] at this
    exact this.symm
