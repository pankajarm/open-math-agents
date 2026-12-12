import OMAStatements.S_mo_354166
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_354166.Pf
open OMA.S_mo_354166

instance grpInst (G : Grp) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul_cancel
  npow n x := npow G x n
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  zpow z x := zpow G x z
  zpow_zero' _ := rfl
  zpow_succ' _ _ := rfl
  zpow_neg' _ _ := rfl
  div a b := G.mul a (G.inv b)
  div_eq_mul_inv _ _ := rfl

theorem mul_def (G : Grp) (a b : G.Carrier) : G.mul a b = a * b := rfl
theorem one_def (G : Grp) : G.one = 1 := rfl
theorem inv_def (G : Grp) (a : G.Carrier) : G.inv a = a⁻¹ := rfl
theorem zpow_def (G : Grp) (a : G.Carrier) (m : ℤ) : zpow G a m = a ^ m := rfl

theorem cent_npow (G : Grp) (g : G.Carrier) (n : ℕ) :
    (npow (centralizerGrp G g) (centGen G g) n).1 = npow G g n := by
  induction n with
  | zero => rfl
  | succ n ih => show G.mul _ g = G.mul _ g; rw [ih]

theorem cent_zpow (G : Grp) (g : G.Carrier) (m : ℤ) :
    (zpow (centralizerGrp G g) (centGen G g) m).1 = zpow G g m := by
  cases m with
  | ofNat n => exact cent_npow G g n
  | negSucc n => show G.inv _ = G.inv _; rw [cent_npow]

theorem cent_comm (G : Grp) (g : G.Carrier) (x : (centralizerGrp G g).Carrier) :
    centGen G g * x = x * centGen G g := Subtype.ext x.2

theorem cent_ord (G : Grp) (g : G.Carrier) (k : ℕ) (h : HasExactOrder G g k) (m : ℤ) :
    centGen G g ^ m = 1 ↔ (k : ℤ) ∣ m := by
  rw [← h.2 m]
  constructor
  · intro hm
    have := congrArg Subtype.val hm
    rw [← cent_zpow]; exact this
  · intro hm
    apply Subtype.ext
    exact (cent_zpow G g m).trans hm

section ext
variable {C Q : Grp} {γ : C.Carrier} {k : ℕ} (E : CentralExtData C γ k Q)

theorem gpow_eq_iff (ho : ∀ m : ℤ, γ ^ m = 1 ↔ (k : ℤ) ∣ m) (a b : ℤ) :
    γ ^ a = γ ^ b ↔ a % k = b % k := by
  rw [← Int.ModEq, Int.modEq_iff_dvd, ← ho, zpow_sub, mul_inv_eq_one, eq_comm]

def projHom : C.Carrier →* Q.Carrier where
  toFun := E.proj
  map_one' := E.proj_one
  map_mul' := E.proj_mul

theorem proj_mul' (a b : C.Carrier) : E.proj (a * b) = E.proj a * E.proj b := E.proj_mul a b

theorem proj_gpow (m : ℤ) : E.proj (γ ^ m) = 1 := by
  have h := map_zpow (projHom E) γ m
  simp only [projHom, MonoidHom.coe_mk, OneHom.coe_mk] at h
  rw [h, E.proj_gen]; exact one_zpow m

theorem proj_gs (m : ℤ) (q : Q.Carrier) : E.proj (γ ^ m * E.sect q) = q := by
  rw [proj_mul', proj_gpow, E.proj_sect, one_mul]

theorem decomp' (x : C.Carrier) : x = γ ^ ((E.coord x).val : ℤ) * E.sect (E.proj x) := E.decomp x

theorem coord_gs (ho : ∀ m : ℤ, γ ^ m = 1 ↔ (k : ℤ) ∣ m) (m : ℤ) (q : Q.Carrier) :
    ((E.coord (γ ^ m * E.sect q)).val : ℤ) = m % k := by
  have h := decomp' E (γ ^ m * E.sect q)
  rw [proj_gs, mul_left_inj, gpow_eq_iff ho] at h
  rw [h]
  have := (E.coord (γ ^ m * E.sect q)).isLt
  exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

theorem coord_gs_fin (ho : ∀ m : ℤ, γ ^ m = 1 ↔ (k : ℤ) ∣ m) (c : Fin k) (q : Q.Carrier) :
    E.coord (γ ^ ((c.val : ℕ) : ℤ) * E.sect q) = c := by
  apply Fin.ext
  have h := coord_gs E ho (c.val : ℤ) q
  have := c.isLt
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
  exact_mod_cast h

theorem coord_sect (ho : ∀ m : ℤ, γ ^ m = 1 ↔ (k : ℤ) ∣ m) (q : Q.Carrier) :
    (E.coord (E.sect q)).val = 0 := by
  have h := coord_gs E ho 0 q
  rw [zpow_zero, one_mul, Int.zero_emod] at h
  exact_mod_cast h

theorem sect_one' : E.sect 1 = 1 := E.sect_one

theorem coord_one (ho : ∀ m : ℤ, γ ^ m = 1 ↔ (k : ℤ) ∣ m) : (E.coord 1).val = 0 := by
  rw [← sect_one' E]; exact coord_sect E ho 1

theorem om_one_left (ho : ∀ m : ℤ, γ ^ m = 1 ↔ (k : ℤ) ∣ m) (q : Q.Carrier) :
    (E.coord (E.sect 1 * E.sect q)).val = 0 := by
  rw [sect_one', one_mul]; exact coord_sect E ho q

theorem om_one_right (ho : ∀ m : ℤ, γ ^ m = 1 ↔ (k : ℤ) ∣ m) (q : Q.Carrier) :
    (E.coord (E.sect q * E.sect 1)).val = 0 := by
  rw [sect_one', mul_one]; exact coord_sect E ho q

theorem sect_mul (a b : Q.Carrier) :
    E.sect a * E.sect b = γ ^ ((E.coord (E.sect a * E.sect b)).val : ℤ) * E.sect (a * b) := by
  conv_lhs => rw [decomp' E (E.sect a * E.sect b)]
  rw [proj_mul', E.proj_sect, E.proj_sect]

theorem keyT (hc : ∀ x : C.Carrier, γ * x = x * γ) (ho : ∀ m : ℤ, γ ^ m = 1 ↔ (k : ℤ) ∣ m)
    (q1 q2 : Q.Carrier) (a b e : ℕ) (f : ℤ) :
    (γ ^ (a : ℤ) * E.sect q1) * (γ ^ (b : ℤ) * E.sect q2) = γ ^ f * (γ ^ (e : ℤ) * E.sect (q1 * q2)) ↔
      (f + (e : ℤ)) % k = (((E.coord (E.sect q1 * E.sect q2)).val + a + b : ℕ) : ℤ) % k := by
  have hcomm : ∀ (m : ℤ) (x : C.Carrier), γ ^ m * x = x * γ ^ m := fun m x =>
    (Commute.zpow_left (hc x) m).eq
  have lhs : (γ ^ (a : ℤ) * E.sect q1) * (γ ^ (b : ℤ) * E.sect q2) =
      γ ^ ((((E.coord (E.sect q1 * E.sect q2)).val + a + b : ℕ) : ℤ)) * E.sect (q1 * q2) := by
    have hs := sect_mul E q1 q2
    generalize E.coord (E.sect q1 * E.sect q2) = w at hs ⊢
    rw [mul_assoc, ← mul_assoc (E.sect q1), ← hcomm, mul_assoc, hs, ← mul_assoc,
      ← mul_assoc, ← zpow_add, ← zpow_add]
    congr 2
    push_cast; ring
  rw [lhs, ← mul_assoc, ← zpow_add, mul_left_inj, gpow_eq_iff ho, eq_comm]

end ext
end OMA.S_mo_354166.Pf

namespace OMA.S_mo_354166.Pf
open OMA.S_mo_354166

theorem cs_ext {H : Grp} {n : ℕ} {x y : ClassifyingSimplex H n}
    (h : ∀ i j hij, x.val i j hij = y.val i j hij) : x = y := by
  cases x; cases y; congr; funext i j hij; exact h i j hij

theorem b2_ext {n : ℕ} {x y : B2IntSimplex n}
    (h : ∀ i j l hij hjl, x.val i j l hij hjl = y.val i j l hij hjl) : x = y := by
  cases x; cases y; congr; funext i j l hij hjl; exact h i j l hij hjl

theorem bqs_ext {C : Grp} {γ : C.Carrier} {n : ℕ} {x y : BorelQuotSimplex C γ n}
    (he : ∀ i j h, x.edge i j h = y.edge i j h) (hf : x.face = y.face) : x = y := by
  cases x; cases y; cases hf; congr; funext i j h; exact he i j h

theorem fps_ext {C : Grp} {γ : C.Carrier} {k : ℕ} {Q : Grp} {E : CentralExtData C γ k Q}
    {n : ℕ} {x y : FiorenzaPullbackSimplex C γ k Q E n}
    (hb : x.base = y.base) (hf : x.face = y.face) (he : ∀ i j h, x.eta i j h = y.eta i j h) :
    x = y := by
  cases x; cases y; cases hb; cases hf; congr; funext i j h; exact he i j h

def zeroB2 (n : ℕ) : B2IntSimplex n where
  val _ _ _ _ _ := 0
  norm_left _ _ _ := rfl
  norm_right _ _ _ := rfl
  cocycle _ _ _ _ _ _ _ := by simp

def b2Two (c : ℤ) : B2IntSimplex 2 where
  val i j l _ _ := if i < j ∧ j < l then c else 0
  norm_left _ _ _ := by simp
  norm_right _ _ _ := by simp
  cocycle i j l r hij hjl hlr := by
    have := i.isLt; have := j.isLt; have := l.isLt; have := r.isLt
    simp only [Fin.lt_def, Fin.le_def] at *
    split_ifs <;> omega

def csVerts (H : Grp) {n : ℕ} (h : Fin (n + 1) → H.Carrier) : ClassifyingSimplex H n where
  val i j _ := (h i)⁻¹ * h j
  diag i := inv_mul_cancel (h i)
  comp i j l _ _ := by
    show (h i)⁻¹ * h j * ((h j)⁻¹ * h l) = (h i)⁻¹ * h l
    group

def csOne (H : Grp) (n : ℕ) : ClassifyingSimplex H n where
  val _ _ _ := 1
  diag _ := rfl
  comp _ _ _ _ _ := mul_one (1 : H.Carrier)

section simp
variable {C Q : Grp} {γ : C.Carrier} {k : ℕ} (E : CentralExtData C γ k Q)
  (hc : ∀ x : C.Carrier, γ * x = x * γ) (ho : ∀ m : ℤ, γ ^ m = 1 ↔ (k : ℤ) ∣ m)
include hc ho

theorem cocyc (a b c : Q.Carrier) :
    ((E.coord (E.sect b * E.sect c)).val + (E.coord (E.sect a * E.sect (b * c))).val) % k =
    ((E.coord (E.sect (a * b) * E.sect c)).val + (E.coord (E.sect a * E.sect b)).val) % k := by
  have hcomm : ∀ (m : ℤ) (x : C.Carrier), γ ^ m * x = x * γ ^ m := fun m x =>
    (Commute.zpow_left (hc x) m).eq
  have h := mul_assoc (E.sect a) (E.sect b) (E.sect c)
  have h1 := sect_mul E a b
  have h2 := sect_mul E (a * b) c
  have h3 := sect_mul E b c
  have h4 := sect_mul E a (b * c)
  generalize E.coord (E.sect a * E.sect b) = w1 at h1 ⊢
  generalize E.coord (E.sect (a * b) * E.sect c) = w2 at h2 ⊢
  generalize E.coord (E.sect b * E.sect c) = w3 at h3 ⊢
  generalize E.coord (E.sect a * E.sect (b * c)) = w4 at h4 ⊢
  have L : (E.sect a * E.sect b) * E.sect c = γ ^ ((w1.val : ℤ) + w2.val) * E.sect (a * b * c) := by
    rw [h1, mul_assoc, h2, ← mul_assoc, ← zpow_add]
  have R : E.sect a * (E.sect b * E.sect c) =
      γ ^ ((w3.val : ℤ) + w4.val) * E.sect (a * (b * c)) := by
    rw [h3, ← mul_assoc, ← hcomm, mul_assoc, h4, ← mul_assoc, ← zpow_add]
  rw [L, R, mul_assoc a, mul_left_inj, gpow_eq_iff ho] at h
  have : (((w3.val + w4.val : ℕ) : ℤ)) % k = (((w2.val + w1.val : ℕ) : ℤ)) % k := by
    push_cast; rw [← h]; ring_nf
  exact_mod_cast this

def omegaMap : SSetMap (classifyingSSet Q) (b2ZModSSet k) where
  app n q :=
    { val := fun i j l hij hjl => extCocycle C γ k Q E (q.val i j hij) (q.val j l hjl)
      norm_left := fun i j hij => by
        show (E.coord (E.sect (q.val i i _) * E.sect (q.val i j hij))).val = 0
        rw [q.diag]; exact om_one_left E ho _
      norm_right := fun i j hij => by
        show (E.coord (E.sect (q.val i j hij) * E.sect (q.val j j _))).val = 0
        rw [q.diag]; exact om_one_right E ho _
      cocycle := fun i j l r hij hjl hlr => by
        show ((E.coord (E.sect (q.val j l hjl) * E.sect (q.val l r hlr))).val +
          (E.coord (E.sect (q.val i j hij) * E.sect (q.val j r _))).val) % k =
          ((E.coord (E.sect (q.val i l _) * E.sect (q.val l r hlr))).val +
          (E.coord (E.sect (q.val i j hij) * E.sect (q.val j l hjl))).val) % k
        rw [← q.comp j l r hjl hlr, ← q.comp i j l hij hjl]
        exact cocyc E hc ho _ _ _ }
  nat _ _ := rfl

def toB {n : ℕ} (x : FiorenzaPullbackSimplex C γ k Q E n) : BorelQuotSimplex C γ n where
  edge i j h := γ ^ ((x.eta i j h).val : ℤ) * E.sect (x.base.val i j h)
  edge_diag i := by
    show γ ^ ((x.eta i i _).val : ℤ) * E.sect (x.base.val i i _) = 1
    rw [x.eta_diag, x.base.diag]
    show γ ^ ((0 : ℕ) : ℤ) * E.sect 1 = 1
    rw [sect_one']; simp
  face := x.face
  compat i j l hij hjl := by
    show (γ ^ ((x.eta i j hij).val : ℤ) * E.sect (x.base.val i j hij)) *
      (γ ^ ((x.eta j l hjl).val : ℤ) * E.sect (x.base.val j l hjl)) =
      γ ^ (x.face.val i j l hij hjl) *
        (γ ^ ((x.eta i l _).val : ℤ) * E.sect (x.base.val i l _))
    rw [← x.base.comp i j l hij hjl]
    exact (keyT E hc ho _ _ _ _ _ _).2 (x.homotopy i j l hij hjl)

def ofB {n : ℕ} (y : BorelQuotSimplex C γ n) : FiorenzaPullbackSimplex C γ k Q E n where
  base :=
    { val := fun i j h => E.proj (y.edge i j h)
      diag := fun i => by rw [y.edge_diag]; exact E.proj_one
      comp := fun i j l hij hjl => by
        have := y.compat i j l hij hjl
        simp only [mul_def, zpow_def] at this ⊢
        rw [← proj_mul', this, proj_mul', proj_gpow, one_mul] }
  face := y.face
  eta i j h := E.coord (y.edge i j h)
  eta_diag i := by rw [y.edge_diag]; exact coord_one E ho
  homotopy i j l hij hjl := by
    have hp : E.proj (y.edge i l (Nat.le_trans hij hjl)) =
        E.proj (y.edge i j hij) * E.proj (y.edge j l hjl) := by
      rw [← proj_mul']
      have := y.compat i j l hij hjl
      simp only [mul_def, zpow_def] at this
      rw [this, proj_mul', proj_gpow, one_mul]
    have h2 : (γ ^ ((E.coord (y.edge i j hij)).val : ℤ) * E.sect (E.proj (y.edge i j hij))) *
        (γ ^ ((E.coord (y.edge j l hjl)).val : ℤ) * E.sect (E.proj (y.edge j l hjl))) =
        γ ^ (y.face.val i j l hij hjl) *
        (γ ^ ((E.coord (y.edge i l (Nat.le_trans hij hjl))).val : ℤ) *
          E.sect (E.proj (y.edge i j hij) * E.proj (y.edge j l hjl))) := by
      rw [← hp, ← decomp', ← decomp', ← decomp']
      exact y.compat i j l hij hjl
    exact (keyT E hc ho _ _ _ _ _ _).1 h2

end simp
end OMA.S_mo_354166.Pf

namespace OMA.S_mo_354166.Pf
open OMA.S_mo_354166

section isos
variable {C Q : Grp} {γ : C.Carrier} {k : ℕ} (E : CentralExtData C γ k Q)
  (hc : ∀ x : C.Carrier, γ * x = x * γ) (ho : ∀ m : ℤ, γ ^ m = 1 ↔ (k : ℤ) ∣ m)
include hc ho

theorem ofB_toB {n : ℕ} (x : FiorenzaPullbackSimplex C γ k Q E n) :
    ofB E hc ho (toB E hc ho x) = x := by
  apply fps_ext
  · apply cs_ext; intro i j h; exact proj_gs E _ _
  · rfl
  · intro i j h; exact coord_gs_fin E ho _ _

theorem toB_ofB {n : ℕ} (y : BorelQuotSimplex C γ n) :
    toB E hc ho (ofB E hc ho y) = y := by
  apply bqs_ext
  · intro i j h; exact (decomp' E _).symm
  · rfl

def isoFB : SSetIso (fiorenzaPullbackSSet C γ k Q E) (borelQuotSSet C γ) where
  toMap := ⟨fun _ x => toB E hc ho x, fun _ _ => rfl⟩
  invMap := ⟨fun _ y => ofB E hc ho y, fun _ _ => rfl⟩
  left_inv _ x := ofB_toB E hc ho x
  right_inv _ y := toB_ofB E hc ho y

def borelOfCS {n : ℕ} (y : ClassifyingSimplex C n) : BorelQuotSimplex C γ n where
  edge := y.val
  edge_diag := y.diag
  face := zeroB2 n
  compat i j l hij hjl := by
    show y.val i j hij * y.val j l hjl = γ ^ (0 : ℤ) * y.val i l _
    rw [zpow_zero, one_mul]; exact y.comp i j l hij hjl

def fiberTo {n : ℕ}
    (x : (fiberOverZeroSSet (fiorenzaPullbackSSet C γ k Q E) (fiorenzaProjB2Z C γ k Q E)).Simplex n) :
    ClassifyingSimplex C n where
  val i j h := (toB E hc ho x.1).edge i j h
  diag i := (toB E hc ho x.1).edge_diag i
  comp i j l hij hjl := by
    have h1 := (toB E hc ho x.1).compat i j l hij hjl
    have h0 : x.1.face.val i j l hij hjl = 0 := x.2 i j l hij hjl
    show C.mul _ _ = _
    rw [h1, zpow_def]
    show γ ^ (x.1.face.val i j l hij hjl) * _ = _
    rw [h0, zpow_zero, one_mul]

def fiberOf {n : ℕ} (y : ClassifyingSimplex C n) :
    (fiberOverZeroSSet (fiorenzaPullbackSSet C γ k Q E) (fiorenzaProjB2Z C γ k Q E)).Simplex n :=
  ⟨ofB E hc ho (borelOfCS y), fun _ _ _ _ _ => rfl⟩

def isoFiber : SSetIso
    (fiberOverZeroSSet (fiorenzaPullbackSSet C γ k Q E) (fiorenzaProjB2Z C γ k Q E))
    (classifyingSSet C) where
  toMap := ⟨fun _ x => fiberTo E hc ho x, fun _ _ => rfl⟩
  invMap := ⟨fun _ y => fiberOf E hc ho y, fun _ _ => rfl⟩
  left_inv n x := by
    apply Subtype.ext
    show ofB E hc ho (borelOfCS (fiberTo E hc ho x)) = x.1
    conv_rhs => rw [← ofB_toB E hc ho x.1]
    congr 1
    apply bqs_ext
    · intro i j h; rfl
    · apply b2_ext; intro i j l hij hjl; exact (x.2 i j l hij hjl).symm
  right_inv n y := by
    apply cs_ext; intro i j h
    exact (decomp' E _).symm

end isos
end OMA.S_mo_354166.Pf

namespace OMA.S_mo_354166.Pf
open OMA.S_mo_354166

section one
variable (G : Grp) {k : ℕ} {Q : Grp}
  (E : CentralExtData (centralizerGrp G G.one) (centGen G G.one) k Q)
  (hc : ∀ x : (centralizerGrp G G.one).Carrier, centGen G G.one * x = x * centGen G G.one)
  (ho : ∀ m : ℤ, centGen G G.one ^ m = 1 ↔ (k : ℤ) ∣ m)
include hc ho

theorem gen1 : centGen G G.one = 1 := Subtype.ext rfl

theorem gen1pow (m : ℤ) : centGen G G.one ^ m = 1 := by rw [gen1 G hc ho, one_zpow]

def liftC (x : G.Carrier) : (centralizerGrp G G.one).Carrier :=
  ⟨x, by rw [G.one_mul, G.mul_one]⟩

def to4 {n : ℕ} (x : FiorenzaPullbackSimplex (centralizerGrp G G.one) (centGen G G.one) k Q E n) :
    ClassifyingSimplex G n × B2IntSimplex n :=
  (⟨fun i j h => ((toB E hc ho x).edge i j h).1,
    fun i => congrArg Subtype.val ((toB E hc ho x).edge_diag i),
    fun i j l hij hjl => by
      have h1 := (toB E hc ho x).compat i j l hij hjl
      show ((centralizerGrp G G.one).mul _ _).1 = _
      rw [h1, zpow_def, gen1pow G hc ho]
      show G.mul G.one _ = _
      rw [G.one_mul]⟩, x.face)

def b4 {n : ℕ} (p : ClassifyingSimplex G n × B2IntSimplex n) :
    BorelQuotSimplex (centralizerGrp G G.one) (centGen G G.one) n where
  edge i j h := liftC G (p.1.val i j h)
  edge_diag i := Subtype.ext (p.1.diag i)
  face := p.2
  compat i j l hij hjl := by
    apply Subtype.ext
    show G.mul (p.1.val i j hij) (p.1.val j l hjl) =
      ((centralizerGrp G G.one).mul (zpow _ (centGen G G.one) _) (liftC G (p.1.val i l _))).1
    rw [zpow_def, gen1pow G hc ho]
    show _ = G.mul G.one _
    rw [G.one_mul]; exact p.1.comp i j l hij hjl

def iso4 : SSetIso (fiorenzaPullbackSSet (centralizerGrp G G.one) (centGen G G.one) k Q E)
    (prodSSet (classifyingSSet G) b2IntSSet) where
  toMap := ⟨fun _ x => to4 G E hc ho x, fun _ _ => rfl⟩
  invMap := ⟨fun _ p => ofB E hc ho (b4 G hc ho p), fun _ _ => rfl⟩
  left_inv n x := by
    show ofB E hc ho (b4 G hc ho (to4 G E hc ho x)) = x
    conv_rhs => rw [← ofB_toB E hc ho x]
    congr 1
  right_inv n p := by
    show to4 G E hc ho (ofB E hc ho (b4 G hc ho p)) = p
    apply Prod.ext
    · apply cs_ext; intro i j h
      show ((toB E hc ho (ofB E hc ho (b4 G hc ho p))).edge i j h).1 = _
      rw [toB_ofB]; rfl
    · rfl

end one

section pis
variable {C Q : Grp} {γ : C.Carrier} {k : ℕ} (E : CentralExtData C γ k Q)
  (hc : ∀ x : C.Carrier, γ * x = x * γ) (ho : ∀ m : ℤ, γ ^ m = 1 ↔ (k : ℤ) ∣ m)
include hc ho

def x1 (q : Q.Carrier) : FiorenzaPullbackSimplex C γ k Q E 1 :=
  ofB E hc ho (borelOfCS (csVerts C (fun i => if i = 0 then 1 else E.sect q)))

theorem x1_base (q : Q.Carrier) : (x1 E hc ho q).base.val 0 1 (Nat.zero_le _) = q := by
  show E.proj ((if (0 : Fin 2) = 0 then (1 : C.Carrier) else E.sect q)⁻¹ *
    (if (1 : Fin 2) = 0 then 1 else E.sect q)) = q
  simp [E.proj_sect]

def sig2 (hk : 0 < k) (q : Q.Carrier) (a b : Fin k) : FiorenzaPullbackSimplex C γ k Q E 2 where
  base := csVerts Q (fun i => if i = 0 then 1 else q)
  face := b2Two ((a.val : ℤ) - b.val)
  eta i j _ := if i = 0 ∧ j = 1 then a else if i = 0 ∧ j = 2 then b else ⟨0, hk⟩
  eta_diag i := by fin_cases i <;> simp
  homotopy i j l hij hjl := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp at hij hjl <;>
      simp [b2Two, csVerts, extCocycle, mul_def, sect_one', coord_sect E ho, coord_one E ho]


def sph (hk : 0 < k) (n : ℤ) : FiorenzaPullbackSimplex C γ k Q E 2 where
  base := csOne Q 2
  face := b2Two ((k : ℤ) * n)
  eta _ _ _ := ⟨0, hk⟩
  eta_diag _ := rfl
  homotopy i j l hij hjl := by
    show ((if i < j ∧ j < l then (k : ℤ) * n else 0) + ((0 : ℕ) : ℤ)) % k =
      (((E.coord (E.sect 1 * E.sect 1)).val + 0 + 0 : ℕ) : ℤ) % k
    rw [om_one_left E ho]
    split_ifs <;> simp

omit hc ho in
theorem face_two (x : B2IntSimplex 2) : x = b2Two (x.val 0 1 2 (Nat.zero_le _) (Nat.le_succ _)) := by
  apply b2_ext
  intro i j l hij hjl
  show _ = if i < j ∧ j < l then _ else _
  split_ifs with h
  · have hi : i = 0 := by
      have := l.isLt; rw [Fin.lt_def] at h; rw [Fin.lt_def] at h; apply Fin.ext; simp; omega
    have hj : j = 1 := by
      have := l.isLt; rw [Fin.lt_def, Fin.lt_def] at h; apply Fin.ext; simp; omega
    have hl : l = 2 := by
      have := l.isLt; rw [Fin.lt_def, Fin.lt_def] at h; apply Fin.ext; simp; omega
    subst hi hj hl; rfl
  · have : i = j ∨ j = l := by
      rw [Fin.lt_def, Fin.lt_def] at h; rw [Fin.le_def] at hij hjl
      by_cases h1 : i = j
      · exact Or.inl h1
      · right; apply Fin.ext; have : i.val ≠ j.val := fun e => h1 (Fin.ext e); omega
    rcases this with h1 | h1
    · subst h1; exact x.norm_left _ _ _
    · subst h1; exact x.norm_right _ _ _

end pis
end OMA.S_mo_354166.Pf

open OMA.S_mo_354166 OMA.S_mo_354166.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_354166.main := by
  intro G g k Q hord E
  have hk : 0 < k := hord.1
  have hc := cent_comm G g
  have ho := cent_ord G g k hord
  refine ⟨⟨omegaMap E hc ho, fun _ _ _ _ _ _ _ => rfl⟩, ⟨isoFB E hc ho, fun _ _ => rfl⟩,
    ⟨isoFiber E hc ho⟩, fun hg => ?_, ⟨fun q => ⟨x1 E hc ho q, x1_base E hc ho q⟩,
    fun x y => ⟨?_, ?_⟩⟩, ?_⟩
  · subst hg
    exact ⟨iso4 G E hc ho⟩
  · rintro ⟨σ, h1, -, h3, -, h5, -⟩
    have := σ.base.comp 0 1 2 (Nat.zero_le _) (Nat.le_succ _)
    rw [h1, h5, h3, Q.mul_one] at this
    exact this
  · intro h
    refine ⟨sig2 E ho hk (x.base.val 0 1 (Nat.zero_le _)) (x.eta 0 1 (Nat.zero_le _))
      (y.eta 0 1 (Nat.zero_le _)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (if (0 : Fin 3) = 0 then (1 : Q.Carrier) else _)⁻¹ *
        (if (1 : Fin 3) = 0 then 1 else x.base.val 0 1 (Nat.zero_le _)) = _
      simp
    · rfl
    · show (if (0 : Fin 3) = 0 then (1 : Q.Carrier) else _)⁻¹ *
        (if (2 : Fin 3) = 0 then 1 else x.base.val 0 1 (Nat.zero_le _)) = _
      simp [h]
    · rfl
    · show (if (1 : Fin 3) = 0 then (1 : Q.Carrier) else x.base.val 0 1 (Nat.zero_le _))⁻¹ *
        (if (2 : Fin 3) = 0 then 1 else x.base.val 0 1 (Nat.zero_le _)) = 1
      simp
    · rfl
  · have hdiv : ∀ s : Spherical2Simplex (centralizerGrp G g) (centGen G g) k Q E,
        (k : ℤ) ∣ s.1.face.val 0 1 2 (Nat.zero_le _) (Nat.le_succ _) := by
      intro s
      have h := s.1.homotopy 0 1 2 (Nat.zero_le _) (Nat.le_succ _)
      rw [s.2.2, s.2.2, s.2.2] at h
      have hb1 := s.2.1 0 1 (Nat.zero_le _)
      have hb2 := s.2.1 1 2 (Nat.le_succ _)
      simp only [extCocycle] at h
      rw [hb1, hb2] at h
      have h0 : (E.coord (E.sect 1 * E.sect 1)).val = 0 := om_one_left E ho 1
      rw [show E.coord ((centralizerGrp G g).mul (E.sect Q.one) (E.sect Q.one)) =
        E.coord (E.sect 1 * E.sect 1) from rfl, h0] at h
      simp at h
      exact h
    refine ⟨fun s => s.1.face.val 0 1 2 (Nat.zero_le _) (Nat.le_succ _) / k,
      fun n => Subtype.mk (sph E ho hk n) ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_, ?_⟩
    · intro s
      apply Subtype.ext
      apply fps_ext
      · apply cs_ext; intro i j h; exact (s.2.1 i j h).symm
      · show b2Two _ = _
        rw [Int.mul_ediv_cancel' (hdiv s)]
        exact (face_two _).symm
      · intro i j h; apply Fin.ext; exact (s.2.2 i j h).symm
    · intro n
      show (if (0 : Fin 3) < 1 ∧ (1 : Fin 3) < 2 then (k : ℤ) * n else 0) / k = n
      simp only [show (0 : Fin 3) < 1 ∧ (1 : Fin 3) < 2 from by decide, if_true]
      exact Int.mul_ediv_cancel_left n (by omega)
    · intro s
      exact (Int.mul_ediv_cancel' (hdiv s)).symm
