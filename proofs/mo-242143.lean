import OMAStatements.S_mo_242143
import Mathlib
-- Credit: @pankajarm

namespace OMA.X168w5C
open OMA.S_mo_242143

def dataOf (R : Type) [CommRing R] : CommRingData R where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_neg_cancel := add_neg_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  left_distrib := mul_add

abbrev ringOf {R : Type} (cR : CommRingData R) : CommRing R :=
  letI : Add R := ⟨cR.add⟩
  letI : Mul R := ⟨cR.mul⟩
  letI : Neg R := ⟨cR.neg⟩
  letI : Zero R := ⟨cR.zero⟩
  letI : One R := ⟨cR.one⟩
  CommRing.ofMinimalAxioms cR.add_assoc cR.zero_add
    (fun a => by
      show cR.add (cR.neg a) a = cR.zero
      rw [cR.add_comm]; exact cR.add_neg_cancel a)
    cR.mul_assoc cR.mul_comm cR.one_mul cR.left_distrib

theorem dataOf_ringOf {R : Type} (cR : CommRingData R) : @dataOf R (ringOf cR) = cR := by
  cases cR; rfl

section FM
variable {R : Type} [CommRing R]

noncomputable def eL {α : Type} (l : List (α × R)) : MonoidAlgebra R α :=
  (l.map fun p => MonoidAlgebra.single p.1 p.2).sum

theorem eL_coeff {α : Type} [DecidableEq α] (l : List (α × R)) (a : α) :
    (eL l).coeff a = rawCoeff (dataOf R) l a := by
  induction l with
  | nil => simp [eL, rawCoeff, dataOf]
  | cons p t ih =>
    simp only [eL, List.map_cons, List.sum_cons, MonoidAlgebra.coeff_add] at ih ⊢
    rw [Finsupp.add_apply, ih, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [rawCoeff, List.foldr_cons]
    split_ifs <;> simp [dataOf]

noncomputable def E {α : Type} [DecidableEq α] : FreeMod R α (dataOf R) → MonoidAlgebra R α :=
  Quotient.lift eL (fun l₁ l₂ h => by
    apply MonoidAlgebra.coeff_injective
    ext a
    rw [eL_coeff, eL_coeff]
    exact h a)

theorem E_mk {α : Type} [DecidableEq α] (l : List (α × R)) :
    E (Quotient.mk (freeModSetoid (dataOf R)) l) = eL l := rfl

theorem E_inj {α : Type} [DecidableEq α] : Function.Injective (E (R := R) (α := α)) := by
  intro x y h
  induction x using Quotient.ind
  induction y using Quotient.ind
  apply Quotient.sound
  intro a
  have := congrArg (fun z => z.coeff a) h
  simp only [E_mk, eL_coeff] at this
  exact this

theorem E_add {α : Type} [DecidableEq α] (x y : FreeMod R α (dataOf R)) :
    E (FreeMod.add x y) = E x + E y := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  simp [FreeMod.add, E_mk, eL]

theorem E_smul {α : Type} [DecidableEq α] (r : R) (x : FreeMod R α (dataOf R)) :
    E (FreeMod.smul r x) = r • E x := by
  induction x using Quotient.ind with
  | _ l =>
  simp only [FreeMod.smul, Quotient.lift_mk, E_mk, eL]
  induction l with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.sum_cons, smul_add, ih, MonoidAlgebra.smul_single']
    rfl

theorem E_zero {α : Type} [DecidableEq α] : E (FreeMod.zero : FreeMod R α (dataOf R)) = 0 := by
  simp [FreeMod.zero, E_mk, eL]

theorem E_single {α : Type} [DecidableEq α] (a : α) (r : R) :
    E (FreeMod.single a r : FreeMod R α (dataOf R)) = MonoidAlgebra.single a r := by
  simp [FreeMod.single, E_mk, eL]

theorem E_surj {α : Type} [DecidableEq α] : Function.Surjective (E (R := R) (α := α)) := by
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨FreeMod.zero, E_zero⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨FreeMod.add a b, E_add a b⟩
  | single m r => exact ⟨FreeMod.single m r, E_single m r⟩

noncomputable def Eq' {α : Type} [DecidableEq α] : FreeMod R α (dataOf R) ≃ MonoidAlgebra R α :=
  Equiv.ofBijective E ⟨E_inj, E_surj⟩

theorem E_Eq'_symm {α : Type} [DecidableEq α] (y : MonoidAlgebra R α) :
    E (Eq'.symm y : FreeMod R α (dataOf R)) = y :=
  Eq'.apply_symm_apply y

/-- linear extension -/
noncomputable def LL {α β : Type} (g : α → MonoidAlgebra R β) (y : MonoidAlgebra R α) :
    MonoidAlgebra R β :=
  Finsupp.linearCombination R g y.coeff

theorem LL_single {α β : Type} (g : α → MonoidAlgebra R β) (a : α) (r : R) :
    LL g (MonoidAlgebra.single a r) = r • g a := by
  simp [LL, MonoidAlgebra.coeff_single]

theorem LL_add {α β : Type} (g : α → MonoidAlgebra R β) (x y : MonoidAlgebra R α) :
    LL g (x + y) = LL g x + LL g y := by
  simp [LL, MonoidAlgebra.coeff_add]

theorem LL_zero {α β : Type} (g : α → MonoidAlgebra R β) : LL g 0 = 0 := by
  simp [LL]

theorem LL_smul {α β : Type} (g : α → MonoidAlgebra R β) (r : R) (x : MonoidAlgebra R α) :
    LL g (r • x) = r • LL g x := by
  simp [LL, MonoidAlgebra.coeff_smul]

theorem E_lift {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → FreeMod R β (dataOf R)) (x : FreeMod R α (dataOf R)) :
    E (FreeMod.lift f x) = LL (fun a => E (f a)) (E x) := by
  induction x using Quotient.ind with
  | _ l =>
  rw [E_mk]
  induction l with
  | nil =>
    simp only [eL, List.map_nil, List.sum_nil, LL_zero]
    exact E_zero
  | cons p t ih =>
    have : FreeMod.lift f (Quotient.mk (freeModSetoid (dataOf R)) (p :: t)) =
        FreeMod.add (FreeMod.smul p.2 (f p.1))
          (FreeMod.lift f (Quotient.mk (freeModSetoid (dataOf R)) t)) := rfl
    rw [this, E_add, E_smul, ih]
    simp only [eL, List.map_cons, List.sum_cons, LL_add, LL_single]

end FM


section Mon
variable {n : ℕ}

def act1 : Fin n × Fin n → List (Fin n) → List (Fin n) × (Fin n × Fin n)
  | e, [] => ([], e)
  | e, r :: u => ((e.1 :: (act1 (r, e.2) u).1), (act1 (r, e.2) u).2)

def actw : List (Fin n × Fin n) → List (Fin n) → List (Fin n) × List (Fin n × Fin n)
  | [], u => (u, [])
  | e :: h, u => ((act1 e (actw h u).1).1, (act1 e (actw h u).1).2 :: (actw h u).2)

theorem act1_append (u w : List (Fin n)) (e : Fin n × Fin n) :
    act1 e (u ++ w) = ((act1 e u).1 ++ (act1 (act1 e u).2 w).1, (act1 (act1 e u).2 w).2) := by
  induction u generalizing e with
  | nil => rfl
  | cons r u ih => simp only [List.cons_append, act1, ih, List.cons_append]

theorem actw_append_v (h : List (Fin n × Fin n)) (u w : List (Fin n)) :
    actw h (u ++ w) = ((actw h u).1 ++ (actw (actw h u).2 w).1, (actw (actw h u).2 w).2) := by
  induction h with
  | nil => rfl
  | cons e h ih => simp only [actw, ih, act1_append]

theorem actw_append_e (h h' : List (Fin n × Fin n)) (u : List (Fin n)) :
    actw (h ++ h') u = ((actw h (actw h' u).1).1, (actw h (actw h' u).1).2 ++ (actw h' u).2) := by
  induction h with
  | nil => rfl
  | cons e h ih => simp only [List.cons_append, actw, ih]

theorem actw_nil (h : List (Fin n × Fin n)) : actw h [] = ([], h) := by
  induction h with
  | nil => rfl
  | cons e h ih => simp only [actw, ih, act1]

abbrev CB (n : ℕ) : Type := CrossBasis n

def cbMul (x y : CrossBasis n) : CrossBasis n :=
  (x.1 ++ (actw x.2 y.1).1, (actw x.2 y.1).2 ++ y.2)

instance : Monoid (CB n) where
  mul := cbMul
  one := (([] : List (Fin n)), ([] : List (Fin n × Fin n)))
  mul_assoc x y z := by
    show cbMul (cbMul x y) z = cbMul x (cbMul y z)
    simp only [cbMul, actw_append_v, actw_append_e, List.append_assoc]
  one_mul x := by
    show cbMul ([], []) x = x
    simp [cbMul, actw]
  mul_one x := by
    show cbMul x ([], []) = x
    simp [cbMul, actw_nil]

theorem cb_mul_def (x y : CB n) : x * y = cbMul x y := rfl
theorem cb_one_def : (1 : CB n) = (([] : List (Fin n)), ([] : List (Fin n × Fin n))) := rfl

def toCB (x : CrossBasis n) : CB n := x
def ofCB (x : CB n) : CrossBasis n := x

def gV (r : Fin n) : CB n := ([r], [])
def gE (e : Fin n × Fin n) : CB n := ([], [e])

theorem prod_gV (u : List (Fin n)) : (u.map gV).prod = toCB (u, []) := by
  induction u with
  | nil => rfl
  | cons r u ih =>
    rw [List.map_cons, List.prod_cons, ih, cb_mul_def]
    simp [cbMul, gV, actw, toCB]

theorem prod_gE (h : List (Fin n × Fin n)) : (h.map gE).prod = toCB ([], h) := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    rw [List.map_cons, List.prod_cons, ih, cb_mul_def]
    simp [cbMul, gE, actw, act1, toCB]

theorem cb_decomp (x : CrossBasis n) : toCB x = (x.1.map gV).prod * (x.2.map gE).prod := by
  rw [prod_gV, prod_gE, cb_mul_def]
  simp [cbMul, actw, toCB]

section Gen
variable {T : Type*} [Monoid T] (gv : Fin n → T) (ge : Fin n × Fin n → T)

def homFun (x : CB n) : T := ((ofCB x).1.map gv).prod * ((ofCB x).2.map ge).prod

theorem homG1 (hrel : ∀ i j r, ge (i, j) * gv r = gv i * ge (r, j)) :
    ∀ (u : List (Fin n)) (e : Fin n × Fin n),
    ge e * (u.map gv).prod = ((act1 e u).1.map gv).prod * ge (act1 e u).2 := by
  intro u
  induction u with
  | nil => intro e; simp [act1]
  | cons r u ih =>
    intro e
    simp only [List.map_cons, List.prod_cons, act1]
    rw [← mul_assoc, show e = (e.1, e.2) from rfl, hrel, mul_assoc, ih, mul_assoc]

theorem homG2 (hrel : ∀ i j r, ge (i, j) * gv r = gv i * ge (r, j)) :
    ∀ (h : List (Fin n × Fin n)) (u : List (Fin n)),
    (h.map ge).prod * (u.map gv).prod =
      ((actw h u).1.map gv).prod * ((actw h u).2.map ge).prod := by
  intro h
  induction h with
  | nil => intro u; simp [actw]
  | cons e h ih =>
    intro u
    simp only [List.map_cons, List.prod_cons, actw]
    rw [mul_assoc, ih, ← mul_assoc, homG1 gv ge hrel, mul_assoc]

theorem homFun_mul (hrel : ∀ i j r, ge (i, j) * gv r = gv i * ge (r, j)) (x y : CrossBasis n) :
    homFun gv ge (toCB (cbMul x y)) = homFun gv ge (toCB x) * homFun gv ge (toCB y) := by
  simp only [homFun, cbMul, ofCB, toCB, List.map_append, List.prod_append]
  rw [mul_assoc, mul_assoc, ← mul_assoc ((x.2.map ge).prod), homG2 gv ge hrel]
  simp only [mul_assoc]

def homCB (hrel : ∀ i j r, ge (i, j) * gv r = gv i * ge (r, j)) : CB n →* T where
  toFun := homFun gv ge
  map_one' := by simp [homFun, cb_one_def, ofCB]
  map_mul' x y := homFun_mul gv ge hrel x y

theorem homCB_gV (hrel : ∀ i j r, ge (i, j) * gv r = gv i * ge (r, j)) (r : Fin n) :
    homCB gv ge hrel (gV r) = gv r := by
  show homFun gv ge (gV r) = gv r
  simp [homFun, gV, ofCB]

theorem homCB_gE (hrel : ∀ i j r, ge (i, j) * gv r = gv i * ge (r, j)) (e : Fin n × Fin n) :
    homCB gv ge hrel (gE e) = ge e := by
  show homFun gv ge (gE e) = ge e
  simp [homFun, gE, ofCB]

end Gen

theorem algHom_ext_gen {R : Type} [CommRing R] {A : Type*} [Semiring A] [Algebra R A]
    {F G : MonoidAlgebra R (CB n) →ₐ[R] A}
    (hv : ∀ r, F (MonoidAlgebra.single (gV r) 1) = G (MonoidAlgebra.single (gV r) 1))
    (he : ∀ e, F (MonoidAlgebra.single (gE e) 1) = G (MonoidAlgebra.single (gE e) 1)) :
    F = G := by
  have hprod : ∀ (l : List (CB n)), (∀ x ∈ l, F (MonoidAlgebra.single x 1) =
      G (MonoidAlgebra.single x 1)) →
      F (MonoidAlgebra.single l.prod 1) = G (MonoidAlgebra.single l.prod 1) := by
    intro l
    induction l with
    | nil => intro _; simp only [List.prod_nil, ← MonoidAlgebra.one_def, map_one]
    | cons x l ih =>
      intro hl
      have : (MonoidAlgebra.single ((x :: l).prod) (1 : R)) =
          MonoidAlgebra.single x 1 * MonoidAlgebra.single l.prod 1 := by
        rw [MonoidAlgebra.single_mul_single, List.prod_cons, mul_one]
      rw [this, map_mul, map_mul, hl x (by simp), ih (fun y hy => hl y (by simp [hy]))]
  apply MonoidAlgebra.algHom_ext
  swap
  · exact Subsingleton.elim _ _
  intro m
  rw [show m = toCB (ofCB m) from rfl, cb_decomp, ← List.prod_append]
  apply hprod
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨r, _, rfl⟩ := List.mem_map.1 h; exact hv r
  · obtain ⟨e, _, rfl⟩ := List.mem_map.1 h; exact he e

end Mon


section Bi
variable {R : Type} [CommRing R] {n : ℕ}

open MonoidAlgebra

@[simp] theorem gE_mul_gV (i k r : Fin n) : gE (i, k) * gV r = toCB ([i], [(r, k)]) := rfl
@[simp] theorem gE_mul_gE (a b : Fin n × Fin n) : gE a * gE b = toCB ([], [a, b]) := rfl
@[simp] theorem gV_mul_gE (r : Fin n) (a : Fin n × Fin n) : gV r * gE a = toCB ([r], [a]) := rfl

noncomputable def dV (R : Type) [CommRing R] (r : Fin n) : MonoidAlgebra R (CB n × CB n) :=
  single (gV r, 1) 1 + ∑ s, single (gE (r, s), gV s) 1

noncomputable def dE (R : Type) [CommRing R] (e : Fin n × Fin n) :
    MonoidAlgebra R (CB n × CB n) :=
  ∑ k, single (gE (e.1, k), gE (k, e.2)) 1

theorem relD (i j r : Fin n) : dE R (i, j) * dV R r = dV R i * dE R (r, j) := by
  simp only [dE, dV, Finset.sum_mul, Finset.mul_sum, mul_add, add_mul, single_mul_single,
    Prod.mk_mul_mk, mul_one, one_mul, gE_mul_gV, gE_mul_gE, gV_mul_gE]
  rw [Finset.sum_add_distrib]

def eV (R : Type) [CommRing R] (_ : Fin n) : R := 0
def eE (R : Type) [CommRing R] (e : Fin n × Fin n) : R := if e.1 = e.2 then 1 else 0

theorem relEps (i j r : Fin n) : eE R (i, j) * eV R r = eV R i * eE R (r, j) := by
  simp [eV]

noncomputable def Del (R : Type) [CommRing R] (n : ℕ) :
    MonoidAlgebra R (CB n) →ₐ[R] MonoidAlgebra R (CB n × CB n) :=
  lift R _ (CB n) (homCB (dV R) (dE R) relD)

noncomputable def Eps (R : Type) [CommRing R] (n : ℕ) : MonoidAlgebra R (CB n) →ₐ[R] R :=
  lift R R (CB n) (homCB (eV R) (eE R) relEps)

theorem Del_gV (r : Fin n) : Del R n (single (gV r) 1) = dV R r := by
  simp [Del, homCB_gV]
theorem Del_gE (e : Fin n × Fin n) : Del R n (single (gE e) 1) = dE R e := by
  simp [Del, homCB_gE]
theorem Eps_gV (r : Fin n) : Eps R n (single (gV r) 1) = 0 := by
  simp [Eps, homCB_gV, eV]
theorem Eps_gE (e : Fin n × Fin n) : Eps R n (single (gE e) 1) = if e.1 = e.2 then 1 else 0 := by
  simp [Eps, homCB_gE, eE]


theorem md_sum {α β ι : Type*} (f : α → β) (s : Finset ι) (g : ι → MonoidAlgebra R α) :
    mapDomain f (∑ i ∈ s, g i) = ∑ i ∈ s, mapDomain f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mapDomain_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mapDomain_add, ih]

theorem md_mul {P Q : Type*} [Monoid P] [Monoid Q] (f g h : P → Q)
    (hfg : ∀ x y, f x * g y = h (x * y)) (w w' : MonoidAlgebra R P) :
    mapDomain f w * mapDomain g w' = mapDomain h (w * w') := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp [mapDomain_zero]
  | add x y hx hy => rw [mapDomain_add, add_mul, hx, hy, add_mul, mapDomain_add]
  | single a r =>
    induction w' using MonoidAlgebra.induction_linear with
    | zero => simp [mapDomain_zero]
    | add x y hx hy => rw [mapDomain_add, mul_add, hx, hy, mul_add, mapDomain_add]
    | single b s => simp [mapDomain_single, single_mul_single, hfg]

theorem Del_one : Del R n (single 1 1) = 1 := by
  rw [← one_def, map_one]

theorem Del_mul1 (a b : CB n) : Del R n (single (a * b) 1) =
    Del R n (single a 1) * Del R n (single b 1) := by
  rw [← map_mul, single_mul_single, mul_one]

noncomputable def psi1 (R : Type) [CommRing R] (n : ℕ) :
    CB n × CB n →* MonoidAlgebra R (CB n × (CB n × CB n)) where
  toFun p := mapDomain (fun c : CB n × CB n => (c.1, (c.2, p.2))) (Del R n (single p.1 1))
  map_one' := by
    show mapDomain _ (Del R n (single 1 1)) = 1
    rw [Del_one, one_def, mapDomain_single]; rfl
  map_mul' p q := by
    show mapDomain _ (Del R n (single (p.1 * q.1) 1)) = _
    rw [Del_mul1, md_mul]
    intro x y; rfl

noncomputable def psi2 (R : Type) [CommRing R] (n : ℕ) :
    CB n × CB n →* MonoidAlgebra R (CB n × (CB n × CB n)) where
  toFun p := mapDomain (fun c : CB n × CB n => (p.1, c)) (Del R n (single p.2 1))
  map_one' := by
    show mapDomain _ (Del R n (single 1 1)) = 1
    rw [Del_one, one_def, mapDomain_single]; rfl
  map_mul' p q := by
    show mapDomain _ (Del R n (single (p.2 * q.2) 1)) = _
    rw [Del_mul1, md_mul]
    intro x y; rfl

noncomputable def L1 (R : Type) [CommRing R] (n : ℕ) :=
  lift R (MonoidAlgebra R (CB n × (CB n × CB n))) (CB n × CB n) (psi1 R n)
noncomputable def L2 (R : Type) [CommRing R] (n : ℕ) :=
  lift R (MonoidAlgebra R (CB n × (CB n × CB n))) (CB n × CB n) (psi2 R n)

theorem coassocAlg : (L1 R n).comp (Del R n) = (L2 R n).comp (Del R n) := by
  apply algHom_ext_gen
  · intro r
    simp only [AlgHom.comp_apply, Del_gV, dV, map_add, map_sum, L1, L2, lift_single, one_smul]
    simp only [psi1, psi2, MonoidHom.coe_mk, OneHom.coe_mk, Del_gV, Del_gE, dV, dE,
      ← one_def, map_one, mapDomain_add, md_sum, mapDomain_single, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y => single _ _)]
    simp only [one_def, mapDomain_single]
    rw [Prod.one_eq_mk, add_assoc]
  · intro e
    simp only [AlgHom.comp_apply, Del_gE, dE, map_sum, L1, L2, lift_single, one_smul]
    simp only [psi1, psi2, MonoidHom.coe_mk, OneHom.coe_mk, Del_gE, dE, md_sum, mapDomain_single]
    rw [Finset.sum_comm]


theorem Eps_mul1 (a b : CB n) : Eps R n (single (a * b) 1) =
    Eps R n (single a 1) * Eps R n (single b 1) := by
  rw [← map_mul, single_mul_single, mul_one]

noncomputable def chiL (R : Type) [CommRing R] (n : ℕ) : CB n × CB n →* MonoidAlgebra R (CB n) where
  toFun p := single p.2 (Eps R n (single p.1 1))
  map_one' := by
    show single 1 (Eps R n (single 1 1)) = 1
    rw [← one_def, map_one]; rfl
  map_mul' p q := by
    show single (p.2 * q.2) (Eps R n (single (p.1 * q.1) 1)) = _
    rw [Eps_mul1, single_mul_single]

noncomputable def chiR (R : Type) [CommRing R] (n : ℕ) : CB n × CB n →* MonoidAlgebra R (CB n) where
  toFun p := single p.1 (Eps R n (single p.2 1))
  map_one' := by
    show single 1 (Eps R n (single 1 1)) = 1
    rw [← one_def, map_one]; rfl
  map_mul' p q := by
    show single (p.1 * q.1) (Eps R n (single (p.2 * q.2) 1)) = _
    rw [Eps_mul1, single_mul_single]

noncomputable def CL (R : Type) [CommRing R] (n : ℕ) :=
  lift R (MonoidAlgebra R (CB n)) (CB n × CB n) (chiL R n)
noncomputable def CR (R : Type) [CommRing R] (n : ℕ) :=
  lift R (MonoidAlgebra R (CB n)) (CB n × CB n) (chiR R n)

theorem sum_single_ite {M ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → M) (r : ι) :
    ∑ x, single (f x) (if r = x then (1 : R) else 0) = single (f r) 1 := by
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem sum_single_ite' {M ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → M) (r : ι) :
    ∑ x, single (f x) (if x = r then (1 : R) else 0) = single (f r) 1 := by
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem counitLAlg : (CL R n).comp (Del R n) = AlgHom.id R _ := by
  apply algHom_ext_gen
  · intro r
    simp [CL, chiL, Del_gV, dV, Eps_gV, Eps_gE]
    exact sum_single_ite (fun x => gV x) r
  · intro e
    simp [CL, chiL, Del_gE, dE, Eps_gE]
    exact sum_single_ite (fun x => gE (x, e.2)) e.1

theorem counitRAlg : (CR R n).comp (Del R n) = AlgHom.id R _ := by
  apply algHom_ext_gen
  · intro r
    simp [CR, chiR, Del_gV, dV, Eps_gV, Eps_gE]
    rw [← one_def, map_one]
  · intro e
    simp [CR, chiR, Del_gE, dE, Eps_gE]
    exact sum_single_ite' (fun x => gE (e.1, x)) e.2

end Bi

section Asm
variable {R : Type} [CommRing R]
open MonoidAlgebra

@[simp] theorem dataOf_one : (dataOf R).one = 1 := rfl
@[simp] theorem dataOf_zero : (dataOf R).zero = 0 := rfl
@[simp] theorem dataOf_mul (a b : R) : (dataOf R).mul a b = a * b := rfl
@[simp] theorem dataOf_add (a b : R) : (dataOf R).add a b = a + b := rfl

noncomputable def TT {α β : Type} (u : MonoidAlgebra R α) (w : MonoidAlgebra R β) :
    MonoidAlgebra R (α × β) :=
  LL (fun a => LL (fun b => single (a, b) 1) w) u

theorem E_tensor {α β : Type} [DecidableEq α] [DecidableEq β] (x : FreeMod R α (dataOf R))
    (y : FreeMod R β (dataOf R)) : E (FreeMod.tensor x y) = TT (E x) (E y) := by
  unfold FreeMod.tensor TT
  rw [E_lift]
  congr 1
  funext a
  rw [E_lift]
  simp only [E_single, dataOf_one]

theorem LL_single_pair {α β : Type} (a : α) (w : MonoidAlgebra R β) :
    LL (fun b => single (a, b) (1 : R)) w = mapDomain (fun b => (a, b)) w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp [LL_zero, mapDomain_zero]
  | add x y hx hy => rw [LL_add, hx, hy, mapDomain_add]
  | single b s => rw [LL_single, mapDomain_single, smul_single', mul_one]

theorem TT_left {α β : Type} (a : α) (r : R) (w : MonoidAlgebra R β) :
    TT (single a r) w = r • mapDomain (fun b => (a, b)) w := by
  rw [TT, LL_single, LL_single_pair]

theorem TT_right {α β : Type} (u : MonoidAlgebra R α) (b : β) :
    TT u (single b (1 : R)) = mapDomain (fun a => (a, b)) u := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp [TT, LL_zero, mapDomain_zero]
  | add x y hx hy =>
    simp only [TT] at hx hy ⊢
    rw [LL_add, hx, hy, mapDomain_add]
  | single a r => rw [TT_left, mapDomain_single, mapDomain_single, smul_single', mul_one]

theorem TT_single {α β : Type} (a : α) (b : β) :
    TT (single a (1 : R)) (single b (1 : R)) = single (a, b) 1 := by
  rw [TT_right, mapDomain_single]

theorem LL_mul_left {M : Type} [Monoid M] (p : M) (w : MonoidAlgebra R M) :
    LL (fun q => single (p * q) (1 : R)) w = single p 1 * w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp [LL_zero]
  | add x y hx hy => rw [LL_add, hx, hy, mul_add]
  | single q s => rw [LL_single, smul_single', single_mul_single, mul_one, one_mul]

theorem LL_mul_right {M : Type} [Monoid M] (w u : MonoidAlgebra R M) :
    LL (fun p => single p (1 : R) * w) u = u * w := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp [LL_zero]
  | add x y hx hy => rw [LL_add, hx, hy, add_mul]
  | single p r => rw [LL_single, ← smul_mul_assoc, smul_single', mul_one]

theorem E_finSum {α : Type} [DecidableEq α] {n : ℕ} (f : Fin n → FreeMod R α (dataOf R)) :
    E (FreeMod.finSum f) = ∑ k, E (f k) := by
  unfold FreeMod.finSum
  rw [Fin.sum_univ_def]
  induction (List.finRange n) with
  | nil => exact E_zero
  | cons k l ih => rw [List.foldr_cons, E_add, ih, List.map_cons, List.sum_cons]

variable {n : ℕ}

noncomputable def mulB (x y : FreeMod R (CrossBasis n) (dataOf R)) :
    FreeMod R (CrossBasis n) (dataOf R) := Eq'.symm (E x * E y)

noncomputable def comulB (x : FreeMod R (CrossBasis n) (dataOf R)) :
    FreeMod R (CrossBasis n × CrossBasis n) (dataOf R) := Eq'.symm (Del R n (E x))

noncomputable def counitB (x : FreeMod R (CrossBasis n) (dataOf R)) : R := Eps R n (E x)

theorem E_mulB (x y : FreeMod R (CrossBasis n) (dataOf R)) : E (mulB x y) = E x * E y :=
  E_Eq'_symm _

theorem E_comulB (x : FreeMod R (CrossBasis n) (dataOf R)) : E (comulB x) = Del R n (E x) :=
  E_Eq'_symm _

theorem E_unit : E (unitElem (dataOf R) n) = 1 := by
  simp [unitElem, basisElem, E_single, one_def]
  rfl

theorem E_basis (u : WordV n) (h : WordE n) :
    E (basisElem (dataOf R) u h) = single (toCB (u, h)) 1 := by
  simp [basisElem, E_single]
  rfl

theorem LL_rs (b : CB n) (w : MonoidAlgebra R (CB n × CB n)) :
    LL (fun q : (CB n × CB n) × CB n => single (q.1.1, (q.1.2, q.2)) (1 : R))
      (mapDomain (fun c => (c, b)) w) = mapDomain (fun c => (c.1, (c.2, b))) w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp [LL_zero, mapDomain_zero]
  | add x y hx hy => rw [mapDomain_add, LL_add, hx, hy, mapDomain_add]
  | single c s => rw [mapDomain_single, LL_single, mapDomain_single, smul_single', mul_one]

set_option synthInstance.maxSize 4000 in
theorem coassocB (x : FreeMod R (CrossBasis n) (dataOf R)) :
    FreeMod.reassoc (FreeMod.mapLeft comulB (comulB x)) =
      FreeMod.mapRight comulB (comulB x) := by
  apply E_inj
  unfold FreeMod.reassoc FreeMod.mapLeft FreeMod.mapRight
  rw [E_lift, E_lift, E_lift]
  simp only [E_tensor, E_comulB, E_single, dataOf_one, TT_right, TT_left, one_smul]
  have h1 : ∀ y : MonoidAlgebra R (CB n × CB n),
      LL (fun q : (CB n × CB n) × CB n => single (q.1.1, (q.1.2, q.2)) (1 : R))
        (LL (fun p : CB n × CB n => mapDomain (fun c => (c, p.2)) (Del R n (single p.1 1))) y)
      = L1 R n y := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [LL_zero]
    | add a b ha hb => rw [LL_add, LL_add, ha, hb, map_add]
    | single p r =>
      rw [LL_single, LL_smul, LL_rs, L1, lift_single]
      rfl
  have h2 : ∀ y : MonoidAlgebra R (CB n × CB n),
      LL (fun p : CB n × CB n => mapDomain (fun c => (p.1, c)) (Del R n (single p.2 1))) y
      = L2 R n y := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [LL_zero]
    | add a b ha hb => rw [LL_add, ha, hb, map_add]
    | single p r =>
      rw [LL_single, L2, lift_single]
      rfl
  have := congrArg (fun F => F (E x)) (coassocAlg (R := R) (n := n))
  simp only [AlgHom.comp_apply] at this
  rw [← h1, ← h2] at this
  exact this


theorem counitLB (x : FreeMod R (CrossBasis n) (dataOf R)) :
    FreeMod.counitLeft counitB (comulB x) = x := by
  apply E_inj
  unfold FreeMod.counitLeft
  rw [E_lift, E_comulB]
  simp only [E_single, counitB, dataOf_one]
  have h1 : ∀ y : MonoidAlgebra R (CB n × CB n),
      LL (fun p : CB n × CB n => single p.2 (Eps R n (single p.1 1))) y = CL R n y := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [LL_zero]
    | add a b ha hb => rw [LL_add, ha, hb, map_add]
    | single p r =>
      rw [LL_single, CL, lift_single]
      rfl
  rw [h1]
  have := congrArg (fun F => F (E x)) (counitLAlg (R := R) (n := n))
  simpa using this

theorem counitRB (x : FreeMod R (CrossBasis n) (dataOf R)) :
    FreeMod.counitRight counitB (comulB x) = x := by
  apply E_inj
  unfold FreeMod.counitRight
  rw [E_lift, E_comulB]
  simp only [E_single, counitB, dataOf_one]
  have h1 : ∀ y : MonoidAlgebra R (CB n × CB n),
      LL (fun p : CB n × CB n => single p.1 (Eps R n (single p.2 1))) y = CR R n y := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp [LL_zero]
    | add a b ha hb => rw [LL_add, ha, hb, map_add]
    | single p r =>
      rw [LL_single, CR, lift_single]
      rfl
  rw [h1]
  have := congrArg (fun F => F (E x)) (counitRAlg (R := R) (n := n))
  simpa using this

theorem E_tensorMul (u v : FreeMod R (CrossBasis n × CrossBasis n) (dataOf R)) :
    E (FreeMod.tensorMul mulB u v) = E u * E v := by
  unfold FreeMod.tensorMul
  rw [E_lift]
  simp only [E_lift, E_tensor, E_mulB, E_single, dataOf_one, single_mul_single, mul_one,
    TT_single]
  have h1 : ∀ p : CB n × CB n, LL (fun q : CB n × CB n => single (p.1 * q.1, p.2 * q.2) (1 : R))
      (E v) = single p 1 * E v := fun p => LL_mul_left p (E v)
  simp only [h1]
  exact LL_mul_right (E v) (E u)

noncomputable def BB (R : Type) [CommRing R] (n : ℕ) :
    BialgebraData R (CrossBasis n) (dataOf R) where
  mul := mulB
  one := unitElem (dataOf R) n
  comul := comulB
  counit := counitB
  mul_bilinear := ⟨fun y => ⟨fun a b => E_inj (by simp [E_mulB, E_add, add_mul]),
      fun r a => E_inj (by simp [E_mulB, E_smul, smul_mul_assoc])⟩,
    fun x => ⟨fun a b => E_inj (by simp [E_mulB, E_add, mul_add]),
      fun r a => E_inj (by simp [E_mulB, E_smul, mul_smul_comm])⟩⟩
  mul_assoc x y z := E_inj (by simp [E_mulB, mul_assoc])
  one_mul x := E_inj (by simp [E_mulB, E_unit])
  mul_one x := E_inj (by simp [E_mulB, E_unit])
  comul_linear := ⟨fun a b => E_inj (by simp [E_comulB, E_add]),
    fun r a => E_inj (by simp [E_comulB, E_smul])⟩
  counit_add x y := by simp [counitB, E_add]
  counit_smul r x := by simp [counitB, E_smul]
  coassoc := coassocB
  counit_left := counitLB
  counit_right := counitRB
  comul_one := E_inj (by
    rw [E_comulB, E_unit, map_one, E_tensor, E_unit]
    show (single 1 1 : MonoidAlgebra R (CB n × CB n)) =
      TT (single (1 : CB n) (1 : R)) (single (1 : CB n) (1 : R))
    rw [TT_single]
    rfl)
  comul_mul x y := E_inj (by rw [E_comulB, E_mulB, map_mul, E_tensorMul, E_comulB, E_comulB])
  counit_one := by simp [counitB, E_unit]
  counit_mul x y := by simp [counitB, E_mulB]


theorem E_genE (i j : Fin n) : E (genE (dataOf R) i j) = single (gE (i, j)) 1 := by
  simp [genE, basisElem, E_single]; rfl

theorem E_genV (r : Fin n) : E (genV (dataOf R) r) = single (gV r) 1 := by
  simp [genV, basisElem, E_single]; rfl

theorem E_basis' (u : WordV n) (h : WordE n) :
    E (basisElem (dataOf R) u h) = single (u, h) 1 := by
  simp [basisElem, E_single]

theorem items (R : Type) [CommRing R] (n : ℕ) :
    ∃ B : BialgebraData R (CrossBasis n) (dataOf R),
        B.one = unitElem (dataOf R) n ∧
        (∀ u₁ u₂ : WordV n,
          B.mul (basisElem (dataOf R) u₁ []) (basisElem (dataOf R) u₂ []) =
            basisElem (dataOf R) (u₁ ++ u₂) []) ∧
        (∀ h₁ h₂ : WordE n,
          B.mul (basisElem (dataOf R) [] h₁) (basisElem (dataOf R) [] h₂) =
            basisElem (dataOf R) [] (h₁ ++ h₂)) ∧
        (∀ (u : WordV n) (h : WordE n),
          B.mul (basisElem (dataOf R) u []) (basisElem (dataOf R) [] h) =
            basisElem (dataOf R) u h) ∧
        (∀ i j : Fin n,
          B.comul (genE (dataOf R) i j) =
            FreeMod.finSum (fun k : Fin n =>
              FreeMod.tensor (genE (dataOf R) i k) (genE (dataOf R) k j)) ∧
          B.counit (genE (dataOf R) i j) = if i = j then (dataOf R).one else (dataOf R).zero) ∧
        (∀ i j r : Fin n,
          B.mul (genE (dataOf R) i j) (genV (dataOf R) r) =
            FreeMod.finSum (fun k : Fin n =>
              if k = r then basisElem (dataOf R) [i] [(k, j)] else FreeMod.zero)) ∧
        (∀ r : Fin n,
          B.comul (genV (dataOf R) r) =
            FreeMod.add
              (FreeMod.tensor (genV (dataOf R) r) (unitElem (dataOf R) n))
              (FreeMod.finSum (fun s : Fin n =>
                FreeMod.tensor (genE (dataOf R) r s) (genV (dataOf R) s))) ∧
          B.counit (genV (dataOf R) r) = (dataOf R).zero) ∧
        ((dataOf R).one ≠ (dataOf R).zero → (h2 : 2 ≤ n) →
          B.mul (genE (dataOf R) ⟨0, Nat.lt_of_lt_of_le (by decide) h2⟩ ⟨1, h2⟩)
                (genV (dataOf R) ⟨1, h2⟩) ≠
          B.mul (genV (dataOf R) ⟨1, h2⟩)
                (genE (dataOf R) ⟨0, Nat.lt_of_lt_of_le (by decide) h2⟩ ⟨1, h2⟩)) := by
  refine ⟨BB R n, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u₁ u₂
    apply E_inj
    show E (mulB _ _) = _
    rw [E_mulB, E_basis', E_basis', E_basis', single_mul_single, mul_one]
    congr 1
    all_goals (show cbMul _ _ = _; simp [cbMul, actw])
  · intro h₁ h₂
    apply E_inj
    show E (mulB _ _) = _
    rw [E_mulB, E_basis', E_basis', E_basis', single_mul_single, mul_one]
    congr 1
    all_goals (show cbMul _ _ = _; simp [cbMul, actw_nil])
  · intro u h
    apply E_inj
    show E (mulB _ _) = _
    rw [E_mulB, E_basis', E_basis', E_basis', single_mul_single, mul_one]
    congr 1
    all_goals (show cbMul _ _ = _; simp [cbMul, actw])
  · intro i j
    constructor
    · apply E_inj
      show E (comulB _) = _
      rw [E_comulB, E_genE, Del_gE, E_finSum, dE]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [E_tensor, E_genE, E_genE, TT_single]
    · show Eps R n (E _) = _
      rw [E_genE, Eps_gE]
      rfl
  · intro i j r
    apply E_inj
    show E (mulB _ _) = _
    rw [E_mulB, E_genE, E_genV, single_mul_single, mul_one, E_finSum, gE_mul_gV]
    simp only [apply_ite E, E_basis', E_zero]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    rfl
  · intro r
    constructor
    · apply E_inj
      show E (comulB _) = _
      rw [E_comulB, E_genV, Del_gV, E_add, E_finSum, dV, E_tensor, E_genV, E_unit]
      congr 1
      · rw [one_def, TT_single]
      · refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [E_tensor, E_genE, E_genV, TT_single]
    · show Eps R n (E _) = _
      rw [E_genV, Eps_gV]
      rfl
  · intro h1 h2 heq
    have := congrArg E heq
    change E (mulB _ _) = E (mulB _ _) at this
    rw [E_mulB, E_mulB, E_genE, E_genV, single_mul_single, single_mul_single, mul_one,
      gE_mul_gV, gV_mul_gE] at this
    have h1' : (1 : R) ≠ 0 := h1
    rw [single_left_inj h1'] at this
    have h3 := congrArg (fun x : CB n => (ofCB x).1) this
    simp [toCB, ofCB] at h3

theorem all242143 : type_of% @OMA.S_mo_242143.main := by
  intro R cR n
  have h := @items R (ringOf cR) n
  rw [dataOf_ringOf] at h
  exact h

end Asm

end OMA.X168w5C

theorem OMA.solution : type_of% @OMA.S_mo_242143.main := OMA.X168w5C.all242143
