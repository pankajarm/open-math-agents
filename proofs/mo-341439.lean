import OMAStatements.S_mo_341439
import Mathlib
-- Credit: @pankajarm

namespace OMA.X341439

open OMA.S_mo_341439

section gen

variable {R : CRing}

theorem self_add {A : RAlg R} {x : A.carrier} (h : A.add x x = x) : x = A.zero := by
  calc x = A.add A.zero x := (A.zero_add x).symm
    _ = A.add (A.add (A.neg x) x) x := by rw [A.add_left_neg]
    _ = A.add (A.neg x) (A.add x x) := A.add_assoc _ _ _
    _ = A.add (A.neg x) x := by rw [h]
    _ = A.zero := A.add_left_neg x

theorem add_zero' (A : RAlg R) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

theorem mul_zero' (A : RAlg R) (a : A.carrier) : A.mul a A.zero = A.zero :=
  self_add (by rw [← A.left_distrib, A.zero_add])

theorem zero_mul' (A : RAlg R) (a : A.carrier) : A.mul A.zero a = A.zero := by
  rw [A.mul_comm, mul_zero']

theorem mul_one' (A : RAlg R) (a : A.carrier) : A.mul a A.one = a := by
  rw [A.mul_comm, A.one_mul]

theorem smul_zero' (A : RAlg R) (r : R.carrier) : A.smul r A.zero = A.zero :=
  self_add (by rw [← A.smul_add, A.zero_add])

theorem zero_smul' (A : RAlg R) (a : A.carrier) : A.smul R.zero a = A.zero :=
  self_add (by rw [← A.add_smul, R.zero_add])

theorem smul_one_mul (A : RAlg R) (r : R.carrier) (b : A.carrier) :
    A.mul (A.smul r A.one) b = A.smul r b := by
  rw [A.smul_mul_left, A.one_mul]

theorem R_eq_of_sub (r s : R.carrier) (h : R.add r (R.neg s) = R.zero) : r = s := by
  calc r = R.add r R.zero := by rw [R.add_comm, R.zero_add]
    _ = R.add r (R.add (R.neg s) s) := by rw [R.add_left_neg]
    _ = R.add (R.add r (R.neg s)) s := (R.add_assoc _ _ _).symm
    _ = s := by rw [h, R.zero_add]

theorem smul_one_inj (A : RAlg R) (hA : ∀ r : R.carrier, A.smul r A.one = A.zero → r = R.zero)
    (r s : R.carrier) (h : A.smul r A.one = A.smul s A.one) : r = s := by
  apply R_eq_of_sub
  apply hA
  rw [A.add_smul, h, ← A.add_smul, R.add_comm, R.add_left_neg, zero_smul']

theorem hom_zero {A B : RAlg R} (π : RAlgHom A B) : π.fn A.zero = B.zero :=
  self_add (by rw [← π.map_add, A.zero_add])

theorem g_cancel (M : AbGrp) (χ : M.carrier) : M.add χ (M.neg χ) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

theorem g_add_sub (M : AbGrp) (χ ψ : M.carrier) : M.add (M.add χ ψ) (M.neg χ) = ψ := by
  rw [M.add_comm, ← M.add_assoc, M.add_left_neg, M.zero_add]

theorem g_of_sub (M : AbGrp) (φ χ ψ : M.carrier) (h : M.add φ (M.neg χ) = ψ) :
    φ = M.add χ ψ := by
  rw [← h, M.add_comm φ, ← M.add_assoc, g_cancel, M.zero_add]

theorem sum_zero {X : Type} (A : RAlg R) (L : List X) (g : X → A.carrier)
    (h : ∀ x ∈ L, g x = A.zero) : algListSum A (L.map g) = A.zero := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, algListSum, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), A.zero_add]

theorem sum_single {X : Type} (A : RAlg R) (L : List X) (hL : NoDup L) (g : X → A.carrier)
    (χ : X) (hχ : χ ∈ L) (h : ∀ ψ ∈ L, ψ ≠ χ → g ψ = A.zero) :
    algListSum A (L.map g) = g χ := by
  induction hL with
  | nil => exact absurd hχ List.not_mem_nil
  | @cons x xs hx hxs ih =>
    rw [List.map_cons, algListSum]
    by_cases hxe : x = χ
    · subst hxe
      rw [sum_zero A xs g (fun y hy => h y (List.mem_cons_of_mem _ hy)
        (fun e => hx (e ▸ hy))), add_zero']
    · have hχ' : χ ∈ xs := by
        rcases List.mem_cons.mp hχ with e | e
        · exact absurd e.symm hxe
        · exact e
      rw [h x List.mem_cons_self hxe, A.zero_add,
        ih hχ' (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem mul_sum {X : Type} (A : RAlg R) (a : A.carrier) (L : List X) (g : X → A.carrier) :
    A.mul a (algListSum A (L.map g)) = algListSum A (L.map (fun x => A.mul a (g x))) := by
  induction L with
  | nil => exact mul_zero' A a
  | cons x xs ih => rw [List.map_cons, List.map_cons, algListSum, algListSum, A.left_distrib, ih]

theorem hom_sum {X : Type} {A B : RAlg R} (π : RAlgHom A B) (L : List X) (g : X → A.carrier) :
    π.fn (algListSum A (L.map g)) = algListSum B (L.map (fun x => π.fn (g x))) := by
  induction L with
  | nil => exact hom_zero π
  | cons x xs ih => rw [List.map_cons, List.map_cons, algListSum, algListSum, π.map_add, ih]

variable {M : AbGrp} {A : RAlg R}

theorem coeff_zero (C : DiagCoaction M A) (χ : M.carrier) : C.coeff A.zero χ = A.zero :=
  self_add (by rw [← C.coeff_add, A.zero_add])

theorem coeff_sum {X : Type} (C : DiagCoaction M A) (L : List X) (g : X → A.carrier)
    (χ : M.carrier) :
    C.coeff (algListSum A (L.map g)) χ = algListSum A (L.map (fun x => C.coeff (g x) χ)) := by
  induction L with
  | nil => exact coeff_zero C χ
  | cons x xs ih => rw [List.map_cons, List.map_cons, algListSum, algListSum, C.coeff_add, ih]

theorem isEigen_iff (C : DiagCoaction M A) (χ : M.carrier) (a : A.carrier) :
    IsEigen C χ a ↔ (C.coeff a χ = a ∧ ∀ ψ, ψ ≠ χ → C.coeff a ψ = A.zero) := by
  unfold IsEigen
  constructor
  · intro h
    refine ⟨?_, fun ψ hψ => ?_⟩
    · have := h χ
      revert this
      cases M.decEq χ χ with
      | isTrue _ => exact id
      | isFalse hn => exact absurd rfl hn
    · have := h ψ
      revert this
      cases M.decEq ψ χ with
      | isTrue e => exact absurd e hψ
      | isFalse _ => exact id
  · rintro ⟨h1, h2⟩ ψ
    cases M.decEq ψ χ with
    | isTrue e => subst e; exact h1
    | isFalse e => exact h2 ψ e

theorem isEigen_zero (C : DiagCoaction M A) (χ : M.carrier) : IsEigen C χ A.zero :=
  (isEigen_iff C χ _).2 ⟨coeff_zero C χ, fun ψ _ => coeff_zero C ψ⟩

theorem isEigen_add (C : DiagCoaction M A) (χ : M.carrier) (a b : A.carrier)
    (ha : IsEigen C χ a) (hb : IsEigen C χ b) : IsEigen C χ (A.add a b) := by
  rw [isEigen_iff] at ha hb ⊢
  refine ⟨by rw [C.coeff_add, ha.1, hb.1], fun ψ hψ => ?_⟩
  rw [C.coeff_add, ha.2 ψ hψ, hb.2 ψ hψ, A.zero_add]

theorem isEigen_smul (C : DiagCoaction M A) (χ : M.carrier) (r : R.carrier) (a : A.carrier)
    (ha : IsEigen C χ a) : IsEigen C χ (A.smul r a) := by
  rw [isEigen_iff] at ha ⊢
  refine ⟨by rw [C.coeff_smul, ha.1], fun ψ hψ => ?_⟩
  rw [C.coeff_smul, ha.2 ψ hψ, smul_zero']

theorem eq_zero_of_not_supp (C : DiagCoaction M A) (χ : M.carrier) (a : A.carrier)
    (ha : IsEigen C χ a) (hχ : χ ∉ C.supp a) : a = A.zero := by
  rw [← ((isEigen_iff C χ a).1 ha).1]
  exact C.supp_spec a χ hχ

theorem isEigen_mul (C : DiagCoaction M A) (χ ψ : M.carrier) (a b : A.carrier)
    (ha : IsEigen C χ a) (hb : IsEigen C ψ b) : IsEigen C (M.add χ ψ) (A.mul a b) := by
  by_cases hχ : χ ∈ C.supp a
  · have ha' := (isEigen_iff C χ a).1 ha
    have hb' := (isEigen_iff C ψ b).1 hb
    have key : ∀ φ, C.coeff (A.mul a b) φ = A.mul a (C.coeff b (M.add φ (M.neg χ))) := by
      intro φ
      rw [C.coeff_mul, sum_single A _ (C.supp_nodup a) _ χ hχ]
      · rw [ha'.1]
      · intro ψ' _ hne
        rw [ha'.2 ψ' hne, zero_mul']
    rw [isEigen_iff]
    refine ⟨by rw [key, g_add_sub, hb'.1], fun φ hφ => ?_⟩
    rw [key, hb'.2, mul_zero']
    intro e
    exact hφ (g_of_sub M φ χ ψ e)
  · have := eq_zero_of_not_supp C χ a ha hχ
    subst this
    rw [zero_mul']
    exact isEigen_zero C _

theorem part_one (C : DiagCoaction M A) :
      (∀ a χ, IsEigen C χ (C.coeff a χ)) ∧
      (∀ (L : List M.carrier) (f : M.carrier → A.carrier),
         NoDup L →
         (∀ χ ∈ L, IsEigen C χ (f χ)) →
         (∀ χ ∈ L, C.coeff (algListSum A (L.map f)) χ = f χ) ∧
         (∀ χ, χ ∉ L → C.coeff (algListSum A (L.map f)) χ = A.zero)) ∧
      IsEigen C M.zero A.one ∧
      (∀ χ ψ a b, IsEigen C χ a → IsEigen C ψ b → IsEigen C (M.add χ ψ) (A.mul a b)) := by
  refine ⟨fun a χ ψ => by rw [C.coassoc]; cases M.decEq ψ χ <;> rfl, ?_,
    fun ψ => by rw [C.coeff_one]; cases M.decEq ψ M.zero <;> rfl,
    fun χ ψ a b ha hb => isEigen_mul C χ ψ a b ha hb⟩
  intro L f hL hf
  constructor
  · intro χ hχ
    rw [coeff_sum, sum_single A L hL _ χ hχ]
    · exact ((isEigen_iff C χ _).1 (hf χ hχ)).1
    · intro ψ hψ hne
      exact ((isEigen_iff C ψ _).1 (hf ψ hψ)).2 χ (fun e => hne e.symm)
  · intro χ hχ
    rw [coeff_sum, sum_zero]
    intro ψ hψ
    exact ((isEigen_iff C ψ _).1 (hf ψ hψ)).2 χ (fun e => hχ (e ▸ hψ))

theorem part_three {B : RAlg R} (C : DiagCoaction M A)
    (lam : GroupPoint M B) (α : RAlgHom A B) (χ : M.carrier) (s : A.carrier)
    (hs : IsEigen C χ s) : actEval C lam α s = B.mul (lam.val χ) (α.fn s) := by
  unfold actEval
  by_cases hχ : χ ∈ C.supp s
  · have hs' := (isEigen_iff C χ s).1 hs
    rw [sum_single B _ (C.supp_nodup s) _ χ hχ]
    · rw [hs'.1]
    · intro ψ _ hne
      rw [hs'.2 ψ hne, hom_zero, mul_zero']
  · have := eq_zero_of_not_supp C χ s hs hχ
    subst this
    rw [sum_zero, hom_zero, mul_zero']
    intro ψ _
    rw [coeff_zero, hom_zero, mul_zero']

end gen

section tors

variable {R : CRing} {M : AbGrp} {AT AS : RAlg R}

theorem transfer (CT : DiagCoaction intAbGrp AT) (CS : DiagCoaction M AS)
    (χ0 : AbHom intAbGrp M) (π : RAlgHom AT AS) (hπ : IsEquivariantHom CT CS χ0 π)
    (n : Int) (a : AT.carrier) (ha : IsEigen CT n a) : IsEigen CS (χ0.fn n) (π.fn a) := by
  by_cases hn : n ∈ CT.supp a
  · have ha' := (isEigen_iff CT n a).1 ha
    rw [isEigen_iff]
    constructor
    · rw [hπ, sum_single AS _ (CT.supp_nodup a) _ n hn]
      · split
        · rw [ha'.1]
        · contradiction
      · intro χ _ hne
        split
        · rw [ha'.2 χ hne, hom_zero]
        · rfl
    · intro ψ hψ
      rw [hπ, sum_single AS _ (CT.supp_nodup a) _ n hn]
      · split
        · next h _ => exact absurd h.symm hψ
        · rfl
      · intro χ _ hne
        split
        · rw [ha'.2 χ hne, hom_zero]
        · rfl
  · have := eq_zero_of_not_supp CT n a ha hn
    subst this
    rw [hom_zero]
    exact isEigen_zero CS _

theorem inj (CT : DiagCoaction intAbGrp AT) (CS : DiagCoaction M AS)
    (_χ0 : AbHom intAbGrp M) (π : RAlgHom AT AS)
    (hT : IsTorsor CT) (hS : IsTorsor CS) (n : Int) (a1 a2 : AT.carrier)
    (h1 : IsEigen CT n a1) (h2 : IsEigen CT n a2) (he : π.fn a1 = π.fn a2) : a1 = a2 := by
  obtain ⟨pairs, hp, hsum⟩ := hT.2.2 n
  have hp0 : ∀ p ∈ pairs, AT.mul a1 p.2 = AT.mul a2 p.2 := by
    intro p hpm
    have e1 := isEigen_mul CT n (intAbGrp.neg n) a1 p.2 h1 (hp p hpm).2
    have e2 := isEigen_mul CT n (intAbGrp.neg n) a2 p.2 h2 (hp p hpm).2
    rw [g_cancel intAbGrp n] at e1 e2
    obtain ⟨r1, hr1⟩ := hT.2.1 _ e1
    obtain ⟨r2, hr2⟩ := hT.2.1 _ e2
    have hrr : AS.smul r1 AS.one = AS.smul r2 AS.one := by
      have := congrArg π.fn hr1
      rw [π.map_mul, he, ← π.map_mul, hr2, π.map_smul, π.map_one, π.map_smul, π.map_one] at this
      exact this.symm
    rw [hr1, hr2, smul_one_inj AS hS.1 r1 r2 hrr]
  calc a1 = AT.mul a1 AT.one := (mul_one' AT a1).symm
    _ = AT.mul a1 (algListSum AT (pairs.map (fun p => AT.mul p.1 p.2))) := by rw [hsum]
    _ = algListSum AT (pairs.map (fun p => AT.mul a1 (AT.mul p.1 p.2))) := mul_sum _ _ _ _
    _ = algListSum AT (pairs.map (fun p => AT.mul a2 (AT.mul p.1 p.2))) := by
        congr 1
        apply List.map_congr_left
        intro p hpm
        rw [← AT.mul_assoc, AT.mul_comm a1 p.1, AT.mul_assoc, hp0 p hpm, ← AT.mul_assoc,
          AT.mul_comm p.1 a2, AT.mul_assoc]
    _ = AT.mul a2 (algListSum AT (pairs.map (fun p => AT.mul p.1 p.2))) := (mul_sum _ _ _ _).symm
    _ = a2 := by rw [hsum, mul_one']

theorem surj_aux (CT : DiagCoaction intAbGrp AT) (CS : DiagCoaction M AS)
    (χ0 : AbHom intAbGrp M) (π : RAlgHom AT AS) (hπ : IsEquivariantHom CT CS χ0 π)
    (hS : IsTorsor CS) (n : Int) (b : AS.carrier) (hb : IsEigen CS (χ0.fn n) b) :
    ∀ ps : List (AT.carrier × AT.carrier),
      (∀ p ∈ ps, IsEigen CT n p.1 ∧ IsEigen CT (intAbGrp.neg n) p.2) →
      ∃ a, IsEigen CT n a ∧
        π.fn a = AS.mul b (π.fn (algListSum AT (ps.map (fun p => AT.mul p.1 p.2))))
  | [], _ => ⟨AT.zero, isEigen_zero CT n, by
      show π.fn AT.zero = AS.mul b (π.fn AT.zero)
      rw [hom_zero, mul_zero']⟩
  | p :: ps, hp => by
    obtain ⟨a', ha', hpa'⟩ := surj_aux CT CS χ0 π hπ hS n b hb ps
      (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    have hp1 := (hp p List.mem_cons_self).1
    have hp2 := transfer CT CS χ0 π hπ _ _ (hp p List.mem_cons_self).2
    have e := isEigen_mul CS _ _ b _ hb hp2
    rw [← χ0.map_add n (intAbGrp.neg n), g_cancel intAbGrp n, χ0.map_zero] at e
    obtain ⟨r, hr⟩ := hS.2.1 _ e
    refine ⟨AT.add (AT.smul r p.1) a', isEigen_add CT n _ _ (isEigen_smul CT n r _ hp1) ha', ?_⟩
    rw [List.map_cons, algListSum, π.map_add, π.map_add, π.map_smul, hpa', π.map_mul,
      AS.left_distrib, ← smul_one_mul AS r, ← hr, AS.mul_assoc, AS.mul_comm (π.fn p.2)]

theorem surj (CT : DiagCoaction intAbGrp AT) (CS : DiagCoaction M AS)
    (χ0 : AbHom intAbGrp M) (π : RAlgHom AT AS) (hπ : IsEquivariantHom CT CS χ0 π)
    (hT : IsTorsor CT) (hS : IsTorsor CS) (n : Int) (b : AS.carrier)
    (hb : IsEigen CS (χ0.fn n) b) : ∃ a, IsEigen CT n a ∧ π.fn a = b := by
  obtain ⟨pairs, hp, hsum⟩ := hT.2.2 n
  obtain ⟨a, ha, hpa⟩ := surj_aux CT CS χ0 π hπ hS n b hb pairs hp
  exact ⟨a, ha, by rw [hpa, hsum, π.map_one, mul_one']⟩

end tors

def mu2Alg : RAlg f3Ring where
  carrier := Fin 3 × Fin 3
  zero := (0, 0)
  one := (1, 0)
  add := fun a b => (f3Ring.add a.1 b.1, f3Ring.add a.2 b.2)
  neg := fun a => (f3Ring.neg a.1, f3Ring.neg a.2)
  mul := fun a b => (f3Ring.add (f3Ring.mul a.1 b.1) (f3Ring.mul a.2 b.2),
    f3Ring.add (f3Ring.mul a.1 b.2) (f3Ring.mul a.2 b.1))
  smul := fun r a => (f3Ring.mul r a.1, f3Ring.mul r a.2)
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  one_smul := by decide
  mul_smul := by intro (r : Fin 3) (s : Fin 3); revert r s; decide
  smul_add := by intro (r : Fin 3); revert r; decide
  add_smul := by intro (r : Fin 3) (s : Fin 3); revert r s; decide
  smul_mul_left := by intro (r : Fin 3); revert r; decide

instance mu2Dec : DecidableEq mu2Alg.carrier := inferInstanceAs (DecidableEq (Fin 3 × Fin 3))

instance z2Dec : DecidableEq z2AbGrp.carrier := inferInstanceAs (DecidableEq (Fin 2))

instance f3Dec : DecidableEq f3Ring.carrier := inferInstanceAs (DecidableEq (Fin 3))

instance mu2Fin : Fintype mu2Alg.carrier := inferInstanceAs (Fintype (Fin 3 × Fin 3))

instance z2Fin : Fintype z2AbGrp.carrier := inferInstanceAs (Fintype (Fin 2))

instance f3Fin : Fintype f3Ring.carrier := inferInstanceAs (Fintype (Fin 3))

def mu2C : DiagCoaction z2AbGrp mu2Alg where
  coeff := fun a χ => if (χ : Fin 2).val = 0 then ((a : Fin 3 × Fin 3).1, 0) else (0, a.2)
  supp := fun _ => [(⟨0, by decide⟩ : Fin 2), ⟨1, by decide⟩]
  supp_nodup := fun _ => NoDup.cons (fun h => absurd (congrArg Fin.val (List.mem_singleton.mp h)) (by decide)) (NoDup.cons (fun h => by cases h) NoDup.nil)
  supp_spec := by
    intro a (χ : Fin 2) h
    exfalso; apply h
    have : ∀ χ : Fin 2, χ ∈ [(⟨0, by decide⟩ : Fin 2), ⟨1, by decide⟩] := by decide
    exact this χ
  counit := by decide
  coassoc := by decide
  coeff_add := by decide
  coeff_smul := by decide
  coeff_one := by decide
  coeff_mul := by decide

theorem part_four_a : ∃ (A : RAlg f3Ring) (C : DiagCoaction z2AbGrp A),
       IsTorsor C ∧
       ∃ t : A.carrier, IsEigen C ⟨1, by decide⟩ t ∧ t ≠ A.zero ∧ A.mul t t = A.one := by
  refine ⟨mu2Alg, mu2C, ⟨?_, ?_, ?_⟩, ((0, 1) : Fin 3 × Fin 3), ?_, ?_, ?_⟩
  · decide
  · unfold IsEigen; decide
  · intro χ
    rcases χ with ⟨_ | _ | k, hk⟩
    · refine ⟨[(((1, 0) : Fin 3 × Fin 3), ((1, 0) : Fin 3 × Fin 3))], ?_, ?_⟩
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        unfold IsEigen
        constructor <;> decide +revert
      · decide
    · refine ⟨[(((0, 1) : Fin 3 × Fin 3), ((0, 1) : Fin 3 × Fin 3))], ?_, ?_⟩
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        unfold IsEigen
        constructor <;> decide +revert
      · decide
    · omega
  · unfold IsEigen; decide
  · exact (by decide : ((0, 1) : Fin 3 × Fin 3) ≠ ((0, 0) : Fin 3 × Fin 3))
  · decide

theorem ga_grouplike (f : PolyF3) (hf : IsGaGroupLike f) (k : ℕ) (hk : 0 < k) :
    f.coeff k = f3Ring.zero := by
  by_contra hne
  have hne' : (f.coeff k).val ≠ 0 := fun h => hne (Fin.ext h)
  have hkb : k ≤ f.bound := by
    by_contra h
    exact hne (f.vanish k (by omega))
  have hkd : k ≤ Nat.findGreatest (fun j => (f.coeff j).val ≠ 0) f.bound :=
    Nat.le_findGreatest hkb hne'
  have hdne : (f.coeff (Nat.findGreatest (fun j => (f.coeff j).val ≠ 0) f.bound)).val ≠ 0 :=
    Nat.findGreatest_spec (P := fun j => (f.coeff j).val ≠ 0) hkb hne'
  set d := Nat.findGreatest (fun j => (f.coeff j).val ≠ 0) f.bound with hd
  have h2d : (f.coeff (d + d)).val = 0 := by
    by_cases h : d + d ≤ f.bound
    · have := Nat.findGreatest_is_greatest (show d < d + d by omega) h
      simpa using this
    · rw [f.vanish _ (by omega)]
  have := hf d d
  rw [h2d, mul_zero, Nat.zero_mod] at this
  have hlt := (f.coeff d).isLt
  generalize (f.coeff d).val = c at this hdne hlt
  have hc : c = 1 ∨ c = 2 := by omega
  rcases hc with rfl | rfl <;> norm_num at this

theorem lin_comb_one (terms : List (Fin 3 × PolyF3)) (h : ∀ p ∈ terms, IsGaGroupLike p.2) :
    polyLinCombCoeff terms 1 = f3Ring.zero := by
  induction terms with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨c, g⟩ := p
    have hg := ga_grouplike g (h _ List.mem_cons_self) 1 one_pos
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    show f3Ring.add (f3Ring.mul c (g.coeff 1)) (polyLinCombCoeff ps 1) = f3Ring.zero
    rw [hg, ih']
    exact (by decide : ∀ c : f3Ring.carrier,
      f3Ring.add (f3Ring.mul c f3Ring.zero) f3Ring.zero = f3Ring.zero) c

theorem part_four_b :
    (∀ f : PolyF3, IsGaGroupLike f → ∀ k : Nat, 0 < k → f.coeff k = f3Ring.zero) ∧
     (∀ terms : List (Fin 3 × PolyF3),
        (∀ p ∈ terms, IsGaGroupLike p.2) →
        ¬ (∀ k : Nat, polyLinCombCoeff terms k = polyX.coeff k)) := by
  refine ⟨ga_grouplike, fun terms h hall => ?_⟩
  have h1 := hall 1
  rw [lin_comb_one terms h] at h1
  have := congrArg Fin.val h1
  exact absurd this (by decide)

end OMA.X341439

theorem OMA.solution : type_of% @OMA.S_mo_341439.main := by
  refine ⟨fun C => OMA.X341439.part_one C, ?_,
    fun C lam α χ s hs => OMA.X341439.part_three C lam α χ s hs,
    OMA.X341439.part_four_a, OMA.X341439.part_four_b⟩
  intro R M AT AS CT CS χ0 π hπ hT hS n
  exact ⟨fun a ha => OMA.X341439.transfer CT CS χ0 π hπ n a ha,
    fun a1 a2 h1 h2 he => OMA.X341439.inj CT CS χ0 π hT hS n a1 a2 h1 h2 he,
    fun b hb => OMA.X341439.surj CT CS χ0 π hπ hT hS n b hb⟩
