import OMAStatements.S_mo_208148
import Mathlib

namespace OMA.W2680
open OMA.S_mo_208148

theorem rAddZero (R : CommRingData) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]
theorem rMulOne (R : CommRingData) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]
theorem rMulZero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h1 := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h1
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
  rw [R.neg_add, ← R.add_assoc, R.neg_add, R.zero_add] at h2
  exact h2.symm
theorem rZeroMul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, rMulZero]
theorem rRightDistrib (R : CommRingData) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c, R.mul_comm c]
theorem rAddCancel (R : CommRingData) (a b c : R.Carrier) (h : R.add a b = R.add a c) : b = c := by
  have h2 := congrArg (R.add (R.neg a)) h
  rwa [← R.add_assoc, ← R.add_assoc, R.neg_add, R.zero_add, R.zero_add] at h2

theorem vecEqAux_iff : ∀ (n : Nat) (u v : Fin n → Int), vecEqBoolAux n u v = true ↔ u = v := by
  intro n
  induction n with
  | zero => intro u v; exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ => rfl⟩
  | succ n ih =>
    intro u v
    dsimp only [vecEqBoolAux]
    rw [Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · intro ⟨h0, htl⟩
      funext i
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact congrFun htl j
    · intro heq; subst heq; exact ⟨rfl, rfl⟩

theorem veq_iff {r : Nat} (u v : IntVec r) : vecEqBool u v = true ↔ u = v := vecEqAux_iff r u v

theorem veq_eq {r : Nat} (u v : IntVec r) : vecEqBool u v = decide (u = v) := by
  by_cases h : u = v
  · rw [(veq_iff u v).2 h]; simp [h]
  · have : vecEqBool u v = false := by
      cases hh : vecEqBool u v
      · rfl
      · exact absurd ((veq_iff u v).1 hh) h
    rw [this]; simp [h]

theorem evalCoeff_cons (R : CommRingData) {r : Nat} (k : IntVec r) (c : R.Carrier)
    (l : List (IntVec r × R.Carrier)) (m : IntVec r) :
    evalCoeff R ((k, c) :: l) m = if k = m then R.add c (evalCoeff R l m) else evalCoeff R l m := by
  simp only [evalCoeff, veq_eq, decide_eq_true_eq]

theorem evalCoeff_append (R : CommRingData) {r : Nat} (a b : List (IntVec r × R.Carrier)) (m : IntVec r) :
    evalCoeff R (a ++ b) m = R.add (evalCoeff R a m) (evalCoeff R b m) := by
  induction a with
  | nil => exact (R.zero_add _).symm
  | cons hd tl ih =>
    obtain ⟨k, c⟩ := hd
    rw [List.cons_append, evalCoeff_cons, evalCoeff_cons, ih]
    split_ifs
    · rw [R.add_assoc]
    · rfl

theorem evalCoeff_single (R : CommRingData) {r : Nat} (k : IntVec r) (c : R.Carrier) (m : IntVec r) :
    evalCoeff R [(k, c)] m = if k = m then c else R.zero := by
  rw [evalCoeff_cons]; simp only [evalCoeff]; split_ifs
  · exact rAddZero R c
  · rfl

theorem evalCoeff_smul (R : CommRingData) {r : Nat} (a : R.Carrier) (l : List (IntVec r × R.Carrier)) (m : IntVec r) :
    evalCoeff R (laurentSmulRaw R a l) m = R.mul a (evalCoeff R l m) := by
  induction l with
  | nil => exact (rMulZero R a).symm
  | cons hd tl ih =>
    obtain ⟨k, c⟩ := hd
    simp only [laurentSmulRaw]
    rw [evalCoeff_cons, evalCoeff_cons, ih]
    split_ifs
    · rw [R.left_distrib]
    · rfl

theorem lext (R : CommRingData) {r : Nat} (x y : Laurent R r)
    (h : ∀ m, laurentCoeff R x m = laurentCoeff R y m) : x = y := by
  induction x using Quot.ind with | _ la =>
  induction y using Quot.ind with | _ lb =>
  exact Quot.sound h

theorem coeff_mk (R : CommRingData) {r : Nat} (l : List (IntVec r × R.Carrier)) (m : IntVec r) :
    laurentCoeff R (Quot.mk _ l) m = evalCoeff R l m := rfl

theorem coeff_add (R : CommRingData) {r : Nat} (x y : Laurent R r) (m : IntVec r) :
    laurentCoeff R (laurentAdd R x y) m = R.add (laurentCoeff R x m) (laurentCoeff R y m) := by
  induction x using Quot.ind with | _ la =>
  induction y using Quot.ind with | _ lb =>
  exact evalCoeff_append R la lb m

theorem coeff_smul (R : CommRingData) {r : Nat} (a : R.Carrier) (x : Laurent R r) (m : IntVec r) :
    laurentCoeff R (laurentSmul R a x) m = R.mul a (laurentCoeff R x m) := by
  induction x using Quot.ind with | _ la =>
  exact evalCoeff_smul R a la m

theorem coeff_mono (R : CommRingData) {r : Nat} (k m : IntVec r) :
    laurentCoeff R (monomial R k) m = if k = m then R.one else R.zero :=
  evalCoeff_single R k R.one m

theorem coeff_zero (R : CommRingData) {r : Nat} (m : IntVec r) :
    laurentCoeff R (laurentZero R r) m = R.zero := rfl

theorem vecFst_cat {r : Nat} (u v : IntVec r) : vecFst (vecCat u v) = u := by
  funext i; simp only [vecFst, vecCat]; rw [dif_pos i.isLt]
theorem vecSnd_cat {r : Nat} (u v : IntVec r) : vecSnd (vecCat u v) = v := by
  funext i; simp only [vecSnd, vecCat]; rw [dif_neg (by omega)]
  congr 1; exact Fin.ext (by simp)
theorem cat_fst_snd {r : Nat} (w : IntVec (r + r)) : vecCat (vecFst w) (vecSnd w) = w := by
  funext i; simp only [vecCat, vecFst, vecSnd]
  split_ifs with h
  · rfl
  · congr 1; exact Fin.ext (by simp; omega)
theorem cat_eq_iff {r : Nat} (u v : IntVec r) (w : IntVec (r + r)) :
    vecCat u v = w ↔ u = vecFst w ∧ v = vecSnd w := by
  constructor
  · rintro rfl; exact ⟨(vecFst_cat u v).symm, (vecSnd_cat u v).symm⟩
  · rintro ⟨rfl, rfl⟩; exact cat_fst_snd w

theorem evalCoeff_tensorTerm (R : CommRingData) {r : Nat} (k : IntVec r) (c : R.Carrier)
    (l : List (IntVec r × R.Carrier)) (w : IntVec (r + r)) :
    evalCoeff R (tensorProdTerm R k c l) w = if k = vecFst w then R.mul c (evalCoeff R l (vecSnd w)) else R.zero := by
  induction l with
  | nil => simp only [tensorProdTerm, evalCoeff]; split_ifs <;> simp [rMulZero]
  | cons hd tl ih =>
    obtain ⟨k2, c2⟩ := hd
    simp only [tensorProdTerm]
    rw [evalCoeff_cons, ih, evalCoeff_cons]
    by_cases h1 : k = vecFst w
    · by_cases h2 : k2 = vecSnd w
      · have : vecCat k k2 = w := (cat_eq_iff k k2 w).2 ⟨h1, h2⟩
        rw [if_pos this, if_pos h1, if_pos h1, if_pos h2, R.left_distrib]
      · have : ¬ vecCat k k2 = w := fun h => h2 ((cat_eq_iff k k2 w).1 h).2
        rw [if_neg this, if_pos h1, if_pos h1, if_neg h2]
    · have : ¬ vecCat k k2 = w := fun h => h1 ((cat_eq_iff k k2 w).1 h).1
      rw [if_neg this, if_neg h1, if_neg h1]

theorem evalCoeff_tensor (R : CommRingData) {r : Nat} (a b : List (IntVec r × R.Carrier)) (w : IntVec (r + r)) :
    evalCoeff R (tensorProdRaw R a b) w = R.mul (evalCoeff R a (vecFst w)) (evalCoeff R b (vecSnd w)) := by
  induction a with
  | nil => simp only [tensorProdRaw, evalCoeff]; rw [rZeroMul]
  | cons hd tl ih =>
    obtain ⟨k, c⟩ := hd
    simp only [tensorProdRaw]
    rw [evalCoeff_append, ih, evalCoeff_tensorTerm, evalCoeff_cons]
    split_ifs
    · rw [rRightDistrib]
    · rw [R.zero_add]

theorem coeff_tensor (R : CommRingData) {r : Nat} (x y : Laurent R r) (w : IntVec (r + r)) :
    laurentCoeff R (tensorProd R x y) w = R.mul (laurentCoeff R x (vecFst w)) (laurentCoeff R y (vecSnd w)) := by
  induction x using Quot.ind with | _ la =>
  induction y using Quot.ind with | _ lb =>
  exact evalCoeff_tensor R la lb w

theorem evalCoeff_map_inj (R : CommRingData) {s r : Nat} (α : IntVec s → IntVec r) (hα : Function.Injective α)
    (l : List (IntVec s × R.Carrier)) (k : IntVec s) :
    evalCoeff R (mapIntVecRaw α l) (α k) = evalCoeff R l k := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k2, c⟩ := hd
    simp only [mapIntVecRaw]
    rw [evalCoeff_cons, evalCoeff_cons, ih]
    by_cases h : k2 = k
    · rw [if_pos h, if_pos (congrArg α h)]
    · rw [if_neg h, if_neg (fun h2 => h (hα h2))]

theorem evalCoeff_map_out (R : CommRingData) {s r : Nat} (α : IntVec s → IntVec r)
    (l : List (IntVec s × R.Carrier)) (w : IntVec r) (hw : ∀ k, α k ≠ w) :
    evalCoeff R (mapIntVecRaw α l) w = R.zero := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k2, c⟩ := hd
    simp only [mapIntVecRaw]
    rw [evalCoeff_cons, if_neg (hw k2), ih]

theorem coeff_map_inj (R : CommRingData) {s r : Nat} (α : IntVec s → IntVec r) (hα : Function.Injective α)
    (x : Laurent R s) (k : IntVec s) :
    laurentCoeff R (intVecFunToLaurent R α x) (α k) = laurentCoeff R x k := by
  induction x using Quot.ind with | _ l =>
  exact evalCoeff_map_inj R α hα l k

theorem coeff_map_out (R : CommRingData) {s r : Nat} (α : IntVec s → IntVec r)
    (x : Laurent R s) (w : IntVec r) (hw : ∀ k, α k ≠ w) :
    laurentCoeff R (intVecFunToLaurent R α x) w = R.zero := by
  induction x using Quot.ind with | _ l =>
  exact evalCoeff_map_out R α l w hw

theorem diag_inj (r : Nat) : Function.Injective (fun m : IntVec r => vecCat m m) := by
  intro a b h
  have := congrArg vecFst h
  simpa [vecFst_cat] using this

theorem counit_mono (R : CommRingData) {r : Nat} (m : IntVec r) : laurentCounit R (monomial R m) = R.one := by
  show R.add (R.mul R.one R.one) R.zero = R.one
  rw [R.one_mul, rAddZero]

theorem map_mono (R : CommRingData) {s r : Nat} (α : IntVec s → IntVec r) (m : IntVec s) :
    intVecFunToLaurent R α (monomial R m) = monomial R (α m) := rfl

theorem gl_mono (R : CommRingData) {r : Nat} (m : IntVec r) : isGroupLike R (monomial R m) := by
  refine ⟨?_, counit_mono R m⟩
  apply lext
  intro w
  rw [coeff_tensor, coeff_mono, coeff_mono, laurentComul, map_mono, coeff_mono]
  by_cases h1 : m = vecFst w
  · by_cases h2 : m = vecSnd w
    · rw [if_pos ((cat_eq_iff m m w).2 ⟨h1, h2⟩), if_pos h1, if_pos h2, R.one_mul]
    · rw [if_neg (fun h => h2 ((cat_eq_iff m m w).1 h).2), if_pos h1, if_neg h2, rMulZero]
  · rw [if_neg (fun h => h1 ((cat_eq_iff m m w).1 h).1), if_neg h1, rZeroMul]

theorem gl_iff (R : IntegralDomainData) (r : Nat) (x : Laurent R.toCommRingData r) :
    isGroupLike R.toCommRingData x ↔ ∃ m : IntVec r, x = monomial R.toCommRingData m := by
  constructor
  · rintro ⟨hΔ, hε⟩
    have h1 : ∀ m n : IntVec r, m ≠ n →
        R.mul (laurentCoeff R.toCommRingData x m) (laurentCoeff R.toCommRingData x n) = R.zero := by
      intro m n hmn
      have := congrArg (fun y => laurentCoeff R.toCommRingData y (vecCat m n)) hΔ
      rw [coeff_tensor, vecFst_cat, vecSnd_cat, laurentComul, coeff_map_out] at this
      · exact this.symm
      · intro k hk
        have e1 := congrArg vecFst hk
        have e2 := congrArg vecSnd hk
        simp only [vecFst_cat, vecSnd_cat] at e1 e2
        exact hmn (e1.symm.trans e2)
    have h2 : ∀ m : IntVec r,
        R.mul (laurentCoeff R.toCommRingData x m) (laurentCoeff R.toCommRingData x m) = laurentCoeff R.toCommRingData x m := by
      intro m
      have := congrArg (fun y => laurentCoeff R.toCommRingData y (vecCat m m)) hΔ
      rw [coeff_tensor, vecFst_cat, vecSnd_cat, laurentComul] at this
      have h3 := coeff_map_inj R.toCommRingData (fun m : IntVec r => vecCat m m) (diag_inj r) x m
      rw [h3] at this
      exact this.symm
    by_cases hex : ∃ m, laurentCoeff R.toCommRingData x m ≠ R.zero
    · obtain ⟨m0, hm0⟩ := hex
      refine ⟨m0, ?_⟩
      set c := laurentCoeff R.toCommRingData x m0 with hc
      have hc1 : c = R.one := by
        have e : R.mul c (R.add c (R.neg R.one)) = R.zero := by
          rw [R.left_distrib, h2 m0]
          have : R.add (R.neg R.one) R.one = R.zero := R.neg_add _
          have e2 : R.mul c (R.add (R.neg R.one) R.one) = R.zero := by rw [this, rMulZero]
          rw [R.left_distrib, rMulOne, R.add_comm] at e2
          exact e2
        rcases R.mul_eq_zero _ _ e with h | h
        · exact absurd h hm0
        · have := congrArg (fun y => R.add y R.one) h
          rwa [R.add_assoc, R.neg_add, rAddZero, R.zero_add] at this
      apply lext
      intro m
      rw [coeff_mono]
      by_cases hm : m0 = m
      · rw [if_pos hm, ← hm, ← hc, hc1]
      · rw [if_neg hm]
        rcases R.mul_eq_zero _ _ (h1 m0 m hm) with h | h
        · exact absurd h hm0
        · exact h
    · push Not at hex
      have hx : x = laurentZero R.toCommRingData r := lext _ _ _ (fun m => by rw [hex m]; rfl)
      rw [hx] at hε
      exact absurd hε.symm R.one_ne_zero
  · rintro ⟨m, rfl⟩
    exact gl_mono _ m

theorem mk_cons (R : CommRingData) {r : Nat} (k : IntVec r) (c : R.Carrier) (tl : List (IntVec r × R.Carrier)) :
    (Quot.mk _ ((k, c) :: tl) : Laurent R r) =
      laurentAdd R (laurentSmul R c (monomial R k)) (Quot.mk _ tl) := by
  apply lext; intro m
  show evalCoeff R ((k, c) :: tl) m = evalCoeff R (laurentSmulRaw R c [(k, R.one)] ++ tl) m
  rw [evalCoeff_append, evalCoeff_smul, evalCoeff_single, evalCoeff_cons]
  split_ifs
  · rw [rMulOne]
  · rw [rMulZero, R.zero_add]

theorem smul_one_add_zero (R : CommRingData) {r : Nat} (y : Laurent R r) :
    laurentAdd R (laurentSmul R R.one y) (laurentZero R r) = y := by
  apply lext; intro m
  rw [coeff_add, coeff_smul, coeff_zero, R.one_mul, rAddZero]

theorem mono_inj (R : CommRingData) (h01 : R.one ≠ R.zero) {r : Nat} (m n : IntVec r)
    (h : monomial R m = monomial R n) : m = n := by
  have := congrArg (fun y => laurentCoeff R y m) h
  simp only [coeff_mono, if_pos rfl] at this
  by_contra hne
  rw [if_neg (Ne.symm hne)] at this
  exact h01 this

theorem mul_mono (R : CommRingData) {r : Nat} (k l : IntVec r) :
    laurentMul R (monomial R k) (monomial R l) = monomial R (vecAdd k l) := by
  apply lext; intro m
  show evalCoeff R ([(vecAdd k l, R.mul R.one R.one)] ++ []) m = _
  rw [evalCoeff_append, evalCoeff_single, coeff_mono, R.one_mul]
  show R.add _ R.zero = _
  rw [rAddZero]

theorem hopf_gl (R : IntegralDomainData) {s r : Nat} (f : TorusHopfHom R.toCommRingData s r) (k : IntVec s) :
    isGroupLike R.toCommRingData (f.toFun (monomial R.toCommRingData k)) := by
  refine ⟨?_, by rw [f.map_counit, counit_mono]⟩
  rw [f.map_comul]
  show laurentAdd _ (laurentSmul _ R.one (tensorProd _ (f.toFun (monomial _ (vecFst (vecCat k k))))
    (f.toFun (monomial _ (vecSnd (vecCat k k)))))) (laurentZero _ _) = _
  rw [vecFst_cat, vecSnd_cat, smul_one_add_zero]

theorem hopf_char (R : IntegralDomainData) {s r : Nat} (f : TorusHopfHom R.toCommRingData s r) :
    ∃ α : IntVecHom s r,
        (∀ x, f.toFun x = intVecFunToLaurent R.toCommRingData α.toFun x) ∧
        (∀ β : IntVecHom s r,
          (∀ x, f.toFun x = intVecFunToLaurent R.toCommRingData β.toFun x) → β = α) := by
  have hex : ∀ k : IntVec s, ∃ m, f.toFun (monomial R.toCommRingData k) = monomial R.toCommRingData m :=
    fun k => (gl_iff R r _).1 (hopf_gl R f k)
  let a : IntVec s → IntVec r := fun k => Classical.choose (hex k)
  have ha : ∀ k, f.toFun (monomial R.toCommRingData k) = monomial R.toCommRingData (a k) :=
    fun k => Classical.choose_spec (hex k)
  have hadd : ∀ u v, a (vecAdd u v) = vecAdd (a u) (a v) := by
    intro u v
    apply mono_inj R.toCommRingData R.one_ne_zero
    rw [← ha, ← mul_mono, f.map_mul, ha, ha, mul_mono]
  let α : IntVecHom s r := ⟨a, hadd⟩
  have hf : ∀ x, f.toFun x = intVecFunToLaurent R.toCommRingData a x := by
    intro x
    induction x using Quot.ind with | _ l =>
    induction l with
    | nil => exact f.map_zero
    | cons hd tl ih =>
      obtain ⟨k, c⟩ := hd
      have e1 := mk_cons R.toCommRingData k c tl
      have e2 := f.map_add (laurentSmul R.toCommRingData c (monomial R.toCommRingData k)) (Quot.mk _ tl)
      have e3 := f.map_smul c (monomial R.toCommRingData k)
      have e4 := mk_cons R.toCommRingData (a k) c (mapIntVecRaw a tl)
      show f.toFun (Quot.mk _ ((k, c) :: tl)) = (Quot.mk _ ((a k, c) :: mapIntVecRaw a tl) : Laurent R.toCommRingData r)
      rw [e1, e2, e3, ha, e4, ih]; rfl
  refine ⟨α, hf, ?_⟩
  intro β hβ
  cases β with
  | mk b hb =>
    have : b = a := by
      funext k
      apply mono_inj R.toCommRingData R.one_ne_zero
      rw [← ha, hβ]; rfl
    subst this; rfl

theorem mapRaw_append {R : CommRingData} {s r : Nat} (a : IntVec s → IntVec r) (l1 l2 : List (IntVec s × R.Carrier)) :
    mapIntVecRaw a (l1 ++ l2) = mapIntVecRaw a l1 ++ mapIntVecRaw a l2 := by
  induction l1 with
  | nil => rfl
  | cons hd tl ih => obtain ⟨k, c⟩ := hd; simp only [List.cons_append, mapIntVecRaw, ih]

theorem mapRaw_comp {R : CommRingData} {s t r : Nat} (a : IntVec t → IntVec r) (b : IntVec s → IntVec t)
    (l : List (IntVec s × R.Carrier)) :
    mapIntVecRaw (R := R) a (mapIntVecRaw b l) = mapIntVecRaw (fun k => a (b k)) l := by
  induction l with
  | nil => rfl
  | cons hd tl ih => obtain ⟨k, c⟩ := hd; simp only [mapIntVecRaw, ih]

theorem mapRaw_id {R : CommRingData} {s : Nat} (l : List (IntVec s × R.Carrier)) :
    mapIntVecRaw (R := R) (fun k => k) l = l := by
  induction l with
  | nil => rfl
  | cons hd tl ih => obtain ⟨k, c⟩ := hd; simp only [mapIntVecRaw, ih]

theorem ivf_comp (R : CommRingData) {s t r : Nat} (a : IntVec t → IntVec r) (b : IntVec s → IntVec t) (x : Laurent R s) :
    intVecFunToLaurent R a (intVecFunToLaurent R b x) = intVecFunToLaurent R (fun k => a (b k)) x := by
  induction x using Quot.ind with | _ l =>
  exact congrArg (Quot.mk _) (mapRaw_comp a b l)

theorem ivf_id (R : CommRingData) {s : Nat} (x : Laurent R s) : intVecFunToLaurent R (fun k => k) x = x := by
  induction x using Quot.ind with | _ l =>
  exact congrArg (Quot.mk _) (mapRaw_id l)

theorem msRaw_map {R S : CommRingData} (ι : RingHom R S) {s r : Nat} (a : IntVec s → IntVec r)
    (l : List (IntVec s × R.Carrier)) :
    mapScalarRaw ι (mapIntVecRaw a l) = mapIntVecRaw a (mapScalarRaw ι l) := by
  induction l with
  | nil => rfl
  | cons hd tl ih => obtain ⟨k, c⟩ := hd; simp only [mapIntVecRaw, mapScalarRaw, ih]

theorem ms_ivf {R S : CommRingData} (ι : RingHom R S) {s r : Nat} (a : IntVec s → IntVec r) (x : Laurent R s) :
    mapScalar ι (intVecFunToLaurent R a x) = intVecFunToLaurent S a (mapScalar ι x) := by
  induction x using Quot.ind with | _ l =>
  exact congrArg (Quot.mk _) (msRaw_map ι a l)

theorem evalCoeff_ms {R S : CommRingData} (ι : RingHom R S) {r : Nat} (l : List (IntVec r × R.Carrier)) (m : IntVec r) :
    evalCoeff S (mapScalarRaw ι l) m = ι.toFun (evalCoeff R l m) := by
  induction l with
  | nil => exact ι.map_zero.symm
  | cons hd tl ih =>
    obtain ⟨k, c⟩ := hd
    simp only [mapScalarRaw]
    rw [evalCoeff_cons, evalCoeff_cons, ih]
    split_ifs
    · rw [ι.map_add]
    · rfl

theorem ms_inj {R S : CommRingData} (ι : RingHom R S) (hι : Function.Injective ι.toFun) {r : Nat}
    (x y : Laurent R r) (h : mapScalar ι x = mapScalar ι y) : x = y := by
  apply lext; intro m
  induction x using Quot.ind with | _ la =>
  induction y using Quot.ind with | _ lb =>
  have := congrArg (fun z => laurentCoeff S z m) h
  simp only [mapScalar] at this
  change evalCoeff S (mapScalarRaw ι la) m = evalCoeff S (mapScalarRaw ι lb) m at this
  rw [evalCoeff_ms, evalCoeff_ms] at this
  exact hι this

theorem ivh_zero {s r : Nat} (α : IntVecHom s r) : α.toFun (vecZero s) = vecZero r := by
  have h := α.map_add (vecZero s) (vecZero s)
  have e : vecAdd (vecZero s) (vecZero s) = vecZero s := by funext i; simp [vecAdd, vecZero]
  rw [e] at h
  funext i
  have := congrFun h i
  simp only [vecAdd] at this
  simp only [vecZero]; omega

theorem mulTerm_map {R : CommRingData} {s r : Nat} (α : IntVecHom s r) (k : IntVec s) (c : R.Carrier)
    (l : List (IntVec s × R.Carrier)) :
    mapIntVecRaw α.toFun (laurentMulTerm R k c l) = laurentMulTerm R (α.toFun k) c (mapIntVecRaw α.toFun l) := by
  induction l with
  | nil => rfl
  | cons hd tl ih => obtain ⟨k2, c2⟩ := hd; simp only [laurentMulTerm, mapIntVecRaw, ih, α.map_add]

theorem mulRaw_map {R : CommRingData} {s r : Nat} (α : IntVecHom s r) (l1 l2 : List (IntVec s × R.Carrier)) :
    mapIntVecRaw α.toFun (laurentMulRaw R l1 l2) = laurentMulRaw R (mapIntVecRaw α.toFun l1) (mapIntVecRaw α.toFun l2) := by
  induction l1 with
  | nil => rfl
  | cons hd tl ih => obtain ⟨k, c⟩ := hd; simp only [laurentMulRaw, mapIntVecRaw, mapRaw_append, ih, mulTerm_map]

theorem smulRaw_map {R : CommRingData} {s r : Nat} (a : IntVec s → IntVec r) (c : R.Carrier)
    (l : List (IntVec s × R.Carrier)) :
    mapIntVecRaw a (laurentSmulRaw R c l) = laurentSmulRaw R c (mapIntVecRaw a l) := by
  induction l with
  | nil => rfl
  | cons hd tl ih => obtain ⟨k, c2⟩ := hd; simp only [laurentSmulRaw, mapIntVecRaw, ih]

theorem counit_map {R : CommRingData} {s r : Nat} (a : IntVec s → IntVec r) (l : List (IntVec s × R.Carrier)) :
    laurentCounit R (Quot.mk _ (mapIntVecRaw a l) : Laurent R r) = laurentCounit R (Quot.mk _ l : Laurent R s) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨k, c⟩ := hd
    show R.add (R.mul c R.one) (laurentCounit R (Quot.mk _ (mapIntVecRaw a tl) : Laurent R r)) =
      R.add (R.mul c R.one) (laurentCounit R (Quot.mk _ tl : Laurent R s))
    rw [ih]

theorem tensor_mono (R : CommRingData) {r : Nat} (u : IntVec r) :
    tensorProd R (monomial R u) (monomial R u) = monomial R (vecCat u u) :=
  (gl_mono R u).1.symm

def hopfOf (R : CommRingData) {s r : Nat} (α : IntVecHom s r) : TorusHopfHom R s r where
  toFun := intVecFunToLaurent R α.toFun
  map_zero := rfl
  map_one := by
    show monomial R (α.toFun (vecZero s)) = monomial R (vecZero r)
    rw [ivh_zero]
  map_add := by
    intro x y
    induction x using Quot.ind with | _ la =>
    induction y using Quot.ind with | _ lb =>
    exact congrArg (Quot.mk _) (mapRaw_append α.toFun la lb)
  map_mul := by
    intro x y
    induction x using Quot.ind with | _ la =>
    induction y using Quot.ind with | _ lb =>
    exact congrArg (Quot.mk _) (mulRaw_map α la lb)
  map_smul := by
    intro c x
    induction x using Quot.ind with | _ l =>
    exact congrArg (Quot.mk _) (smulRaw_map α.toFun c l)
  map_counit := by
    intro x
    induction x using Quot.ind with | _ l =>
    exact counit_map α.toFun l
  map_comul := by
    intro x
    induction x using Quot.ind with | _ l =>
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      obtain ⟨k, c⟩ := hd
      show (Quot.mk _ ((vecCat (α.toFun k) (α.toFun k), c) ::
          mapIntVecRaw (fun m => vecCat m m) (mapIntVecRaw α.toFun tl)) : Laurent R (r + r)) =
        laurentAdd R (laurentSmul R c (tensorProd R (intVecFunToLaurent R α.toFun (monomial R (vecFst (vecCat k k))))
          (intVecFunToLaurent R α.toFun (monomial R (vecSnd (vecCat k k))))))
          (mapTensorRaw R (intVecFunToLaurent R α.toFun) (intVecFunToLaurent R α.toFun)
            (mapIntVecRaw (fun m => vecCat m m) tl))
      have ih' : (Quot.mk _ (mapIntVecRaw (fun m => vecCat m m) (mapIntVecRaw α.toFun tl)) : Laurent R (r + r)) =
          mapTensorRaw R (intVecFunToLaurent R α.toFun) (intVecFunToLaurent R α.toFun)
            (mapIntVecRaw (fun m => vecCat m m) tl) := ih
      rw [vecFst_cat, vecSnd_cat, map_mono, tensor_mono, ← ih', mk_cons]

theorem hom_ext {R : CommRingData} {s r : Nat} (f g : TorusHopfHom R s r) (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  have : f.toFun = g.toFun := funext h
  cases f; cases g; simp only at this; subst this; rfl

theorem iso_ext {R : CommRingData} {s r : Nat} (f g : TorusHopfIso R s r) (h1 : f.toHom = g.toHom)
    (h2 : f.invHom = g.invHom) : f = g := by
  cases f; cases g; simp only at h1 h2; subst h1; subst h2; rfl

theorem val_inj {F : FieldData} (D : DiscreteValRingData F) : Function.Injective (valRingEmbed D).toFun :=
  Subtype.val_injective

def ivhComp {s t r : Nat} (a : IntVecHom t r) (b : IntVecHom s t) : IntVecHom s r :=
  ⟨fun k => a.toFun (b.toFun k), fun u v => by rw [b.map_add, a.map_add]⟩

theorem iso_char (F : FieldData) {s r : Nat} (φ : TorusHopfIso F.toCommRingData s r) :
    ∃ (α : IntVecHom s r) (β : IntVecHom r s),
      (∀ x, φ.toHom.toFun x = intVecFunToLaurent F.toCommRingData α.toFun x) ∧
      (∀ y, φ.invHom.toFun y = intVecFunToLaurent F.toCommRingData β.toFun y) ∧
      (∀ k, β.toFun (α.toFun k) = k) ∧ (∀ k, α.toFun (β.toFun k) = k) := by
  obtain ⟨α, hα, _⟩ := hopf_char F.toIntegralDomainData φ.toHom
  obtain ⟨β, hβ, _⟩ := hopf_char F.toIntegralDomainData φ.invHom
  refine ⟨α, β, hα, hβ, ?_, ?_⟩
  · intro k
    apply mono_inj F.toCommRingData F.one_ne_zero
    have := φ.left_inv (monomial _ k)
    rw [hα, map_mono, hβ, map_mono] at this
    exact this
  · intro k
    apply mono_inj F.toCommRingData F.one_ne_zero
    have := φ.right_inv (monomial _ k)
    rw [hβ, map_mono, hα, map_mono] at this
    exact this

theorem part4 (F : FieldData) (D : DiscreteValRingData F) (s r : Nat)
    (fF : TorusHopfHom F.toCommRingData s r) :
    ∃ fO : TorusHopfHom (ringOfIntegers D).toCommRingData s r,
      isBaseChange (valRingEmbed D) fO fF ∧
      (∀ fO' : TorusHopfHom (ringOfIntegers D).toCommRingData s r,
        isBaseChange (valRingEmbed D) fO' fF → fO' = fO) := by
  obtain ⟨α, hα, _⟩ := hopf_char F.toIntegralDomainData fF
  have hbc : isBaseChange (valRingEmbed D) (hopfOf _ α) fF := by
    intro x
    rw [hα]
    exact (ms_ivf (valRingEmbed D) α.toFun x).symm
  refine ⟨hopfOf _ α, hbc, ?_⟩
  intro fO' h'
  apply hom_ext
  intro x
  apply ms_inj (valRingEmbed D) (val_inj D)
  rw [← h' x, hbc x]

theorem part5a (F : FieldData) (D : DiscreteValRingData F) (r' r : Nat)
    (φ : TorusHopfIso F.toCommRingData r' r) (x : Laurent F.toCommRingData r) :
    (∃ y : Laurent (ringOfIntegers D).toCommRingData r',
        φ.toHom.toFun (mapScalar (valRingEmbed D) y) = x) ↔
      (∃ z : Laurent (ringOfIntegers D).toCommRingData r, mapScalar (valRingEmbed D) z = x) := by
  obtain ⟨α, β, hα, hβ, hba, hab⟩ := iso_char F φ
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨intVecFunToLaurent _ α.toFun y, ?_⟩
    rw [hα, ms_ivf]
  · rintro ⟨z, rfl⟩
    refine ⟨intVecFunToLaurent _ β.toFun z, ?_⟩
    rw [hα, ms_ivf, ivf_comp]
    have : (fun k => α.toFun (β.toFun k)) = fun k => k := funext hab
    rw [this, ivf_id]

theorem part5b (F : FieldData) (D : DiscreteValRingData F) (r₁ r₂ r : Nat)
    (φ₁ : TorusHopfIso F.toCommRingData r₁ r) (φ₂ : TorusHopfIso F.toCommRingData r₂ r) :
    ∃ ψ : TorusHopfIso (ringOfIntegers D).toCommRingData r₁ r₂,
      (∀ y : Laurent (ringOfIntegers D).toCommRingData r₁,
        φ₂.toHom.toFun (mapScalar (valRingEmbed D) (ψ.toHom.toFun y)) =
          φ₁.toHom.toFun (mapScalar (valRingEmbed D) y)) ∧
      (∀ ψ' : TorusHopfIso (ringOfIntegers D).toCommRingData r₁ r₂,
        (∀ y : Laurent (ringOfIntegers D).toCommRingData r₁,
          φ₂.toHom.toFun (mapScalar (valRingEmbed D) (ψ'.toHom.toFun y)) =
            φ₁.toHom.toFun (mapScalar (valRingEmbed D) y)) →
        ψ' = ψ) := by
  obtain ⟨α₁, β₁, hα₁, hβ₁, hba₁, hab₁⟩ := iso_char F φ₁
  obtain ⟨α₂, β₂, hα₂, hβ₂, hba₂, hab₂⟩ := iso_char F φ₂
  let O := (ringOfIntegers D).toCommRingData
  let ψ : TorusHopfIso O r₁ r₂ :=
    { toHom := hopfOf O (ivhComp β₂ α₁)
      invHom := hopfOf O (ivhComp β₁ α₂)
      left_inv := by
        intro x
        show intVecFunToLaurent O _ (intVecFunToLaurent O _ x) = x
        rw [ivf_comp]
        have : (fun k => (ivhComp β₁ α₂).toFun ((ivhComp β₂ α₁).toFun k)) = fun k => k := by
          funext k; simp only [ivhComp]; rw [hab₂, hba₁]
        rw [this, ivf_id]
      right_inv := by
        intro x
        show intVecFunToLaurent O _ (intVecFunToLaurent O _ x) = x
        rw [ivf_comp]
        have : (fun k => (ivhComp β₂ α₁).toFun ((ivhComp β₁ α₂).toFun k)) = fun k => k := by
          funext k; simp only [ivhComp]; rw [hab₁, hba₂]
        rw [this, ivf_id] }
  have hcompat : ∀ y : Laurent O r₁,
      φ₂.toHom.toFun (mapScalar (valRingEmbed D) (ψ.toHom.toFun y)) =
        φ₁.toHom.toFun (mapScalar (valRingEmbed D) y) := by
    intro y
    show φ₂.toHom.toFun (mapScalar (valRingEmbed D) (intVecFunToLaurent O _ y)) = _
    rw [hα₂, hα₁, ms_ivf, ivf_comp]
    have : (fun k => α₂.toFun ((ivhComp β₂ α₁).toFun k)) = α₁.toFun := by
      funext k; simp only [ivhComp]; rw [hab₂]
    rw [this]
  refine ⟨ψ, hcompat, ?_⟩
  intro ψ' h'
  have hto : ∀ y, ψ'.toHom.toFun y = ψ.toHom.toFun y := by
    intro y
    apply ms_inj (valRingEmbed D) (val_inj D)
    have e := (h' y).trans (hcompat y).symm
    have e2 := congrArg φ₂.invHom.toFun e
    rwa [φ₂.left_inv, φ₂.left_inv] at e2
  have h1 : ψ'.toHom = ψ.toHom := hom_ext _ _ hto
  apply iso_ext _ _ h1
  apply hom_ext
  intro y
  calc ψ'.invHom.toFun y = ψ'.invHom.toFun (ψ.toHom.toFun (ψ.invHom.toFun y)) := by rw [ψ.right_inv]
    _ = ψ'.invHom.toFun (ψ'.toHom.toFun (ψ.invHom.toFun y)) := by rw [hto]
    _ = ψ.invHom.toFun y := by rw [ψ'.left_inv]

def powU {F : FieldData} (D : DiscreteValRingData F) : Nat → F.Carrier
  | 0 => F.one
  | n + 1 => F.mul D.uniformizer (powU D n)

theorem val_powU {F : FieldData} (D : DiscreteValRingData F) (n : Nat) : D.val (powU D n) = some (n : Int) := by
  induction n with
  | zero => exact D.val_one
  | succ n ih =>
    show D.val (F.mul D.uniformizer (powU D n)) = _
    rw [D.val_mul, D.val_uniformizer, ih]
    simp only [optIntAdd]; congr 1; push_cast; ring

theorem part1 (F : FieldData) (D : DiscreteValRingData F) (x : F.Carrier) :
    ∃ a b : (ringOfIntegers D).Carrier,
      b ≠ (ringOfIntegers D).zero ∧ F.mul b.1 x = a.1 := by
  have hone : (⟨F.one, by rw [D.val_one]; exact Int.le_refl 0⟩ : (ringOfIntegers D).Carrier) ≠
      (ringOfIntegers D).zero := by
    intro h
    exact F.one_ne_zero (congrArg Subtype.val h)
  cases hv : D.val x with
  | none =>
    exact ⟨⟨x, by rw [hv]; trivial⟩, ⟨F.one, by rw [D.val_one]; exact Int.le_refl 0⟩, hone, F.one_mul x⟩
  | some v =>
    by_cases h0 : 0 ≤ v
    · exact ⟨⟨x, by rw [hv]; exact h0⟩, ⟨F.one, by rw [D.val_one]; exact Int.le_refl 0⟩, hone, F.one_mul x⟩
    · have hb : D.val (powU D (-v).toNat) = some ((-v).toNat : Int) := val_powU D _
      have hbx : D.val (F.mul (powU D (-v).toNat) x) = some 0 := by
        rw [D.val_mul, hb, hv]; simp only [optIntAdd]; congr 1; omega
      refine ⟨⟨F.mul (powU D (-v).toNat) x, by rw [hbx]; exact Int.le_refl 0⟩,
        ⟨powU D (-v).toNat, by rw [hb]; show (0 : Int) ≤ _; omega⟩, ?_, rfl⟩
      intro h
      have h2 := congrArg Subtype.val h
      have : D.val (powU D (-v).toNat) = none := (D.val_eq_none_iff _).2 h2
      rw [hb] at this; cases this

def xpow {F : FieldData} {r : Nat} (x : TorusPoints F r) : Nat → TorusPoints F r
  | 0 => fun _ => ⟨F.one, F.one_ne_zero⟩
  | n + 1 => fun i => ⟨F.mul ((xpow x n) i).1 (x i).1, fun h =>
      (F.mul_eq_zero _ _ h).elim ((xpow x n) i).2 (x i).2⟩

theorem xpow_mem {F : FieldData} {r : Nat} (H : TorusSubgroup F r) (x : TorusPoints F r) (hx : H.mem x) :
    ∀ n, H.mem (xpow x n) := by
  intro n
  induction n with
  | zero => exact H.one_mem
  | succ n ih => exact H.mul_mem (xpow x n) x ih hx

theorem val_xpow {F : FieldData} (D : DiscreteValRingData F) {r : Nat} (x : TorusPoints F r) (i : Fin r)
    (k : Int) (hk : D.val (x i).1 = some k) : ∀ n : Nat, D.val ((xpow x n) i).1 = some (n * k) := by
  intro n
  induction n with
  | zero => show D.val F.one = _; rw [D.val_one]; simp
  | succ n ih =>
    show D.val (F.mul ((xpow x n) i).1 (x i).1) = _
    rw [D.val_mul, ih, hk]; simp only [optIntAdd]; congr 1; push_cast; ring

theorem part6 (F : FieldData) (D : DiscreteValRingData F) (r : Nat) :
    isBoundedSubgroup D (integralPointsSubgroup D r) ∧
      ∀ H : TorusSubgroup F r, isBoundedSubgroup D H →
        ∀ x : TorusPoints F r, H.mem x → (integralPointsSubgroup D r).mem x := by
  constructor
  · refine ⟨0, fun x hx i => ⟨0, hx i, by omega, by omega⟩⟩
  · rintro H ⟨B, hB⟩ x hx i
    cases hv : D.val (x i).1 with
    | none => exact absurd ((D.val_eq_none_iff _).1 hv) (x i).2
    | some k =>
      by_contra hk
      have hk0 : k ≠ 0 := fun h => hk (by rw [h])
      have hn := hB (xpow x (B.toNat + 1)) (xpow_mem H x hx _) i
      obtain ⟨k', hk', h1, h2⟩ := hn
      rw [val_xpow D x i k hv] at hk'
      injection hk' with hk'
      have hB0 : 0 ≤ B := by omega
      have hN : ((B.toNat + 1 : Nat) : Int) = B + 1 := by push_cast; omega
      rw [hN] at hk'
      rcases lt_or_gt_of_ne hk0 with hlt | hgt
      · nlinarith
      · nlinarith

end OMA.W2680

open OMA.S_mo_208148 in
theorem OMA.solution : type_of% @OMA.S_mo_208148.main :=
  ⟨fun F D x => OMA.W2680.part1 F D x,
   fun R r x => OMA.W2680.gl_iff R r x,
   fun R _ _ f => OMA.W2680.hopf_char R f,
   fun F D s r fF => OMA.W2680.part4 F D s r fF,
   fun F D r' r φ x => OMA.W2680.part5a F D r' r φ x,
   fun F D r₁ r₂ r φ₁ φ₂ => OMA.W2680.part5b F D r₁ r₂ r φ₁ φ₂,
   fun F D r => OMA.W2680.part6 F D r⟩
