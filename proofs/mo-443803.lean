import OMAStatements.S_mo_443803
import Mathlib

open OMA.S_mo_443803

instance OMA.W2683.inst (R : CRing) : CommRing R.carrier :=
  letI : Zero R.carrier := ⟨R.zero⟩
  letI : Add R.carrier := ⟨R.add⟩
  letI : Neg R.carrier := ⟨R.neg⟩
  letI : One R.carrier := ⟨R.one⟩
  letI : Mul R.carrier := ⟨R.mul⟩
  letI G : AddCommGroup R.carrier :=
    { add := R.add, zero := R.zero, neg := R.neg, add_assoc := R.add_assoc, zero_add := R.zero_add,
      add_zero := R.add_zero, add_comm := R.add_comm, neg_add_cancel := R.add_left_neg,
      nsmul := nsmulRec, zsmul := zsmulRec }
  have hmz : ∀ x, R.mul x R.zero = R.zero := by
    intro x
    have h1 := R.left_distrib x R.zero R.zero
    rw [R.zero_add] at h1
    have h3 : (R.mul x R.zero) + (R.mul x R.zero) = (R.mul x R.zero) + 0 := by
      rw [add_zero]; exact h1.symm
    exact add_left_cancel h3
  { G with
    mul := R.mul, one := R.one, mul_assoc := R.mul_assoc, one_mul := R.one_mul,
    mul_one := R.mul_one, left_distrib := R.left_distrib, right_distrib := R.right_distrib,
    zero_mul := fun x => (R.mul_comm R.zero x).trans (hmz x),
    mul_zero := hmz, mul_comm := R.mul_comm, npow := npowRec }

namespace OMA.W2683

theorem finSum_eq (R : CRing) : ∀ {n : Nat} (f : Fin n → R.carrier), finSum R f = ∑ i, f i
  | 0, f => rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← finSum_eq R (fun i : Fin n => f i.castSucc)]
    rfl

theorem finProd_eq (R : CRing) : ∀ {n : Nat} (f : Fin n → R.carrier), finProd R f = ∏ i, f i
  | 0, f => rfl
  | n + 1, f => by
    rw [Fin.prod_univ_castSucc, ← finProd_eq R (fun i : Fin n => f i.castSucc)]
    rfl

theorem listSum_eq (R : CRing) : ∀ (l : List R.carrier), listSum R l = l.sum
  | [] => rfl
  | x :: xs => by
    rw [List.sum_cons, ← listSum_eq R xs]
    rfl

theorem mem_allFin : ∀ {n : Nat} (i : Fin n), i ∈ allFin n
  | 0, i => i.elim0
  | n + 1, i => by
    simp only [allFin, List.mem_append, List.mem_map, List.mem_singleton]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact Or.inl ⟨j, mem_allFin j, rfl⟩
    · exact Or.inr rfl

theorem nodup_allFin : ∀ (n : Nat), (allFin n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    simp only [allFin]
    rw [List.nodup_append]
    refine ⟨(nodup_allFin n).map (Fin.castSucc_injective n), List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha
    simp only [List.mem_singleton] at hb
    obtain ⟨j, -, rfl⟩ := ha
    subst hb
    exact Fin.castSucc_ne_last j

theorem toFinset_allFin (n : Nat) : (allFin n).toFinset = Finset.univ := by
  ext i; simp [mem_allFin i]

def toE {n : Nat} (σ : Perm n) : Equiv.Perm (Fin n) := ⟨σ.toFun, σ.invFun, σ.left_inv, σ.right_inv⟩

def ofE {n : Nat} (e : Equiv.Perm (Fin n)) : Perm n :=
  ⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply⟩

theorem toE_apply {n : Nat} (σ : Perm n) (i : Fin n) : toE σ i = σ.toFun i := rfl

theorem toE_inj {n : Nat} {σ τ : Perm n} (h : toE σ = toE τ) : σ = τ := by
  have h1 : σ.toFun = τ.toFun := funext fun i => by
    rw [← toE_apply, ← toE_apply, h]
  have h2 : σ.invFun = τ.invFun := funext fun i => by
    have := σ.left_inv (τ.invFun i)
    rw [h1, τ.right_inv] at this
    exact this
  cases σ; cases τ
  simp only at h1 h2
  subst h1 h2
  rfl

theorem toE_ofE {n : Nat} (e : Equiv.Perm (Fin n)) : toE (ofE e) = e := by
  ext i; rfl

def φ (b : Bool) : ℤˣ := if b then -1 else 1

theorem fold_lemma {α : Type} (F : α → Bool → Bool) (P : α → ℤˣ)
    (hF : ∀ i a, φ (F i a) = φ a * P i) :
    ∀ (l : List α) (a : Bool), φ (l.foldl (fun acc i => F i acc) a) = φ a * (l.map P).prod
  | [], a => by simp
  | x :: xs, a => by
    rw [List.foldl_cons, fold_lemma F P hF xs, hF, List.map_cons, List.prod_cons, mul_assoc]

theorem parity_prod {n : Nat} (σ : Perm n) :
    φ (permParity σ) = ∏ i : Fin n, ∏ j : Fin n,
      (if (i.val < j.val ∧ σ.toFun j < σ.toFun i) then -1 else 1) := by
  unfold permParity
  have hin : ∀ i : Fin n, ∀ a, φ ((allFin n).foldl (fun acc2 j =>
      if (i.val < j.val && σ.toFun j < σ.toFun i) then !acc2 else acc2) a) =
      φ a * ∏ j : Fin n, (if (i.val < j.val ∧ σ.toFun j < σ.toFun i) then -1 else 1) := by
    intro i a
    rw [fold_lemma (fun j acc2 => if (i.val < j.val && σ.toFun j < σ.toFun i) then !acc2 else acc2)
      (fun j => if (i.val < j.val ∧ σ.toFun j < σ.toFun i) then -1 else 1)]
    · rw [← List.prod_toFinset _ (nodup_allFin n), toFinset_allFin]
    · intro j b
      by_cases hc : (i.val < j.val ∧ σ.toFun j < σ.toFun i)
      · have : (i.val < j.val && σ.toFun j < σ.toFun i) = true := by simp [hc.1, hc.2]
        simp only [this, if_true, hc]
        cases b <;> simp [φ]
      · have : (i.val < j.val && σ.toFun j < σ.toFun i) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
        simp only [this, hc, if_false]
        simp
  rw [fold_lemma _ (fun i => ∏ j : Fin n, (if (i.val < j.val ∧ σ.toFun j < σ.toFun i) then -1 else 1)) hin]
  rw [← List.prod_toFinset _ (nodup_allFin n), toFinset_allFin]
  simp [φ]


theorem sign_eq_signAux {n : Nat} (e : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign e = Equiv.Perm.signAux e := by
  by_cases hn : 2 ≤ n
  · let s : Equiv.Perm (Fin n) →* ℤˣ :=
      { toFun := Equiv.Perm.signAux, map_one' := Equiv.Perm.signAux_one n,
        map_mul' := Equiv.Perm.signAux_mul }
    have hs : Function.Surjective s := by
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, Equiv.Perm.signAux_one n⟩
      · refine ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, ?_⟩
        exact Equiv.Perm.signAux_swap (by simp [Fin.ext_iff])
    have := Equiv.Perm.eq_sign_of_surjective_hom hs
    rw [← this]
    rfl
  · have : e = 1 := Equiv.ext fun i => Fin.ext (by
      have := (e i).isLt; have := i.isLt; simp only [Equiv.Perm.coe_one, id]; omega)
    subst this
    simp

theorem signAux_eq_prod {n : Nat} (σ : Perm n) :
    ∏ i : Fin n, ∏ j : Fin n, (if (i.val < j.val ∧ σ.toFun j < σ.toFun i) then (-1 : ℤˣ) else 1) =
      Equiv.Perm.signAux (toE σ) := by
  rw [Finset.prod_comm]
  rw [Finset.prod_sigma' (s := Finset.univ) (t := fun _ => Finset.univ)]
  unfold Equiv.Perm.signAux
  symm
  rw [Finset.prod_congr rfl (g := fun x : (Σ _ : Fin n, Fin n) =>
      (if (x.2.val < x.1.val ∧ σ.toFun x.1 < σ.toFun x.2) then (-1 : ℤˣ) else 1))]
  · apply Finset.prod_subset
    · intro x _
      exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · intro x _ hx
      rw [Equiv.Perm.mem_finPairsLT] at hx
      have : ¬ (x.2.val < x.1.val ∧ σ.toFun x.1 < σ.toFun x.2) := fun h => hx h.1
      rw [if_neg this]
  · intro x hx
    rw [Equiv.Perm.mem_finPairsLT] at hx
    have hne : σ.toFun x.1 ≠ σ.toFun x.2 := by
      intro h
      have := congrArg σ.invFun h
      rw [σ.left_inv, σ.left_inv] at this
      exact absurd hx (by rw [this]; exact lt_irrefl _)
    have hiff : (toE σ x.1 ≤ toE σ x.2) ↔ (x.2.val < x.1.val ∧ σ.toFun x.1 < σ.toFun x.2) := by
      rw [toE_apply, toE_apply]
      constructor
      · intro h; exact ⟨hx, lt_of_le_of_ne h hne⟩
      · intro h; exact le_of_lt h.2
    by_cases h : (x.2.val < x.1.val ∧ σ.toFun x.1 < σ.toFun x.2)
    · rw [if_pos (hiff.2 h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

theorem permSign_eq (R : CRing) {n : Nat} (σ : Perm n) :
    permSign R σ = ((Equiv.Perm.sign (toE σ) : ℤ) : R.carrier) := by
  have h := parity_prod σ
  rw [signAux_eq_prod, ← sign_eq_signAux] at h
  unfold permSign
  cases hp : permParity σ
  · rw [hp] at h
    simp only [φ] at h
    rw [← h]
    simp
    rfl
  · rw [hp] at h
    simp only [φ] at h
    rw [← h]
    simp
    rfl

theorem insertAt_last {n : Nat} (pos : Fin (n + 1)) (σ : Perm n) :
    (insertAt pos σ).toFun (Fin.last n) = pos := by
  simp [insertAt]

theorem insertAt_cs {n : Nat} (pos : Fin (n + 1)) (σ : Perm n) (i : Fin n) :
    ((insertAt pos σ).toFun i.castSucc).val =
      if (σ.toFun i).val < pos.val then (σ.toFun i).val else (σ.toFun i).val + 1 := by
  simp only [insertAt, Fin.val_castSucc, i.isLt, ↓reduceDIte]
  split_ifs <;> rfl

theorem ofE_toE {n : Nat} (σ : Perm n) : ofE (toE σ) = σ := toE_inj (toE_ofE _)

theorem nodup_allPerms : ∀ (n : Nat), ((allPerms n).map toE).Nodup
  | 0 => by simp [allPerms]
  | n + 1 => by
    simp only [allPerms]
    rw [List.map_flatMap, List.nodup_flatMap]
    constructor
    · intro pos _
      have e : ((allPerms n).map (insertAt pos)).map toE =
          ((allPerms n).map toE).map (fun e => toE (insertAt pos (ofE e))) := by
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro σ _
        simp [ofE_toE]
      rw [e]
      apply (nodup_allPerms n).map
      intro e1 e2 h
      have h' : ∀ i : Fin n, (e1 i).val = (e2 i).val := by
        intro i
        have := congrArg (fun e => (e i.castSucc).val) h
        simp only [toE_apply] at this
        rw [insertAt_cs, insertAt_cs] at this
        have a1 : (ofE e1).toFun i = e1 i := rfl
        have a2 : (ofE e2).toFun i = e2 i := rfl
        rw [a1, a2] at this
        split_ifs at this <;> omega
      exact Equiv.ext fun i => Fin.ext (h' i)
    · apply ((nodup_allFin (n + 1)).imp _)
      intro a b hab
      intro e ha hb
      simp only [List.mem_map] at ha hb
      obtain ⟨_, ⟨σ, _, rfl⟩, rfl⟩ := ha
      obtain ⟨_, ⟨τ, _, rfl⟩, h⟩ := hb
      have := congrArg (fun e => e (Fin.last n)) h
      simp only [toE_apply, insertAt_last] at this
      exact hab this.symm

theorem complete_allPerms : ∀ (n : Nat) (e : Equiv.Perm (Fin n)), e ∈ (allPerms n).map toE
  | 0, e => by
    simp only [allPerms, List.map_cons, List.map_nil, List.mem_singleton]
    exact Equiv.ext fun i => i.elim0
  | n + 1, e => by
    set pos := e (Fin.last n) with hpos
    have hne : ∀ i : Fin n, e i.castSucc ≠ pos := by
      intro i h
      exact Fin.castSucc_ne_last i (e.injective h)
    have hne' : ∀ i : Fin n, (e i.castSucc).val ≠ pos.val := fun i h => hne i (Fin.ext h)
    let f : Fin n → Fin n := fun i =>
      if h : (e i.castSucc).val < pos.val then ⟨(e i.castSucc).val, by omega⟩
      else ⟨(e i.castSucc).val - 1, by have := (e i.castSucc).isLt; have := hne' i; omega⟩
    have hf : ∀ i, (f i).val = if (e i.castSucc).val < pos.val then (e i.castSucc).val
        else (e i.castSucc).val - 1 := by
      intro i
      simp only [f]
      split_ifs <;> rfl
    have finj : Function.Injective f := by
      intro i j h
      have h1 := congrArg Fin.val h
      rw [hf, hf] at h1
      have hi := hne' i
      have hj := hne' j
      have : (e i.castSucc).val = (e j.castSucc).val := by split_ifs at h1 <;> omega
      exact Fin.castSucc_injective _ (e.injective (Fin.ext this))
    have fbij : Function.Bijective f := (Finite.injective_iff_bijective).1 finj
    obtain ⟨σ, hσ, hσe⟩ := List.mem_map.1 (complete_allPerms n (Equiv.ofBijective f fbij))
    simp only [allPerms, List.map_flatMap, List.mem_flatMap]
    refine ⟨pos, mem_allFin pos, List.mem_map.2 ⟨insertAt pos σ, List.mem_map.2 ⟨σ, hσ, rfl⟩, ?_⟩⟩
    apply Equiv.ext
    intro j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · apply Fin.ext
      rw [toE_apply, insertAt_cs]
      have hs : σ.toFun i = f i := by
        rw [← toE_apply, hσe]; rfl
      rw [hs, hf]
      have := hne' i
      split_ifs <;> omega
    · rw [toE_apply, insertAt_last]

theorem sum_allPerms (R : CRing) {n : Nat} (F : Equiv.Perm (Fin n) → R.carrier) :
    listSum R ((allPerms n).map (fun σ => F (toE σ))) = ∑ e, F e := by
  rw [listSum_eq]
  have : (allPerms n).map (fun σ => F (toE σ)) = ((allPerms n).map toE).map F := by
    rw [List.map_map]; rfl
  rw [this, ← List.sum_toFinset F (nodup_allPerms n)]
  congr
  ext e
  simp [complete_allPerms n e]

theorem det_eq (R : CRing) {n : Nat} (A : Mat R n) :
    leibnizDet R A = (Matrix.of A).det := by
  unfold leibnizDet
  have : (allPerms n).map (fun σ => R.mul (permSign R σ) (finProd R (fun i => A i (σ.toFun i)))) =
      (allPerms n).map (fun σ => (fun e : Equiv.Perm (Fin n) =>
        ((Equiv.Perm.sign e : ℤ) : R.carrier) * ∏ i, A i (e i)) (toE σ)) := by
    apply List.map_congr_left
    intro σ _
    rw [permSign_eq, finProd_eq]
    rfl
  rw [this, sum_allPerms R (fun e : Equiv.Perm (Fin n) =>
    ((Equiv.Perm.sign e : ℤ) : R.carrier) * ∏ i, A i (e i)), ← Matrix.det_transpose, Matrix.det_apply']
  rfl


theorem matMul_eq (R : CRing) {n : Nat} (A B : Mat R n) :
    Matrix.of (matMul R A B) = Matrix.of A * Matrix.of B := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, matMul, finSum_eq]
  rfl

theorem det_mul' (R : CRing) {n : Nat} (A B : Mat R n) :
    leibnizDet R (matMul R A B) = R.mul (leibnizDet R A) (leibnizDet R B) := by
  rw [det_eq, det_eq, det_eq, matMul_eq, Matrix.det_mul]
  rfl

theorem det_mono (R : CRing) {n : Nat} (σ : Perm n) (t : Fin n → UnitElem R) :
    leibnizDet R (monomialMat R σ t) = R.mul (permSign R σ) (finProd R (fun i => (t i).val)) := by
  rw [det_eq, Matrix.det_apply', permSign_eq, finProd_eq]
  rw [Finset.sum_eq_single (toE σ)]
  · change _ = ((Equiv.Perm.sign (toE σ) : ℤ) : R.carrier) * ∏ i, (t i).val
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp [monomialMat, toE_apply]
  · intro τ _ hτ
    have : ∃ i, τ i ≠ σ.toFun i := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hτ (Equiv.ext fun i => by rw [hc i]; rfl)
    obtain ⟨i, hi⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp
    · simp only [Matrix.of_apply, monomialMat, hi, if_false]
      rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mul_mono (R : CRing) {n : Nat} (σ τ : Perm n) (t s : Fin n → UnitElem R) :
    matMul R (monomialMat R σ t) (monomialMat R τ s) =
      monomialMat R (Perm.comp σ τ) (NTSL.mulDiag t τ s) := by
  funext i j
  simp only [matMul, finSum_eq]
  rw [Finset.sum_eq_single (τ.toFun j)]
  · simp only [monomialMat, Perm.comp, NTSL.mulDiag, UnitElem.mul, if_true]
    by_cases h : i = σ.toFun (τ.toFun j)
    · simp only [h, if_true]
    · simp only [h, if_false]
      exact zero_mul _
  · intro k _ hk
    simp only [monomialMat, hk, if_false]
    exact mul_zero _
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sign_sq (R : CRing) {n : Nat} (σ : Perm n) : R.mul (permSign R σ) (permSign R σ) = R.one := by
  rw [permSign_eq]
  show _ * _ = (1 : R.carrier)
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

theorem permSign_id (R : CRing) {n : Nat} (σ : Perm n) (h : ∀ a, σ.toFun a = a) : permSign R σ = R.one := by
  rw [permSign_eq]
  have : toE σ = 1 := Equiv.ext fun a => h a
  rw [this]
  simp
  rfl

theorem part1 :
    (∀ (n : Nat) (R : CRing) (A B : Mat R n),
      leibnizDet R (matMul R A B) = R.mul (leibnizDet R A) (leibnizDet R B)) ∧
    (∀ (n : Nat) (R : CRing) (σ : Perm n) (t : Fin n → UnitElem R),
      leibnizDet R (monomialMat R σ t) =
        R.mul (permSign R σ) (finProd R (fun i => (t i).val))) ∧
    (∀ (n : Nat) (R : CRing) (x y : NTSL n R),
      InNTSL n R (matMul R (monomialMat R x.perm x.diag) (monomialMat R y.perm y.diag)) ∧
      matMul R (monomialMat R x.perm x.diag) (monomialMat R y.perm y.diag) =
        monomialMat R (Perm.comp x.perm y.perm) (NTSL.mulDiag x.diag y.perm y.diag)) ∧
    (∀ (n : Nat) (hn : 0 < n) (R : CRing) (σ : Perm n),
      ∃ x : NTSL n R, x.perm = σ) := by
  refine ⟨fun n R A B => det_mul' R A B, fun n R σ t => det_mono R σ t, ?_, ?_⟩
  · intro n R x y
    have hd : R.mul (permSign R (Perm.comp x.perm y.perm))
        (finProd R (fun i => (NTSL.mulDiag x.diag y.perm y.diag i).val)) = R.one := by
      rw [← det_mono, ← mul_mono, det_mul', det_mono, det_mono, x.det_cond, y.det_cond]
      exact R.one_mul _
    exact ⟨⟨⟨Perm.comp x.perm y.perm, NTSL.mulDiag x.diag y.perm y.diag, hd⟩, mul_mono R _ _ _ _⟩,
      mul_mono R _ _ _ _⟩
  · intro n hn R σ
    let u : UnitElem R := ⟨permSign R σ, permSign R σ, sign_sq R σ, sign_sq R σ⟩
    let o : UnitElem R := ⟨R.one, R.one, R.one_mul _, R.one_mul _⟩
    let t : Fin n → UnitElem R := fun i => if i.val = 0 then u else o
    have hp : finProd R (fun i => (t i).val) = permSign R σ := by
      rw [finProd_eq, Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
      · simp [t, u]
      · intro b _ hb
        have : b.val ≠ 0 := fun h => hb (Fin.ext h)
        simp [t, this, o]
        rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨⟨σ, t, ?_⟩, rfl⟩
    rw [hp]
    exact sign_sq R σ


theorem allEq (R : CRing) (h : R.one = R.zero) (x y : R.carrier) : x = y := by
  have : ∀ z : R.carrier, z = 0 := fun z => by
    calc z = z * 1 := (mul_one z).symm
      _ = z * 0 := by rw [show (1 : R.carrier) = 0 from h]
      _ = 0 := mul_zero z
  rw [this x, this y]

theorem unit_ne (R : CRing) (h : R.one ≠ R.zero) (u : UnitElem R) : u.val ≠ R.zero := by
  intro hv
  apply h
  rw [← u.mul_inv, hv]
  exact zero_mul u.inv

def mapU {R S : CRing} (f : CRingHom R S) (u : UnitElem R) : UnitElem S :=
  ⟨f.toFun u.val, f.toFun u.inv, by rw [← f.map_mul, u.mul_inv, f.map_one],
    by rw [← f.map_mul, u.inv_mul, f.map_one]⟩

def oneU (R : CRing) : UnitElem R := ⟨R.one, R.one, R.one_mul _, R.one_mul _⟩

theorem mapMono {R S : CRing} (f : CRingHom R S) {n : Nat} (σ : Perm n) (t : Fin n → UnitElem R) :
    mapMat f (monomialMat R σ t) = monomialMat S σ (fun a => mapU f (t a)) := by
  funext i j
  simp only [mapMat, monomialMat]
  split_ifs
  · rfl
  · exact f.map_zero

theorem monoEq (S : CRing) (h : S.one ≠ S.zero) {n : Nat} {σ σ' : Perm n} {t t' : Fin n → UnitElem S}
    (H : monomialMat S σ t = monomialMat S σ' t') (a : Fin n) :
    σ.toFun a = σ'.toFun a ∧ (t a).val = (t' a).val := by
  have := congrFun (congrFun H (σ.toFun a)) a
  simp only [monomialMat, if_true] at this
  by_cases hc : σ.toFun a = σ'.toFun a
  · rw [if_pos hc] at this; exact ⟨hc, this⟩
  · rw [if_neg hc] at this; exact absurd this (unit_ne S h _)

theorem gen (C : CechCover) {n : Nat} (g' : SLCocycle C n) (P : ∀ i j, Perm n)
    (T : ∀ i j, Fin n → UnitElem (C.O2 i j))
    (hg : ∀ i j, (g'.trans i j).toGL.mat = monomialMat (C.O2 i j) (P i j) (T i j)) :
    (∀ i j k, (C.O3 i j k).one ≠ (C.O3 i j k).zero →
      ∀ a, (P i j).toFun ((P j k).toFun a) = (P i k).toFun a) ∧
    (∀ i, (C.O1 i).one ≠ (C.O1 i).zero → ∀ a, (P i i).toFun a = a) ∧
    (∀ i j k a,
      (C.O3 i j k).mul
        ((C.res12 i j k).toFun (T i j ((P j k).toFun a)).val)
        ((C.res23 i j k).toFun (T j k a).val) =
      (C.res13 i j k).toFun (T i k a).val) ∧
    (∀ i a, (C.diagRes i).toFun (T i i a).val = (C.O1 i).one) := by
  have hc : ∀ i j k, monomialMat (C.O3 i j k) (Perm.comp (P i j) (P j k))
      (NTSL.mulDiag (fun a => mapU (C.res12 i j k) (T i j a)) (P j k)
        (fun a => mapU (C.res23 i j k) (T j k a))) =
      monomialMat (C.O3 i j k) (P i k) (fun a => mapU (C.res13 i j k) (T i k a)) := by
    intro i j k
    have := g'.cocycle i j k
    rw [hg, hg, hg, mapMono, mapMono, mapMono, mul_mono] at this
    exact this
  have hd : ∀ i, monomialMat (C.O1 i) (P i i) (fun a => mapU (C.diagRes i) (T i i a)) =
      monomialMat (C.O1 i) (Perm.id n) (fun _ => oneU (C.O1 i)) := by
    intro i
    have := g'.diag_id i
    rw [hg, mapMono] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k h a
    exact (monoEq _ h (hc i j k) a).1
  · intro i h a
    exact (monoEq _ h (hd i) a).1
  · intro i j k a
    by_cases h : (C.O3 i j k).one = (C.O3 i j k).zero
    · exact allEq _ h _ _
    · exact (monoEq _ h (hc i j k) a).2
  · intro i a
    by_cases h : (C.O1 i).one = (C.O1 i).zero
    · exact allEq _ h _ _
    · exact (monoEq _ h (hd i) a).2

theorem part2 (C : CechCover) (n : Nat) (g : SLCocycle C n) :
    FactorsThroughBNTSL C n g ↔
        ∃ (E : EtaleCoverLineBundle C n),
          HasCompatibleOrientation C n E ∧
          ∃ g' : SLCocycle C n, SLCohomologous C n g g' ∧ IsPushforwardOf C n g' E := by
  constructor
  · rintro ⟨g', m, hcoh, hm⟩
    obtain ⟨h1, h2, h3, h4⟩ := gen C g' (fun i j => (m i j).perm) (fun i j => (m i j).diag) hm
    exact ⟨⟨fun i j => (m i j).perm, h1, h2, fun i j => (m i j).diag, h3, h4⟩,
      fun i j => (m i j).det_cond, g', hcoh, hm⟩
  · rintro ⟨E, hor, g', hcoh, hpush⟩
    exact ⟨g', fun i j => ⟨E.coverPerm i j, E.lineTrans i j, hor i j⟩, hcoh, hpush⟩

theorem part3 (C : CechCover) (n : Nat) (g : SLCocycle C n) :
      (FactorsThroughBTSL C n g ↔
        ∃ (E : EtaleCoverLineBundle C n),
          (∀ i j a, (E.coverPerm i j).toFun a = a) ∧
          HasCompatibleOrientation C n E ∧
          ∃ g' : SLCocycle C n, SLCohomologous C n g g' ∧ IsPushforwardOf C n g' E) ∧
      (FactorsThroughBTSL C n g → FactorsThroughBNTSL C n g) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨g', t, hcoh, hdiag⟩
    have hm : ∀ i j, (g'.trans i j).toGL.mat =
        monomialMat (C.O2 i j) (Perm.id n) ((t i j).diag) := by
      intro i j; rw [hdiag]; rfl
    obtain ⟨h1, h2, h3, h4⟩ := gen C g' (fun _ _ => Perm.id n) (fun i j => (t i j).diag) hm
    refine ⟨⟨fun _ _ => Perm.id n, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl,
      fun i j => (t i j).diag, h3, h4⟩, fun _ _ _ => rfl, ?_, g', hcoh, hm⟩
    intro i j
    show (C.O2 i j).mul (permSign (C.O2 i j) (Perm.id n)) _ = _
    rw [permSign_id _ _ (fun _ => rfl), (C.O2 i j).one_mul]
    exact (t i j).det_cond
  · rintro ⟨E, htriv, hor, g', hcoh, hpush⟩
    refine ⟨g', fun i j => ⟨E.lineTrans i j, ?_⟩, hcoh, ?_⟩
    · have := hor i j
      unfold discriminantCocycle normCocycle at this
      rw [permSign_id _ _ (htriv i j), (C.O2 i j).one_mul] at this
      exact this
    · intro i j
      rw [hpush]
      funext a b
      simp only [monomialMat, diagMat, htriv]
  · rintro ⟨g', t, hcoh, hdiag⟩
    refine ⟨g', fun i j => ⟨Perm.id n, (t i j).diag, ?_⟩, hcoh, ?_⟩
    · rw [permSign_id _ _ (fun _ => rfl), (C.O2 i j).one_mul]
      exact (t i j).det_cond
    · intro i j; rw [hdiag]; rfl


def mI : Fin 2 → Fin 2 → ℤ := ![![1, 0], ![0, 1]]
def mJ : Fin 2 → Fin 2 → ℤ := ![![0, -1], ![1, 0]]
def mJi : Fin 2 → Fin 2 → ℤ := ![![0, 1], ![-1, 0]]
def mU : Fin 2 → Fin 2 → ℤ := ![![1, 1], ![0, 1]]
def mUi : Fin 2 → Fin 2 → ℤ := ![![1, -1], ![0, 1]]

def sI : SL 2 intRing :=
  ⟨⟨mI, mI, by funext i j; fin_cases i <;> fin_cases j <;> rfl,
    by funext i j; fin_cases i <;> fin_cases j <;> rfl⟩, by rfl⟩
def sJ : SL 2 intRing :=
  ⟨⟨mJ, mJi, by funext i j; fin_cases i <;> fin_cases j <;> rfl,
    by funext i j; fin_cases i <;> fin_cases j <;> rfl⟩, by rfl⟩
def sJi : SL 2 intRing :=
  ⟨⟨mJi, mJ, by funext i j; fin_cases i <;> fin_cases j <;> rfl,
    by funext i j; fin_cases i <;> fin_cases j <;> rfl⟩, by rfl⟩
def sU : SL 2 intRing :=
  ⟨⟨mU, mUi, by funext i j; fin_cases i <;> fin_cases j <;> rfl,
    by funext i j; fin_cases i <;> fin_cases j <;> rfl⟩, by rfl⟩
def sUi : SL 2 intRing :=
  ⟨⟨mUi, mU, by funext i j; fin_cases i <;> fin_cases j <;> rfl,
    by funext i j; fin_cases i <;> fin_cases j <;> rfl⟩, by rfl⟩

def gTrans (X Xi : SL 2 intRing) (i j : Fin 3) : SL 2 (circleCechCover.O2 i j) :=
  if i = 0 ∧ j = 1 then X else if i = 1 ∧ j = 0 then Xi else sI

def gMon : SLCocycle circleCechCover 2 where
  trans := gTrans sJ sJi
  cocycle := by
    intro i j k
    change Fin 3 at i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (funext a b; fin_cases a <;> fin_cases b <;> rfl)
  diag_id := by
    intro i
    change Fin 3 at i
    fin_cases i <;> (funext a b; fin_cases a <;> fin_cases b <;> rfl)


def pSw : Perm 2 := ⟨![1, 0], ![1, 0], by decide, by decide⟩
def u1 : UnitElem intRing := ⟨1, 1, rfl, rfl⟩
def um1 : UnitElem intRing := ⟨-1, -1, rfl, rfl⟩

def nJ : NTSL 2 intRing := ⟨pSw, ![u1, um1], by rfl⟩
def nJi : NTSL 2 intRing := ⟨pSw, ![um1, u1], by rfl⟩
def nI : NTSL 2 intRing := ⟨Perm.id 2, ![u1, u1], by rfl⟩

def mTrans (i j : Fin 3) : NTSL 2 (circleCechCover.O2 i j) :=
  if i = 0 ∧ j = 1 then nJ else if i = 1 ∧ j = 0 then nJi else nI

theorem gMon_factors : FactorsThroughBNTSL circleCechCover 2 gMon := by
  refine ⟨gMon, mTrans, ⟨fun _ => sI, ?_⟩, ?_⟩
  · intro i j
    change Fin 3 at i j
    fin_cases i <;> fin_cases j <;> (funext a b; fin_cases a <;> fin_cases b <;> rfl)
  · intro i j
    change Fin 3 at i j
    fin_cases i <;> fin_cases j <;> (funext a b; fin_cases a <;> fin_cases b <;> rfl)

theorem mm (A B : Fin 2 → Fin 2 → ℤ) (a b : Fin 2) :
    @Eq ℤ (matMul intRing A B a b) (A a 0 * B 0 b + A a 1 * B 1 b) := by
  show (0 : ℤ) + A a 0 * B 0 b + A a 1 * B 1 b = _
  ring

abbrev i0 : circleCechCover.Idx := (0 : Fin 3)
abbrev i1 : circleCechCover.Idx := (1 : Fin 3)
abbrev i2 : circleCechCover.Idx := (2 : Fin 3)

theorem unit_pm (u : UnitElem intRing) : @Eq ℤ u.val 1 ∨ @Eq ℤ u.val (-1) :=
  Int.eq_one_or_neg_one_of_mul_eq_one u.mul_inv

theorem Z1 (A00 A01 B00 B01 B10 B11 C00 C01 C10 C11 d1 d2 d3 : ℤ)
    (v1 : d1 = 1 ∨ d1 = -1) (v2 : d2 = 1 ∨ d2 = -1) (v3 : d3 = 1 ∨ d3 = -1)
    (q1 : A00 * 0 + A01 * 1 = d1 * B00 + 0 * B10)
    (q2 : A00 * -1 + A01 * 0 = d1 * B01 + 0 * B11)
    (q3 : B00 * 1 + B01 * 0 = d2 * C00 + 0 * C10)
    (q4 : B00 * 0 + B01 * 1 = d2 * C01 + 0 * C11)
    (q5 : A00 * 1 + A01 * 0 = d3 * C00 + 0 * C10)
    (q6 : A00 * 0 + A01 * 1 = d3 * C01 + 0 * C11) : C00 = 0 ∧ C01 = 0 := by
  rcases v1 with rfl | rfl <;> rcases v2 with rfl | rfl <;> rcases v3 with rfl | rfl <;>
    constructor <;> linarith

theorem Z2 (c00 c01 i00 i10 : ℤ) (h : c00 * i00 + c01 * i10 = 1) (h1 : c00 = 0) (h2 : c01 = 0) :
    False := by
  rw [h1, h2] at h; simp at h

theorem gMon_not : ¬ FactorsThroughBTSL circleCechCover 2 gMon := by
  rintro ⟨g', t, ⟨h, hh⟩, hdiag⟩
  have e01 : matMul intRing (h i0).toGL.mat mJ =
      matMul intRing (diagMat intRing (fun a => ((t i0 i1).diag a).val)) (h i1).toGL.mat := by
    have := hh i0 i1
    rw [hdiag] at this
    exact this
  have e12 : matMul intRing (h i1).toGL.mat mI =
      matMul intRing (diagMat intRing (fun a => ((t i1 i2).diag a).val)) (h i2).toGL.mat := by
    have := hh i1 i2
    rw [hdiag] at this
    exact this
  have e02 : matMul intRing (h i0).toGL.mat mI =
      matMul intRing (diagMat intRing (fun a => ((t i0 i2).diag a).val)) (h i2).toGL.mat := by
    have := hh i0 i2
    rw [hdiag] at this
    exact this
  have hinv : @Eq ℤ (matMul intRing (h i2).toGL.mat (h i2).toGL.inv 0 0) (matOne intRing 2 0 0) :=
    congrFun (congrFun (h i2).toGL.mul_inv 0) 0
  have q1 : @Eq ℤ _ _ := congrFun (congrFun e01 0) 0
  have q2 : @Eq ℤ _ _ := congrFun (congrFun e01 0) 1
  have q3 : @Eq ℤ _ _ := congrFun (congrFun e12 0) 0
  have q4 : @Eq ℤ _ _ := congrFun (congrFun e12 0) 1
  have q5 : @Eq ℤ _ _ := congrFun (congrFun e02 0) 0
  have q6 : @Eq ℤ _ _ := congrFun (congrFun e02 0) 1
  rw [mm (h i0).toGL.mat mJ, mm (diagMat intRing (fun a => ((t i0 i1).diag a).val)) (h i1).toGL.mat] at q1 q2
  rw [mm (h i1).toGL.mat mI, mm (diagMat intRing (fun a => ((t i1 i2).diag a).val)) (h i2).toGL.mat] at q3 q4
  rw [mm (h i0).toGL.mat mI, mm (diagMat intRing (fun a => ((t i0 i2).diag a).val)) (h i2).toGL.mat] at q5 q6
  simp only [mJ, mI, diagMat] at q1 q2 q3 q4 q5 q6
  simp at q1 q2 q3 q4 q5 q6
  simp only [show intRing.zero = (0 : ℤ) from rfl, zero_mul, add_zero, mul_zero, zero_add, mul_one, one_mul] at q1 q2 q3 q4 q5 q6
  obtain ⟨z1, z2⟩ := Z1 _ _ _ _ _ _ _ _ _ _ _ _ _ (unit_pm ((t i0 i1).diag 0))
    (unit_pm ((t i1 i2).diag 0)) (unit_pm ((t i0 i2).diag 0)) q1 q2 q3 q4 q5 q6
  rw [mm (h i2).toGL.mat (h i2).toGL.inv] at hinv
  exact Z2 _ _ _ _ hinv z1 z2


def gUnip : SLCocycle circleCechCover 2 where
  trans := gTrans sU sUi
  cocycle := by
    intro i j k
    change Fin 3 at i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      (funext a b; fin_cases a <;> fin_cases b <;> rfl)
  diag_id := by
    intro i
    change Fin 3 at i
    fin_cases i <;> (funext a b; fin_cases a <;> fin_cases b <;> rfl)

theorem fin2_cases (s : Fin 2 → Fin 2) (h : s 0 ≠ s 1) :
    (s 0 = 0 ∧ s 1 = 1) ∨ (s 0 = 1 ∧ s 1 = 0) := by
  have hx : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases hx (s 0) with h0 | h0 <;> rcases hx (s 1) with h1 | h1
  · exact absurd (h0.trans h1.symm) h
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact absurd (h0.trans h1.symm) h

set_option maxHeartbeats 10000000 in
theorem Z4 (A B C : Fin 2 → Fin 2 → ℤ) (s1 s2 s3 : Fin 2 → Fin 2) (t1 t2 t3 : Fin 2 → ℤ)
    (hs1 : s1 0 ≠ s1 1) (hs2 : s2 0 ≠ s2 1) (hs3 : s3 0 ≠ s3 1)
    (ht1 : ∀ k, t1 k = 1 ∨ t1 k = -1) (ht2 : ∀ k, t2 k = 1 ∨ t2 k = -1)
    (ht3 : ∀ k, t3 k = 1 ∨ t3 k = -1)
    (e01 : ∀ a b, A a 0 * mU 0 b + A a 1 * mU 1 b =
      (if a = s1 0 then t1 0 else 0) * B 0 b + (if a = s1 1 then t1 1 else 0) * B 1 b)
    (e12 : ∀ a b, B a 0 * mI 0 b + B a 1 * mI 1 b =
      (if a = s2 0 then t2 0 else 0) * C 0 b + (if a = s2 1 then t2 1 else 0) * C 1 b)
    (e02 : ∀ a b, A a 0 * mI 0 b + A a 1 * mI 1 b =
      (if a = s3 0 then t3 0 else 0) * C 0 b + (if a = s3 1 then t3 1 else 0) * C 1 b) :
    C 0 0 = 0 ∧ C 1 0 = 0 := by
  have q1 := e01 0 0
  have q2 := e01 0 1
  have q3 := e01 1 0
  have q4 := e01 1 1
  have q5 := e12 0 0
  have q6 := e12 0 1
  have q7 := e12 1 0
  have q8 := e12 1 1
  have q9 := e02 0 0
  have q10 := e02 0 1
  have q11 := e02 1 0
  have q12 := e02 1 1
  clear e01 e12 e02
  have u1 := ht1 0
  have u2 := ht1 1
  have u3 := ht2 0
  have u4 := ht2 1
  have u5 := ht3 0
  have u6 := ht3 1
  clear ht1 ht2 ht3
  simp only [mU, mI, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons] at q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12
  generalize t1 0 = a1 at *
  generalize t1 1 = a2 at *
  generalize t2 0 = a3 at *
  generalize t2 1 = a4 at *
  generalize t3 0 = a5 at *
  generalize t3 1 = a6 at *
  rcases fin2_cases s1 hs1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases fin2_cases s2 hs2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
  rcases fin2_cases s3 hs3 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
  simp only [h1, h2, h3, h4, h5, h6, Fin.isValue, if_true, if_false, Fin.zero_eq_one_iff,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, one_ne_zero, zero_ne_one] at q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 <;>
  simp at q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 <;>
  rcases u1 with rfl | rfl <;> rcases u2 with rfl | rfl <;> rcases u3 with rfl | rfl <;>
  rcases u4 with rfl | rfl <;> rcases u5 with rfl | rfl <;> rcases u6 with rfl | rfl <;>
  constructor <;> omega


theorem Z5 (i00 i01 c00 c10 : ℤ) (h : i00 * c00 + i01 * c10 = 1) (h1 : c00 = 0) (h2 : c10 = 0) :
    False := by
  rw [h1, h2] at h; simp at h

theorem perm_inj (σ : Perm 2) : σ.toFun 0 ≠ σ.toFun 1 := fun h => by
  have := congrArg σ.invFun h
  rw [σ.left_inv, σ.left_inv] at this
  exact absurd this (by decide)

theorem gUnip_not : ¬ FactorsThroughBNTSL circleCechCover 2 gUnip := by
  rintro ⟨g', m, ⟨h, hh⟩, hm⟩
  have e01 : matMul intRing (h i0).toGL.mat mU =
      matMul intRing (monomialMat intRing (m i0 i1).perm (m i0 i1).diag) (h i1).toGL.mat := by
    have := hh i0 i1
    rw [hm] at this
    exact this
  have e12 : matMul intRing (h i1).toGL.mat mI =
      matMul intRing (monomialMat intRing (m i1 i2).perm (m i1 i2).diag) (h i2).toGL.mat := by
    have := hh i1 i2
    rw [hm] at this
    exact this
  have e02 : matMul intRing (h i0).toGL.mat mI =
      matMul intRing (monomialMat intRing (m i0 i2).perm (m i0 i2).diag) (h i2).toGL.mat := by
    have := hh i0 i2
    rw [hm] at this
    exact this
  obtain ⟨z1, z2⟩ := Z4 (h i0).toGL.mat (h i1).toGL.mat (h i2).toGL.mat
    (m i0 i1).perm.toFun (m i1 i2).perm.toFun (m i0 i2).perm.toFun
    (fun k => ((m i0 i1).diag k).val) (fun k => ((m i1 i2).diag k).val)
    (fun k => ((m i0 i2).diag k).val)
    (perm_inj _) (perm_inj _) (perm_inj _)
    (fun k => unit_pm _) (fun k => unit_pm _) (fun k => unit_pm _)
    (fun a b => by
      have := congrFun (congrFun e01 a) b
      rw [mm (h i0).toGL.mat mU, mm (monomialMat intRing (m i0 i1).perm (m i0 i1).diag)
        (h i1).toGL.mat] at this
      exact this)
    (fun a b => by
      have := congrFun (congrFun e12 a) b
      rw [mm (h i1).toGL.mat mI, mm (monomialMat intRing (m i1 i2).perm (m i1 i2).diag)
        (h i2).toGL.mat] at this
      exact this)
    (fun a b => by
      have := congrFun (congrFun e02 a) b
      rw [mm (h i0).toGL.mat mI, mm (monomialMat intRing (m i0 i2).perm (m i0 i2).diag)
        (h i2).toGL.mat] at this
      exact this)
  have hinv : @Eq ℤ (matMul intRing (h i2).toGL.inv (h i2).toGL.mat 0 0) (matOne intRing 2 0 0) :=
    congrFun (congrFun (h i2).toGL.inv_mul 0) 0
  rw [mm (h i2).toGL.inv (h i2).toGL.mat] at hinv
  exact Z5 _ _ _ _ hinv z1 z2

end OMA.W2683

theorem OMA.solution : type_of% @OMA.S_mo_443803.main := by
  obtain ⟨p1, p2, p3, p4⟩ := OMA.W2683.part1
  exact ⟨p1, p2, p3, p4, OMA.W2683.part2, fun C n g => OMA.W2683.part3 C n g,
    fun C n E i j => OMA.W2683.det_mono _ _ _,
    ⟨OMA.W2683.gMon, OMA.W2683.gMon_factors, OMA.W2683.gMon_not⟩,
    ⟨OMA.W2683.gUnip, OMA.W2683.gUnip_not⟩⟩
