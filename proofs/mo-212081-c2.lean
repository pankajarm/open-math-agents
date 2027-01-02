import OMAStatements.S_mo_212081_c2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_212081_c2 MvPolynomial

variable {T : ComTheory} (f g : LinHom T) {n : ℕ}

private def add (x y : T.op n) := T.sub (f.app ![1,1]) ![x,y]

private lemma zeroEq (n : ℕ) : f.app (0 : Lin n) = g.app 0 := by
  have hz (a : LinHom T) (u : Fin 0 → T.op n) :
      T.sub (a.app (0 : Lin 0)) u = a.app 0 := by
    have he : u = fun _ => a.app (0 : Lin n) := funext fun i => Fin.elim0 i
    rw [he, ← a.sub]
    congr 1
  have e := T.exchange (f.app (0 : Lin 0)) (g.app (0 : Lin 0))
    (fun i _ => (Fin.elim0 i : T.op n))
  rw [hz, hz] at e
  exact e

private lemma addMap (a b : Lin n) :
    add f (f.app a) (f.app b) = f.app (a + b) := by
  have h := f.sub ![1,1] ![a,b]
  have e : comb ![1,1] ![a,b] = a + b := by
    ext j
    simp [comb, Fin.sum_univ_two]
  rw [e, show (fun i => f.app (![a,b] i)) = ![f.app a,f.app b] by
    funext i; fin_cases i <;> rfl] at h
  exact h.symm

private lemma subAdd (x y : T.op n) {m : ℕ} (u : Fin n → T.op m) :
    T.sub (add f x y) u = add f (T.sub x u) (T.sub y u) := by
  unfold add
  rw [T.assoc]
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma addAssoc (x y z : T.op n) : add f (add f x y) z = add f x (add f y z) := by
  have h : add f (add f (f.app (basis (0 : Fin 3))) (f.app (basis 1))) (f.app (basis 2)) =
      add f (f.app (basis 0)) (add f (f.app (basis 1)) (f.app (basis 2))) := by
    simp only [addMap, add_assoc]
  have e := congrArg (fun a => T.sub a ![x,y,z]) h
  simp only [subAdd, f.proj, T.proj] at e
  exact e

private lemma addEq : f.app ![1,1] = g.app ![1,1] := by
  let u : Fin 2 → Fin 2 → T.op 2 := fun i j => if i = j then T.var i else f.app 0
  have hr (i : Fin 2) : T.sub (g.app ![1,1]) (u i) = T.var i := by
    have hu : u i = fun j => g.app (if i = j then basis i else 0) := by
      funext j
      dsimp only [u]
      split
      · exact (g.proj _).symm
      · exact zeroEq _ _ _
    rw [hu, ← g.sub]
    have hid : comb ![1,1] (fun j => if i = j then basis i else 0) = basis i := by
      ext k
      fin_cases i <;> simp [comb, Fin.sum_univ_two]
    rw [hid, g.proj]
  have hc (j : Fin 2) : T.sub (f.app ![1,1]) (fun i => u i j) = T.var j := by
    have hu : (fun i => u i j) = fun i => f.app (if i = j then basis j else 0) := by
      funext i
      dsimp only [u]
      split
      · subst j; exact (f.proj _).symm
      · rfl
    rw [hu, ← f.sub]
    have hid : comb ![1,1] (fun i => if i = j then basis j else 0) = basis j := by
      ext k
      fin_cases j <;> simp [comb, Fin.sum_univ_two]
    rw [hid, f.proj]
  have h := T.exchange (f.app ![1,1]) (g.app ![1,1]) u
  simpa only [hr, hc, T.unit] using h

private lemma same (v : Lin n) : f.app v = g.app v := by
  have ha : ∀ {a b : Lin n}, f.app a = g.app a → f.app b = g.app b →
      f.app (a+b) = g.app (a+b) := by
    intro a b ea eb
    rw [← addMap, ← addMap, ea, eb]
    unfold add
    rw [addEq f g]
  have hn {a : Lin n} (e : f.app a = g.app a) : f.app (-a) = g.app (-a) := by
    have eadd : ∀ x y : T.op n, add g x y = add f x y := by
      intro x y
      unfold add
      rw [addEq f g]
    calc
      _ = add f (f.app (-a)) (f.app 0) := by rw [addMap, add_zero]
      _ = add f (f.app (-a)) (add f (f.app a) (g.app (-a))) := by
        rw [e, ← eadd (g.app a), addMap g, add_neg_cancel, zeroEq f g]
      _ = add f (add f (f.app (-a)) (f.app a)) (g.app (-a)) := (addAssoc _ _ _ _).symm
      _ = _ := by rw [addMap, neg_add_cancel, zeroEq f g, ← eadd, addMap, zero_add]
  have nat (i : Fin n) (k : ℕ) :
      f.app (k • basis i) = g.app (k • basis i) := by
    induction k with
    | zero => rw [zero_smul, zeroEq f g]
    | succ k ih =>
      rw [succ_nsmul]
      exact ha ih ((f.proj i).trans (g.proj i).symm)
  have each (i : Fin n) : f.app (v i • basis i) = g.app (v i • basis i) := by
    cases v i with
    | ofNat k => simpa using nat i k
    | negSucc k =>
      rw [show Int.negSucc k = -((k+1 : ℕ) : ℤ) by omega, neg_smul, natCast_zsmul]
      exact hn (nat i (k+1))
  have decomp : v = ∑ i, v i • basis i := by
    ext j
    simp [Finset.sum_apply, basis]
  exact decomp.symm ▸ (Finset.sum_induction (fun i => v i • basis i)
    (fun a => f.app a = g.app a) (fun _ _ => ha) (zeroEq f g _) (fun i _ => each i))

private noncomputable def twist : PolyEnd where
  app p := -aeval (fun i => -X i) p
  proj i := by simp
  sub p u := by
    simp only [map_neg, comp_aeval_apply, aeval_X, neg_neg]

private noncomputable def unchanged : PolyEnd where
  app p := p
  proj _ := rfl
  sub _ _ := rfl

theorem OMA.solution : type_of% @OMA.S_mo_212081_c2.main := by
  have unique (T : ComTheory) : Subsingleton (LinHom T) := by
    constructor
    intro a b
    have h : @a.app = @b.app := by funext n v; exact same a b v
    cases a
    cases b
    dsimp only at h
    cases h
    rfl
  have ne : unchanged.app (1 : Poly 0) ≠ twist.app 1 := by
    intro h
    have e := congrArg (constantCoeff : Poly 0 →+* ℤ) h
    norm_num [unchanged, twist] at e
  refine ⟨unique, ⟨unchanged, twist, ne⟩, ?_⟩
  rintro T ⟨e⟩
  have h := e.injective ((unique T).elim (e unchanged) (e twist))
  exact ne (congrArg (fun a : PolyEnd => a.app (1 : Poly 0)) h)


