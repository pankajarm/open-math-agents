import OMAStatements.S_mo_68626_c2

open OMA.S_mo_68626_c2 PowerSeries Multiplicative

noncomputable section

variable {R : Type} [CommRing R]

private def mon (g : (PowerSeries R)ˣ) : Multiplicative Index →* R where
  toFun x := ↑(leading g ^ x.toAdd.1) *
    x.toAdd.2.prod (fun i m => higher g i ^ m)
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, Units.val_mul]
    rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _)]
    ac_rfl

private def arc (c : Rˣ) (v : ℕ → R) : (PowerSeries R)ˣ :=
  let f := fun n : ℕ => Nat.casesOn n (c : R) (fun i => v i * ↑c)
  have h : constantCoeff (mk f) = (c : R) := by
    rw [← coeff_zero_eq_constantCoeff, coeff_mk]
    rfl
  (isUnit_iff_constantCoeff (φ := mk f) |>.mpr (by rw [h]; exact c.isUnit)).unit

private lemma arc0 (c : Rˣ) (v : ℕ → R) : leading (arc c v) = c := by
  apply Units.ext
  change constantCoeff (mk _) = (c : R)
  rw [← coeff_zero_eq_constantCoeff, coeff_mk]
  rfl

private lemma arcS (c : Rˣ) (v : ℕ → R) (i : ℕ) : higher (arc c v) i = v i := by
  rw [higher, arc0]
  change coeff (i + 1) (mk _) * _ = _
  rw [coeff_mk]
  change v i * (c : R) * ↑(c⁻¹) = _
  simp [mul_assoc]

private lemma arc_all (g : (PowerSeries R)ˣ) : arc (leading g) (higher g) = g := by
  apply Units.ext
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff]
    exact congrArg Units.val (arc0 (leading g) (higher g))
  | succ n =>
    change coeff (n + 1) (mk _) = _
    rw [coeff_mk]
    change higher g n * ↑(leading g) = _
    simp [higher, mul_assoc]

private lemma mon0 (g : (PowerSeries R)ˣ) :
    mon g (ofAdd (1,0)) = (leading g : R) := by simp [mon]

private lemma monS (g : (PowerSeries R)ˣ) (i : ℕ) :
    mon g (ofAdd (0, Finsupp.single i 1)) = higher g i := by
  simp [mon, Finsupp.prod_single_index]

private lemma gens {f h : Multiplicative Index →* R}
    (hc : f (ofAdd (1,0)) = h (ofAdd (1,0)))
    (hv : ∀ i : ℕ, f (ofAdd (0,Finsupp.single i 1)) = h (ofAdd (0,Finsupp.single i 1))) :
    f = h := by
  let p : Index → Prop := fun x => f (ofAdd x) = h (ofAdd x)
  have add (x y) (hx : p x) (hy : p y) : p (x+y) := by
    unfold p at *
    rw [ofAdd_add, map_mul, map_mul, hx, hy]
  have zero : p 0 := by simp [p]
  have neg : p (-1,0) := by
    have right (u : Multiplicative Index →* R) : u (ofAdd (-1,0)) * u (ofAdd (1,0)) = 1 := by
      rw [← map_mul, ← ofAdd_add, show ((-1,0) + (1,0) : Index) = 0 by ext <;> simp]
      simp
    have h1 := right f
    rw [hc] at h1
    exact left_inv_eq_right_inv h1 ((mul_comm _ _).trans (right h))
  have zpart (z : ℤ) : p (z,0) := by
    induction z using Int.induction_on with
    | zero => exact zero
    | succ n ih => simpa using add (n,0) (1,0) ih hc
    | pred n ih => simpa [sub_eq_add_neg] using add (-↑n,0) (-1,0) ih neg
  have dpart (d : ℕ →₀ ℕ) : p (0,d) := by
    induction d using Finsupp.induction_linear with
    | zero => exact zero
    | add d e hd he => simpa using add (0,d) (0,e) hd he
    | single i n =>
      induction n with
      | zero => rw [Finsupp.single_zero]; exact zero
      | succ n ih =>
        simpa [Finsupp.single_add] using
          add (0,Finsupp.single i n) (0,Finsupp.single i 1) ih (hv i)
  apply MonoidHom.ext
  intro x
  suffices p x.toAdd from this
  simpa using add (x.toAdd.1,0) (0,x.toAdd.2) (zpart _) (dpart _)

private lemma bij : Function.Bijective (mon (R := R)) := by
  constructor
  · intro g h e
    have hc : leading g = leading h := by
      apply Units.ext
      rw [← mon0, ← mon0, e]
    have hv : higher g = higher h := by
      funext i
      rw [← monS, ← monS, e]
    exact (arc_all g).symm.trans (by rw [hc, hv, arc_all])
  intro f
  have hi : f (ofAdd (1,0)) * f (ofAdd (-1,0)) = 1 := by
    rw [← map_mul, ← ofAdd_add, show ((1,0) + (-1,0) : Index) = 0 by ext <;> simp]
    simp
  let c : Rˣ := ⟨_,_,hi,(mul_comm _ _).trans hi⟩
  let v := fun i : ℕ => f (ofAdd (0,Finsupp.single i 1))
  refine ⟨arc c v, gens ?_ ?_⟩
  · rw [mon0, arc0]
  intro i
  rw [monS, arcS]

private lemma leading_act (a b r : Rˣ) (g : (PowerSeries R)ˣ) :
    leading (act a b r g) = (a/b) * leading g := by
  apply Units.ext
  change constantCoeff (C _ * rescale _ _) = ↑(a/b) * constantCoeff (g : PowerSeries R)
  rw [map_mul, constantCoeff_C, ← coeff_zero_eq_constantCoeff, coeff_rescale]
  simp

private lemma higher_act (a b r : Rˣ) (g : (PowerSeries R)ˣ) (i : ℕ) :
    higher (act a b r g) i = (r : R)^(i+1) * higher g i := by
  rw [higher, leading_act, mul_inv, Units.val_mul]
  change coeff (i + 1) (C _ * rescale _ _) * _ = _
  rw [coeff_C_mul, coeff_rescale, higher]
  calc
    _ = (↑(a/b) * (↑((a/b)⁻¹) : R)) *
        ((r : R)^(i+1) * (coeff (i+1) (g : PowerSeries R) * ↑((leading g)⁻¹))) := by ac_rfl
    _ = _ := by rw [Units.mul_inv, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_68626_c2.main := by
  refine ⟨AddMonoidAlgebra.basis Index ℂ, ?_⟩
  intro A _ _
  let E := (Equiv.ofBijective mon (bij (R := A))).trans (AddMonoidAlgebra.lift ℂ A Index)
  have eval (g : (PowerSeries A)ˣ) (z : ℤ) (d : ℕ →₀ ℕ) :
      E g (AddMonoidAlgebra.basis Index ℂ (z,d)) =
        (↑(leading g ^ z) : A) * d.prod (fun i m => higher g i ^ m) := by
    rw [AddMonoidAlgebra.basis_apply]
    change AddMonoidAlgebra.lift ℂ A Index (mon g) _ = _
    rw [AddMonoidAlgebra.lift_single, one_smul]
    rfl
  refine ⟨E,eval,?_⟩
  intro a b r g z d
  rw [eval, eval, leading_act, mul_zpow, Units.val_mul]
  simp_rw [higher_act, mul_pow, ← pow_mul]
  rw [Finsupp.prod_mul]
  have hw : (d.prod fun i m => (r : A)^((i+1)*m)) = (r : A)^weight d := by
    unfold Finsupp.prod weight Finsupp.sum
    exact Finset.prod_pow_eq_pow_sum _ _ _
  rw [hw]
  ac_rfl

end
