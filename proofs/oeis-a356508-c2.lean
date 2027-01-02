import OMAStatements.S_oeis_a356508_c2
import Mathlib

/-!
Proof of the A356508 edition.
(i) is the merged parent proof (credited on the site to @Volkopat, PR #28148 of
lefttosolve2/open-math-agents, the latest credit record), its lemmas and tactic body copied
unchanged (only its `open` line names the edition's namespace), with its final theorem stated as
`parent_main`.
(ii) and (iii) are proved in `A356508c2Claim`: the coefficient equations are the fixed-point
equation of a map `Φ` that is an X-adic contraction on the series with constant coefficient 1, so
they have exactly one solution in ℤ[[x]]. The general fixed-point lemma (`fixed` and its three
helpers) is a helper on power series shared between lane 6 writers (scratch_j1/fix.lean), copied
unchanged up to the name of the ring variable.
-/

open OMA.S_oeis_a356508_c2 PowerSeries PowerSeries.WithPiTopology Finset Filter
open scoped PowerSeries.WithPiTopology
noncomputable section

abbrev R := PowerSeries ℤ
abbrev S := PowerSeries (ZMod 2)
def red := PowerSeries.map (Int.castRingHom (ZMod 2))
def P (f : R) := ∏' n : ℕ, (1+X^(n+1)*f)
lemma prodP (f : R) : HasProd (fun n : ℕ => 1+X^(n+1)*f) (P f) := by
  apply Multipliable.hasProd
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n => eventually_atTop.mpr ⟨n,?_⟩
  intro m hm
  apply lt_of_lt_of_le _ (le_order_mul _ _)
  rw [order_X_pow]
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_of_le hm) le_self_add

lemma unitP (f : R) : IsUnit (P f) := by
  apply isUnit_iff_constantCoeff.mpr
  have p := (prodP f).map constantCoeff (continuous_constantCoeff ℤ)
  rw [show constantCoeff (P f) = 1 from p.unique (hasProd_one.congr_fun (by intro i; simp))]
  exact isUnit_one

-- Past the coefficient being read each additional factor acts as 1.
lemma keep (u v : R) {r n : ℕ} (h : r<n) :
    coeff r (u*(1+X^n*v)) = coeff r u := by
  rw [mul_add,mul_one,mul_left_comm,map_add,coeff_X_pow_mul',if_neg (by omega),add_zero]

lemma full (A : R) (h : ∀ r : ℕ, (if r=0 then (2:ℤ) else 0) =
    coeff r (∏ n ∈ Icc 1 (r+1), (1+X^n*A)*(1+X^(n-1)*Ring.inverse A))) :
    P A * ((1+Ring.inverse A)*P (Ring.inverse A)) = 2 := by
  let B := Ring.inverse A
  have b : HasProd (fun n : ℕ => 1+X^n*B) ((1+B)*P B) := by
    simpa only [pow_zero,one_mul] using
      (HasProd.zero_mul (f:=fun n : ℕ => 1+X^n*B) (prodP B))
  apply tendsto_nhds_unique ((prodP A).mul b).tendsto_prod_nat
  rw [tendsto_iff_coeff_tendsto]
  intro r
  apply tendsto_atTop_of_eventually_const (i₀:=r+1)
  intro m hm
  induction m,hm using Nat.le_induction with
  | base =>
    have e := h r
    rw [← Ico_add_one_right_eq_Icc,prod_Ico_eq_prod_range] at e
    simp only [Nat.add_comm 1,Nat.add_sub_cancel] at e
    rw [show (2:R)=C 2 from rfl,coeff_C]
    exact e.symm
  | succ m hm ih =>
    rw [prod_range_succ,← mul_assoc,keep _ _ (by omega),keep _ _ (by omega),ih]

def G := Nat.Partition.genFun (fun _ _ => (1:ZMod 2))
lemma two : (2:S)=0 := by
  rw [show (2:S)=C 2 from rfl,show (2:ZMod 2)=0 by decide,map_zero]

-- Each reduced factor cancels one of the geometric series in
-- the partition generating function.
lemma cancel (A : R) (h : red A=1) : red (P A)*G=1 := by
  let : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have cr : Continuous red := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [ContinuousAt,tendsto_iff_coeff_tendsto]
    intro i
    exact ((continuous_of_discreteTopology (f:=Int.castRingHom (ZMod 2))).comp
      (continuous_coeff ℤ i)).tendsto _
  have p := ((prodP A).map red cr).mul (Nat.Partition.hasProd_genFun (fun _ _ => (1:ZMod 2)))
  refine p.unique (hasProd_one.congr_fun fun i => ?_)
  have s := summable_pow_of_constantCoeff_eq_zero (by simp : constantCoeff ((X:S)^(i+1))=0)
  have e := s.one_sub_mul_tsum_pow
  rw [s.tsum_eq_zero_add,pow_zero] at e
  have a : (1:S)+X^(i+1) = 1-X^(i+1) := by linear_combination X^(i+1)*two
  have hx : red X = X := map_X _
  simp only [Function.comp_apply,map_add,map_one,map_mul,map_pow,hx,h,mul_one,a,one_smul,pow_mul]
  exact e

theorem parent_main : ∀ (A : PowerSeries ℤ),
    PowerSeries.constantCoeff A = 1 →
    (∀ r : ℕ, (if r = 0 then (2 : ℤ) else 0) =
      PowerSeries.coeff r
        (∏ n ∈ Finset.Icc 1 (r + 1),
          (1 + PowerSeries.X ^ n * A) * (1 + PowerSeries.X ^ (n - 1) * Ring.inverse A))) →
    (∀ k : ℕ, 0 < k →
      PowerSeries.coeff (2 * k) A % 4 =
        if Odd (Fintype.card (Nat.Partition k)) then 2 else 0) ∧
    (∀ k : ℕ, PowerSeries.coeff (2 * k + 1) A % 4 = 0) := by
  intro A z h
  let B := Ring.inverse A
  have u : A*B=1 := Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr (by simp [z]))
  let Y := P A * P B
  have i : Y*Ring.inverse Y=1 := Ring.mul_inverse_cancel _ ((unitP A).mul (unitP B))
  let T := A*Ring.inverse Y
  -- Multiplication by A removes the exceptional constant factor.
  have t : A+1 = 2*T := by
    have e : (A+1)*Y=2*A := by
      unfold Y
      linear_combination A*(full A h) - (P A*P B)*u
    unfold T
    linear_combination Ring.inverse Y*e - (A+1)*i
  have a : red A=1 := by
    have v := congrArg red t
    rw [map_add,map_one,map_mul,map_ofNat,two,zero_mul] at v
    linear_combination v-two
  have b : red B=1 := by simpa [a] using congrArg red u
  have q : red T = expand 2 (by decide) G := by
    have p : red Y*G^2=1 := by
      rw [show red Y=red (P A)*red (P B) from map_mul _ _ _,pow_two,mul_mul_mul_comm,
        cancel A a,cancel B b,one_mul]
    have d : red Y*red (Ring.inverse Y)=1 := by rw [← map_mul,i,map_one]
    have f := MvPowerSeries.map_frobenius_expand (R:=ZMod 2) (f:=G) 2 (by decide)
    rw [ZMod.frobenius_zmod,MvPowerSeries.map_id] at f
    unfold T
    rw [map_mul,a,one_mul,left_inv_eq_right_inv ((mul_comm _ _).trans d) p]
    exact f.symm
  have e (r) (hr : 0<r) : coeff r A=2*coeff r T := by
    have s := congrArg (coeff r) t
    rwa [map_add,coeff_one,if_neg (by omega),add_zero,show (2:R)=C 2 from rfl,coeff_C_mul] at s
  constructor
  · intro k hk
    have v : (↑(coeff (2*k) T):ZMod 2)=↑(Fintype.card (Nat.Partition k)) := by
      change coeff (2*k) (red T) = _
      rw [q,coeff_expand_mul]
      simp [G,Finsupp.prod]
    have m := (ZMod.intCast_eq_intCast_iff' (coeff (2*k) T) (Fintype.card (Nat.Partition k)) 2).mp
      (by simpa only [Int.cast_natCast] using v)
    rw [e _ (by omega)]
    simp only [Nat.odd_iff]
    split <;> omega
  intro k
  have v : (↑(coeff (2*k+1) T):ZMod 2)=0 := by
    change coeff (2*k+1) (red T)=0
    rw [q,coeff_expand_of_not_dvd (h:=by omega)]
  have m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp v
  rw [e _ (by omega)]
  omega

namespace A356508c2Claim

section Fix
variable {K : Type*} [CommRing K]



theorem eq_of_forall_dvd {f g : K⟦X⟧} (h : ∀ n, (X : K⟦X⟧) ^ n ∣ f - g) : f = g := by
  ext m
  have := X_pow_dvd_iff.1 (h (m+1)) m (by omega)
  rw [map_sub] at this
  exact sub_eq_zero.1 this

theorem coeff_eq_of_dvd {f g : K⟦X⟧} {n m : ℕ} (h : (X : K⟦X⟧) ^ n ∣ f - g) (hm : m < n) :
    coeff m f = coeff m g := by
  have := X_pow_dvd_iff.1 h m hm
  rw [map_sub] at this
  exact sub_eq_zero.1 this

theorem dvd_of_coeff_eq {f g : K⟦X⟧} {n : ℕ} (h : ∀ m < n, coeff m f = coeff m g) :
    (X : K⟦X⟧) ^ n ∣ f - g :=
  X_pow_dvd_iff.2 fun m hm => by rw [map_sub, h m hm, sub_self]

/-- An X-adic contraction on the series with constant coefficient `c` has exactly one fixed point
there. -/
theorem fixed (Φ : K⟦X⟧ → K⟦X⟧) (c : K)
    (h0 : ∀ f, constantCoeff f = c → constantCoeff (Φ f) = c)
    (hc : ∀ f g n, constantCoeff f = c → constantCoeff g = c →
      (X : K⟦X⟧) ^ n ∣ f - g → (X : K⟦X⟧) ^ (n+1) ∣ Φ f - Φ g) :
    ∃ f, constantCoeff f = c ∧ Φ f = f ∧
      ∀ g, constantCoeff g = c → Φ g = g → g = f := by
  let F : ℕ → K⟦X⟧ := fun k => Φ^[k] (C c)
  have hFs : ∀ k, F (k+1) = Φ (F k) := fun k => Function.iterate_succ_apply' Φ k (C c)
  have hF0 : ∀ k, constantCoeff (F k) = c := by
    intro k; induction k with
    | zero => simp [F]
    | succ k ih => rw [hFs]; exact h0 _ ih
  have hstep : ∀ k, (X : K⟦X⟧) ^ k ∣ F (k+1) - F k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have := hc _ _ k (hF0 (k+1)) (hF0 k) ih
      rw [hFs (k+1), hFs k]
      rwa [hFs k] at this
  have hmono : ∀ k j, (X : K⟦X⟧) ^ k ∣ F (k+j) - F k := by
    intro k j; induction j with
    | zero => simp
    | succ j ih =>
      have h2 := hstep (k+j)
      have h3 : (X : K⟦X⟧) ^ k ∣ (X : K⟦X⟧) ^ (k+j) := pow_dvd_pow _ (by omega)
      have := dvd_add (h3.trans h2) ih
      rw [show k + (j+1) = k + j + 1 by omega]
      simpa using this
  let f : K⟦X⟧ := mk fun n => coeff n (F (n+1))
  have hf : ∀ k, (X : K⟦X⟧) ^ k ∣ f - F k := by
    intro k
    apply dvd_of_coeff_eq
    intro m hm
    simp only [f, coeff_mk]
    have := hmono (m+1) (k - (m+1))
    rw [show m + 1 + (k - (m+1)) = k by omega] at this
    exact (coeff_eq_of_dvd this (by omega)).symm
  have hfc : constantCoeff f = c := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_eq_of_dvd (hf 1) (by omega),
      coeff_zero_eq_constantCoeff_apply, hF0]
  have hfix : Φ f = f := by
    apply eq_of_forall_dvd
    intro k
    have a := hc _ _ k hfc (hF0 k) (hf k)
    have b : (X : K⟦X⟧) ^ k ∣ Φ (F k) - f := by
      rw [← hFs]
      have h4 : (X : K⟦X⟧) ^ k ∣ f - F (k+1) := (pow_dvd_pow _ (by omega)).trans (hf (k+1))
      have := dvd_neg.2 h4
      simpa using this
    have := dvd_add ((pow_dvd_pow _ (by omega : k ≤ k+1)).trans a) b
    simpa using this
  refine ⟨f, hfc, hfix, fun g hg hgf => ?_⟩
  apply eq_of_forall_dvd
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    have := hc _ _ n hg hfc ih
    rwa [hgf, hfix] at this


end Fix

/-- The `n`-th factor of the parent's product. -/
def fac (A : ℤ⟦X⟧) (n : ℕ) : ℤ⟦X⟧ := (1 + X ^ n * A) * (1 + X ^ (n - 1) * Ring.inverse A)

/-- The quotient map modulo `X ^ k`. -/
abbrev π (k : ℕ) : ℤ⟦X⟧ →+* ℤ⟦X⟧ ⧸ Ideal.span {(X : ℤ⟦X⟧) ^ k} := Ideal.Quotient.mk _

theorem π_eq {k : ℕ} {f g : ℤ⟦X⟧} : π k f = π k g ↔ (X : ℤ⟦X⟧) ^ k ∣ f - g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem unitA {A : ℤ⟦X⟧} (h : constantCoeff A = 1) : A * Ring.inverse A = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr (by simp [h]))

theorem const_inv {A : ℤ⟦X⟧} (h : constantCoeff A = 1) : constantCoeff (Ring.inverse A) = 1 := by
  have := congrArg constantCoeff (unitA h)
  rwa [map_mul, h, one_mul, map_one] at this

theorem inv_sub {A A' : ℤ⟦X⟧} (h : constantCoeff A = 1) (h' : constantCoeff A' = 1) :
    Ring.inverse A - Ring.inverse A' = Ring.inverse A * Ring.inverse A' * (A' - A) := by
  linear_combination (-Ring.inverse A) * unitA h' + Ring.inverse A' * unitA h

theorem Icc_split (N : ℕ) (hN : 1 ≤ N) : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
  ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- The product over `n ∈ [2, N]`: modulo `X ^ (k + 1)` it only sees `A` modulo `X ^ k`. -/
theorem rest_congr {A A' : ℤ⟦X⟧} (h0 : constantCoeff A = 1) (h0' : constantCoeff A' = 1) {k : ℕ}
    (h : (X : ℤ⟦X⟧) ^ k ∣ A - A') (N : ℕ) :
    π (k + 1) (∏ n ∈ Finset.Icc 2 N, fac A n) = π (k + 1) (∏ n ∈ Finset.Icc 2 N, fac A' n) := by
  have hi : (X : ℤ⟦X⟧) ^ k ∣ Ring.inverse A - Ring.inverse A' := by
    rw [inv_sub h0 h0']
    exact Dvd.dvd.mul_left (by simpa using h.neg_right) _
  have hm : ∀ m, 1 ≤ m → ∀ F G : ℤ⟦X⟧, (X : ℤ⟦X⟧) ^ k ∣ F - G →
      π (k + 1) (X ^ m) * π (k + 1) F = π (k + 1) (X ^ m) * π (k + 1) G := by
    intro m hm F G hFG
    rw [← map_mul, ← map_mul]
    apply π_eq.2
    rw [← mul_sub]
    refine (pow_dvd_pow X (by omega : k + 1 ≤ m + k)).trans ?_
    rw [pow_add]; exact mul_dvd_mul_left _ hFG
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun n hn => ?_
  have hn := (Finset.mem_Icc.1 hn).1
  simp only [fac, map_mul, map_add, map_one]
  rw [hm n (by omega) A A' h, hm (n - 1) (by omega) _ _ hi]

/-- The equation in degree `r`, with `a(r)` put back on the right. -/
noncomputable def Φ (A : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  mk fun r => coeff r A + coeff r (∏ n ∈ Finset.Icc 1 (r + 1), fac A n) - (if r = 0 then 2 else 0)

theorem Φ_const (A : ℤ⟦X⟧) (h : constantCoeff A = 1) : constantCoeff (Φ A) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Φ, coeff_mk, zero_add, Finset.Icc_self,
    Finset.prod_singleton, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
  simp [fac, h, const_inv h]

theorem Φ_contract (A A' : ℤ⟦X⟧) (h0 : constantCoeff A = 1) (h0' : constantCoeff A' = 1) (k : ℕ)
    (h : (X : ℤ⟦X⟧) ^ k ∣ A - A') : (X : ℤ⟦X⟧) ^ (k + 1) ∣ Φ A - Φ A' := by
  apply dvd_of_coeff_eq
  intro r hr
  simp only [Φ, coeff_mk]
  rw [Icc_split (r + 1) (by omega), Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
  set I := Ring.inverse A
  set I' := Ring.inverse A'
  set S := (1 + X * A) * ∏ n ∈ Finset.Icc 2 (r + 1), fac A n
  set S' := (1 + X * A') * ∏ n ∈ Finset.Icc 2 (r + 1), fac A' n
  have e : fac A 1 * ∏ n ∈ Finset.Icc 2 (r + 1), fac A n = (1 + I) * S := by
    simp only [fac, S, I, pow_one, Nat.sub_self, pow_zero, one_mul]; ring
  have e' : fac A' 1 * ∏ n ∈ Finset.Icc 2 (r + 1), fac A' n = (1 + I') * S' := by
    simp only [fac, S', I', pow_one, Nat.sub_self, pow_zero, one_mul]; ring
  have hS : (X : ℤ⟦X⟧) ^ (k + 1) ∣ S - S' := by
    have hu : π (k + 1) (1 + X * A) = π (k + 1) (1 + X * A') := by
      apply π_eq.2
      rw [show 1 + X * A - (1 + X * A') = X * (A - A') by ring, pow_succ']
      exact mul_dvd_mul (dvd_refl X) h
    apply π_eq.1
    show π (k + 1) ((1 + X * A) * ∏ n ∈ Finset.Icc 2 (r + 1), fac A n) =
      π (k + 1) ((1 + X * A') * ∏ n ∈ Finset.Icc 2 (r + 1), fac A' n)
    rw [map_mul, map_mul, hu, rest_congr h0 h0' h (r + 1)]
  have hS0 : constantCoeff S' = 1 := by
    simp only [S', map_mul, map_add, map_one, map_prod]
    rw [Finset.prod_eq_one]
    · simp
    · intro n hn
      have := (Finset.mem_Icc.1 hn).1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      simp [fac, pow_succ]
  have hX : (X : ℤ⟦X⟧) ∣ 1 - I * I' * S' := by
    rw [X_dvd_iff]; simp [I, I', const_inv h0, const_inv h0', hS0]
  have key : (A + (1 + I) * S) - (A' + (1 + I') * S') =
      (1 + I) * (S - S') + (A - A') * (1 - I * I' * S') := by
    linear_combination S' * inv_sub h0 h0'
  have hd : (X : ℤ⟦X⟧) ^ (k + 1) ∣ (A + (1 + I) * S) - (A' + (1 + I') * S') := by
    rw [key]
    refine dvd_add (Dvd.dvd.mul_left hS _) ?_
    rw [pow_succ]; exact mul_dvd_mul h hX
  have := coeff_eq_of_dvd hd hr
  rw [map_add, map_add] at this
  rw [e, e']
  omega

/-- The parent's coefficient equations say exactly that `A` is a fixed point of `Φ`. -/
theorem sol_iff (A : ℤ⟦X⟧) :
    (∀ r : ℕ, (if r = 0 then (2 : ℤ) else 0) =
      coeff r (∏ n ∈ Finset.Icc 1 (r + 1), fac A n)) ↔ Φ A = A := by
  constructor
  · intro h
    ext r
    simp only [Φ, coeff_mk]
    have := h r; omega
  · intro h r
    have := congrArg (coeff r) h
    simp only [Φ, coeff_mk] at this
    omega

theorem exists_unique : ∃ A : ℤ⟦X⟧, constantCoeff A = 1 ∧ Φ A = A ∧
    ∀ B : ℤ⟦X⟧, constantCoeff B = 1 → Φ B = B → B = A :=
  fixed Φ 1 (fun f hf => Φ_const f hf) (fun f g n hf hg h => Φ_contract f g hf hg n h)

end A356508c2Claim

open A356508c2Claim in
theorem OMA.solution : type_of% @OMA.S_oeis_a356508_c2.main := by
  obtain ⟨A, hA0, hAf, huniq⟩ := exists_unique
  refine ⟨parent_main, ⟨A, hA0, (sol_iff A).2 hAf⟩, ?_⟩
  rintro B B' ⟨hB0, hB⟩ ⟨hB0', hB'⟩
  rw [huniq B hB0 ((sol_iff B).1 hB), huniq B' hB0' ((sol_iff B').1 hB')]
