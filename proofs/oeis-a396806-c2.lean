import OMAStatements.S_oeis_a396806_c2
import Mathlib

/-!
# A396806: the congruences mod 2, 3 and 6, and existence of the e.g.f.

Part (i), the mod 2 conjecture, is the proof file now on upstream main for oeis-a396806, copied
with namespaces renamed (namespace `Hanna806P`). Its credits, as recorded in that file:
@Volkopat (original proof), @MMexicann, @matteson and @AbelCz (earlier shortenings),
@StarrySky123123 (finite coefficient congruence via differentiation); its source lines name
PRs #28365 and #132528.
Sequence and conjectures: Paul D. Hanna, https://oeis.org/A396806.

Parts (ii) to (iv) are in namespace `Hanna806c2`. It repeats the congruence framework of that
proof with the modulus as a parameter: `same m n f g` says the jets n!*[x^n] of f and g up to
order n are integers congruent mod m (equal when m = 0), and `compose` carries it through
substitution. Mod 3, the jets of G(x*e^x) are `T g n = Sum_k C(n,k) k^(n-k) g(k)`; by Lucas'
theorem `T` fixes the jets at 3m and maps the jets at 3m+1 by the binomial transform (`T1`, `T2`),
and the cube of that transform is multiplication by e^(3x), the identity mod 3 (`B3`). Hence the
jets of exp(F^6), F = x*e^x, are 1 mod 3 away from the indices 3m+2, so X*exp(F^6) agrees with F
mod 3 (`stepF`), and induction gives a(n) = n mod 3 (`mod3`). The existence (`existence`) takes
the iterates of B -> X*exp(B^6) from 0 with m = 0.
-/

namespace Hanna806P

open PowerSeries

abbrev S := PowerSeries ℚ
noncomputable def jet (f : S) (n : ℕ) := (n.factorial : ℚ) * coeff n f

def congruent (x y : ℚ) := ∃ a b : ℤ, x = (a : ℚ) ∧ y = (b : ℚ) ∧ a ≡ b [ZMOD 2]
def same (n : ℕ) (f g : S) := ∀ i ≤ n, congruent (jet f i) (jet g i)

lemma congruent.mul {x y u v : ℚ} (h : congruent x y) (k : congruent u v) :
    congruent (x*u) (y*v) := by
  obtain ⟨a,b,rfl,rfl,hab⟩ := h
  obtain ⟨c,d,rfl,rfl,hcd⟩ := k
  exact ⟨a*c,b*d, by push_cast; rfl, by push_cast; rfl, hab.mul hcd⟩

lemma congruent.sum (s : Finset ℕ) (f g : ℕ → ℚ)
    (h : ∀ i ∈ s, congruent (f i) (g i)) :
    congruent (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  choose! a b ha hb hh using h
  exact ⟨∑ i ∈ s, a i, ∑ i ∈ s, b i, by rw [Int.cast_sum]; exact Finset.sum_congr rfl ha,
    by rw [Int.cast_sum]; exact Finset.sum_congr rfl hb, Int.ModEq.sum hh⟩

lemma same.trans {n : ℕ} {f g h : S} (u : same n f g) (v : same n g h) : same n f h := by
  intro i hi
  obtain ⟨a,b,ha,hb,hab⟩ := u i hi
  obtain ⟨c,d,hc,hd,hcd⟩ := v i hi
  have he : b = c := by exact_mod_cast hb.symm.trans hc
  subst c
  exact ⟨a,d,ha,hd,hab.trans hcd⟩

lemma jet_deriv (f : S) (n : ℕ) : jet (derivative ℚ f) n = jet f (n+1) := by
  unfold jet
  rw [coeff_derivative,Nat.factorial_succ]
  push_cast
  ring

lemma jet_mul (f g : S) (n : ℕ) : jet (f*g) n =
    ∑ j ∈ Finset.range (n+1), (n.choose j : ℚ) * jet f j * jet g (n-j) := by
  unfold jet
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.cast_choose ℚ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  field_simp

lemma same.mul {n : ℕ} {a b f g : S} (h : same n a b) (k : same n f g) :
    same n (a*f) (b*g) := by
  intro i hi
  rw [jet_mul,jet_mul]
  apply congruent.sum
  intro j hj
  have hz : congruent (i.choose j : ℚ) (i.choose j : ℚ) :=
    ⟨i.choose j, i.choose j, by simp, by simp, Int.ModEq.refl _⟩
  rw [Finset.mem_range] at hj
  exact (hz.mul (h j (by omega))).mul (k _ (by omega))

lemma same.deriv {n : ℕ} {a b : S} (h : same (n+1) a b) :
    same n (derivative ℚ a) (derivative ℚ b) := by
  intro j hj
  rw [jet_deriv,jet_deriv]
  exact h _ (by omega)

lemma coeff0 (f g : S) (hg : constantCoeff g = 0) : coeff 0 (subst g f) = coeff 0 f := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hg), finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [coeff_zero_eq_constantCoeff_apply, map_pow, hg, hd]

/-- Congruence through order n is preserved by substitution. The chain rule
reduces this to the product formula one order lower. -/
lemma compose {n : ℕ} {a b f g : S} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (h : same n a b) (k : same n f g) :
    same n (subst a f) (subst b g) := by
  induction n generalizing a b f g with
  | zero =>
    intro j hj
    have hh := k 0 le_rfl
    rw [show j = 0 by omega, jet, jet, coeff0 _ _ ha, coeff0 _ _ hb]
    exact hh
  | succ n ih =>
    intro j hj
    cases j with
    | zero =>
      rw [jet,jet,coeff0 _ _ ha,coeff0 _ _ hb]
      exact k 0 (by omega)
    | succ j =>
      rw [← jet_deriv, ← jet_deriv, derivative_subst (HasSubst.of_constantCoeff_zero ha),
        derivative_subst (HasSubst.of_constantCoeff_zero hb)]
      exact ((ih ha hb (fun i hi => h i (by omega)) k.deriv).mul h.deriv) j (by omega)

noncomputable def F : S := X * exp ℚ

lemma F_zero : constantCoeff F = 0 := by simp [F]

lemma F_coeff (n : ℕ) : coeff n F = (n : ℚ) / n.factorial := by
  cases n with
  | zero => simp [F]
  | succ n =>
    rw [F, coeff_succ_X_mul, coeff_exp,Algebra.algebraMap_self_apply,Nat.factorial_succ]
    push_cast
    field_simp

lemma F_jet (n : ℕ) : jet F n = (n : ℚ) := by
  rw [jet,F_coeff]
  field_simp

lemma double_coeff (n : ℕ) : jet (subst F F) n =
    ((∑ k ∈ Finset.range (n+1), (k : ℤ) * (n.choose k : ℤ) * (k : ℤ)^(n-k) : ℤ) : ℚ) := by
  rw [jet, coeff_subst' (HasSubst.of_constantCoeff_zero F_zero),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1)) ?_,
    Finset.mul_sum, Int.cast_sum]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [F_coeff, F, mul_pow, coeff_X_pow_mul', if_pos hkn, exp_pow_eq_rescale_exp,
      coeff_rescale, coeff_exp, Algebra.algebraMap_self_apply, smul_eq_mul]
    push_cast
    rw [Nat.cast_choose ℚ hkn]
    field_simp
  · intro k hk
    by_contra h
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at h
    exact hk (by dsimp only; rw [F,mul_pow,coeff_X_pow_mul',if_neg (by omega),smul_zero])

lemma sum_mul_choose (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), k * Nat.choose n k = n * 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, zero_mul, add_zero]
  have h (k : ℕ) : (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k := by
    rw [Nat.mul_comm (k + 1), ← Nat.add_one_mul_choose_eq]
  simp_rw [h, ← Finset.mul_sum, Nat.sum_range_choose]

lemma involution (n : ℕ) : same n (subst F F) X := by
  intro i _
  rw [double_coeff]
  refine ⟨_,if i=1 then 1 else 0, rfl, ?_, ?_⟩
  · by_cases h : i=1 <;> simp [jet,coeff_X,h]
  have hp : ∀ k e : ℕ, (k : ℤ) * (k : ℤ)^e ≡ (k : ℤ) [ZMOD 2] := by
    intro k e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, ← mul_assoc]
      apply (ih.mul_right (k : ℤ)).trans
      unfold Int.ModEq
      rw [Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one (k:ℤ) with h|h <;> simp [h]
  apply Int.ModEq.trans (b := ((∑ k ∈ Finset.range (i+1), k * i.choose k : ℕ) : ℤ))
  · rw [Nat.cast_sum]
    apply Int.ModEq.sum
    intro k _
    rw [mul_right_comm, Nat.cast_mul]
    exact (hp k _).mul_right _
  rcases i with _|_|m
  · simp
  · simp [Finset.sum_range_succ]
  rw [sum_mul_choose _ (by omega), if_neg (by omega)]
  have h2 : 2 ∣ (m+2)*2^(m+2-1) :=
    dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  exact Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast h2)

end Hanna806P

open PowerSeries Hanna806P in
theorem Hanna806P.parent_main :
    ∀ (a : ℕ → ℤ) (A : PowerSeries ℚ),
      A = PowerSeries.mk (fun n => (a n : ℚ) / (Nat.factorial n : ℚ)) →
      a 0 = 0 →
      A = PowerSeries.X *
        PowerSeries.subst
          (PowerSeries.subst A (PowerSeries.subst A (PowerSeries.subst A
            (PowerSeries.subst A (PowerSeries.subst A A)))))
          (PowerSeries.exp ℚ) →
      ∀ n : ℕ, 1 ≤ n → (Odd (a n) ↔ Odd n) := by
  intro a A hA ha0 hEq
  have ht (n : ℕ) : jet A n = (a n : ℚ) := by
    rw [jet,hA,coeff_mk]
    field_simp
  have h0 : constantCoeff A = 0 := by
    rw [← coeff_zero_eq_constantCoeff, hA, coeff_mk, ha0]
    simp
  have hZ (k : ℕ) : constantCoeff ((subst A)^[k] A) = 0 := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← coeff_zero_eq_constantCoeff, coeff0 _ _ h0,
        coeff_zero_eq_constantCoeff, ih]
  have induction_step (n : ℕ) : same n A F := by
    induction n with
    | zero =>
      intro i hi
      rw [show i=0 by omega, ht, F_jet, ha0]
      exact ⟨0,0,by simp,by simp,Int.ModEq.refl _⟩
    | succ n ih =>
      have even {G : S} (h : same n G F) : same n (subst A G) X :=
        (compose h0 F_zero ih h).trans (involution n)
      have odd {G : S} (h : same n G X) : same n (subst A G) F := by
        simpa only [subst_X (HasSubst.of_constantCoeff_zero F_zero)]
          using compose h0 F_zero ih h
      have h6 : same n ((subst A)^[5] A) X := even (odd (even (odd (even ih))))
      have e : same n (exp ℚ) (exp ℚ) := by
        intro k _
        have he : jet (exp ℚ) k = 1 := by rw [jet,coeff_exp,Algebra.algebraMap_self_apply]; field_simp
        rw [he]
        exact ⟨1,1,by simp,by simp,Int.ModEq.refl _⟩
      have hE := compose (hZ 5) constantCoeff_X h6 e
      rw [X_subst] at hE
      intro j hj
      rcases j with _|j
      · exact ih 0 (by omega)
      have hx : A = X * subst ((subst A)^[5] A) (exp ℚ) := hEq
      have aux (g : S) : jet (X*g) (j+1) = ((j+1 : ℕ) : ℚ) * jet g j := by
        rw [jet,coeff_succ_X_mul,jet,Nat.factorial_succ,Nat.cast_mul,mul_assoc]
      rw [hx,F,aux,aux]
      have hn : congruent ((j+1 : ℕ) : ℚ) ((j+1 : ℕ) : ℚ) :=
        ⟨j+1,j+1,by simp,by simp,Int.ModEq.refl _⟩
      exact hn.mul (hE j (by omega))
  intro n _
  have h := induction_step n n le_rfl
  rw [ht, F_jet] at h
  obtain ⟨u,v,hu,hv,huv⟩ := h
  have ha : a n = u := by exact_mod_cast hu
  have hb : (n : ℤ) = v := by exact_mod_cast hv
  rw [Int.odd_iff,Nat.odd_iff]
  unfold Int.ModEq at huv
  omega


namespace Hanna806c2

open PowerSeries

abbrev S := PowerSeries ℚ
noncomputable def jet (f : S) (n : ℕ) := (n.factorial : ℚ) * coeff n f

def cg (m : ℤ) (x y : ℚ) := ∃ a b : ℤ, x = (a : ℚ) ∧ y = (b : ℚ) ∧ a ≡ b [ZMOD m]
def same (m : ℤ) (n : ℕ) (f g : S) := ∀ i ≤ n, cg m (jet f i) (jet g i)

lemma cg.mul {m : ℤ} {x y u v : ℚ} (h : cg m x y) (k : cg m u v) :
    cg m (x*u) (y*v) := by
  obtain ⟨a,b,rfl,rfl,hab⟩ := h
  obtain ⟨c,d,rfl,rfl,hcd⟩ := k
  exact ⟨a*c,b*d, by push_cast; rfl, by push_cast; rfl, hab.mul hcd⟩

lemma cg.sum {m : ℤ} (s : Finset ℕ) (f g : ℕ → ℚ)
    (h : ∀ i ∈ s, cg m (f i) (g i)) :
    cg m (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  choose! a b ha hb hh using h
  exact ⟨∑ i ∈ s, a i, ∑ i ∈ s, b i, by rw [Int.cast_sum]; exact Finset.sum_congr rfl ha,
    by rw [Int.cast_sum]; exact Finset.sum_congr rfl hb, Int.ModEq.sum hh⟩

lemma same.trans {m : ℤ} {n : ℕ} {f g h : S} (u : same m n f g) (v : same m n g h) :
    same m n f h := by
  intro i hi
  obtain ⟨a,b,ha,hb,hab⟩ := u i hi
  obtain ⟨c,d,hc,hd,hcd⟩ := v i hi
  have he : b = c := by exact_mod_cast hb.symm.trans hc
  subst c
  exact ⟨a,d,ha,hd,hab.trans hcd⟩

lemma same.mono {m : ℤ} {n n' : ℕ} {f g : S} (u : same m n f g) (h : n' ≤ n) :
    same m n' f g := fun i hi => u i (by omega)

lemma jet_deriv (f : S) (n : ℕ) : jet (derivative ℚ f) n = jet f (n+1) := by
  unfold jet
  rw [coeff_derivative,Nat.factorial_succ]
  push_cast
  ring

lemma jet_mul (f g : S) (n : ℕ) : jet (f*g) n =
    ∑ j ∈ Finset.range (n+1), (n.choose j : ℚ) * jet f j * jet g (n-j) := by
  unfold jet
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.cast_choose ℚ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  field_simp

lemma same.mul {m : ℤ} {n : ℕ} {a b f g : S} (h : same m n a b) (k : same m n f g) :
    same m n (a*f) (b*g) := by
  intro i hi
  rw [jet_mul,jet_mul]
  apply cg.sum
  intro j hj
  have hz : cg m (i.choose j : ℚ) (i.choose j : ℚ) :=
    ⟨i.choose j, i.choose j, by simp, by simp, Int.ModEq.refl _⟩
  rw [Finset.mem_range] at hj
  exact (hz.mul (h j (by omega))).mul (k _ (by omega))

lemma same.deriv {m : ℤ} {n : ℕ} {a b : S} (h : same m (n+1) a b) :
    same m n (derivative ℚ a) (derivative ℚ b) := by
  intro j hj
  rw [jet_deriv,jet_deriv]
  exact h _ (by omega)

lemma coeff0 (f g : S) (hg : constantCoeff g = 0) : coeff 0 (subst g f) = coeff 0 f := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hg), finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [coeff_zero_eq_constantCoeff_apply, map_pow, hg, hd]

lemma compose {m : ℤ} {n : ℕ} {a b f g : S} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (h : same m n a b) (k : same m n f g) :
    same m n (subst a f) (subst b g) := by
  induction n generalizing a b f g with
  | zero =>
    intro j hj
    have hh := k 0 le_rfl
    rw [show j = 0 by omega, jet, jet, coeff0 _ _ ha, coeff0 _ _ hb]
    exact hh
  | succ n ih =>
    intro j hj
    cases j with
    | zero =>
      rw [jet,jet,coeff0 _ _ ha,coeff0 _ _ hb]
      exact k 0 (by omega)
    | succ j =>
      rw [← jet_deriv, ← jet_deriv, derivative_subst (HasSubst.of_constantCoeff_zero ha),
        derivative_subst (HasSubst.of_constantCoeff_zero hb)]
      exact ((ih ha hb (fun i hi => h i (by omega)) k.deriv).mul h.deriv) j (by omega)

lemma iter_zero {B : S} (h0 : constantCoeff B = 0) (k : ℕ) :
    constantCoeff ((subst B)^[k] B) = 0 := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← coeff_zero_eq_constantCoeff, coeff0 _ _ h0,
      coeff_zero_eq_constantCoeff, ih]

/-- The right side of the functional equation. -/
noncomputable def step (B : S) : S := X * subst ((subst B)^[5] B) (exp ℚ)

lemma step_zero (B : S) : constantCoeff (step B) = 0 := by simp [step]

lemma same_exp (m : ℤ) (n : ℕ) : same m n (exp ℚ) (exp ℚ) := by
  intro k _
  have he : jet (exp ℚ) k = 1 := by
    rw [jet,coeff_exp,Algebra.algebraMap_self_apply]; field_simp
  rw [he]
  exact ⟨1,1,by simp,by simp,Int.ModEq.refl _⟩

lemma jet_X_mul (g : S) (j : ℕ) : jet (X*g) (j+1) = ((j+1 : ℕ) : ℚ) * jet g j := by
  rw [jet,coeff_succ_X_mul,jet,Nat.factorial_succ,Nat.cast_mul,mul_assoc]

lemma jet_X_mul_zero (g : S) : jet (X*g) 0 = 0 := by simp [jet]

lemma same_iter {m : ℤ} {n : ℕ} {B C : S} (hB : constantCoeff B = 0)
    (hC : constantCoeff C = 0) (h : same m n B C) (k : ℕ) :
    same m n ((subst B)^[k] B) ((subst C)^[k] C) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact compose hB hC h ih

lemma same_step {m : ℤ} {n : ℕ} {B C : S} (hB : constantCoeff B = 0)
    (hC : constantCoeff C = 0) (h : same m n B C) :
    same m (n+1) (step B) (step C) := by
  have hE := compose (iter_zero hB 5) (iter_zero hC 5) (same_iter hB hC h 5) (same_exp m n)
  intro j hj
  rcases j with _|j
  · rw [step, step, jet_X_mul_zero, jet_X_mul_zero]
    exact ⟨0,0,by simp,by simp,Int.ModEq.refl _⟩
  rw [step, step, jet_X_mul, jet_X_mul]
  have hn : cg m ((j+1 : ℕ) : ℚ) ((j+1 : ℕ) : ℚ) :=
    ⟨j+1,j+1,by simp,by simp,Int.ModEq.refl _⟩
  exact hn.mul (hE j (by omega))

noncomputable def F : S := X * exp ℚ

lemma F_zero : constantCoeff F = 0 := by simp [F]

lemma F_coeff (n : ℕ) : coeff n F = (n : ℚ) / n.factorial := by
  cases n with
  | zero => simp [F]
  | succ n =>
    rw [F, coeff_succ_X_mul, coeff_exp,Algebra.algebraMap_self_apply,Nat.factorial_succ]
    push_cast
    field_simp

lemma F_jet (n : ℕ) : jet F n = (n : ℚ) := by
  rw [jet,F_coeff]
  field_simp

lemma jet_substF (G : S) (n : ℕ) : jet (subst F G) n =
    ∑ k ∈ Finset.range (n+1), (n.choose k : ℚ) * (k : ℚ)^(n-k) * jet G k := by
  rw [jet, coeff_subst' (HasSubst.of_constantCoeff_zero F_zero),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1)) ?_, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [F, mul_pow, coeff_X_pow_mul', if_pos hkn, exp_pow_eq_rescale_exp,
      coeff_rescale, coeff_exp, Algebra.algebraMap_self_apply, smul_eq_mul, jet]
    rw [Nat.cast_choose ℚ hkn]
    have h1 : ((n-k).factorial : ℚ) ≠ 0 := by positivity
    have h2 : (k.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · intro k hk
    by_contra h
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at h
    exact hk (by dsimp only; rw [F,mul_pow,coeff_X_pow_mul',if_neg (by omega),smul_zero])

/-- The jets of `G ∘ F` in terms of the jets of `G`. -/
def T (g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n+1), (n.choose k : ℤ) * (k : ℤ)^(n-k) * g k

lemma jet_substF_T (G : S) (g : ℕ → ℤ) (h : ∀ k, jet G k = g k) (n : ℕ) :
    jet (subst F G) n = T g n := by
  rw [jet_substF, T]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by rw [h]

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

lemma choose_mod3 (a b : ℕ) (r s : ℕ) (hr : r < 3) (hs : s < 3) :
    ((3*a+r).choose (3*b+s) : ℤ) ≡ (r.choose s : ℤ) * (a.choose b : ℤ) [ZMOD 3] := by
  have := Choose.choose_modEq_choose_mod_mul_choose_div (n := 3*a+r) (k := 3*b+s) (p := 3)
  have e1 : (3*a+r) % 3 = r := by omega
  have e2 : (3*b+s) % 3 = s := by omega
  have e3 : (3*a+r) / 3 = a := by omega
  have e4 : (3*b+s) / 3 = b := by omega
  rw [e1,e2,e3,e4] at this
  exact_mod_cast this

lemma three_dvd_pow (j e : ℕ) (he : 1 ≤ e) : (3 : ℤ) ∣ ((3*j : ℕ) : ℤ)^e := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [pow_succ]
  exact Dvd.dvd.mul_left (by push_cast; exact dvd_mul_right 3 _) _

lemma T1 (g : ℕ → ℤ) (m : ℕ) : T g (3*m) ≡ g (3*m) [ZMOD 3] := by
  rw [T, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul]
  conv_rhs => rw [← zero_add (g (3*m))]
  refine Int.ModEq.add ?_ (Int.ModEq.refl _)
  have : ∑ k ∈ Finset.range (3*m), ((3*m).choose k : ℤ) * (k : ℤ)^(3*m-k) * g k ≡
      ∑ k ∈ Finset.range (3*m), (0 : ℤ) [ZMOD 3] := by
    apply Int.ModEq.sum
    intro k hk
    rw [Finset.mem_range] at hk
    apply Int.modEq_zero_iff_dvd.mpr
    obtain ⟨j, s, hs, rfl⟩ : ∃ j s, s < 3 ∧ k = 3*j+s := ⟨k/3, k%3, Nat.mod_lt _ (by norm_num), by omega⟩
    obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    · apply Dvd.dvd.mul_right
      apply Dvd.dvd.mul_left
      simpa using three_dvd_pow j (3*m - (3*j+0)) (by omega)
    all_goals
      apply Dvd.dvd.mul_right
      apply Dvd.dvd.mul_right
      have := choose_mod3 m j 0 _ (by norm_num) hs
      simp at this
      exact Int.modEq_zero_iff_dvd.mp this
  simpa using this

lemma sum3 (f : ℕ → ℤ) (M : ℕ) : ∑ k ∈ Finset.range (3*M), f k =
    ∑ j ∈ Finset.range M, (f (3*j) + f (3*j+1) + f (3*j+2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 3*(M+1) = 3*M+2+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, show 3*M+2 = 3*M+1+1 by ring, Finset.sum_range_succ, ih]
    ring

lemma T2 (g : ℕ → ℤ) (m : ℕ) : T g (3*m+1) ≡
    ∑ j ∈ Finset.range (m+1), (m.choose j : ℤ) * g (3*j+1) [ZMOD 3] := by
  have hT : T g (3*m+1) = ∑ k ∈ Finset.range (3*(m+1)),
      ((3*m+1).choose k : ℤ) * (k : ℤ)^(3*m+1-k) * g k := by
    rw [T, show 3*(m+1) = (3*m+1+1)+1 by ring, Finset.sum_range_succ _ (3*m+1+1),
      Nat.choose_eq_zero_of_lt (by omega : 3*m+1 < 3*m+1+1)]
    simp
  rw [hT, sum3]
  apply Int.ModEq.sum
  intro j hj
  rw [Finset.mem_range] at hj
  have h0 : ((3*m+1).choose (3*j) : ℤ) * ((3*j : ℕ) : ℤ)^(3*m+1-3*j) * g (3*j) ≡ 0 [ZMOD 3] := by
    apply Int.modEq_zero_iff_dvd.mpr
    apply Dvd.dvd.mul_right
    apply Dvd.dvd.mul_left
    exact three_dvd_pow j _ (by omega)
  have h2 : ((3*m+1).choose (3*j+2) : ℤ) * ((3*j+2 : ℕ) : ℤ)^(3*m+1-(3*j+2)) * g (3*j+2)
      ≡ 0 [ZMOD 3] := by
    apply Int.modEq_zero_iff_dvd.mpr
    apply Dvd.dvd.mul_right
    apply Dvd.dvd.mul_right
    have := choose_mod3 m j 1 2 (by norm_num) (by norm_num)
    simp at this
    exact Int.modEq_zero_iff_dvd.mp this
  have h1 : ((3*m+1).choose (3*j+1) : ℤ) * ((3*j+1 : ℕ) : ℤ)^(3*m+1-(3*j+1)) * g (3*j+1)
      ≡ (m.choose j : ℤ) * g (3*j+1) [ZMOD 3] := by
    have hc := choose_mod3 m j 1 1 (by norm_num) (by norm_num)
    simp only [Nat.choose_self, Nat.cast_one, one_mul] at hc
    have hp : ((3*j+1 : ℕ) : ℤ)^(3*m+1-(3*j+1)) ≡ 1 [ZMOD 3] := by
      have : ((3*j+1 : ℕ) : ℤ) ≡ 1 [ZMOD 3] := by
        push_cast; exact (Int.modEq_iff_dvd.mpr ⟨-j, by ring⟩)
      simpa using this.pow (3*m+1-(3*j+1))
    simpa using (hc.mul hp).mul_right (g (3*j+1))
  have := (h0.add h1).add h2
  push_cast at this ⊢
  simpa using this

/-- The binomial transform. -/
def B1 (g : ℕ → ℤ) (m : ℕ) : ℤ := ∑ j ∈ Finset.range (m+1), (m.choose j : ℤ) * g j

lemma B1_cong {u v : ℕ → ℤ} (h : ∀ j, u j ≡ v j [ZMOD 3]) (m : ℕ) : B1 u m ≡ B1 v m [ZMOD 3] :=
  Int.ModEq.sum fun j _ => (h j).mul_left _

noncomputable def ser (g : ℕ → ℤ) : S := PowerSeries.mk fun j => (g j : ℚ) / j.factorial

lemma jet_ser (g : ℕ → ℤ) (j : ℕ) : jet (ser g) j = g j := by
  rw [jet, ser, coeff_mk]; field_simp

lemma jet_exp (k : ℕ) : jet (exp ℚ) k = 1 := by
  rw [jet,coeff_exp,Algebra.algebraMap_self_apply]; field_simp

lemma eq_of_jet {f g : S} (h : ∀ n, jet f n = jet g n) : f = g := by
  ext n
  have := h n
  rw [jet, jet] at this
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  exact mul_left_cancel₀ this (h n)

lemma ser_B1 (g : ℕ → ℤ) : ser (B1 g) = ser g * exp ℚ := by
  apply eq_of_jet
  intro m
  rw [jet_ser, jet_mul, B1]
  push_cast
  exact Finset.sum_congr rfl fun j _ => by rw [jet_ser, jet_exp, mul_one]

lemma B3 (g : ℕ → ℤ) (m : ℕ) : B1 (B1 (B1 g)) m ≡ g m [ZMOD 3] := by
  have hs : ser (B1 (B1 (B1 g))) = ser g * rescale (3 : ℚ) (exp ℚ) := by
    rw [ser_B1, ser_B1, ser_B1, show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num,
      ← exp_pow_eq_rescale_exp]
    ring
  have hj : (B1 (B1 (B1 g)) m : ℚ) =
      ((∑ j ∈ Finset.range (m+1), (m.choose j : ℤ) * g j * 3^(m-j) : ℤ) : ℚ) := by
    rw [← jet_ser, hs, jet_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [jet_ser, jet, coeff_rescale, coeff_exp, Algebra.algebraMap_self_apply]
    field_simp
  have hj' := (Int.cast_inj (α := ℚ)).mp hj
  rw [hj', Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_one]
  conv_rhs => rw [← zero_add (g m)]
  refine Int.ModEq.add ?_ (Int.ModEq.refl _)
  have : ∑ j ∈ Finset.range m, (m.choose j : ℤ) * g j * 3^(m-j) ≡
      ∑ j ∈ Finset.range m, (0 : ℤ) [ZMOD 3] := by
    apply Int.ModEq.sum
    intro j hj
    rw [Finset.mem_range] at hj
    apply Int.modEq_zero_iff_dvd.mpr
    apply Dvd.dvd.mul_left
    exact dvd_pow_self 3 (by omega)
  simpa using this

lemma T3 (g : ℕ → ℤ) (n : ℕ) (hn : n % 3 ≠ 2) : T (T (T g)) n ≡ g n [ZMOD 3] := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 3*m ∨ n = 3*m+1 := ⟨n/3, by omega⟩
  · exact ((T1 _ m).trans (T1 _ m)).trans (T1 _ m)
  · have step1 : ∀ (h : ℕ → ℤ) (i : ℕ), T h (3*i+1) ≡ B1 (fun j => h (3*j+1)) i [ZMOD 3] :=
      fun h i => T2 h i
    refine (step1 _ m).trans ?_
    refine (B1_cong (fun j => step1 _ j) m).trans ?_
    refine (B1_cong (fun j => B1_cong (fun i => step1 _ i) j) m).trans ?_
    exact B3 (fun j => g (3*j+1)) m

lemma iterF (k : ℕ) (G : S) : subst ((subst F)^[k] F) G = (subst F)^[k+1] G := by
  induction k generalizing G with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero (iter_zero F_zero k))
        (HasSubst.of_constantCoeff_zero F_zero), ih, ← Function.iterate_succ_apply' (subst F)]

lemma jet_iter (G : S) (g : ℕ → ℤ) (h : ∀ j, jet G j = g j) (k n : ℕ) :
    jet ((subst F)^[k] G) n = (T^[k] g) n := by
  induction k generalizing n with
  | zero => exact h n
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact jet_substF_T _ _ ih n

lemma T6 (n : ℕ) (hn : n % 3 ≠ 2) : (T^[6] (fun _ => (1 : ℤ))) n ≡ 1 [ZMOD 3] := by
  have e : (T^[6] (fun _ => (1 : ℤ))) = T (T (T (T (T (T (fun _ => (1 : ℤ))))))) := rfl
  rw [e]
  exact (T3 _ n hn).trans (T3 _ n hn)

lemma stepF (N : ℕ) : same 3 N (step F) F := by
  intro j _
  rcases j with _|j
  · rw [step, jet_X_mul_zero, F_jet]
    exact ⟨0,0,by simp,by simp,Int.ModEq.refl _⟩
  rw [step, jet_X_mul, iterF, jet_iter _ (fun _ => 1) (fun k => by rw [jet_exp]; simp), F_jet]
  refine ⟨(j+1 : ℕ) * (T^[6] (fun _ => (1 : ℤ))) j, (j+1 : ℕ), by push_cast; ring,
    by push_cast; ring, ?_⟩
  by_cases hj : j % 3 = 2
  · have h3 : ((j+1 : ℕ) : ℤ) ≡ 0 [ZMOD 3] := by
      apply Int.modEq_zero_iff_dvd.mpr
      exact ⟨(j/3+1 : ℕ), by push_cast; omega⟩
    calc ((j+1 : ℕ) : ℤ) * (T^[6] (fun _ => (1 : ℤ))) j ≡ 0 * (T^[6] (fun _ => (1 : ℤ))) j
          [ZMOD 3] := h3.mul_right _
      _ = 0 := by ring
      _ ≡ ((j+1 : ℕ) : ℤ) [ZMOD 3] := h3.symm
  · simpa using (T6 j hj).mul_left ((j+1 : ℕ) : ℤ)

lemma mod3 (a : ℕ → ℤ) (A : PowerSeries ℚ)
    (hA : A = PowerSeries.mk (fun n => (a n : ℚ) / (Nat.factorial n : ℚ)))
    (ha0 : a 0 = 0)
    (hEq : A = PowerSeries.X *
        PowerSeries.subst
          (PowerSeries.subst A (PowerSeries.subst A (PowerSeries.subst A
            (PowerSeries.subst A (PowerSeries.subst A A)))))
          (PowerSeries.exp ℚ)) :
    ∀ n : ℕ, 1 ≤ n → a n % 3 = (n : ℤ) % 3 := by
  have ht (n : ℕ) : jet A n = (a n : ℚ) := by
    rw [jet,hA,coeff_mk]
    field_simp
  have h0 : constantCoeff A = 0 := by
    rw [← coeff_zero_eq_constantCoeff, hA, coeff_mk, ha0]
    simp
  have hs : step A = A := hEq.symm
  have key (n : ℕ) : same 3 n A F := by
    induction n with
    | zero =>
      intro i hi
      rw [show i=0 by omega, ht, F_jet, ha0]
      exact ⟨0,0,by simp,by simp,Int.ModEq.refl _⟩
    | succ n ih =>
      have := (same_step h0 F_zero ih).trans (stepF (n+1))
      rwa [hs] at this
  intro n _
  obtain ⟨u,v,hu,hv,huv⟩ := key n n le_rfl
  rw [ht] at hu
  rw [F_jet] at hv
  have ha : a n = u := by exact_mod_cast hu
  have hb : (n : ℤ) = v := by exact_mod_cast hv
  rw [ha, hb]
  exact huv

lemma same.left {m : ℤ} {n : ℕ} {f g : S} (u : same m n f g) : same m n f f := by
  intro i hi
  obtain ⟨a,_,ha,_,_⟩ := u i hi
  exact ⟨a,a,ha,ha,Int.ModEq.refl _⟩

/-- Successive approximations to the solution. -/
noncomputable def seq : ℕ → S
  | 0 => 0
  | k+1 => step (seq k)

lemma seq_zero (k : ℕ) : constantCoeff (seq k) = 0 := by
  cases k with
  | zero => simp [seq]
  | succ k => exact step_zero _

lemma chain1 (k : ℕ) : same 0 k (seq k) (seq (k+1)) := by
  induction k with
  | zero =>
    intro i hi
    rw [show i = 0 by omega]
    have h1 : jet (seq 0) 0 = 0 := by simp [seq, jet]
    have h2 : jet (seq 1) 0 = 0 := by
      rw [show seq 1 = X * _ from rfl, jet_X_mul_zero]
    rw [h1, h2]
    exact ⟨0,0,by simp,by simp,Int.ModEq.refl _⟩
  | succ k ih => exact same_step (seq_zero k) (seq_zero (k+1)) ih

lemma chain (n k : ℕ) (h : n ≤ k) : same 0 n (seq n) (seq k) := by
  induction k, h using Nat.le_induction with
  | base => exact (chain1 n).left
  | succ k hk ih => exact ih.trans ((chain1 k).mono hk)

lemma existence : ∃ (a : ℕ → ℤ) (A : PowerSeries ℚ),
      A = PowerSeries.mk (fun n => (a n : ℚ) / (Nat.factorial n : ℚ)) ∧
      a 0 = 0 ∧
      A = PowerSeries.X *
        PowerSeries.subst
          (PowerSeries.subst A (PowerSeries.subst A (PowerSeries.subst A
            (PowerSeries.subst A (PowerSeries.subst A A)))))
          (PowerSeries.exp ℚ) := by
  obtain ⟨A, hAdef⟩ : ∃ A : S, A = PowerSeries.mk fun i => coeff i (seq i) := ⟨_, rfl⟩
  have jA (i : ℕ) : jet A i = jet (seq i) i := by simp [hAdef, jet, coeff_mk]
  have sA (n : ℕ) : same 0 n A (seq n) := by
    intro i hi
    rw [jA]
    exact chain i n hi i le_rfl
  have hA0 : constantCoeff A = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hAdef, coeff_mk]
    simp [seq]
  have hfix : A = step A := by
    apply eq_of_jet
    intro n
    rcases n with _|j
    · rw [step, jet_X_mul_zero, jA]
      simp [seq, jet]
    obtain ⟨u,v,hu,hv,huv⟩ := same_step hA0 (seq_zero j) (sA j) (j+1) le_rfl
    have huv' : u = v := by
      unfold Int.ModEq at huv
      simpa using huv
    rw [hu, jA]
    exact hv.trans (by rw [huv'])
  have hint (i : ℕ) : ∃ z : ℤ, jet A i = z := by
    obtain ⟨u,_,hu,_,_⟩ := sA i i le_rfl
    exact ⟨u, hu⟩
  choose a ha using hint
  refine ⟨a, A, ?_, ?_, hfix⟩
  · ext n
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    rw [coeff_mk, eq_div_iff hf, mul_comm, ← ha n, jet]
  · have h := ha 0
    rw [jA] at h
    simp [seq, jet] at h
    exact_mod_cast h.symm

end Hanna806c2

theorem OMA.solution : type_of% @OMA.S_oeis_a396806_c2.main := by
  refine ⟨Hanna806P.parent_main, Hanna806c2.mod3, ?_, Hanna806c2.existence⟩
  intro a A hA ha0 hEq n hn
  have h3 := Hanna806c2.mod3 a A hA ha0 hEq n hn
  have h2 := Hanna806P.parent_main a A hA ha0 hEq n hn
  rw [Int.odd_iff, Nat.odd_iff] at h2
  omega
