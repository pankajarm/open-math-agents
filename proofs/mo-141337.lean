import OMAStatements.S_mo_141337
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_141337 MvPolynomial

namespace OMA141337H

/-- The monomial with exponents `p` at `u` and `q` at `v`, otherwise as in `d`. -/
noncomputable def mm {n : ℕ} (d : Fin n →₀ ℕ) (u v : Fin n) (p q : ℕ) : MvPolynomial (Fin n) ℤ :=
  monomial (Finsupp.update (Finsupp.update d u p) v q) 1

theorem X_mul_mm_left {n : ℕ} (d : Fin n →₀ ℕ) (u v : Fin n) (huv : u ≠ v) (p q : ℕ) :
    X u * mm d u v p q = mm d u v (p + 1) q := by
  unfold mm
  rw [X, monomial_mul, one_mul]
  refine congrArg (fun e => monomial e (1 : ℤ)) (Finsupp.ext fun j => ?_)
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.update_apply, Finsupp.single_apply]
  by_cases hj : j = v
  · subst hj; simp [huv]
  · by_cases hj' : j = u
    · subst hj'; simp [hj]; omega
    · simp [hj, hj', Ne.symm hj']

theorem X_mul_mm_right {n : ℕ} (d : Fin n →₀ ℕ) (u v : Fin n) (huv : u ≠ v) (p q : ℕ) :
    X v * mm d u v p q = mm d u v p (q + 1) := by
  unfold mm
  rw [X, monomial_mul, one_mul]
  refine congrArg (fun e => monomial e (1 : ℤ)) (Finsupp.ext fun j => ?_)
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.update_apply, Finsupp.single_apply]
  by_cases hj : j = v
  · subst hj; simp; omega
  · by_cases hj' : j = u
    · subst hj'; simp [hj, Ne.symm hj]
    · simp [hj, hj', Ne.symm hj]

theorem mm_self {n : ℕ} (d : Fin n →₀ ℕ) (u v : Fin n) :
    mm d u v (d u) (d v) = monomial d 1 := by
  unfold mm
  refine congrArg (fun e => monomial e (1 : ℤ)) (Finsupp.ext fun j => ?_)
  simp only [Finsupp.update_apply]
  split_ifs with h1 h2 <;> subst_vars <;> rfl

theorem rename_swap_monomial {n : ℕ} (d : Fin n →₀ ℕ) (u v : Fin n) (huv : u ≠ v) :
    rename (Equiv.swap u v) (monomial d (1 : ℤ)) = mm d u v (d v) (d u) := by
  unfold mm
  rw [rename_monomial]
  refine congrArg (fun e => monomial e (1 : ℤ)) (Finsupp.ext fun j => ?_)
  rw [show (⇑(Equiv.swap u v) : Fin n → Fin n) = ⇑(Equiv.swap u v : Fin n ≃ Fin n) from rfl,
    Finsupp.mapDomain_equiv_apply, Equiv.symm_swap]
  simp only [Finsupp.update_apply]
  by_cases hj : j = v
  · subst hj; simp
  · by_cases hj' : j = u
    · subst hj'; simp [hj]
    · simp [hj, hj', Equiv.swap_apply_of_ne_of_ne hj' hj]

theorem telescope {n : ℕ} (d : Fin n →₀ ℕ) (u v : Fin n) (huv : u ≠ v) (a b : ℕ) (hab : b < a) :
    (X u - X v) * (Finset.range (a - b)).sum (fun k =>
      (monomial (Finsupp.update (Finsupp.update d u (a - 1 - k)) v (b + k)) 1 :
        MvPolynomial (Fin n) ℤ)) =
      mm d u v a b - mm d u v b a := by
  show (X u - X v) * (Finset.range (a - b)).sum (fun k => mm d u v (a - 1 - k) (b + k)) = _
  rw [Finset.mul_sum]
  have : ∀ k ∈ Finset.range (a - b), (X u - X v) * mm d u v (a - 1 - k) (b + k) =
      mm d u v (a - k) (b + k) - mm d u v (a - (k + 1)) (b + (k + 1)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [sub_mul, X_mul_mm_left d u v huv, X_mul_mm_right d u v huv]
    congr 2 <;> omega
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub' (fun k => mm d u v (a - k) (b + k))]
  congr 2 <;> omega


theorem fin_ne {n : ℕ} (i : Fin (n - 1)) :
    (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by
  intro h; simp [Fin.ext_iff] at h

theorem simpleTransp_eq {n : ℕ} (i : Fin (n - 1)) :
    simpleTransp i = Equiv.swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩ := rfl

theorem mono_key {n : ℕ} (i : Fin (n - 1)) (d : Fin n →₀ ℕ) :
    (X ⟨i.val, by omega⟩ - X ⟨i.val + 1, by omega⟩) * divDiffMonomial i d =
      monomial d 1 - permAction (simpleTransp i) (monomial d 1) := by
  have hne := fin_ne i
  unfold permAction
  rw [simpleTransp_eq, rename_swap_monomial d _ _ hne]
  unfold divDiffMonomial
  simp only
  split_ifs with h1 h2
  · rw [telescope d _ _ hne _ _ h1, mm_self]
  · rw [mul_neg, telescope d _ _ hne _ _ h2, mm_self]
    ring
  · have : d ⟨i.val, by omega⟩ = d ⟨i.val + 1, by omega⟩ := by omega
    rw [mul_zero, ← mm_self d ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩, this, sub_self]

theorem char_eq {n : ℕ} (i : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ) :
    (X ⟨i.val, by omega⟩ - X ⟨i.val + 1, by omega⟩) * divDiff i P =
      P - permAction (simpleTransp i) P := by
  unfold divDiff
  rw [Finset.mul_sum]
  have h : ∀ d ∈ P.support, (X ⟨i.val, by omega⟩ - X ⟨i.val + 1, by omega⟩) *
      (C (coeff d P) * divDiffMonomial i d) =
      C (coeff d P) * (monomial d 1 - permAction (simpleTransp i) (monomial d 1)) := by
    intro d _
    rw [← mono_key]
    ring
  rw [Finset.sum_congr rfl h]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e : monomial d (coeff d P) = C (coeff d P) * monomial d (1 : ℤ) := by
    rw [C_mul_monomial, mul_one]
  rw [e, map_mul, mul_sub]
  unfold permAction
  rw [rename_C]

theorem XsubX_ne {n : ℕ} (u v : Fin n) (h : u ≠ v) : (X u - X v : MvPolynomial (Fin n) ℤ) ≠ 0 := by
  intro h0
  rw [sub_eq_zero] at h0
  exact h (X_injective h0)

theorem divDiff_unique {n : ℕ} (i : Fin (n - 1)) (P Q : MvPolynomial (Fin n) ℤ)
    (hQ : (X ⟨i.val, by omega⟩ - X ⟨i.val + 1, by omega⟩) * Q =
      P - permAction (simpleTransp i) P) : divDiff i P = Q := by
  have h := char_eq i P
  rw [← hQ] at h
  exact mul_left_cancel₀ (XsubX_ne _ _ (fin_ne i)) h


theorem perm_X {n : ℕ} (w : Equiv.Perm (Fin n)) (k : Fin n) :
    permAction w (X k) = X (w k) := by
  unfold permAction; rw [rename_X]

theorem perm_perm {n : ℕ} (w v : Equiv.Perm (Fin n)) (P : MvPolynomial (Fin n) ℤ) :
    permAction w (permAction v P) = permAction (w * v) P := by
  unfold permAction; rw [rename_rename]; rfl

theorem perm_one {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : permAction 1 P = P := by
  unfold permAction
  exact rename_id_apply P

theorem s_X0 {n : ℕ} (i : Fin (n - 1)) :
    permAction (simpleTransp i) (X ⟨i.val, by omega⟩) = X ⟨i.val + 1, by omega⟩ := by
  rw [perm_X, simpleTransp_eq, Equiv.swap_apply_left]

theorem s_X1 {n : ℕ} (i : Fin (n - 1)) :
    permAction (simpleTransp i) (X ⟨i.val + 1, by omega⟩) = X ⟨i.val, by omega⟩ := by
  rw [perm_X, simpleTransp_eq, Equiv.swap_apply_right]

theorem s_s {n : ℕ} (i : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ) :
    permAction (simpleTransp i) (permAction (simpleTransp i) P) = P := by
  rw [perm_perm, simpleTransp_eq, Equiv.swap_mul_self, perm_one]

theorem divDiff_sym {n : ℕ} (i : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ) :
    permAction (simpleTransp i) (divDiff i P) = divDiff i P := by
  have h := congrArg (permAction (simpleTransp i)) (char_eq i P)
  rw [map_mul, map_sub, map_sub, s_X0, s_X1, s_s] at h
  symm
  apply divDiff_unique
  linear_combination -h

theorem divDiff_sub {n : ℕ} (i : Fin (n - 1)) (P Q : MvPolynomial (Fin n) ℤ) :
    divDiff i (P - Q) = divDiff i P - divDiff i Q := by
  apply divDiff_unique
  rw [mul_sub, char_eq, char_eq, map_sub]
  ring

theorem divDiff_dd {n : ℕ} (i : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ) :
    divDiff i (divDiff i P) = 0 := by
  apply divDiff_unique
  rw [divDiff_sym, mul_zero, sub_self]

theorem divDiff_mul {n : ℕ} (i : Fin (n - 1)) (P Q : MvPolynomial (Fin n) ℤ) :
    divDiff i (P * Q) = divDiff i P * Q + permAction (simpleTransp i) P * divDiff i Q := by
  apply divDiff_unique
  rw [map_mul]
  linear_combination Q * char_eq i P + permAction (simpleTransp i) P * char_eq i Q

theorem divDiff_inv {n : ℕ} (i : Fin (n - 1)) (f P : MvPolynomial (Fin n) ℤ)
    (hf : permAction (simpleTransp i) f = f) : divDiff i (f * P) = f * divDiff i P := by
  apply divDiff_unique
  rw [map_mul, hf]
  linear_combination f * char_eq i P

theorem rev_swap {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    Fin.rev ((simpleTransp i) k) = (simpleTransp (Fin.rev i)) (Fin.rev k) := by
  rw [simpleTransp_eq, simpleTransp_eq]
  simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> simp_all [Fin.val_rev] <;> omega

theorem dynkin_X {n : ℕ} (k : Fin n) :
    dynkinAut n (X k) = -X (Fin.rev k) := by
  unfold dynkinAut; rw [aeval_X]

theorem dynkin_perm {n : ℕ} (i : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ) :
    dynkinAut n (permAction (simpleTransp i) P) =
      permAction (simpleTransp (Fin.rev i)) (dynkinAut n P) := by
  have : (dynkinAut n).comp (permAction (simpleTransp i)) =
      (permAction (simpleTransp (Fin.rev i))).comp (dynkinAut n) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, perm_X, dynkin_X, map_neg, rev_swap]
  exact congrArg (fun φ => φ P) this

theorem divDiff_dynkin {n : ℕ} (i : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ) :
    dynkinAut n (divDiff i P) = divDiff (Fin.rev i) (dynkinAut n P) := by
  symm
  apply divDiff_unique
  have h := congrArg (dynkinAut n) (char_eq i P)
  rw [map_mul, map_sub, map_sub, dynkin_X, dynkin_X, dynkin_perm] at h
  have e1 : (Fin.rev (⟨i.val, by omega⟩ : Fin n)) = ⟨(Fin.rev i).val + 1, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  have e2 : (Fin.rev (⟨i.val + 1, by omega⟩ : Fin n)) = ⟨(Fin.rev i).val, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  rw [e1, e2] at h
  linear_combination h


theorem far_X {n : ℕ} (i : Fin (n - 1)) (k : Fin n) (h0 : k.val ≠ i.val) (h1 : k.val ≠ i.val + 1) :
    permAction (simpleTransp i) (X k) = X k := by
  rw [perm_X, simpleTransp_eq, Equiv.swap_apply_of_ne_of_ne]
  · intro h; apply h0; rw [h]
  · intro h; apply h1; rw [h]

theorem far_comm_perm {n : ℕ} (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) :
    simpleTransp i * simpleTransp j = simpleTransp j * simpleTransp i := by
  rw [simpleTransp_eq, simpleTransp_eq]
  ext k
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff, Fin.val_mk] at * <;> omega

theorem perm_divDiff_far {n : ℕ} (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val)
    (P : MvPolynomial (Fin n) ℤ) :
    permAction (simpleTransp j) (divDiff i P) = divDiff i (permAction (simpleTransp j) P) := by
  symm
  apply divDiff_unique
  have h := congrArg (permAction (simpleTransp j)) (char_eq i P)
  rw [map_mul, map_sub, map_sub, far_X j _ (by simp; omega) (by simp; omega),
    far_X j _ (by simp; omega) (by simp; omega), perm_perm, ← far_comm_perm i j hij,
    ← perm_perm] at h
  exact h

theorem divDiff_far {n : ℕ} (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val)
    (P : MvPolynomial (Fin n) ℤ) : divDiff i (divDiff j P) = divDiff j (divDiff i P) := by
  symm
  apply divDiff_unique
  have hf : permAction (simpleTransp i)
      (X ⟨j.val, by omega⟩ - X ⟨j.val + 1, by omega⟩ : MvPolynomial (Fin n) ℤ) =
      X ⟨j.val, by omega⟩ - X ⟨j.val + 1, by omega⟩ := by
    rw [map_sub, far_X i _ (by simp; omega) (by simp; omega),
      far_X i _ (by simp; omega) (by simp; omega)]
  rw [← divDiff_inv i _ _ hf, char_eq, divDiff_sub, perm_divDiff_far i j hij]


theorem braid_alg1 {R : Type*} [CommRing R] [IsDomain R]
    (a b c P P1 P2 P3 sP tP sP1 tP1 sP2 stP1 stP tsP stsP : R) (hab : a - b ≠ 0)
    (E1 : (a - b) * P1 = P - sP) (E2 : (b - c) * P2 = P1 - tP1) (E3 : (a - b) * P3 = P2 - sP2)
    (sE2 : (a - c) * sP2 = sP1 - stP1) (tE1 : (a - c) * tP1 = tP - tsP)
    (sE1 : (b - a) * sP1 = sP - P) (stE1 : (b - c) * stP1 = stP - stsP) :
    (a - b) * (a - c) * (b - c) * P3 = P - sP - tP + tsP + stP - stsP := by
  apply mul_left_cancel₀ hab
  linear_combination (a - b) * (a - c) * (b - c) * E3 + (a - b) * (a - c) * E2
    - (a - b) * (b - c) * sE2 + (a - c) * E1 - (a - b) * tE1 + (b - c) * sE1 + (a - b) * stE1

theorem braid_alg2 {R : Type*} [CommRing R] [IsDomain R]
    (a b c P Q1 Q2 Q3 sP tP sQ1 tQ1 tQ2 tsQ1 stP tsP tstP : R) (hbc : b - c ≠ 0)
    (F1 : (b - c) * Q1 = P - tP) (F2 : (a - b) * Q2 = Q1 - sQ1) (F3 : (b - c) * Q3 = Q2 - tQ2)
    (tF2 : (a - c) * tQ2 = tQ1 - tsQ1) (sF1 : (a - c) * sQ1 = sP - stP)
    (tF1 : (c - b) * tQ1 = tP - P) (tsF1 : (a - b) * tsQ1 = tsP - tstP) :
    (a - b) * (a - c) * (b - c) * Q3 = P - tP - sP + stP + tsP - tstP := by
  apply mul_left_cancel₀ hbc
  linear_combination (a - b) * (a - c) * (b - c) * F3 + (a - c) * (b - c) * F2
    - (a - b) * (b - c) * tF2 + (a - c) * F1 - (b - c) * sF1 + (a - b) * tF1 + (b - c) * tsF1


theorem braid_perm {n : ℕ} (i : ℕ) (hi : i + 2 < n) :
    simpleTransp (⟨i, by omega⟩ : Fin (n - 1)) * (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1)) *
      simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) =
    simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1)) * (simpleTransp (⟨i, by omega⟩ : Fin (n - 1)) *
      simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) := by
  rw [simpleTransp_eq, simpleTransp_eq]
  ext k
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff, not_true_eq_false] at * <;> omega

theorem divDiff_braid {n : ℕ} (i : ℕ) (hi : i + 2 < n) (P : MvPolynomial (Fin n) ℤ) :
    divDiff (⟨i, by omega⟩ : Fin (n - 1)) (divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) (divDiff (⟨i, by omega⟩ : Fin (n - 1)) P)) = divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) (divDiff (⟨i, by omega⟩ : Fin (n - 1)) (divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) P)) := by
  have hSA : permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) ((X ⟨i, by omega⟩ : MvPolynomial (Fin n) ℤ)) = (X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ) := s_X0 (⟨i, by omega⟩ : Fin (n - 1))
  have hSB : permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) ((X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ)) = (X ⟨i, by omega⟩ : MvPolynomial (Fin n) ℤ) := s_X1 (⟨i, by omega⟩ : Fin (n - 1))
  have hSC : permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) ((X ⟨i + 2, by omega⟩ : MvPolynomial (Fin n) ℤ)) = (X ⟨i + 2, by omega⟩ : MvPolynomial (Fin n) ℤ) := far_X (⟨i, by omega⟩ : Fin (n - 1)) _ (by simp) (by simp)
  have hTA : permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) ((X ⟨i, by omega⟩ : MvPolynomial (Fin n) ℤ)) = (X ⟨i, by omega⟩ : MvPolynomial (Fin n) ℤ) := far_X (⟨i + 1, by omega⟩ : Fin (n - 1)) _ (by simp) (by simp <;> omega)
  have hTB : permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) ((X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ)) = (X ⟨i + 2, by omega⟩ : MvPolynomial (Fin n) ℤ) := s_X0 (⟨i + 1, by omega⟩ : Fin (n - 1))
  have hTC : permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) ((X ⟨i + 2, by omega⟩ : MvPolynomial (Fin n) ℤ)) = (X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ) := s_X1 (⟨i + 1, by omega⟩ : Fin (n - 1))
  have E1 : ((X ⟨i, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ)) * divDiff (⟨i, by omega⟩ : Fin (n - 1)) P = P - permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (P) := char_eq (⟨i, by omega⟩ : Fin (n - 1)) P
  have E2 : ((X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 2, by omega⟩ : MvPolynomial (Fin n) ℤ)) * divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) (divDiff (⟨i, by omega⟩ : Fin (n - 1)) P) = divDiff (⟨i, by omega⟩ : Fin (n - 1)) P - permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (divDiff (⟨i, by omega⟩ : Fin (n - 1)) P) :=
    char_eq (⟨i + 1, by omega⟩ : Fin (n - 1)) _
  have E3 : ((X ⟨i, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ)) * divDiff (⟨i, by omega⟩ : Fin (n - 1)) (divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) (divDiff (⟨i, by omega⟩ : Fin (n - 1)) P)) =
      divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) (divDiff (⟨i, by omega⟩ : Fin (n - 1)) P) - permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) (divDiff (⟨i, by omega⟩ : Fin (n - 1)) P)) := char_eq (⟨i, by omega⟩ : Fin (n - 1)) _
  have sE2 : ((X ⟨i, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 2, by omega⟩ : MvPolynomial (Fin n) ℤ)) * permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) (divDiff (⟨i, by omega⟩ : Fin (n - 1)) P)) =
      permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (divDiff (⟨i, by omega⟩ : Fin (n - 1)) P) - permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (divDiff (⟨i, by omega⟩ : Fin (n - 1)) P)) := by
    have h := congrArg (permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1)))) E2
    rw [map_mul, map_sub, map_sub, hSB, hSC] at h; exact h
  have tE1 : ((X ⟨i, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 2, by omega⟩ : MvPolynomial (Fin n) ℤ)) * permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (divDiff (⟨i, by omega⟩ : Fin (n - 1)) P) = permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (P) - permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (P)) := by
    have h := congrArg (permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1)))) E1
    rw [map_mul, map_sub, map_sub, hTA, hTB] at h; exact h
  have sE1 : ((X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i, by omega⟩ : MvPolynomial (Fin n) ℤ)) * permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (divDiff (⟨i, by omega⟩ : Fin (n - 1)) P) = permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (P) - P := by
    have h := congrArg (permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1)))) E1
    rw [map_mul, map_sub, map_sub, hSA, hSB, s_s] at h; exact h
  have stE1 : ((X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 2, by omega⟩ : MvPolynomial (Fin n) ℤ)) * permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (divDiff (⟨i, by omega⟩ : Fin (n - 1)) P)) = permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (P)) - permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (P))) := by
    have h := congrArg (permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1)))) tE1
    rw [map_mul, map_sub, map_sub, hSA, hSC] at h; exact h
  have F1 : ((X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 2, by omega⟩ : MvPolynomial (Fin n) ℤ)) * divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) P = P - permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (P) := char_eq (⟨i + 1, by omega⟩ : Fin (n - 1)) P
  have F2 : ((X ⟨i, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ)) * divDiff (⟨i, by omega⟩ : Fin (n - 1)) (divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) P) = divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) P - permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) P) :=
    char_eq (⟨i, by omega⟩ : Fin (n - 1)) _
  have F3 : ((X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 2, by omega⟩ : MvPolynomial (Fin n) ℤ)) * divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) (divDiff (⟨i, by omega⟩ : Fin (n - 1)) (divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) P)) =
      divDiff (⟨i, by omega⟩ : Fin (n - 1)) (divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) P) - permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (divDiff (⟨i, by omega⟩ : Fin (n - 1)) (divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) P)) := char_eq (⟨i + 1, by omega⟩ : Fin (n - 1)) _
  have tF2 : ((X ⟨i, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 2, by omega⟩ : MvPolynomial (Fin n) ℤ)) * permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (divDiff (⟨i, by omega⟩ : Fin (n - 1)) (divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) P)) =
      permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) P) - permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) P)) := by
    have h := congrArg (permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1)))) F2
    rw [map_mul, map_sub, map_sub, hTA, hTB] at h; exact h
  have sF1 : ((X ⟨i, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 2, by omega⟩ : MvPolynomial (Fin n) ℤ)) * permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) P) = permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (P) - permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (P)) := by
    have h := congrArg (permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1)))) F1
    rw [map_mul, map_sub, map_sub, hSB, hSC] at h; exact h
  have tF1 : ((X ⟨i + 2, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ)) * permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) P) = permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (P) - P := by
    have h := congrArg (permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1)))) F1
    rw [map_mul, map_sub, map_sub, hTB, hTC, s_s] at h; exact h
  have tsF1 : ((X ⟨i, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ)) * permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (divDiff (⟨i + 1, by omega⟩ : Fin (n - 1)) P)) = permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (P)) - permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (P))) := by
    have h := congrArg (permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1)))) sF1
    rw [map_mul, map_sub, map_sub, hTA, hTC] at h; exact h
  have hsts : permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (P))) = permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (permAction (simpleTransp (⟨i, by omega⟩ : Fin (n - 1))) (permAction (simpleTransp (⟨i + 1, by omega⟩ : Fin (n - 1))) (P))) := by
    rw [perm_perm, perm_perm, perm_perm, perm_perm,
      mul_assoc, braid_perm i hi, ← mul_assoc]
  have hAB : ((X ⟨i, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ)) ≠ 0 := XsubX_ne _ _ (by simp [Fin.ext_iff])
  have hAC : ((X ⟨i, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 2, by omega⟩ : MvPolynomial (Fin n) ℤ)) ≠ 0 := XsubX_ne _ _ (by simp [Fin.ext_iff])
  have hBC : ((X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 2, by omega⟩ : MvPolynomial (Fin n) ℤ)) ≠ 0 := XsubX_ne _ _ (by simp [Fin.ext_iff])
  have h1 := braid_alg1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hAB E1 E2 E3 sE2 tE1 sE1 stE1
  have h2 := braid_alg2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hBC F1 F2 F3 tF2 sF1 tF1 tsF1
  rw [hsts] at h1
  have hD : ((X ⟨i, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ)) * ((X ⟨i, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 2, by omega⟩ : MvPolynomial (Fin n) ℤ)) * ((X ⟨i + 1, by omega⟩ : MvPolynomial (Fin n) ℤ) - (X ⟨i + 2, by omega⟩ : MvPolynomial (Fin n) ℤ)) ≠ 0 := mul_ne_zero (mul_ne_zero hAB hAC) hBC
  apply mul_left_cancel₀ hD
  linear_combination h1 - h2


theorem applyWord_cons {n : ℕ} (i : Fin (n - 1)) (l : List (Fin (n - 1)))
    (P : MvPolynomial (Fin n) ℤ) : applyWord (i :: l) P = divDiff i (applyWord l P) := rfl

theorem applyWord_append {n : ℕ} (l1 l2 : List (Fin (n - 1))) (P : MvPolynomial (Fin n) ℤ) :
    applyWord (l1 ++ l2) P = applyWord l1 (applyWord l2 P) := by
  unfold applyWord; rw [List.foldr_append]

theorem far_move {n : ℕ} (l1 l2 : List (Fin (n - 1))) (i j : Fin (n - 1))
    (h : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) (P : MvPolynomial (Fin n) ℤ) :
    applyWord (l1 ++ i :: j :: l2) P = applyWord (l1 ++ j :: i :: l2) P := by
  rw [applyWord_append, applyWord_append, applyWord_cons, applyWord_cons, applyWord_cons,
    applyWord_cons]
  rcases h with h | h
  · rw [divDiff_far i j h]
  · rw [divDiff_far j i h]

theorem braid_move {n : ℕ} (l1 l2 : List (Fin (n - 1))) (i : ℕ) (hi : i + 2 < n)
    (P : MvPolynomial (Fin n) ℤ) :
    applyWord (l1 ++ (⟨i, by omega⟩ : Fin (n - 1)) :: (⟨i + 1, by omega⟩ : Fin (n - 1)) ::
      (⟨i, by omega⟩ : Fin (n - 1)) :: l2) P =
    applyWord (l1 ++ (⟨i + 1, by omega⟩ : Fin (n - 1)) :: (⟨i, by omega⟩ : Fin (n - 1)) ::
      (⟨i + 1, by omega⟩ : Fin (n - 1)) :: l2) P := by
  rw [applyWord_append, applyWord_append, applyWord_cons, applyWord_cons, applyWord_cons,
    applyWord_cons, applyWord_cons, applyWord_cons, divDiff_braid i hi]

abbrev f0 : Fin (5 - 1) := ⟨0, by decide⟩
abbrev f1 : Fin (5 - 1) := ⟨1, by decide⟩
abbrev f2 : Fin (5 - 1) := ⟨2, by decide⟩
abbrev f3 : Fin (5 - 1) := ⟨3, by decide⟩

theorem w0Word5 : w0Word 5 = [f0, f1, f0, f2, f1, f0, f3, f2, f1, f0] := by decide

theorem w0Word5_rev : (w0Word 5).map Fin.rev = [f3, f2, f3, f1, f2, f3, f0, f1, f2, f3] := by
  decide

theorem word_eq5 (P : MvPolynomial (Fin 5) ℤ) :
    applyWord [f0, f1, f0, f2, f1, f0, f3, f2, f1, f0] P =
      applyWord [f3, f2, f3, f1, f2, f3, f0, f1, f2, f3] P :=
    (braid_move [] [f2, f1, f0, f3, f2, f1, f0] 0 (by decide) P).trans <|
    (braid_move [f1, f0] [f0, f3, f2, f1, f0] 1 (by decide) P).trans <|
    (far_move [f1] [f1, f2, f0, f3, f2, f1, f0] f0 f2 (by decide) P).trans <|
    (far_move [f1, f2, f0, f1] [f3, f2, f1, f0] f2 f0 (by decide) P).trans <|
    (braid_move [f1, f2] [f2, f3, f2, f1, f0] 0 (by decide) P).trans <|
    (braid_move [] [f0, f1, f2, f3, f2, f1, f0] 1 (by decide) P).trans <|
    (braid_move [f2, f1, f2, f0, f1] [f1, f0] 2 (by decide) P).trans <|
    (far_move [f2, f1, f2, f0] [f2, f3, f1, f0] f1 f3 (by decide) P).trans <|
    (far_move [f2, f1, f2] [f1, f2, f3, f1, f0] f0 f3 (by decide) P).trans <|
    (far_move [f2, f1, f2, f3, f0, f1, f2] [f0] f3 f1 (by decide) P).trans <|
    (far_move [f2, f1, f2, f3, f0, f1, f2, f1] [] f3 f0 (by decide) P).trans <|
    (braid_move [f2, f1, f2, f3, f0] [f0, f3] 1 (by decide) P).trans <|
    (far_move [f2, f1, f2, f3] [f1, f2, f0, f3] f0 f2 (by decide) P).trans <|
    (far_move [f2, f1, f2, f3, f2, f0, f1] [f3] f2 f0 (by decide) P).trans <|
    (braid_move [f2, f1] [f0, f1, f0, f2, f3] 2 (by decide) P).trans <|
    (far_move [f2] [f2, f3, f0, f1, f0, f2, f3] f1 f3 (by decide) P).trans <|
    (braid_move [f2, f3, f1, f2, f3] [f2, f3] 0 (by decide) P).trans <|
    (far_move [f2, f3, f1, f2] [f0, f1, f2, f3] f3 f1 (by decide) P).trans <|
    (braid_move [f2, f3] [f3, f0, f1, f2, f3] 1 (by decide) P).trans <|
    (braid_move [] [f1, f2, f3, f0, f1, f2, f3] 2 (by decide) P).trans <|
    rfl


theorem dynkin_applyWord {n : ℕ} (l : List (Fin (n - 1))) (P : MvPolynomial (Fin n) ℤ) :
    dynkinAut n (applyWord l P) = applyWord (l.map Fin.rev) (dynkinAut n P) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [applyWord_cons, divDiff_dynkin, ih]
    rfl

theorem constantCoeff_dynkin {n : ℕ} (P : MvPolynomial (Fin n) ℤ) :
    constantCoeff (dynkinAut n P) = constantCoeff P := by
  induction P using MvPolynomial.induction_on with
  | C a => unfold dynkinAut; simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p k hp => rw [map_mul, map_mul, map_mul, dynkin_X]; simp

theorem part5a (P : MvPolynomial (Fin 5) ℤ) :
    applyWord (w0Word 5) (dynkinAut 5 P) = dynkinAut 5 (applyWord (w0Word 5) P) ∧
    constantCoeff (applyWord (w0Word 5) (dynkinAut 5 P)) =
      constantCoeff (applyWord (w0Word 5) P) := by
  have h : applyWord (w0Word 5) (dynkinAut 5 P) = dynkinAut 5 (applyWord (w0Word 5) P) := by
    rw [dynkin_applyWord, w0Word5_rev, w0Word5, word_eq5]
  exact ⟨h, by rw [h, constantCoeff_dynkin]⟩


noncomputable def Lc (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Equiv.Perm (Fin 5) => coxeterLength w = k)).card

theorem len_lt11 (w : Equiv.Perm (Fin 5)) : coxeterLength w < 11 := by
  revert w
  decide +kernel

theorem Lc_vals : ∀ k < 11, Lc k = [1, 4, 9, 15, 20, 22, 20, 15, 9, 4, 1].getD k 0 := by
  unfold Lc
  decide +kernel

theorem sum_by_len (g : ℕ → ℕ) :
    ∑ w : Equiv.Perm (Fin 5), g (coxeterLength w) = ∑ k ∈ Finset.range 11, Lc k * g k := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range 11)
    (g := coxeterLength) (fun w _ => Finset.mem_range.2 (len_lt11 w))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g k) (fun w hw => by rw [(Finset.mem_filter.1 hw).2]),
    Finset.sum_const, smul_eq_mul]
  rfl

theorem count5 :
    ((Finset.univ : Finset (Equiv.Perm (Fin 5) × Equiv.Perm (Fin 5) × Equiv.Perm (Fin 5))).filter
      (fun t => coxeterLength t.1 + coxeterLength t.2.1 + coxeterLength t.2.2 = 10)).card = 74199 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ a b : Equiv.Perm (Fin 5), (∑ c : Equiv.Perm (Fin 5),
      if coxeterLength a + coxeterLength b + coxeterLength c = 10 then 1 else 0) =
      ∑ k ∈ Finset.range 11, Lc k *
        (if coxeterLength a + coxeterLength b + k = 10 then 1 else 0) :=
    fun a b => sum_by_len (fun k => if coxeterLength a + coxeterLength b + k = 10 then 1 else 0)
  simp only [h1]
  have h2 : ∀ a : Equiv.Perm (Fin 5), (∑ b : Equiv.Perm (Fin 5), ∑ k ∈ Finset.range 11, Lc k *
        (if coxeterLength a + coxeterLength b + k = 10 then 1 else 0)) =
      ∑ j ∈ Finset.range 11, Lc j * ∑ k ∈ Finset.range 11, Lc k *
        (if coxeterLength a + j + k = 10 then 1 else 0) :=
    fun a => sum_by_len (fun j => ∑ k ∈ Finset.range 11, Lc k *
        (if coxeterLength a + j + k = 10 then 1 else 0))
  simp only [h2]
  rw [sum_by_len (fun i => ∑ j ∈ Finset.range 11, Lc j * ∑ k ∈ Finset.range 11, Lc k *
        (if i + j + k = 10 then 1 else 0))]
  have hL : ∀ k ∈ Finset.range 11, Lc k = [1, 4, 9, 15, 20, 22, 20, 15, 9, 4, 1].getD k 0 :=
    fun k hk => Lc_vals k (Finset.mem_range.1 hk)
  have e : ∀ F : ℕ → ℕ, ∑ i ∈ Finset.range 11, Lc i * F i =
      ∑ i ∈ Finset.range 11, [1, 4, 9, 15, 20, 22, 20, 15, 9, 4, 1].getD i 0 * F i :=
    fun F => Finset.sum_congr rfl (fun i hi => by rw [hL i hi])
  simp only [e]
  decide +kernel


theorem card_pairs (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card = n * (n - 1) / 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have : ∀ b : Fin n, (∑ a : Fin n, if a < b then 1 else 0) = b.val := by
    intro b
    rw [← Finset.card_filter]
    have : (Finset.univ.filter (fun a : Fin n => a < b)) = Finset.Iio b := by
      ext a; simp
    rw [this, Fin.card_Iio]
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id]

theorem len_le (n : ℕ) (w : Equiv.Perm (Fin n)) : coxeterLength w ≤ n * (n - 1) / 2 := by
  rw [← card_pairs]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

theorem w0_sq (n : ℕ) : longestElem n * longestElem n = 1 := by
  ext k; simp [longestElem]

theorem w0_apply {n : ℕ} (k : Fin n) : longestElem n k = Fin.rev k := rfl

theorem len_w0 (n : ℕ) : coxeterLength (longestElem n) = n * (n - 1) / 2 := by
  rw [← card_pairs]
  unfold coxeterLength
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, w0_apply, Fin.rev_lt_rev]
  exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

theorem len_w0_mul (n : ℕ) (w : Equiv.Perm (Fin n)) :
    coxeterLength (longestElem n * w) = n * (n - 1) / 2 - coxeterLength w := by
  have h := Finset.card_filter_add_card_filter_not (s :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)))
    (fun p => w p.2 < w p.1)
  rw [card_pairs, Finset.filter_filter, Finset.filter_filter] at h
  have e1 : coxeterLength w = ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ w p.2 < w p.1)).card := rfl
  have e2 : coxeterLength (longestElem n * w) = ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ ¬ w p.2 < w p.1)).card := by
    unfold coxeterLength
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, w0_apply,
      Fin.rev_lt_rev]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, not_lt.2 h2.le⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, lt_of_le_of_ne (not_lt.1 h2) ?_⟩
      intro h; exact (ne_of_lt h1) (w.injective h)
  omega

theorem len_conj (n : ℕ) (w : Equiv.Perm (Fin n)) :
    coxeterLength (longestElem n * w * longestElem n) = coxeterLength w := by
  unfold coxeterLength
  refine Finset.card_nbij' (fun p => (Fin.rev p.2, Fin.rev p.1)) (fun p => (Fin.rev p.2, Fin.rev p.1))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Equiv.Perm.mul_apply, w0_apply, Fin.rev_lt_rev] at hp ⊢
    exact ⟨hp.1, hp.2⟩
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Equiv.Perm.mul_apply, w0_apply, Fin.rev_lt_rev, Fin.rev_rev] at hp ⊢
    exact ⟨hp.1, hp.2⟩
  · intro p _; simp
  · intro p _; simp


theorem deg_upd {n : ℕ} (d : Fin n →₀ ℕ) (u v : Fin n) (huv : u ≠ v) (p q : ℕ) :
    Finsupp.degree (Finsupp.update (Finsupp.update d u p) v q) + d u + d v =
      Finsupp.degree d + p + q := by
  have e : Finsupp.update (Finsupp.update d u p) v q + Finsupp.single u (d u) +
      Finsupp.single v (d v) = d + Finsupp.single u p + Finsupp.single v q := by
    ext j
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.update_apply, Finsupp.single_apply]
    by_cases hj : j = v
    · subst hj; simp [huv]; omega
    · by_cases hj' : j = u
      · subst hj'; simp [hj, Ne.symm hj]; omega
      · simp [hj, hj', Ne.symm hj, Ne.symm hj']
  have := congrArg Finsupp.degree e
  simp only [map_add, Finsupp.degree_single] at this
  omega

theorem homog_ddm {n : ℕ} (i : Fin (n - 1)) (d : Fin n →₀ ℕ) (m : ℕ)
    (hd : Finsupp.degree d = m + 1) : (divDiffMonomial i d).IsHomogeneous m := by
  have hne := fin_ne i
  unfold divDiffMonomial
  simp only
  split_ifs with h1 h2
  · apply IsHomogeneous.sum
    intro k hk
    apply isHomogeneous_monomial
    have := deg_upd d _ _ hne (d ⟨i.val, by omega⟩ - 1 - k) (d ⟨i.val + 1, by omega⟩ + k)
    rw [Finset.mem_range] at hk
    omega
  · apply IsHomogeneous.neg
    apply IsHomogeneous.sum
    intro k hk
    apply isHomogeneous_monomial
    have := deg_upd d _ _ hne (d ⟨i.val + 1, by omega⟩ - 1 - k) (d ⟨i.val, by omega⟩ + k)
    rw [Finset.mem_range] at hk
    omega
  · exact isHomogeneous_zero _ _ _

theorem homog_dd {n : ℕ} (i : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ) (m : ℕ)
    (h : P.IsHomogeneous (m + 1)) : (divDiff i P).IsHomogeneous m := by
  unfold divDiff
  apply IsHomogeneous.sum
  intro d hd
  have hdeg := h.degree_eq_sum_deg_support hd
  rw [← zero_add m]
  exact (isHomogeneous_C _ _).mul (homog_ddm i d m (by rw [Finsupp.degree_apply]; omega))

theorem divDiff_zero {n : ℕ} (i : Fin (n - 1)) : divDiff i (0 : MvPolynomial (Fin n) ℤ) = 0 := by
  unfold divDiff; simp

theorem dd_const {n : ℕ} (i : Fin (n - 1)) (P : MvPolynomial (Fin n) ℤ)
    (h : P.IsHomogeneous 0) : divDiff i P = 0 := by
  unfold divDiff
  apply Finset.sum_eq_zero
  intro d hd
  have hdeg := h.degree_eq_sum_deg_support hd
  have hd0 : d = 0 := by
    rw [← Finsupp.degree_eq_zero_iff, Finsupp.degree_apply]; omega
  subst hd0
  unfold divDiffMonomial
  simp

theorem aw_homog {n : ℕ} (l : List (Fin (n - 1))) (P : MvPolynomial (Fin n) ℤ) (m : ℕ)
    (h : P.IsHomogeneous m) : (applyWord l P).IsHomogeneous (m - l.length) := by
  induction l with
  | nil => simpa [applyWord] using h
  | cons i l ih =>
    rw [applyWord_cons]
    rcases Nat.eq_zero_or_pos (m - l.length) with h0 | h0
    · rw [h0] at ih
      rw [dd_const i _ ih]
      exact isHomogeneous_zero _ _ _
    · have e : m - l.length = (m - (i :: l).length) + 1 := by simp; omega
      rw [e] at ih
      exact homog_dd i _ _ ih

theorem aw_zero {n : ℕ} (l : List (Fin (n - 1))) (P : MvPolynomial (Fin n) ℤ) (m : ℕ)
    (h : P.IsHomogeneous m) (hl : m < l.length) : applyWord l P = 0 := by
  induction l with
  | nil => simp at hl
  | cons i l ih =>
    rw [applyWord_cons]
    by_cases hm : m < l.length
    · rw [ih hm, divDiff_zero]
    · have e : m - l.length = 0 := by simp at hl; omega
      have := aw_homog l P m h
      rw [e] at this
      exact dd_const i _ this

theorem w0Word_length (n : ℕ) : (w0Word n).length = n * (n - 1) / 2 := by
  unfold w0Word
  rw [List.length_flatMap]
  simp only [List.length_pmap, List.length_reverse, List.length_range]
  rw [← Fin.sum_univ_def (fun m : Fin (n - 1) => m.val + 1),
    Fin.sum_univ_eq_sum_range (fun i => i + 1) (n - 1)]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have := Finset.sum_range_succ' (fun i => i) (n - 1)
    simp only [add_zero] at this
    rw [← this, Nat.sub_add_cancel hn, Finset.sum_range_id]

theorem staircase_homog (n : ℕ) : (staircasePoly n).IsHomogeneous (n * (n - 1) / 2) := by
  unfold staircasePoly
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, ← Finset.sum_range_id]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  omega


theorem adj_order {n : ℕ} (i : Fin (n - 1)) (a b : Fin n)
    (h1 : ¬ (a = ⟨i.val, by omega⟩ ∧ b = ⟨i.val + 1, by omega⟩))
    (h2 : ¬ (a = ⟨i.val + 1, by omega⟩ ∧ b = ⟨i.val, by omega⟩)) :
    (a < b ↔ simpleTransp i a < simpleTransp i b) := by
  rw [simpleTransp_eq]
  simp only [Equiv.swap_apply_def]
  simp only [Fin.ext_iff, Fin.lt_iff_val_lt_val] at *
  split_ifs <;> simp only [Fin.ext_iff, Fin.lt_iff_val_lt_val] at * <;> omega

theorem asc_len {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin (n - 1))
    (h : w ⟨i.val, by omega⟩ < w ⟨i.val + 1, by omega⟩) :
    coxeterLength (w * simpleTransp i) = coxeterLength w + 1 := by
  set s := simpleTransp i with hs
  set i0 : Fin n := ⟨i.val, by omega⟩
  set i1 : Fin n := ⟨i.val + 1, by omega⟩
  have hs0 : s i0 = i1 := by rw [hs, simpleTransp_eq, Equiv.swap_apply_left]
  have hs1 : s i1 = i0 := by rw [hs, simpleTransp_eq, Equiv.swap_apply_right]
  have hss : ∀ k, s (s k) = k := fun k => by rw [hs, simpleTransp_eq, Equiv.swap_apply_self]
  have h01 : i0 < i1 := by simp [i0, i1, Fin.lt_iff_val_lt_val]
  let σ : Fin n × Fin n → Fin n × Fin n := fun p => (s p.1, s p.2)
  have hσ : Function.Injective σ := by
    intro p q hpq
    simp only [σ, Prod.mk.injEq] at hpq
    have e1 := congrArg s hpq.1; have e2 := congrArg s hpq.2
    rw [hss, hss] at e1 e2
    exact Prod.ext e1 e2
  have key : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ (w * s) p.2 < (w * s) p.1)) =
      insert (i0, i1) ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1)).image σ) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image,
      Prod.mk.injEq]
    simp only [Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨hab, hw⟩
      by_cases hp : a = i0 ∧ b = i1
      · exact Or.inl hp
      · right
        refine ⟨(s a, s b), ⟨?_, hw⟩, by simp [σ, hss]⟩
        by_cases hq : a = i1 ∧ b = i0
        · exfalso; rw [hq.1, hq.2] at hab; exact absurd hab (not_lt.2 h01.le)
        · exact (adj_order i a b hp hq).1 hab
    · rintro (⟨rfl, rfl⟩ | ⟨⟨c, d⟩, ⟨hcd, hw⟩, heq⟩)
      · refine ⟨h01, ?_⟩
        rw [hs0, hs1]; exact h
      · simp only [σ, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        rw [hss, hss]
        refine ⟨?_, hw⟩
        by_cases hp : c = i1 ∧ d = i0
        · exfalso; rw [hp.1, hp.2] at hcd; exact absurd hcd (not_lt.2 h01.le)
        · by_cases hq : c = i0 ∧ d = i1
          · exfalso; rw [hq.1, hq.2] at hw; exact absurd hw (not_lt.2 h.le)
          · exact (adj_order i c d hq hp).1 hcd
  unfold coxeterLength
  rw [key, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hσ]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
  intro ⟨c, d⟩ hcd heq
  simp only [σ, Prod.mk.injEq] at heq
  have e1 : c = i1 := by rw [← hss c, heq.1, hs0]
  have e2 : d = i0 := by rw [← hss d, heq.2, hs1]
  rw [e1, e2] at hcd
  exact absurd hcd.1 (not_lt.2 h01.le)


theorem noasc_anti {n : ℕ} (w : Equiv.Perm (Fin n))
    (h : ∀ i : Fin (n - 1), ¬ w ⟨i.val, by omega⟩ < w ⟨i.val + 1, by omega⟩) :
    ∀ k : ℕ, ∀ a b : Fin n, b.val = a.val + k + 1 → w b < w a := by
  have base : ∀ a b : Fin n, b.val = a.val + 1 → w b < w a := by
    intro a b hab
    have h1 := h ⟨a.val, by omega⟩
    have ea : (⟨a.val, by omega⟩ : Fin n) = a := Fin.ext rfl
    have eb : (⟨a.val + 1, by omega⟩ : Fin n) = b := Fin.ext (by simp [hab])
    simp only [ea, eb, not_lt] at h1
    refine lt_of_le_of_ne h1 ?_
    intro he
    have := w.injective he
    rw [this] at hab; omega
  intro k
  induction k with
  | zero => intro a b hab; exact base a b (by omega)
  | succ k ih =>
    intro a b hab
    have hc : a.val + k + 1 < n := by omega
    exact (base ⟨a.val + k + 1, hc⟩ b (by simp; omega)).trans (ih a ⟨a.val + k + 1, hc⟩ rfl)

theorem noasc_len {n : ℕ} (w : Equiv.Perm (Fin n)) (h : firstAscent w = none) :
    coxeterLength w = n * (n - 1) / 2 := by
  unfold firstAscent at h
  rw [List.find?_eq_none] at h
  have h' : ∀ i : Fin (n - 1), ¬ w ⟨i.val, by omega⟩ < w ⟨i.val + 1, by omega⟩ := by
    intro i hi
    exact h i (List.mem_finRange i) (decide_eq_true hi)
  rw [← card_pairs]
  unfold coxeterLength
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro hp
  exact noasc_anti w h' (p.2.val - p.1.val - 1) p.1 p.2 (by
    have := Fin.lt_iff_val_lt_val.1 hp; omega)

theorem asc_of_some {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin (n - 1))
    (h : firstAscent w = some i) : w ⟨i.val, by omega⟩ < w ⟨i.val + 1, by omega⟩ := by
  unfold firstAscent at h
  have := List.find?_some (p := fun i : Fin (n - 1) =>
    decide (w ⟨i.val, by omega⟩ < w ⟨i.val + 1, by omega⟩)) h
  exact of_decide_eq_true this

theorem aux_len {n : ℕ} (k : ℕ) : ∀ w : Equiv.Perm (Fin n),
    n * (n - 1) / 2 ≤ coxeterLength w + k →
    (wordToW0Aux k w).length = n * (n - 1) / 2 - coxeterLength w := by
  induction k with
  | zero => intro w hw; simp [wordToW0Aux]; omega
  | succ k ih =>
    intro w hw
    rw [wordToW0Aux]
    cases h : firstAscent w with
    | none => simp only [List.length_nil]; rw [noasc_len w h]; omega
    | some i =>
      simp only [List.length_cons]
      have h1 := asc_len w i (asc_of_some w i h)
      have h2 := len_le n (w * simpleTransp i)
      rw [ih (w * simpleTransp i) (by omega)]
      omega

theorem schubert_homog {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (schubertPoly w).IsHomogeneous (coxeterLength w) := by
  unfold schubertPoly wordToW0
  have h := aw_homog (wordToW0Aux (n * (n - 1) / 2) w) _ _ (staircase_homog n)
  rw [aux_len _ w (by omega)] at h
  have := len_le n w
  rwa [show n * (n - 1) / 2 - (n * (n - 1) / 2 - coxeterLength w) = coxeterLength w by omega] at h

theorem triple_vanish {n : ℕ} (w₁ w₂ w₃ : Equiv.Perm (Fin n))
    (h : coxeterLength w₁ + coxeterLength w₂ + coxeterLength w₃ ≠ n * (n - 1) / 2) :
    schubertTriple w₁ w₂ w₃ = 0 := by
  unfold schubertTriple
  have hP := ((schubert_homog w₁).mul (schubert_homog w₂)).mul (schubert_homog w₃)
  rcases lt_or_gt_of_ne h with hl | hl
  · rw [aw_zero _ _ _ hP (by rw [w0Word_length]; exact hl), map_zero]
  · have := aw_homog (w0Word n) _ _ hP
    rw [w0Word_length] at this
    rw [constantCoeff_eq]
    exact this.coeff_eq_zero (by simp; omega)

end OMA141337H

open OMA141337H in
theorem OMA.solution : type_of% @OMA.S_mo_141337.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i P Q f
    exact ⟨char_eq i P, divDiff_dd i P, divDiff_mul i P Q, divDiff_inv i f P,
      divDiff_dynkin i P⟩
  · intro n i j P hij
    exact divDiff_far i j hij P
  · intro n i hi P
    exact divDiff_braid i hi P
  · intro n w
    exact ⟨w0_sq n, len_w0 n, len_conj n w, len_w0_mul n w⟩
  · intro n w₁ w₂ w₃
    refine ⟨schubert_homog w₁, ?_, ?_, triple_vanish w₁ w₂ w₃⟩
    · unfold schubertTriple; rw [mul_comm (schubertPoly w₁)]
    · unfold schubertTriple; rw [mul_assoc, mul_comm (schubertPoly w₂), ← mul_assoc]
  · refine ⟨part5a, ?_, count5⟩
    rw [Fintype.card_perm, Fintype.card_fin]
    rfl
