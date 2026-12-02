import OMAStatements.S_mo_503528
import Mathlib

namespace OMA.W271

noncomputable def ch (m : ℕ) (A B : ℝ) (a b : ℕ) : ℝ :=
  if a ≤ b then ((m - a).choose (b - a) : ℝ) * A ^ a * B ^ (b - a) else 0

lemma ch_eq (m : ℕ) (A B : ℝ) (a b N d : ℕ) (h : a ≤ b) (hN : m - a = N) (hd : b - a = d) :
    ch m A B a b = (N.choose d : ℝ) * A ^ a * B ^ d := by
  simp [ch, h, hN, hd]

lemma ch_zero (m : ℕ) (A B : ℝ) (a b : ℕ) (h : b < a) : ch m A B a b = 0 := by
  simp [ch, show ¬ a ≤ b by omega]

lemma R (m i j : ℕ) (A B : ℝ) (hAB : A ^ 2 = 1 - B ^ 2) (hj : j + 1 ≤ m) :
    ch m A B i (j + 1) * ((j : ℝ) + 1) +
        (if 1 ≤ j then ch m A B i (j - 1) * ((m : ℝ) - j + 1) else 0) =
      A * ((i : ℝ) * ch m A B (i - 1) j + ((m : ℝ) - i) * ch m A B (i + 1) j) +
        ((m : ℝ) * B - 2 * i * B) * ch m A B i j := by
  rcases lt_trichotomy (j + 1) i with h | h | h
  · rw [ch_zero _ _ _ _ _ h, ch_zero _ _ _ (i - 1) j (by omega), ch_zero _ _ _ (i + 1) j (by omega),
      ch_zero _ _ _ i j (by omega)]
    split_ifs
    · rw [ch_zero _ _ _ _ _ (by omega)]; ring
    · ring
  · subst h
    rw [ch_eq m A B (j + 1) (j + 1) (m - (j + 1)) 0 le_rfl rfl (by omega),
      ch_eq m A B (j + 1 - 1) j (m - j) 0 (by omega) (by omega) (by omega),
      ch_zero _ _ _ (j + 1 + 1) j (by omega), ch_zero _ _ _ (j + 1) j (by omega)]
    have : j + 1 - 1 = j := by omega
    rw [this]
    simp only [Nat.choose_zero_right]
    split_ifs
    · rw [ch_zero _ _ _ _ _ (by omega)]; push_cast; ring
    · push_cast; ring
  · rcases Nat.lt_or_ge i j with h2 | h2
    · -- i < j
      obtain ⟨e, rfl⟩ : ∃ e, j = i + e + 1 := ⟨j - i - 1, by omega⟩
      obtain ⟨f, rfl⟩ : ∃ f, m = i + e + 2 + f := ⟨m - (i + e + 2), by omega⟩
      set n := e + 1 + f with hn
      rw [ch_eq _ A B i (i + e + 1 + 1) (n + 1) (e + 2) (by omega) (by omega) (by omega),
        ch_eq _ A B i (i + e + 1 - 1) (n + 1) e (by omega) (by omega) (by omega),
        ch_eq _ A B (i + 1) (i + e + 1) n e (by omega) (by omega) (by omega),
        ch_eq _ A B i (i + e + 1) (n + 1) (e + 1) (by omega) (by omega) (by omega),
        if_pos (by omega)]
      have E1 : ((n.choose e : ℕ) : ℝ) * (n + 1) = ((n + 1).choose e : ℕ) * ((n : ℝ) + 1 - e) := by
        have := Nat.choose_mul_succ_eq n e
        have hle : e ≤ n + 1 := by omega
        rw [show n + 1 - e = (n + 1 - e : ℕ) from rfl] at this
        have h3 : ((n + 1 - e : ℕ) : ℝ) = (n : ℝ) + 1 - e := by
          rw [Nat.cast_sub hle]; push_cast; ring
        rw [← h3]; exact_mod_cast this
      have E2 : ((n + 1 : ℕ) : ℝ) * (n.choose (e + 1) : ℕ) = ((n + 1).choose (e + 2) : ℕ) * ((e : ℝ) + 2) := by
        have := Nat.add_one_mul_choose_eq n (e + 1)
        exact_mod_cast this
      have E3 : (((n + 1).choose (e + 1) : ℕ) : ℝ) = (n.choose e : ℕ) + (n.choose (e + 1) : ℕ) := by
        exact_mod_cast Nat.choose_succ_succ n e
      have hnR : (n : ℝ) = e + 1 + f := by rw [hn]; push_cast; ring
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi
        simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, mul_one, Nat.cast_add,
          Nat.cast_ofNat, Nat.cast_one, sub_zero] at *
        push_cast at *
        rw [hnR] at E1 E2
        linear_combination (exp := 1) B ^ e * (-E1 - ((e : ℝ) + 1 + f + 1) * (n.choose e : ℝ) * hAB
          - B ^ 2 * E2 - ((e : ℝ) + 1 + f + 1) * B ^ 2 * E3)
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [ch_eq _ A B (i' + 1 - 1) (i' + 1 + e + 1) (n + 2) (e + 2) (by omega) (by omega) (by omega)]
        have E4 : (((n + 2).choose (e + 2) : ℕ) : ℝ) = ((n + 1).choose (e + 1) : ℕ) + ((n + 1).choose (e + 2) : ℕ) := by
          exact_mod_cast Nat.choose_succ_succ (n + 1) (e + 1)
        have : i' + 1 - 1 = i' := by omega
        rw [this]
        push_cast at *
        rw [hnR] at E1 E2
        linear_combination (exp := 1) A * A ^ i' * B ^ e * (-E1 - ((e : ℝ) + 1 + f + 1) * (n.choose e : ℝ) * hAB
          - B ^ 2 * E2 - ((e : ℝ) + 1 + f + 1) * B ^ 2 * E3 - ((i' : ℝ) + 1) * B ^ 2 * E4)
    · -- i = j
      have hij : i = j := by omega
      subst hij
      rw [ch_eq _ A B i (i + 1) (m - i) 1 (by omega) rfl (by omega),
        ch_eq _ A B i i (m - i) 0 le_rfl rfl (by omega), ch_zero _ _ _ (i + 1) i (by omega)]
      rcases Nat.eq_zero_or_pos i with hi | hi
      · subst hi
        simp
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [if_pos (by omega), ch_zero _ _ _ _ _ (by omega),
          ch_eq _ A B (i' + 1 - 1) (i' + 1) (m - i') 1 (by omega) (by omega) (by omega)]
        have : i' + 1 - 1 = i' := by omega
        rw [this]
        simp only [Nat.choose_one_right, Nat.choose_zero_right]
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring_nf

end OMA.W271

namespace OMA.W271
open Matrix Polynomial OMA.S_mo_503528

noncomputable def ext {l : ℕ} (v : Fin (l + 1) → ℝ) (t : ℕ) : ℝ :=
  if h : t < l + 1 then v ⟨t, h⟩ else 0

lemma ext_fin {l : ℕ} (v : Fin (l + 1) → ℝ) (t : Fin (l + 1)) : ext v t.val = v t := by
  simp [ext, t.isLt]

lemma od_zero (m : ℕ) : offDiagonal m 0 = 0 := by simp [offDiagonal]

lemma base_symm (m l : ℕ) (i j : Fin (l + 1)) : base m l i j = base m l j i := by
  simp only [base, of_apply]; ring

lemma sum_base (m l : ℕ) (i : Fin (l + 1)) (v : Fin (l + 1) → ℝ) :
    ∑ t, base m l i t * v t =
      offDiagonal m i.val * ext v (i.val - 1) + offDiagonal m (i.val + 1) * ext v (i.val + 1) := by
  have h1 : ∑ t, base m l i t * v t = ∑ t : Fin (l + 1),
      (fun u : ℕ => ((if i.val + 1 = u then offDiagonal m u else 0) +
        (if u + 1 = i.val then offDiagonal m i.val else 0)) * ext v u) t.val := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [base, of_apply, ext_fin]
  rw [h1, Fin.sum_univ_eq_sum_range (fun u : ℕ => ((if i.val + 1 = u then offDiagonal m u else 0) +
        (if u + 1 = i.val then offDiagonal m i.val else 0)) * ext v u) (l + 1)]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  have e1 : (if i.val + 1 ∈ Finset.range (l + 1) then offDiagonal m (i.val + 1) * ext v (i.val + 1) else 0)
      = offDiagonal m (i.val + 1) * ext v (i.val + 1) := by
    split_ifs with h
    · rfl
    · simp [ext, show ¬ (i.val + 1 < l + 1) by simpa using h]
  rw [e1, add_comm]
  congr 1
  rcases Nat.eq_zero_or_pos i.val with h0 | h0
  · rw [h0, od_zero]; simp
  · obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 := ⟨i.val - 1, by omega⟩
    rw [hi']
    simp only [add_left_inj]
    rw [Finset.sum_ite_eq']
    simp [show i' < l + 1 by omega]

noncomputable def dd (m k : ℕ) : ℝ := Real.sqrt (m.choose k)

lemma dd_pos (m k : ℕ) (h : k ≤ m) : 0 < dd m k := by
  unfold dd; apply Real.sqrt_pos.mpr; exact_mod_cast Nat.choose_pos h

lemma choose_rel (m k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ m) :
    ((m : ℝ) - k + 1) * (m.choose (k - 1) : ℝ) = k * (m.choose k : ℝ) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have := Nat.choose_succ_right_eq m k'
  simp only [Nat.add_sub_cancel] at *
  have h3 : ((m - k' : ℕ) : ℝ) = (m : ℝ) - k' := Nat.cast_sub (by omega)
  have h4 : ((m.choose (k' + 1) * (k' + 1) : ℕ) : ℝ) = ((m.choose k' * (m - k') : ℕ) : ℝ) := by
    rw [this]
  push_cast at h4
  rw [h3] at h4
  push_cast
  linarith

lemma odA (m k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ m) :
    offDiagonal m k = k * dd m k / dd m (k - 1) := by
  have hp := dd_pos m (k - 1) (by omega)
  rw [eq_div_iff hp.ne']
  have hk : (0 : ℝ) ≤ (k : ℝ) * ((m : ℝ) - k + 1) := by
    have : (k : ℝ) ≤ m := by exact_mod_cast h2
    positivity
  have lhs0 : 0 ≤ offDiagonal m k * dd m (k - 1) := by unfold offDiagonal dd; positivity
  have rhs0 : 0 ≤ (k : ℝ) * dd m k := by unfold dd; positivity
  refine (pow_left_inj₀ lhs0 rhs0 two_ne_zero).mp ?_
  unfold offDiagonal dd
  rw [mul_pow, mul_pow, Real.sq_sqrt hk, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have := choose_rel m k h1 h2
  linear_combination (k : ℝ) * this

lemma odB (m k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ m) :
    offDiagonal m k = ((m : ℝ) - k + 1) * dd m (k - 1) / dd m k := by
  have hp := dd_pos m k h2
  have hp' := dd_pos m (k - 1) (by omega)
  rw [odA m k h1 h2]
  rw [div_eq_div_iff hp'.ne' hp.ne']
  unfold dd
  have e1 := Real.mul_self_sqrt (show (0:ℝ) ≤ m.choose k by positivity)
  have e2 := Real.mul_self_sqrt (show (0:ℝ) ≤ m.choose (k - 1) by positivity)
  have := choose_rel m k h1 h2
  linear_combination (k : ℝ) * e1 - ((m : ℝ) - k + 1) * e2 - this

end OMA.W271

namespace OMA.W271
open Matrix Polynomial OMA.S_mo_503528

noncomputable def cN (m : ℕ) (A B : ℝ) (a b : ℕ) : ℝ :=
  if a ≤ b then Real.sqrt ((m.choose a : ℝ) / (m.choose b : ℝ)) * ((m - a).choose (b - a) : ℝ) *
    A ^ a * B ^ (b - a) else 0

lemma corr_apply (m l : ℕ) (s : ℝ) (i j : Fin (l + 1)) :
    correction m l s i j = cN m (parameterA s) (parameterB s) i.val j.val := by
  unfold OMA.S_mo_503528.correction cN
  simp only [of_apply, Fin.le_iff_val_le_val]

lemma cN_eq (m : ℕ) (A B : ℝ) (a b : ℕ) : cN m A B a b = dd m a / dd m b * ch m A B a b := by
  unfold cN dd ch
  split_ifs
  · rw [Real.sqrt_div' _ (Nat.cast_nonneg _)]; ring
  · simp

lemma extRow (m l : ℕ) (s : ℝ) (i : Fin (l + 1)) (u : ℕ) (hu : u < l + 1) :
    ext (fun t => correction m l s i t) u = cN m (parameterA s) (parameterB s) i.val u := by
  simp [ext, hu, corr_apply]

lemma extCol (m l : ℕ) (s : ℝ) (j : Fin (l + 1)) (u : ℕ) :
    ext (fun t => correction m l s t j) u = cN m (parameterA s) (parameterB s) u j.val := by
  unfold ext
  split_ifs with h
  · simp [corr_apply]
  · unfold cN; rw [if_neg (by omega)]

lemma entry (m l i j : ℕ) (A B : ℝ) (hAB : A ^ 2 = 1 - B ^ 2) (hlm : l ≤ m) (hi : i ≤ l)
    (hj : j < l) :
    offDiagonal m j * cN m A B i (j - 1) + offDiagonal m (j + 1) * cN m A B i (j + 1) =
      A * (offDiagonal m i * cN m A B (i - 1) j + offDiagonal m (i + 1) * cN m A B (i + 1) j) +
        ((m : ℝ) * B - 2 * i * B) * cN m A B i j := by
  have hR := R m i j A B hAB (by omega)
  have di := dd_pos m i (by omega)
  have dj := dd_pos m j (by omega)
  have Ta : offDiagonal m j * cN m A B i (j - 1) =
      dd m i / dd m j * (if 1 ≤ j then ch m A B i (j - 1) * ((m : ℝ) - j + 1) else 0) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; rw [od_zero]; simp
    · rw [if_pos (show 1 ≤ j by omega), odB m j h (by omega), cN_eq]
      have := dd_pos m (j - 1) (by omega)
      field_simp
  have Tb : offDiagonal m (j + 1) * cN m A B i (j + 1) =
      dd m i / dd m j * (ch m A B i (j + 1) * ((j : ℝ) + 1)) := by
    rw [odA m (j + 1) (by omega) (by omega), cN_eq]
    have := dd_pos m (j + 1) (by omega)
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  have Tc : offDiagonal m i * cN m A B (i - 1) j = dd m i / dd m j * ((i : ℝ) * ch m A B (i - 1) j) := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [od_zero]; simp
    · rw [odA m i h (by omega), cN_eq]
      have := dd_pos m (i - 1) (by omega)
      field_simp
  have Td : offDiagonal m (i + 1) * cN m A B (i + 1) j =
      dd m i / dd m j * (((m : ℝ) - i) * ch m A B (i + 1) j) := by
    by_cases h : i + 1 ≤ m
    · rw [odB m (i + 1) (by omega) h, cN_eq]
      have := dd_pos m (i + 1) h
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
    · unfold cN; rw [ch_zero _ _ _ _ _ (by omega), if_neg (by omega)]; simp
  rw [Ta, Tb, Tc, Td, cN_eq m A B i j]
  linear_combination (dd m i / dd m j) * hR

end OMA.W271

namespace OMA.W271
open Matrix Polynomial OMA.S_mo_503528

noncomputable def Mm (m l : ℕ) (s : ℝ) : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ :=
  parameterA s • base m l + diagonal (fun i : Fin (l + 1) =>
    (m : ℝ) * parameterB s - 2 * (i.val : ℝ) * parameterB s)

lemma inter (m l : ℕ) (s : ℝ) (hAB : parameterA s ^ 2 = 1 - parameterB s ^ 2) (hlm : l ≤ m)
    (w : Fin (l + 1) → ℝ) (hw : w (Fin.last l) = 0) :
    correction m l s *ᵥ (base m l *ᵥ w) = Mm m l s *ᵥ (correction m l s *ᵥ w) := by
  rw [mulVec_mulVec, mulVec_mulVec]
  funext i
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = Fin.last l
  · subst hj; rw [hw]; simp
  · congr 1
    have hjl : j.val < l := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hj (Fin.ext h))
    rw [mul_apply, Mm, add_mul, Matrix.add_apply, smul_mul, Matrix.smul_apply, diagonal_mul, mul_apply]
    have e1 : ∑ t, correction m l s i t * base m l t j =
        ∑ t, base m l j t * (fun t => correction m l s i t) t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [base_symm]; ring
    rw [e1, sum_base, extRow m l s i _ (by omega), extRow m l s i _ (by omega),
      sum_base m l i (fun t => correction m l s t j), extCol, extCol, corr_apply, smul_eq_mul]
    exact entry m l i.val j.val _ _ hAB hlm (by omega) hjl

noncomputable def q (g : ℕ → ℝ) (k : ℕ) : ℝ[X] := ∏ t ∈ Finset.range k, (X - C (g t))

lemma step {l : ℕ} (N : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ) (g : ℕ → ℝ) (k : ℕ)
    (x : Fin (l + 1) → ℝ) :
    aeval N (q g (k + 1)) *ᵥ x = N *ᵥ (aeval N (q g k) *ᵥ x) - g k • (aeval N (q g k) *ᵥ x) := by
  rw [q, Finset.prod_range_succ_comm, map_mul, ← mulVec_mulVec, ← q]
  simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  rw [sub_mulVec, smul_mulVec, one_mulVec]

lemma eig {l : ℕ} (N : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ) (g : ℕ → ℝ)
    (v : Fin (l + 1) → ℝ) (μ : ℝ) (hv : N *ᵥ v = μ • v) (k : ℕ) :
    aeval N (q g k) *ᵥ v = (q g k).eval μ • v := by
  induction k with
  | zero => simp [q]
  | succ k ih =>
    rw [step, ih, mulVec_smul, hv]
    simp only [q, Finset.prod_range_succ_comm, eval_mul, eval_sub, eval_X, eval_C]
    rw [smul_smul, smul_smul, ← sub_smul]
    congr 1; ring



end OMA.W271

open Matrix Polynomial OMA.S_mo_503528 OMA.W271 in
theorem OMA.solution : type_of% @OMA.S_mo_503528.main := by
  intro m l s hlm hs0 hs1 ev vec hmono heig
  have hss : 0 < s * (1 - s) := mul_pos hs0 (by linarith)
  have hA : 0 < parameterA s := by
    unfold parameterA; exact mul_pos two_pos (Real.sqrt_pos.mpr hss)
  have hAB : parameterA s ^ 2 = 1 - parameterB s ^ 2 := by
    unfold parameterA parameterB; rw [mul_pow, Real.sq_sqrt hss.le]; ring
  set A := parameterA s with hAdef
  set B := parameterB s with hBdef
  have hMv : ∀ i, Mm m l s *ᵥ vec i = (ev i * A + (m : ℝ) * B) • vec i := by
    intro i
    have hM : Mm m l s = A • shifted m l s + ((m : ℝ) * B) • (1 : Matrix (Fin (l + 1)) (Fin (l + 1)) ℝ) := by
      ext a b
      simp only [Mm, shifted, Matrix.add_apply, Matrix.smul_apply, diagonal_apply, one_apply, smul_eq_mul]
      rw [show parameterA s = A from rfl, show parameterB s = B from rfl]
      split_ifs
      · field_simp; ring
      · ring
    rw [hM, add_mulVec, smul_mulVec, smul_mulVec, heig, one_mulVec, smul_smul, ← add_smul]
    congr 1; ring
  set g : ℕ → ℝ := fun t => if h : t < l + 1 then ev ⟨t, h⟩ * A + (m : ℝ) * B else 0 with hg
  have hp : filterPolynomial m l s ev = q g l := by
    unfold filterPolynomial q
    rw [← Fin.prod_univ_eq_prod_range (fun t => X - C (g t)) l]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hg, dif_pos (show i.val < l + 1 by omega)]
    rfl
  set e0 : Fin (l + 1) → ℝ := Pi.single 0 1 with he0
  have claim : ∀ k, k ≤ l →
      (∀ j : Fin (l + 1), k < j.val → (aeval (base m l) (q g k) *ᵥ e0) j = 0) ∧
      (∀ j : Fin (l + 1), j.val = k →
        (aeval (base m l) (q g k) *ᵥ e0) j = ∏ t ∈ Finset.range k, offDiagonal m (t + 1)) ∧
      correction m l s *ᵥ (aeval (base m l) (q g k) *ᵥ e0) = aeval (Mm m l s) (q g k) *ᵥ e0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [q, Finset.range_zero, Finset.prod_empty, map_one, one_mulVec]
      refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
      · rw [he0, Pi.single_apply, if_neg]; intro h; rw [h] at hj; simp at hj
      · rw [he0, Pi.single_apply, if_pos (Fin.ext hj)]
      · funext i
        rw [he0, mulVec_single_one, col_apply, corr_apply, Pi.single_apply]
        unfold cN
        by_cases hi : i = 0
        · subst hi; simp
        · rw [if_neg hi, if_neg]; intro h; apply hi; ext; simp at h; simp [h]
    | succ k ih =>
      intro hk
      obtain ⟨ha, hb, hc⟩ := ih (by omega)
      set W := aeval (base m l) (q g k) *ᵥ e0 with hW
      have hext : ∀ u, k < u → W271.ext W u = 0 := by
        intro u hu; unfold W271.ext; split_ifs with h
        · exact ha ⟨u, h⟩ hu
        · rfl
      have hBW : ∀ j : Fin (l + 1), (base m l *ᵥ W) j =
          offDiagonal m j.val * W271.ext W (j.val - 1) + offDiagonal m (j.val + 1) * W271.ext W (j.val + 1) := by
        intro j; rw [← sum_base]; rfl
      refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
      · rw [step, ← hW, Pi.sub_apply, Pi.smul_apply, hBW, hext _ (by omega), hext _ (by omega),
          ha j (by omega)]
        simp
      · have : W271.ext W k = ∏ t ∈ Finset.range k, offDiagonal m (t + 1) := by
          unfold W271.ext; rw [dif_pos (by omega)]; exact hb _ rfl
        rw [step, ← hW, Pi.sub_apply, Pi.smul_apply, hBW, ha j (by omega), hj,
          hext (k + 1 + 1) (by omega), Nat.add_sub_cancel, this, Finset.prod_range_succ]
        simp; ring
      · rw [step, step, ← hW, mulVec_sub, mulVec_smul, inter m l s hAB hlm W (ha _ (by simp; omega)), hc]
  obtain ⟨-, hb, hc⟩ := claim l le_rfl
  set U := aeval (Mm m l s) (q g l) *ᵥ e0 with hU
  have hUsum : U = ((vec.repr e0 (Fin.last l)) * (q g l).eval (ev (Fin.last l) * A + (m : ℝ) * B))
      • vec (Fin.last l) := by
    rw [hU]
    conv_lhs => rw [← vec.sum_repr e0]
    rw [mulVec_sum, Finset.sum_eq_single (Fin.last l)]
    · rw [mulVec_smul, eig _ g _ _ (hMv _), smul_smul]
    · intro i _ hi
      rw [mulVec_smul, eig _ g _ _ (hMv _)]
      have hil : i.val < l := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hi (Fin.ext h))
      have : (q g l).eval (ev i * A + (m : ℝ) * B) = 0 := by
        unfold q
        rw [eval_prod]
        apply Finset.prod_eq_zero (Finset.mem_range.mpr hil)
        simp [hg, Nat.le_of_lt_succ i.isLt]
      rw [this]; simp
    · simp
  refine ⟨(vec.repr e0 (Fin.last l)) * (q g l).eval (ev (Fin.last l) * A + (m : ℝ) * B), ?_,
    by rw [hp, hc, hUsum]⟩
  intro hc0
  have hU0 : (correction m l s *ᵥ (aeval (base m l) (q g l) *ᵥ e0)) (Fin.last l) = 0 := by
    rw [hc, hUsum, hc0]; simp
  have hbl := hb (Fin.last l) (by simp)
  generalize aeval (base m l) (q g l) *ᵥ e0 = Wl at hU0 hbl
  simp only [mulVec, dotProduct] at hU0
  rw [Finset.sum_eq_single (Fin.last l)] at hU0
  · rw [corr_apply, hbl] at hU0
    unfold cN at hU0
    have hch : (m.choose l : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hlm).ne'
    simp only [Fin.val_last, le_refl, if_true, Nat.sub_self, Nat.choose_zero_right, pow_zero,
      div_self hch, Real.sqrt_one, Nat.cast_one, mul_one, one_mul] at hU0
    rcases mul_eq_zero.mp hU0 with h | h
    · exact (pow_pos hA l).ne' h
    · rw [Finset.prod_eq_zero_iff] at h
      obtain ⟨t, ht, h⟩ := h
      rw [Finset.mem_range] at ht
      unfold offDiagonal at h
      rw [Real.sqrt_eq_zero'] at h
      have : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) * ((m : ℝ) - ((t + 1 : ℕ) : ℝ) + 1) := by
        have : ((t + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (show t + 1 ≤ m by omega)
        apply mul_pos <;> [positivity; linarith]
      linarith
  · intro t _ ht
    rw [corr_apply]; unfold cN
    rw [if_neg]; · simp
    intro h; apply ht; ext; simp at h ⊢; omega
  · simp
