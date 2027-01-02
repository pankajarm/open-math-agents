import OMAStatements.S_mo_187807_c2
import Mathlib

namespace OMA.S_mo_187807_c2

lemma dirac_sq (p : Fin 3 → ℝ) (v : Fin 2 → ℂ) :
    (dirac p).mulVec ((dirac p).mulVec v) = ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ) • v := by
  have hI := Complex.I_sq
  ext i
  fin_cases i
  · simp [dirac, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-(p 1 : ℂ) ^ 2 * v 0) * hI
  · simp [dirac, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-(p 1 : ℂ) ^ 2 * v 1) * hI

lemma sq_of_modeDim {a : Hol} {t : ℝ} {k : Fin 3 → ℤ} (h : modeDim a t k ≠ 0) :
    mom a k 0 ^ 2 + mom a k 1 ^ 2 + mom a k 2 ^ 2 = t ^ 2 := by
  have h1 : Module.End.eigenspace (Matrix.toLin' (dirac (mom a k))) (t : ℂ) ≠ ⊥ := by
    intro h2
    apply h
    unfold modeDim
    rw [h2, finrank_bot]
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
  have h3 := dirac_sq (mom a k) v
  rw [hv, Matrix.mulVec_smul, hv, smul_smul] at h3
  have h4 := smul_left_injective ℂ hv0 h3
  have : ((t * t : ℝ) : ℂ) = ((mom a k 0 ^ 2 + mom a k 1 ^ 2 + mom a k 2 ^ 2 : ℝ) : ℂ) := by
    rw [← h4]; push_cast; rfl
  have := Complex.ofReal_injective this
  linarith [this]

lemma fin_modes (a : Hol) (t : ℝ) : {k | modeDim a t k ≠ 0}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|t| + 1)
  refine (Set.Finite.pi' (fun _ : Fin 3 => Set.finite_Icc (-(N : ℤ)) N)).subset ?_
  intro k hk i
  have h := sq_of_modeDim hk
  have h1 : mom a k i ^ 2 ≤ t ^ 2 := by
    rw [← h]
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (mom a k 0), sq_nonneg (mom a k 1), sq_nonneg (mom a k 2)]
  have h2 := sq_le_sq.1 h1
  have h3 := abs_le.1 h2
  have h4 : 0 ≤ (if a i then (0 : ℝ) else 1 / 2) ∧ (if a i then (0 : ℝ) else 1 / 2) ≤ 1 := by
    split_ifs <;> norm_num
  unfold mom at h3
  constructor
  · have : (-(N : ℝ)) ≤ k i := by linarith [h3.1, h4.2]
    exact_mod_cast this
  · have : (k i : ℝ) ≤ N := by linarith [h3.2, h4.1]
    exact_mod_cast this

/-- The mode with the opposite momentum. -/
def flip (a : Hol) : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) where
  toFun k i := if a i then - k i else - k i - 1
  invFun k i := if a i then - k i else - k i - 1
  left_inv k := by ext i; by_cases h : a i <;> simp [h]
  right_inv k := by ext i; by_cases h : a i <;> simp [h]

lemma mom_flip (a : Hol) (k : Fin 3 → ℤ) : mom a (flip a k) = - mom a k := by
  ext i
  by_cases h : a i
  · simp [mom, flip, h]
  · simp [mom, flip, h]; ring

lemma dirac_neg (p : Fin 3 → ℝ) : dirac (-p) = - dirac p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dirac] <;> ring

lemma mult_neg (a : Hol) (t : ℝ) : mult a t = mult a (-t) := by
  unfold mult
  rw [← finsum_comp_equiv (flip a)]
  refine finsum_congr fun k => ?_
  unfold modeDim
  rw [mom_flip, dirac_neg]
  have : Module.End.eigenspace (Matrix.toLin' (-dirac (mom a k))) ((t : ℝ) : ℂ) =
      Module.End.eigenspace (Matrix.toLin' (dirac (mom a k))) (((-t : ℝ)) : ℂ) := by
    ext v
    rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, map_neg]
    simp only [LinearMap.neg_apply, Complex.ofReal_neg, neg_smul]
    exact neg_eq_iff_eq_neg
  rw [this]

lemma xi_eq (a : Hol) : xi a = if a = fun _ => true then 1 else 0 := by
  have key : ∀ k, modeDim a 0 k ≠ 0 → (a = fun _ => true) ∧ k = 0 := by
    intro k hk
    have h := sq_of_modeDim hk
    have h0 : ∀ i, mom a k i = 0 := by
      intro i
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (mom a k 0), sq_nonneg (mom a k 1), sq_nonneg (mom a k 2)]
    have h1 : ∀ i, a i = true := by
      intro i
      by_contra hc
      have h2 := h0 i
      simp only [mom, hc] at h2
      have h3 : ((2 * k i + 1 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by push_cast; simp at h2; linarith
      have h4 : 2 * k i + 1 = 0 := by exact_mod_cast h3
      omega
    refine ⟨funext h1, funext fun i => ?_⟩
    have h2 := h0 i
    simp only [mom, h1 i] at h2
    simpa using h2
  split_ifs with h
  · subst h
    unfold xi mult
    rw [finsum_eq_single _ 0 (fun k hk => by
      by_contra hc
      exact hk (key k hc).2)]
    have : dirac (mom (fun _ => true) 0) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [dirac, mom]
    unfold modeDim
    rw [this]
    have h2 : Module.End.eigenspace (Matrix.toLin' (0 : Matrix (Fin 2) (Fin 2) ℂ)) ((0 : ℝ) : ℂ) = ⊤ := by
      ext v
      simp [Module.End.mem_eigenspace_iff]
    rw [h2, finrank_top]
    simp
  · unfold xi mult
    have : ∀ k, modeDim a 0 k = 0 := fun k => by
      by_contra hc
      exact h (key k hc).1
    simp [this]

lemma triv_iff (a b : Hol) : (prodHol a b = fun _ => true) ↔ a = b := by
  constructor
  · intro h
    ext i
    have := congrFun h i
    simp only [prodHol, beq_iff_eq] at this
    rw [this]
  · rintro rfl
    ext i
    simp [prodHol]

lemma xi_self (a : Hol) : xi (prodHol a a) = 1 := by
  rw [xi_eq, if_pos ((triv_iff a a).2 rfl)]

lemma holP2_ge {i : ℕ} (h : 8 ≤ i) : holP2 i = fun _ => true := by
  simp [holP2, Nat.not_lt.2 h]

lemma vec1 (n : ℕ) : xiVec holP1 n = n := by
  have h : ∀ i, xi (holP1 i) = 1 := fun i => by rw [xi_eq, if_pos (show holP1 i = fun _ => true from rfl)]
  simp [xiVec, h]

lemma vec2 (n : ℕ) (hn : 8 ≤ n) : xiVec holP2 n = n - 7 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [xiVec, xi_eq]
    rw [show (∑ x ∈ Finset.range 8, if holP2 x = (fun _ => true) then (1 : ℝ) else 0)
      = ((∑ x ∈ Finset.range 8, if holP2 x = (fun _ => true) then 1 else 0 : ℕ) : ℝ) by push_cast; rfl]
    rw [show (∑ x ∈ Finset.range 8, if holP2 x = (fun _ => true) then 1 else 0 : ℕ) = 1 by decide]
    norm_num
  | succ m hm ih =>
    have : xiVec holP2 (m + 1) = xiVec holP2 m + xi (holP2 m) := by
      simp [xiVec, Finset.sum_range_succ]
    rw [this, ih, xi_eq, holP2_ge hm]
    push_cast
    simp; ring

lemma adj_succ (L : ℕ → Hol) (n : ℕ) :
    xiAdj L (n + 1) = xiAdj L n + ∑ i ∈ Finset.range n, xi (prodHol (L i) (L n)) := by
  simp [xiAdj, Finset.sum_range_succ]

lemma adj_diff (n : ℕ) (hn : 8 ≤ n) : xiAdj holP1 n - xiAdj holP2 n = 7 * ((n : ℝ) - 4) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : xiAdj holP1 8 = 28 := by
      have h : ∀ i j, xi (prodHol (holP1 i) (holP1 j)) = 1 := fun i j => xi_self _
      simp only [xiAdj, h]
      norm_num [Finset.sum_range_succ]
    have h2 : xiAdj holP2 8 = 0 := by
      simp only [xiAdj, xi_eq, triv_iff]
      refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
      have : ∀ j ∈ Finset.range 8, ∀ i ∈ Finset.range j, holP2 i ≠ holP2 j := by decide
      rw [if_neg (this j hj i hi)]
    rw [h1, h2]; norm_num
  | succ m hm ih =>
    rw [adj_succ, adj_succ]
    have h1 : ∑ i ∈ Finset.range m, xi (prodHol (holP1 i) (holP1 m)) = m := by
      have h : ∀ i j, xi (prodHol (holP1 i) (holP1 j)) = 1 := fun i j => xi_self _
      simp [h]
    have h2 : ∑ i ∈ Finset.range m, xi (prodHol (holP2 i) (holP2 m)) = m - 7 := by
      rw [← vec2 m hm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [xi_eq, xi_eq]
      have := triv_iff (holP2 i) (holP2 m)
      rw [holP2_ge hm] at this ⊢
      simp only [this]
    rw [h1, h2]
    push_cast
    linarith

theorem mainP : type_of% @main := by
  refine ⟨fun a t => ⟨fin_modes a t, mult_neg a t⟩, xi_eq, fun n hn => ?_⟩
  have hv : xiVec holP1 n - xiVec holP2 n = 7 := by rw [vec1, vec2 n hn]; ring
  have ha := adj_diff n hn
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨hv, ha, ⟨3, by rw [hv]; norm_num⟩, ?_, ⟨3, by rw [hv]; norm_num⟩, ⟨3 * n - 13, by rw [ha]; push_cast; ring⟩⟩
  rw [ha]
  constructor
  · rintro ⟨z, hz⟩
    have h2 : ((n : ℝ) - 2) ≠ 0 := by linarith
    have h3 : 7 * ((n : ℝ) - 4) = (1 / 2 + z) * (2 * ((n : ℝ) - 2)) := by
      rw [← hz]; field_simp
    have h4 : (3 - z) * ((n : ℤ) - 2) = 7 := by
      have : ((3 - z : ℤ) : ℝ) * ((n : ℝ) - 2) = 7 := by push_cast; linarith
      exact_mod_cast this
    have h5 : 6 ≤ (n : ℤ) - 2 := by omega
    have h6 : 0 < 3 - z := by
      by_contra hc
      have : 3 - z ≤ 0 := not_lt.1 hc
      nlinarith
    have h7 : 3 - z < 2 := by
      by_contra hc
      have : 2 ≤ 3 - z := not_lt.1 hc
      nlinarith
    have h8 : 3 - z = 1 := by omega
    rw [h8] at h4
    omega
  · rintro rfl
    exact ⟨2, by norm_num⟩

end OMA.S_mo_187807_c2

theorem OMA.solution : type_of% @OMA.S_mo_187807_c2.main := @OMA.S_mo_187807_c2.mainP
