import OMAStatements.S_mo_444864

namespace OMA.S_mo_444864.Sol3
open MvPolynomial OMA.S_mo_444864

theorem D_nil {n : ℕ} (f : A n) : D [] f = f := rfl
theorem D_cons {n : ℕ} (i : V n) (l : List (V n)) (f : A n) : D (i :: l) f = D l (pderiv i f) := rfl
theorem D_zero {n : ℕ} (l : List (V n)) : D l (0 : A n) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [D_cons, map_zero, ih]

theorem pd_deg {n : ℕ} (i : V n) (f : A n) : (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  by_cases h : s i = 0
  · simp [h]
  · refine (totalDegree_monomial_le _ _).trans ?_
    have h1 : (s.sum fun _ e => e) ≤ f.totalDegree := le_totalDegree hs
    have h2 : (s - Finsupp.single i 1).sum (fun _ e => e) + 1 = s.sum fun _ e => e := by
      have hs' : s = (s - Finsupp.single i 1) + Finsupp.single i 1 := by
        ext j; by_cases hj : j = i
        · subst hj; simp; omega
        · simp [Ne.symm hj]
      conv_rhs => rw [hs']
      rw [Finsupp.sum_add_index' (by simp) (by intros; rfl)]
      simp
    have h3 : ((s - Finsupp.single i 1).sum fun _ e => e) = (s - Finsupp.single i 1).sum (fun _ => id) := rfl
    have h4 : (s.sum fun _ e => e) = s.sum (fun _ => id) := rfl
    omega

theorem D_vanish {n : ℕ} (l : List (V n)) (f : A n) (h : f.totalDegree < l.length) : D l f = 0 := by
  induction l generalizing f with
  | nil => simp at h
  | cons i l ih =>
    rw [D_cons]
    by_cases h0 : f.totalDegree = 0
    · rw [totalDegree_eq_zero_iff_eq_C] at h0
      rw [h0, pderiv_C, D_zero]
    · apply ih
      have := pd_deg i f
      simp at h
      omega

theorem bi_vanish {n : ℕ} (k : ℕ) (f g : A n) (h : f.totalDegree < k) : bi k f g = 0 := by
  unfold bi
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [D_vanish _ f (by simpa using h)]
  simp

theorem sgn_flip {k : ℕ} (a : Fin k → Bool) :
    (∏ i, if !(a i) then (-1 : ℂ) else 1) = (-1) ^ k * ∏ i, if a i then (-1 : ℂ) else 1 := by
  have : ∀ i, (if !(a i) then (-1 : ℂ) else 1) = -1 * (if a i then (-1 : ℂ) else 1) := by
    intro i; cases a i <;> simp
  simp_rw [this, Finset.prod_mul_distrib]
  simp

theorem bi_swap {n : ℕ} (k : ℕ) (f g : A n) : bi k g f = ((-1 : ℂ) ^ k) • bi k f g := by
  unfold bi
  let e : (Fin k → V n) ≃ (Fin k → V n) :=
    { toFun := fun a i => ((a i).1, !(a i).2), invFun := fun a i => ((a i).1, !(a i).2),
      left_inv := fun a => by funext i; simp, right_inv := fun a => by funext i; simp }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [e, Equiv.coe_fn_mk, Bool.not_not, Prod.mk.eta]
  rw [sgn_flip (fun i => (a i).2), smul_smul, mul_comm (D _ g)]

theorem mstar_range {n : ℕ} (t : ℂ) (f g : A n) (M : ℕ) (h : ∀ k, M ≤ k → bi k f g = 0) :
    mstar t f g = ∑ k ∈ Finset.range M, (t ^ k / k.factorial) • bi k f g := by
  unfold mstar
  have e1 : ∀ N, N ≤ max (f.totalDegree + g.totalDegree + 1) M → (∀ k, N ≤ k → bi k f g = 0) →
      ∑ k ∈ Finset.range N, (t ^ k / k.factorial) • bi k f g =
      ∑ k ∈ Finset.range (max (f.totalDegree + g.totalDegree + 1) M), (t ^ k / k.factorial) • bi k f g := by
    intro N hN hv
    refine Finset.sum_subset (Finset.range_subset_range.mpr hN) fun k _ hk => ?_
    rw [hv k (by simpa using hk), smul_zero]
  rw [e1 _ (le_max_left _ _) (fun k hk => bi_vanish k f g (by omega)), e1 M (le_max_right _ _) h]

theorem sum_pi_succ {α : Type} [Fintype α] {k : ℕ} (F : (Fin (k+1) → α) → A 1) :
    ∑ a, F a = ∑ x : α, ∑ b : Fin k → α, F (Fin.cons x b) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ (fun _ => rfl)).symm

end OMA.S_mo_444864.Sol3

namespace OMA.S_mo_444864.Sol3
open MvPolynomial OMA.S_mo_444864

theorem part1 : ∀ (n : ℕ) (t : ℂ) (f g : A n), g.totalDegree ≤ 2 → mcomm t f g = (2 * t) • bi 1 f g := by
  intro n t f g hg
  have h3 : ∀ k, 3 ≤ k → bi k g f = 0 := fun k hk => bi_vanish k g f (by omega)
  unfold mcomm
  rw [mstar_range t f g 3 (fun k hk => by rw [bi_swap k g f, h3 k hk, smul_zero]), mstar_range t g f 3 h3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [bi_swap 0 f g, bi_swap 1 f g, bi_swap 2 f g]
  simp only [pow_zero, pow_one, one_smul, Nat.factorial, neg_smul, Nat.cast_one]
  norm_num
  rw [two_mul, add_smul]

@[simp] theorem pd2 (i : V 1) : pderiv i (2 : MvPolynomial (V 1) ℂ) = 0 := by
  rw [show (2 : MvPolynomial (V 1) ℂ) = C 2 from (map_ofNat C 2).symm]; exact pderiv_C
@[simp] theorem pd3 (i : V 1) : pderiv i (3 : MvPolynomial (V 1) ℂ) = 0 := by
  rw [show (3 : MvPolynomial (V 1) ℂ) = C 3 from (map_ofNat C 3).symm]; exact pderiv_C

abbrev x : V 1 := (0, false)
abbrev p : V 1 := (0, true)

theorem bi0 (G : A 1) : bi 0 H G = H * G := by
  unfold bi; simp [D_nil]
theorem bi1 (G : A 1) : bi 1 H G = 3 * X x ^ 2 * pderiv p G - 3 * X p ^ 2 * pderiv x G := by
  unfold bi; rw [sum_pi_succ]
  simp [Fintype.sum_prod_type, List.ofFn_succ, D_cons, D_nil, H, Fin.prod_univ_succ]
  ring
theorem bi2 (G : A 1) : bi 2 H G = 6 * X x * D [p, p] G + 6 * X p * D [x, x] G := by
  unfold bi; rw [sum_pi_succ]; simp only [sum_pi_succ (k := 0)]
  simp [Fintype.sum_prod_type, List.ofFn_succ, D_cons, D_nil, H, Fin.prod_univ_succ]
  ring
theorem bi3 (G : A 1) : bi 3 H G = 6 * D [p, p, p] G - 6 * D [x, x, x] G := by
  unfold bi; rw [sum_pi_succ]; simp only [sum_pi_succ (k := 1), sum_pi_succ (k := 0)]
  simp [Fintype.sum_prod_type, List.ofFn_succ, D_cons, D_nil, H, Fin.prod_univ_succ]
  ring

theorem degH : H.totalDegree ≤ 3 := by
  unfold H
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    exact (totalDegree_pow _ _).trans (by rw [totalDegree_X])

theorem mstarH (t : ℂ) (G : A 1) : mstar t H G = ∑ k ∈ Finset.range 4, (t ^ k / k.factorial) • bi k H G :=
  mstar_range t H G 4 (fun k hk => bi_vanish k H G (by have := degH; omega))
theorem mstarH' (t : ℂ) (G : A 1) : mstar t G H = ∑ k ∈ Finset.range 4, (t ^ k / k.factorial) • ((-1 : ℂ) ^ k • bi k H G) := by
  rw [mstar_range t G H 4 (fun k hk => by rw [bi_swap, bi_vanish k H G (by have := degH; omega), smul_zero])]
  exact Finset.sum_congr rfl fun k _ => by rw [bi_swap k H G]

theorem mcommH (t : ℂ) (G : A 1) : mcomm t H G = (2 * t) • bi 1 H G + (t ^ 3 / 3) • bi 3 H G := by
  unfold mcomm; rw [mstarH, mstarH']
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.factorial]; norm_num
  rw [two_mul, add_smul, show t ^ 3 / 3 = t ^ 3 / 6 + t ^ 3 / 6 by ring, add_smul]; abel

end OMA.S_mo_444864.Sol3

open OMA.S_mo_444864.Sol3 MvPolynomial OMA.S_mo_444864 in
theorem OMA.solution : type_of% @OMA.S_mo_444864.main := by
  refine ⟨part1, ?_, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · rw [bi1]; simp [H, D_cons, D_nil]; ring
  · rw [mcommH, bi1, bi3]
    intro h
    have := congrArg (MvPolynomial.eval (fun v : V 1 => if v.2 then (1 : ℂ) else 0)) h
    simp [H, D_cons, D_nil] at this
    norm_num at this
    exact ht (by simpa using this)
  · rw [mstarH]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, bi0, bi1, bi2, bi3]
    simp [H, D_cons, D_nil, Nat.factorial]
    simp only [smul_eq_C_mul]
    rw [show (C 36 : A 1) = 36 from map_ofNat C 36]
    have hb : (2 : A 1) * C (t ^ 2 / 2) = (C t) ^ 2 := by
      rw [← map_ofNat C 2, ← map_mul, ← map_pow]; congr 1; field_simp
    linear_combination (36 * X x * X p) * hb
  · rw [mcommH, bi1, bi3]
    simp [H, D_cons, D_nil]
    simp only [smul_eq_C_mul]
    rw [show (C 36 : A 1) = 36 from map_ofNat C 36]
    have hd : (3 : A 1) * C (t ^ 3 / 3) = (C t) ^ 3 := by
      rw [← map_ofNat C 3, ← map_mul, ← map_pow]; congr 1; field_simp
    rw [show (C (2 * t) : A 1) = 2 * C t by rw [map_mul, map_ofNat]]
    linear_combination (216 * (X p ^ 3 - X x ^ 3)) * hd
