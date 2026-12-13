import OMAStatements.S_mo_19982
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210w6_19982

open MvPolynomial Finset

theorem det_le_perm {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) :
    M.det.natAbs ≤ ∑ σ : Equiv.Perm n, ∏ i : n, (M (σ i) i).natAbs := by
  have h : |M.det| ≤ ∑ σ : Equiv.Perm n, ∏ i : n, |M (σ i) i| := by
    rw [Matrix.det_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      rw [h] <;> simp [Finset.abs_prod]
  have key : ((M.det.natAbs : ℕ) : ℤ) ≤
      ((∑ σ : Equiv.Perm n, ∏ i : n, (M (σ i) i).natAbs : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]
    push_cast
    simpa [Int.natCast_natAbs] using h
  exact_mod_cast key

theorem perm_le_prod {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) :
    (∑ σ : Equiv.Perm n, ∏ i : n, (M (σ i) i).natAbs) ≤ ∏ i : n, ∑ j : n, (M j i).natAbs := by
  rw [Finset.prod_univ_sum]
  have e : (∑ σ : Equiv.Perm n, ∏ i : n, (M (σ i) i).natAbs) =
      ∑ x ∈ (Finset.univ : Finset (Equiv.Perm n)).map
        ⟨fun σ : Equiv.Perm n => (σ : n → n), DFunLike.coe_injective⟩, ∏ i : n, (M (x i) i).natAbs := by
    rw [Finset.sum_map]; rfl
  rw [e]
  exact Finset.sum_le_sum_of_subset (by intro x _; simp)

theorem det_le_cols {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ) :
    M.det.natAbs ≤ ∏ i : n, ∑ j : n, (M j i).natAbs :=
  (det_le_perm M).trans (perm_le_prod M)

theorem part2 : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) (p : ℕ),
      M.det ≠ 0 →
      (p : ℤ) ∣ M.det →
      p ≤ M.det.natAbs ∧
      M.det.natAbs ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (M (σ i) i).natAbs ∧
      (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (M (σ i) i).natAbs) ≤
        ∏ i : Fin n, ∑ j : Fin n, (M j i).natAbs := by
  intro n M p h0 hp
  refine ⟨?_, det_le_perm M, perm_le_prod M⟩
  have : p ∣ M.det.natAbs := Int.natCast_dvd.mp hp
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr h0) this


/-- Degree-`D` monomials in three variables. -/
noncomputable def rows (D : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (Finset.univ : Finset (Fin 3)).finsuppAntidiag D

theorem mem_rows (D : ℕ) (m : Fin 3 →₀ ℕ) : m ∈ rows D ↔ m 0 + m 1 + m 2 = D := by
  simp [rows, Fin.sum_univ_three]

theorem card_rows (D : ℕ) : (rows D).card = (D + 2).choose 2 := by
  rw [rows, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [show 3 + D - 1 = D + 2 by omega]
  exact Nat.choose_symm_add

theorem deg_add (a b : Fin 3 →₀ ℕ) :
    (a + b) 0 + (a + b) 1 + (a + b) 2 = (a 0 + a 1 + a 2) + (b 0 + b 1 + b 2) := by
  simp only [Finsupp.add_apply]; ring

theorem deg_single (v : Fin 3) (k : ℕ) :
    (Finsupp.single v k) 0 + (Finsupp.single v k) 1 + (Finsupp.single v k) 2 = k := by
  fin_cases v <;> simp

theorem deg_sub (a m : Fin 3 →₀ ℕ) (h : a ≤ m) :
    (m - a) 0 + (m - a) 1 + (m - a) 2 + (a 0 + a 1 + a 2) = m 0 + m 1 + m 2 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Finsupp.tsub_apply]
  omega

section Macaulay

variable (d : ℕ) (F : MvPolynomial (Fin 3) ℤ)

/-- Column polynomial `X^α ∂_v F` of the Macaulay matrix. -/
noncomputable def colP (c : Fin 3 × (Fin 3 →₀ ℕ)) : MvPolynomial (Fin 3) ℤ :=
  monomial c.2 1 * pderiv c.1 F

theorem coeff_colP (c : Fin 3 × (Fin 3 →₀ ℕ)) (m : Fin 3 →₀ ℕ) :
    coeff m (colP F c) = if c.2 ≤ m then coeff (m - c.2) (pderiv c.1 F) else 0 := by
  rw [colP, coeff_monomial_mul']
  simp

/-- `ℓ¹` norm of the coefficients. -/
noncomputable def l1 : ℕ := ∑ m ∈ F.support, (F.coeff m).natAbs

variable {d F}

theorem pd_ne (hF : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d) (v : Fin 3) (β : Fin 3 →₀ ℕ)
    (h : coeff β (pderiv v F) ≠ 0) : β 0 + β 1 + β 2 + 1 = d := by
  rw [coeff_pderiv] at h
  have h1 : coeff (β + Finsupp.single v 1) F ≠ 0 := left_ne_zero_of_mul h
  have := hF _ (MvPolynomial.mem_support_iff.mpr h1)
  rw [deg_add, deg_single] at this
  omega

theorem colP_ne (hF : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d) (c : Fin 3 × (Fin 3 →₀ ℕ))
    (m : Fin 3 →₀ ℕ) (h : coeff m (colP F c) ≠ 0) :
    c.2 ≤ m ∧ (m 0 + m 1 + m 2) + 1 = (c.2 0 + c.2 1 + c.2 2) + d := by
  rw [coeff_colP] at h
  split_ifs at h with hle
  · have := pd_ne hF c.1 _ h
    have := deg_sub c.2 m hle
    exact ⟨hle, by omega⟩
  · exact absurd rfl h

theorem col_bound (hF : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d) (c : Fin 3 × (Fin 3 →₀ ℕ))
    (T : Finset (Fin 3 →₀ ℕ)) :
    ∑ r ∈ T, (coeff r (colP F c)).natAbs ≤ d * l1 F := by
  classical
  obtain ⟨v, α⟩ := c
  let ψ : (Fin 3 →₀ ℕ) → (Fin 3 →₀ ℕ) := fun r => r - α + Finsupp.single v 1
  have step : ∀ r ∈ T, (coeff r (colP F (v, α))).natAbs ≤
      d * (if α ≤ r then (coeff (ψ r) F).natAbs else 0) := by
    intro r _
    rw [coeff_colP]
    split_ifs with hle
    · rw [coeff_pderiv, Int.natAbs_mul]
      by_cases h0 : coeff (ψ r) F = 0
      · simp only [ψ] at h0
        simp [h0]
      · have hd := hF _ (MvPolynomial.mem_support_iff.mpr h0)
        have hv : (r - α) v + 1 ≤ d := by
          rw [← hd]
          have h0 := hle 0
          have h1 := hle 1
          have h2 := hle 2
          simp only [ψ, Finsupp.add_apply, Finsupp.tsub_apply]
          fin_cases v <;> simp <;> omega
        have : ((((r - α) v : ℕ) : ℤ) + 1).natAbs = (r - α) v + 1 := by omega
        simp only [ψ] at this ⊢
        rw [this, mul_comm]
        exact Nat.mul_le_mul_right _ hv
    · simp
  refine (Finset.sum_le_sum step).trans ?_
  rw [← Finset.mul_sum]
  refine Nat.mul_le_mul_left _ ?_
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn ψ (T.filter (fun r => α ≤ r) : Set (Fin 3 →₀ ℕ)) := by
    intro r1 h1 r2 h2 he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at h1 h2
    have he' : r1 - α = r2 - α := add_right_cancel he
    ext i
    have a1 := h1.2 i
    have a2 := h2.2 i
    have := congrArg (fun f => f i) he'
    simp only [Finsupp.tsub_apply] at this
    omega
  rw [← Finset.sum_image (f := fun m => (coeff m F).natAbs) hinj]
  refine Finset.sum_le_sum_of_ne_zero (fun m _ hm => ?_)
  exact MvPolynomial.mem_support_iff.mpr (fun h => hm (by simp [h]))

end Macaulay


theorem coeff_mul_as_sum (P G : MvPolynomial (Fin 3) ℚ) (m : Fin 3 →₀ ℕ) :
    coeff m (P * G) = ∑ α ∈ P.support, coeff α P * coeff m (monomial α 1 * G) := by
  conv_lhs => rw [P.as_sum]
  rw [Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [coeff_monomial_mul', coeff_monomial_mul']
  split_ifs <;> simp

theorem map_colP (F : MvPolynomial (Fin 3) ℤ) (c : Fin 3 × (Fin 3 →₀ ℕ)) :
    (colP F c).map (Int.castRingHom ℚ) =
      monomial c.2 1 * (pderiv c.1 F).map (Int.castRingHom ℚ) := by
  rw [colP, map_mul, map_monomial, map_one]

theorem span_top (d D : ℕ) (F : MvPolynomial (Fin 3) ℤ)
    (hF : ∀ m ∈ F.support, m 0 + m 1 + m 2 = d)
    (H : ∀ g : MvPolynomial (Fin 3) ℚ,
        (∀ m ∈ g.support, m 0 + m 1 + m 2 = D) →
        ∃ A B C : MvPolynomial (Fin 3) ℚ,
          g = A * (MvPolynomial.pderiv 0 F).map (Int.castRingHom ℚ) +
              B * (MvPolynomial.pderiv 1 F).map (Int.castRingHom ℚ) +
              C * (MvPolynomial.pderiv 2 F).map (Int.castRingHom ℚ)) :
    Submodule.span ℚ (Set.range (fun (c : ↥((Finset.univ : Finset (Fin 3)) ×ˢ rows (D + 1 - d)))
      (r : ↥(rows D)) => ((coeff r.1 (colP F c.1) : ℤ) : ℚ))) = ⊤ := by
  classical
  set colvec := (fun (c : ↥((Finset.univ : Finset (Fin 3)) ×ˢ rows (D + 1 - d)))
      (r : ↥(rows D)) => ((coeff r.1 (colP F c.1) : ℤ) : ℚ)) with hcolvec
  let colvec' : Fin 3 × (Fin 3 →₀ ℕ) → (↥(rows D) → ℚ) :=
    fun c r => ((coeff r.1 (colP F c) : ℤ) : ℚ)
  have hmem : ∀ c, colvec' c ∈ Submodule.span ℚ (Set.range colvec) := by
    intro c
    by_cases hc : c ∈ (Finset.univ : Finset (Fin 3)) ×ˢ rows (D + 1 - d)
    · exact Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩
    · have : colvec' c = 0 := by
        funext r
        simp only [colvec', Pi.zero_apply, Int.cast_eq_zero]
        by_contra hne
        obtain ⟨_, hdeg⟩ := colP_ne hF c r.1 hne
        have hr := (mem_rows D r.1).1 r.2
        apply hc
        simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_rows]
        omega
      rw [this]; exact Submodule.zero_mem _
  rw [eq_top_iff]
  intro w _
  rw [pi_eq_sum_univ w]
  refine Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ ?_)
  obtain ⟨A, B, C, hABC⟩ := H (monomial r.1 1) (by
    intro m hm
    rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm
    rw [hm]; exact (mem_rows D r.1).1 r.2)
  let Av : Fin 3 → MvPolynomial (Fin 3) ℚ := ![A, B, C]
  have hsum : monomial r.1 (1 : ℚ) =
      ∑ v, Av v * (pderiv v F).map (Int.castRingHom ℚ) := by
    rw [hABC, Fin.sum_univ_three]; rfl
  have key : (fun j : ↥(rows D) => if r = j then (1 : ℚ) else 0) =
      ∑ v, ∑ α ∈ (Av v).support, coeff α (Av v) • colvec' (v, α) := by
    funext r'
    have e1 : (if r = r' then (1 : ℚ) else 0) = coeff r'.1 (monomial r.1 (1 : ℚ)) := by
      rw [coeff_monomial]
      by_cases h : r = r'
      · subst h; simp
      · rw [if_neg h, if_neg (fun h' => h (Subtype.ext h'))]
    rw [e1, hsum, coeff_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [coeff_mul_as_sum]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    congr 1
    simp only [colvec']
    rw [show monomial α (1 : ℚ) * (pderiv v F).map (Int.castRingHom ℚ) =
        (colP F (v, α)).map (Int.castRingHom ℚ) from (map_colP F (v, α)).symm, coeff_map,
      eq_intCast]
  rw [key]
  exact Submodule.sum_mem _ (fun v _ => Submodule.sum_mem _
    (fun α _ => Submodule.smul_mem _ _ (hmem (v, α))))

theorem part1 : ∀ (d D : ℕ) (F : MvPolynomial (Fin 3) ℤ),
      (∀ m ∈ F.support, m 0 + m 1 + m 2 = d) →
      d - 1 ≤ D →
      (∀ g : MvPolynomial (Fin 3) ℚ,
        (∀ m ∈ g.support, m 0 + m 1 + m 2 = D) →
        ∃ A B C : MvPolynomial (Fin 3) ℚ,
          g = A * (MvPolynomial.pderiv 0 F).map (Int.castRingHom ℚ) +
              B * (MvPolynomial.pderiv 1 F).map (Int.castRingHom ℚ) +
              C * (MvPolynomial.pderiv 2 F).map (Int.castRingHom ℚ)) →
      ∃ Δ : ℤ,
        Δ ≠ 0 ∧
        Δ.natAbs ≤ (d * ∑ m ∈ F.support, (F.coeff m).natAbs) ^ ((D + 2).choose 2) ∧
        ∀ (p : ℕ), p.Prime →
          ∀ (K : Type) [Field K] [CharP K p] (x : Fin 3 → K),
            x ≠ 0 →
            (∀ v : Fin 3, MvPolynomial.eval x ((MvPolynomial.pderiv v F).map (Int.castRingHom K)) = 0) →
            (p : ℤ) ∣ Δ ∧
              p ≤ (d * ∑ m ∈ F.support, (F.coeff m).natAbs) ^ ((D + 2).choose 2) := by
  classical
  intro d D F hF hD H
  set cols := (Finset.univ : Finset (Fin 3)) ×ˢ rows (D + 1 - d) with hcols
  set colvec := (fun (c : ↥cols) (r : ↥(rows D)) => ((coeff r.1 (colP F c.1) : ℤ) : ℚ))
    with hcolvec
  have htop : Submodule.span ℚ (Set.range colvec) = ⊤ := span_top d D F hF H
  obtain ⟨κ, a, ha, hspan, hli⟩ : ∃ (κ : Type) (a : κ → ↥cols), Function.Injective a ∧
      Submodule.span ℚ (Set.range (colvec ∘ a)) = Submodule.span ℚ (Set.range colvec) ∧
      LinearIndependent ℚ (colvec ∘ a) := exists_linearIndependent' (K := ℚ) (v := colvec)
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = Fintype.card ↥(rows D) := by
    rw [← finrank_span_eq_card hli, hspan, htop, finrank_top,
      Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ ↥(rows D) := Fintype.equivOfCardEq hcard
  let SZ : Matrix ↥(rows D) ↥(rows D) ℤ := fun r r' => coeff r.1 (colP F (a (e.symm r')).1)
  have hli' : LinearIndependent ℚ ((Int.castRingHom ℚ).mapMatrix SZ).col := by
    have := hli.comp e.symm e.symm.injective
    convert this using 1
    funext r' r
    rfl
  have hdetQ : ((Int.castRingHom ℚ).mapMatrix SZ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hli')).ne_zero
  have hdet : SZ.det ≠ 0 := by
    intro h0
    apply hdetQ
    rw [← RingHom.map_det, h0, map_zero]
  have hcol : ∀ r' : ↥(rows D), ∑ r : ↥(rows D), (SZ r r').natAbs ≤ d * l1 F := by
    intro r'
    have := col_bound hF (a (e.symm r')).1 (rows D)
    rw [← Finset.sum_coe_sort (rows D)] at this
    exact this
  have hbound : SZ.det.natAbs ≤ (d * ∑ m ∈ F.support, (F.coeff m).natAbs) ^ ((D + 2).choose 2) := by
    refine (det_le_cols SZ).trans ?_
    refine (Finset.prod_le_prod' (fun r' _ => hcol r')).trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, card_rows]
    rfl
  refine ⟨SZ.det, hdet, hbound, ?_⟩
  intro p _ K _ _ x hx hxv
  have hdvd : (p : ℤ) ∣ SZ.det := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    let r0 : ↥(rows D) := ⟨Finsupp.single i D, by rw [mem_rows, deg_single]⟩
    let y : ↥(rows D) → ℤ := fun r' => Matrix.adjugate SZ r' r0
    have hQ : ∑ r', MvPolynomial.C (y r') * colP F (a (e.symm r')).1 = monomial r0.1 SZ.det := by
      ext m
      rw [coeff_sum, coeff_monomial]
      simp only [coeff_C_mul]
      by_cases hm : m ∈ rows D
      · have hmul := congrFun (congrFun (Matrix.mul_adjugate SZ) ⟨m, hm⟩) r0
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at hmul
        have e2 : ∑ r', y r' * coeff m (colP F (a (e.symm r')).1) =
            ∑ r', SZ ⟨m, hm⟩ r' * Matrix.adjugate SZ r' r0 :=
          Finset.sum_congr rfl (fun r' _ => mul_comm _ _)
        rw [e2, hmul]
        by_cases h : (⟨m, hm⟩ : ↥(rows D)) = r0
        · rw [if_pos h, if_pos (congrArg Subtype.val h).symm]; simp
        · rw [if_neg h, if_neg (fun h' => h (Subtype.ext h'.symm))]; simp
      · rw [if_neg (fun h' => hm (by rw [← h']; exact r0.2))]
        refine Finset.sum_eq_zero (fun r' _ => ?_)
        have hz : coeff m (colP F (a (e.symm r')).1) = 0 := by
          by_contra hne
          obtain ⟨_, hdeg⟩ := colP_ne hF _ m hne
          have hc := (a (e.symm r')).2
          simp only [hcols, Finset.mem_product, Finset.mem_univ, true_and, mem_rows] at hc
          apply hm
          rw [mem_rows]
          omega
        rw [hz, mul_zero]
    have hev := congrArg (fun P => MvPolynomial.eval x (P.map (Int.castRingHom K))) hQ
    simp only [map_sum, map_mul, map_C, MvPolynomial.eval_sum,
      MvPolynomial.eval_mul, colP, map_monomial, eval_C, map_one, hxv, mul_zero,
      Finset.sum_const_zero, eval_monomial] at hev
    rw [Finsupp.prod_single_index (by simp)] at hev
    have hpow : x i ^ D ≠ 0 := pow_ne_zero _ hi
    have hz : ((Int.castRingHom K) SZ.det) = 0 := by
      rcases mul_eq_zero.1 hev.symm with h | h
      · exact h
      · exact absurd h hpow
    rw [eq_intCast] at hz
    exact (CharP.intCast_eq_zero_iff K p _).1 hz
  refine ⟨hdvd, ?_⟩
  refine le_trans ?_ hbound
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hdet) (Int.natCast_dvd.mp hdvd)

end OMA.X210w6_19982

open OMA.X210w6_19982 in
theorem OMA.solution : type_of% @OMA.S_mo_19982.main := ⟨part1, part2⟩
