import OMAStatements.S_mo_135764

open scoped BigOperators

namespace OMA.P_mo_135764

open OMA.S_mo_135764

private lemma active_zero_eq {n : ℕ} (j : Option (Fin n)) (v : Coordinates n) :
    active j 0 v = match j with
      | none => 0
      | some i₀ => Pi.single i₀ (v i₀) := by
  ext i
  cases j with
  | none =>
    simp [active]
  | some i₀ =>
    by_cases h : i₀ = i
    · subst h
      simp [active]
    · simp [active, h, Ne.symm h]

private lemma f_zero_eq_zero {n k : ℕ} (j : Option (Fin n))
    (f : (Fin n → ℕ) → Coeff n (k + 2)) (hf : IsLogGerm j f) :
    f 0 = 0 := by
  ext v
  rw [hf.1 0 v]
  let w : Fin (k + 2) → Coordinates n := fun l => active j 0 (v l)
  change f 0 w = 0
  cases hj : j with
  | none =>
    have hw0 : w 0 = 0 := by
      simp [w, active_zero_eq, hj]
    exact (f 0).map_coord_zero 0 hw0
  | some i₀ =>
    by_cases h0 : v 0 i₀ = 0
    · have hw0 : w 0 = 0 := by
        simp [w, active_zero_eq, hj, h0]
      exact (f 0).map_coord_zero 0 hw0
    · have hw1 : w 1 = (v 1 i₀ / v 0 i₀) • w 0 := by
        ext i
        simp only [w, active_zero_eq, hj, Pi.smul_apply, smul_eq_mul]
        by_cases h : i = i₀
        · subst h
          simp [Pi.single_apply, div_mul_cancel₀ _ h0]
        · simp [Pi.single_apply, h]
      have hupd : w = Function.update w 1 ((v 1 i₀ / v 0 i₀) • w 0) := by
        ext l
        by_cases hl : l = 1
        · subst hl; simp [hw1]
        · simp [Function.update_of_ne hl]
      rw [hupd, (f 0).map_update_smul]
      have hzero : f 0 (Function.update w 1 (w 0)) = 0 := by
        apply (f 0).map_eq_zero_of_eq (i := 0) (j := 1)
        · simp
        · exact Fin.zero_ne_one
      rw [hzero, smul_zero]

private noncomputable def unitVec {n : ℕ} (a : Fin n → ℕ) : Coordinates n :=
  fun i => if a i ≠ 0 then (1 : ℂ) / (weight a : ℂ) else 0

private lemma active_unitVec {n : ℕ} (j : Option (Fin n)) (a : Fin n → ℕ) :
    active j a (unitVec a) = unitVec a := by
  ext i
  by_cases ha : a i ≠ 0
  · simp [active, unitVec, ha]
  · simp [active, unitVec, ha]

private lemma exponentForm_unitVec {n : ℕ} (a : Fin n → ℕ) (ha : weight a ≠ 0) :
    exponentForm a (unitVec a) = 1 := by
  simp only [exponentForm, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, unitVec]
  have hterm : ∀ i : Fin n,
      (a i : ℂ) * (if a i ≠ 0 then (1 : ℂ) / (weight a : ℂ) else 0) =
        (a i : ℂ) / (weight a : ℂ) := by
    intro i
    by_cases hi : a i = 0
    · simp [hi]
    · simp [hi, div_eq_mul_inv]
  simp_rw [hterm, ← Finset.sum_div]
  have hsum : (∑ i : Fin n, (a i : ℂ)) = (weight a : ℂ) := by
    simp [weight]
  rw [hsum]
  have hw : (weight a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  exact div_self hw

private lemma norm_unitVec_le_one {n : ℕ} (a : Fin n → ℕ) (ha : weight a ≠ 0) :
    ‖unitVec a‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  dsimp [unitVec]
  by_cases hi : a i = 0
  · simp [hi]
  · simp only [hi, ne_eq, not_false_eq_true, ite_true, norm_div, norm_one, Complex.norm_natCast]
    have hw1 : (1 : ℝ) ≤ (weight a : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
    exact div_le_one_of_le₀ hw1 (by positivity)

private lemma opNorm_curryLeft_le {n k : ℕ} (α : Coeff n (k + 2)) (u : Coordinates n) :
    ‖α.curryLeft u‖ ≤ ‖α‖ * ‖u‖ := by
  apply ContinuousAlternatingMap.opNorm_le_bound _ (by positivity)
  intro v
  calc
    ‖α.curryLeft u v‖ = ‖α (Fin.cons (α := fun _ => Coordinates n) u v)‖ := rfl
    _ ≤ ‖α‖ * ∏ l : Fin (k + 2), ‖Fin.cons (α := fun _ => Coordinates n) u v l‖ :=
      α.le_opNorm _
    _ = ‖α‖ * ‖u‖ * ∏ l : Fin (k + 1), ‖v l‖ := by
      rw [Fin.prod_univ_succ]
      simp [mul_assoc]

private noncomputable def primitiveAt {n k : ℕ} (f : (Fin n → ℕ) → Coeff n (k + 2))
    (a : Fin n → ℕ) : Coeff n (k + 1) :=
  if weight a = 0 then 0 else (f a).curryLeft (unitVec a)

private lemma differential_primitiveAt {n k : ℕ} (j : Option (Fin n))
    (f : (Fin n → ℕ) → Coeff n (k + 2)) (hf : IsLogGerm j f) (hd : differential f = 0) :
    differential (primitiveAt f) = f := by
  funext a
  by_cases ha : weight a = 0
  · have ha0 : a = 0 := by
      funext i
      have hle : a i ≤ weight a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hai : a i = 0 := by omega
      exact hai
    subst ha0
    have hf0 := f_zero_eq_zero j f hf
    ext v
    simp [differential, primitiveAt, ha, hf0, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · ext v
    have hd0 : differential f a (Fin.cons (α := fun _ => Coordinates n) (unitVec a) v) = 0 := by
      have := congrFun hd a
      rw [this]
      rfl
    simp only [differential, primitiveAt, ha, ite_false,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply] at hd0 ⊢
    rw [Fin.sum_univ_succ] at hd0
    simp only [Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons, Fin.val_zero, pow_zero, one_smul,
      exponentForm_unitVec a ha, Fin.cons_succ, ContinuousAlternatingMap.smul_apply] at hd0 ⊢
    have hrem : ∀ i : Fin (k + 2),
        (-1 : ℤ) ^ ((i.succ : ℕ)) •
          (exponentForm a (v i) •
            f a (i.succ.removeNth (Fin.cons (α := fun _ => Coordinates n) (unitVec a) v))) =
        -((-1 : ℤ) ^ (i : ℕ) •
          (exponentForm a (v i) • (f a).curryLeft (unitVec a) (i.removeNth v))) := by
      intro i
      have hcons : i.succ.removeNth (Fin.cons (α := fun _ => Coordinates n) (unitVec a) v) =
          Fin.cons (α := fun _ => Coordinates n) (unitVec a) (i.removeNth v) := by
        ext l
        cases l using Fin.cases with
        | zero => simp [Fin.removeNth]
        | succ l => simp [Fin.removeNth, Fin.succ_succAbove_succ]
      rw [hcons, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
      rfl
    rw [Finset.sum_congr rfl (fun i _ => hrem i), Finset.sum_neg_distrib] at hd0
    exact (add_neg_eq_zero.mp hd0).symm

end OMA.P_mo_135764

theorem OMA.solution : type_of% @OMA.S_mo_135764.main := by
  intro n k j f hf hd
  refine ⟨OMA.P_mo_135764.primitiveAt f, ?_, OMA.P_mo_135764.differential_primitiveAt j f hf hd⟩
  constructor
  · intro a v
    dsimp [OMA.P_mo_135764.primitiveAt]
    split_ifs with ha
    · rfl
    · change f a (Fin.cons (α := fun _ => OMA.S_mo_135764.Coordinates n)
          (OMA.P_mo_135764.unitVec a) v) =
        f a (Fin.cons (α := fun _ => OMA.S_mo_135764.Coordinates n)
          (OMA.P_mo_135764.unitVec a) (fun l => OMA.S_mo_135764.active j a (v l)))
      rw [hf.1 a (Fin.cons (α := fun _ => OMA.S_mo_135764.Coordinates n)
        (OMA.P_mo_135764.unitVec a) v)]
      congr 1
      ext l
      cases l using Fin.cases with
      | zero => simp [OMA.P_mo_135764.active_unitVec]
      | succ l => simp
  · rcases hf.2 with ⟨r, hr, hsum⟩
    refine ⟨r, hr, ?_⟩
    refine Summable.of_nonneg_of_le (f := fun a => ‖f a‖ * r ^ OMA.S_mo_135764.weight a)
      (fun a => by positivity) (fun a => ?_) hsum
    dsimp [OMA.P_mo_135764.primitiveAt]
    split_ifs with ha
    · simp; positivity
    · have hnorm : ‖(f a).curryLeft (OMA.P_mo_135764.unitVec a)‖ ≤ ‖f a‖ := by
        calc
          ‖(f a).curryLeft (OMA.P_mo_135764.unitVec a)‖
              ≤ ‖f a‖ * ‖OMA.P_mo_135764.unitVec a‖ :=
            OMA.P_mo_135764.opNorm_curryLeft_le (f a) (OMA.P_mo_135764.unitVec a)
          _ ≤ ‖f a‖ * 1 := mul_le_mul_of_nonneg_left
            (OMA.P_mo_135764.norm_unitVec_le_one a ha) (norm_nonneg _)
          _ = ‖f a‖ := mul_one _
      exact mul_le_mul_of_nonneg_right hnorm (pow_nonneg hr.le _)
