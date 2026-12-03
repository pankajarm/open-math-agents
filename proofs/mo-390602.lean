import OMAStatements.S_mo_390602
import Mathlib

open MvPolynomial in
theorem OMA.eval_sub_207 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ)
    (p : MvPolynomial (Fin d) ℂ) :
    eval v (OMA.S_mo_390602.substitute M p) = eval (M.mulVec v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [OMA.S_mo_390602.substitute]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, OMA.S_mo_390602.substitute, aeval_X, eval_X] at *
    congr 1
    simp [Matrix.mulVec, dotProduct, map_sum]

open MvPolynomial in
theorem OMA.deg_sub_207 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (e : Fin d →₀ ℕ) :
    (OMA.S_mo_390602.substitute M (monomial e (1 : ℂ))).totalDegree ≤ e.sum fun _ k => k := by
  have hf : ∀ i, (∑ j, C (M i j) * X j : MvPolynomial (Fin d) ℂ).totalDegree ≤ 1 := by
    intro i
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
  simp only [OMA.S_mo_390602.substitute, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  calc e i * (∑ j, C (M i j) * X j : MvPolynomial (Fin d) ℂ).totalDegree ≤ e i * 1 :=
        Nat.mul_le_mul_left _ (hf i)
    _ = e i := mul_one _

theorem OMA.finite_exp_207 (d n : ℕ) : Finite (OMA.S_mo_390602.Exponents d n) := by
  refine Finite.of_injective
    (fun e : OMA.S_mo_390602.Exponents d n => fun i : Fin d =>
      (⟨e.val i, Nat.lt_succ_of_le (le_trans ?_ e.2)⟩ : Fin (n+1))) ?_
  · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.single_le_sum (f := fun j => e.val j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · intro a b h
    apply Subtype.ext
    ext i
    have := congrFun h i
    simpa using this

open MvPolynomial in
theorem OMA.eval_rey_207 {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (p : MvPolynomial (Fin d) ℂ) (v : Fin d → ℂ) :
    eval v (OMA.S_mo_390602.reynolds ρ p) =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, eval ((ρ g).mulVec v) p := by
  simp [OMA.S_mo_390602.reynolds, LinearMap.sum_apply, smul_eval, map_sum, OMA.eval_sub_207]

open MvPolynomial in
theorem OMA.rey_inv_207 {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (p : MvPolynomial (Fin d) ℂ) (h : G) (v : Fin d → ℂ) :
    eval ((ρ h).mulVec v) (OMA.S_mo_390602.reynolds ρ p) =
      eval v (OMA.S_mo_390602.reynolds ρ p) := by
  rw [OMA.eval_rey_207, OMA.eval_rey_207]
  congr 1
  simp only [Matrix.mulVec_mulVec, ← map_mul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => rfl)

open MvPolynomial in
theorem OMA.deg_rey_207 {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (e : Fin d →₀ ℕ) :
    (OMA.S_mo_390602.reynolds ρ (monomial e 1)).totalDegree ≤ e.sum fun _ k => k := by
  simp only [OMA.S_mo_390602.reynolds, LinearMap.smul_apply, LinearMap.sum_apply]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun g _ => ?_))
  exact OMA.deg_sub_207 (ρ g) e

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_390602.main := by
  intro G _ _ d n ρ
  have := OMA.finite_exp_207 d n
  set s : Set (MvPolynomial (Fin d) ℂ) := Set.range (OMA.S_mo_390602.averagedMonomial ρ) with hs
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℂ s
  have hfin : Finite b := ((Set.finite_range (OMA.S_mo_390602.averagedMonomial (d := d) (n := n) ρ)).subset hbs).to_subtype
  let e : b → OMA.S_mo_390602.Exponents d n := fun x => Classical.choose (hbs x.2)
  have he : ∀ x : b, OMA.S_mo_390602.averagedMonomial ρ (e x) = x :=
    fun x => Classical.choose_spec (hbs x.2)
  have hfun : (fun x : b => OMA.S_mo_390602.averagedMonomial ρ (e x)) = fun x : b => (x : MvPolynomial (Fin d) ℂ) :=
    funext he
  refine ⟨b, hfin, e, ?_, ?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    rw [← he x, ← he y, hxy]
  · rw [hfun]; exact hli
  · intro p
    rw [hfun, Subtype.range_coe, hspan]
    constructor
    · intro hp
      induction hp using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨m, rfl⟩ := hx
        refine ⟨(OMA.deg_rey_207 ρ m.val).trans m.2, fun g v => ?_⟩
        exact OMA.rey_inv_207 ρ _ g v
      | zero => simp
      | add x y _ _ hx hy =>
        refine ⟨(totalDegree_add x y).trans (max_le hx.1 hy.1), fun g v => ?_⟩
        simp [hx.2 g v, hy.2 g v]
      | smul a x _ hx =>
        refine ⟨(totalDegree_smul_le a x).trans hx.1, fun g v => ?_⟩
        simp [smul_eval, hx.2 g v]
    · rintro ⟨hd, hinv⟩
      have hR : OMA.S_mo_390602.reynolds ρ p = p := by
        apply MvPolynomial.funext
        intro v
        rw [OMA.eval_rey_207]
        simp only [hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp
      rw [← hR, p.as_sum, map_sum]
      refine Submodule.sum_mem _ (fun m hm => ?_)
      have hmon : (monomial m (coeff m p) : MvPolynomial (Fin d) ℂ) = coeff m p • monomial m 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hmon, map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨m, (le_totalDegree hm).trans hd⟩, rfl⟩
