import OMAStatements.S_arxiv_2606_02921_c2
import Mathlib

namespace P260602921

open MvPolynomial OMA.S_arxiv_2606_02921_c2

variable {r : ℕ} {t : Type}

/-- Parameters: `s` (2), `u` (2), `w` (r), and the free coordinates. -/
abbrev Par (r : ℕ) (t : Type) := Fin 2 ⊕ (Fin 2 ⊕ Fin r) ⊕ t

noncomputable def s (l : Fin 2) : MvPolynomial (Par r t) ℂ := X (.inl l)
noncomputable def u (l : Fin 2) : MvPolynomial (Par r t) ℂ := X (.inr (.inl (.inl l)))
noncomputable def w (j : Fin r) : MvPolynomial (Par r t) ℂ := X (.inr (.inl (.inr j)))

noncomputable def Th : Coord r t → MvPolynomial (Par r t) ℂ
  | .inl 0 => C (1 / 2) * (u 0 * s 0 - u 1 * s 1)
  | .inl 1 => u 0 * s 1
  | .inl 2 => u 1 * s 0
  | .inr (.inl (j, l)) => w j * s l
  | .inr (.inr i) => X (.inr (.inr i))

noncomputable def th : MvPolynomial (Coord r t) ℂ →ₐ[ℂ] MvPolynomial (Par r t) ℂ := aeval Th

noncomputable def La : MvPolynomial (Par r t) ℂ := C (1 / 2) * (u 0 * s 0 + u 1 * s 1)

lemma half : (C (1 / 2 : ℂ) : MvPolynomial (Par r t) ℂ) * 2 = 1 := by
  rw [show (2 : MvPolynomial (Par r t) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num

noncomputable def dt : MvPolynomial (Coord r t) ℂ := X (.inl 0) ^ 2 + X (.inl 1) * X (.inl 2)

lemma La_sq : (La : MvPolynomial (Par r t) ℂ) ^ 2 = th dt := by
  simp only [dt, th, map_add, map_mul, map_pow, aeval_X, Th, La]
  linear_combination (u 0 * s 0 * u 1 * s 1) * (half (r := r) (t := t) * (C (1 / 2 : ℂ) * 2 + 1))

lemma La_C0 (j : Fin r) : (La : MvPolynomial (Par r t) ℂ) * th (X (.inr (.inl (j, 0)))) =
    th (X (.inr (.inl (j, 0))) * X (.inl 0) + X (.inr (.inl (j, 1))) * X (.inl 2)) := by
  simp only [th, map_add, map_mul, aeval_X, Th, La]
  linear_combination (w j * s 0 * u 1 * s 1) * (half (r := r) (t := t))

lemma La_C1 (j : Fin r) : (La : MvPolynomial (Par r t) ℂ) * th (X (.inr (.inl (j, 1)))) =
    th (X (.inr (.inl (j, 0))) * X (.inl 1) - X (.inr (.inl (j, 1))) * X (.inl 0)) := by
  simp only [th, map_sub, map_mul, aeval_X, Th, La]
  linear_combination (w j * s 0 * u 0 * s 1) * (half (r := r) (t := t))

/-! Points. -/

noncomputable def par (y : Par r t → ℂ) : Coord r t → ℂ := fun i => eval y (Th i)

lemma eval_th (y : Par r t → ℂ) (f : MvPolynomial (Coord r t) ℂ) :
    eval y (th f) = eval (par y) f := by
  have : ((eval y : MvPolynomial (Par r t) ℂ →+* ℂ).comp (th (r := r) (t := t)).toRingHom) =
      eval (par y) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [th]
    · intro i; simp [th, par]
  exact congrArg (fun g : MvPolynomial (Coord r t) ℂ →+* ℂ => g f) this

lemma mulVec_two {m : Type} [Fintype m] (M : Matrix m (Fin 2) ℂ) (v : Fin 2 → ℂ) (i : m) :
    M.mulVec v i = M i 0 * v 0 + M i 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma mem_one_of {x : Coord r t → ℂ} {v : Fin 2 → ℂ} {μ : ℂ} (hv : v ≠ 0)
    (hA : (blockA x).mulVec v = μ • v) (hC : ∀ z, form z v = 0 → (blockC x).mulVec z = 0) :
    x ∈ IKal r t 1 := by
  refine ⟨Submodule.span ℂ {v}, finrank_span_singleton hv, ?_, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hb
    simp [form]; ring
  · intro a ha
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [Matrix.mulVec_smul, hA, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  · intro z hz
    exact hC z (hz v (Submodule.mem_span_singleton_self v))

lemma par_mem (y : Par r t → ℂ) : par y ∈ IKal r t 1 := by
  by_cases h : y (.inl 0) = 0 ∧ y (.inl 1) = 0
  · obtain ⟨h0, h1⟩ := h
    refine mem_one_of (v := ![1, 0]) (μ := 0) ?_ ?_ ?_
    · intro h; simpa using congrFun h 0
    · funext i; rw [mulVec_two]
      fin_cases i <;> simp [blockA, par, Th, s, u, h0, h1]
    · intro z _; funext j; rw [mulVec_two]
      simp [blockC, par, Th, s, w, h0, h1]
  · refine mem_one_of (v := ![-y (.inl 1), y (.inl 0)])
      (μ := -(1 / 2 * (y (.inr (.inl (.inl 0))) * y (.inl 0) + y (.inr (.inl (.inl 1))) * y (.inl 1))))
      ?_ ?_ ?_
    · intro h2; apply h
      exact ⟨by simpa using congrFun h2 1, by simpa using congrFun h2 0⟩
    · funext i; rw [mulVec_two]
      fin_cases i <;> simp [blockA, par, Th, s, u] <;> ring
    · intro z hz; funext j; rw [mulVec_two]
      simp only [form, Matrix.cons_val_zero, Matrix.cons_val_one] at hz
      simp [blockC, par, Th, s, w]
      linear_combination y (.inr (.inl (.inr j))) * hz

lemma row {v : Fin 2 → ℂ} (hv : v ≠ 0) {a b : ℂ} (h : a * v 0 + b * v 1 = 0) :
    ∃ c, a = c * -v 1 ∧ b = c * v 0 := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1; apply hv; funext i; fin_cases i
      · exact h0
      · exact h1
    refine ⟨-a / v 1, by field_simp, ?_⟩
    rw [h0] at h ⊢
    have : b = 0 := by simpa [h1] using h
    rw [this]; ring
  · refine ⟨b / v 0, ?_, by field_simp⟩
    field_simp; linear_combination h

lemma exists_par {x : Coord r t → ℂ} {v : Fin 2 → ℂ} {μ : ℂ} (hv : v ≠ 0)
    (hA : (blockA x).mulVec v = μ • v) (hC : (blockC x).mulVec v = 0) :
    ∃ y : Par r t → ℂ, par y = x ∧
      ∀ j, x (.inr (.inl (j, 0))) = 0 → x (.inr (.inl (j, 1))) = 0 → y (.inr (.inl (.inr j))) = 0 := by
  have a0 := congrFun hA 0
  have a1 := congrFun hA 1
  rw [mulVec_two] at a0 a1
  simp [blockA] at a0 a1
  obtain ⟨u0, e1, e2⟩ := row hv (a := x (.inl 0) - μ) (b := x (.inl 1)) (by linear_combination a0)
  obtain ⟨u1, e3, e4⟩ := row hv (a := x (.inl 2)) (b := -x (.inl 0) - μ) (by linear_combination a1)
  have hc : ∀ j, ∃ c, x (.inr (.inl (j, 0))) = c * -v 1 ∧ x (.inr (.inl (j, 1))) = c * v 0 := by
    intro j
    have := congrFun hC j
    rw [mulVec_two] at this
    exact row hv this
  choose c hc0 hc1 using hc
  refine ⟨Sum.elim ![-v 1, v 0] (Sum.elim (Sum.elim ![u0, u1] c) fun i => x (.inr (.inr i))), ?_, ?_⟩
  · funext i
    rcases i with i | ⟨j, l⟩ | i
    · fin_cases i
      · simp [par, Th, s, u]; linear_combination (-1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * e4
      · simp [par, Th, s, u]; exact e2.symm
      · simp [par, Th, s, u]; linear_combination -e3
    · fin_cases l
      · simp [par, Th, s, w]; linear_combination -hc0 j
      · simp [par, Th, s, w]; exact (hc1 j).symm
    · simp [par, Th]
  · intro j h0 h1
    simp only [Sum.elim_inr, Sum.elim_inl]
    rw [hc0] at h0; rw [hc1] at h1
    by_contra h2
    apply hv
    funext i; fin_cases i
    · simpa [h2] using h1
    · simpa [h2] using h0

lemma mem_one {x : Coord r t → ℂ} (hx : x ∈ IKal r t 1) : ∃ y, par y = x := by
  obtain ⟨R, h1, h2, h3, h4⟩ := hx
  obtain ⟨⟨v, hvR⟩, hv0, hspan⟩ := finrank_eq_one_iff'.mp h1
  have hv : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  obtain ⟨μ, hμ⟩ := hspan ⟨_, h3 v hvR⟩
  have hμ' : (blockA x).mulVec v = μ • v := (congrArg Subtype.val hμ).symm
  obtain ⟨y, hy, -⟩ := exists_par hv hμ' (h4 v fun w hw => h2 v hvR w hw)
  exact ⟨y, hy⟩

lemma mem_zero {x : Coord r t → ℂ} : x ∈ IKal r t 0 ↔ ∀ j l, x (.inr (.inl (j, l))) = 0 := by
  constructor
  · rintro ⟨R, h1, -, -, h4⟩ j l
    rw [Submodule.finrank_eq_zero] at h1
    have h5 : ∀ v, (blockC x).mulVec v = 0 := by
      intro v; apply h4
      intro w hw; rw [h1, Submodule.mem_bot] at hw; simp [hw, form]
    fin_cases l
    · have := congrFun (h5 ![1, 0]) j
      rw [mulVec_two] at this; simpa [blockC] using this
    · have := congrFun (h5 ![0, 1]) j
      rw [mulVec_two] at this; simpa [blockC] using this
  · intro h
    refine ⟨⊥, by simp, ?_, ?_, ?_⟩
    · intro v hv w _; rw [Submodule.mem_bot] at hv; simp [hv, form]
    · intro v hv; rw [Submodule.mem_bot] at hv; simp [hv]
    · intro v _; funext j; rw [mulVec_two]; simp [blockC, h]

lemma zero_par {x : Coord r t → ℂ} (hx : x ∈ IKal r t 0) :
    ∃ y, par y = x ∧ ∀ j, y (.inr (.inl (.inr j))) = 0 := by
  rw [mem_zero] at hx
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (x (.inl 0) ^ 2 + x (.inl 1) * x (.inl 2))
    (n := 2) (by norm_num)
  have hdet : (blockA x - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    rw [Matrix.det_fin_two]; simp [blockA]; linear_combination hμ
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
  obtain ⟨y, h1, h2⟩ := exists_par (x := x) hv hv0 (by
    funext j; rw [mulVec_two]; simp [blockC, hx])
  exact ⟨y, h1, fun j => h2 j (hx j 0) (hx j 1)⟩

lemma th_eq_zero (f : MvPolynomial (Coord r t) ℂ) :
    th f = 0 ↔ f ∈ vanishingIdeal ℂ (IKal r t 1) := by
  rw [mem_vanishingIdeal_iff]
  constructor
  · intro h x hx
    obtain ⟨y, rfl⟩ := mem_one hx
    rw [MvPolynomial.aeval_eq_eval]
    show eval (par y) f = 0
    rw [← eval_th, h, map_zero]
  · intro h
    apply MvPolynomial.funext
    intro y
    rw [eval_th, map_zero]
    have := h _ (par_mem y)
    rwa [MvPolynomial.aeval_eq_eval] at this

/-! Killing `C0`. -/

noncomputable def rho : MvPolynomial (Coord r t) ℂ →ₐ[ℂ] MvPolynomial (Coord r t) ℂ :=
  aeval fun i => match i with
    | .inl i => X (.inl i)
    | .inr (.inl _) => 0
    | .inr (.inr i) => X (.inr (.inr i))

def kill (x : Coord r t → ℂ) : Coord r t → ℂ
  | .inl i => x (.inl i)
  | .inr (.inl _) => 0
  | .inr (.inr i) => x (.inr (.inr i))

lemma eval_rho (x : Coord r t → ℂ) (f : MvPolynomial (Coord r t) ℂ) :
    eval x (rho f) = eval (kill x) f := by
  have : ((eval x : MvPolynomial (Coord r t) ℂ →+* ℂ).comp (rho (r := r) (t := t)).toRingHom) =
      eval (kill x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [rho]
    · rintro (i | i | i) <;> simp [rho, kill]
  exact congrArg (fun g : MvPolynomial (Coord r t) ℂ →+* ℂ => g f) this

lemma rho_eq_zero (f : MvPolynomial (Coord r t) ℂ) :
    rho f = 0 ↔ f ∈ vanishingIdeal ℂ (IKal r t 0) := by
  rw [mem_vanishingIdeal_iff]
  constructor
  · intro h x hx
    rw [mem_zero] at hx
    have hk : kill x = x := by
      funext i; rcases i with i | ⟨j, l⟩ | i
      · rfl
      · exact (hx j l).symm
      · rfl
    rw [MvPolynomial.aeval_eq_eval]
    show eval x f = 0
    rw [← hk, ← eval_rho, h, map_zero]
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [eval_rho, map_zero]
    have := h (kill x) (mem_zero.mpr fun j l => rfl)
    rwa [MvPolynomial.aeval_eq_eval] at this

/-- The two points with the same `A0` and opposite eigenvalue. -/
lemma well_def {p q : MvPolynomial (Coord r t) ℂ} (h : th p + La * th q = 0) :
    q ∈ vanishingIdeal ℂ (IKal r t 0) := by
  classical
  rw [← rho_eq_zero]
  have h1 : q * dt ∈ vanishingIdeal ℂ (IKal r t 0) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [MvPolynomial.aeval_eq_eval]
    show eval x (q * dt) = 0
    obtain ⟨y, hy, hw⟩ := zero_par hx
    let y' : Par r t → ℂ := Sum.elim ![y (.inr (.inl (.inl 1))), -y (.inr (.inl (.inl 0)))]
      (Sum.elim (Sum.elim ![-y (.inl 1), y (.inl 0)] fun _ => 0) fun i => y (.inr (.inr i)))
    have hy' : par y' = x := by
      rw [← hy]; funext i
      rcases i with i | ⟨j, l⟩ | i
      · fin_cases i <;> simp [par, Th, s, u, y'] <;> ring
      · simp [par, Th, s, w, y', hw]
      · simp [par, Th, y']
    have e1 := congrArg (eval y) h
    have e2 := congrArg (eval y') h
    rw [map_add, map_mul, eval_th, eval_th, hy, map_zero] at e1
    rw [map_add, map_mul, eval_th, eval_th, hy', map_zero] at e2
    have e3 : eval y' La = - eval y (La : MvPolynomial (Par r t) ℂ) := by
      simp [La, s, u, y']; ring
    have e4 := congrArg (eval y) (La_sq (r := r) (t := t))
    rw [map_pow, eval_th, hy] at e4
    rw [e3] at e2
    rw [map_mul, ← e4]
    linear_combination (eval y La / 2) * (e1 - e2)
  rw [← rho_eq_zero, map_mul] at h1
  refine (mul_eq_zero.mp h1).resolve_right ?_
  intro h2
  have := congrArg (eval fun i : Coord r t => if i = .inl 0 then 1 else 0) h2
  simp [dt, rho] at this

lemma sub_rho (q : MvPolynomial (Coord r t) ℂ) :
    q - rho q ∈ Ideal.span (Set.range fun z : Fin r × Fin 2 => (X (.inr (.inl z)) :
      MvPolynomial (Coord r t) ℂ)) := by
  set J := Ideal.span (Set.range fun z : Fin r × Fin 2 => (X (.inr (.inl z)) :
      MvPolynomial (Coord r t) ℂ))
  have : (Ideal.Quotient.mkₐ ℂ J).comp rho = Ideal.Quotient.mkₐ ℂ J := by
    apply MvPolynomial.algHom_ext
    rintro (i | i | i)
    · simp [rho]
    · have : (X (.inr (.inl i)) : MvPolynomial (Coord r t) ℂ) ∈ J := Ideal.subset_span ⟨i, rfl⟩
      simp only [AlgHom.comp_apply, rho, aeval_X, map_zero, Ideal.Quotient.mkₐ_eq_mk]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr this).symm
    · simp [rho]
  rw [← Ideal.Quotient.eq]
  exact (congrArg (fun g : MvPolynomial (Coord r t) ℂ →ₐ[ℂ] _ => g q) this).symm

/-- Multiplying a multiple of `C0` by the eigenvalue stays in the image. -/
lemma La_mul {q : MvPolynomial (Coord r t) ℂ} (hq : q ∈ vanishingIdeal ℂ (IKal r t 0)) :
    ∃ p, La * th q = th p := by
  let K : Ideal (MvPolynomial (Coord r t) ℂ) :=
    { carrier := {q | ∃ p, La * th q = th p}
      add_mem' := by
        rintro a b ⟨p, hp⟩ ⟨p', hp'⟩
        exact ⟨p + p', by rw [map_add, mul_add, hp, hp', map_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c a ⟨p, hp⟩
        exact ⟨c * p, by rw [smul_eq_mul, map_mul, map_mul, ← hp]; ring⟩ }
  have h1 := sub_rho q
  rw [(rho_eq_zero q).mpr hq, sub_zero] at h1
  have h2 : Ideal.span (Set.range fun z : Fin r × Fin 2 => (X (.inr (.inl z)) :
      MvPolynomial (Coord r t) ℂ)) ≤ K := by
    rw [Ideal.span_le]
    rintro _ ⟨⟨j, l⟩, rfl⟩
    fin_cases l
    · exact ⟨_, La_C0 j⟩
    · exact ⟨_, La_C1 j⟩
  exact h2 h1

/-! Balanced polynomials. -/

def ex : Par r t → ℤ
  | .inl _ => 1
  | .inr (.inl _) => -1
  | .inr (.inr _) => 0

noncomputable def al : MvPolynomial (Par r t) ℂ →ₐ[ℂ] MvPolynomial (Par r t) ℂ :=
  aeval fun i => C ((2 : ℂ) ^ (ex i)) * X i

def wt (m : Par r t →₀ ℕ) : ℤ := m.sum fun i k => k * ex i

lemma al_monomial (m : Par r t →₀ ℕ) (c : ℂ) :
    al (monomial m c) = monomial m ((2 : ℂ) ^ (wt m) * c) := by
  classical
  have h : m.prod (fun i k => (C ((2 : ℂ) ^ (ex i)) * X i : MvPolynomial (Par r t) ℂ) ^ k) =
      C ((2 : ℂ) ^ (wt m)) * m.prod fun i k => X i ^ k := by
    unfold wt Finsupp.prod Finsupp.sum
    have : (2 : ℂ) ^ (∑ i ∈ m.support, (m i : ℤ) * ex i) =
        ∏ i ∈ m.support, ((2 : ℂ) ^ (ex i)) ^ (m i) := by
      induction m.support using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ two_ne_zero, ih, mul_comm (m a : ℤ),
          zpow_mul, zpow_natCast]
    rw [this, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [mul_pow, C_pow]
  rw [al, aeval_monomial, h, MvPolynomial.monomial_eq (a := _ * c), C_mul, algebraMap_eq]
  ring

lemma coeff_al (g : MvPolynomial (Par r t) ℂ) (m : Par r t →₀ ℕ) :
    coeff m (al g) = (2 : ℂ) ^ (wt m) * coeff m g := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [al_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]

lemma wt_zero {g : MvPolynomial (Par r t) ℂ} (hg : al g = g) {m : Par r t →₀ ℕ} (hm : m ∈ g.support) :
    wt m = 0 := by
  have h := coeff_al g m
  rw [hg] at h
  have h1 : coeff m g ≠ 0 := by simpa using hm
  have h2 : (2 : ℂ) ^ (wt m) = 1 := by
    apply mul_right_cancel₀ h1; rw [← h, one_mul]
  have h3 : (2 : ℝ) ^ (wt m) = 2 ^ (0 : ℤ) := by
    have := congrArg norm h2
    simpa using this
  exact zpow_right_injective₀ (by norm_num) (by norm_num) h3

/-- Polynomials `th p + La * th q`. -/
noncomputable def DD (r : ℕ) (t : Type) : Subalgebra ℂ (MvPolynomial (Par r t) ℂ) where
  carrier := {g | ∃ p q, g = th p + La * th q}
  mul_mem' := by
    rintro _ _ ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
    refine ⟨p * p' + dt * (q * q'), p * q' + q * p', ?_⟩
    simp only [map_add, map_mul, ← La_sq]; ring
  add_mem' := by
    rintro _ _ ⟨p, q, rfl⟩ ⟨p', q', rfl⟩
    exact ⟨p + p', q + q', by simp only [map_add]; ring⟩
  algebraMap_mem' := fun c => ⟨C c, 0, by simp [th]⟩

lemma th_mem (p : MvPolynomial (Coord r t) ℂ) : th p ∈ DD r t := ⟨p, 0, by simp⟩
lemma La_mem : La ∈ DD r t := ⟨0, 1, by simp⟩

lemma gen_mem (l : Fin 2) (z : Fin 2 ⊕ Fin r) :
    (X (.inl l) * X (.inr (.inl z)) : MvPolynomial (Par r t) ℂ) ∈ DD r t := by
  rcases z with k | j
  · have hh := half (r := r) (t := t)
    fin_cases l <;> fin_cases k
    · have : (X (.inl 0) * X (.inr (.inl (.inl 0))) : MvPolynomial (Par r t) ℂ) =
          La + th (X (.inl 0)) := by
        simp only [th, aeval_X, Th, La, s, u]
        linear_combination (-X (.inl 0) * X (.inr (.inl (.inl 0)))) * hh
      simp only [Fin.zero_eta, Fin.mk_one]; rw [this]; exact add_mem La_mem (th_mem _)
    · have : (X (.inl 0) * X (.inr (.inl (.inl 1))) : MvPolynomial (Par r t) ℂ) =
          th (X (.inl 2)) := by
        simp only [th, aeval_X, Th, s, u]; ring
      simp only [Fin.zero_eta, Fin.mk_one]; rw [this]; exact th_mem _
    · have : (X (.inl 1) * X (.inr (.inl (.inl 0))) : MvPolynomial (Par r t) ℂ) =
          th (X (.inl 1)) := by
        simp only [th, aeval_X, Th, s, u]; ring
      simp only [Fin.zero_eta, Fin.mk_one]; rw [this]; exact th_mem _
    · have : (X (.inl 1) * X (.inr (.inl (.inl 1))) : MvPolynomial (Par r t) ℂ) =
          La - th (X (.inl 0)) := by
        simp only [th, aeval_X, Th, La, s, u]
        linear_combination (-X (.inl 1) * X (.inr (.inl (.inl 1)))) * hh
      simp only [Fin.mk_one]; rw [this]; exact sub_mem La_mem (th_mem _)
  · have : (X (.inl l) * X (.inr (.inl (.inr j))) : MvPolynomial (Par r t) ℂ) =
        th (X (.inr (.inl (j, l)))) := by
      simp only [th, aeval_X, Th, s, w]; ring
    rw [this]; exact th_mem _

lemma mono_mem : ∀ (N : ℕ) (m : Par r t →₀ ℕ), m.degree = N → wt m = 0 →
    (monomial m (1 : ℂ)) ∈ DD r t := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro m hN hw
  by_cases hs : ∃ l, m (.inl l) ≠ 0
  · obtain ⟨l, hl⟩ := hs
    have hz : ∃ z, m (.inr (.inl z)) ≠ 0 := by
      by_contra hz
      push Not at hz
      have : 0 < wt m := by
        unfold wt Finsupp.sum
        refine Finset.sum_pos' ?_ ⟨.inl l, by simpa using hl, ?_⟩
        · rintro (i | i | i) _
          · simp [ex]
          · simp [hz i]
          · simp [ex]
        · simp only [ex, mul_one]; exact_mod_cast Nat.pos_of_ne_zero hl
      omega
    obtain ⟨z, hz⟩ := hz
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + (Finsupp.single (.inl l) 1 + Finsupp.single (.inr (.inl z)) 1) := by
      refine ⟨m - (Finsupp.single (.inl l) 1 + Finsupp.single (.inr (.inl z)) 1), ?_⟩
      rw [tsub_add_cancel_of_le]
      intro i
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · rw [← h1] at h2; cases h2
      · rw [← h1]; omega
      · rw [← h2]; omega
      · omega
    have hadd : ∀ a b : Par r t →₀ ℕ, wt (a + b) = wt a + wt b := by
      intro a b; unfold wt
      rw [Finsupp.sum_add_index'] <;> intros <;> push_cast <;> ring
    have hsg : ∀ i : Par r t, wt (Finsupp.single i 1) = ex i := by
      intro i; unfold wt; rw [Finsupp.sum_single_index] <;> simp
    rw [hadd, hadd, hsg, hsg] at hw
    have hw' : wt m' = 0 := by simpa [ex] using hw
    have hdeg : m'.degree < N := by
      rw [← hN, map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]; omega
    have h1 := mul_mem (ih _ hdeg m' rfl hw') (gen_mem (t := t) l z)
    have h2 : (monomial (m' + (Finsupp.single (.inl l) 1 + Finsupp.single (.inr (.inl z)) 1)) (1 : ℂ)) =
        monomial m' 1 * (X (.inl l) * X (.inr (.inl z))) := by
      simp only [X, monomial_mul, mul_one]
    rw [h2]; exact h1
  · push Not at hs
    have hz : ∀ z, m (.inr (.inl z)) = 0 := by
      have h1 : ∑ i ∈ m.support, (m i : ℤ) * ex i = 0 := hw
      rw [Finset.sum_eq_zero_iff_of_nonpos] at h1
      · intro z
        by_contra hne
        have := h1 (.inr (.inl z)) (by simpa using hne)
        simp [ex] at this; exact hne this
      · rintro (i | i | i) _
        · simp [hs i]
        · simp [ex]
        · simp [ex]
    rw [MvPolynomial.monomial_eq, C_1, one_mul]
    refine Subalgebra.prod_mem _ fun i _ => ?_
    rcases i with i | i | i
    · rw [hs]; simp
    · rw [hz]; simp
    · refine Subalgebra.pow_mem _ ?_ _
      have : (X (.inr (.inr i)) : MvPolynomial (Par r t) ℂ) = th (X (.inr (.inr i))) := by
        simp [th, Th]
      rw [this]; exact th_mem _

lemma bal_mem {g : MvPolynomial (Par r t) ℂ} (hg : al g = g) : g ∈ DD r t := by
  rw [MvPolynomial.as_sum g]
  refine Subalgebra.sum_mem _ fun m hm => ?_
  have h := mono_mem _ m rfl (wt_zero hg hm)
  have h2 : monomial m (coeff m g) = (coeff m g) • (monomial m (1 : ℂ)) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h2]; exact Subalgebra.smul_mem _ h _

lemma al_th (f : MvPolynomial (Coord r t) ℂ) : al (th f) = th f := by
  have h2 : (C (2 : ℂ) : MvPolynomial (Par r t) ℂ) * C (2⁻¹) = 1 := by
    rw [← C_mul]; norm_num
  have : (al (r := r) (t := t)).comp th = th := by
    apply MvPolynomial.algHom_ext
    rintro (i | ⟨j, l⟩ | i)
    · fin_cases i
      · simp [th, al, Th, s, u, ex, algebraMap_eq]
        linear_combination (X (.inr (.inl (.inl 0))) * X (.inl 0) -
          X (.inr (.inl (.inl 1))) * X (.inl 1)) * h2
      · simp [th, al, Th, s, u, ex]
        linear_combination (X (.inr (.inl (.inl 0))) * X (.inl 1)) * h2
      · simp [th, al, Th, s, u, ex]
        linear_combination (X (.inr (.inl (.inl 1))) * X (.inl 0)) * h2
    · simp [th, al, Th, s, w, ex]
      linear_combination (X (.inr (.inl (.inr j))) * X (.inl l)) * h2
    · simp [th, al, Th, ex]
  exact congrArg (fun g : MvPolynomial (Coord r t) ℂ →ₐ[ℂ] _ => g f) this

/-! The coordinate ring and its normalization. -/

noncomputable def thb : O r t 1 →+* MvPolynomial (Par r t) ℂ :=
  Ideal.Quotient.lift _ (th (r := r) (t := t)).toRingHom fun f hf => (th_eq_zero f).mpr hf

lemma thb_mk (f : MvPolynomial (Coord r t) ℂ) :
    thb (Ideal.Quotient.mk _ f : O r t 1) = th f := rfl

lemma thb_inj : Function.Injective (thb (r := r) (t := t)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [thb_mk, th_eq_zero] at ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ha

instance : IsDomain (O r t 1) := thb_inj.isDomain thb

noncomputable def ka : MvPolynomial (Coord r t) ℂ →+* FractionRing (O r t 1) :=
  (algebraMap (O r t 1) (FractionRing (O r t 1))).comp (Ideal.Quotient.mk _)

noncomputable def aP (r : ℕ) (t : Type) : MvPolynomial (Par r t) ℂ →+*
    FractionRing (MvPolynomial (Par r t) ℂ) := algebraMap _ _

lemma alg_inj : Function.Injective (aP r t) := IsFractionRing.injective _ _

lemma gg_inj : Function.Injective ((aP r t).comp (thb (r := r) (t := t))) :=
  alg_inj.comp thb_inj

noncomputable def jj : FractionRing (O r t 1) →+* FractionRing (MvPolynomial (Par r t) ℂ) :=
  IsFractionRing.lift (gg_inj (r := r) (t := t))

lemma jj_alg (x : O r t 1) :
    jj (algebraMap (O r t 1) (FractionRing (O r t 1)) x) = aP r t (thb x) :=
  IsFractionRing.lift_algebraMap gg_inj x

lemma jj_ka (f : MvPolynomial (Coord r t) ℂ) : jj (ka f) = aP r t (th f) := jj_alg _

lemma exists_ev (hr : 1 ≤ r) : ∃ e : FractionRing (O r t 1), jj e = aP r t La := by
  have h1 := La_C0 (r := r) (t := t) ⟨0, hr⟩
  have h2 : th (X (.inr (.inl (⟨0, hr⟩, 0)))) ≠ (0 : MvPolynomial (Par r t) ℂ) := by
    simp only [th, aeval_X, Th, s, w]
    exact mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  refine ⟨ka (X (.inr (.inl (⟨0, hr⟩, 0))) * X (.inl 0) +
    X (.inr (.inl (⟨0, hr⟩, 1))) * X (.inl 2)) / ka (X (.inr (.inl (⟨0, hr⟩, 0)))), ?_⟩
  rw [map_div₀, jj_ka, jj_ka, ← h1, map_mul, mul_div_assoc, div_self, mul_one]
  intro h3; exact h2 (alg_inj (by rw [h3, map_zero]))

lemma ev_sq {e : FractionRing (O r t 1)} (he : jj e = aP r t La) : e ^ 2 = ka dt := by
  apply jj.injective
  rw [map_pow, he, jj_ka, ← La_sq, map_pow]

lemma ev_int {e : FractionRing (O r t 1)} (he : jj e = aP r t La) : IsIntegral (O r t 1) e := by
  refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
  rw [ev_sq he]; exact isIntegral_algebraMap

lemma ka_int (f : MvPolynomial (Coord r t) ℂ) : IsIntegral (O r t 1) (ka f) := isIntegral_algebraMap

lemma jj_form {e : FractionRing (O r t 1)} (he : jj e = aP r t La) (p q : MvPolynomial (Coord r t) ℂ) :
    jj (ka p + e * ka q) = aP r t (th p + La * th q) := by
  rw [RingHom.map_add, RingHom.map_mul, jj_ka, jj_ka, he, RingHom.map_add, RingHom.map_mul]

/-- The normalization consists of the `p + e q`. -/
lemma norm_form {e : FractionRing (O r t 1)} (he : jj e = aP r t La)
    {f : FractionRing (O r t 1)} (hf : IsIntegral (O r t 1) f) : ∃ p q, f = ka p + e * ka q := by
  have h1 : IsIntegral (MvPolynomial (Par r t) ℂ) (jj f) := by
    refine hf.map_of_comp_eq (thb (r := r) (t := t)) jj ?_
    exact RingHom.ext fun x => (jj_alg x).symm
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  change aP r t g = jj f at hg
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := O r t 1) f
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hy0 : th y ≠ 0 := by
    intro h; apply nonZeroDivisors.ne_zero hy
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((th_eq_zero y).mp h)
  have hy1 : aP r t (th y) ≠ 0 :=
    fun h => hy0 (alg_inj (by rw [h, map_zero]))
  have h2 : g * th y = th x := by
    apply alg_inj
    rw [map_mul, hg, ← hxy, map_div₀, jj_alg, jj_alg, thb_mk, thb_mk, div_mul_cancel₀ _ hy1]
  have h3 : al g = g := by
    have := congrArg al h2
    rw [map_mul, al_th, al_th, ← h2] at this
    exact mul_right_cancel₀ hy0 this
  obtain ⟨p, q, hpq⟩ := bal_mem h3
  refine ⟨p, q, jj.injective ?_⟩
  rw [← hg, hpq, jj_form he]

lemma uniq {e : FractionRing (O r t 1)} (he : jj e = aP r t La)
    {p q p' q' : MvPolynomial (Coord r t) ℂ} (h : ka p + e * ka q = ka p' + e * ka q') :
    (Ideal.Quotient.mk _ q : O r t 0) = Ideal.Quotient.mk _ q' := by
  rw [Ideal.Quotient.eq]
  apply well_def (p := p - p')
  have := congrArg jj h
  rw [jj_form he, jj_form he] at this
  have h2 := alg_inj this
  rw [map_sub, map_sub]
  linear_combination h2

end P260602921

open P260602921 OMA.S_arxiv_2606_02921_c2 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_02921_c2.main := by
  intro r t hr
  refine ⟨inferInstance, ?_⟩
  obtain ⟨e, he⟩ := exists_ev (r := r) (t := t) hr
  have hform : ∀ f : Norm r t 1, ∃ q p, (f : FractionRing (O r t 1)) = ka p + e * ka q := by
    intro f
    obtain ⟨p, q, h⟩ := norm_form he f.2
    exact ⟨q, p, h⟩
  choose Q hQ using hform
  have key : ∀ (f : Norm r t 1) (p q), (f : FractionRing (O r t 1)) = ka p + e * ka q →
      (Ideal.Quotient.mk _ (Q f) : O r t 0) = Ideal.Quotient.mk _ q := by
    intro f p q h
    obtain ⟨p', hp'⟩ := hQ f
    exact uniq he (hp'.symm.trans h)
  let Psi : Norm r t 1 →ₗ[MvPolynomial (Coord r t) ℂ] O r t 0 :=
    { toFun := fun f => Ideal.Quotient.mk _ (Q f)
      map_add' := by
        intro f g
        obtain ⟨p, hp⟩ := hQ f
        obtain ⟨p', hp'⟩ := hQ g
        rw [← map_add]
        refine key _ (p + p') _ ?_
        rw [map_add, map_add]
        show (f : FractionRing (O r t 1)) + g = _
        rw [hp, hp']; ring
      map_smul' := by
        intro c f
        obtain ⟨p, hp⟩ := hQ f
        rw [RingHom.id_apply]
        refine (key _ (c * p) (c * Q f) ?_).trans ?_
        · rw [map_mul, map_mul]
          have : ((c • f : Norm r t 1) : FractionRing (O r t 1)) = ka c * f := by
            rw [Subalgebra.coe_smul, Algebra.smul_def]; rfl
          rw [this, hp]; ring
        · rw [map_mul]; rfl }
  have hPsi : ∀ (f : Norm r t 1) (p q), (f : FractionRing (O r t 1)) = ka p + e * ka q →
      Psi f = Ideal.Quotient.mk _ q := key
  refine ⟨Psi, ?_, ?_, ?_, ⟨e, ev_int he⟩, ?_, ?_⟩
  · intro a b h
    exact IsFractionRing.injective (O r t 1) (FractionRing (O r t 1)) (congrArg Subtype.val h)
  · intro f
    constructor
    · intro h
      obtain ⟨p, hp⟩ := hQ f
      have h0 : Q f ∈ vanishingIdeal ℂ (IKal r t 0) := Ideal.Quotient.eq_zero_iff_mem.mp h
      obtain ⟨p', hp'⟩ := La_mul h0
      refine ⟨Ideal.Quotient.mk _ (p + p'), Subtype.ext ?_⟩
      show ka (p + p') = (f : FractionRing (O r t 1))
      rw [hp, map_add]
      congr 1
      apply jj.injective
      rw [map_mul, jj_ka, jj_ka, he, ← hp', map_mul]
    · rintro ⟨a, rfl⟩
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [hPsi _ p 0 (by rw [map_zero, mul_zero, add_zero]; rfl), map_zero]
  · intro b
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨⟨e * ka q, (ev_int he).mul (ka_int q)⟩, ?_⟩
    exact hPsi _ 0 q (by rw [map_zero, zero_add])
  · rw [hPsi _ 0 1 (by rw [map_zero, zero_add, map_one, mul_one]), map_one]
  · apply Subtype.ext
    exact ev_sq he
