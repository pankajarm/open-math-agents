import OMAStatements.S_arxiv_2504_19330_c2
import Mathlib

namespace DTCBFProof

open MvPolynomial Matrix OMA.S_arxiv_2504_19330_c2

lemma sum_symm {R : Type} [CommRing R] {m : ℕ} (F : Fin m → Fin m → R) (hF : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j, F i j = ∑ i, ∑ j ∈ Finset.Ici i, (if i = j then F i i else 2 * F i j) := by
  have h1 : ∀ i j : Fin m, F i j = (if i ≤ j then F i j else 0) + (if j < i then F i j else 0) := by
    intro i j
    by_cases h : i ≤ j
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mp h]
  have h2 : ∑ i, ∑ j, F i j = ∑ i, ∑ j, ((if i ≤ j then F i j else 0) + (if i < j then F i j else 0)) := by
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => if i < j then F i j else 0), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hF j i]
    exact h1 i j
  rw [h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : Finset.Ici i = Finset.univ.filter (fun j => i ≤ j) := by ext; simp
  rw [h3, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.le, h.ne]; ring
  · subst h; simp
  · simp [not_le.mpr h, not_lt.mpr h.le]

lemma bind_poly {n : ℕ} (h : Quad n) (v : Fin n → Poly n) :
    bind₁ v h.poly = C h.c₀ + (fun k => C (h.c₁ k)) ⬝ᵥ v + v ⬝ᵥ (h.c₂.map C *ᵥ v) := by
  simp only [Quad.poly, map_add, map_sum, map_mul, bind₁_X_right, algHom_C, dotProduct, mulVec,
    Matrix.map_apply, Finset.mul_sum, algebraMap_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma expansion {n m q : ℕ} (S : Sys n m q) (h : Quad n) (p : Fin m → Poly n) :
    bind₁ (fun k => S.f k + ∑ i, S.g k i * p i) h.poly =
      ∑ i, ∑ j ∈ Finset.Ici i, S.a h i j * (p i * p j) + ∑ i, S.b h i * p i + S.c h := by
  have e : (fun k => S.f k + ∑ i, S.g k i * p i) = S.f + S.g *ᵥ p := by
    ext1 k; simp [mulVec, dotProduct]
  have hs : (h.c₂.map (C : ℝ → Poly n))ᵀ = h.c₂.map C := by
    rw [← Matrix.transpose_map, h.symm.eq]
  have hsG : ∀ i j, S.gram h i j = S.gram h j i := by
    intro i j
    have : (S.gram h)ᵀ = S.gram h := by
      simp only [Sys.gram, Matrix.transpose_mul, Matrix.transpose_transpose, hs, Matrix.mul_assoc]
    exact congrFun (congrFun this j) i
  have q1 : ∑ i, ∑ j ∈ Finset.Ici i, S.a h i j * (p i * p j) = p ⬝ᵥ (S.gram h *ᵥ p) := by
    have := sum_symm (fun i j => S.gram h i j * (p i * p j)) (fun i j => by simp only [hsG i j]; ring)
    calc _ = ∑ i, ∑ j ∈ Finset.Ici i, (if i = j then S.gram h i i * (p i * p i)
              else 2 * (S.gram h i j * (p i * p j))) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            unfold Sys.a
            split_ifs with hij
            · subst hij; rfl
            · ring
      _ = _ := by
            rw [← this]
            simp only [dotProduct, mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have q2 : ∑ i, S.b h i * p i = (fun k => C (h.c₁ k)) ⬝ᵥ (S.g *ᵥ p)
      + 2 * (S.f ⬝ᵥ (h.c₂.map C *ᵥ (S.g *ᵥ p))) := by
    rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
    simp only [Sys.b, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have q3 : p ⬝ᵥ (S.gram h *ᵥ p) = (S.g *ᵥ p) ⬝ᵥ (h.c₂.map C *ᵥ (S.g *ᵥ p)) := by
    rw [Sys.gram, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
  have q4 : (S.g *ᵥ p) ⬝ᵥ (h.c₂.map C *ᵥ S.f) = S.f ⬝ᵥ (h.c₂.map C *ᵥ (S.g *ᵥ p)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, dotProduct_comm]
  rw [e, bind_poly, q1, q2, q3, Sys.c, bind_poly]
  simp only [dotProduct_add, add_dotProduct, mulVec_add]
  rw [q4]
  ring

lemma sos_nonneg {n : ℕ} {p : Poly n} (hp : IsSumSq p) (x : Fin n → ℝ) : 0 ≤ eval x p :=
  by
  induction hp with
  | zero => simp
  | sq_add a _ ih => simp only [map_add, map_mul]; nlinarith [mul_self_nonneg (eval x a)]

lemma psd_ineq {n : ℕ} {p y : Poly n} (h : PSD p y) (x : Fin n → ℝ) : eval x p ^ 2 ≤ eval x y := by
  have := (h x).det_nonneg
  rw [Matrix.det_fin_two_of] at this
  nlinarith

/-- The diagonal terms (Proposition 14). -/
lemma diag_ineq {h a p t s0 s1 s2 s3 : ℝ} (hh : 0 ≤ h) (h0 : 0 ≤ s0) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2)
    (h3 : 0 ≤ s3) (e1 : p ^ 2 ≤ t - s0 * h + s1 * a) (e2 : 0 ≤ -t - s2 * h - s3 * a) :
    a * t ≤ a * (p * p) := by
  have k0 := mul_nonneg h0 hh
  have k2 := mul_nonneg h2 hh
  rcases le_total a 0 with ha | ha
  · have := mul_nonneg h1 (neg_nonneg.mpr ha)
    exact mul_le_mul_of_nonpos_left (by nlinarith) ha
  · have := mul_nonneg h3 ha
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg p]) ha

/-- The mixed terms (Propositions 16 and 17). -/
lemma mixed_ineq {h a p r t : ℝ} {T D : Fin 3 → ℝ} {x y : Fin 8 → ℝ} (hh : 0 ≤ h)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (e24 : p ^ 2 ≤ T 0 - x 0 * h + x 1 * a) (e25 : r ^ 2 ≤ T 1 - x 2 * h + x 3 * a)
    (e26 : 0 ≤ T 2 - x 4 * h + x 5 * a) (e27 : 0 ≤ 2 * t - (T 0 + T 1 + T 2) - x 6 * h + x 7 * a)
    (e28 : p ^ 2 ≤ D 0 - y 0 * h - y 1 * a) (e29 : r ^ 2 ≤ D 1 - y 2 * h - y 3 * a)
    (e30 : 0 ≤ -D 2 - y 4 * h - y 5 * a) (e31 : 0 ≤ (D 2 - D 0 - D 1) - 2 * t - y 6 * h - y 7 * a) :
    a * t ≤ a * (p * r) := by
  rcases le_total a 0 with ha | ha
  · have k := fun i => mul_nonneg (hx i) hh
    have l := fun i => mul_nonneg (hx i) (neg_nonneg.mpr ha)
    refine mul_le_mul_of_nonpos_left ?_ ha
    linarith [k 0, k 2, k 4, k 6, l 1, l 3, l 5, l 7, sq_nonneg (p - r), sub_sq p r]
  · have k := fun i => mul_nonneg (hy i) hh
    have l := fun i => mul_nonneg (hy i) ha
    refine mul_le_mul_of_nonneg_left ?_ ha
    linarith [k 0, k 2, k 4, k 6, l 1, l 3, l 5, l 7, sq_nonneg (p + r), add_sq p r]

lemma eval_next {n m q : ℕ} (S : Sys n m q) (h : Quad n) (p : Fin m → Poly n) (x : Fin n → ℝ) :
    eval (S.next x fun i => eval x (p i)) h.poly =
      ∑ i, ∑ j ∈ Finset.Ici i, eval x (S.a h i j) * (eval x (p i) * eval x (p j))
        + ∑ i, eval x (S.b h i) * eval x (p i) + eval x (S.c h) := by
  have := congrArg (eval x) (expansion S h p)
  simp only [map_add, map_sum, map_mul] at this
  rw [← this, bind₁, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  have e := comp_aeval_apply (fun k => S.f k + ∑ i, S.g k i * p i) (aeval (R := ℝ) x) h.poly
  simp only [RingHom.coe_coe] at e ⊢
  rw [e]
  congr 2
  ext1 k
  simp [Sys.next]

lemma step {n m q : ℕ} {S : Sys n m q} {h : Quad n} {γ₀ : ℝ} {V : Vars n m q}
    (H : Feasible S h γ₀ V) {x : Fin n → ℝ} (hx : x ∈ h.set) :
    (fun i => eval x (V.π i)) ∈ S.inputs ∧
      eval (S.next x fun i => eval x (V.π i)) h.poly - eval x h.poly + γ₀ * eval x h.poly ≥ 0 := by
  have hh : 0 ≤ eval x h.poly := hx
  constructor
  · intro r
    have h1 := sos_nonneg (H.eq14b r) x
    have h2 := mul_nonneg (sos_nonneg (H.sosΨ r) x) hh
    simp only [map_add, map_sub, map_sum, map_mul, eval_C] at h1
    simp only [mulVec, dotProduct]
    linarith
  · rw [eval_next]
    have h1 := sos_nonneg H.eq17 x
    have h2 := mul_nonneg (sos_nonneg H.sosΛ x) hh
    simp only [map_add, map_sub, map_sum, map_mul, eval_C] at h1
    have h3 : ∑ i, ∑ j ∈ Finset.Ici i, eval x (S.a h i j) * eval x (V.πt i j) ≤
        ∑ i, ∑ j ∈ Finset.Ici i, eval x (S.a h i j) * (eval x (V.π i) * eval x (V.π j)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
      rcases (Finset.mem_Ici.mp hj).eq_or_lt with hij | hij
      · subst hij
        have e1 := psd_ineq (H.eq21 i) x
        have e2 := sos_nonneg (H.eq22 i) x
        simp only [map_add, map_sub, map_mul, map_neg] at e1 e2
        exact diag_ineq hh (sos_nonneg (H.sosσ 0 i) x) (sos_nonneg (H.sosσ 1 i) x)
          (sos_nonneg (H.sosσ 2 i) x) (sos_nonneg (H.sosσ 3 i) x) e1 e2
      · have e24 := psd_ineq (H.eq24 i j hij) x
        have e25 := psd_ineq (H.eq25 i j hij) x
        have e26 := sos_nonneg (H.eq26 i j hij) x
        have e27 := sos_nonneg (H.eq27 i j hij) x
        have e28 := psd_ineq (H.eq28 i j hij) x
        have e29 := psd_ineq (H.eq29 i j hij) x
        have e30 := sos_nonneg (H.eq30 i j hij) x
        have e31 := sos_nonneg (H.eq31 i j hij) x
        simp only [map_add, map_sub, map_mul, map_neg, map_ofNat] at e24 e25 e26 e27 e28 e29 e30 e31
        exact mixed_ineq (T := fun k => eval x (V.Θ k i j)) (D := fun k => eval x (V.Δ k i j))
          (x := fun k => eval x (V.ξ k i j)) (y := fun k => eval x (V.η k i j)) hh
          (fun k => sos_nonneg (H.sosξ k i j hij) x) (fun k => sos_nonneg (H.sosη k i j hij) x)
          e24 e25 e26 e27 e28 e29 e30 e31
    linarith

lemma safe {n : ℕ} {h : Quad n} {s : Poly n} (H : SafeCert h s) {x : Fin n → ℝ} (hx : x ∈ h.set) :
    0 ≤ eval x s := by
  obtain ⟨ε, hε, Φ, h1, h2⟩ := H
  have hh : 0 ≤ eval x h.poly := hx
  have e1 := sos_nonneg h1 x
  have e2 := sos_nonneg h2 x
  simp only [map_add, map_sub, map_mul, map_neg, eval_C] at e2
  by_contra hs
  have := mul_nonneg e1 (neg_nonneg.mpr (not_le.mp hs).le)
  linarith

/-- The barrier function `1 - x²`. -/
noncomputable def hI : Quad 1 := ⟨1, fun _ => 0, !![-1], by ext i j; fin_cases i; fin_cases j; rfl⟩

lemma hI_poly : hI.poly = 1 - X 0 ^ 2 := by
  simp [hI, Quad.poly]; ring

/-- The policy `π(x) = -x/2` with its multipliers. -/
noncomputable def VI : Vars 1 1 2 where
  π := fun _ => -(C (1 / 2) * X 0)
  πt := fun _ _ => (C (1 / 2) * X 0) ^ 2
  Λ := 0
  Ψ := fun _ => C (1 / 2) ^ 2
  σ := ![0, 0, 0, fun _ => (C (1 / 2) * X 0) ^ 2]
  Θ := 0
  Δ := 0
  ξ := 0
  η := 0

lemma sq_sos {n : ℕ} (p : Poly n) : IsSumSq (p ^ 2) := by rw [sq]; exact IsSumSq.mul_self p

lemma aI : integrator.a hI 0 0 = -1 := by
  simp [Sys.a, Sys.gram, integrator, hI, Matrix.mul_apply]

lemma bI : integrator.b hI 0 = -2 * X 0 := by
  simp [Sys.b, integrator, hI, Matrix.mul_apply, vecMul, dotProduct]

lemma cI : integrator.c hI = 1 - X 0 ^ 2 := by
  simp [Sys.c, hI_poly, integrator]

lemma half : (C (1 / 2) : Poly 1) * 2 = 1 := by
  rw [show (2 : Poly 1) = C 2 from rfl, ← C_mul]; norm_num

lemma feas : Feasible integrator hI (1 / 2) VI where
  sosΛ := IsSumSq.zero
  sosΨ := fun _ => sq_sos _
  sosσ := by
    intro r i
    fin_cases r
    · exact IsSumSq.zero
    · exact IsSumSq.zero
    · exact IsSumSq.zero
    · exact sq_sos _
  sosξ := fun r i j hij => absurd hij (by omega)
  sosη := fun r i j hij => absurd hij (by omega)
  eq14b := by
    intro r
    have key : ∀ t : Poly 1, t ^ 2 = X 0 ^ 2 → IsSumSq (-(C (1 / 2) * t) + 1 - C (1 / 2) ^ 2 * hI.poly) := by
      intro t ht
      have : -(C (1 / 2) * t) + 1 - C (1 / 2) ^ 2 * hI.poly =
          (C (1 / 2) * t - C (1 / 2)) ^ 2 + (C (1 / 2) ^ 2 + C (1 / 2) ^ 2) := by
        rw [hI_poly]
        linear_combination (C (1 / 2) * t - (1 + 2 * C (1 / 2))) * half - C (1 / 2) ^ 2 * ht
      rw [this]
      exact (sq_sos _).add ((sq_sos _).add (sq_sos _))
    fin_cases r
    · have := key (X 0) rfl
      simpa [VI, integrator] using this
    · have := key (-X 0) (by ring)
      simpa [VI, integrator] using this
  eq17 := by
    have e : (Finset.Ici (0 : Fin 1)) = {0} := rfl
    rw [Fin.sum_univ_one, Fin.sum_univ_one, e, Finset.sum_singleton, aI, bI, cI, hI_poly]
    have : (-1 * VI.πt 0 0 + -2 * X 0 * VI.π 0 + (1 - X 0 ^ 2) - (1 - X 0 ^ 2)
        + C (1 / 2) * (1 - X 0 ^ 2) - VI.Λ * (1 - X 0 ^ 2) : Poly 1) =
        (C (1 / 2) * X 0) ^ 2 + (C (1 / 2) ^ 2 + C (1 / 2) ^ 2) := by
      simp only [VI]
      linear_combination (-C (1 / 2) - C (1 / 2) * X 0 ^ 2 + 0) * half
    rw [this]
    exact (sq_sos _).add ((sq_sos _).add (sq_sos _))
  eq21 := by
    intro i x
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have : VI.πt 0 0 - VI.σ 0 0 * hI.poly + VI.σ 1 0 * integrator.a hI 0 0 = VI.π 0 ^ 2 := by
      simp [VI]
    rw [this, map_pow]
    have h2 : !![1, eval x (VI.π 0); eval x (VI.π 0), eval x (VI.π 0) ^ 2] =
        Matrix.vecMulVec ![1, eval x (VI.π 0)] (star ![1, eval x (VI.π 0)]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, sq]
    rw [h2]
    exact Matrix.posSemidef_vecMulVec_self_star _
  eq22 := by
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [aI]
    have : -VI.πt 0 0 - VI.σ 2 0 * hI.poly - VI.σ 3 0 * (-1) = 0 := by simp [VI]
    rw [this]; exact IsSumSq.zero
  eq24 := fun i j hij => absurd hij (by omega)
  eq25 := fun i j hij => absurd hij (by omega)
  eq26 := fun i j hij => absurd hij (by omega)
  eq27 := fun i j hij => absurd hij (by omega)
  eq28 := fun i j hij => absurd hij (by omega)
  eq29 := fun i j hij => absurd hij (by omega)
  eq30 := fun i j hij => absurd hij (by omega)
  eq31 := fun i j hij => absurd hij (by omega)

lemma safeI : SafeCert hI (4 - X 0 ^ 2) := by
  refine ⟨2, by norm_num, 1, by simpa using sq_sos (1 : Poly 1), ?_⟩
  have : -hI.poly - C 2 + 1 * (4 - X 0 ^ 2) = 1 ^ 2 := by
    rw [hI_poly, show (C 2 : Poly 1) = 2 from rfl]; ring
  rw [this]; exact sq_sos _

end DTCBFProof

open MvPolynomial OMA.S_arxiv_2504_19330_c2 DTCBFProof in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_19330_c2.main := by
  refine ⟨fun n m q S h p => expansion S h p, ?_, hI, VI, feas, safeI⟩
  intro n m q S h γ₀ V h0 h1 H
  have inv : ∀ x ∈ h.set, S.next x (fun i => eval x (V.π i)) ∈ h.set := by
    intro x hx
    have := (step H hx).2
    have hh : 0 ≤ eval x h.poly := hx
    have h2 := mul_nonneg h0.le hh
    have h3 := mul_le_mul_of_nonneg_right h1 hh
    show 0 ≤ eval (S.next x fun i => eval x (V.π i)) h.poly
    linarith
  refine ⟨fun x hx => step H hx, ⟨fun r => γ₀ * r, by fun_prop, ?_, by simp, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a _ b _ hab
    exact mul_lt_mul_of_pos_left hab h0
  · exact Filter.tendsto_id.const_mul_atTop h0
  · intro r hr; nlinarith
  · intro x hx
    obtain ⟨h2, h3⟩ := step H (x := x) hx
    exact ⟨_, h2, by linarith⟩
  · intro x hx
    exact ⟨_, (step H hx).1, inv x hx⟩
  · intro x hx0 hx t
    have : x t ∈ h.set := by
      induction t with
      | zero => exact hx0
      | succ t ih => rw [hx t]; exact inv _ ih
    exact ⟨this, fun s hs => safe hs this⟩
