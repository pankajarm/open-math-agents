import OMAStatements.S_arxiv_2605_05010_c2
import Mathlib

namespace GluedCenters
open OMA.S_arxiv_2605_05010_c2 Polynomial

/-- The common cofactor of numerator and denominator of the first integral. -/
def K (k : Fin 4) (x y : ℝ) : ℝ :=
  ![2 * (x ^ 2 - y ^ 2), 4 * (x ^ 2 - y ^ 2), 18 * x * y, -18 * x * y] k

lemma eq_zero_of_linear {w κ : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hκ : ContinuousOn κ (Set.Icc 0 T))
    (hw : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt w (κ t * w t) (Set.Icc 0 T) t) (h0 : w 0 = 0) :
    w T = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hκ
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := fun t => κ t * w t) (K := M)
    (fun t ht => (hw t ht).continuousWithinAt) (fun t ht => ?_) h0 (fun t ht => ?_) T ⟨hT.le, le_rfl⟩
  · exact (hw t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM t ⟨ht.1, ht.2.le⟩) (norm_nonneg _)

/-- `F` and `G` have the same cofactor along solutions of `X' = σ P`, `Y' = σ Q`. -/
lemma cofactor (k : Fin 4) {X Y : ℝ → ℝ} {σ t : ℝ} {S : Set ℝ}
    (hX : HasDerivWithinAt X (σ * P k (X t) (Y t)) S t)
    (hY : HasDerivWithinAt Y (σ * Q k (X t) (Y t)) S t) :
    HasDerivWithinAt (fun u => F k (X u) (Y u)) (σ * K k (X t) (Y t) * F k (X t) (Y t)) S t ∧
    HasDerivWithinAt (fun u => G k (X u) (Y u)) (σ * K k (X t) (Y t) * G k (X t) (Y t)) S t := by
  have hX2 := hX.fun_pow 2
  have hY2 := hY.fun_pow 2
  have hX4 := hX.fun_pow 4
  have hX6 := hX.fun_pow 6
  fin_cases k
  · constructor
    · refine (hX2.fun_add hY2).congr_deriv ?_
      simp [P, Q, F, K]; ring
    · refine (((hX.const_mul 2).fun_mul hY).const_add 1).congr_deriv ?_
      simp [P, Q, G, K]; ring
  · constructor
    · refine ((hX2.fun_add hY2).fun_pow 2).congr_deriv ?_
      simp [P, Q, F, K]; ring
    · refine (((hX.const_mul 4).fun_mul hY).const_add 1).congr_deriv ?_
      simp [P, Q, G, K]; ring
  · constructor
    · refine (((hX2.fun_add hY2).fun_sub (hX4.const_mul 4)).fun_add (hX6.const_mul 4)).congr_deriv ?_
      simp [P, Q, F, K]; ring
    · refine (((hX2.const_mul 3).const_add (-1)).fun_pow 3).congr_deriv ?_
      simp [P, G, K]; ring
  · constructor
    · refine (((hX2.fun_add hY2).fun_add (hX4.const_mul 4)).fun_add (hX6.const_mul 4)).congr_deriv ?_
      simp [P, Q, F, K]; ring
    · refine (((hX2.const_mul 3).const_add 1).fun_pow 3).congr_deriv ?_
      simp [P, G, K]; ring

lemma K_cont (k : Fin 4) {X Y : ℝ → ℝ} {S : Set ℝ} (hX : ContinuousOn X S) (hY : ContinuousOn Y S) :
    ContinuousOn (fun t => K k (X t) (Y t)) S := by
  fin_cases k <;> simp only [K, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] <;> fun_prop

lemma undo {a b α β P Q σ : ℝ} (h : a * β - b * α ≠ 0) :
    a * (σ * (β * P - b * Q) / (a * β - b * α)) + b * (σ * (-α * P + a * Q) / (a * β - b * α)) = σ * P ∧
    α * (σ * (β * P - b * Q) / (a * β - b * α)) + β * (σ * (-α * P + a * Q) / (a * β - b * α)) = σ * Q := by
  constructor <;> rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h] <;> ring

lemma cubic_closing {k : Fin 4} {s : Params} {p q : ℝ} (h : CubicArc k s p q) : Closing k s q p := by
  obtain ⟨T, hT, x, y, hd, -, hx0, hy0, hxT, hyT⟩ := h
  have hdet := s.hdet
  set X : ℝ → ℝ := fun t => s.a * x t + s.b * y t + s.c with hXdef
  set Y : ℝ → ℝ := fun t => s.α * x t + s.β * y t + s.γ with hYdef
  have hX : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt X (s.σ * P k (X t) (Y t)) (Set.Icc 0 T) t := by
    intro t ht
    refine ((((hd t ht).1.const_mul s.a).fun_add ((hd t ht).2.const_mul s.b)).add_const s.c).congr_deriv ?_
    exact (undo hdet).1
  have hY : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt Y (s.σ * Q k (X t) (Y t)) (Set.Icc 0 T) t := by
    intro t ht
    refine ((((hd t ht).1.const_mul s.α).fun_add ((hd t ht).2.const_mul s.β)).add_const s.γ).congr_deriv ?_
    exact (undo hdet).2
  have key := eq_zero_of_linear (κ := fun t => s.σ * K k (X t) (Y t))
    (w := fun t => F k (X t) (Y t) * G k (X 0) (Y 0) - F k (X 0) (Y 0) * G k (X t) (Y t)) hT
    (continuousOn_const.mul (K_cont k (fun t ht => (hX t ht).continuousWithinAt)
      (fun t ht => (hY t ht).continuousWithinAt)))
    (fun t ht => by
      obtain ⟨h1, h2⟩ := cofactor k (hX t ht) (hY t ht)
      refine ((h1.mul_const (G k (X 0) (Y 0))).fun_sub (h2.const_mul (F k (X 0) (Y 0)))).congr_deriv ?_
      ring) (by ring)
  simp only [hXdef, hYdef, hx0, hy0, hxT, hyT, mul_zero, zero_add] at key
  exact sub_eq_zero.mp key

lemma linear_closing {s : Params} {p q : ℝ} (h : LinearArc s p q) (hpq : p ≠ q) :
    p + q = 8 * s.B * s.D / (4 * s.A ^ 2 + s.ω ^ 2) := by
  obtain ⟨T, hT, x, y, hd, -, hx0, hy0, hxT, hyT⟩ := h
  have hD := s.hD
  have hω := s.hω
  have hpos : 0 < 4 * s.A ^ 2 + s.ω ^ 2 := by positivity
  let H : ℝ → ℝ := fun t => 4 * (s.D * x t + s.A * y t) ^ 2 + 8 * s.D * (s.C * x t - s.B * y t)
    + s.ω ^ 2 * y t ^ 2
  have key := eq_zero_of_linear (κ := fun _ => 0) (w := fun t => H t - H 0) hT continuousOn_const
    (fun t ht => by
      obtain ⟨h1, h2⟩ := hd t ht
      refine (((((((h1.const_mul s.D).fun_add (h2.const_mul s.A)).fun_pow 2).const_mul 4).fun_add
        (((h1.const_mul s.C).fun_sub (h2.const_mul s.B)).const_mul (8 * s.D))).fun_add
        ((h2.fun_pow 2).const_mul (s.ω ^ 2))).sub_const (H 0)).congr_deriv ?_
      field_simp
      ring) (by ring)
  simp only [H, hx0, hy0, hxT, hyT] at key
  rw [eq_div_iff hpos.ne']
  have : (q - p) * ((p + q) * (4 * s.A ^ 2 + s.ω ^ 2) - 8 * s.B * s.D) = 0 := by linear_combination key
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hpq.symm))

/-- Numerators reduced modulo the denominators, as polynomials along a line `(X, Y)`. -/
noncomputable def Fr (k : Fin 4) (X Y : ℝ[X]) : ℝ[X] :=
  ![X ^ 2 + Y ^ 2, (X ^ 2 + Y ^ 2) ^ 2, Y ^ 2 - C (1 / 3) * X ^ 2 + C (4 / 27),
    Y ^ 2 - C (1 / 3) * X ^ 2 - C (4 / 27)] k

noncomputable def Gr (k : Fin 4) (X Y : ℝ[X]) : ℝ[X] :=
  ![1 + C 2 * X * Y, 1 + C 4 * X * Y, (-1 + C 3 * X ^ 2) ^ 3, (1 + C 3 * X ^ 2) ^ 3] k

/-- The closing equation for the pair `m - u, m + u`, as a polynomial in `u`. -/
noncomputable def R (k : Fin 4) (s : Params) (m : ℝ) : ℝ[X] :=
  let X₁ := C s.b * (C m - X) + C s.c
  let Y₁ := C s.β * (C m - X) + C s.γ
  let X₂ := C s.b * (C m + X) + C s.c
  let Y₂ := C s.β * (C m + X) + C s.γ
  Fr k X₁ Y₁ * Gr k X₂ Y₂ - Fr k X₂ Y₂ * Gr k X₁ Y₁

lemma R_eval (k : Fin 4) (s : Params) (m u : ℝ) :
    (R k s m).eval u = 0 ↔ Closing k s (m - u) (m + u) := by
  have h : (R k s m).eval u =
      F k (s.b * (m - u) + s.c) (s.β * (m - u) + s.γ) * G k (s.b * (m + u) + s.c) (s.β * (m + u) + s.γ) -
      F k (s.b * (m + u) + s.c) (s.β * (m + u) + s.γ) * G k (s.b * (m - u) + s.c) (s.β * (m - u) + s.γ) := by
    fin_cases k <;> simp [R, Fr, Gr, F, G] <;> ring
  rw [h, sub_eq_zero, Closing]

lemma Fr_deg (k : Fin 4) {X Y : ℝ[X]} (hX : X.natDegree ≤ 1) (hY : Y.natDegree ≤ 1) :
    (Fr k X Y).natDegree ≤ ![2, 4, 2, 2] k := by
  have hX2 : (X ^ 2).natDegree ≤ 2 := natDegree_pow_le_of_le 2 hX
  have hY2 : (Y ^ 2).natDegree ≤ 2 := natDegree_pow_le_of_le 2 hY
  have hs : (X ^ 2 + Y ^ 2).natDegree ≤ 2 := natDegree_add_le_of_degree_le hX2 hY2
  have hc : (C (1 / 3) * X ^ 2 : ℝ[X]).natDegree ≤ 2 := (natDegree_C_mul_le _ _).trans hX2
  have hd : (Y ^ 2 - C (1 / 3) * X ^ 2 : ℝ[X]).natDegree ≤ 2 := natDegree_sub_le_of_le hY2 hc
  fin_cases k
  · exact hs
  · exact natDegree_pow_le_of_le 2 hs
  · exact natDegree_add_le_of_degree_le hd (by simp)
  · have h0 : (C (4 / 27) : ℝ[X]).natDegree ≤ 2 := by rw [natDegree_C]; exact Nat.zero_le _
    exact natDegree_sub_le_of_le hd h0

lemma Gr_deg (k : Fin 4) {X Y : ℝ[X]} (hX : X.natDegree ≤ 1) (hY : Y.natDegree ≤ 1) :
    (Gr k X Y).natDegree ≤ ![2, 2, 6, 6] k := by
  have hXY : ∀ r : ℝ, (1 + C r * X * Y : ℝ[X]).natDegree ≤ 2 := fun r =>
    natDegree_add_le_of_degree_le (by simp)
      (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans hX) hY)
  have hc : (C 3 * X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
    (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le 2 hX)
  fin_cases k
  · exact hXY 2
  · exact hXY 4
  · exact natDegree_pow_le_of_le 3 (natDegree_add_le_of_degree_le (by simp) hc)
  · exact natDegree_pow_le_of_le 3 (natDegree_add_le_of_degree_le (by simp) hc)

lemma R_deg (k : Fin 4) (s : Params) (m : ℝ) : (R k s m).natDegree ≤ 2 * ![1, 2, 3, 3] k + 2 := by
  have l1 : ∀ b c : ℝ, (C b * (C m - X) + C c : ℝ[X]).natDegree ≤ 1 := fun b c => by compute_degree
  have l2 : ∀ b c : ℝ, (C b * (C m + X) + C c : ℝ[X]).natDegree ≤ 1 := fun b c => by compute_degree
  have := natDegree_sub_le_of_le
    (natDegree_mul_le_of_le (Fr_deg k (l1 s.b s.c) (l1 s.β s.γ)) (Gr_deg k (l2 s.b s.c) (l2 s.β s.γ)))
    (natDegree_mul_le_of_le (Fr_deg k (l2 s.b s.c) (l2 s.β s.γ)) (Gr_deg k (l1 s.b s.c) (l1 s.β s.γ)))
  refine this.trans ?_
  fin_cases k <;> simp

lemma closing_symm {k : Fin 4} {s : Params} {p q : ℝ} (h : Closing k s p q) : Closing k s q p :=
  Eq.symm h

/-- A nonzero real polynomial vanishing at `0` and `± u`, `u ∈ U`, has degree at least `2 |U| + 1`. -/
lemma count (R : ℝ[X]) (hR : R ≠ 0) (U : Finset ℝ) (hU : ∀ u ∈ U, 0 < u)
    (h0 : R.eval 0 = 0) (h : ∀ u ∈ U, R.eval u = 0 ∧ R.eval (-u) = 0) :
    2 * U.card + 1 ≤ R.natDegree := by
  classical
  have hsub : insert 0 (U ∪ U.image Neg.neg) ⊆ R.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hR, IsRoot.def]
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | hx | ⟨u, hu, rfl⟩
    · exact h0
    · exact (h x hx).1
    · exact (h u hu).2
  have hdisj : Disjoint U (U.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx'
    linarith [hU _ hx, hU _ hu]
  have hnot : (0 : ℝ) ∉ U ∪ U.image Neg.neg := by
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨fun h => (hU 0 h).false, fun u hu h => by linarith [hU u hu]⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ neg_injective] at hcard
  have := (Multiset.toFinset_card_le R.roots).trans (card_roots' R)
  omega

lemma bound (k : Fin 4) (s : Params) (hnd : ¬ Degenerate k s) :
    (cycles k s).Finite ∧ (cycles k s).ncard ≤ ![1, 2, 3, 3] k := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = 8 * s.B * s.D / (4 * s.A ^ 2 + s.ω ^ 2) / 2 := ⟨_, rfl⟩
  have hR : R k s m ≠ 0 := by
    intro h
    refine hnd fun y => ?_
    have := (R_eval k s m (m - y)).mp (by rw [h, eval_zero])
    rw [sub_sub_cancel] at this
    rwa [show 8 * s.B * s.D / (4 * s.A ^ 2 + s.ω ^ 2) - y = m + (m - y) by rw [hm]; ring]
  let U : Finset ℝ := (R k s m).roots.toFinset.filter (0 < ·)
  have hU : ∀ u ∈ U, 0 < u := fun u hu => (Finset.mem_filter.mp hu).2
  have hroot : ∀ u ∈ U, (R k s m).eval u = 0 := fun u hu =>
    (mem_roots hR).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hu).1)
  have hcard := count (R k s m) hR U hU ((R_eval k s m 0).mpr (by rw [sub_zero, add_zero]; exact rfl))
    (fun u hu => ⟨hroot u hu, (R_eval k s m (-u)).mpr (by
      rw [sub_neg_eq_add, ← sub_eq_add_neg]
      exact closing_symm ((R_eval k s m u).mp (hroot u hu)))⟩)
  have hsub : cycles k s ⊆ ((U.image fun u => (m - u, m + u) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    rintro ⟨p, q⟩ ⟨hpq, h⟩
    have hpq : p < q := hpq
    have h' : p + q = 2 * m ∧ Closing k s p q := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by rw [linear_closing h1 hpq.ne, hm]; ring, cubic_closing h2⟩
      · exact ⟨by rw [add_comm, linear_closing h1 hpq.ne', hm]; ring, closing_symm (cubic_closing h2)⟩
    have e1 : m - (q - p) / 2 = p := by linarith [h'.1]
    have e2 : m + (q - p) / 2 = q := by linarith [h'.1]
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(q - p) / 2, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hR).mpr ?_), by linarith⟩,
      by rw [e1, e2]⟩
    exact (R_eval k s m _).mpr (by rw [e1, e2]; exact h'.2)
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := Finset.card_image_le (s := U) (f := fun u => (m - u, m + u))
  have h3 := R_deg k s m
  omega

/-- A system that is not degenerate. -/
def ex : Params :=
  { A := 0, B := 0, C := 0, D := 1, ω := 1, a := 0, b := 1, c := 1, α := 1, β := 0, γ := 1, σ := 1,
    hD := one_pos, hω := one_pos, hdet := by norm_num, hσ := one_ne_zero }

lemma ex_nondeg (k : Fin 4) : ¬ Degenerate k ex := by
  intro h
  fin_cases k
  · have := h 2
    norm_num [Closing, ex, F, G] at this
  all_goals
    have := h 1
    norm_num [Closing, ex, F, G] at this

end GluedCenters

open OMA.S_arxiv_2605_05010_c2 GluedCenters in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_05010_c2.main :=
  ⟨bound, fun k => ⟨ex, ex_nondeg k⟩⟩
