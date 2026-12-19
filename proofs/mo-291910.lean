import OMAStatements.S_mo_291910
import Mathlib
-- Credit: @pankajarm

namespace OMA.X258A
open MvPolynomial Matrix Filter Topology OMA.S_mo_291910

noncomputable def zf (e : Var → ℂ) : V := fun i => e (.inl i) + Complex.I * e (.inr (.inl i))
noncomputable def bf (e : Var → ℂ) : V := fun i => e (.inl i) - Complex.I * e (.inr (.inl i))
noncomputable def uf (e : Var → ℂ) : V := fun i => e (.inr (.inr i))

lemma ev_vec_cross (e : Var → ℂ) (p q : N → R) :
    (fun i => eval e ((p ⨯₃ q) i)) = (fun i => eval e (p i)) ⨯₃ (fun i => eval e (q i)) := by
  funext i
  fin_cases i <;> simp [cross_apply]

lemma ev_dot (e : Var → ℂ) (p q : N → R) :
    eval e (p ⬝ᵥ q) = (fun i => eval e (p i)) ⬝ᵥ (fun i => eval e (q i)) := by
  simp [dotProduct, map_sum]

lemma ev_subst (A : Form) (p : N → R) (e : Var → ℂ) :
    (fun i => eval e (substitute A p i)) = coeffs A (fun j => eval e (p j)) := by
  funext i
  simp only [substitute, S_mo_291910.coeffs]
  change aeval e (bind₁ p (A i)) = _
  rw [aeval_bind₁]
  rfl

lemma ev_horiz (e : Var → ℂ) (z b w : N → R) :
    (fun i => eval e (horizontal z b w i)) =
      horizontal (fun i => eval e (z i)) (fun i => eval e (b i)) (fun i => eval e (w i)) := by
  funext i
  simp [horizontal, ev_dot]

lemma ev_Z (e : Var → ℂ) : (fun i => eval e (Z i)) = zf e := by
  funext i; simp [Z, zf]
lemma ev_B (e : Var → ℂ) : (fun i => eval e (B i)) = bf e := by
  funext i; simp [B, bf]
lemma ev_U (e : Var → ℂ) : (fun i => eval e (U i)) = uf e := by
  funext i; simp [U, uf]

lemma eval_test (A : Form) (e : Var → ℂ) :
    eval e (test A) =
      coeffs A (zf e + horizontal (zf e) (bf e) (coeffs A (zf e) ⨯₃ uf e)) ⬝ᵥ
        horizontal (zf e) (bf e) (coeffs A (zf e) ⨯₃ uf e) := by
  unfold test
  simp only []
  rw [ev_dot, ev_subst, ev_horiz, ev_vec_cross, ev_subst, ev_Z, ev_B, ev_U]
  congr 2
  funext j
  simp only [Pi.add_apply, map_add]
  rw [show eval e (Z j) = zf e j from congrFun (ev_Z e) j]
  have := congrFun (ev_horiz e Z B (substitute A Z ⨯₃ U)) j
  rw [this, ev_vec_cross, ev_subst, ev_Z, ev_B, ev_U]


lemma ev_aeval (f : N → Polynomial ℂ) (s : ℂ) (p : MvPolynomial N ℂ) :
    (aeval f p).eval s = eval (fun j => (f j).eval s) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

lemma poly_one (A : Form) (z h : V)
    (hev : ∀ᶠ t : ℝ in 𝓝 0, S_mo_291910.coeffs A (z + (t : ℂ) • h) ⬝ᵥ h = 0) :
    S_mo_291910.coeffs A (z + h) ⬝ᵥ h = 0 := by
  let Q : Polynomial ℂ := ∑ i, aeval (fun j => Polynomial.C (z j) + Polynomial.X * Polynomial.C (h j)) (A i) * Polynomial.C (h i)
  have hQ : ∀ s : ℂ, Q.eval s = S_mo_291910.coeffs A (z + s • h) ⬝ᵥ h := by
    intro s
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, ev_aeval, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X, dotProduct, S_mo_291910.coeffs]
    rfl
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.mp hev
  have hanti : StrictAnti (fun n : ℕ => ε / ((n : ℝ) + 2)) := by
    apply strictAnti_nat_of_succ_lt
    intro n
    apply div_lt_div_of_pos_left hε (by positivity)
    push_cast; linarith
  have hinj : Function.Injective (fun n : ℕ => ((ε / ((n : ℝ) + 2) : ℝ) : ℂ)) :=
    Complex.ofReal_injective.comp hanti.injective
  have hQ0 : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective hinj)
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    rw [hQ]
    apply hP
    have h1 : 0 < ε / ((n : ℝ) + 2) := by positivity
    have h2 : ε / ((n : ℝ) + 2) < ε := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_pos h1]; exact h2
  have := hQ 1
  rw [hQ0, one_smul] at this
  simpa using this.symm

lemma key (A : Form) (hE : ∀ z : V, S_mo_291910.coeffs A z ⬝ᵥ z = 0) (hFS : FS A)
    (e : Var → ℂ) (hb : bf e = star (zf e)) : eval e (test A) = 0 := by
  rw [eval_test, hb]
  set z := zf e
  set a := S_mo_291910.coeffs A z
  set h := horizontal z (star z) (a ⨯₃ uf e) with hh
  by_cases hz : z = 0
  · have : h = 0 := by simp [hh, horizontal, hz]
    rw [this]; simp
  by_cases ha : a = 0
  · have : h = 0 := by simp [hh, horizontal, ha]
    rw [this]; simp
  apply poly_one
  apply hFS z h hz ha
  · simp only [hh, horizontal, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
  · simp only [hh, horizontal, dotProduct_sub, dotProduct_smul, smul_eq_mul, dot_self_cross, hE z, a]
    ring

lemma zf_real (z : V) (u : V) :
    zf (Sum.elim (fun i => ((z i).re : ℂ)) (Sum.elim (fun i => ((z i).im : ℂ)) u)) = z := by
  funext i
  simp only [zf, Sum.elim_inl, Sum.elim_inr]
  apply Complex.ext <;> simp

lemma bf_real (z : V) (u : V) :
    bf (Sum.elim (fun i => ((z i).re : ℂ)) (Sum.elim (fun i => ((z i).im : ℂ)) u)) = star z := by
  funext i
  simp only [bf, Sum.elim_inl, Sum.elim_inr]
  apply Complex.ext <;> simp

lemma uf_real (z : V) (u : V) :
    uf (Sum.elim (fun i => ((z i).re : ℂ)) (Sum.elim (fun i => ((z i).im : ℂ)) u)) = u := by
  funext i
  simp [uf]

lemma bf_of_real (e : Var → ℂ) (he : ∀ j, (e j).im = 0) : bf e = star (zf e) := by
  funext i
  have h1 := he (.inl i)
  have h2 := he (.inr (.inl i))
  simp only [bf, zf, Pi.star_apply]
  apply Complex.ext <;> simp [h1, h2]

lemma star_self_ne (z : V) (hz : z ≠ 0) : star z ⬝ᵥ z ≠ 0 := by
  intro h
  apply hz
  funext i
  have hnn : ∀ j, 0 ≤ ((star z j) * z j).re := by
    intro j; simp [Complex.mul_re]; nlinarith [sq_nonneg (z j).re, sq_nonneg (z j).im]
  have hsum : ∑ j, ((star z j) * z j).re = 0 := by
    have := congrArg Complex.re h
    simpa [dotProduct, Complex.re_sum] using this
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hsum i (Finset.mem_univ _)
  simp [Complex.mul_re] at hi
  apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (z i).re, sq_nonneg (z i).im]

theorem solves (A : Form) (hE : ∀ z : V, S_mo_291910.coeffs A z ⬝ᵥ z = 0) :
    FS A ↔ test A = 0 := by
  constructor
  · intro hFS
    let S : Var → Finset ℂ := fun j => (Finset.range (degreeOf j (test A) + 1)).image (fun n : ℕ => (n : ℂ))
    apply eq_zero_of_eval_zero_at_prod_finset (test A) S
    · intro j
      simp only [S]
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega
    · intro x hx
      apply key A hE hFS
      apply bf_of_real
      intro j
      obtain ⟨n, _, hn⟩ := Finset.mem_image.mp (hx j)
      rw [← hn]; simp
  · intro ht z v hz ha hzv hav
    apply Eventually.of_forall
    intro t
    by_cases ht0 : t = 0
    · simp [ht0]; exact hav
    set a := S_mo_291910.coeffs A z with ha'
    have hc := star_self_ne z hz
    have hk : a ⬝ᵥ star a ≠ 0 := by
      rw [dotProduct_comm]; exact star_self_ne a ha
    set c := star z ⬝ᵥ z
    set k := a ⬝ᵥ star a
    let u : V := ((t : ℂ) / c / k) • (v ⨯₃ star a)
    let e : Var → ℂ := Sum.elim (fun i => ((z i).re : ℂ)) (Sum.elim (fun i => ((z i).im : ℂ)) u)
    have h0 := congrArg (eval e) ht
    rw [map_zero, eval_test, zf_real, bf_real, uf_real] at h0
    have hw : a ⨯₃ u = ((t : ℂ) / c) • v := by
      simp only [u, map_smul, cross_cross_eq_smul_sub_smul']
      rw [dotProduct_comm v a, hav, zero_smul, sub_zero, smul_smul]
      congr 1
      field_simp
      rfl
    have hh : horizontal z (star z) (a ⨯₃ u) = (t : ℂ) • v := by
      rw [hw]
      simp only [horizontal, dotProduct_smul, hzv, smul_zero, zero_smul, sub_zero, smul_smul]
      congr 1
      field_simp
      exact mul_comm _ _
    rw [← ha', hh, dotProduct_smul, smul_eq_mul] at h0
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
    exact (mul_eq_zero.mp h0).resolve_left ht'

end OMA.X258A

theorem OMA.solution : type_of% @OMA.S_mo_291910.main := by
  intro A d _ hE
  exact OMA.X258A.solves A hE
