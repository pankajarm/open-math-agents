import OMAStatements.S_arxiv_2312_15656_c2
import Mathlib

open Matrix OMA.S_arxiv_2312_15656_c2

namespace CHEI

variable {ι : Type} [Fintype ι]

lemma eig (A : Matrix ι ι ℝ) (hA : A.PosSemidef) : ∃ (e : ι → ι → ℝ) (l : ι → ℝ),
    (∀ k, 0 ≤ l k) ∧ (∀ k, A *ᵥ e k = l k • e k) ∧
    (∀ x y : ι → ℝ, x ⬝ᵥ y = ∑ k, (e k ⬝ᵥ x) * (e k ⬝ᵥ y)) ∧
    (∀ x : ι → ℝ, (∀ k, e k ⬝ᵥ x = 0) → x = 0) ∧
    (∀ (c : ι → ℝ) k, e k ⬝ᵥ (fun x => ∑ j, c j * e j x) = c k) := by
  classical
  let b := hA.1.eigenvectorBasis
  have par : ∀ x y : ι → ℝ, x ⬝ᵥ y = ∑ k, ((b k).ofLp ⬝ᵥ x) * ((b k).ofLp ⬝ᵥ y) := by
    intro x y
    have h := b.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simp only [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [star_trivial] at h
    rw [dotProduct_comm x y, ← h]
    exact Finset.sum_congr rfl fun k _ => by rw [dotProduct_comm y]
  refine ⟨fun k => (b k).ofLp, hA.1.eigenvalues, hA.eigenvalues_nonneg, fun k => ?_, par, ?_, ?_⟩
  · simpa using hA.1.mulVec_eigenvectorBasis k
  · intro x hx
    have := par x x
    simp only [hx, mul_zero, Finset.sum_const_zero] at this
    exact dotProduct_self_eq_zero.1 this
  · intro c k
    have o : ∀ j, (b k).ofLp ⬝ᵥ (b j).ofLp = if k = j then 1 else 0 := by
      intro j
      have := orthonormal_iff_ite.1 b.orthonormal j k
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
      rw [this]; simp [eq_comm]
    have : (fun x => ∑ j, c j * (b j).ofLp x) = ∑ j, c j • (b j).ofLp := by
      ext x; simp
    rw [this, dotProduct_sum]
    simp [o]

lemma phi_facts (ε τ l : ℝ) (hε : 0 < ε) (hτ : 0 < τ) (hl : 0 ≤ l) :
    0 ≤ τ * phi1 (τ * ε ^ 2 * l ^ 2) * l ∧
    (τ * phi1 (τ * ε ^ 2 * l ^ 2) * l = 0 → l = 0) ∧
    τ * phi1 (τ * ε ^ 2 * l ^ 2) * l * (ε ^ 2 * l) = 1 - Real.exp (-(τ * ε ^ 2 * l ^ 2)) := by
  rcases hl.eq_or_lt with h | h
  · subst h; simp
  · have hx : 0 < τ * ε ^ 2 * l ^ 2 := by positivity
    have h1 : 0 < 1 - Real.exp (-(τ * ε ^ 2 * l ^ 2)) := by
      have := Real.exp_lt_exp.2 (neg_lt_zero.2 hx); rw [Real.exp_zero] at this; linarith
    have hp : 0 < phi1 (τ * ε ^ 2 * l ^ 2) := by
      rw [phi1, if_neg hx.ne']; positivity
    refine ⟨by positivity, fun h0 => absurd h0 (by positivity), ?_⟩
    rw [phi1, if_neg hx.ne']; field_simp

/-- existence of a solution of the implicit equation -/
lemma exists_sol (e : ι → ι → ℝ) (c : ι → ℝ) (hc : ∀ k, 0 ≤ c k) (g u : ι → ℝ)
    (ho : ∀ (c : ι → ℝ) k, e k ⬝ᵥ (fun x => ∑ j, c j * e j x) = c k) :
    ∃ w : ι → ℝ, ∀ k, e k ⬝ᵥ (w - u) = - c k * (e k ⬝ᵥ fun x => g x + w x ^ 3) := by
  classical
  let W : EuclideanSpace ℝ ι → ι → ℝ := fun s x => u x + ∑ j, (√(c j) * s j) * e j x
  let F : EuclideanSpace ℝ ι → ℝ := fun s => (∑ k, s k ^ 2) / 2 + ∑ x, (g x * W s x + W s x ^ 4 / 4)
  have hcont : Continuous F := by fun_prop
  have hlow : ∀ s, ‖s‖ ^ 2 / 2 + ∑ x, (-1 - g x ^ 2 / 4) ≤ F s := by
    intro s
    rw [EuclideanSpace.real_norm_sq_eq]
    refine add_le_add le_rfl (Finset.sum_le_sum fun x _ => ?_)
    nlinarith [sq_nonneg (W s x ^ 2 - 2), sq_nonneg (W s x + g x / 2)]
  have ht : Filter.Tendsto F (Filter.cocompact _) Filter.atTop := by
    refine Filter.tendsto_atTop_mono hlow ?_
    refine Filter.tendsto_atTop_add_const_right _ _ ?_
    refine Filter.Tendsto.atTop_div_const (by norm_num) ?_
    exact (Filter.tendsto_pow_atTop (by norm_num)).comp (tendsto_norm_cocompact_atTop)
  obtain ⟨s, hs⟩ := hcont.exists_forall_le ht
  refine ⟨W s, fun k => ?_⟩
  have h1 : e k ⬝ᵥ (W s - u) = √(c k) * s k := by
    rw [← ho (fun j => √(c j) * s j) k]; congr 1; ext x; simp [W]
  -- stationarity
  let G : ℝ → ℝ := fun t => (∑ j, (s j + t * (if j = k then 1 else 0)) ^ 2) / 2 +
    ∑ x, (g x * (W s x + t * (√(c k) * e k x)) + (W s x + t * (√(c k) * e k x)) ^ 4 / 4)
  have hG : ∀ t, G t = F (s + t • EuclideanSpace.single k 1) := by
    intro t
    have : ∀ x, W (s + t • EuclideanSpace.single k 1) x = W s x + t * (√(c k) * e k x) := by
      intro x
      simp only [W, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, add_mul, Finset.sum_add_distrib]
      simp [PiLp.single_apply]; ring
    simp only [F, G, this]
    simp [PiLp.single_apply]
  have hmin : IsLocalMin G 0 := Filter.Eventually.of_forall fun t => by
    rw [hG, hG]; simpa using hs _
  have hd : HasDerivAt G ((∑ j, (2 * (s j + 0 * (if j = k then 1 else 0)) * (if j = k then 1 else 0))) / 2 +
      ∑ x, (g x * (√(c k) * e k x) + 4 * (W s x + 0 * (√(c k) * e k x)) ^ 3 * (√(c k) * e k x) / 4)) 0 := by
    have l1 : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => a + t * b) b 0 := fun a b => by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const b).const_add a
    refine ((HasDerivAt.fun_sum fun j _ => ?_).div_const 2).add (HasDerivAt.fun_sum fun x _ => ?_)
    · convert! (l1 (s j) (if j = k then 1 else 0)).pow 2 using 1; norm_num
    · refine ((l1 _ _).const_mul _).add (HasDerivAt.div_const ?_ 4)
      convert! (l1 (W s x) (√(c k) * e k x)).pow 4 using 1
  have h0 := hmin.hasDerivAt_eq_zero hd
  have h2 : s k + √(c k) * (e k ⬝ᵥ fun x => g x + W s x ^ 3) = 0 := by
    rw [← h0, dotProduct, Finset.mul_sum]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  have h3 := Real.mul_self_sqrt (hc k)
  linear_combination √(c k) * h2 - (e k ⬝ᵥ fun x => g x + W s x ^ 3) * h3

end CHEI

open CHEI

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15656_c2.main := by
  intro ι _ A ε τ hA hε hτ u
  obtain ⟨e, l, hl, he, par, hz, ho⟩ := eig A hA
  have hsymm : ∀ x y : ι → ℝ, x ⬝ᵥ A *ᵥ y = (A *ᵥ x) ⬝ᵥ y := by
    intro x y
    have hT : Aᵀ = A := by have := hA.1; rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    rw [dotProduct_mulVec, ← mulVec_transpose, hT]
  have hAe : ∀ k (x : ι → ℝ), e k ⬝ᵥ A *ᵥ x = l k * (e k ⬝ᵥ x) := by
    intro k x; rw [hsymm, he, smul_dotProduct, smul_eq_mul]
  let c : ι → ℝ := fun k => τ * phi1 (τ * ε ^ 2 * l k ^ 2) * l k
  have hc0 : ∀ k, 0 ≤ c k := fun k => (phi_facts ε τ (l k) hε hτ (hl k)).1
  have hc1 : ∀ k, c k = 0 → l k = 0 := fun k => (phi_facts ε τ (l k) hε hτ (hl k)).2.1
  have hc2 : ∀ k, c k * (ε ^ 2 * l k) = 1 - Real.exp (-(τ * ε ^ 2 * l k ^ 2)) :=
    fun k => (phi_facts ε τ (l k) hε hτ (hl k)).2.2
  let m : (ι → ℝ) → ι → ℝ := fun w => ε ^ 2 • A *ᵥ u + fun x => w x ^ 3 - u x
  have hm : ∀ w k, e k ⬝ᵥ m w = ε ^ 2 * l k * (e k ⬝ᵥ u) + e k ⬝ᵥ (fun x => w x ^ 3 - u x) := by
    intro w k; simp only [m, dotProduct_add, dotProduct_smul, hAe, smul_eq_mul]; ring
  have key : ∀ w, IsStep A ε τ u w ↔ ∀ k, e k ⬝ᵥ (w - u) = - c k * (e k ⬝ᵥ m w) := by
    intro w
    constructor
    · intro h k
      have := h (e k) (l k) (he k)
      rw [dotProduct_sub, this, hm]
      have h2 := hc2 k
      simp only [c] at h2 ⊢
      linear_combination (e k ⬝ᵥ u) * h2
    · intro h v r hv
      have hk : ∀ k, e k ⬝ᵥ v = 0 ∨ l k = r := by
        intro k
        have := hAe k v
        rw [hv, dotProduct_smul, smul_eq_mul] at this
        by_cases h0 : e k ⬝ᵥ v = 0
        · exact Or.inl h0
        · exact Or.inr (mul_right_cancel₀ h0 this).symm
      rw [par v w, par v u, par v (fun x => w x ^ 3 - u x), Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases hk k with h0 | h0
      · simp [h0]
      · subst h0
        have := h k
        rw [dotProduct_sub, hm] at this
        have h2 := hc2 k
        simp only [c] at this h2
        linear_combination (e k ⬝ᵥ v) * this - (e k ⬝ᵥ v) * (e k ⬝ᵥ u) * h2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := exists_sol e c hc0 (ε ^ 2 • A *ᵥ u - u) u ho
    have hw' : IsStep A ε τ u w := by
      rw [key]; intro k; rw [hw k]; congr 2; ext x; simp [m]; ring
    refine ⟨w, hw', fun z hz' => ?_⟩
    have a := (key w).1 hw'
    have b := (key z).1 hz'
    have hd : ∀ k, e k ⬝ᵥ (z - w) = - c k * (e k ⬝ᵥ fun x => z x ^ 3 - w x ^ 3) := by
      intro k
      have e1 : z - w = (z - u) - (w - u) := by abel
      have e2 : (fun x => z x ^ 3 - w x ^ 3) = m z - m w := by ext x; simp [m]
      rw [e1, e2, dotProduct_sub _ (z - u), a, b, dotProduct_sub]; ring
    have hs : (z - w) ⬝ᵥ (fun x => z x ^ 3 - w x ^ 3) ≤ 0 := by
      rw [par]
      refine Finset.sum_nonpos fun k _ => ?_
      rw [hd]
      nlinarith [mul_nonneg (hc0 k) (sq_nonneg (e k ⬝ᵥ fun x => z x ^ 3 - w x ^ 3))]
    have hp : ∀ x, 0 ≤ (z x - w x) * (z x ^ 3 - w x ^ 3) := by
      intro x
      have : (z x - w x) * (z x ^ 3 - w x ^ 3) =
        (z x - w x) ^ 2 * ((z x + w x / 2) ^ 2 + 3 / 4 * w x ^ 2) := by ring
      rw [this]; positivity
    have h0 : ∑ x, (z x - w x) * (z x ^ 3 - w x ^ 3) = 0 :=
      le_antisymm hs (Finset.sum_nonneg fun x _ => hp x)
    ext x
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hp x).1 h0 x (Finset.mem_univ _)
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exact (Odd.strictMono_pow (by decide : Odd 3)).injective (sub_eq_zero.1 h)
  · intro w hw
    constructor
    · intro h1
      have := hw (fun _ => 1) 0 (by rw [h1]; simp)
      simpa [dotProduct] using this
    · have hk := (key w).1 hw
      have h1 : m w ⬝ᵥ (w - u) + ε ^ 2 * ((w - u) ⬝ᵥ A *ᵥ (w - u)) ≤ 0 := by
        rw [par (m w), par (w - u) (A *ᵥ (w - u)), Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_nonpos fun k _ => ?_
        rw [hAe, hk k]
        have h2 : c k * (ε ^ 2 * l k) ≤ 1 := by
          rw [hc2]; linarith [Real.exp_pos (-(τ * ε ^ 2 * l k ^ 2))]
        have h3 := mul_nonneg (mul_nonneg (hc0 k) (sq_nonneg (e k ⬝ᵥ m w))) (sub_nonneg.2 h2)
        nlinarith [h3]
      have h2 : m w ⬝ᵥ (w - u) = ε ^ 2 * (u ⬝ᵥ A *ᵥ (w - u)) + ∑ x, (w x ^ 3 - u x) * (w x - u x) := by
        simp only [m, add_dotProduct, smul_dotProduct, smul_eq_mul, hsymm]; rfl
      have h3 : w ⬝ᵥ A *ᵥ w = u ⬝ᵥ A *ᵥ u + 2 * (u ⬝ᵥ A *ᵥ (w - u)) + (w - u) ⬝ᵥ A *ᵥ (w - u) := by
        have : w ⬝ᵥ A *ᵥ u = u ⬝ᵥ A *ᵥ w := by rw [hsymm, dotProduct_comm]
        simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, this]; ring
      have h4 : ∑ x, (w x ^ 2 - 1) ^ 2 / 4 + (∑ x, (w x - u x) ^ 2) / 2 ≤
          ∑ x, (u x ^ 2 - 1) ^ 2 / 4 + ∑ x, (w x ^ 3 - u x) * (w x - u x) := by
        rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        have : 0 ≤ (w x - u x) ^ 2 * ((u x + w x) ^ 2 + 2 * w x ^ 2) := by positivity
        nlinarith [this]
      simp only [energy]
      rw [h3]
      nlinarith [h1, h2, h4]
  · rw [key]
    have : (∀ k, e k ⬝ᵥ (u - u) = - c k * (e k ⬝ᵥ m u)) ↔ ∀ k, e k ⬝ᵥ (A *ᵥ m u) = 0 := by
      refine forall_congr' fun k => ?_
      rw [hAe, sub_self, dotProduct_zero, eq_comm, mul_eq_zero, mul_eq_zero, neg_eq_zero]
      refine or_congr_left ⟨hc1 k, fun h => by simp [c, h]⟩
    rw [this]
    exact ⟨hz _, fun h k => by rw [show A *ᵥ m u = 0 from h]; simp⟩
