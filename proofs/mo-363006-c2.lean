import OMAStatements.S_mo_363006_c2
import Mathlib

namespace OMA.P_mo_363006_c2
open OMA.S_mo_363006_c2
open scoped ContDiff Matrix.Norms.Elementwise Topology

/-- The group of diagonal sign matrices, as sign vectors. -/
abbrev G (n : ℕ) := Fin n → ℤˣ

/-- The diagonal matrix of a sign vector. -/
def mat {n : ℕ} (d : G n) : Mat n := Matrix.diagonal fun i => (((d i : ℤˣ) : ℤ) : ℝ)

/-- The sign vector with `-1` at `a`. -/
def g {n : ℕ} (a : Fin n) : G n := Pi.mulSingle a (-1)

/-- Its diagonal. -/
def sg {n : ℕ} (a i : Fin n) : ℝ := if i = a then -1 else 1

lemma mat_one {n : ℕ} : mat (1 : G n) = 1 := by
  simp [mat]

lemma mat_mul {n : ℕ} (d e : G n) : mat (d * e) = mat d * mat e := by
  simp [mat, Matrix.diagonal_mul_diagonal]

lemma G_sq {n : ℕ} (d : G n) : d * d = 1 := by
  funext i
  simp [Int.units_mul_self]

lemma mat_orth {n : ℕ} (d : G n) : mat d ∈ orth n := by
  have h : mat d * mat d = 1 := by rw [← mat_mul, G_sq, mat_one]
  have ht : (mat d).transpose = mat d := by simp [mat, Matrix.diagonal_transpose]
  exact ⟨by rw [ht, h], by rw [ht, h]⟩

lemma mat_g {n : ℕ} (a : Fin n) : mat (g a) = Matrix.diagonal (sg a) := by
  unfold mat g sg
  congr 1
  funext i
  by_cases h : i = a
  · subst h; simp
  · simp [h]

lemma conj_entry {n : ℕ} (a : Fin n) (M : Mat n) (i j : Fin n) :
    (mat (g a) * M * (mat (g a)).transpose) i j = sg a i * M i j * sg a j := by
  rw [mat_g, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma omega_add_left {n : ℕ} (a b c : V n) : omega (a + b) c = omega a c + omega b c := by
  simp [omega, add_mul, Finset.sum_add_distrib]

lemma omega_add_right {n : ℕ} (a b c : V n) : omega a (b + c) = omega a b + omega a c := by
  simp [omega, mul_add, Finset.sum_add_distrib]

lemma omega_smul_left {n : ℕ} (r : ℝ) (a c : V n) : omega (r • a) c = r * omega a c := by
  simp [omega, Finset.mul_sum, mul_assoc]

lemma omega_smul_right {n : ℕ} (r : ℝ) (a c : V n) : omega a (r • c) = r * omega a c := by
  simp only [omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : star (a i) * (r • c) i = (r : ℂ) * (star (a i) * c i) := by
    simp only [Pi.smul_apply, Complex.real_smul]; ring
  rw [this, Complex.im_ofReal_mul]

lemma omega_self {n : ℕ} (a : V n) : omega a a = 0 := by
  unfold omega
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [mul_comm]

lemma omega_sub_left {n : ℕ} (a b c : V n) : omega (a - b) c = omega a c - omega b c := by
  have h := omega_add_left (a - b) b c
  rw [sub_add_cancel] at h
  linarith

lemma omega_sub_right {n : ℕ} (a b c : V n) : omega a (b - c) = omega a b - omega a c := by
  have h := omega_add_right a (b - c) c
  rw [sub_add_cancel] at h
  linarith

theorem nogo (n : ℕ) (hn : 0 < n) (H : Hamiltonian n) (hz : ∀ z, H.mu z = 0 ↔ z = 0) : False := by
  -- the origin is fixed
  have fix : ∀ q ∈ orth n, H.act q 0 = 0 := by
    intro q hq
    rw [← hz, H.equivariant q hq, (hz 0).2 rfl]
    simp
  have sm : ∀ q ∈ orth n, ContDiff ℝ ∞ (H.act q) := by
    intro q hq
    have h1 : H.act q = Function.uncurry H.act ∘ (fun z => (q, z)) := rfl
    rw [h1, ← contDiffOn_univ]
    exact H.smooth_act.comp (contDiff_prodMk_right q).contDiffOn (fun z _ => ⟨hq, Set.mem_univ _⟩)
  have hsk : ∀ z i j, H.mu z j i = - H.mu z i j := by
    intro z i j
    have := congrFun (congrFun (H.skew z) i) j
    simpa using this
  have hdiag : ∀ z i, H.mu z i i = 0 := by
    intro z i
    have := hsk z i i
    linarith
  -- the linearized action of the sign matrices
  let L : G n → (V n →L[ℝ] V n) := fun d => fderiv ℝ (H.act (mat d)) 0
  have hL : ∀ d, HasStrictFDerivAt (H.act (mat d)) (L d) 0 := fun d =>
    (sm _ (mat_orth d)).contDiffAt.hasStrictFDerivAt (by simp)
  have L_one : L 1 = ContinuousLinearMap.id ℝ (V n) := by
    have : H.act (mat (1 : G n)) = id := by
      funext z; rw [mat_one, H.identity_act]; rfl
    show fderiv ℝ (H.act (mat (1 : G n))) 0 = _
    rw [this]; exact fderiv_id
  have L_mul : ∀ d e, L (d * e) = (L d).comp (L e) := by
    intro d e
    have h1 : H.act (mat (d * e)) = H.act (mat d) ∘ H.act (mat e) := by
      funext z; rw [mat_mul, H.mul_act _ (mat_orth d) _ (mat_orth e)]; rfl
    have h2 : HasFDerivAt (H.act (mat d)) (L d) (H.act (mat e) 0) := by
      rw [fix _ (mat_orth e)]; exact (hL d).hasFDerivAt
    have h3 := h2.comp 0 (hL e).hasFDerivAt
    show fderiv ℝ (H.act (mat (d * e))) 0 = _
    rw [h1]; exact h3.fderiv
  have L_ap : ∀ d e x, L (d * e) x = L d (L e x) := by
    intro d e x; rw [L_mul]; rfl
  have L_sq : ∀ d x, L d (L d x) = x := by
    intro d x; rw [← L_ap, G_sq, L_one]; rfl
  have L_comm : ∀ d e x, L d (L e x) = L e (L d x) := by
    intro d e x; rw [← L_ap, ← L_ap, mul_comm]
  have symp : ∀ d a b, omega (L d a) (L d b) = omega a b := fun d a b =>
    H.symplectic _ (mat_orth d) 0 a b
  -- the averaged chart
  let c : ℝ := (Fintype.card (G n) : ℝ)⁻¹
  let φ : V n → V n := fun z => c • ∑ d : G n, L d (H.act (mat d) z)
  have hφ0 : φ 0 = 0 := by
    show c • ∑ d : G n, L d (H.act (mat d) 0) = 0
    simp [fix _ (mat_orth _)]
  have hcard : (Fintype.card (G n) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hφd : HasStrictFDerivAt φ
      ((ContinuousLinearEquiv.refl ℝ (V n) : V n ≃L[ℝ] V n) : V n →L[ℝ] V n) 0 := by
    have h1 : ∀ d ∈ (Finset.univ : Finset (G n)),
        HasStrictFDerivAt (fun z => L d (H.act (mat d) z)) (ContinuousLinearMap.id ℝ (V n)) 0 := by
      intro d _
      have h := (L d).hasStrictFDerivAt.comp (0 : V n) (hL d)
      have e1 : (L d).comp (L d) = ContinuousLinearMap.id ℝ (V n) := by
        rw [← L_mul, G_sq, L_one]
      rw [e1] at h
      exact h
    have h2 := (HasStrictFDerivAt.fun_sum h1).const_smul c
    have e2 : c • ∑ d ∈ (Finset.univ : Finset (G n)), ContinuousLinearMap.id ℝ (V n)
        = ((ContinuousLinearEquiv.refl ℝ (V n) : V n ≃L[ℝ] V n) : V n →L[ℝ] V n) := by
      refine ContinuousLinearMap.ext fun y => ?_
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      show ((Fintype.card (G n) : ℝ)⁻¹ * (Fintype.card (G n) : ℝ)) • y = y
      rw [inv_mul_cancel₀ hcard, one_smul]
    rw [e2] at h2
    exact h2
  have hφeq : ∀ h z, φ (H.act (mat h) z) = L h (φ z) := by
    intro h z
    show c • ∑ d : G n, L d (H.act (mat d) (H.act (mat h) z))
      = L h (c • ∑ d : G n, L d (H.act (mat d) z))
    rw [map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulRight h) (fun d => L h (L d (H.act (mat d) z)))]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Equiv.coe_mulRight]
    rw [← H.mul_act _ (mat_orth d) _ (mat_orth h), ← mat_mul, ← L_ap]
    have : h * (d * h) = d := by
      rw [mul_comm d h, ← mul_assoc, G_sq, one_mul]
    rw [this]
  let e := hφd.toOpenPartialHomeomorph φ
  have ecoe : ∀ z, e z = φ z := fun z => rfl
  have h0s : (0 : V n) ∈ e.source := hφd.mem_toOpenPartialHomeomorph_source
  have h0t : (0 : V n) ∈ e.target := by
    have := e.map_source h0s
    rwa [ecoe, hφ0] at this
  have hψ0 : e.symm 0 = 0 := by
    have := e.left_inv h0s
    rwa [ecoe, hφ0] at this
  -- a neighbourhood on which the chart inverse is equivariant
  have ev : ∀ᶠ x in 𝓝 (0 : V n), x ∈ e.target ∧ ∀ i, H.act (mat (g i)) (e.symm x) ∈ e.source := by
    have ev1 : ∀ᶠ x in 𝓝 (0 : V n), x ∈ e.target := e.open_target.mem_nhds h0t
    refine ev1.and ?_
    rw [Filter.eventually_all]
    intro i
    have hc : ContinuousAt (fun x => H.act (mat (g i)) (e.symm x)) 0 := by
      refine ContinuousAt.comp ?_ (e.continuousAt_symm h0t)
      exact (sm _ (mat_orth _)).continuous.continuousAt
    refine hc.preimage_mem_nhds ?_
    show e.source ∈ 𝓝 (H.act (mat (g i)) (e.symm 0))
    rw [hψ0, fix _ (mat_orth _)]
    exact e.open_source.mem_nhds h0s
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 ev
  have ht : ∀ x : V n, ‖x‖ < ρ → x ∈ e.target := fun x hx =>
    (hball (by rwa [dist_zero_right])).1
  have hs : ∀ x : V n, ‖x‖ < ρ → ∀ i, H.act (mat (g i)) (e.symm x) ∈ e.source := fun x hx =>
    (hball (by rwa [dist_zero_right])).2
  have equi : ∀ x : V n, ‖x‖ < ρ → ∀ i, ∀ s : ℝ, (s = 1 ∨ s = -1) → L (g i) x = s • x →
      H.act (mat (g i)) (e.symm x) = e.symm (s • x) := by
    intro x hx i s hs1 hLx
    have hsx : ‖s • x‖ < ρ := by
      rw [norm_smul]
      rcases hs1 with rfl | rfl <;> simpa using hx
    refine e.injOn (hs x hx i) (e.map_target (ht _ hsx)) ?_
    rw [e.right_inv (ht _ hsx), ecoe, hφeq, ← ecoe, e.right_inv (ht x hx), hLx]
  have ψne : ∀ x : V n, ‖x‖ < ρ → x ≠ 0 → e.symm x ≠ 0 := by
    intro x hx hx0 h
    have := e.right_inv (ht x hx)
    rw [h, ecoe, hφ0] at this
    exact hx0 this.symm
  -- a common eigenplane on which the symplectic form does not vanish
  have key : ∀ I : Finset (Fin n), ∃ v u : V n, omega v u ≠ 0 ∧
      ∀ i ∈ I, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ L (g i) v = s • v ∧ L (g i) u = s • u := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      refine ⟨Pi.single ⟨0, hn⟩ 1, Pi.single ⟨0, hn⟩ Complex.I, ?_, by simp⟩
      unfold omega
      rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    | insert a I ha ih =>
      obtain ⟨v, u, hvu, hI⟩ := ih
      have hsum : omega (v + L (g a) v) (u + L (g a) u) + omega (v - L (g a) v) (u - L (g a) u)
          = 4 * omega v u := by
        simp only [omega_add_left, omega_add_right, omega_sub_left, omega_sub_right, symp]
        ring
      by_cases hp : omega (v + L (g a) v) (u + L (g a) u) = 0
      · have hm : omega (v - L (g a) v) (u - L (g a) u) ≠ 0 := by
          intro h0
          rw [hp, h0] at hsum
          apply hvu; linarith
        refine ⟨_, _, hm, ?_⟩
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
          · rw [map_sub, L_sq]; simp
          · rw [map_sub, L_sq]; simp
        · obtain ⟨s, hs1, h1, h2⟩ := hI i hi
          refine ⟨s, hs1, ?_, ?_⟩
          · rw [map_sub, L_comm, h1, map_smul, smul_sub]
          · rw [map_sub, L_comm, h2, map_smul, smul_sub]
      · refine ⟨_, _, hp, ?_⟩
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · refine ⟨1, Or.inl rfl, ?_, ?_⟩
          · rw [map_add, L_sq, one_smul, add_comm]
          · rw [map_add, L_sq, one_smul, add_comm]
        · obtain ⟨s, hs1, h1, h2⟩ := hI i hi
          refine ⟨s, hs1, ?_, ?_⟩
          · rw [map_add, L_comm, h1, map_smul, smul_add]
          · rw [map_add, L_comm, h2, map_smul, smul_add]
  obtain ⟨v0, u0, hvu0, hI0⟩ := key Finset.univ
  choose σ hσ1 hσv0 hσu0 using fun i => hI0 i (Finset.mem_univ i)
  -- rescale into the small ball
  obtain ⟨r, hr, hrρ⟩ : ∃ r : ℝ, 0 < r ∧ r * (‖v0‖ + ‖u0‖) < ρ := by
    refine ⟨ρ / (2 * (‖v0‖ + ‖u0‖ + 1)), by positivity, ?_⟩
    have hpos : 0 < 2 * (‖v0‖ + ‖u0‖ + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith [norm_nonneg v0, norm_nonneg u0]
  let v : V n := r • v0
  let u : V n := r • u0
  have hvu : omega v u ≠ 0 := by
    show omega (r • v0) (r • u0) ≠ 0
    rw [omega_smul_left, omega_smul_right]
    positivity
  have hσv : ∀ i, L (g i) v = σ i • v := by
    intro i
    show L (g i) (r • v0) = σ i • r • v0
    rw [map_smul, hσv0, smul_comm]
  have hσu : ∀ i, L (g i) u = σ i • u := by
    intro i
    show L (g i) (r • u0) = σ i • r • u0
    rw [map_smul, hσu0, smul_comm]
  have hnorm : ‖v‖ + ‖u‖ < ρ := by
    show ‖r • v0‖ + ‖r • u0‖ < ρ
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.le]
    linarith
  let x : ℝ → V n := fun θ => Real.cos θ • v + Real.sin θ • u
  have hxn : ∀ θ, ‖x θ‖ < ρ := by
    intro θ
    have h1 : ‖x θ‖ ≤ ‖Real.cos θ • v‖ + ‖Real.sin θ • u‖ := norm_add_le _ _
    rw [norm_smul (Real.cos θ) v, norm_smul (Real.sin θ) u, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 := Real.abs_cos_le_one θ
    have h3 := Real.abs_sin_le_one θ
    nlinarith [norm_nonneg v, norm_nonneg u]
  have hxe : ∀ θ i, L (g i) (x θ) = σ i • x θ := by
    intro θ i
    show L (g i) (Real.cos θ • v + Real.sin θ • u) = σ i • (Real.cos θ • v + Real.sin θ • u)
    rw [map_add, (L (g i)).map_smul (Real.cos θ) v, (L (g i)).map_smul (Real.sin θ) u, hσv, hσu,
      smul_add, smul_comm (σ i) (Real.cos θ) v, smul_comm (σ i) (Real.sin θ) u]
  have hx0 : ∀ θ, x θ ≠ 0 := by
    intro θ h
    have h1 : omega (x θ) u = Real.cos θ * omega v u := by
      show omega (Real.cos θ • v + Real.sin θ • u) u = _
      rw [omega_add_left, omega_smul_left (Real.cos θ) v u, omega_smul_left (Real.sin θ) u u,
        omega_self u]; ring
    have h2 : omega v (x θ) = Real.sin θ * omega v u := by
      show omega v (Real.cos θ • v + Real.sin θ • u) = _
      rw [omega_add_right, omega_smul_right (Real.cos θ) v v, omega_smul_right (Real.sin θ) v u,
        omega_self v]; ring
    have z1 : omega (0 : V n) u = 0 := by simp [omega]
    have z2 : omega v (0 : V n) = 0 := by simp [omega]
    rw [h, z1] at h1
    rw [h, z2] at h2
    have c0 : Real.cos θ = 0 := by
      rcases mul_eq_zero.1 h1.symm with h' | h'
      · exact h'
      · exact absurd h' hvu
    have s0 : Real.sin θ = 0 := by
      rcases mul_eq_zero.1 h2.symm with h' | h'
      · exact h'
      · exact absurd h' hvu
    have := Real.sin_sq_add_cos_sq θ
    rw [c0, s0] at this
    norm_num at this
  have hneg : ∀ y : V n, ‖y‖ < ρ → ‖-y‖ < ρ := fun y hy => by rwa [norm_neg]
  -- entries of the moment map killed by the stabilizer
  have A1 : ∀ y : V n, ‖y‖ < ρ → (∀ i, L (g i) y = σ i • y) → ∀ i j, σ i = 1 → j ≠ i →
      H.mu (e.symm y) i j = 0 := by
    intro y hy hye i j hσi hji
    have h1 := equi y hy i 1 (Or.inl rfl) (by rw [hye, hσi])
    rw [one_smul] at h1
    have h2 := H.equivariant _ (mat_orth (g i)) (e.symm y)
    rw [h1] at h2
    have h3 := congrFun (congrFun h2 i) j
    rw [conj_entry] at h3
    simp only [sg, if_true, if_neg hji] at h3
    linarith
  have A2 : ∀ y : V n, ‖y‖ < ρ → (∀ i, L (g i) y = σ i • y) → ∀ i, σ i = -1 →
      H.mu (e.symm (-y)) = mat (g i) * H.mu (e.symm y) * (mat (g i)).transpose := by
    intro y hy hye i hσi
    have h1 := equi y hy i (-1) (Or.inr rfl) (by rw [hye, hσi])
    rw [neg_one_smul] at h1
    rw [← h1]
    exact H.equivariant _ (mat_orth (g i)) (e.symm y)
  have A3 : ∀ y : V n, ‖y‖ < ρ → (∀ i, L (g i) y = σ i • y) → ∀ i j l, σ i = -1 → σ l = -1 →
      l ≠ i → j ≠ i → j ≠ l → H.mu (e.symm y) i j = 0 := by
    intro y hy hye i j l hσi hσl hli hji hjl
    have hye' : ∀ k, L (g k) (-y) = σ k • -y := by
      intro k; rw [map_neg, hye, smul_neg]
    have h1 := A2 y hy hye l hσl
    have h2 := A2 (-y) (hneg y hy) hye' i hσi
    rw [neg_neg, h1] at h2
    have h3 := congrFun (congrFun h2 i) j
    rw [conj_entry, conj_entry] at h3
    simp only [sg, if_true, if_neg hji, if_neg hjl, if_neg (Ne.symm hli)] at h3
    linarith
  -- the entry that can survive
  have hM0 : H.mu (e.symm (x 0)) ≠ 0 := fun h =>
    ψne _ (hxn 0) (hx0 0) ((hz _).1 h)
  obtain ⟨a, b, hab⟩ : ∃ a b, H.mu (e.symm (x 0)) a b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hM0
    ext i j
    exact hcon i j
  have hab' : a ≠ b := by
    rintro rfl
    exact hab (hdiag _ _)
  have hσa : σ a = -1 := by
    rcases hσ1 a with h | h
    · exact absurd (A1 _ (hxn 0) (hxe 0) a b h (Ne.symm hab')) hab
    · exact h
  have hσb : σ b = -1 := by
    rcases hσ1 b with h | h
    · have h1 := A1 _ (hxn 0) (hxe 0) b a h hab'
      have h2 := hsk (e.symm (x 0)) b a
      rw [h1, neg_zero] at h2
      exact absurd h2 hab
    · exact h
  have hσl : ∀ l, l ≠ a → l ≠ b → σ l = 1 := by
    intro l hla hlb
    rcases hσ1 l with h | h
    · exact h
    · exact absurd (A3 _ (hxn 0) (hxe 0) a b l hσa h hla (Ne.symm hab') (Ne.symm hlb)) hab
  -- the sign flip and the intermediate value theorem
  have hxπ : x Real.pi = - x 0 := by
    show Real.cos Real.pi • v + Real.sin Real.pi • u = -(Real.cos 0 • v + Real.sin 0 • u)
    simp
  let f : ℝ → ℝ := fun θ => H.mu (e.symm (x θ)) a b
  have hfπ : f Real.pi = - f 0 := by
    show H.mu (e.symm (x Real.pi)) a b = - H.mu (e.symm (x 0)) a b
    rw [hxπ, A2 _ (hxn 0) (hxe 0) a hσa, conj_entry]
    simp only [sg, if_true, if_neg (Ne.symm hab')]
    ring
  have hxc : Continuous x := by
    show Continuous fun θ => Real.cos θ • v + Real.sin θ • u
    fun_prop
  have hfc : Continuous f := by
    have h1 : Continuous fun θ => e.symm (x θ) := by
      rw [continuous_iff_continuousAt]
      intro θ
      exact ContinuousAt.comp (e.continuousAt_symm (ht _ (hxn θ))) hxc.continuousAt
    have h2 : Continuous fun θ => H.mu (e.symm (x θ)) := H.smooth_mu.continuous.comp h1
    exact (continuous_apply b).comp ((continuous_apply a).comp h2)
  obtain ⟨θ, -, hθ⟩ : (0 : ℝ) ∈ f '' Set.uIcc 0 Real.pi := by
    apply intermediate_value_uIcc hfc.continuousOn
    rw [hfπ, Set.mem_uIcc]
    rcases le_total (f 0) 0 with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have hθ' : H.mu (e.symm (x θ)) a b = 0 := hθ
  apply ψne _ (hxn θ) (hx0 θ)
  rw [← hz]
  ext i j
  show H.mu (e.symm (x θ)) i j = 0
  by_cases hij : i = j
  · rw [hij]; exact hdiag _ _
  rcases hσ1 i with hi | hi
  · exact A1 _ (hxn θ) (hxe θ) i j hi (Ne.symm hij)
  rcases hσ1 j with hj | hj
  · have h1 := A1 _ (hxn θ) (hxe θ) j i hj hij
    have h2 := hsk (e.symm (x θ)) j i
    rw [h1, neg_zero] at h2
    exact h2
  have hia : i = a ∨ i = b := by
    by_contra hcon
    push Not at hcon
    have := hσl i hcon.1 hcon.2
    rw [hi] at this; norm_num at this
  have hja : j = a ∨ j = b := by
    by_contra hcon
    push Not at hcon
    have := hσl j hcon.1 hcon.2
    rw [hj] at this; norm_num at this
  rcases hia with rfl | rfl <;> rcases hja with rfl | rfl
  · exact absurd rfl hij
  · exact hθ'
  · have h2 := hsk (e.symm (x θ)) j i
    rw [hθ', neg_zero] at h2
    exact h2
  · exact absurd rfl hij

end OMA.P_mo_363006_c2

open OMA.P_mo_363006_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_363006_c2.main := by
  rintro n hn ⟨H, hz⟩
  exact nogo n hn H hz
