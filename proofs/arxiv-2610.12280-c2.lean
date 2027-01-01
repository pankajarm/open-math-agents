import OMAStatements.S_arxiv_2610_12280_c2
import Mathlib

namespace P12280

open Polynomial OMA.S_arxiv_2610_12280_c2

section ring
variable {R : Type} [CommRing R] (δ : Derivation ℤ R R)

lemma act_add (M N : R[X]) (y : R) : act δ (M + N) y = act δ M y + act δ N y := by
  unfold act
  exact sum_add_index _ _ _ (by simp) (by intros; ring)

lemma act_zero (y : R) : act δ 0 y = 0 := by simp [act]

lemma act_monomial (i : ℕ) (a y : R) : act δ (monomial i a) y = a * (δ : R → R)^[i] y := by
  unfold act
  exact sum_monomial_index _ _ (by simp)

lemma iter_add (i : ℕ) (y z : R) : (δ : R → R)^[i] (y + z) = (δ : R → R)^[i] y + (δ : R → R)^[i] z := by
  induction i with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

lemma act_y_add (M : R[X]) (y z : R) : act δ M (y + z) = act δ M y + act δ M z := by
  induction M using Polynomial.induction_on' with
  | add p q hp hq => simp only [act_add, hp, hq]; ring
  | monomial n a => simp only [act_monomial, iter_add]; ring

lemma act_y_zero (M : R[X]) : act δ M 0 = 0 := by
  have := act_y_add δ M 0 0
  simpa using this

lemma act_y_sub (M : R[X]) (y z : R) : act δ M (y - z) = act δ M y - act δ M z := by
  have := act_y_add δ M (y - z) z
  rw [sub_add_cancel] at this
  rw [this]; ring

lemma act_C_mul (a : R) (M : R[X]) (y : R) : act δ (C a * M) y = a * act δ M y := by
  induction M using Polynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, act_add, hp, hq]
  | monomial n b => simp only [C_mul_monomial, act_monomial]; ring

/-- A ring map commuting with the derivations commutes with operators. -/
lemma act_map {S : Type} [CommRing S] (δS : Derivation ℤ S S) (f : R →+* S)
    (hf : ∀ a, δS (f a) = f (δ a)) (M : R[X]) (y : R) :
    act δS (M.map f) (f y) = f (act δ M y) := by
  induction M using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, act_add, hp, hq, map_add]
  | monomial n b =>
    have : (δS : S → S)^[n] (f y) = f ((δ : R → R)^[n] y) := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply', ih, hf]
    simp only [map_monomial, act_monomial, this, map_mul]

lemma log_mul (x y : Rˣ) : ell δ (x * y) = ell δ x + ell δ y := by
  unfold ell
  have hx := x.mul_inv
  have hy := y.mul_inv
  rw [mul_inv, Units.val_mul, Units.val_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination (δ (y : R) * ((y⁻¹ : Rˣ) : R)) * hx + (δ (x : R) * ((x⁻¹ : Rˣ) : R)) * hy

lemma log_map {S : Type} [CommRing S] (δS : Derivation ℤ S S) (f : R →+* S)
    (hf : ∀ a, δS (f a) = f (δ a)) (x : Rˣ) :
    ell δS (Units.map (f : R →* S) x) = f (ell δ x) := by
  unfold ell
  rw [← map_inv, Units.coe_map, Units.coe_map]
  simp [hf]

end ring

section field
variable {K : Type} [Field K] (σ : K ≃+* K) (δ : Derivation ℤ K K)

lemma inv_map {M : K[X]} (hM : M ∈ Inv σ) : M.map (σ : K →+* K) = M := by
  ext i; simpa using hM i

lemma act_sigma (h : ∀ a, δ (σ a) = σ (δ a)) {M : K[X]} (hM : M ∈ Inv σ) (y : K) :
    act δ M (σ y) = σ (act δ M y) := by
  have := act_map δ δ (σ : K →+* K) h M y
  rw [inv_map σ hM] at this
  exact this

lemma inv_add {M N : K[X]} (hM : M ∈ Inv σ) (hN : N ∈ Inv σ) : M + N ∈ Inv σ := by
  intro i; simp [hM i, hN i]

/-- The operator `δ ∘ M`. -/
lemma comp_delta (h : ∀ a, δ (σ a) = σ (δ a)) (M : K[X]) (hM : M ∈ Inv σ) :
    ∃ N ∈ Inv σ, ∀ y, act δ N y = δ (act δ M y) := by
  have key : ∃ D : K[X], (∀ i, D.coeff i = δ (M.coeff i)) ∧
      ∀ y, act δ (D + X * M) y = δ (act δ M y) := by
    clear hM
    induction M using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨D, h1, h2⟩ := hp
      obtain ⟨E, h3, h4⟩ := hq
      refine ⟨D + E, fun i => by simp [h1, h3], fun y => ?_⟩
      rw [show D + E + X * (p + q) = (D + X * p) + (E + X * q) by ring, act_add, h2, h4, act_add,
        map_add]
    | monomial n a =>
      refine ⟨monomial n (δ a), fun i => ?_, fun y => ?_⟩
      · simp only [coeff_monomial]; split_ifs <;> simp
      · rw [act_add, X_mul_monomial, act_monomial, act_monomial, act_monomial, Derivation.leibniz,
          Function.iterate_succ_apply', smul_eq_mul, smul_eq_mul]
        ring
  obtain ⟨D, h1, h2⟩ := key
  refine ⟨_, inv_add σ (M := D) (N := X * M) (fun i => ?_) (fun i => ?_), h2⟩
  · rw [h1, ← h, hM i]
  · cases i with
    | zero => simp
    | succ i => simpa [coeff_X_mul] using hM i

lemma comp_iter (h : ∀ a, δ (σ a) = σ (δ a)) (M : K[X]) (hM : M ∈ Inv σ) (i : ℕ) :
    ∃ N ∈ Inv σ, ∀ y, act δ N y = (δ : K → K)^[i] (act δ M y) := by
  induction i with
  | zero => exact ⟨M, hM, fun y => rfl⟩
  | succ n ih =>
    obtain ⟨N, h1, h2⟩ := ih
    obtain ⟨N', h3, h4⟩ := comp_delta σ δ h N h1
    exact ⟨N', h3, fun y => by rw [h4, h2, Function.iterate_succ_apply']⟩

lemma comp_all (h : ∀ a, δ (σ a) = σ (δ a)) (P M : K[X]) (hP : P ∈ Inv σ) (hM : M ∈ Inv σ) :
    ∃ N ∈ Inv σ, ∀ y, act δ N y = act δ P (act δ M y) := by
  choose Q h1 h2 using comp_iter σ δ h M hM
  refine ⟨∑ i ∈ P.support, C (P.coeff i) * Q i, fun j => ?_, fun y => ?_⟩
  · rw [finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_C_mul, map_mul, hP i, h1 i j]
  · have : ∀ s : Finset ℕ, act δ (∑ i ∈ s, C (P.coeff i) * Q i) y =
        ∑ i ∈ s, P.coeff i * (δ : K → K)^[i] (act δ M y) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [act_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, act_add, ih, act_C_mul, h2]
    rw [this]; rfl

end field

end P12280

open Polynomial OMA.S_arxiv_2610_12280_c2 P12280 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12280_c2.main := by
  intro K _ σ δ h α
  refine ⟨⟨⟨fun i => by simp, 0, by simp [act_zero]⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro M ⟨hM, g, hg⟩ N ⟨hN, g', hg'⟩
    exact ⟨inv_add σ hM hN, g + g', by rw [act_add, hg, hg', map_add]; ring⟩
  · rintro P hP M ⟨hM, g, hg⟩
    obtain ⟨N, h1, h2⟩ := comp_all σ δ h P M hP hM
    exact ⟨N, ⟨h1, act δ P g, by rw [h2, hg, act_y_sub, act_sigma σ δ h hP]⟩, h2⟩
  · intro c hc
    have : ell δ (c * α) = ell δ α := by
      rw [log_mul]; simp [ell, hc]
    unfold Ann; rw [this]
  · intro u
    have hu : ell δ (α * (Units.map (σ : K →* K) u / u)) =
        ell δ α + (σ (ell δ u) - ell δ u) := by
      have h1 := log_mul δ (Units.map (σ : K →* K) u / u) u
      rw [div_mul_cancel] at h1
      have h2 : ell δ (Units.map (σ : K →* K) u) = σ (ell δ u) :=
        log_map δ δ (σ : K →+* K) h u
      rw [log_mul, ← h2, h1]; ring
    ext M
    unfold Ann
    rw [hu]
    refine and_congr_right fun hM => ?_
    rw [act_y_add, act_y_sub, act_sigma σ δ h hM]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g - act δ M (ell δ u), by rw [map_sub]; linear_combination hg⟩
    · rintro ⟨g, hg⟩
      exact ⟨g + act δ M (ell δ u), by rw [map_add]; linear_combination hg⟩
  · intro L _ _ ι τ δL hτ hι hd x hx
    have hlog : τ (ell δL x) = ι (ell δ α) + ell δL x := by
      have h1 : Units.map (τ : L →* L) x = Units.map (ι : K →* L) α * x := by
        ext; simpa using hx
      have h2 : ell δL (Units.map (τ : L →* L) x) = τ (ell δL x) :=
        log_map δL δL (τ : L →+* L) hτ x
      rw [← h2, h1, log_mul]
      congr 1
      exact log_map δ δL ι hd α
    have hact : ∀ M ∈ Inv σ, τ (act δL (M.map ι) (ell δL x)) =
        ι (act δ M (ell δ α)) + act δL (M.map ι) (ell δL x) := by
      intro M hM
      have h1 := act_map δL δL (τ : L →+* L) hτ (M.map ι) (ell δL x)
      have h2 : (M.map ι).map (τ : L →+* L) = M.map ι := by
        ext i
        simp [hι, hM i]
      rw [h2] at h1
      have h3 : τ (act δL (M.map ι) (ell δL x)) = act δL (M.map ι) (τ (ell δL x)) := h1.symm
      rw [h3, hlog, act_y_add, act_map δ δL ι hd]
    have hiff : ∀ M ∈ Inv σ, ∀ g : K, act δ M (ell δ α) = σ g - g ↔
        τ (act δL (M.map ι) (ell δL x) - ι g) = act δL (M.map ι) (ell δL x) - ι g := by
      intro M hM g
      rw [map_sub, hact M hM, hι]
      constructor
      · intro hg
        rw [hg, map_sub]; ring
      · intro hg
        apply ι.injective
        rw [map_sub]; linear_combination hg
    refine ⟨hiff, ?_⟩
    intro hc φ hφ hφτ hφδ
    -- the multiplier `φ x / x`
    have hxi : (x : L) * ((x⁻¹ : Lˣ) : L) = 1 := x.mul_inv
    have hφi : φ (x : L) * φ ((x⁻¹ : Lˣ) : L) = 1 := by rw [← map_mul, hxi, map_one]
    have hτi : τ (x : L) * τ ((x⁻¹ : Lˣ) : L) = 1 := by rw [← map_mul, hxi, map_one]
    have hα : ι (α : K) * ι ((α⁻¹ : Kˣ) : K) = 1 := by rw [← map_mul, α.mul_inv, map_one]
    have hτx : τ ((x⁻¹ : Lˣ) : L) = ι ((α⁻¹ : Kˣ) : K) * ((x⁻¹ : Lˣ) : L) := by
      rw [hx] at hτi
      linear_combination (ι ((α⁻¹ : Kˣ) : K) * ((x⁻¹ : Lˣ) : L)) * hτi
        - τ ((x⁻¹ : Lˣ) : L) * (x : L) * ((x⁻¹ : Lˣ) : L) * hα - τ ((x⁻¹ : Lˣ) : L) * hxi
    obtain ⟨a, ha, hax⟩ := hc (φ (x : L) * ((x⁻¹ : Lˣ) : L)) (by
      rw [map_mul, ← hφτ, hx, map_mul, hφ, hτx]
      linear_combination (φ (x : L) * ((x⁻¹ : Lˣ) : L)) * hα)
    have hax' : φ (x : L) = ι a * x := by
      rw [hax]; linear_combination (-φ (x : L)) * hxi
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [hax', map_zero, zero_mul, zero_mul] at hφi
      exact zero_ne_one hφi
    refine ⟨Units.mk0 a ha0, ha, hax', ?_⟩
    rintro M ⟨hM, g, hg⟩
    obtain ⟨w, -, hw⟩ := hc _ ((hiff M hM g).1 hg)
    have h1 : φ (act δL (M.map ι) (ell δL x)) = act δL (M.map ι) (ell δL x) := by
      have h2 : act δL (M.map ι) (ell δL x) = ι (w + g) := by
        rw [map_add, hw]; ring
      rw [h2, hφ]
    have h3 : φ (ell δL x) = ι (ell δ (Units.mk0 a ha0)) + ell δL x := by
      have h4 : Units.map (φ : L →* L) x = Units.map (ι : K →* L) (Units.mk0 a ha0) * x := by
        ext; simpa using hax'
      have h5 : ell δL (Units.map (φ : L →* L) x) = φ (ell δL x) :=
        log_map δL δL (φ : L →+* L) (fun y => (hφδ y).symm) x
      rw [← h5, h4, log_mul]
      congr 1
      exact log_map δ δL ι hd _
    have h6 := act_map δL δL (φ : L →+* L) (fun y => (hφδ y).symm) (M.map ι) (ell δL x)
    have h7 : (M.map ι).map (φ : L →+* L) = M.map ι := by
      ext i
      simp [hφ]
    rw [h7] at h6
    have h8 : act δL (M.map ι) (φ (ell δL x)) = φ (act δL (M.map ι) (ell δL x)) := h6
    rw [h3, h1, act_y_add, act_map δ δL ι hd] at h8
    apply ι.injective
    rw [map_zero]; linear_combination h8
