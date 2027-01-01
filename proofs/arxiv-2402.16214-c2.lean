import OMAStatements.S_arxiv_2402_16214_c2
import Mathlib

namespace W240216214
open OMA.S_arxiv_2402_16214_c2 MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

private lemma comp_mul (d : ℕ) (W : Submodule K (MvPolynomial (Fin n) K)) (hW : W ≤ homogeneousSubmodule (Fin n) K d)
    (g : MvPolynomial (Fin n) K) (hg : g ∈ Ideal.span (W : Set (MvPolynomial (Fin n) K))) :
    ∀ p, homogeneousComponent d (p * g) = constantCoeff p • homogeneousComponent d g := by
  induction hg using Submodule.span_induction with
  | mem w hw =>
    intro p
    have hw' : w.IsHomogeneous d := hW hw
    conv_lhs => rw [← sum_homogeneousComponent p, Finset.sum_mul, map_sum]
    rw [Finset.sum_eq_single 0]
    · rw [homogeneousComponent_zero, homogeneousComponent_C_mul, smul_eq_C_mul, constantCoeff_eq]
    · intro i _ hi
      have h1 : homogeneousComponent i p * w ∈ homogeneousSubmodule (Fin n) K (i + d) :=
        (homogeneousComponent_isHomogeneous i p).mul hw'
      rw [homogeneousComponent_of_mem h1, if_neg (by omega)]
    · intro h; simp at h
  | zero => intro p; simp
  | add x y _ _ hx hy => intro p; rw [mul_add, map_add, hx, hy, map_add, smul_add]
  | smul a x _ hx =>
    intro p
    rw [smul_eq_mul, ← mul_assoc, hx, hx, map_mul, mul_smul]

private lemma obstruct (d : ℕ) (W : Submodule K (MvPolynomial (Fin n) K)) (hn : (n.factorial : K) ≠ 0)
    (hW : IsSymmetricSpace d W) (h : IsPSI (Ideal.span (W : Set (MvPolynomial (Fin n) K))))
    (χ : Equiv.Perm (Fin n) →* Kˣ) : OnOneLine W χ := by
  classical
  obtain ⟨f, hf⟩ := h
  set F := homogeneousComponent d f with hF
  let N : MvPolynomial (Fin n) K := ∑ τ : Equiv.Perm (Fin n), ((χ τ)⁻¹ : Kˣ).1 • rename τ F
  refine ⟨N, fun w hw hχ => ?_⟩
  have hwI : w ∈ Ideal.span (Set.range fun σ : Equiv.Perm (Fin n) => rename σ f) :=
    hf ▸ Ideal.subset_span hw
  obtain ⟨p, hp⟩ := Ideal.mem_span_range_iff_exists_fun.1 hwI
  have h1 : w = ∑ σ, constantCoeff (p σ) • rename σ F := by
    have h2 := congrArg (homogeneousComponent d) hp
    rw [homogeneousComponent_eq_self (hW.1 hw), map_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [comp_mul d W hW.1 _ (hf ▸ Ideal.subset_span ⟨σ, rfl⟩), hF, rename_homogeneousComponent]
  have hN : ∀ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), ((χ τ)⁻¹ : Kˣ).1 • rename τ (rename σ F) =
      (χ σ : K) • N := by
    intro σ
    rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulRight σ)
      (fun τ : Equiv.Perm (Fin n) => (χ σ : K) • ((χ τ)⁻¹ : Kˣ).1 • rename τ F)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [rename_rename, smul_smul]
    congr 1
    simp
  have h3 : ∑ τ : Equiv.Perm (Fin n), ((χ τ)⁻¹ : Kˣ).1 • rename τ w = (n.factorial : K) • w := by
    simp only [hχ, smul_smul]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Nat.cast_smul_eq_nsmul]
  have h4 : ∑ τ : Equiv.Perm (Fin n), ((χ τ)⁻¹ : Kˣ).1 • rename τ w = (∑ σ, constantCoeff (p σ) * (χ σ : K)) • N := by
    conv_lhs => rw [h1]
    simp only [map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm, Finset.sum_smul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_smul, ← hN, Finset.smul_sum]
    exact Finset.sum_congr rfl fun τ _ => smul_comm _ _ _
  refine ⟨(n.factorial : K)⁻¹ * ∑ σ, constantCoeff (p σ) * (χ σ : K), ?_⟩
  rw [mul_smul, ← h4, h3, smul_smul, inv_mul_cancel₀ hn, one_smul]

private lemma line_mem (W : Submodule K (MvPolynomial (Fin n) K)) (χ : Equiv.Perm (Fin n) →* Kˣ)
    (h : OnOneLine W χ) : ∃ p ∈ W, (∀ σ : Equiv.Perm (Fin n), rename σ p = (χ σ : K) • p) ∧
      ∀ w ∈ W, (∀ σ : Equiv.Perm (Fin n), rename σ w = (χ σ : K) • w) → ∃ c : K, w = c • p := by
  obtain ⟨p, hp⟩ := h
  by_cases h0 : ∃ w ∈ W, (∀ σ : Equiv.Perm (Fin n), rename σ w = (χ σ : K) • w) ∧ w ≠ 0
  · obtain ⟨w0, hw0, hs, hne⟩ := h0
    obtain ⟨c0, hc0⟩ := hp w0 hw0 hs
    have hc : c0 ≠ 0 := by rintro rfl; exact hne (by simpa using hc0)
    refine ⟨w0, hw0, hs, fun w hw hσ => ?_⟩
    obtain ⟨c, hc'⟩ := hp w hw hσ
    exact ⟨c * c0⁻¹, by rw [hc', hc0, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩
  · push Not at h0
    exact ⟨0, W.zero_mem, by simp, fun w hw hσ => ⟨0, by simpa using h0 w hw hσ⟩⟩

private lemma two (d : ℕ) (W : Submodule K (MvPolynomial (Fin 2) K)) (h2 : (2 : K) ≠ 0)
    (hW : IsSymmetricSpace d W) (h : ∀ χ, OnOneLine W χ) :
    IsPSI (Ideal.span (W : Set (MvPolynomial (Fin 2) K))) := by
  classical
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hs : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = s := by decide
  let ε : Equiv.Perm (Fin 2) →* Kˣ := (Units.map (Int.castRingHom K).toMonoidHom).comp Equiv.Perm.sign
  have hε : (ε s : K) = -1 := by
    have : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap (by decide)
    simp [ε, this]
  have hone : ∀ w : MvPolynomial (Fin 2) K, rename (1 : Equiv.Perm (Fin 2)) w = w := fun w => by
    rw [Equiv.Perm.coe_one, rename_id_apply]
  have hss : ∀ w : MvPolynomial (Fin 2) K, rename s (rename s w) = w := fun w => by
    rw [rename_rename, ← Equiv.Perm.coe_mul, show s * s = 1 by decide, hone]
  obtain ⟨p, hpW, hp, hp'⟩ := line_mem W 1 (h 1)
  obtain ⟨q, hqW, hq, hq'⟩ := line_mem W ε (h ε)
  have hps : rename s p = p := by simpa using hp s
  have hqs : rename s q = -q := by simpa [hε] using hq s
  refine ⟨p + q, le_antisymm (Ideal.span_le.2 fun w hw => ?_) (Ideal.span_le.2 ?_)⟩
  · have hws := hW.2 s w hw
    obtain ⟨a, ha⟩ := hp' (w + rename s w) (W.add_mem hw hws) (by
      intro σ
      rcases hs σ with rfl | rfl
      · simp [hone]
      · simp [hss, add_comm])
    obtain ⟨b, hb⟩ := hq' (w - rename s w) (W.sub_mem hw hws) (by
      intro σ
      rcases hs σ with rfl | rfl
      · simp [hone]
      · simp [hss, hε])
    have m1 : p + q ∈ Ideal.span (Set.range fun σ : Equiv.Perm (Fin 2) => rename σ (p + q)) :=
      Ideal.subset_span ⟨1, hone _⟩
    have m2 : p - q ∈ Ideal.span (Set.range fun σ : Equiv.Perm (Fin 2) => rename σ (p + q)) :=
      Ideal.subset_span ⟨s, by show rename s (p + q) = _; rw [map_add, hps, hqs, sub_eq_add_neg]⟩
    have key : w = C ((2 : K)⁻¹ * (2 : K)⁻¹ * (a + b)) * (p + q) + C ((2 : K)⁻¹ * (2 : K)⁻¹ * (a - b)) * (p - q) := by
      have e1 : w = (2 : K)⁻¹ • ((w + rename s w) + (w - rename s w)) := by
        rw [add_add_sub_cancel, ← two_smul K w, smul_smul, inv_mul_cancel₀ h2, one_smul]
      have h22 : (C ((2 : K)⁻¹) : MvPolynomial (Fin 2) K) * 2 = 1 := by
        rw [show (2 : MvPolynomial (Fin 2) K) = C 2 from (map_ofNat C 2).symm, ← C_mul, inv_mul_cancel₀ h2, C_1]
      rw [e1, ha, hb]
      simp only [smul_eq_C_mul, C_mul, C_add, C_sub]
      linear_combination (-(C (2 : K)⁻¹ * (C a * p + C b * q))) * h22
    rw [SetLike.mem_coe, key]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ m1) (Ideal.mul_mem_left _ _ m2)
  · rintro _ ⟨σ, rfl⟩
    exact Ideal.subset_span (hW.2 σ _ (W.add_mem hpW hqW))

end W240216214

open OMA.S_arxiv_2402_16214_c2 W240216214 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_16214_c2.main := by
  intro K _ d
  exact ⟨fun W h2 hW => ⟨fun h χ => obstruct d W (by simpa using h2) hW h χ, two d W h2 hW⟩,
    fun n W hn hW h χ => obstruct d W hn hW h χ⟩
