import OMAStatements.S_arxiv_2507_13154_c2
import Mathlib

namespace HudsonProof

open OMA.S_arxiv_2507_13154_c2 ComplexConjugate

lemma charsum {G : Type} [AddCommGroup G] [Fintype G] (T : G → ℂ)
    (hT : ∀ a b, T (a + b) = T a * T b) :
    (∑ a, T a).im = 0 ∧ 0 ≤ (∑ a, T a).re := by
  by_cases h : ∀ t, T t = 1
  · simp [h]
  · push Not at h
    obtain ⟨t, ht⟩ := h
    have hS : ∑ a, T a = (∑ a, T a) * T t := by
      rw [Finset.sum_mul]
      rw [← Equiv.sum_comp (Equiv.addRight t)]
      simp [hT]
    have : ∑ a, T a = 0 := by
      have h2 : (∑ a, T a) * (1 - T t) = 0 := by rw [mul_sub, mul_one, ← hS, sub_self]
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact h3
      · exact absurd (sub_eq_zero.mp h3).symm ht
    simp [this]

lemma conj_eq_inv {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
  simp

lemma ne_zero_of_norm {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz

variable {A : Type} [AddCommGroup A] [Fintype A]

lemma half_double (hodd : Odd (Fintype.card A)) (w : A) : half (w + w) = w := by
  unfold half
  obtain ⟨k, hk⟩ := hodd
  have h1 : (Fintype.card A + 1) / 2 = k + 1 := by omega
  rw [h1, ← two_nsmul, smul_smul]
  have h2 : (k + 1) * 2 = Fintype.card A + 1 := by omega
  rw [h2, add_nsmul, card_nsmul_eq_zero, one_nsmul, zero_add]

lemma reindex (hodd : Odd (Fintype.card A)) (g : A → ℂ) :
    ∑ y, g y = ∑ w, g (w + w) := by
  have hinj : Function.Injective (fun w : A => w + w) := by
    intro a b hab
    have := congrArg half hab
    simpa [half_double hodd] using this
  exact (Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp hinj) _ _ (fun _ => rfl)).symm

section Sub

variable {H : AddSubgroup A} (β : H → H → ℂ) (h : H → ℂ)
  (hβn : ∀ x y, ‖β x y‖ = 1) (hβl : ∀ x x' y, β (x + x') y = β x y * β x' y)
  (hβs : ∀ x y, β x y = β y x) (hhn : ∀ x, ‖h x‖ = 1)
  (hh : ∀ x y, h (x + y) = h x * h y * β x y)

include hβn hβl hβs in
lemma beta_r (x y y' : H) : β x (y + y') = β x y * β x y' := by
  rw [hβs, hβl, hβs y x, hβs y' x]

include hβn hβl in
lemma beta_zero (y : H) : β 0 y = 1 := by
  have h1 := hβl 0 0 y
  rw [add_zero] at h1
  have h2 := ne_zero_of_norm (hβn 0 y)
  have : β 0 y * (β 0 y - 1) = 0 := by rw [mul_sub, mul_one, ← h1, sub_self]
  rcases mul_eq_zero.mp this with h3 | h3
  · exact absurd h3 h2
  · exact sub_eq_zero.mp h3

include hβn hβl hβs in
lemma beta_neg_r (x y : H) : β x (-y) = (β x y)⁻¹ := by
  have h1 := beta_r β hβn hβl hβs x y (-y)
  rw [add_neg_cancel, hβs, beta_zero β hβn hβl] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

include hβn hβl hβs hhn hh in
lemma h_zero : h 0 = 1 := by
  have h1 := hh 0 0
  rw [add_zero, beta_zero β hβn hβl, mul_one] at h1
  have h2 := ne_zero_of_norm (hhn 0)
  have : h 0 * (h 0 - 1) = 0 := by rw [mul_sub, mul_one, ← h1, sub_self]
  rcases mul_eq_zero.mp this with h3 | h3
  · exact absurd h3 h2
  · exact sub_eq_zero.mp h3

include hβn hβl hβs hhn hh in
lemma h_neg (a : H) : h (-a) = (h a)⁻¹ * (β a (-a))⁻¹ := by
  have h1 := hh a (-a)
  rw [add_neg_cancel, h_zero β h hβn hβl hβs hhn hh] at h1
  have ha := ne_zero_of_norm (hhn a)
  have hb := ne_zero_of_norm (hβn a (-a))
  field_simp
  linear_combination -h1

include hβn hβl hβs hhn hh in
/-- The summand is a character of `H`. -/
lemma term_mul (U : H) (ξ : AddChar A ℂ) (a b : H) :
    (h (U + (a + b)) * conj (h (U + -(a + b))) * ξ ((a + b : H) + (a + b : H))) =
      (h (U + a) * conj (h (U + -a)) * ξ ((a : H) + (a : H))) *
      (h (U + b) * conj (h (U + -b)) * ξ ((b : H) + (b : H))) := by
  have key : ∀ c : H, h (U + c) * conj (h (U + -c)) =
      (h c) ^ 2 * (β c c)⁻¹ * (β U c) ^ 2 := by
    intro c
    have hc1 : conj (h U) = (h U)⁻¹ := conj_eq_inv (hhn _)
    have hc2 : conj (h (-c)) = (h (-c))⁻¹ := conj_eq_inv (hhn _)
    have hc3 : conj (β U (-c)) = (β U (-c))⁻¹ := conj_eq_inv (hβn _ _)
    rw [hh, hh, map_mul, map_mul, hc1, hc2, hc3, h_neg β h hβn hβl hβs hhn hh,
      beta_neg_r β hβn hβl hβs U c, beta_neg_r β hβn hβl hβs c c]
    have h1 := ne_zero_of_norm (hhn U)
    have h2 := ne_zero_of_norm (hhn c)
    have h3 := ne_zero_of_norm (hβn c c)
    have h4 := ne_zero_of_norm (hβn U c)
    field_simp
  rw [key, key, key]
  have hξ : ∀ c d : A, ξ (c + d) = ξ c * ξ d := fun c d => AddChar.map_add_eq_mul ξ c d
  have e1 : ((a + b : H) : A) + ((a + b : H) : A) = ((a : A) + a) + ((b : A) + b) := by
    push_cast; abel
  rw [e1, hξ, hh, hβl, beta_r β hβn hβl hβs, beta_r β hβn hβl hβs, beta_r β hβn hβl hβs,
    hβs b a]
  have h2 := ne_zero_of_norm (hβn a a)
  have h3 := ne_zero_of_norm (hβn b b)
  have h4 := ne_zero_of_norm (hβn a b)
  field_simp

end Sub

lemma main_proof (hodd : Odd (Fintype.card A)) (f : A → ℂ) (hf : IsSState f) (x : A)
    (ξ : AddChar A ℂ) : (wigner f x ξ).im = 0 ∧ 0 ≤ (wigner f x ξ).re := by
  classical
  obtain ⟨ϕ, c, y0, ⟨H, β, h, hβn, hβl, hβs, hhn, hh, hϕ, hϕ0⟩, hc, hfe⟩ := hf
  unfold wigner
  rw [reindex hodd]
  simp only [half_double hodd, hfe]
  set u := x - y0 with hu
  have e : ∀ w : A, c * ϕ (x + w - y0) * conj (c * ϕ (x - w - y0)) * ξ (w + w) =
      (c * conj c) * (ϕ (u + w) * conj (ϕ (u + -w)) * ξ (w + w)) := by
    intro w
    rw [map_mul, hu, show x + w - y0 = x - y0 + w by abel,
      show x - w - y0 = x - y0 + -w by abel]
    ring
  simp only [e]
  rw [← Finset.mul_sum]
  have hcc : c * conj c = ((Complex.normSq c : ℝ) : ℂ) := Complex.mul_conj c
  suffices hS : (∑ w, ϕ (u + w) * conj (ϕ (u + -w)) * ξ (w + w)).im = 0 ∧
      0 ≤ (∑ w, ϕ (u + w) * conj (ϕ (u + -w)) * ξ (w + w)).re by
    rw [hcc, Complex.re_ofReal_mul, Complex.im_ofReal_mul, hS.1, mul_zero]
    exact ⟨rfl, mul_nonneg (Complex.normSq_nonneg c) hS.2⟩
  by_cases huH : u ∈ H
  · -- the sum runs over `H`
    have hsub : ∑ w, ϕ (u + w) * conj (ϕ (u + -w)) * ξ (w + w) =
        ∑ w : H, (h (⟨u, huH⟩ + w) * conj (h (⟨u, huH⟩ + -w)) * ξ ((w : A) + (w : A))) := by
      rw [← Finset.sum_filter_of_ne (p := fun w => w ∈ H)]
      · rw [Finset.sum_subtype (p := fun w => w ∈ H) _ (by simp)]
        refine Finset.sum_congr rfl fun w _ => ?_
        have h1 : u + (w : A) ∈ H := H.add_mem huH w.2
        have h2 : u + -(w : A) ∈ H := H.add_mem huH (H.neg_mem w.2)
        rw [hϕ _ h1, hϕ _ h2]
        rfl
      · intro w _ hw
        by_contra hwH
        apply hw
        have : u + w ∉ H := fun hm => hwH (by simpa using H.sub_mem hm huH)
        rw [hϕ0 _ this]; simp
    rw [hsub]
    exact charsum (fun w : H => h (⟨u, huH⟩ + w) * conj (h (⟨u, huH⟩ + -w)) *
      ξ ((w : A) + (w : A))) (fun a b => term_mul β h hβn hβl hβs hhn hh ⟨u, huH⟩ ξ a b)
  · have hz : ∀ w, ϕ (u + w) * conj (ϕ (u + -w)) * ξ (w + w) = 0 := by
      intro w
      by_cases h1 : u + w ∈ H
      · by_cases h2 : u + -w ∈ H
        · exfalso; apply huH
          have h3 : u + u ∈ H := by
            have := H.add_mem h1 h2
            rwa [show u + w + (u + -w) = u + u by abel] at this
          rw [← half_double hodd u]
          exact H.nsmul_mem h3 _
        · rw [hϕ0 _ h2]; simp
      · rw [hϕ0 _ h1]; simp
    simp [hz]

end HudsonProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_13154_c2.main :=
  fun _ _ _ hodd f hf x ξ => HudsonProof.main_proof hodd f hf x ξ
