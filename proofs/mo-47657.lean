import OMAStatements.S_mo_47657
import Mathlib

-- Credit: @pankajarm

open MvPolynomial OMA.S_mo_47657

namespace OMA.P47657

variable {K : Type} [Field K]

theorem d_X (k : ℕ) : diffOp K (X k) = X (k+1) := by
  unfold diffOp; exact mkDerivation_X K _ k

theorem d_monomial (s : ℕ →₀ ℕ) (r : K) :
    diffOp K (monomial s r) = ∑ i ∈ s.support,
      monomial (s - Finsupp.single i 1 + Finsupp.single (i+1) 1) (r * s i) := by
  unfold diffOp
  rw [mkDerivation_monomial, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, X, monomial_mul, smul_monomial, smul_eq_mul, mul_one]

theorem diffPow_succ (r : ℕ) (f : MvPolynomial ℕ K) :
    diffPow (r+1) f = diffOp K (diffPow r f) := by
  unfold diffPow; rw [Function.iterate_succ_apply']

theorem deg_shift {s : ℕ →₀ ℕ} {i : ℕ} (hi : i ∈ s.support) :
    Finsupp.degree (s - Finsupp.single i 1 + Finsupp.single (i+1) 1) = Finsupp.degree s := by
  have : Finsupp.single i 1 ≤ s := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have h1 := congrArg Finsupp.degree (tsub_add_cancel_of_le this)
  rw [map_add, Finsupp.degree_single] at h1
  rw [map_add, Finsupp.degree_single, h1]

theorem d_hom {p : MvPolynomial ℕ K} {n : ℕ} (hp : p.IsHomogeneous n) :
    (diffOp K p).IsHomogeneous n := by
  rw [p.as_sum, map_sum]
  apply IsHomogeneous.sum; intro s hs
  rw [d_monomial]; apply IsHomogeneous.sum; intro i hi
  apply isHomogeneous_monomial
  rw [deg_shift hi]
  have := hp (mem_support_iff.mp hs)
  rw [Finsupp.degree_eq_weight_one]; exact this

theorem diffPow_hom {p : MvPolynomial ℕ K} {n : ℕ} (hp : p.IsHomogeneous n) (r : ℕ) :
    (diffPow r p).IsHomogeneous n := by
  induction r with
  | zero => exact hp
  | succ r ih => rw [diffPow_succ]; exact d_hom ih

/-- generic ideal lemma -/
theorem ideal_lemma (Λ : MvPolynomial ℕ K →ₗ[K] K)
    (hΛ : ∀ p n, (p : MvPolynomial ℕ K).IsHomogeneous n → 2 < n → Λ p = 0)
    (S : Set (MvPolynomial ℕ K)) (hS : ∀ g ∈ S, g.IsHomogeneous 2 ∧ Λ g = 0) :
    ∀ f ∈ Ideal.span S, Λ f = 0 := by
  let J : Ideal (MvPolynomial ℕ K) :=
    { carrier := {f | ∀ q, Λ (q * f) = 0}
      add_mem' := by
        intro a b ha hb q
        simp only [Set.mem_ofPred_eq] at ha hb
        rw [mul_add, map_add, ha, hb, add_zero]
      zero_mem' := by intro q; simp
      smul_mem' := by
        intro c x hx q
        simp only [Set.mem_ofPred_eq] at hx
        rw [smul_eq_mul, ← mul_assoc]; exact hx _ }
  have hle : Ideal.span S ≤ J := by
    rw [Ideal.span_le]
    intro g hg q
    obtain ⟨hgh, hg0⟩ := hS g hg
    rw [q.as_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : s = 0
    · subst hs
      rw [← C_apply, C_mul', map_smul, hg0, smul_zero]
    · apply hΛ _ (Finsupp.degree s + 2)
      · exact (isHomogeneous_monomial _ rfl).mul hgh
      · have : Finsupp.degree s ≠ 0 := by rwa [Ne, Finsupp.degree_eq_zero_iff]
        omega
  intro f hf
  have := hle hf 1
  rwa [one_mul] at this

theorem diffIdealGen_hom_gens (S : Set (MvPolynomial ℕ K)) (hS : ∀ f ∈ S, f.IsHomogeneous 2) :
    ∀ g ∈ { p | ∃ f ∈ S, ∃ r : ℕ, p = diffPow r f }, g.IsHomogeneous 2 := by
  rintro g ⟨f, hf, r, rfl⟩
  exact diffPow_hom (hS f hf) r

end OMA.P47657

namespace OMA.P47657
open MvPolynomial OMA.S_mo_47657
variable {K : Type} [Field K]

noncomputable def Lf (m : ℕ) : MvPolynomial ℕ K →ₗ[K] K :=
  ∑ c ∈ Finset.range (m+2),
    ((-1 : K)^c) • lcoeff K (Finsupp.single c 1 + Finsupp.single (2*m+2-c) 1)

theorem Lf_apply (m : ℕ) (f : MvPolynomial ℕ K) :
    Lf m f = ∑ c ∈ Finset.range (m+2),
      (-1 : K)^c * coeff (Finsupp.single c 1 + Finsupp.single (2*m+2-c) 1) f := by
  simp [Lf, LinearMap.sum_apply]

theorem Lf_hom_ne (m : ℕ) {f : MvPolynomial ℕ K} {n : ℕ} (hf : f.IsHomogeneous n) (hn : n ≠ 2) :
    Lf m f = 0 := by
  rw [Lf_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [hf.coeff_eq_zero, mul_zero]
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega

theorem Lf_XX_le (m p q : ℕ) (hpq : p ≤ q) :
    Lf m (X p * X q : MvPolynomial ℕ K) = if p + q = 2*m+2 then (-1)^p else 0 := by
  rw [Lf_apply, X, X, monomial_mul, one_mul]
  simp only [coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single p]
    · rw [if_pos]; · simp
      congr 1; congr 1; omega
    · intro c _ hc
      rw [if_neg, mul_zero]
      rw [Finsupp.single_add_single_eq_single_add_single one_ne_zero one_ne_zero]
      intro hh
      rcases hh with ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h1, _⟩
      · exact hc h1.symm
      · have := Finset.mem_range.mp ‹c ∈ Finset.range (m+2)›
        omega
      · norm_num at h1
    · intro hp; exfalso; apply hp; rw [Finset.mem_range]; omega
  · refine Finset.sum_eq_zero fun c hc => ?_
    rw [if_neg, mul_zero]
    have := Finset.mem_range.mp hc
    rw [Finsupp.single_add_single_eq_single_add_single one_ne_zero one_ne_zero]
    intro hh
    rcases hh with ⟨h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h1, _⟩
    · omega
    · omega
    · norm_num at h1

theorem neg_one_pow_eq_of_add (m p q : ℕ) (h : p + q = 2*m+2) :
    ((-1 : K))^q = (-1)^p := by
  have hq : q = 2*(m+1) - p := by omega
  have hp : p ≤ 2*(m+1) := by omega
  rw [hq]
  have := pow_mul_pow_sub (-1 : K) hp
  rw [pow_mul, neg_one_sq, one_pow] at this
  have h2 : ((-1:K))^p * (-1)^p = 1 := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc ((-1:K))^(2*(m+1)-p) = ((-1)^p * (-1)^p) * (-1)^(2*(m+1)-p) := by rw [h2, one_mul]
    _ = (-1)^p := by rw [mul_assoc, this, mul_one]

theorem Lf_XX (m p q : ℕ) :
    Lf m (X p * X q : MvPolynomial ℕ K) = if p + q = 2*m+2 then (-1)^p else 0 := by
  rcases le_total p q with h | h
  · exact Lf_XX_le m p q h
  · rw [mul_comm, Lf_XX_le m q p h]
    split_ifs with h1 h2 h2
    · exact (neg_one_pow_eq_of_add (K := K) m q p h1).symm
    · omega
    · omega
    · rfl

theorem deg_two {s : ℕ →₀ ℕ} (hs : Finsupp.degree s = 2) :
    ∃ a b, s = Finsupp.single a 1 + Finsupp.single b 1 := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp hs0
  have hle : Finsupp.single a 1 ≤ s := by
    rw [Finsupp.single_le_iff]; simp at ha; omega
  set t := s - Finsupp.single a 1 with ht
  have hst : s = t + Finsupp.single a 1 := (tsub_add_cancel_of_le hle).symm
  have htd : Finsupp.degree t = 1 := by
    have := congrArg Finsupp.degree hst
    rw [map_add, Finsupp.degree_single] at this; omega
  have ht0 : t ≠ 0 := by rintro h; rw [h] at htd; simp at htd
  obtain ⟨b, hb⟩ := Finsupp.ne_iff.mp ht0
  have hle2 : Finsupp.single b 1 ≤ t := by
    rw [Finsupp.single_le_iff]; simp at hb; omega
  have hu : t - Finsupp.single b 1 = 0 := by
    rw [← Finsupp.degree_eq_zero_iff]
    have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle2)
    rw [map_add, Finsupp.degree_single] at this; omega
  refine ⟨a, b, ?_⟩
  rw [hst, add_comm]; congr 1
  have := tsub_add_cancel_of_le hle2
  rw [hu, zero_add] at this; exact this.symm

theorem Lf_d (m : ℕ) (f : MvPolynomial ℕ K) : Lf m (diffOp K f) = 0 := by
  rw [f.as_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : Finsupp.degree s = 2
  · obtain ⟨a, b, rfl⟩ := deg_two hs
    have : monomial (Finsupp.single a 1 + Finsupp.single b 1) (coeff (Finsupp.single a 1 + Finsupp.single b 1) f)
        = (coeff (Finsupp.single a 1 + Finsupp.single b 1) f) • (X a * X b : MvPolynomial ℕ K) := by
      rw [X, X, monomial_mul, smul_monomial, smul_eq_mul, mul_one, mul_one]
    rw [this, (diffOp K).map_smul, map_smul, Derivation.leibniz, d_X, d_X]
    simp only [smul_eq_mul]
    rw [map_add, Lf_XX, mul_comm (X b) (X (a+1)), Lf_XX]
    split_ifs with h1 h2 h2 <;> try omega
    · rw [pow_succ]; ring
    · simp
  · exact Lf_hom_ne m (d_hom (isHomogeneous_monomial _ rfl)) hs

end OMA.P47657

namespace OMA.P47657
open MvPolynomial OMA.S_mo_47657
variable {K : Type} [Field K]

theorem part_one (m : ℕ) :
    diffIdealGen { p : MvPolynomial ℕ K | ∃ k ≤ m, p = X k ^ 2 } <
      diffIdealGen { p : MvPolynomial ℕ K | ∃ k ≤ m + 1, p = X k ^ 2 } := by
  rw [SetLike.lt_iff_le_and_exists]
  refine ⟨?_, X (m+1) ^ 2, ?_, ?_⟩
  · apply Ideal.span_mono
    rintro p ⟨f, ⟨k, hk, rfl⟩, r, rfl⟩
    exact ⟨_, ⟨k, by omega, rfl⟩, r, rfl⟩
  · apply Ideal.subset_span
    exact ⟨_, ⟨m+1, le_rfl, rfl⟩, 0, rfl⟩
  · intro h
    have key := ideal_lemma (Lf m) (fun p n hp hn => Lf_hom_ne m hp (by omega)) _ ?_ _ h
    · rw [pow_two, Lf_XX, if_pos (by ring)] at key
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) key
    · rintro g ⟨f, ⟨k, hk, rfl⟩, r, rfl⟩
      refine ⟨diffPow_hom (isHomogeneous_X_pow _ _) r, ?_⟩
      cases r with
      | zero =>
        show Lf m (X k ^ 2) = 0
        rw [pow_two, Lf_XX, if_neg (by omega)]
      | succ r => rw [diffPow_succ]; exact Lf_d m _

end OMA.P47657

namespace OMA.P47657
open MvPolynomial OMA.S_mo_47657
variable {K : Type} [Field K]

theorem low_coeff {f : MvPolynomial ℕ K}
    (hf : f ∈ diffIdealGen ({X 0 ^ 2} : Set (MvPolynomial ℕ K)))
    (t : ℕ →₀ ℕ) (ht : Finsupp.degree t < 2) : coeff t f = 0 := by
  have := ideal_lemma (lcoeff K t) (fun p n hp hn => hp.coeff_eq_zero (by omega)) _ ?_ f hf
  · simpa using this
  · rintro g ⟨f, hf, r, rfl⟩
    rw [Set.mem_singleton_iff] at hf
    subst hf
    have hh := diffPow_hom (isHomogeneous_X_pow (R := K) 0 2) r
    exact ⟨hh, by simpa using hh.coeff_eq_zero (by omega)⟩

theorem d_mem (S : Set (MvPolynomial ℕ K)) {f : MvPolynomial ℕ K}
    (hf : f ∈ diffIdealGen S) : diffOp K f ∈ diffIdealGen S := by
  unfold diffIdealGen at *
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, r, rfl⟩ := hx
    apply Ideal.subset_span
    exact ⟨g, hg, r+1, (diffPow_succ r g).symm⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x hxI hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hxI)

theorem diffPow_mem (S : Set (MvPolynomial ℕ K)) {f : MvPolynomial ℕ K}
    (hf : f ∈ diffIdealGen S) (r : ℕ) : diffPow r f ∈ diffIdealGen S := by
  induction r with
  | zero => exact hf
  | succ r ih => rw [diffPow_succ]; exact d_mem S ih

theorem b_mul_d_pow (b : MvPolynomial ℕ K) (n : ℕ) :
    b * diffOp K (b^n) = (n : MvPolynomial ℕ K) * (b^n * diffOp K b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination b * ih

theorem ritt_step [CharZero K] (S : Set (MvPolynomial ℕ K)) (a : MvPolynomial ℕ K) (m j : ℕ)
    (h : a^(m+1) * (diffOp K a)^(2*j) ∈ diffIdealGen S) :
    a^m * (diffOp K a)^(2*(j+1)) ∈ diffIdealGen S := by
  set b := diffOp K a with hb
  have hd := d_mem S h
  have e1 : diffOp K (a^(m+1)) = ((m+1 : ℕ) : MvPolynomial ℕ K) * (a^m * b) := by
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
  have e2 := b_mul_d_pow b (2*j)
  have key : ((m+1 : ℕ) : MvPolynomial ℕ K) * (a^m * b^(2*(j+1)))
      = b * diffOp K (a^(m+1) * b^(2*j))
        - ((2*j : ℕ) : MvPolynomial ℕ K) * diffOp K b * (a^(m+1) * b^(2*j)) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, e1]
    linear_combination (-(a^(m+1))) * e2
  have hmem : ((m+1 : ℕ) : MvPolynomial ℕ K) * (a^m * b^(2*(j+1))) ∈ diffIdealGen S := by
    rw [key]
    exact sub_mem (Ideal.mul_mem_left _ _ hd) (Ideal.mul_mem_left _ _ h)
  have hC : C ((m+1 : ℕ) : K)⁻¹ * ((m+1 : ℕ) : MvPolynomial ℕ K) = 1 := by
    rw [← map_natCast (C : K →+* MvPolynomial ℕ K), ← map_mul, inv_mul_cancel₀
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), map_one]
  have := Ideal.mul_mem_left _ (C ((m+1 : ℕ) : K)⁻¹) hmem
  rwa [← mul_assoc, hC, one_mul] at this

theorem ritt [CharZero K] (S : Set (MvPolynomial ℕ K)) (a : MvPolynomial ℕ K) (n : ℕ)
    (h : a^n ∈ diffIdealGen S) : (diffOp K a)^(2*n) ∈ diffIdealGen S := by
  have : ∀ j ≤ n, a^(n-j) * (diffOp K a)^(2*j) ∈ diffIdealGen S := by
    intro j
    induction j with
    | zero => intro _; simpa using h
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have e : n - j = (n - (j+1)) + 1 := by omega
      rw [e] at h1
      exact ritt_step S a _ _ h1
  simpa using this n le_rfl

theorem X_pow_mem [CharZero K] (k : ℕ) :
    (X k : MvPolynomial ℕ K) ^ (2^(k+1)) ∈ diffIdealGen ({X 0 ^ 2} : Set (MvPolynomial ℕ K)) := by
  induction k with
  | zero =>
    apply Ideal.subset_span
    exact ⟨X 0 ^ 2, rfl, 0, by norm_num; rfl⟩
  | succ k ih =>
    have := ritt _ _ _ ih
    rw [d_X] at this
    rwa [show 2 * 2^(k+1) = 2^(k+1+1) by ring] at this

end OMA.P47657

namespace OMA.P47657
open MvPolynomial OMA.S_mo_47657
variable {K : Type} [Field K]

theorem d_eq_sum (f : MvPolynomial ℕ K) :
    diffOp K f = ∑ s ∈ f.support, ∑ i ∈ s.support,
      monomial (s - Finsupp.single i 1 + Finsupp.single (i+1) 1) (coeff s f * s i) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => d_monomial s _

theorem mem_supp_d {f : MvPolynomial ℕ K} {M : ℕ →₀ ℕ} (hM : M ∈ (diffOp K f).support) :
    ∃ s ∈ f.support, ∃ i ∈ s.support, M = s - Finsupp.single i 1 + Finsupp.single (i+1) 1 := by
  rw [d_eq_sum] at hM
  have h1 := support_sum hM
  rw [Finset.mem_biUnion] at h1
  obtain ⟨s, hs, h2⟩ := h1
  have h3 := support_sum h2
  rw [Finset.mem_biUnion] at h3
  obtain ⟨i, hi, h4⟩ := h3
  have h5 := support_monomial_subset h4
  rw [Finset.mem_singleton] at h5
  exact ⟨s, hs, i, hi, h5⟩

theorem supp_d_bound {f : MvPolynomial ℕ K} {n : ℕ}
    (hf : ∀ s ∈ f.support, ∀ j, n < j → s j = 0) {M : ℕ →₀ ℕ}
    (hM : M ∈ (diffOp K f).support) : (∀ j, n+1 < j → M j = 0) ∧ M (n+1) ≤ 1 := by
  obtain ⟨s, hs, i, hi, rfl⟩ := mem_supp_d hM
  have hin : i ≤ n := by
    by_contra hc
    exact (Finsupp.mem_support_iff.mp hi) (hf s hs i (by omega))
  constructor
  · intro j hj
    have := hf s hs j (by omega)
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  · have := hf s hs (n+1) (by omega)
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs <;> omega

theorem coeff_d_top {f : MvPolynomial ℕ K} {n : ℕ}
    (hf : ∀ s ∈ f.support, ∀ j, n < j → s j = 0) {s0 : ℕ →₀ ℕ} (hs0 : s0 ∈ f.support)
    (hn : s0 n ≠ 0) :
    coeff (s0 - Finsupp.single n 1 + Finsupp.single (n+1) 1) (diffOp K f)
      = coeff s0 f * (s0 n : K) := by
  have key : ∀ s ∈ f.support, ∀ i ∈ s.support,
      s - Finsupp.single i 1 + Finsupp.single (i+1) 1
        = s0 - Finsupp.single n 1 + Finsupp.single (n+1) 1 → i = n ∧ s = s0 := by
    intro s hs i hi he
    have hsi := Finsupp.mem_support_iff.mp hi
    have hi' : i = n := by
      have := congrArg (fun t => t (n+1)) he
      have h1 := hf s hs (n+1) (by omega)
      have h2 := hf s0 hs0 (n+1) (by omega)
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at this
      split_ifs at this <;> omega
    subst hi'
    refine ⟨rfl, ?_⟩
    have he2 := add_right_cancel he
    have l1 : Finsupp.single i 1 ≤ s := by rw [Finsupp.single_le_iff]; omega
    have l2 : Finsupp.single i 1 ≤ s0 := by rw [Finsupp.single_le_iff]; omega
    rw [← tsub_add_cancel_of_le l1, he2, tsub_add_cancel_of_le l2]
  rw [d_eq_sum, coeff_sum]
  rw [Finset.sum_eq_single s0]
  · rw [coeff_sum, Finset.sum_eq_single n]
    · rw [coeff_monomial, if_pos rfl]
    · intro i hi hne
      rw [coeff_monomial, if_neg]
      intro he
      exact hne (key s0 hs0 i hi he).1
    · intro h; exact absurd (Finsupp.mem_support_iff.mpr hn) h
  · intro s hs hne
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [coeff_monomial, if_neg]
    intro he
    exact hne (key s hs i hi he).2
  · intro h; exact absurd hs0 h

theorem top_one [CharZero K] {f : MvPolynomial ℕ K} {n : ℕ}
    (hf : ∀ s ∈ f.support, ∀ j, n < j → s j = 0) {s0 : ℕ →₀ ℕ} (hs0 : s0 ∈ f.support)
    (hn : s0 n ≠ 0) {M : ℕ →₀ ℕ} (hM : IsLeadingMonomial (diffOp K f) M) :
    M (n+1) = 1 ∧ ∀ j, n+1 < j → M j = 0 := by
  obtain ⟨hb1, hb2⟩ := supp_d_bound hf hM.1
  refine ⟨?_, hb1⟩
  by_contra hne
  have hM0 : M (n+1) = 0 := by omega
  set M' := s0 - Finsupp.single n 1 + Finsupp.single (n+1) 1 with hM'
  have hM'n : M' (n+1) = 1 := by
    have := hf s0 hs0 (n+1) (by omega)
    simp only [hM', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hM'supp : M' ∈ (diffOp K f).support := by
    rw [mem_support_iff, hM', coeff_d_top hf hs0 hn]
    exact mul_ne_zero (mem_support_iff.mp hs0) (Nat.cast_ne_zero.mpr hn)
  have hne' : M' ≠ M := by intro h; rw [h] at hM'n; omega
  obtain ⟨k, hk1, hk2⟩ := hM.2 M' hM'supp hne'
  rcases lt_trichotomy k (n+1) with h | h | h
  · have := hk2 (n+1) h; omega
  · subst h; omega
  · have := hb1 k h; omega

theorem d_const {f : MvPolynomial ℕ K} (hf : ∀ s ∈ f.support, s = 0) : diffOp K f = 0 := by
  rw [d_eq_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [hf s hs]; simp

theorem top_exists [CharZero K] (f : MvPolynomial ℕ K) {M : ℕ →₀ ℕ}
    (hM : IsLeadingMonomial (diffOp K f) M) : ∃ n, M n = 1 ∧ ∀ j, n < j → M j = 0 := by
  have hbound : ∀ s ∈ f.support, ∀ j, f.support.sup (fun s => s.support.sup id) < j → s j = 0 := by
    intro s hs j hj
    by_contra hc
    have h1 : j ≤ s.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hc)
    have h2 : s.support.sup id ≤ f.support.sup (fun s => s.support.sup id) :=
      Finset.le_sup (f := fun s => s.support.sup id) hs
    omega
  generalize f.support.sup (fun s => s.support.sup id) = N at hbound
  induction N with
  | zero =>
    by_cases h : ∃ s0 ∈ f.support, s0 0 ≠ 0
    · obtain ⟨s0, hs0, hn⟩ := h
      exact ⟨0+1, top_one hbound hs0 hn hM⟩
    · push Not at h
      exfalso
      have : diffOp K f = 0 := by
        apply d_const
        intro s hs
        ext j
        rcases Nat.eq_zero_or_pos j with hj | hj
        · subst hj; exact h s hs
        · exact hbound s hs j hj
      have := hM.1
      rw [‹diffOp K f = 0›] at this
      simp at this
  | succ N ih =>
    by_cases h : ∃ s0 ∈ f.support, s0 (N+1) ≠ 0
    · obtain ⟨s0, hs0, hn⟩ := h
      exact ⟨N+1+1, top_one hbound hs0 hn hM⟩
    · push Not at h
      apply ih
      intro s hs j hj
      rcases Nat.lt_or_ge (N+1) j with h2 | h2
      · exact hbound s hs j h2
      · have : j = N+1 := by omega
        subst this; exact h s hs

end OMA.P47657

namespace OMA.P47657
open MvPolynomial OMA.S_mo_47657
variable {K : Type} [Field K]

theorem part_two [CharZero K] (G : Finset (MvPolynomial ℕ K)) :
    ¬ IsDiffGroebnerBasis (diffIdealGen ({X 0 ^ 2} : Set (MvPolynomial ℕ K)))
        (G : Set (MvPolynomial ℕ K)) := by
  rintro ⟨hGI, hGB⟩
  set k := G.sup (fun g => g.support.sup (fun s => s.support.sup id)) + 1 with hkdef
  have hk : ∀ g ∈ G, ∀ s ∈ g.support, s k = 0 := by
    intro g hg s hs
    by_contra hc
    have h1 : k ≤ s.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hc)
    have h2 : s.support.sup id ≤ g.support.sup (fun s => s.support.sup id) :=
      Finset.le_sup (f := fun s => s.support.sup id) hs
    have h3 : g.support.sup (fun s => s.support.sup id)
        ≤ G.sup (fun g => g.support.sup (fun s => s.support.sup id)) :=
      Finset.le_sup (f := fun g => g.support.sup (fun s => s.support.sup id)) hg
    omega
  have hmem := X_pow_mem (K := K) k
  have hne : (X k : MvPolynomial ℕ K) ^ (2^(k+1)) ≠ 0 := pow_ne_zero _ (X_ne_zero k)
  have hLM : IsLeadingMonomial ((X k : MvPolynomial ℕ K) ^ (2^(k+1)))
      (Finsupp.single k (2^(k+1))) := by
    rw [X_pow_eq_monomial]
    refine ⟨?_, ?_⟩
    · rw [mem_support_iff, coeff_monomial, if_pos rfl]; exact one_ne_zero
    · intro u hu hne
      have hu' := support_monomial_subset hu
      rw [Finset.mem_singleton] at hu'
      exact absurd hu' hne
  obtain ⟨g, hgG, r, mg, hmg, hle⟩ := hGB _ hmem hne _ hLM
  have hgI : g ∈ diffIdealGen ({X 0 ^ 2} : Set (MvPolynomial ℕ K)) := hGI hgG
  have hdeg : ¬ Finsupp.degree mg < 2 := by
    intro hd
    exact (mem_support_iff.mp hmg.1) (low_coeff (diffPow_mem _ hgI r) mg hd)
  have hsupp : ∀ j, j ≠ k → mg j = 0 := by
    intro j hj
    have := hle j
    rw [Finsupp.single_apply, if_neg (Ne.symm hj)] at this
    omega
  have hmg_eq : mg = Finsupp.single k (mg k) := by
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · rw [hsupp j hj, Finsupp.single_apply, if_neg (Ne.symm hj)]
  have hdeg' : Finsupp.degree mg = mg k := by
    rw [hmg_eq, Finsupp.degree_single, Finsupp.single_apply, if_pos rfl]
  cases r with
  | zero =>
    have h0 := hk g (Finset.mem_coe.mp hgG) mg hmg.1
    omega
  | succ r =>
    rw [diffPow_succ] at hmg
    obtain ⟨n, hn1, hn2⟩ := top_exists _ hmg
    have : n = k := by
      by_contra hc
      rw [hsupp n hc] at hn1; omega
    subst this
    omega

end OMA.P47657

theorem OMA.solution : type_of% @OMA.S_mo_47657.main := by
  intro K _ _
  exact ⟨fun m => OMA.P47657.part_one m, fun G => OMA.P47657.part_two G⟩
