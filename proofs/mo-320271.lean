import OMAStatements.S_mo_320271
import Mathlib

namespace OMA_H_S
open Matrix Polynomial OMA.S_mo_320271

noncomputable def v (a : Fin 3 → ℤ) (i : Fin 3) (p : Fin 3 → ℂ) (l : Fin 3) : ℂ := (p l / p i) ^ a l
noncomputable def φ (a : Fin 3 → ℤ) (i : Fin 3) (p : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 1) ℂ :=
  Matrix.of fun l _ => v a i p l
noncomputable def ψ (a : Fin 3 → ℤ) (i : Fin 3) (p : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 3) ℂ :=
  Matrix.of fun k l => (if l = i.succAbove k then 1 else 0) - (if l = i then v a i p (i.succAbove k) else 0)
def R (i : Fin 3) : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun l k => if l = i.succAbove k then 1 else 0
def E (i : Fin 3) : Matrix (Fin 1) (Fin 3) ℂ := Matrix.of fun _ l => if l = i then 1 else 0
noncomputable def g (a e : Fin 3 → ℤ) : Cocycle 2 := fun i j p => ψ a i p * splitBundle e i j p * R j

lemma vself (a : Fin 3 → ℤ) (i : Fin 3) (p : Fin 3 → ℂ) (h : p i ≠ 0) : v a i p i = 1 := by
  simp [v, div_self h]

lemma psiR (a : Fin 3 → ℤ) (i : Fin 3) (p : Fin 3 → ℂ) : ψ a i p * R i = 1 := by
  ext k l
  fin_cases i <;> fin_cases k <;> fin_cases l <;>
    simp [ψ, R, Matrix.mul_apply, Fin.sum_univ_three, Fin.succAbove, Matrix.one_apply, Fin.lt_def]

lemma Rpsi (a : Fin 3 → ℤ) (i : Fin 3) (p : Fin 3 → ℂ) (h : p i ≠ 0) :
    R i * ψ a i p = 1 - φ a i p * E i := by
  have := vself a i p h
  ext k l
  fin_cases i <;> fin_cases k <;> fin_cases l <;> simp at this <;>
    simp [ψ, R, φ, E, this, Matrix.mul_apply, Fin.sum_univ_two, Fin.succAbove, Matrix.one_apply, Fin.lt_def]

lemma psiphi (a : Fin 3 → ℤ) (i : Fin 3) (p : Fin 3 → ℂ) (h : p i ≠ 0) : ψ a i p * φ a i p = 0 := by
  have := vself a i p h
  ext k l
  fin_cases i <;> fin_cases k <;> simp at this <;>
    simp [ψ, φ, this, Matrix.mul_apply, Fin.sum_univ_three, Fin.succAbove, Fin.lt_def]

lemma compat (a e : Fin 3 → ℤ) (d : ℤ) (had : ∀ l, e l = a l + d) (i j : Fin 3) (p : Fin 3 → ℂ)
    (hi : p i ≠ 0) (hj : p j ≠ 0) :
    φ a i p * splitBundle (fun _ : Fin 1 => d) i j p = splitBundle e i j p * φ a j p := by
  ext l k
  have hk : k = 0 := Subsingleton.elim _ _
  subst hk
  simp only [splitBundle]
  rw [Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply_eq, φ, Matrix.of_apply, v]
  rw [had l, zpow_add₀ (div_ne_zero hj hi), mul_right_comm, ← mul_zpow]
  congr 3
  field_simp

lemma key (a e : Fin 3 → ℤ) (d : ℤ) (had : ∀ l, e l = a l + d) (i j : Fin 3) (p : Fin 3 → ℂ)
    (hi : p i ≠ 0) (hj : p j ≠ 0) :
    ψ a i p * splitBundle e i j p = g a e i j p * ψ a j p := by
  unfold g
  rw [Matrix.mul_assoc (ψ a i p * _), Rpsi a j p hj, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc _ (φ a j p), Matrix.mul_assoc (ψ a i p) _ (φ a j p),
    ← compat a e d had i j p hi hj, ← Matrix.mul_assoc (ψ a i p), psiphi a i p hi]
  simp

lemma vdiff (a : Fin 3 → ℤ) (i l : Fin 3) (ha : 0 ≤ a l) : DifferentiableOn ℂ (fun p => v a i p l) (W i) := by
  intro p hp
  have hp' : p i ≠ 0 := hp
  apply DifferentiableAt.differentiableWithinAt
  unfold v
  by_cases h : l = i
  · subst h
    apply (differentiableAt_const (1:ℂ)).congr_of_eventuallyEq
    have : ∀ᶠ q : Fin 3 → ℂ in nhds p, q l ≠ 0 :=
      (isOpen_ne_fun (continuous_apply l) continuous_const).mem_nhds hp'
    filter_upwards [this] with q hq
    simp [div_self hq]
  · exact DifferentiableAt.zpow (by fun_prop (disch := assumption)) (Or.inr ha)

lemma dbar_mul (f h : (Fin 3 → ℂ) → ℂ) (p w : Fin 3 → ℂ) (hf : DifferentiableAt ℝ f p)
    (hh : DifferentiableAt ℝ h p) :
    dbar (fun q => f q * h q) p w = dbar f p w * h p + f p * dbar h p w := by
  simp only [dbar, fderiv_fun_mul hf hh, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma dbar_hol {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : (Fin 3 → ℂ) → F)
    (p w : Fin 3 → ℂ) (hf : DifferentiableAt ℂ f p) : dbar f p w = 0 := by
  simp [dbar, hf.fderiv_restrictScalars ℝ, smul_smul]

lemma dbar_apply {r : ℕ} (s : (Fin 3 → ℂ) → Fin r → ℂ) (p w : Fin 3 → ℂ)
    (h : DifferentiableAt ℝ s p) (a : Fin r) : dbar s p w a = dbar (fun q => s q a) p w := by
  have h' := differentiableAt_pi.1 h
  simp [dbar, fderiv_pi h']

lemma hol_of_dbar {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : (Fin 3 → ℂ) → F)
    (p : Fin 3 → ℂ) (hf : DifferentiableAt ℝ f p) (h : ∀ w, dbar f p w = 0) :
    DifferentiableAt ℂ f p := by
  have hI : ∀ w, fderiv ℝ f p (Complex.I • w) = Complex.I • fderiv ℝ f p w := by
    intro w
    have h1 := h w
    unfold dbar at h1
    have h2 := (smul_eq_zero.1 h1).resolve_left (by norm_num)
    have h3 := congrArg (fun x => Complex.I • x) h2
    simp only [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_zero] at h3
    exact (add_neg_eq_zero.1 h3).symm
  rw [differentiableAt_iff_restrictScalars ℝ hf]
  refine ⟨{ toFun := fderiv ℝ f p, map_add' := map_add _, map_smul' := ?_, cont := (fderiv ℝ f p).continuous }, rfl⟩
  intro c w
  have hc : c • w = c.re • w + c.im • (Complex.I • w) := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    ring
  have hc' : ∀ x : F, c • x = c.re • x + c.im • (Complex.I • x) := by
    intro x
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul]
    simp only [Complex.coe_smul]
  simp only [RingHom.id_apply]
  rw [hc, map_add, map_smul, map_smul, hI, hc']

end OMA_H_S

open Matrix Polynomial OMA.S_mo_320271 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_320271.main := by
  refine ⟨?_, ?_⟩
  · intro c₁ c₂
    obtain ⟨N, hN⟩ : ∃ N : ℤ, N = |c₁| + |c₂| + 1 := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℤ, c = N * c₁ + N ^ 2 + c₂ := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : Fin 3 → ℤ, a = ![c₁ + 2 * N + c + 1, 1, c] := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e : Fin 3 → ℤ, e = ![c₁ + N, -N - c, -N - 1] := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d : ℤ, d = -(N + c + 1) := ⟨_, rfl⟩
    have had : ∀ l, e l = a l + d := by
      intro l; subst ha he hd; fin_cases l <;> simp <;> ring
    have hcpos : 1 ≤ c := by
      have h1 := neg_abs_le c₁
      have h2 := neg_abs_le c₂
      have h3 := abs_nonneg c₁
      have h4 := abs_nonneg c₂
      have h5 : |c₂| + 1 ≤ N + c₁ := by omega
      have h6 : 1 ≤ N := by omega
      have h7 : N + c₁ ≤ N * (N + c₁) := le_mul_of_one_le_left (by omega) h6
      nlinarith
    have hapos : ∀ l, 0 ≤ a l := by
      intro l
      have := neg_abs_le c₁
      have := abs_nonneg c₂
      have : 0 ≤ c₁ + N := by linarith
      have : 0 ≤ N := by linarith [abs_nonneg c₁]
      subst ha
      have h0 : 0 ≤ c₁ + 2 * N + c + 1 := by linarith
      have h1 : 0 ≤ c := by linarith
      fin_cases l
      · exact h0
      · exact zero_le_one
      · exact h1
    have hg : ∀ i j a' b, DifferentiableOn ℂ (fun p => g a e i j p a' b) (W i ∩ W j) := by
      intro i j x y
      have h1 : ∀ l, DifferentiableOn ℂ (fun p => ψ a i p x l) (W i ∩ W j) := by
        intro l
        simp only [ψ, Matrix.of_apply]
        refine (differentiableOn_const _).sub ?_
        split_ifs
        · exact (vdiff a i _ (hapos _)).mono Set.inter_subset_left
        · exact differentiableOn_const _
      have h2 : ∀ l, DifferentiableOn ℂ (fun p : Fin 3 → ℂ => (p j / p i) ^ e l) (W i ∩ W j) := by
        intro l p hp
        have hi : p i ≠ 0 := hp.1
        have hj : p j ≠ 0 := hp.2
        have : DifferentiableAt ℂ (fun q : Fin 3 → ℂ => q j / q i) p := by
          fun_prop (disch := assumption)
        exact (this.zpow (Or.inl (div_ne_zero hj hi))).differentiableWithinAt
      have h3 : (fun p => g a e i j p x y) = fun p => ∑ l, ψ a i p x l * (p j / p i) ^ e l * R j l y := by
        funext p
        simp only [g, splitBundle, Matrix.mul_apply (N := R j), Matrix.mul_diagonal]
      rw [h3]
      exact DifferentiableOn.fun_sum fun l _ => ((h1 l).mul (h2 l)).mul (differentiableOn_const _)
    have hsc : ∀ (i l : Fin 3) (p : Fin 3 → ℂ) (t : ℂ), t ≠ 0 → ∀ b : Fin 3 → ℤ, v b i (t • p) l = v b i p l := by
      intro i l p t ht b
      simp [v, mul_div_mul_left _ _ ht]
    have hpsc : ∀ (i : Fin 3) (p : Fin 3 → ℂ) (t : ℂ), t ≠ 0 → ψ a i (t • p) = ψ a i p := by
      intro i p t ht
      ext x y
      simp only [ψ, Matrix.of_apply, hsc i _ p t ht]
    refine ⟨g a e, ⟨hg, ?_, ?_, ?_⟩, 1, fun _ => d, e, φ a, ψ a, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i j p t ht
      have : splitBundle e i j (t • p) = splitBundle e i j p := by
        simp [splitBundle, mul_div_mul_left _ _ ht]
      simp only [g, hpsc i p t ht, this]
    · intro i p hp
      have hp' : p i ≠ 0 := hp
      have : splitBundle e i i p = 1 := by
        simp [splitBundle, div_self hp']
      simp only [g, this, Matrix.mul_one, psiR]
    · intro i j k p hi hj hk
      have hs : splitBundle e i j p * splitBundle e j k p = splitBundle e i k p := by
        simp only [splitBundle, Matrix.diagonal_mul_diagonal]
        congr 1
        funext l
        rw [← mul_zpow]
        congr 1
        have : p j ≠ 0 := hj
        have : p i ≠ 0 := hi
        field_simp
      show g a e i j p * (ψ a j p * splitBundle e j k p * R k) = ψ a i p * splitBundle e i k p * R k
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← key a e d had i j p hi hj,
        Matrix.mul_assoc (ψ a i p), hs]
    · intro i x y
      exact vdiff a i x (hapos _)
    · intro i p t ht
      ext x y
      exact hsc i x p t ht a
    · intro i j p hi hj
      exact compat a e d had i j p hi hj
    · intro i x y
      simp only [ψ, Matrix.of_apply]
      refine (differentiableOn_const _).sub ?_
      split_ifs
      · exact vdiff a i _ (hapos _)
      · exact differentiableOn_const _
    · intro i p t ht
      exact hpsc i p t ht
    · intro i j p hi hj
      exact key a e d had i j p hi hj
    · intro i p hp
      have hp' : p i ≠ 0 := hp
      refine ⟨?_, ?_, ?_⟩
      · intro x y h
        have h1 := congrFun h i
        simp [Matrix.mulVec, dotProduct, φ, vself a i p hp'] at h1
        funext k
        rw [Subsingleton.elim k 0]
        exact h1
      · intro w
        constructor
        · intro h
          refine ⟨(E i).mulVec w, ?_⟩
          have h1 := congrArg (R i).mulVec h
          rw [Matrix.mulVec_mulVec, Rpsi a i p hp', Matrix.sub_mulVec, Matrix.one_mulVec,
            Matrix.mulVec_zero, sub_eq_zero] at h1
          rw [Matrix.mulVec_mulVec]
          exact h1.symm
        · rintro ⟨x, rfl⟩
          rw [Matrix.mulVec_mulVec, psiphi a i p hp', Matrix.zero_mulVec]
      · intro w
        exact ⟨(R i).mulVec w, by rw [Matrix.mulVec_mulVec, psiR, Matrix.one_mulVec]⟩
    · refine ⟨C (c₂ * d) - C (e 0 * e 1 * e 2), ?_⟩
      have h1 : e 0 + e 1 + e 2 = c₁ + d := by
        subst he hd; simp; ring
      have h2 : e 0 * e 1 + e 0 * e 2 + e 1 * e 2 = c₂ + c₁ * d := by
        subst he hd hc; simp; ring
      have h1' := congrArg (C : ℤ → ℤ[X]) h1
      have h2' := congrArg (C : ℤ → ℤ[X]) h2
      simp only [map_add, map_mul] at h1' h2'
      rw [Fin.prod_univ_one, Fin.prod_univ_three]
      simp only [map_mul]
      linear_combination (-(X:ℤ[X])) * h1' - (X:ℤ[X])^2 * h2'
  · intro r γ hγ s hs
    have hW : ∀ i : Fin 3, IsOpen (W i) := fun i => isOpen_ne_fun (continuous_apply i) continuous_const
    have hsd : ∀ i, ∀ p ∈ W i, DifferentiableAt ℝ (s i) p := fun i p hp =>
      ((hs.1 i).contDiffAt ((hW i).mem_nhds hp)).differentiableAt (by simp)
    refine ⟨?_, ?_, ?_⟩
    · intro i j p w hi hj
      have hU : W i ∩ W j ∈ nhds p := ((hW i).inter (hW j)).mem_nhds ⟨hi, hj⟩
      have hgd : ∀ a b, DifferentiableAt ℂ (fun q => γ i j q a b) p := fun a b =>
        (hγ.1 i j a b).differentiableAt hU
      have heq : s i =ᶠ[nhds p] fun q => γ i j q *ᵥ s j q := by
        filter_upwards [hU] with q hq
        exact hs.2.2 i j q hq.1 hq.2
      have h1 : dbar (s i) p w = dbar (fun q => γ i j q *ᵥ s j q) p w := by
        unfold dbar; rw [heq.fderiv_eq]
      rw [h1]
      have hsj := differentiableAt_pi.1 (hsd j p hj)
      have hprod : ∀ a b, DifferentiableAt ℝ (fun q => γ i j q a b * s j q b) p := fun a b =>
        ((hgd a b).restrictScalars ℝ).mul (hsj b)
      have hsum : ∀ a, DifferentiableAt ℝ (fun q => (γ i j q *ᵥ s j q) a) p := by
        intro a
        simp only [Matrix.mulVec, dotProduct]
        exact DifferentiableAt.fun_sum fun b _ => hprod a b
      funext a
      rw [dbar_apply _ _ _ (differentiableAt_pi.2 hsum)]
      simp only [Matrix.mulVec, dotProduct]
      have : dbar (fun q => ∑ b, γ i j q a b * s j q b) p w
          = ∑ b, dbar (fun q => γ i j q a b * s j q b) p w := by
        simp only [dbar, fderiv_fun_sum (fun b _ => hprod a b), ContinuousLinearMap.sum_apply,
          Finset.smul_sum, ← Finset.sum_add_distrib]
      rw [this]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [dbar_mul _ _ _ _ ((hgd a b).restrictScalars ℝ) (hsj b), dbar_hol _ _ _ (hgd a b),
        dbar_apply _ _ _ (hsd j p hj)]
      ring
    · intro f hf i p hp w
      have hp0 : p ≠ 0 := fun h => hp (by simp [h])
      have hfd : DifferentiableAt ℝ f p :=
        (hf.contDiffAt (isOpen_ne.mem_nhds hp0)).differentiableAt (by simp)
      have hsi := differentiableAt_pi.1 (hsd i p hp)
      funext a
      rw [dbar_apply _ _ _ (hfd.fun_smul (hsd i p hp))]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [dbar_mul _ _ _ _ hfd (hsi a), dbar_apply _ _ _ (hsd i p hp)]
    · constructor
      · intro h i p hp
        exact (hol_of_dbar _ _ (hsd i p hp) (h i p hp)).differentiableWithinAt
      · intro h i p hp w
        exact dbar_hol _ _ _ ((h i).differentiableAt ((hW i).mem_nhds hp))
