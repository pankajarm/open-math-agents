import OMAStatements.S_mo_195716_c2
import Mathlib

namespace K67w7_195716
open OMA.S_mo_195716_c2 Matrix

variable {τ : Matrix (Fin 2) (Fin 2) ℂ}

private lemma theta_period (hs : τ.IsSymm) (z : Fin 2 → ℂ) (m k : Fin 2 → ℤ) :
    theta τ (z + period τ (m, k)) =
      Complex.exp (-(Real.pi * Complex.I * (toC k ⬝ᵥ τ *ᵥ toC k)) - 2 * Real.pi * Complex.I * (toC k ⬝ᵥ z)) *
        theta τ z := by
  have h10 : τ 1 0 = τ 0 1 := hs.apply 0 1
  rw [theta, theta, ← tsum_mul_left, ← (Equiv.addRight k).tsum_eq (fun N : Fin 2 → ℤ => _ * _)]
  refine tsum_congr fun N => ?_
  rw [← Complex.exp_add]
  have h1 : Complex.exp (((N 0 * m 0 + N 1 * m 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I _
  have aux : ∀ X Y : ℂ, X = ((N 0 * m 0 + N 1 * m 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Y →
      Complex.exp X = Complex.exp Y := fun X Y h => by rw [h, Complex.exp_add, h1, one_mul]
  apply aux
  simp only [period, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toC, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Pi.add_apply, Equiv.coe_addRight, h10]
  push_cast
  ring

private lemma theta_neg (z : Fin 2 → ℂ) : theta τ (-z) = theta τ z := by
  rw [theta, theta, ← (Equiv.neg (Fin 2 → ℤ)).tsum_eq]
  refine tsum_congr fun N => ?_
  congr 1
  simp only [toC, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.neg_apply, Equiv.neg_apply]
  push_cast
  ring

private lemma period_apply (m k : Fin 2 → ℤ) (i : Fin 2) :
    period τ (m, k) i = m i + (τ i 0 * k 0 + τ i 1 * k 1) := by
  simp only [period, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toC, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Pi.add_apply]

private lemma period_inj (hp : (τ.map Complex.im).PosDef) : Function.Injective (period τ) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨m, k⟩ h
  have him : (τ.map Complex.im) *ᵥ (fun i => (k i : ℝ)) = 0 := by
    funext i
    have := congrArg Complex.im (congrFun h i)
    rw [period_apply] at this
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hk : k = 0 := by
    by_contra hk
    have hk' : (fun i => (k i : ℝ)) ≠ 0 := by
      intro h0
      apply hk; funext i
      have := congrFun h0 i
      simpa using this
    have := hp.dotProduct_mulVec_pos hk'
    rw [him] at this
    simp at this
  subst hk
  have hm : m = 0 := by
    funext i
    have := congrFun h i
    rw [period_apply] at this
    simpa using this
  rw [hm]; rfl

private lemma theta_odd (hs : τ.IsSymm) (m k : Fin 2 → ℤ) (h : Odd (m ⬝ᵥ k)) :
    theta τ ((1 / 2 : ℂ) • period τ (m, k)) = 0 := by
  have h10 : τ 1 0 = τ 0 1 := hs.apply 0 1
  set w := (1 / 2 : ℂ) • period τ (m, k) with hw
  have h1 : w = -w + period τ (m, k) := by
    rw [hw]; funext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 := theta_period hs (-w) m k
  rw [← h1, theta_neg] at h2
  have h3 : Complex.exp (-(Real.pi * Complex.I * (toC k ⬝ᵥ τ *ᵥ toC k)) -
      2 * Real.pi * Complex.I * (toC k ⬝ᵥ -w)) = -1 := by
    obtain ⟨r, hr⟩ := h
    have hr' : (m 0 : ℂ) * k 0 + m 1 * k 1 = 2 * r + 1 := by
      have := congrArg (fun t : ℤ => (t : ℂ)) hr
      simpa [dotProduct, Fin.sum_univ_two] using this
    have h4 : -(Real.pi * Complex.I * (toC k ⬝ᵥ τ *ᵥ toC k)) - 2 * Real.pi * Complex.I * (toC k ⬝ᵥ -w) =
        (r : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      simp only [hw, period, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toC, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, h10]
      linear_combination (Real.pi * Complex.I) * hr'
    rw [h4, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
  rw [h3] at h2
  linear_combination h2 / 2

private lemma zero_shift (hs : τ.IsSymm) (κ z : Fin 2 → ℂ) (p : (Fin 2 → ℤ) × (Fin 2 → ℤ))
    (h : theta τ (z + κ) = 0) : theta τ (z + period τ p + κ) = 0 := by
  rw [add_right_comm, show p = (p.1, p.2) from rfl, theta_period hs, h, mul_zero]

private lemma mk_eq (a b : Fin 2 → ℂ) :
    (a : (Fin 2 → ℂ) ⧸ lattice τ) = b ↔ b - a ∈ lattice τ := by
  rw [QuotientAddGroup.eq, neg_add_eq_sub]

private def oddM : Fin 6 → Fin 2 → ℤ := ![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 1], ![1, 1]]
private def oddK : Fin 6 → Fin 2 → ℤ := ![![1, 0], ![1, 1], ![0, 1], ![1, 1], ![1, 0], ![0, 1]]

private lemma odd_odd : ∀ i, Odd (oddM i ⬝ᵥ oddK i) := by decide +kernel

private lemma odd_sep : ∀ i j, i ≠ j →
    (∃ l, ¬ (2 : ℤ) ∣ oddM i l - oddM j l) ∨ (∃ l, ¬ (2 : ℤ) ∣ oddK i l - oddK j l) := by decide +kernel

end K67w7_195716

open OMA.S_mo_195716_c2 K67w7_195716 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_195716_c2.main := by
  intro τ hs hp
  have hinj := period_inj hp
  refine ⟨theta_period hs, hinj, theta_odd hs, fun κ n => ?_⟩
  have hact : ∀ z ∈ torFibre n τ κ, ∀ g : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ),
      (fun i => z i + period τ (g i)) ∈ torFibre n τ κ ∧ ((fun i => z i + period τ (g i)) = z → g = 0) := by
    intro z hz g
    refine ⟨⟨fun i j hij h => hz.1 i j hij ?_, fun i => zero_shift hs κ _ _ (hz.2 i)⟩, fun h => ?_⟩
    · have h1 : z i - z j = (z i + period τ (g i) - (z j + period τ (g j))) - period τ (g i - g j) := by
        rw [map_sub]; abel
      rw [h1]
      exact (lattice τ).sub_mem h ⟨_, rfl⟩
    · funext i
      have := congrFun h i
      exact hinj (by simpa using this)
  refine ⟨hact, ?_, ?_, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨fun i j hij => ?_, fun i => ⟨z i, hz.2 i, rfl⟩⟩
      by_contra hne
      exact hz.1 j i (Ne.symm hne) ((mk_eq _ _).1 hij)
    · rintro ⟨hpi, hpc⟩
      choose z hz hzp using hpc
      refine ⟨z, ⟨fun i j hij h => hij ?_, hz⟩, funext hzp⟩
      apply hpi
      rw [← hzp i, ← hzp j]
      exact ((mk_eq _ _).2 h).symm
  · intro z _ w _
    constructor
    · intro h
      have h1 : ∀ i, ∃ p, period τ p = w i - z i := fun i => (mk_eq _ _).1 (congrFun h i)
      choose g hg using h1
      refine ⟨g, funext fun i => by simp only [hg]; abel, fun g' hg' => funext fun i => hinj ?_⟩
      have := congrFun hg' i
      rw [hg, this]; abel
    · rintro ⟨g, hg, _⟩
      funext i
      refine (mk_eq _ _).2 ⟨g i, ?_⟩
      have := congrFun hg i
      rw [this]; abel
  · rintro hn ⟨z, hz⟩ hI
    let g : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ) := fun _ => (fun _ => 1, 0)
    have h1 := hact z hz g
    have h2 : proj n τ (fun i => z i + period τ (g i)) = proj n τ z := by
      funext i
      refine ((mk_eq _ _).2 ⟨g i, ?_⟩).symm
      exact (add_sub_cancel_left _ _).symm
    have h3 := h1.2 (hI h1.1 hz h2)
    have h4 := congrFun (congrArg Prod.fst (congrFun h3 ⟨0, hn⟩)) 0
    simp [g] at h4
  · intro hn
    let c : Fin n → Fin 6 := Fin.castLE hn
    have hc : Function.Injective c := Fin.castLE_injective hn
    refine ⟨fun i => (1 / 2 : ℂ) • period τ (oddM (c i), oddK (c i)) - κ, ?_, ?_⟩
    · rintro i j hij ⟨p, hp'⟩
      have h1 : period τ (p + p) = period τ ((oddM (c i), oddK (c i)) - (oddM (c j), oddK (c j))) := by
        rw [map_add, map_sub, hp']
        funext l
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have h2 := hinj h1
      rcases odd_sep (c i) (c j) (fun h => hij (hc h)) with ⟨l, hl⟩ | ⟨l, hl⟩
      · have := congrFun (congrArg Prod.fst h2) l
        simp only [Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.sub_apply] at this
        exact hl ⟨p.1 l, by rw [← this]; ring⟩
      · have := congrFun (congrArg Prod.snd h2) l
        simp only [Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply] at this
        exact hl ⟨p.2 l, by rw [← this]; ring⟩
    · intro i
      simp only [sub_add_cancel]
      exact theta_odd hs _ _ (odd_odd _)
