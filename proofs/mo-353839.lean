import OMAStatements.S_mo_353839
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_353839.X

theorem picone (a b : ℝ) (u u' v v' v'' φ φ' : ℝ → ℝ)
    (hab : a ≤ b)
    (hvpos : ∀ x ∈ Set.Icc a b, 0 < v x)
    (hu : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x)
    (hv' : ∀ x ∈ Set.Icc a b, HasDerivAt v' (v'' x) x)
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (cu' : ContinuousOn u' (Set.Icc a b))
    (cv' : ContinuousOn v' (Set.Icc a b))
    (cv'' : ContinuousOn v'' (Set.Icc a b))
    (cφ' : ContinuousOn φ' (Set.Icc a b)) :
    (∫ x in a..b, (u' x * φ' x + (v'' x / v x) * u x * φ x)) =
      (∫ x in a..b, (fun x => (v x) ^ 2) x * deriv (fun x => u x / v x) x *
          deriv (fun x => φ x / v x) x) +
        ((1 / 2 : ℝ) * ((fun x => (v x) ^ 2) b)⁻¹ * deriv (fun x => (v x) ^ 2) b * u b * φ b -
         (1 / 2 : ℝ) * ((fun x => (v x) ^ 2) a)⁻¹ * deriv (fun x => (v x) ^ 2) a * u a * φ a) := by
  have hI : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have cu : ContinuousOn u (Set.Icc a b) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Set.Icc a b) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have cφ : ContinuousOn φ (Set.Icc a b) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have vne : ∀ x ∈ Set.Icc a b, v x ≠ 0 := fun x hx => (hvpos x hx).ne'
  set F : ℝ → ℝ := fun x => u x * φ x * v' x / v x with hF
  set F' : ℝ → ℝ := fun x =>
    (((u' x * φ x + u x * φ' x) * v' x + u x * φ x * v'' x) * v x - u x * φ x * v' x * v' x) /
      v x ^ 2 with hF'
  have hFd : ∀ x ∈ Set.uIcc a b, HasDerivAt F (F' x) x := by
    intro x hx
    rw [hI] at hx
    exact ((((hu x hx).mul (hφ x hx)).mul (hv x hx |> fun _ => hv' x hx)).div (hv x hx) (vne x hx))
  have cF' : ContinuousOn F' (Set.Icc a b) := by
    apply ContinuousOn.div _ (cv.pow 2) (fun x hx => pow_ne_zero 2 (vne x hx))
    exact ((((cu'.mul cφ).add (cu.mul cφ')).mul cv').add ((cu.mul cφ).mul cv'')).mul cv |>.sub
      (((cu.mul cφ).mul cv').mul cv')
  have cf : ContinuousOn (fun x => u' x * φ' x + (v'' x / v x) * u x * φ x) (Set.Icc a b) :=
    (cu'.mul cφ').add (((cv''.div cv vne).mul cu).mul cφ)
  have hFTC : ∫ x in a..b, F' x = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFd
      ((hI ▸ cF').intervalIntegrable)
  have hpt : ∀ x ∈ Set.uIcc a b, (fun x => (v x) ^ 2) x * deriv (fun x => u x / v x) x *
          deriv (fun x => φ x / v x) x = (u' x * φ' x + (v'' x / v x) * u x * φ x) - F' x := by
    intro x hx
    rw [hI] at hx
    have d1 : HasDerivAt (fun y => u y / v y) ((u' x * v x - u x * v' x) / v x ^ 2) x :=
      (hu x hx).div (hv x hx) (vne x hx)
    have d2 : HasDerivAt (fun y => φ y / v y) ((φ' x * v x - φ x * v' x) / v x ^ 2) x :=
      (hφ x hx).div (hv x hx) (vne x hx)
    rw [d1.deriv, d2.deriv]
    have := vne x hx
    simp only [hF']
    field_simp
    ring
  rw [intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_sub ((hI ▸ cf).intervalIntegrable) ((hI ▸ cF').intervalIntegrable),
    hFTC]
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have e1 : HasDerivAt (fun y => v y ^ 2) ((2 : ℕ) * v b ^ (2 - 1) * v' b) b := (hv b hb).pow 2
  have e2 : HasDerivAt (fun y => v y ^ 2) ((2 : ℕ) * v a ^ (2 - 1) * v' a) a := (hv a ha).pow 2
  rw [e1.deriv, e2.deriv]
  have := vne a ha
  have := vne b hb
  simp only [hF]
  field_simp
  ring

end OMA.S_mo_353839.X

theorem OMA.solution : type_of% @OMA.S_mo_353839.main := by
  intro a b u u' v v' v'' φ φ' hab h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact OMA.S_mo_353839.X.picone a b u u' v v' v'' φ φ' hab h1 h2 h3 h4 h5 h6 h7 h8 h9
