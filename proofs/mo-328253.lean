import OMAStatements.S_mo_328253
import Mathlib

namespace OMA_H_S

lemma dlog (c p s : ℝ) (h : s^2 + c ≠ 0) :
    HasDerivAt (fun t => p * Real.log (t^2 + c)) (p * (2*s/(s^2+c))) s := by
  have := (((hasDerivAt_pow 2 s).add_const c).log h).const_mul p
  simpa using this

lemma d2log (c p x : ℝ) (hc : 0 ≤ c) (h : x^2 + c ≠ 0) :
    deriv (fun s => deriv (fun t => p * Real.log (t^2 + c)) s) x = p * (2*(c - x^2)/(x^2+c)^2) := by
  have hev : ∀ᶠ s in nhds x, s^2 + c ≠ 0 :=
    (Continuous.continuousAt (by fun_prop : Continuous fun s : ℝ => s^2+c)).eventually_ne h
  have e : (fun s => deriv (fun t => p * Real.log (t^2 + c)) s) =ᶠ[nhds x] fun s => p * (2*s/(s^2+c)) :=
    hev.mono fun s hs => (dlog c p s hs).deriv
  rw [e.deriv_eq]
  have := ((((hasDerivAt_id x).const_mul 2).div ((hasDerivAt_pow 2 x).add_const c) h).const_mul p)
  refine (this.deriv).trans ?_
  simp only [id]
  push_cast
  ring

lemma lapeq (f : ℝ → ℝ → ℝ) (p q x y : ℝ) (k : ℝ) (hk : 0 ≤ k) (h : x^2+y^2+k ≠ 0)
    (hf : ∀ a b, a^2+b^2+k ≠ 0 → f a b = p * Real.log (a^2+b^2+k) + q) :
    OMA.S_mo_328253.lap2 f x y = p * (4*k/(x^2+y^2+k)^2) := by
  unfold OMA.S_mo_328253.lap2
  have key : ∀ (g : ℝ → ℝ) (c z : ℝ), 0 ≤ c → z^2+c ≠ 0 →
      (∀ t, t^2+c ≠ 0 → g t = p * Real.log (t^2+c) + q) →
      deriv (fun s => deriv g s) z = p * (2*(c - z^2)/(z^2+c)^2) := by
    intro g c z hc hz hg
    have hev : ∀ᶠ s in nhds z, s^2 + c ≠ 0 :=
      (Continuous.continuousAt (by fun_prop : Continuous fun s : ℝ => s^2+c)).eventually_ne hz
    have e : (fun s => deriv g s) =ᶠ[nhds z] fun s => deriv (fun t => p * Real.log (t^2 + c)) s := by
      refine hev.mono fun s hs => ?_
      have hev' : ∀ᶠ t in nhds s, t^2 + c ≠ 0 :=
        (Continuous.continuousAt (by fun_prop : Continuous fun s : ℝ => s^2+c)).eventually_ne hs
      have : g =ᶠ[nhds s] fun t => p * Real.log (t^2 + c) + q := hev'.mono hg
      simp only
      rw [this.deriv_eq, deriv_add_const]
    rw [e.deriv_eq, d2log c p z hc hz]
  have e1 : y^2+k ≥ 0 := by positivity
  have e2 : x^2+k ≥ 0 := by positivity
  rw [key (fun t => f t y) (y^2+k) x e1 (by rwa [← add_assoc])
      (fun t ht => by
        have := hf t y (by rwa [add_assoc])
        rw [this, add_assoc]),
    key (fun t => f x t) (x^2+k) y e2 (by
        have : y^2+(x^2+k) = x^2+y^2+k := by ring
        rwa [this])
      (fun t ht => by
        have h' : x^2+t^2+k = t^2+(x^2+k) := by ring
        have := hf x t (by rwa [h'])
        rw [this, h'])]
  have a : x^2+(y^2+k) = x^2+y^2+k := by ring
  have b : y^2+(x^2+k) = x^2+y^2+k := by ring
  rw [a, b]
  ring

lemma cone1 (α c s : ℝ) (h : s^2+c ≠ 0) :
    HasDerivAt (fun t => (t^2+c)^α / (4*α^2)) (2*s*α*(s^2+c)^(α-1) / (4*α^2)) s := by
  have := (((hasDerivAt_pow 2 s).add_const c).rpow_const (p := α) (Or.inl h)).div_const (4*α^2)
  simpa using this

lemma cone2 (α c x : ℝ) (h : x^2+c ≠ 0) :
    deriv (fun s => deriv (fun t => (t^2+c)^α / (4*α^2)) s) x
      = (2*α*(x^2+c)^(α-1) + 2*x*α*(2*x*(α-1)*(x^2+c)^(α-1-1))) / (4*α^2) := by
  have hev : ∀ᶠ s in nhds x, s^2 + c ≠ 0 :=
    (Continuous.continuousAt (by fun_prop : Continuous fun s : ℝ => s^2+c)).eventually_ne h
  have e : (fun s => deriv (fun t => (t^2+c)^α / (4*α^2)) s) =ᶠ[nhds x]
      fun s => 2*s*α*(s^2+c)^(α-1) / (4*α^2) :=
    hev.mono fun s hs => (cone1 α c s hs).deriv
  rw [e.deriv_eq]
  have h1 := (((hasDerivAt_id x).const_mul 2).mul_const α)
  have h2 := ((hasDerivAt_pow 2 x).add_const c).rpow_const (p := α-1) (Or.inl h)
  have := (h1.mul h2).div_const (4*α^2)
  refine (this.deriv).trans ?_
  simp only [id]
  push_cast
  ring

lemma conelap (α x y : ℝ) (hα : 0 < α) (h : 0 < x^2+y^2) :
    OMA.S_mo_328253.lap2 (OMA.S_mo_328253.conePot α) x y / 4 = (x^2+y^2)^(α-1)/4 := by
  unfold OMA.S_mo_328253.lap2 OMA.S_mo_328253.conePot
  have a : y^2+x^2 = x^2+y^2 := add_comm _ _
  have e : (fun s => deriv (fun t => (x^2+t^2)^α / (4*α^2)) s)
      = (fun s => deriv (fun t => (t^2+x^2)^α / (4*α^2)) s) := by
    simp only [add_comm (x^2)]
  rw [e, cone2 α (y^2) x h.ne', cone2 α (x^2) y (by rw [a]; exact h.ne'), a]
  have hp : (x^2+y^2)^(α-1) = (x^2+y^2)^(α-1-1) * (x^2+y^2) := by
    have := Real.rpow_add_one h.ne' (α-1-1)
    rwa [sub_add_cancel] at this
  rw [hp]
  have := hα.ne'
  field_simp
  ring

end OMA_H_S

open OMA_H_S OMA.S_mo_328253 in
theorem OMA.solution : type_of% @OMA.S_mo_328253.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    rw [lapeq _ 1 0 x y 0 le_rfl (by simpa using h) (fun a b _ => by simp)]
    simp
  · intro α x y hα h g
    refine ⟨conelap α x y hα h, ?_⟩
    rw [lapeq _ (α-1) (-Real.log 4) x y 0 le_rfl (by simpa using h.ne') (fun a b hab => ?_)]
    · simp
    · have hab' : 0 < a^2+b^2 := lt_of_le_of_ne (by positivity) (by simpa using hab.symm)
      show Real.log (lap2 (conePot α) a b / 4) = _
      rw [conelap α a b hα hab', Real.log_div (Real.rpow_pos_of_pos hab' _).ne' (by norm_num),
        Real.log_rpow hab', add_zero]
      ring
  · intro x y g
    have hg : ∀ a b : ℝ, g a b = 1 / (1 + a^2+b^2)^2 := by
      intro a b
      have : a^2+b^2+1 ≠ 0 := by positivity
      show lap2 fsPot a b / 4 = _
      rw [lapeq fsPot 1 0 a b 1 zero_le_one this (fun a b _ => by
        unfold fsPot; rw [one_mul, add_zero]; congr 1; ring)]
      have e : 1+a^2+b^2 = a^2+b^2+1 := by ring
      rw [e]; ring
    have hpos : 0 < g x y := by rw [hg]; positivity
    refine ⟨hg x y, ?_, by positivity⟩
    have : x^2+y^2+1 ≠ 0 := by positivity
    rw [lapeq _ (-2) 0 x y 1 zero_le_one this (fun a b _ => by
      rw [hg, one_div, Real.log_inv, Real.log_pow, add_zero]
      have e : 1+a^2+b^2 = a^2+b^2+1 := by ring
      rw [e]; push_cast; ring), hg]
    have e : 1+x^2+y^2 = x^2+y^2+1 := by ring
    rw [e]; ring
  · intro m O S dS t₀ hm hS
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hZ : (∑ i : Fin m, Real.exp (-S t₀ i)) ≠ 0 :=
      (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty).ne'
    have hN : HasDerivAt (fun t => ∑ i : Fin m, O i * Real.exp (-S t i))
        (∑ i : Fin m, O i * (Real.exp (-S t₀ i) * -dS i)) t₀ :=
      HasDerivAt.fun_sum fun i _ => ((hS i).neg.exp).const_mul (O i)
    have hD : HasDerivAt (fun t => ∑ i : Fin m, Real.exp (-S t i))
        (∑ i : Fin m, Real.exp (-S t₀ i) * -dS i) t₀ :=
      HasDerivAt.fun_sum fun i _ => (hS i).neg.exp
    unfold boltzExp
    refine (hN.div hD hZ).congr_deriv ?_
    have a : (∑ i : Fin m, O i * (Real.exp (-S t₀ i) * -dS i))
        = -∑ i : Fin m, O i * dS i * Real.exp (-S t₀ i) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have b : (∑ i : Fin m, Real.exp (-S t₀ i) * -dS i)
        = -∑ i : Fin m, dS i * Real.exp (-S t₀ i) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [a, b]
    field_simp
    ring
