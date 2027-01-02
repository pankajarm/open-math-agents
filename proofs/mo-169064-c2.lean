import OMAStatements.S_mo_169064_c2
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.CauchyIntegral

open Filter MeasureTheory Set Asymptotics Topology OMA.S_mo_169064_c2

private lemma thetaContinuation (f : ℝ → ℂ) (k : ℝ) (hk : 0 < k) (h : thetaInput k f) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ s : ℂ, k < s.re → L s = mellin (fun t => f t - 1) s) ∧
      (∀ s : ℂ, L (k-s) = L s) ∧
      Tendsto (fun s => (s-k) * L s) (𝓝[≠] (k : ℂ)) (𝓝 1) ∧
      Tendsto (fun s => s * L s) (𝓝[≠] 0) (𝓝 (-1)) := by
  let P : WeakFEPair ℂ := {
    f := f, g := f, k := k, ε := 1, f₀ := 1, g₀ := 1
    hf_int := h.1, hg_int := h.1, hk := hk, hε := one_ne_zero
    h_feq := fun t ht => by simpa only [one_mul, smul_eq_mul] using h.2.1 t ht
    hf_top := h.2.2, hg_top := h.2.2 }
  refine ⟨P.Λ, ?_, fun s hs => (P.hasMellin hs).2.symm, ?_, ?_, ?_⟩
  · have h0 : Meromorphic P.Λ₀ := fun z => (P.differentiable_Λ₀.analyticAt z).meromorphicAt
    have hid : Meromorphic (id : ℂ → ℂ) := MeromorphicAt.id
    exact (h0.sub (((Meromorphic.const (1 : ℂ)).div hid).smul
      (Meromorphic.const P.f₀))).sub (((Meromorphic.const P.ε).div
        ((Meromorphic.const (P.k : ℂ)).sub hid)).smul (Meromorphic.const P.g₀))
  · intro s
    have e : P.symm = P := by simp [P, WeakFEPair.symm]
    have H := P.functional_equation s
    rw [e, show P.ε = 1 by rfl, one_smul] at H
    exact H
  · simpa only [P, smul_eq_mul, one_mul] using P.Λ_residue_k
  · simpa only [P, smul_eq_mul] using P.Λ_residue_zero

theorem OMA.solution : type_of% @OMA.S_mo_169064_c2.main := by
  intro I _ y row _ hq h2 h4 hdecomp habs
  obtain ⟨Z, hz, hzm, hzf, _⟩ := thetaContinuation theta 2 (by norm_num) h2
  obtain ⟨L, hl, hlm, hlf, hr, hr'⟩ := thetaContinuation (thetaPair y) 4 (by norm_num) h4
  refine ⟨Z, L, L / Z, hz, hl, hl.div hz, hzm, ?_, fun _ => rfl, ?_, ?_, ?_, hr'⟩
  · intro s hs
    obtain ⟨hi, ha, hn⟩ := habs s hs
    have hz' := hzm s (by linarith)
    have he : L s = Z s * eisen y row s := by
      rw [hlm s hs, hz', mul_comm]
      calc
        _ = ∫ t in Ioi (0 : ℝ), ∑' i, term (Q y (row i)) s t := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          simp only [hdecomp t ht, term, smul_eq_mul, tsum_mul_left]
        _ = ∑' i, ∫ t in Ioi (0 : ℝ), term (Q y (row i)) s t :=
          (integral_tsum_of_summable_integral_norm (F := fun i => term (Q y (row i)) s) hi ha).symm
        _ = _ := by
          unfold eisen
          rw [← tsum_mul_right]
          apply tsum_congr
          intro i
          exact mellin_comp_mul_left (fun t => theta t - 1) s (hq i)
    refine ⟨?_, he⟩
    change L s / Z s = _
    rw [he, mul_comm, mul_div_cancel_right₀ _ (hz' ▸ hn)]
  · simpa using hzf
  · simpa using hlf
  · simpa using hr
