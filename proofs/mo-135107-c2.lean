import OMAStatements.S_mo_135107_c2
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open UpperHalfPlane CongruenceSubgroup OMA.S_mo_135107_c2
open scoped UpperHalfPlane MatrixGroups

private lemma coords (τ : ℍ) (x : ℤ × ℤ) :
    ((period τ x).im / τ.im = (x.2 : ℝ)) ∧
    ((period τ x).re - (x.2 : ℝ) * τ.re = (x.1 : ℝ)) := by
  simp [period, Complex.mul_im, Complex.mul_re, mul_div_cancel_right₀ _ τ.im_pos.ne']

private lemma injPeriod (τ : ℍ) : Function.Injective (period τ) := by
  intro x y h
  have e : x.2 = y.2 := by
    have ht := (coords τ x).1
    rw [h, (coords τ y).1] at ht
    exact_mod_cast ht.symm
  have ht := (coords τ x).2
  rw [h, e, (coords τ y).2] at ht
  exact Prod.ext (by exact_mod_cast ht.symm) e

private lemma allSections {g : unitInterval → ℍ} (hg : Continuous g)
    {f : unitInterval → ℂ} (hf : Continuous f)
    (hp : ∀ t, f t ∈ Set.range (period (g t))) :
    ∃ c : ℤ × ℤ, ∀ t, f t = period (g t) c := by
  choose a ha using hp
  have cont₂ : Continuous (fun t => (a t).2) := by
    apply Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.continuous_iff.mpr
    have aux : Int.cast ∘ (fun t => (a t).2) = (fun t => (f t).im / (g t).im) := by
      funext t
      rw [← ha t]
      exact (coords _ _).1.symm
    rw [aux]
    exact (Complex.continuous_im.comp hf).div (continuous_im.comp hg) fun t => (g t).im_pos.ne'
  have cont₁ : Continuous (fun t => (a t).1) := by
    apply Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.continuous_iff.mpr
    have aux : Int.cast ∘ (fun t => (a t).1) =
        (fun t => (f t).re - ((a t).2 : ℝ) * (g t).re) := by
      funext t
      rw [← ha t]
      exact (coords _ _).2.symm
    rw [aux]
    exact (Complex.continuous_re.comp hf).sub
      ((Int.isClosedEmbedding_coe_real.continuous.comp cont₂).mul (continuous_re.comp hg))
  have cont : Continuous a := cont₁.prodMk cont₂
  refine ⟨a 0, fun t => ?_⟩
  have e : a t = a 0 := PreconnectedSpace.constant inferInstance cont
  rw [← e,ha]

theorem OMA.solution : type_of% @OMA.S_mo_135107_c2.main := by
  intro N hN τ
  have : NeZero N := ⟨by omega⟩
  have hγ : Continuous (arc N τ) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    simp only [Function.comp_def, arc, coe_vadd]
    fun_prop
  have h0 : arc N τ 0 = τ := by simp [arc]
  have h1 : arc N τ 1 = ModularGroup.T ^ (N : ℤ) • τ := by
    rw [modular_T_zpow_smul]
    simp [arc]
  have finish (x : ℤ × ℤ) :
      period (arc N τ 1) x = period τ (x.1 + (N : ℤ) * x.2, x.2) := by
    simp [period,arc,coe_vadd]
    ring
  have tr (x y : ℤ × ℤ) : transport N τ x y ↔ y = (x.1 + (N : ℤ) * x.2, x.2) := by
    constructor
    · rintro ⟨f,hf,hs,he,hp⟩
      obtain ⟨a,ha⟩ := allSections hγ hf hp
      rw [ha,h0] at hs
      obtain rfl := injPeriod _ hs
      apply injPeriod τ
      rw [← he,ha,finish]
    · rintro rfl
      refine ⟨fun t => period (arc N τ t) x,?_,by simp only [h0],finish x,fun _ => ⟨x,rfl⟩⟩
      exact continuous_const.add (continuous_const.mul (continuous_coe.comp hγ))
  have dt (a b : ℚ × ℚ) :
      dualTransport N τ a b ↔ b = (a.1, a.2 - (N : ℚ) * a.1) := by
    constructor
    · intro h
      have u := h (1,0) _ ((tr _ _).mpr rfl)
      have v := h (0,1) _ ((tr _ _).mpr rfl)
      simp [evalH] at u v
      refine Prod.ext u ?_
      change b.2 = a.2 - N * a.1
      rw [u] at v
      rw [← v]
      ring
    · rintro rfl x y hy
      rw [(tr _ _).mp hy]
      simp [evalH]
      ring
  refine ⟨strictWidthInfty_Gamma N,?_,hγ,h0,h1,
    ⟨Complex.exp_ne_zero _,norm_qParam_lt_one N τ,?_⟩,tr,dt,?_⟩
  · simpa using ModularGroup_T_pow_mem_Gamma (N : ℤ) N (dvd_refl _)
  · intro t
    have hz : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    rw [Function.Periodic.qParam, Function.Periodic.qParam, arc, coe_vadd,
      Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  · intro a
    have hz : (N : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    rw [dt, Prod.ext_iff]
    simp [eq_sub_iff_add_eq, hz]
