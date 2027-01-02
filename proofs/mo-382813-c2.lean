import OMAStatements.S_mo_382813_c2
import Mathlib

namespace P382813

open CategoryTheory Limits AlgebraicTopology unitInterval OMA.S_mo_382813_c2

lemma const_of_exp (ψ : C(I, ℝ)) (h : ∀ s, Circle.exp (ψ s) = 1) : ψ 0 = ψ 1 := by
  choose m hm using fun s => Circle.exp_eq_one.1 (h s)
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : Continuous m := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : (fun n : ℤ => (n : ℝ)) ∘ m = fun s => ψ s / (2 * Real.pi) := by
      ext s; simp only [Function.comp]; rw [hm s]; field_simp
    rw [this]
    exact ψ.continuous.div_const _
  have h2 : m 0 = m 1 := PreconnectedSpace.constant inferInstance h1
  rw [hm 0, hm 1, h2]

noncomputable def line (c : ℝ) : C(I, Torus) := ⟨fun t => (Circle.exp (t * c), 1), by fun_prop⟩

variable {h : Circle → ℝ}

noncomputable def pt (h : Circle → ℝ) (m : ℤ) : Om L0 (L1 h) :=
  ⟨line (h 1 + m * (2 * Real.pi)), by simp [line, L0], by
    change Circle.exp ((1 : I) * (h 1 + m * (2 * Real.pi))) = Circle.exp (h 1)
    rw [Circle.exp_eq_exp]
    exact ⟨m, by simp⟩⟩

lemma lift_line (c : ℝ) (Γ : C(I, ℝ)) (hΓ : ∀ t : I, Circle.exp (Γ t) = Circle.exp (t * c)) : Γ 1 - Γ 0 = c := by
  have := const_of_exp ⟨fun t => Γ t - t * c, by fun_prop⟩ fun s => by
    change Circle.exp (Γ s - s * c) = 1
    rw [Circle.exp_sub, hΓ, div_self']
  simp only [ContinuousMap.coe_mk] at this
  have e0 : ((0 : I) : ℝ) = 0 := rfl
  have e1 : ((1 : I) : ℝ) = 1 := rfl
  rw [e0, e1] at this
  linarith

lemma lift2 (F : C(I × I, Circle)) : ∃ Γ : C(I × I, ℝ), ∀ x, Circle.exp (Γ x) = F x := by
  let r : C(ℝ × ℝ, I × I) := ⟨fun x => (Set.projIcc 0 1 zero_le_one x.1, Set.projIcc 0 1 zero_le_one x.2), by fun_prop⟩
  obtain ⟨Γ, ⟨-, hΓ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts (F.comp r) (0, 0)
    (Complex.arg (F.comp r (0, 0))) (Circle.exp_arg _)
  refine ⟨Γ.comp ⟨fun x : I × I => ((x.1 : ℝ), (x.2 : ℝ)), by fun_prop⟩, fun x => ?_⟩
  refine (congrFun hΓ (x.1, x.2)).trans ?_
  change F (Set.projIcc 0 1 zero_le_one (x.1 : ℝ), Set.projIcc 0 1 zero_le_one (x.2 : ℝ)) = F x
  rw [Set.projIcc_val, Set.projIcc_val]

lemma not_joined (hh : Continuous h) (m m' : ℤ) (hj : Joined (pt h m) (pt h m')) : m = m' := by
  obtain ⟨p⟩ := hj
  let F : C(I × I, Circle) := ⟨fun x => ((p x.1).1 x.2).1, by
    have : Continuous fun x : I × I => (p x.1).1 x.2 := by fun_prop
    exact continuous_fst.comp this⟩
  obtain ⟨Γ, hΓ⟩ := lift2 F
  have hΓ' : ∀ s t, Circle.exp (Γ (s, t)) = ((p s).1 t).1 := fun s t => hΓ (s, t)
  have hψ : Continuous fun s : I => Γ (s, 1) - Γ (s, 0) - h ((p s).1 1).2 := by
    have : Continuous fun s : I => (p s).1 1 := by fun_prop
    have := hh.comp (continuous_snd.comp this)
    fun_prop
  have h1 := const_of_exp ⟨_, hψ⟩ fun s => by
    change Circle.exp (Γ (s, 1) - Γ (s, 0) - h ((p s).1 1).2) = 1
    have a0 : ((p s).1 0).1 = 1 := (p s).2.1
    have a1 : ((p s).1 1).1 = Circle.exp (h ((p s).1 1).2) := (p s).2.2
    rw [Circle.exp_sub, Circle.exp_sub, hΓ', hΓ', a0, a1]
    simp
  simp only [ContinuousMap.coe_mk] at h1
  have b0 := lift_line (h 1 + m * (2 * Real.pi)) ⟨fun t => Γ (0, t), by fun_prop⟩ fun t => by
    change Circle.exp (Γ (0, t)) = _
    rw [hΓ', p.source]; rfl
  have b1 := lift_line (h 1 + m' * (2 * Real.pi)) ⟨fun t => Γ (1, t), by fun_prop⟩ fun t => by
    change Circle.exp (Γ (1, t)) = _
    rw [hΓ', p.target]; rfl
  simp only [ContinuousMap.coe_mk] at b0 b1
  rw [b0, b1, p.source, p.target] at h1
  have h2 : (m : ℝ) * (2 * Real.pi) = m' * (2 * Real.pi) := by
    change h 1 + m * (2 * Real.pi) - h 1 = h 1 + m' * (2 * Real.pi) - h 1 at h1
    linarith
  have h3 := mul_right_cancel₀ (by positivity) h2
  exact_mod_cast h3

lemma inf_comp (hh : Continuous h) : Infinite (ZerothHomotopy (Om L0 (L1 h))) :=
  Infinite.of_injective (fun m : ℤ => (Quotient.mk _ (pt h m) : ZerothHomotopy (Om L0 (L1 h)))) fun m m' e =>
    not_joined hh m m' (Quotient.exact e)

lemma not_fin (k : Type) [Field k] (J : Type) [Infinite J] :
    ¬ Module.Finite k (∐ (fun _ : J => ModuleCat.of k k) : ModuleCat k) := by
  intro hf
  let f : (∐ (fun _ : J => ModuleCat.of k k) : ModuleCat k) ⟶ ModuleCat.of k (J →₀ k) :=
    Sigma.desc fun j => ModuleCat.ofHom (Finsupp.lsingle j)
  have hs : Function.Surjective f.hom := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← Finsupp.iSup_lsingle_range]
    refine iSup_le fun j => ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨(Sigma.ι (fun _ : J => ModuleCat.of k k) j).hom x, ?_⟩
    have : Sigma.ι (fun _ : J => ModuleCat.of k k) j ≫ f = ModuleCat.ofHom (Finsupp.lsingle j) := Sigma.ι_desc _ _
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom this) x
  have : Module.Finite k (J →₀ k) := Module.Finite.of_surjective f.hom hs
  have h2 := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := k) (ι := J))
  exact not_finite J

lemma H0_inf (k : Type) [Field k] (hh : Continuous h) : ¬ Module.Finite k (H0 k (Om L0 (L1 h))) := by
  intro hf
  have : Infinite (ZerothHomotopy (TopCat.of (Om L0 (L1 h)))) := inf_comp hh
  refine not_fin k (ZerothHomotopy (TopCat.of (Om L0 (L1 h)))) ?_
  exact Module.Finite.equiv (TopCat.singularHomology₀Iso (TopCat.of (Om L0 (L1 h))) (ModuleCat.of k k)).toLinearEquiv

end P382813

open P382813 OMA.S_mo_382813_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_382813_c2.main := by
  refine ⟨fun k _ h hh => ⟨H0_inf k hh, fun hfin d _ φ hφ => H0_inf k hh ?_⟩, ?_, ?_⟩
  · have := hfin.to_subtype
    exact Module.Finite.of_injective φ hφ
  · ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro h0 h1
    have h2 : Circle.exp 1 = 1 := Eq.trans (Eq.symm h1) h0
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h2
    have hp := Real.pi_gt_three
    rcases lt_trichotomy n 0 with h | h | h
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      nlinarith
    · subst h; simp at hn
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  · ext ⟨a, b⟩
    have hb : ‖(b : ℂ)‖ = 1 := Circle.norm_coe b
    have hsq : (b : ℂ).re ^ 2 + (b : ℂ).im ^ 2 = 1 := by
      have := Complex.sq_norm (b : ℂ)
      rw [hb, Complex.normSq_apply] at this
      nlinarith
    have him : |(b : ℂ).im| ≤ 1 := hb ▸ Complex.abs_im_le_norm _
    constructor
    · rintro ⟨h0, h1⟩
      have h0' : a = 1 := h0
      have h2 : Circle.exp (b : ℂ).im = 1 := Eq.trans (Eq.symm h1) h0
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h2
      have hp := Real.pi_gt_three
      have him2 := abs_le.1 him
      have hn0 : n = 0 := by
        rcases lt_trichotomy n 0 with h | h | h
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
          nlinarith [him2.1]
        · exact h
        · have : (1 : ℝ) ≤ n := by exact_mod_cast h
          nlinarith [him2.2]
      rw [hn0] at hn
      simp at hn
      rw [hn] at hsq
      have : (b : ℂ).re = 1 ∨ (b : ℂ).re = -1 := by
        have h5 : ((b : ℂ).re - 1) * ((b : ℂ).re + 1) = 0 := by linear_combination hsq
        rcases mul_eq_zero.1 h5 with h6 | h6
        · left; linarith
        · right; linarith
      subst h0'
      rcases this with h3 | h3
      · left
        have : b = 1 := Circle.ext (Complex.ext (by simpa using h3) (by simpa using hn))
        rw [this]
      · right
        have : b = Circle.exp Real.pi := Circle.ext (Complex.ext (by simpa using h3) (by simpa using hn))
        rw [this]; rfl
    · rintro (h | h)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        refine ⟨rfl, ?_⟩
        change (1 : Circle) = Circle.exp ((1 : Circle) : ℂ).im
        simp
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        refine ⟨rfl, ?_⟩
        change (1 : Circle) = Circle.exp (Circle.exp Real.pi : ℂ).im
        simp
