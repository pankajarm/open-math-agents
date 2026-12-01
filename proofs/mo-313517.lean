import OMAStatements.S_mo_313517
import Mathlib

namespace OMA.S_mo_313517


private def fTarget : Fin 3 → ℕ := ![4, 4, 1]

private def fam (t : ℝ) : Fin 4 → Fin 2 → ℝ :=
  ![![0, 0], ![1, 0], ![0, 1], ![t, t]]

private noncomputable def pullPoly : MvPolynomial (Fin 4 × Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval fun ij =>
    match ij with
    | (0, 0) => 0
    | (0, 1) => 0
    | (1, 0) => 1
    | (1, 1) => 0
    | (2, 0) => 0
    | (2, 1) => 1
    | (3, 0) => Polynomial.X
    | (3, 1) => Polynomial.X

private lemma eval_pullPoly (t : ℝ) (p : MvPolynomial (Fin 4 × Fin 2) ℝ) :
    Polynomial.eval t (pullPoly p) = MvPolynomial.eval (Function.uncurry (fam t)) p := by
  have h : (Polynomial.aeval t).comp pullPoly =
      MvPolynomial.aeval (Function.uncurry (fam t)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [pullPoly, fam, Function.uncurry]
  have h' := AlgHom.congr_fun h p
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h'

private lemma preimage_zariskiClosed (C : Set (Fin 4 → Fin 2 → ℝ)) (hC : IsZariskiClosed C) :
    fam ⁻¹' C = Set.univ ∨ (fam ⁻¹' C).Finite := by
  rcases hC with ⟨P, rfl⟩
  by_cases h0 : ∀ p ∈ P, pullPoly p = 0
  · left
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro p hp
    rw [← eval_pullPoly, h0 p hp, Polynomial.eval_zero]
  · right
    push Not at h0
    rcases h0 with ⟨p, hpP, hp0⟩
    have hsub : fam ⁻¹' {x | ∀ q ∈ P, MvPolynomial.eval (Function.uncurry x) q = 0} ⊆
        {t : ℝ | Polynomial.eval t (pullPoly p) = 0} := by
      intro t ht
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at ht ⊢
      rw [eval_pullPoly]
      exact ht p hpP
    have hfin : {t : ℝ | Polynomial.eval t (pullPoly p) = 0}.Finite := by
      have hroots : {t : ℝ | Polynomial.eval t (pullPoly p) = 0} =
          ((pullPoly p).roots.toFinset : Set ℝ) := by
        ext t
        simp [Polynomial.mem_roots hp0]
      rw [hroots]
      exact Finset.finite_toSet _
    exact hfin.subset hsub

private lemma preimage_zariskiConstructible (S : Set (Fin 4 → Fin 2 → ℝ))
    (hS : IsZariskiConstructible S) :
    (fam ⁻¹' S).Finite ∨ (fam ⁻¹' S)ᶜ.Finite := by
  rcases hS with ⟨k, U, C, hU, hC, rfl⟩
  have hpiece : ∀ i : Fin k, (fam ⁻¹' (U i ∩ C i)).Finite ∨ (fam ⁻¹' (U i ∩ C i))ᶜ.Finite := by
    intro i
    have hUi := preimage_zariskiClosed (U i)ᶜ (hU i)
    have hCi := preimage_zariskiClosed (C i) (hC i)
    rcases hCi with hCu | hCf
    · rcases hUi with hUu | hUf
      · left
        have hUe : fam ⁻¹' U i = ∅ := by
          ext t
          have := Set.ext_iff.mp hUu t
          simpa using this
        simp [Set.preimage_inter, hUe]
      · right
        have heq : (fam ⁻¹' (U i ∩ C i))ᶜ = fam ⁻¹' (U i)ᶜ := by
          ext t
          have ht : t ∈ fam ⁻¹' C i := by rw [hCu]; trivial
          simp [ht]
        rw [heq]
        exact hUf
    · left
      exact hCf.subset (by intro t ht; exact ht.2)
  by_cases hex : ∃ i : Fin k, (fam ⁻¹' (U i ∩ C i))ᶜ.Finite
  · right
    rcases hex with ⟨i, hi⟩
    refine hi.subset ?_
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion] at ht ⊢
    exact fun hti => ht ⟨i, hti⟩
  · left
    push Not at hex
    rw [Set.preimage_iUnion]
    refine Set.finite_iUnion fun i => ?_
    rcases hpiece i with h1 | h2
    · exact h1
    · exact absurd h2 (hex i)

-- ========== Part B: t ∈ [0, 1/2] gives fVector 0 ≤ 3 ≠ 4 ==========

private lemma finrank_vectorSpan_eq_zero_iff_subsingleton {n : ℕ} (F : Set (Fin n → ℝ)) :
    Module.finrank ℝ (vectorSpan ℝ F) = 0 ↔ F.Subsingleton := by
  constructor
  · intro h x hx y hy
    have hbot : vectorSpan ℝ F = ⊥ := Submodule.finrank_eq_zero.mp h
    have hmem : x - y ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hx hy
    rw [hbot, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  · intro h
    rw [Submodule.finrank_eq_zero]
    rcases h.eq_empty_or_singleton with rfl | ⟨v, rfl⟩
    · simp
    · simp

private lemma extreme_mem_of_convexHull_finset {n : ℕ} (S : Finset (Fin n → ℝ))
    {v : Fin n → ℝ} (hF : IsFace {v} (convexHull ℝ (S : Set (Fin n → ℝ)))) :
    v ∈ S := by
  classical
  have hv : v ∈ convexHull ℝ (S : Set (Fin n → ℝ)) := hF.2.2.1 (Set.mem_singleton v)
  rw [Finset.convexHull_eq] at hv
  rcases hv with ⟨w, hw0, hw1, hcm⟩
  have hex : ∃ x ∈ S, 0 < w x := by
    by_contra hall
    push Not at hall
    have hzero : ∑ x ∈ S, w x = 0 :=
      Finset.sum_eq_zero fun x hx => le_antisymm (hall x hx) (hw0 x hx)
    linarith
  rcases hex with ⟨x₀, hx₀S, hwx₀⟩
  by_cases hwx1 : w x₀ = 1
  · have hother : ∀ x ∈ S, x ≠ x₀ → w x = 0 := by
      intro x hxS hne
      by_contra hne0
      have hpos : 0 < w x := lt_of_le_of_ne (hw0 x hxS) (Ne.symm hne0)
      have hsum : w x₀ + w x ≤ ∑ y ∈ S, w y := by
        have hsub : ({x₀, x} : Finset _) ⊆ S := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y hy _ => hw0 y hy)
        rwa [Finset.sum_pair hne.symm] at hle
      linarith
    have hvx : v = x₀ := by
      rw [← hcm, Finset.centerMass_eq_of_sum_1 S id hw1]
      rw [Finset.sum_eq_single x₀]
      · simp [hwx1]
      · intro x hxS hne; simp [hother x hxS hne]
      · intro h; exact absurd hx₀S h
    rwa [hvx]
  · have hwxlt : w x₀ < 1 := by
      have hle : w x₀ ≤ ∑ x ∈ S, w x :=
        Finset.single_le_sum (fun x hx => hw0 x hx) hx₀S
      exact lt_of_le_of_ne (by linarith) hwx1
    let S' := S.erase x₀
    let w' : (Fin n → ℝ) → ℝ := fun x => w x / (1 - w x₀)
    have h1m : 0 < 1 - w x₀ := by linarith
    have hw'1 : ∑ x ∈ S', w' x = 1 := by
      have hsumS' : ∑ x ∈ S', w x = 1 - w x₀ := by
        have := Finset.add_sum_erase S w hx₀S
        linarith
      simp only [w', ← Finset.sum_div, hsumS', div_self h1m.ne']
    let y : Fin n → ℝ := S'.centerMass w' id
    have hy_mem : y ∈ convexHull ℝ (S : Set (Fin n → ℝ)) := by
      have hwsum : ∑ x ∈ S, (if x = x₀ then 0 else w' x) = 1 := by
        rw [← Finset.add_sum_erase S (fun x => if x = x₀ then 0 else w' x) hx₀S]
        have hcongr : ∑ x ∈ S.erase x₀, (if x = x₀ then 0 else w' x) = ∑ x ∈ S', w' x :=
          Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1
        rw [hcongr, hw'1]
        simp
      rw [Finset.convexHull_eq]
      refine ⟨fun x => if x = x₀ then 0 else w' x, ?_, hwsum, ?_⟩
      · intro x hx
        dsimp only
        split_ifs
        · exact le_rfl
        · exact div_nonneg (hw0 x hx) h1m.le
      · rw [Finset.centerMass_eq_of_sum_1 _ _ hwsum]
        dsimp only [y]
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw'1,
          ← Finset.add_sum_erase S (fun x => (if x = x₀ then 0 else w' x) • id x) hx₀S]
        have hcongr : ∑ x ∈ S.erase x₀, (if x = x₀ then 0 else w' x) • id x =
            ∑ x ∈ S', w' x • id x :=
          Finset.sum_congr rfl fun x hx => by rw [if_neg (Finset.mem_erase.mp hx).1]
        rw [hcongr]
        simp
    have hx₀_mem : x₀ ∈ convexHull ℝ (S : Set (Fin n → ℝ)) :=
      subset_convexHull ℝ _ (Finset.mem_coe.mpr hx₀S)
    have hcomb : (1 - (1 - w x₀)) • x₀ + (1 - w x₀) • y = v := by
      rw [sub_sub_cancel, ← hcm, Finset.centerMass_eq_of_sum_1 S id hw1,
        ← Finset.add_sum_erase S _ hx₀S]
      congr 1
      dsimp only [y]
      rw [Finset.centerMass_eq_of_sum_1 S' id hw'1, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [id, w', smul_smul, mul_div_cancel₀ _ h1m.ne']
    have hres := hF.2.2.2 x₀ hx₀_mem y hy_mem (1 - w x₀) h1m (by linarith) (by rw [hcomb]; rfl)
    have hvx : x₀ = v := Set.mem_singleton_iff.mp hres.1
    rwa [← hvx]

private lemma not_mem_of_Icc (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    fam t ∉ polytopesWithFVector 2 fTarget := by
  intro hmem
  let S : Finset (Fin 2 → ℝ) := {![0, 0], ![1, 0], ![0, 1]}
  have hconv : convexHull ℝ (Set.range (fam t)) = convexHull ℝ (S : Set (Fin 2 → ℝ)) := by
    apply le_antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact subset_convexHull ℝ _ (by simp [fam, S])
      · exact subset_convexHull ℝ _ (by simp [fam, S])
      · exact subset_convexHull ℝ _ (by simp [fam, S])
      · have h0 : (![0, 0] : Fin 2 → ℝ) ∈ convexHull ℝ (S : Set (Fin 2 → ℝ)) :=
          subset_convexHull ℝ _ (by simp [S])
        have h1 : (![1, 0] : Fin 2 → ℝ) ∈ convexHull ℝ (S : Set (Fin 2 → ℝ)) :=
          subset_convexHull ℝ _ (by simp [S])
        have h2 : (![0, 1] : Fin 2 → ℝ) ∈ convexHull ℝ (S : Set (Fin 2 → ℝ)) :=
          subset_convexHull ℝ _ (by simp [S])
        have h12 : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ convexHull ℝ (S : Set (Fin 2 → ℝ)) := by
          have := (convex_convexHull ℝ (S : Set (Fin 2 → ℝ))) h1 h2
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          convert this using 1
          ext k; fin_cases k <;> simp
        have := (convex_convexHull ℝ (S : Set (Fin 2 → ℝ))) h0 h12
          (by linarith : (0 : ℝ) ≤ 1 - 2 * t) (by linarith : (0 : ℝ) ≤ 2 * t) (by ring)
        convert this using 1
        ext k; fin_cases k <;> simp [fam] <;> ring
    · apply convexHull_mono
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, S] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hsub : {F : Set (Fin 2 → ℝ) |
        IsFace F (convexHull ℝ (S : Set (Fin 2 → ℝ))) ∧
        Module.finrank ℝ (vectorSpan ℝ F) = 0} ⊆
      ((S.image (fun x => ({x} : Set (Fin 2 → ℝ))) : Finset (Set (Fin 2 → ℝ))) :
        Set (Set (Fin 2 → ℝ))) := by
    rintro F ⟨hF, hdim⟩
    have hsub1 : F.Subsingleton := (finrank_vectorSpan_eq_zero_iff_subsingleton F).mp hdim
    rcases hF.1 with ⟨v, hv⟩
    have hFeq : F = {v} := hsub1.eq_singleton_of_mem hv
    rw [hFeq] at hF ⊢
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (extreme_mem_of_convexHull_finset S hF))
  have hcard_le : fVector (convexHull ℝ (S : Set (Fin 2 → ℝ))) 0 ≤ 3 := by
    have h1 : fVector (convexHull ℝ (S : Set (Fin 2 → ℝ))) 0 ≤
        (S.image (fun x => ({x} : Set (Fin 2 → ℝ)))).card := by
      unfold fVector
      calc Set.ncard {F : Set (Fin 2 → ℝ) |
              IsFace F (convexHull ℝ (S : Set (Fin 2 → ℝ))) ∧
              Module.finrank ℝ (vectorSpan ℝ F) = 0}
          ≤ Set.ncard ((S.image (fun x => ({x} : Set (Fin 2 → ℝ))) : Finset _) :
              Set (Set (Fin 2 → ℝ))) :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = (S.image (fun x => ({x} : Set (Fin 2 → ℝ)))).card := Set.ncard_coe_finset _
    have h2 : (S.image (fun x => ({x} : Set (Fin 2 → ℝ)))).card ≤ S.card :=
      Finset.card_image_le
    have h3 : S.card ≤ 3 := by
      dsimp only [S]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
    omega
  have h4 : fVector (convexHull ℝ (Set.range (fam t))) 0 = 4 := by
    have := congrFun hmem 0
    simpa [fTarget] using this
  rw [hconv] at h4
  omega

-- ========== Part C: t ≥ 1 gives fVector = ![4, 4, 1] ==========

private def ell0 (p : Fin 2 → ℝ) : ℝ := p 1
private def ell1 (p : Fin 2 → ℝ) : ℝ := p 0
private def ell2 (t : ℝ) (p : Fin 2 → ℝ) : ℝ := t - t * p 0 + (t - 1) * p 1
private def ell3 (t : ℝ) (p : Fin 2 → ℝ) : ℝ := t + (t - 1) * p 0 - t * p 1

private def Qset (t : ℝ) : Set (Fin 2 → ℝ) :=
  {p | 0 ≤ ell0 p ∧ 0 ≤ ell1 p ∧ 0 ≤ ell2 t p ∧ 0 ≤ ell3 t p}

private lemma ell0_comb (a b : Fin 2 → ℝ) (s : ℝ) :
    ell0 ((1 - s) • a + s • b) = (1 - s) * ell0 a + s * ell0 b := by
  simp [ell0]

private lemma ell1_comb (a b : Fin 2 → ℝ) (s : ℝ) :
    ell1 ((1 - s) • a + s • b) = (1 - s) * ell1 a + s * ell1 b := by
  simp [ell1]

private lemma ell2_comb (t : ℝ) (a b : Fin 2 → ℝ) (s : ℝ) :
    ell2 t ((1 - s) • a + s • b) = (1 - s) * ell2 t a + s * ell2 t b := by
  simp only [ell2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma ell3_comb (t : ℝ) (a b : Fin 2 → ℝ) (s : ℝ) :
    ell3 t ((1 - s) • a + s • b) = (1 - s) * ell3 t a + s * ell3 t b := by
  simp only [ell3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma convex_Qset (t : ℝ) : Convex ℝ (Qset t) := by
  intro a ha b hb u v hu hv huv
  have hu' : u = 1 - v := by linarith
  subst hu'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ell0_comb]; nlinarith [ha.1, hb.1]
  · rw [ell1_comb]; nlinarith [ha.2.1, hb.2.1]
  · rw [ell2_comb]; nlinarith [ha.2.2.1, hb.2.2.1]
  · rw [ell3_comb]; nlinarith [ha.2.2.2, hb.2.2.2]

private lemma convexHull_fam_eq_Qset (t : ℝ) (ht : 1 ≤ t) :
    convexHull ℝ (Set.range (fam t)) = Qset t := by
  have htpos : 0 < t := by linarith
  have hv0 : (![0, 0] : Fin 2 → ℝ) ∈ convexHull ℝ (Set.range (fam t)) :=
    subset_convexHull ℝ _ ⟨0, rfl⟩
  have hv1 : (![1, 0] : Fin 2 → ℝ) ∈ convexHull ℝ (Set.range (fam t)) :=
    subset_convexHull ℝ _ ⟨1, rfl⟩
  have hv2 : (![0, 1] : Fin 2 → ℝ) ∈ convexHull ℝ (Set.range (fam t)) :=
    subset_convexHull ℝ _ ⟨2, rfl⟩
  have hv3 : (![t, t] : Fin 2 → ℝ) ∈ convexHull ℝ (Set.range (fam t)) :=
    subset_convexHull ℝ _ ⟨3, rfl⟩
  apply le_antisymm
  · apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · simp [fam, Qset, ell0, ell1, ell2, ell3]; linarith
      · simp [fam, Qset, ell0, ell1, ell2, ell3]; linarith
      · simp [fam, Qset, ell0, ell1, ell2, ell3]; linarith
      · refine ⟨by simp [fam, ell0]; linarith, by simp [fam, ell1]; linarith,
          by simp [fam, ell2]; ring_nf; linarith, by simp [fam, ell3]; ring_nf; linarith⟩
    · exact convex_Qset t
  · intro p hp
    rcases hp with ⟨h0, h1, h2, h3⟩
    simp only [ell0, ell1, ell2, ell3] at h0 h1 h2 h3
    by_cases hxy : p 1 ≤ p 0
    · let c3 : ℝ := p 1 / t
      let c1 : ℝ := p 0 - p 1
      let c0 : ℝ := (t - t * p 0 + (t - 1) * p 1) / t
      have hc3 : 0 ≤ c3 := div_nonneg h0 htpos.le
      have hc1 : 0 ≤ c1 := by linarith
      have hc0 : 0 ≤ c0 := div_nonneg h2 htpos.le
      have hsum : c0 + c1 + c3 = 1 := by
        dsimp only [c0, c1, c3]; field_simp; ring
      have hp_eq : p = c0 • (![0, 0] : Fin 2 → ℝ) + c1 • (![1, 0] : Fin 2 → ℝ) +
          c3 • (![t, t] : Fin 2 → ℝ) := by
        ext k
        fin_cases k
        · simp [c0, c1, c3]; field_simp; ring
        · simp [c0, c1, c3]; field_simp
      rw [hp_eq]
      by_cases hc13 : c1 + c3 = 0
      · have hc10 : c1 = 0 := by linarith
        have hc30 : c3 = 0 := by linarith
        have hc01 : c0 = 1 := by linarith
        simpa [hc10, hc30, hc01] using hv0
      · have hc13pos : 0 < c1 + c3 := lt_of_le_of_ne (by linarith) (Ne.symm hc13)
        have hmid : (c1 / (c1 + c3)) • (![1, 0] : Fin 2 → ℝ) +
            (c3 / (c1 + c3)) • (![t, t] : Fin 2 → ℝ) ∈ convexHull ℝ (Set.range (fam t)) := by
          exact (convex_convexHull ℝ _) hv1 hv3 (div_nonneg hc1 hc13pos.le)
            (div_nonneg hc3 hc13pos.le) (by field_simp)
        have := (convex_convexHull ℝ _) hv0 hmid hc0 hc13pos.le (by linarith)
        convert this using 1
        ext k; fin_cases k <;> (simp; field_simp)
    · push Not at hxy
      let c3 : ℝ := p 0 / t
      let c2 : ℝ := p 1 - p 0
      let c0 : ℝ := (t + (t - 1) * p 0 - t * p 1) / t
      have hc3 : 0 ≤ c3 := div_nonneg h1 htpos.le
      have hc2 : 0 ≤ c2 := by linarith
      have hc0 : 0 ≤ c0 := div_nonneg h3 htpos.le
      have hsum : c0 + c2 + c3 = 1 := by
        dsimp only [c0, c2, c3]; field_simp; ring
      have hp_eq : p = c0 • (![0, 0] : Fin 2 → ℝ) + c2 • (![0, 1] : Fin 2 → ℝ) +
          c3 • (![t, t] : Fin 2 → ℝ) := by
        ext k
        fin_cases k
        · simp [c0, c2, c3]; field_simp
        · simp [c0, c2, c3]; field_simp; ring
      rw [hp_eq]
      by_cases hc23 : c2 + c3 = 0
      · have hc20 : c2 = 0 := by linarith
        have hc30 : c3 = 0 := by linarith
        have hc01 : c0 = 1 := by linarith
        simpa [hc20, hc30, hc01] using hv0
      · have hc23pos : 0 < c2 + c3 := lt_of_le_of_ne (by linarith) (Ne.symm hc23)
        have hmid : (c2 / (c2 + c3)) • (![0, 1] : Fin 2 → ℝ) +
            (c3 / (c2 + c3)) • (![t, t] : Fin 2 → ℝ) ∈ convexHull ℝ (Set.range (fam t)) := by
          exact (convex_convexHull ℝ _) hv2 hv3 (div_nonneg hc2 hc23pos.le)
            (div_nonneg hc3 hc23pos.le) (by field_simp)
        have := (convex_convexHull ℝ _) hv0 hmid hc0 hc23pos.le (by linarith)
        convert this using 1
        ext k; fin_cases k <;> (simp; field_simp)

private lemma isFace_zero_locus {P : Set (Fin 2 → ℝ)} (hP : Convex ℝ P)
    (ℓ : (Fin 2 → ℝ) → ℝ)
    (haff : ∀ a b s, ℓ ((1 - s) • a + s • b) = (1 - s) * ℓ a + s * ℓ b)
    (hnonneg : ∀ p ∈ P, 0 ≤ ℓ p)
    (hne : {p ∈ P | ℓ p = 0}.Nonempty) :
    IsFace {p ∈ P | ℓ p = 0} P := by
  refine ⟨hne, ?_, fun p hp => hp.1, ?_⟩
  · intro a ha b hb u v hu hv huv
    have hu' : u = 1 - v := by linarith
    subst hu'
    refine ⟨hP ha.1 hb.1 hu hv huv, ?_⟩
    rw [haff, ha.2, hb.2]
    ring
  · intro x hx y hy s hs0 hs1 hmem
    have hcomb := hmem.2
    rw [haff] at hcomb
    have h1 : 0 ≤ (1 - s) * ℓ x := mul_nonneg (by linarith) (hnonneg x hx)
    have h2 : 0 ≤ s * ℓ y := mul_nonneg hs0.le (hnonneg y hy)
    have hx0 : ℓ x = 0 := by nlinarith
    have hy0 : ℓ y = 0 := by nlinarith
    exact ⟨⟨hx, hx0⟩, ⟨hy, hy0⟩⟩

private lemma isFace_inter {P F₁ F₂ : Set (Fin 2 → ℝ)}
    (h1 : IsFace F₁ P) (h2 : IsFace F₂ P) (hne : (F₁ ∩ F₂).Nonempty) :
    IsFace (F₁ ∩ F₂) P := by
  refine ⟨hne, h1.2.1.inter h2.2.1, fun x hx => h1.2.2.1 hx.1, ?_⟩
  intro x hx y hy s hs0 hs1 hmem
  have r1 := h1.2.2.2 x hx y hy s hs0 hs1 hmem.1
  have r2 := h2.2.2.2 x hx y hy s hs0 hs1 hmem.2
  exact ⟨⟨r1.1, r2.1⟩, ⟨r1.2, r2.2⟩⟩

private lemma isFace_self {P : Set (Fin 2 → ℝ)} (hP : Convex ℝ P) (hne : P.Nonempty) :
    IsFace P P :=
  ⟨hne, hP, Set.Subset.rfl, fun _ hx _ hy _ _ _ _ => ⟨hx, hy⟩⟩

private lemma edge0_eq (t : ℝ) (ht : 1 ≤ t) :
    {p ∈ Qset t | ell0 p = 0} = segment ℝ (![0, 0] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ) := by
  ext p
  simp only [Set.mem_ofPred_eq, Qset, ell0, ell1, ell2, ell3, segment_eq_image]
  constructor
  · rintro ⟨⟨_, hx0, h2, _⟩, hy0⟩
    refine ⟨p 0, ⟨hx0, by nlinarith⟩, ?_⟩
    ext k; fin_cases k <;> simp [hy0]
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨⟨by simp, by simp [hs0], ?_, ?_⟩, by simp⟩
    · simp; nlinarith
    · simp; nlinarith

private lemma edge1_eq (t : ℝ) (ht : 1 ≤ t) :
    {p ∈ Qset t | ell1 p = 0} = segment ℝ (![0, 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) := by
  ext p
  simp only [Set.mem_ofPred_eq, Qset, ell0, ell1, ell2, ell3, segment_eq_image]
  constructor
  · rintro ⟨⟨hy0, _, _, h3⟩, hx0⟩
    refine ⟨p 1, ⟨hy0, by nlinarith⟩, ?_⟩
    ext k; fin_cases k <;> simp [hx0]
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨⟨by simp [hs0], by simp, ?_, ?_⟩, by simp⟩
    · simp; nlinarith
    · simp; nlinarith

private lemma edge2_eq (t : ℝ) (ht : 1 ≤ t) :
    {p ∈ Qset t | ell2 t p = 0} = segment ℝ (![1, 0] : Fin 2 → ℝ) (![t, t] : Fin 2 → ℝ) := by
  ext p
  simp only [Set.mem_ofPred_eq, Qset, ell0, ell1, ell2, ell3, segment_eq_image]
  constructor
  · rintro ⟨⟨hy0, _, _, h3⟩, h20⟩
    have htpos : 0 < t := by linarith
    refine ⟨p 1 / t, ⟨div_nonneg hy0 htpos.le, ?_⟩, ?_⟩
    · rw [div_le_one htpos]; nlinarith
    · ext k
      fin_cases k
      · simp
        have hpx : t * p 0 = t + (t - 1) * p 1 := by linarith
        field_simp
        linarith
      · simp
        field_simp
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨⟨by simp; nlinarith, by simp; nlinarith, ?_, ?_⟩, ?_⟩
    · simp; ring_nf; linarith
    · simp; nlinarith
    · simp; ring

private lemma edge3_eq (t : ℝ) (ht : 1 ≤ t) :
    {p ∈ Qset t | ell3 t p = 0} = segment ℝ (![0, 1] : Fin 2 → ℝ) (![t, t] : Fin 2 → ℝ) := by
  ext p
  simp only [Set.mem_ofPred_eq, Qset, ell0, ell1, ell2, ell3, segment_eq_image]
  constructor
  · rintro ⟨⟨_, hx0, h2, _⟩, h30⟩
    have htpos : 0 < t := by linarith
    refine ⟨p 0 / t, ⟨div_nonneg hx0 htpos.le, ?_⟩, ?_⟩
    · rw [div_le_one htpos]; nlinarith
    · ext k
      fin_cases k
      · simp; field_simp
      · simp
        have hpy : t * p 1 = t + (t - 1) * p 0 := by linarith
        field_simp
        linarith
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨⟨by simp; nlinarith, by simp; nlinarith, ?_, ?_⟩, ?_⟩
    · simp; nlinarith
    · simp; ring_nf; linarith
    · simp; ring

private lemma face_subset_segment_cases {P : Set (Fin 2 → ℝ)} {F : Set (Fin 2 → ℝ)}
    {a b : Fin 2 → ℝ} (hab : a ≠ b) (hF : IsFace F P) (hsub : F ⊆ segment ℝ a b)
    (ha : a ∈ P) (hb : b ∈ P) :
    F = {a} ∨ F = {b} ∨ F = segment ℝ a b := by
  by_cases hex : ∃ p ∈ F, p ≠ a ∧ p ≠ b
  · right; right
    rcases hex with ⟨p, hpF, hpa, hpb⟩
    have hpseg := hsub hpF
    rw [segment_eq_image] at hpseg
    rcases hpseg with ⟨s, ⟨hs0, hs1⟩, hsp⟩
    have hs0' : 0 < s := by
      rcases hs0.lt_or_eq with h | h
      · exact h
      · exfalso; apply hpa; rw [← hsp, ← h]; simp
    have hs1' : s < 1 := by
      rcases hs1.lt_or_eq with h | h
      · exact h
      · exfalso; apply hpb; rw [← hsp, h]; simp
    dsimp only at hsp
    have habF := hF.2.2.2 a ha b hb s hs0' hs1' (by rwa [hsp])
    apply le_antisymm hsub
    exact hF.2.1.segment_subset habF.1 habF.2
  · push Not at hex
    have hFsub : F ⊆ {a, b} := by
      intro p hp
      by_cases hpa : p = a
      · exact Or.inl hpa
      · exact Or.inr (hex p hp hpa)
    rcases hF.1 with ⟨p, hp⟩
    by_cases haF : a ∈ F
    · by_cases hbF : b ∈ F
      · exfalso
        have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ F :=
          hF.2.1 haF hbF (by norm_num) (by norm_num) (by norm_num)
        rcases hFsub hmid with hma | hmb
        · apply hab
          have : (1 / 2 : ℝ) • (b - a) = 0 := by
            rw [smul_sub]
            have : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b - (1 / 2 : ℝ) • a - (1 / 2 : ℝ) • a = 0 := by
              rw [hma]; ext k; simp; ring
            ext k
            have hk := congrFun this k
            simp at hk ⊢
            linarith
          have := (smul_eq_zero.mp this).resolve_left (by norm_num)
          exact (sub_eq_zero.mp this).symm
        · apply hab
          have : (1 / 2 : ℝ) • (a - b) = 0 := by
            rw [smul_sub]
            have : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b - (1 / 2 : ℝ) • b - (1 / 2 : ℝ) • b = 0 := by
              rw [hmb]; ext k; simp; ring
            ext k
            have hk := congrFun this k
            simp at hk ⊢
            linarith
          have := (smul_eq_zero.mp this).resolve_left (by norm_num)
          exact sub_eq_zero.mp this
      · left
        ext x
        exact ⟨fun hx => (hFsub hx).resolve_right (fun h => hbF (h ▸ hx)), fun h => h ▸ haF⟩
    · right; left
      have hbF : b ∈ F := by
        rcases hFsub hp with rfl | rfl
        · exact absurd hp haF
        · exact hp
      ext x
      exact ⟨fun hx => (hFsub hx).resolve_left (fun h => haF (h ▸ hx)), fun h => h ▸ hbF⟩

private lemma finrank_vectorSpan_segment {a b : Fin 2 → ℝ} (hab : a ≠ b) :
    Module.finrank ℝ (vectorSpan ℝ (segment ℝ a b)) = 1 := by
  have hspan : vectorSpan ℝ (segment ℝ a b) = Submodule.span ℝ {b - a} := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨x, hx, y, hy, rfl⟩
      rw [segment_eq_image] at hx hy
      rcases hx with ⟨s, _, rfl⟩
      rcases hy with ⟨u, _, rfl⟩
      have hdiff : ((1 - s) • a + s • b) - ((1 - u) • a + u • b) = (s - u) • (b - a) := by
        ext k; simp; ring
      dsimp only
      rw [vsub_eq_sub, hdiff]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact vsub_mem_vectorSpan ℝ (right_mem_segment ℝ a b) (left_mem_segment ℝ a b)
  rw [hspan]
  exact finrank_span_singleton (sub_ne_zero.mpr hab.symm)

private lemma finrank_vectorSpan_singleton (v : Fin 2 → ℝ) :
    Module.finrank ℝ (vectorSpan ℝ ({v} : Set (Fin 2 → ℝ))) = 0 := by
  rw [vectorSpan_singleton, finrank_bot]

private lemma finrank_vectorSpan_Qset (t : ℝ) (ht : 1 ≤ t) :
    Module.finrank ℝ (vectorSpan ℝ (Qset t)) = 2 := by
  have h0 : (![0, 0] : Fin 2 → ℝ) ∈ Qset t := by
    simp [Qset, ell0, ell1, ell2, ell3]; linarith
  have h1 : (![1, 0] : Fin 2 → ℝ) ∈ Qset t := by
    simp [Qset, ell0, ell1, ell2, ell3]; linarith
  have h2 : (![0, 1] : Fin 2 → ℝ) ∈ Qset t := by
    simp [Qset, ell0, ell1, ell2, ell3]; linarith
  have htop : vectorSpan ℝ (Qset t) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have he1 : (![1, 0] : Fin 2 → ℝ) ∈ vectorSpan ℝ (Qset t) := by
      have h := vsub_mem_vectorSpan ℝ h1 h0
      have heq : (![1, 0] : Fin 2 → ℝ) -ᵥ (![0, 0] : Fin 2 → ℝ) = ![1, 0] := by
        ext k; fin_cases k <;> simp
      rwa [heq] at h
    have he2 : (![0, 1] : Fin 2 → ℝ) ∈ vectorSpan ℝ (Qset t) := by
      have h := vsub_mem_vectorSpan ℝ h2 h0
      have heq : (![0, 1] : Fin 2 → ℝ) -ᵥ (![0, 0] : Fin 2 → ℝ) = ![0, 1] := by
        ext k; fin_cases k <;> simp
      rwa [heq] at h
    have hv : v = v 0 • (![1, 0] : Fin 2 → ℝ) + v 1 • (![0, 1] : Fin 2 → ℝ) := by
      ext k; fin_cases k <;> simp
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ he1) (Submodule.smul_mem _ _ he2)
  rw [htop, finrank_top, Module.finrank_fin_fun]

private lemma classify_faces_Qset (t : ℝ) (ht : 1 ≤ t) (F : Set (Fin 2 → ℝ))
    (hF : IsFace F (Qset t)) :
    F = {![0, 0]} ∨ F = {![1, 0]} ∨ F = {![0, 1]} ∨ F = {![t, t]} ∨
    F = segment ℝ ![0, 0] ![1, 0] ∨ F = segment ℝ ![0, 0] ![0, 1] ∨
    F = segment ℝ ![1, 0] ![t, t] ∨ F = segment ℝ ![0, 1] ![t, t] ∨
    F = Qset t := by
  have hv0 : (![0, 0] : Fin 2 → ℝ) ∈ Qset t := by simp [Qset, ell0, ell1, ell2, ell3]; linarith
  have hv1 : (![1, 0] : Fin 2 → ℝ) ∈ Qset t := by simp [Qset, ell0, ell1, ell2, ell3]; linarith
  have hv2 : (![0, 1] : Fin 2 → ℝ) ∈ Qset t := by simp [Qset, ell0, ell1, ell2, ell3]; linarith
  have hv3 : (![t, t] : Fin 2 → ℝ) ∈ Qset t := by
    refine ⟨by simp [ell0]; linarith, by simp [ell1]; linarith,
      by simp [ell2]; ring_nf; linarith, by simp [ell3]; ring_nf; linarith⟩
  by_cases hint : ∃ p ∈ F, 0 < ell0 p ∧ 0 < ell1 p ∧ 0 < ell2 t p ∧ 0 < ell3 t p
  · rcases hint with ⟨p, hpF, h0, h1, h2, h3⟩
    right; right; right; right; right; right; right; right
    apply le_antisymm hF.2.2.1
    intro q hq
    let m : ℝ := min (min (ell0 p) (ell1 p)) (min (ell2 t p) (ell3 t p))
    have hm : 0 < m := lt_min (lt_min h0 h1) (lt_min h2 h3)
    let M : ℝ := 1 + |ell0 p - ell0 q| + |ell1 p - ell1 q| +
      |ell2 t p - ell2 t q| + |ell3 t p - ell3 t q|
    have hM : 0 < M := by
      have := abs_nonneg (ell0 p - ell0 q)
      have := abs_nonneg (ell1 p - ell1 q)
      have := abs_nonneg (ell2 t p - ell2 t q)
      have := abs_nonneg (ell3 t p - ell3 t q)
      linarith
    let δ : ℝ := m / M
    have hδ : 0 < δ := div_pos hm hM
    let r : Fin 2 → ℝ := p + δ • (p - q)
    have hδ_le0 : δ * |ell0 p - ell0 q| ≤ ell0 p := by
      have h1' : m ≤ ell0 p := le_trans (min_le_left _ _) (min_le_left _ _)
      have h2' : |ell0 p - ell0 q| ≤ M := by
        have := abs_nonneg (ell1 p - ell1 q)
        have := abs_nonneg (ell2 t p - ell2 t q)
        have := abs_nonneg (ell3 t p - ell3 t q)
        linarith
      calc δ * |ell0 p - ell0 q| ≤ (m / M) * M :=
            mul_le_mul_of_nonneg_left h2' hδ.le
        _ = m := div_mul_cancel₀ m hM.ne'
        _ ≤ ell0 p := h1'
    have hδ_le1 : δ * |ell1 p - ell1 q| ≤ ell1 p := by
      have h1' : m ≤ ell1 p := le_trans (min_le_left _ _) (min_le_right _ _)
      have h2' : |ell1 p - ell1 q| ≤ M := by
        have := abs_nonneg (ell0 p - ell0 q)
        have := abs_nonneg (ell2 t p - ell2 t q)
        have := abs_nonneg (ell3 t p - ell3 t q)
        linarith
      calc δ * |ell1 p - ell1 q| ≤ (m / M) * M :=
            mul_le_mul_of_nonneg_left h2' hδ.le
        _ = m := div_mul_cancel₀ m hM.ne'
        _ ≤ ell1 p := h1'
    have hδ_le2 : δ * |ell2 t p - ell2 t q| ≤ ell2 t p := by
      have h1' : m ≤ ell2 t p := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2' : |ell2 t p - ell2 t q| ≤ M := by
        have := abs_nonneg (ell0 p - ell0 q)
        have := abs_nonneg (ell1 p - ell1 q)
        have := abs_nonneg (ell3 t p - ell3 t q)
        linarith
      calc δ * |ell2 t p - ell2 t q| ≤ (m / M) * M :=
            mul_le_mul_of_nonneg_left h2' hδ.le
        _ = m := div_mul_cancel₀ m hM.ne'
        _ ≤ ell2 t p := h1'
    have hδ_le3 : δ * |ell3 t p - ell3 t q| ≤ ell3 t p := by
      have h1' : m ≤ ell3 t p := le_trans (min_le_right _ _) (min_le_right _ _)
      have h2' : |ell3 t p - ell3 t q| ≤ M := by
        have := abs_nonneg (ell0 p - ell0 q)
        have := abs_nonneg (ell1 p - ell1 q)
        have := abs_nonneg (ell2 t p - ell2 t q)
        linarith
      calc δ * |ell3 t p - ell3 t q| ≤ (m / M) * M :=
            mul_le_mul_of_nonneg_left h2' hδ.le
        _ = m := div_mul_cancel₀ m hM.ne'
        _ ≤ ell3 t p := h1'
    have hrQ : r ∈ Qset t := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hval : ell0 r = ell0 p + δ * (ell0 p - ell0 q) := by
          simp [r, ell0]
        rw [hval]
        nlinarith [neg_abs_le (ell0 p - ell0 q)]
      · have hval : ell1 r = ell1 p + δ * (ell1 p - ell1 q) := by
          simp [r, ell1]
        rw [hval]
        nlinarith [neg_abs_le (ell1 p - ell1 q)]
      · have hval : ell2 t r = ell2 t p + δ * (ell2 t p - ell2 t q) := by
          simp [r, ell2]; ring
        rw [hval]
        nlinarith [neg_abs_le (ell2 t p - ell2 t q)]
      · have hval : ell3 t r = ell3 t p + δ * (ell3 t p - ell3 t q) := by
          simp [r, ell3]; ring
        rw [hval]
        nlinarith [neg_abs_le (ell3 t p - ell3 t q)]
    let s : ℝ := 1 / (1 + δ)
    have hs0 : 0 < s := by positivity
    have hs1 : s < 1 := by
      dsimp only [s]
      rw [div_lt_one (by linarith)]
      linarith
    have hcomb : (1 - s) • q + s • r = p := by
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, r, s]
      have hden : (1 + δ : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    exact (hF.2.2.2 q hq r hrQ s hs0 hs1 (by rwa [hcomb])).1
  · have hzero : (∀ p ∈ F, ell0 p = 0) ∨ (∀ p ∈ F, ell1 p = 0) ∨
        (∀ p ∈ F, ell2 t p = 0) ∨ (∀ p ∈ F, ell3 t p = 0) := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨⟨p0, hp0, h0ne⟩, ⟨p1, hp1, h1ne⟩, ⟨p2, hp2, h2ne⟩, ⟨p3, hp3, h3ne⟩⟩
      have h0pos : 0 < ell0 p0 := lt_of_le_of_ne (hF.2.2.1 hp0).1 (Ne.symm h0ne)
      have h1pos : 0 < ell1 p1 := lt_of_le_of_ne (hF.2.2.1 hp1).2.1 (Ne.symm h1ne)
      have h2pos : 0 < ell2 t p2 := lt_of_le_of_ne (hF.2.2.1 hp2).2.2.1 (Ne.symm h2ne)
      have h3pos : 0 < ell3 t p3 := lt_of_le_of_ne (hF.2.2.1 hp3).2.2.2 (Ne.symm h3ne)
      let m01 := (1 / 2 : ℝ) • p0 + (1 / 2 : ℝ) • p1
      let m23 := (1 / 2 : ℝ) • p2 + (1 / 2 : ℝ) • p3
      let m := (1 / 2 : ℝ) • m01 + (1 / 2 : ℝ) • m23
      have hm01 : m01 ∈ F := hF.2.1 hp0 hp1 (by norm_num) (by norm_num) (by norm_num)
      have hm23 : m23 ∈ F := hF.2.1 hp2 hp3 (by norm_num) (by norm_num) (by norm_num)
      have hmF : m ∈ F := hF.2.1 hm01 hm23 (by norm_num) (by norm_num) (by norm_num)
      apply hint
      refine ⟨m, hmF, ?_, ?_, ?_, ?_⟩
      · have hq0 := (hF.2.2.1 hp0).1; have hq1 := (hF.2.2.1 hp1).1
        have hq2 := (hF.2.2.1 hp2).1; have hq3 := (hF.2.2.1 hp3).1
        simp only [m, m01, m23, ell0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
        linarith
      · have hq0 := (hF.2.2.1 hp0).2.1; have hq1 := (hF.2.2.1 hp1).2.1
        have hq2 := (hF.2.2.1 hp2).2.1; have hq3 := (hF.2.2.1 hp3).2.1
        simp only [m, m01, m23, ell1, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
        linarith
      · have hq0 := (hF.2.2.1 hp0).2.2.1; have hq1 := (hF.2.2.1 hp1).2.2.1
        have hq2 := (hF.2.2.1 hp2).2.2.1; have hq3 := (hF.2.2.1 hp3).2.2.1
        simp only [m, m01, m23, ell2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
        linarith
      · have hq0 := (hF.2.2.1 hp0).2.2.2; have hq1 := (hF.2.2.1 hp1).2.2.2
        have hq2 := (hF.2.2.1 hp2).2.2.2; have hq3 := (hF.2.2.1 hp3).2.2.2
        simp only [m, m01, m23, ell3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
        linarith
    rcases hzero with h0 | h1 | h2 | h3
    · have hsub : F ⊆ segment ℝ (![0, 0] : Fin 2 → ℝ) (![1, 0] : Fin 2 → ℝ) := by
        rw [← edge0_eq t ht]; exact fun p hp => ⟨hF.2.2.1 hp, h0 p hp⟩
      have hne : (![0, 0] : Fin 2 → ℝ) ≠ ![1, 0] := fun h => by
        have := congrFun h 0; simp at this
      rcases face_subset_segment_cases hne hF hsub hv0 hv1 with rfl | rfl | rfl <;> tauto
    · have hsub : F ⊆ segment ℝ (![0, 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) := by
        rw [← edge1_eq t ht]; exact fun p hp => ⟨hF.2.2.1 hp, h1 p hp⟩
      have hne : (![0, 0] : Fin 2 → ℝ) ≠ ![0, 1] := fun h => by
        have := congrFun h 1; simp at this
      rcases face_subset_segment_cases hne hF hsub hv0 hv2 with rfl | rfl | rfl <;> tauto
    · have hsub : F ⊆ segment ℝ (![1, 0] : Fin 2 → ℝ) (![t, t] : Fin 2 → ℝ) := by
        rw [← edge2_eq t ht]; exact fun p hp => ⟨hF.2.2.1 hp, h2 p hp⟩
      have hne : (![1, 0] : Fin 2 → ℝ) ≠ ![t, t] := fun h => by
        have := congrFun h 1; simp at this; linarith
      rcases face_subset_segment_cases hne hF hsub hv1 hv3 with rfl | rfl | rfl <;> tauto
    · have hsub : F ⊆ segment ℝ (![0, 1] : Fin 2 → ℝ) (![t, t] : Fin 2 → ℝ) := by
        rw [← edge3_eq t ht]; exact fun p hp => ⟨hF.2.2.1 hp, h3 p hp⟩
      have hne : (![0, 1] : Fin 2 → ℝ) ≠ ![t, t] := fun h => by
        have := congrFun h 0; simp at this; linarith
      rcases face_subset_segment_cases hne hF hsub hv2 hv3 with rfl | rfl | rfl <;> tauto

private lemma mem_of_one_le (t : ℝ) (ht : 1 ≤ t) :
    fam t ∈ polytopesWithFVector 2 fTarget := by
  change fVector (convexHull ℝ (Set.range (fam t))) = fTarget
  rw [convexHull_fam_eq_Qset t ht]
  have hv0 : (![0, 0] : Fin 2 → ℝ) ∈ Qset t := by simp [Qset, ell0, ell1, ell2, ell3]; linarith
  have hv1 : (![1, 0] : Fin 2 → ℝ) ∈ Qset t := by simp [Qset, ell0, ell1, ell2, ell3]; linarith
  have hv2 : (![0, 1] : Fin 2 → ℝ) ∈ Qset t := by simp [Qset, ell0, ell1, ell2, ell3]; linarith
  have hv3 : (![t, t] : Fin 2 → ℝ) ∈ Qset t := by
    refine ⟨by simp [ell0]; linarith, by simp [ell1]; linarith,
      by simp [ell2]; ring_nf; linarith, by simp [ell3]; ring_nf; linarith⟩
  have hE0 : IsFace (segment ℝ (![0, 0] : Fin 2 → ℝ) ![1, 0]) (Qset t) := by
    rw [← edge0_eq t ht]
    exact isFace_zero_locus (convex_Qset t) ell0 ell0_comb (fun _ hp => hp.1) ⟨_, hv0, rfl⟩
  have hE1 : IsFace (segment ℝ (![0, 0] : Fin 2 → ℝ) ![0, 1]) (Qset t) := by
    rw [← edge1_eq t ht]
    exact isFace_zero_locus (convex_Qset t) ell1 ell1_comb (fun _ hp => hp.2.1) ⟨_, hv0, rfl⟩
  have hE2 : IsFace (segment ℝ (![1, 0] : Fin 2 → ℝ) ![t, t]) (Qset t) := by
    rw [← edge2_eq t ht]
    exact isFace_zero_locus (convex_Qset t) (ell2 t) (ell2_comb t) (fun _ hp => hp.2.2.1)
      ⟨_, hv1, by simp [ell2]⟩
  have hE3 : IsFace (segment ℝ (![0, 1] : Fin 2 → ℝ) ![t, t]) (Qset t) := by
    rw [← edge3_eq t ht]
    exact isFace_zero_locus (convex_Qset t) (ell3 t) (ell3_comb t) (fun _ hp => hp.2.2.2)
      ⟨_, hv2, by simp [ell3]⟩
  have hV0 : IsFace ({![0, 0]} : Set (Fin 2 → ℝ)) (Qset t) := by
    have heq : ({![0, 0]} : Set (Fin 2 → ℝ)) =
        {p ∈ Qset t | ell0 p = 0} ∩ {p ∈ Qset t | ell1 p = 0} := by
      ext p; simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, ell0, ell1]
      constructor
      · rintro rfl; exact ⟨⟨hv0, rfl⟩, ⟨hv0, rfl⟩⟩
      · rintro ⟨⟨_, hy⟩, ⟨_, hx⟩⟩; ext k; fin_cases k <;> simp [hx, hy]
    rw [heq, edge0_eq t ht, edge1_eq t ht]
    exact isFace_inter hE0 hE1 ⟨![0, 0], left_mem_segment _ _ _, left_mem_segment _ _ _⟩
  have hV1 : IsFace ({![1, 0]} : Set (Fin 2 → ℝ)) (Qset t) := by
    have heq : ({![1, 0]} : Set (Fin 2 → ℝ)) =
        {p ∈ Qset t | ell0 p = 0} ∩ {p ∈ Qset t | ell2 t p = 0} := by
      ext p; simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, ell0, ell2]
      constructor
      · rintro rfl; exact ⟨⟨hv1, rfl⟩, ⟨hv1, by simp⟩⟩
      · rintro ⟨⟨_, hy⟩, ⟨_, h2⟩⟩
        have hx : p 0 = 1 := by nlinarith
        ext k; fin_cases k <;> simp [hx, hy]
    rw [heq, edge0_eq t ht, edge2_eq t ht]
    exact isFace_inter hE0 hE2 ⟨![1, 0], right_mem_segment _ _ _, left_mem_segment _ _ _⟩
  have hV2 : IsFace ({![0, 1]} : Set (Fin 2 → ℝ)) (Qset t) := by
    have heq : ({![0, 1]} : Set (Fin 2 → ℝ)) =
        {p ∈ Qset t | ell1 p = 0} ∩ {p ∈ Qset t | ell3 t p = 0} := by
      ext p; simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, ell1, ell3]
      constructor
      · rintro rfl; exact ⟨⟨hv2, rfl⟩, ⟨hv2, by simp⟩⟩
      · rintro ⟨⟨_, hx⟩, ⟨_, h3⟩⟩
        have hy : p 1 = 1 := by nlinarith
        ext k; fin_cases k <;> simp [hx, hy]
    rw [heq, edge1_eq t ht, edge3_eq t ht]
    exact isFace_inter hE1 hE3 ⟨![0, 1], right_mem_segment _ _ _, left_mem_segment _ _ _⟩
  have hV3 : IsFace ({![t, t]} : Set (Fin 2 → ℝ)) (Qset t) := by
    have heq : ({![t, t]} : Set (Fin 2 → ℝ)) =
        {p ∈ Qset t | ell2 t p = 0} ∩ {p ∈ Qset t | ell3 t p = 0} := by
      ext p; simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, ell2, ell3]
      constructor
      · rintro rfl; exact ⟨⟨hv3, by simp; ring⟩, ⟨hv3, by simp; ring⟩⟩
      · rintro ⟨⟨_, h2⟩, ⟨_, h3⟩⟩
        have hxy : p 0 = p 1 := by nlinarith
        have hx : p 0 = t := by nlinarith
        ext k; fin_cases k <;> simp [hx, ← hxy]
    rw [heq, edge2_eq t ht, edge3_eq t ht]
    exact isFace_inter hE2 hE3 ⟨![t, t], right_mem_segment _ _ _, right_mem_segment _ _ _⟩
  have hQ : IsFace (Qset t) (Qset t) := isFace_self (convex_Qset t) ⟨![0, 0], hv0⟩
  have hdE0 : Module.finrank ℝ (vectorSpan ℝ (segment ℝ (![0, 0] : Fin 2 → ℝ) ![1, 0])) = 1 :=
    finrank_vectorSpan_segment (fun h => by have := congrFun h 0; simp at this)
  have hdE1 : Module.finrank ℝ (vectorSpan ℝ (segment ℝ (![0, 0] : Fin 2 → ℝ) ![0, 1])) = 1 :=
    finrank_vectorSpan_segment (fun h => by have := congrFun h 1; simp at this)
  have hdE2 : Module.finrank ℝ (vectorSpan ℝ (segment ℝ (![1, 0] : Fin 2 → ℝ) ![t, t])) = 1 :=
    finrank_vectorSpan_segment (fun h => by have := congrFun h 1; simp at this; linarith)
  have hdE3 : Module.finrank ℝ (vectorSpan ℝ (segment ℝ (![0, 1] : Fin 2 → ℝ) ![t, t])) = 1 :=
    finrank_vectorSpan_segment (fun h => by have := congrFun h 0; simp at this; linarith)
  have hdQ : Module.finrank ℝ (vectorSpan ℝ (Qset t)) = 2 := finrank_vectorSpan_Qset t ht
  ext k
  fin_cases k
  · -- k = 0
    have hset : {F : Set (Fin 2 → ℝ) | IsFace F (Qset t) ∧
          Module.finrank ℝ (vectorSpan ℝ F) = 0} =
        ({{![0, 0]}, {![1, 0]}, {![0, 1]}, {![t, t]}} : Set (Set (Fin 2 → ℝ))) := by
      ext F
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hF, hd⟩
        rcases classify_faces_Qset t ht F hF with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · rw [hdE0] at hd; omega
        · rw [hdE1] at hd; omega
        · rw [hdE2] at hd; omega
        · rw [hdE3] at hd; omega
        · rw [hdQ] at hd; omega
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨hV0, finrank_vectorSpan_singleton _⟩
        · exact ⟨hV1, finrank_vectorSpan_singleton _⟩
        · exact ⟨hV2, finrank_vectorSpan_singleton _⟩
        · exact ⟨hV3, finrank_vectorSpan_singleton _⟩
    simp only [fVector, Fin.zero_eta, fTarget, Matrix.cons_val_zero, hset]
    have n01 : ({![0, 0]} : Set (Fin 2 → ℝ)) ≠ {![1, 0]} := fun h => by
      have := Set.singleton_eq_singleton_iff.mp h; have := congrFun this 0; simp at this
    have n02 : ({![0, 0]} : Set (Fin 2 → ℝ)) ≠ {![0, 1]} := fun h => by
      have := Set.singleton_eq_singleton_iff.mp h; have := congrFun this 1; simp at this
    have n03 : ({![0, 0]} : Set (Fin 2 → ℝ)) ≠ {![t, t]} := fun h => by
      have := Set.singleton_eq_singleton_iff.mp h; have := congrFun this 0; simp at this; linarith
    have n12 : ({![1, 0]} : Set (Fin 2 → ℝ)) ≠ {![0, 1]} := fun h => by
      have := Set.singleton_eq_singleton_iff.mp h; have := congrFun this 0; simp at this
    have n13 : ({![1, 0]} : Set (Fin 2 → ℝ)) ≠ {![t, t]} := fun h => by
      have := Set.singleton_eq_singleton_iff.mp h; have := congrFun this 1; simp at this; linarith
    have n23 : ({![0, 1]} : Set (Fin 2 → ℝ)) ≠ {![t, t]} := fun h => by
      have := Set.singleton_eq_singleton_iff.mp h; have := congrFun this 0; simp at this; linarith
    rw [Set.ncard_insert_of_notMem (by simp [n01, n02, n03]),
      Set.ncard_insert_of_notMem (by simp [n12, n13]),
      Set.ncard_insert_of_notMem (by simp [n23]), Set.ncard_singleton]
  · -- k = 1
    have hset : {F : Set (Fin 2 → ℝ) | IsFace F (Qset t) ∧
          Module.finrank ℝ (vectorSpan ℝ F) = 1} =
        ({segment ℝ ![0, 0] ![1, 0], segment ℝ ![0, 0] ![0, 1],
          segment ℝ ![1, 0] ![t, t], segment ℝ ![0, 1] ![t, t]} : Set (Set (Fin 2 → ℝ))) := by
      ext F
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hF, hd⟩
        rcases classify_faces_Qset t ht F hF with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [finrank_vectorSpan_singleton] at hd; omega
        · rw [finrank_vectorSpan_singleton] at hd; omega
        · rw [finrank_vectorSpan_singleton] at hd; omega
        · rw [finrank_vectorSpan_singleton] at hd; omega
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · rw [hdQ] at hd; omega
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨hE0, hdE0⟩
        · exact ⟨hE1, hdE1⟩
        · exact ⟨hE2, hdE2⟩
        · exact ⟨hE3, hdE3⟩
    simp only [fVector, Fin.mk_one, fTarget, Matrix.cons_val_one, hset]
    have e01 : segment ℝ (![0, 0] : Fin 2 → ℝ) ![1, 0] ≠ segment ℝ ![0, 0] ![0, 1] := fun h => by
      have hm : (![1, 0] : Fin 2 → ℝ) ∈ segment ℝ ![0, 0] ![0, 1] := by
        rw [← h]; exact right_mem_segment _ _ _
      rw [← edge1_eq t ht] at hm; simp [ell1] at hm
    have e02 : segment ℝ (![0, 0] : Fin 2 → ℝ) ![1, 0] ≠ segment ℝ ![1, 0] ![t, t] := fun h => by
      have hm : (![0, 0] : Fin 2 → ℝ) ∈ segment ℝ ![1, 0] ![t, t] := by
        rw [← h]; exact left_mem_segment _ _ _
      rw [← edge2_eq t ht] at hm; simp [ell2] at hm; linarith
    have e03 : segment ℝ (![0, 0] : Fin 2 → ℝ) ![1, 0] ≠ segment ℝ ![0, 1] ![t, t] := fun h => by
      have hm : (![0, 0] : Fin 2 → ℝ) ∈ segment ℝ ![0, 1] ![t, t] := by
        rw [← h]; exact left_mem_segment _ _ _
      rw [← edge3_eq t ht] at hm; simp [ell3] at hm; linarith
    have e12 : segment ℝ (![0, 0] : Fin 2 → ℝ) ![0, 1] ≠ segment ℝ ![1, 0] ![t, t] := fun h => by
      have hm : (![0, 0] : Fin 2 → ℝ) ∈ segment ℝ ![1, 0] ![t, t] := by
        rw [← h]; exact left_mem_segment _ _ _
      rw [← edge2_eq t ht] at hm; simp [ell2] at hm; linarith
    have e13 : segment ℝ (![0, 0] : Fin 2 → ℝ) ![0, 1] ≠ segment ℝ ![0, 1] ![t, t] := fun h => by
      have hm : (![0, 0] : Fin 2 → ℝ) ∈ segment ℝ ![0, 1] ![t, t] := by
        rw [← h]; exact left_mem_segment _ _ _
      rw [← edge3_eq t ht] at hm; simp [ell3] at hm; linarith
    have e23 : segment ℝ (![1, 0] : Fin 2 → ℝ) ![t, t] ≠ segment ℝ ![0, 1] ![t, t] := fun h => by
      have hm : (![1, 0] : Fin 2 → ℝ) ∈ segment ℝ ![0, 1] ![t, t] := by
        rw [← h]; exact left_mem_segment _ _ _
      rw [← edge3_eq t ht] at hm; simp [ell3] at hm; linarith
    rw [Set.ncard_insert_of_notMem (by simp [e01, e02, e03]),
      Set.ncard_insert_of_notMem (by simp [e12, e13]),
      Set.ncard_insert_of_notMem (by simp [e23]), Set.ncard_singleton]
    rfl
  · -- k = 2
    have hset : {F : Set (Fin 2 → ℝ) | IsFace F (Qset t) ∧
          Module.finrank ℝ (vectorSpan ℝ F) = 2} = {Qset t} := by
      ext F
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hF, hd⟩
        rcases classify_faces_Qset t ht F hF with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [finrank_vectorSpan_singleton] at hd; omega
        · rw [finrank_vectorSpan_singleton] at hd; omega
        · rw [finrank_vectorSpan_singleton] at hd; omega
        · rw [finrank_vectorSpan_singleton] at hd; omega
        · rw [hdE0] at hd; omega
        · rw [hdE1] at hd; omega
        · rw [hdE2] at hd; omega
        · rw [hdE3] at hd; omega
        · rfl
      · rintro rfl
        exact ⟨hQ, hdQ⟩
    simp only [fVector, fTarget, hset, Set.ncard_singleton]
    rfl

theorem w_disproof : ¬ (∀ (n : ℕ) (f : Fin (n + 1) → ℕ),
    (polytopesWithFVector n f).Nonempty → IsZariskiConstructible (polytopesWithFVector n f)) := by
  intro H
  have hne : (polytopesWithFVector 2 fTarget).Nonempty :=
    ⟨fam 1, mem_of_one_le 1 le_rfl⟩
  have hcon : IsZariskiConstructible (polytopesWithFVector 2 fTarget) :=
    H 2 fTarget hne
  rcases preimage_zariskiConstructible (polytopesWithFVector 2 fTarget) hcon with hfin | hcofin
  · have hsub : Set.Ici (1 : ℝ) ⊆ fam ⁻¹' polytopesWithFVector 2 fTarget :=
      fun t ht => mem_of_one_le t ht
    exact Set.Ici_infinite (1 : ℝ) (hfin.subset hsub)
  · have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ (fam ⁻¹' polytopesWithFVector 2 fTarget)ᶜ :=
      fun t ht => not_mem_of_Icc t ht.1 ht.2
    exact (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1 / 2)) (hcofin.subset hsub)

end OMA.S_mo_313517

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313517.main) := OMA.S_mo_313517.w_disproof
