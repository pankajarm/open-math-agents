import OMAStatements.S_mo_235664
import Mathlib

section Helpers235664

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

lemma ad_iter235664 (D : LieDerivation K L L) (j : ℕ) (x : L) :
    ((LieAlgebra.ad K (LieDerivation K L L) D) ^ j) (LieDerivation.ad K L x) =
      LieDerivation.ad K L (D^[j] x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, LieAlgebra.ad_apply,
      LieDerivation.lie_der_ad_eq_ad_der, Function.iterate_succ_apply']

lemma central_of_ad235664 (x : L) (h : LieDerivation.ad K L x = 0) (y : L) : ⁅y, x⁆ = 0 := by
  have := congrArg (fun E : LieDerivation K L L => E y) h
  simp only [LieDerivation.zero_apply] at this
  have e : (LieDerivation.ad K L x) y = ⁅x, y⁆ := by
    rw [← LieDerivation.coeFn_coe, LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply]
  rw [e] at this
  rw [← lie_skew, this, neg_zero]

def derOf235664 (f : L →ₗ[K] K) (w : L) (hf : ∀ a b : L, f ⁅a, b⁆ = 0)
    (hw : ∀ y : L, ⁅y, w⁆ = 0) : LieDerivation K L L where
  toLinearMap := f.smulRight w
  leibniz' a b := by
    simp [hf, hw]

lemma derOf_apply235664 (f : L →ₗ[K] K) (w : L) (hf : ∀ a b : L, f ⁅a, b⁆ = 0)
    (hw : ∀ y : L, ⁅y, w⁆ = 0) (x : L) : derOf235664 f w hf hw x = f x • w := rfl

end Helpers235664

theorem OMA.solution : type_of% @OMA.S_mo_235664.main := by
  intro K L _ _ _ hfin hN
  have := hN
  -- Part 1: L is nilpotent
  have hnilL : LieRing.IsNilpotent L := by
    obtain ⟨k1, hk1⟩ := (LieModule.isNilpotent_iff K (L := LieDerivation K L L)
      (M := LieDerivation K L L)).1 hN
    have hmap := LieIdeal.map_lowerCentralSeries_le k1 (f := LieDerivation.ad K L)
    rw [hk1] at hmap
    have h0 : ∀ m ∈ LieModule.lowerCentralSeries K L L k1, LieDerivation.ad K L m = 0 := by
      intro m hm
      have := hmap (LieIdeal.mem_map hm)
      simpa using this
    refine (LieModule.isNilpotent_iff K (L := L) (M := L)).2 ⟨k1 + 1, ?_⟩
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
    intro x _ m hm
    exact central_of_ad235664 m (h0 m hm) x
  obtain ⟨k, hk⟩ := LieAlgebra.nilpotent_ad_of_nilpotent_algebra K (LieDerivation K L L)
  have cen : ∀ (D : LieDerivation K L L) (x y : L), ⁅y, D^[k] x⁆ = 0 := by
    intro D x
    apply central_of_ad235664 (K := K)
    rw [← ad_iter235664, hk D]
    rfl
  have hP : ∀ (D : LieDerivation K L L) (a b : L), D^[2 * k] ⁅a, b⁆ = 0 := by
    intro D a b
    rw [LieDerivation.iterate_apply_lie']
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases h : k ≤ i
    · have e : D^[i] a = D^[k] (D^[i - k] a) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      rw [e, ← lie_skew, cen D _ _, neg_zero, smul_zero]
    · have e : D^[2 * k - i] b = D^[k] (D^[k - i] b) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      rw [e, cen D _ _, smul_zero]
  set P : Submodule K L := Submodule.span K {z | ∃ a b : L, ⁅a, b⁆ = z} with hPdef
  have hPker : ∀ (D : LieDerivation K L L), ∀ z ∈ P, D^[2 * k] z = 0 := by
    intro D z hz
    have hle : P ≤ LinearMap.ker ((D : Module.End K L) ^ (2 * k)) := by
      rw [hPdef, Submodule.span_le]
      rintro _ ⟨a, b, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, Module.End.pow_apply,
        LieDerivation.coeFn_coe]
      exact hP D a b
    have := hle hz
    simpa only [LinearMap.mem_ker, Module.End.pow_apply, LieDerivation.coeFn_coe] using this
  have hZ : ∀ z : L, (∀ y : L, ⁅y, z⁆ = 0) → z ∈ P := by
    intro z hz
    by_contra hzP
    obtain ⟨f, hfz, hPf⟩ := Submodule.exists_le_ker_of_notMem hzP
    have hf : ∀ a b : L, f ⁅a, b⁆ = 0 := fun a b =>
      LinearMap.mem_ker.1 (hPf (Submodule.subset_span ⟨a, b, rfl⟩))
    have hz0 : z ≠ 0 := by
      rintro rfl; exact hzP P.zero_mem
    by_cases htop : P ⊔ K ∙ z = ⊤
    · -- then L is spanned by z, contradicting infinite dimension
      have hall : ∀ j, ∀ p ∈ P, p ∈ LieModule.lowerCentralSeries K L L j := by
        intro j
        induction j with
        | zero => intro p _; exact LieSubmodule.mem_top p
        | succ j ih =>
          intro p hp
          have hle : P ≤ (LieModule.lowerCentralSeries K L L (j + 1)).toSubmodule := by
            rw [hPdef, Submodule.span_le]
            rintro _ ⟨a, b, rfl⟩
            have ha : a ∈ P ⊔ K ∙ z := htop ▸ Submodule.mem_top
            obtain ⟨p1, hp1, q, hq, rfl⟩ := Submodule.mem_sup.1 ha
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hq
            have e : ⁅p1 + c • z, b⁆ = -⁅b, p1⁆ := by
              rw [add_lie, smul_lie, ← lie_skew z b, hz b, neg_zero, smul_zero, add_zero,
                lie_skew]
            rw [SetLike.mem_coe, LieSubmodule.mem_toSubmodule, e,
              LieModule.lowerCentralSeries_succ]
            exact neg_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top b) (ih p1 hp1))
          exact hle hp
      obtain ⟨j, hj⟩ := (LieModule.isNilpotent_iff K (L := L) (M := L)).1 hnilL
      have hP0 : ∀ p ∈ P, p = 0 := by
        intro p hp
        have := hall j p hp
        rw [hj] at this
        exact (LieSubmodule.mem_bot p).1 this
      apply hfin
      rw [Module.finite_def]
      have : (⊤ : Submodule K L) = K ∙ z := by
        apply le_antisymm _ le_top
        intro y _
        have hy : y ∈ P ⊔ K ∙ z := htop ▸ Submodule.mem_top
        obtain ⟨p1, hp1, q, hq, rfl⟩ := Submodule.mem_sup.1 hy
        rw [hP0 p1 hp1, zero_add]
        exact hq
      rw [this]
      exact Submodule.fg_span_singleton z
    · obtain ⟨y, hy⟩ : ∃ y, y ∉ P ⊔ K ∙ z := by
        by_contra h
        push Not at h
        exact htop (eq_top_iff.2 fun y _ => h y)
      obtain ⟨g, hgy, hPg⟩ := Submodule.exists_le_ker_of_notMem hy
      have hg : ∀ a b : L, g ⁅a, b⁆ = 0 := fun a b =>
        LinearMap.mem_ker.1 (hPg (Submodule.mem_sup_left (Submodule.subset_span ⟨a, b, rfl⟩)))
      have hgz : g z = 0 :=
        LinearMap.mem_ker.1 (hPg (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)))
      have hf' : ∀ a b : L, ((f z)⁻¹ • f) ⁅a, b⁆ = 0 := by
        intro a b; simp [hf]
      set φ := derOf235664 ((f z)⁻¹ • f) z hf' hz with hφ
      set ψ := derOf235664 g z hg hz with hψ
      have hb : ⁅φ, ψ⁆ = ψ := by
        ext x
        rw [LieDerivation.commutator_apply, hφ, hψ, derOf_apply235664, derOf_apply235664,
          derOf_apply235664, derOf_apply235664]
        simp [hgz, hfz]
      have hpow : ∀ j, ((LieAlgebra.ad K (LieDerivation K L L) φ) ^ j) ψ = ψ := by
        intro j
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, LieAlgebra.ad_apply, hb]
      have h1 := hpow k
      rw [hk φ] at h1
      have h2 : ψ y = 0 := by rw [← h1]; rfl
      rw [hψ, derOf_apply235664, smul_eq_zero] at h2
      rcases h2 with h2 | h2
      · exact hgy h2
      · exact hz0 h2
  refine ⟨hnilL, fun D => ⟨3 * k, ?_⟩⟩
  ext x
  rw [Module.End.pow_apply, LinearMap.zero_apply]
  have e : (D.toLinearMap)^[3 * k] x = D^[2 * k] (D^[k] x) := by
    rw [← Function.iterate_add_apply]
    rw [show 2 * k + k = 3 * k by ring]
    rfl
  rw [e]
  exact hPker D _ (hZ _ (cen D x))
