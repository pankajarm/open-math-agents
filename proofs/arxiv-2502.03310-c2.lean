import OMAStatements.S_arxiv_2502_03310_c2
import Mathlib

open Module OMA.S_arxiv_2502_03310_c2

namespace FlatDuality

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- A nondegenerate symmetric pairing on `E × E*`: `(x,p),(y,r) ↦ g x y + c r(g⁻¹ p)` with `c = ±1`. -/
noncomputable def met (g : V ≃ₗ[ℝ] Dual ℝ V) (c : ℝ) :
    (V × Dual ℝ V) →ₗ[ℝ] Dual ℝ (V × Dual ℝ V) :=
  LinearMap.mk₂ ℝ (fun u v => g u.1 v.1 + c * v.2 (g.symm u.2))
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

lemma met_inj (g : V ≃ₗ[ℝ] Dual ℝ V) (c : ℝ) (hc : c ≠ 0) : Function.Injective (met g c) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, p⟩ h
  have h1 : g x = 0 := by
    ext y
    have := LinearMap.congr_fun h (y, 0)
    simpa [met] using this
  have h2 : g.symm p = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
    intro r
    have := LinearMap.congr_fun h (0, r)
    simpa [met, hc] using this
  simp at h1 h2
  simp [h1, h2]

noncomputable def metE [FiniteDimensional ℝ V] (g : V ≃ₗ[ℝ] Dual ℝ V) (c : ℝ) (hc : c ≠ 0) :
    (V × Dual ℝ V) ≃ₗ[ℝ] Dual ℝ (V × Dual ℝ V) :=
  LinearEquiv.ofInjectiveOfFinrankEq (met g c) (met_inj g c hc) (by simp [Subspace.dual_finrank_eq])

lemma metE_apply [FiniteDimensional ℝ V] (g : V ≃ₗ[ℝ] Dual ℝ V) (c : ℝ) (hc : c ≠ 0)
    (u v : V × Dual ℝ V) : metE g c hc u v = g u.1 v.1 + c * v.2 (g.symm u.2) := rfl

lemma adapted_sq (G : V ≃ₗ[ℝ] Dual ℝ V) (u : V × Dual ℝ V) : adapted G (adapted G u) = -u := by
  ext <;> simp [adapted]

lemma adapted_isAdapted (G : V ≃ₗ[ℝ] Dual ℝ V) : IsAdapted G (adapted G) :=
  ⟨adapted_sq G, fun v => by simp [adapted]⟩

lemma isAdapted_iff (G : V ≃ₗ[ℝ] Dual ℝ V) (J : (V × Dual ℝ V) →ₗ[ℝ] (V × Dual ℝ V)) :
    IsAdapted G J ↔ J = adapted G := by
  refine ⟨fun h => ?_, fun h => h ▸ adapted_isAdapted G⟩
  have h2 : ∀ a : Dual ℝ V, J (0, a) = (-G.symm a, 0) := by
    intro a
    have e := h.2 (G.symm a)
    have := h.1 (G.symm a, 0)
    rw [e] at this
    simpa using this
  refine LinearMap.ext fun u => ?_
  have : u = (u.1, 0) + (0, u.2) := by simp
  rw [this, map_add, h.2, h2]
  simp [adapted]

lemma symm_symm (G : V ≃ₗ[ℝ] Dual ℝ V) (hG : ∀ x y, G x y = G y x) (a b : Dual ℝ V) :
    a (G.symm b) = b (G.symm a) := by
  have := hG (G.symm a) (G.symm b)
  simpa using this

lemma semiKahler (G : V ≃ₗ[ℝ] Dual ℝ V) (hG : ∀ x y, G x y = G y x) :
    SemiKahler negCan (adapted G) := by
  refine ⟨fun u => by simp [negCan], ?_, adapted_sq G, ?_⟩
  · rintro ⟨x, a⟩ h
    have h1 : x = 0 := by
      rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
      intro r
      simpa [negCan] using h (0, r)
    have h2 : a = 0 := by
      ext y
      simpa [negCan] using h (y, 0)
    simp [h1, h2]
  · intro u v
    have := symm_symm G hG u.2 v.2
    simp [negCan, adapted]
    rw [hG v.1, hG u.1]
    simp
    ring

lemma anticompat (A : V →ₗ[ℝ] V) (hA : ∀ x, A (A x) = -x) :
    Anticompatible negCan (cot A) := by
  refine ⟨fun u => ?_, fun u v => ?_⟩
  · ext <;> simp [cot, hA, Dual.transpose_apply]
  · simp [cot, negCan, hA, Dual.transpose_apply]
    ring

/-- The commutation relation, with sign `e`. -/
lemma commute_sign (G : V ≃ₗ[ℝ] Dual ℝ V) (A : V →ₗ[ℝ] V) (e : ℝ) (he : e * e = 1)
    (h : ∀ x y, G (A x) y = e * G x (A y)) (u : V × Dual ℝ V) :
    cot A (adapted G u) = e • adapted G (cot A u) := by
  have h1 : ∀ x, (G x) ∘ₗ A = e • G (A x) := by
    intro x
    ext y
    simp [h, ← mul_assoc, he]
  have h2 : ∀ a : Dual ℝ V, A (G.symm a) = e • G.symm (a ∘ₗ A) := by
    intro a
    apply G.injective
    have := h1 (G.symm a)
    simp at this
    rw [this]
    simp [smul_smul, he]
  refine Prod.ext ?_ ?_
  · simp [cot, adapted, h2, Dual.transpose_apply]
  · simp [cot, adapted, Dual.transpose_apply, h1]

/-- The fibre inversion `(x, a) ↦ (x, -a)`. -/
abbrev sg (V : Type) [AddCommGroup V] [Module ℝ V] : (V × Dual ℝ V) →ₗ[ℝ] (V × Dual ℝ V) :=
  LinearMap.prodMap LinearMap.id (-LinearMap.id)

end FlatDuality

open FlatDuality in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_03310_c2.main := by
  intro E _ _ _ g hg
  have hs := symm_symm g hg
  have symK : ∀ (c : ℝ) (hc : c ≠ 0) (u v : E × Dual ℝ E), metE g c hc u v = metE g c hc v u := by
    intro c hc u v
    rw [metE_apply, metE_apply, hg, hs]
  have hKA : ∀ u v : E × Dual ℝ E, metE g 1 one_ne_zero (adapted g u) v
      = (-1) * metE g 1 one_ne_zero u (adapted g v) := by
    intro u v
    simp [metE_apply, adapted]
    rw [hg u.1, hs]
    simp
  have hCA : ∀ u v : E × Dual ℝ E, metE g (-1) (by norm_num) (adapted g u) v
      = 1 * metE g (-1) (by norm_num) u (adapted g v) := by
    intro u v
    simp [metE_apply, adapted]
    rw [hg u.1, hs]
    simp
    ring
  have val : ∀ (G : (E × Dual ℝ E) ≃ₗ[ℝ] Dual ℝ (E × Dual ℝ E)) u,
      negCan u (adapted G u) = G u.1 u.1 + G (G.symm u.2) (G.symm u.2) := by
    intro G u
    simp [negCan, adapted]
  have hsig : ∀ u v : E × Dual ℝ E, metE g (-1) (by norm_num)
      (sg E u) v
      = 1 * metE g (-1) (by norm_num) u (sg E v) := by
    intro u v
    simp [metE_apply]
  refine ⟨isAdapted_iff g, metE g 1 one_ne_zero, metE g (-1) (by norm_num), ?_, ?_, ?_,
    adapted_isAdapted _, adapted_isAdapted _, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp [metE_apply, negCan, adapted]
    rw [hg, hs]
  · exact fun u v => ⟨symK _ _ u v, by simpa using hCA u v⟩
  · intro x y
    simp [metE_apply, adapted]
  · refine ⟨semiKahler _ (symK _ _), anticompat _ (adapted_sq g), fun u => ?_⟩
    rw [← neg_one_smul ℝ]
    exact commute_sign _ _ (-1) (by norm_num) hKA u
  · refine ⟨semiKahler _ (symK _ _), anticompat _ (adapted_sq g), fun u => ?_⟩
    simpa using commute_sign _ _ 1 (by norm_num) hCA u
  · refine ⟨fun u => ?_, fun u v => ?_, fun u => ?_, fun u => ?_⟩
    · ext <;> simp [cot, Dual.transpose_apply]
    · simp only [cot, negCan, LinearMap.prodMap_apply, Dual.transpose_apply, LinearMap.comp_apply]
      simp
    · simpa using (commute_sign _ _ 1 (by norm_num) hsig u).symm
    · ext <;> simp [cot, adapted, Dual.transpose_apply] <;> rw [← map_neg u.2] <;> simp
  · intro hpos
    have hnn : ∀ x, 0 ≤ g x x := fun x => by
      by_cases h : x = 0
      · simp [h]
      · exact (hpos x h).le
    have hz : ∀ x, g x x = 0 → x = 0 := fun x h => by
      by_contra h'
      exact (hpos x h').ne' h
    have hd : ∀ p : Dual ℝ E, p (g.symm p) = g (g.symm p) (g.symm p) := by simp
    refine ⟨fun u hu => ?_, fun u hfix hu => ?_⟩
    · rw [val]
      have pK : ∀ v, 0 ≤ metE g 1 one_ne_zero v v ∧ (metE g 1 one_ne_zero v v = 0 → v = 0) := by
        intro v
        rw [metE_apply, one_mul, hd]
        have a := hnn v.1
        have b := hnn (g.symm v.2)
        refine ⟨by positivity, fun h => ?_⟩
        have a' := hz v.1 (by linarith)
        have b' := hz (g.symm v.2) (by linarith)
        simp at b'
        exact Prod.ext a' b'
      refine lt_of_le_of_ne (add_nonneg (pK _).1 (pK _).1) fun h => hu ?_
      have a := (pK u.1).1
      have b := (pK ((metE g 1 one_ne_zero).symm u.2)).1
      have a' := (pK u.1).2 (by linarith)
      have b' := (pK ((metE g 1 one_ne_zero).symm u.2)).2 (by linarith)
      rw [LinearEquiv.map_eq_zero_iff] at b'
      exact Prod.ext a' b'
    · rw [val]
      have pC : ∀ v : E × Dual ℝ E, sg E v = v →
          0 ≤ metE g (-1) (by norm_num) v v ∧ (metE g (-1) (by norm_num) v v = 0 → v = 0) := by
        intro v hv
        have h2 : v.2 = 0 := by
          have := congrArg Prod.snd hv
          simp at this
          refine LinearMap.ext fun y => ?_
          have h3 := LinearMap.congr_fun this y
          simp at h3
          simp
          linarith
        rw [metE_apply, h2]
        simp
        refine ⟨hnn _, fun h => Prod.ext (hz _ h) h2⟩
      have f1 : sg E u.1 = u.1 := congrArg Prod.fst hfix
      have f2 : sg E
          ((metE g (-1) (by norm_num)).symm u.2) = (metE g (-1) (by norm_num)).symm u.2 := by
        have f3 : u.2 ∘ₗ sg E = u.2 :=
          congrArg Prod.snd hfix
        apply (metE g (-1) (by norm_num)).injective
        refine LinearMap.ext fun v => ?_
        rw [hsig, LinearEquiv.apply_symm_apply, one_mul]
        exact LinearMap.congr_fun f3 v
      have a := pC _ f1
      have b := pC _ f2
      refine lt_of_le_of_ne (add_nonneg a.1 b.1) fun h => hu ?_
      have a' := a.2 (by linarith [a.1, b.1])
      have b' := b.2 (by linarith [a.1, b.1])
      rw [LinearEquiv.map_eq_zero_iff] at b'
      exact Prod.ext a' b'
