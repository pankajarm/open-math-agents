import OMAStatements.S_mo_429546_c2
import Mathlib

namespace CubePf
open OMA.S_mo_429546_c2 LinearMap Module

lemma tri_dim {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W} {h : W →ₗ[ℂ] U}
    (e : ExactTriangle f g h) :
    finrank ℂ W + finrank ℂ (range f) = finrank ℂ (ker f) + finrank ℂ V := by
  have h1 := finrank_range_add_finrank_ker h
  have h2 := finrank_range_add_finrank_ker g
  rw [e.2.2, ← e.2.1] at h1
  rw [← e.1] at h2
  omega

/-- A linear section over the image, extended to the whole space. -/
lemma exists_section {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (f : U →ₗ[ℂ] V) : ∃ s : V →ₗ[ℂ] U, ∀ y ∈ range f, f (s y) = y := by
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (range_rangeRestrict f)
  obtain ⟨s, hs⟩ := g.exists_extend
  refine ⟨s, fun y hy => ?_⟩
  have h1 : s y = g ⟨y, hy⟩ := LinearMap.congr_fun hs ⟨y, hy⟩
  rw [h1]
  exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨y, hy⟩)

end CubePf

open OMA.S_mo_429546_c2 CubePf LinearMap Module in
theorem OMA.solution : type_of% @OMA.S_mo_429546_c2.main := by
  intro A B C D X Y Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f₀ i p f₁ j q x u v a b e₀ e₁ e₂ c₀ c₁ c₂
  have hc₀ : ∀ t, b (f₀ t) = f₁ (a t) := fun t => LinearMap.congr_fun c₀ t
  have hc₁ : ∀ t, x (i t) = j (b t) := fun t => LinearMap.congr_fun c₁ t
  have hc₂ : ∀ t, q (x t) = a (p t) := fun t => LinearMap.congr_fun c₂ t
  have m₁ : ∀ t, (∃ s, f₀ s = t) ↔ i t = 0 := fun t => by rw [← mem_ker, ← e₀.1]; rfl
  have m₂ : ∀ t, (∃ s, i s = t) ↔ p t = 0 := fun t => by rw [← mem_ker, ← e₀.2.1]; rfl
  have m₃ : ∀ t, (∃ s, p s = t) ↔ f₀ t = 0 := fun t => by rw [← mem_ker, ← e₀.2.2]; rfl
  have n₁ : ∀ t, (∃ s, f₁ s = t) ↔ j t = 0 := fun t => by rw [← mem_ker, ← e₁.1]; rfl
  have n₂ : ∀ t, (∃ s, j s = t) ↔ q t = 0 := fun t => by rw [← mem_ker, ← e₁.2.1]; rfl
  obtain ⟨σ, hσ⟩ := exists_section p
  obtain ⟨τ, hτ⟩ := exists_section j
  have hσ' : ∀ t, f₀ t = 0 → p (σ t) = t := fun t ht => hσ t ((m₃ t).mpr ht)
  let h : A →ₗ[ℂ] D := τ ∘ₗ x ∘ₗ σ
  have hh : ∀ t, f₀ t = 0 → a t = 0 → j (h t) = x (σ t) := by
    intro t h1 h2
    have : x (σ t) ∈ range j := (n₂ _).mpr (by rw [hc₂, hσ' t h1, h2])
    exact hτ _ this
  refine ⟨h, ?_, ?_⟩
  · ext t <;> simp [squareD, hc₀]
  set d := squareD f₀ f₁ a b h with hd
  have hdd : ∀ t, d t = (0, f₀ t.1, a t.1, h t.1 + b t.2.1 - f₁ t.2.2.1) := fun t => rfl
  have hker : ∀ t, d t = 0 ↔ f₀ t.1 = 0 ∧ a t.1 = 0 ∧ h t.1 + b t.2.1 = f₁ t.2.2.1 := by
    intro t; rw [hdd]; simp [Prod.ext_iff, sub_eq_zero]
  let Φ : (A × B × C × D) →ₗ[ℂ] X := σ ∘ₗ fst ℂ _ _ + i ∘ₗ fst ℂ _ _ ∘ₗ snd ℂ _ _
  have hΦ : ∀ t, Φ t = σ t.1 + i t.2.1 := fun t => rfl
  let G : (A × ker f₁ × D) →ₗ[ℂ] (A × B × C × D) :=
    { toFun := fun t => (0, f₀ t.1, a t.1 + t.2.1.1, t.2.2)
      map_add' := fun s t => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk, add_zero, Prod.mk.injEq,
          true_and, Submodule.coe_add, and_true]
        abel
      map_smul' := fun c t => by simp }
  have hG : ∀ t, G t = (0, f₀ t.1, a t.1 + t.2.1.1, t.2.2) := fun t => rfl
  -- the kernel of `Φ` on `ker d` is the range of `G`
  have r1 : (ker (Φ.domRestrict (ker d))).map (ker d).subtype = range G := by
    ext t
    constructor
    · rintro ⟨⟨t, ht⟩, ht', rfl⟩
      obtain ⟨k1, k2, k3⟩ := (hker t).mp ht
      have k4 : σ t.1 + i t.2.1 = 0 := ht'
      have k5 : t.1 = 0 := by
        have := congrArg p k4
        rwa [map_add, hσ' _ k1, (m₂ _).mp ⟨_, rfl⟩, add_zero, map_zero] at this
      rw [k5, map_zero, zero_add] at k4
      obtain ⟨s, hs⟩ := (m₁ _).mpr k4
      have k6 : t.2.2.1 - a s ∈ ker f₁ := by
        rw [mem_ker, map_sub, ← hc₀, hs, ← k3, k5, map_zero, zero_add, sub_self]
      refine ⟨(s, ⟨_, k6⟩, t.2.2.2), ?_⟩
      rw [hG]
      refine Prod.ext k5.symm (Prod.ext hs (Prod.ext ?_ rfl))
      simp
    · rintro ⟨⟨s, ⟨g, hg⟩, δ⟩, rfl⟩
      have hg' : f₁ g = 0 := hg
      refine ⟨⟨G (s, ⟨g, hg⟩, δ), (hker _).mpr ?_⟩, ?_, rfl⟩
      · simp [hG, hc₀, hg']
      · change σ 0 + i (f₀ s) = 0
        rw [map_zero, zero_add]; exact (m₁ _).mp ⟨s, rfl⟩
  have r2 : range (Φ.domRestrict (ker d)) = ker x := by
    ext ξ
    constructor
    · rintro ⟨⟨t, ht⟩, rfl⟩
      obtain ⟨k1, k2, k3⟩ := (hker t).mp ht
      change x (Φ t) = 0
      have k4 := congrArg j k3
      rw [map_add, hh _ k1 k2, (n₁ _).mp ⟨_, rfl⟩] at k4
      rw [hΦ, map_add, hc₁]
      exact k4
    · intro hξ
      have hξ' : x ξ = 0 := hξ
      have k1 : f₀ (p ξ) = 0 := (m₃ _).mp ⟨_, rfl⟩
      have k2 : a (p ξ) = 0 := by rw [← hc₂, hξ', map_zero]
      obtain ⟨β, hβ⟩ := (m₂ (ξ - σ (p ξ))).mpr (by rw [map_sub, hσ' _ k1, sub_self])
      obtain ⟨g, hg⟩ := (n₁ (h (p ξ) + b β)).mpr (by
        rw [map_add, hh _ k1 k2, ← hc₁, hβ, map_sub, hξ']; abel)
      refine ⟨⟨(p ξ, β, g, 0), (hker _).mpr ⟨k1, k2, hg.symm⟩⟩, ?_⟩
      change Φ _ = ξ
      change σ (p ξ) + i β = ξ
      rw [hβ]; abel
  have r3 : finrank ℂ (ker G) = finrank ℂ (ker f₀) := by
    let P : ker G →ₗ[ℂ] A := (fst ℂ A (ker f₁ × D)).domRestrict (ker G)
    have hP : ker P = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨⟨s, ⟨g, hg⟩, δ⟩, ht⟩ hs
      obtain rfl : s = 0 := hs
      have ht' : G (0, ⟨g, hg⟩, δ) = 0 := ht
      rw [hG] at ht'
      simp only [map_zero, zero_add, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at ht'
      obtain ⟨-, -, rfl, rfl⟩ := ht'
      rfl
    have hP' : range P = ker f₀ := by
      ext s
      constructor
      · rintro ⟨⟨t, ht⟩, rfl⟩
        have ht' : G t = 0 := ht
        rw [hG] at ht'
        exact congrArg (fun z => z.2.1) ht'
      · intro hs
        have hs' : f₀ s = 0 := hs
        have : -a s ∈ ker f₁ := by rw [mem_ker, map_neg, ← hc₀, hs', map_zero, neg_zero]
        refine ⟨⟨(s, ⟨_, this⟩, 0), ?_⟩, rfl⟩
        rw [mem_ker, hG]; simp [hs']
    have := finrank_range_add_finrank_ker P
    rw [hP, hP', finrank_bot] at this
    omega
  have hle : range d ≤ ker d := by
    rintro _ ⟨t, rfl⟩
    rw [mem_ker, hker]
    simp [hdd, hc₀]
  apply FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq.mpr
  have s1 := Submodule.finrank_quotient_add_finrank ((range d).comap (ker d).subtype)
  have s2 := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have s3 := finrank_range_add_finrank_ker d
  have s4 := finrank_range_add_finrank_ker (Φ.domRestrict (ker d))
  have s5 := finrank_range_add_finrank_ker G
  have s6 := Submodule.finrank_map_subtype_eq (ker d) (ker (Φ.domRestrict (ker d)))
  rw [r1] at s6
  rw [r2] at s4
  have t0 := tri_dim e₀
  have t1 := tri_dim e₁
  have t2 := tri_dim e₂
  have w0 := finrank_range_add_finrank_ker f₀
  have w1 := finrank_range_add_finrank_ker f₁
  have w2 := finrank_range_add_finrank_ker x
  simp only [finrank_prod] at s3 s5
  change finrank ℂ (Homology d) + _ = _ at s1
  omega
