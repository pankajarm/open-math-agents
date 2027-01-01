import OMAStatements.S_wp_babai_s_problem_c2
import Mathlib

namespace BabaiAux

open OMA.S_wp_babai_s_problem_c2 Polynomial

variable {G : Type} [CommGroup G]

lemma irr_sub (ν : ℕ) (χ : G → ℂ) (h : χ ∈ irrChars G ν) :
    ν = 1 ∧ ∃ φ : G →* ℂ, (φ : G → ℂ) = χ := by
  obtain ⟨V, _, _, _, ρ, hρ, rfl, rfl⟩ := h
  have h1 : Module.finrank ℂ V = 1 := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ
  refine ⟨h1, ?_⟩
  have hc : ∀ g, ∃ c : ℂ, ρ g = c • LinearMap.id := by
    intro g
    obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 h1
    obtain ⟨c, hc⟩ := hspan (ρ g v)
    refine ⟨c, LinearMap.ext fun w => ?_⟩
    obtain ⟨d, rfl⟩ := hspan w
    simp only [map_smul, LinearMap.smul_apply, LinearMap.id_coe, id_eq]
    rw [← hc, smul_comm]
  choose c hc using hc
  have hch : ∀ g, ρ.character g = c g := by
    intro g
    simp [Representation.character, hc, h1]
  refine ⟨⟨⟨ρ.character, by rw [Representation.char_one, h1]; simp⟩, fun a b => ?_⟩, rfl⟩
  have : ρ (a * b) = (c a * c b) • LinearMap.id := by
    rw [map_mul, hc a, hc b]
    ext v
    simp [smul_smul, mul_comm]
  change ρ.character (a * b) = ρ.character a * ρ.character b
  rw [hch a, hch b, Representation.character, this]
  simp [h1]

lemma irr_sup (φ : G →* ℂ) : (φ : G → ℂ) ∈ irrChars G 1 := by
  let ρ : Representation ℂ G ℂ := (Algebra.lmul ℂ ℂ : ℂ →* Module.End ℂ ℂ).comp φ
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, ρ, ?_, ?_, Module.finrank_self ℂ⟩
  · have hne : Nontrivial (Subrepresentation ρ) := by
      refine ⟨⟨⊥, fun g v hv => ?_⟩, ⟨⊤, fun g v hv => trivial⟩, fun h => ?_⟩
      · rw [Submodule.mem_bot] at hv ⊢; simp [hv]
      · exact bot_ne_top (congrArg Subrepresentation.toSubmodule h)
    refine { hne with eq_bot_or_eq_top := fun W => ?_ }
    rcases eq_bot_or_eq_top W.toSubmodule with h | h
    · left; exact Subrepresentation.toSubmodule_injective h
    · right; exact Subrepresentation.toSubmodule_injective h
  · funext g
    change LinearMap.trace ℂ ℂ (LinearMap.mulLeft ℂ (φ g)) = φ g
    have : LinearMap.mulLeft ℂ (φ g) = φ g • LinearMap.id := by ext; simp
    rw [this]
    simp

open Classical in
noncomputable def adj (S : Finset G) : Matrix G G ℂ := fun g h => if h * g⁻¹ ∈ S then 1 else 0

lemma dual_finite [Finite G] : Finite (G →* ℂ) ∧ Nat.card (G →* ℂ) = Nat.card G := by
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have e : (G →* ℂ) ≃ (G →* ℂˣ) :=
    { toFun := fun f => f.toHomUnits
      invFun := fun f => (Units.coeHom ℂ).comp f
      left_inv := fun f => by ext; simp
      right_inv := fun f => by ext; simp }
  have e2 := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some.toEquiv
  exact ⟨Finite.of_equiv G (e.trans e2).symm, Nat.card_congr (e.trans e2)⟩

open Classical in
lemma adj_roots [Fintype G] [Fintype (G →* ℂ)] (S : Finset G) :
    (adj S).charpoly.roots = Finset.univ.val.map (fun φ : G →* ℂ => ∑ s ∈ S, φ s) := by
  have hcard : Fintype.card (G →* ℂ) = Module.finrank ℂ (G → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      dual_finite.2]
  let b := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_monoidHom G ℂ) hcard
  have hb : ∀ φ : G →* ℂ, b φ = (φ : G → ℂ) := fun φ => by
    simp [b]
  have hE : ∀ φ : G →* ℂ, (adj S).toLin' (b φ) = (∑ s ∈ S, φ s) • b φ := by
    intro φ
    funext g
    rw [hb, Matrix.toLin'_apply]
    simp only [Matrix.mulVec, dotProduct, adj, ite_mul, one_mul, zero_mul, Pi.smul_apply, smul_eq_mul]
    rw [← Equiv.sum_comp (Equiv.mulRight g)]
    simp [Finset.sum_mul]
  have hD : LinearMap.toMatrix b b (adj S).toLin' = Matrix.diagonal (fun φ : G →* ℂ => ∑ s ∈ S, φ s) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hE, map_smul, Module.Basis.repr_self, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Finsupp.single_apply, Ne.symm h]
  rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix _ b, hD, Matrix.charpoly_diagonal]
  rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map (fun φ : G →* ℂ => ∑ s ∈ S, φ s)),
    Multiset.map_map]
  rfl

open Classical in
lemma mult_one [Fintype (G →* ℂ)] (S : Finset G) (z : ℂ) :
    mult G S 1 z = (Finset.univ.val.map (fun φ : G →* ℂ => ∑ s ∈ S, φ s)).count z := by
  have h1 : {χ ∈ irrChars G 1 | ∑ s ∈ S, χ s = z} =
      (fun φ : G →* ℂ => (φ : G → ℂ)) ''
        ((Finset.univ.filter (fun φ : G →* ℂ => z = ∑ s ∈ S, φ s) : Finset (G →* ℂ)) : Set (G →* ℂ)) := by
    ext χ
    constructor
    · rintro ⟨h, hz⟩
      obtain ⟨-, φ, rfl⟩ := irr_sub 1 χ h
      exact ⟨φ, by simp [← hz], rfl⟩
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨irr_sup φ, by simpa using (Finset.mem_filter.1 (Finset.mem_coe.1 hφ)).2.symm⟩
  rw [mult, h1, Set.ncard_image_of_injective _ DFunLike.coe_injective, Set.ncard_coe_finset,
    Multiset.count_map]
  rfl

end BabaiAux

open BabaiAux OMA.S_wp_babai_s_problem_c2 in
theorem OMA.solution : type_of% @OMA.S_wp_babai_s_problem_c2.main := by
  classical
  intro G _ _ S T _ _ _ _ hf ν z
  obtain ⟨f, hf⟩ := hf
  by_cases hν : ν = 1
  · subst hν
    have := Fintype.ofFinite G
    have := (dual_finite (G := G)).1
    have := Fintype.ofFinite (G →* ℂ)
    rw [mult_one, mult_one, ← adj_roots, ← adj_roots]
    have : adj S = Matrix.reindex f.symm f.symm (adj T) := by
      ext g h
      simp [adj, hf g h]
    rw [this, Matrix.charpoly_reindex]
  · have : ∀ U : Finset G, {χ ∈ irrChars G ν | ∑ s ∈ U, χ s = z} = ∅ := by
      intro U
      ext χ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h
      exact absurd (irr_sub ν χ h).1 hν
    rw [mult, mult, this, this]
