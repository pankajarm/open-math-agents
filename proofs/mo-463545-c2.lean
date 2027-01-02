import OMAStatements.S_mo_463545_c2
import Mathlib

namespace Y6RR
open OMA.S_mo_463545_c2

variable {n : ℕ}

noncomputable def T0 (a : Fin n → ℤ) : Finset (Fin n × ℤ) :=
  Finset.univ.biUnion fun i => ({i} : Finset (Fin n)) ×ˢ Finset.Icc 0 (a i)

noncomputable def T1 (a : Fin n → ℤ) : Finset (Fin n × ℤ) :=
  Finset.univ.biUnion fun i => ({i} : Finset (Fin n)) ×ˢ Finset.Ioo (a i) 0

lemma T0_eq (a : Fin n → ℤ) : ((T0 a : Finset _) : Set (Fin n × ℤ)) =
    {p : Fin n × ℤ | 0 ≤ p.2} ∩ {p | p.2 ≤ a p.1} := by
  ext ⟨i, k⟩; simp [T0]

lemma T1_eq (a : Fin n → ℤ) : ((T1 a : Finset _) : Set (Fin n × ℤ)) =
    ({p : Fin n × ℤ | 0 ≤ p.2} ∪ {p | p.2 ≤ a p.1})ᶜ := by
  ext ⟨i, k⟩; simp [T1]; omega

lemma card_T0 (a : Fin n → ℤ) : (T0 a).card = ∑ i, (a i + 1).toNat := by
  unfold T0
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_product, Int.card_Icc]; simp
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨x, k⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    exact hij (h1.1.symm.trans h2.1)

lemma card_T1 (a : Fin n → ℤ) : (T1 a).card = ∑ i, (-a i - 1).toNat := by
  unfold T1
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_product, Int.card_Ioo]; simp
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨x, k⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    exact hij (h1.1.symm.trans h2.1)

variable (F : Type) [Field F]

lemma H0_eq (a : Fin n → ℤ) : H0 F a = Finsupp.supported F F ((T0 a : Finset _) : Set (Fin n × ℤ)) := by
  rw [T0_eq, Finsupp.supported_inter]; rfl

noncomputable def e0 (a : Fin n → ℤ) : H0 F a ≃ₗ[F] ((T0 a : Set (Fin n × ℤ)) →₀ F) :=
  (LinearEquiv.ofEq _ _ (H0_eq F a)).trans (Finsupp.supportedEquivFinsupp _)

lemma isCompl (a : Fin n → ℤ) : IsCompl (U0 F n ⊔ U1 F a)
    (Finsupp.supported F F ((T1 a : Finset _) : Set (Fin n × ℤ))) := by
  have h : U0 F n ⊔ U1 F a = Finsupp.supported F F ({p : Fin n × ℤ | 0 ≤ p.2} ∪ {p | p.2 ≤ a p.1}) := by
    rw [Finsupp.supported_union]; rfl
  rw [h, T1_eq]
  constructor
  · exact Finsupp.disjoint_supported_supported disjoint_compl_right
  · exact Finsupp.codisjoint_supported_supported (codisjoint_iff.mpr (Set.union_compl_self _))

noncomputable def e1 (a : Fin n → ℤ) : H1 F a ≃ₗ[F] ((T1 a : Set (Fin n × ℤ)) →₀ F) :=
  (Submodule.quotientEquivOfIsCompl _ _ (isCompl F a)).trans (Finsupp.supportedEquivFinsupp _)

end Y6RR

open Y6RR OMA.S_mo_463545_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_463545_c2.main := by
  intro F _ n a
  have f0 : FiniteDimensional F (H0 F a) := LinearEquiv.finiteDimensional (e0 F a).symm
  have f1 : FiniteDimensional F (H1 F a) := LinearEquiv.finiteDimensional (e1 F a).symm
  have r0 : Module.finrank F (H0 F a) = ∑ i, (a i + 1).toNat := by
    rw [(e0 F a).finrank_eq, Module.finrank_finsupp_self, ← card_T0]
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
  have r1 : Module.finrank F (H1 F a) = ∑ i, (-a i - 1).toNat := by
    rw [(e1 F a).finrank_eq, Module.finrank_finsupp_self, ← card_T1]
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
  refine ⟨f0, f1, r0, r1, ?_⟩
  rw [r0, r1]
  push_cast
  rw [← Finset.sum_sub_distrib]
  have : ∀ i, (((a i + 1).toNat : ℕ) : ℤ) - (((-a i - 1).toNat : ℕ) : ℤ) = a i + 1 := by
    intro i; omega
  simp only [this, Finset.sum_add_distrib]
  simp
