import OMAStatements.S_mo_137536_c2
import Mathlib

namespace K67w7_137536
open OMA.S_mo_137536_c2 MonoidAlgebra

variable {G : Type} [CommGroup G]

/-- the involution `g ↦ g⁻¹` -/
private noncomputable def σ : MonoidAlgebra ℤ G ≃ₐ[ℤ] MonoidAlgebra ℤ G :=
  MonoidAlgebra.domCongr ℤ ℤ (MulEquiv.inv G)

private lemma σ_single (g : G) (r : ℤ) : σ (single g r) = single g⁻¹ r := by
  simp [σ]

private lemma pair (a b : MonoidAlgebra ℤ G) :
    (a * σ b).coeff 1 = b.coeff.sum fun g r => a.coeff g * r := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, mul_add, coeff_add, Finsupp.add_apply, hx, hy, coeff_add,
      Finsupp.sum_add_index' (by simp) (by intros; ring)]
  | single g r =>
    rw [σ_single, coeff_mul_single_apply]
    simp

private noncomputable def nn (a : MonoidAlgebra ℤ G) : ℤ := (a * σ a).coeff 1

private lemma nn_eq (a : MonoidAlgebra ℤ G) : nn a = ∑ g ∈ a.coeff.support, a.coeff g * a.coeff g := pair a a

private lemma nn_nonneg (a : MonoidAlgebra ℤ G) : 0 ≤ nn a := by
  rw [nn_eq]; exact Finset.sum_nonneg fun g _ => mul_self_nonneg _

private lemma nn_zero {a : MonoidAlgebra ℤ G} (h : nn a = 0) : a = 0 := by
  rw [nn_eq, Finset.sum_eq_zero_iff_of_nonneg (fun g _ => mul_self_nonneg _)] at h
  ext g
  by_contra hg
  exact hg (by simpa using h g (Finsupp.mem_support_iff.2 hg))

private lemma nn_one {a : MonoidAlgebra ℤ G} (h : nn a = 1) :
    ∃ g : G, a = single g 1 ∨ a = -single g 1 := by
  rw [nn_eq] at h
  have hne : a.coeff.support.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty.1 h0] at h
    simp at h
  obtain ⟨g, hg⟩ := hne
  have hpos : ∀ x ∈ a.coeff.support, 1 ≤ a.coeff x * a.coeff x := fun x hx =>
    Int.add_one_le_iff.2 (mul_self_pos.2 (Finsupp.mem_support_iff.1 hx))
  have hother : ∀ x, x ≠ g → a.coeff x = 0 := by
    intro x hx
    by_contra hx0
    have hxs := Finsupp.mem_support_iff.2 hx0
    have := Finset.add_le_sum (f := fun x => a.coeff x * a.coeff x)
      (fun i _ => mul_self_nonneg _) hg hxs hx.symm
    have h1 := hpos g hg
    have h2 := hpos x hxs
    omega
  have hsum : a.coeff g * a.coeff g = 1 := by
    rw [← h]
    refine (Finset.sum_eq_single_of_mem (f := fun x => a.coeff x * a.coeff x) g hg ?_).symm
    intro x _ hx
    simp only [hother x hx, mul_zero]
  have ha : ∀ r : ℤ, a.coeff g = r → a = single g r := by
    intro r hr
    ext x
    by_cases hx : x = g
    · subst hx; simp [hr]
    · rw [hother x hx]; simp [Finsupp.single_apply, Ne.symm hx]
  refine ⟨g, ?_⟩
  rcases mul_self_eq_one_iff.1 hsum with h1 | h1
  · exact Or.inl (ha _ h1)
  · right; rw [ha _ h1]; ext x; simp

private lemma key (u : MonoidAlgebra ℤ G) (k : ℕ) (hk : 0 < k) (h : (u * σ u) ^ k = 1) :
    ∃ g : G, u = single g 1 ∨ u = -single g 1 := by
  set w := u * σ u with hw
  have h1 : (∑ i ∈ Finset.range k, w ^ i) * (w - 1) = 0 := by rw [geom_sum_mul, h, sub_self]
  have h2 : ∀ i, nn (u ^ i * (w - 1)) = (w ^ i * ((w - 1) * σ (w - 1))).coeff 1 := by
    intro i
    rw [nn, map_mul, map_pow, hw, mul_pow]
    congr 2
    ring
  have h3 : ∑ i ∈ Finset.range k, nn (u ^ i * (w - 1)) = 0 := by
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finsupp.finset_sum_apply, ← coeff_sum, ← Finset.sum_mul,
      ← mul_assoc, h1, zero_mul]
    simp
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn_nonneg _)).1 h3 0 (Finset.mem_range.2 hk)
  rw [pow_zero, one_mul] at h4
  have h5 : w = 1 := sub_eq_zero.1 (nn_zero h4)
  apply nn_one
  rw [nn, ← hw, h5]
  simp [MonoidAlgebra.one_def]

private lemma mem_triv {u : (MonoidAlgebra ℤ G)ˣ} (h : u ∈ trivialUnits G) :
    ∃ g : G, (u : MonoidAlgebra ℤ G) = single g 1 ∨ (u : MonoidAlgebra ℤ G) = -single g 1 := by
  obtain ⟨a, ha, b, ⟨g, rfl⟩, rfl⟩ := Subgroup.mem_sup.1 h
  refine ⟨g, ?_⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
  rcases Int.even_or_odd n with hn | hn
  · left; rw [hn.neg_one_zpow]; simp
  · right; rw [hn.neg_one_zpow]; simp

private lemma triv_mem {u : (MonoidAlgebra ℤ G)ˣ}
    (h : ∃ g : G, (u : MonoidAlgebra ℤ G) = single g 1 ∨ (u : MonoidAlgebra ℤ G) = -single g 1) :
    u ∈ trivialUnits G := by
  obtain ⟨g, h | h⟩ := h
  · refine Subgroup.mem_sup.2 ⟨1, one_mem _, _, ⟨g, rfl⟩, ?_⟩
    ext1; rw [h]; simp
  · refine Subgroup.mem_sup.2 ⟨-1, Subgroup.mem_zpowers _, _, ⟨g, rfl⟩, ?_⟩
    ext1; rw [h]; simp

private lemma root (u : MonoidAlgebra ℤ G) (k : ℕ) (hk : 0 < k)
    (h : ∃ g : G, u ^ k = single g 1 ∨ u ^ k = -single g 1) :
    ∃ g : G, u = single g 1 ∨ u = -single g 1 := by
  apply key u k hk
  rw [mul_pow, ← map_pow]
  obtain ⟨g, h | h⟩ := h
  · rw [h, σ_single, single_mul_single]; simp [MonoidAlgebra.one_def]
  · rw [h, map_neg, neg_mul_neg, σ_single, single_mul_single]; simp [MonoidAlgebra.one_def]

private lemma det_ker {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : Matrix.GeneralLinearGroup ι (MonoidAlgebra ℤ G)} (hB : B ∈ whKernel G ι) :
    Matrix.GeneralLinearGroup.det B ∈ trivialUnits G := by
  have : whKernel G ι ≤ (trivialUnits G).comap Matrix.GeneralLinearGroup.det := by
    refine (Subgroup.closure_le _).2 ?_
    rintro E (⟨i, j, c, hij, hE⟩ | ⟨i, u, hu, hE⟩)
    · have : Matrix.GeneralLinearGroup.det E = 1 := by
        ext1
        rw [Matrix.GeneralLinearGroup.val_det_apply, hE, Matrix.det_transvection_of_ne i j hij]; rfl
      change Matrix.GeneralLinearGroup.det E ∈ trivialUnits G
      rw [this]; exact one_mem _
    · have : Matrix.GeneralLinearGroup.det E = u := by
        ext1
        rw [Matrix.GeneralLinearGroup.val_det_apply, hE, Matrix.det_diagonal,
          Finset.prod_update_of_mem (Finset.mem_univ i)]
        simp
      change Matrix.GeneralLinearGroup.det E ∈ trivialUnits G
      rw [this]; exact hu
  exact this hB

end K67w7_137536

open OMA.S_mo_137536_c2 K67w7_137536 MonoidAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_137536_c2.main := by
  intro G _
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
    refine root (u : MonoidAlgebra ℤ G) k hk ⟨1, Or.inl ?_⟩
    rw [← Units.val_pow_eq_pow_val, h]; rfl
  · intro x hx
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k, hk, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
    rw [QuotientGroup.eq_one_iff]
    exact triv_mem (root _ k hk (by simpa using mem_triv h))
  · rintro m A ⟨k, hk, N, B, hB, hBA⟩
    have h := mem_triv (det_ker hB)
    rw [Matrix.GeneralLinearGroup.val_det_apply, hBA, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
      Matrix.det_pow] at h
    exact root _ k hk h
