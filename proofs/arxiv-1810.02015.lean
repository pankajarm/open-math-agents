import OMAStatements.S_arxiv_1810_02015
import Mathlib

namespace OMA.W226b

open OMA.S_arxiv_1810_02015

noncomputable def P0 : RootPairing Empty ℤ Unit Unit where
  toLinearMap := 0
  isPerfPair_toLinearMap := ⟨⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨(), Subsingleton.elim _ _⟩⟩,
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨(), Subsingleton.elim _ _⟩⟩⟩
  root := ⟨fun i => i.elim, fun i => i.elim⟩
  coroot := ⟨fun i => i.elim, fun i => i.elim⟩
  root_coroot_two := fun i => i.elim
  reflectionPerm := fun i => i.elim
  reflectionPerm_root := fun i => i.elim
  reflectionPerm_coroot := fun i => i.elim

instance : P0.IsReduced := ⟨fun i => i.elim⟩

def b0 : P0.Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem := fun i => i.elim
  coroot_mem_or_neg_mem := fun i => i.elim

lemma weyl_sub : Subsingleton P0.weylGroup := by
  constructor
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  have h : ∀ z ∈ P0.weylGroup, z = 1 := by
    intro z hz
    have : Set.range (RootPairing.Equiv.reflection P0) = ∅ := Set.range_eq_empty _
    unfold RootPairing.weylGroup at hz
    rw [this, Subgroup.closure_empty] at hz
    exact (Subgroup.mem_bot).mp hz
  ext1; simp [h x hx, h y hy]

noncomputable instance : Unique P0.weylGroup :=
  { default := 1, uniq := fun _ => @Subsingleton.elim _ weyl_sub _ _ }

noncomputable instance : Unique (ExtendedWeyl P0) :=
  { default := ((), 1), uniq := fun x => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }

noncomputable def F0 : Fintype P0.weylGroup := Fintype.ofSubsingleton 1

lemma len0 (x : ExtendedWeyl P0) : Length P0 b0 x = 0 := by
  simp [Length]

noncomputable def D0 : HeckeDatum P0 b0 Coeff where
  T := Module.Basis.singleton _ _
  Tunit := fun _ => 1
  Tunit_eq := by intro x; simp
  T_identity := by simp
  T_mul := by intro _ _ _; simp
  T_quadratic := by intro s hs; simp [Simple, len0] at hs
  kl := fun x => Finsupp.single x 1
  kl_diagonal := by intro x; simp
  kl_lower := by intro x y hxy; exact absurd (Subsingleton.elim y x) hxy
  kl_bar := by
    intro x
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp [len0]
  C := Module.Basis.singleton _ _
  C_eq := by
    intro x
    rw [Finsupp.sum_single_index (by simp)]
    simp [len0, signed, sign]
  a := fun _ => 0
  a_def := by
    intro z
    refine ⟨?_, fun _ _ => Nat.zero_le _⟩
    intro x y n hn
    simp only [Module.Basis.singleton_apply, mul_one, Module.Basis.singleton_repr]
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
    simp at hn; simp; omega

theorem aux : ¬ (type_of% @OMA.S_arxiv_1810_02015.main) := by
  intro h
  obtain ⟨c, t, _, h2, _, h4, _⟩ := h P0 b0 D0 F0 default
  have h0 := h2 default 0
  have h4' := (h4 default).2 0
  have hphi : phiCoordinate D0 default default = 1 := by
    unfold phiCoordinate
    rw [finsum_unique]
    have hd : Distinguished D0 default := by
      unfold Distinguished
      refine ⟨?_, ?_⟩
      · show ((Finsupp.single default 1 : ExtendedWeyl P0 →₀ Coeff) (WeylOne P0)).coeff 0 ≠ 0
        rw [Subsingleton.elim (WeylOne P0) default, Finsupp.single_eq_same]
        simp
      · intro n hn
        show ((Finsupp.single default 1 : ExtendedWeyl P0 →₀ Coeff) (WeylOne P0)).coeff n = 0
        rw [Subsingleton.elim (WeylOne P0) default, Finsupp.single_eq_same]
        rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
        have ha : D0.a default = 0 := rfl
        rw [ha] at hn
        rw [if_neg (by omega)]
    rw [if_pos ⟨hd, rfl⟩]
    show (Module.Basis.singleton (ExtendedWeyl P0) Coeff).repr
      (Module.Basis.singleton (ExtendedWeyl P0) Coeff default *
        Module.Basis.singleton (ExtendedWeyl P0) Coeff default) default = 1
    simp
  have hs : toSeries (1 : Coeff) = 1 := by
    ext n
    show (1 : Coeff).coeff n = _
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, HahnSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [if_neg (Ne.symm hn), if_neg hn]
  rw [finsum_unique, hphi, hs, mul_one] at h0
  simp at h0
  rw [h0] at h4'
  exact absurd h4' (by norm_num)

end OMA.W226b

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1810_02015.main) := OMA.W226b.aux
