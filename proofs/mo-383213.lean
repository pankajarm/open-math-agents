import OMAStatements.S_mo_383213
import Mathlib

namespace W293Arith

def Zar {n : ℕ} (X : Set (Matrix.GeneralLinearGroup (Fin n) ℚ)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n × Fin n) ℚ), ∀ g : Matrix.GeneralLinearGroup (Fin n) ℚ,
    g ∈ X ↔ ∀ p ∈ S,
      MvPolynomial.eval (fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℚ) ij.1 ij.2) p = 0

theorem zar_inter {n : ℕ} {X Y : Set (Matrix.GeneralLinearGroup (Fin n) ℚ)}
    (hX : Zar X) (hY : Zar Y) : Zar (X ∩ Y) := by
  obtain ⟨S, hS⟩ := hX
  obtain ⟨T, hT⟩ := hY
  refine ⟨S ∪ T, fun g => ?_⟩
  rw [Set.mem_inter_iff, hS, hT]
  constructor
  · rintro ⟨h1, h2⟩ p (hp | hp)
    · exact h1 p hp
    · exact h2 p hp
  · intro h
    exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩

theorem zar_iInter {n : ℕ} {ι : Type*} (X : ι → Set (Matrix.GeneralLinearGroup (Fin n) ℚ))
    (h : ∀ i, Zar (X i)) : Zar (⋂ i, X i) := by
  choose S hS using h
  refine ⟨⋃ i, S i, fun g => ?_⟩
  rw [Set.mem_iInter]
  constructor
  · intro hg p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    exact (hS i g).mp (hg i) p hi
  · intro hg i
    exact (hS i g).mpr fun p hp => hg p (Set.mem_iUnion.mpr ⟨i, hp⟩)

theorem zar_union {n : ℕ} {X Y : Set (Matrix.GeneralLinearGroup (Fin n) ℚ)}
    (hX : Zar X) (hY : Zar Y) : Zar (X ∪ Y) := by
  obtain ⟨S, hS⟩ := hX
  obtain ⟨T, hT⟩ := hY
  refine ⟨Set.image2 (· * ·) S T, fun g => ?_⟩
  rw [Set.mem_union, hS, hT]
  constructor
  · rintro (h | h) _ ⟨p, hp, q, hq, rfl⟩
    · simp [h p hp]
    · simp [h q hq]
  · intro h
    by_contra hc
    push_neg at hc
    obtain ⟨⟨p, hp, hp0⟩, ⟨q, hq, hq0⟩⟩ := hc
    have := h (p * q) ⟨p, hp, q, hq, rfl⟩
    rw [map_mul] at this
    exact mul_ne_zero hp0 hq0 this

theorem zar_empty {n : ℕ} : Zar (∅ : Set (Matrix.GeneralLinearGroup (Fin n) ℚ)) :=
  ⟨{1}, fun g => by simp⟩

theorem zar_biUnion {n : ℕ} {ι : Type*} (X : ι → Set (Matrix.GeneralLinearGroup (Fin n) ℚ))
    (h : ∀ i, Zar (X i)) (s : Finset ι) : Zar (⋃ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zar_empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact zar_union (h a) ih

theorem zar_iUnion {n : ℕ} {ι : Type*} [Finite ι]
    (X : ι → Set (Matrix.GeneralLinearGroup (Fin n) ℚ))
    (h : ∀ i, Zar (X i)) : Zar (⋃ i, X i) := by
  cases nonempty_fintype ι
  have := zar_biUnion X h Finset.univ
  simpa using this

theorem zar_lin {n : ℕ} (A B : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    Zar {g : Matrix.GeneralLinearGroup (Fin n) ℚ | g * A = B * g} := by
  refine ⟨Set.range (fun ij : Fin n × Fin n =>
    (∑ k, MvPolynomial.X (ij.1, k) * MvPolynomial.C ((A : Matrix (Fin n) (Fin n) ℚ) k ij.2)) -
      ∑ k, MvPolynomial.C ((B : Matrix (Fin n) (Fin n) ℚ) ij.1 k) * MvPolynomial.X (k, ij.2)),
    fun g => ?_⟩
  rw [Set.forall_mem_range]
  have hev : ∀ i j : Fin n, MvPolynomial.eval (fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℚ) ij.1 ij.2)
      ((∑ k, MvPolynomial.X (i, k) * MvPolynomial.C ((A : Matrix (Fin n) (Fin n) ℚ) k j)) -
        ∑ k, MvPolynomial.C ((B : Matrix (Fin n) (Fin n) ℚ) i k) * MvPolynomial.X (k, j)) =
      ((g : Matrix (Fin n) (Fin n) ℚ) * A) i j - ((B : Matrix (Fin n) (Fin n) ℚ) * g) i j := by
    intro i j
    simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.mul_apply]
  show g * A = B * g ↔ _
  rw [Units.ext_iff, Units.val_mul, Units.val_mul, Prod.forall]
  simp only [hev, sub_eq_zero]
  constructor
  · intro h i j
    rw [h]
  · intro h
    ext i j
    exact h i j

theorem mem_norm_of_finite {M : Type*} [Group M] (s : Set M) (hs : s.Finite) (g : M)
    (h : ∀ x ∈ s, g * x * g⁻¹ ∈ s) : g ∈ Subgroup.normalizer s := by
  rw [Subgroup.mem_set_normalizer_iff]
  intro x
  refine ⟨h x, fun hx => ?_⟩
  have hb := (hs.injOn_iff_bijOn_of_mapsTo (f := fun y => g * y * g⁻¹) h).mp
    (fun a _ b _ hab => by simpa using hab)
  obtain ⟨y, hy, hyx⟩ := hb.surjOn hx
  have : y = x := by simpa using hyx
  exact this ▸ hy

theorem comm_inf {M : Type*} [Group M] {A B : Subgroup M} (C : Subgroup M)
    (h : A.Commensurable B) : (A ⊓ C).Commensurable (B ⊓ C) := by
  have key : ∀ {A B : Subgroup M}, A.relIndex B ≠ 0 → (A ⊓ C).relIndex (B ⊓ C) ≠ 0 := by
    intro A B hAB
    apply Subgroup.relIndex_inf_ne_zero
    · exact mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_left) hAB
    · rw [Subgroup.relIndex_eq_one.mpr inf_le_right]; exact one_ne_zero
  exact ⟨key h.1, key h.2⟩

end W293Arith

open OMA.S_mo_383213 in
theorem OMA.solution : type_of% @OMA.S_mo_383213.main := by
  intro Γ _ ⟨n, G, ⟨S, hS⟩, ι, hinj, hle, hcomm⟩ H hH
  set H' := H.map ι with hH'def
  have hHfin : (H : Set Γ).Finite := Set.finite_coe_iff.mp hH
  have hH'fin : (H' : Set (Matrix.GeneralLinearGroup (Fin n) ℚ)).Finite := by
    rw [hH'def, Subgroup.coe_map]; exact hHfin.image ι
  set N := Subgroup.normalizer (H' : Set (Matrix.GeneralLinearGroup (Fin n) ℚ)) with hN
  have key : ∀ γ : Γ, ι γ ∈ N ↔ γ ∈ Subgroup.normalizer (H : Set Γ) := by
    intro γ
    constructor
    · intro hγ
      rw [Subgroup.mem_set_normalizer_iff]
      intro h
      have := (Subgroup.mem_set_normalizer_iff.mp hγ) (ι h)
      rw [← map_inv, ← map_mul, ← map_mul] at this
      simpa only [SetLike.mem_coe, hH'def, Subgroup.mem_map_iff_mem hinj] using this
    · intro hγ
      apply W293Arith.mem_norm_of_finite _ hH'fin
      intro x hx
      obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hx
      rw [← map_inv, ← map_mul, ← map_mul]
      exact Subgroup.mem_map_of_mem ι ((Subgroup.mem_set_normalizer_iff.mp hγ h).mp hh)
  have hNchar : ∀ g : Matrix.GeneralLinearGroup (Fin n) ℚ, g ∈ N ↔
      g ∈ ⋂ h : H', ⋃ h' : H', {g : Matrix.GeneralLinearGroup (Fin n) ℚ |
        g * (h : Matrix.GeneralLinearGroup (Fin n) ℚ) = h' * g} := by
    intro g
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · intro hg h
      refine ⟨⟨g * h * g⁻¹, (Subgroup.mem_set_normalizer_iff.mp hg h).mp h.2⟩, ?_⟩
      simp
    · intro hg
      apply W293Arith.mem_norm_of_finite _ hH'fin
      intro x hx
      obtain ⟨h', hh'⟩ := hg ⟨x, hx⟩
      have : g * x * g⁻¹ = h' := by
        rw [hh']; group
      rw [this]; exact h'.2
  refine ⟨n, G ⊓ N, ?_, ι.comp (Subgroup.normalizer (H : Set Γ)).subtype, ?_, ?_, ?_⟩
  · have hZ : W293Arith.Zar ((G : Set _) ∩ ⋂ h : H', ⋃ h' : H',
        {g : Matrix.GeneralLinearGroup (Fin n) ℚ |
          g * (h : Matrix.GeneralLinearGroup (Fin n) ℚ) = h' * g}) := by
      apply W293Arith.zar_inter ⟨S, hS⟩
      apply W293Arith.zar_iInter
      intro h
      have : Finite H' := hH'fin.to_subtype
      apply W293Arith.zar_iUnion
      intro h'
      exact W293Arith.zar_lin _ _
    obtain ⟨T, hT⟩ := hZ
    refine ⟨T, fun g => ?_⟩
    rw [← hT, Subgroup.mem_inf, hNchar]
    rfl
  · exact hinj.comp Subtype.val_injective
  · rintro _ ⟨⟨γ, hγ⟩, rfl⟩
    exact ⟨hle ⟨γ, rfl⟩, (key γ).mpr hγ⟩
  · have hr : (ι.comp (Subgroup.normalizer (H : Set Γ)).subtype).range = ι.range ⊓ N := by
      ext x
      constructor
      · rintro ⟨⟨γ, hγ⟩, rfl⟩
        exact ⟨⟨γ, rfl⟩, (key γ).mpr hγ⟩
      · rintro ⟨⟨γ, rfl⟩, hx⟩
        exact ⟨⟨γ, (key γ).mp hx⟩, rfl⟩
    have hr2 : G ⊓ N ⊓ intPoints n = G ⊓ intPoints n ⊓ N := inf_right_comm _ _ _
    rw [hr, hr2]
    exact W293Arith.comm_inf N hcomm

