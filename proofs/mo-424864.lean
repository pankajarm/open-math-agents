import OMAStatements.S_mo_424864
import Mathlib

namespace OMA.P424864

theorem entry {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ) (i j : Fin n) :
    (σ.permMatrix ℂ * Matrix.diagonal d) i j = if σ i = j then d j else 0 := by
  rw [Matrix.mul_diagonal]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]

theorem memM {m n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    U ∈ OMA.S_mo_424864.M m n ↔ ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℂ),
      (∀ i, d i ^ m = 1) ∧ ∀ i j, U i j = if σ i = j then d j else 0 := by
  constructor
  · rintro ⟨σ, d, hd, rfl⟩
    exact ⟨σ, d, hd, fun i j => entry σ d i j⟩
  · rintro ⟨σ, d, hd, h⟩
    refine ⟨σ, d, hd, ?_⟩
    ext i j
    rw [h, entry]

theorem mul_memM {m n : ℕ} {U V : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ OMA.S_mo_424864.M m n) (hV : V ∈ OMA.S_mo_424864.M m n) :
    U * V ∈ OMA.S_mo_424864.M m n := by
  rw [memM] at *
  obtain ⟨σ, d, hd, h⟩ := hU
  obtain ⟨τ, e, he, h'⟩ := hV
  refine ⟨σ.trans τ, fun j => d (τ.symm j) * e j, fun j => by rw [mul_pow, hd, he, one_mul], ?_⟩
  intro i j
  rw [Matrix.mul_apply]
  simp only [h, h', ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  by_cases hij : (σ.trans τ) i = j
  · have hij' : τ (σ i) = j := hij
    rw [if_pos hij, if_pos hij', ← hij']; simp
  · have hij' : ¬ τ (σ i) = j := hij
    rw [if_neg hij, if_neg hij', mul_zero]

theorem star_memM {m n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ OMA.S_mo_424864.M m n) :
    star U ∈ OMA.S_mo_424864.M m n := by
  rw [memM] at *
  obtain ⟨σ, d, hd, h⟩ := hU
  refine ⟨σ.symm, fun j => star (d (σ j)), fun j => by rw [← star_pow, hd, star_one], ?_⟩
  intro i j
  rw [Matrix.star_apply, h]
  by_cases hij : σ.symm i = j
  · subst hij; simp
  · have : ¬ σ j = i := fun h2 => hij (by rw [← h2]; simp)
    rw [if_neg this, if_neg hij, star_zero]

theorem norm_one_of_pow {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ^ m = 1) : ‖z‖ = 1 := by
  have h1 : ‖z‖ ^ m = 1 := by rw [← norm_pow, hz, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp h1

theorem unitary_of_memM {m n : ℕ} (hm : 1 ≤ m) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ OMA.S_mo_424864.M m n) : U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  rw [memM] at hU
  obtain ⟨σ, d, hd, h⟩ := hU
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.star_apply, h]
  have key : ∀ x : Fin n, (star (if σ x = i then d i else 0)) * (if σ x = j then d j else 0)
      = if x = σ.symm i then (if i = j then 1 else 0) else 0 := by
    intro x
    by_cases hx : σ x = i
    · have : x = σ.symm i := by rw [← hx]; simp
      rw [if_pos hx, if_pos this]
      by_cases hij : i = j
      · subst hij
        rw [if_pos hx, if_pos rfl, Complex.star_def, Complex.conj_mul', norm_one_of_pow hm (hd _)]
        simp
      · rw [if_neg (by rw [hx]; exact hij), if_neg hij, mul_zero]
    · have : ¬ x = σ.symm i := fun h2 => hx (by rw [h2]; simp)
      rw [if_neg hx, if_neg this, star_zero, zero_mul]
  simp only [key]
  rw [Finset.sum_ite_eq']
  simp [Matrix.one_apply]

theorem one_memM {m n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ OMA.S_mo_424864.M m n := by
  rw [memM]
  refine ⟨1, fun _ => 1, fun _ => one_pow _, fun i j => ?_⟩
  rw [Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

noncomputable def phi (m n : ℕ) (p : Equiv.Perm (Fin n) × (Fin n → rootsOfUnity m ℂ)) :
    Matrix (Fin n) (Fin n) ℂ :=
  p.1.permMatrix ℂ * Matrix.diagonal (fun i => ((p.2 i : ℂˣ) : ℂ))

theorem phi_inj (m n : ℕ) : Function.Injective (phi m n) := by
  rintro ⟨σ, c⟩ ⟨τ, c'⟩ h
  have he : ∀ i j, (if σ i = j then ((c j : ℂˣ) : ℂ) else 0)
      = (if τ i = j then ((c' j : ℂˣ) : ℂ) else 0) := by
    intro i j
    have := congrFun (congrFun h i) j
    simp only [phi] at this
    rw [entry, entry] at this
    exact this
  have hst : σ = τ := by
    ext i
    have := he i (σ i)
    rw [if_pos rfl] at this
    by_contra hne
    rw [if_neg (fun h2 => hne (congrArg Fin.val h2.symm))] at this
    exact (c (σ i) : ℂˣ).ne_zero this
  subst hst
  have hc : c = c' := by
    funext j
    have := he (σ.symm j) j
    simp only [Equiv.apply_symm_apply, if_true] at this
    exact Subtype.ext (Units.ext this)
  rw [hc]

theorem range_phi {m n : ℕ} (hm : 1 ≤ m) : Set.range (phi m n) = OMA.S_mo_424864.M m n := by
  ext A
  constructor
  · rintro ⟨⟨σ, c⟩, rfl⟩
    refine ⟨σ, fun i => ((c i : ℂˣ) : ℂ), fun i => ?_, rfl⟩
    exact (mem_rootsOfUnity' m (c i : ℂˣ)).mp (c i).2
  · rintro ⟨σ, d, hd, rfl⟩
    have hne : ∀ i, d i ≠ 0 := by
      intro i h0
      have := hd i
      rw [h0, zero_pow (by omega)] at this
      exact zero_ne_one this
    refine ⟨⟨σ, fun i => ⟨Units.mk0 (d i) (hne i), (mem_rootsOfUnity' m _).mpr (hd i)⟩⟩, ?_⟩
    rfl

end OMA.P424864

theorem OMA.solution : type_of% @OMA.S_mo_424864.main := by
  intro m n hm hn
  let H : Subgroup (Matrix.unitaryGroup (Fin n) ℂ) :=
    { carrier := {U | (U : Matrix (Fin n) (Fin n) ℂ) ∈ OMA.S_mo_424864.M m n}
      mul_mem' := fun ha hb => OMA.P424864.mul_memM ha hb
      one_mem' := OMA.P424864.one_memM
      inv_mem' := fun ha => OMA.P424864.star_memM ha }
  refine ⟨H, fun U => Iff.rfl, fun U hU => OMA.P424864.unitary_of_memM hm hU, ?_⟩
  have e : H ≃ OMA.S_mo_424864.M m n :=
    { toFun := fun U => ⟨U.1.1, U.2⟩
      invFun := fun A => ⟨⟨A.1, OMA.P424864.unitary_of_memM hm A.2⟩, A.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : NeZero m := ⟨by omega⟩
  rw [Nat.card_congr e, ← OMA.P424864.range_phi hm, Nat.card_range_of_injective (OMA.P424864.phi_inj m n),
    Nat.card_prod, Nat.card_perm, Nat.card_fun, Complex.card_rootsOfUnity, Nat.card_fin]

