import OMAStatements.S_mo_393704
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Field.Rat

open TensorProduct

noncomputable def mo393704_pair (m n : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 n

lemma mo393704_pair0 (m n : ℕ) : mo393704_pair m n 0 = m := by simp [mo393704_pair]
lemma mo393704_pair1 (m n : ℕ) : mo393704_pair m n 1 = n := by simp [mo393704_pair]

lemma mo393704_rows (k : Type) [Field k] (t : TensorProduct k (PowerSeries k) (PowerSeries k)) :
    ∃ S : Finset (ℕ → k), ∀ m : ℕ,
      (fun n => (OMA.S_mo_393704.prodSeriesMap k t) (mo393704_pair m n)) ∈
        Submodule.span k (S : Set (ℕ → k)) := by
  classical
  induction t using TensorProduct.induction_on with
  | zero =>
    refine ⟨∅, fun m => ?_⟩
    have : (fun n => (OMA.S_mo_393704.prodSeriesMap k 0) (mo393704_pair m n)) = 0 := by
      funext n; rw [map_zero]; rfl
    rw [this]; exact Submodule.zero_mem _
  | tmul f g =>
    refine ⟨{fun n => PowerSeries.coeff n g}, fun m => ?_⟩
    have : (fun n => (OMA.S_mo_393704.prodSeriesMap k (f ⊗ₜ g)) (mo393704_pair m n)) =
        PowerSeries.coeff m f • (fun n => PowerSeries.coeff n g) := by
      funext n
      rw [OMA.S_mo_393704.prodSeriesMap, TensorProduct.lift.tmul]
      show PowerSeries.coeff (mo393704_pair m n 0) f * PowerSeries.coeff (mo393704_pair m n 1) g = _
      rw [mo393704_pair0, mo393704_pair1]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | add x y hx hy =>
    obtain ⟨S, hS⟩ := hx
    obtain ⟨T, hT⟩ := hy
    refine ⟨S ∪ T, fun m => ?_⟩
    have : (fun n => (OMA.S_mo_393704.prodSeriesMap k (x + y)) (mo393704_pair m n)) =
        (fun n => (OMA.S_mo_393704.prodSeriesMap k x) (mo393704_pair m n)) +
        (fun n => (OMA.S_mo_393704.prodSeriesMap k y) (mo393704_pair m n)) := by
      funext n; rw [map_add]; rfl
    rw [this]
    refine Submodule.add_mem _ (Submodule.span_mono ?_ (hS m)) (Submodule.span_mono ?_ (hT m))
    · simp
    · simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393704.main) := by
  intro h
  classical
  let D : MvPowerSeries (Fin 2) ℚ := fun s => if s 0 = s 1 then 1 else 0
  obtain ⟨t, ht⟩ := h ℚ D
  obtain ⟨S, hS⟩ := mo393704_rows ℚ t
  have hrow : ∀ m : ℕ, (fun n => D (mo393704_pair m n)) = Pi.single m (1:ℚ) := by
    intro m
    funext n
    simp only [D, mo393704_pair0, mo393704_pair1, Pi.single_apply]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn, Ne.symm hmn]
  have hle : Set.range (fun m : ℕ => Pi.single m (1:ℚ)) ≤ Submodule.span ℚ (S : Set (ℕ → ℚ)) := by
    rintro _ ⟨m, rfl⟩
    have := hS m
    rw [ht, hrow] at this
    exact this
  have hfin := (Pi.linearIndependent_single_one ℕ ℚ).finite_of_le_span_finite _
    (S : Set (ℕ → ℚ)) hle
  haveI := hfin
  exact not_finite ℕ
