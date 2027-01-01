import OMAStatements.S_mo_323390_c2
import Mathlib

namespace P323390
open OMA.S_mo_323390_c2

/-- If a fibre is separated by a real number whose square is constant on it, it has at most two points. -/
theorem few {X Y : Type} (S : X → Y) (σ : X → ℝ) (h1 : ∀ x y, S x = S y → σ x = σ y → x = y)
    (h2 : ∀ x y, S x = S y → σ x ^ 2 = σ y ^ 2) (n : ℕ) (hn : 2 < n) : ¬ HasNPoint S n := by
  rintro ⟨p, hp⟩
  have h3 : (3 : ℕ∞) ≤ (S ⁻¹' {p}).encard := le_trans (by exact_mod_cast hn) hp
  obtain ⟨t, ht, hc⟩ := Set.exists_subset_encard_eq h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.mp hc
  have hx : S x = p := ht (by simp)
  have hy : S y = p := ht (by simp)
  have hz : S z = p := ht (by simp)
  have a := sq_eq_sq_iff_eq_or_eq_neg.mp (h2 x y (hx.trans hy.symm))
  have b := sq_eq_sq_iff_eq_or_eq_neg.mp (h2 x z (hx.trans hz.symm))
  rcases a with a | a
  · exact hxy (h1 _ _ (hx.trans hy.symm) a)
  rcases b with b | b
  · exact hxz (h1 _ _ (hx.trans hz.symm) b)
  exact hyz (h1 _ _ (hy.trans hz.symm) (by linarith))

theorem sphere (k n : ℕ) (hn : 2 < n) : ¬ Forces (Sph k) k n := by
  intro H
  let S : Sph k → EuclideanSpace ℝ (Fin k) := fun x => WithLp.toLp 2 fun i => x.1 i.castSucc
  have hS : Continuous S := by fun_prop
  have hc : ∀ x y, S x = S y → ∀ i : Fin k, x.1 i.castSucc = y.1 i.castSucc := by
    intro x y h i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin k) => v i) h
  have hs : ∀ x : Sph k, ∑ i : Fin k, x.1 i.castSucc ^ 2 + x.1 (Fin.last k) ^ 2 = 1 := by
    intro x
    have h := x.2
    rw [mem_sphere_zero_iff_norm] at h
    have h' := EuclideanSpace.real_norm_sq_eq x.1
    rw [h, Fin.sum_univ_castSucc] at h'
    linarith
  refine few S (fun x => x.1 (Fin.last k)) ?_ ?_ n hn (H S hS)
  · intro x y h hl
    apply Subtype.ext
    ext i
    refine Fin.lastCases hl (fun j => hc x y h j) i
  · intro x y h
    have a := hs x
    have b := hs y
    simp only [hc x y h] at a
    change x.1 (Fin.last k) ^ 2 = y.1 (Fin.last k) ^ 2
    linarith

theorem csq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  linarith

theorem torus (n : ℕ) (hn : 2 < n) : ¬ Forces (Circle × Circle) 2 n := by
  intro H
  let S : Circle × Circle → EuclideanSpace ℝ (Fin 2) := fun x =>
    WithLp.toLp 2 ![(2 + (x.2 : ℂ).re) * (x.1 : ℂ).re, (2 + (x.2 : ℂ).re) * (x.1 : ℂ).im]
  have hS : Continuous S := by
    apply (PiLp.continuous_toLp 2 _).comp
    refine continuous_pi fun i => ?_
    fin_cases i
    · change Continuous fun x : Circle × Circle => (2 + (x.2 : ℂ).re) * (x.1 : ℂ).re
      fun_prop
    · change Continuous fun x : Circle × Circle => (2 + (x.2 : ℂ).re) * (x.1 : ℂ).im
      fun_prop
  have key : ∀ x y, S x = S y → (x.2 : ℂ).re = (y.2 : ℂ).re ∧ x.1 = y.1 := by
    intro x y h
    have h0 : (2 + (x.2 : ℂ).re) * (x.1 : ℂ).re = (2 + (y.2 : ℂ).re) * (y.1 : ℂ).re :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 : (2 + (x.2 : ℂ).re) * (x.1 : ℂ).im = (2 + (y.2 : ℂ).re) * (y.1 : ℂ).im :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    have px : 0 < 2 + (x.2 : ℂ).re := by nlinarith [csq x.2, sq_nonneg (x.2 : ℂ).im]
    have py : 0 < 2 + (y.2 : ℂ).re := by nlinarith [csq y.2, sq_nonneg (y.2 : ℂ).im]
    have hsq : (2 + (x.2 : ℂ).re) ^ 2 = (2 + (y.2 : ℂ).re) ^ 2 := by
      have e1 : (2 + (x.2 : ℂ).re) ^ 2 =
          ((2 + (x.2 : ℂ).re) * (x.1 : ℂ).re) ^ 2 + ((2 + (x.2 : ℂ).re) * (x.1 : ℂ).im) ^ 2 := by
        linear_combination -(2 + (x.2 : ℂ).re) ^ 2 * csq x.1
      rw [e1, h0, h1]
      linear_combination (2 + (y.2 : ℂ).re) ^ 2 * csq y.1
    have hr : 2 + (x.2 : ℂ).re = 2 + (y.2 : ℂ).re := (sq_eq_sq₀ px.le py.le).mp hsq
    refine ⟨by linarith, Circle.ext (Complex.ext ?_ ?_)⟩
    · rw [hr] at h0
      exact mul_left_cancel₀ py.ne' h0
    · rw [hr] at h1
      exact mul_left_cancel₀ py.ne' h1
  refine few S (fun x => (x.2 : ℂ).im) ?_ ?_ n hn (H S hS)
  · intro x y h hl
    obtain ⟨a, b⟩ := key x y h
    exact Prod.ext b (Circle.ext (Complex.ext a hl))
  · intro x y h
    have a := csq x.2
    have b := csq y.2
    rw [(key x y h).1] at a
    change (x.2 : ℂ).im ^ 2 = (y.2 : ℂ).im ^ 2
    linarith

theorem circle2 (S : Sph 1 → EuclideanSpace ℝ (Fin 1)) (hS : Continuous S) :
    ∃ x : Sph 1, S x = S (-x) := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hc : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1) :=
    isConnected_sphere hr 0 zero_le_one
  have : ConnectedSpace (Sph 1) := isConnected_iff_connectedSpace.mp hc
  let g : Sph 1 → ℝ := fun x => S x 0 - S (-x) 0
  have hg : Continuous g := by
    have h1 : Continuous fun x => S x 0 := by fun_prop
    have h2 : Continuous fun x : Sph 1 => S (-x) 0 := h1.comp continuous_neg
    exact h1.sub h2
  obtain ⟨x0⟩ : Nonempty (Sph 1) := inferInstance
  have hodd : g (-x0) = -g x0 := by simp [g]
  obtain ⟨x, hx⟩ : ∃ x, g x = 0 := by
    rcases le_total (g x0) 0 with h | h
    · exact mem_range_of_exists_le_of_exists_ge hg ⟨x0, h⟩ ⟨-x0, by rw [hodd]; linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hg ⟨-x0, by rw [hodd]; linarith⟩ ⟨x0, h⟩
  refine ⟨x, ?_⟩
  ext i
  rw [Subsingleton.elim i 0]
  exact sub_eq_zero.mp hx

end P323390

open OMA.S_mo_323390_c2 P323390 in
theorem OMA.solution : type_of% @OMA.S_mo_323390_c2.main := by
  refine ⟨sphere, torus, fun n => ⟨fun H => ?_, fun hn S hS => ?_⟩⟩
  · by_contra h
    exact sphere 1 n (by omega) H
  · obtain ⟨x, hx⟩ := circle2 S hS
    refine ⟨S x, ?_⟩
    have hne : x ≠ -x := by
      intro h
      have h1 : x.1 = -x.1 := congrArg Subtype.val h
      have h2 : x.1 = 0 := by
        have h4 : (2 : ℝ) • x.1 = 0 := by
          rw [two_smul]
          nth_rewrite 1 [h1]
          exact neg_add_cancel _
        exact (smul_eq_zero.mp h4).resolve_left two_ne_zero
      have h3 := x.2
      rw [mem_sphere_zero_iff_norm, h2, norm_zero] at h3
      exact zero_ne_one h3
    calc (n : ℕ∞) ≤ 2 := by exact_mod_cast hn
      _ = ({x, -x} : Set (Sph 1)).encard := (Set.encard_pair hne).symm
      _ ≤ _ := Set.encard_le_encard (by
        rintro y (rfl | rfl)
        · rfl
        · exact hx.symm)
