import OMAStatements.S_mo_173062
import Mathlib

namespace OMA_H_S
open MvPolynomial OMA.S_mo_173062

universe u
variable {K : Type u} [CommRing K] {d : ℕ}

theorem part1 (n : ℕ) : alternantIdeal K n d ≤ diagonalUnionIdeal K n d := by
  unfold alternantIdeal diagonalUnionIdeal
  rw [Ideal.span_le]
  rintro _ ⟨f, rfl⟩
  simp only [SetLike.mem_coe, Ideal.mem_iInf]
  intro a b hab
  let σ : Coord K n d →ₐ[K] Coord K n d := rename (fun p => (if p.1 = b then a else p.1, p.2))
  have h : (Ideal.Quotient.mkₐ K (diagonalIdeal K n d a b)).comp σ =
      Ideal.Quotient.mkₐ K (diagonalIdeal K n d a b) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨c, i⟩
    simp only [σ, AlgHom.comp_apply, rename_X, Ideal.Quotient.mkₐ_eq_mk]
    by_cases hc : c = b
    · subst hc
      simp only [if_true]
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨i, rfl⟩
    · simp [hc]
  have h0 : σ (alternant K n d f) = 0 := by
    unfold alternant
    rw [AlgHom.map_det]
    apply Matrix.det_zero_of_row_eq (ne_of_lt hab)
    funext j
    simp [σ, atPoint, rename_rename, Function.comp_def, ne_of_lt hab]
  have := AlgHom.congr_fun h (alternant K n d f)
  rw [AlgHom.comp_apply, h0, map_zero] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mp this.symm

noncomputable def U (i : Fin d) : Coord K 3 d := X (1, i)
noncomputable def V (i : Fin d) : Coord K 3 d := X (2, i)

def gens : Set (Coord K 3 d) :=
  {p | (∃ i j, p = U i * V j - U j * V i) ∨ (∃ i j k, p = U i * V j * (U k - V k))}

noncomputable def r : Coord K 3 d →ₗ[K] Coord K 3 d := by
  classical
  exact (basisMonomials (Fin 3 × Fin d) K).constr K (fun s =>
    if h : ∃ k : Fin d, s (1, k) ≠ 0 then
      (V h.choose : Coord K 3 d) * monomial (s - Finsupp.single (1, h.choose) 1) (1:K) else 0)

theorem r_spec (q : Coord K 3 d) (j : Fin d) :
    V j * q - r (U j * q) ∈ Ideal.span (gens (K := K) (d := d)) := by
  classical
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, mul_add, map_add, add_sub_add_comm]
    exact add_mem hp hq
  | monomial m a =>
    have hU : U j * monomial m a = a • monomial (m + Finsupp.single (1, j) 1) (1:K) := by
      rw [U, X, monomial_mul, one_mul, smul_monomial, smul_eq_mul, mul_one, add_comm]
    have hex : ∃ k : Fin d, (m + Finsupp.single ((1 : Fin 3), j) 1 : Fin 3 × Fin d →₀ ℕ) (1, k) ≠ 0 :=
      ⟨j, by simp⟩
    have hr : r (monomial (m + Finsupp.single (1, j) 1) (1:K)) =
        V hex.choose * monomial (m + Finsupp.single (1, j) 1 - Finsupp.single (1, hex.choose) 1) 1 := by
      have := (basisMonomials (Fin 3 × Fin d) K).constr_basis K (fun s =>
        if h : ∃ k : Fin d, s (1, k) ≠ 0 then
          (V h.choose : Coord K 3 d) * monomial (s - Finsupp.single (1, h.choose) 1) (1:K) else 0)
        (m + Finsupp.single (1, j) 1)
      rw [coe_basisMonomials] at this
      unfold r
      rw [this, dif_pos hex]
    rw [hU, map_smul, hr]
    have hk := hex.choose_spec
    generalize hex.choose = k at hk ⊢
    by_cases hkj : k = j
    · subst hkj
      have e3 : monomial m a = a • monomial m (1:K) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [add_tsub_cancel_right, e3, mul_smul_comm, sub_self]
      exact zero_mem _
    · have hm : m (1, k) ≠ 0 := by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp [hkj]), add_zero] at hk
        exact hk
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + Finsupp.single (1, k) 1 :=
        ⟨m - Finsupp.single (1, k) 1, (tsub_add_cancel_of_le (by
          rw [Finsupp.single_le_iff]; omega)).symm⟩
      have e1 : m' + Finsupp.single ((1:Fin 3), k) 1 + Finsupp.single (1, j) 1 - Finsupp.single (1, k) 1
          = m' + Finsupp.single (1, j) 1 := by
        rw [add_right_comm, add_tsub_cancel_right]
      have e2 : ∀ (l : Fin d) (b : K), monomial (m' + Finsupp.single (1, l) 1) b = monomial m' b * U l := by
        intro l b
        rw [U, X, monomial_mul, mul_one]
      have e3 : monomial m' a = a • monomial m' (1:K) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [e1, e2, e2, e3]
      have : V j * (a • monomial m' (1:K) * U k) - a • (V k * (monomial m' 1 * U j))
          = (a • monomial m' (1:K)) * (U k * V j - U j * V k) := by
        simp only [Algebra.smul_def]; ring
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨k, j, rfl⟩))

noncomputable def σ : Coord K 3 d →ₐ[K] Coord K 3 d :=
  aeval (fun p => if p.1 = 2 then X (1, p.2) else X p)

theorem σ_spec (c : Coord K 3 d) (i j : Fin d) :
    U i * V j * c - U i * V j * σ c ∈ Ideal.span (gens (K := K) (d := d)) := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [σ]
  | add p q hp hq =>
    rw [map_add, mul_add, mul_add, add_sub_add_comm]
    exact add_mem hp hq
  | mul_X p n hp =>
    obtain ⟨a, k⟩ := n
    rw [map_mul]
    by_cases ha : a = 2
    · subst ha
      have h1 : σ (X (2, k) : Coord K 3 d) = U k := by simp [σ, U]
      rw [h1]
      have : U i * V j * (p * X (2, k)) - U i * V j * (σ p * U k)
          = V k * (U i * V j * p - U i * V j * σ p) - σ p * (U i * V j * (U k - V k)) := by
        unfold V; ring
      rw [this]
      exact sub_mem (Ideal.mul_mem_left _ _ hp)
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨i, j, k, rfl⟩)))
    · have h1 : σ (X (a, k) : Coord K 3 d) = X (a, k) := by simp [σ, ha]
      rw [h1]
      have : U i * V j * (p * X (a, k)) - U i * V j * (σ p * X (a, k))
          = X (a, k) * (U i * V j * p - U i * V j * σ p) := by ring
      rw [this]
      exact Ideal.mul_mem_left _ _ hp

theorem key (P : Coord K 3 d) (h1 : P ∈ Ideal.span (Set.range (U (K := K) (d := d))))
    (h2 : P ∈ Ideal.span (Set.range (V (K := K) (d := d))))
    (h3 : σ P = 0) : P ∈ Ideal.span (gens (K := K) (d := d)) := by
  classical
  have hN : P ∈ Ideal.span (Set.range (fun p : Fin d × Fin d => (U p.1 * V p.2 : Coord K 3 d))) := by
    have e : ∀ a : Fin 3, Set.range (fun i : Fin d => (X (a, i) : Coord K 3 d))
        = X '' (Set.range (fun i : Fin d => (a, i))) := by
      intro a; rw [← Set.range_comp]; rfl
    have h1' : P ∈ Ideal.span (X '' (Set.range (fun i : Fin d => ((1 : Fin 3), i)))) := by
      rw [← e]; exact h1
    have h2' : P ∈ Ideal.span (X '' (Set.range (fun i : Fin d => ((2 : Fin 3), i)))) := by
      rw [← e]; exact h2
    rw [mem_ideal_span_X_image] at h1' h2'
    rw [P.as_sum]
    refine sum_mem (fun m hm => ?_)
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h1' m hm
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h2' m hm
    replace hi : m (1, i) ≠ 0 := hi
    replace hj : m (2, j) ≠ 0 := hj
    have hle : Finsupp.single ((1 : Fin 3), i) 1 + Finsupp.single (2, j) 1 ≤ m := by
      intro x
      rw [Finsupp.add_apply]
      by_cases a : x = (1, i)
      · subst a
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by simp)]
        omega
      · by_cases b : x = (2, j)
        · subst b
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne a]
          omega
        · rw [Finsupp.single_eq_of_ne a, Finsupp.single_eq_of_ne b]
          omega
    have : monomial m (coeff m P) = monomial (m - (Finsupp.single (1, i) 1 + Finsupp.single (2, j) 1)) (coeff m P)
        * (U i * V j) := by
      rw [U, V, X, X, monomial_mul, monomial_mul, mul_one, mul_one, tsub_add_cancel_of_le hle]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(i, j), rfl⟩)
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hN
  rw [Fintype.sum_prod_type_right] at hc
  let q : Fin d → Coord K 3 d := fun j => ∑ i, U i * σ (c (i, j))
  have hq : ∑ j, U j * q j = 0 := by
    rw [← h3, ← hc, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have a : σ (U i : Coord K 3 d) = U i := by simp [σ, U]
    have b : σ (V j : Coord K 3 d) = U j := by simp [σ, U, V]
    rw [map_mul, map_mul, a, b]; ring
  have hA : P - ∑ j, V j * q j ∈ Ideal.span (gens (K := K) (d := d)) := by
    rw [← hc, ← Finset.sum_sub_distrib]
    refine sum_mem (fun j _ => ?_)
    simp only [q]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_mem (fun i _ => ?_)
    have := σ_spec (c (i, j)) i j
    convert this using 1
    ring
  have hB : ∑ j, V j * q j ∈ Ideal.span (gens (K := K) (d := d)) := by
    have : ∑ j, V j * q j = ∑ j, (V j * q j - r (U j * q j)) := by
      rw [Finset.sum_sub_distrib, ← map_sum, hq, map_zero, sub_zero]
    rw [this]
    exact sum_mem (fun j _ => r_spec _ _)
  simpa using add_mem hA hB

noncomputable def φ : Coord K 3 d →ₐ[K] Coord K 3 d :=
  aeval (fun p => if p.1 = 0 then X p else X (0, p.2) + X p)
noncomputable def ψ : Coord K 3 d →ₐ[K] Coord K 3 d :=
  aeval (fun p => if p.1 = 0 then X p else X p - X (0, p.2))

theorem three : diagonalUnionIdeal K 3 d ≤ alternantIdeal K 3 d := by
  intro p hp
  unfold diagonalUnionIdeal at hp
  simp only [Ideal.mem_iInf] at hp
  have hid : (ψ : Coord K 3 d →ₐ[K] Coord K 3 d).comp (φ : Coord K 3 d →ₐ[K] Coord K 3 d) = AlgHom.id K (Coord K 3 d) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨a, i⟩
    by_cases ha : a = 0
    · simp [φ, ψ, ha]
    · simp [φ, ψ, ha]
  have hp' : p = (ψ : Coord K 3 d →ₐ[K] Coord K 3 d) ((φ : Coord K 3 d →ₐ[K] Coord K 3 d) p) := by rw [← AlgHom.comp_apply, hid, AlgHom.id_apply]
  have m01 : (φ : Coord K 3 d →ₐ[K] Coord K 3 d) p ∈ Ideal.span (Set.range (U (K := K) (d := d))) := by
    have : diagonalIdeal K 3 d 0 1 ≤ (Ideal.span (Set.range (U (K := K) (d := d)))).comap (φ : Coord K 3 d →ₐ[K] Coord K 3 d) := by
      unfold diagonalIdeal
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have : (φ : Coord K 3 d →ₐ[K] Coord K 3 d) (X (0, i) - X (1, i)) = - U i := by simp [φ, U]
      rw [SetLike.mem_coe, Ideal.mem_comap, this]
      exact neg_mem (Ideal.subset_span ⟨i, rfl⟩)
    exact Ideal.mem_comap.mp (this (hp 0 1 (by decide)))
  have m02 : (φ : Coord K 3 d →ₐ[K] Coord K 3 d) p ∈ Ideal.span (Set.range (V (K := K) (d := d))) := by
    have : diagonalIdeal K 3 d 0 2 ≤ (Ideal.span (Set.range (V (K := K) (d := d)))).comap (φ : Coord K 3 d →ₐ[K] Coord K 3 d) := by
      unfold diagonalIdeal
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have : (φ : Coord K 3 d →ₐ[K] Coord K 3 d) (X (0, i) - X (2, i)) = - V i := by simp [φ, V]
      rw [SetLike.mem_coe, Ideal.mem_comap, this]
      exact neg_mem (Ideal.subset_span ⟨i, rfl⟩)
    exact Ideal.mem_comap.mp (this (hp 0 2 (by decide)))
  have m12 : σ ((φ : Coord K 3 d →ₐ[K] Coord K 3 d) p) = 0 := by
    have : diagonalIdeal K 3 d 1 2 ≤ RingHom.ker (σ.comp (φ : Coord K 3 d →ₐ[K] Coord K 3 d)) := by
      unfold diagonalIdeal
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      simp [φ, σ]
    have h9 := RingHom.mem_ker.mp (this (hp 1 2 (by decide)))
    rwa [AlgHom.comp_apply] at h9
  have hJ := key _ m01 m02 m12
  have hle : Ideal.span (gens (K := K) (d := d)) ≤ (alternantIdeal K 3 d).comap (ψ : Coord K 3 d →ₐ[K] Coord K 3 d) := by
    rw [Ideal.span_le]
    have alt : ∀ f g : MvPolynomial (Fin d) K,
        (atPoint K 3 d f 1 - atPoint K 3 d f 0) * (atPoint K 3 d g 2 - atPoint K 3 d g 0)
        - (atPoint K 3 d g 1 - atPoint K 3 d g 0) * (atPoint K 3 d f 2 - atPoint K 3 d f 0)
          ∈ alternantIdeal K 3 d := by
      intro f g
      refine Ideal.subset_span ⟨![1, f, g], ?_⟩
      unfold alternant
      rw [Matrix.det_fin_three]
      simp [atPoint]
      ring
    have hu : ∀ i : Fin d, (ψ : Coord K 3 d →ₐ[K] Coord K 3 d) (U i) = X (1, i) - X (0, i) := by intro i; simp [ψ, U]
    have hv : ∀ i : Fin d, (ψ : Coord K 3 d →ₐ[K] Coord K 3 d) (V i) = X (2, i) - X (0, i) := by intro i; simp [ψ, V]
    have minor : ∀ i j : Fin d, (ψ : Coord K 3 d →ₐ[K] Coord K 3 d) (U i * V j - U j * V i) ∈ alternantIdeal K 3 d := by
      intro i j
      have := alt (X i) (X j)
      simp only [atPoint, rename_X] at this
      simpa only [map_sub, map_mul, hu, hv] using this
    rintro x (⟨i, j, rfl⟩ | ⟨i, j, k, rfl⟩)
    · exact minor i j
    · rw [SetLike.mem_coe, Ideal.mem_comap]
      have C := alt (X j) (X i * X k)
      simp only [atPoint, map_mul, rename_X] at C
      have m1 := Ideal.mul_mem_left _ (X (0, i) : Coord K 3 d) (minor j k)
      have m2 := Ideal.mul_mem_left _ (X (0, k) : Coord K 3 d) (minor j i)
      have m3 := Ideal.mul_mem_left _ (X (2, k) - X (0, k) : Coord K 3 d) (minor j i)
      have := sub_mem m3 (sub_mem (sub_mem C m1) m2)
      convert this using 1
      simp only [map_sub, map_mul, hu, hv]
      ring
  rw [hp']
  exact Ideal.mem_comap.mp (hle hJ)

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_173062.main := by
  intro K _ d
  refine ⟨fun n => OMA_H_S.part1 n, fun n hn => le_antisymm (OMA_H_S.part1 n) ?_⟩
  open OMA.S_mo_173062 MvPolynomial in
  match n, hn with
  | 0, _ =>
    have : (1 : Coord K 0 d) ∈ alternantIdeal K 0 d :=
      Ideal.subset_span ⟨fun a => a.elim0, by simp [alternant]⟩
    rw [(Ideal.eq_top_iff_one _).mpr this]
    exact le_top
  | 1, _ =>
    have : (1 : Coord K 1 d) ∈ alternantIdeal K 1 d :=
      Ideal.subset_span ⟨fun _ => 1, by simp [alternant, atPoint]⟩
    rw [(Ideal.eq_top_iff_one _).mpr this]
    exact le_top
  | 2, _ =>
    intro p hp
    unfold diagonalUnionIdeal at hp
    simp only [Ideal.mem_iInf] at hp
    have : diagonalIdeal K 2 d 0 1 ≤ alternantIdeal K 2 d := by
      unfold diagonalIdeal
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have h : alternant K 2 d ![1, X i] ∈ alternantIdeal K 2 d := Ideal.subset_span ⟨_, rfl⟩
      have e : (X (0, i) - X (1, i) : Coord K 2 d) = - alternant K 2 d ![1, X i] := by
        simp [alternant, Matrix.det_fin_two, atPoint]
      show (X (0, i) - X (1, i) : Coord K 2 d) ∈ alternantIdeal K 2 d
      rw [e]
      exact neg_mem h
    exact this (hp 0 1 (by decide))
  | 3, _ => exact OMA_H_S.three
