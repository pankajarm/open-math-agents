import OMAStatements.S_mo_482706_c2
import Mathlib

namespace RookPf
open OMA.S_mo_482706_c2 Matrix

variable {n : ℕ}

lemma borel_mul {U V : Matrix (Fin n) (Fin n) ℂ} (hU : IsBorel U) (hV : IsBorel V) :
    IsBorel (U * V) := by
  have h1 : U.BlockTriangular id := fun i j h => hU.2 i j h
  have h2 : V.BlockTriangular id := fun i j h => hV.2 i j h
  exact ⟨hU.1.mul hV.1, fun i j h => (h1.mul h2) h⟩

lemma borel_one : IsBorel (1 : Matrix (Fin n) (Fin n) ℂ) :=
  ⟨isUnit_one, fun i j h => one_apply_ne h.ne'⟩

lemma borel_inv {U : Matrix (Fin n) (Fin n) ℂ} (hU : IsBorel U) :
    IsBorel U⁻¹ ∧ U⁻¹ * U = 1 ∧ U * U⁻¹ = 1 := by
  have h1 : U.BlockTriangular id := fun i j h => hU.2 i j h
  have hd := (isUnit_iff_isUnit_det U).mp hU.1
  haveI := U.invertibleOfIsUnitDet hd
  refine ⟨⟨?_, fun i j h => (blockTriangular_inv_of_blockTriangular h1) h⟩,
    nonsing_inv_mul U hd, mul_nonsing_inv U hd⟩
  exact (isUnit_nonsing_inv_iff).mpr hU.1

lemma so_refl (M : Matrix (Fin n) (Fin n) ℂ) : SameOrbit M M :=
  ⟨1, 1, borel_one, borel_one, by simp⟩

lemma so_symm {M N : Matrix (Fin n) (Fin n) ℂ} (h : SameOrbit M N) : SameOrbit N M := by
  obtain ⟨U, V, hU, hV, rfl⟩ := h
  obtain ⟨a, b, -⟩ := borel_inv hU
  obtain ⟨c, -, d⟩ := borel_inv hV
  refine ⟨_, _, a, c, ?_⟩
  calc U⁻¹ * (U * M * V) * V⁻¹ = (U⁻¹ * U) * M * (V * V⁻¹) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [b, d]; simp

lemma so_trans {M N K : Matrix (Fin n) (Fin n) ℂ} (h : SameOrbit M N) (h' : SameOrbit N K) :
    SameOrbit M K := by
  obtain ⟨U, V, hU, hV, rfl⟩ := h
  obtain ⟨U', V', hU', hV', rfl⟩ := h'
  exact ⟨_, _, borel_mul hU' hU, borel_mul hV hV', by simp only [Matrix.mul_assoc]⟩

/-- `1` plus one modified column or row stays invertible when the diagonal is nonzero. -/
lemma borel_of_diag {U : Matrix (Fin n) (Fin n) ℂ} (h : ∀ i j, j < i → U i j = 0)
    (hd : ∀ i, U i i ≠ 0) : IsBorel U := by
  refine ⟨?_, h⟩
  rw [isUnit_iff_isUnit_det, det_of_upperTriangular (fun i j hij => h i j hij)]
  exact (Finset.prod_ne_zero_iff.mpr fun i _ => hd i).isUnit

/-- Columns below `k` are already in rook form. -/
def Part (k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j : Fin n, (j : ℕ) < k → M i j ≠ 0 →
    M i j = 1 ∧ (∀ i', i' ≠ i → M i' j = 0) ∧ ∀ j', j' ≠ j → M i j' = 0

lemma step (k : Fin n) (M : Matrix (Fin n) (Fin n) ℂ) (hM : Part k M) :
    ∃ N, SameOrbit M N ∧ Part (k + 1) N := by
  classical
  by_cases h0 : ∀ i, M i k = 0
  · refine ⟨M, so_refl M, fun i j hj hij => hM i j ?_ hij⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact h
    · exact absurd (Fin.ext h ▸ h0 i) hij
  push Not at h0
  obtain ⟨i₀, hc, hmax⟩ : ∃ i₀, M i₀ k ≠ 0 ∧ ∀ i, i₀ < i → M i k = 0 := by
    let S := Finset.univ.filter fun i => M i k ≠ 0
    have hS : S.Nonempty := by obtain ⟨i, hi⟩ := h0; exact ⟨i, by simp [S, hi]⟩
    refine ⟨S.max' hS, by simpa [S] using S.max'_mem hS, fun i hi => ?_⟩
    by_contra h
    exact absurd (S.le_max' i (by simp [S, h])) (not_le.mpr hi)
  set c := M i₀ k
  have hrow : ∀ j : Fin n, (j : ℕ) < k → M i₀ j = 0 := by
    intro j hj
    by_contra h
    exact hc ((hM i₀ j hj h).2.2 k (fun e => by rw [e] at hj; exact lt_irrefl _ hj))
  let a : Fin n → ℂ := fun i => if i = i₀ then c⁻¹ - 1 else -(M i k) / c
  let b : Fin n → ℂ := fun l => if l = k then 0 else -(c⁻¹ * M i₀ l)
  let U : Matrix (Fin n) (Fin n) ℂ := fun i j => (if i = j then 1 else 0) + if j = i₀ then a i else 0
  let V : Matrix (Fin n) (Fin n) ℂ := fun i l => (if i = l then 1 else 0) + if i = k then b l else 0
  have hU : IsBorel U := by
    apply borel_of_diag
    · intro i j hij
      by_cases hj : j = i₀
      · subst hj; simp [U, a, hij.ne', hmax i hij]
      · simp [U, hij.ne', hj]
    · intro i
      by_cases hi : i = i₀
      · simp [U, a, hi, hc]
      · simp [U, hi]
  have hV : IsBorel V := by
    apply borel_of_diag
    · intro i l hil
      by_cases hi : i = k
      · subst hi; simp [V, b, hil.ne', hil.ne, hrow l hil]
      · simp [V, hil.ne', hi]
    · intro i
      by_cases hi : i = k <;> simp [V, b, hi]
  have e1 : ∀ i l, (U * M) i l = M i l + a i * M i₀ l := by
    intro i l
    rw [Matrix.mul_apply]
    simp [U, add_mul, Finset.sum_add_distrib]
  have e2 : ∀ i l, (U * M * V) i l = (U * M) i l + (U * M) i k * b l := by
    intro i l
    rw [Matrix.mul_apply]
    simp [V, mul_add, Finset.sum_add_distrib]
  have e3 : ∀ i l, (U * M * V) i l =
      if i = i₀ then (if l = k then 1 else 0) else if l = k then 0 else M i l - M i k / c * M i₀ l := by
    intro i l
    rw [e2, e1, e1]
    by_cases hi : i = i₀
    · subst hi
      by_cases hl : l = k
      · subst hl
        have : M i l ≠ 0 := hc
        simp only [a, b, if_true, c]; field_simp; ring
      · have : M i k ≠ 0 := hc
        simp only [a, b, if_true, hl, if_false, c]; field_simp; ring
    · by_cases hl : l = k
      · subst hl
        have : M i₀ l ≠ 0 := hc
        simp only [a, b, hi, if_true, if_false, c]; field_simp; ring
      · have : M i₀ k ≠ 0 := hc
        simp only [a, b, hi, hl, if_false, c]; field_simp; ring
  refine ⟨U * M * V, ⟨U, V, hU, hV, rfl⟩, ?_⟩
  intro i j hj hij
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
  · have hjk : j ≠ k := fun e => by rw [e] at h; exact lt_irrefl _ h
    have hi : i ≠ i₀ := by
      rintro rfl
      rw [e3] at hij; simp [hjk] at hij
    have hcol : ∀ i', i' ≠ i₀ → (U * M * V) i' j = M i' j := by
      intro i' hi'; rw [e3]; simp [hi', hjk, hrow j h]
    rw [hcol i hi] at hij ⊢
    obtain ⟨p, q, r⟩ := hM i j h hij
    refine ⟨p, fun i' hi' => ?_, fun j' hj' => ?_⟩
    · by_cases hi0 : i' = i₀
      · rw [e3]; simp [hi0, hjk]
      · rw [hcol i' hi0, q i' hi']
    · rw [e3, r j' hj', r k hjk.symm]; simp [hi]
  · obtain rfl : j = k := Fin.ext h
    have hi : i = i₀ := by
      by_contra hi; rw [e3] at hij; simp [hi] at hij
    subst hi
    refine ⟨by rw [e3]; simp, fun i' hi' => by rw [e3]; simp [hi'],
      fun j' hj' => by rw [e3]; simp [hj']⟩

lemma exists_rook (M : Matrix (Fin n) (Fin n) ℂ) : ∃ R, IsRook R ∧ SameOrbit M R := by
  have : ∀ k ≤ n, ∃ N, SameOrbit M N ∧ Part k N := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨M, so_refl M, fun i j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨N, h1, h2⟩ := ih (by omega)
      obtain ⟨N', h3, h4⟩ := step ⟨k, hk⟩ N h2
      exact ⟨N', so_trans h1 h3, h4⟩
  obtain ⟨R, h1, h2⟩ := this n le_rfl
  refine ⟨R, ⟨fun i j => ?_, fun i j k hj hk => ?_, fun i j k hi hj => ?_⟩, h1⟩
  · by_cases h : R i j = 0
    · exact Or.inl h
    · exact Or.inr (h2 i j j.2 h).1
  · by_contra h
    have := (h2 i j j.2 (by rw [hj]; exact one_ne_zero)).2.2 k (Ne.symm h)
    rw [hk] at this; exact one_ne_zero this
  · by_contra h
    have := (h2 i k k.2 (by rw [hi]; exact one_ne_zero)).2.1 j (Ne.symm h)
    rw [hj] at this; exact one_ne_zero this

lemma mem_F (i : ℕ) (v : Fin n → ℂ) : v ∈ F n i ↔ ∀ k : Fin n, i ≤ k → v k = 0 := by
  classical
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      intro l hl
      exact Pi.single_eq_of_ne (fun e => by rw [e] at hl; omega) _
    | zero => simp
    | add x y _ _ hx hy => intro k hk; simp [hx k hk, hy k hk]
    | smul a x _ hx => intro k hk; simp [hx k hk]
  · intro h
    have : v = ∑ k, v k • (Pi.single k (1 : ℂ) : Fin n → ℂ) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : (k : ℕ) < i
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    · rw [h k (not_lt.mp hk)]; simp

lemma inj {U : Matrix (Fin n) (Fin n) ℂ} (hU : IsBorel U) : Function.Injective U.mulVecLin := by
  obtain ⟨-, h, -⟩ := borel_inv hU
  intro v w hvw
  have := congrArg (U⁻¹.mulVec) hvw
  simpa [Matrix.mulVec_mulVec, h] using this

lemma finrank_map_inj {f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)} (hf : Function.Injective f)
    (p : Submodule ℂ (Fin n → ℂ)) : Module.finrank ℂ ↥(p.map f) = Module.finrank ℂ ↥p :=
  (Submodule.equivMapOfInjective f hf p).finrank_eq.symm

lemma map_F {U : Matrix (Fin n) (Fin n) ℂ} (hU : IsBorel U) (i : ℕ) :
    (F n i).map U.mulVecLin = F n i := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_F] at hv
    rw [mem_F]
    intro k hk
    rw [mulVecLin_apply, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l < k
    · rw [hU.2 k l hl, zero_mul]
    · rw [hv l (hk.trans (Fin.le_def.mp (not_lt.mp hl))), mul_zero]
  · exact finrank_map_inj (inj hU) _

lemma flag_inv {M N : Matrix (Fin n) (Fin n) ℂ} (h : SameOrbit M N) (i j : ℕ) :
    flagDim M i j = flagDim N i j := by
  obtain ⟨U, V, hU, hV, rfl⟩ := h
  have : (F n j).map (U * M * V).mulVecLin ⊔ F n i
      = ((F n j).map M.mulVecLin ⊔ F n i).map U.mulVecLin := by
    rw [Submodule.map_sup, map_F hU, mulVecLin_mul, mulVecLin_mul, Submodule.map_comp,
      map_F hV, Submodule.map_comp]
  rw [flagDim, flagDim, this, finrank_map_inj (inj hU)]

/-- A rook matrix has a `1` in row `k`, left of column `j`, iff the flag dimension does not jump. -/
lemma rook_flag {R : Matrix (Fin n) (Fin n) ℂ} (hR : IsRook R) (k : Fin n) (j : ℕ) :
    (∃ l : Fin n, (l : ℕ) < j ∧ R k l = 1) ↔ flagDim R (k + 1) j = flagDim R k j := by
  classical
  have hle : F n k ≤ F n (k + 1) := by
    intro v hv; rw [mem_F] at hv ⊢; exact fun l hl => hv l (by omega)
  have hek : (Pi.single k 1 : Fin n → ℂ) ∈ F n (k + 1) :=
    Submodule.subset_span ⟨k, by omega, rfl⟩
  constructor
  · rintro ⟨l, hl, h⟩
    have hm : (Pi.single k 1 : Fin n → ℂ) ∈ (F n j).map R.mulVecLin := by
      refine ⟨Pi.single l 1, Submodule.subset_span ⟨l, hl, rfl⟩, ?_⟩
      ext i
      simp only [mulVecLin_apply, mulVec_single_one, col_apply]
      by_cases hi : i = k
      · subst hi; simp [h]
      · rw [Pi.single_eq_of_ne hi]
        exact (hR.1 i l).resolve_right fun h' => hi (hR.2.2 _ _ _ h' h)
    suffices hs : (F n j).map R.mulVecLin ⊔ F n (k + 1) = (F n j).map R.mulVecLin ⊔ F n k by
      rw [flagDim, flagDim, hs]
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      rw [F, Submodule.span_le]
      rintro _ ⟨m, hm', rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with h1 | h1
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨m, h1, rfl⟩)
      · rw [Fin.ext h1]; exact Submodule.mem_sup_left hm
    · exact sup_le_sup_left hle ((F n j).map R.mulVecLin)
  · intro h
    have heq := Submodule.eq_of_le_of_finrank_eq
      (sup_le_sup_left hle ((F n j).map R.mulVecLin)) h.symm
    have hm : (Pi.single k 1 : Fin n → ℂ) ∈ (F n j).map R.mulVecLin ⊔ F n k := by
      rw [heq]; exact Submodule.mem_sup_right hek
    obtain ⟨_, ⟨w, hw, rfl⟩, f, hf, hs⟩ := Submodule.mem_sup.mp hm
    rw [SetLike.mem_coe, mem_F] at hw
    rw [mem_F] at hf
    have h1 := congrFun hs k
    rw [Pi.add_apply, hf k le_rfl, Pi.single_eq_same, add_zero, mulVecLin_apply, mulVec,
      dotProduct] at h1
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
    refine ⟨l, ?_, (hR.1 k l).resolve_left (left_ne_zero_of_mul hl)⟩
    by_contra hlj
    exact right_ne_zero_of_mul hl (hw l (not_lt.mp hlj))

lemma rook_eq {R S : Matrix (Fin n) (Fin n) ℂ} (hR : IsRook R) (hS : IsRook S)
    (h : ∀ i j : ℕ, i ≤ n → j ≤ n → flagDim R i j = flagDim S i j) : R = S := by
  have key : ∀ (k : Fin n) (j : ℕ), j ≤ n →
      ((∃ l : Fin n, (l : ℕ) < j ∧ R k l = 1) ↔ ∃ l : Fin n, (l : ℕ) < j ∧ S k l = 1) := by
    intro k j hj
    rw [rook_flag hR, rook_flag hS, h _ _ k.2 hj, h _ _ k.2.le hj]
  have sub : ∀ {R S : Matrix (Fin n) (Fin n) ℂ}, IsRook R → (∀ (k : Fin n) (j : ℕ), j ≤ n →
      ((∃ l : Fin n, (l : ℕ) < j ∧ R k l = 1) ↔ ∃ l : Fin n, (l : ℕ) < j ∧ S k l = 1)) →
      ∀ i j, R i j = 1 → S i j = 1 := by
    intro R S hR key i j hij
    obtain ⟨l, hl, hl'⟩ := (key i (j + 1) j.2).mp ⟨j, by omega, hij⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h1 | h1
    · obtain ⟨m, hm, hm'⟩ := (key i j j.2.le).mpr ⟨l, h1, hl'⟩
      rw [hR.2.1 _ _ _ hm' hij] at hm
      exact absurd hm (lt_irrefl _)
    · rw [← Fin.ext h1]; exact hl'
  ext i j
  rcases hR.1 i j with h0 | h1
  · rcases hS.1 i j with h0' | h1'
    · rw [h0, h0']
    · rw [sub hS (fun k j hj => (key k j hj).symm) i j h1', h1']
  · rw [h1, sub hR key i j h1]

lemma rook_rank {R : Matrix (Fin n) (Fin n) ℂ} (hR : IsRook R) :
    R.rank = Nat.card {p : Fin n × Fin n // R p.1 p.2 = 1} := by
  classical
  have hcol : ∀ i j, R i j = 1 → R.col j = Pi.single i 1 := by
    intro i j h
    ext k
    by_cases hk : k = i
    · subst hk; simp [h]
    · rw [Pi.single_eq_of_ne hk, col_apply]
      exact (hR.1 k j).resolve_right fun h' => hk (hR.2.2 _ _ _ h' h)
  let e : {p : Fin n × Fin n // R p.1 p.2 = 1} → (Fin n → ℂ) := fun p => Pi.single p.1.1 1
  have he : LinearIndependent ℂ e := by
    have h0 : LinearIndependent ℂ (fun i : Fin n => (Pi.single i 1 : Fin n → ℂ)) := by
      have := (Pi.basisFun ℂ (Fin n)).linearIndependent
      convert this using 1
      ext i : 1; simp
    refine h0.comp (fun p : {p : Fin n × Fin n // R p.1 p.2 = 1} => p.1.1) ?_
    rintro ⟨⟨i, j⟩, h⟩ ⟨⟨i', j'⟩, h'⟩ hii
    obtain rfl : i = i' := hii
    obtain rfl := hR.2.1 _ _ _ h h'
    rfl
  rw [rank_eq_finrank_span_cols, Nat.card_eq_fintype_card, ← finrank_span_eq_card he]
  suffices hs : Submodule.span ℂ (Set.range R.col) = Submodule.span ℂ (Set.range e) by rw [hs]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases h : ∃ i, R i j = 1
    · obtain ⟨i, hi⟩ := h
      rw [hcol i j hi]; exact Submodule.subset_span ⟨⟨(i, j), hi⟩, rfl⟩
    · push Not at h
      have : R.col j = 0 := by ext i; exact (hR.1 i j).resolve_right (h i)
      rw [this]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨⟨⟨i, j⟩, h⟩, rfl⟩
    exact Submodule.subset_span ⟨j, hcol i j h⟩

end RookPf

open OMA.S_mo_482706_c2 RookPf in
theorem OMA.solution : type_of% @OMA.S_mo_482706_c2.main := by
  intro n M
  obtain ⟨R, hR, hMR⟩ := exists_rook M
  refine ⟨⟨R, ⟨hR, hMR⟩, fun S hS => ?_⟩, fun S hS h => ?_, fun N => ⟨fun h i j _ _ => flag_inv h i j, fun h => ?_⟩⟩
  · exact rook_eq hS.1 hR fun i j _ _ => (flag_inv hS.2 i j).symm.trans (flag_inv hMR i j)
  · rw [← rook_rank hS]
    obtain ⟨U, V, hU, hV, rfl⟩ := h
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det V).mp hV.1),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det U).mp hU.1)]
  · obtain ⟨S, hS, hNS⟩ := exists_rook N
    have : R = S := rook_eq hR hS fun i j hi hj =>
      (flag_inv hMR i j).symm.trans ((h i j hi hj).trans (flag_inv hNS i j))
    exact so_trans hMR (this ▸ so_symm hNS)
