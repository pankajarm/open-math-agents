import OMAStatements.S_mo_290222
import Mathlib.Tactic

namespace OMA.S_mo_290222

-- =========================================================================
-- Part 1: General GKO coset Virasoro theorem
-- =========================================================================

private lemma part1 (V : Type) [AddCommGroup V] [Module ℚ V] (ι : Type)
    (LG LH : ℤ → (V →ₗ[ℚ] V)) (cG cH : ℚ) (JH : ι → ℤ → (V →ₗ[ℚ] V))
    (hVirG : ∀ m n : ℤ,
      (LG m).comp (LG n) - (LG n).comp (LG m) =
        ((m - n : ℤ) : ℚ) • LG (m + n) +
        (if m + n = 0 then (cG / 12) * ((m ^ 3 - m : ℤ) : ℚ) else 0) • LinearMap.id)
    (hVirH : ∀ m n : ℤ,
      (LH m).comp (LH n) - (LH n).comp (LH m) =
        ((m - n : ℤ) : ℚ) • LH (m + n) +
        (if m + n = 0 then (cH / 12) * ((m ^ 3 - m : ℤ) : ℚ) else 0) • LinearMap.id)
    (hGLH : ∀ m n : ℤ,
      (LG m).comp (LH n) - (LH n).comp (LG m) =
        (LH m).comp (LH n) - (LH n).comp (LH m))
    (hGJH : ∀ (a : ι) (m n : ℤ),
      (LG m).comp (JH a n) - (JH a n).comp (LG m) =
        (LH m).comp (JH a n) - (JH a n).comp (LH m)) :
    let Lcoset : ℤ → (V →ₗ[ℚ] V) := fun n => LG n - LH n
    (∀ m n : ℤ, (Lcoset m).comp (LH n) = (LH n).comp (Lcoset m)) ∧
    (∀ (a : ι) (m n : ℤ), (Lcoset m).comp (JH a n) = (JH a n).comp (Lcoset m)) ∧
    (∀ m n : ℤ,
      (Lcoset m).comp (Lcoset n) - (Lcoset n).comp (Lcoset m) =
        ((m - n : ℤ) : ℚ) • Lcoset (m + n) +
        (if m + n = 0 then ((cG - cH) / 12) * ((m ^ 3 - m : ℤ) : ℚ) else 0) • LinearMap.id) ∧
    (∀ (hH : ℚ) (v : V),
      (∀ a : ι, ∀ n : ℤ, 0 < n → JH a n v = 0) →
      (∀ n : ℤ, 0 < n → LH n v = 0) →
      LH 0 v = hH • v →
      ∀ m : ℤ,
        (∀ a : ι, ∀ n : ℤ, 0 < n → JH a n (Lcoset m v) = 0) ∧
        (∀ n : ℤ, 0 < n → LH n (Lcoset m v) = 0) ∧
        LH 0 (Lcoset m v) = hH • Lcoset m v) ∧
    (∀ (hG hH : ℚ) (d : ℕ) (v : V),
      (∀ n : ℤ, 0 < n → LH n v = 0) →
      LH 0 v = hH • v →
      LG 0 v = (hG + (d : ℚ)) • v →
      Lcoset 0 v = (hG - hH + (d : ℚ)) • v ∧
      ((∀ n : ℤ, 0 < n → Lcoset n v = 0) ↔ (∀ n : ℤ, 0 < n → LG n v = 0))) := by
  intro Lcoset
  have hcommLH : ∀ m n : ℤ, (Lcoset m).comp (LH n) = (LH n).comp (Lcoset m) := by
    intro m n
    apply sub_eq_zero.mp
    dsimp [Lcoset]
    rw [LinearMap.sub_comp, LinearMap.comp_sub]
    have h := sub_eq_zero.mpr (hGLH m n)
    abel_nf at h ⊢
    exact h
  have hcommJH : ∀ (a : ι) (m n : ℤ), (Lcoset m).comp (JH a n) = (JH a n).comp (Lcoset m) := by
    intro a m n
    apply sub_eq_zero.mp
    dsimp [Lcoset]
    rw [LinearMap.sub_comp, LinearMap.comp_sub]
    have h := sub_eq_zero.mpr (hGJH a m n)
    abel_nf at h ⊢
    exact h
  have hVirC : ∀ m n : ℤ,
      (Lcoset m).comp (Lcoset n) - (Lcoset n).comp (Lcoset m) =
        ((m - n : ℤ) : ℚ) • Lcoset (m + n) +
        (if m + n = 0 then ((cG - cH) / 12) * ((m ^ 3 - m : ℤ) : ℚ) else 0) • LinearMap.id := by
    intro m n
    have h1 : (Lcoset m).comp (Lcoset n) - (Lcoset n).comp (Lcoset m) =
        ((LG m).comp (LG n) - (LG n).comp (LG m)) -
        ((LH m).comp (LH n) - (LH n).comp (LH m)) := by
      have hmn := hGLH m n
      have hnm := hGLH n m
      dsimp [Lcoset]
      rw [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_sub,
        LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_sub]
      -- Use hmn and hnm
      have h1' : (LG m).comp (LH n) - (LH n).comp (LG m) - ((LH m).comp (LH n) - (LH n).comp (LH m)) = 0 :=
        sub_eq_zero.mpr hmn
      have h2' : (LG n).comp (LH m) - (LH m).comp (LG n) - ((LH n).comp (LH m) - (LH m).comp (LH n)) = 0 :=
        sub_eq_zero.mpr hnm
      apply sub_eq_zero.mp
      calc
        ((LG m).comp (LG n) - (LG m).comp (LH n) - ((LH m).comp (LG n) - (LH m).comp (LH n)) -
          ((LG n).comp (LG m) - (LG n).comp (LH m) - ((LH n).comp (LG m) - (LH n).comp (LH m)))) -
          ((LG m).comp (LG n) - (LG n).comp (LG m) - ((LH m).comp (LH n) - (LH n).comp (LH m)))
            = -((LG m).comp (LH n) - (LH n).comp (LG m) - ((LH m).comp (LH n) - (LH n).comp (LH m))) +
              ((LG n).comp (LH m) - (LH m).comp (LG n) - ((LH n).comp (LH m) - (LH m).comp (LH n))) := by
                abel
        _ = 0 := by rw [h1', h2', neg_zero, add_zero]
    rw [h1, hVirG m n, hVirH m n]
    dsimp [Lcoset]
    split_ifs with h0
    · rw [smul_sub]
      have hsc : ((cG - cH) / 12) * ((m ^ 3 - m : ℤ) : ℚ) =
          (cG / 12) * ((m ^ 3 - m : ℤ) : ℚ) - (cH / 12) * ((m ^ 3 - m : ℤ) : ℚ) := by ring
      rw [hsc, sub_smul]
      abel
    · simp only [zero_smul, add_zero, smul_sub]
  refine ⟨hcommLH, hcommJH, hVirC, ?_, ?_⟩
  · intro hH v hJHv hLHv hLH0 m
    refine ⟨?_, ?_, ?_⟩
    · intro a n hn
      have h := LinearMap.congr_fun (hcommJH a m n) v
      simp only [LinearMap.comp_apply] at h
      rw [← h, hJHv a n hn, map_zero]
    · intro n hn
      have h := LinearMap.congr_fun (hcommLH m n) v
      simp only [LinearMap.comp_apply] at h
      rw [← h, hLHv n hn, map_zero]
    · have h := LinearMap.congr_fun (hcommLH m 0) v
      simp only [LinearMap.comp_apply] at h
      rw [← h, hLH0, map_smul]
  · intro hG hH d v hLHv hLH0 hLG0
    constructor
    · change LG 0 v - LH 0 v = (hG - hH + (d : ℚ)) • v
      rw [hLG0, hLH0, ← sub_smul]
      congr 1; ring
    · constructor
      · intro hC n hn
        have h : LG n v - LH n v = 0 := hC n hn
        rw [hLHv n hn, sub_zero] at h
        exact h
      · intro hG n hn
        change LG n v - LH n v = 0
        rw [hG n hn, hLHv n hn, sub_self]

-- =========================================================================
-- Part 2: Lie superalgebra gl(M|N)
-- =========================================================================

private lemma superTrace_mul_comm {M N : ℕ} (pX pY : Bool)
    (X Y : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ)
    (hX : isHomog pX X) (hY : isHomog pY Y) :
    superTrace (X * Y) = (if pX && pY then (-1 : ℚ) else 1) * superTrace (Y * X) := by
  have hXY : superTrace (X * Y) =
      (∑ i : Fin M, ∑ k : Fin M, X (Sum.inl i) (Sum.inl k) * Y (Sum.inl k) (Sum.inl i)) +
      (∑ i : Fin M, ∑ k : Fin N, X (Sum.inl i) (Sum.inr k) * Y (Sum.inr k) (Sum.inl i)) -
      (∑ j : Fin N, ∑ k : Fin M, X (Sum.inr j) (Sum.inl k) * Y (Sum.inl k) (Sum.inr j)) -
      (∑ j : Fin N, ∑ k : Fin N, X (Sum.inr j) (Sum.inr k) * Y (Sum.inr k) (Sum.inr j)) := by
    simp only [superTrace, Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_add_distrib]
    ring
  have hYX : superTrace (Y * X) =
      (∑ i : Fin M, ∑ k : Fin M, Y (Sum.inl i) (Sum.inl k) * X (Sum.inl k) (Sum.inl i)) +
      (∑ i : Fin M, ∑ k : Fin N, Y (Sum.inl i) (Sum.inr k) * X (Sum.inr k) (Sum.inl i)) -
      (∑ j : Fin N, ∑ k : Fin M, Y (Sum.inr j) (Sum.inl k) * X (Sum.inl k) (Sum.inr j)) -
      (∑ j : Fin N, ∑ k : Fin N, Y (Sum.inr j) (Sum.inr k) * X (Sum.inr k) (Sum.inr j)) := by
    simp only [superTrace, Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_add_distrib]
    ring
  have hMM : (∑ i : Fin M, ∑ k : Fin M, X (Sum.inl i) (Sum.inl k) * Y (Sum.inl k) (Sum.inl i)) =
      (∑ i : Fin M, ∑ k : Fin M, Y (Sum.inl i) (Sum.inl k) * X (Sum.inl k) (Sum.inl i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hNN : (∑ j : Fin N, ∑ k : Fin N, X (Sum.inr j) (Sum.inr k) * Y (Sum.inr k) (Sum.inr j)) =
      (∑ j : Fin N, ∑ k : Fin N, Y (Sum.inr j) (Sum.inr k) * X (Sum.inr k) (Sum.inr j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hMN : (∑ i : Fin M, ∑ k : Fin N, X (Sum.inl i) (Sum.inr k) * Y (Sum.inr k) (Sum.inl i)) =
      (∑ j : Fin N, ∑ k : Fin M, Y (Sum.inr j) (Sum.inl k) * X (Sum.inl k) (Sum.inr j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hNM : (∑ j : Fin N, ∑ k : Fin M, X (Sum.inr j) (Sum.inl k) * Y (Sum.inl k) (Sum.inr j)) =
      (∑ i : Fin M, ∑ k : Fin N, Y (Sum.inl i) (Sum.inr k) * X (Sum.inr k) (Sum.inl i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  cases pX <;> cases pY <;> simp only [isHomog, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
    Bool.false_and, Bool.and_true] at hX hY ⊢
  · rw [hXY, hYX, hMM, hNN]
    simp [hX.1, hX.2, hY.1, hY.2]
  · rw [hXY, hYX]
    simp [hX.1, hX.2, hY.1, hY.2]
  · rw [hXY, hYX]
    simp [hX.1, hX.2, hY.1, hY.2]
  · rw [hXY, hYX, hMN, hNM]
    simp [hX.1, hX.2, hY.1, hY.2]

private lemma superTrace_sub {M N : ℕ} (A B : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) :
    superTrace (A - B) = superTrace A - superTrace B := by
  simp only [superTrace, Matrix.sub_apply, Finset.sum_sub_distrib]
  ring

private lemma superTrace_smul {M N : ℕ} (c : ℚ) (A : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) :
    superTrace (c • A) = c * superTrace A := by
  simp only [superTrace, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

private lemma isHomog_mul {M N : ℕ} {pX pY : Bool}
    {X Y : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ}
    (hX : isHomog pX X) (hY : isHomog pY Y) :
    isHomog (xor pX pY) (X * Y) := by
  cases pX <;> cases pY <;> simp only [isHomog, Bool.false_eq_true, ↓reduceIte, Bool.xor_false,
    Bool.false_xor, Bool.xor_self] at hX hY ⊢
  · constructor <;> intro i j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, hX.1, hX.2, hY.1, hY.2]
  · constructor <;> intro i j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, hX.1, hX.2, hY.1, hY.2]
  · constructor <;> intro i j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, hX.1, hX.2, hY.1, hY.2]
  · constructor <;> intro i j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, hX.1, hX.2, hY.1, hY.2]

private lemma part2 (M N : ℕ) (pX pY pZ : Bool)
    (X Y Z : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) :
    superBracket pX pY X Y =
      -(if pX && pY then (-1 : ℚ) else 1) • superBracket pY pX Y X ∧
    superBracket pX (xor pY pZ) X (superBracket pY pZ Y Z) =
      superBracket (xor pX pY) pZ (superBracket pX pY X Y) Z +
      (if pX && pY then (-1 : ℚ) else 1) •
        superBracket pY (xor pX pZ) Y (superBracket pX pZ X Z) ∧
    (isHomog pX X → isHomog pY Y → superTrace (superBracket pX pY X Y) = 0) ∧
    (isHomog pX X → isHomog pY Y → isHomog pZ Z →
      superTrace (superBracket pX pY X Y * Z) =
        superTrace (X * superBracket pY pZ Y Z)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases pX <;> cases pY <;> simp [superBracket] <;> abel
  · cases pX <;> cases pY <;> cases pZ <;> simp [superBracket] <;> noncomm_ring
  · intro hX hY
    rw [superBracket, superTrace_sub, superTrace_smul, superTrace_mul_comm pX pY X Y hX hY, sub_self]
  · intro hX hY hZ
    rw [superBracket, superBracket, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      superTrace_sub, superTrace_sub, superTrace_smul, superTrace_smul, Matrix.mul_assoc]
    have hYZ := isHomog_mul hY hZ
    have hcomm := superTrace_mul_comm pX (xor pY pZ) X (Y * Z) hX hYZ
    have hcomm2 := superTrace_mul_comm pY pZ Y Z hY hZ
    have hXY := isHomog_mul hX hY
    have hcomm3 := superTrace_mul_comm pZ (xor pX pY) Z (X * Y) hZ hXY
    -- Actually, superTrace (Y * X * Z) = sgn(Y, X*Z) * superTrace (X * Z * Y)
    have hXZ := isHomog_mul hX hZ
    have hY_XZ := superTrace_mul_comm pY (xor pX pZ) Y (X * Z) hY hXZ
    rw [Matrix.mul_assoc Y X Z]
    rw [hY_XZ]
    cases pX <;> cases pY <;> cases pZ <;> simp [Matrix.mul_assoc] at hY_XZ ⊢ <;> ring

-- =========================================================================
-- Part 3: Block embedding gl(L) ↪ gl(M|N) & commutant
-- =========================================================================

private lemma part3 (L M N : ℕ) (hLM : L ≤ M) :
    Function.Injective (embedGL (L := L) (M := M) (N := N)) ∧
    (∀ A B : Matrix (Fin L) (Fin L) ℚ,
      embedGL (M := M) (N := N) (A * B) =
        embedGL (M := M) (N := N) A * embedGL (M := M) (N := N) B ∧
      isHomog false (embedGL (M := M) (N := N) A) ∧
      superTrace (embedGL (M := M) (N := N) A * embedGL (M := M) (N := N) B) =
        Matrix.trace (A * B)) ∧
    (∀ X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ,
      (∀ A : Matrix (Fin L) (Fin L) ℚ,
        embedGL (M := M) (N := N) A * X = X * embedGL (M := M) (N := N) A) ↔
      ((∃ c : ℚ, ∀ i j : Fin L,
          X (Sum.inl (Fin.castLE hLM i)) (Sum.inl (Fin.castLE hLM j)) = if i = j then c else 0) ∧
       (∀ (i : Fin L) (j : Fin M), L ≤ j.1 →
          X (Sum.inl (Fin.castLE hLM i)) (Sum.inl j) = 0 ∧
          X (Sum.inl j) (Sum.inl (Fin.castLE hLM i)) = 0) ∧
       (∀ (i : Fin L) (j : Fin N),
          X (Sum.inl (Fin.castLE hLM i)) (Sum.inr j) = 0 ∧
          X (Sum.inr j) (Sum.inl (Fin.castLE hLM i)) = 0))) := by
  have hmul : ∀ A B : Matrix (Fin L) (Fin L) ℚ,
      embedGL (M := M) (N := N) (A * B) =
        embedGL (M := M) (N := N) A * embedGL (M := M) (N := N) B := by
    intro A B
    ext r c
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    cases r with
    | inl i =>
      cases c with
      | inl j =>
        simp only [embedGL, mul_zero, Finset.sum_const_zero, add_zero]
        by_cases hi : i.1 < L <;> by_cases hj : j.1 < L
        · simp only [hi, hj, ↓reduceDIte, Matrix.mul_apply]
          symm
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hLM)))]
          · rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hLM h)]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp [Fin.castLE]
          · intro k _ hk
            have hge : ¬ k.1 < L := by
              intro hlt
              exact hk (Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, rfl⟩)
            simp [hge]
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]
      | inr j => simp [embedGL]
    | inr i =>
      cases c with
      | inl j => simp [embedGL]
      | inr j => simp [embedGL]
  refine ⟨?_, ?_, ?_⟩
  · intro A B hAB
    ext i j
    have h := congrFun (congrFun hAB (Sum.inl (Fin.castLE hLM i))) (Sum.inl (Fin.castLE hLM j))
    simpa [embedGL, Fin.castLE] using h
  · intro A B
    refine ⟨hmul A B, ?_, ?_⟩
    · simp [isHomog, embedGL]
    · rw [← hmul A B, superTrace, Matrix.trace]
      simp only [embedGL, Matrix.diag_apply, Finset.sum_const_zero, sub_zero]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hLM)))]
      · rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hLM h)]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Fin.castLE]
      · intro k _ hk
        have hge : ¬ k.1 < L := by
          intro hlt
          exact hk (Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, rfl⟩)
        simp [hge]
  · intro X
    constructor
    · intro hcomm
      -- Helper: for any p q : Fin L, embedGL (single p q 1) * X = X * embedGL (single p q 1)
      have hE : ∀ (p q : Fin L) (r c : Fin M ⊕ Fin N),
          (if r = Sum.inl (Fin.castLE hLM p) then X (Sum.inl (Fin.castLE hLM q)) c else 0) =
          (if c = Sum.inl (Fin.castLE hLM q) then X r (Sum.inl (Fin.castLE hLM p)) else 0) := by
        intro p q r c
        have h := congrFun (congrFun (hcomm (Matrix.single p q 1)) r) c
        rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
        have hL : (∑ x : Fin M, embedGL (M := M) (N := N) (Matrix.single p q 1) r (Sum.inl x) * X (Sum.inl x) c) +
            (∑ x : Fin N, embedGL (M := M) (N := N) (Matrix.single p q 1) r (Sum.inr x) * X (Sum.inr x) c) =
            if r = Sum.inl (Fin.castLE hLM p) then X (Sum.inl (Fin.castLE hLM q)) c else 0 := by
          cases r with
          | inr r' => simp [embedGL]
          | inl r' =>
            simp only [embedGL, zero_mul, Finset.sum_const_zero, add_zero]
            by_cases hr : r'.1 < L
            · simp only [hr, ↓reduceDIte]
              have hterm : ∀ x : Fin M,
                  (if hx : x.1 < L then Matrix.single p q (1 : ℚ) ⟨r'.1, hr⟩ ⟨x.1, hx⟩ else 0) *
                    X (Sum.inl x) c =
                  if x = Fin.castLE hLM q then
                    if r' = Fin.castLE hLM p then X (Sum.inl (Fin.castLE hLM q)) c else 0
                  else 0 := by
                intro x
                by_cases hx : x = Fin.castLE hLM q
                · subst hx
                  have hq : (Fin.castLE hLM q).1 < L := q.2
                  simp only [hq, ↓reduceDIte, ↓reduceIte, Matrix.single_apply, Fin.ext_iff,
                    Fin.coe_castLE]
                  by_cases hrp : r'.1 = p.1
                  · simp [hrp]
                  · simp [hrp, Ne.symm hrp]
                · by_cases hlt : x.1 < L
                  · have hxq : q ≠ (⟨x.1, hlt⟩ : Fin L) := fun heq =>
                      hx (Fin.ext (congrArg Fin.val heq).symm)
                    simp [hx, hlt, Matrix.single_apply, hxq]
                  · simp [hx, hlt]
              simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Sum.inl.injEq]
            · have hne : r' ≠ Fin.castLE hLM p := fun heq => hr (heq ▸ p.2)
              simp [hr, hne]
        have hR : (∑ x : Fin M, X r (Sum.inl x) * embedGL (M := M) (N := N) (Matrix.single p q 1) (Sum.inl x) c) +
            (∑ x : Fin N, X r (Sum.inr x) * embedGL (M := M) (N := N) (Matrix.single p q 1) (Sum.inr x) c) =
            if c = Sum.inl (Fin.castLE hLM q) then X r (Sum.inl (Fin.castLE hLM p)) else 0 := by
          cases c with
          | inr c' => simp [embedGL]
          | inl c' =>
            simp only [embedGL, mul_zero, Finset.sum_const_zero, add_zero]
            by_cases hc : c'.1 < L
            · have hterm : ∀ x : Fin M,
                  X r (Sum.inl x) *
                    (if hx : x.1 < L then
                      if hc' : c'.1 < L then Matrix.single p q (1 : ℚ) ⟨x.1, hx⟩ ⟨c'.1, hc'⟩ else 0
                    else 0) =
                  if x = Fin.castLE hLM p then
                    if c' = Fin.castLE hLM q then X r (Sum.inl (Fin.castLE hLM p)) else 0
                  else 0 := by
                intro x
                by_cases hx : x = Fin.castLE hLM p
                · subst hx
                  have hp : (Fin.castLE hLM p).1 < L := p.2
                  simp only [hp, hc, ↓reduceDIte, ↓reduceIte, Matrix.single_apply, Fin.ext_iff,
                    Fin.coe_castLE]
                  by_cases hcq : c'.1 = q.1
                  · simp [hcq]
                  · simp [hcq, Ne.symm hcq]
                · by_cases hlt : x.1 < L
                  · have hxp : p ≠ (⟨x.1, hlt⟩ : Fin L) := fun heq =>
                      hx (Fin.ext (congrArg Fin.val heq).symm)
                    simp [hx, hlt, hc, Matrix.single_apply, hxp]
                  · simp [hx, hlt]
              simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Sum.inl.injEq]
            · have hne : c' ≠ Fin.castLE hLM q := fun heq => hc (heq ▸ q.2)
              simp [hc, hne]
        rw [hL, hR] at h
        exact h
      refine ⟨?_, ?_, ?_⟩
      · by_cases hL0 : L = 0
        · refine ⟨0, fun i => absurd i.2 (by omega)⟩
        · let i0 : Fin L := ⟨0, Nat.pos_of_ne_zero hL0⟩
          refine ⟨X (Sum.inl (Fin.castLE hLM i0)) (Sum.inl (Fin.castLE hLM i0)), fun i j => ?_⟩
          by_cases hij : i = j
          · subst hij
            have h := hE i i0 (Sum.inl (Fin.castLE hLM i)) (Sum.inl (Fin.castLE hLM i0))
            simpa using h.symm
          · have h := hE i i (Sum.inl (Fin.castLE hLM i)) (Sum.inl (Fin.castLE hLM j))
            have hne : Fin.castLE hLM j ≠ Fin.castLE hLM i :=
              fun heq => hij (Fin.castLE_injective hLM heq).symm
            simpa [hij, hne] using h
      · intro i j hj
        have hne : j ≠ Fin.castLE hLM i := fun heq => by
          have := i.2
          have hval : j.1 = i.1 := congrArg Fin.val heq
          omega
        constructor
        · have h := hE i i (Sum.inl (Fin.castLE hLM i)) (Sum.inl j)
          simpa [hne] using h
        · have h := hE i i (Sum.inl j) (Sum.inl (Fin.castLE hLM i))
          simpa [hne] using h.symm
      · intro i j
        constructor
        · have h := hE i i (Sum.inl (Fin.castLE hLM i)) (Sum.inr j)
          simpa using h
        · have h := hE i i (Sum.inr j) (Sum.inl (Fin.castLE hLM i))
          simpa using h.symm
    · rintro ⟨⟨c, hc⟩, hM, hN⟩ A
      ext r c'
      rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
      cases r with
      | inl i =>
        cases c' with
        | inl j =>
          simp only [embedGL, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
          by_cases hi : i.1 < L <;> by_cases hj : j.1 < L
          · simp only [hi, hj, ↓reduceDIte]
            have hLsum : ∑ x : Fin M,
                (if hx : x.1 < L then A ⟨i.1, hi⟩ ⟨x.1, hx⟩ else 0) * X (Sum.inl x) (Sum.inl j) =
                A ⟨i.1, hi⟩ ⟨j.1, hj⟩ * c := by
              have hterm : ∀ x : Fin M,
                  (if hx : x.1 < L then A ⟨i.1, hi⟩ ⟨x.1, hx⟩ else 0) * X (Sum.inl x) (Sum.inl j) =
                  if x = j then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ * c else 0 := by
                intro x
                by_cases hx : x.1 < L
                · have hX := hc ⟨x.1, hx⟩ ⟨j.1, hj⟩
                  have hxeq : (⟨x.1, hx⟩ : Fin L) = ⟨j.1, hj⟩ ↔ x = j := by
                    simp [Fin.ext_iff]
                  simp only [hx, ↓reduceDIte]
                  change A ⟨i.1, hi⟩ ⟨x.1, hx⟩ * X (Sum.inl (Fin.castLE hLM ⟨x.1, hx⟩))
                    (Sum.inl (Fin.castLE hLM ⟨j.1, hj⟩)) = _
                  rw [hX]
                  by_cases hxj : x = j <;> simp [hxj, hxeq]
                · have hne : x ≠ j := fun heq => hx (heq ▸ hj)
                  simp [hx, hne]
              simp [hterm]
            have hRsum : ∑ x : Fin M,
                X (Sum.inl i) (Sum.inl x) *
                  (if hx : x.1 < L then A ⟨x.1, hx⟩ ⟨j.1, hj⟩ else 0) =
                c * A ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
              have hterm : ∀ x : Fin M,
                  X (Sum.inl i) (Sum.inl x) *
                    (if hx : x.1 < L then A ⟨x.1, hx⟩ ⟨j.1, hj⟩ else 0) =
                  if x = i then c * A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 := by
                intro x
                by_cases hx : x.1 < L
                · have hX := hc ⟨i.1, hi⟩ ⟨x.1, hx⟩
                  have hxeq : (⟨i.1, hi⟩ : Fin L) = ⟨x.1, hx⟩ ↔ x = i := by
                    simp [Fin.ext_iff, eq_comm]
                  simp only [hx, ↓reduceDIte]
                  change X (Sum.inl (Fin.castLE hLM ⟨i.1, hi⟩))
                    (Sum.inl (Fin.castLE hLM ⟨x.1, hx⟩)) * A ⟨x.1, hx⟩ ⟨j.1, hj⟩ = _
                  rw [hX]
                  by_cases hxi : x = i <;> simp [hxi, hxeq]
                · have hne : x ≠ i := fun heq => hx (heq ▸ hi)
                  simp [hx, hne]
              simp [hterm]
            rw [hLsum, hRsum, mul_comm]
          · simp only [hi, hj, ↓reduceDIte, dite_eq_ite, ite_self, mul_zero, Finset.sum_const_zero]
            refine Finset.sum_eq_zero fun x _ => ?_
            by_cases hx : x.1 < L
            · have h0 := (hM ⟨x.1, hx⟩ j (by omega)).1
              have hxe : Fin.castLE hLM ⟨x.1, hx⟩ = x := rfl
              rw [hxe] at h0
              simp [hx, h0]
            · simp [hx]
          · simp only [hi, hj, ↓reduceDIte, dite_false, zero_mul, Finset.sum_const_zero]
            symm
            refine Finset.sum_eq_zero fun x _ => ?_
            by_cases hx : x.1 < L
            · have h0 := (hM ⟨x.1, hx⟩ i (by omega)).2
              have hxe : Fin.castLE hLM ⟨x.1, hx⟩ = x := rfl
              rw [hxe] at h0
              simp [hx, h0]
            · simp [hx]
          · simp [hi, hj]
        | inr j =>
          simp only [embedGL, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hi : i.1 < L <;> by_cases hx : x.1 < L
          · have h0 := (hN ⟨x.1, hx⟩ j).1
            have hxe : Fin.castLE hLM ⟨x.1, hx⟩ = x := rfl
            rw [hxe] at h0
            simp [hi, hx, h0]
          · simp [hi, hx]
          · simp [hi, hx]
          · simp [hi, hx]
      | inr i =>
        cases c' with
        | inl j =>
          simp only [embedGL, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
          symm
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hx : x.1 < L <;> by_cases hj : j.1 < L
          · have h0 := (hN ⟨x.1, hx⟩ i).2
            have hxe : Fin.castLE hLM ⟨x.1, hx⟩ = x := rfl
            rw [hxe] at h0
            simp [hx, hj, h0]
          · simp [hx, hj]
          · simp [hx, hj]
          · simp [hx, hj]
        | inr j => simp [embedGL]

-- =========================================================================
-- Part 4: Explicit Casimirs, conformal dimensions, and central charges
-- =========================================================================

private lemma part4 :
    (∀ M N : ℕ, 1 ≤ M →
      casimirGLMN M N (fun i => if i.1 = 0 then 1 else 0) 0 = (M : ℚ) - (N : ℚ)) ∧
    (∀ M N : ℕ, 1 ≤ N →
      casimirGLMN M N 0 (fun j => if j.1 = N - 1 then -1 else 0) = (M : ℚ) - (N : ℚ)) ∧
    (∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
      casimirGLMN M N (fun i => if i.1 = 0 then 1 else 0)
        (fun j => if j.1 = N - 1 then -1 else 0) = 2 * ((M : ℚ) - (N : ℚ)) ∧
      u1Charge M N (fun i => if i.1 = 0 then 1 else 0)
        (fun j => if j.1 = N - 1 then -1 else 0) = 0) ∧
    (∀ (M N : ℕ) (k : ℚ) (lam : Fin M → ℚ) (ν : Fin N → ℚ),
      (M : ℚ) - (N : ℚ) ≠ 0 → k ≠ 0 → k + (M : ℚ) - (N : ℚ) ≠ 0 →
      confDimUMN M N k lam ν =
        (casimirGLMN M N lam ν - (u1Charge M N lam ν) ^ 2 / ((M : ℚ) - (N : ℚ))) /
          (2 * (k + (M : ℚ) - (N : ℚ))) +
        (u1Charge M N lam ν) ^ 2 / (2 * k * ((M : ℚ) - (N : ℚ)))) ∧
    (∀ (k q : ℚ), k ≠ 0 → k + 1 ≠ 0 →
      confDimUMN 1 0 k (fun _ => q) Fin.elim0 = q ^ 2 / (2 * k) ∧
      centralChargeUMN 1 0 k = 1) ∧
    (∀ (M N : ℕ) (k : ℚ) (lam : Fin M → ℚ) (ν : Fin N → ℚ) (n : ℕ),
      centralChargeUMN M N k - centralChargeUMN M 0 k =
        k * (((M : ℚ) - (N : ℚ)) ^ 2 - 1) / (k + (M : ℚ) - (N : ℚ)) -
        k * ((M : ℚ) ^ 2 - 1) / (k + (M : ℚ)) ∧
      cosetConfDim M 0 M k k lam Fin.elim0 lam 0 = 0 ∧
      cosetConfDim M N M k k 0 ν 0 n =
        -(∑ j : Fin N, ν j * (ν j + (M : ℚ) + (N : ℚ) - 1 - 2 * (j.1 : ℚ))) /
          (2 * (k + (M : ℚ) - (N : ℚ))) +
        (∑ j : Fin N, ν j) ^ 2 / (2 * k * (k + (M : ℚ) - (N : ℚ))) + (n : ℚ)) := by
  have hsumM : ∀ (M : ℕ) (hM : 1 ≤ M) (f : Fin M → ℚ),
      (∑ i : Fin M, (if i.1 = 0 then (1 : ℚ) else 0) * f i) = f ⟨0, by omega⟩ := by
    intro M hM f
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro i _ hi
      have hne : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsumN : ∀ (N : ℕ) (hN : 1 ≤ N) (f : Fin N → ℚ),
      (∑ j : Fin N, (if j.1 = N - 1 then (-1 : ℚ) else 0) * f j) = -f ⟨N - 1, by omega⟩ := by
    intro N hN f
    rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
    · simp
    · intro j _ hj
      have hne : j.1 ≠ N - 1 := fun h0 => hj (Fin.ext h0)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M N hM
    simp only [casimirGLMN, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    rw [hsumM M hM]
    simp; ring
  · intro M N hN
    simp only [casimirGLMN, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_sub]
    rw [hsumN N hN]
    have hcast : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by
      rw [Nat.cast_sub hN, Nat.cast_one]
    simp [hcast]; ring
  · intro M N hM hN
    constructor
    · simp only [casimirGLMN]
      rw [hsumM M hM, hsumN N hN]
      have hcast : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := by
        rw [Nat.cast_sub hN, Nat.cast_one]
      simp [hcast]; ring
    · simp only [u1Charge]
      have h1 : (∑ i : Fin M, if i.1 = 0 then (1 : ℚ) else 0) = 1 := by
        simpa using hsumM M hM (fun _ => 1)
      have h2 : (∑ j : Fin N, if j.1 = N - 1 then (-1 : ℚ) else 0) = -1 := by
        simpa using hsumN N hN (fun _ => 1)
      rw [h1, h2]; ring
  · intro M N k lam ν hMN hk hkMN
    simp only [confDimUMN]
    field_simp [hMN, hk, hkMN]
    ring
  · intro k q hk hk1
    constructor
    · simp only [confDimUMN, casimirGLMN, u1Charge, Fin.sum_univ_one, Finset.univ_eq_empty,
        Finset.sum_empty, Fin.val_zero, Nat.cast_one, Nat.cast_zero, sub_zero, add_zero]
      field_simp [hk, hk1]
      ring
    · simp only [centralChargeUMN, Nat.cast_one, Nat.cast_zero, sub_zero]
      field_simp [hk1]
      ring
  · intro M N k lam ν n
    refine ⟨?_, ?_, ?_⟩
    · simp only [centralChargeUMN, Nat.cast_zero, sub_zero]
      ring
    · simp only [cosetConfDim, Nat.cast_zero, add_zero, sub_self]
    · simp only [cosetConfDim, confDimUMN, casimirGLMN, u1Charge, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero,
        zero_sub, zero_add, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div]

end OMA.S_mo_290222

theorem OMA.solution : type_of% @OMA.S_mo_290222.main := by
  refine ⟨OMA.S_mo_290222.part1, OMA.S_mo_290222.part2, OMA.S_mo_290222.part3, ?_,
    OMA.S_mo_290222.part4⟩
  intro M N X
  rw [(OMA.S_mo_290222.part3 M M N (le_refl M)).2.2 X]
  constructor
  · rintro ⟨⟨c, hc⟩, _, hN⟩
    refine ⟨c, fun i j => X (Sum.inr i) (Sum.inr j), ?_⟩
    ext r c'
    cases r with
    | inl i =>
      cases c' with
      | inl j =>
        simpa [Matrix.fromBlocks, Matrix.one_apply] using hc i j
      | inr j =>
        simpa [Matrix.fromBlocks] using (hN i j).1
    | inr i =>
      cases c' with
      | inl j =>
        simpa [Matrix.fromBlocks] using (hN j i).2
      | inr j =>
        rfl
  · rintro ⟨c, D, rfl⟩
    refine ⟨⟨c, fun i j => ?_⟩, fun i j hj => absurd j.2 (by omega), fun i j => ?_⟩
    · simp [Matrix.fromBlocks, Matrix.one_apply]
    · simp [Matrix.fromBlocks]
