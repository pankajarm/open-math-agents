import OMAStatements.S_ctln_clique_rule_threshold_logarithmic
import Mathlib

namespace ProofCTLNLog

open OMA.S_ctln_clique_rule_threshold_logarithmic
open Matrix Polynomial

/-! ### Section 1: Legal Parameters & Lemma 2.1 (Fixed-`q` Nondegeneracy) -/

private lemma legal_params_of_q {q ε : ℝ} (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε < 1) :
    let δ := q * ε / (1 - ε)
    0 < δ ∧ ε < δ / (δ + 1) ∧ q = δ * (1 - ε) / ε := by
  intro δ
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have hδ : 0 < δ := div_pos (mul_pos (by linarith) hε0) h1m
  have hden : 0 < δ + 1 := by linarith
  refine ⟨hδ, ?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    have hδ_eq : δ * (1 - ε) = q * ε := div_mul_cancel₀ _ (ne_of_gt h1m)
    have h1 : ε * (δ + 1) * (1 - ε) < δ * (1 - ε) := by
      have : ε * (δ + 1) * (1 - ε) = ε * (δ * (1 - ε)) + ε * (1 - ε) := by ring
      rw [this, hδ_eq]
      nlinarith [mul_pos hε0 h1m, mul_pos hε0 (sub_pos.mpr hq)]
    nlinarith
  · simp only [δ]
    field_simp [ne_of_gt h1m, ne_of_gt hε0]

private noncomputable def A_poly {n : ℕ} (G : Fin n → Fin n → Prop) (q : ℝ) :
    Matrix (Fin n) (Fin n) ℝ[X] :=
  open Classical in
  Matrix.of fun i j =>
    if i = j then C 1 - X
    else if G j i then (C 1 - X) * (C 1 - X)
    else C 1 - X + C q * X

private lemma eval_A_poly {n : ℕ} (G : Fin n → Fin n → Prop) (q ε : ℝ) (hε1 : ε ≠ 1) :
    (A_poly G q).map (Polynomial.evalRingHom ε) =
      (1 - ε) • A G ε (q * ε / (1 - ε)) := by
  classical
  ext i j
  simp only [A_poly, A, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · simp [hij]
  · by_cases hG : G j i
    · simp only [hij, hG, ↓reduceIte, map_mul, map_sub, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
    · simp only [hij, hG, ↓reduceIte, map_add, map_sub, map_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
      have h1m : 1 - ε ≠ 0 := sub_ne_zero.mpr (Ne.symm hε1)
      field_simp [h1m]

private lemma test_mat_det_ne_zero {r : ℕ} (hr : 0 < r) {q : ℝ} (hq : 1 < q) :
    (Matrix.of fun i j : Fin r => if i = j then -q else q ^ 2).det ≠ 0 := by
  intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv_ne, hv0⟩
  let S : ℝ := ∑ j : Fin r, v j
  have hrow : ∀ i : Fin r, q ^ 2 * S = (q + q ^ 2) * v i := by
    intro i
    have hi := congr_fun hv0 i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
    have hsplit : ∑ j : Fin r, (if i = j then -q else q ^ 2) * v j =
        q ^ 2 * S - (q + q ^ 2) * v i := by
      have h1 : ∀ j : Fin r, (if i = j then -q else q ^ 2) * v j =
          q ^ 2 * v j - (if i = j then (q + q ^ 2) * v j else 0) := by
        intro j; by_cases h : i = j <;> simp [h]; ring
      simp_rw [h1]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rfl
    linarith
  have hqpos : 0 < q + q ^ 2 := by nlinarith
  have hsum : (r : ℝ) * (q ^ 2 * S) = (q + q ^ 2) * S := by
    calc (r : ℝ) * (q ^ 2 * S) = ∑ _i : Fin r, q ^ 2 * S := by simp
      _ = ∑ i : Fin r, (q + q ^ 2) * v i := Finset.sum_congr rfl fun i _ => hrow i
      _ = (q + q ^ 2) * S := by rw [← Finset.mul_sum]
  have hfac : (1 + q - (r : ℝ) * q) * (q * S) = 0 := by nlinarith
  have h1q : 1 + q - (r : ℝ) * q ≠ 0 := by
    by_cases hr1 : r = 1
    · subst hr1; simp
    · have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
      nlinarith
  have hqS : q * S = 0 := (mul_eq_zero.mp hfac).resolve_left h1q
  have hS0 : S = 0 := (mul_eq_zero.mp hqS).resolve_left (by linarith)
  apply hv_ne
  ext i
  have hi := hrow i
  rw [hS0, mul_zero] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_left (ne_of_gt hqpos)

private lemma test_colrep_det_ne_zero {r : ℕ} {q : ℝ} (hq : 1 < q) (k : Fin r) :
    (Matrix.of fun i j : Fin r => if j = k then -q else if i = j then -q else q ^ 2).det ≠ 0 := by
  intro hdet
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv_ne, hv0⟩
  let S' : ℝ := ∑ j ∈ Finset.univ.erase k, v j
  have hrow_k : -q * v k + q ^ 2 * S' = 0 := by
    have hk := congr_fun hv0 k
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hk
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hk
    simp only [↓reduceIte] at hk
    have hrest : ∑ j ∈ Finset.univ.erase k, (if j = k then -q else if k = j then -q else q ^ 2) * v j =
        q ^ 2 * S' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      simp [hjk, Ne.symm hjk]
    linarith
  have hvi0 : ∀ i : Fin r, i ≠ k → v i = 0 := by
    intro i hik
    have hi := congr_fun hv0 i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hi
    simp only [↓reduceIte] at hi
    have hrest : ∑ j ∈ Finset.univ.erase k, (if j = k then -q else if i = j then -q else q ^ 2) * v j =
        q ^ 2 * S' - (q + q ^ 2) * v i := by
      have h1 : ∀ j ∈ Finset.univ.erase k,
          (if j = k then -q else if i = j then -q else q ^ 2) * v j =
          q ^ 2 * v j - (if i = j then (q + q ^ 2) * v j else 0) := by
        intro j hj
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        by_cases hij : i = j <;> simp [hjk, hij]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq]
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rw [if_pos hik]
    have hqpos : 0 < q + q ^ 2 := by nlinarith
    nlinarith
  have hS'0 : S' = 0 := Finset.sum_eq_zero fun j hj => hvi0 j (Finset.mem_erase.mp hj).1
  have hvk0 : v k = 0 := by
    rw [hS'0, mul_zero, add_zero] at hrow_k
    nlinarith
  apply hv_ne
  ext i
  by_cases hik : i = k
  · subst hik; exact hvk0
  · exact hvi0 i hik

private lemma exists_nondegenerate_in_Ioo {n : ℕ} (G : Fin n → Fin n → Prop)
    {q ε0 : ℝ} (hq : 1 < q) (hε0 : 0 < ε0) (hε01 : ε0 ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ε0 ∧
      OMA.S_ctln_clique_rule_threshold_logarithmic.Nondegenerate (A G ε (q * ε / (1 - ε))) := by
  classical
  let subPoly (ρ : Finset (Fin n)) : ℝ[X] :=
    (Matrix.of fun i j : ρ => A_poly G q i.1 j.1).det
  let repPoly (ρ : Finset (Fin n)) (k : ρ) : ℝ[X] :=
    (Matrix.of fun i j : ρ => if j = k then C 1 - X else A_poly G q i.1 j.1).det
  let P : ℝ[X] :=
    ∏ ρ ∈ Finset.univ.filter (fun ρ : Finset (Fin n) => ρ.Nonempty),
      (subPoly ρ * ∏ k : ρ, repPoly ρ k)
  have hP_eval_ne : P.eval (1 + q) ≠ 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_mul]
    rw [Finset.prod_ne_zero_iff]
    intro ρ hρ
    have hρne : ρ.Nonempty := (Finset.mem_filter.mp hρ).2
    refine mul_ne_zero ?_ ?_
    · -- Evaluate subPoly ρ at 1 + q
      have hev : (subPoly ρ).eval (1 + q) =
          (Matrix.of fun i j : ρ => if i = j then -q else q ^ 2).det := by
        simp only [subPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
        congr 1; ext i j
        simp only [Matrix.map_apply, Matrix.of_apply, A_poly]
        by_cases hij : i = j
        · have hv : i.1 = j.1 := congr_arg Subtype.val hij
          simp [hij, hv]
        · have hv : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
          by_cases hG : G j.1 i.1
          · simp [hij, hv, hG]; ring
          · simp [hij, hv, hG]; ring
      rw [hev]
      let e : ρ ≃ Fin ρ.card := Fintype.equivFinOfCardEq (Fintype.card_coe ρ)
      have hdet_eq : (Matrix.of fun i j : ρ => if i = j then -q else q ^ 2).det =
          (Matrix.of fun i j : Fin ρ.card => if i = j then -q else q ^ 2).det := by
        rw [← Matrix.det_reindex_self e]
        congr 1; ext i j
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm.injective.eq_iff]
      rw [hdet_eq]
      exact test_mat_det_ne_zero hρne.card_pos hq
    · rw [Finset.prod_ne_zero_iff]
      intro k _
      have hev : (repPoly ρ k).eval (1 + q) =
          (Matrix.of fun i j : ρ => if j = k then -q else if i = j then -q else q ^ 2).det := by
        simp only [repPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
        congr 1; ext i j
        simp only [Matrix.map_apply, Matrix.of_apply, A_poly]
        by_cases hjk : j = k
        · simp [hjk]
        · by_cases hij : i = j
          · have hv : i.1 = j.1 := congr_arg Subtype.val hij
            simp [hjk, hij, hv]
          · have hv : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
            by_cases hG : G j.1 i.1
            · simp [hjk, hij, hv, hG]; ring
            · simp [hjk, hij, hv, hG]; ring
      rw [hev]
      let e : ρ ≃ Fin ρ.card := Fintype.equivFinOfCardEq (Fintype.card_coe ρ)
      have hdet_eq : (Matrix.of fun i j : ρ => if j = k then -q else if i = j then -q else q ^ 2).det =
          (Matrix.of fun i j : Fin ρ.card => if j = e k then -q else if i = j then -q else q ^ 2).det := by
        rw [← Matrix.det_reindex_self e]
        congr 1; ext i j
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, e.symm.injective.eq_iff,
          Equiv.symm_apply_eq]
      rw [hdet_eq]
      exact test_colrep_det_ne_zero hq (e k)
  have hP_ne : P ≠ 0 := fun h => hP_eval_ne (by simp [h])
  have hinf : (Set.Ioo (0 : ℝ) ε0).Infinite := Set.Ioo_infinite hε0
  have hfin : (P.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
  rcases (hinf.diff hfin).nonempty with ⟨ε, ⟨hε_pos, hε_lt⟩, hε_nroot⟩
  have hPε : P.eval ε ≠ 0 := by
    intro hev
    apply hε_nroot
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hP_ne).mpr hev
  have hε1 : ε ≠ 1 := by linarith
  have h1m : 1 - ε ≠ 0 := sub_ne_zero.mpr (Ne.symm hε1)
  refine ⟨ε, hε_pos, hε_lt, fun ρ hρne => ?_⟩
  simp only [P, Polynomial.eval_prod, Polynomial.eval_mul] at hPε
  have hρ_mem : ρ ∈ Finset.univ.filter (fun ρ : Finset (Fin n) => ρ.Nonempty) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρne⟩
  have hfac := Finset.prod_ne_zero_iff.mp hPε ρ hρ_mem
  have hsub_ne : (subPoly ρ).eval ε ≠ 0 := left_ne_zero_of_mul hfac
  have hrep_all : ∀ k : ρ, (repPoly ρ k).eval ε ≠ 0 :=
    fun k => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hfac) k (Finset.mem_univ k)
  constructor
  · have hscale : (subPoly ρ).eval ε =
        (1 - ε) ^ Fintype.card ρ * Matrix.det (fun i j : ρ => A G ε (q * ε / (1 - ε)) i.1 j.1) := by
      have hev : (subPoly ρ).eval ε =
          (Matrix.of fun i j : ρ => (1 - ε) * A G ε (q * ε / (1 - ε)) i.1 j.1).det := by
        simp only [subPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
        congr 1; ext i j
        have h := congr_fun (congr_fun (eval_A_poly G q ε hε1) i.1) j.1
        simpa [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply] using h
      rw [hev]
      have hsm : (Matrix.of fun i j : ρ => (1 - ε) * A G ε (q * ε / (1 - ε)) i.1 j.1) =
          (1 - ε) • (Matrix.of fun i j : ρ => A G ε (q * ε / (1 - ε)) i.1 j.1) := by
        ext i j; simp
      rw [hsm, Matrix.det_smul]; rfl
    rw [hscale] at hsub_ne
    exact right_ne_zero_of_mul hsub_ne
  · intro k
    have hrk := hrep_all k
    have hscale : (repPoly ρ k).eval ε =
        (1 - ε) ^ Fintype.card ρ *
          Matrix.det (fun i j : ρ => if j = k then (1 : ℝ) else A G ε (q * ε / (1 - ε)) i.1 j.1) := by
      have hev : (repPoly ρ k).eval ε =
          (Matrix.of fun i j : ρ =>
            (1 - ε) * (if j = k then (1 : ℝ) else A G ε (q * ε / (1 - ε)) i.1 j.1)).det := by
        simp only [repPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
        congr 1; ext i j
        by_cases hjk : j = k
        · simp [hjk]
        · have h := congr_fun (congr_fun (eval_A_poly G q ε hε1) i.1) j.1
          simpa [hjk, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply] using h
      rw [hev]
      have hsm : (Matrix.of fun i j : ρ =>
            (1 - ε) * (if j = k then (1 : ℝ) else A G ε (q * ε / (1 - ε)) i.1 j.1)) =
          (1 - ε) • (Matrix.of fun i j : ρ =>
            if j = k then (1 : ℝ) else A G ε (q * ε / (1 - ε)) i.1 j.1) := by
        ext i j; simp
      rw [hsm, Matrix.det_smul]; rfl
    rw [hscale] at hrk
    exact right_ne_zero_of_mul hrk

/-! ### Section 2: Lemma 2.2 (Weighted Clique Blow-Up Reduction) -/

private noncomputable def M_quot {m : ℕ} (N0 : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℕ) (ε δ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b =>
    (if a = b then ε else 0) + (1 - ε) * (w b : ℝ) + (δ + ε) * N0 a b * (w b : ℝ)

private lemma blowup_reduction {m : ℕ} (N0 : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℕ)
    (hw : ∀ a, 0 < w a) (hdiag : ∀ a, N0 a a = 0)
    (h01 : ∀ a b, N0 a b = 0 ∨ N0 a b = 1) (hN0_ne : ∃ a b, a ≠ b ∧ N0 a b = 1)
    {n : ℕ} (hn : n = ∑ a : Fin m, w a) :
    ∃ G : Fin n → Fin n → Prop,
      (∃ i j, i ≠ j ∧ ¬ G i j) ∧
      (∀ (ε δ : ℝ) (y : Fin m → ℝ), (∀ a, 0 < y a) → (M_quot N0 w ε δ) *ᵥ y = (fun _ => 1) →
        ∃ x : Fin n → ℝ, (∀ u, 0 < x u) ∧ (A G ε δ) *ᵥ x = (fun _ => 1)) ∧
      (∀ (ε δ : ℝ), 0 < ε →
        (∀ z ∈ spectrum ℂ ((M_quot N0 w ε δ).map (algebraMap ℝ ℂ)), 0 < z.re) →
        (∀ z ∈ spectrum ℂ ((A G ε δ).map (algebraMap ℝ ℂ)), 0 < z.re)) := by
  classical
  have hcard : Fintype.card (Σ a : Fin m, Fin (w a)) = n := by
    rw [Fintype.card_sigma, hn]
    simp
  let e : Fin n ≃ Σ a : Fin m, Fin (w a) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let cls : Fin n → Fin m := fun u => (e u).1
  have hfiber_card : ∀ a : Fin m, (Finset.univ.filter (fun u : Fin n => cls u = a)).card = w a := by
    intro a
    let f : Fin (w a) ↪ Fin n :=
      ⟨fun j => e.symm ⟨a, j⟩, fun j1 j2 h => by
        have := e.symm.injective h
        simpa using this⟩
    have hmap : Finset.univ.filter (fun u : Fin n => cls u = a) = Finset.univ.map f := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hu
        have heu : (e u).1 = a := hu
        refine ⟨cast (congr_arg (fun x => Fin (w x)) heu) (e u).2, ?_⟩
        apply e.injective
        change e (e.symm ⟨a, cast (congr_arg (fun x => Fin (w x)) heu) (e u).2⟩) = e u
        rw [Equiv.apply_symm_apply]
        exact Sigma.ext heu.symm (cast_heq _ _)
      · rintro ⟨j, rfl⟩
        change (e (e.symm ⟨a, j⟩)).1 = a
        rw [Equiv.apply_symm_apply]
    rw [hmap, Finset.card_map, Finset.card_fin]
  let G : Fin n → Fin n → Prop := fun u v => u ≠ v ∧ (cls u = cls v ∨ N0 (cls v) (cls u) = 0)
  have hA_eq : ∀ (ε δ : ℝ) (u v : Fin n),
      A G ε δ u v = (if u = v then ε else 0) + (1 - ε) + (δ + ε) * N0 (cls u) (cls v) := by
    intro ε δ u v
    simp only [A, G]
    by_cases huv : u = v
    · subst huv; simp [hdiag]
    · by_cases hc : cls v = cls u
      · simp [huv, Ne.symm huv, hc, hdiag]
      · rcases h01 (cls u) (cls v) with h0 | h1
        · simp [huv, Ne.symm huv, hc, h0]
        · have hne0 : N0 (cls u) (cls v) ≠ 0 := by linarith
          simp [huv, Ne.symm huv, hc, hne0, h1]
  refine ⟨G, ?_, ?_, ?_⟩
  · -- Non-clique: pick a ≠ b with N0 a b = 1, and vertices u ∈ b, v ∈ a (so ¬ G u v)
    rcases hN0_ne with ⟨a, b, hab, hNab⟩
    let u : Fin n := e.symm ⟨b, ⟨0, hw b⟩⟩
    let v : Fin n := e.symm ⟨a, ⟨0, hw a⟩⟩
    have huv : u ≠ v := by
      intro h; have := congr_arg cls h
      simp only [cls, u, v, Equiv.apply_symm_apply] at this
      exact hab this.symm
    refine ⟨u, v, huv, ?_⟩
    rintro ⟨_, hcl | h0⟩
    · simp only [cls, u, v, Equiv.apply_symm_apply] at hcl; exact hab hcl.symm
    · simp only [cls, u, v, Equiv.apply_symm_apply] at h0; linarith
  · -- Fixed point lift: x u = y (cls u)
    intro ε δ y hy_pos hy_eq
    refine ⟨fun u => y (cls u), fun u => hy_pos (cls u), ?_⟩
    ext u
    simp only [Matrix.mulVec, dotProduct]
    have hsum_v : ∀ f : Fin m → ℝ,
        ∑ v : Fin n, f (cls v) = ∑ b : Fin m, (w b : ℝ) * f b := by
      intro f
      rw [← Finset.sum_fiberwise_of_maps_to (g := cls) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2]),
        Finset.sum_const, nsmul_eq_mul, hfiber_card]
    have h1 : ∑ v : Fin n, A G ε δ u v * y (cls v) =
        ε * y (cls u) + ∑ v : Fin n, ((1 - ε) + (δ + ε) * N0 (cls u) (cls v)) * y (cls v) := by
      have hterm : ∀ v : Fin n, A G ε δ u v * y (cls v) =
          (if u = v then ε * y (cls v) else 0) +
            ((1 - ε) + (δ + ε) * N0 (cls u) (cls v)) * y (cls v) := by
        intro v; rw [hA_eq]; split_ifs <;> ring
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [h1, hsum_v (fun b => ((1 - ε) + (δ + ε) * N0 (cls u) b) * y b)]
    have hq := congr_fun hy_eq (cls u)
    simp only [Matrix.mulVec, dotProduct, M_quot, Matrix.of_apply] at hq
    have hsplit : ∑ b : Fin m,
        ((if cls u = b then ε else 0) + (1 - ε) * (w b : ℝ) + (δ + ε) * N0 (cls u) b * (w b : ℝ)) * y b =
        ε * y (cls u) + ∑ b : Fin m, (w b : ℝ) * (((1 - ε) + (δ + ε) * N0 (cls u) b) * y b) := by
      have ht : ∀ b : Fin m,
          ((if cls u = b then ε else 0) + (1 - ε) * (w b : ℝ) + (δ + ε) * N0 (cls u) b * (w b : ℝ)) * y b =
          (if cls u = b then ε * y b else 0) + (w b : ℝ) * (((1 - ε) + (δ + ε) * N0 (cls u) b) * y b) := by
        intro b; split_ifs <;> ring
      simp_rw [ht]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    linarith
  · -- Spectrum lift via cluster sums s_a = ∑_{cls u = a} v_u!
    intro ε δ hε_pos hMspec z hz
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly] at hz
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hz with ⟨v, hv_ne, hv0⟩
    have hv_eig : ∀ u : Fin n, ∑ v' : Fin n, ((A G ε δ u v' : ℝ) : ℂ) * v v' = z * v u := by
      intro u
      have hu := congr_fun hv0 u
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, Matrix.map_apply, Complex.coe_algebraMap, Pi.zero_apply] at hu
      have h1 : ∑ v' : Fin n, ((if u = v' then z else 0) - ((A G ε δ u v' : ℝ) : ℂ)) * v v' =
          z * v u - ∑ v' : Fin n, ((A G ε δ u v' : ℝ) : ℂ) * v v' := by
        simp_rw [sub_mul]
        simp only [Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [h1] at hu
      exact (sub_eq_zero.mp hu).symm
    let s : Fin m → ℂ := fun b => ∑ u ∈ Finset.univ.filter (fun u : Fin n => cls u = b), v u
    have hv_expr : ∀ u : Fin n,
        z * v u = (ε : ℂ) * v u + ∑ b : Fin m, (((1 - ε) + (δ + ε) * N0 (cls u) b : ℝ) : ℂ) * s b := by
      intro u
      rw [← hv_eig u]
      have hterm : ∀ v' : Fin n, ((A G ε δ u v' : ℝ) : ℂ) * v v' =
          (if u = v' then (ε : ℂ) * v v' else 0) +
            (((1 - ε) + (δ + ε) * N0 (cls u) (cls v') : ℝ) : ℂ) * v v' := by
        intro v'; rw [hA_eq]; by_cases h : u = v' <;> simp [h] <;> ring
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (g := cls) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v' hv' => ?_
      rw [(Finset.mem_filter.mp hv').2]
    by_cases hs0 : s = 0
    · -- Every cluster sum is 0 ⇒ z = ε ⇒ z.re = ε > 0
      have hze : z = (ε : ℂ) := by
        obtain ⟨u, hu⟩ : ∃ u : Fin n, v u ≠ 0 := by
          by_contra hall; push_neg at hall; exact hv_ne (funext hall)
        have h := hv_expr u
        simp only [hs0, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h
        exact mul_right_cancel₀ hu h
      rw [hze]; simp [hε_pos]
    · -- Cluster sum s ≠ 0 ⇒ y_b = s_b / w_b is an eigenvector of M_quot with eigenvalue z!
      let y : Fin m → ℂ := fun b => s b / (w b : ℂ)
      have hy_ne : y ≠ 0 := by
        intro hy0; apply hs0; ext b
        have hb := congr_fun hy0 b
        simp only [y, Pi.zero_apply] at hb
        have hwb : (w b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hw b))
        exact (div_eq_zero_iff.mp hb).resolve_right hwb
      have hy_eig : (Matrix.scalar (Fin m) z - (M_quot N0 w ε δ).map (algebraMap ℝ ℂ)) *ᵥ y = 0 := by
        ext a
        have hsum_a : z * s a = (ε : ℂ) * s a +
            (w a : ℂ) * ∑ b : Fin m, (((1 - ε) + (δ + ε) * N0 a b : ℝ) : ℂ) * s b := by
          calc z * s a = ∑ u ∈ Finset.univ.filter (fun u : Fin n => cls u = a), z * v u := by
                simp only [s, Finset.mul_sum]
            _ = ∑ u ∈ Finset.univ.filter (fun u : Fin n => cls u = a),
                  ((ε : ℂ) * v u + ∑ b : Fin m, (((1 - ε) + (δ + ε) * N0 a b : ℝ) : ℂ) * s b) := by
                refine Finset.sum_congr rfl fun u hu => ?_
                rw [hv_expr u, (Finset.mem_filter.mp hu).2]
            _ = (ε : ℂ) * s a + (w a : ℂ) * ∑ b : Fin m, (((1 - ε) + (δ + ε) * N0 a b : ℝ) : ℂ) * s b := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hfiber_card, nsmul_eq_mul]
        have hwa : (w a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hw a))
        have hy_a : z * y a = (ε : ℂ) * y a +
            ∑ b : Fin m, (((1 - ε) + (δ + ε) * N0 a b : ℝ) : ℂ) * (w b : ℂ) * y b := by
          have h1 : z * y a = (z * s a) / (w a : ℂ) := by simp only [y]; ring
          rw [h1, hsum_a, add_div, mul_div_assoc, mul_div_cancel_left₀ _ hwa]
          congr 1
          refine Finset.sum_congr rfl fun b _ => ?_
          have hwb : (w b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hw b))
          simp only [y]; field_simp [hwb]
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, Matrix.map_apply, Complex.coe_algebraMap, M_quot, Matrix.of_apply, Pi.zero_apply]
        have h2 : ∑ b : Fin m,
            ((if a = b then z else 0) -
              (((if a = b then ε else 0) + (1 - ε) * (w b : ℝ) + (δ + ε) * N0 a b * (w b : ℝ) : ℝ) : ℂ)) * y b =
            z * y a - (ε : ℂ) * y a -
              ∑ b : Fin m, (((1 - ε) + (δ + ε) * N0 a b : ℝ) : ℂ) * (w b : ℂ) * y b := by
          have ht : ∀ b : Fin m,
              ((if a = b then z else 0) -
                (((if a = b then ε else 0) + (1 - ε) * (w b : ℝ) + (δ + ε) * N0 a b * (w b : ℝ) : ℝ) : ℂ)) * y b =
              (if a = b then (z - (ε : ℂ)) * y b else 0) -
                (((1 - ε) + (δ + ε) * N0 a b : ℝ) : ℂ) * (w b : ℂ) * y b := by
            intro b; by_cases hab : a = b <;> simp [hab] <;> ring
          simp_rw [ht]
          simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          ring
        rw [h2, hy_a]; ring
      have hz_M : z ∈ spectrum ℂ ((M_quot N0 w ε δ).map (algebraMap ℝ ℂ)) := by
        rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly]
        exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hy_ne, hy_eig⟩
      exact hMspec z hz_M

/-! ### Section 3: Fixed Finite-`K` Small-`ε` Perturbation Bridge (Zero Hurwitz!) -/

private noncomputable def N0_aug {m : ℕ} (N_core : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then N_core ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if j.val = 0 then 1 else 0

private def w_aug {m : ℕ} (w_core : Fin m → ℕ) (K : ℕ) : Fin (m + 1) → ℕ :=
  fun i => if hi : i.val < m then w_core ⟨i.val, hi⟩ else K

private noncomputable def B_core {m : ℕ} (N_core : Matrix (Fin m) (Fin m) ℝ)
    (w_core : Fin m → ℕ) (c : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 + c • (N_core * Matrix.diagonal (fun j => (w_core j : ℝ)))

private noncomputable def M_eff {m : ℕ} (hm : 0 < m) (N_core : Matrix (Fin m) (Fin m) ℝ)
    (w_core : Fin m → ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (N_core - Matrix.of (fun _ j => if j = ⟨0, hm⟩ then (1 : ℝ) else 0)) *
    Matrix.diagonal (fun j => (w_core j : ℝ))

private noncomputable def T_tau {m : ℕ} (hm : 0 < m) (N_core : Matrix (Fin m) (Fin m) ℝ)
    (w_core : Fin m → ℕ) (τ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let S : ℝ := ∑ j : Fin m, (w_core j : ℝ)
  (1 - (τ / (1 + τ * S)) • Matrix.of (fun _ j => (w_core j : ℝ))) * M_eff hm N_core w_core

private lemma sm_inv_mul {m : ℕ} (w_core : Fin m → ℕ) (τ : ℝ)
    (hden : 1 + τ * (∑ j : Fin m, (w_core j : ℝ)) ≠ 0) :
    (1 - (τ / (1 + τ * (∑ j : Fin m, (w_core j : ℝ)))) • Matrix.of (fun (_ : Fin m) j => (w_core j : ℝ))) *
      (1 + τ • Matrix.of (fun (_ : Fin m) j => (w_core j : ℝ))) = 1 := by
  let S : ℝ := ∑ j : Fin m, (w_core j : ℝ)
  let Jw : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun _ j => (w_core j : ℝ))
  have hJw2 : Jw * Jw = S • Jw := by
    ext i j
    simp only [Jw, S, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul]
  change (1 - (τ / (1 + τ * S)) • Jw) * (1 + τ • Jw) = 1
  simp only [sub_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_smul, hJw2]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  have hden' : 1 + τ * S ≠ 0 := hden
  have h0 : τ - τ / (1 + τ * S) - τ / (1 + τ * S) * τ * S = 0 := by field_simp [hden']; ring
  linear_combination Jw i j * h0

set_option maxHeartbeats 1200000 in
private lemma fixed_K_small_eps_bridge {m : ℕ} (hm : 0 < m)
    (N_core : Matrix (Fin m) (Fin m) ℝ) (w_core : Fin m → ℕ)
    (hw0 : w_core ⟨0, hm⟩ = 1) (hw_pos : ∀ i, 0 < w_core i)
    (hdiag : ∀ i, N_core i i = 0) (h01 : ∀ i j, N_core i j = 0 ∨ N_core i j = 1)
    (hN_ne : ∃ a b, a ≠ b ∧ N_core a b = 1)
    {q : ℝ} (hq : 1 < q) {K : ℕ} (hK : 0 < K)
    (hB_det : (B_core N_core w_core (1 + q)).det ≠ 0)
    (v : Fin m → ℝ) (hv_pos : ∀ i, 0 < v i)
    (hv_eq : B_core N_core w_core (1 + q) *ᵥ v = fun _ => 1)
    (hv0_lt : 0 < 1 - (1 + q) * v ⟨0, hm⟩)
    (hT_stab : ∀ z ∈ spectrum ℂ ((T_tau hm N_core w_core (1 / (K : ℝ))).map (algebraMap ℝ ℂ)),
      0 < (1 + ((1 + q : ℝ) : ℂ) * z).re) :
    Exception ((∑ i : Fin m, w_core i) + K) q := by
  classical
  let c : ℝ := 1 + q
  let N0 := N0_aug N_core
  let wt := w_aug w_core K
  have hwt_pos : ∀ i, 0 < wt i := by
    intro i; simp only [wt, w_aug]; split_ifs with hi
    · exact hw_pos _
    · exact hK
  have hN0_diag : ∀ i, N0 i i = 0 := by
    intro i; simp only [N0, N0_aug, Matrix.of_apply]
    split_ifs with hi h0
    · exact hdiag _
    · omega
    · rfl
  have hN0_01 : ∀ i j, N0 i j = 0 ∨ N0 i j = 1 := by
    intro i j; simp only [N0, N0_aug, Matrix.of_apply]
    split_ifs
    · exact h01 _ _
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hN0_ne : ∃ a b, a ≠ b ∧ N0 a b = 1 := by
    rcases hN_ne with ⟨a, b, hab, h1⟩
    refine ⟨a.castSucc, b.castSucc, fun h => hab (Fin.castSucc_injective m h), ?_⟩
    simp [N0, N0_aug, a.isLt, b.isLt, h1]
  have hsum_wt : (∑ i : Fin m, w_core i) + K = ∑ i : Fin (m + 1), wt i := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by simp [wt, w_aug, i.isLt]
    · simp [wt, w_aug]
  -- Step 1: Positivity of M_quot(ε)⁻¹ 1 for all small ε ∈ (0, ε2)
  let cfun : ℝ → ℝ := fun ε => 1 + q / (1 - ε)
  let B0 : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun ε => 1 + cfun ε • (N0 * Matrix.diagonal (fun j => (wt j : ℝ)))
  have hc0 : cfun 0 = c := by simp [cfun, c]
  have hB0_det0 : (B0 0).det ≠ 0 := by
    -- B0 0 *ᵥ x = 0 ⇒ x = 0 since B0 0 is block lower-triangular with B_core and 1!
    intro hdet
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨x, hx_ne, hx0⟩
    let xc : Fin m → ℝ := fun i => x i.castSucc
    have hxc0 : B_core N_core w_core c *ᵥ xc = 0 := by
      ext i
      have hi := congr_fun hx0 i.castSucc
      dsimp only [B0] at hi
      rw [hc0, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hi
      dsimp only [B_core]
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at hi ⊢
      rw [Fin.sum_univ_castSucc] at hi
      have hlast : N0 i.castSucc (Fin.last m) * (wt (Fin.last m) : ℝ) * x (Fin.last m) = 0 := by
        simp [N0, N0_aug, i.isLt]
      rw [hlast, add_zero] at hi
      rw [← hi]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [N0, N0_aug, wt, w_aug, i.isLt, j.isLt, xc]
    have hxc_zero : xc = 0 := by
      by_contra hne
      exact hB_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨xc, hne, hxc0⟩)
    have hlast0 : x (Fin.last m) = 0 := by
      have hm_eq := congr_fun hx0 (Fin.last m)
      dsimp only [B0] at hm_eq
      rw [hc0, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hm_eq
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at hm_eq
      rw [Fin.sum_univ_castSucc] at hm_eq
      have h0sum : ∑ j : Fin m, N0 (Fin.last m) j.castSucc * (wt j.castSucc : ℝ) * x j.castSucc = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hxj : x j.castSucc = 0 := congr_fun hxc_zero j
        rw [hxj, mul_zero]
      have hll : N0 (Fin.last m) (Fin.last m) = 0 := hN0_diag _
      rw [h0sum, hll] at hm_eq
      linarith
    apply hx_ne; ext i
    by_cases hi : i.val < m
    · exact congr_fun hxc_zero ⟨i.val, hi⟩
    · have : i = Fin.last m := by apply Fin.ext; simp only [Fin.val_last]; omega
      subst this; exact hlast0
  -- Explicit solution v_full of B0 0 *ᵥ v_full = 1:
  let v_full : Fin (m + 1) → ℝ := fun i =>
    if hi : i.val < m then v ⟨i.val, hi⟩ else 1 - c * v ⟨0, hm⟩
  have hv_full_pos : ∀ i, 0 < v_full i := by
    intro i; simp only [v_full]; split_ifs with hi
    · exact hv_pos _
    · exact hv0_lt
  have hv_full_eq : (B0 0) *ᵥ v_full = fun _ => 1 := by
    ext i
    dsimp only [B0]
    rw [hc0, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_castSucc]
    by_cases hi : i.val < m
    · have hlast : N0 i (Fin.last m) * (wt (Fin.last m) : ℝ) * v_full (Fin.last m) = 0 := by
        simp [N0, N0_aug, hi]
      rw [hlast, add_zero]
      have hcore := congr_fun hv_eq ⟨i.val, hi⟩
      dsimp only [B_core] at hcore
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hcore
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hcore
      have hsum_eq : ∑ j : Fin m, N0 i j.castSucc * (wt j.castSucc : ℝ) * v_full j.castSucc =
          ∑ j : Fin m, N_core ⟨i.val, hi⟩ j * (w_core j : ℝ) * v j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [N0, N0_aug, wt, w_aug, v_full, hi, j.isLt]
      rw [hsum_eq]; simp only [v_full, hi, ↓reduceDIte]; exact hcore
    · have hil : i = Fin.last m := by apply Fin.ext; simp only [Fin.val_last]; omega
      subst hil
      have hll : N0 (Fin.last m) (Fin.last m) = 0 := hN0_diag _
      rw [hll, zero_mul, zero_mul, add_zero]
      have hsum : ∑ j : Fin m, N0 (Fin.last m) j.castSucc * (wt j.castSucc : ℝ) * v_full j.castSucc =
          v ⟨0, hm⟩ := by
        have hterm : ∀ j : Fin m,
            N0 (Fin.last m) j.castSucc * (wt j.castSucc : ℝ) * v_full j.castSucc =
            if j = ⟨0, hm⟩ then v ⟨0, hm⟩ else 0 := by
          intro j
          by_cases hj0 : j = ⟨0, hm⟩
          · subst hj0; simp [N0, N0_aug, wt, w_aug, v_full, hw0, hm]
          · have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            simp only [N0, N0_aug, Matrix.of_apply, Fin.val_last, lt_irrefl, ↓reduceDIte,
              j.isLt, Fin.val_castSucc, hjv, ↓reduceIte, zero_mul]
            rw [if_neg hj0]
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      simp only [v_full, Fin.val_last, lt_irrefl, ↓reduceDIte]; ring
  -- By continuity of B0(ε)⁻¹ *ᵥ 1 at ε = 0, there is ε2 ∈ (0, 1) with positive solution y(ε) for all ε ∈ (0, ε2):
  have hcont_B0 : ContinuousAt B0 0 := by
    have hcont_c : ContinuousAt cfun 0 := by
      refine ContinuousAt.add continuousAt_const (ContinuousAt.div continuousAt_const ?_ (by norm_num))
      exact continuousAt_const.sub continuousAt_id
    exact continuousAt_const.add (hcont_c.smul continuousAt_const)
  have hcont_sol : ContinuousAt (fun ε => (B0 ε)⁻¹ *ᵥ (fun _ => 1)) 0 := by
    have hcont_det : ContinuousAt (fun ε => (B0 ε).det) 0 :=
      (continuous_id.matrix_det.continuousAt).comp hcont_B0
    have hcont_adj : ContinuousAt (fun ε => (B0 ε).adjugate) 0 :=
      (continuous_id.matrix_adjugate.continuousAt).comp hcont_B0
    have hcont_inv : ContinuousAt (fun ε => (B0 ε)⁻¹) 0 := by
      have h_eq : ∀ ε, (B0 ε)⁻¹ = (B0 ε).det⁻¹ • (B0 ε).adjugate := fun ε => by
        rw [Matrix.inv_def, Ring.inverse_eq_inv']
      simp_rw [h_eq]
      exact (hcont_det.inv₀ hB0_det0).smul hcont_adj
    rw [continuousAt_pi]; intro i
    simp only [Matrix.mulVec, dotProduct]
    rw [ContinuousAt]
    exact tendsto_finsetSum _ fun j _ =>
      ((continuousAt_pi.mp (continuousAt_pi.mp hcont_inv i) j).mul continuousAt_const)
  have hsol0 : (B0 0)⁻¹ *ᵥ (fun _ => 1) = v_full := by
    have hmul : (B0 0)⁻¹ *ᵥ ((B0 0) *ᵥ v_full) = (B0 0)⁻¹ *ᵥ (fun _ => 1) := by rw [hv_full_eq]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB0_det0),
      Matrix.one_mulVec] at hmul
    exact hmul.symm
  have hex_pos : ∃ ε2 : ℝ, 0 < ε2 ∧ ε2 ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε2 →
        ∃ y : Fin (m + 1) → ℝ, (∀ i, 0 < y i) ∧ (M_quot N0 wt ε (q * ε / (1 - ε))) *ᵥ y = fun _ => 1 := by
    have hev_det : ∀ᶠ ε in nhds (0 : ℝ), (B0 ε).det ≠ 0 :=
      (continuous_id.matrix_det.continuousAt.comp hcont_B0).eventually_ne hB0_det0
    have hev_pos : ∀ᶠ ε in nhds (0 : ℝ), ∀ i : Fin (m + 1), 0 < ((B0 ε)⁻¹ *ᵥ (fun _ => 1)) i := by
      rw [Filter.eventually_all]
      intro i
      have hci : ContinuousAt (fun ε => ((B0 ε)⁻¹ *ᵥ (fun _ => 1)) i) 0 :=
        (continuousAt_pi.mp hcont_sol) i
      have hpos0 : 0 < ((B0 0)⁻¹ *ᵥ (fun _ => 1)) i := by rw [hsol0]; exact hv_full_pos i
      exact hci.eventually (Ioi_mem_nhds hpos0)
    rcases Metric.eventually_nhds_iff.mp (hev_det.and hev_pos) with ⟨r, hr, hball⟩
    let ε2 := min r (1 / 2)
    refine ⟨ε2, lt_min hr (by norm_num), le_trans (min_le_right _ _) (by norm_num), fun ε hε0 hε2 => ?_⟩
    have hd : dist ε 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact lt_of_lt_of_le hε2 (min_le_left _ _)
    rcases hball hd with ⟨hdetε, hvε_pos⟩
    let vε : Fin (m + 1) → ℝ := (B0 ε)⁻¹ *ᵥ (fun _ => 1)
    have hB0_vε : B0 ε *ᵥ vε = fun _ => 1 := by
      simp only [vε, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetε),
        Matrix.one_mulVec]
    have hε1 : ε < 1 := lt_of_lt_of_le hε2 (le_trans (min_le_right _ _) (by norm_num))
    let σ : ℝ := ∑ j : Fin (m + 1), (wt j : ℝ) * vε j
    have hσ_pos : 0 < σ := Finset.sum_pos (fun j _ => mul_pos (Nat.cast_pos.mpr (hwt_pos j)) (hvε_pos j))
      ⟨Fin.last m, Finset.mem_univ _⟩
    let den : ℝ := ε + (1 - ε) * σ
    have hden_pos : 0 < den := by nlinarith
    refine ⟨fun i => vε i / den, fun i => div_pos (hvε_pos i) hden_pos, ?_⟩
    ext i
    have hBi := congr_fun hB0_vε i
    dsimp only [B0, cfun] at hBi
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hBi
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hBi
    simp only [Matrix.mulVec, dotProduct, M_quot, Matrix.of_apply]
    have h1m : 1 - ε ≠ 0 := sub_ne_zero.mpr (ne_of_gt hε1)
    have hcoeff : q * ε / (1 - ε) + ε = ε * (1 + q / (1 - ε)) := by field_simp [h1m]; ring
    have hcalc : ∑ j : Fin (m + 1),
        ((if i = j then ε else 0) + (1 - ε) * (wt j : ℝ) + (q * ε / (1 - ε) + ε) * N0 i j * (wt j : ℝ)) *
          (vε j / den) =
        (ε * (vε i + (1 + q / (1 - ε)) * ∑ j : Fin (m + 1), N0 i j * (wt j : ℝ) * vε j) +
          (1 - ε) * σ) / den := by
      rw [hcoeff]
      have ht : ∀ j : Fin (m + 1),
          ((if i = j then ε else 0) + (1 - ε) * (wt j : ℝ) +
            ε * (1 + q / (1 - ε)) * N0 i j * (wt j : ℝ)) * (vε j / den) =
          (if i = j then (ε * vε j) / den else 0) +
            ((1 - ε) * ((wt j : ℝ) * vε j)) / den +
            (ε * (1 + q / (1 - ε)) * (N0 i j * (wt j : ℝ) * vε j)) / den := by
        intro j; split_ifs <;> ring
      simp_rw [ht]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.sum_div, ← Finset.mul_sum]
      simp only [σ]; ring
    rw [hcalc, hBi]
    have hden_ne : ε + (1 - ε) * σ ≠ 0 := ne_of_gt hden_pos
    simp only [den]; field_simp [hden_ne]
  -- Step 2: Positive-stability of M_quot(ε) for all small ε ∈ (0, ε1) via unit-eigenvector projection!
  have hex_stab : ∃ ε1 : ℝ, 0 < ε1 ∧ ε1 ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε1 →
        ∀ z ∈ spectrum ℂ ((M_quot N0 wt ε (q * ε / (1 - ε))).map (algebraMap ℝ ℂ)), 0 < z.re := by
    by_contra hno
    push_neg at hno
    have hex_seq : ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / (k + 2 : ℝ) ∧
        ∃ z ∈ spectrum ℂ ((M_quot N0 wt ε (q * ε / (1 - ε))).map (algebraMap ℝ ℂ)), z.re ≤ 0 := by
      intro k
      have hk_pos : 0 < (1 : ℝ) / (k + 2 : ℝ) := by positivity
      have hk_le1 : (1 : ℝ) / (k + 2 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      exact hno (1 / (k + 2 : ℝ)) hk_pos hk_le1
    choose εs hεs_pos hεs_lt zs hzs_spec hzs_re using hex_seq
    have hεs_tendsto : Filter.Tendsto εs Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun k => le_of_lt (hεs_pos k)) (fun k => le_of_lt (hεs_lt k)) ?_
      have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using
        h1.comp (Filter.tendsto_add_atTop_nat 1)
    -- Conjugate M_quot(ε) by D_wt^{1/2} to H(ε) = (1 - ε) v_w v_wᵀ + ε A_K(ε)
    let vw : Fin (m + 1) → ℝ := fun i => Real.sqrt (wt i : ℝ)
    let ntot : ℝ := ∑ i : Fin (m + 1), (wt i : ℝ)
    have hntot_pos : 0 < ntot :=
      Finset.sum_pos (fun i _ => Nat.cast_pos.mpr (hwt_pos i)) ⟨Fin.last m, Finset.mem_univ _⟩
    let uvec : Fin (m + 1) → ℂ := fun i => ((vw i / Real.sqrt ntot : ℝ) : ℂ)
    have hu_norm : ∑ i : Fin (m + 1), ‖uvec i‖ ^ 2 = 1 := by
      have hterm : ∀ i, ‖uvec i‖ ^ 2 = (wt i : ℝ) / ntot := by
        intro i
        simp only [uvec, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, vw,
          Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (le_of_lt hntot_pos)]
      simp_rw [hterm, ← Finset.sum_div]
      exact div_self (ne_of_gt hntot_pos)
    let AK : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun ε =>
      1 + cfun ε • Matrix.of (fun i j => vw i * N0 i j * vw j)
    let Hmat : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun ε =>
      (1 - ε) • Matrix.of (fun i j => vw i * vw j) + ε • AK ε
    -- Each z_k is an eigenvalue of Hmat (ε_k) with a unit eigenvector x_k ∈ ℂ^{m+1}:
    have hex_unit : ∀ k : ℕ, ∃ x : Fin (m + 1) → ℂ,
        (∑ i, ‖x i‖ ^ 2 = 1) ∧
        (Hmat (εs k)).map (algebraMap ℝ ℂ) *ᵥ x = zs k • x := by
      intro k
      have hspec := hzs_spec k
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly] at hspec
      rcases Matrix.exists_mulVec_eq_zero_iff.mpr hspec with ⟨y, hy_ne, hy0⟩
      let x0 : Fin (m + 1) → ℂ := fun i => (vw i : ℂ) * y i
      have hx0_ne : x0 ≠ 0 := by
        intro h; apply hy_ne; ext i
        have hi := congr_fun h i
        have hvw : (vw i : ℂ) ≠ 0 := by
          exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hwt_pos i)))
        exact (mul_eq_zero.mp hi).resolve_left hvw
      have hnorm_pos : 0 < ∑ i, ‖x0 i‖ ^ 2 := by
        obtain ⟨i0, hi0⟩ : ∃ i, x0 i ≠ 0 := by
          by_contra h; push_neg at h; exact hx0_ne (funext h)
        exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i0, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi0)⟩
      let r : ℝ := Real.sqrt (∑ i, ‖x0 i‖ ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
      refine ⟨fun i => x0 i / (r : ℂ), ?_, ?_⟩
      · have ht : ∀ i, ‖x0 i / (r : ℂ)‖ ^ 2 = ‖x0 i‖ ^ 2 / r ^ 2 := by
          intro i; simp [norm_div, Complex.norm_real, abs_of_pos hr_pos, div_pow]
        simp_rw [ht, ← Finset.sum_div, r, Real.sq_sqrt (le_of_lt hnorm_pos)]
        exact div_self (ne_of_gt hnorm_pos)
      · ext i
        have hyi := congr_fun hy0 i
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, Matrix.map_apply, Complex.coe_algebraMap, M_quot, Matrix.of_apply, Pi.zero_apply] at hyi
        have hyeig : ∑ j, (((if i = j then εs k else 0) + (1 - εs k) * (wt j : ℝ) +
            (q * εs k / (1 - εs k) + εs k) * N0 i j * (wt j : ℝ) : ℝ) : ℂ) * y j = zs k * y i := by
          have h1 : ∑ j, ((if i = j then zs k else 0) -
              (((if i = j then εs k else 0) + (1 - εs k) * (wt j : ℝ) +
                (q * εs k / (1 - εs k) + εs k) * N0 i j * (wt j : ℝ) : ℝ) : ℂ)) * y j =
              zs k * y i - ∑ j, (((if i = j then εs k else 0) + (1 - εs k) * (wt j : ℝ) +
                (q * εs k / (1 - εs k) + εs k) * N0 i j * (wt j : ℝ) : ℝ) : ℂ) * y j := by
            simp_rw [sub_mul]
            simp only [Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte]
          rw [h1] at hyi; exact (sub_eq_zero.mp hyi).symm
        have hεk1 : 1 - εs k ≠ 0 := by
          have := hεs_lt k
          have : (1 : ℝ) / (k + 2 : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hH_eq : ∀ j, Hmat (εs k) i j * vw j =
            vw i * ((if i = j then εs k else 0) + (1 - εs k) * (wt j : ℝ) +
              (q * εs k / (1 - εs k) + εs k) * N0 i j * (wt j : ℝ)) := by
          intro j
          simp only [Hmat, AK, cfun, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
            Matrix.one_apply, smul_eq_mul]
          have hsq : vw j * vw j = (wt j : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
          have hc : εs k * (1 + q / (1 - εs k)) = q * εs k / (1 - εs k) + εs k := by
            field_simp [hεk1]; ring
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte, mul_one, hN0_diag, mul_zero, zero_mul, add_zero]
            rw [hsq]; ring
          · simp only [hij, ↓reduceIte, mul_zero, zero_add]
            calc ((1 - εs k) * (vw i * vw j) + εs k * ((1 + q / (1 - εs k)) * (vw i * N0 i j * vw j))) * vw j
                = (1 - εs k) * vw i * (vw j * vw j) + (εs k * (1 + q / (1 - εs k))) * vw i * N0 i j * (vw j * vw j) := by ring
              _ = vw i * ((1 - εs k) * (wt j : ℝ) + (q * εs k / (1 - εs k) + εs k) * N0 i j * (wt j : ℝ)) := by
                rw [hsq, hc]; ring
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
          Pi.smul_apply, smul_eq_mul, x0]
        calc ∑ j, (Hmat (εs k) i j : ℂ) * ((vw j : ℂ) * y j / (r : ℂ))
            = (∑ j, ((Hmat (εs k) i j * vw j : ℝ) : ℂ) * y j) / (r : ℂ) := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by push_cast; ring
          _ = ((vw i : ℂ) * ∑ j, (((if i = j then εs k else 0) + (1 - εs k) * (wt j : ℝ) +
                (q * εs k / (1 - εs k) + εs k) * N0 i j * (wt j : ℝ) : ℝ) : ℂ) * y j) / (r : ℂ) := by
              congr 1; simp_rw [hH_eq, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
          _ = zs k * ((vw i : ℂ) * y i / (r : ℂ)) := by rw [hyeig]; ring
    choose xs hxs_norm hxs_eig using hex_unit
    -- Project xs k = αs k • uvec + ys k with uvec ⬝ᵥ ys k = 0:
    let αs : ℕ → ℂ := fun k => ∑ i, uvec i * xs k i
    let ys : ℕ → (Fin (m + 1) → ℂ) := fun k i => xs k i - αs k * uvec i
    let μs : ℕ → ℂ := fun k => zs k / (εs k : ℂ)
    -- Uniform bound on AK(εs k) entries:
    let B_AK : ℝ := ∑ i, ∑ j, ‖(AK 0 i j : ℂ)‖ + 2 * (1 + 2 * q) * ntot * (m + 1 : ℝ)
    have hAK_bdd : ∀ k i j, ‖(AK (εs k) i j : ℂ)‖ ≤ 1 + (1 + 2 * q) * ntot := by
      intro k i j
      simp only [AK, cfun, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs]
      have hε_half : εs k < 1 / 2 := by
        have := hεs_lt k
        have : (1 : ℝ) / (k + 2 : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hcf : 0 ≤ 1 + q / (1 - εs k) ∧ 1 + q / (1 - εs k) ≤ 1 + 2 * q := by
        constructor
        · have : 0 < 1 - εs k := by linarith
          positivity
        · have h1m : 1 / 2 < 1 - εs k := by linarith
          have : q / (1 - εs k) ≤ 2 * q := by
            rw [div_le_iff₀ (by linarith)]; nlinarith
          linarith
      have hvw_le : ∀ a, vw a ≤ Real.sqrt ntot := fun a => by
        refine Real.sqrt_le_sqrt ?_
        exact Finset.single_le_sum (fun b _ => Nat.cast_nonneg _) (Finset.mem_univ a)
      have hN0_le : 0 ≤ N0 i j ∧ N0 i j ≤ 1 := by
        rcases hN0_01 i j with h | h <;> simp [h]
      have hprod : 0 ≤ vw i * N0 i j * vw j ∧ vw i * N0 i j * vw j ≤ ntot := by
        constructor
        · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hN0_le.1) (Real.sqrt_nonneg _)
        · calc vw i * N0 i j * vw j ≤ Real.sqrt ntot * 1 * Real.sqrt ntot := by
                have h1 : vw i * N0 i j ≤ Real.sqrt ntot * 1 :=
                  mul_le_mul (hvw_le i) hN0_le.2 hN0_le.1 (Real.sqrt_nonneg _)
                exact mul_le_mul h1 (hvw_le j) (Real.sqrt_nonneg _) (by linarith [Real.sqrt_nonneg ntot])
            _ = ntot := by rw [mul_one, Real.mul_self_sqrt (le_of_lt hntot_pos)]
      have hite : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      have habs : |(1 + q / (1 - εs k)) * (vw i * N0 i j * vw j)| ≤ (1 + 2 * q) * ntot := by
        rw [abs_of_nonneg (mul_nonneg hcf.1 hprod.1)]
        exact mul_le_mul hcf.2 hprod.2 hprod.1 (by linarith)
      exact le_trans (abs_add_le _ _) (add_le_add hite habs)
    -- Bound ‖(AK (εs k) *ᵥ xs k) i‖ and inner product with uvec:
    have hAKx_bdd : ∀ k i, ‖((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) i‖ ≤
        (m + 1 : ℝ) * (1 + (1 + 2 * q) * ntot) := by
      intro k i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap]
      have hx_le1 : ∀ j, ‖xs k j‖ ≤ 1 := fun j => by
        have hsq : ‖xs k j‖ ^ 2 ≤ ∑ a, ‖xs k a‖ ^ 2 :=
          Finset.single_le_sum (f := fun a => ‖xs k a‖ ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ j)
        rw [hxs_norm k] at hsq
        nlinarith [norm_nonneg (xs k j)]
      calc ‖∑ j : Fin (m + 1), (AK (εs k) i j : ℂ) * xs k j‖
          ≤ ∑ j : Fin (m + 1), ‖(AK (εs k) i j : ℂ) * xs k j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin (m + 1), (1 + (1 + 2 * q) * ntot) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul]
            exact le_trans (mul_le_mul_of_nonneg_left (hx_le1 j) (norm_nonneg _))
              (by rw [mul_one]; exact hAK_bdd k i j)
        _ = (m + 1 : ℝ) * (1 + (1 + 2 * q) * ntot) := by simp; ring
    let C_AK : ℝ := (m + 1 : ℝ) ^ 2 * (1 + (1 + 2 * q) * ntot)
    -- Bound |αs k| ≤ (2 * C_AK / ntot) * εs k!
    have hα_bdd : ∀ k, ‖αs k‖ ≤ (2 * C_AK / ntot) * εs k := by
      intro k
      have hdot : zs k * αs k = ((1 - εs k) * ntot : ℂ) * αs k +
          (εs k : ℂ) * ∑ i, uvec i * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) i := by
        have h1 : zs k * αs k = ∑ i, uvec i * (zs k * xs k i) := by
          simp only [αs, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1]
        have h2 : ∀ i, zs k * xs k i =
            ((1 - εs k) * ntot : ℂ) * αs k * uvec i +
              (εs k : ℂ) * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) i := by
          intro i
          have he := congr_fun (hxs_eig k) i
          have hHmap : (Hmat (εs k)).map (algebraMap ℝ ℂ) =
              ((1 - εs k : ℝ) : ℂ) • (Matrix.of (fun a b => vw a * vw b)).map (algebraMap ℝ ℂ) +
              (εs k : ℂ) • (AK (εs k)).map (algebraMap ℝ ℂ) := by
            ext a b; simp [Hmat, Complex.coe_algebraMap]
          rw [hHmap, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec] at he
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.coe_algebraMap] at he
          rw [← he]
          congr 1
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
            Complex.coe_algebraMap, αs, uvec]
          have hsq : Real.sqrt ntot * Real.sqrt ntot = ntot := Real.mul_self_sqrt (le_of_lt hntot_pos)
          have hrn : (Real.sqrt ntot : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hntot_pos)
          have hprod : ((1 - εs k) * ntot : ℂ) *
              (∑ j, ((vw j / Real.sqrt ntot : ℝ) : ℂ) * xs k j) * ((vw i / Real.sqrt ntot : ℝ) : ℂ) =
              ((1 - εs k : ℝ) : ℂ) * ∑ j, ((vw i * vw j : ℝ) : ℂ) * xs k j := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            push_cast
            have hsqC : (Real.sqrt ntot : ℂ) * (Real.sqrt ntot : ℂ) = (ntot : ℂ) := by
              exact_mod_cast hsq
            field_simp [hrn]
            rw [← hsqC]; ring
          exact hprod.symm
        simp_rw [h2, mul_add, Finset.sum_add_distrib]
        have hε_pull : ∑ i, uvec i * ((εs k : ℂ) * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) i) =
            (εs k : ℂ) * ∑ i, uvec i * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hε_pull]
        congr 1
        have hu2 : ∑ i, uvec i * uvec i = 1 := by
          have ht : ∀ i, uvec i * uvec i = ((wt i : ℝ) / ntot : ℂ) := by
            intro i; simp only [uvec]; push_cast
            have h1' : (vw i : ℂ) * (vw i : ℂ) = (wt i : ℂ) := by
              exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
            have h2' : (Real.sqrt ntot : ℂ) * (Real.sqrt ntot : ℂ) = (ntot : ℂ) := by
              exact_mod_cast Real.mul_self_sqrt (le_of_lt hntot_pos)
            rw [div_mul_div_comm, h1', h2']
          simp_rw [ht, ← Finset.sum_div]
          have : (∑ i, ((wt i : ℝ) : ℂ)) = (ntot : ℂ) := by simp [ntot]
          rw [this, div_self (by exact_mod_cast ne_of_gt hntot_pos)]
        set A : ℂ := ((1 - εs k) * ntot : ℂ) * αs k
        calc ∑ i, uvec i * (A * uvec i)
            = A * ∑ i, uvec i * uvec i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = A := by rw [hu2, mul_one]
      have hrearr : (((1 - εs k) * ntot : ℂ) - zs k) * αs k =
          -(εs k : ℂ) * ∑ i, uvec i * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) i := by
        linear_combination -hdot
      have hre_ge : ntot / 2 ≤ (((1 - εs k) * ntot : ℂ) - zs k).re := by
        have hε_half : εs k < 1 / 2 := by
          have := hεs_lt k
          have : (1 : ℝ) / (k + 2 : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hzr := hzs_re k
        simp only [Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.one_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        nlinarith
      have hnorm_lhs : ntot / 2 ≤ ‖((1 - εs k) * ntot : ℂ) - zs k‖ :=
        le_trans hre_ge (Complex.re_le_norm _)
      have hsum_bdd : ‖∑ i, uvec i * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) i‖ ≤ C_AK := by
        calc ‖∑ i, uvec i * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) i‖
            ≤ ∑ i, ‖uvec i * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) i‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin (m + 1), (m + 1 : ℝ) * (1 + (1 + 2 * q) * ntot) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [norm_mul]
              have hu_le1 : ‖uvec i‖ ≤ 1 := by
                have hsq : ‖uvec i‖ ^ 2 ≤ ∑ a, ‖uvec a‖ ^ 2 :=
                  Finset.single_le_sum (f := fun a => ‖uvec a‖ ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ i)
                rw [hu_norm] at hsq; nlinarith [norm_nonneg (uvec i)]
              exact le_trans (mul_le_mul_of_nonneg_right hu_le1 (norm_nonneg _))
                (by rw [one_mul]; exact hAKx_bdd k i)
          _ = C_AK := by simp [C_AK]; ring
      have hnorm_eq := congr_arg norm hrearr
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hεs_pos k)] at hnorm_eq
      have h1 : (ntot / 2) * ‖αs k‖ ≤ εs k * C_AK := by
        calc (ntot / 2) * ‖αs k‖ ≤ ‖((1 - εs k) * ntot : ℂ) - zs k‖ * ‖αs k‖ :=
              mul_le_mul_of_nonneg_right hnorm_lhs (norm_nonneg _)
          _ = εs k * ‖∑ i, uvec i * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) i‖ := hnorm_eq
          _ ≤ εs k * C_AK := mul_le_mul_of_nonneg_left hsum_bdd (le_of_lt (hεs_pos k))
      rw [div_mul_eq_mul_div, le_div_iff₀ hntot_pos]
      linarith
    have hα_tendsto : Filter.Tendsto αs Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun k => norm_nonneg _) hα_bdd ?_
      simpa using hεs_tendsto.const_mul (2 * C_AK / ntot)
    -- Projected equation: μs k * ys k i = ((AK (εs k)) *ᵥ xs k) i - (u ⬝ᵥ (AK (εs k) *ᵥ xs k)) * uvec i
    have hproj_eq : ∀ k i, μs k * ys k i =
        ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) i -
          (∑ j, uvec j * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) j) * uvec i := by
      intro k i
      have hε_ne : (εs k : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (hεs_pos k)
      have h1 : ∀ a, zs k * xs k a =
          ((1 - εs k) * ntot : ℂ) * αs k * uvec a +
            (εs k : ℂ) * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) a := by
        intro a
        have he := congr_fun (hxs_eig k) a
        have hHmap : (Hmat (εs k)).map (algebraMap ℝ ℂ) =
            ((1 - εs k : ℝ) : ℂ) • (Matrix.of (fun r b => vw r * vw b)).map (algebraMap ℝ ℂ) +
            (εs k : ℂ) • (AK (εs k)).map (algebraMap ℝ ℂ) := by
          ext r b; simp [Hmat, Complex.coe_algebraMap]
        rw [hHmap, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec] at he
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.coe_algebraMap] at he
        rw [← he]; congr 1
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, αs, uvec]
        have hsq : Real.sqrt ntot * Real.sqrt ntot = ntot := Real.mul_self_sqrt (le_of_lt hntot_pos)
        have hrn : (Real.sqrt ntot : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hntot_pos)
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        have hsqC : (Real.sqrt ntot : ℂ) * (Real.sqrt ntot : ℂ) = (ntot : ℂ) := by exact_mod_cast hsq
        field_simp [hrn]; rw [← hsqC]; ring
      have hdot : zs k * αs k = ((1 - εs k) * ntot : ℂ) * αs k +
          (εs k : ℂ) * ∑ j, uvec j * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) j := by
        have h2 : zs k * αs k = ∑ j, uvec j * (zs k * xs k j) := by
          simp only [αs, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h2]; simp_rw [h1, mul_add, Finset.sum_add_distrib]
        have hε_pull : ∑ j, uvec j * ((εs k : ℂ) * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) j) =
            (εs k : ℂ) * ∑ j, uvec j * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hε_pull]
        congr 1
        have hu2 : ∑ j, uvec j * uvec j = 1 := by
          have ht : ∀ j, uvec j * uvec j = ((wt j : ℝ) / ntot : ℂ) := by
            intro j; simp only [uvec]; push_cast
            have h1' : (vw j : ℂ) * (vw j : ℂ) = (wt j : ℂ) := by
              exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
            have h2' : (Real.sqrt ntot : ℂ) * (Real.sqrt ntot : ℂ) = (ntot : ℂ) := by
              exact_mod_cast Real.mul_self_sqrt (le_of_lt hntot_pos)
            rw [div_mul_div_comm, h1', h2']
          simp_rw [ht, ← Finset.sum_div]
          have : (∑ j, ((wt j : ℝ) : ℂ)) = (ntot : ℂ) := by simp [ntot]
          rw [this, div_self (by exact_mod_cast ne_of_gt hntot_pos)]
        set A : ℂ := ((1 - εs k) * ntot : ℂ) * αs k
        calc ∑ j, uvec j * (A * uvec j)
            = A * ∑ j, uvec j * uvec j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = A := by rw [hu2, mul_one]
      have hdiff : zs k * ys k i = (εs k : ℂ) * (((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) i -
          (∑ j, uvec j * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) j) * uvec i) := by
        simp only [ys]
        linear_combination h1 i - uvec i * hdot
      simp only [μs]
      rw [div_mul_eq_mul_div, hdiff, mul_div_cancel_left₀ _ hε_ne]
    -- Show ys k has norm squared 1 - ‖αs k‖^2 → 1, so eventually ∃ i with ‖ys k i‖ ≥ 1 / (2(m+1)), hence μs k is bounded!
    have hys_norm : ∀ k, ∑ i, ‖ys k i‖ ^ 2 = 1 - ‖αs k‖ ^ 2 := by
      intro k
      have ht : ∀ i, ‖ys k i‖ ^ 2 = ‖xs k i‖ ^ 2 - 2 * ((starRingEnd ℂ (αs k) * (uvec i * xs k i)).re) +
          ‖αs k‖ ^ 2 * ‖uvec i‖ ^ 2 := by
        intro i
        have hu_real : starRingEnd ℂ (uvec i) = uvec i := by simp [uvec]
        have h1 : ‖xs k i - αs k * uvec i‖ ^ 2 =
            ((xs k i - αs k * uvec i) * starRingEnd ℂ (xs k i - αs k * uvec i)).re := by
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [show ys k i = xs k i - αs k * uvec i from rfl, h1]
        have h2 : (xs k i - αs k * uvec i) * starRingEnd ℂ (xs k i - αs k * uvec i) =
            (xs k i * starRingEnd ℂ (xs k i)) -
            (starRingEnd ℂ (αs k) * (uvec i * xs k i) + starRingEnd ℂ (starRingEnd ℂ (αs k) * (uvec i * xs k i))) +
            (αs k * starRingEnd ℂ (αs k)) * (uvec i * starRingEnd ℂ (uvec i)) := by
          simp only [map_sub, map_mul, hu_real, Complex.conj_conj]; ring
        rw [h2]
        simp only [Complex.add_re, Complex.sub_re, Complex.mul_conj, Complex.re_ofReal_mul,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.conj_re]
        ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hxs_norm k, hu_norm, mul_one]
      have hre : ∑ i, (starRingEnd ℂ (αs k) * (uvec i * xs k i)).re = ‖αs k‖ ^ 2 := by
        rw [← Complex.re_sum, ← Finset.mul_sum]
        have : starRingEnd ℂ (αs k) * αs k = ((‖αs k‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [αs] at this ⊢; rw [this, Complex.ofReal_re]
      rw [hre]; ring
    -- Choose tail K0 so ‖αs k‖^2 ≤ 1/2 for k ≥ K0:
    have hev_α : ∀ᶠ k in Filter.atTop, ‖αs k‖ ^ 2 ≤ 1 / 2 := by
      have ht0 : Filter.Tendsto (fun k => ‖αs k‖ ^ 2) Filter.atTop (nhds 0) := by
        simpa using (hα_tendsto.norm).pow 2
      exact ht0.eventually (Iic_mem_nhds (by norm_num))
    rcases Filter.eventually_atTop.mp hev_α with ⟨K0, hK0⟩
    -- For k ≥ K0, ‖μs k‖ ≤ 4 * (m + 1) * C_AK!
    let R_μ : ℝ := 4 * (m + 1 : ℝ) * C_AK
    have hμ_bdd : ∀ k, K0 ≤ k → ‖μs k‖ ≤ R_μ := by
      intro k hk
      have hys_ge : 1 / 2 ≤ ∑ i, ‖ys k i‖ ^ 2 := by rw [hys_norm k]; linarith [hK0 k hk]
      have hex_i : ∃ i : Fin (m + 1), 1 / (2 * (m + 1 : ℝ)) ≤ ‖ys k i‖ ^ 2 := by
        by_contra hall; push_neg at hall
        have hlt : ∑ i : Fin (m + 1), ‖ys k i‖ ^ 2 < ∑ _i : Fin (m + 1), (1 / (2 * (m + 1 : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty ⟨Fin.last m, Finset.mem_univ _⟩ (fun i _ => hall i)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
        have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
        have : ((m + 1 : ℕ) : ℝ) * (1 / (2 * (m + 1 : ℝ))) = 1 / 2 := by push_cast; field_simp [hm1]
        linarith
      rcases hex_i with ⟨i0, hi0⟩
      have hnorm_y0 : 1 / (2 * (m + 1 : ℝ)) ≤ ‖ys k i0‖ := by
        have hle1 : ‖ys k i0‖ ≤ 1 := by
          have : ‖ys k i0‖ ^ 2 ≤ 1 := by
            have := Finset.single_le_sum (fun a _ => sq_nonneg ‖ys k a‖) (Finset.mem_univ i0)
            rw [hys_norm k] at this; nlinarith [sq_nonneg ‖αs k‖]
          nlinarith [norm_nonneg (ys k i0)]
        nlinarith [norm_nonneg (ys k i0), hi0, hle1]
      have hrhs : ‖μs k * ys k i0‖ ≤ 2 * C_AK := by
        rw [hproj_eq k i0]
        have h1 := hAKx_bdd k i0
        have h2 : ‖∑ j, uvec j * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) j‖ ≤ C_AK := by
          calc ‖∑ j, uvec j * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) j‖
              ≤ ∑ j, ‖uvec j * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) j‖ := norm_sum_le _ _
            _ ≤ ∑ _j : Fin (m + 1), (m + 1 : ℝ) * (1 + (1 + 2 * q) * ntot) := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [norm_mul]
                have hu_le1 : ‖uvec j‖ ≤ 1 := by
                  have hsq : ‖uvec j‖ ^ 2 ≤ ∑ a, ‖uvec a‖ ^ 2 :=
                    Finset.single_le_sum (f := fun a => ‖uvec a‖ ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ j)
                  rw [hu_norm] at hsq; nlinarith [norm_nonneg (uvec j)]
                exact le_trans (mul_le_mul_of_nonneg_right hu_le1 (norm_nonneg _))
                  (by rw [one_mul]; exact hAKx_bdd k j)
            _ = C_AK := by simp [C_AK]; ring
        have hu_le1 : ‖uvec i0‖ ≤ 1 := by
          have hsq : ‖uvec i0‖ ^ 2 ≤ ∑ a, ‖uvec a‖ ^ 2 :=
            Finset.single_le_sum (f := fun a => ‖uvec a‖ ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ i0)
          rw [hu_norm] at hsq; nlinarith [norm_nonneg (uvec i0)]
        have h1C : (m + 1 : ℝ) * (1 + (1 + 2 * q) * ntot) ≤ C_AK := by
          simp only [C_AK]
          have h1' : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith
          nlinarith [show 0 ≤ (m + 1 : ℝ) * (1 + (1 + 2 * q) * ntot) by positivity]
        calc ‖((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) i0 -
                (∑ j, uvec j * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) j) * uvec i0‖
            ≤ ‖((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) i0‖ +
              ‖(∑ j, uvec j * ((AK (εs k)).map (algebraMap ℝ ℂ) *ᵥ xs k) j) * uvec i0‖ := norm_sub_le _ _
          _ ≤ C_AK + C_AK * 1 := by
              rw [norm_mul]; exact add_le_add (le_trans h1 h1C) (mul_le_mul h2 hu_le1 (norm_nonneg _) (by positivity))
          _ = 2 * C_AK := by ring
      rw [norm_mul] at hrhs
      have hmul : ‖μs k‖ * (1 / (2 * (m + 1 : ℝ))) ≤ 2 * C_AK :=
        le_trans (mul_le_mul_of_nonneg_left hnorm_y0 (norm_nonneg _)) hrhs
      have hpos_d : 0 < 2 * (m + 1 : ℝ) := by positivity
      have : ‖μs k‖ / (2 * (m + 1 : ℝ)) ≤ 2 * C_AK := by simpa [div_eq_mul_inv] using hmul
      rw [div_le_iff₀ hpos_d] at this
      simp only [R_μ]; linarith
    -- Compactness on closedBall(0, R_μ) × closedBall(0, 1) (in Fin (m+1) → ℂ) gives convergent subsequence!
    let K_cpt : Set (ℂ × (Fin (m + 1) → ℂ)) :=
      Metric.closedBall (0 : ℂ) R_μ ×ˢ Metric.closedBall (0 : Fin (m + 1) → ℂ) 1
    have hK_cpt : IsCompact K_cpt :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hmem_K : ∀ j : ℕ, (μs (K0 + j), xs (K0 + j)) ∈ K_cpt := fun j => by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]; exact hμ_bdd (K0 + j) (Nat.le_add_right _ _)
      · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have hsq : ‖xs (K0 + j) i‖ ^ 2 ≤ ∑ a, ‖xs (K0 + j) a‖ ^ 2 :=
          Finset.single_le_sum (f := fun a => ‖xs (K0 + j) a‖ ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ i)
        rw [hxs_norm (K0 + j)] at hsq; nlinarith [norm_nonneg (xs (K0 + j) i)]
    rcases hK_cpt.tendsto_subseq hmem_K with ⟨⟨μ, x_lim⟩, _, φ, hφ_mono, hφ_lim⟩
    have hμ_lim : Filter.Tendsto (fun j => μs (K0 + φ j)) Filter.atTop (nhds μ) :=
      (continuous_fst.continuousAt.tendsto).comp hφ_lim
    have hx_lim : Filter.Tendsto (fun j => xs (K0 + φ j)) Filter.atTop (nhds x_lim) :=
      (continuous_snd.continuousAt.tendsto).comp hφ_lim
    have hshift : Filter.Tendsto (fun j => K0 + φ j) Filter.atTop Filter.atTop := by
      simpa [add_comm, Function.comp_def] using (Filter.tendsto_add_atTop_nat K0).comp hφ_mono.tendsto_atTop
    have hε_sub : Filter.Tendsto (fun j => εs (K0 + φ j)) Filter.atTop (nhds 0) :=
      hεs_tendsto.comp hshift
    have hα_sub : Filter.Tendsto (fun j => αs (K0 + φ j)) Filter.atTop (nhds 0) :=
      hα_tendsto.comp hshift
    -- Limits: μ.re ≤ 0, ‖x_lim‖₂ = 1 (so x_lim ≠ 0), uvec ⬝ᵥ x_lim = 0, and (AK 0 *ᵥ x_lim) - μ • x_lim = γ • uvec!
    have hμ_re : μ.re ≤ 0 := by
      have hre_lim : Filter.Tendsto (fun j => (μs (K0 + φ j)).re) Filter.atTop (nhds μ.re) :=
        Complex.continuous_re.continuousAt.tendsto.comp hμ_lim
      refine le_of_tendsto hre_lim (Filter.Eventually.of_forall fun j => ?_)
      simp only [μs, Complex.div_ofReal_re]
      exact div_nonpos_of_nonpos_of_nonneg (hzs_re _) (le_of_lt (hεs_pos _))
    have hx_norm1 : ∑ i, ‖x_lim i‖ ^ 2 = 1 := by
      have hcont : Continuous (fun x : Fin (m + 1) → ℂ => ∑ i, ‖x i‖ ^ 2) :=
        continuous_finset_sum _ fun i _ => ((continuous_apply i).norm).pow 2
      have hlim := (hcont.continuousAt.tendsto).comp hx_lim
      have hconst : (fun j => ∑ i, ‖xs (K0 + φ j) i‖ ^ 2) = fun _ => (1 : ℝ) :=
        funext fun j => hxs_norm _
      dsimp only [Function.comp_def] at hlim
      rw [hconst] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hx_ne : x_lim ≠ 0 := by
      intro h; rw [h] at hx_norm1; simp at hx_norm1
    have hx_orth : ∑ i, uvec i * x_lim i = 0 := by
      have hcont : Continuous (fun x : Fin (m + 1) → ℂ => ∑ i, uvec i * x i) :=
        continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)
      exact tendsto_nhds_unique ((hcont.continuousAt.tendsto).comp hx_lim) hα_sub
    -- Limit of projected equation:
    let γ : ℂ := ∑ j, uvec j * ((AK 0).map (algebraMap ℝ ℂ) *ᵥ x_lim) j
    have hAK_lim_eq : ∀ i, μ * x_lim i = ((AK 0).map (algebraMap ℝ ℂ) *ᵥ x_lim) i - γ * uvec i := by
      intro i
      have hlhs : Filter.Tendsto (fun j => μs (K0 + φ j) * ys (K0 + φ j) i) Filter.atTop (nhds (μ * x_lim i)) := by
        have hys_i : Filter.Tendsto (fun j => ys (K0 + φ j) i) Filter.atTop (nhds (x_lim i)) := by
          have : Filter.Tendsto (fun j => xs (K0 + φ j) i - αs (K0 + φ j) * uvec i) Filter.atTop
              (nhds (x_lim i - 0 * uvec i)) :=
            ((continuous_apply i).continuousAt.tendsto.comp hx_lim).sub (hα_sub.mul tendsto_const_nhds)
          simpa [ys] using this
        exact hμ_lim.mul hys_i
      have hAK_cont : ContinuousAt (fun ε => (AK ε).map (algebraMap ℝ ℂ)) 0 := by
        have hcont_c : ContinuousAt cfun 0 :=
          continuousAt_const.add (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num))
        change ContinuousAt (fun ε (a : Fin (m + 1)) (b : Fin (m + 1)) => ((AK ε).map (algebraMap ℝ ℂ)) a b) 0
        rw [continuousAt_pi]; intro a; rw [continuousAt_pi]; intro b
        simp only [AK, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Complex.coe_algebraMap]
        exact Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.add (hcont_c.smul continuousAt_const))
      have hAKx_lim : Filter.Tendsto
          (fun j => ((AK (εs (K0 + φ j))).map (algebraMap ℝ ℂ) *ᵥ xs (K0 + φ j)))
          Filter.atTop (nhds ((AK 0).map (algebraMap ℝ ℂ) *ᵥ x_lim)) := by
        rw [tendsto_pi_nhds]; intro a
        simp only [Matrix.mulVec, dotProduct]
        refine tendsto_finset_sum _ fun b _ => ?_
        have hM : Filter.Tendsto (fun j => (AK (εs (K0 + φ j))).map (algebraMap ℝ ℂ) a b)
            Filter.atTop (nhds ((AK 0).map (algebraMap ℝ ℂ) a b)) :=
          ((continuousAt_pi.mp (continuousAt_pi.mp hAK_cont a) b).tendsto).comp hε_sub
        exact hM.mul ((continuous_apply b).continuousAt.tendsto.comp hx_lim)
      have hrhs : Filter.Tendsto (fun j =>
          ((AK (εs (K0 + φ j))).map (algebraMap ℝ ℂ) *ᵥ xs (K0 + φ j)) i -
          (∑ b, uvec b * ((AK (εs (K0 + φ j))).map (algebraMap ℝ ℂ) *ᵥ xs (K0 + φ j)) b) * uvec i)
          Filter.atTop (nhds (((AK 0).map (algebraMap ℝ ℂ) *ᵥ x_lim) i - γ * uvec i)) := by
        refine ((continuous_apply i).continuousAt.tendsto.comp hAKx_lim).sub ?_
        exact (tendsto_finset_sum _ fun b _ =>
          tendsto_const_nhds.mul ((continuous_apply b).continuousAt.tendsto.comp hAKx_lim)).mul
          tendsto_const_nhds
      have heq_fn : (fun j => μs (K0 + φ j) * ys (K0 + φ j) i) =
          (fun j => ((AK (εs (K0 + φ j))).map (algebraMap ℝ ℂ) *ᵥ xs (K0 + φ j)) i -
            (∑ b, uvec b * ((AK (εs (K0 + φ j))).map (algebraMap ℝ ℂ) *ᵥ xs (K0 + φ j)) b) * uvec i) :=
        funext fun j => hproj_eq _ i
      rw [heq_fn] at hlhs
      exact tendsto_nhds_unique hlhs hrhs
    -- Convert to eigenvector x_core of T_tau(1/K) with eigenvalue (μ - 1) / c!
    let x_core : Fin m → ℂ := fun i => x_lim i.castSucc / (vw i.castSucc : ℂ)
    have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hsqrtK : (Real.sqrt (K : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hK_posR)
    have hlast_rel : x_lim (Fin.last m) / (Real.sqrt (K : ℝ) : ℂ) =
        -(1 / (K : ℂ)) * ∑ j : Fin m, (w_core j : ℂ) * x_core j := by
      have ho := hx_orth
      rw [Fin.sum_univ_castSucc] at ho
      have hrn : (Real.sqrt ntot : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hntot_pos)
      have ho2 : ∑ j : Fin m, (vw j.castSucc : ℂ) * x_lim j.castSucc +
          (Real.sqrt (K : ℝ) : ℂ) * x_lim (Fin.last m) = 0 := by
        have hmul : (Real.sqrt ntot : ℂ) * (∑ j : Fin m, uvec j.castSucc * x_lim j.castSucc +
            uvec (Fin.last m) * x_lim (Fin.last m)) = 0 := by rw [ho, mul_zero]
        rw [mul_add, Finset.mul_sum] at hmul
        convert hmul using 2
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [uvec]; push_cast; field_simp [hrn]
        · simp only [uvec, vw, wt, w_aug, Fin.val_last, lt_irrefl, ↓reduceDIte]
          push_cast; field_simp [hrn]
      have hsum_x : ∑ j : Fin m, (vw j.castSucc : ℂ) * x_lim j.castSucc =
          ∑ j : Fin m, (w_core j : ℂ) * x_core j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hvwj : (vw j.castSucc : ℂ) ≠ 0 := by
          exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hwt_pos j.castSucc)))
        have hsq : (vw j.castSucc : ℂ) * (vw j.castSucc : ℂ) = (w_core j : ℂ) := by
          have : vw j.castSucc * vw j.castSucc = (w_core j : ℝ) := by
            simp only [vw, wt, w_aug, Fin.val_castSucc, j.isLt, ↓reduceDIte]; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
          exact_mod_cast this
        simp only [x_core]; field_simp [hvwj]; rw [← hsq]; ring
      rw [hsum_x] at ho2
      have hsqK : (Real.sqrt (K : ℝ) : ℂ) * (Real.sqrt (K : ℝ) : ℂ) = (K : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (le_of_lt hK_posR)
      have hKC : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hK)
      field_simp [hsqrtK, hKC]
      linear_combination (Real.sqrt (K : ℝ) : ℂ) * ho2 - (x_lim (Fin.last m)) * hsqK
    have hx_core_ne : x_core ≠ 0 := by
      intro h; apply hx_ne; ext i
      by_cases hi : i.val < m
      · have h0 := congr_fun h ⟨i.val, hi⟩
        have hvw : (vw (⟨i.val, hi⟩ : Fin m).castSucc : ℂ) ≠ 0 := by
          exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hwt_pos (⟨i.val, hi⟩ : Fin m).castSucc)))
        simp only [x_core, Pi.zero_apply] at h0
        have : i = (⟨i.val, hi⟩ : Fin m).castSucc := Fin.ext rfl
        rw [this]
        exact (div_eq_zero_iff.mp h0).resolve_right hvw
      · have hil : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hil
        rw [h] at hlast_rel
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hlast_rel
        exact (div_eq_zero_iff.mp hlast_rel).resolve_right hsqrtK
    -- Subtract row m from row i < m of AK 0 *ᵥ x_lim - μ • x_lim = γ • uvec:
    have hrow_div : ∀ i : Fin (m + 1),
        (1 - μ) * (x_lim i / (vw i : ℂ)) +
          (c : ℂ) * ∑ j : Fin (m + 1), (N0 i j : ℂ) * (wt j : ℂ) * (x_lim j / (vw j : ℂ)) =
        γ / (Real.sqrt ntot : ℂ) := by
      intro i
      have hwi : (vw i : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hwt_pos i)))
      have he := hAK_lim_eq i
      have hAK0 : (AK 0).map (algebraMap ℝ ℂ) =
          1 + (c : ℂ) • (Matrix.of (fun a b => vw a * N0 a b * vw b)).map (algebraMap ℝ ℂ) := by
        ext a b; by_cases hab : a = b <;> simp [AK, hc0, hab, Complex.coe_algebraMap]
      rw [hAK0, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at he
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        Complex.coe_algebraMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, uvec] at he
      have hsum_j : ∑ j : Fin (m + 1), ((vw i * N0 i j * vw j : ℝ) : ℂ) * x_lim j =
          (vw i : ℂ) * ∑ j : Fin (m + 1), (N0 i j : ℂ) * (wt j : ℂ) * (x_lim j / (vw j : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hwj : (vw j : ℂ) ≠ 0 := by
          exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hwt_pos j)))
        have hsqj : (vw j : ℂ) * (vw j : ℂ) = (wt j : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
        push_cast; field_simp [hwj]; rw [← hsqj]; ring
      rw [hsum_j] at he
      push_cast at he
      field_simp [hwi]
      have hrn : (Real.sqrt ntot : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hntot_pos)
      field_simp [hrn] at he ⊢
      linear_combination -he
    have hrow_m : (1 - μ) * (x_lim (Fin.last m) / (Real.sqrt (K : ℝ) : ℂ)) +
        (c : ℂ) * x_core ⟨0, hm⟩ = γ / (Real.sqrt ntot : ℂ) := by
      have hm_r := hrow_div (Fin.last m)
      have hvwm : vw (Fin.last m) = Real.sqrt (K : ℝ) := by simp [vw, wt, w_aug]
      rw [hvwm] at hm_r
      rw [Fin.sum_univ_castSucc] at hm_r
      have hll : N0 (Fin.last m) (Fin.last m) = 0 := hN0_diag _
      rw [hll, Complex.ofReal_zero, zero_mul, zero_mul, add_zero] at hm_r
      have hsum0 : ∑ j : Fin m, (N0 (Fin.last m) j.castSucc : ℂ) * (wt j.castSucc : ℂ) *
          (x_lim j.castSucc / (vw j.castSucc : ℂ)) = x_core ⟨0, hm⟩ := by
        have ht : ∀ j : Fin m, (N0 (Fin.last m) j.castSucc : ℂ) * (wt j.castSucc : ℂ) *
            (x_lim j.castSucc / (vw j.castSucc : ℂ)) = if j = ⟨0, hm⟩ then x_core ⟨0, hm⟩ else 0 := by
          intro j
          by_cases hj0 : j = ⟨0, hm⟩
          · subst hj0; simp [N0, N0_aug, wt, w_aug, hw0, hm, x_core]
          · have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            simp only [N0, N0_aug, Matrix.of_apply, Fin.val_last, lt_irrefl, ↓reduceDIte,
              j.isLt, Fin.val_castSucc, hjv, ↓reduceIte, Complex.ofReal_zero, zero_mul]
            rw [if_neg hj0]
        simp_rw [ht]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum0] at hm_r; exact hm_r
    have hcore_eq : ((1 - μ) • (1 + ((1 / (K : ℝ) : ℝ) : ℂ) •
          (Matrix.of (fun _ j : Fin m => (w_core j : ℝ))).map (algebraMap ℝ ℂ))) *ᵥ x_core +
        (c : ℂ) • ((M_eff hm N_core w_core).map (algebraMap ℝ ℂ) *ᵥ x_core) = 0 := by
      ext i
      have hi_r := hrow_div i.castSucc
      rw [Fin.sum_univ_castSucc] at hi_r
      have hlast0 : N0 i.castSucc (Fin.last m) = 0 := by simp [N0, N0_aug, i.isLt]
      rw [hlast0, Complex.ofReal_zero, zero_mul, zero_mul, add_zero] at hi_r
      have hsum_i : ∑ j : Fin m, (N0 i.castSucc j.castSucc : ℂ) * (wt j.castSucc : ℂ) *
          (x_lim j.castSucc / (vw j.castSucc : ℂ)) =
          ∑ j : Fin m, (N_core i j : ℂ) * (w_core j : ℂ) * x_core j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [N0, N0_aug, wt, w_aug, i.isLt, j.isLt, x_core]
      rw [hsum_i] at hi_r
      have hdiff : (1 - μ) * (x_core i + (1 / (K : ℂ)) * ∑ j : Fin m, (w_core j : ℂ) * x_core j) +
          (c : ℂ) * ((∑ j : Fin m, (N_core i j : ℂ) * (w_core j : ℂ) * x_core j) - x_core ⟨0, hm⟩) = 0 := by
        have h := congr_arg₂ (· - ·) hi_r hrow_m
        rw [sub_self] at h
        rw [hlast_rel] at h
        linear_combination h
      simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Matrix.of_apply, M_eff, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Complex.coe_algebraMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hMeff_i : ∑ j : Fin m, (((N_core i j - if j = ⟨0, hm⟩ then 1 else 0) * (w_core j : ℝ) : ℝ) : ℂ) * x_core j =
          (∑ j : Fin m, (N_core i j : ℂ) * (w_core j : ℂ) * x_core j) - x_core ⟨0, hm⟩ := by
        have ht : ∀ j : Fin m,
            (((N_core i j - if j = ⟨0, hm⟩ then 1 else 0) * (w_core j : ℝ) : ℝ) : ℂ) * x_core j =
            (N_core i j : ℂ) * (w_core j : ℂ) * x_core j -
              (if j = ⟨0, hm⟩ then (w_core j : ℂ) * x_core j else 0) := by
          intro j; by_cases h : j = ⟨0, hm⟩ <;> simp [h] <;> ring
        simp_rw [ht]
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hw0,
          Nat.cast_one, one_mul]
      rw [hMeff_i]
      push_cast at hdiff ⊢
      have h1' : x_core i + (1 / (K : ℂ)) * ∑ j : Fin m, (w_core j : ℂ) * x_core j =
          x_core i + ∑ j : Fin m, ((K : ℂ)⁻¹ * (w_core j : ℂ)) * x_core j := by
        rw [Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      simpa [h1'] using hdiff
    -- Left-multiply by Sherman-Morrison inverse to get ((μ - 1)/c) • x_core = T_tau(1/K) *ᵥ x_core!
    let S : ℝ := ∑ j : Fin m, (w_core j : ℝ)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
    have hden_sm : 1 + (1 / (K : ℝ)) * S ≠ 0 := by positivity
    let InvSM : Matrix (Fin m) (Fin m) ℝ :=
      1 - ((1 / (K : ℝ)) / (1 + (1 / (K : ℝ)) * S)) • Matrix.of (fun _ j => (w_core j : ℝ))
    have hSM : InvSM * (1 + (1 / (K : ℝ)) • Matrix.of (fun _ j => (w_core j : ℝ))) = 1 :=
      sm_inv_mul w_core (1 / (K : ℝ)) hden_sm
    have hSM_C : InvSM.map (algebraMap ℝ ℂ) *
        (1 + ((1 / (K : ℝ) : ℝ) : ℂ) • (Matrix.of (fun (_ : Fin m) j => (w_core j : ℝ))).map (algebraMap ℝ ℂ)) = 1 := by
      have h1 : ((1 : Matrix (Fin m) (Fin m) ℝ) + (1 / (K : ℝ)) • Matrix.of (fun (_ : Fin m) j => (w_core j : ℝ))).map (algebraMap ℝ ℂ) =
          (1 : Matrix (Fin m) (Fin m) ℂ) + ((1 / (K : ℝ) : ℝ) : ℂ) • (Matrix.of (fun (_ : Fin m) j => (w_core j : ℝ))).map (algebraMap ℝ ℂ) := by
        ext a b; by_cases hab : a = b <;> simp [hab, Complex.coe_algebraMap]
      rw [← h1, ← Matrix.map_mul, hSM]
      ext a b; by_cases hab : a = b <;> simp [Matrix.map_apply, Matrix.one_apply, hab]
    have hT_eq : InvSM * M_eff hm N_core w_core = T_tau hm N_core w_core (1 / (K : ℝ)) := rfl
    have hmul_sm := congr_arg (InvSM.map (algebraMap ℝ ℂ) *ᵥ ·) hcore_eq
    rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSM_C, Matrix.one_mulVec,
      ← Matrix.map_mul, hT_eq] at hmul_sm
    have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by simp only [c]; linarith)
    let lam : ℂ := (μ - 1) / (c : ℂ)
    have hlam_eig : (Matrix.scalar (Fin m) lam - (T_tau hm N_core w_core (1 / (K : ℝ))).map (algebraMap ℝ ℂ)) *ᵥ x_core = 0 := by
      ext i
      have hi := congr_fun hmul_sm i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.sub_apply,
        Pi.zero_apply, lam]
      field_simp [hcC]
      linear_combination -hi
    have hlam_spec : lam ∈ spectrum ℂ ((T_tau hm N_core w_core (1 / (K : ℝ))).map (algebraMap ℝ ℂ)) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly]
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨x_core, hx_core_ne, hlam_eig⟩
    have hpos_re := hT_stab lam hlam_spec
    have h1clam : 1 + (c : ℂ) * lam = μ := by simp only [lam]; field_simp [hcC]; ring
    rw [h1clam] at hpos_re
    linarith
  -- Step 3: Combine blowup_reduction + hex_pos + hex_stab + exists_nondegenerate_in_Ioo!
  rcases blowup_reduction N0 wt hwt_pos hN0_diag hN0_01 hN0_ne hsum_wt with
    ⟨G, hG_nonclique, hG_fp, hG_spec⟩
  rcases hex_pos with ⟨ε2, hε2_pos, hε2_le, hpos_fn⟩
  rcases hex_stab with ⟨ε1, hε1_pos, hε1_le, hstab_fn⟩
  let ε0 := min ε1 ε2
  have hε0_pos : 0 < ε0 := lt_min hε1_pos hε2_pos
  have hε0_le1 : ε0 ≤ 1 := le_trans (min_le_left _ _) hε1_le
  rcases exists_nondegenerate_in_Ioo G hq hε0_pos hε0_le1 with ⟨ε, hε_pos, hε_lt, hnondeg⟩
  have hε_lt1 : ε < 1 := lt_of_lt_of_le hε_lt hε0_le1
  rcases legal_params_of_q hq hε_pos hε_lt1 with ⟨hδ_pos, hε_leg, hq_eq⟩
  rcases hpos_fn ε hε_pos (lt_of_lt_of_le hε_lt (min_le_right _ _)) with ⟨y, hy_pos, hy_eq⟩
  refine ⟨G, ε, q * ε / (1 - ε), hε_pos, hδ_pos, hε_leg, hq_eq, hG_nonclique, hnondeg,
    hG_fp ε (q * ε / (1 - ε)) y hy_pos hy_eq,
    hG_spec ε (q * ε / (1 - ε)) hε_pos (hstab_fn ε hε_pos (lt_of_lt_of_le hε_lt (min_le_left _ _)))⟩

/-! ### Section 4: The `lcm`-Free Geometric Cascade Tower (`R = 400`, `W₀ = 400`, `M = 4 · 400^k`) -/

private def M_val (k : ℕ) : ℕ := 4 * 400 ^ k

private def W_seq (k : ℕ) : ℕ → ℕ
  | 0 => M_val k * 400
  | t + 1 => (t + 2) * ((M_val k * 400 * 400 ^ (t + 1)) / (t + 2))

private lemma k_mul_100_le_400_pow {k : ℕ} (hk : 3 ≤ k) : 100 * k ≤ 400 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    calc 100 * (m + 1) = 100 * m + 100 := by ring
      _ ≤ 400 ^ m + 400 ^ m := by
        have h1 : 100 ≤ 400 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
        omega
      _ ≤ 400 ^ m * 400 := by omega
      _ = 400 ^ (m + 1) := by rw [pow_succ]

private lemma W_seq_dvd (k l : ℕ) (hl : 2 ≤ l) : l ∣ W_seq k (l - 1) := by
  cases l with
  | zero => omega
  | succ l' =>
    cases l' with
    | zero => omega
    | succ t =>
      simp only [Nat.add_sub_cancel, W_seq]
      exact dvd_mul_right _ _

private lemma W_seq_le (k t : ℕ) : W_seq k t ≤ M_val k * 400 * 400 ^ t := by
  cases t with
  | zero => simp [W_seq]
  | succ t' =>
    simp only [W_seq]
    exact Nat.mul_div_le _ _

private lemma W_seq_ge_99_100 {k : ℕ} (hk : 3 ≤ k) {t : ℕ} (ht : t ≤ k - 2) :
    (99 / 100 : ℝ) * ((M_val k * 400 * 400 ^ t : ℕ) : ℝ) ≤ (W_seq k t : ℝ) := by
  cases t with
  | zero =>
    simp only [W_seq, pow_zero, mul_one]
    have hnn : (0 : ℝ) ≤ ((M_val k * 400 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  | succ t' =>
    have hlt : M_val k * 400 * 400 ^ (t' + 1) < W_seq k (t' + 1) + (t' + 2) := by
      simp only [W_seq]
      have hpos : 0 < t' + 2 := by omega
      have hrem := Nat.mod_lt (M_val k * 400 * 400 ^ (t' + 1)) hpos
      have hdiv := Nat.div_add_mod (M_val k * 400 * 400 ^ (t' + 1)) (t' + 2)
      omega
    have ht2 : t' + 2 ≤ k := by omega
    have h100 : 100 * (t' + 2) ≤ M_val k * 400 * 400 ^ (t' + 1) := by
      have h1 : 100 * (t' + 2) ≤ 100 * k := by omega
      have h2 : 100 * k ≤ 400 ^ k := k_mul_100_le_400_pow hk
      have h3 : 400 ^ k ≤ M_val k * 400 * 400 ^ (t' + 1) := by
        simp only [M_val]
        have hp : 1 ≤ 400 ^ (t' + 1) := Nat.one_le_pow _ _ (by norm_num)
        nlinarith
      omega
    have hltR : ((M_val k * 400 * 400 ^ (t' + 1) : ℕ) : ℝ) < (W_seq k (t' + 1) : ℝ) + ((t' + 2 : ℕ) : ℝ) := by
      exact_mod_cast hlt
    have h100R : 100 * ((t' + 2 : ℕ) : ℝ) ≤ ((M_val k * 400 * 400 ^ (t' + 1) : ℕ) : ℝ) := by
      exact_mod_cast h100
    linarith

private lemma W_seq_pos {k : ℕ} (hk : 3 ≤ k) {t : ℕ} (ht : t ≤ k - 2) : 0 < W_seq k t := by
  have h := W_seq_ge_99_100 hk ht
  have hpos : (0 : ℝ) < ((M_val k * 400 * 400 ^ t : ℕ) : ℝ) := by
    simp only [M_val]; positivity
  have hwpos : (0 : ℝ) < (W_seq k t : ℝ) := by linarith
  exact Nat.cast_pos.mp hwpos

private lemma W_seq_mono {k : ℕ} (hk : 3 ≤ k) {t1 t2 : ℕ} (h12 : t1 ≤ t2) (ht2 : t2 ≤ k - 2) :
    W_seq k t1 ≤ W_seq k t2 := by
  by_cases heq : t1 = t2
  · subst heq; exact le_rfl
  · have hlt : t1 + 1 ≤ t2 := by omega
    have hle1 : (W_seq k t1 : ℝ) ≤ ((M_val k * 400 * 400 ^ t1 : ℕ) : ℝ) := by
      exact_mod_cast W_seq_le k t1
    have hge2 : (99 / 100 : ℝ) * ((M_val k * 400 * 400 ^ t2 : ℕ) : ℝ) ≤ (W_seq k t2 : ℝ) :=
      W_seq_ge_99_100 hk ht2
    have hpow : 400 ^ t1 * 400 ≤ 400 ^ t2 := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hlt
    have hpowR : ((M_val k * 400 * 400 ^ t1 : ℕ) : ℝ) * 400 ≤ ((M_val k * 400 * 400 ^ t2 : ℕ) : ℝ) := by
      have : M_val k * 400 * 400 ^ t1 * 400 ≤ M_val k * 400 * 400 ^ t2 := by
        calc M_val k * 400 * 400 ^ t1 * 400 = M_val k * 400 * (400 ^ t1 * 400) := by ring
          _ ≤ M_val k * 400 * 400 ^ t2 := Nat.mul_le_mul_left _ hpow
      exact_mod_cast this
    have hR : (W_seq k t1 : ℝ) ≤ (W_seq k t2 : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((M_val k * 400 * 400 ^ t1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    exact Nat.cast_le.mp hR

private def w_tower (k : ℕ) (i : Fin (3 * k)) : ℕ :=
  if i.val = 0 then 1
  else if i.val = 1 then M_val k
  else if i.val = 2 then 1
  else if i.val = 3 then (k * M_val k - 1) * 400
  else if i.val = 4 then 400
  else if i.val = 5 then 1
  else
    let l := i.val / 3
    if i.val % 3 = 0 then W_seq k (l - 1)
    else if i.val % 3 = 1 then 1
    else ((k - l) * W_seq k (l - 1)) / l

private def N_edge (k i j : ℕ) : Bool :=
  (i == 1 && j == 2) ||
  (i == 2 && j == 0) ||
  (i == 3 && j == 5) ||
  (i == 4 && j == 1) ||
  (i == 4 && j == 5) ||
  (i == 5 && j == 0) ||
  (i == 5 && j == 1) ||
  (i == 0 && (j == 3 * (k - 1) || j == 3 * (k - 1) + 2)) ||
  (6 ≤ i && i % 3 == 0 && j == i + 1) ||
  (6 ≤ i && i % 3 == 1 &&
    (if i / 3 == 2 then (j == 3 || j == 4)
     else (j == 3 * (i / 3 - 1) || j == 3 * (i / 3 - 1) + 2))) ||
  (6 ≤ i && i % 3 == 2 && j == 2)

private noncomputable def N_tower (k : ℕ) : Matrix (Fin (3 * k)) (Fin (3 * k)) ℝ :=
  Matrix.of fun i j => if N_edge k i.val j.val then 1 else 0

private lemma w_tower_pos {k : ℕ} (hk : 3 ≤ k) (i : Fin (3 * k)) : 0 < w_tower k i := by
  simp only [w_tower]
  split_ifs with h0 h1 h2 h3 h4 h5 hr0 hr1
  · omega
  · simp only [M_val]; positivity
  · omega
  · have hM : 1 ≤ M_val k := by
      have : 0 < 4 * 400 ^ k := by positivity
      simp only [M_val]; omega
    have h2' : 2 ≤ k * M_val k := by nlinarith
    have : 1 ≤ k * M_val k - 1 := by omega
    omega
  · omega
  · omega
  · exact W_seq_pos hk (by omega)
  · omega
  · have hl2 : 2 ≤ i.val / 3 := by omega
    have hlk : i.val / 3 ≤ k - 1 := by omega
    have hkl : 1 ≤ k - i.val / 3 := by omega
    have hW : 0 < W_seq k (i.val / 3 - 1) := W_seq_pos hk (by omega)
    have hdvd : (i.val / 3) ∣ W_seq k (i.val / 3 - 1) := W_seq_dvd k (i.val / 3) hl2
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      by_contra hq0; push_neg at hq0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq; omega
    have hmul : (k - i.val / 3) * W_seq k (i.val / 3 - 1) = (i.val / 3) * ((k - i.val / 3) * q) := by
      rw [hq]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
    exact Nat.mul_pos hkl hq_pos

private lemma N_tower_diag {k : ℕ} (hk : 3 ≤ k) (i : Fin (3 * k)) : N_tower k i i = 0 := by
  simp only [N_tower, Matrix.of_apply]
  have hfalse : N_edge k i.val i.val = false := by
    simp only [N_edge]
    by_cases h6 : 6 ≤ i.val
    · have : i.val ≠ 0 ∧ i.val ≠ 1 ∧ i.val ≠ 2 ∧ i.val ≠ 3 ∧ i.val ≠ 4 ∧ i.val ≠ 5 := by omega
      have hd1 : i.val ≠ i.val + 1 := by omega
      have hd2 : i.val / 3 = 2 → i.val ≠ 3 ∧ i.val ≠ 4 := by omega
      have hd3 : i.val ≠ 3 * (i.val / 3 - 1) ∧ i.val ≠ 3 * (i.val / 3 - 1) + 2 := by omega
      split_ifs <;> simp_all <;> omega
    · have hk0 : 3 * (k - 1) ≥ 6 := by omega
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
      rcases this with h | h | h | h | h | h <;> simp [h] <;> omega
  simp [hfalse]

private lemma N_tower_01 (k : ℕ) (i j : Fin (3 * k)) : N_tower k i j = 0 ∨ N_tower k i j = 1 := by
  simp only [N_tower, Matrix.of_apply]
  split_ifs <;> simp

private lemma N_tower_ne {k : ℕ} (hk : 3 ≤ k) : ∃ a b : Fin (3 * k), a ≠ b ∧ N_tower k a b = 1 := by
  refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, fun h => by have := congr_arg Fin.val h; norm_num at this, ?_⟩
  simp [N_tower, N_edge]

private lemma k_sq_mul_12_le_400_pow {k : ℕ} (hk : 3 ≤ k) : 12 * k * k ≤ 400 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h4 : 12 * (m + 1) * (m + 1) ≤ 4 * (12 * m * m) := by nlinarith
    calc 12 * (m + 1) * (m + 1) ≤ 4 * (12 * m * m) := h4
      _ ≤ 4 * 400 ^ m := Nat.mul_le_mul_left 4 ih
      _ ≤ 400 * 400 ^ m := Nat.mul_le_mul_right _ (by norm_num)
      _ = 400 ^ (m + 1) := by rw [pow_succ, mul_comm]

private lemma sum_w_tower_le {k : ℕ} (hk : 3 ≤ k) :
    ∑ i : Fin (3 * k), w_tower k i ≤ 400 ^ (3 * k) := by
  have hbound : ∀ i : Fin (3 * k), w_tower k i ≤ k * M_val k * 400 * 400 ^ (k - 2) := by
    intro i
    have hM_pos : 1 ≤ M_val k := by
      have : 0 < 4 * 400 ^ k := by positivity
      simp only [M_val]; omega
    have hp_pos : 1 ≤ 400 ^ (k - 2) := Nat.one_le_pow _ _ (by norm_num)
    have hbig : M_val k * 400 ≤ k * M_val k * 400 * 400 ^ (k - 2) := by
      calc M_val k * 400 = 1 * M_val k * 400 * 1 := by ring
        _ ≤ k * M_val k * 400 * 1 := by nlinarith
        _ ≤ k * M_val k * 400 * 400 ^ (k - 2) := Nat.mul_le_mul_left _ hp_pos
    simp only [w_tower]
    split_ifs with h0 h1 h2 h3 h4 h5 hr0 hr1
    · omega
    · omega
    · omega
    · calc (k * M_val k - 1) * 400 ≤ k * M_val k * 400 :=
              Nat.mul_le_mul_right 400 (Nat.sub_le _ _)
        _ ≤ k * M_val k * 400 * 400 ^ (k - 2) := Nat.le_mul_of_pos_right _ hp_pos
    · omega
    · omega
    · have hl : i.val / 3 - 1 ≤ k - 2 := by omega
      calc W_seq k (i.val / 3 - 1) ≤ M_val k * 400 * 400 ^ (i.val / 3 - 1) := W_seq_le _ _
        _ ≤ M_val k * 400 * 400 ^ (k - 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hl)
        _ ≤ k * M_val k * 400 * 400 ^ (k - 2) := by
            have h1k : 1 * (M_val k * 400 * 400 ^ (k - 2)) ≤ k * (M_val k * 400 * 400 ^ (k - 2)) :=
              Nat.mul_le_mul_right _ (by omega)
            linarith
    · omega
    · have hl : i.val / 3 - 1 ≤ k - 2 := by omega
      calc ((k - i.val / 3) * W_seq k (i.val / 3 - 1)) / (i.val / 3)
          ≤ (k - i.val / 3) * W_seq k (i.val / 3 - 1) := Nat.div_le_self _ _
        _ ≤ k * W_seq k (i.val / 3 - 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ ≤ k * (M_val k * 400 * 400 ^ (k - 2)) :=
            Nat.mul_le_mul_left k (le_trans (W_seq_le _ _)
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hl)))
        _ = k * M_val k * 400 * 400 ^ (k - 2) := by ring
  calc ∑ i : Fin (3 * k), w_tower k i
      ≤ ∑ _i : Fin (3 * k), (k * M_val k * 400 * 400 ^ (k - 2)) := Finset.sum_le_sum fun i _ => hbound i
    _ = (12 * k * k) * (400 ^ k * 400 * 400 ^ (k - 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, M_val]; ring
    _ ≤ 400 ^ k * (400 ^ k * 400 * 400 ^ (k - 2)) :=
        Nat.mul_le_mul_right _ (k_sq_mul_12_le_400_pow hk)
    _ ≤ 400 ^ (3 * k) := by
        have h1 : 400 ^ k * (400 ^ k * 400 * 400 ^ (k - 2)) = 400 ^ (k + k + 1 + (k - 2)) := by
          rw [pow_add, pow_add, pow_add, pow_one]; ring
        rw [h1]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ### Section 5: Strict Positivity of `v = B_core(k+1)⁻¹ 1` & `det B_core(k+1) ≠ 0` -/

private noncomputable def A0_rec (k : ℕ) : ℕ → ℝ
  | 0 => (((k + 1 : ℝ) ^ 2 - (k + 1 : ℝ) + 1) / ((k + 1 : ℝ) ^ 3 * (W_seq k (k - 2) : ℝ)))
  | d + 1 => ((k : ℝ) + A0_rec k d) / ((k + 1 : ℝ) ^ 2 * (W_seq k (k - 3 - d) : ℝ))

private noncomputable def A1_rec (k : ℕ) : ℕ → ℝ
  | 0 => 1 / ((k + 1 : ℝ) ^ 3 * (W_seq k (k - 2) : ℝ)) + 1 / ((k - 1 : ℕ) : ℝ)
  | d + 1 => A1_rec k d / ((k + 1 : ℝ) ^ 2 * (W_seq k (k - 3 - d) : ℝ)) +
      ((d + 2 : ℕ) : ℝ) / ((k - 2 - d : ℕ) : ℝ)

private lemma A0_rec_bounds {k : ℕ} (hk : 3 ≤ k) :
    ∀ d : ℕ, d ≤ k - 3 →
      1 / (2 * (k + 1 : ℝ) ^ 2 * (W_seq k (k - 2) : ℝ)) ≤ A0_rec k d ∧ A0_rec k d ≤ 1 := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [A0_rec]
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1_sq : (16 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    have hk1_cu : (64 : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := by nlinarith
    have hWpos : (0 : ℝ) < (W_seq k (k - 2) : ℝ) := Nat.cast_pos.mpr (W_seq_pos hk le_rfl)
    have hW1 : (1 : ℝ) ≤ (W_seq k (k - 2) : ℝ) := by exact_mod_cast W_seq_pos hk le_rfl
    constructor
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (k + 1 : ℝ) ^ 3 ≤ 2 * (k + 1 : ℝ) ^ 2 * ((k + 1 : ℝ) ^ 2 - (k + 1 : ℝ) + 1) := by
        have hlin : (k + 1 : ℝ) ≤ 2 * ((k + 1 : ℝ) ^ 2 - (k + 1 : ℝ) + 1) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hlin (show (0 : ℝ) ≤ (k + 1 : ℝ) ^ 2 by positivity)
        linarith
      have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hWpos)
      linarith
    · rw [div_le_one (by positivity)]
      have h1 : (k + 1 : ℝ) ^ 2 - (k + 1 : ℝ) + 1 ≤ (k + 1 : ℝ) ^ 3 := by nlinarith
      have h2 : (k + 1 : ℝ) ^ 3 ≤ (k + 1 : ℝ) ^ 3 * (W_seq k (k - 2) : ℝ) :=
        le_mul_of_one_le_right (by positivity) hW1
      linarith
  | succ d ih =>
    intro hd
    have ⟨hlo, hhi⟩ := ih (by omega)
    simp only [A0_rec]
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1_sq : (16 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    have hWpos : (0 : ℝ) < (W_seq k (k - 3 - d) : ℝ) := Nat.cast_pos.mpr (W_seq_pos hk (by omega))
    have hW1 : (1 : ℝ) ≤ (W_seq k (k - 3 - d) : ℝ) := by exact_mod_cast W_seq_pos hk (by omega)
    have hWle : (W_seq k (k - 3 - d) : ℝ) ≤ (W_seq k (k - 2) : ℝ) := by
      exact_mod_cast W_seq_mono hk (by omega) le_rfl
    have hWtop : (0 : ℝ) < (W_seq k (k - 2) : ℝ) := Nat.cast_pos.mpr (W_seq_pos hk le_rfl)
    constructor
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hA0_pos : 0 < A0_rec k d := lt_of_lt_of_le (by positivity) hlo
      have h1 : (k + 1 : ℝ) ^ 2 * (W_seq k (k - 3 - d) : ℝ) ≤
          (k + 1 : ℝ) ^ 2 * (W_seq k (k - 2) : ℝ) :=
        mul_le_mul_of_nonneg_left hWle (by positivity)
      have h2 : 1 ≤ 2 * ((k : ℝ) + A0_rec k d) := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (k + 1 : ℝ) ^ 2 * (W_seq k (k - 2) : ℝ) by positivity)
      linarith
    · rw [div_le_one (by positivity)]
      have h1 : (k : ℝ) + A0_rec k d ≤ (k + 1 : ℝ) ^ 2 := by nlinarith
      have h2 : (k + 1 : ℝ) ^ 2 ≤ (k + 1 : ℝ) ^ 2 * (W_seq k (k - 3 - d) : ℝ) :=
        le_mul_of_one_le_right (by positivity) hW1
      linarith

private lemma A1_rec_bounds {k : ℕ} (hk : 3 ≤ k) :
    ∀ d : ℕ, d ≤ k - 3 → 0 < A1_rec k d ∧ A1_rec k d ≤ (k : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro _
    simp only [A1_rec]
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hW1 : (1 : ℝ) ≤ (W_seq k (k - 2) : ℝ) := by exact_mod_cast W_seq_pos hk le_rfl
    have hkm1 : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
    constructor
    · positivity
    · have h1 : 1 / ((k + 1 : ℝ) ^ 3 * (W_seq k (k - 2) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hk1_cu : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 3 := one_le_pow₀ (by linarith)
        nlinarith
      have h2 : 1 / ((k - 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
  | succ d ih =>
    intro hd
    have ⟨hlo, hhi⟩ := ih (by omega)
    simp only [A1_rec]
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hW1 : (1 : ℝ) ≤ (W_seq k (k - 3 - d) : ℝ) := by exact_mod_cast W_seq_pos hk (by omega)
    have hden2 : (2 : ℝ) ≤ ((k - 2 - d : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k - 2 - d by omega)
    have hd2_le : ((d + 2 : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
      have : d + 2 ≤ k - 1 := by omega
      have h1 : ((d + 2 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
      have h2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      linarith
    constructor
    · positivity
    · have h1 : A1_rec k d / ((k + 1 : ℝ) ^ 2 * (W_seq k (k - 3 - d) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hsq : (k : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith
        have h2 : (k + 1 : ℝ) ^ 2 ≤ (k + 1 : ℝ) ^ 2 * (W_seq k (k - 3 - d) : ℝ) :=
          le_mul_of_one_le_right (by positivity) hW1
        linarith
      have h2 : ((d + 2 : ℕ) : ℝ) / ((k - 2 - d : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith

private lemma tower_row_mulVec {k : ℕ} (hk : 3 ≤ k) (y : Fin (3 * k) → ℝ) :
    let Nw := fun i : Fin (3 * k) => ∑ j : Fin (3 * k), N_tower k i j * (w_tower k j : ℝ) * y j
    Nw ⟨0, by omega⟩ = (W_seq k (k - 2) : ℝ) * y ⟨3 * (k - 1), by omega⟩ +
      ((((k - (k - 1)) * W_seq k (k - 2)) / (k - 1) : ℕ) : ℝ) * y ⟨3 * (k - 1) + 2, by omega⟩ ∧
    Nw ⟨1, by omega⟩ = y ⟨2, by omega⟩ ∧
    Nw ⟨2, by omega⟩ = y ⟨0, by omega⟩ ∧
    Nw ⟨3, by omega⟩ = y ⟨5, by omega⟩ ∧
    Nw ⟨4, by omega⟩ = (M_val k : ℝ) * y ⟨1, by omega⟩ + y ⟨5, by omega⟩ ∧
    Nw ⟨5, by omega⟩ = y ⟨0, by omega⟩ + (M_val k : ℝ) * y ⟨1, by omega⟩ ∧
    (∀ (l : ℕ) (hl2 : 2 ≤ l) (hlk : l < k),
      Nw ⟨3 * l, by omega⟩ = y ⟨3 * l + 1, by omega⟩ ∧
      Nw ⟨3 * l + 2, by omega⟩ = y ⟨2, by omega⟩ ∧
      (l = 2 → Nw ⟨3 * l + 1, by omega⟩ =
        (((k * M_val k - 1) * 400 : ℕ) : ℝ) * y ⟨3, by omega⟩ + 400 * y ⟨4, by omega⟩) ∧
      (3 ≤ l → Nw ⟨3 * l + 1, by omega⟩ =
        (W_seq k (l - 2) : ℝ) * y ⟨3 * (l - 1), by omega⟩ +
        ((((k - (l - 1)) * W_seq k (l - 2)) / (l - 1) : ℕ) : ℝ) * y ⟨3 * (l - 1) + 2, by omega⟩)) := by
  intro Nw
  have hsum1 : ∀ (a : Fin (3 * k)) (i : Fin (3 * k)),
      (∀ j : Fin (3 * k), N_edge k i.val j.val = decide (j = a)) →
      Nw i = (w_tower k a : ℝ) * y a := by
    intro a i hcond
    simp only [Nw, N_tower, Matrix.of_apply]
    have ht : ∀ j : Fin (3 * k),
        (if N_edge k i.val j.val = true then (1 : ℝ) else 0) * (w_tower k j : ℝ) * y j =
        if j = a then (w_tower k j : ℝ) * y j else 0 := by
      intro j; rw [hcond j]; by_cases h : j = a <;> simp [h]
    simp_rw [ht]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum2 : ∀ (a b : Fin (3 * k)) (hab : a ≠ b) (i : Fin (3 * k)),
      (∀ j : Fin (3 * k), N_edge k i.val j.val = (decide (j = a) || decide (j = b))) →
      Nw i = (w_tower k a : ℝ) * y a + (w_tower k b : ℝ) * y b := by
    intro a b hab i hcond
    simp only [Nw, N_tower, Matrix.of_apply]
    have ht : ∀ j : Fin (3 * k),
        (if N_edge k i.val j.val = true then (1 : ℝ) else 0) * (w_tower k j : ℝ) * y j =
        (if j = a then (w_tower k j : ℝ) * y j else 0) +
          (if j = b then (w_tower k j : ℝ) * y j else 0) := by
      intro j; rw [hcond j]
      by_cases ha : j = a
      · subst ha; simp [hab]
      · by_cases hb : j = b
        · subst hb; simp [hab.symm]
        · simp [ha, hb]
    simp_rw [ht]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hsum2 ⟨3 * (k - 1), by omega⟩ ⟨3 * (k - 1) + 2, by omega⟩
      (fun h => by have := congr_arg Fin.val h; dsimp only at this; omega) ⟨0, by omega⟩ (fun j => by
        simp only [N_edge]; by_cases h1 : j.val = 3 * (k - 1) <;> by_cases h2 : j.val = 3 * (k - 1) + 2 <;>
          simp [Fin.ext_iff, h1, h2])
    rw [h]
    have hwA : w_tower k ⟨3 * (k - 1), by omega⟩ = W_seq k (k - 2) := by
      have h6 : 6 ≤ 3 * (k - 1) := by omega
      have hd : 3 * (k - 1) / 3 = k - 1 := by omega
      have hm : 3 * (k - 1) % 3 = 0 := by omega
      simp only [w_tower, show 3 * (k - 1) ≠ 0 by omega, show 3 * (k - 1) ≠ 1 by omega,
        show 3 * (k - 1) ≠ 2 by omega, show 3 * (k - 1) ≠ 3 by omega,
        show 3 * (k - 1) ≠ 4 by omega, show 3 * (k - 1) ≠ 5 by omega,
        ↓reduceIte, hd, hm]
      rw [show k - 1 - 1 = k - 2 by omega]
    have hwP : w_tower k ⟨3 * (k - 1) + 2, by omega⟩ = ((k - (k - 1)) * W_seq k (k - 2)) / (k - 1) := by
      have hd : (3 * (k - 1) + 2) / 3 = k - 1 := by omega
      have hm : (3 * (k - 1) + 2) % 3 = 2 := by omega
      simp only [w_tower, show 3 * (k - 1) + 2 ≠ 0 by omega, show 3 * (k - 1) + 2 ≠ 1 by omega,
        show 3 * (k - 1) + 2 ≠ 2 by omega, show 3 * (k - 1) + 2 ≠ 3 by omega,
        show 3 * (k - 1) + 2 ≠ 4 by omega, show 3 * (k - 1) + 2 ≠ 5 by omega,
        ↓reduceIte, hd, hm, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
      rw [show k - 1 - 1 = k - 2 by omega]
    rw [hwA, hwP]
  · have h := hsum1 ⟨2, by omega⟩ ⟨1, by omega⟩ (fun j => by
      simp only [N_edge]; by_cases hj : j.val = 2 <;> simp [Fin.ext_iff, hj])
    rw [h]; simp [w_tower]
  · have h := hsum1 ⟨0, by omega⟩ ⟨2, by omega⟩ (fun j => by
      simp only [N_edge]; by_cases hj : j.val = 0 <;> simp [Fin.ext_iff, hj])
    rw [h]; simp [w_tower]
  · have h := hsum1 ⟨5, by omega⟩ ⟨3, by omega⟩ (fun j => by
      simp only [N_edge]; by_cases hj : j.val = 5 <;> simp [Fin.ext_iff, hj])
    rw [h]; simp [w_tower]
  · have h := hsum2 ⟨1, by omega⟩ ⟨5, by omega⟩ (fun h => by have := congr_arg Fin.val h; dsimp only at this; omega)
      ⟨4, by omega⟩ (fun j => by
        simp only [N_edge]; by_cases h1 : j.val = 1 <;> by_cases h2 : j.val = 5 <;>
          simp [Fin.ext_iff, h1, h2])
    rw [h]; simp [w_tower]
  · have h := hsum2 ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h => by have := congr_arg Fin.val h; dsimp only at this; omega)
      ⟨5, by omega⟩ (fun j => by
        simp only [N_edge]; by_cases h1 : j.val = 0 <;> by_cases h2 : j.val = 1 <;>
          simp [Fin.ext_iff, h1, h2])
    rw [h]; simp [w_tower]
  · intro l hl2 hlk
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hsum1 ⟨3 * l + 1, by omega⟩ ⟨3 * l, by omega⟩ (fun j => by
        have h6 : 6 ≤ 3 * l := by omega
        have hm : 3 * l % 3 = 0 := by omega
        by_cases hj : j.val = 3 * l + 1 <;> simp [N_edge, Fin.ext_iff, hj, h6, hm] <;> omega)
      rw [h]
      have hwB : w_tower k ⟨3 * l + 1, by omega⟩ = 1 := by
        have hm : (3 * l + 1) % 3 = 1 := by omega
        simp only [w_tower, show 3 * l + 1 ≠ 0 by omega, show 3 * l + 1 ≠ 1 by omega,
          show 3 * l + 1 ≠ 2 by omega, show 3 * l + 1 ≠ 3 by omega,
          show 3 * l + 1 ≠ 4 by omega, show 3 * l + 1 ≠ 5 by omega, ↓reduceIte, hm,
          show (1 : ℕ) ≠ 0 by omega]
      rw [hwB]; simp
    · have h := hsum1 ⟨2, by omega⟩ ⟨3 * l + 2, by omega⟩ (fun j => by
        have h6 : 6 ≤ 3 * l + 2 := by omega
        have hm : (3 * l + 2) % 3 = 2 := by omega
        by_cases hj : j.val = 2 <;> simp [N_edge, Fin.ext_iff, hj, h6, hm] <;> omega)
      rw [h]; simp [w_tower]
    · intro hl_eq2
      subst hl_eq2
      have h := hsum2 ⟨3, by omega⟩ ⟨4, by omega⟩ (fun h => by have := congr_arg Fin.val h; dsimp only at this; omega)
        ⟨7, by omega⟩ (fun j => by
          simp only [N_edge]
          by_cases h1 : j.val = 3 <;> by_cases h2 : j.val = 4 <;> simp [Fin.ext_iff, h1, h2])
      rw [h]; simp [w_tower]
    · intro hl3
      have h := hsum2 ⟨3 * (l - 1), by omega⟩ ⟨3 * (l - 1) + 2, by omega⟩
        (fun h => by have := congr_arg Fin.val h; dsimp only at this; omega) ⟨3 * l + 1, by omega⟩ (fun j => by
          have h6 : 6 ≤ 3 * l + 1 := by omega
          have hm : (3 * l + 1) % 3 = 1 := by omega
          have hd : (3 * l + 1) / 3 = l := by omega
          by_cases h1 : j.val = 3 * (l - 1) <;> by_cases h2 : j.val = 3 * (l - 1) + 2 <;>
            simp [N_edge, Fin.ext_iff, h1, h2, h6, hm, hd, show l ≠ 2 by omega] <;> omega)
      rw [h]
      have hwA : w_tower k ⟨3 * (l - 1), by omega⟩ = W_seq k (l - 2) := by
        have hd : 3 * (l - 1) / 3 = l - 1 := by omega
        have hm : 3 * (l - 1) % 3 = 0 := by omega
        simp only [w_tower, show 3 * (l - 1) ≠ 0 by omega, show 3 * (l - 1) ≠ 1 by omega,
          show 3 * (l - 1) ≠ 2 by omega, show 3 * (l - 1) ≠ 3 by omega,
          show 3 * (l - 1) ≠ 4 by omega, show 3 * (l - 1) ≠ 5 by omega, ↓reduceIte, hd, hm]
        rw [show l - 1 - 1 = l - 2 by omega]
      have hwP : w_tower k ⟨3 * (l - 1) + 2, by omega⟩ = ((k - (l - 1)) * W_seq k (l - 2)) / (l - 1) := by
        have hd : (3 * (l - 1) + 2) / 3 = l - 1 := by omega
        have hm : (3 * (l - 1) + 2) % 3 = 2 := by omega
        simp only [w_tower, show 3 * (l - 1) + 2 ≠ 0 by omega, show 3 * (l - 1) + 2 ≠ 1 by omega,
          show 3 * (l - 1) + 2 ≠ 2 by omega, show 3 * (l - 1) + 2 ≠ 3 by omega,
          show 3 * (l - 1) + 2 ≠ 4 by omega, show 3 * (l - 1) + 2 ≠ 5 by omega, ↓reduceIte,
          hd, hm, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
        rw [show l - 1 - 1 = l - 2 by omega]
      rw [hwA, hwP]

private lemma w_P_cast {k l : ℕ} (hl2 : 2 ≤ l) (hlk : l < k) :
    ((((k - l) * W_seq k (l - 1)) / l : ℕ) : ℝ) =
      (((k - l : ℕ) : ℝ) / (l : ℝ)) * (W_seq k (l - 1) : ℝ) := by
  have hdvd : l ∣ W_seq k (l - 1) := W_seq_dvd k l hl2
  rcases hdvd with ⟨q, hq⟩
  have h1 : ((k - l) * W_seq k (l - 1)) / l = (k - l) * q := by
    have : (k - l) * W_seq k (l - 1) = l * ((k - l) * q) := by rw [hq]; ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  rw [h1, hq]
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hl_ne]

private noncomputable def v_tower (k : ℕ) (c xval : ℝ) (i : Fin (3 * k)) : ℝ :=
  if i.val = 0 then (c - 1 + xval) / c ^ 2
  else if i.val = 1 then xval
  else if i.val = 2 then (1 - xval) / c
  else if i.val = 3 then (1 + c ^ 2 * (M_val k : ℝ)) * xval
  else if i.val = 4 then (1 + c * (c - 1) * (M_val k : ℝ)) * xval
  else if i.val = 5 then (1 - (c ^ 2 * (M_val k : ℝ) + 1) * xval) / c
  else
    let l := i.val / 3
    let vl := A0_rec k (k - 1 - l) - A1_rec k (k - 1 - l) * xval
    if i.val % 3 = 0 then vl
    else if i.val % 3 = 1 then (1 - vl) / c
    else xval

private lemma v_tower_0 {k : ℕ} (hk : 3 ≤ k) (c xval : ℝ) :
    v_tower k c xval ⟨0, by omega⟩ = (c - 1 + xval) / c ^ 2 := by
  simp [v_tower]

private lemma v_tower_1 {k : ℕ} (hk : 3 ≤ k) (c xval : ℝ) :
    v_tower k c xval ⟨1, by omega⟩ = xval := by
  simp [v_tower]

private lemma v_tower_2 {k : ℕ} (hk : 3 ≤ k) (c xval : ℝ) :
    v_tower k c xval ⟨2, by omega⟩ = (1 - xval) / c := by
  simp [v_tower]

private lemma v_tower_3 {k : ℕ} (hk : 3 ≤ k) (c xval : ℝ) :
    v_tower k c xval ⟨3, by omega⟩ = (1 + c ^ 2 * (M_val k : ℝ)) * xval := by
  simp [v_tower]

private lemma v_tower_4 {k : ℕ} (hk : 3 ≤ k) (c xval : ℝ) :
    v_tower k c xval ⟨4, by omega⟩ = (1 + c * (c - 1) * (M_val k : ℝ)) * xval := by
  simp [v_tower]

private lemma v_tower_5 {k : ℕ} (hk : 3 ≤ k) (c xval : ℝ) :
    v_tower k c xval ⟨5, by omega⟩ = (1 - (c ^ 2 * (M_val k : ℝ) + 1) * xval) / c := by
  simp [v_tower]

private lemma v_tower_A {k l : ℕ} (hk : 3 ≤ k) (hl2 : 2 ≤ l) (hlk : l < k) (c xval : ℝ) :
    v_tower k c xval ⟨3 * l, by omega⟩ = A0_rec k (k - 1 - l) - A1_rec k (k - 1 - l) * xval := by
  have hd : (3 * l) / 3 = l := by omega
  have hm : (3 * l) % 3 = 0 := by omega
  unfold v_tower
  simp only [show (⟨3 * l, by omega⟩ : Fin (3 * k)).val = 3 * l from rfl,
    show 3 * l ≠ 0 by omega, show 3 * l ≠ 1 by omega, show 3 * l ≠ 2 by omega,
    show 3 * l ≠ 3 by omega, show 3 * l ≠ 4 by omega, show 3 * l ≠ 5 by omega,
    ↓reduceIte, hd, hm]

private lemma v_tower_B {k l : ℕ} (hk : 3 ≤ k) (hl2 : 2 ≤ l) (hlk : l < k) (c xval : ℝ) :
    v_tower k c xval ⟨3 * l + 1, by omega⟩ = (1 - (A0_rec k (k - 1 - l) - A1_rec k (k - 1 - l) * xval)) / c := by
  have hd : (3 * l + 1) / 3 = l := by omega
  have hm : (3 * l + 1) % 3 = 1 := by omega
  unfold v_tower
  simp only [show (⟨3 * l + 1, by omega⟩ : Fin (3 * k)).val = 3 * l + 1 from rfl,
    show 3 * l + 1 ≠ 0 by omega, show 3 * l + 1 ≠ 1 by omega, show 3 * l + 1 ≠ 2 by omega,
    show 3 * l + 1 ≠ 3 by omega, show 3 * l + 1 ≠ 4 by omega, show 3 * l + 1 ≠ 5 by omega,
    ↓reduceIte, hd, hm, show (1 : ℕ) ≠ 0 by omega]

private lemma v_tower_P {k l : ℕ} (hk : 3 ≤ k) (hl2 : 2 ≤ l) (hlk : l < k) (c xval : ℝ) :
    v_tower k c xval ⟨3 * l + 2, by omega⟩ = xval := by
  have hm : (3 * l + 2) % 3 = 2 := by omega
  unfold v_tower
  simp only [show (⟨3 * l + 2, by omega⟩ : Fin (3 * k)).val = 3 * l + 2 from rfl,
    show 3 * l + 2 ≠ 0 by omega, show 3 * l + 2 ≠ 1 by omega, show 3 * l + 2 ≠ 2 by omega,
    show 3 * l + 2 ≠ 3 by omega, show 3 * l + 2 ≠ 4 by omega, show 3 * l + 2 ≠ 5 by omega,
    ↓reduceIte, hm, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]

private noncomputable def bot_tower (k : ℕ) : ℝ :=
  (1 + (k : ℝ)) ^ 2 * 400 * (((k : ℝ) * (M_val k : ℝ) - 1) * (1 + (1 + (k : ℝ)) ^ 2 * (M_val k : ℝ)) +
    (1 + (1 + (k : ℝ)) * ((1 + (k : ℝ)) - 1) * (M_val k : ℝ)))

private lemma bot_tower_mul {k : ℕ} (hk : 3 ≤ k) (x : ℝ) :
    (1 + (k : ℝ)) ^ 2 * ((((k * M_val k - 1) * 400 : ℕ) : ℝ) * ((1 + (1 + (k : ℝ)) ^ 2 * (M_val k : ℝ)) * x) +
      400 * ((1 + (1 + (k : ℝ)) * ((1 + (k : ℝ)) - 1) * (M_val k : ℝ)) * x)) =
    bot_tower k * x := by
  have h1 : (((k * M_val k - 1) * 400 : ℕ) : ℝ) = ((k : ℝ) * (M_val k : ℝ) - 1) * 400 := by
    have hge1 : 1 ≤ k * M_val k := by
      have hM1 : 1 ≤ M_val k := by
        have : 0 < 4 * 400 ^ k := by positivity
        simp only [M_val]; omega
      nlinarith
    rw [Nat.cast_mul, Nat.cast_sub hge1]; simp
  unfold bot_tower; rw [h1]; ring

private lemma bot_tower_ge {k : ℕ} (hk : 3 ≤ k) :
    (1 / 2 : ℝ) * (k : ℝ) * (1 + (k : ℝ)) ^ 4 * 400 * (M_val k : ℝ) ^ 2 ≤ bot_tower k := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc_pos : (0 : ℝ) < 1 + (k : ℝ) := by linarith
  have hM : (M_val k : ℝ) = 4 * (400 : ℝ) ^ k := by simp [M_val]
  have hM_ge : (4 : ℝ) ≤ (M_val k : ℝ) := by
    rw [hM]; have : (1 : ℝ) ≤ (400 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith
  have hkm : (1 / 2 : ℝ) * (k : ℝ) * (M_val k : ℝ) ≤ (k : ℝ) * (M_val k : ℝ) - 1 := by nlinarith
  have hterm1 : (1 / 2 : ℝ) * (k : ℝ) * (M_val k : ℝ) * ((1 + (k : ℝ)) ^ 2 * (M_val k : ℝ)) ≤
      ((k : ℝ) * (M_val k : ℝ) - 1) * (1 + (1 + (k : ℝ)) ^ 2 * (M_val k : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hkm (show (0 : ℝ) ≤ (1 + (k : ℝ)) ^ 2 * (M_val k : ℝ) by positivity)
    have h2 : 0 ≤ ((k : ℝ) * (M_val k : ℝ) - 1) * 1 := by nlinarith
    linarith
  have hterm2 : 0 ≤ 1 + (1 + (k : ℝ)) * ((1 + (k : ℝ)) - 1) * (M_val k : ℝ) := by nlinarith
  have : (1 + (k : ℝ)) ^ 2 * 400 * ((1 / 2 : ℝ) * (k : ℝ) * (M_val k : ℝ) * ((1 + (k : ℝ)) ^ 2 * (M_val k : ℝ))) ≤ bot_tower k := by
    unfold bot_tower
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

private lemma bot_tower_pos {k : ℕ} (hk : 3 ≤ k) : 0 < bot_tower k := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hM_pos : (0 : ℝ) < (M_val k : ℝ) := by simp [M_val]
  exact lt_of_lt_of_le (by positivity) (bot_tower_ge hk)

private noncomputable def xval_tower (k : ℕ) : ℝ :=
  ((1 + (k : ℝ)) - 1 + A0_rec k (k - 3)) / (bot_tower k + A1_rec k (k - 3))

private lemma tower_det_ne_zero {k : ℕ} (hk : 3 ≤ k) :
    (B_core (N_tower k) (w_tower k) (1 + (k : ℝ))).det ≠ 0 := by
  set c : ℝ := 1 + (k : ℝ)
  have hc_eq : c = (k : ℝ) + 1 := by simp [c]; ring
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc_pos : 0 < c := by linarith
  have hbot_pos : 0 < bot_tower k := bot_tower_pos hk
  have ⟨hA1_pos, _⟩ := A1_rec_bounds hk (k - 3) le_rfl
  intro hd0
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hd0 with ⟨y, hy_ne, hy0⟩
  have hrow : ∀ i : Fin (3 * k),
      y i + c * (∑ j : Fin (3 * k), N_tower k i j * (w_tower k j : ℝ) * y j) = 0 := by
    intro i
    have hi := congr_fun hy0 i
    dsimp only [B_core] at hi
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hi
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ] using hi
  rcases tower_row_mulVec hk y with ⟨r0, r1, r2, r3, r4, r5, rhi⟩
  dsimp only at r0 r1 r2 r3 r4 r5 rhi
  have hy2 : y ⟨2, by omega⟩ = -y ⟨1, by omega⟩ / c := by
    have := hrow ⟨1, by omega⟩; rw [r1] at this; field_simp [ne_of_gt hc_pos]; linarith
  have hy0_eq : y ⟨0, by omega⟩ = y ⟨1, by omega⟩ / c ^ 2 := by
    have := hrow ⟨2, by omega⟩; rw [r2, hy2] at this; field_simp [ne_of_gt hc_pos] at this ⊢; linarith
  have hy5 : y ⟨5, by omega⟩ = -((c ^ 2 * (M_val k : ℝ) + 1) / c) * y ⟨1, by omega⟩ := by
    have := hrow ⟨5, by omega⟩; rw [r5, hy0_eq] at this; field_simp [ne_of_gt hc_pos] at this ⊢; linarith
  have hy3 : y ⟨3, by omega⟩ = (1 + c ^ 2 * (M_val k : ℝ)) * y ⟨1, by omega⟩ := by
    have := hrow ⟨3, by omega⟩; rw [r3, hy5] at this; field_simp [ne_of_gt hc_pos] at this ⊢; linarith
  have hy4 : y ⟨4, by omega⟩ = (1 + c * (c - 1) * (M_val k : ℝ)) * y ⟨1, by omega⟩ := by
    have := hrow ⟨4, by omega⟩; rw [r4, hy5] at this; field_simp [ne_of_gt hc_pos] at this ⊢; linarith
  have hyP : ∀ (l : ℕ) (hl2 : 2 ≤ l) (hlk : l < k), y ⟨3 * l + 2, by omega⟩ = y ⟨1, by omega⟩ := by
    intro l hl2 hlk
    have := hrow ⟨3 * l + 2, by omega⟩; rw [(rhi l hl2 hlk).2.1, hy2] at this
    field_simp [ne_of_gt hc_pos] at this ⊢; linarith
  have hyA_rec : ∀ d : ℕ, (hd : d ≤ k - 3) →
      y ⟨3 * (k - 1 - d), by omega⟩ = -A1_rec k d * y ⟨1, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      have h0' := hrow ⟨0, by omega⟩
      have hwP := w_P_cast (k := k) (l := k - 1) (by omega) (by omega)
      rw [show k - 1 - 1 = k - 2 by omega] at hwP
      rw [r0, hy0_eq, hyP (k - 1) (by omega) (by omega), hwP] at h0'
      have hksub : k - (k - 1) = 1 := by omega
      have hWpos : (0 : ℝ) < (W_seq k (k - 2) : ℝ) := Nat.cast_pos.mpr (W_seq_pos hk le_rfl)
      have hkm1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Nat.sub_zero, A1_rec, ← hc_eq]
      rw [hksub, Nat.cast_one] at h0'
      field_simp [ne_of_gt hc_pos, ne_of_gt hWpos, hkm1] at h0' ⊢
      linarith
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      set l := k - 1 - d with hl_def
      have hl3 : 3 ≤ l := by omega
      have hlk : l < k := by omega
      have hAl := hrow ⟨3 * l, by omega⟩
      have hBl := hrow ⟨3 * l + 1, by omega⟩
      rw [(rhi l (by omega) hlk).1] at hAl
      rw [(rhi l (by omega) hlk).2.2.2 hl3] at hBl
      have hyBl : y ⟨3 * l + 1, by omega⟩ = -y ⟨3 * l, by omega⟩ / c := by
        field_simp [ne_of_gt hc_pos]; linarith
      have hwP := w_P_cast (k := k) (l := l - 1) (by omega) (by omega)
      rw [show l - 1 - 1 = l - 2 by omega] at hwP
      rw [hyBl, hprev, hyP (l - 1) (by omega) (by omega), hwP] at hBl
      have heq2 : k - 3 - d = l - 2 := by omega
      have heq3 : k - (l - 1) = d + 2 := by omega
      have heq4 : k - 2 - d = l - 1 := by omega
      have hWpos : (0 : ℝ) < (W_seq k (l - 2) : ℝ) := Nat.cast_pos.mpr (W_seq_pos hk (by omega))
      have hlm1 : ((l - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfin : (⟨3 * (k - 1 - (d + 1)), by omega⟩ : Fin (3 * k)) = ⟨3 * (l - 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]
      rw [heq3] at hBl
      simp only [A1_rec, ← hc_eq, heq2, heq4]
      field_simp [ne_of_gt hc_pos, ne_of_gt hWpos, hlm1] at hBl ⊢
      linarith
  have hy6_top : y ⟨6, by omega⟩ = -A1_rec k (k - 3) * y ⟨1, by omega⟩ := by
    have := hyA_rec (k - 3) le_rfl
    convert this using 2; ext; simp; omega
  have hy6_bot : y ⟨6, by omega⟩ = bot_tower k * y ⟨1, by omega⟩ := by
    have hA2 := hrow ⟨6, by omega⟩
    have hB2 := hrow ⟨7, by omega⟩
    rw [(rhi 2 le_rfl (by omega)).1] at hA2
    rw [(rhi 2 le_rfl (by omega)).2.2.1 rfl, hy3, hy4] at hB2
    have hy7 : y ⟨7, by omega⟩ = -y ⟨6, by omega⟩ / c := by
      field_simp [ne_of_gt hc_pos]; linarith
    rw [hy7] at hB2
    have hbt := bot_tower_mul hk (y ⟨1, by omega⟩)
    have h1 : y ⟨6, by omega⟩ = c ^ 2 * ((((k * M_val k - 1) * 400 : ℕ) : ℝ) *
        ((1 + c ^ 2 * (M_val k : ℝ)) * y ⟨1, by omega⟩) +
        400 * ((1 + c * (c - 1) * (M_val k : ℝ)) * y ⟨1, by omega⟩)) := by
      field_simp [ne_of_gt hc_pos] at hB2; linarith
    rw [h1, hbt]
  have hy1_zero : y ⟨1, by omega⟩ = 0 := by
    have : (bot_tower k + A1_rec k (k - 3)) * y ⟨1, by omega⟩ = 0 := by linarith [hy6_top, hy6_bot]
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  apply hy_ne; ext i
  simp only [Pi.zero_apply]
  by_cases h6 : i.val < 6
  · have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
    rcases this with h | h | h | h | h | h
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h; rw [hi, hy0_eq, hy1_zero]; simp
    · have hi : i = ⟨1, by omega⟩ := Fin.ext h; rw [hi, hy1_zero]
    · have hi : i = ⟨2, by omega⟩ := Fin.ext h; rw [hi, hy2, hy1_zero]; simp
    · have hi : i = ⟨3, by omega⟩ := Fin.ext h; rw [hi, hy3, hy1_zero]; simp
    · have hi : i = ⟨4, by omega⟩ := Fin.ext h; rw [hi, hy4, hy1_zero]; simp
    · have hi : i = ⟨5, by omega⟩ := Fin.ext h; rw [hi, hy5, hy1_zero]; simp
  · set l := i.val / 3
    have hl2 : 2 ≤ l := by omega
    have hlk : l < k := by omega
    have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · have hi : i = ⟨3 * (k - 1 - (k - 1 - l)), by omega⟩ := by apply Fin.ext; dsimp only; omega
      rw [hi, hyA_rec (k - 1 - l) (by omega), hy1_zero]; simp
    · have hi : i = ⟨3 * l + 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
      have hAl := hrow ⟨3 * l, by omega⟩
      rw [(rhi l hl2 hlk).1] at hAl
      have hA0 : y ⟨3 * l, by omega⟩ = 0 := by
        have : (⟨3 * l, by omega⟩ : Fin (3 * k)) = ⟨3 * (k - 1 - (k - 1 - l)), by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [this, hyA_rec (k - 1 - l) (by omega), hy1_zero]; simp
      rw [hA0, zero_add] at hAl
      rw [hi]; exact (mul_eq_zero.mp hAl).resolve_left (ne_of_gt hc_pos)
    · have hi : i = ⟨3 * l + 2, by omega⟩ := by apply Fin.ext; dsimp only; omega
      rw [hi, hyP l hl2 hlk, hy1_zero]

private lemma tower_row_sol {k : ℕ} (hk : 3 ≤ k) :
    B_core (N_tower k) (w_tower k) (1 + (k : ℝ)) *ᵥ v_tower k (1 + (k : ℝ)) (xval_tower k) = (fun _ => 1) := by
  set c : ℝ := 1 + (k : ℝ)
  have hc_eq : c = (k : ℝ) + 1 := by simp [c]; ring
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc_pos : 0 < c := by linarith
  have hbot_pos : 0 < bot_tower k := bot_tower_pos hk
  have ⟨hA1_pos, _⟩ := A1_rec_bounds hk (k - 3) le_rfl
  ext i
  dsimp only [B_core]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
  rcases tower_row_mulVec hk (v_tower k c (xval_tower k)) with ⟨r0, r1, r2, r3, r4, r5, rhi⟩
  dsimp only at r0 r1 r2 r3 r4 r5 rhi
  have hv0 := v_tower_0 hk c (xval_tower k)
  have hv1 := v_tower_1 hk c (xval_tower k)
  have hv2 := v_tower_2 hk c (xval_tower k)
  have hv3 := v_tower_3 hk c (xval_tower k)
  have hv4 := v_tower_4 hk c (xval_tower k)
  have hv5 := v_tower_5 hk c (xval_tower k)
  have hvA : ∀ (l : ℕ) (hl2 : 2 ≤ l) (hlk : l < k),
      v_tower k c (xval_tower k) ⟨3 * l, by omega⟩ = A0_rec k (k - 1 - l) - A1_rec k (k - 1 - l) * xval_tower k :=
    fun l hl2 hlk => v_tower_A hk hl2 hlk c (xval_tower k)
  have hvB : ∀ (l : ℕ) (hl2 : 2 ≤ l) (hlk : l < k),
      v_tower k c (xval_tower k) ⟨3 * l + 1, by omega⟩ = (1 - (A0_rec k (k - 1 - l) - A1_rec k (k - 1 - l) * xval_tower k)) / c :=
    fun l hl2 hlk => v_tower_B hk hl2 hlk c (xval_tower k)
  have hvP : ∀ (l : ℕ) (hl2 : 2 ≤ l) (hlk : l < k), v_tower k c (xval_tower k) ⟨3 * l + 2, by omega⟩ = xval_tower k :=
    fun l hl2 hlk => v_tower_P hk hl2 hlk c (xval_tower k)
  by_cases h6 : i.val < 6
  · have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
    rcases this with h | h | h | h | h | h
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h
      have hwP := w_P_cast (k := k) (l := k - 1) (by omega) (by omega)
      rw [show k - 1 - 1 = k - 2 by omega] at hwP
      rw [hi, r0, hv0, hvA (k - 1) (by omega) (by omega), hvP (k - 1) (by omega) (by omega), hwP]
      have hksub : k - (k - 1) = 1 := by omega
      have h0sub : k - 1 - (k - 1) = 0 := by omega
      have hWpos : (0 : ℝ) < (W_seq k (k - 2) : ℝ) := Nat.cast_pos.mpr (W_seq_pos hk le_rfl)
      have hkm1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hksub, h0sub, Nat.cast_one]
      simp only [A0_rec, A1_rec, ← hc_eq]
      field_simp [ne_of_gt hc_pos, ne_of_gt hWpos, hkm1]; ring
    · have hi : i = ⟨1, by omega⟩ := Fin.ext h; rw [hi, r1, hv1, hv2]
      field_simp [ne_of_gt hc_pos]; ring
    · have hi : i = ⟨2, by omega⟩ := Fin.ext h; rw [hi, r2, hv2, hv0]
      field_simp [ne_of_gt hc_pos]; ring
    · have hi : i = ⟨3, by omega⟩ := Fin.ext h; rw [hi, r3, hv3, hv5]
      field_simp [ne_of_gt hc_pos]; ring
    · have hi : i = ⟨4, by omega⟩ := Fin.ext h; rw [hi, r4, hv4, hv1, hv5]
      field_simp [ne_of_gt hc_pos]; ring
    · have hi : i = ⟨5, by omega⟩ := Fin.ext h; rw [hi, r5, hv5, hv0, hv1]
      field_simp [ne_of_gt hc_pos]; ring
  · set l := i.val / 3
    have hl2 : 2 ≤ l := by omega
    have hlk : l < k := by omega
    have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · have hi : i = ⟨3 * l, by omega⟩ := (by apply Fin.ext; dsimp only; omega)
      rw [hi, (rhi l hl2 hlk).1, hvA l hl2 hlk, hvB l hl2 hlk]
      field_simp [ne_of_gt hc_pos]; ring
    · have hi : i = ⟨3 * l + 1, by omega⟩ := (by apply Fin.ext; dsimp only; omega)
      rw [hi, hvB l hl2 hlk]
      by_cases hl_eq2 : l = 2
      · have hi2 : (⟨3 * l + 1, by omega⟩ : Fin (3 * k)) = ⟨3 * 2 + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hsub : k - 1 - l = k - 3 := by omega
        rw [hi2, hsub, (rhi 2 le_rfl (by omega)).2.2.1 rfl, hv3, hv4]
        have hbt := bot_tower_mul hk (xval_tower k)
        have hx_eq : bot_tower k * xval_tower k = c - 1 + A0_rec k (k - 3) - A1_rec k (k - 3) * xval_tower k := by
          unfold xval_tower
          have hden : bot_tower k + A1_rec k (k - 3) ≠ 0 := by linarith
          field_simp [hden]; ring
        field_simp [ne_of_gt hc_pos]
        linarith [hbt, hx_eq]
      · have hl3 : 3 ≤ l := by omega
        have hwP := w_P_cast (k := k) (l := l - 1) (by omega) (by omega)
        rw [show l - 1 - 1 = l - 2 by omega] at hwP
        rw [(rhi l hl2 hlk).2.2.2 hl3, hvA (l - 1) (by omega) (by omega), hvP (l - 1) (by omega) (by omega), hwP]
        have hd_eq : k - 1 - (l - 1) = (k - 1 - l) + 1 := by omega
        have heqW : k - 3 - (k - 1 - l) = l - 2 := by omega
        have heqNum : (k - 1 - l) + 2 = k - (l - 1) := by omega
        have heqDen : k - 2 - (k - 1 - l) = l - 1 := by omega
        have hWpos : (0 : ℝ) < (W_seq k (l - 2) : ℝ) := Nat.cast_pos.mpr (W_seq_pos hk (by omega))
        have hlm1 : ((l - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hd_eq]
        simp only [A0_rec, A1_rec, ← hc_eq, heqW, heqNum, heqDen]
        field_simp [ne_of_gt hc_pos, ne_of_gt hWpos, hlm1]
        have hc1 : (k : ℝ) = c - 1 := by linarith
        rw [hc1]; ring
    · have hi : i = ⟨3 * l + 2, by omega⟩ := (by apply Fin.ext; dsimp only; omega)
      rw [hi, (rhi l hl2 hlk).2.1, hvP l hl2 hlk, hv2]
      field_simp [ne_of_gt hc_pos]; ring

private lemma tower_positivity_and_det {k : ℕ} (hk : 3 ≤ k) :
    (B_core (N_tower k) (w_tower k) (1 + (k : ℝ))).det ≠ 0 ∧
    ∃ v : Fin (3 * k) → ℝ,
      (∀ i, 0 < v i) ∧
      B_core (N_tower k) (w_tower k) (1 + (k : ℝ)) *ᵥ v = (fun _ => 1) ∧
      0 < 1 - (1 + (k : ℝ)) * v ⟨0, by omega⟩ := by
  set c : ℝ := 1 + (k : ℝ)
  have hc_eq : c = (k : ℝ) + 1 := by simp [c]; ring
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc_pos : 0 < c := by linarith
  have hM : (M_val k : ℝ) = 4 * (400 : ℝ) ^ k := by simp [M_val]
  have hM_pos : 0 < (M_val k : ℝ) := by rw [hM]; positivity
  have hbot_ge := bot_tower_ge hk
  have hbot_pos := bot_tower_pos hk
  have ⟨hA0_lo, hA0_hi⟩ := A0_rec_bounds hk (k - 3) le_rfl
  have ⟨hA1_pos, hA1_hi⟩ := A1_rec_bounds hk (k - 3) le_rfl
  have hW_top_pos : (0 : ℝ) < (W_seq k (k - 2) : ℝ) := Nat.cast_pos.mpr (W_seq_pos hk le_rfl)
  have hA0_pos : 0 < A0_rec k (k - 3) := lt_of_lt_of_le (by positivity) hA0_lo
  have hx_pos : 0 < xval_tower k := by unfold xval_tower; exact div_pos (by linarith) (by linarith)
  have hx_le : xval_tower k ≤ 2 / ((k : ℝ) * c ^ 3 * 400 * (M_val k : ℝ) ^ 2) := by
    have hnum : c - 1 + A0_rec k (k - 3) ≤ c := by linarith
    have hden : (1 / 2 : ℝ) * (k : ℝ) * c ^ 4 * 400 * (M_val k : ℝ) ^ 2 ≤ bot_tower k + A1_rec k (k - 3) := by linarith
    calc xval_tower k = (c - 1 + A0_rec k (k - 3)) / (bot_tower k + A1_rec k (k - 3)) := rfl
      _ ≤ c / ((1 / 2 : ℝ) * (k : ℝ) * c ^ 4 * 400 * (M_val k : ℝ) ^ 2) :=
          div_le_div₀ (by linarith) hnum (by positivity) hden
      _ = 2 / ((k : ℝ) * c ^ 3 * 400 * (M_val k : ℝ) ^ 2) := by
          field_simp [ne_of_gt hc_pos, ne_of_gt hM_pos]
  have hv_small : (c ^ 2 * (M_val k : ℝ) + 1) * xval_tower k < 1 := by
    have hM1 : (1 : ℝ) ≤ (M_val k : ℝ) := by
      exact_mod_cast (show 1 ≤ M_val k by unfold M_val; exact Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num)))
    have h1 : c ^ 2 * (M_val k : ℝ) + 1 ≤ 2 * c ^ 2 * (M_val k : ℝ) := by
      have hc2 : (1 : ℝ) ≤ c ^ 2 := one_le_pow₀ (by linarith)
      have : (1 : ℝ) ≤ c ^ 2 * (M_val k : ℝ) := le_trans hc2 (le_mul_of_one_le_right (sq_nonneg c) hM1)
      linarith
    have hmul : (c ^ 2 * (M_val k : ℝ) + 1) * xval_tower k ≤
        (2 * c ^ 2 * (M_val k : ℝ)) * (2 / ((k : ℝ) * c ^ 3 * 400 * (M_val k : ℝ) ^ 2)) :=
      mul_le_mul h1 hx_le (le_of_lt hx_pos) (by positivity)
    have hsimp : (2 * c ^ 2 * (M_val k : ℝ)) * (2 / ((k : ℝ) * c ^ 3 * 400 * (M_val k : ℝ) ^ 2)) =
        1 / (100 * (k : ℝ) * c * (M_val k : ℝ)) := by
      field_simp [ne_of_gt hc_pos, ne_of_gt hM_pos]; ring
    rw [hsimp] at hmul
    have hlt1 : 1 / (100 * (k : ℝ) * c * (M_val k : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      have hkc : (1 : ℝ) < 100 * (k : ℝ) * c := by
        have h100k : (300 : ℝ) ≤ 100 * (k : ℝ) := by linarith
        have := le_mul_of_one_le_right (show (0 : ℝ) ≤ 100 * (k : ℝ) by positivity) (show (1 : ℝ) ≤ c by linarith)
        linarith
      exact lt_of_lt_of_le hkc (le_mul_of_one_le_right (by positivity) hM1)
    linarith
  have hx_lt1 : xval_tower k < 1 := by
    have : (1 : ℝ) ≤ c ^ 2 * (M_val k : ℝ) + 1 := by linarith [mul_nonneg (sq_nonneg c) (Nat.cast_nonneg (α := ℝ) (M_val k))]
    have hle := le_mul_of_one_le_left (le_of_lt hx_pos) this
    linarith
  have hvl_bounds : ∀ (l : ℕ), 2 ≤ l → l < k →
      0 < A0_rec k (k - 1 - l) - A1_rec k (k - 1 - l) * xval_tower k ∧
      A0_rec k (k - 1 - l) - A1_rec k (k - 1 - l) * xval_tower k < 1 := by
    intro l hl2 hlk
    have ⟨hlo, hhi⟩ := A0_rec_bounds hk (k - 1 - l) (by omega)
    have ⟨hA1p, hA1h⟩ := A1_rec_bounds hk (k - 1 - l) (by omega)
    have hWle : (W_seq k (k - 2) : ℝ) ≤ (M_val k : ℝ) * 400 * (400 : ℝ) ^ (k - 2) := by
      exact_mod_cast W_seq_le k (k - 2)
    have hWpos : (0 : ℝ) < (W_seq k (k - 2) : ℝ) := Nat.cast_pos.mpr (W_seq_pos hk le_rfl)
    have hprod_lt : A1_rec k (k - 1 - l) * xval_tower k < 1 / (2 * c ^ 2 * (W_seq k (k - 2) : ℝ)) := by
      have h1 : A1_rec k (k - 1 - l) * xval_tower k ≤ (k : ℝ) * (2 / ((k : ℝ) * c ^ 3 * 400 * (M_val k : ℝ) ^ 2)) :=
        mul_le_mul hA1h hx_le (le_of_lt hx_pos) (by positivity)
      have h2 : (k : ℝ) * (2 / ((k : ℝ) * c ^ 3 * 400 * (M_val k : ℝ) ^ 2)) =
          2 / (c ^ 3 * 400 * (M_val k : ℝ) ^ 2) := by
        field_simp [show (k : ℝ) ≠ 0 by linarith, ne_of_gt hc_pos, ne_of_gt hM_pos]
      rw [h2] at h1
      have hlt : 2 / (c ^ 3 * 400 * (M_val k : ℝ) ^ 2) < 1 / (2 * c ^ 2 * (W_seq k (k - 2) : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hpow_le : (400 : ℝ) ^ (k - 2) * 400 ≤ (400 : ℝ) ^ k := by
          have : 400 ^ (k - 2) * 400 ≤ 400 ^ k := by
            rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        have hM_big : 4 * (W_seq k (k - 2) : ℝ) < c * 400 * (M_val k : ℝ) ^ 2 := by
          calc 4 * (W_seq k (k - 2) : ℝ)
              ≤ 4 * ((M_val k : ℝ) * 400 * (400 : ℝ) ^ (k - 2)) := by linarith
            _ = (M_val k : ℝ) * (4 * ((400 : ℝ) ^ (k - 2) * 400)) := by ring
            _ ≤ (M_val k : ℝ) * (4 * (400 : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hM_pos)
            _ = (M_val k : ℝ) ^ 2 := by rw [← hM]; ring
            _ = 1 * (M_val k : ℝ) ^ 2 := (one_mul _).symm
            _ < (c * 400) * (M_val k : ℝ) ^ 2 :=
                mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hM_pos)
            _ = c * 400 * (M_val k : ℝ) ^ 2 := by ring
        have hmul := mul_lt_mul_of_pos_left hM_big (sq_pos_of_pos hc_pos)
        linarith
      linarith
    rw [← hc_eq] at hlo
    have hA1x_pos : 0 < A1_rec k (k - 1 - l) * xval_tower k := mul_pos hA1p hx_pos
    exact ⟨by linarith, by linarith⟩
  refine ⟨tower_det_ne_zero hk, v_tower k c (xval_tower k), ?_, tower_row_sol hk, ?_⟩
  · intro i
    dsimp only [v_tower]
    split_ifs with h0 h1 h2 h3 h4 h5 hr0 hr1
    · exact div_pos (by linarith) (sq_pos_of_pos hc_pos)
    · exact hx_pos
    · exact div_pos (by linarith) hc_pos
    · exact mul_pos (by positivity) hx_pos
    · have : 0 < 1 + c * (c - 1) * (M_val k : ℝ) :=
        add_pos zero_lt_one (mul_pos (mul_pos hc_pos (by linarith)) hM_pos)
      exact mul_pos this hx_pos
    · exact div_pos (by linarith) hc_pos
    · exact (hvl_bounds (i.val / 3) (by omega) (by omega)).1
    · exact div_pos (by linarith [(hvl_bounds (i.val / 3) (by omega) (by omega)).2]) hc_pos
    · exact hx_pos
  · have hv0 := v_tower_0 hk c (xval_tower k)
    rw [hv0]
    have h1 : 1 - c * ((c - 1 + xval_tower k) / c ^ 2) = (1 - xval_tower k) / c := by
      field_simp [ne_of_gt hc_pos]; ring
    rw [h1]
    exact div_pos (by linarith) hc_pos

/-! ### Section 6: Exact Polynomials `E_poly`, `P_poly`, IVT Root Bracketing & Half-Plane Bound -/

private noncomputable def prodW (k j : ℕ) : ℝ :=
  ∏ t ∈ Finset.Ico j (k - 1), (W_seq k t : ℝ)

private lemma prodW_pos {k : ℕ} (hk : 3 ≤ k) (j : ℕ) : 0 < prodW k j := by
  apply Finset.prod_pos
  intro t ht
  rw [Finset.mem_Ico] at ht
  exact Nat.cast_pos.mpr (W_seq_pos hk (by omega))

private lemma prodW_top {k : ℕ} (hk : 3 ≤ k) : prodW k (k - 1) = 1 := by
  simp [prodW]

private lemma prodW_step {k j : ℕ} (hj : j < k - 1) :
    prodW k j = (W_seq k j : ℝ) * prodW k (j + 1) := by
  unfold prodW
  have hIco : Finset.Ico j (k - 1) = insert j (Finset.Ico (j + 1) (k - 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.prod_insert]
  simp

private noncomputable def e_coeff (k j : ℕ) : ℝ :=
  if j = 0 then (M_val k : ℝ) * (k : ℝ) * prodW k 0
  else ((k : ℝ) / (j : ℝ)) * prodW k (j - 1)

private noncomputable def o_coeff (k j : ℕ) : ℝ := prodW k j

private lemma e_coeff_zero (k : ℕ) :
    e_coeff k 0 = (M_val k : ℝ) * (k : ℝ) * prodW k 0 := by
  simp [e_coeff]

private lemma e_coeff_pos_idx {k j : ℕ} (hj : 0 < j) :
    e_coeff k j = ((k : ℝ) / (j : ℝ)) * prodW k (j - 1) := by
  simp [e_coeff, Nat.ne_of_gt hj]

private lemma e_coeff_top {k : ℕ} (hk : 3 ≤ k) : e_coeff k k = 1 := by
  rw [e_coeff_pos_idx (by omega), prodW_top hk]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk0]

private lemma e_coeff_pos {k j : ℕ} (hk : 3 ≤ k) (hj : j ≤ k) : 0 < e_coeff k j := by
  by_cases h0 : j = 0
  · subst h0; rw [e_coeff_zero]
    have hM : (0 : ℝ) < (M_val k : ℝ) := by simp [M_val]
    have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_pos (mul_pos hM hk0) (prodW_pos hk 0)
  · rw [e_coeff_pos_idx (Nat.pos_of_ne_zero h0)]
    have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    exact mul_pos (div_pos hk0 hj0) (prodW_pos hk (j - 1))

private lemma o_coeff_eq {k j : ℕ} (hk : 3 ≤ k) (hj : j < k) :
    o_coeff k j = (((j + 1 : ℕ) : ℝ) / (k : ℝ)) * e_coeff k (j + 1) := by
  rw [e_coeff_pos_idx (by omega)]
  have hsub : j + 1 - 1 = j := by omega
  rw [hsub]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hj0 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [o_coeff]; field_simp [hk0, hj0]

private noncomputable def r_ratio (k m : ℕ) : ℝ :=
  e_coeff k m / e_coeff k (m + 1)

private lemma r_ratio_zero {k : ℕ} (hk : 3 ≤ k) :
    r_ratio k 0 = (M_val k : ℝ) := by
  unfold r_ratio
  rw [e_coeff_zero, e_coeff_pos_idx (by omega)]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : prodW k 0 ≠ 0 := ne_of_gt (prodW_pos hk 0)
  simp only [Nat.cast_one, div_one, Nat.sub_self]
  field_simp [hk0, hp0]; ring

private lemma r_ratio_succ {k m : ℕ} (hk : 3 ≤ k) (hm1 : 1 ≤ m) (hmk : m < k) :
    r_ratio k m = (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (W_seq k (m - 1) : ℝ) := by
  unfold r_ratio
  rw [e_coeff_pos_idx (by omega), e_coeff_pos_idx (by omega)]
  have hsub1 : m + 1 - 1 = m := by omega
  have hstep : prodW k (m - 1) = (W_seq k (m - 1) : ℝ) * prodW k m := by
    have := prodW_step (k := k) (j := m - 1) (by omega)
    have h1 : m - 1 + 1 = m := by omega
    rwa [h1] at this
  rw [hsub1, hstep]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1' : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : prodW k m ≠ 0 := ne_of_gt (prodW_pos hk m)
  field_simp [hk0, hm0, hm1', hp0]

private lemma r_ratio_pos {k m : ℕ} (hk : 3 ≤ k) (hmk : m < k) : 0 < r_ratio k m :=
  div_pos (e_coeff_pos hk (by omega)) (e_coeff_pos hk (by omega))

private lemma r_ratio_zero_ge {k : ℕ} (hk : 3 ≤ k) : (100000 : ℝ) ≤ r_ratio k 0 := by
  rw [r_ratio_zero hk]
  simp only [M_val, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (400 : ℝ) ^ 3 ≤ (400 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) hk
  linarith [show (400 : ℝ) ^ 3 = 64000000 by norm_num]

private lemma r_ratio_gap {k m : ℕ} (hk : 3 ≤ k) (hm : m + 1 < k) :
    200 * r_ratio k m ≤ r_ratio k (m + 1) := by
  by_cases h0 : m = 0
  · subst h0
    rw [r_ratio_zero hk, r_ratio_succ hk le_rfl (by omega)]
    simp only [Nat.zero_add, Nat.sub_self, W_seq, pow_zero, mul_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one]
    have hM : (0 : ℝ) ≤ (M_val k : ℝ) := by positivity
    push_cast; linarith
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero h0
    rw [r_ratio_succ hk hm1 (by omega), r_ratio_succ hk (by omega) hm]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    have hWle : (W_seq k (m - 1) : ℝ) ≤ (M_val k : ℝ) * 400 * (400 : ℝ) ^ (m - 1) := by
      exact_mod_cast W_seq_le k (m - 1)
    have hWge : (99 / 100 : ℝ) * ((M_val k : ℝ) * 400 * (400 : ℝ) ^ m) ≤ (W_seq k m : ℝ) := by
      have h := W_seq_ge_99_100 hk (t := m) (by omega)
      push_cast at h; exact h
    have hpow : (400 : ℝ) ^ m = (400 : ℝ) ^ (m - 1) * 400 := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    have hWratio : 396 * (W_seq k (m - 1) : ℝ) ≤ (W_seq k m : ℝ) := by
      rw [hpow] at hWge; linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfrac : (3 / 4 : ℝ) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤
        (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      rw [show (3 / 4 : ℝ) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) =
          (3 * ((m + 1 : ℕ) : ℝ)) / (4 * (m : ℝ)) by ring]
      rw [div_le_div_iff₀ (by positivity) hm1_pos]
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      push_cast; nlinarith
    have hW_pos : (0 : ℝ) ≤ (W_seq k (m - 1) : ℝ) := Nat.cast_nonneg _
    have hf_pos : (0 : ℝ) ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by positivity
    have hstep1 : (3 / 4 : ℝ) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (396 * (W_seq k (m - 1) : ℝ)) ≤
        (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * (W_seq k m : ℝ) := by
      apply mul_le_mul hfrac hWratio (by positivity) (by positivity)
    have h297 : 200 * ((((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (W_seq k (m - 1) : ℝ)) ≤
        (3 / 4 : ℝ) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (396 * (W_seq k (m - 1) : ℝ)) := by
      have : (3 / 4 : ℝ) * (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (396 * (W_seq k (m - 1) : ℝ)) =
          297 * ((((m + 1 : ℕ) : ℝ) / (m : ℝ)) * (W_seq k (m - 1) : ℝ)) := by ring
      rw [this]; nlinarith [mul_nonneg hf_pos hW_pos]
    exact le_trans h297 hstep1

private lemma r_ratio_mono {k a b : ℕ} (hk : 3 ≤ k) (hab : a ≤ b) (hb : b < k) :
    r_ratio k a ≤ r_ratio k b := by
  induction hab with
  | refl => exact le_rfl
  | @step c hac ih =>
    have h1 := ih (by omega)
    have h2 := r_ratio_gap hk hb
    have hp := r_ratio_pos hk (show c < k by omega)
    linarith

private noncomputable def Q_poly (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), e_coeff k j * (-u) ^ j

private noncomputable def E_poly (k : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), (e_coeff k j : ℂ) * z ^ (2 * j)

private noncomputable def O_poly (k : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range k, (o_coeff k j : ℂ) * z ^ (2 * j + 1)

private noncomputable def P_poly (k : ℕ) (z : ℂ) : ℂ :=
  E_poly k z + O_poly k z

private noncomputable def E_abs (k : ℕ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), e_coeff k j * r ^ (2 * j)

private lemma sum_decay_left (f : ℕ → ℝ) (m : ℕ)
    (hnn : ∀ j ≤ m, 0 ≤ f j) (hdec : ∀ j < m, f j ≤ (1 / 100 : ℝ) * f (j + 1)) :
    ∑ j ∈ Finset.range m, f j ≤ (1 / 50 : ℝ) * f m := by
  induction m with
  | zero => simp; linarith [hnn 0 le_rfl]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun j hj => hnn j (by omega)) (fun j hj => hdec j (by omega))
    have h2 := hdec m (Nat.lt_succ_self m)
    have h3 := hnn m (by omega)
    linarith

private lemma sum_decay_right (g : ℕ → ℝ) (N : ℕ)
    (hnn : ∀ j ≤ N, 0 ≤ g j) (hdec : ∀ j < N, g (j + 1) ≤ (1 / 100 : ℝ) * g j) :
    ∑ j ∈ Finset.Ico 1 (N + 1), g j ≤ (1 / 50 : ℝ) * g 0 := by
  induction N generalizing g with
  | zero => simp; linarith [hnn 0 le_rfl]
  | succ N ih =>
    have hsplit : Finset.Ico 1 (N + 2) = insert 1 (Finset.Ico 2 (N + 2)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hshift : ∑ j ∈ Finset.Ico 2 (N + 2), g j = ∑ j ∈ Finset.Ico 1 (N + 1), g (j + 1) := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
      · intro b hb; rw [Finset.mem_Ico] at hb; exact ⟨b + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_Ico] at hj; congr 1; omega
    rw [hshift]
    have h1 := ih (fun j => g (j + 1)) (fun j hj => hnn (j + 1) (by omega))
      (fun j hj => hdec (j + 1) (by omega))
    have h2 := hdec 0 (by omega)
    have h3 := hnn 1 (by omega)
    linarith

private lemma Q_poly_bracket_signs {k m : ℕ} (hk : 3 ≤ k) (hmk : m < k) :
    0 < (-1 : ℝ) ^ m * Q_poly k ((4 / 5 : ℝ) * r_ratio k m) ∧
    0 < (-1 : ℝ) ^ (m + 1) * Q_poly k ((5 / 4 : ℝ) * r_ratio k m) := by
  have hrm_pos : 0 < r_ratio k m := r_ratio_pos hk hmk
  have hT_split : ∀ (u : ℝ), 0 < u → (4 / 5 : ℝ) * r_ratio k m ≤ u → u ≤ (5 / 4 : ℝ) * r_ratio k m →
      let T := fun j => e_coeff k j * u ^ j
      (∑ j ∈ Finset.range m, T j ≤ (1 / 50 : ℝ) * T m) ∧
      (∑ j ∈ Finset.Ico (m + 2) (k + 1), T j ≤ (1 / 50 : ℝ) * T (m + 1)) := by
    intro u hu hu_lo hu_hi T
    have hT_nn : ∀ j ≤ k, 0 ≤ T j := fun j hj => mul_nonneg (le_of_lt (e_coeff_pos hk hj)) (pow_nonneg (le_of_lt hu) j)
    have hT_step : ∀ j < k, T j = (r_ratio k j / u) * T (j + 1) := by
      intro j hj
      simp only [T, r_ratio, pow_succ]
      have he : e_coeff k (j + 1) ≠ 0 := ne_of_gt (e_coeff_pos hk (by omega))
      field_simp [he, ne_of_gt hu]
    constructor
    · apply sum_decay_left T m (fun j hj => hT_nn j (by omega))
      intro j hj
      rw [hT_step j (by omega)]
      have hrm1 : 200 * r_ratio k j ≤ r_ratio k m := by
        have h1 := r_ratio_gap hk (show j + 1 < k by omega)
        have h2 := r_ratio_mono hk (show j + 1 ≤ m by omega) hmk
        linarith
      have hfrac : r_ratio k j / u ≤ 1 / 100 := by
        rw [div_le_iff₀ hu]; linarith
      exact mul_le_mul_of_nonneg_right hfrac (hT_nn (j + 1) (by omega))
    · have hshift : ∑ j ∈ Finset.Ico (m + 2) (k + 1), T j =
          ∑ j ∈ Finset.Ico 1 (k - m), T (m + 1 + j) := by
        refine Finset.sum_bij (fun j _ => j - (m + 1)) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
        · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
        · intro b hb; rw [Finset.mem_Ico] at hb; exact ⟨m + 1 + b, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro j hj; rw [Finset.mem_Ico] at hj; congr 1; omega
      rw [hshift]
      have hkm : k - m = (k - m - 1) + 1 := by omega
      rw [hkm]
      apply sum_decay_right (fun j => T (m + 1 + j)) (k - m - 1)
      · intro j hj; exact hT_nn (m + 1 + j) (by omega)
      · intro j hj
        have hidx : m + 1 + j < k := by omega
        have h1 := hT_step (m + 1 + j) hidx
        have hrm2 : 200 * r_ratio k m ≤ r_ratio k (m + 1 + j) := by
          have ha := r_ratio_gap hk (show m + 1 < k by omega)
          have hb := r_ratio_mono hk (show m + 1 ≤ m + 1 + j by omega) hidx
          linarith
        have hrr_pos : 0 < r_ratio k (m + 1 + j) := r_ratio_pos hk hidx
        have hfrac : u / r_ratio k (m + 1 + j) ≤ 1 / 100 := by
          rw [div_le_iff₀ hrr_pos]; linarith
        have hrew : T (m + 1 + (j + 1)) = (u / r_ratio k (m + 1 + j)) * T (m + 1 + j) := by
          rw [show m + 1 + (j + 1) = (m + 1 + j) + 1 by omega]
          rw [h1]; field_simp [ne_of_gt hu, ne_of_gt hrr_pos]
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hfrac (hT_nn (m + 1 + j) (by omega))
  have hQ_decomp : ∀ (u : ℝ),
      Q_poly k u =
        (∑ j ∈ Finset.range m, e_coeff k j * (-u) ^ j) +
        e_coeff k m * (-u) ^ m + e_coeff k (m + 1) * (-u) ^ (m + 1) +
        (∑ j ∈ Finset.Ico (m + 2) (k + 1), e_coeff k j * (-u) ^ j) := by
    intro u
    unfold Q_poly
    have hs1 : Finset.range (k + 1) = Finset.range (m + 2) ∪ Finset.Ico (m + 2) (k + 1) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd1 : Disjoint (Finset.range (m + 2)) (Finset.Ico (m + 2) (k + 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    rw [hs1, Finset.sum_union hd1, Finset.sum_range_succ, Finset.sum_range_succ]
  have habs_sum : ∀ (S : Finset ℕ) (u : ℝ), 0 ≤ u →
      |∑ j ∈ S, e_coeff k j * (-u) ^ j| ≤ ∑ j ∈ S, |e_coeff k j| * u ^ j := by
    intro S u hu
    calc |∑ j ∈ S, e_coeff k j * (-u) ^ j|
        ≤ ∑ j ∈ S, |e_coeff k j * (-u) ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ S, |e_coeff k j| * u ^ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hu]
  constructor
  · let u : ℝ := (4 / 5 : ℝ) * r_ratio k m
    have hu : 0 < u := by positivity
    have hsp := hT_split u hu le_rfl (by dsimp only [u]; linarith)
    have hTm_pos : 0 < e_coeff k m * u ^ m := mul_pos (e_coeff_pos hk (by omega)) (pow_pos hu m)
    have hTm1 : e_coeff k (m + 1) * u ^ (m + 1) = (4 / 5 : ℝ) * (e_coeff k m * u ^ m) := by
      simp only [u, r_ratio, pow_succ]
      have he : e_coeff k (m + 1) ≠ 0 := ne_of_gt (e_coeff_pos hk (by omega))
      field_simp [he]
    have hL : |∑ j ∈ Finset.range m, e_coeff k j * (-u) ^ j| ≤ (1 / 50 : ℝ) * (e_coeff k m * u ^ m) := by
      refine le_trans (habs_sum _ u (le_of_lt hu)) ?_
      have heq : ∑ j ∈ Finset.range m, |e_coeff k j| * u ^ j = ∑ j ∈ Finset.range m, e_coeff k j * u ^ j :=
        Finset.sum_congr rfl fun j hj => by rw [abs_of_pos (e_coeff_pos hk (by simp at hj; omega))]
      rw [heq]; exact hsp.1
    have hR : |∑ j ∈ Finset.Ico (m + 2) (k + 1), e_coeff k j * (-u) ^ j| ≤ (1 / 50 : ℝ) * (e_coeff k (m + 1) * u ^ (m + 1)) := by
      refine le_trans (habs_sum _ u (le_of_lt hu)) ?_
      have heq : ∑ j ∈ Finset.Ico (m + 2) (k + 1), |e_coeff k j| * u ^ j =
          ∑ j ∈ Finset.Ico (m + 2) (k + 1), e_coeff k j * u ^ j :=
        Finset.sum_congr rfl fun j hj => by rw [abs_of_pos (e_coeff_pos hk (by simp at hj; omega))]
      rw [heq]; exact hsp.2
    rw [hQ_decomp u]
    have hpow_m : (-1 : ℝ) ^ m * (-u) ^ m = u ^ m := by
      rw [← mul_pow]; simp
    have hpow_m1 : (-1 : ℝ) ^ m * (-u) ^ (m + 1) = -(u ^ (m + 1)) := by
      rw [pow_succ, ← mul_assoc, hpow_m]; ring
    have hsign_abs : ∀ x : ℝ, -|x| ≤ (-1 : ℝ) ^ m * x := fun x => by
      rcases neg_one_pow_eq_or ℝ m with h | h <;> rw [h]
      · linarith [neg_abs_le x]
      · linarith [le_abs_self x]
    have hcalc : (-1 : ℝ) ^ m * ((∑ j ∈ Finset.range m, e_coeff k j * (-u) ^ j) +
        e_coeff k m * (-u) ^ m + e_coeff k (m + 1) * (-u) ^ (m + 1) +
        (∑ j ∈ Finset.Ico (m + 2) (k + 1), e_coeff k j * (-u) ^ j)) =
        e_coeff k m * ((-1 : ℝ) ^ m * (-u) ^ m) + e_coeff k (m + 1) * ((-1 : ℝ) ^ m * (-u) ^ (m + 1)) +
        (-1 : ℝ) ^ m * (∑ j ∈ Finset.range m, e_coeff k j * (-u) ^ j) +
        (-1 : ℝ) ^ m * (∑ j ∈ Finset.Ico (m + 2) (k + 1), e_coeff k j * (-u) ^ j) := by ring
    rw [hcalc, hpow_m, hpow_m1]
    have hs1 := hsign_abs (∑ j ∈ Finset.range m, e_coeff k j * (-u) ^ j)
    have hs2 := hsign_abs (∑ j ∈ Finset.Ico (m + 2) (k + 1), e_coeff k j * (-u) ^ j)
    linarith
  · let u : ℝ := (5 / 4 : ℝ) * r_ratio k m
    have hu : 0 < u := by positivity
    have hsp := hT_split u hu (by dsimp only [u]; linarith) le_rfl
    have hTm_pos : 0 < e_coeff k m * u ^ m := mul_pos (e_coeff_pos hk (by omega)) (pow_pos hu m)
    have hTm1 : e_coeff k (m + 1) * u ^ (m + 1) = (5 / 4 : ℝ) * (e_coeff k m * u ^ m) := by
      simp only [u, r_ratio, pow_succ]
      have he : e_coeff k (m + 1) ≠ 0 := ne_of_gt (e_coeff_pos hk (by omega))
      field_simp [he]
    have hL : |∑ j ∈ Finset.range m, e_coeff k j * (-u) ^ j| ≤ (1 / 50 : ℝ) * (e_coeff k m * u ^ m) := by
      refine le_trans (habs_sum _ u (le_of_lt hu)) ?_
      have heq : ∑ j ∈ Finset.range m, |e_coeff k j| * u ^ j = ∑ j ∈ Finset.range m, e_coeff k j * u ^ j :=
        Finset.sum_congr rfl fun j hj => by rw [abs_of_pos (e_coeff_pos hk (by simp at hj; omega))]
      rw [heq]; exact hsp.1
    have hR : |∑ j ∈ Finset.Ico (m + 2) (k + 1), e_coeff k j * (-u) ^ j| ≤ (1 / 50 : ℝ) * (e_coeff k (m + 1) * u ^ (m + 1)) := by
      refine le_trans (habs_sum _ u (le_of_lt hu)) ?_
      have heq : ∑ j ∈ Finset.Ico (m + 2) (k + 1), |e_coeff k j| * u ^ j =
          ∑ j ∈ Finset.Ico (m + 2) (k + 1), e_coeff k j * u ^ j :=
        Finset.sum_congr rfl fun j hj => by rw [abs_of_pos (e_coeff_pos hk (by simp at hj; omega))]
      rw [heq]; exact hsp.2
    rw [hQ_decomp u]
    have hpow_m1 : (-1 : ℝ) ^ (m + 1) * (-u) ^ (m + 1) = u ^ (m + 1) := by
      rw [← mul_pow]; simp
    have hpow_m : (-1 : ℝ) ^ (m + 1) * (-u) ^ m = -(u ^ m) := by
      rw [pow_succ', mul_assoc, ← mul_pow]; simp
    have hsign_abs : ∀ x : ℝ, -|x| ≤ (-1 : ℝ) ^ (m + 1) * x := fun x => by
      rcases neg_one_pow_eq_or ℝ (m + 1) with h | h <;> rw [h]
      · linarith [neg_abs_le x]
      · linarith [le_abs_self x]
    have hcalc : (-1 : ℝ) ^ (m + 1) * ((∑ j ∈ Finset.range m, e_coeff k j * (-u) ^ j) +
        e_coeff k m * (-u) ^ m + e_coeff k (m + 1) * (-u) ^ (m + 1) +
        (∑ j ∈ Finset.Ico (m + 2) (k + 1), e_coeff k j * (-u) ^ j)) =
        e_coeff k m * ((-1 : ℝ) ^ (m + 1) * (-u) ^ m) + e_coeff k (m + 1) * ((-1 : ℝ) ^ (m + 1) * (-u) ^ (m + 1)) +
        (-1 : ℝ) ^ (m + 1) * (∑ j ∈ Finset.range m, e_coeff k j * (-u) ^ j) +
        (-1 : ℝ) ^ (m + 1) * (∑ j ∈ Finset.Ico (m + 2) (k + 1), e_coeff k j * (-u) ^ j) := by ring
    rw [hcalc, hpow_m, hpow_m1]
    have hs1 := hsign_abs (∑ j ∈ Finset.range m, e_coeff k j * (-u) ^ j)
    have hs2 := hsign_abs (∑ j ∈ Finset.Ico (m + 2) (k + 1), e_coeff k j * (-u) ^ j)
    linarith

private lemma exists_E_poly_roots {k : ℕ} (hk : 3 ≤ k) :
    ∃ ω : Fin k → ℝ,
      (∀ j : Fin k, 100 ≤ ω j) ∧
      (∀ (j : ℕ) (hj : j + 1 < k), 10 * ω ⟨j, by omega⟩ ≤ ω ⟨j + 1, hj⟩) ∧
      (∀ z : ℂ, E_poly k z = ∏ j : Fin k, (z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ))) ∧
      (∀ r : ℝ, E_abs k r = ∏ j : Fin k, (r ^ 2 + ω j ^ 2)) ∧
      (∀ z : ℂ, z.re < 0 →
        E_poly k z ≠ 0 ∧
        P_poly k z / E_poly k z =
          1 + (1 / (2 * (k : ℂ))) *
            ∑ j : Fin k, (1 / (z + Complex.I * (ω j : ℂ)) + 1 / (z - Complex.I * (ω j : ℂ)))) := by
  have hQ_cont : Continuous (Q_poly k) := by
    unfold Q_poly
    apply continuous_finset_sum
    intro j _; fun_prop
  have hex_rho : ∀ m : Fin k, ∃ ρ : ℝ,
      (4 / 5 : ℝ) * r_ratio k m.val ≤ ρ ∧ ρ ≤ (5 / 4 : ℝ) * r_ratio k m.val ∧ Q_poly k ρ = 0 := by
    intro m
    let a := (4 / 5 : ℝ) * r_ratio k m.val
    let b := (5 / 4 : ℝ) * r_ratio k m.val
    have hab : a ≤ b := by have := r_ratio_pos hk m.isLt; simp only [a, b]; linarith
    have hs := Q_poly_bracket_signs hk m.isLt
    let g : ℝ → ℝ := fun u => (-1 : ℝ) ^ m.val * Q_poly k u
    have hg_cont : ContinuousOn g (Set.Icc a b) :=
      (continuous_const.mul hQ_cont).continuousOn
    have hga : 0 < g a := hs.1
    have hgb : g b < 0 := by
      have h2 := hs.2
      rw [pow_succ] at h2
      dsimp only [g]; linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g b) (g a) := ⟨le_of_lt hgb, le_of_lt hga⟩
    rcases intermediate_value_Icc' hab hg_cont h0_mem with ⟨ρ, hρab, hρ0⟩
    refine ⟨ρ, hρab.1, hρab.2, ?_⟩
    have hne : (-1 : ℝ) ^ m.val ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp hρ0).resolve_left hne
  choose ρ hρ_lo hρ_hi hρ_zero using hex_rho
  let ω : Fin k → ℝ := fun j => Real.sqrt (ρ j)
  have hρ_pos : ∀ j : Fin k, 0 < ρ j := fun j => by
    have := r_ratio_pos hk j.isLt; linarith [hρ_lo j]
  have hω_sq : ∀ j : Fin k, ω j ^ 2 = ρ j := fun j => Real.sq_sqrt (le_of_lt (hρ_pos j))
  have hω_nn : ∀ j : Fin k, 0 ≤ ω j := fun j => Real.sqrt_nonneg _
  have hω_ge100 : ∀ j : Fin k, 100 ≤ ω j := by
    intro j
    have h1 : (10000 : ℝ) ≤ ρ j := by
      have h0 := r_ratio_zero_ge hk
      have hm := r_ratio_mono hk (Nat.zero_le j.val) j.isLt
      linarith [hρ_lo j]
    have hsq : (100 : ℝ) ^ 2 ≤ ω j ^ 2 := by rw [hω_sq j]; linarith
    nlinarith [hω_nn j]
  have hω_gap : ∀ (j : ℕ) (hj : j + 1 < k), 10 * ω ⟨j, by omega⟩ ≤ ω ⟨j + 1, hj⟩ := by
    intro j hj
    have hgap := r_ratio_gap hk hj
    have hsq : (10 * ω ⟨j, by omega⟩) ^ 2 ≤ ω ⟨j + 1, hj⟩ ^ 2 := by
      rw [mul_pow, hω_sq, hω_sq]
      have h1 := hρ_hi ⟨j, by omega⟩
      have h2 := hρ_lo ⟨j + 1, hj⟩
      have hp := r_ratio_pos hk (show j < k by omega)
      linarith
    nlinarith [hω_nn ⟨j, by omega⟩, hω_nn ⟨j + 1, hj⟩]
  have hω_strict : StrictMono ω := by
    intro a b hab
    have hstep : ∀ d : ℕ, ∀ i : ℕ, (hi : i + d < k) → i < i + d → ω ⟨i, by omega⟩ < ω ⟨i + d, hi⟩ := by
      intro d
      induction d with
      | zero => intro i _ h; omega
      | succ d ih =>
        intro i hi _
        have h1 := hω_gap (i + d) (by omega)
        have hpos : 0 < ω ⟨i + d, by omega⟩ := by linarith [hω_ge100 ⟨i + d, by omega⟩]
        by_cases hd : d = 0
        · subst hd; simp only [add_zero] at h1 hpos ⊢; linarith
        · have h2 := ih i (by omega) (by omega)
          have : (⟨i + (d + 1), hi⟩ : Fin k) = ⟨i + d + 1, by omega⟩ := (by apply Fin.ext; dsimp only; omega)
          rw [this]; linarith
    have hb_eq : b = ⟨a.val + (b.val - a.val), by omega⟩ := (by apply Fin.ext; dsimp only; omega)
    rw [hb_eq]
    exact hstep (b.val - a.val) a.val (by omega) (by omega)
  -- Factor Q_P = F_P in Polynomial ℂ using degree + k distinct roots:
  let Q_P : Polynomial ℂ :=
    ∑ j ∈ Finset.range (k + 1), Polynomial.C (e_coeff k j : ℂ) * Polynomial.X ^ j
  let F_P : Polynomial ℂ :=
    ∏ j : Fin k, (Polynomial.X + Polynomial.C ((ω j ^ 2 : ℝ) : ℂ))
  have hQ_P_eval : ∀ u : ℂ, Q_P.eval u = ∑ j ∈ Finset.range (k + 1), (e_coeff k j : ℂ) * u ^ j := by
    intro u; simp [Q_P, Polynomial.eval_finset_sum]
  have hQ_P_coeff_top : Q_P.coeff k = 1 := by
    simp only [Q_P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp [e_coeff_top hk]
    · intro j hj hjk; simp [Ne.symm hjk]
    · intro hk'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk'
  have hQ_P_deg_le : Q_P.natDegree ≤ k := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j hj => ?_)
    rw [Finset.mem_range] at hj
    dsimp only [Function.comp_apply]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_X_pow_le j) (by omega))
  have hF_P_monic : F_P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_add_C _
  have hF_P_deg : F_P.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hQF_eq : Q_P = F_P := by
    by_contra hne
    set D := Q_P - F_P
    have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
    have hD_deg : D.natDegree < k := by
      have hD_le : D.natDegree ≤ k := le_trans (Polynomial.natDegree_sub_le _ _) (max_le hQ_P_deg_le (le_of_eq hF_P_deg))
      have hDk : D.coeff k = 0 := by
        rw [Polynomial.coeff_sub, hQ_P_coeff_top, ← hF_P_deg, hF_P_monic.coeff_natDegree, sub_self]
      rcases lt_or_eq_of_le hD_le with hlt | heq
      · exact hlt
      · exfalso; exact Polynomial.leadingCoeff_ne_zero.mpr hD_ne (by rw [Polynomial.leadingCoeff, heq, hDk])
    let r_fn : Fin k → ℂ := fun j => -((ω j ^ 2 : ℝ) : ℂ)
    have hr_inj : Function.Injective r_fn := by
      intro a b hab
      have hre : -(ω a ^ 2) = -(ω b ^ 2) := by
        have := congr_arg Complex.re hab
        simp only [r_fn, Complex.neg_re, Complex.ofReal_re] at this; exact this
      have hsq : ω a ^ 2 = ω b ^ 2 := by linarith
      have heq : ω a = ω b := by nlinarith [hω_nn a, hω_nn b]
      exact hω_strict.injective heq
    have hsub : (Finset.univ.image r_fn).val ⊆ D.roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      rcases hx with ⟨j, _, rfl⟩
      rw [Polynomial.mem_roots hD_ne, Polynomial.IsRoot, Polynomial.eval_sub, hQ_P_eval]
      have hF0 : F_P.eval (r_fn j) = 0 := by
        simp only [F_P, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [r_fn])
      have hQ0 : ∑ i ∈ Finset.range (k + 1), (e_coeff k i : ℂ) * (r_fn j) ^ i = 0 := by
        have hcast : ∑ i ∈ Finset.range (k + 1), (e_coeff k i : ℂ) * (r_fn j) ^ i =
            ((Q_poly k (ρ j) : ℝ) : ℂ) := by
          simp only [Q_poly, r_fn, hω_sq j]
          push_cast; rfl
        rw [hcast, hρ_zero j]; simp
      rw [hQ0, hF0, sub_self]
    have hnodup : (Finset.univ.image r_fn).val.Nodup := (Finset.univ.image r_fn).nodup
    have hcard_le : k ≤ D.roots.card := by
      have h1 : (Finset.univ.image r_fn).card = k := by
        rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin]
      rw [← h1]
      exact Multiset.card_le_card ((Multiset.le_iff_subset hnodup).mpr hsub)
    have hroots_le : D.roots.card ≤ D.natDegree := Polynomial.card_roots' D
    omega
  -- Substitute X^2 into Q_P = F_P to get E_P = ∏ (X^2 + ω_j^2):
  let E_P : Polynomial ℂ :=
    ∑ j ∈ Finset.range (k + 1), Polynomial.C (e_coeff k j : ℂ) * Polynomial.X ^ (2 * j)
  let G_P : Polynomial ℂ :=
    ∏ j : Fin k, (Polynomial.X ^ 2 + Polynomial.C ((ω j ^ 2 : ℝ) : ℂ))
  have hE_eq_comp : E_P = Q_P.comp (Polynomial.X ^ 2) := by
    have hsum_comp : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℂ) (q : Polynomial ℂ),
        (∑ j ∈ s, f j).comp q = ∑ j ∈ s, (f j).comp q := by
      intro s f q
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp [Finset.sum_cons, Polynomial.add_comp, ih]
    simp only [E_P, Q_P, hsum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm 2]
  have hG_eq_comp : G_P = F_P.comp (Polynomial.X ^ 2) := by
    simp only [G_P, F_P, Polynomial.prod_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
  have hEG_P : E_P = G_P := by rw [hE_eq_comp, hG_eq_comp, hQF_eq]
  have hE_fac : ∀ z : ℂ, E_poly k z = ∏ j : Fin k, (z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ)) := by
    intro z
    have := congr_arg (fun p => p.eval z) hEG_P
    simpa [E_P, G_P, E_poly, Polynomial.eval_finset_sum, Polynomial.eval_prod] using this
  have hE_abs_fac : ∀ r : ℝ, E_abs k r = ∏ j : Fin k, (r ^ 2 + ω j ^ 2) := by
    intro r
    have h := congr_arg Complex.re (hE_fac (r : ℂ))
    have hL : (E_poly k (r : ℂ)).re = E_abs k r := by
      simp only [E_poly, E_abs]
      have : (∑ j ∈ Finset.range (k + 1), (e_coeff k j : ℂ) * (r : ℂ) ^ (2 * j)) =
          ((∑ j ∈ Finset.range (k + 1), e_coeff k j * r ^ (2 * j) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hR : (∏ j : Fin k, ((r : ℂ) ^ 2 + ((ω j ^ 2 : ℝ) : ℂ))).re = ∏ j : Fin k, (r ^ 2 + ω j ^ 2) := by
      have : (∏ j : Fin k, ((r : ℂ) ^ 2 + ((ω j ^ 2 : ℝ) : ℂ))) =
          ((∏ j : Fin k, (r ^ 2 + ω j ^ 2) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    linarith
  refine ⟨ω, hω_ge100, hω_gap, hE_fac, hE_abs_fac, ?_⟩
  intro z hz_re
  have hfac_ne : ∀ j : Fin k, z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ) ≠ 0 := by
    intro j
    have hfac : z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ) =
        (z + Complex.I * (ω j : ℂ)) * (z - Complex.I * (ω j : ℂ)) := by
      ring_nf; simp [Complex.I_sq]
    rw [hfac]
    have h1 : z + Complex.I * (ω j : ℂ) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have h2 : z - Complex.I * (ω j : ℂ) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    exact mul_ne_zero h1 h2
  have hE_ne : E_poly k z ≠ 0 := by
    rw [hE_fac z]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hfac_ne j
  refine ⟨hE_ne, ?_⟩
  -- Differentiate E_P = G_P and evaluate at z:
  have hderiv := congr_arg (fun p => p.derivative.eval z) hEG_P
  have hL_deriv : E_P.derivative.eval z = (2 * (k : ℂ)) * O_poly k z := by
    simp only [E_P, Polynomial.derivative_sum, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow, Polynomial.eval_finset_sum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_range_succ']
    simp only [mul_zero, Nat.cast_zero, zero_mul, add_zero, O_poly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hsub : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [hsub, o_coeff_eq hk hj]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hk0]
  have hR_deriv : G_P.derivative.eval z =
      ∑ j : Fin k, (2 * z) * ∏ l ∈ Finset.univ.erase j, (z ^ 2 + ((ω l ^ 2 : ℝ) : ℂ)) := by
    simp only [G_P, Polynomial.derivative_prod_finset, Polynomial.eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_prod]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    simp only [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_natCast, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_zero, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [hL_deriv, hR_deriv] at hderiv
  have hO_div : O_poly k z / E_poly k z =
      (1 / (2 * (k : ℂ))) * ∑ j : Fin k, (2 * z) / (z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ)) := by
    have hk0 : (2 * (k : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [div_eq_iff hE_ne]
    calc O_poly k z
        = (1 / (2 * (k : ℂ))) * ((2 * (k : ℂ)) * O_poly k z) := by rw [one_div, inv_mul_cancel_left₀ hk0]
      _ = (1 / (2 * (k : ℂ))) * ∑ j : Fin k,
            (2 * z) * ∏ l ∈ Finset.univ.erase j, (z ^ 2 + ((ω l ^ 2 : ℝ) : ℂ)) := by rw [hderiv]
      _ = (1 / (2 * (k : ℂ))) * (∑ j : Fin k, (2 * z) / (z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ))) * E_poly k z := by
          rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hE_fac z, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← mul_assoc, div_mul_cancel₀ _ (hfac_ne j)]
  have hpf : ∀ j : Fin k, (2 * z) / (z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ)) =
      1 / (z + Complex.I * (ω j : ℂ)) + 1 / (z - Complex.I * (ω j : ℂ)) := by
    intro j
    have h1 : z + Complex.I * (ω j : ℂ) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have h2 : z - Complex.I * (ω j : ℂ) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have hfac : z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ) =
        (z + Complex.I * (ω j : ℂ)) * (z - Complex.I * (ω j : ℂ)) := by
      ring_nf; simp [Complex.I_sq]
    rw [hfac]; field_simp [h1, h2]; ring
  simp_rw [← hpf]
  unfold P_poly
  rw [add_div, div_self hE_ne, hO_div]

private lemma P_poly_halfplane_bound {k : ℕ} (hk : 3 ≤ k)
    {z : ℂ} (hz : z.re ≤ -(1 / ((k : ℝ) + 1))) :
    E_poly k z ≠ 0 ∧
    (1 / 4 : ℝ) ≤ (P_poly k z / E_poly k z).re ∧
    P_poly k z ≠ 0 ∧
    (1 / 4 : ℝ) * ‖E_poly k z‖ ≤ ‖P_poly k z‖ := by
  rcases exists_E_poly_roots hk with ⟨ω, hω100, hωgap, hE_fac, _, hpf⟩
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hz_neg : z.re < 0 := by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  rcases hpf z hz_neg with ⟨hE_ne, hratio⟩
  set a : ℝ := -z.re
  have ha_ge : 1 / ((k : ℝ) + 1) ≤ a := by simp only [a]; linarith
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
  set y : ℝ := z.im
  set u : ℝ := |y|
  have hu_nn : 0 ≤ u := abs_nonneg y
  -- Compute real part of each partial fraction term:
  have hre_pair : ∀ j : Fin k,
      (1 / (z + Complex.I * (ω j : ℂ)) + 1 / (z - Complex.I * (ω j : ℂ))).re =
        -(a / (a ^ 2 + (u + ω j) ^ 2) + a / (a ^ 2 + (u - ω j) ^ 2)) := by
    intro j
    have hre1 : (1 / (z + Complex.I * (ω j : ℂ))).re = -a / (a ^ 2 + (y + ω j) ^ 2) := by
      rw [one_div, Complex.inv_re]
      have hre : (z + Complex.I * (ω j : ℂ)).re = -a := by simp [a]
      have him : (z + Complex.I * (ω j : ℂ)).im = y + ω j := by simp [y]
      rw [Complex.normSq_apply, hre, him]; ring
    have hre2 : (1 / (z - Complex.I * (ω j : ℂ))).re = -a / (a ^ 2 + (y - ω j) ^ 2) := by
      rw [one_div, Complex.inv_re]
      have hre : (z - Complex.I * (ω j : ℂ)).re = -a := by simp [a]
      have him : (z - Complex.I * (ω j : ℂ)).im = y - ω j := by simp [y]
      rw [Complex.normSq_apply, hre, him]; ring
    rw [Complex.add_re, hre1, hre2]
    rcases le_or_gt 0 y with hy | hy
    · have hu_eq : u = y := abs_of_nonneg hy
      rw [hu_eq]; ring
    · have hu_eq : u = -y := abs_of_neg hy
      rw [hu_eq]
      have h1 : (y + ω j) ^ 2 = (-y - ω j) ^ 2 := by ring
      have h2 : (y - ω j) ^ 2 = (-y + ω j) ^ 2 := by ring
      rw [h1, h2]; ring
  -- Near set has cardinality ≤ 1 because ω_{j+1} ≥ 10 ω_j:
  let near : Finset (Fin k) := Finset.univ.filter (fun j => ω j / 2 ≤ u ∧ u ≤ 2 * ω j)
  have hω_le_pow : ∀ a b : Fin k, a < b → 10 * ω a ≤ ω b := by
    intro a b hab
    have hstep : ∀ d : ℕ, ∀ i : ℕ, (hi : i + d < k) → 1 ≤ d → 10 * ω ⟨i, by omega⟩ ≤ ω ⟨i + d, hi⟩ := by
      intro d
      induction d with
      | zero => intro _ _ h; omega
      | succ d ih =>
        intro i hi _
        have h1 := hωgap (i + d) (by omega)
        have h2 : (⟨i + (d + 1), hi⟩ : Fin k) = ⟨i + d + 1, by omega⟩ := (by apply Fin.ext; dsimp only; omega)
        rw [h2]
        by_cases hd : d = 0
        · subst hd; exact h1
        · have h3 := ih i (by omega) (by omega)
          have hpos : 0 ≤ ω ⟨i, by omega⟩ := by linarith [hω100 ⟨i, by omega⟩]
          linarith
    have hb_eq : b = ⟨a.val + (b.val - a.val), by omega⟩ := (by apply Fin.ext; dsimp only; omega)
    rw [hb_eq]
    exact hstep (b.val - a.val) a.val (by omega) (by omega)
  have hnear_card : near.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [near, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hω_le_pow i j hlt
      have := hω100 i
      linarith
    · have := hω_le_pow j i hgt
      have := hω100 j
      linarith
  have hsum_plus : ∑ j : Fin k, a / (a ^ 2 + (u + ω j) ^ 2) ≤ (k : ℝ) * (1 / 200) := by
    calc ∑ j : Fin k, a / (a ^ 2 + (u + ω j) ^ 2)
        ≤ ∑ _j : Fin k, (1 / 200 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hω : (100 : ℝ) ≤ ω j := hω100 j
          have hden : 0 < a ^ 2 + (u + ω j) ^ 2 := by positivity
          rw [div_le_iff₀ hden]
          nlinarith [sq_nonneg (a - (u + ω j))]
      _ = (k : ℝ) * (1 / 200) := by simp
  have hsum_minus : ∑ j : Fin k, a / (a ^ 2 + (u - ω j) ^ 2) ≤ ((k : ℝ) + 1) + (k : ℝ) * (1 / 100) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => ω j / 2 ≤ u ∧ u ≤ 2 * ω j)]
    have h1 : ∑ j ∈ near, a / (a ^ 2 + (u - ω j) ^ 2) ≤ (k : ℝ) + 1 := by
      calc ∑ j ∈ near, a / (a ^ 2 + (u - ω j) ^ 2)
          ≤ ∑ _j ∈ near, ((k : ℝ) + 1) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hden : 0 < a ^ 2 + (u - ω j) ^ 2 := by positivity
            rw [div_le_iff₀ hden]
            have h1 : 1 ≤ a * ((k : ℝ) + 1) := by
              have := (div_le_iff₀ (show (0 : ℝ) < (k : ℝ) + 1 by positivity)).mp ha_ge
              linarith
            nlinarith [sq_nonneg (u - ω j)]
        _ = (near.card : ℝ) * ((k : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * ((k : ℝ) + 1) := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hnear_card) (by positivity)
        _ = (k : ℝ) + 1 := one_mul _
    have h2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ (ω j / 2 ≤ u ∧ u ≤ 2 * ω j)),
        a / (a ^ 2 + (u - ω j) ^ 2) ≤ (k : ℝ) * (1 / 100) := by
      calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j => ¬ (ω j / 2 ≤ u ∧ u ≤ 2 * ω j)), (1 / 100 : ℝ) := by
            refine Finset.sum_le_sum fun j hj => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hj
            have hω : (100 : ℝ) ≤ ω j := hω100 j
            have hden : 0 < a ^ 2 + (u - ω j) ^ 2 := by positivity
            rw [div_le_iff₀ hden]
            rcases hj with hlt | hgt
            · nlinarith [sq_nonneg (a - (ω j - u))]
            · nlinarith [sq_nonneg (a - (u - ω j))]
        _ ≤ ∑ _j : Fin k, (1 / 100 : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by norm_num
        _ = (k : ℝ) * (1 / 100) := by simp
    linarith
  have hre_ge : (1 / 4 : ℝ) ≤ (P_poly k z / E_poly k z).re := by
    rw [hratio, Complex.add_re, Complex.one_re]
    have hmul_re : ((1 / (2 * (k : ℂ))) *
        ∑ j : Fin k, (1 / (z + Complex.I * (ω j : ℂ)) + 1 / (z - Complex.I * (ω j : ℂ)))).re =
        (1 / (2 * (k : ℝ))) *
          (∑ j : Fin k, (1 / (z + Complex.I * (ω j : ℂ)) + 1 / (z - Complex.I * (ω j : ℂ))).re) := by
      have hreal : (1 / (2 * (k : ℂ))) = ((1 / (2 * (k : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
      rw [hreal, Complex.re_ofReal_mul, Complex.re_sum]
    rw [hmul_re]
    simp_rw [hre_pair]
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]
    have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have htot : (∑ j : Fin k, a / (a ^ 2 + (u + ω j) ^ 2)) +
        (∑ j : Fin k, a / (a ^ 2 + (u - ω j) ^ 2)) ≤ (k : ℝ) + 1 + (k : ℝ) * (3 / 200) := by
      linarith
    have hdiv : (1 / (2 * (k : ℝ))) *
        ((∑ j : Fin k, a / (a ^ 2 + (u + ω j) ^ 2)) + (∑ j : Fin k, a / (a ^ 2 + (u - ω j) ^ 2))) ≤
        3 / 4 := by
      rw [one_div, inv_mul_le_iff₀ hk_pos]
      linarith
    linarith
  have hnorm_ratio : (1 / 4 : ℝ) ≤ ‖P_poly k z / E_poly k z‖ :=
    le_trans hre_ge (Complex.re_le_norm _)
  have hnorm_P : (1 / 4 : ℝ) * ‖E_poly k z‖ ≤ ‖P_poly k z‖ := by
    rw [norm_div] at hnorm_ratio
    exact (le_div_iff₀ (norm_pos_iff.mpr hE_ne)).mp hnorm_ratio
  have hP_ne : P_poly k z ≠ 0 := by
    intro hP0; rw [hP0, norm_zero] at hnorm_P
    linarith [norm_pos_iff.mpr hE_ne]
  exact ⟨hE_ne, hre_ge, hP_ne, hnorm_P⟩

private lemma E_abs_le_mul_E_poly {k : ℕ} (hk : 3 ≤ k) {S : ℝ} (hS : 1 ≤ S)
    {z : ℂ} (hz_re : z.re = -(1 / ((k : ℝ) + 1))) (hz_norm : ‖z‖ ≤ 2 * S) :
    E_abs k ‖z‖ ≤ (4 : ℝ) ^ k * (6 * ((k : ℝ) + 1) * S) * ‖E_poly k z‖ := by
  rcases exists_E_poly_roots hk with ⟨ω, hω100, hωgap, hE_fac, hE_abs_fac, _⟩
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set b : ℝ := z.re
  set y : ℝ := z.im
  set u : ℝ := |y|
  have hb_eq : b = -(1 / ((k : ℝ) + 1)) := hz_re
  have hb_sq : b ^ 2 ≤ 1 := by
    rw [hb_eq]; rw [neg_sq, one_div, inv_pow]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hz_sq : ‖z‖ ^ 2 = b ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b, y, sq]
  have hy_le : u ≤ 2 * S := le_trans (Complex.abs_im_le_norm z) hz_norm
  let near : Finset (Fin k) := Finset.univ.filter (fun j => ω j / 2 ≤ u ∧ u ≤ 2 * ω j)
  have hω_le_pow : ∀ a b : Fin k, a < b → 10 * ω a ≤ ω b := by
    intro a b hab
    have hstep : ∀ d : ℕ, ∀ i : ℕ, (hi : i + d < k) → 1 ≤ d → 10 * ω ⟨i, by omega⟩ ≤ ω ⟨i + d, hi⟩ := by
      intro d
      induction d with
      | zero => intro _ _ h; omega
      | succ d ih =>
        intro i hi _
        have h1 := hωgap (i + d) (by omega)
        have h2 : (⟨i + (d + 1), hi⟩ : Fin k) = ⟨i + d + 1, by omega⟩ := (by apply Fin.ext; dsimp only; omega)
        rw [h2]
        by_cases hd : d = 0
        · subst hd; exact h1
        · have h3 := ih i (by omega) (by omega)
          have hpos : 0 ≤ ω ⟨i, by omega⟩ := by linarith [hω100 ⟨i, by omega⟩]
          linarith
    have hb_eq' : b = ⟨a.val + (b.val - a.val), by omega⟩ := (by apply Fin.ext; dsimp only; omega)
    rw [hb_eq']
    exact hstep (b.val - a.val) a.val (by omega) (by omega)
  have hnear_card : near.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [near, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hω_le_pow i j hlt; have := hω100 i; linarith
    · have := hω_le_pow j i hgt; have := hω100 j; linarith
  have hre_sq : ∀ j : Fin k, (z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ)).re = b ^ 2 - y ^ 2 + ω j ^ 2 := by
    intro j; simp [sq, b, y]
  have him_sq : ∀ j : Fin k, (z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ)).im = 2 * b * y := by
    intro j; simp [sq, b, y]; ring
  have hfac_out : ∀ j : Fin k, j ∉ near →
      ‖z‖ ^ 2 + ω j ^ 2 ≤ 4 * ‖z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ)‖ := by
    intro j hj
    simp only [near, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hj
    have hω : (100 : ℝ) ≤ ω j := hω100 j
    have hy2 : y ^ 2 = u ^ 2 := (sq_abs y).symm
    have hre_abs : |(z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ)).re| ≤ ‖z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ)‖ :=
      Complex.abs_re_le_norm _
    rw [hre_sq j] at hre_abs
    rw [hz_sq, hy2] at *
    rcases hj with hlt | hgt
    · have hu_nn : 0 ≤ u := abs_nonneg y
      have h1 : (3 / 4 : ℝ) * ω j ^ 2 ≤ b ^ 2 - u ^ 2 + ω j ^ 2 := by nlinarith [sq_nonneg b, hu_nn]
      have h2 : b ^ 2 - u ^ 2 + ω j ^ 2 ≤ |b ^ 2 - u ^ 2 + ω j ^ 2| := le_abs_self _
      nlinarith
    · have h1 : (1 / 2 : ℝ) * u ^ 2 ≤ -(b ^ 2 - u ^ 2 + ω j ^ 2) := by nlinarith
      have h2 : -(b ^ 2 - u ^ 2 + ω j ^ 2) ≤ |b ^ 2 - u ^ 2 + ω j ^ 2| := neg_le_abs _
      nlinarith
  have hfac_in : ∀ j : Fin k, j ∈ near →
      ‖z‖ ^ 2 + ω j ^ 2 ≤ (6 * ((k : ℝ) + 1) * S) * ‖z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ)‖ := by
    intro j hj
    simp only [near, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hω : (100 : ℝ) ≤ ω j := hω100 j
    have hu_ge50 : (50 : ℝ) ≤ u := by linarith
    have hy2 : y ^ 2 = u ^ 2 := (sq_abs y).symm
    have him_abs : |(z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ)).im| ≤ ‖z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ)‖ :=
      Complex.abs_im_le_norm _
    rw [him_sq j] at him_abs
    have h2by : |2 * b * y| = (2 / ((k : ℝ) + 1)) * u := by
      rw [hb_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))]
      simp only [u]; ring
    rw [h2by] at him_abs
    have hnum : ‖z‖ ^ 2 + ω j ^ 2 ≤ 6 * u ^ 2 := by
      rw [hz_sq, hy2]; nlinarith
    have hstep1 : 6 * u ^ 2 ≤ (3 * ((k : ℝ) + 1) * u) * ((2 / ((k : ℝ) + 1)) * u) := by
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have : (3 * ((k : ℝ) + 1) * u) * ((2 / ((k : ℝ) + 1)) * u) = 6 * u ^ 2 := by
        field_simp [hk1]; ring
      linarith
    have hstep2 : 3 * ((k : ℝ) + 1) * u ≤ 6 * ((k : ℝ) + 1) * S := by nlinarith
    have hstep3 : (3 * ((k : ℝ) + 1) * u) * ((2 / ((k : ℝ) + 1)) * u) ≤
        (6 * ((k : ℝ) + 1) * S) * ‖z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ)‖ :=
      mul_le_mul hstep2 him_abs (by positivity) (by positivity)
    linarith
  rw [hE_abs_fac ‖z‖, hE_fac z, norm_prod]
  let C : Fin k → ℝ := fun j => if j ∈ near then 6 * ((k : ℝ) + 1) * S else 4
  have hprod_le : ∏ j : Fin k, (‖z‖ ^ 2 + ω j ^ 2) ≤
      ∏ j : Fin k, (C j * ‖z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ)‖) := by
    refine Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => ?_)
    simp only [C]
    split_ifs with hj
    · exact hfac_in j hj
    · exact hfac_out j hj
  rw [Finset.prod_mul_distrib] at hprod_le
  have hC_prod : ∏ j : Fin k, C j ≤ (4 : ℝ) ^ k * (6 * ((k : ℝ) + 1) * S) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ near)]
    have hf1 : Finset.univ.filter (fun j => j ∈ near) = near := by
      ext j; simp
    rw [hf1]
    have hp1 : ∏ j ∈ near, C j = (6 * ((k : ℝ) + 1) * S) ^ near.card := by
      have : ∏ j ∈ near, C j = ∏ _j ∈ near, (6 * ((k : ℝ) + 1) * S) :=
        Finset.prod_congr rfl fun j hj => by simp [C, hj]
      rw [this, Finset.prod_const]
    have hp2 : ∏ j ∈ Finset.univ.filter (fun j => j ∉ near), C j = (4 : ℝ) ^ (Finset.univ.filter (fun j => j ∉ near)).card := by
      have : ∏ j ∈ Finset.univ.filter (fun j => j ∉ near), C j =
          ∏ _j ∈ Finset.univ.filter (fun j => j ∉ near), (4 : ℝ) :=
        Finset.prod_congr rfl fun j hj => by simp only [Finset.mem_filter] at hj; simp [C, hj.2]
      rw [this, Finset.prod_const]
    rw [hp1, hp2]
    have hpow1 : (6 * ((k : ℝ) + 1) * S) ^ near.card ≤ 6 * ((k : ℝ) + 1) * S := by
      have hbase : (1 : ℝ) ≤ 6 * ((k : ℝ) + 1) * S := by nlinarith
      calc (6 * ((k : ℝ) + 1) * S) ^ near.card
          ≤ (6 * ((k : ℝ) + 1) * S) ^ 1 := pow_le_pow_right₀ hbase hnear_card
        _ = 6 * ((k : ℝ) + 1) * S := pow_one _
    have hpow2 : (4 : ℝ) ^ (Finset.univ.filter (fun j => j ∉ near)).card ≤ (4 : ℝ) ^ k := by
      apply pow_le_pow_right₀ (by norm_num)
      calc (Finset.univ.filter (fun j => j ∉ near)).card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
        _ = k := by simp
    have hnn1 : 0 ≤ (6 * ((k : ℝ) + 1) * S) ^ near.card := by positivity
    have hnn2 : 0 ≤ (4 : ℝ) ^ (Finset.univ.filter (fun j => j ∉ near)).card := by positivity
    calc (6 * ((k : ℝ) + 1) * S) ^ near.card * (4 : ℝ) ^ (Finset.univ.filter (fun j => j ∉ near)).card
        ≤ (6 * ((k : ℝ) + 1) * S) * (4 : ℝ) ^ k := mul_le_mul hpow1 hpow2 hnn2 (by positivity)
      _ = (4 : ℝ) ^ k * (6 * ((k : ℝ) + 1) * S) := mul_comm _ _
  have hnorm_nn : 0 ≤ ∏ j : Fin k, ‖z ^ 2 + ((ω j ^ 2 : ℝ) : ℂ)‖ :=
    Finset.prod_nonneg fun _ _ => norm_nonneg _
  exact le_trans hprod_le (mul_le_mul_of_nonneg_right hC_prod hnorm_nn)

/-! ### Section 7: Unified Elimination, Vertical-Line Exclusion, Homotopy & `OMA.solution` -/

private lemma tower_row_mulVec_C {k : ℕ} (hk : 3 ≤ k) (u : Fin (3 * k) → ℂ) :
    let Nw := fun i : Fin (3 * k) =>
      ∑ j : Fin (3 * k), ((N_tower k i j : ℝ) : ℂ) * (w_tower k j : ℂ) * u j
    Nw ⟨0, by omega⟩ = (W_seq k (k - 2) : ℂ) * u ⟨3 * (k - 1), by omega⟩ +
      ((((k - (k - 1)) * W_seq k (k - 2)) / (k - 1) : ℕ) : ℂ) * u ⟨3 * (k - 1) + 2, by omega⟩ ∧
    Nw ⟨1, by omega⟩ = u ⟨2, by omega⟩ ∧
    Nw ⟨2, by omega⟩ = u ⟨0, by omega⟩ ∧
    Nw ⟨3, by omega⟩ = u ⟨5, by omega⟩ ∧
    Nw ⟨4, by omega⟩ = (M_val k : ℂ) * u ⟨1, by omega⟩ + u ⟨5, by omega⟩ ∧
    Nw ⟨5, by omega⟩ = u ⟨0, by omega⟩ + (M_val k : ℂ) * u ⟨1, by omega⟩ ∧
    (∀ (l : ℕ) (hl2 : 2 ≤ l) (hlk : l < k),
      Nw ⟨3 * l, by omega⟩ = u ⟨3 * l + 1, by omega⟩ ∧
      Nw ⟨3 * l + 2, by omega⟩ = u ⟨2, by omega⟩ ∧
      (l = 2 → Nw ⟨3 * l + 1, by omega⟩ =
        (((k * M_val k - 1) * 400 : ℕ) : ℂ) * u ⟨3, by omega⟩ + 400 * u ⟨4, by omega⟩) ∧
      (3 ≤ l → Nw ⟨3 * l + 1, by omega⟩ =
        (W_seq k (l - 2) : ℂ) * u ⟨3 * (l - 1), by omega⟩ +
        ((((k - (l - 1)) * W_seq k (l - 2)) / (l - 1) : ℕ) : ℂ) * u ⟨3 * (l - 1) + 2, by omega⟩)) := by
  intro Nw
  have hre_Nw : ∀ i, (Nw i).re =
      ∑ j : Fin (3 * k), N_tower k i j * (w_tower k j : ℝ) * (u j).re := by
    intro i
    simp only [Nw, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ((N_tower k i j : ℝ) : ℂ) * (w_tower k j : ℂ) =
        ((N_tower k i j * (w_tower k j : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.re_ofReal_mul]
  have him_Nw : ∀ i, (Nw i).im =
      ∑ j : Fin (3 * k), N_tower k i j * (w_tower k j : ℝ) * (u j).im := by
    intro i
    simp only [Nw, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ((N_tower k i j : ℝ) : ℂ) * (w_tower k j : ℂ) =
        ((N_tower k i j * (w_tower k j : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.im_ofReal_mul]
  obtain ⟨r0, r1, r2, r3, r4, r5, rhi⟩ := tower_row_mulVec hk (fun j => (u j).re)
  obtain ⟨i0, i1, i2, i3, i4, i5, ihi⟩ := tower_row_mulVec hk (fun j => (u j).im)
  dsimp only at r0 r1 r2 r3 r4 r5 rhi i0 i1 i2 i3 i4 i5 ihi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Complex.ext
    · rw [hre_Nw, r0]; simp
    · rw [him_Nw, i0]; simp
  · apply Complex.ext <;> [rw [hre_Nw, r1]; rw [him_Nw, i1]]
  · apply Complex.ext <;> [rw [hre_Nw, r2]; rw [him_Nw, i2]]
  · apply Complex.ext <;> [rw [hre_Nw, r3]; rw [him_Nw, i3]]
  · apply Complex.ext
    · rw [hre_Nw, r4]; simp
    · rw [him_Nw, i4]; simp
  · apply Complex.ext
    · rw [hre_Nw, r5]; simp
    · rw [him_Nw, i5]; simp
  · intro l hl2 hlk
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Complex.ext <;> [rw [hre_Nw, (rhi l hl2 hlk).1]; rw [him_Nw, (ihi l hl2 hlk).1]]
    · apply Complex.ext <;> [rw [hre_Nw, (rhi l hl2 hlk).2.1]; rw [him_Nw, (ihi l hl2 hlk).2.1]]
    · intro hl2eq
      apply Complex.ext
      · rw [hre_Nw, (rhi l hl2 hlk).2.2.1 hl2eq]; simp
      · rw [him_Nw, (ihi l hl2 hlk).2.2.1 hl2eq]; simp
    · intro hl3
      apply Complex.ext
      · rw [hre_Nw, (rhi l hl2 hlk).2.2.2 hl3]; simp
      · rw [him_Nw, (ihi l hl2 hlk).2.2.2 hl3]; simp

private noncomputable def Hs_poly (k : ℕ) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | 1, _ => 0
  | 2, z => z ^ 4 + z ^ 3 + 400 * (k : ℂ) * (M_val k : ℂ) * z ^ 2 +
      400 * (M_val k : ℂ) * z + 400 * (k : ℂ) * (M_val k : ℂ) ^ 2
  | l + 3, z => z ^ (2 * (l + 3) - 1) * (z + 1) +
      (W_seq k (l + 1) : ℂ) * Hs_poly k (l + 2) z +
      (W_seq k (l + 1) : ℂ) * (((k - (l + 2) : ℕ) : ℂ) / ((l + 2 : ℕ) : ℂ)) * z ^ (2 * (l + 3) - 2)

private noncomputable def Hc_poly (k : ℕ) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | 1, _ => 0
  | 2, z => 400 * (k : ℂ) * (M_val k : ℂ) * z ^ 2 +
      400 * (M_val k : ℂ) * z + 400 * (k : ℂ) * (M_val k : ℂ) ^ 2
  | l + 3, z => (W_seq k (l + 1) : ℂ) * Hc_poly k (l + 2) z +
      (W_seq k (l + 1) : ℂ) * (((k - (l + 2) : ℕ) : ℂ) / ((l + 2 : ℕ) : ℂ)) * z ^ (2 * (l + 3) - 2)

private noncomputable def C0_poly (k : ℕ) (z : ℂ) : ℂ :=
  (W_seq k (k - 2) : ℂ) * Hc_poly k (k - 1) z +
    (W_seq k (k - 2) : ℂ) * (1 / ((k - 1 : ℕ) : ℂ)) * z ^ (2 * k - 2) - z ^ (2 * k + 1)

private lemma Hs_poly_closed {k : ℕ} (hk : 3 ≤ k) (z : ℂ) :
    ∀ l : ℕ, 2 ≤ l → l < k →
      (prodW k (l - 1) : ℂ) * Hs_poly k l z =
        (∑ j ∈ Finset.range l, (e_coeff k j : ℂ) * z ^ (2 * j)) +
        (∑ j ∈ Finset.range l, (o_coeff k j : ℂ) * z ^ (2 * j + 1)) +
        ((((l : ℝ) / (k : ℝ)) * e_coeff k l : ℝ) : ℂ) * z ^ (2 * l) := by
  intro l
  induction l with
  | zero => intro h; omega
  | succ m ih =>
    intro hm hmk
    by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.reduceAdd, Nat.add_sub_cancel, Hs_poly, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, mul_zero, pow_zero, mul_one, pow_one]
      have h0 : prodW k 0 = (M_val k : ℝ) * 400 * prodW k 1 := by
        have := prodW_step (k := k) (j := 0) (by omega)
        simpa [W_seq] using this
      have he0 : e_coeff k 0 = 400 * (k : ℝ) * (M_val k : ℝ) ^ 2 * prodW k 1 := by
        rw [e_coeff_zero, h0]; ring
      have he1 : e_coeff k 1 = 400 * (k : ℝ) * (M_val k : ℝ) * prodW k 1 := by
        rw [e_coeff_pos_idx (by omega), h0]; simp; ring
      have he2 : ((2 : ℝ) / (k : ℝ)) * e_coeff k 2 = prodW k 1 := by
        rw [e_coeff_pos_idx (by omega)]
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [Nat.reduceSub, Nat.cast_ofNat]; field_simp [hk0]
      have ho0 : o_coeff k 0 = 400 * (M_val k : ℝ) * prodW k 1 := by
        simp only [o_coeff, h0]; ring
      have ho1 : o_coeff k 1 = prodW k 1 := rfl
      rw [he0, he1, ho0, ho1]
      have he2' : (((2 : ℕ) : ℝ) / (k : ℝ)) * e_coeff k 2 = prodW k 1 := by simpa using he2
      rw [he2']
      push_cast; ring
    · have hm2 : 2 ≤ m := by omega
      rcases Nat.exists_eq_add_of_le hm2 with ⟨d, rfl⟩
      have hrec : Hs_poly k (2 + d + 1) z =
          z ^ (2 * (2 + d + 1) - 1) * (z + 1) +
          (W_seq k (d + 1) : ℂ) * Hs_poly k (2 + d) z +
          (W_seq k (d + 1) : ℂ) * (((k - (2 + d) : ℕ) : ℂ) / ((2 + d : ℕ) : ℂ)) * z ^ (2 * (2 + d + 1) - 2) := by
        have h1 : 2 + d + 1 = d + 3 := by omega
        have h2 : 2 + d = d + 2 := by omega
        rw [h1, Hs_poly, h2]
      have hstepW : prodW k (d + 1) = (W_seq k (d + 1) : ℝ) * prodW k (d + 2) :=
        prodW_step (by omega)
      have hih := ih hm2 (by omega)
      have hsub1 : 2 + d + 1 - 1 = d + 2 := by omega
      have hsub2 : 2 + d - 1 = d + 1 := by omega
      rw [hsub1, hrec, mul_add, mul_add]
      have hmulW : (prodW k (d + 2) : ℂ) * ((W_seq k (d + 1) : ℂ) * Hs_poly k (2 + d) z) =
          (prodW k (d + 1) : ℂ) * Hs_poly k (2 + d) z := by
        rw [hstepW]; push_cast; ring
      have hmulW2 : (prodW k (d + 2) : ℂ) *
          ((W_seq k (d + 1) : ℂ) * (((k - (2 + d) : ℕ) : ℂ) / ((2 + d : ℕ) : ℂ)) * z ^ (2 * (2 + d + 1) - 2)) =
          (((((k - (2 + d) : ℕ) : ℝ) / (k : ℝ)) * e_coeff k (2 + d) : ℝ) : ℂ) * z ^ (2 * (2 + d)) := by
        have hexp : 2 * (2 + d + 1) - 2 = 2 * (2 + d) := by omega
        rw [hexp]
        have hcoeff : prodW k (d + 2) * (W_seq k (d + 1) : ℝ) * (((k - (2 + d) : ℕ) : ℝ) / ((2 + d : ℕ) : ℝ)) =
            (((k - (2 + d) : ℕ) : ℝ) / (k : ℝ)) * e_coeff k (2 + d) := by
          rw [e_coeff_pos_idx (by omega), show 2 + d - 1 = d + 1 by omega, hstepW]
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hd0 : ((2 + d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hk0, hd0]
        have hcC := congr_arg (fun x : ℝ => (x : ℂ)) hcoeff
        push_cast at hcC
        calc (prodW k (d + 2) : ℂ) * ((W_seq k (d + 1) : ℂ) * (((k - (2 + d) : ℕ) : ℂ) / ((2 + d : ℕ) : ℂ)) * z ^ (2 * (2 + d)))
            = ((prodW k (d + 2) : ℂ) * (W_seq k (d + 1) : ℂ) * (((k - (2 + d) : ℕ) : ℂ) / ((2 + d : ℕ) : ℂ))) * z ^ (2 * (2 + d)) := by ring
          _ = _ := by push_cast; rw [hcC]
      rw [hmulW, hmulW2, ← hsub2, hih, Finset.sum_range_succ, Finset.sum_range_succ]
      have hcombine_e : ((((2 + d : ℕ) : ℝ) / (k : ℝ)) * e_coeff k (2 + d) : ℝ) +
          ((((k - (2 + d) : ℕ) : ℝ) / (k : ℝ)) * e_coeff k (2 + d) : ℝ) = e_coeff k (2 + d) := by
        have hsubk : ((k - (2 + d) : ℕ) : ℝ) = (k : ℝ) - ((2 + d : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        rw [hsubk]
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk0]; ring
      have htop_e : (((2 + d + 1 : ℕ) : ℝ) / (k : ℝ)) * e_coeff k (2 + d + 1) = prodW k (d + 2) := by
        rw [e_coeff_pos_idx (by omega), show 2 + d + 1 - 1 = d + 2 by omega]
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd0 : ((2 + d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk0, hd0]
      have htop_o : o_coeff k (2 + d) = prodW k (d + 2) := by
        simp only [o_coeff, show 2 + d = d + 2 by omega]
      have hexp1 : 2 * (2 + d + 1) - 1 = 2 * (2 + d) + 1 := by omega
      have hexp2 : 2 * (2 + d + 1) = 2 * (2 + d) + 1 + 1 := by omega
      rw [htop_e, htop_o, hexp1, hexp2, pow_succ]
      have hcombC := congr_arg (fun x : ℝ => (x : ℂ)) hcombine_e
      push_cast at hcombC ⊢
      linear_combination hcombC * z ^ (2 * (2 + d))

private lemma Hs_poly_top {k : ℕ} (hk : 3 ≤ k) (z : ℂ) :
    z ^ (2 * k - 1) * (z + 1) +
      (W_seq k (k - 2) : ℂ) * Hs_poly k (k - 1) z +
      (W_seq k (k - 2) : ℂ) * (1 / ((k - 1 : ℕ) : ℂ)) * z ^ (2 * k - 2) =
    P_poly k z := by
  have hcl := Hs_poly_closed hk z (k - 1) (by omega) (by omega)
  have hsub : k - 1 - 1 = k - 2 := by omega
  have hW : prodW k (k - 2) = (W_seq k (k - 2) : ℝ) := by
    have := prodW_step (k := k) (j := k - 2) (by omega)
    rw [show k - 2 + 1 = k - 1 by omega, prodW_top hk, mul_one] at this
    exact this
  rw [hsub, hW] at hcl; push_cast at hcl
  rw [hcl]
  unfold P_poly E_poly O_poly
  have hr1 : Finset.range (k + 1) = insert k (insert (k - 1) (Finset.range (k - 1))) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
  have hr2 : Finset.range k = insert (k - 1) (Finset.range (k - 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
  rw [hr1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
    hr2, Finset.sum_insert (by simp)]
  have hek : e_coeff k k = 1 := e_coeff_top hk
  have hok : o_coeff k (k - 1) = 1 := prodW_top hk
  have hW_e : (W_seq k (k - 2) : ℝ) * (1 / ((k - 1 : ℕ) : ℝ)) =
      (1 / (k : ℝ)) * e_coeff k (k - 1) := by
    rw [e_coeff_pos_idx (by omega), hsub, hW]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkm1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk0, hkm1]
  have hcomb : (((k - 1 : ℕ) : ℝ) / (k : ℝ)) * e_coeff k (k - 1) +
      (1 / (k : ℝ)) * e_coeff k (k - 1) = e_coeff k (k - 1) := by
    have h1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [h1]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk0]; ring
  have hW_eC := congr_arg (fun x : ℝ => (x : ℂ)) hW_e
  have hcombC := congr_arg (fun x : ℝ => (x : ℂ)) hcomb
  push_cast at hW_eC hcombC
  have he1 : 2 * k - 2 = 2 * (k - 1) := by omega
  have he2 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  have he3 : 2 * k = (2 * (k - 1) + 1) + 1 := by omega
  rw [hek, hok, he1, he2, he3, pow_succ]
  push_cast
  linear_combination (hW_eC + hcombC) * z ^ (2 * (k - 1))

private lemma Hc_poly_closed {k : ℕ} (hk : 3 ≤ k) (z : ℂ) :
    ∀ l : ℕ, 2 ≤ l → l < k →
      (prodW k (l - 1) : ℂ) * Hc_poly k l z =
        (e_coeff k 0 : ℂ) + (o_coeff k 0 : ℂ) * z + (e_coeff k 1 : ℂ) * z ^ 2 +
        ∑ j ∈ Finset.Ico 2 l, ((((k - j : ℕ) : ℝ) / (k : ℝ)) * e_coeff k j : ℂ) * z ^ (2 * j) := by
  intro l
  induction l with
  | zero => intro h; omega
  | succ m ih =>
    intro hm hmk
    by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.reduceAdd, Nat.add_sub_cancel, Hc_poly, Finset.Ico_self, Finset.sum_empty, add_zero]
      have h0 : prodW k 0 = (M_val k : ℝ) * 400 * prodW k 1 := by
        have := prodW_step (k := k) (j := 0) (by omega)
        simpa [W_seq] using this
      have he0 : e_coeff k 0 = 400 * (k : ℝ) * (M_val k : ℝ) ^ 2 * prodW k 1 := by
        rw [e_coeff_zero, h0]; ring
      have he1 : e_coeff k 1 = 400 * (k : ℝ) * (M_val k : ℝ) * prodW k 1 := by
        rw [e_coeff_pos_idx (by omega), h0]; simp; ring
      have ho0 : o_coeff k 0 = 400 * (M_val k : ℝ) * prodW k 1 := by
        simp only [o_coeff, h0]; ring
      rw [he0, he1, ho0]; push_cast; ring
    · have hm2 : 2 ≤ m := by omega
      rcases Nat.exists_eq_add_of_le hm2 with ⟨d, rfl⟩
      have hrec : Hc_poly k (2 + d + 1) z =
          (W_seq k (d + 1) : ℂ) * Hc_poly k (2 + d) z +
          (W_seq k (d + 1) : ℂ) * (((k - (2 + d) : ℕ) : ℂ) / ((2 + d : ℕ) : ℂ)) * z ^ (2 * (2 + d + 1) - 2) := by
        have h1 : 2 + d + 1 = d + 3 := by omega
        have h2 : 2 + d = d + 2 := by omega
        rw [h1, Hc_poly, h2]
      have hstepW : prodW k (d + 1) = (W_seq k (d + 1) : ℝ) * prodW k (d + 2) :=
        prodW_step (by omega)
      have hih := ih hm2 (by omega)
      have hsub1 : 2 + d + 1 - 1 = d + 2 := by omega
      have hsub2 : 2 + d - 1 = d + 1 := by omega
      rw [hsub1, hrec, mul_add]
      have hmulW : (prodW k (d + 2) : ℂ) * ((W_seq k (d + 1) : ℂ) * Hc_poly k (2 + d) z) =
          (prodW k (d + 1) : ℂ) * Hc_poly k (2 + d) z := by
        rw [hstepW]; push_cast; ring
      have hmulW2 : (prodW k (d + 2) : ℂ) *
          ((W_seq k (d + 1) : ℂ) * (((k - (2 + d) : ℕ) : ℂ) / ((2 + d : ℕ) : ℂ)) * z ^ (2 * (2 + d + 1) - 2)) =
          (((((k - (2 + d) : ℕ) : ℝ) / (k : ℝ)) * e_coeff k (2 + d) : ℝ) : ℂ) * z ^ (2 * (2 + d)) := by
        have hexp : 2 * (2 + d + 1) - 2 = 2 * (2 + d) := by omega
        rw [hexp]
        have hcoeff : prodW k (d + 2) * (W_seq k (d + 1) : ℝ) * (((k - (2 + d) : ℕ) : ℝ) / ((2 + d : ℕ) : ℝ)) =
            (((k - (2 + d) : ℕ) : ℝ) / (k : ℝ)) * e_coeff k (2 + d) := by
          rw [e_coeff_pos_idx (by omega), show 2 + d - 1 = d + 1 by omega, hstepW]
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hd0 : ((2 + d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hk0, hd0]
        have hcC := congr_arg (fun x : ℝ => (x : ℂ)) hcoeff
        push_cast at hcC
        calc (prodW k (d + 2) : ℂ) * ((W_seq k (d + 1) : ℂ) * (((k - (2 + d) : ℕ) : ℂ) / ((2 + d : ℕ) : ℂ)) * z ^ (2 * (2 + d)))
            = ((prodW k (d + 2) : ℂ) * (W_seq k (d + 1) : ℂ) * (((k - (2 + d) : ℕ) : ℂ) / ((2 + d : ℕ) : ℂ))) * z ^ (2 * (2 + d)) := by ring
          _ = _ := by push_cast; rw [hcC]
      rw [hmulW, hmulW2, ← hsub2, hih]
      have hIco : Finset.Ico 2 (2 + d + 1) = insert (2 + d) (Finset.Ico 2 (2 + d)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      push_cast; ring

private lemma C0_poly_norm_le {k : ℕ} (hk : 3 ≤ k) (z : ℂ) :
    ‖C0_poly k z‖ ≤ (1 + ‖z‖) * E_abs k ‖z‖ := by
  have hcl := Hc_poly_closed hk z (k - 1) (by omega) (by omega)
  have hsub : k - 1 - 1 = k - 2 := by omega
  have hW : prodW k (k - 2) = (W_seq k (k - 2) : ℝ) := by
    have := prodW_step (k := k) (j := k - 2) (by omega)
    rw [show k - 2 + 1 = k - 1 by omega, prodW_top hk, mul_one] at this
    exact this
  rw [hsub, hW] at hcl; push_cast at hcl
  have hW_e : (W_seq k (k - 2) : ℝ) * (1 / ((k - 1 : ℕ) : ℝ)) =
      (((k - (k - 1) : ℕ) : ℝ) / (k : ℝ)) * e_coeff k (k - 1) := by
    rw [e_coeff_pos_idx (by omega), hsub, hW, show k - (k - 1) = 1 by omega, Nat.cast_one]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkm1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk0, hkm1]
  have hW_eC := congr_arg (fun x : ℝ => (x : ℂ)) hW_e
  push_cast at hW_eC
  have hC0_eq : C0_poly k z =
      (e_coeff k 0 : ℂ) + (o_coeff k 0 : ℂ) * z + (e_coeff k 1 : ℂ) * z ^ 2 +
      (∑ j ∈ Finset.Ico 2 k, ((((k - j : ℕ) : ℝ) / (k : ℝ)) * e_coeff k j : ℂ) * z ^ (2 * j)) -
      z ^ (2 * k + 1) := by
    unfold C0_poly
    rw [hcl]
    have hIco : Finset.Ico 2 k = insert (k - 1) (Finset.Ico 2 (k - 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), show 2 * k - 2 = 2 * (k - 1) by omega]
    have : (W_seq k (k - 2) : ℂ) * (1 / ((k - 1 : ℕ) : ℂ)) =
        (((k - (k - 1) : ℕ) : ℂ) / (k : ℂ)) * (e_coeff k (k - 1) : ℂ) := by
      simpa using hW_eC
    rw [this]; push_cast; ring
  rw [hC0_eq]
  have h1 : ‖(e_coeff k 0 : ℂ) + (o_coeff k 0 : ℂ) * z + (e_coeff k 1 : ℂ) * z ^ 2 +
      (∑ j ∈ Finset.Ico 2 k, ((((k - j : ℕ) : ℝ) / (k : ℝ)) * e_coeff k j : ℂ) * z ^ (2 * j)) -
      z ^ (2 * k + 1)‖ ≤
      ‖(e_coeff k 0 : ℂ)‖ + ‖(o_coeff k 0 : ℂ) * z‖ + ‖(e_coeff k 1 : ℂ) * z ^ 2‖ +
      (∑ j ∈ Finset.Ico 2 k, ‖((((k - j : ℕ) : ℝ) / (k : ℝ)) * e_coeff k j : ℂ) * z ^ (2 * j)‖) +
      ‖z ^ (2 * k + 1)‖ := by
    calc _ ≤ ‖(e_coeff k 0 : ℂ) + (o_coeff k 0 : ℂ) * z + (e_coeff k 1 : ℂ) * z ^ 2 +
              (∑ j ∈ Finset.Ico 2 k, ((((k - j : ℕ) : ℝ) / (k : ℝ)) * e_coeff k j : ℂ) * z ^ (2 * j))‖ +
            ‖z ^ (2 * k + 1)‖ := norm_sub_le _ _
      _ ≤ ‖(e_coeff k 0 : ℂ) + (o_coeff k 0 : ℂ) * z + (e_coeff k 1 : ℂ) * z ^ 2‖ +
            ‖∑ j ∈ Finset.Ico 2 k, ((((k - j : ℕ) : ℝ) / (k : ℝ)) * e_coeff k j : ℂ) * z ^ (2 * j)‖ +
            ‖z ^ (2 * k + 1)‖ := by linarith [norm_add_le ((e_coeff k 0 : ℂ) + (o_coeff k 0 : ℂ) * z + (e_coeff k 1 : ℂ) * z ^ 2) (∑ j ∈ Finset.Ico 2 k, ((((k - j : ℕ) : ℝ) / (k : ℝ)) * e_coeff k j : ℂ) * z ^ (2 * j))]
      _ ≤ ‖(e_coeff k 0 : ℂ) + (o_coeff k 0 : ℂ) * z‖ + ‖(e_coeff k 1 : ℂ) * z ^ 2‖ +
            (∑ j ∈ Finset.Ico 2 k, ‖((((k - j : ℕ) : ℝ) / (k : ℝ)) * e_coeff k j : ℂ) * z ^ (2 * j)‖) +
            ‖z ^ (2 * k + 1)‖ := by
          linarith [norm_add_le ((e_coeff k 0 : ℂ) + (o_coeff k 0 : ℂ) * z) ((e_coeff k 1 : ℂ) * z ^ 2),
            norm_sum_le (Finset.Ico 2 k) (fun j => ((((k - j : ℕ) : ℝ) / (k : ℝ)) * e_coeff k j : ℂ) * z ^ (2 * j))]
      _ ≤ _ := by linarith [norm_add_le (e_coeff k 0 : ℂ) ((o_coeff k 0 : ℂ) * z)]
  have he0_n : ‖(e_coeff k 0 : ℂ)‖ = e_coeff k 0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt (e_coeff_pos hk (by omega)))]
  have ho0_n : ‖(o_coeff k 0 : ℂ) * z‖ ≤ e_coeff k 0 * ‖z‖ := by
    unfold o_coeff
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (prodW_pos hk 0))]
    have hle : o_coeff k 0 ≤ e_coeff k 0 := by
      rw [e_coeff_zero]; unfold o_coeff
      have hp := prodW_pos hk 0
      have hM : (1 : ℝ) ≤ (M_val k : ℝ) := by exact_mod_cast (show 1 ≤ M_val k by unfold M_val; exact Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num)))
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      have hMk : (1 : ℝ) ≤ (M_val k : ℝ) * (k : ℝ) := by nlinarith
      nlinarith
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg z)
  have he1_n : ‖(e_coeff k 1 : ℂ) * z ^ 2‖ = e_coeff k 1 * ‖z‖ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (e_coeff_pos hk (by omega)))]
  have hsum_n : ∑ j ∈ Finset.Ico 2 k, ‖((((k - j : ℕ) : ℝ) / (k : ℝ)) * e_coeff k j : ℂ) * z ^ (2 * j)‖ ≤
      ∑ j ∈ Finset.Ico 2 k, e_coeff k j * ‖z‖ ^ (2 * j) := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hnn : 0 ≤ (((k - j : ℕ) : ℝ) / (k : ℝ)) * e_coeff k j := by
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_of_lt (e_coeff_pos hk (by omega)))
    have hle1 : (((k - j : ℕ) : ℝ) / (k : ℝ)) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast Nat.sub_le k j
    rw [norm_mul, norm_pow]
    have hcast : ‖((((k - j : ℕ) : ℝ) / (k : ℝ)) * e_coeff k j : ℂ)‖ = (((k - j : ℕ) : ℝ) / (k : ℝ)) * e_coeff k j := by
      have : ((((k - j : ℕ) : ℝ) / (k : ℝ)) * e_coeff k j : ℂ) = (((((k - j : ℕ) : ℝ) / (k : ℝ)) * e_coeff k j : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [hcast]
    have hle : (((k - j : ℕ) : ℝ) / (k : ℝ)) * e_coeff k j ≤ e_coeff k j := by
      nlinarith [e_coeff_pos hk (show j ≤ k by omega)]
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg z) _)
  have htop_n : ‖z ^ (2 * k + 1)‖ = ‖z‖ * (e_coeff k k * ‖z‖ ^ (2 * k)) := by
    rw [norm_pow, pow_succ, e_coeff_top hk, one_mul, mul_comm]
  have hE_split : E_abs k ‖z‖ =
      e_coeff k 0 + e_coeff k 1 * ‖z‖ ^ 2 +
      (∑ j ∈ Finset.Ico 2 k, e_coeff k j * ‖z‖ ^ (2 * j)) +
      e_coeff k k * ‖z‖ ^ (2 * k) := by
    unfold E_abs
    have hs : Finset.range (k + 1) = insert k (insert 0 (insert 1 (Finset.Ico 2 k))) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hs, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)]
    simp; ring
  have hnn_mid : 0 ≤ e_coeff k 1 * ‖z‖ ^ 2 + (∑ j ∈ Finset.Ico 2 k, e_coeff k j * ‖z‖ ^ (2 * j)) := by
    apply add_nonneg (mul_nonneg (le_of_lt (e_coeff_pos hk (by omega))) (sq_nonneg _))
    exact Finset.sum_nonneg fun j hj => mul_nonneg (le_of_lt (e_coeff_pos hk (by simp at hj; omega))) (pow_nonneg (norm_nonneg _) _)
  have hnn_top : 0 ≤ e_coeff k k * ‖z‖ ^ (2 * k) :=
    mul_nonneg (le_of_lt (e_coeff_pos hk le_rfl)) (pow_nonneg (norm_nonneg _) _)
  have hstep : e_coeff k 0 + e_coeff k 0 * ‖z‖ + e_coeff k 1 * ‖z‖ ^ 2 +
      (∑ j ∈ Finset.Ico 2 k, e_coeff k j * ‖z‖ ^ (2 * j)) + ‖z‖ * (e_coeff k k * ‖z‖ ^ (2 * k)) ≤
      (1 + ‖z‖) * E_abs k ‖z‖ := by
    rw [hE_split]
    nlinarith [norm_nonneg z]
  linarith

private lemma tower_const_rhs_elim {k : ℕ} (hk : 3 ≤ k) {z c0 : ℂ} (hz : z ≠ 0)
    (u : Fin (3 * k) → ℂ)
    (hsys : ∀ i : Fin (3 * k),
      z * u i - ((M_eff (by omega) (N_tower k) (w_tower k)).map (algebraMap ℝ ℂ) *ᵥ u) i = c0) :
    let t := u ⟨0, by omega⟩
    let s := c0 - t
    z * u ⟨2, by omega⟩ = c0 ∧
    z * u ⟨1, by omega⟩ = s + u ⟨2, by omega⟩ ∧
    (∀ (l : ℕ) (hl2 : 2 ≤ l) (hlk : l < k), u ⟨3 * l + 2, by omega⟩ = u ⟨1, by omega⟩) ∧
    z * u ⟨5, by omega⟩ = c0 + (M_val k : ℂ) * u ⟨1, by omega⟩ ∧
    z * u ⟨3, by omega⟩ = s + u ⟨5, by omega⟩ ∧
    z * u ⟨4, by omega⟩ = s + (M_val k : ℂ) * u ⟨1, by omega⟩ + u ⟨5, by omega⟩ ∧
    z * u ⟨7, by omega⟩ = s + (((k * M_val k - 1) * 400 : ℕ) : ℂ) * u ⟨3, by omega⟩ + 400 * u ⟨4, by omega⟩ ∧
    (∀ (l : ℕ) (hl2 : 2 ≤ l) (hlk : l < k), z * u ⟨3 * l, by omega⟩ = s + u ⟨3 * l + 1, by omega⟩) ∧
    (∀ (l : ℕ) (hl3 : 3 ≤ l) (hlk : l < k),
      z * u ⟨3 * l + 1, by omega⟩ = s + (W_seq k (l - 2) : ℂ) *
        (u ⟨3 * (l - 1), by omega⟩ + (((k - (l - 1) : ℕ) : ℂ) / ((l - 1 : ℕ) : ℂ)) * u ⟨1, by omega⟩)) ∧
    (z + 1) * t - c0 = (W_seq k (k - 2) : ℂ) *
      (u ⟨3 * (k - 1), by omega⟩ + (1 / ((k - 1 : ℕ) : ℂ)) * u ⟨1, by omega⟩) ∧
    z * P_poly k z * s + C0_poly k z * c0 = 0 ∧
    (c0 = 0 → t = 0 → u = 0) := by
  intro t s
  have hMeff_row : ∀ i : Fin (3 * k),
      ((M_eff (by omega) (N_tower k) (w_tower k)).map (algebraMap ℝ ℂ) *ᵥ u) i =
        (∑ j : Fin (3 * k), ((N_tower k i j : ℝ) : ℂ) * (w_tower k j : ℂ) * u j) - t := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, M_eff,
      Matrix.mul_diagonal, Matrix.sub_apply, Matrix.of_apply]
    have hsplit : ∀ j : Fin (3 * k),
        (((N_tower k i j - if j = ⟨0, by omega⟩ then 1 else 0) * (w_tower k j : ℝ) : ℝ) : ℂ) * u j =
        ((N_tower k i j : ℝ) : ℂ) * (w_tower k j : ℂ) * u j -
          (if j = ⟨0, by omega⟩ then (w_tower k j : ℂ) * u j else 0) := by
      intro j; by_cases hj : j = ⟨0, by omega⟩ <;> simp [hj] <;> ring
    simp_rw [hsplit]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hw0 : (w_tower k ⟨0, by omega⟩ : ℂ) = 1 := by simp [w_tower]
    rw [hw0, one_mul]
  have hrow : ∀ i : Fin (3 * k),
      z * u i - (∑ j : Fin (3 * k), ((N_tower k i j : ℝ) : ℂ) * (w_tower k j : ℂ) * u j) = s := by
    intro i
    have h := hsys i
    rw [hMeff_row i] at h
    dsimp only [s]; linear_combination h
  obtain ⟨r0, r1, r2, r3, r4, r5, rhi⟩ := tower_row_mulVec_C hk u
  dsimp only at r0 r1 r2 r3 r4 r5 rhi
  have hu2 : z * u ⟨2, by omega⟩ = c0 := by
    have h := hrow ⟨2, by omega⟩; rw [r2] at h; dsimp only [s, t] at h; linear_combination h
  have hu1 : z * u ⟨1, by omega⟩ = s + u ⟨2, by omega⟩ := by
    have h := hrow ⟨1, by omega⟩; rw [r1] at h; linear_combination h
  have huP : ∀ (l : ℕ) (hl2 : 2 ≤ l) (hlk : l < k), u ⟨3 * l + 2, by omega⟩ = u ⟨1, by omega⟩ := by
    intro l hl2 hlk
    have h := hrow ⟨3 * l + 2, by omega⟩; rw [(rhi l hl2 hlk).2.1] at h
    apply mul_left_cancel₀ hz; linear_combination h - hu1
  have hu5 : z * u ⟨5, by omega⟩ = c0 + (M_val k : ℂ) * u ⟨1, by omega⟩ := by
    have h := hrow ⟨5, by omega⟩; rw [r5] at h; dsimp only [s, t] at h; linear_combination h
  have hu3 : z * u ⟨3, by omega⟩ = s + u ⟨5, by omega⟩ := by
    have h := hrow ⟨3, by omega⟩; rw [r3] at h; linear_combination h
  have hu4 : z * u ⟨4, by omega⟩ = s + (M_val k : ℂ) * u ⟨1, by omega⟩ + u ⟨5, by omega⟩ := by
    have h := hrow ⟨4, by omega⟩; rw [r4] at h; linear_combination h
  have hu7 : z * u ⟨7, by omega⟩ = s + (((k * M_val k - 1) * 400 : ℕ) : ℂ) * u ⟨3, by omega⟩ + 400 * u ⟨4, by omega⟩ := by
    have h := hrow ⟨7, by omega⟩; rw [(rhi 2 le_rfl (by omega)).2.2.1 rfl] at h; linear_combination h
  have huA : ∀ (l : ℕ) (hl2 : 2 ≤ l) (hlk : l < k), z * u ⟨3 * l, by omega⟩ = s + u ⟨3 * l + 1, by omega⟩ := by
    intro l hl2 hlk
    have h := hrow ⟨3 * l, by omega⟩; rw [(rhi l hl2 hlk).1] at h; linear_combination h
  have huB : ∀ (l : ℕ) (hl3 : 3 ≤ l) (hlk : l < k),
      z * u ⟨3 * l + 1, by omega⟩ = s + (W_seq k (l - 2) : ℂ) *
        (u ⟨3 * (l - 1), by omega⟩ + (((k - (l - 1) : ℕ) : ℂ) / ((l - 1 : ℕ) : ℂ)) * u ⟨1, by omega⟩) := by
    intro l hl3 hlk
    have h := hrow ⟨3 * l + 1, by omega⟩
    rw [(rhi l (by omega) hlk).2.2.2 hl3, huP (l - 1) (by omega) (by omega)] at h
    have hwP := congr_arg (fun x : ℝ => (x : ℂ)) (w_P_cast (k := k) (l := l - 1) (by omega) (by omega))
    push_cast at hwP
    have hsub : l - 1 - 1 = l - 2 := by omega
    rw [hsub] at hwP
    rw [hwP] at h
    linear_combination h
  have hu0 : (z + 1) * t - c0 = (W_seq k (k - 2) : ℂ) *
      (u ⟨3 * (k - 1), by omega⟩ + (1 / ((k - 1 : ℕ) : ℂ)) * u ⟨1, by omega⟩) := by
    have h := hrow ⟨0, by omega⟩
    rw [r0, huP (k - 1) (by omega) (by omega)] at h
    have hwP := congr_arg (fun x : ℝ => (x : ℂ)) (w_P_cast (k := k) (l := k - 1) (by omega) (by omega))
    push_cast at hwP
    have hsub1 : k - 1 - 1 = k - 2 := by omega
    have hsub2 : k - (k - 1) = 1 := by omega
    rw [hsub1, hsub2] at hwP
    rw [Nat.cast_one] at hwP
    rw [hsub2] at h
    rw [hwP] at h
    dsimp only [s, t] at h ⊢
    linear_combination h
  -- Prove z^(2*l + 2) * u (3*l) = z * Hs_poly k l z * s + Hc_poly k l z * c0 for 2 ≤ l < k:
  have hH_ind : ∀ l : ℕ, (hl2 : 2 ≤ l) → (hlk : l < k) →
      z ^ (2 * l + 2) * u ⟨3 * l, by omega⟩ = z * Hs_poly k l z * s + Hc_poly k l z * c0 := by
    intro l
    induction l with
    | zero => intro h; omega
    | succ m ih =>
      intro hm hmk
      by_cases hm1 : m = 1
      · subst hm1
        have hMge1 : 1 ≤ k * M_val k := by
          have : 1 ≤ M_val k := by unfold M_val; exact Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
          nlinarith
        have hkM_cast : (((k * M_val k - 1) * 400 : ℕ) : ℂ) = ((k : ℂ) * (M_val k : ℂ) - 1) * 400 := by
          rw [Nat.cast_mul, Nat.cast_sub hMge1]; push_cast; rfl
        have hu6 := huA 2 le_rfl (by omega)
        have hz2u1 : z ^ 2 * u ⟨1, by omega⟩ = z * s + c0 := by
          linear_combination z * hu1 + hu2
        have hz3u5 : z ^ 3 * u ⟨5, by omega⟩ = z ^ 2 * c0 + (M_val k : ℂ) * (z * s + c0) := by
          linear_combination z ^ 2 * hu5 + (M_val k : ℂ) * hz2u1
        have hz4u3 : z ^ 4 * u ⟨3, by omega⟩ = z ^ 3 * s + z ^ 2 * c0 + (M_val k : ℂ) * (z * s + c0) := by
          linear_combination z ^ 3 * hu3 + hz3u5
        have hz4u4 : z ^ 4 * u ⟨4, by omega⟩ =
            z ^ 3 * s + (M_val k : ℂ) * z * (z * s + c0) + z ^ 2 * c0 + (M_val k : ℂ) * (z * s + c0) := by
          linear_combination z ^ 3 * hu4 + (M_val k : ℂ) * z * hz2u1 + hz3u5
        have hz5u7 : z ^ 5 * u ⟨7, by omega⟩ =
            z ^ 4 * s + ((k : ℂ) * (M_val k : ℂ) - 1) * 400 * (z ^ 4 * u ⟨3, by omega⟩) +
            400 * (z ^ 4 * u ⟨4, by omega⟩) := by
          rw [hkM_cast] at hu7
          linear_combination z ^ 4 * hu7
        rw [hz4u3, hz4u4] at hz5u7
        simp only [Nat.reduceAdd, Hs_poly, Hc_poly]
        linear_combination z ^ 5 * hu6 + hz5u7
      · have hm2 : 2 ≤ m := by omega
        rcases Nat.exists_eq_add_of_le hm2 with ⟨d, rfl⟩
        have hih := ih hm2 (by omega)
        have hA := huA (2 + d + 1) (by omega) hmk
        have hB := huB (2 + d + 1) (by omega) hmk
        have hz2u1 : z ^ 2 * u ⟨1, by omega⟩ = z * s + c0 := by
          linear_combination z * hu1 + hu2
        have hfin : (⟨3 * (2 + d + 1 - 1), by omega⟩ : Fin (3 * k)) = ⟨3 * (2 + d), by omega⟩ := Fin.ext (by dsimp only; omega)
        have hsub1 : 2 + d + 1 - 1 = 2 + d := by omega
        have hsub2 : 2 + d + 1 - 2 = d + 1 := by omega
        rw [hfin] at hB
        rw [hsub1, hsub2] at hB
        have hrec_s : Hs_poly k (2 + d + 1) z =
            z ^ (2 * (2 + d + 1) - 1) * (z + 1) +
            (W_seq k (d + 1) : ℂ) * Hs_poly k (2 + d) z +
            (W_seq k (d + 1) : ℂ) * (((k - (2 + d) : ℕ) : ℂ) / ((2 + d : ℕ) : ℂ)) * z ^ (2 * (2 + d + 1) - 2) := by
          rw [show 2 + d + 1 = d + 3 by omega, Hs_poly, show 2 + d = d + 2 by omega]
        have hrec_c : Hc_poly k (2 + d + 1) z =
            (W_seq k (d + 1) : ℂ) * Hc_poly k (2 + d) z +
            (W_seq k (d + 1) : ℂ) * (((k - (2 + d) : ℕ) : ℂ) / ((2 + d : ℕ) : ℂ)) * z ^ (2 * (2 + d + 1) - 2) := by
          rw [show 2 + d + 1 = d + 3 by omega, Hc_poly, show 2 + d = d + 2 by omega]
        rw [hrec_s, hrec_c]
        have he1 : 2 * (2 + d + 1) + 2 = (2 * (2 + d) + 2) + 2 := by omega
        have he2 : 2 * (2 + d + 1) - 1 = (2 * (2 + d)) + 1 := by omega
        have he3 : 2 * (2 + d + 1) - 2 = 2 * (2 + d) := by omega
        rw [he1, he2, he3]
        have hz_pow : z ^ (2 * (2 + d) + 2) * (z * u ⟨3 * (2 + d + 1) + 1, by omega⟩) =
            z ^ (2 * (2 + d) + 2) * s + (W_seq k (d + 1) : ℂ) * (z ^ (2 * (2 + d) + 2) * u ⟨3 * (2 + d), by omega⟩) +
            (W_seq k (d + 1) : ℂ) * (((k - (2 + d) : ℕ) : ℂ) / ((2 + d : ℕ) : ℂ)) * z ^ (2 * (2 + d)) * (z ^ 2 * u ⟨1, by omega⟩) := by
          linear_combination z ^ (2 * (2 + d) + 2) * hB
        rw [hih, hz2u1] at hz_pow
        linear_combination z ^ (2 * (2 + d) + 3) * hA + hz_pow
  -- Top equation:
  have htop_eq : z * P_poly k z * s + C0_poly k z * c0 = 0 := by
    have hHtop := hH_ind (k - 1) (by omega) (by omega)
    have hz2u1 : z ^ 2 * u ⟨1, by omega⟩ = z * s + c0 := by
      linear_combination z * hu1 + hu2
    have hmul0 : z ^ (2 * k) * ((z + 1) * t - c0) =
        (W_seq k (k - 2) : ℂ) * (z ^ (2 * k) * u ⟨3 * (k - 1), by omega⟩) +
        (W_seq k (k - 2) : ℂ) * (1 / ((k - 1 : ℕ) : ℂ)) * z ^ (2 * k - 2) * (z ^ 2 * u ⟨1, by omega⟩) := by
      have he : 2 * k = (2 * k - 2) + 2 := by omega
      calc z ^ (2 * k) * ((z + 1) * t - c0)
          = z ^ (2 * k) * ((W_seq k (k - 2) : ℂ) * (u ⟨3 * (k - 1), by omega⟩ + (1 / ((k - 1 : ℕ) : ℂ)) * u ⟨1, by omega⟩)) := by rw [hu0]
        _ = (W_seq k (k - 2) : ℂ) * (z ^ (2 * k) * u ⟨3 * (k - 1), by omega⟩) +
            (W_seq k (k - 2) : ℂ) * (1 / ((k - 1 : ℕ) : ℂ)) * (z ^ (2 * k - 2) * z ^ 2) * u ⟨1, by omega⟩ := by
              rw [← pow_add, ← he]; ring
        _ = _ := by ring
    have hek : 2 * (k - 1) + 2 = 2 * k := by omega
    rw [hek] at hHtop
    rw [hHtop, hz2u1] at hmul0
    have hts : (z + 1) * t - c0 = z * c0 - (z + 1) * s := by dsimp only [s, t]; ring
    rw [hts] at hmul0
    rw [← Hs_poly_top hk z]
    unfold C0_poly
    have hek1 : 2 * k = (2 * k - 1) + 1 := by omega
    have hek2 : 2 * k + 1 = 2 * k + 1 := rfl
    calc z * (z ^ (2 * k - 1) * (z + 1) + (W_seq k (k - 2) : ℂ) * Hs_poly k (k - 1) z +
          (W_seq k (k - 2) : ℂ) * (1 / ((k - 1 : ℕ) : ℂ)) * z ^ (2 * k - 2)) * s +
        ((W_seq k (k - 2) : ℂ) * Hc_poly k (k - 1) z +
          (W_seq k (k - 2) : ℂ) * (1 / ((k - 1 : ℕ) : ℂ)) * z ^ (2 * k - 2) - z ^ (2 * k + 1)) * c0
        = (z ^ (2 * k - 1) * z) * (z + 1) * s - (z ^ (2 * k) * z) * c0 +
          (W_seq k (k - 2) : ℂ) * (z * Hs_poly k (k - 1) z * s + Hc_poly k (k - 1) z * c0) +
          (W_seq k (k - 2) : ℂ) * (1 / ((k - 1 : ℕ) : ℂ)) * z ^ (2 * k - 2) * (z * s + c0) := by
            rw [pow_succ z (2 * k)]; ring
      _ = z ^ (2 * k) * (z + 1) * s - z ^ (2 * k) * z * c0 +
          (W_seq k (k - 2) : ℂ) * (z * Hs_poly k (k - 1) z * s + Hc_poly k (k - 1) z * c0) +
          (W_seq k (k - 2) : ℂ) * (1 / ((k - 1 : ℕ) : ℂ)) * z ^ (2 * k - 2) * (z * s + c0) := by
            rw [← pow_succ, ← hek1]
      _ = 0 := by linear_combination -hmul0
  -- Zero propagation when c0 = 0 and t = 0:
  have hzero_prop : c0 = 0 → t = 0 → u = 0 := by
    intro hc0 ht0
    have hs0 : s = 0 := by simp [s, hc0, ht0]
    have hz_u2 : u ⟨2, by omega⟩ = 0 := by
      apply mul_left_cancel₀ hz; rw [hu2, hc0, mul_zero]
    have hz_u1 : u ⟨1, by omega⟩ = 0 := by
      apply mul_left_cancel₀ hz; rw [hu1, hs0, hz_u2]; simp
    have hz_u5 : u ⟨5, by omega⟩ = 0 := by
      apply mul_left_cancel₀ hz; rw [hu5, hc0, hz_u1]; simp
    have hz_u3 : u ⟨3, by omega⟩ = 0 := by
      apply mul_left_cancel₀ hz; rw [hu3, hs0, hz_u5]; simp
    have hz_u4 : u ⟨4, by omega⟩ = 0 := by
      apply mul_left_cancel₀ hz; rw [hu4, hs0, hz_u1, hz_u5]; simp
    have hz_u7 : u ⟨7, by omega⟩ = 0 := by
      apply mul_left_cancel₀ hz; rw [hu7, hs0, hz_u3, hz_u4]; simp
    have hz_uA : ∀ l : ℕ, 2 ≤ l → (hlk : l < k) → u ⟨3 * l, by omega⟩ = 0 := by
      intro l
      induction l with
      | zero => intro h; omega
      | succ m ih =>
        intro hm hmk
        by_cases hm1 : m = 1
        · subst hm1
          apply mul_left_cancel₀ hz
          have := huA 2 le_rfl (by omega)
          rw [this, hs0, hz_u7]; simp
        · have hB := huB (m + 1) (by omega) hmk
          have hA := huA (m + 1) (by omega) hmk
          have hprev := ih (by omega) (by omega)
          have hB0 : u ⟨3 * (m + 1) + 1, by omega⟩ = 0 := by
            apply mul_left_cancel₀ hz
            have hfin : (⟨3 * (m + 1 - 1), by omega⟩ : Fin (3 * k)) = ⟨3 * m, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hB, hs0, hfin, hprev, hz_u1]; simp
          apply mul_left_cancel₀ hz; rw [hA, hs0, hB0]; simp
    ext i
    simp only [Pi.zero_apply]
    by_cases h6 : i.val < 6
    · have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
      rcases this with h | h | h | h | h | h
      · have hi : i = ⟨0, by omega⟩ := Fin.ext h; rw [hi]; exact ht0
      · have hi : i = ⟨1, by omega⟩ := Fin.ext h; rw [hi]; exact hz_u1
      · have hi : i = ⟨2, by omega⟩ := Fin.ext h; rw [hi]; exact hz_u2
      · have hi : i = ⟨3, by omega⟩ := Fin.ext h; rw [hi]; exact hz_u3
      · have hi : i = ⟨4, by omega⟩ := Fin.ext h; rw [hi]; exact hz_u4
      · have hi : i = ⟨5, by omega⟩ := Fin.ext h; rw [hi]; exact hz_u5
    · set l := i.val / 3
      have hl2 : 2 ≤ l := by omega
      have hlk : l < k := by omega
      have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
      rcases hmod with hm0 | hm1 | hm2
      · have hi : i = ⟨3 * l, by omega⟩ := (by apply Fin.ext; dsimp only; omega)
        rw [hi]; exact hz_uA l hl2 hlk
      · have hi : i = ⟨3 * l + 1, by omega⟩ := (by apply Fin.ext; dsimp only; omega)
        rw [hi]
        have hA := huA l hl2 hlk
        rw [hz_uA l hl2 hlk, mul_zero, hs0, zero_add] at hA
        exact hA.symm
      · have hi : i = ⟨3 * l + 2, by omega⟩ := (by apply Fin.ext; dsimp only; omega)
        rw [hi, huP l hl2 hlk, hz_u1]
  exact ⟨hu2, hu1, huP, hu5, hu3, hu4, hu7, huA, huB, hu0, htop_eq, hzero_prop⟩

private lemma M_eff_spec_re_gt {k : ℕ} (hk : 3 ≤ k) :
    ∀ z ∈ spectrum ℂ ((M_eff (by omega) (N_tower k) (w_tower k)).map (algebraMap ℝ ℂ)),
      -(1 / ((k : ℝ) + 1)) < z.re := by
  intro z hz
  by_contra hle
  push_neg at hle
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hle
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hdet0 : (Matrix.scalar (Fin (3 * k)) z -
      (M_eff (by omega) (N_tower k) (w_tower k)).map (algebraMap ℝ ℂ)).det = 0 := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly] at hz
    exact hz
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨u, hu_ne, hu_eq⟩
  have hsys : ∀ i : Fin (3 * k),
      z * u i - ((M_eff (by omega) (N_tower k) (w_tower k)).map (algebraMap ℝ ℂ) *ᵥ u) i = 0 := by
    intro i
    have hi := congr_fun hu_eq i
    simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hi
  obtain ⟨_, _, _, _, _, _, _, _, _, _, htop, hzero⟩ := tower_const_rhs_elim hk hz_ne u hsys
  simp only [mul_zero, add_zero, zero_sub] at htop
  have hPne := (P_poly_halfplane_bound hk hle).2.2.1
  have ht0 : u ⟨0, by omega⟩ = 0 := by
    have hmul0 : (z * P_poly k z) * (-u ⟨0, by omega⟩) = 0 := htop
    have hneg0 := (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero hz_ne hPne)
    exact neg_eq_zero.mp hneg0
  exact hu_ne (hzero rfl ht0)

private def K_bound (k : ℕ) : ℕ := 400 ^ (26 * k)

private lemma T_tau_u6_tight {k : ℕ} (hk : 3 ≤ k)
    {B : ℝ} (hB_ge1 : (1 : ℝ) ≤ B)
    {z s : ℂ} (hs_leB : ‖s‖ ≤ B)
    (hz2_ge_400M : 400 * (M_val k : ℝ) ≤ ‖z‖ ^ 2)
    (ut : Fin (3 * k) → ℂ)
    (hu2 : z * ut ⟨2, by omega⟩ = 1)
    (hu1 : z * ut ⟨1, by omega⟩ = s + ut ⟨2, by omega⟩)
    (hu5 : z * ut ⟨5, by omega⟩ = 1 + (M_val k : ℂ) * ut ⟨1, by omega⟩)
    (hu3 : z * ut ⟨3, by omega⟩ = s + ut ⟨5, by omega⟩)
    (hu4 : z * ut ⟨4, by omega⟩ = s + (M_val k : ℂ) * ut ⟨1, by omega⟩ + ut ⟨5, by omega⟩)
    (hu7 : z * ut ⟨7, by omega⟩ = s + (((k * M_val k - 1) * 400 : ℕ) : ℂ) * ut ⟨3, by omega⟩ + 400 * ut ⟨4, by omega⟩)
    (huA2 : z * ut ⟨6, by omega⟩ = s + ut ⟨7, by omega⟩) :
    ‖ut ⟨6, by omega⟩‖ ≤ 20 * ((k : ℝ) + 1) ^ 3 * B := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hk1_2_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ hk1_ge1
  have hM1 : (1 : ℝ) ≤ (M_val k : ℝ) := by
    have h4 : (1 : ℝ) ≤ (400 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    simp [M_val]; linarith
  have h400_le_z2 : (400 : ℝ) ≤ ‖z‖ ^ 2 := by linarith
  have hz_ge1 : (1 : ℝ) ≤ ‖z‖ := by
    by_contra hlt; push_neg at hlt
    have hsq : ‖z‖ ^ 2 ≤ 1 := by
      rw [sq]; exact le_trans (mul_le_mul_of_nonneg_right (le_of_lt hlt) (norm_nonneg z)) (by linarith)
    linarith
  have hz_le_z2 : ‖z‖ ≤ ‖z‖ ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (norm_nonneg z) hz_ge1
  have hz2_ge1 : (1 : ℝ) ≤ ‖z‖ ^ 2 := one_le_pow₀ hz_ge1
  have hu2_1 : ‖ut ⟨2, by omega⟩‖ ≤ 1 := by
    have h := congr_arg norm hu2; rw [norm_mul, norm_one] at h
    have h1 := le_mul_of_one_le_left (norm_nonneg (ut ⟨2, by omega⟩)) hz_ge1
    linarith
  have hu1_1 : ‖ut ⟨1, by omega⟩‖ ≤ 2 * B := by
    have h := congr_arg norm hu1; rw [norm_mul] at h
    have hadd : ‖s + ut ⟨2, by omega⟩‖ ≤ B + 1 := le_trans (norm_add_le _ _) (by linarith)
    have h1 := le_mul_of_one_le_left (norm_nonneg (ut ⟨1, by omega⟩)) hz_ge1
    linarith
  have hM_div : (M_val k : ℝ) ≤ ‖z‖ ^ 2 / 400 := by linarith
  have hu5_z : ‖z‖ * ‖ut ⟨5, by omega⟩‖ ≤ 1 + (M_val k : ℝ) * (2 * B) := by
    have h := congr_arg norm hu5; rw [norm_mul] at h; rw [h]
    calc ‖(1 : ℂ) + (M_val k : ℂ) * ut ⟨1, by omega⟩‖
        ≤ ‖(1 : ℂ)‖ + ‖(M_val k : ℂ) * ut ⟨1, by omega⟩‖ := norm_add_le _ _
      _ = 1 + (M_val k : ℝ) * ‖ut ⟨1, by omega⟩‖ := by rw [norm_one, norm_mul, RCLike.norm_natCast]
      _ ≤ 1 + (M_val k : ℝ) * (2 * B) := by
          linarith [mul_le_mul_of_nonneg_left hu1_1 (Nat.cast_nonneg (α := ℝ) (M_val k))]
  have hu3_tight : ‖ut ⟨3, by omega⟩‖ ≤ 3 * B := by
    have h := congr_arg norm hu3; rw [norm_mul] at h
    have hle : ‖z‖ * ‖ut ⟨3, by omega⟩‖ ≤ ‖s‖ + ‖ut ⟨5, by omega⟩‖ :=
      le_trans (le_of_eq h) (norm_add_le _ _)
    have hmul : ‖z‖ ^ 2 * ‖ut ⟨3, by omega⟩‖ ≤ ‖z‖ * ‖s‖ + ‖z‖ * ‖ut ⟨5, by omega⟩‖ := by
      have hmul' := mul_le_mul_of_nonneg_left hle (norm_nonneg z)
      have hsq : ‖z‖ ^ 2 = ‖z‖ * ‖z‖ := sq _
      linarith
    have h1 : ‖z‖ * ‖s‖ ≤ ‖z‖ ^ 2 * B := mul_le_mul hz_le_z2 hs_leB (norm_nonneg s) (sq_nonneg _)
    have h2 : 1 + (M_val k : ℝ) * (2 * B) ≤ ‖z‖ ^ 2 * (2 * B) := by
      have ha : (1 : ℝ) ≤ ‖z‖ ^ 2 * B := le_trans hz2_ge1 (le_mul_of_one_le_right (sq_nonneg _) hB_ge1)
      have hb := mul_le_mul_of_nonneg_right hM_div (show (0 : ℝ) ≤ 2 * B by positivity)
      have hpos : (0 : ℝ) ≤ ‖z‖ ^ 2 * B := by positivity
      linarith
    have hstep : ‖z‖ ^ 2 * ‖ut ⟨3, by omega⟩‖ ≤ ‖z‖ ^ 2 * (3 * B) := by linarith
    exact le_of_mul_le_mul_left hstep (by positivity)
  have h400u4_tight : 400 * ‖ut ⟨4, by omega⟩‖ ≤ ‖z‖ ^ 2 * (5 * B) := by
    have h := congr_arg norm hu4; rw [norm_mul] at h
    have hle : ‖z‖ * ‖ut ⟨4, by omega⟩‖ ≤ ‖s‖ + (M_val k : ℝ) * ‖ut ⟨1, by omega⟩‖ + ‖ut ⟨5, by omega⟩‖ := by
      rw [h]
      calc _ ≤ ‖s + (M_val k : ℂ) * ut ⟨1, by omega⟩‖ + ‖ut ⟨5, by omega⟩‖ := norm_add_le _ _
        _ ≤ ‖s‖ + ‖(M_val k : ℂ) * ut ⟨1, by omega⟩‖ + ‖ut ⟨5, by omega⟩‖ := by
            linarith [norm_add_le s ((M_val k : ℂ) * ut ⟨1, by omega⟩)]
        _ = ‖s‖ + (M_val k : ℝ) * ‖ut ⟨1, by omega⟩‖ + ‖ut ⟨5, by omega⟩‖ := by rw [norm_mul, RCLike.norm_natCast]
    have hmul : ‖z‖ ^ 2 * ‖ut ⟨4, by omega⟩‖ ≤
        ‖z‖ * ‖s‖ + ‖z‖ * ((M_val k : ℝ) * (2 * B)) + (1 + (M_val k : ℝ) * (2 * B)) := by
      have hmul' := mul_le_mul_of_nonneg_left hle (norm_nonneg z)
      have hsq : ‖z‖ ^ 2 = ‖z‖ * ‖z‖ := sq _
      have hm1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hu1_1 (Nat.cast_nonneg (α := ℝ) (M_val k))) (norm_nonneg z)
      linarith
    have h1 : 400 * (‖z‖ ^ 2 * ‖ut ⟨4, by omega⟩‖) ≤ ‖z‖ ^ 2 * (‖z‖ ^ 2 * (5 * B)) := by
      have ha : 400 * (‖z‖ * ‖s‖) ≤ ‖z‖ ^ 2 * (‖z‖ ^ 2 * B) := by
        have h1' := mul_le_mul h400_le_z2 hz_le_z2 (norm_nonneg z) (sq_nonneg _)
        have h2' := mul_le_mul h1' hs_leB (norm_nonneg s) (by positivity)
        linarith
      have hb : 400 * (‖z‖ * ((M_val k : ℝ) * (2 * B))) ≤ ‖z‖ ^ 2 * (‖z‖ ^ 2 * (2 * B)) := by
        have h1' := mul_le_mul hz2_ge_400M hz_le_z2 (norm_nonneg z) (sq_nonneg _)
        have h2' := mul_le_mul_of_nonneg_right h1' (show (0 : ℝ) ≤ 2 * B by positivity)
        linarith
      have hc : 400 * (1 + (M_val k : ℝ) * (2 * B)) ≤ ‖z‖ ^ 2 * (‖z‖ ^ 2 * (2 * B)) := by
        have h1' : (400 : ℝ) ≤ ‖z‖ ^ 2 * B := le_trans h400_le_z2 (le_mul_of_one_le_right (sq_nonneg _) hB_ge1)
        have h2' := mul_le_mul_of_nonneg_right hz2_ge_400M (show (0 : ℝ) ≤ 2 * B by positivity)
        have h3' : ‖z‖ ^ 2 * (3 * B) ≤ ‖z‖ ^ 2 * (‖z‖ ^ 2 * (2 * B)) := by
          have h3_le : (3 : ℝ) * B ≤ ‖z‖ ^ 2 * (2 * B) := by
            have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ 2 * ‖z‖ ^ 2 by linarith) (show (0 : ℝ) ≤ B by positivity)
            linarith
          exact mul_le_mul_of_nonneg_left h3_le (sq_nonneg _)
        linarith
      linarith
    have hrew : 400 * (‖z‖ ^ 2 * ‖ut ⟨4, by omega⟩‖) = ‖z‖ ^ 2 * (400 * ‖ut ⟨4, by omega⟩‖) := by ring
    rw [hrew] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hrel6 : z ^ 2 * ut ⟨6, by omega⟩ =
      (z + 1) * s + (((k * M_val k - 1) * 400 : ℕ) : ℂ) * ut ⟨3, by omega⟩ + 400 * ut ⟨4, by omega⟩ := by
    linear_combination z * huA2 + hu7
  have hcoef_le : (((k * M_val k - 1) * 400 : ℕ) : ℝ) ≤ (k : ℝ) * ‖z‖ ^ 2 := by
    have hnat : (k * M_val k - 1) * 400 ≤ k * (400 * M_val k) := by
      have h1 : k * M_val k - 1 ≤ k * M_val k := Nat.sub_le _ _
      calc (k * M_val k - 1) * 400 ≤ (k * M_val k) * 400 := Nat.mul_le_mul_right 400 h1
        _ = k * (400 * M_val k) := by ring
    have hcast : (((k * M_val k - 1) * 400 : ℕ) : ℝ) ≤ (k : ℝ) * (400 * (M_val k : ℝ)) := by
      exact_mod_cast hnat
    exact le_trans hcast (mul_le_mul_of_nonneg_left hz2_ge_400M (Nat.cast_nonneg k))
  have hn6 : ‖z‖ ^ 2 * ‖ut ⟨6, by omega⟩‖ ≤ ‖z‖ ^ 2 * (20 * ((k : ℝ) + 1) ^ 3 * B) := by
    have h := congr_arg norm hrel6
    rw [norm_mul, norm_pow] at h; rw [h]
    have htri : ‖(z + 1) * s + (((k * M_val k - 1) * 400 : ℕ) : ℂ) * ut ⟨3, by omega⟩ + 400 * ut ⟨4, by omega⟩‖ ≤
        (‖z‖ + 1) * ‖s‖ + (((k * M_val k - 1) * 400 : ℕ) : ℝ) * ‖ut ⟨3, by omega⟩‖ + 400 * ‖ut ⟨4, by omega⟩‖ := by
      calc _ ≤ ‖(z + 1) * s + (((k * M_val k - 1) * 400 : ℕ) : ℂ) * ut ⟨3, by omega⟩‖ + ‖(400 : ℂ) * ut ⟨4, by omega⟩‖ :=
            norm_add_le _ _
        _ ≤ ‖(z + 1) * s‖ + ‖(((k * M_val k - 1) * 400 : ℕ) : ℂ) * ut ⟨3, by omega⟩‖ + 400 * ‖ut ⟨4, by omega⟩‖ := by
            rw [norm_mul, show ‖(400 : ℂ)‖ = 400 by norm_num]
            linarith [norm_add_le ((z + 1) * s) ((((k * M_val k - 1) * 400 : ℕ) : ℂ) * ut ⟨3, by omega⟩)]
        _ ≤ _ := by
            rw [norm_mul, norm_mul, RCLike.norm_natCast]
            have := norm_add_le z (1 : ℂ); rw [norm_one] at this
            linarith [mul_le_mul_of_nonneg_right this (norm_nonneg s)]
    have ha : (‖z‖ + 1) * ‖s‖ ≤ ‖z‖ ^ 2 * (2 * B) := by
      have := mul_le_mul (show ‖z‖ + 1 ≤ 2 * ‖z‖ ^ 2 by linarith) hs_leB (norm_nonneg s) (by positivity)
      linarith
    have hb : (((k * M_val k - 1) * 400 : ℕ) : ℝ) * ‖ut ⟨3, by omega⟩‖ ≤ ‖z‖ ^ 2 * (3 * (k : ℝ) * B) := by
      have h1 := mul_le_mul hcoef_le hu3_tight (norm_nonneg _) (by positivity)
      linarith
    have hcoef20 : 7 + 3 * (k : ℝ) ≤ 20 * ((k : ℝ) + 1) ^ 3 := by
      have hk1_le3 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 3 := by
        have := le_mul_of_one_le_right (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity) hk1_2_ge1
        have heq : ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 = ((k : ℝ) + 1) ^ 3 := by ring
        linarith
      linarith
    have hcomb := mul_le_mul_of_nonneg_left hcoef20 (show (0 : ℝ) ≤ ‖z‖ ^ 2 * B by positivity)
    linarith
  exact le_of_mul_le_mul_left hn6 (by positivity)

private lemma T_tau_ladder_A_bound {k : ℕ} (hk : 3 ≤ k)
    {S B : ℝ} (hS_ge1 : (1 : ℝ) ≤ S) (hB_ge1 : (1 : ℝ) ≤ B)
    {z s t : ℂ} (hz_norm_le : ‖z‖ ≤ 2 * S)
    (hs_leB : ‖s‖ ≤ B) (ht_le : ‖t‖ ≤ B)
    (ut : Fin (3 * k) → ℂ)
    (hu1_le : ‖ut ⟨1, by omega⟩‖ ≤ 2 * ((k : ℝ) + 1) ^ 2 * B)
    (hu2 : z * ut ⟨2, by omega⟩ = 1)
    (hu1 : z * ut ⟨1, by omega⟩ = s + ut ⟨2, by omega⟩)
    (hu5 : z * ut ⟨5, by omega⟩ = 1 + (M_val k : ℂ) * ut ⟨1, by omega⟩)
    (hu3 : z * ut ⟨3, by omega⟩ = s + ut ⟨5, by omega⟩)
    (hu4 : z * ut ⟨4, by omega⟩ = s + (M_val k : ℂ) * ut ⟨1, by omega⟩ + ut ⟨5, by omega⟩)
    (hu7 : z * ut ⟨7, by omega⟩ = s + (((k * M_val k - 1) * 400 : ℕ) : ℂ) * ut ⟨3, by omega⟩ + 400 * ut ⟨4, by omega⟩)
    (huA : ∀ (l : ℕ) (hl2 : 2 ≤ l) (hlk : l < k), z * ut ⟨3 * l, by omega⟩ = s + ut ⟨3 * l + 1, by omega⟩)
    (huB : ∀ (l : ℕ) (hl3 : 3 ≤ l) (hlk : l < k),
      z * ut ⟨3 * l + 1, by omega⟩ = s + (W_seq k (l - 2) : ℂ) *
        (ut ⟨3 * (l - 1), by omega⟩ + (((k - (l - 1) : ℕ) : ℂ) / ((l - 1 : ℕ) : ℂ)) * ut ⟨1, by omega⟩))
    (hu0 : (z + 1) * t - 1 = (W_seq k (k - 2) : ℂ) *
      (ut ⟨3 * (k - 1), by omega⟩ + (1 / ((k - 1 : ℕ) : ℂ)) * ut ⟨1, by omega⟩)) :
    ∀ (l : ℕ) (hl2 : 2 ≤ l) (hlk : l < k),
      ‖ut ⟨3 * l, by omega⟩‖ ≤ 40 * ((k : ℝ) + 1) ^ 4 * S * B := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hk1_2_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ hk1_ge1
  have hk1_3_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := one_le_pow₀ hk1_ge1
  have hSB_ge1 : (1 : ℝ) ≤ S * B := le_trans hS_ge1 (le_mul_of_one_le_right (by positivity) hB_ge1)
  have hstep_comb : (‖z‖ + 1) * ‖s‖ + (k : ℝ) * ‖ut ⟨1, by omega⟩‖ ≤ 6 * ((k : ℝ) + 1) ^ 3 * S * B := by
    have h1 : (‖z‖ + 1) * ‖s‖ ≤ (3 * S) * B := mul_le_mul (by linarith) hs_leB (norm_nonneg s) (by positivity)
    have h1' : (3 * S) * B ≤ 3 * ((k : ℝ) + 1) ^ 3 * S * B := by
      have := le_mul_of_one_le_right (show (0 : ℝ) ≤ 3 * S * B by positivity) hk1_3_ge1
      linarith
    have h2 : (k : ℝ) * ‖ut ⟨1, by omega⟩‖ ≤ ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1) ^ 2 * B) :=
      mul_le_mul (by linarith) hu1_le (norm_nonneg _) (by positivity)
    have h2' : ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1) ^ 2 * B) ≤ 2 * ((k : ℝ) + 1) ^ 3 * S * B := by
      have heq : ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1) ^ 2 * B) = 2 * ((k : ℝ) + 1) ^ 3 * B := by ring
      rw [heq]
      have := le_mul_of_one_le_right (show (0 : ℝ) ≤ 2 * ((k : ℝ) + 1) ^ 3 * B by positivity) hS_ge1
      linarith
    have hpos : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 3 * S * B := by positivity
    linarith
  have hdown_top : ‖ut ⟨3 * (k - 1), by omega⟩‖ ≤ 6 * ((k : ℝ) + 1) ^ 2 * S * B := by
    have hW_ge1 : (1 : ℝ) ≤ (W_seq k (k - 2) : ℝ) := by exact_mod_cast W_seq_pos hk le_rfl
    have hW_pos : (0 : ℝ) < (W_seq k (k - 2) : ℝ) := by linarith
    have hrew : (W_seq k (k - 2) : ℂ) * ut ⟨3 * (k - 1), by omega⟩ =
        ((z + 1) * t - 1) - (W_seq k (k - 2) : ℂ) * ((1 / ((k - 1 : ℕ) : ℂ)) * ut ⟨1, by omega⟩) := by
      linear_combination -hu0
    have h1 : (W_seq k (k - 2) : ℝ) * ‖ut ⟨3 * (k - 1), by omega⟩‖ ≤
        ((‖z‖ + 1) * ‖t‖ + 1) + (W_seq k (k - 2) : ℝ) * ‖ut ⟨1, by omega⟩‖ := by
      have h := congr_arg norm hrew
      rw [norm_mul, RCLike.norm_natCast] at h; rw [h]
      have ha : ‖(z + 1) * t - 1‖ ≤ (‖z‖ + 1) * ‖t‖ + 1 := by
        calc _ ≤ ‖(z + 1) * t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = ‖z + 1‖ * ‖t‖ + 1 := by rw [norm_mul, norm_one]
          _ ≤ (‖z‖ + 1) * ‖t‖ + 1 := by
              have := norm_add_le z (1 : ℂ); rw [norm_one] at this
              linarith [mul_le_mul_of_nonneg_right this (norm_nonneg t)]
      have hb : ‖(W_seq k (k - 2) : ℂ) * ((1 / ((k - 1 : ℕ) : ℂ)) * ut ⟨1, by omega⟩)‖ ≤
          (W_seq k (k - 2) : ℝ) * ‖ut ⟨1, by omega⟩‖ := by
        rw [norm_mul, norm_mul, RCLike.norm_natCast, norm_div, norm_one, RCLike.norm_natCast]
        have hinv : 1 / ((k - 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast (show 1 ≤ k - 1 by omega)
        have h1' := mul_le_mul_of_nonneg_right hinv (norm_nonneg (ut ⟨1, by omega⟩))
        rw [one_mul] at h1'
        exact mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)
      linarith [norm_sub_le ((z + 1) * t - 1) ((W_seq k (k - 2) : ℂ) * ((1 / ((k - 1 : ℕ) : ℂ)) * ut ⟨1, by omega⟩))]
    have hdiv : ‖ut ⟨3 * (k - 1), by omega⟩‖ ≤ ((‖z‖ + 1) * ‖t‖ + 1) + ‖ut ⟨1, by omega⟩‖ := by
      have hnn : 0 ≤ (‖z‖ + 1) * ‖t‖ + 1 := by positivity
      have hmul := le_mul_of_one_le_left hnn hW_ge1
      have hstep : (W_seq k (k - 2) : ℝ) * ‖ut ⟨3 * (k - 1), by omega⟩‖ ≤
          (W_seq k (k - 2) : ℝ) * (((‖z‖ + 1) * ‖t‖ + 1) + ‖ut ⟨1, by omega⟩‖) := by linarith
      exact le_of_mul_le_mul_left hstep hW_pos
    have ha : (‖z‖ + 1) * ‖t‖ ≤ 3 * ((k : ℝ) + 1) ^ 2 * S * B := by
      have h1' : (‖z‖ + 1) * ‖t‖ ≤ (3 * S) * B := mul_le_mul (by linarith) ht_le (norm_nonneg t) (by positivity)
      have h2' := le_mul_of_one_le_right (show (0 : ℝ) ≤ 3 * S * B by positivity) hk1_2_ge1
      linarith
    have hb : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 * S * B := by
      have := le_mul_of_one_le_right (show (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 by positivity) hSB_ge1
      linarith
    have hc : ‖ut ⟨1, by omega⟩‖ ≤ 2 * ((k : ℝ) + 1) ^ 2 * S * B := by
      have := le_mul_of_one_le_right (show (0 : ℝ) ≤ 2 * ((k : ℝ) + 1) ^ 2 * B by positivity) hS_ge1
      linarith
    linarith
  have hdown_step : ∀ (l : ℕ) (hl3 : 3 ≤ l) (hlk : l < k),
      ‖z‖ ^ 2 ≤ (W_seq k (l - 2) : ℝ) →
      ‖ut ⟨3 * (l - 1), by omega⟩‖ ≤
        ‖ut ⟨3 * l, by omega⟩‖ + 6 * ((k : ℝ) + 1) ^ 3 * S * B := by
    intro l hl3 hlk hW_ge_z2
    have hW_ge1 : (1 : ℝ) ≤ (W_seq k (l - 2) : ℝ) := by exact_mod_cast W_seq_pos hk (by omega)
    have hW_pos : (0 : ℝ) < (W_seq k (l - 2) : ℝ) := by linarith
    have hA := huA l (by omega) hlk
    have hB := huB l hl3 hlk
    have hrel : (W_seq k (l - 2) : ℂ) * ut ⟨3 * (l - 1), by omega⟩ =
        z ^ 2 * ut ⟨3 * l, by omega⟩ - (z + 1) * s -
        (W_seq k (l - 2) : ℂ) * ((((k - (l - 1) : ℕ) : ℂ) / ((l - 1 : ℕ) : ℂ)) * ut ⟨1, by omega⟩) := by
      linear_combination -z * hA - hB
    have hn : (W_seq k (l - 2) : ℝ) * ‖ut ⟨3 * (l - 1), by omega⟩‖ ≤
        ‖z‖ ^ 2 * ‖ut ⟨3 * l, by omega⟩‖ + (‖z‖ + 1) * ‖s‖ +
        (W_seq k (l - 2) : ℝ) * ((k : ℝ) * ‖ut ⟨1, by omega⟩‖) := by
      have h := congr_arg norm hrel
      rw [norm_mul, RCLike.norm_natCast] at h; rw [h]
      have h1 : ‖z ^ 2 * ut ⟨3 * l, by omega⟩ - (z + 1) * s‖ ≤ ‖z‖ ^ 2 * ‖ut ⟨3 * l, by omega⟩‖ + (‖z‖ + 1) * ‖s‖ := by
        calc _ ≤ ‖z ^ 2 * ut ⟨3 * l, by omega⟩‖ + ‖(z + 1) * s‖ := norm_sub_le _ _
          _ = ‖z‖ ^ 2 * ‖ut ⟨3 * l, by omega⟩‖ + ‖z + 1‖ * ‖s‖ := by rw [norm_mul, norm_pow, norm_mul]
          _ ≤ _ := by
              have := norm_add_le z (1 : ℂ); rw [norm_one] at this
              linarith [mul_le_mul_of_nonneg_right this (norm_nonneg s)]
      have h2 : ‖(W_seq k (l - 2) : ℂ) * ((((k - (l - 1) : ℕ) : ℂ) / ((l - 1 : ℕ) : ℂ)) * ut ⟨1, by omega⟩)‖ ≤
          (W_seq k (l - 2) : ℝ) * ((k : ℝ) * ‖ut ⟨1, by omega⟩‖) := by
        rw [norm_mul, norm_mul, RCLike.norm_natCast, norm_div, RCLike.norm_natCast, RCLike.norm_natCast]
        have hfrac : ((k - (l - 1) : ℕ) : ℝ) / ((l - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
          have h1' : ((k - (l - 1) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k (l - 1)
          have h2' : (1 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ l - 1 by omega)
          exact le_trans h1' (le_mul_of_one_le_right (Nat.cast_nonneg k) h2')
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)) (Nat.cast_nonneg _)
      linarith [norm_sub_le (z ^ 2 * ut ⟨3 * l, by omega⟩ - (z + 1) * s)
        ((W_seq k (l - 2) : ℂ) * ((((k - (l - 1) : ℕ) : ℂ) / ((l - 1 : ℕ) : ℂ)) * ut ⟨1, by omega⟩))]
    have hstep : (W_seq k (l - 2) : ℝ) * ‖ut ⟨3 * (l - 1), by omega⟩‖ ≤
        (W_seq k (l - 2) : ℝ) * (‖ut ⟨3 * l, by omega⟩‖ + ((‖z‖ + 1) * ‖s‖ + (k : ℝ) * ‖ut ⟨1, by omega⟩‖)) := by
      have hnn : 0 ≤ (‖z‖ + 1) * ‖s‖ := by positivity
      have hm1 := mul_le_mul_of_nonneg_right hW_ge_z2 (norm_nonneg (ut ⟨3 * l, by omega⟩))
      have hm2 := le_mul_of_one_le_left hnn hW_ge1
      linarith
    have hle := le_of_mul_le_mul_left hstep hW_pos
    linarith [hstep_comb]
  have hup_step : ∀ (l : ℕ) (hl3 : 3 ≤ l) (hlk : l < k),
      (W_seq k (l - 2) : ℝ) ≤ ‖z‖ ^ 2 → 1 ≤ ‖z‖ →
      ‖ut ⟨3 * l, by omega⟩‖ ≤
        ‖ut ⟨3 * (l - 1), by omega⟩‖ + 6 * ((k : ℝ) + 1) ^ 3 * S * B := by
    intro l hl3 hlk hW_le_z2 hz1
    have hA := huA l (by omega) hlk
    have hB := huB l hl3 hlk
    have hrel : z ^ 2 * ut ⟨3 * l, by omega⟩ =
        (z + 1) * s + (W_seq k (l - 2) : ℂ) *
          (ut ⟨3 * (l - 1), by omega⟩ + (((k - (l - 1) : ℕ) : ℂ) / ((l - 1 : ℕ) : ℂ)) * ut ⟨1, by omega⟩) := by
      linear_combination z * hA + hB
    have hz2_pos : 0 < ‖z‖ ^ 2 := by positivity
    have hn : ‖z‖ ^ 2 * ‖ut ⟨3 * l, by omega⟩‖ ≤
        (‖z‖ + 1) * ‖s‖ + (W_seq k (l - 2) : ℝ) * (‖ut ⟨3 * (l - 1), by omega⟩‖ + (k : ℝ) * ‖ut ⟨1, by omega⟩‖) := by
      have h := congr_arg norm hrel
      rw [norm_mul, norm_pow] at h; rw [h]
      have h1 : ‖(z + 1) * s‖ ≤ (‖z‖ + 1) * ‖s‖ := by
        rw [norm_mul]; have := norm_add_le z (1 : ℂ); rw [norm_one] at this
        linarith [mul_le_mul_of_nonneg_right this (norm_nonneg s)]
      have h2 : ‖(W_seq k (l - 2) : ℂ) *
          (ut ⟨3 * (l - 1), by omega⟩ + (((k - (l - 1) : ℕ) : ℂ) / ((l - 1 : ℕ) : ℂ)) * ut ⟨1, by omega⟩)‖ ≤
          (W_seq k (l - 2) : ℝ) * (‖ut ⟨3 * (l - 1), by omega⟩‖ + (k : ℝ) * ‖ut ⟨1, by omega⟩‖) := by
        rw [norm_mul, RCLike.norm_natCast]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc _ ≤ ‖ut ⟨3 * (l - 1), by omega⟩‖ + ‖(((k - (l - 1) : ℕ) : ℂ) / ((l - 1 : ℕ) : ℂ)) * ut ⟨1, by omega⟩‖ :=
              norm_add_le _ _
          _ = ‖ut ⟨3 * (l - 1), by omega⟩‖ + (((k - (l - 1) : ℕ) : ℝ) / ((l - 1 : ℕ) : ℝ)) * ‖ut ⟨1, by omega⟩‖ := by
              rw [norm_mul, norm_div, RCLike.norm_natCast, RCLike.norm_natCast]
          _ ≤ _ := by
              have hfrac : ((k - (l - 1) : ℕ) : ℝ) / ((l - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
                rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
                have h1' : ((k - (l - 1) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k (l - 1)
                have h2' : (1 : ℝ) ≤ ((l - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ l - 1 by omega)
                exact le_trans h1' (le_mul_of_one_le_right (Nat.cast_nonneg k) h2')
              linarith [mul_le_mul_of_nonneg_right hfrac (norm_nonneg (ut ⟨1, by omega⟩))]
      linarith [norm_add_le ((z + 1) * s)
        ((W_seq k (l - 2) : ℂ) * (ut ⟨3 * (l - 1), by omega⟩ + (((k - (l - 1) : ℕ) : ℂ) / ((l - 1 : ℕ) : ℂ)) * ut ⟨1, by omega⟩))]
    have hstep : ‖z‖ ^ 2 * ‖ut ⟨3 * l, by omega⟩‖ ≤
        ‖z‖ ^ 2 * (‖ut ⟨3 * (l - 1), by omega⟩‖ + ((‖z‖ + 1) * ‖s‖ + (k : ℝ) * ‖ut ⟨1, by omega⟩‖)) := by
      have hnn1 : 0 ≤ ‖ut ⟨3 * (l - 1), by omega⟩‖ + (k : ℝ) * ‖ut ⟨1, by omega⟩‖ := by positivity
      have hnn2 : 0 ≤ (‖z‖ + 1) * ‖s‖ := by positivity
      have hm1 := mul_le_mul_of_nonneg_right hW_le_z2 hnn1
      have hz2_ge1 : (1 : ℝ) ≤ ‖z‖ ^ 2 := one_le_pow₀ hz1
      have hm2 := le_mul_of_one_le_left hnn2 hz2_ge1
      linarith
    have hle := le_of_mul_le_mul_left hstep hz2_pos
    linarith [hstep_comb]
  have hdown_chain : ∀ (l0 : ℕ) (hl0 : 2 ≤ l0) (hl0k : l0 < k),
      (∀ (j : ℕ), l0 < j → j < k → ‖z‖ ^ 2 ≤ (W_seq k (j - 2) : ℝ)) →
      ‖ut ⟨3 * l0, by omega⟩‖ ≤ (((k - l0 : ℕ) : ℝ)) * (6 * ((k : ℝ) + 1) ^ 3 * S * B) := by
    intro l0 hl0 hl0k hWcond
    suffices hgen : ∀ d : ℕ, ∀ m : ℕ, (hm2 : 2 ≤ m) → (hmk : m < k) → m + d = k - 1 →
        (∀ j : ℕ, m < j → j < k → ‖z‖ ^ 2 ≤ (W_seq k (j - 2) : ℝ)) →
        ‖ut ⟨3 * m, by omega⟩‖ ≤ (((d + 1 : ℕ) : ℝ)) * (6 * ((k : ℝ) + 1) ^ 3 * S * B) by
      have h := hgen (k - 1 - l0) l0 hl0 hl0k (by omega) hWcond
      have hsub : k - 1 - l0 + 1 = k - l0 := by omega
      rwa [hsub] at h
    intro d
    induction d with
    | zero =>
      intro m hm2 hmk heq _
      have hm_eq : m = k - 1 := by omega
      subst hm_eq
      simp only [zero_add, Nat.cast_one, one_mul]
      have h23 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 3 := by
        rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hk1_ge1
      have hmul := mul_le_mul_of_nonneg_left h23 (show (0 : ℝ) ≤ 6 * S * B by positivity)
      linarith [hdown_top]
    | succ d ih =>
      intro m hm2 hmk heq hW
      have hstep1 := hdown_step (m + 1) (by omega) (by omega) (hW (m + 1) (by omega) (by omega))
      have hfin : (⟨3 * (m + 1 - 1), by omega⟩ : Fin (3 * k)) = ⟨3 * m, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin] at hstep1
      have hih := ih (m + 1) (by omega) (by omega) (by omega) (fun j hj1 hj2 => hW j (by omega) hj2)
      push_cast at hih ⊢
      linarith
  by_cases hW0 : ‖z‖ ^ 2 ≤ (W_seq k 0 : ℝ)
  · intro l hl2 hlk
    have hch := hdown_chain l hl2 hlk (fun j hj1 hj2 => by
      have hmono : W_seq k 0 ≤ W_seq k (j - 2) := W_seq_mono hk (Nat.zero_le _) (by omega)
      have hcast : (W_seq k 0 : ℝ) ≤ (W_seq k (j - 2) : ℝ) := by exact_mod_cast hmono
      linarith)
    have hkl : ((k - l : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show k - l ≤ k + 1 by omega)
    have hpos_rhs : 0 ≤ 6 * ((k : ℝ) + 1) ^ 3 * S * B := by positivity
    have h1 : ((k - l : ℕ) : ℝ) * (6 * ((k : ℝ) + 1) ^ 3 * S * B) ≤
        ((k : ℝ) + 1) * (6 * ((k : ℝ) + 1) ^ 3 * S * B) :=
      mul_le_mul_of_nonneg_right hkl hpos_rhs
    have heq : ((k : ℝ) + 1) * (6 * ((k : ℝ) + 1) ^ 3 * S * B) = 6 * ((k : ℝ) + 1) ^ 4 * S * B := by ring
    have hpos4 : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 * S * B := by positivity
    linarith
  · push_neg at hW0
    have hW0_eq : (W_seq k 0 : ℝ) = 400 * (M_val k : ℝ) := by
      simp only [W_seq, Nat.cast_mul, Nat.cast_ofNat]; ring
    have hz2_ge_400M : 400 * (M_val k : ℝ) ≤ ‖z‖ ^ 2 := by linarith
    have hM1 : (1 : ℝ) ≤ (M_val k : ℝ) := by
      have h4 : (1 : ℝ) ≤ (400 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      simp [M_val]; linarith
    have hz_ge1 : (1 : ℝ) ≤ ‖z‖ := by
      by_contra hlt; push_neg at hlt
      have hsq : ‖z‖ ^ 2 ≤ 1 := by
        rw [sq]; exact le_trans (mul_le_mul_of_nonneg_right (le_of_lt hlt) (norm_nonneg z)) (by linarith)
      linarith
    have hu6_le : ‖ut ⟨6, by omega⟩‖ ≤ 20 * ((k : ℝ) + 1) ^ 3 * B :=
      T_tau_u6_tight hk hB_ge1 hs_leB hz2_ge_400M ut hu2 hu1 hu5 hu3 hu4 hu7 (huA 2 le_rfl (by omega))
    intro l hl2 hlk
    by_cases hup_ok : ∀ (j : ℕ), 3 ≤ j → j ≤ l → (W_seq k (j - 2) : ℝ) ≤ ‖z‖ ^ 2
    · have hup_chain : ∀ (m : ℕ), (hm : 2 ≤ m) → (hml : m ≤ l) →
          ‖ut ⟨3 * m, by omega⟩‖ ≤ 20 * ((k : ℝ) + 1) ^ 3 * B + ((m - 2 : ℕ) : ℝ) * (6 * ((k : ℝ) + 1) ^ 3 * S * B) := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ m ih =>
          intro hm hml
          by_cases hm1 : m = 1
          · subst hm1; simp only [Nat.reduceAdd, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]; exact hu6_le
          · have hst := hup_step (m + 1) (by omega) (by omega) (hup_ok (m + 1) (by omega) hml) hz_ge1
            have hfin : (⟨3 * (m + 1 - 1), by omega⟩ : Fin (3 * k)) = ⟨3 * m, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin] at hst
            have hih := ih (by omega) (by omega)
            have hcast : ((m + 1 - 2 : ℕ) : ℝ) = ((m - 2 : ℕ) : ℝ) + 1 := by
              rw [show m + 1 - 2 = (m - 2) + 1 by omega, Nat.cast_add, Nat.cast_one]
            rw [hcast]; linarith
      have h := hup_chain l hl2 le_rfl
      have hl_le : ((l - 2 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show l - 2 ≤ k + 1 by omega)
      have hpos : 0 ≤ 6 * ((k : ℝ) + 1) ^ 3 * S * B := by positivity
      have h1 : ((l - 2 : ℕ) : ℝ) * (6 * ((k : ℝ) + 1) ^ 3 * S * B) ≤
          ((k : ℝ) + 1) * (6 * ((k : ℝ) + 1) ^ 3 * S * B) := mul_le_mul_of_nonneg_right hl_le hpos
      have heq1 : ((k : ℝ) + 1) * (6 * ((k : ℝ) + 1) ^ 3 * S * B) = 6 * ((k : ℝ) + 1) ^ 4 * S * B := by ring
      have h20 : 20 * ((k : ℝ) + 1) ^ 3 * B ≤ 20 * ((k : ℝ) + 1) ^ 4 * S * B := by
        have h34 : ((k : ℝ) + 1) ^ 3 ≤ ((k : ℝ) + 1) ^ 4 := by
          rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hk1_ge1
        have ha := mul_le_mul_of_nonneg_left h34 (show (0 : ℝ) ≤ 20 * B by positivity)
        have hb := le_mul_of_one_le_right (show (0 : ℝ) ≤ 20 * ((k : ℝ) + 1) ^ 4 * B by positivity) hS_ge1
        linarith
      have hpos4 : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 * S * B := by positivity
      linarith
    · push_neg at hup_ok
      rcases hup_ok with ⟨j0, hj0_3, hj0_le, hj0_gt⟩
      have hch := hdown_chain l hl2 hlk (fun j hj1 hj2 => by
        have hmono : W_seq k (j0 - 2) ≤ W_seq k (j - 2) := W_seq_mono hk (by omega) (by omega)
        have hcast : (W_seq k (j0 - 2) : ℝ) ≤ (W_seq k (j - 2) : ℝ) := by exact_mod_cast hmono
        linarith)
      have hkl : ((k - l : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show k - l ≤ k + 1 by omega)
      have hpos : 0 ≤ 6 * ((k : ℝ) + 1) ^ 3 * S * B := by positivity
      have h1 : ((k - l : ℕ) : ℝ) * (6 * ((k : ℝ) + 1) ^ 3 * S * B) ≤
          ((k : ℝ) + 1) * (6 * ((k : ℝ) + 1) ^ 3 * S * B) := mul_le_mul_of_nonneg_right hkl hpos
      have heq1 : ((k : ℝ) + 1) * (6 * ((k : ℝ) + 1) ^ 3 * S * B) = 6 * ((k : ℝ) + 1) ^ 4 * S * B := by ring
      have hpos4 : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 * S * B := by positivity
      linarith

private lemma T_tau_small_z_all_bound {k : ℕ} (hk : 3 ≤ k)
    {S B : ℝ} (hS_ge1 : (1 : ℝ) ≤ S) (hM_le_S : (M_val k : ℝ) ≤ S) (hB_ge1 : (1 : ℝ) ≤ B)
    {z s t : ℂ} (hz_norm_le : ‖z‖ ≤ 2 * S) (hz_inv_le : ‖z‖⁻¹ ≤ (k : ℝ) + 1) (hz_ne : z ≠ 0)
    (hs_leB : ‖s‖ ≤ B) (ht_le : ‖t‖ ≤ B)
    (ut : Fin (3 * k) → ℂ) (ht_eq : ut ⟨0, by omega⟩ = t)
    (hu2 : z * ut ⟨2, by omega⟩ = 1)
    (hu1 : z * ut ⟨1, by omega⟩ = s + ut ⟨2, by omega⟩)
    (huP : ∀ (l : ℕ) (hl2 : 2 ≤ l) (hlk : l < k), ut ⟨3 * l + 2, by omega⟩ = ut ⟨1, by omega⟩)
    (hu5 : z * ut ⟨5, by omega⟩ = 1 + (M_val k : ℂ) * ut ⟨1, by omega⟩)
    (hu3 : z * ut ⟨3, by omega⟩ = s + ut ⟨5, by omega⟩)
    (hu4 : z * ut ⟨4, by omega⟩ = s + (M_val k : ℂ) * ut ⟨1, by omega⟩ + ut ⟨5, by omega⟩)
    (hu7 : z * ut ⟨7, by omega⟩ = s + (((k * M_val k - 1) * 400 : ℕ) : ℂ) * ut ⟨3, by omega⟩ + 400 * ut ⟨4, by omega⟩)
    (huA : ∀ (l : ℕ) (hl2 : 2 ≤ l) (hlk : l < k), z * ut ⟨3 * l, by omega⟩ = s + ut ⟨3 * l + 1, by omega⟩)
    (huB : ∀ (l : ℕ) (hl3 : 3 ≤ l) (hlk : l < k),
      z * ut ⟨3 * l + 1, by omega⟩ = s + (W_seq k (l - 2) : ℂ) *
        (ut ⟨3 * (l - 1), by omega⟩ + (((k - (l - 1) : ℕ) : ℂ) / ((l - 1 : ℕ) : ℂ)) * ut ⟨1, by omega⟩))
    (hu0 : (z + 1) * t - 1 = (W_seq k (k - 2) : ℂ) *
      (ut ⟨3 * (k - 1), by omega⟩ + (1 / ((k - 1 : ℕ) : ℂ)) * ut ⟨1, by omega⟩)) :
    ∀ i : Fin (3 * k), ‖ut i‖ ≤ 100 * ((k : ℝ) + 1) ^ 4 * S ^ 2 * B := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hk1_2_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ hk1_ge1
  have hk1_3_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 3 := one_le_pow₀ hk1_ge1
  have hk1_4_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := one_le_pow₀ hk1_ge1
  have hdiv_z : ∀ x y : ℂ, z * x = y → ‖x‖ ≤ ((k : ℝ) + 1) * ‖y‖ := by
    intro x y hxy
    have hn : ‖z‖ * ‖x‖ = ‖y‖ := by rw [← norm_mul, hxy]
    calc ‖x‖ = ‖z‖⁻¹ * (‖z‖ * ‖x‖) := by rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne), one_mul]
      _ = ‖z‖⁻¹ * ‖y‖ := by rw [hn]
      _ ≤ ((k : ℝ) + 1) * ‖y‖ := mul_le_mul_of_nonneg_right hz_inv_le (norm_nonneg y)
  have hu2_le : ‖ut ⟨2, by omega⟩‖ ≤ (k : ℝ) + 1 := by
    have h := hdiv_z _ _ hu2; rw [norm_one, mul_one] at h; exact h
  have hu1_le : ‖ut ⟨1, by omega⟩‖ ≤ 2 * ((k : ℝ) + 1) ^ 2 * B := by
    have h := hdiv_z _ _ hu1
    have hadd : ‖s + ut ⟨2, by omega⟩‖ ≤ B + ((k : ℝ) + 1) :=
      le_trans (norm_add_le _ _) (by linarith)
    have hstep : ‖ut ⟨1, by omega⟩‖ ≤ ((k : ℝ) + 1) * (B + ((k : ℝ) + 1)) :=
      le_trans h (mul_le_mul_of_nonneg_left hadd (by positivity))
    have ha : ((k : ℝ) + 1) * B ≤ ((k : ℝ) + 1) ^ 2 * B :=
      mul_le_mul_of_nonneg_right (by rw [sq]; exact le_mul_of_one_le_right (by positivity) hk1_ge1) (by positivity)
    have hb : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 * B := le_mul_of_one_le_right (sq_nonneg _) hB_ge1
    have hmul : ((k : ℝ) + 1) * (B + ((k : ℝ) + 1)) = ((k : ℝ) + 1) * B + ((k : ℝ) + 1) ^ 2 := by ring
    linarith
  have hu5_le : ‖ut ⟨5, by omega⟩‖ ≤ 4 * ((k : ℝ) + 1) ^ 3 * S * B := by
    have h := hdiv_z _ _ hu5
    have hadd : ‖(1 : ℂ) + (M_val k : ℂ) * ut ⟨1, by omega⟩‖ ≤ 1 + (M_val k : ℝ) * (2 * ((k : ℝ) + 1) ^ 2 * B) := by
      calc _ ≤ ‖(1 : ℂ)‖ + ‖(M_val k : ℂ) * ut ⟨1, by omega⟩‖ := norm_add_le _ _
        _ = 1 + (M_val k : ℝ) * ‖ut ⟨1, by omega⟩‖ := by rw [norm_one, norm_mul, RCLike.norm_natCast]
        _ ≤ 1 + (M_val k : ℝ) * (2 * ((k : ℝ) + 1) ^ 2 * B) := by
            linarith [mul_le_mul_of_nonneg_left hu1_le (Nat.cast_nonneg (α := ℝ) (M_val k))]
    have hstep : ‖ut ⟨5, by omega⟩‖ ≤ ((k : ℝ) + 1) * (1 + S * (2 * ((k : ℝ) + 1) ^ 2 * B)) := by
      refine le_trans h (mul_le_mul_of_nonneg_left (le_trans hadd ?_) (by positivity))
      have : (M_val k : ℝ) * (2 * ((k : ℝ) + 1) ^ 2 * B) ≤ S * (2 * ((k : ℝ) + 1) ^ 2 * B) :=
        mul_le_mul_of_nonneg_right hM_le_S (by positivity)
      linarith
    have h1le : (1 : ℝ) ≤ S * (2 * ((k : ℝ) + 1) ^ 2 * B) := by
      have h2k : (1 : ℝ) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by linarith
      have h2kB : (1 : ℝ) ≤ 2 * ((k : ℝ) + 1) ^ 2 * B := le_trans h2k (le_mul_of_one_le_right (by positivity) hB_ge1)
      exact le_trans h2kB (le_mul_of_one_le_left (by positivity) hS_ge1)
    have hmul2 : ((k : ℝ) + 1) * (1 + S * (2 * ((k : ℝ) + 1) ^ 2 * B)) ≤ 4 * ((k : ℝ) + 1) ^ 3 * S * B := by
      have : 1 + S * (2 * ((k : ℝ) + 1) ^ 2 * B) ≤ 4 * ((k : ℝ) + 1) ^ 2 * S * B := by linarith
      calc ((k : ℝ) + 1) * (1 + S * (2 * ((k : ℝ) + 1) ^ 2 * B))
          ≤ ((k : ℝ) + 1) * (4 * ((k : ℝ) + 1) ^ 2 * S * B) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = 4 * ((k : ℝ) + 1) ^ 3 * S * B := by ring
    linarith
  have hu3_le : ‖ut ⟨3, by omega⟩‖ ≤ 5 * ((k : ℝ) + 1) ^ 4 * S * B := by
    have h := hdiv_z _ _ hu3
    have hadd : ‖s + ut ⟨5, by omega⟩‖ ≤ B + 4 * ((k : ℝ) + 1) ^ 3 * S * B :=
      le_trans (norm_add_le _ _) (by linarith)
    have hstep : ‖ut ⟨3, by omega⟩‖ ≤ ((k : ℝ) + 1) * (B + 4 * ((k : ℝ) + 1) ^ 3 * S * B) :=
      le_trans h (mul_le_mul_of_nonneg_left hadd (by positivity))
    have hBle : B ≤ ((k : ℝ) + 1) ^ 3 * S * B :=
      le_mul_of_one_le_left (by positivity) (le_trans hk1_3_ge1 (le_mul_of_one_le_right (by positivity) hS_ge1))
    have hmul : ((k : ℝ) + 1) * (B + 4 * ((k : ℝ) + 1) ^ 3 * S * B) ≤ 5 * ((k : ℝ) + 1) ^ 4 * S * B := by
      calc ((k : ℝ) + 1) * (B + 4 * ((k : ℝ) + 1) ^ 3 * S * B)
          ≤ ((k : ℝ) + 1) * (5 * ((k : ℝ) + 1) ^ 3 * S * B) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 5 * ((k : ℝ) + 1) ^ 4 * S * B := by ring
    linarith
  have hu4_le : ‖ut ⟨4, by omega⟩‖ ≤ 7 * ((k : ℝ) + 1) ^ 4 * S * B := by
    have h := hdiv_z _ _ hu4
    have hadd : ‖s + (M_val k : ℂ) * ut ⟨1, by omega⟩ + ut ⟨5, by omega⟩‖ ≤
        B + S * (2 * ((k : ℝ) + 1) ^ 2 * B) + 4 * ((k : ℝ) + 1) ^ 3 * S * B := by
      calc _ ≤ ‖s + (M_val k : ℂ) * ut ⟨1, by omega⟩‖ + ‖ut ⟨5, by omega⟩‖ := norm_add_le _ _
        _ ≤ ‖s‖ + ‖(M_val k : ℂ) * ut ⟨1, by omega⟩‖ + ‖ut ⟨5, by omega⟩‖ := by
            linarith [norm_add_le s ((M_val k : ℂ) * ut ⟨1, by omega⟩)]
        _ = ‖s‖ + (M_val k : ℝ) * ‖ut ⟨1, by omega⟩‖ + ‖ut ⟨5, by omega⟩‖ := by rw [norm_mul, RCLike.norm_natCast]
        _ ≤ _ := by
            have h1' : (M_val k : ℝ) * ‖ut ⟨1, by omega⟩‖ ≤ S * (2 * ((k : ℝ) + 1) ^ 2 * B) :=
              mul_le_mul hM_le_S hu1_le (norm_nonneg _) (by positivity)
            linarith
    have hstep : ‖ut ⟨4, by omega⟩‖ ≤ ((k : ℝ) + 1) * (B + S * (2 * ((k : ℝ) + 1) ^ 2 * B) + 4 * ((k : ℝ) + 1) ^ 3 * S * B) :=
      le_trans h (mul_le_mul_of_nonneg_left hadd (by positivity))
    have hBle : B ≤ ((k : ℝ) + 1) ^ 3 * S * B :=
      le_mul_of_one_le_left (by positivity) (le_trans hk1_3_ge1 (le_mul_of_one_le_right (by positivity) hS_ge1))
    have h2le : S * (2 * ((k : ℝ) + 1) ^ 2 * B) ≤ 2 * ((k : ℝ) + 1) ^ 3 * S * B := by
      have h1 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 3 := by
        rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hk1_ge1
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * S * B by positivity)
      linarith
    have hmul : ((k : ℝ) + 1) * (B + S * (2 * ((k : ℝ) + 1) ^ 2 * B) + 4 * ((k : ℝ) + 1) ^ 3 * S * B) ≤ 7 * ((k : ℝ) + 1) ^ 4 * S * B := by
      calc ((k : ℝ) + 1) * (B + S * (2 * ((k : ℝ) + 1) ^ 2 * B) + 4 * ((k : ℝ) + 1) ^ 3 * S * B)
          ≤ ((k : ℝ) + 1) * (7 * ((k : ℝ) + 1) ^ 3 * S * B) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 7 * ((k : ℝ) + 1) ^ 4 * S * B := by ring
    linarith
  have huA_all := T_tau_ladder_A_bound hk hS_ge1 hB_ge1 hz_norm_le hs_leB ht_le ut
    hu1_le hu2 hu1 hu5 hu3 hu4 hu7 huA huB hu0
  obtain ⟨U, hU_eq⟩ : ∃ U : ℝ, U = ((k : ℝ) + 1) ^ 4 * S ^ 2 * B := ⟨_, rfl⟩
  have hU_nn : 0 ≤ U := by rw [hU_eq]; positivity
  have hS2_ge1 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS_ge1
  have hS_le_S2 : S ≤ S ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by positivity) hS_ge1
  have hB_U : B ≤ U := by
    have h1 := le_mul_of_one_le_left (show (0 : ℝ) ≤ B by positivity) hk1_4_ge1
    have h2 := le_mul_of_one_le_right (show (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 * B by positivity) hS2_ge1
    rw [hU_eq]; linarith
  have hk1_U : (k : ℝ) + 1 ≤ U := by
    have hk14 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 4 := by
      have := le_mul_of_one_le_right (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity) hk1_3_ge1
      have heq : ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 3 = ((k : ℝ) + 1) ^ 4 := by ring
      linarith
    have h1 := le_mul_of_one_le_right (show (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 by positivity) hS2_ge1
    have h2 := le_mul_of_one_le_right (show (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 * S ^ 2 by positivity) hB_ge1
    rw [hU_eq]; linarith
  have hk2B_U : ((k : ℝ) + 1) ^ 2 * B ≤ U := by
    have hk24 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 4 := by
      have := le_mul_of_one_le_right (sq_nonneg ((k : ℝ) + 1)) hk1_2_ge1
      have heq : ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 2 = ((k : ℝ) + 1) ^ 4 := by ring
      linarith
    have h1 := mul_le_mul_of_nonneg_right hk24 (show (0 : ℝ) ≤ B by positivity)
    have h2 := le_mul_of_one_le_right (show (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 * B by positivity) hS2_ge1
    rw [hU_eq]; linarith
  have hk3SB_U : ((k : ℝ) + 1) ^ 3 * S * B ≤ U := by
    have hk34 : ((k : ℝ) + 1) ^ 3 ≤ ((k : ℝ) + 1) ^ 4 := by
      rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hk1_ge1
    have h1 := mul_le_mul hk34 hS_le_S2 (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ B by positivity)
    rw [hU_eq]; linarith
  have hk4SB_U : ((k : ℝ) + 1) ^ 4 * S * B ≤ U := by
    have h1 := mul_le_mul_of_nonneg_left hS_le_S2 (show (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ B by positivity)
    rw [hU_eq]; linarith
  intro i
  rw [show 100 * ((k : ℝ) + 1) ^ 4 * S ^ 2 * B = 100 * U by rw [hU_eq]; ring]
  by_cases h6 : i.val < 6
  · have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
    rcases this with h | h | h | h | h | h
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h; rw [hi, ht_eq]; linarith [ht_le]
    · have hi : i = ⟨1, by omega⟩ := Fin.ext h; rw [hi]; linarith [hu1_le]
    · have hi : i = ⟨2, by omega⟩ := Fin.ext h; rw [hi]; linarith [hu2_le]
    · have hi : i = ⟨3, by omega⟩ := Fin.ext h; rw [hi]; linarith [hu3_le]
    · have hi : i = ⟨4, by omega⟩ := Fin.ext h; rw [hi]; linarith [hu4_le]
    · have hi : i = ⟨5, by omega⟩ := Fin.ext h; rw [hi]; linarith [hu5_le]
  · set l := i.val / 3
    have hl2 : 2 ≤ l := by omega
    have hlk : l < k := by omega
    have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    rcases hmod with hm0 | hm1 | hm2
    · have hi : i = ⟨3 * l, by omega⟩ := (by apply Fin.ext; dsimp only; omega)
      rw [hi]; have := huA_all l hl2 hlk; linarith
    · have hi : i = ⟨3 * l + 1, by omega⟩ := (by apply Fin.ext; dsimp only; omega)
      rw [hi]
      have hA := huA l hl2 hlk
      have hrel : ut ⟨3 * l + 1, by omega⟩ = z * ut ⟨3 * l, by omega⟩ - s := by linear_combination -hA
      rw [hrel]
      have hle : ‖z * ut ⟨3 * l, by omega⟩ - s‖ ≤ ‖z‖ * ‖ut ⟨3 * l, by omega⟩‖ + ‖s‖ := by
        calc _ ≤ ‖z * ut ⟨3 * l, by omega⟩‖ + ‖s‖ := norm_sub_le _ _
          _ = ‖z‖ * ‖ut ⟨3 * l, by omega⟩‖ + ‖s‖ := by rw [norm_mul]
      have hA_le := huA_all l hl2 hlk
      have hmul_le : ‖z‖ * ‖ut ⟨3 * l, by omega⟩‖ ≤ (2 * S) * (40 * ((k : ℝ) + 1) ^ 4 * S * B) :=
        mul_le_mul hz_norm_le hA_le (norm_nonneg _) (by positivity)
      have h80 : (2 * S) * (40 * ((k : ℝ) + 1) ^ 4 * S * B) = 80 * U := by rw [hU_eq]; ring
      linarith
    · have hi : i = ⟨3 * l + 2, by omega⟩ := (by apply Fin.ext; dsimp only; omega)
      rw [hi, huP l hl2 hlk]; linarith [hu1_le]

private lemma T_tau_no_vertical_eig {k K : ℕ} (hk : 3 ≤ k) (hK : K_bound k ≤ K)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / (K : ℝ))
    {z : ℂ} (hz_spec : z ∈ spectrum ℂ ((T_tau (by omega) (N_tower k) (w_tower k) τ).map (algebraMap ℝ ℂ))) :
    z.re ≠ -(1 / ((k : ℝ) + 1)) := by
  intro hz_re
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have : 0 < K_bound k := by unfold K_bound; positivity
    exact_mod_cast lt_of_lt_of_le this hK
  -- If τ = 0, T_tau 0 = M_eff, contradicting M_eff_spec_re_gt:
  by_cases hτ_eq0 : τ = 0
  · subst hτ_eq0
    have hT0 : T_tau (by omega) (N_tower k) (w_tower k) 0 = M_eff (by omega) (N_tower k) (w_tower k) := by
      simp [T_tau]
    rw [hT0] at hz_spec
    linarith [M_eff_spec_re_gt hk z hz_spec]
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ_eq0)
  set S : ℝ := ∑ j : Fin (3 * k), (w_tower k j : ℝ)
  have hS_le_400 : S ≤ (400 : ℝ) ^ (3 * k) := by
    have h := sum_w_tower_le hk
    have hcast : (∑ j : Fin (3 * k), (w_tower k j : ℝ)) = ((∑ j : Fin (3 * k), w_tower k j : ℕ) : ℝ) := by
      push_cast; rfl
    rw [show S = ∑ j : Fin (3 * k), (w_tower k j : ℝ) from rfl, hcast]
    exact_mod_cast h
  have hS_ge1 : (1 : ℝ) ≤ S := by
    have h0 : (w_tower k ⟨0, by omega⟩ : ℝ) ≤ S :=
      Finset.single_le_sum (f := fun j : Fin (3 * k) => (w_tower k j : ℝ))
        (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ (⟨0, by omega⟩ : Fin (3 * k)))
    have hw0 : (w_tower k ⟨0, by omega⟩ : ℝ) = 1 := by simp [w_tower]
    linarith
  have hM_le_S : (M_val k : ℝ) ≤ S := by
    have h1 : (w_tower k ⟨1, by omega⟩ : ℝ) ≤ S :=
      Finset.single_le_sum (f := fun j : Fin (3 * k) => (w_tower k j : ℝ))
        (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ (⟨1, by omega⟩ : Fin (3 * k)))
    have hw1 : (w_tower k ⟨1, by omega⟩ : ℝ) = (M_val k : ℝ) := by simp [w_tower]
    linarith
  -- Extract eigenvector u ≠ 0 for T_tau τ *ᵥ u = z • u:
  have hdet0 : (Matrix.scalar (Fin (3 * k)) z -
      (T_tau (by omega) (N_tower k) (w_tower k) τ).map (algebraMap ℝ ℂ)).det = 0 := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly] at hz_spec
    exact hz_spec
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨u, hu_ne, hu_eq⟩
  have hTu : (T_tau (by omega) (N_tower k) (w_tower k) τ).map (algebraMap ℝ ℂ) *ᵥ u = z • u := by
    ext i
    have hi := congr_fun hu_eq i
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, Matrix.scalar_apply,
      Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination -hi
  -- Multiply on left by (1 + τ • Jw) to get M_eff *ᵥ u = z • u + (τ * z * ∑ w_j u_j) • 1:
  have hden_ne : 1 + τ * S ≠ 0 := by positivity
  let Jw : Matrix (Fin (3 * k)) (Fin (3 * k)) ℝ := Matrix.of (fun _ j => (w_tower k j : ℝ))
  have hinv_left : (1 + τ • Jw) * (1 - (τ / (1 + τ * S)) • Jw) = 1 := by
    have hJw2 : Jw * Jw = S • Jw := by
      ext i j; simp [Jw, S, Matrix.mul_apply, Finset.sum_mul]
    simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one, mul_smul_comm,
      smul_mul_assoc, smul_smul, hJw2]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    have h0 : τ - τ / (1 + τ * S) - τ * (τ / (1 + τ * S)) * S = 0 := by field_simp [hden_ne]; ring
    linear_combination Jw i j * h0
  have hM_eq_lin : (M_eff (by omega) (N_tower k) (w_tower k)).map (algebraMap ℝ ℂ) *ᵥ u =
      ((1 + τ • Jw).map (algebraMap ℝ ℂ)) *ᵥ (z • u) := by
    have hmul : (1 + τ • Jw) * T_tau (by omega) (N_tower k) (w_tower k) τ =
        M_eff (by omega) (N_tower k) (w_tower k) := by
      unfold T_tau
      rw [← Matrix.mul_assoc, hinv_left, one_mul]
    rw [← hTu, Matrix.mulVec_mulVec, ← Matrix.map_mul, hmul]
  set α : ℂ := -(τ : ℂ) * z * (∑ j : Fin (3 * k), (w_tower k j : ℂ) * u j)
  have hlin_row : ∀ i : Fin (3 * k),
      z * u i - ((M_eff (by omega) (N_tower k) (w_tower k)).map (algebraMap ℝ ℂ) *ᵥ u) i = α := by
    intro i
    have hi := congr_fun hM_eq_lin i
    have hrhs : (((1 + τ • Jw).map (algebraMap ℝ ℂ)) *ᵥ (z • u)) i =
        z * u i + (τ : ℂ) * z * (∑ j : Fin (3 * k), (w_tower k j : ℂ) * u j) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Matrix.add_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Jw, Matrix.of_apply, Pi.smul_apply]
      have hterm : ∀ j : Fin (3 * k),
          (((if i = j then (1 : ℝ) else 0) + τ * (w_tower k j : ℝ) : ℝ) : ℂ) * (z * u j) =
          (if i = j then z * u j else 0) + (τ : ℂ) * z * ((w_tower k j : ℂ) * u j) := by
        intro j; by_cases hij : i = j <;> simp [hij] <;> ring
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    rw [hrhs] at hi
    dsimp only [α]; linear_combination -hi
  -- If α = 0, then z ∈ spectrum M_eff, contradicting M_eff_spec_re_gt!
  by_cases hα0 : α = 0
  · have hM_eig : (Matrix.scalar (Fin (3 * k)) z -
        (M_eff (by omega) (N_tower k) (w_tower k)).map (algebraMap ℝ ℂ)) *ᵥ u = 0 := by
      ext i
      have hi := hlin_row i; rw [hα0] at hi
      simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hi
    have hdetM : (Matrix.scalar (Fin (3 * k)) z -
        (M_eff (by omega) (N_tower k) (w_tower k)).map (algebraMap ℝ ℂ)).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu_ne, hM_eig⟩
    have hzM : z ∈ spectrum ℂ ((M_eff (by omega) (N_tower k) (w_tower k)).map (algebraMap ℝ ℂ)) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
      exact hdetM
    linarith [M_eff_spec_re_gt hk z hzM]
  -- Rescale ũ = α⁻¹ • u so (z I - M_eff) ũ = 1 and ‖z * ∑ w_j ũ_j‖ = 1 / τ ≥ K:
  let ut : Fin (3 * k) → ℂ := α⁻¹ • u
  have hut_sys : ∀ i : Fin (3 * k),
      z * ut i - ((M_eff (by omega) (N_tower k) (w_tower k)).map (algebraMap ℝ ℂ) *ᵥ ut) i = 1 := by
    intro i
    have hi := hlin_row i
    simp only [ut, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]
    calc z * (α⁻¹ * u i) - α⁻¹ * ((M_eff (by omega) (N_tower k) (w_tower k)).map (algebraMap ℝ ℂ) *ᵥ u) i
        = α⁻¹ * (z * u i - ((M_eff (by omega) (N_tower k) (w_tower k)).map (algebraMap ℝ ℂ) *ᵥ u) i) := by ring
      _ = α⁻¹ * α := by rw [hi]
      _ = 1 := inv_mul_cancel₀ hα0
  have hsum_norm : (K : ℝ) ≤ ‖z * (∑ j : Fin (3 * k), (w_tower k j : ℂ) * ut j)‖ := by
    have heq : -(τ : ℂ) * (z * (∑ j : Fin (3 * k), (w_tower k j : ℂ) * ut j)) = 1 := by
      simp only [ut, Pi.smul_apply, smul_eq_mul]
      have hpull : ∑ j : Fin (3 * k), (w_tower k j : ℂ) * (α⁻¹ * u j) =
          α⁻¹ * ∑ j : Fin (3 * k), (w_tower k j : ℂ) * u j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpull]
      calc -(τ : ℂ) * (z * (α⁻¹ * ∑ j : Fin (3 * k), (w_tower k j : ℂ) * u j))
          = α⁻¹ * (-(τ : ℂ) * z * ∑ j : Fin (3 * k), (w_tower k j : ℂ) * u j) := by ring
        _ = α⁻¹ * α := rfl
        _ = 1 := inv_mul_cancel₀ hα0
    have hnorm1 : τ * ‖z * (∑ j : Fin (3 * k), (w_tower k j : ℂ) * ut j)‖ = 1 := by
      have h := congr_arg norm heq
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hτ_pos), norm_one] at h
      exact h
    have hτK : τ * (K : ℝ) ≤ 1 := (le_div_iff₀ hK_pos).mp hτ1
    nlinarith
  have hK_ge : (400 : ℝ) ^ (26 * k) ≤ (K : ℝ) := by exact_mod_cast hK
  -- Split into ‖z‖ ≥ 2 * S vs ‖z‖ ≤ 2 * S:
  by_cases hz_big : 2 * S ≤ ‖z‖
  · -- Row-sum bound: ‖z * ∑ w_j ut_j‖ ≤ 2 * S < 400^(26*k):
    have hne_fin : (Finset.univ : Finset (Fin (3 * k))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rcases Finset.exists_max_image Finset.univ (fun i : Fin (3 * k) => ‖ut i‖) hne_fin with ⟨i0, _, hi0_max⟩
    have hrow_bnd : ‖((M_eff (by omega) (N_tower k) (w_tower k)).map (algebraMap ℝ ℂ) *ᵥ ut) i0‖ ≤ S * ‖ut i0‖ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, M_eff,
        Matrix.mul_diagonal, Matrix.sub_apply, Matrix.of_apply]
      calc ‖∑ j : Fin (3 * k), (((N_tower k i0 j - if j = ⟨0, by omega⟩ then 1 else 0) * (w_tower k j : ℝ) : ℝ) : ℂ) * ut j‖
          ≤ ∑ j : Fin (3 * k), ‖(((N_tower k i0 j - if j = ⟨0, by omega⟩ then 1 else 0) * (w_tower k j : ℝ) : ℝ) : ℂ) * ut j‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j : Fin (3 * k), (w_tower k j : ℝ) * ‖ut i0‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hw_abs : |(w_tower k j : ℝ)| = (w_tower k j : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hw_abs]
            have hdiff : |N_tower k i0 j - if j = ⟨0, by omega⟩ then 1 else 0| ≤ 1 := by
              rcases N_tower_01 k i0 j with h0 | h0 <;> rw [h0] <;> by_cases hj : j = ⟨0, by omega⟩ <;> simp [hj]
            have h1 : |N_tower k i0 j - if j = ⟨0, by omega⟩ then 1 else 0| * (w_tower k j : ℝ) ≤ (w_tower k j : ℝ) := by
              simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg (α := ℝ) (w_tower k j))
            exact mul_le_mul h1 (hi0_max j (Finset.mem_univ j)) (norm_nonneg _) (Nat.cast_nonneg _)
        _ = S * ‖ut i0‖ := by rw [← Finset.sum_mul]
    have hzi0 : ‖z‖ * ‖ut i0‖ ≤ 1 + S * ‖ut i0‖ := by
      have heq : z * ut i0 = 1 + ((M_eff (by omega) (N_tower k) (w_tower k)).map (algebraMap ℝ ℂ) *ᵥ ut) i0 := by
        linear_combination hut_sys i0
      calc ‖z‖ * ‖ut i0‖ = ‖z * ut i0‖ := (norm_mul z _).symm
        _ = ‖1 + ((M_eff (by omega) (N_tower k) (w_tower k)).map (algebraMap ℝ ℂ) *ᵥ ut) i0‖ := by rw [heq]
        _ ≤ ‖(1 : ℂ)‖ + ‖((M_eff (by omega) (N_tower k) (w_tower k)).map (algebraMap ℝ ℂ) *ᵥ ut) i0‖ := norm_add_le _ _
        _ ≤ 1 + S * ‖ut i0‖ := by rw [norm_one]; linarith
    have hzu_le2 : ‖z‖ * ‖ut i0‖ ≤ 2 := by
      have h1 : (2 * S) * ‖ut i0‖ ≤ ‖z‖ * ‖ut i0‖ := mul_le_mul_of_nonneg_right hz_big (norm_nonneg _)
      linarith
    have hsum_le : ‖z * (∑ j : Fin (3 * k), (w_tower k j : ℂ) * ut j)‖ ≤ 2 * S := by
      rw [norm_mul]
      have hsw : ‖∑ j : Fin (3 * k), (w_tower k j : ℂ) * ut j‖ ≤ S * ‖ut i0‖ := by
        calc ‖∑ j : Fin (3 * k), (w_tower k j : ℂ) * ut j‖
            ≤ ∑ j : Fin (3 * k), ‖(w_tower k j : ℂ) * ut j‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin (3 * k), (w_tower k j : ℝ) * ‖ut i0‖ := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul, RCLike.norm_natCast]
              exact mul_le_mul_of_nonneg_left (hi0_max j (Finset.mem_univ j)) (Nat.cast_nonneg _)
          _ = S * ‖ut i0‖ := by rw [← Finset.sum_mul]
      calc ‖z‖ * ‖∑ j : Fin (3 * k), (w_tower k j : ℂ) * ut j‖
          ≤ ‖z‖ * (S * ‖ut i0‖) := mul_le_mul_of_nonneg_left hsw (norm_nonneg z)
        _ = S * (‖z‖ * ‖ut i0‖) := by ring
        _ ≤ S * 2 := mul_le_mul_of_nonneg_left hzu_le2 (by linarith)
        _ = 2 * S := by ring
    have h2S_lt : 2 * S < (400 : ℝ) ^ (26 * k) := by
      have hpow : (400 : ℝ) ^ (3 * k + 1) ≤ (400 : ℝ) ^ (26 * k) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ] at hpow
      linarith
    linarith
  · -- Small-‖z‖ case: ‖z‖ ≤ 2 * S!
    push_neg at hz_big
    have hz_norm_le : ‖z‖ ≤ 2 * S := le_of_lt hz_big
    have hz_norm_ge : 1 / ((k : ℝ) + 1) ≤ ‖z‖ := by
      have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
      rw [hz_re, abs_neg, abs_of_pos (by positivity)] at hre
      exact hre
    have hz_ne : z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz_norm_ge
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hz_inv_le : ‖z‖⁻¹ ≤ (k : ℝ) + 1 := by
      rw [inv_le_comm₀ (norm_pos_iff.mpr hz_ne) (by positivity)]
      simpa [one_div] using hz_norm_ge
    obtain ⟨hu2, hu1, huP, hu5, hu3, hu4, hu7, huA, huB, hu0, htop, _⟩ :=
      tower_const_rhs_elim hk hz_ne ut hut_sys
    set t : ℂ := ut ⟨0, by omega⟩
    set s : ℂ := 1 - t
    -- Bound ‖s‖ via htop: z * P_poly k z * s = - C0_poly k z:
    have hP_bnd := P_poly_halfplane_bound hk (le_of_eq hz_re)
    have hE_ne : E_poly k z ≠ 0 := hP_bnd.1
    have hP_ne : P_poly k z ≠ 0 := hP_bnd.2.2.1
    have hP_ge : (1 / 4 : ℝ) * ‖E_poly k z‖ ≤ ‖P_poly k z‖ := hP_bnd.2.2.2
    have hE_abs_le : E_abs k ‖z‖ ≤ (4 : ℝ) ^ k * (6 * ((k : ℝ) + 1) * S) * ‖E_poly k z‖ :=
      E_abs_le_mul_E_poly hk hS_ge1 hz_re hz_norm_le
    have hC0_le : ‖C0_poly k z‖ ≤ (1 + ‖z‖) * E_abs k ‖z‖ := C0_poly_norm_le hk z
    have hs_le : ‖s‖ ≤ 72 * ((k : ℝ) + 1) ^ 2 * (4 : ℝ) ^ k * S ^ 2 := by
      have heq_s : z * P_poly k z * s = -C0_poly k z := by linear_combination htop
      have hnorm_eq : ‖z‖ * ‖P_poly k z‖ * ‖s‖ = ‖C0_poly k z‖ := by
        have := congr_arg norm heq_s
        simpa [norm_mul, norm_neg] using this
      have hden_ge : (1 / (4 * ((k : ℝ) + 1))) * ‖E_poly k z‖ ≤ ‖z‖ * ‖P_poly k z‖ := by
        calc (1 / (4 * ((k : ℝ) + 1))) * ‖E_poly k z‖
            = (1 / ((k : ℝ) + 1)) * ((1 / 4 : ℝ) * ‖E_poly k z‖) := by
              have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hk1]
          _ ≤ ‖z‖ * ‖P_poly k z‖ := mul_le_mul hz_norm_ge hP_ge (by positivity) (norm_nonneg z)
      have hnum_le : ‖C0_poly k z‖ ≤ (3 * S) * ((4 : ℝ) ^ k * (6 * ((k : ℝ) + 1) * S) * ‖E_poly k z‖) := by
        calc ‖C0_poly k z‖ ≤ (1 + ‖z‖) * E_abs k ‖z‖ := hC0_le
          _ ≤ (3 * S) * ((4 : ℝ) ^ k * (6 * ((k : ℝ) + 1) * S) * ‖E_poly k z‖) := by
              apply mul_le_mul (by linarith) hE_abs_le (by
                unfold E_abs; exact Finset.sum_nonneg fun j hj =>
                  mul_nonneg (le_of_lt (e_coeff_pos hk (by simp at hj; omega))) (pow_nonneg (norm_nonneg _) _))
                (by positivity)
      have hE_pos : 0 < ‖E_poly k z‖ := norm_pos_iff.mpr hE_ne
      have hprod : (1 / (4 * ((k : ℝ) + 1))) * ‖E_poly k z‖ * ‖s‖ ≤
          (3 * S) * ((4 : ℝ) ^ k * (6 * ((k : ℝ) + 1) * S) * ‖E_poly k z‖) := by
        calc _ ≤ (‖z‖ * ‖P_poly k z‖) * ‖s‖ := mul_le_mul_of_nonneg_right hden_ge (norm_nonneg s)
          _ = ‖C0_poly k z‖ := hnorm_eq
          _ ≤ _ := hnum_le
      have hcancel : (1 / (4 * ((k : ℝ) + 1))) * ‖s‖ ≤ (3 * S) * ((4 : ℝ) ^ k * (6 * ((k : ℝ) + 1) * S)) := by
        have hrew1 : (1 / (4 * ((k : ℝ) + 1))) * ‖E_poly k z‖ * ‖s‖ =
            ((1 / (4 * ((k : ℝ) + 1))) * ‖s‖) * ‖E_poly k z‖ := by ring
        have hrew2 : (3 * S) * ((4 : ℝ) ^ k * (6 * ((k : ℝ) + 1) * S) * ‖E_poly k z‖) =
            ((3 * S) * ((4 : ℝ) ^ k * (6 * ((k : ℝ) + 1) * S))) * ‖E_poly k z‖ := by ring
        rw [hrew1, hrew2] at hprod
        exact le_of_mul_le_mul_right hprod hE_pos
      have hk1_pos : (0 : ℝ) < 4 * ((k : ℝ) + 1) := by positivity
      have hmul := (one_div (4 * ((k : ℝ) + 1)) ▸ inv_mul_le_iff₀ hk1_pos).mp hcancel
      linarith
    obtain ⟨B, hB_eq⟩ : ∃ B : ℝ, B = 1 + ‖s‖ := ⟨_, rfl⟩
    have hB_ge1 : (1 : ℝ) ≤ B := by rw [hB_eq]; linarith [norm_nonneg s]
    have hB_le : B ≤ 73 * ((k : ℝ) + 1) ^ 2 * (4 : ℝ) ^ k * S ^ 2 := by
      have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 * (4 : ℝ) ^ k * S ^ 2 := by
        have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have hk2 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
        have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS_ge1
        have h12 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 * (4 : ℝ) ^ k := le_trans hk2 (le_mul_of_one_le_right (by positivity) h4)
        exact le_trans h12 (le_mul_of_one_le_right (by positivity) hS2)
      rw [hB_eq]; linarith
    have ht_le : ‖t‖ ≤ B := by
      have : t = 1 - s := by dsimp only [s]; ring
      rw [this, hB_eq]; calc ‖1 - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le _ _
        _ = 1 + ‖s‖ := by rw [norm_one]
    have hs_leB : ‖s‖ ≤ B := by rw [hB_eq]; linarith
    have hu_all : ∀ i : Fin (3 * k), ‖ut i‖ ≤ 100 * ((k : ℝ) + 1) ^ 4 * S ^ 2 * B :=
      T_tau_small_z_all_bound hk hS_ge1 hM_le_S hB_ge1 hz_norm_le hz_inv_le hz_ne hs_leB ht_le
        ut rfl hu2 hu1 huP hu5 hu3 hu4 hu7 huA huB hu0
    -- Combine to bound ‖z * ∑ w_j * ut_j‖ < 400^(26*k):
    have hsum_le : ‖z * (∑ j : Fin (3 * k), (w_tower k j : ℂ) * ut j)‖ ≤
        200 * ((k : ℝ) + 1) ^ 4 * S ^ 4 * B := by
      rw [norm_mul]
      have hsw : ‖∑ j : Fin (3 * k), (w_tower k j : ℂ) * ut j‖ ≤ S * (100 * ((k : ℝ) + 1) ^ 4 * S ^ 2 * B) := by
        calc _ ≤ ∑ j : Fin (3 * k), ‖(w_tower k j : ℂ) * ut j‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin (3 * k), (w_tower k j : ℝ) * (100 * ((k : ℝ) + 1) ^ 4 * S ^ 2 * B) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul, RCLike.norm_natCast]
              exact mul_le_mul_of_nonneg_left (hu_all j) (Nat.cast_nonneg _)
          _ = S * (100 * ((k : ℝ) + 1) ^ 4 * S ^ 2 * B) := by rw [← Finset.sum_mul]
      have h1 := mul_le_mul hz_norm_le hsw (norm_nonneg _) (by positivity)
      linarith
    have hfinal_lt : 200 * ((k : ℝ) + 1) ^ 4 * S ^ 4 * B < (400 : ℝ) ^ (26 * k) := by
      have h1 : 200 * ((k : ℝ) + 1) ^ 4 * S ^ 4 * B ≤
          14600 * ((k : ℝ) + 1) ^ 6 * (4 : ℝ) ^ k * S ^ 6 := by
        have := mul_le_mul_of_nonneg_left hB_le (show (0 : ℝ) ≤ 200 * ((k : ℝ) + 1) ^ 4 * S ^ 4 by positivity)
        linarith
      have h14600 : (14600 : ℝ) < (400 : ℝ) ^ k := by
        have h3 : (400 : ℝ) ^ 3 ≤ (400 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
        linarith [show (400 : ℝ) ^ 3 = 64000000 by norm_num]
      have hk1_le : (k : ℝ) + 1 ≤ (400 : ℝ) ^ k := by
        have h := k_mul_100_le_400_pow hk
        have hcast : (100 : ℝ) * (k : ℝ) ≤ (400 : ℝ) ^ k := by exact_mod_cast h
        linarith
      have hk1_6 : ((k : ℝ) + 1) ^ 6 ≤ (400 : ℝ) ^ (6 * k) := by
        calc ((k : ℝ) + 1) ^ 6 ≤ ((400 : ℝ) ^ k) ^ 6 := pow_le_pow_left₀ (by positivity) hk1_le 6
          _ = (400 : ℝ) ^ (6 * k) := by rw [← pow_mul, mul_comm]
      have h4k : (4 : ℝ) ^ k ≤ (400 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have hS6 : S ^ 6 ≤ (400 : ℝ) ^ (18 * k) := by
        calc S ^ 6 ≤ ((400 : ℝ) ^ (3 * k)) ^ 6 := pow_le_pow_left₀ (by positivity) hS_le_400 6
          _ = (400 : ℝ) ^ (18 * k) := by rw [← pow_mul, show 3 * k * 6 = 18 * k by ring]
      have hprod : 14600 * ((k : ℝ) + 1) ^ 6 * (4 : ℝ) ^ k * S ^ 6 <
          (400 : ℝ) ^ k * (400 : ℝ) ^ (6 * k) * (400 : ℝ) ^ k * (400 : ℝ) ^ (18 * k) := by
        have ha : 14600 * ((k : ℝ) + 1) ^ 6 < (400 : ℝ) ^ k * (400 : ℝ) ^ (6 * k) :=
          calc 14600 * ((k : ℝ) + 1) ^ 6
              < (400 : ℝ) ^ k * ((k : ℝ) + 1) ^ 6 := mul_lt_mul_of_pos_right h14600 (by positivity)
            _ ≤ (400 : ℝ) ^ k * (400 : ℝ) ^ (6 * k) := mul_le_mul_of_nonneg_left hk1_6 (by positivity)
        have hb : (4 : ℝ) ^ k * S ^ 6 ≤ (400 : ℝ) ^ k * (400 : ℝ) ^ (18 * k) :=
          mul_le_mul h4k hS6 (by positivity) (by positivity)
        have hmul : (14600 * ((k : ℝ) + 1) ^ 6) * ((4 : ℝ) ^ k * S ^ 6) <
            ((400 : ℝ) ^ k * (400 : ℝ) ^ (6 * k)) * ((400 : ℝ) ^ k * (400 : ℝ) ^ (18 * k)) :=
          calc (14600 * ((k : ℝ) + 1) ^ 6) * ((4 : ℝ) ^ k * S ^ 6)
              < ((400 : ℝ) ^ k * (400 : ℝ) ^ (6 * k)) * ((4 : ℝ) ^ k * S ^ 6) :=
                mul_lt_mul_of_pos_right ha (by positivity)
            _ ≤ ((400 : ℝ) ^ k * (400 : ℝ) ^ (6 * k)) * ((400 : ℝ) ^ k * (400 : ℝ) ^ (18 * k)) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
        linarith
      have hpow_eq : (400 : ℝ) ^ k * (400 : ℝ) ^ (6 * k) * (400 : ℝ) ^ k * (400 : ℝ) ^ (18 * k) =
          (400 : ℝ) ^ (26 * k) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      linarith
    linarith

private lemma T_tau_spec_re_gt {k K : ℕ} (hk : 3 ≤ k) (hK : K_bound k ≤ K) :
    ∀ z ∈ spectrum ℂ ((T_tau (by omega) (N_tower k) (w_tower k) (1 / (K : ℝ))).map (algebraMap ℝ ℂ)),
      0 < (1 + ((1 + (k : ℝ) : ℝ) : ℂ) * z).re := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have : 0 < K_bound k := by unfold K_bound; positivity
    exact_mod_cast lt_of_lt_of_le this hK
  set a : ℝ := 1 / ((k : ℝ) + 1)
  have ha_pos : 0 < a := by positivity
  set S : ℝ := ∑ j : Fin (3 * k), (w_tower k j : ℝ)
  have hS_pos : 0 < S := by
    have h0 : (w_tower k ⟨0, by omega⟩ : ℝ) ≤ S :=
      Finset.single_le_sum (f := fun j : Fin (3 * k) => (w_tower k j : ℝ))
        (fun j _ => Nat.cast_nonneg _) (Finset.mem_univ (⟨0, by omega⟩ : Fin (3 * k)))
    have hw0 : (w_tower k ⟨0, by omega⟩ : ℝ) = 1 := by simp [w_tower]
    linarith
  set τ_max : ℝ := 1 / (K : ℝ)
  have hτ_max_nn : 0 ≤ τ_max := by positivity
  let W_dom : Set ℝ := Set.Ioi (-(1 / (2 * S)))
  have hW_open : IsOpen W_dom := isOpen_Ioi
  have hIcc_sub_W : Set.Icc 0 τ_max ⊆ W_dom := by
    intro τ hτ; simp only [W_dom, Set.mem_Ioi]; linarith [hτ.1, show (0 : ℝ) < 1 / (2 * S) by positivity]
  let A : ℝ → Matrix (Fin (3 * k)) (Fin (3 * k)) ℂ :=
    fun τ => (T_tau (by omega) (N_tower k) (w_tower k) τ).map (algebraMap ℝ ℂ)
  -- Continuity of entries of A τ on W_dom:
  have hA_cont : ∀ i j : Fin (3 * k), ContinuousOn (fun τ => A τ i j) W_dom := by
    intro i j
    have hden_ne : ∀ τ ∈ W_dom, 1 + τ * S ≠ 0 := by
      intro τ hτ; simp only [W_dom, Set.mem_Ioi] at hτ
      have hmul : -(1 / 2 : ℝ) < τ * S := by
        have := mul_lt_mul_of_pos_right hτ hS_pos
        have h1 : -(1 / (2 * S)) * S = -(1 / 2) := by field_simp [ne_of_gt hS_pos]
        linarith
      linarith
    have hreal : ContinuousOn (fun τ => T_tau (by omega) (N_tower k) (w_tower k) τ i j) W_dom := by
      simp only [T_tau, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply]
      apply continuousOn_finset_sum
      intro l _
      apply ContinuousOn.mul _ continuousOn_const
      apply ContinuousOn.sub continuousOn_const
      apply ContinuousOn.mul _ continuousOn_const
      apply ContinuousOn.div continuousOn_id
      · exact continuousOn_const.add (continuousOn_id.mul continuousOn_const)
      · exact hden_ne
    exact Complex.continuous_ofReal.comp_continuousOn hreal
  -- Continuity of (τ, z) ↦ (scalar z - A τ).det on W_dom × Set.univ:
  let F : ℝ × ℂ → ℂ := fun p => (Matrix.scalar (Fin (3 * k)) p.2 - A p.1).det
  have hF_cont : ContinuousOn F (W_dom ×ˢ (Set.univ : Set ℂ)) := by
    simp only [F, Matrix.det_apply]
    apply continuousOn_finset_sum
    intro σ _
    apply ContinuousOn.const_smul
    apply continuousOn_finset_prod
    intro i _
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    apply ContinuousOn.sub
    · split_ifs
      · exact continuousOn_snd
      · exact continuousOn_const
    · exact (hA_cont (σ i) i).comp continuousOn_fst (fun p hp => hp.1)
  -- Spectral radius bound on any τ:
  have hspec_rad : ∀ (τ : ℝ) (r : ℂ), r ∈ spectrum ℂ (A τ) →
      ‖r‖ ≤ ∑ i : Fin (3 * k), ∑ j : Fin (3 * k), ‖A τ i j‖ := by
    intro τ r hr
    have hdet0 : (Matrix.scalar (Fin (3 * k)) r - A τ).det = 0 := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly] at hr
      exact hr
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet0 with ⟨u, hu_ne, hu_eq⟩
    have hne_fin : (Finset.univ : Finset (Fin (3 * k))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rcases Finset.exists_max_image Finset.univ (fun i => ‖u i‖) hne_fin with ⟨i0, _, hi0_max⟩
    have hu0_pos : 0 < ‖u i0‖ := by
      by_contra h0
      push_neg at h0
      apply hu_ne; ext j
      have hle : ‖u j‖ ≤ 0 := le_trans (hi0_max j (Finset.mem_univ j)) h0
      exact norm_le_zero_iff.mp hle
    have hrow : r * u i0 = (A τ *ᵥ u) i0 := by
      have hi := congr_fun hu_eq i0
      simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, Matrix.scalar_apply,
        Matrix.mulVec_diagonal] at hi
      linear_combination hi
    have h1 : ‖r‖ * ‖u i0‖ ≤ (∑ j : Fin (3 * k), ‖A τ i0 j‖) * ‖u i0‖ := by
      calc ‖r‖ * ‖u i0‖ = ‖r * u i0‖ := (norm_mul r _).symm
        _ = ‖∑ j : Fin (3 * k), A τ i0 j * u j‖ := by rw [hrow]; rfl
        _ ≤ ∑ j : Fin (3 * k), ‖A τ i0 j * u j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin (3 * k), ‖A τ i0 j‖ * ‖u i0‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hi0_max j (Finset.mem_univ j)) (norm_nonneg _)
        _ = (∑ j : Fin (3 * k), ‖A τ i0 j‖) * ‖u i0‖ := by rw [← Finset.sum_mul]
    have h2 : ∑ j : Fin (3 * k), ‖A τ i0 j‖ ≤ ∑ i : Fin (3 * k), ∑ j : Fin (3 * k), ‖A τ i j‖ :=
      Finset.single_le_sum (f := fun i => ∑ j : Fin (3 * k), ‖A τ i j‖)
        (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i0)
    have h3 : ‖r‖ ≤ ∑ j : Fin (3 * k), ‖A τ i0 j‖ := le_of_mul_le_mul_right h1 hu0_pos
    exact le_trans h3 h2
  -- Define open partition U', V' on W_dom:
  let U' : Set ℝ := {τ ∈ W_dom | ∀ r ∈ spectrum ℂ (A τ), -a < r.re}
  let V' : Set ℝ := {τ ∈ W_dom | ∃ r ∈ spectrum ℂ (A τ), r.re < -a}
  have hU_open : IsOpen U' := by
    rw [isOpen_iff_forall_mem_open]
    intro τ0 hτ0
    rcases Metric.isOpen_iff.mp hW_open τ0 hτ0.1 with ⟨δ0, hδ0, hball0⟩
    let δ : ℝ := δ0 / 2
    have hδ : 0 < δ := by positivity
    have hcb_sub : Metric.closedBall τ0 δ ⊆ W_dom := fun τ hτ =>
      hball0 (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hτ) (by dsimp only [δ]; linarith)))
    -- Bound ∑ i, ∑ j, ‖A τ i j‖ on compact closedBall τ0 δ:
    let G_norm : ℝ → ℝ := fun τ => ∑ i : Fin (3 * k), ∑ j : Fin (3 * k), ‖A τ i j‖
    have hG_cont : ContinuousOn G_norm (Metric.closedBall τ0 δ) := by
      apply continuousOn_finset_sum; intro i _
      apply continuousOn_finset_sum; intro j _
      exact ((hA_cont i j).mono hcb_sub).norm
    have hcb_cpt : IsCompact (Metric.closedBall τ0 δ) := isCompact_closedBall τ0 δ
    have hcb_ne : (Metric.closedBall τ0 δ).Nonempty := ⟨τ0, Metric.mem_closedBall_self (le_of_lt hδ)⟩
    rcases hcb_cpt.exists_isMaxOn hcb_ne hG_cont with ⟨τM, _, hτM_max⟩
    set R_bnd : ℝ := G_norm τM + 1
    let K_bad : Set ℂ := {z : ℂ | z.re ≤ -a ∧ ‖z‖ ≤ R_bnd}
    have hK_cpt : IsCompact K_bad := by
      refine (isCompact_closedBall (0 : ℂ) R_bnd).of_isClosed_subset ?_ ?_
      · exact (isClosed_le Complex.continuous_re continuous_const).inter
          (isClosed_le continuous_norm continuous_const)
      · intro z hz; simp only [Metric.mem_closedBall, dist_zero_right]; exact hz.2
    let Ω : Set (ℝ × ℂ) := {p ∈ W_dom ×ˢ (Set.univ : Set ℂ) | F p ≠ 0}
    have hΩ_open : IsOpen Ω := by
      have hopen_prod : IsOpen (W_dom ×ˢ (Set.univ : Set ℂ)) := hW_open.prod isOpen_univ
      have hsub : Ω = (W_dom ×ˢ (Set.univ : Set ℂ)) ∩ F ⁻¹' ({(0 : ℂ)}ᶜ) := by ext p; simp [Ω]
      rw [hsub]
      exact hF_cont.isOpen_inter_preimage hopen_prod isClosed_singleton.isOpen_compl
    have htube_sub : ({τ0} : Set ℝ) ×ˢ K_bad ⊆ Ω := by
      rintro ⟨τ, z⟩ ⟨hτ_eq, hz_bad⟩
      simp only [Set.mem_singleton_iff] at hτ_eq
      rw [hτ_eq]
      refine ⟨⟨hτ0.1, Set.mem_univ _⟩, ?_⟩
      intro hF0
      have hz_spec : z ∈ spectrum ℂ (A τ0) := by
        rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
        exact hF0
      linarith [hτ0.2 z hz_spec, hz_bad.1]
    rcases generalized_tube_lemma isCompact_singleton hK_cpt hΩ_open htube_sub with
      ⟨N_open, V_open, hN_isOpen, _, hτ0_N, hK_sub, hNK_sub⟩
    refine ⟨N_open ∩ Metric.ball τ0 δ, ?_, hN_isOpen.inter Metric.isOpen_ball,
      ⟨hτ0_N (Set.mem_singleton τ0), Metric.mem_ball_self hδ⟩⟩
    intro τ ⟨hτN, hτB⟩
    have hτcb : τ ∈ Metric.closedBall τ0 δ := Metric.ball_subset_closedBall hτB
    refine ⟨hcb_sub hτcb, fun r hr => ?_⟩
    by_contra hle
    push_neg at hle
    have hr_norm : ‖r‖ ≤ R_bnd := by
      have h1 := hspec_rad τ r hr
      have h2 : G_norm τ ≤ G_norm τM := hτM_max hτcb
      dsimp only [G_norm, R_bnd] at h2 ⊢; linarith
    have hr_bad : r ∈ K_bad := ⟨hle, hr_norm⟩
    have hF_ne : F (τ, r) ≠ 0 := (hNK_sub ⟨hτN, hK_sub hr_bad⟩).2
    have hF_eq : F (τ, r) = 0 := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly] at hr
      exact hr
    exact hF_ne hF_eq
  have hV_open : IsOpen V' := by
    rw [isOpen_iff_forall_mem_open]
    intro τ0 hτ0
    rcases hτ0.2 with ⟨r0, hr0_spec, hr0_lt⟩
    set ε0 : ℝ := -a - r0.re
    have hε0 : 0 < ε0 := by dsimp only [ε0]; linarith
    have hε_pow : 0 < ε0 ^ (3 * k) := pow_pos hε0 (3 * k)
    let f : ℝ → ℝ := fun τ => ‖F (τ, r0)‖
    have hf_cont : ContinuousOn f W_dom :=
      (hF_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun τ hτ => ⟨hτ, Set.mem_univ _⟩)).norm
    have hf_τ0 : f τ0 = 0 := by
      have hF0 : F (τ0, r0) = 0 := by
        rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly] at hr0_spec
        exact hr0_spec
      simp [f, hF0]
    let N_set : Set ℝ := W_dom ∩ f ⁻¹' Set.Iio (ε0 ^ (3 * k))
    have hN_open : IsOpen N_set := hf_cont.isOpen_inter_preimage hW_open isOpen_Iio
    refine ⟨N_set, ?_, hN_open, ⟨hτ0.1, by simp [hf_τ0, hε_pow]⟩⟩
    intro τ ⟨hτW, hf_lt⟩
    refine ⟨hτW, ?_⟩
    by_contra hno
    push_neg at hno
    -- Monic charpoly product bound: ‖F (τ, r0)‖ ≥ ε0 ^ (3*k), contradicting hf_lt!
    let p : Polynomial ℂ := (A τ).charpoly
    have hp_monic : p.Monic := Matrix.charpoly_monic (A τ)
    have hp_deg : p.natDegree = 3 * k := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hp_card : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
    have hp_fac : (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod = p :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp_monic hp_card
    have heval : F (τ, r0) = (p.roots.map fun r => r0 - r).prod := by
      have h1 : F (τ, r0) = p.eval r0 := (Matrix.eval_charpoly (A τ) r0).symm
      conv_lhs => rw [h1, ← hp_fac, Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun r _ => ?_
      simp
    have hnorm_prod : ∀ m : Multiset ℂ, (∀ r ∈ m, ε0 ≤ ‖r0 - r‖) →
        ε0 ^ m.card ≤ ‖(m.map fun r => r0 - r).prod‖ := by
      intro m
      refine Multiset.induction_on m ?_ ?_
      · intro _; simp
      · intro r m ih hmem
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
        have h1 : ε0 ≤ ‖r0 - r‖ := hmem r (Multiset.mem_cons_self r m)
        have h2 : ε0 ^ m.card ≤ ‖(m.map fun x => r0 - x).prod‖ :=
          ih fun x hx => hmem x (Multiset.mem_cons_of_mem hx)
        exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
    have hge_pow : ε0 ^ (3 * k) ≤ f τ := by
      dsimp only [f]
      rw [heval, ← hp_deg, ← hp_card]
      apply hnorm_prod p.roots
      intro r hr
      have hroot : p.IsRoot r := (Polynomial.mem_roots hp_monic.ne_zero).mp hr
      have hr_spec : r ∈ spectrum ℂ (A τ) := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot
      have hr_ge : -a ≤ r.re := hno r hr_spec
      have hre_diff : ε0 ≤ (r - r0).re := by simp only [Complex.sub_re, ε0]; linarith
      have hnorm_diff : (r - r0).re ≤ ‖r - r0‖ := Complex.re_le_norm _
      rw [norm_sub_rev] at hnorm_diff
      linarith
    have hf_lt' : f τ < ε0 ^ (3 * k) := hf_lt
    linarith
  -- Connectedness of [0, τ_max]:
  have hsub_union : Set.Icc 0 τ_max ⊆ U' ∪ V' := by
    intro τ hτ
    by_cases hU : ∀ r ∈ spectrum ℂ (A τ), -a < r.re
    · exact Or.inl ⟨hIcc_sub_W hτ, hU⟩
    · push_neg at hU
      rcases hU with ⟨r, hr_spec, hr_le⟩
      have hne : r.re ≠ -a := T_tau_no_vertical_eig hk hK hτ.1 hτ.2 hr_spec
      exact Or.inr ⟨hIcc_sub_W hτ, ⟨r, hr_spec, lt_of_le_of_ne hr_le hne⟩⟩
  have h0_U : (0 : ℝ) ∈ U' := by
    refine ⟨hIcc_sub_W ⟨le_rfl, hτ_max_nn⟩, ?_⟩
    intro r hr
    have hT0 : T_tau (by omega) (N_tower k) (w_tower k) 0 = M_eff (by omega) (N_tower k) (w_tower k) := by
      simp [T_tau]
    dsimp only [A] at hr; rw [hT0] at hr
    exact M_eff_spec_re_gt hk r hr
  have hτ_max_U : τ_max ∈ U' := by
    by_contra hnotU
    have hτ_max_V : τ_max ∈ V' := (hsub_union ⟨hτ_max_nn, le_rfl⟩).resolve_left hnotU
    have hinter := isPreconnected_Icc (a := (0 : ℝ)) (b := τ_max) U' V' hU_open hV_open hsub_union
      ⟨0, ⟨le_rfl, hτ_max_nn⟩, h0_U⟩ ⟨τ_max, ⟨hτ_max_nn, le_rfl⟩, hτ_max_V⟩
    rcases hinter with ⟨τ, _, hτU, hτV⟩
    rcases hτV.2 with ⟨r, hr_spec, hr_lt⟩
    linarith [hτU.2 r hr_spec]
  intro z hz
  have hre_gt : -a < z.re := hτ_max_U.2 z hz
  have hre_eval : (1 + ((1 + (k : ℝ) : ℝ) : ℂ) * z).re = 1 + (1 + (k : ℝ)) * z.re := by
    simp [Complex.add_re, Complex.re_ofReal_mul]
  rw [hre_eval]
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hmul : -1 < ((k : ℝ) + 1) * z.re := by
    have h1 := mul_lt_mul_of_pos_left hre_gt hk1_pos
    have h2 : ((k : ℝ) + 1) * (-a) = -1 := by dsimp only [a]; field_simp [ne_of_gt hk1_pos]
    linarith
  linarith

private theorem main_proof :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ q : ℝ, c * Real.log n ≤ q ∧ Exception n q := by
  have hlog400 : 0 < Real.log 400 := Real.log_pos (by norm_num)
  refine ⟨1 / (40 * Real.log 400), by positivity, 400 ^ (26 * 3 + 1), ?_⟩
  intro n hn
  have hex : ∃ m : ℕ, n < 400 ^ (26 * (m + 1) + 1) := by
    refine ⟨n, ?_⟩
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 400 ^ n := Nat.pow_le_pow_left (by norm_num) n
    have h3 : 400 ^ n ≤ 400 ^ (26 * (n + 1) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let k : ℕ := Nat.find hex
  have hk_lt : n < 400 ^ (26 * (k + 1) + 1) := Nat.find_spec hex
  have hk3 : 3 ≤ k := by
    by_contra hlt
    push_neg at hlt
    have hle : 400 ^ (26 * (k + 1) + 1) ≤ 400 ^ (26 * 3 + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hk_le : 400 ^ (26 * k + 1) ≤ n := by
    have hmin := Nat.find_min hex (show k - 1 < k by omega)
    push_neg at hmin
    rwa [show k - 1 + 1 = k by omega] at hmin
  let S_nat : ℕ := ∑ i : Fin (3 * k), w_tower k i
  have hS_le : S_nat ≤ 400 ^ (3 * k) := sum_w_tower_le hk3
  have hS_add_K : S_nat + K_bound k ≤ n := by
    unfold K_bound
    have h1 : 400 ^ (3 * k) ≤ 400 ^ (26 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 400 ^ (26 * k) + 400 ^ (26 * k) ≤ 400 ^ (26 * k + 1) := by
      rw [pow_succ]; omega
    omega
  let K : ℕ := n - S_nat
  have hK_ge : K_bound k ≤ K := by omega
  have hK_pos : 0 < K := lt_of_lt_of_le (by unfold K_bound; positivity) hK_ge
  have hn_eq : S_nat + K = n := by omega
  refine ⟨(k : ℝ), ?_, ?_⟩
  · -- Show (1 / (40 * Real.log 400)) * Real.log n ≤ k:
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < 400 ^ (26 * 3 + 1) := by positivity
      exact_mod_cast lt_of_lt_of_le this hn
    have hpow_le : (n : ℝ) ≤ (400 : ℝ) ^ (40 * k) := by
      have h1 : 400 ^ (26 * (k + 1) + 1) ≤ 400 ^ (40 * k) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast le_trans (le_of_lt hk_lt) h1
    have hlog_le : Real.log (n : ℝ) ≤ (40 * (k : ℝ)) * Real.log 400 := by
      calc Real.log (n : ℝ) ≤ Real.log ((400 : ℝ) ^ (40 * k)) := Real.log_le_log hn_pos hpow_le
        _ = ((40 * k : ℕ) : ℝ) * Real.log 400 := Real.log_pow 400 (40 * k)
        _ = (40 * (k : ℝ)) * Real.log 400 := by push_cast; ring
    have hden : (0 : ℝ) < 40 * Real.log 400 := by positivity
    rw [one_div, inv_mul_le_iff₀ hden]
    linarith
  · -- Show Exception n k via fixed_K_small_eps_bridge:
    rw [← hn_eq]
    obtain ⟨hB_det, v, hv_pos, hv_eq, hv0_lt⟩ := tower_positivity_and_det hk3
    have hT_stab := T_tau_spec_re_gt hk3 hK_ge
    have hq1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
    have hw0 : w_tower k ⟨0, by omega⟩ = 1 := by simp [w_tower]
    exact fixed_K_small_eps_bridge (by omega) (N_tower k) (w_tower k)
      hw0 (w_tower_pos hk3) (N_tower_diag hk3) (N_tower_01 k) (N_tower_ne hk3)
      hq1 hK_pos hB_det v hv_pos hv_eq hv0_lt hT_stab

end ProofCTLNLog

theorem OMA.solution : type_of% @OMA.S_ctln_clique_rule_threshold_logarithmic.main :=
  ProofCTLNLog.main_proof

