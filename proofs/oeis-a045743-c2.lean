import OMAStatements.S_oeis_a045743_c2

/-!
# Proof of `oeis-a045743-c2`

- Part 1 (`parent_rec`): D-finite ODE and Mathar's fourth-order recurrence for any `F : ℚ⟦X⟧`
  with `coeff 0 F = 1` and `X * F^4 = (1 - F) * (1 - 3 * F + F^2)`, preserved from
  `proofs/oeis-a045743.lean` (first proof PR 35431 by `@ivillar`, shortened on main by
  `@hafidh561` in PR 143094 and by `@Ixionnyu` in PR 384749).
- Part 2 (`ncGF_eq`): Combinatorial derivation of Hanna's algebraic equation directly for
  noncrossing connected triangle-free graphs on `Fin n` via two exact bijections:
  1. Farthest-neighbor decomposition at the largest neighbor `k` of `0`:
     `c n = ∑_{k=1}^{n-1} e (k + 1) * c (n - k)` (`F - 1 = F * e`, where `e` counts graphs
     containing the boundary edge `(0, n - 1)`).
  2. Boundary-edge deletion decomposition for `(0, n - 1)`:
     - Bridge case: deleting `(0, n - 1)` splits `{0, ..., n - 1}` into two contiguous
       intervals `{0, ..., k - 1}` and `{k, ..., n - 1}` (`∑_{k=1}^{n-1} c k * c (n - k)`).
     - Non-bridge case: deleting `(0, n - 1)` gives a graph in `D_ok` (no `(0, n - 1)` and no
       common neighbor of `0` and `n - 1`).
     - Common-neighbor case (`D_bad`): noncrossing forces a unique common neighbor `w` of `0`
       and `n - 1`, splitting into `E_{w + 1} × E_{n - w}`.
     Combining gives `F = 1 + 2 * e - X * F^2 + e^2`, and eliminating `e` yields
     `X * F^4 = (1 - F) * (1 - 3 * F + F^2)`.

Credit: `@pankajarm`; extending `oeis-a045743` by `@ivillar` (statement PR 30470, first proof
PR 35431), `@hafidh561` (shortener, PR 143094), and `@Ixionnyu` (shortener on main, PR 384749).
-/

namespace A045743C2

open PowerSeries OMA.S_oeis_a045743_c2

/-! ### Part 1: Parent ODE and recurrence -/

private noncomputable def Eop : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative ℚ

private theorem coeff_Eop (k : ℕ) (F : ℚ⟦X⟧) : coeff k (Eop F) = k * coeff k F := by
  change coeff k (X * d⁄dX ℚ F) = _
  cases k with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ k => simp [coeff_succ_X_mul, coeff_derivative, mul_comm]

private theorem dnum (φ : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧) (n : ℕ) [n.AtLeastTwo] :
    φ (OfNat.ofNat n) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact φ.map_natCast n

set_option maxHeartbeats 2200000 in
private theorem ode (F : ℚ⟦X⟧) (h0 : coeff 0 F = 1)
    (hF : X * F ^ 4 = (1 - F) * (1 - 3 * F + F ^ 2)) :
    (-141110640 * X ^ 2 - 218701272 * X ^ 3 + 52437120 * X ^ 4) * F +
      (11489225 - 44286816 * X - 563017808 * X ^ 2 - 1588953952 * X ^ 3 + 420729344 * X ^ 4) * Eop F +
      (-6769090 - 10981232 * X - 1870803168 * X ^ 2 - 3241717728 * X ^ 3 + 1104390656 * X ^ 4) * Eop (Eop F) +
      (-11489225 + 69088080 * X - 2190304768 * X ^ 2 - 1664486912 * X ^ 3 + 1138376704 * X ^ 4) * Eop (Eop (Eop F)) +
      (6769090 + 35782496 * X - 741408768 * X ^ 2 + 425485824 * X ^ 3 + 386031616 * X ^ 4) * Eop (Eop (Eop (Eop F))) =
      -54626922 * X ^ 2 + 4061664 * X ^ 3 := by
  let Y := F⁻¹
  let B := Y ^ 3 - 4 * Y ^ 2 + 4 * Y - 1
  let D := 4 * Y ^ 3 - 12 * Y ^ 2 + 8 * Y - 1
  let δ : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := D • Eop
  have act (U : ℚ⟦X⟧) : δ U = D * Eop U := rfl
  rw [coeff_zero_eq_constantCoeff_apply] at h0
  have inv : Y * F = 1 := PowerSeries.inv_mul_cancel _ (by simp [h0])
  have param : X = Y * B := by
    calc
      X = (1 - F) * (1 - 3 * F + F ^ 2) * Y ^ 4 := by
        rw [← hF, mul_assoc, ← mul_pow, mul_comm F Y, inv, one_pow, mul_one]
      _ = _ := by
        unfold B
        linear_combination (-4 * Y ^ 3 + 4 * Y ^ 2 * (Y * F + 1) - Y * ((Y * F) ^ 2 + Y * F + 1)) * inv
  have dy : δ Y = Y * B := by
    have h := congrArg Eop param
    simp [B, Derivation.leibniz, smul_eq_mul, dnum Eop 4, show Eop X = X by
      simp [Eop, Derivation.smul_apply]] at h
    rw [act, ← param]
    unfold D
    linear_combination -h
  have dd : δ D = (12 * Y ^ 2 - 24 * Y + 8) * (Y * B) := by
    simp [D, Derivation.leibniz, smul_eq_mul, dy, dnum δ 4, dnum δ 8, dnum δ 12]
    ring
  let Q1 := 1 - 4 * Y + 4 * Y ^ 2 - Y ^ 3
  let Q2 := -1 + 20 * Y - 132 * Y ^ 2 + 431 * Y ^ 3 - 800 * Y ^ 4 + 888 * Y ^ 5 - 594 * Y ^ 6 + 232 * Y ^ 7 - 48 * Y ^ 8 + 4 * Y ^ 9
  let Q3 := 1 - 36 * Y + 564 * Y ^ 2 - 4587 * Y ^ 3 + 22368 * Y ^ 4 - 71464 * Y ^ 5 + 157716 * Y ^ 6 - 247920 * Y ^ 7 + 281984 * Y ^ 8 - 233130 * Y ^ 9 + 139344 * Y ^ 10 - 59208 * Y ^ 11 + 17296 * Y ^ 12 - 3264 * Y ^ 13 + 352 * Y ^ 14 - 16 * Y ^ 15
  let Q4 := -1 + 52 * Y - 1204 * Y ^ 2 + 17483 * Y ^ 3 - 163168 * Y ^ 4 + 1022232 * Y ^ 5 - 4513922 * Y ^ 6 + 14615752 * Y ^ 7 - 35722576 * Y ^ 8 + 67259304 * Y ^ 9 - 98887456 * Y ^ 10 + 114455024 * Y ^ 11 - 104652600 * Y ^ 12 + 75537056 * Y ^ 13 - 42821056 * Y ^ 14 + 18873352 * Y ^ 15 - 6359808 * Y ^ 16 + 1595264 * Y ^ 17 - 285280 * Y ^ 18 + 33792 * Y ^ 19 - 2304 * Y ^ 20 + 64 * Y ^ 21
  have h1 : Y * D * Eop F = Q1 := by
    have h := congrArg δ inv
    simp only [Derivation.leibniz, smul_eq_mul, dy, act F, Derivation.map_one_eq_zero] at h
    unfold B at h
    unfold Q1
    linear_combination h - (Y ^ 3 - 4 * Y ^ 2 + 4 * Y - 1) * inv
  have h2 : Y * D ^ 3 * Eop (Eop F) = Q2 := by
    have h := congrArg δ h1
    simp [Q1, Derivation.leibniz, smul_eq_mul, dy, dd, act (Eop F),
      dnum δ 4] at h
    linear_combination (norm := (unfold Q2 Q1 D B; ring))
      D * h - (D * B + 1 * (12 * Y ^ 2 - 24 * Y + 8) * (Y * B)) * h1
  have h3 : Y * D ^ 5 * Eop (Eop (Eop F)) = Q3 := by
    have h := congrArg δ h2
    simp [Q2, Derivation.leibniz, smul_eq_mul, dy, dd, act (Eop (Eop F)),
      dnum δ 4, dnum δ 20, dnum δ 48, dnum δ 132, dnum δ 232, dnum δ 431, dnum δ 594, dnum δ 800, dnum δ 888] at h
    linear_combination (norm := (unfold Q3 Q2 D B; ring))
      D * h - (D * B + 3 * (12 * Y ^ 2 - 24 * Y + 8) * (Y * B)) * h2
  have h4 : Y * D ^ 7 * Eop (Eop (Eop (Eop F))) = Q4 := by
    have h := congrArg δ h3
    simp [Q3, Derivation.leibniz, smul_eq_mul, dy, dd, act (Eop (Eop (Eop F))),
      dnum δ 16, dnum δ 36, dnum δ 352, dnum δ 564, dnum δ 3264, dnum δ 4587, dnum δ 17296, dnum δ 22368, dnum δ 59208, dnum δ 71464, dnum δ 139344, dnum δ 157716, dnum δ 233130, dnum δ 247920, dnum δ 281984] at h
    linear_combination (norm := (unfold Q4 Q3 D B; ring))
      D * h - (D * B + 5 * (12 * Y ^ 2 - 24 * Y + 8) * (Y * B)) * h3
  have nz : Y * D ^ 7 ≠ 0 := by
    intro he
    have hy : constantCoeff Y = 1 := by simp [Y, h0]
    have h := congrArg constantCoeff he
    norm_num [D, hy, map_ofNat] at h
  have poly :
      (-141110640 * X ^ 2 - 218701272 * X ^ 3 + 52437120 * X ^ 4) * D ^ 7 +
      (11489225 - 44286816 * X - 563017808 * X ^ 2 - 1588953952 * X ^ 3 + 420729344 * X ^ 4) * (D ^ 6 * Q1) +
      (-6769090 - 10981232 * X - 1870803168 * X ^ 2 - 3241717728 * X ^ 3 + 1104390656 * X ^ 4) * (D ^ 4 * Q2) +
      (-11489225 + 69088080 * X - 2190304768 * X ^ 2 - 1664486912 * X ^ 3 + 1138376704 * X ^ 4) * (D ^ 2 * Q3) +
      (6769090 + 35782496 * X - 741408768 * X ^ 2 + 425485824 * X ^ 3 + 386031616 * X ^ 4) * Q4 =
        Y * D ^ 7 * (-54626922 * X ^ 2 + 4061664 * X ^ 3) := by
    rw [param]
    unfold Q1 Q2 Q3 Q4 D B
    ring
  apply mul_left_cancel₀ nz
  linear_combination poly +
    (-141110640 * X ^ 2 - 218701272 * X ^ 3 + 52437120 * X ^ 4) * D ^ 7 * inv +
    (11489225 - 44286816 * X - 563017808 * X ^ 2 - 1588953952 * X ^ 3 + 420729344 * X ^ 4) * D ^ 6 * h1 +
    (-6769090 - 10981232 * X - 1870803168 * X ^ 2 - 3241717728 * X ^ 3 + 1104390656 * X ^ 4) * D ^ 4 * h2 +
    (-11489225 + 69088080 * X - 2190304768 * X ^ 2 - 1664486912 * X ^ 3 + 1138376704 * X ^ 4) * D ^ 2 * h3 +
    (6769090 + 35782496 * X - 741408768 * X ^ 2 + 425485824 * X ^ 3 + 386031616 * X ^ 4) * D ^ 0 * h4

private lemma parent_rec :
    ∀ F : ℚ⟦X⟧, coeff 0 F = 1 →
      X * F ^ 4 = (1 - F) * (1 - 3 * F + F ^ 2) →
      ∀ n : ℕ, 6 ≤ n →
        5 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) * (1353818 * (n : ℚ) - 3651663) * coeff (n - 1) F +
          16 * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
            (2236406 * (n : ℚ) ^ 2 - 6864025 * (n : ℚ) + 2014500) * coeff (n - 2) F -
          16 * ((n : ℚ) - 2) * (46338048 * (n : ℚ) ^ 3 - 326486432 * (n : ℚ) ^ 2 +
            734160494 * (n : ℚ) - 506411475) * coeff (n - 3) F +
          8 * (2 * (n : ℚ) - 7) * (26592864 * (n : ℚ) ^ 3 - 436441232 * (n : ℚ) ^ 2 +
            2071128458 * (n : ℚ) - 3030735075) * coeff (n - 4) F +
          128 * (94246 * (n : ℚ) - 334675) * (4 * (n : ℚ) - 19) * (2 * (n : ℚ) - 9) *
            (4 * (n : ℚ) - 17) * coeff (n - 5) F = 0 := by
  intro F h0 hF n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg (coeff (m + 5)) (ode F h0 hF)
  simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat C, coeff_X_pow_mul',
    coeff_X_pow, coeff_succ_X_mul, coeff_Eop] at h
  simp only [Nat.reduceSubDiff]
  push_cast
  linear_combination h

/-! ### Part 2: Combinatorial decomposition of noncrossing connected triangle-free graphs -/

section Comb

open Classical

private abbrev Good (n : ℕ) :=
  {G : SimpleGraph (Fin n) // G.Connected ∧ IsNoncrossing G ∧ IsTriangleFree G}

private abbrev WithEdge (n : ℕ) :=
  {G : SimpleGraph (Fin (n + 2)) //
    G.Connected ∧ IsNoncrossing G ∧ IsTriangleFree G ∧ G.Adj 0 (Fin.last (n + 1))}

private abbrev NoEdge (n : ℕ) :=
  {G : SimpleGraph (Fin (n + 2)) //
    G.Connected ∧ IsNoncrossing G ∧ IsTriangleFree G ∧ ¬ G.Adj 0 (Fin.last (n + 1))}

private abbrev NoEdgeOk (n : ℕ) :=
  {G : SimpleGraph (Fin (n + 2)) //
    G.Connected ∧ IsNoncrossing G ∧ IsTriangleFree G ∧ ¬ G.Adj 0 (Fin.last (n + 1)) ∧
    ∀ w : Fin (n + 2), ¬ (G.Adj 0 w ∧ G.Adj w (Fin.last (n + 1)))}

private abbrev NoEdgeBad (n : ℕ) :=
  {G : SimpleGraph (Fin (n + 2)) //
    G.Connected ∧ IsNoncrossing G ∧ IsTriangleFree G ∧ ¬ G.Adj 0 (Fin.last (n + 1)) ∧
    ∃ w : Fin (n + 2), G.Adj 0 w ∧ G.Adj w (Fin.last (n + 1))}

private lemma nc_symm {n : ℕ} {G : SimpleGraph (Fin n)} (hnc : IsNoncrossing G)
    {a b c d : Fin n} (hab : G.Adj a b) (hcd : G.Adj c d)
    (h1 : a < c) (h2 : c < b) (h3 : b < d) : False :=
  hnc a b c d h1 h2 h3 hab hcd

private lemma walk_cross_pred {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (P : V → Prop) (hu : P u) (hv : ¬ P v) :
    ∃ x y : V, G.Adj x y ∧ P x ∧ ¬ P y := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c hab p ih =>
    by_cases hb : P b
    · exact ih hb hv
    · exact ⟨a, b, hab, hu, hb⟩

/-- Deleting a single edge `{x, y}` from a connected graph leaves every vertex reachable from
either `x` or `y` in the remaining graph. -/
private lemma reachable_after_del_edge {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (x y : V) (v : V) :
    let G' := G.deleteEdges {s(x, y)}
    G'.Reachable v x ∨ G'.Reachable v y := by
  intro G'
  obtain ⟨p⟩ := hconn v x
  have haux : ∀ {u w : V} (q : G.Walk u w), w = x → G'.Reachable u x ∨ G'.Reachable u y := by
    intro u w q
    induction q with
    | nil => intro hw; subst hw; exact Or.inl SimpleGraph.Reachable.rfl
    | @cons a b c hab q ih =>
      intro hc
      rcases ih hc with hbx | hby
      · by_cases he : s(a, b) = s(x, y)
        · rw [Sym2.eq_iff] at he
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl SimpleGraph.Reachable.rfl
          · exact Or.inr SimpleGraph.Reachable.rfl
        · have hadj : G'.Adj a b := by
            rw [SimpleGraph.deleteEdges_adj]; exact ⟨hab, he⟩
          exact Or.inl (SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadj) hbx)
      · by_cases he : s(a, b) = s(x, y)
        · rw [Sym2.eq_iff] at he
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl SimpleGraph.Reachable.rfl
          · exact Or.inr SimpleGraph.Reachable.rfl
        · have hadj : G'.Adj a b := by
            rw [SimpleGraph.deleteEdges_adj]; exact ⟨hab, he⟩
          exact Or.inr (SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadj) hby)
  exact haux p rfl

/-- Restriction of a graph on `Fin n` to a contiguous interval `{lo, ..., lo + m - 1}`. -/
private def restrictInterval {n m : ℕ} (G : SimpleGraph (Fin n)) (lo : ℕ) (hhi : lo + m ≤ n) :
    SimpleGraph (Fin m) :=
  G.comap (fun i : Fin m => ⟨lo + i.val, by omega⟩)

private lemma restrictInterval_nc {n m : ℕ} {G : SimpleGraph (Fin n)} (hnc : IsNoncrossing G)
    (lo : ℕ) (hhi : lo + m ≤ n) : IsNoncrossing (restrictInterval G lo hhi) := by
  intro a b c d h1 h2 h3 hab hcd
  exact hnc ⟨lo + a.val, by omega⟩ ⟨lo + b.val, by omega⟩ ⟨lo + c.val, by omega⟩
    ⟨lo + d.val, by omega⟩ (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
    (by simp only [Fin.lt_def]; omega) hab hcd

private lemma restrictInterval_tf {n m : ℕ} {G : SimpleGraph (Fin n)} (htf : IsTriangleFree G)
    (lo : ℕ) (hhi : lo + m ≤ n) : IsTriangleFree (restrictInterval G lo hhi) := by
  intro u v w huv hvw huw
  exact htf ⟨lo + u.val, by omega⟩ ⟨lo + v.val, by omega⟩ ⟨lo + w.val, by omega⟩ huv hvw huw

/-- Gluing two graphs `G₁` on `Fin (k + 1)` and `G₂` on `Fin (m + 1)` at the shared vertex `k`
to form a graph on `Fin (k + m + 1)`. -/
private def glueAt {k m : ℕ} (G₁ : SimpleGraph (Fin (k + 1))) (G₂ : SimpleGraph (Fin (m + 1))) :
    SimpleGraph (Fin (k + m + 1)) where
  Adj u v :=
    (∃ (hu : u.val ≤ k) (hv : v.val ≤ k), G₁.Adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩) ∨
    (∃ (hu : k ≤ u.val) (hv : k ≤ v.val), G₂.Adj ⟨u.val - k, by omega⟩ ⟨v.val - k, by omega⟩)
  symm := ⟨fun u v h => by
    rcases h with ⟨hu, hv, h1⟩ | ⟨hu, hv, h2⟩
    · exact Or.inl ⟨hv, hu, h1.symm⟩
    · exact Or.inr ⟨hv, hu, h2.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨hu, _, h1⟩ | ⟨hu, _, h2⟩
    · exact G₁.loopless.irrefl _ h1
    · exact G₂.loopless.irrefl _ h2⟩

private lemma glueAt_adj {k m : ℕ} (G₁ : SimpleGraph (Fin (k + 1)))
    (G₂ : SimpleGraph (Fin (m + 1))) (u v : Fin (k + m + 1)) :
    (glueAt G₁ G₂).Adj u v ↔
      (∃ (hu : u.val ≤ k) (hv : v.val ≤ k), G₁.Adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩) ∨
      (∃ (hu : k ≤ u.val) (hv : k ≤ v.val), G₂.Adj ⟨u.val - k, by omega⟩ ⟨v.val - k, by omega⟩) :=
  Iff.rfl

private lemma glueAt_connected {k m : ℕ} {G₁ : SimpleGraph (Fin (k + 1))}
    {G₂ : SimpleGraph (Fin (m + 1))} (h1 : G₁.Connected) (h2 : G₂.Connected) :
    (glueAt G₁ G₂).Connected := by
  refine SimpleGraph.Connected.mk fun u v => ?_
  let piv : Fin (k + m + 1) := ⟨k, by omega⟩
  have hreach_piv : ∀ w : Fin (k + m + 1), (glueAt G₁ G₂).Reachable w piv := by
    intro w
    by_cases hw : w.val ≤ k
    · obtain ⟨p⟩ := h1 ⟨w.val, by omega⟩ ⟨k, by omega⟩
      let hhom : G₁ →g glueAt G₁ G₂ :=
        ⟨fun a => ⟨a.val, by omega⟩, fun {a b} hab =>
          (glueAt_adj G₁ G₂ _ _).mpr (Or.inl ⟨by dsimp; omega, by dsimp; omega, hab⟩)⟩
      have hr : (glueAt G₁ G₂).Reachable ⟨w.val, by omega⟩ ⟨k, by omega⟩ :=
        (p.map hhom).reachable
      exact hr
    · obtain ⟨p⟩ := h2 ⟨w.val - k, by omega⟩ ⟨0, by omega⟩
      let hhom : G₂ →g glueAt G₁ G₂ :=
        ⟨fun a => ⟨k + a.val, by omega⟩, fun {a b} hab =>
          (glueAt_adj G₁ G₂ _ _).mpr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by
            simpa [Nat.add_sub_cancel_left] using hab⟩)⟩
      have hr : (glueAt G₁ G₂).Reachable ⟨k + (w.val - k), by omega⟩ ⟨k + 0, by omega⟩ :=
        (p.map hhom).reachable
      have hw1 : (⟨k + (w.val - k), by omega⟩ : Fin (k + m + 1)) = w := Fin.ext (by dsimp; omega)
      have hw2 : (⟨k + 0, by omega⟩ : Fin (k + m + 1)) = piv := Fin.ext (by simp [piv])
      rw [hw1, hw2] at hr
      exact hr
  exact (hreach_piv u).trans (hreach_piv v).symm

private lemma glueAt_nc {k m : ℕ} {G₁ : SimpleGraph (Fin (k + 1))}
    {G₂ : SimpleGraph (Fin (m + 1))} (h1 : IsNoncrossing G₁) (h2 : IsNoncrossing G₂) :
    IsNoncrossing (glueAt G₁ G₂) := by
  intro a b c d hac hcb hbd hab hcd
  have hlt1 : a.val < c.val := hac
  have hlt2 : c.val < b.val := hcb
  have hlt3 : b.val < d.val := hbd
  rcases hab with ⟨ha, hb, hab1⟩ | ⟨ha, hb, hab2⟩ <;>
    rcases hcd with ⟨hc, hd, hcd1⟩ | ⟨hc, hd, hcd2⟩
  · exact h1 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ ⟨d.val, by omega⟩
      (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
      hab1 hcd1
  · omega
  · omega
  · exact h2 ⟨a.val - k, by omega⟩ ⟨b.val - k, by omega⟩ ⟨c.val - k, by omega⟩ ⟨d.val - k, by omega⟩
      (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
      hab2 hcd2

private lemma glueAt_tf {k m : ℕ} {G₁ : SimpleGraph (Fin (k + 1))}
    {G₂ : SimpleGraph (Fin (m + 1))} (h1 : IsTriangleFree G₁) (h2 : IsTriangleFree G₂) :
    IsTriangleFree (glueAt G₁ G₂) := by
  intro u v w huv hvw huw
  have hne_uv : u ≠ v := (glueAt G₁ G₂).ne_of_adj huv
  have hne_vw : v ≠ w := (glueAt G₁ G₂).ne_of_adj hvw
  have hne_uw : u ≠ w := (glueAt G₁ G₂).ne_of_adj huw
  rcases huv with ⟨hu1, hv1, huv1⟩ | ⟨hu1, hv1, huv2⟩ <;>
    rcases hvw with ⟨hv2, hw2, hvw1⟩ | ⟨hv2, hw2, hvw2⟩ <;>
    rcases huw with ⟨hu3, hw3, huw1⟩ | ⟨hu3, hw3, huw2⟩
  · exact h1 ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ ⟨w.val, by omega⟩ huv1 hvw1 huw1
  · have : u.val = k := by omega
    have : w.val = k := by omega
    exact hne_uw (Fin.ext (by omega))
  · have : v.val = k := by omega
    have : w.val = k := by omega
    exact hne_vw (Fin.ext (by omega))
  · have : u.val = k := by omega
    have : v.val = k := by omega
    exact hne_uv (Fin.ext (by omega))
  · have : u.val = k := by omega
    have : v.val = k := by omega
    exact hne_uv (Fin.ext (by omega))
  · have : v.val = k := by omega
    have : w.val = k := by omega
    exact hne_vw (Fin.ext (by omega))
  · have : u.val = k := by omega
    have : w.val = k := by omega
    exact hne_uw (Fin.ext (by omega))
  · exact h2 ⟨u.val - k, by omega⟩ ⟨v.val - k, by omega⟩ ⟨w.val - k, by omega⟩ huv2 hvw2 huw2

/-- Casting vertices along `a = b` preserves connectedness. -/
private lemma comap_cast_connected {a b : ℕ} (h : a = b) {G : SimpleGraph (Fin b)}
    (hG : G.Connected) : (G.comap (Fin.cast h)).Connected := by
  have : Nonempty (Fin a) := ⟨Fin.cast h.symm hG.nonempty.some⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  obtain ⟨p⟩ := hG (Fin.cast h u) (Fin.cast h v)
  let hhom : G →g G.comap (Fin.cast h) :=
    ⟨Fin.cast h.symm, fun {x y} hxy => by simpa using hxy⟩
  simpa [hhom] using (p.map hhom).reachable

/-- If a graph `G` on `Fin (k + m + 1)` has no edges crossing `k` (between `< k` and `> k`),
then `G` is connected iff both restrictions to `0..k` and `k..k+m` are connected. -/
private lemma split_connected {k m : ℕ} {G : SimpleGraph (Fin (k + m + 1))}
    (hconn : G.Connected)
    (hnocross : ∀ u v : Fin (k + m + 1), G.Adj u v → (u.val ≤ k ∧ v.val ≤ k) ∨ (k ≤ u.val ∧ k ≤ v.val)) :
    (restrictInterval G 0 (show 0 + (k + 1) ≤ k + m + 1 by omega)).Connected ∧
    (restrictInterval G k (show k + (m + 1) ≤ k + m + 1 by omega)).Connected := by
  constructor
  · refine SimpleGraph.Connected.mk fun u v => ?_
    obtain ⟨p⟩ := hconn ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
    have hrec : ∀ {a b : Fin (k + m + 1)} (q : G.Walk a b), b = ⟨v.val, by omega⟩ →
        if ha : a.val ≤ k then
          (restrictInterval G 0 (show 0 + (k + 1) ≤ k + m + 1 by omega)).Reachable ⟨a.val, by omega⟩ v
        else
          (restrictInterval G 0 (show 0 + (k + 1) ≤ k + m + 1 by omega)).Reachable ⟨k, by omega⟩ v := by
      intro a b q
      induction q with
      | nil =>
        intro hb
        subst hb
        have hv : v.val ≤ k := by omega
        simp only [hv, ↓reduceDIte]
        exact SimpleGraph.Reachable.rfl
      | @cons x y z hxy q ih =>
        intro hz
        have ih' := ih hz
        by_cases hx : x.val ≤ k
        · simp only [hx, ↓reduceDIte]
          by_cases hy : y.val ≤ k
          · simp only [hy, ↓reduceDIte] at ih'
            exact SimpleGraph.Reachable.trans
              (SimpleGraph.Adj.reachable (show (restrictInterval G 0 _).Adj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ by
                simpa [restrictInterval] using hxy)) ih'
          · simp only [hy, ↓reduceDIte] at ih'
            have hxk : x.val = k := by rcases hnocross x y hxy with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
            have hxeq : (⟨x.val, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext hxk
            rw [hxeq]
            exact ih'
        · simp only [hx, ↓reduceDIte]
          by_cases hy : y.val ≤ k
          · simp only [hy, ↓reduceDIte] at ih'
            have hyk : y.val = k := by rcases hnocross x y hxy with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
            have hyeq : (⟨y.val, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext hyk
            rw [← hyeq]
            exact ih'
          · simp only [hy, ↓reduceDIte] at ih'
            exact ih'
    have hr := hrec p rfl
    have hu : u.val ≤ k := by omega
    simp only [hu, ↓reduceDIte] at hr
    exact hr
  · refine SimpleGraph.Connected.mk fun u v => ?_
    obtain ⟨p⟩ := hconn ⟨k + u.val, by omega⟩ ⟨k + v.val, by omega⟩
    have hrec : ∀ {a b : Fin (k + m + 1)} (q : G.Walk a b), b = ⟨k + v.val, by omega⟩ →
        if ha : k ≤ a.val then
          (restrictInterval G k (show k + (m + 1) ≤ k + m + 1 by omega)).Reachable ⟨a.val - k, by omega⟩ v
        else
          (restrictInterval G k (show k + (m + 1) ≤ k + m + 1 by omega)).Reachable ⟨0, by omega⟩ v := by
      intro a b q
      induction q with
      | nil =>
        intro hb
        subst hb
        have hv : k ≤ k + v.val := by omega
        simp only [hv, ↓reduceDIte]
        have hveq : (⟨k + v.val - k, by omega⟩ : Fin (m + 1)) = v := Fin.ext (by dsimp; omega)
        rw [hveq]
      | @cons x y z hxy q ih =>
        intro hz
        have ih' := ih hz
        by_cases hx : k ≤ x.val
        · simp only [hx, ↓reduceDIte]
          by_cases hy : k ≤ y.val
          · simp only [hy, ↓reduceDIte] at ih'
            have hadj : (restrictInterval G k (show k + (m + 1) ≤ k + m + 1 by omega)).Adj
                ⟨x.val - k, by omega⟩ ⟨y.val - k, by omega⟩ := by
              simp only [restrictInterval, SimpleGraph.comap_adj]
              have hx' : (⟨k + (x.val - k), by omega⟩ : Fin (k + m + 1)) = x := Fin.ext (by dsimp; omega)
              have hy' : (⟨k + (y.val - k), by omega⟩ : Fin (k + m + 1)) = y := Fin.ext (by dsimp; omega)
              rw [hx', hy']
              exact hxy
            exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hadj) ih'
          · simp only [hy, ↓reduceDIte] at ih'
            have hxk : x.val = k := by rcases hnocross x y hxy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
            have hxeq : (⟨x.val - k, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hxeq]
            exact ih'
        · simp only [hx, ↓reduceDIte]
          by_cases hy : k ≤ y.val
          · simp only [hy, ↓reduceDIte] at ih'
            have hyk : y.val = k := by rcases hnocross x y hxy with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
            have hyeq : (⟨y.val - k, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [← hyeq]
            exact ih'
          · simp only [hy, ↓reduceDIte] at ih'
            exact ih'
    have hr := hrec p rfl
    have hu : k ≤ k + u.val := by omega
    simp only [hu, ↓reduceDIte] at hr
    have hueq : (⟨k + u.val - k, by omega⟩ : Fin (m + 1)) = u := Fin.ext (by dsimp; omega)
    rw [hueq] at hr
    exact hr

/-- Reconstructing `G` from its restrictions when no edge crosses `k`. -/
private lemma eq_glueAt_of_nocross {k m : ℕ} {G : SimpleGraph (Fin (k + m + 1))}
    (hnocross : ∀ u v : Fin (k + m + 1), G.Adj u v → (u.val ≤ k ∧ v.val ≤ k) ∨ (k ≤ u.val ∧ k ≤ v.val)) :
    G = glueAt
      (restrictInterval G 0 (show 0 + (k + 1) ≤ k + m + 1 by omega))
      (restrictInterval G k (show k + (m + 1) ≤ k + m + 1 by omega)) := by
  ext u v
  simp only [glueAt, restrictInterval, SimpleGraph.comap_adj, zero_add]
  constructor
  · intro huv
    rcases hnocross u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨hu, hv, huv⟩
    · refine Or.inr ⟨hu, hv, ?_⟩
      have hu' : (⟨k + (u.val - k), by omega⟩ : Fin (k + m + 1)) = u := Fin.ext (by dsimp; omega)
      have hv' : (⟨k + (v.val - k), by omega⟩ : Fin (k + m + 1)) = v := Fin.ext (by dsimp; omega)
      rw [hu', hv']
      exact huv
  · rintro (⟨hu, hv, h⟩ | ⟨hu, hv, h⟩)
    · exact h
    · have hu' : (⟨k + (u.val - k), by omega⟩ : Fin (k + m + 1)) = u := Fin.ext (by dsimp; omega)
      have hv' : (⟨k + (v.val - k), by omega⟩ : Fin (k + m + 1)) = v := Fin.ext (by dsimp; omega)
      rw [hu', hv'] at h
      exact h

/-- Disjoint union of `G₁` on `Fin (k + 1)` and `G₂` on `Fin (m + 1)` plus the single boundary
edge `(0, k + m + 1)` on `Fin (k + m + 2)`. -/
private def bridgeGlue {k m : ℕ} (G₁ : SimpleGraph (Fin (k + 1))) (G₂ : SimpleGraph (Fin (m + 1))) :
    SimpleGraph (Fin (k + m + 2)) where
  Adj u v :=
    (u = 0 ∧ v = Fin.last (k + m + 1)) ∨ (u = Fin.last (k + m + 1) ∧ v = 0) ∨
    (∃ (hu : u.val ≤ k) (hv : v.val ≤ k), G₁.Adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩) ∨
    (∃ (hu : k + 1 ≤ u.val) (hv : k + 1 ≤ v.val), G₂.Adj ⟨u.val - (k + 1), by omega⟩ ⟨v.val - (k + 1), by omega⟩)
  symm := ⟨fun u v h => by
    rcases h with h | h | ⟨hu, hv, h1⟩ | ⟨hu, hv, h2⟩
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hv, hu, h1.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hv, hu, h2.symm⟩))⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hu, _, h1⟩ | ⟨hu, _, h2⟩
    · have := congrArg Fin.val (h1.symm.trans h2); simp at this
    · have := congrArg Fin.val (h1.symm.trans h2); simp at this
    · exact G₁.loopless.irrefl _ h1
    · exact G₂.loopless.irrefl _ h2⟩

private lemma bridgeGlue_adj {k m : ℕ} (G₁ : SimpleGraph (Fin (k + 1)))
    (G₂ : SimpleGraph (Fin (m + 1))) (u v : Fin (k + m + 2)) :
    (bridgeGlue G₁ G₂).Adj u v ↔
      (u = 0 ∧ v = Fin.last (k + m + 1)) ∨ (u = Fin.last (k + m + 1) ∧ v = 0) ∨
      (∃ (hu : u.val ≤ k) (hv : v.val ≤ k), G₁.Adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩) ∨
      (∃ (hu : k + 1 ≤ u.val) (hv : k + 1 ≤ v.val),
        G₂.Adj ⟨u.val - (k + 1), by omega⟩ ⟨v.val - (k + 1), by omega⟩) := Iff.rfl

private lemma bridgeGlue_connected {k m : ℕ} {G₁ : SimpleGraph (Fin (k + 1))}
    {G₂ : SimpleGraph (Fin (m + 1))} (h1 : G₁.Connected) (h2 : G₂.Connected) :
    (bridgeGlue G₁ G₂).Connected := by
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hedge : (bridgeGlue G₁ G₂).Reachable 0 (Fin.last (k + m + 1)) :=
    SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩)
  have hreach0 : ∀ w : Fin (k + m + 2), (bridgeGlue G₁ G₂).Reachable w 0 := by
    intro w
    by_cases hw : w.val ≤ k
    · obtain ⟨p⟩ := h1 ⟨w.val, by omega⟩ 0
      let hhom : G₁ →g bridgeGlue G₁ G₂ :=
        ⟨fun a => ⟨a.val, by omega⟩, fun {a b} hab =>
          (bridgeGlue_adj G₁ G₂ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, hab⟩)))⟩
      have hr : (bridgeGlue G₁ G₂).Reachable ⟨w.val, by omega⟩ ⟨(0 : Fin (k + 1)).val, by omega⟩ :=
        (p.map hhom).reachable
      simpa using hr
    · obtain ⟨p⟩ := h2 ⟨w.val - (k + 1), by omega⟩ (Fin.last m)
      let hhom : G₂ →g bridgeGlue G₁ G₂ :=
        ⟨fun a => ⟨k + 1 + a.val, by omega⟩, fun {a b} hab =>
          (bridgeGlue_adj G₁ G₂ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by
            simpa [Nat.add_sub_cancel_left] using hab⟩)))⟩
      have hr : (bridgeGlue G₁ G₂).Reachable ⟨k + 1 + (w.val - (k + 1)), by omega⟩
          ⟨k + 1 + (Fin.last m).val, by omega⟩ := (p.map hhom).reachable
      have hw1 : (⟨k + 1 + (w.val - (k + 1)), by omega⟩ : Fin (k + m + 2)) = w := Fin.ext (by dsimp; omega)
      have hw2 : (⟨k + 1 + (Fin.last m).val, by omega⟩ : Fin (k + m + 2)) = Fin.last (k + m + 1) := by
        ext; simp; omega
      rw [hw1, hw2] at hr
      exact hr.trans hedge.symm
  exact (hreach0 u).trans (hreach0 v).symm

private lemma bridgeGlue_nc {k m : ℕ} {G₁ : SimpleGraph (Fin (k + 1))}
    {G₂ : SimpleGraph (Fin (m + 1))} (h1 : IsNoncrossing G₁) (h2 : IsNoncrossing G₂) :
    IsNoncrossing (bridgeGlue G₁ G₂) := by
  intro a b c d hac hcb hbd hab hcd
  have hlt1 : a.val < c.val := hac
  have hlt2 : c.val < b.val := hcb
  have hlt3 : b.val < d.val := hbd
  rcases hab with ⟨ha0, hbl⟩ | ⟨hal, hb0⟩ | ⟨ha, hb, hab1⟩ | ⟨ha, hb, hab2⟩
  · have : b.val = k + m + 1 := congrArg Fin.val hbl; omega
  · have : b.val = 0 := congrArg Fin.val hb0; omega
  · rcases hcd with ⟨hc0, hdl⟩ | ⟨hcl, hd0⟩ | ⟨hc, hd, hcd1⟩ | ⟨hc, hd, hcd2⟩
    · have : c.val = 0 := congrArg Fin.val hc0; omega
    · have : d.val = 0 := congrArg Fin.val hd0; omega
    · exact h1 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ ⟨c.val, by omega⟩ ⟨d.val, by omega⟩
        (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
        hab1 hcd1
    · omega
  · rcases hcd with ⟨hc0, hdl⟩ | ⟨hcl, hd0⟩ | ⟨hc, hd, hcd1⟩ | ⟨hc, hd, hcd2⟩
    · have : c.val = 0 := congrArg Fin.val hc0; omega
    · have : d.val = 0 := congrArg Fin.val hd0; omega
    · omega
    · exact h2 ⟨a.val - (k + 1), by omega⟩ ⟨b.val - (k + 1), by omega⟩
        ⟨c.val - (k + 1), by omega⟩ ⟨d.val - (k + 1), by omega⟩
        (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
        hab2 hcd2

private lemma bridgeGlue_tf {k m : ℕ} {G₁ : SimpleGraph (Fin (k + 1))}
    {G₂ : SimpleGraph (Fin (m + 1))} (h1 : IsTriangleFree G₁) (h2 : IsTriangleFree G₂) :
    IsTriangleFree (bridgeGlue G₁ G₂) := by
  intro u v w huv hvw huw
  have hdisj : ∀ a b : Fin (k + m + 2), (bridgeGlue G₁ G₂).Adj a b →
      (a = 0 ∧ b = Fin.last (k + m + 1)) ∨ (a = Fin.last (k + m + 1) ∧ b = 0) ∨
      (a.val ≤ k ∧ b.val ≤ k) ∨ (k + 1 ≤ a.val ∧ k + 1 ≤ b.val) := by
    rintro a b (h | h | ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ha, hb⟩))
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu1, hv1, huv1⟩ | ⟨hu1, hv1, huv2⟩
  · rcases hdisj _ _ hvw with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, hw⟩
    · have := congrArg Fin.val h; simp at this
    · subst h; exact (bridgeGlue G₁ G₂).loopless.irrefl 0 huw
    · simp at h
    · rcases hdisj _ _ huw with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, hw2⟩ | ⟨h, _⟩
      · subst h; exact (bridgeGlue G₁ G₂).loopless.irrefl _ hvw
      · have := congrArg Fin.val h; simp at this
      · omega
      · simp at h
  · rcases hdisj _ _ hvw with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, hw2⟩ | ⟨h, _⟩
    · subst h; exact (bridgeGlue G₁ G₂).loopless.irrefl _ huw
    · have := congrArg Fin.val h; simp at this
    · rcases hdisj _ _ huw with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, hw⟩
      · have := congrArg Fin.val h; simp at this
      · subst h; exact (bridgeGlue G₁ G₂).loopless.irrefl 0 hvw
      · simp at h
      · omega
    · simp at h
  · rcases hvw with ⟨hv0, rfl⟩ | ⟨hvl, hw0⟩ | ⟨_, hw1, hvw1⟩ | ⟨hv2, _, _⟩
    · rcases hdisj _ _ huw with ⟨rfl, _⟩ | ⟨hul, _⟩ | ⟨_, hwl⟩ | ⟨hu2, _⟩
      · subst hv0; exact G₁.loopless.irrefl _ huv1
      · subst hul; simp at hu1
      · simp at hwl
      · omega
    · subst hvl; simp at hv1
    · rcases huw with ⟨_, hwl⟩ | ⟨hul, _⟩ | ⟨_, _, huw1⟩ | ⟨hu2, _, _⟩
      · subst hwl; simp at hw1
      · subst hul; simp at hu1
      · exact h1 ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ ⟨w.val, by omega⟩ huv1 hvw1 huw1
      · omega
    · omega
  · rcases hvw with ⟨hv0, _⟩ | ⟨hvl, rfl⟩ | ⟨hv2, _, _⟩ | ⟨_, hw1, hvw2⟩
    · subst hv0; simp at hv1
    · rcases hdisj _ _ huw with ⟨hu0, _⟩ | ⟨rfl, _⟩ | ⟨hu2, _⟩ | ⟨_, hw2⟩
      · subst hu0; simp at hu1
      · subst hvl; exact G₂.loopless.irrefl _ huv2
      · omega
      · simp at hw2
    · omega
    · rcases huw with ⟨hu0, _⟩ | ⟨_, hw0⟩ | ⟨hu2, _, _⟩ | ⟨_, _, huw2⟩
      · subst hu0; simp at hu1
      · subst hw0; simp at hw1
      · omega
      · exact h2 ⟨u.val - (k + 1), by omega⟩ ⟨v.val - (k + 1), by omega⟩ ⟨w.val - (k + 1), by omega⟩
          huv2 hvw2 huw2

/-- Helper: largest neighbor of vertex `0` in a connected graph on `Fin (n + 2)`, shifted by `1`
into `Fin (n + 1)`. -/
private noncomputable def maxNbr {n : ℕ} (G : Good (n + 2)) : Fin (n + 1) :=
  letI := Classical.decRel G.1.Adj
  let nbrs : Finset (Fin (n + 2)) := Finset.univ.filter (G.1.Adj 0)
  have hne : nbrs.Nonempty := by
    obtain ⟨p⟩ := G.2.1 0 (Fin.last (n + 1))
    cases p with
    | cons hab _ => exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  let M : Fin (n + 2) := nbrs.max' hne
  ⟨M.val - 1, by have := M.isLt; omega⟩

private lemma maxNbr_spec {n : ℕ} (G : Good (n + 2)) :
    G.1.Adj 0 ⟨(maxNbr G).val + 1, by have := (maxNbr G).isLt; omega⟩ ∧
    ∀ v : Fin (n + 2), G.1.Adj 0 v → v.val ≤ (maxNbr G).val + 1 := by
  classical
  let nbrs : Finset (Fin (n + 2)) := Finset.univ.filter (G.1.Adj 0)
  have hne : nbrs.Nonempty := by
    obtain ⟨p⟩ := G.2.1 0 (Fin.last (n + 1))
    cases p with
    | cons hab _ => exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  let M : Fin (n + 2) := nbrs.max' hne
  have hM_adj : G.1.Adj 0 M := (Finset.mem_filter.mp (Finset.max'_mem nbrs hne)).2
  have hM_pos : 1 ≤ M.val := by
    by_contra h0
    have : M = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [this] at hM_adj
    exact G.1.loopless.irrefl 0 hM_adj
  have hM_val : (maxNbr G).val + 1 = M.val := by
    have : (maxNbr G).val = M.val - 1 := by
      simp only [maxNbr]
      congr 2
    omega
  constructor
  · have hMeq : (⟨(maxNbr G).val + 1, by have := (maxNbr G).isLt; omega⟩ : Fin (n + 2)) = M :=
      Fin.ext hM_val
    rw [hMeq]
    exact hM_adj
  · intro v hv
    have hle : v ≤ M := Finset.le_max' nbrs v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    rw [hM_val]
    exact hle

private lemma maxNbr_eq_of_spec {n : ℕ} (G : Good (n + 2)) (k : Fin (n + 1))
    (hadj : G.1.Adj 0 ⟨k.val + 1, by have := k.isLt; omega⟩)
    (hmax : ∀ v : Fin (n + 2), G.1.Adj 0 v → v.val ≤ k.val + 1) :
    maxNbr G = k := by
  have hsp := maxNbr_spec G
  have h1 : (maxNbr G).val + 1 ≤ k.val + 1 := hmax _ hsp.1
  have h2 : k.val + 1 ≤ (maxNbr G).val + 1 := hsp.2 _ hadj
  exact Fin.ext (by omega)

/-- Bijection 1: farthest-neighbor decomposition at the largest neighbor of vertex `0`. -/
private lemma card_good_farthest (n : ℕ) :
    Nat.card (Good (n + 2)) =
      ∑ k ∈ Finset.range (n + 1), Nat.card (WithEdge k) * Nat.card (Good (n + 1 - k)) := by
  have hfib : Nat.card (Good (n + 2)) =
      ∑ k : Fin (n + 1), Nat.card {G : Good (n + 2) // maxNbr G = k} := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv maxNbr).symm
  rw [hfib]
  have hterm : ∀ k : Fin (n + 1),
      Nat.card {G : Good (n + 2) // maxNbr G = k} =
        Nat.card (WithEdge k.val) * Nat.card (Good (n + 1 - k.val)) := by
    intro k
    rw [← Nat.card_prod]
    apply Nat.card_congr
    have hlen2 : n - k.val + 1 = n + 1 - k.val := by have := k.isLt; omega
    have heq_len : (k.val + 1) + (n - k.val) + 1 = n + 2 := by have := k.isLt; omega
    let fwd : {G : Good (n + 2) // maxNbr G = k} → WithEdge k.val × Good (n + 1 - k.val) :=
      fun ⟨G, hmk⟩ =>
        have hsp := maxNbr_spec G
        have hM_adj : G.1.Adj 0 ⟨k.val + 1, by have := k.isLt; omega⟩ := by
          simpa [hmk] using hsp.1
        have hM_max : ∀ v : Fin (n + 2), G.1.Adj 0 v → v.val ≤ k.val + 1 := by
          simpa [hmk] using hsp.2
        have hnocross : ∀ u v : Fin (n + 2), G.1.Adj u v →
            (u.val ≤ k.val + 1 ∧ v.val ≤ k.val + 1) ∨ (k.val + 1 ≤ u.val ∧ k.val + 1 ≤ v.val) := by
          intro u v huv
          by_contra h
          have hlt : (u.val < k.val + 1 ∧ k.val + 1 < v.val) ∨
              (v.val < k.val + 1 ∧ k.val + 1 < u.val) := by omega
          rcases hlt with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · by_cases hu0 : u = 0
            · subst hu0; have := hM_max v huv; omega
            · exact G.2.2.1 0 ⟨k.val + 1, by have := k.isLt; omega⟩ u v
                (Fin.pos_of_ne_zero hu0) hu hv hM_adj huv
          · by_cases hv0 : v = 0
            · subst hv0; have := hM_max u huv.symm; omega
            · exact G.2.2.1 0 ⟨k.val + 1, by have := k.isLt; omega⟩ v u
                (Fin.pos_of_ne_zero hv0) hv hu hM_adj huv.symm
        let Gc : SimpleGraph (Fin ((k.val + 1) + (n - k.val) + 1)) := G.1.comap (Fin.cast heq_len)
        have hGc_conn : Gc.Connected := comap_cast_connected heq_len G.2.1
        have hsp_c := split_connected hGc_conn (fun u v huv => hnocross _ _ huv)
        let G₁ : SimpleGraph (Fin (k.val + 2)) := restrictInterval G.1 0 (by have := k.isLt; omega)
        let G₂ : SimpleGraph (Fin (n + 1 - k.val)) := restrictInterval G.1 (k.val + 1) (by have := k.isLt; omega)
        have hG1_conn : G₁.Connected := by
          refine SimpleGraph.Connected.mk fun u v => ?_
          obtain ⟨p⟩ := hsp_c.1 u v
          exact p.reachable
        have hG2_conn : G₂.Connected := by
          have : Nonempty (Fin (n + 1 - k.val)) := ⟨⟨0, by have := k.isLt; omega⟩⟩
          refine SimpleGraph.Connected.mk fun u v => ?_
          obtain ⟨p⟩ := hsp_c.2 (Fin.cast hlen2.symm u) (Fin.cast hlen2.symm v)
          let hhom : restrictInterval Gc (k.val + 1) (show (k.val + 1) + (n - k.val + 1) ≤ (k.val + 1) + (n - k.val) + 1 by omega) →g G₂ :=
            ⟨Fin.cast hlen2, fun {a b} hab => hab⟩
          have hr : G₂.Reachable (Fin.cast hlen2 (Fin.cast hlen2.symm u))
              (Fin.cast hlen2 (Fin.cast hlen2.symm v)) := (p.map hhom).reachable
          simpa using hr
        have hG1_edge : G₁.Adj 0 (Fin.last (k.val + 1)) := by
          simp only [G₁, restrictInterval, SimpleGraph.comap_adj, zero_add]
          exact hM_adj
        (⟨G₁, hG1_conn, restrictInterval_nc G.2.2.1 0 _, restrictInterval_tf G.2.2.2 0 _, hG1_edge⟩,
         ⟨G₂, hG2_conn, restrictInterval_nc G.2.2.1 (k.val + 1) _, restrictInterval_tf G.2.2.2 (k.val + 1) _⟩)
    let bwd : WithEdge k.val × Good (n + 1 - k.val) → {G : Good (n + 2) // maxNbr G = k} :=
      fun ⟨⟨G₁, h1c, h1nc, h1tf, h1e⟩, ⟨G₂, h2c, h2nc, h2tf⟩⟩ =>
        let G₂' : SimpleGraph (Fin (n - k.val + 1)) := G₂.comap (Fin.cast hlen2)
        have h2'c : G₂'.Connected := comap_cast_connected hlen2 h2c
        have h2'nc : IsNoncrossing G₂' := fun a b c d h1 h2 h3 hab hcd =>
          h2nc (Fin.cast hlen2 a) (Fin.cast hlen2 b) (Fin.cast hlen2 c) (Fin.cast hlen2 d) h1 h2 h3 hab hcd
        have h2'tf : IsTriangleFree G₂' := fun u v w huv hvw huw =>
          h2tf (Fin.cast hlen2 u) (Fin.cast hlen2 v) (Fin.cast hlen2 w) huv hvw huw
        let Gg : SimpleGraph (Fin ((k.val + 1) + (n - k.val) + 1)) := glueAt G₁ G₂'
        let G : SimpleGraph (Fin (n + 2)) := Gg.comap (Fin.cast heq_len.symm)
        have hGc : G.Connected := comap_cast_connected heq_len.symm (glueAt_connected h1c h2'c)
        have hGnc : IsNoncrossing G := fun a b c d h1 h2 h3 hab hcd =>
          glueAt_nc h1nc h2'nc (Fin.cast heq_len.symm a) (Fin.cast heq_len.symm b)
            (Fin.cast heq_len.symm c) (Fin.cast heq_len.symm d) h1 h2 h3 hab hcd
        have hGtf : IsTriangleFree G := fun u v w huv hvw huw =>
          glueAt_tf h1tf h2'tf (Fin.cast heq_len.symm u) (Fin.cast heq_len.symm v)
            (Fin.cast heq_len.symm w) huv hvw huw
        have hmk : maxNbr ⟨G, hGc, hGnc, hGtf⟩ = k := by
          apply maxNbr_eq_of_spec
          · rw [show G.Adj _ _ ↔ (glueAt G₁ G₂').Adj _ _ from Iff.rfl, glueAt_adj]
            exact Or.inl ⟨by simp, by simp, h1e⟩
          · intro v hv
            simp only [G, Gg, SimpleGraph.comap_adj, glueAt_adj] at hv
            rcases hv with ⟨_, hv, _⟩ | ⟨h0, _, _⟩
            · exact hv
            · simp at h0
        ⟨⟨G, hGc, hGnc, hGtf⟩, hmk⟩
    refine ⟨fwd, bwd, ?_, ?_⟩
    · intro ⟨G, hmk⟩
      apply Subtype.ext
      apply Subtype.ext
      ext u v
      have hsp := maxNbr_spec G
      have hM_adj : G.1.Adj 0 ⟨k.val + 1, by have := k.isLt; omega⟩ := by
        simpa [hmk] using hsp.1
      have hM_max : ∀ w : Fin (n + 2), G.1.Adj 0 w → w.val ≤ k.val + 1 := by
        simpa [hmk] using hsp.2
      simp only [fwd, bwd, SimpleGraph.comap_adj, glueAt_adj, restrictInterval, zero_add, Fin.val_cast]
      constructor
      · rintro (⟨hu, hv, h⟩ | ⟨hu, hv, h⟩)
        · exact h
        · convert h using 1 <;> (ext; dsimp; omega)
      · intro huv
        have hnoc : (u.val ≤ k.val + 1 ∧ v.val ≤ k.val + 1) ∨
            (k.val + 1 ≤ u.val ∧ k.val + 1 ≤ v.val) := by
          by_contra h
          have hlt : (u.val < k.val + 1 ∧ k.val + 1 < v.val) ∨
              (v.val < k.val + 1 ∧ k.val + 1 < u.val) := by omega
          rcases hlt with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · by_cases hu0 : u = 0
            · subst hu0; have := hM_max v huv; omega
            · exact G.2.2.1 0 ⟨k.val + 1, by have := k.isLt; omega⟩ u v
                (Fin.pos_of_ne_zero hu0) hu hv hM_adj huv
          · by_cases hv0 : v = 0
            · subst hv0; have := hM_max u huv.symm; omega
            · exact G.2.2.1 0 ⟨k.val + 1, by have := k.isLt; omega⟩ v u
                (Fin.pos_of_ne_zero hv0) hv hu hM_adj huv.symm
        rcases hnoc with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨hu, hv, huv⟩
        · refine Or.inr ⟨hu, hv, ?_⟩
          convert huv using 1 <;> (ext; dsimp; omega)
    · rintro ⟨⟨G₁, h1c, h1nc, h1tf, h1e⟩, ⟨G₂, h2c, h2nc, h2tf⟩⟩
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · ext u v
        simp only [fwd, bwd, restrictInterval, SimpleGraph.comap_adj, glueAt_adj, zero_add, Fin.val_cast]
        constructor
        · rintro (⟨_, _, h⟩ | ⟨hu, hv, h⟩)
          · exact h
          · have hu' : u.val = k.val + 1 := by have := u.isLt; omega
            have hv' : v.val = k.val + 1 := by have := v.isLt; omega
            exact absurd (Fin.ext (by dsimp; omega)) (G₂.ne_of_adj h)
        · intro huv
          exact Or.inl ⟨by have := u.isLt; omega, by have := v.isLt; omega, huv⟩
      · ext u v
        simp only [fwd, bwd, restrictInterval, SimpleGraph.comap_adj, glueAt_adj, Fin.val_cast]
        constructor
        · rintro (⟨hu, hv, h⟩ | ⟨_, _, h⟩)
          · have hu' : u.val = 0 := by omega
            have hv' : v.val = 0 := by omega
            exact absurd (Fin.ext (by dsimp; omega)) (G₁.ne_of_adj h)
          · convert h using 1 <;> (ext; dsimp; omega)
        · intro huv
          refine Or.inr ⟨by omega, by omega, ?_⟩
          convert huv using 1 <;> (ext; dsimp; omega)
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => Nat.card (WithEdge k) * Nat.card (Good (n + 1 - k))) (n + 1)]

/-- Partition of `Good (n + 2)` into `WithEdge n`, `NoEdgeOk n`, and `NoEdgeBad n`. -/
private lemma card_good_split (n : ℕ) :
    Nat.card (Good (n + 2)) =
      Nat.card (WithEdge n) + Nat.card (NoEdgeOk n) + Nat.card (NoEdgeBad n) := by
  classical
  have heq : Good (n + 2) ≃ (WithEdge n ⊕ NoEdgeOk n) ⊕ NoEdgeBad n :=
    { toFun := fun G =>
        if h : G.1.Adj 0 (Fin.last (n + 1)) then
          Sum.inl (Sum.inl ⟨G.1, G.2.1, G.2.2.1, G.2.2.2, h⟩)
        else if hc : ∃ w : Fin (n + 2), G.1.Adj 0 w ∧ G.1.Adj w (Fin.last (n + 1)) then
          Sum.inr ⟨G.1, G.2.1, G.2.2.1, G.2.2.2, h, hc⟩
        else
          Sum.inl (Sum.inr ⟨G.1, G.2.1, G.2.2.1, G.2.2.2, h,
            fun w ⟨hw1, hw2⟩ => hc ⟨w, hw1, hw2⟩⟩)
      invFun := fun x =>
        match x with
        | Sum.inl (Sum.inl G) => ⟨G.1, G.2.1, G.2.2.1, G.2.2.2.1⟩
        | Sum.inl (Sum.inr G) => ⟨G.1, G.2.1, G.2.2.1, G.2.2.2.1⟩
        | Sum.inr G => ⟨G.1, G.2.1, G.2.2.1, G.2.2.2.1⟩
      left_inv := fun G => by
        by_cases h : G.1.Adj 0 (Fin.last (n + 1))
        · simp [h]
        · by_cases hc : ∃ w : Fin (n + 2), G.1.Adj 0 w ∧ G.1.Adj w (Fin.last (n + 1))
          · simp [h, hc]
          · simp [h, hc]
      right_inv := fun x => by
        rcases x with (G | G) | G
        · simp [G.2.2.2.2]
        · have h1 : ¬ G.1.Adj 0 (Fin.last (n + 1)) := G.2.2.2.2.1
          have h2 : ¬ ∃ w : Fin (n + 2), G.1.Adj 0 w ∧ G.1.Adj w (Fin.last (n + 1)) := by
            rintro ⟨w, hw1, hw2⟩; exact G.2.2.2.2.2 w ⟨hw1, hw2⟩
          simp [h1, h2]
        · simp [G.2.2.2.2.1, G.2.2.2.2.2] }
  rw [Nat.card_congr heq, Nat.card_sum, Nat.card_sum]

/-- Delete the boundary edge `(0, n + 1)` from a graph on `Fin (n + 2)`. -/
private def delBoundary {n : ℕ} (G : SimpleGraph (Fin (n + 2))) : SimpleGraph (Fin (n + 2)) :=
  G.deleteEdges {s(0, Fin.last (n + 1))}

/-- Add the boundary edge `(0, n + 1)` to a graph on `Fin (n + 2)`. -/
private def addBoundary {n : ℕ} (G : SimpleGraph (Fin (n + 2))) : SimpleGraph (Fin (n + 2)) where
  Adj u v := G.Adj u v ∨ (u = 0 ∧ v = Fin.last (n + 1)) ∨ (u = Fin.last (n + 1) ∧ v = 0)
  symm := ⟨fun u v h => by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.loopless.irrefl u h
    · have := congrArg Fin.val (h1.symm.trans h2); simp at this
    · have := congrArg Fin.val (h1.symm.trans h2); simp at this⟩

private lemma addBoundary_adj {n : ℕ} (G : SimpleGraph (Fin (n + 2))) (u v : Fin (n + 2)) :
    (addBoundary G).Adj u v ↔
      G.Adj u v ∨ (u = 0 ∧ v = Fin.last (n + 1)) ∨ (u = Fin.last (n + 1) ∧ v = 0) :=
  Iff.rfl

private lemma delBoundary_adj {n : ℕ} (G : SimpleGraph (Fin (n + 2))) (u v : Fin (n + 2)) :
    (delBoundary G).Adj u v ↔
      G.Adj u v ∧ ¬ ((u = 0 ∧ v = Fin.last (n + 1)) ∨ (u = Fin.last (n + 1) ∧ v = 0)) := by
  simp only [delBoundary, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]

private lemma delBoundary_nc {n : ℕ} {G : SimpleGraph (Fin (n + 2))} (h : IsNoncrossing G) :
    IsNoncrossing (delBoundary G) :=
  fun a b c d h1 h2 h3 hab hcd => h a b c d h1 h2 h3 ((delBoundary_adj G a b).mp hab).1
    ((delBoundary_adj G c d).mp hcd).1

private lemma delBoundary_tf {n : ℕ} {G : SimpleGraph (Fin (n + 2))} (h : IsTriangleFree G) :
    IsTriangleFree (delBoundary G) :=
  fun u v w huv hvw huw => h u v w ((delBoundary_adj G u v).mp huv).1
    ((delBoundary_adj G v w).mp hvw).1 ((delBoundary_adj G u w).mp huw).1

private lemma addBoundary_connected {n : ℕ} {G : SimpleGraph (Fin (n + 2))} (h : G.Connected) :
    (addBoundary G).Connected := by
  refine SimpleGraph.Connected.mk fun u v => ?_
  obtain ⟨p⟩ := h u v
  let hhom : G →g addBoundary G := ⟨id, fun hab => (addBoundary_adj G _ _).mpr (Or.inl hab)⟩
  simpa [hhom] using (p.map hhom).reachable

private lemma addBoundary_nc {n : ℕ} {G : SimpleGraph (Fin (n + 2))} (h : IsNoncrossing G) :
    IsNoncrossing (addBoundary G) := by
  intro a b c d hac hcb hbd hab hcd
  have hlt1 : a.val < c.val := hac
  have hlt2 : c.val < b.val := hcb
  have hlt3 : b.val < d.val := hbd
  have hd : d.val ≤ n + 1 := by omega
  rw [addBoundary_adj] at hab hcd
  rcases hab with hab | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · rcases hcd with hcd | ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact h a b c d hac hcb hbd hab hcd
    · simp at hlt1
    · simp at hlt3
  · simp at hlt3; omega
  · simp at hlt2

private lemma addBoundary_tf {n : ℕ} {G : SimpleGraph (Fin (n + 2))}
    (htf : IsTriangleFree G) (hnoc : ∀ w : Fin (n + 2), G.Adj 0 w → ¬ G.Adj w (Fin.last (n + 1))) :
    IsTriangleFree (addBoundary G) := by
  intro u v w huv hvw huw
  rw [addBoundary_adj] at huv hvw huw
  rcases huv with huv | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hvw with hvw | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases huw with huw | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact htf u v w huv hvw huw
      · exact hnoc v huv hvw
      · exact hnoc v hvw.symm huv.symm
    · rcases huw with huw | ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hnoc u huv.symm huw
      · subst h1; exact G.loopless.irrefl 0 huv
      · have := congrArg Fin.val h2; simp at this
    · rcases huw with huw | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hnoc u huw.symm huv
      · have := congrArg Fin.val h2; simp at this
      · subst h1; exact G.loopless.irrefl _ huv
  · rcases hvw with hvw | ⟨h1, _⟩ | ⟨_, rfl⟩
    · rcases huw with huw | ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hnoc w huw hvw.symm
      · exact G.loopless.irrefl _ hvw
      · have := congrArg Fin.val h1; simp at this
    · have := congrArg Fin.val h1; simp at this
    · exact (addBoundary G).loopless.irrefl 0 huw
  · rcases hvw with hvw | ⟨_, rfl⟩ | ⟨h1, _⟩
    · rcases huw with huw | ⟨h1, _⟩ | ⟨_, rfl⟩
      · exact hnoc w hvw huw.symm
      · have := congrArg Fin.val h1; simp at this
      · exact G.loopless.irrefl _ hvw
    · exact (addBoundary G).loopless.irrefl _ huw
    · have := congrArg Fin.val h1; simp at this

/-- For a bridge graph `G ∈ WithEdge n` (i.e. `¬ (delBoundary G).Connected`), the largest vertex
reachable from `0` in `delBoundary G`, as an element of `Fin (n + 1)`. -/
private noncomputable def cutIdx {n : ℕ}
    (G : {G : WithEdge n // ¬ (delBoundary G.1).Connected}) : Fin (n + 1) :=
  letI := Classical.decPred (fun v : Fin (n + 2) => (delBoundary G.1.1).Reachable v 0)
  let S : Finset (Fin (n + 2)) := Finset.univ.filter (fun v => (delBoundary G.1.1).Reachable v 0)
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.rfl⟩⟩
  let M : Fin (n + 2) := S.max' hne
  have hM_lt : M.val < n + 1 := by
    have hM_r : (delBoundary G.1.1).Reachable M 0 := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    have hlt := M.isLt
    by_contra hge
    have hMeq : M = Fin.last (n + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hMeq] at hM_r
    apply G.2
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hr : ∀ w : Fin (n + 2), (delBoundary G.1.1).Reachable w 0 := fun w => by
      rcases reachable_after_del_edge G.1.2.1 0 (Fin.last (n + 1)) w with h | h
      · exact h
      · exact h.trans hM_r
    exact (hr u).trans (hr v).symm
  ⟨M.val, hM_lt⟩

/-- Key interval lemma: in a bridge graph `G ∈ WithEdge n`, the `0`-component of `delBoundary G`
is the exact initial segment `{v | v.val ≤ (cutIdx G).val}`. -/
private lemma bridge_component_iff {n : ℕ}
    (G : {G : WithEdge n // ¬ (delBoundary G.1).Connected}) (v : Fin (n + 2)) :
    (delBoundary G.1.1).Reachable v 0 ↔ v.val ≤ (cutIdx G).val := by
  classical
  let G' := delBoundary G.1.1
  let S : Finset (Fin (n + 2)) := Finset.univ.filter (fun w => G'.Reachable w 0)
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.rfl⟩⟩
  let M : Fin (n + 2) := S.max' hne
  have hM_val : (cutIdx G).val = M.val := by
    simp only [cutIdx]
    congr 2
    ext x
    simp [S, G']
  rw [hM_val]
  have hM_r : G'.Reachable M 0 := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  have hM_lt : M.val < n + 1 := by
    rw [← hM_val]; exact (cutIdx G).isLt
  constructor
  · intro hv
    exact Finset.le_max' S v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  · intro hvle
    by_contra hnotr
    have hv_last : G'.Reachable v (Fin.last (n + 1)) := by
      rcases reachable_after_del_edge G.1.2.1 0 (Fin.last (n + 1)) v with h | h
      · exact absurd h hnotr
      · exact h
    have hv_pos : 0 < v.val := by
      by_contra h0
      have : v = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      subst this
      exact hnotr SimpleGraph.Reachable.rfl
    have hv_lt_M : v.val < M.val := by
      by_contra hge
      have : v = M := Fin.ext (by omega)
      subst this
      exact hnotr hM_r
    obtain ⟨p1⟩ := hM_r.symm
    obtain ⟨a, b, hab_g', ha_lt, hb_ge, hb_r0⟩ :
        ∃ a b : Fin (n + 2), G'.Adj a b ∧ a.val < v.val ∧ v.val ≤ b.val ∧ G'.Reachable b 0 := by
      have hp1 : ∀ (x y : Fin (n + 2)) (q : G'.Walk x y), y = M → G'.Reachable x 0 → x.val < v.val →
          ∃ a b : Fin (n + 2), G'.Adj a b ∧ a.val < v.val ∧ v.val ≤ b.val ∧ G'.Reachable b 0 := by
        intro x y q
        induction q with
        | nil => intro hy _ hx; subst hy; omega
        | @cons x y z hxy q ih =>
          intro hz hxr hxlt
          have hyr : G'.Reachable y 0 := (SimpleGraph.Adj.reachable hxy).symm.trans hxr
          by_cases hylt : y.val < v.val
          · exact ih hz hyr hylt
          · exact ⟨x, y, hxy, hxlt, by omega, hyr⟩
      exact hp1 0 M p1 rfl SimpleGraph.Reachable.rfl hv_pos
    have hb_gt : v.val < b.val := by
      by_contra hle
      have : b = v := Fin.ext (by omega)
      subst this
      exact hnotr hb_r0
    have hb_le_M : b.val ≤ M.val :=
      Finset.le_max' S b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_r0⟩)
    have ha_r0 : G'.Reachable a 0 := (SimpleGraph.Adj.reachable hab_g').trans hb_r0
    obtain ⟨p2⟩ := hv_last
    obtain ⟨c, d, hcd_g', hc_in, hd_out, hd_not0⟩ :
        ∃ c d : Fin (n + 2), G'.Adj c d ∧ (a.val < c.val ∧ c.val < b.val) ∧
          ¬ (a.val < d.val ∧ d.val < b.val) ∧ ¬ G'.Reachable d 0 := by
      have hp2 : ∀ (x y : Fin (n + 2)) (q : G'.Walk x y), y = Fin.last (n + 1) →
          ¬ G'.Reachable x 0 → (a.val < x.val ∧ x.val < b.val) →
          ∃ c d : Fin (n + 2), G'.Adj c d ∧ (a.val < c.val ∧ c.val < b.val) ∧
            ¬ (a.val < d.val ∧ d.val < b.val) ∧ ¬ G'.Reachable d 0 := by
        intro x y q
        induction q with
        | nil => intro hy _ ⟨_, hxb⟩; subst hy; simp at hxb; omega
        | @cons x y z hxy q ih =>
          intro hz hxn hxin
          have hyn : ¬ G'.Reachable y 0 := fun hyr =>
            hxn ((SimpleGraph.Adj.reachable hxy).trans hyr)
          by_cases hyin : a.val < y.val ∧ y.val < b.val
          · exact ih hz hyn hyin
          · exact ⟨x, y, hxy, hxin, hyin, hyn⟩
      exact hp2 v (Fin.last (n + 1)) p2 rfl hnotr ⟨ha_lt, hb_gt⟩
    have hd_ne_a : d ≠ a := fun h => hd_not0 (h ▸ ha_r0)
    have hd_ne_b : d ≠ b := fun h => hd_not0 (h ▸ hb_r0)
    have hab : G.1.1.Adj a b := ((delBoundary_adj G.1.1 a b).mp hab_g').1
    have hcd : G.1.1.Adj c d := ((delBoundary_adj G.1.1 c d).mp hcd_g').1
    have hcases : d.val < a.val ∨ b.val < d.val := by
      have h1 : d.val ≠ a.val := fun h => hd_ne_a (Fin.ext h)
      have h2 : d.val ≠ b.val := fun h => hd_ne_b (Fin.ext h)
      omega
    rcases hcases with hda | hbd
    · exact G.1.2.2.1 d c a b hda hc_in.1 hc_in.2 hcd.symm hab
    · exact G.1.2.2.1 a b c d hc_in.1 hc_in.2 hbd hab hcd

/-- Bijection 2a: splitting `WithEdge n` by whether `(0, n + 1)` is a bridge. -/
private lemma card_withEdge_split (n : ℕ) :
    Nat.card (WithEdge n) =
      (∑ k ∈ Finset.range (n + 1), Nat.card (Good (k + 1)) * Nat.card (Good (n + 1 - k))) +
        Nat.card (NoEdgeOk n) := by
  classical
  have hsplit : WithEdge n ≃
      {G : WithEdge n // ¬ (delBoundary G.1).Connected} ⊕ NoEdgeOk n :=
    { toFun := fun G =>
        if h : (delBoundary G.1).Connected then
          Sum.inr ⟨delBoundary G.1, h, delBoundary_nc G.2.2.1, delBoundary_tf G.2.2.2.1,
            by simp [delBoundary_adj],
            fun w ⟨hw1, hw2⟩ =>
              G.2.2.2.1 0 w (Fin.last (n + 1))
                ((delBoundary_adj G.1 0 w).mp hw1).1
                ((delBoundary_adj G.1 w (Fin.last (n + 1))).mp hw2).1
                G.2.2.2.2⟩
        else
          Sum.inl ⟨G, h⟩
      invFun := fun x =>
        match x with
        | Sum.inl G => G.1
        | Sum.inr G => ⟨addBoundary G.1, addBoundary_connected G.2.1,
            addBoundary_nc G.2.2.1,
            addBoundary_tf G.2.2.2.1 (fun w hw1 hw2 => G.2.2.2.2.2 w ⟨hw1, hw2⟩),
            (addBoundary_adj G.1 0 (Fin.last (n + 1))).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      left_inv := fun G => by
        by_cases h : (delBoundary G.1).Connected
        · simp only [h, ↓reduceDIte]
          apply Subtype.ext
          ext u v
          simp only [addBoundary]
          constructor
          · rintro (hdel | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ((delBoundary_adj G.1 u v).mp hdel).1
            · exact G.2.2.2.2
            · exact G.2.2.2.2.symm
          · intro huv
            by_cases h0 : (u = 0 ∧ v = Fin.last (n + 1)) ∨ (u = Fin.last (n + 1) ∧ v = 0)
            · exact Or.inr h0
            · exact Or.inl ((delBoundary_adj G.1 u v).mpr ⟨huv, h0⟩)
        · simp [h]
      right_inv := fun x => by
        rcases x with G | G
        · simp [G.2]
        · have hdel : delBoundary (addBoundary G.1) = G.1 := by
            ext u v
            simp only [delBoundary_adj, addBoundary]
            constructor
            · rintro ⟨h | h | h, hne⟩
              · exact h
              · exact absurd (Or.inl h) hne
              · exact absurd (Or.inr h) hne
            · intro huv
              refine ⟨Or.inl huv, ?_⟩
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact G.2.2.2.2.1 huv
              · exact G.2.2.2.2.1 huv.symm
          have hc : (delBoundary (addBoundary G.1)).Connected := by rw [hdel]; exact G.2.1
          simp only [hc, ↓reduceDIte]
          congr 1
          exact Subtype.ext hdel }
  rw [Nat.card_congr hsplit, Nat.card_sum]
  congr 1
  have hfib : Nat.card {G : WithEdge n // ¬ (delBoundary G.1).Connected} =
      ∑ k : Fin (n + 1),
        Nat.card {G : {G : WithEdge n // ¬ (delBoundary G.1).Connected} // cutIdx G = k} := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv cutIdx).symm
  rw [hfib]
  have hterm : ∀ k : Fin (n + 1),
      Nat.card {G : {G : WithEdge n // ¬ (delBoundary G.1).Connected} // cutIdx G = k} =
        Nat.card (Good (k.val + 1)) * Nat.card (Good (n + 1 - k.val)) := by
    intro k
    rw [← Nat.card_prod]
    apply Nat.card_congr
    have hlen2 : n - k.val + 1 = n + 1 - k.val := by have := k.isLt; omega
    have heq_len : k.val + (n - k.val) + 2 = n + 2 := by have := k.isLt; omega
    let fwd : {G : {G : WithEdge n // ¬ (delBoundary G.1).Connected} // cutIdx G = k} →
        Good (k.val + 1) × Good (n + 1 - k.val) := fun ⟨G, hck⟩ =>
      have hcomp : ∀ v : Fin (n + 2), (delBoundary G.1.1).Reachable v 0 ↔ v.val ≤ k.val := by
        intro v; simpa [hck] using bridge_component_iff G v
      let G₁ : SimpleGraph (Fin (k.val + 1)) := restrictInterval G.1.1 0 (by have := k.isLt; omega)
      let G₂ : SimpleGraph (Fin (n + 1 - k.val)) :=
        restrictInterval G.1.1 (k.val + 1) (by have := k.isLt; omega)
      have hG1_conn : G₁.Connected := by
        refine SimpleGraph.Connected.mk fun u v => ?_
        have hu : (delBoundary G.1.1).Reachable ⟨u.val, by have := k.isLt; omega⟩ 0 :=
          (hcomp _).mpr (by have := u.isLt; dsimp; omega)
        have hv : (delBoundary G.1.1).Reachable ⟨v.val, by have := k.isLt; omega⟩ 0 :=
          (hcomp _).mpr (by have := v.isLt; dsimp; omega)
        obtain ⟨p⟩ := hu.trans hv.symm
        have hlift : ∀ {a b : Fin (n + 2)} (q : (delBoundary G.1.1).Walk a b),
            b = ⟨v.val, by have := k.isLt; omega⟩ →
            (ha : a.val ≤ k.val) → G₁.Reachable ⟨a.val, by omega⟩ v := by
          intro a b q
          induction q with
          | @nil a0 =>
            intro hb _
            have hveq : (⟨a0.val, by omega⟩ : Fin (k.val + 1)) = v :=
              Fin.ext (by simpa using congrArg Fin.val hb)
            rw [hveq]
          | @cons x y z hxy q ih =>
            intro hz hx
            have hyr : (delBoundary G.1.1).Reachable y 0 :=
              (SimpleGraph.Adj.reachable hxy).symm.trans ((hcomp x).mpr hx)
            have hy : y.val ≤ k.val := (hcomp y).mp hyr
            have hadj : G₁.Adj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ := by
              simpa [G₁, restrictInterval] using ((delBoundary_adj G.1.1 x y).mp hxy).1
            exact (SimpleGraph.Adj.reachable hadj).trans (ih hz hy)
        exact hlift p rfl (by have := u.isLt; dsimp; omega)
      have hG2_conn : G₂.Connected := by
        have : Nonempty (Fin (n + 1 - k.val)) := ⟨⟨0, by have := k.isLt; omega⟩⟩
        refine SimpleGraph.Connected.mk fun u v => ?_
        have hu : (delBoundary G.1.1).Reachable ⟨k.val + 1 + u.val, by omega⟩ (Fin.last (n + 1)) := by
          rcases reachable_after_del_edge G.1.2.1 0 (Fin.last (n + 1)) ⟨k.val + 1 + u.val, by omega⟩ with h | h
          · have := (hcomp _).mp h; dsimp at this; omega
          · exact h
        have hv : (delBoundary G.1.1).Reachable ⟨k.val + 1 + v.val, by omega⟩ (Fin.last (n + 1)) := by
          rcases reachable_after_del_edge G.1.2.1 0 (Fin.last (n + 1)) ⟨k.val + 1 + v.val, by omega⟩ with h | h
          · have := (hcomp _).mp h; dsimp at this; omega
          · exact h
        obtain ⟨p⟩ := hu.trans hv.symm
        have hlift : ∀ {a b : Fin (n + 2)} (q : (delBoundary G.1.1).Walk a b),
            b = ⟨k.val + 1 + v.val, by omega⟩ →
            (ha : k.val + 1 ≤ a.val) → G₂.Reachable ⟨a.val - (k.val + 1), by omega⟩ v := by
          intro a b q
          induction q with
          | @nil a0 =>
            intro hb _
            have hveq : (⟨a0.val - (k.val + 1), by omega⟩ : Fin (n + 1 - k.val)) = v :=
              Fin.ext (by have := congrArg Fin.val hb; dsimp at this ⊢; omega)
            rw [hveq]
          | @cons x y z hxy q ih =>
            intro hz hx
            have hy : k.val + 1 ≤ y.val := by
              by_contra hlt
              have hyr : (delBoundary G.1.1).Reachable y 0 := (hcomp y).mpr (by omega)
              have hxr : (delBoundary G.1.1).Reachable x 0 := (SimpleGraph.Adj.reachable hxy).trans hyr
              have := (hcomp x).mp hxr
              omega
            have hadj : G₂.Adj ⟨x.val - (k.val + 1), by omega⟩ ⟨y.val - (k.val + 1), by omega⟩ := by
              simp only [G₂, restrictInterval, SimpleGraph.comap_adj]
              have hx' : (⟨k.val + 1 + (x.val - (k.val + 1)), by omega⟩ : Fin (n + 2)) = x :=
                Fin.ext (by dsimp; omega)
              have hy' : (⟨k.val + 1 + (y.val - (k.val + 1)), by omega⟩ : Fin (n + 2)) = y :=
                Fin.ext (by dsimp; omega)
              rw [hx', hy']
              exact ((delBoundary_adj G.1.1 x y).mp hxy).1
            exact (SimpleGraph.Adj.reachable hadj).trans (ih hz hy)
        have hres := hlift p rfl (by dsimp; omega)
        have hueq : (⟨k.val + 1 + u.val - (k.val + 1), by omega⟩ : Fin (n + 1 - k.val)) = u :=
          Fin.ext (by dsimp; omega)
        rw [hueq] at hres
        exact hres
      (⟨G₁, hG1_conn, restrictInterval_nc G.1.2.2.1 0 _, restrictInterval_tf G.1.2.2.2.1 0 _⟩,
       ⟨G₂, hG2_conn, restrictInterval_nc G.1.2.2.1 (k.val + 1) _,
         restrictInterval_tf G.1.2.2.2.1 (k.val + 1) _⟩)
    let bwd : Good (k.val + 1) × Good (n + 1 - k.val) →
        {G : {G : WithEdge n // ¬ (delBoundary G.1).Connected} // cutIdx G = k} :=
      fun ⟨⟨G₁, h1c, h1nc, h1tf⟩, ⟨G₂, h2c, h2nc, h2tf⟩⟩ =>
        let G₂' : SimpleGraph (Fin (n - k.val + 1)) := G₂.comap (Fin.cast hlen2)
        have h2'c : G₂'.Connected := comap_cast_connected hlen2 h2c
        have h2'nc : IsNoncrossing G₂' := fun a b c d h1 h2 h3 hab hcd =>
          h2nc (Fin.cast hlen2 a) (Fin.cast hlen2 b) (Fin.cast hlen2 c) (Fin.cast hlen2 d) h1 h2 h3 hab hcd
        have h2'tf : IsTriangleFree G₂' := fun u v w huv hvw huw =>
          h2tf (Fin.cast hlen2 u) (Fin.cast hlen2 v) (Fin.cast hlen2 w) huv hvw huw
        let Gg : SimpleGraph (Fin (k.val + (n - k.val) + 2)) := bridgeGlue G₁ G₂'
        let G : SimpleGraph (Fin (n + 2)) := Gg.comap (Fin.cast heq_len.symm)
        have hGc : G.Connected := comap_cast_connected heq_len.symm (bridgeGlue_connected h1c h2'c)
        have hGnc : IsNoncrossing G := fun a b c d h1 h2 h3 hab hcd =>
          bridgeGlue_nc h1nc h2'nc (Fin.cast heq_len.symm a) (Fin.cast heq_len.symm b)
            (Fin.cast heq_len.symm c) (Fin.cast heq_len.symm d) h1 h2 h3 hab hcd
        have hGtf : IsTriangleFree G := fun u v w huv hvw huw =>
          bridgeGlue_tf h1tf h2'tf (Fin.cast heq_len.symm u) (Fin.cast heq_len.symm v)
            (Fin.cast heq_len.symm w) huv hvw huw
        have hGe : G.Adj 0 (Fin.last (n + 1)) := by
          rw [show G.Adj 0 (Fin.last (n + 1)) ↔ (bridgeGlue G₁ G₂').Adj _ _ from Iff.rfl, bridgeGlue_adj]
          refine Or.inl ⟨?_, ?_⟩
          · ext; simp
          · ext; simp [Fin.val_last]
        have hwalk_stay : ∀ {a b : Fin (n + 2)}, (delBoundary G).Walk a b → a.val ≤ k.val → b.val ≤ k.val := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons x y z hxy q ih =>
            intro hx
            have hy : y.val ≤ k.val := by
              have h1 := (delBoundary_adj G x y).mp hxy
              have h1' := (bridgeGlue_adj G₁ G₂' (Fin.cast heq_len.symm x) (Fin.cast heq_len.symm y)).mp h1.1
              rcases h1' with ⟨hx0, hyl⟩ | ⟨hxl, hy0⟩ | ⟨_, hyk, _⟩ | ⟨hxk, _, _⟩
              · exfalso; apply h1.2; left
                exact ⟨Fin.ext (by simpa using congrArg Fin.val hx0),
                  Fin.ext (by have := congrArg Fin.val hyl; simp at this ⊢; omega)⟩
              · exfalso; apply h1.2; right
                exact ⟨Fin.ext (by have := congrArg Fin.val hxl; simp at this ⊢; omega),
                  Fin.ext (by simpa using congrArg Fin.val hy0)⟩
              · exact hyk
              · simp at hxk; omega
            exact ih hy
        have hnotconn : ¬ (delBoundary G).Connected := by
          intro hc
          obtain ⟨p⟩ := hc 0 (Fin.last (n + 1))
          have hst := hwalk_stay p (by simp only [Fin.val_zero]; omega)
          have hlt := k.isLt
          simp only [Fin.val_last] at hst
          omega
        have hk_reach : (delBoundary G).Reachable ⟨k.val, by have := k.isLt; omega⟩ 0 := by
          obtain ⟨p⟩ := h1c ⟨k.val, by omega⟩ 0
          let hhom : G₁ →g delBoundary G :=
            ⟨fun a => ⟨a.val, by have := k.isLt; omega⟩, fun {a b} hab => by
              rw [delBoundary_adj]
              refine ⟨(bridgeGlue_adj G₁ G₂' _ _).mpr
                (Or.inr (Or.inr (Or.inl ⟨by simp; omega, by simp; omega, hab⟩))), ?_⟩
              rintro (⟨_, hbl⟩ | ⟨hal, _⟩)
              · have h1 := congrArg Fin.val hbl; have h2 := k.isLt; have h3 := b.isLt
                simp only [Fin.val_last] at h1; omega
              · have h1 := congrArg Fin.val hal; have h2 := k.isLt; have h3 := a.isLt
                simp only [Fin.val_last] at h1; omega⟩
          simpa [hhom] using (p.map hhom).reachable
        have hck : cutIdx ⟨⟨G, hGc, hGnc, hGtf, hGe⟩, hnotconn⟩ = k := by
          apply Fin.ext
          apply le_antisymm
          · have hr := (bridge_component_iff ⟨⟨G, hGc, hGnc, hGtf, hGe⟩, hnotconn⟩
              ⟨(cutIdx ⟨⟨G, hGc, hGnc, hGtf, hGe⟩, hnotconn⟩).val, by omega⟩).mpr le_rfl
            obtain ⟨p⟩ := hr.symm
            exact hwalk_stay p (by simp only [Fin.val_zero]; omega)
          · exact (bridge_component_iff ⟨⟨G, hGc, hGnc, hGtf, hGe⟩, hnotconn⟩
              ⟨k.val, by have := k.isLt; omega⟩).mp hk_reach
        ⟨⟨⟨G, hGc, hGnc, hGtf, hGe⟩, hnotconn⟩, hck⟩
    refine ⟨fwd, bwd, ?_, ?_⟩
    · intro ⟨G, hck⟩
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      ext u v
      have hcomp : ∀ w : Fin (n + 2), (delBoundary G.1.1).Reachable w 0 ↔ w.val ≤ k.val := by
        intro w; simpa [hck] using bridge_component_iff G w
      simp only [fwd, bwd, SimpleGraph.comap_adj, bridgeGlue_adj, restrictInterval, zero_add, Fin.val_cast]
      constructor
      · rintro (⟨hu0, hvl⟩ | ⟨hul, hv0⟩ | ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩)
        · have hu' : u = 0 := Fin.ext (by simpa using congrArg Fin.val hu0)
          have hv' : v = Fin.last (n + 1) := Fin.ext (by have := congrArg Fin.val hvl; simp at this ⊢; omega)
          rw [hu', hv']; exact G.1.2.2.2.2
        · have hu' : u = Fin.last (n + 1) := Fin.ext (by have := congrArg Fin.val hul; simp at this ⊢; omega)
          have hv' : v = 0 := Fin.ext (by simpa using congrArg Fin.val hv0)
          rw [hu', hv']; exact G.1.2.2.2.2.symm
        · exact h
        · convert h using 1 <;> (ext; dsimp; omega)
      · intro huv
        by_cases h0 : u = 0 ∧ v = Fin.last (n + 1)
        · exact Or.inl ⟨Fin.ext (by simp [h0.1]), Fin.ext (by simp [h0.2])⟩
        · by_cases h1 : u = Fin.last (n + 1) ∧ v = 0
          · exact Or.inr (Or.inl ⟨Fin.ext (by simp [h1.1]), Fin.ext (by simp [h1.2])⟩)
          · have hdel : (delBoundary G.1.1).Adj u v :=
              (delBoundary_adj G.1.1 u v).mpr ⟨huv, fun hc => hc.elim h0 h1⟩
            by_cases hu : u.val ≤ k.val
            · have hv : v.val ≤ k.val := (hcomp v).mp ((SimpleGraph.Adj.reachable hdel).symm.trans ((hcomp u).mpr hu))
              exact Or.inr (Or.inr (Or.inl ⟨hu, hv, huv⟩))
            · have hv : k.val + 1 ≤ v.val := by
                by_contra hlt
                have hur : (delBoundary G.1.1).Reachable u 0 :=
                  (SimpleGraph.Adj.reachable hdel).trans ((hcomp v).mpr (by omega))
                exact hu ((hcomp u).mp hur)
              refine Or.inr (Or.inr (Or.inr ⟨by simp; omega, by simp; omega, ?_⟩))
              convert huv using 1 <;> (ext; dsimp; omega)
    · rintro ⟨⟨G₁, h1c, h1nc, h1tf⟩, ⟨G₂, h2c, h2nc, h2tf⟩⟩
      ext u v
      · simp only [fwd, bwd, restrictInterval, SimpleGraph.comap_adj, bridgeGlue_adj, zero_add, Fin.val_cast]
        constructor
        · rintro (⟨_, hvl⟩ | ⟨hul, _⟩ | ⟨_, _, h⟩ | ⟨hu, _, _⟩)
          · have h1 := congrArg Fin.val hvl; have := k.isLt; have := v.isLt
            simp only [Fin.val_last, Fin.val_cast] at h1; omega
          · have h1 := congrArg Fin.val hul; have := k.isLt; have := u.isLt
            simp only [Fin.val_last, Fin.val_cast] at h1; omega
          · exact h
          · simp at hu; omega
        · intro huv
          exact Or.inr (Or.inr (Or.inl ⟨by have := u.isLt; omega, by have := v.isLt; omega, huv⟩))
      · simp only [fwd, bwd, restrictInterval, SimpleGraph.comap_adj, bridgeGlue_adj, Fin.val_cast]
        constructor
        · rintro (⟨hu0, _⟩ | ⟨_, hv0⟩ | ⟨hu, _, _⟩ | ⟨_, _, h⟩)
          · have := congrArg Fin.val hu0; simp at this
          · have := congrArg Fin.val hv0; simp at this
          · omega
          · convert h using 1 <;> (ext; dsimp; omega)
        · intro huv
          refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩))
          convert huv using 1 <;> (ext; dsimp; omega)
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => Nat.card (Good (k + 1)) * Nat.card (Good (n + 1 - k))) (n + 1)]

/-- Helper: unique common neighbor of `0` and `n + 1` in `G ∈ NoEdgeBad n`, shifted by `1` into `Fin n`. -/
private noncomputable def commonNbr {n : ℕ} (G : NoEdgeBad n) : Fin n :=
  have hw := Classical.choose_spec G.2.2.2.2.2
  have hw_pos : 1 ≤ (Classical.choose G.2.2.2.2.2).val := by
    by_contra h0
    have : Classical.choose G.2.2.2.2.2 = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [this] at hw
    exact G.1.loopless.irrefl 0 hw.1
  have hw_lt : (Classical.choose G.2.2.2.2.2).val < n + 1 := by
    by_contra hge
    have : Classical.choose G.2.2.2.2.2 = Fin.last (n + 1) :=
      Fin.ext (by have := (Classical.choose G.2.2.2.2.2).isLt; simp; omega)
    rw [this] at hw
    exact G.1.loopless.irrefl _ hw.2
  ⟨(Classical.choose G.2.2.2.2.2).val - 1, by omega⟩

private lemma commonNbr_spec {n : ℕ} (G : NoEdgeBad n) :
    G.1.Adj 0 ⟨(commonNbr G).val + 1, by have := (commonNbr G).isLt; omega⟩ ∧
    G.1.Adj ⟨(commonNbr G).val + 1, by have := (commonNbr G).isLt; omega⟩ (Fin.last (n + 1)) := by
  have hw := Classical.choose_spec G.2.2.2.2.2
  have hw_pos : 1 ≤ (Classical.choose G.2.2.2.2.2).val := by
    by_contra h0
    have : Classical.choose G.2.2.2.2.2 = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [this] at hw
    exact G.1.loopless.irrefl 0 hw.1
  have heq : (⟨(commonNbr G).val + 1, by have := (commonNbr G).isLt; omega⟩ : Fin (n + 2)) =
      Classical.choose G.2.2.2.2.2 := Fin.ext (by simp [commonNbr]; omega)
  rw [heq]
  exact hw

private lemma commonNbr_eq_of_adj {n : ℕ} (G : NoEdgeBad n) (w : Fin n)
    (h1 : G.1.Adj 0 ⟨w.val + 1, by have := w.isLt; omega⟩)
    (h2 : G.1.Adj ⟨w.val + 1, by have := w.isLt; omega⟩ (Fin.last (n + 1))) :
    commonNbr G = w := by
  have hsp := commonNbr_spec G
  by_contra hne
  have hcases : (commonNbr G).val < w.val ∨ w.val < (commonNbr G).val := by
    have : (commonNbr G).val ≠ w.val := fun h => hne (Fin.ext h)
    omega
  rcases hcases with hlt | hlt
  · exact G.2.2.1 0 ⟨w.val + 1, by have := w.isLt; omega⟩
      ⟨(commonNbr G).val + 1, by have := (commonNbr G).isLt; omega⟩ (Fin.last (n + 1))
      (by simp only [Fin.lt_def, Fin.val_zero]; omega) (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def, Fin.val_last]; have := w.isLt; omega)
      h1 hsp.2
  · exact G.2.2.1 0 ⟨(commonNbr G).val + 1, by have := (commonNbr G).isLt; omega⟩
      ⟨w.val + 1, by have := w.isLt; omega⟩ (Fin.last (n + 1))
      (by simp only [Fin.lt_def, Fin.val_zero]; omega) (by simp only [Fin.lt_def]; omega)
      (by simp only [Fin.lt_def, Fin.val_last]; have := (commonNbr G).isLt; omega)
      hsp.1 h2

/-- Bijection 2b: splitting `NoEdgeBad n` at the unique common neighbor of `0` and `n + 1`. -/
private lemma card_noEdgeBad_split (n : ℕ) :
    Nat.card (NoEdgeBad n) =
      ∑ w ∈ Finset.range n, Nat.card (WithEdge w) * Nat.card (WithEdge (n - 1 - w)) := by
  have hfib : Nat.card (NoEdgeBad n) =
      ∑ w : Fin n, Nat.card {G : NoEdgeBad n // commonNbr G = w} := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv commonNbr).symm
  rw [hfib]
  have hterm : ∀ w : Fin n,
      Nat.card {G : NoEdgeBad n // commonNbr G = w} =
        Nat.card (WithEdge w.val) * Nat.card (WithEdge (n - 1 - w.val)) := by
    intro w
    rw [← Nat.card_prod]
    apply Nat.card_congr
    have hlen2 : (n - 1 - w.val + 1) + 1 = n - 1 - w.val + 2 := rfl
    have heq_len : (w.val + 1) + (n - 1 - w.val + 1) + 1 = n + 2 := by have := w.isLt; omega
    let fwd : {G : NoEdgeBad n // commonNbr G = w} → WithEdge w.val × WithEdge (n - 1 - w.val) :=
      fun ⟨G, hcw⟩ =>
        have hsp := commonNbr_spec G
        have h1 : G.1.Adj 0 ⟨w.val + 1, by have := w.isLt; omega⟩ := by simpa [hcw] using hsp.1
        have h2 : G.1.Adj ⟨w.val + 1, by have := w.isLt; omega⟩ (Fin.last (n + 1)) := by
          simpa [hcw] using hsp.2
        have hnocross : ∀ u v : Fin (n + 2), G.1.Adj u v →
            (u.val ≤ w.val + 1 ∧ v.val ≤ w.val + 1) ∨ (w.val + 1 ≤ u.val ∧ w.val + 1 ≤ v.val) := by
          intro u v huv
          by_contra h
          have hlt : (u.val < w.val + 1 ∧ w.val + 1 < v.val) ∨
              (v.val < w.val + 1 ∧ w.val + 1 < u.val) := by omega
          rcases hlt with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · by_cases hu0 : u = 0
            · subst hu0
              by_cases hvl : v = Fin.last (n + 1)
              · subst hvl; exact G.2.2.2.2.1 huv
              · have hvlt : v.val < n + 1 := by have := v.isLt; exact lt_of_le_of_ne (by omega) (fun he => hvl (Fin.ext he))
                exact G.2.2.1 0 v ⟨w.val + 1, by have := w.isLt; omega⟩ (Fin.last (n + 1))
                  (by simp only [Fin.lt_def, Fin.val_zero]; omega) hv (by simp only [Fin.lt_def, Fin.val_last]; omega) huv h2
            · exact G.2.2.1 0 ⟨w.val + 1, by have := w.isLt; omega⟩ u v
                (Fin.pos_of_ne_zero hu0) hu hv h1 huv
          · by_cases hv0 : v = 0
            · subst hv0
              by_cases hul : u = Fin.last (n + 1)
              · subst hul; exact G.2.2.2.2.1 huv.symm
              · have hult : u.val < n + 1 := by have := u.isLt; exact lt_of_le_of_ne (by omega) (fun he => hul (Fin.ext he))
                exact G.2.2.1 0 u ⟨w.val + 1, by have := w.isLt; omega⟩ (Fin.last (n + 1))
                  (by simp only [Fin.lt_def, Fin.val_zero]; omega) hu (by simp only [Fin.lt_def, Fin.val_last]; omega) huv.symm h2
            · exact G.2.2.1 0 ⟨w.val + 1, by have := w.isLt; omega⟩ v u
                (Fin.pos_of_ne_zero hv0) hv hu h1 huv.symm
        let Gc : SimpleGraph (Fin ((w.val + 1) + (n - 1 - w.val + 1) + 1)) :=
          G.1.comap (Fin.cast heq_len)
        have hGc_conn : Gc.Connected := comap_cast_connected heq_len G.2.1
        have hsp_c := split_connected hGc_conn (fun u v huv => hnocross _ _ huv)
        let G₁ : SimpleGraph (Fin (w.val + 2)) := restrictInterval G.1 0 (by have := w.isLt; omega)
        let G₂ : SimpleGraph (Fin (n - 1 - w.val + 2)) :=
          restrictInterval G.1 (w.val + 1) (by have := w.isLt; omega)
        have hG1_conn : G₁.Connected := by
          refine SimpleGraph.Connected.mk fun u v => ?_
          obtain ⟨p⟩ := hsp_c.1 u v; exact p.reachable
        have hG2_conn : G₂.Connected := by
          refine SimpleGraph.Connected.mk fun u v => ?_
          obtain ⟨p⟩ := hsp_c.2 u v; exact p.reachable
        have hG1_edge : G₁.Adj 0 (Fin.last (w.val + 1)) := by
          simp only [G₁, restrictInterval, SimpleGraph.comap_adj, zero_add]; exact h1
        have hG2_edge : G₂.Adj 0 (Fin.last (n - 1 - w.val + 1)) := by
          simp only [G₂, restrictInterval, SimpleGraph.comap_adj]
          convert h2 using 1
          · ext; simp
          · ext; simp only [Fin.val_last]; have := w.isLt; omega
        (⟨G₁, hG1_conn, restrictInterval_nc G.2.2.1 0 _, restrictInterval_tf G.2.2.2.1 0 _, hG1_edge⟩,
         ⟨G₂, hG2_conn, restrictInterval_nc G.2.2.1 (w.val + 1) _,
           restrictInterval_tf G.2.2.2.1 (w.val + 1) _, hG2_edge⟩)
    let bwd : WithEdge w.val × WithEdge (n - 1 - w.val) → {G : NoEdgeBad n // commonNbr G = w} :=
      fun ⟨⟨G₁, h1c, h1nc, h1tf, h1e⟩, ⟨G₂, h2c, h2nc, h2tf, h2e⟩⟩ =>
        let Gg : SimpleGraph (Fin ((w.val + 1) + (n - 1 - w.val + 1) + 1)) := glueAt G₁ G₂
        let G : SimpleGraph (Fin (n + 2)) := Gg.comap (Fin.cast heq_len.symm)
        have hGc : G.Connected := comap_cast_connected heq_len.symm (glueAt_connected h1c h2c)
        have hGnc : IsNoncrossing G := fun a b c d h1 h2 h3 hab hcd =>
          glueAt_nc h1nc h2nc (Fin.cast heq_len.symm a) (Fin.cast heq_len.symm b)
            (Fin.cast heq_len.symm c) (Fin.cast heq_len.symm d) h1 h2 h3 hab hcd
        have hGtf : IsTriangleFree G := fun u v w' huv hvw huw =>
          glueAt_tf h1tf h2tf (Fin.cast heq_len.symm u) (Fin.cast heq_len.symm v)
            (Fin.cast heq_len.symm w') huv hvw huw
        have hGne : ¬ G.Adj 0 (Fin.last (n + 1)) := by
          intro h
          simp only [G, Gg, SimpleGraph.comap_adj, glueAt_adj] at h
          rcases h with ⟨_, hl, _⟩ | ⟨h0, _, _⟩
          · have := w.isLt; simp at hl
          · simp at h0
        have h1 : G.Adj 0 ⟨w.val + 1, by have := w.isLt; omega⟩ := by
          rw [show G.Adj _ _ ↔ (glueAt G₁ G₂).Adj _ _ from Iff.rfl, glueAt_adj]
          exact Or.inl ⟨by simp, by simp, h1e⟩
        have h2 : G.Adj ⟨w.val + 1, by have := w.isLt; omega⟩ (Fin.last (n + 1)) := by
          rw [show G.Adj _ _ ↔ (glueAt G₁ G₂).Adj _ _ from Iff.rfl, glueAt_adj]
          refine Or.inr ⟨by simp, by simp, ?_⟩
          convert h2e using 1
          · ext; dsimp; simp
          · ext; simp only [Fin.val_last, Fin.val_cast]; have := w.isLt; omega
        have hcw : commonNbr ⟨G, hGc, hGnc, hGtf, hGne, ⟨⟨w.val + 1, by have := w.isLt; omega⟩, h1, h2⟩⟩ = w :=
          commonNbr_eq_of_adj _ w h1 h2
        ⟨⟨G, hGc, hGnc, hGtf, hGne, ⟨⟨w.val + 1, by have := w.isLt; omega⟩, h1, h2⟩⟩, hcw⟩
    refine ⟨fwd, bwd, ?_, ?_⟩
    · intro ⟨G, hcw⟩
      apply Subtype.ext; apply Subtype.ext
      ext u v
      have hsp := commonNbr_spec G
      have h1 : G.1.Adj 0 ⟨w.val + 1, by have := w.isLt; omega⟩ := by simpa [hcw] using hsp.1
      have h2 : G.1.Adj ⟨w.val + 1, by have := w.isLt; omega⟩ (Fin.last (n + 1)) := by
        simpa [hcw] using hsp.2
      simp only [fwd, bwd, SimpleGraph.comap_adj, glueAt_adj, restrictInterval, zero_add, Fin.val_cast]
      constructor
      · rintro (⟨hu, hv, h⟩ | ⟨hu, hv, h⟩)
        · exact h
        · convert h using 1 <;> (ext; dsimp; omega)
      · intro huv
        have hnoc : (u.val ≤ w.val + 1 ∧ v.val ≤ w.val + 1) ∨
            (w.val + 1 ≤ u.val ∧ w.val + 1 ≤ v.val) := by
          by_contra h
          have hlt : (u.val < w.val + 1 ∧ w.val + 1 < v.val) ∨
              (v.val < w.val + 1 ∧ w.val + 1 < u.val) := by omega
          rcases hlt with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · by_cases hu0 : u = 0
            · subst hu0
              by_cases hvl : v = Fin.last (n + 1)
              · subst hvl; exact G.2.2.2.2.1 huv
              · have hvlt : v.val < n + 1 := by have := v.isLt; exact lt_of_le_of_ne (by omega) (fun he => hvl (Fin.ext he))
                exact G.2.2.1 0 v ⟨w.val + 1, by have := w.isLt; omega⟩ (Fin.last (n + 1))
                  (by simp only [Fin.lt_def, Fin.val_zero]; omega) hv (by simp only [Fin.lt_def, Fin.val_last]; omega) huv h2
            · exact G.2.2.1 0 ⟨w.val + 1, by have := w.isLt; omega⟩ u v
                (Fin.pos_of_ne_zero hu0) hu hv h1 huv
          · by_cases hv0 : v = 0
            · subst hv0
              by_cases hul : u = Fin.last (n + 1)
              · subst hul; exact G.2.2.2.2.1 huv.symm
              · have hult : u.val < n + 1 := by have := u.isLt; exact lt_of_le_of_ne (by omega) (fun he => hul (Fin.ext he))
                exact G.2.2.1 0 u ⟨w.val + 1, by have := w.isLt; omega⟩ (Fin.last (n + 1))
                  (by simp only [Fin.lt_def, Fin.val_zero]; omega) hu (by simp only [Fin.lt_def, Fin.val_last]; omega) huv.symm h2
            · exact G.2.2.1 0 ⟨w.val + 1, by have := w.isLt; omega⟩ v u
                (Fin.pos_of_ne_zero hv0) hv hu h1 huv.symm
        rcases hnoc with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨hu, hv, huv⟩
        · refine Or.inr ⟨hu, hv, ?_⟩
          convert huv using 1 <;> (ext; dsimp; omega)
    · rintro ⟨⟨G₁, h1c, h1nc, h1tf, h1e⟩, ⟨G₂, h2c, h2nc, h2tf, h2e⟩⟩
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · ext u v
        simp only [fwd, bwd, restrictInterval, SimpleGraph.comap_adj, glueAt_adj, zero_add, Fin.val_cast]
        constructor
        · rintro (⟨_, _, h⟩ | ⟨hu, hv, h⟩)
          · exact h
          · have hu' : u.val = w.val + 1 := by have := u.isLt; omega
            have hv' : v.val = w.val + 1 := by have := v.isLt; omega
            exact absurd (Fin.ext (by dsimp; omega)) (G₂.ne_of_adj h)
        · intro huv
          exact Or.inl ⟨by have := u.isLt; omega, by have := v.isLt; omega, huv⟩
      · ext u v
        simp only [fwd, bwd, restrictInterval, SimpleGraph.comap_adj, glueAt_adj, Fin.val_cast]
        constructor
        · rintro (⟨hu, hv, h⟩ | ⟨_, _, h⟩)
          · have hu' : u.val = 0 := by omega
            have hv' : v.val = 0 := by omega
            exact absurd (Fin.ext (by dsimp; omega)) (G₁.ne_of_adj h)
          · convert h using 1 <;> (ext; dsimp; omega)
        · intro huv
          refine Or.inr ⟨by omega, by omega, ?_⟩
          convert huv using 1 <;> (ext; dsimp; omega)
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun w => Nat.card (WithEdge w) * Nat.card (WithEdge (n - 1 - w))) n]

/-- Base case: there is a unique connected noncrossing triangle-free graph on 1 vertex. -/
private lemma card_good_one : Nat.card (Good 1) = 1 := by
  have huniq : Unique (Good 1) :=
    { default := ⟨⊥, SimpleGraph.Connected.mk fun u v => by rw [Subsingleton.elim u v],
        fun a b c d h1 _ _ _ => by omega,
        fun u v w huv _ _ => huv⟩
      uniq := fun G => by
        apply Subtype.ext
        ext u v
        simp only [SimpleGraph.bot_adj, iff_false]
        rw [Subsingleton.elim u v]
        exact G.1.loopless.irrefl v }
  exact Nat.card_unique

/-- Auxiliary generating function `eGF = ∑_{k ≥ 1} |WithEdge (k - 1)| * X^k`. -/
private noncomputable def eGF : ℚ⟦X⟧ :=
  PowerSeries.mk fun k => if k = 0 then 0 else (Nat.card (WithEdge (k - 1)) : ℚ)

private lemma coeff_ncGF (k : ℕ) : coeff k ncGF = (Nat.card (Good (k + 1)) : ℚ) := by
  simp [ncGF, ncConnTriFree, Good]

private lemma coeff_eGF (k : ℕ) :
    coeff k eGF = if k = 0 then 0 else (Nat.card (WithEdge (k - 1)) : ℚ) := by
  simp [eGF]

/-- Power-series form of Bijection 1: `ncGF - 1 = ncGF * eGF`. -/
private lemma ncGF_sub_one_eq : ncGF - 1 = ncGF * eGF := by
  ext m
  cases m with
  | zero =>
    have h0 : coeff 0 ncGF = 1 := by rw [coeff_ncGF, card_good_one]; norm_num
    have he0 : coeff 0 eGF = 0 := by rw [coeff_eGF]; simp
    have hmul0 : coeff 0 (ncGF * eGF) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff, he0, mul_zero]
    rw [map_sub, coeff_one, if_pos rfl, h0, hmul0, sub_self]
  | succ n =>
    rw [map_sub, coeff_one, if_neg (Nat.succ_ne_zero n), sub_zero,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ]
    rw [Nat.sub_self, coeff_eGF, if_pos rfl, mul_zero, add_zero]
    rw [← Finset.sum_range_reflect (fun k => coeff k ncGF * coeff (n + 1 - k) eGF) (n + 1)]
    rw [coeff_ncGF, card_good_farthest n]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n + 1 := Finset.mem_range.mp hk
    have hne : n + 1 - (n - k) ≠ 0 := by omega
    rw [coeff_ncGF, coeff_eGF, if_neg hne]
    have h1 : n - k + 1 = n + 1 - k := by omega
    have h2 : n + 1 - (n - k) - 1 = k := by omega
    rw [h1, h2, mul_comm]

/-- Power-series combination of `card_good_split`, `card_withEdge_split`, and `card_noEdgeBad_split`:
`ncGF = 1 + 2 * eGF - X * ncGF ^ 2 + eGF ^ 2`. -/
private lemma ncGF_eq_quad : ncGF = 1 + 2 * eGF - X * ncGF ^ 2 + eGF ^ 2 := by
  ext m
  cases m with
  | zero =>
    have h0 : coeff 0 ncGF = 1 := by rw [coeff_ncGF, card_good_one]; norm_num
    have he0 : coeff 0 eGF = 0 := by rw [coeff_eGF]; simp
    have hX0 : coeff 0 (X * ncGF ^ 2) = 0 := by simp
    have he20 : coeff 0 (eGF ^ 2) = 0 := by
      rw [sq, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff, he0, mul_zero]
    have h2e0 : coeff 0 (2 * eGF) = 0 := by
      rw [show (2 : ℚ⟦X⟧) = C 2 by rfl, PowerSeries.coeff_C_mul, he0, mul_zero]
    simp only [map_add, map_sub, coeff_one, ↓reduceIte, h0, h2e0, hX0, he20]
    norm_num
  | succ n =>
    have h1 := card_good_split n
    have h2 := card_withEdge_split n
    have h3 := card_noEdgeBad_split n
    have hcomb : (Nat.card (Good (n + 2)) : ℚ) +
        (∑ k ∈ Finset.range (n + 1), (Nat.card (Good (k + 1)) : ℚ) * (Nat.card (Good (n + 1 - k)) : ℚ)) =
        2 * (Nat.card (WithEdge n) : ℚ) +
        (∑ w ∈ Finset.range n, (Nat.card (WithEdge w) : ℚ) * (Nat.card (WithEdge (n - 1 - w)) : ℚ)) := by
      have h1q : (Nat.card (Good (n + 2)) : ℚ) =
          (Nat.card (WithEdge n) : ℚ) + (Nat.card (NoEdgeOk n) : ℚ) + (Nat.card (NoEdgeBad n) : ℚ) := by
        exact_mod_cast h1
      have h2q : (Nat.card (WithEdge n) : ℚ) =
          (∑ k ∈ Finset.range (n + 1), (Nat.card (Good (k + 1)) : ℚ) * (Nat.card (Good (n + 1 - k)) : ℚ)) +
          (Nat.card (NoEdgeOk n) : ℚ) := by
        exact_mod_cast h2
      have h3q : (Nat.card (NoEdgeBad n) : ℚ) =
          ∑ w ∈ Finset.range n, (Nat.card (WithEdge w) : ℚ) * (Nat.card (WithEdge (n - 1 - w)) : ℚ) := by
        exact_mod_cast h3
      linarith
    have hXnc : coeff (n + 1) (X * ncGF ^ 2) =
        ∑ k ∈ Finset.range (n + 1), (Nat.card (Good (k + 1)) : ℚ) * (Nat.card (Good (n + 1 - k)) : ℚ) := by
      rw [PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < n + 1 := Finset.mem_range.mp hk
      simp only [coeff_ncGF]
      have hsub : n - k + 1 = n + 1 - k := by omega
      rw [hsub]
    have he2 : coeff (n + 1) (eGF ^ 2) =
        ∑ w ∈ Finset.range n, (Nat.card (WithEdge w) : ℚ) * (Nat.card (WithEdge (n - 1 - w)) : ℚ) := by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_self, coeff_eGF, ↓reduceIte, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw' : w < n := Finset.mem_range.mp hw
      have hne : n + 1 - (w + 1) ≠ 0 := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, hne, Nat.add_sub_cancel]
      have hsub : n + 1 - (w + 1) - 1 = n - 1 - w := by omega
      rw [hsub]
    have h2e : coeff (n + 1) (2 * eGF) = 2 * (Nat.card (WithEdge n) : ℚ) := by
      rw [show (2 : ℚ⟦X⟧) = C 2 by rfl, PowerSeries.coeff_C_mul, coeff_eGF]
      simp
    simp only [map_add, map_sub, coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add,
      coeff_ncGF, h2e, hXnc, he2]
    linarith

/-- Paul D. Hanna's algebraic functional equation for `ncGF`. -/
private lemma ncGF_alg :
    coeff 0 ncGF = 1 ∧ X * ncGF ^ 4 = (1 - ncGF) * (1 - 3 * ncGF + ncGF ^ 2) := by
  refine ⟨by rw [coeff_ncGF, card_good_one]; norm_num, ?_⟩
  have h1 : ncGF * eGF = ncGF - 1 := ncGF_sub_one_eq.symm
  have h2 : ncGF = 1 + 2 * eGF - X * ncGF ^ 2 + eGF ^ 2 := ncGF_eq_quad
  have hmul : ncGF ^ 2 * ncGF = ncGF ^ 2 * (1 + 2 * eGF - X * ncGF ^ 2 + eGF ^ 2) :=
    congrArg (ncGF ^ 2 * ·) h2
  have hcalc : ncGF ^ 2 * (1 + 2 * eGF - X * ncGF ^ 2 + eGF ^ 2) =
      ncGF ^ 2 + 2 * ncGF * (ncGF * eGF) - X * ncGF ^ 4 + (ncGF * eGF) ^ 2 := by ring
  rw [hcalc, h1] at hmul
  have hpoly : ncGF ^ 3 = ncGF ^ 2 + 2 * ncGF * (ncGF - 1) - X * ncGF ^ 4 + (ncGF - 1) ^ 2 := by
    simpa [pow_succ] using hmul
  linear_combination hpoly

end Comb

end A045743C2

theorem OMA.solution : type_of% @OMA.S_oeis_a045743_c2.main := by
  refine ⟨?_, A045743C2.ncGF_alg, ?_⟩
  · intro F hF0 hFeq n hn
    exact A045743C2.parent_rec F hF0 hFeq n hn
  · intro n hn
    have hrec := A045743C2.parent_rec OMA.S_oeis_a045743_c2.ncGF
      A045743C2.ncGF_alg.1 A045743C2.ncGF_alg.2 n hn
    have hc : ∀ k : ℕ, 1 ≤ k → PowerSeries.coeff (k - 1) OMA.S_oeis_a045743_c2.ncGF =
        (OMA.S_oeis_a045743_c2.ncConnTriFree k : ℚ) := by
      intro k hk
      simp only [OMA.S_oeis_a045743_c2.ncGF, PowerSeries.coeff_mk]
      have : k - 1 + 1 = k := by omega
      rw [this]
    have h1 : PowerSeries.coeff (n - 1) OMA.S_oeis_a045743_c2.ncGF =
        (OMA.S_oeis_a045743_c2.ncConnTriFree n : ℚ) := hc n (by omega)
    have h2 : PowerSeries.coeff (n - 2) OMA.S_oeis_a045743_c2.ncGF =
        (OMA.S_oeis_a045743_c2.ncConnTriFree (n - 1) : ℚ) := by
      simpa [show n - 1 - 1 = n - 2 by omega] using hc (n - 1) (by omega)
    have h3 : PowerSeries.coeff (n - 3) OMA.S_oeis_a045743_c2.ncGF =
        (OMA.S_oeis_a045743_c2.ncConnTriFree (n - 2) : ℚ) := by
      simpa [show n - 2 - 1 = n - 3 by omega] using hc (n - 2) (by omega)
    have h4 : PowerSeries.coeff (n - 4) OMA.S_oeis_a045743_c2.ncGF =
        (OMA.S_oeis_a045743_c2.ncConnTriFree (n - 3) : ℚ) := by
      simpa [show n - 3 - 1 = n - 4 by omega] using hc (n - 3) (by omega)
    have h5 : PowerSeries.coeff (n - 5) OMA.S_oeis_a045743_c2.ncGF =
        (OMA.S_oeis_a045743_c2.ncConnTriFree (n - 4) : ℚ) := by
      simpa [show n - 4 - 1 = n - 5 by omega] using hc (n - 4) (by omega)
    rw [h1, h2, h3, h4, h5] at hrec
    exact hrec

