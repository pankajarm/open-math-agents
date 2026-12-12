import OMAStatements.S_mo_306196
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_306196

namespace X306196

def LP (G : Type) [Group G] (φ : G →* G) : Prop := ∀ A : G, ∃ B : G, B = A * φ B

def cocy {G : Type} [Group G] (φ : G →* G) (A : G) : ℕ → G
  | 0 => 1
  | n + 1 => cocy φ A n * (φ^[n]) A

theorem iter_mul {G : Type} [Group G] (φ : G →* G) (m : ℕ) (x y : G) :
    (φ^[m]) (x * y) = (φ^[m]) x * (φ^[m]) y := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, φ.map_mul, ih]

theorem iter_one {G : Type} [Group G] (φ : G →* G) (m : ℕ) : (φ^[m]) (1 : G) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, φ.map_one, ih]

theorem cocy_is {G : Type} [Group G] (φ : G →* G) (A : G) : IsMonoidOneCocycle G φ (cocy φ A) := by
  refine ⟨rfl, fun m n => ?_⟩
  induction n with
  | zero => simp [cocy]
  | succ n ih =>
    rw [← add_assoc, cocy, ih, cocy, iter_mul, mul_assoc, Function.iterate_add_apply]

theorem h1_iff (G : Type) [Group G] (φ : G →* G) : HasTrivialMonoidH1 G φ ↔ LP G φ := by
  constructor
  · intro h A
    obtain ⟨B, hB⟩ := h _ (cocy_is φ A)
    have := hB 1
    simp only [cocy, one_mul, Function.iterate_one, Function.iterate_zero, id] at this
    refine ⟨B, ?_⟩
    calc B = B * 1 := (mul_one B).symm
      _ = B * (B⁻¹ * A * φ B) := by rw [← this]
      _ = A * φ B := by group
  · intro h c hc
    obtain ⟨B, hB⟩ := h (c 1)
    refine ⟨B, fun n => ?_⟩
    induction n with
    | zero => simp [hc.1]
    | succ n ih =>
      have e := hc.2 n 1
      show (1 : G) = _
      rw [e, Function.iterate_succ_apply, ← mul_assoc, mul_assoc (B⁻¹ * c n), ← iter_mul, ← hB]
      exact ih

theorem part_ext (N G Q : Type) [Group N] [Group G] [Group Q]
      (φN : N →* N) (φG : G →* G) (φQ : Q →* Q)
      (ι : N →* G) (π : G →* Q) (_hi : Function.Injective ι) (hs : Function.Surjective π)
      (hk : ∀ g : G, g ∈ π.ker ↔ ∃ x : N, ι x = g)
      (hι : ∀ x : N, ι (φN x) = φG (ι x)) (hπ : ∀ g : G, π (φG g) = φQ (π g))
      (hN : HasTrivialMonoidH1 N φN) (hQ : HasTrivialMonoidH1 Q φQ) :
      HasTrivialMonoidH1 G φG := by
  rw [h1_iff] at hN hQ ⊢
  intro A
  obtain ⟨C, hC⟩ := hQ (π A)
  obtain ⟨B0, rfl⟩ := hs C
  have hker : B0⁻¹ * A * φG B0 ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hπ, mul_assoc, ← hC, inv_mul_cancel]
  obtain ⟨n, hn⟩ := (hk _).1 hker
  obtain ⟨D, hD⟩ := hN n
  refine ⟨B0 * ι D, ?_⟩
  rw [map_mul, ← hι]
  conv_lhs => rw [hD, map_mul, hn]
  group

theorem part_quot (G Q : Type) [Group G] [Group Q] (φG : G →* G) (φQ : Q →* Q) (π : G →* Q)
      (hs : Function.Surjective π) (hπ : ∀ g : G, π (φG g) = φQ (π g))
      (hG : HasTrivialMonoidH1 G φG) : HasTrivialMonoidH1 Q φQ := by
  rw [h1_iff] at hG ⊢
  intro A
  obtain ⟨g, rfl⟩ := hs A
  obtain ⟨B, hB⟩ := hG g
  exact ⟨π B, by rw [← hπ, ← map_mul, ← hB]⟩

theorem part_prod (G₁ G₂ : Type) [Group G₁] [Group G₂] (φ₁ : G₁ →* G₁) (φ₂ : G₂ →* G₂) :
      HasTrivialMonoidH1 (G₁ × G₂) (φ₁.prodMap φ₂) ↔
      HasTrivialMonoidH1 G₁ φ₁ ∧ HasTrivialMonoidH1 G₂ φ₂ := by
  rw [h1_iff, h1_iff, h1_iff]
  constructor
  · intro h
    refine ⟨fun A => ?_, fun A => ?_⟩
    · obtain ⟨B, hB⟩ := h (A, 1)
      exact ⟨B.1, congrArg Prod.fst hB⟩
    · obtain ⟨B, hB⟩ := h (1, A)
      exact ⟨B.2, congrArg Prod.snd hB⟩
  · rintro ⟨h1, h2⟩ A
    obtain ⟨B1, e1⟩ := h1 A.1
    obtain ⟨B2, e2⟩ := h2 A.2
    exact ⟨(B1, B2), Prod.ext e1 e2⟩

theorem part_const (F : Type) [Group F] [Nontrivial F] : ¬ HasTrivialMonoidH1 F (MonoidHom.id F) := by
  rw [h1_iff]
  intro h
  obtain ⟨A, hA⟩ := exists_ne (1 : F)
  obtain ⟨B, hB⟩ := h A
  apply hA
  rw [MonoidHom.id_apply] at hB
  have : A = B * B⁻¹ := by
    calc A = A * B * B⁻¹ := by group
      _ = B * B⁻¹ := by rw [← hB]
  rw [this, mul_inv_cancel]

end X306196

namespace X306196
open Polynomial

theorem charP_of (K : Type) [Field K] (p : ℕ) [h : ExpChar K p] (hp : p.Prime) : CharP K p := by
  cases h with
  | zero => exact absurd hp Nat.not_prime_one
  | prime _ => assumption

theorem q_zero (K : Type) [Field K] (p r : ℕ) [ExpChar K p] (hp : p.Prime) (hr : 1 ≤ r) :
    ((p ^ r : ℕ) : K) = 0 := by
  haveI := charP_of K p hp
  rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega)]

theorem q_two (p r : ℕ) (hp : p.Prime) (hr : 1 ≤ r) : 2 ≤ p ^ r :=
  le_trans hp.two_le (Nat.le_self_pow (by omega) p)

theorem root_deriv {K : Type} [Field K] (hsc : IsSeparablyClosedField K) (f : K[X]) (n : ℕ)
    (hc : f.coeff n ≠ 0) (hn : 1 ≤ n) (hd : derivative f = -1) : ∃ x, f.eval x = 0 := by
  apply hsc f (le_trans hn (le_natDegree_of_ne_zero hc))
  rw [Polynomial.Separable, hd]
  exact ⟨0, -1, by ring⟩

theorem solveA {K : Type} [Field K] (hsc : IsSeparablyClosedField K) (q : ℕ) (hq0 : (q : K) = 0)
    (hq2 : 2 ≤ q) (a : K) (ha : a ≠ 0) (c : K) : ∃ x : K, x = a * x ^ q + c := by
  obtain ⟨x, hx⟩ := root_deriv hsc (C a * X ^ q - X + C c) q (by
    rw [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    simp only [if_true]
    rw [if_neg (by omega), if_neg (by omega)]
    simpa using ha) (by omega) (by
      simp [derivative_X_pow, hq0])
  refine ⟨x, ?_⟩
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hx
  linear_combination -hx

theorem solveM {K : Type} [Field K] (hsc : IsSeparablyClosedField K) (q : ℕ) (hq0 : (q : K) = 0)
    (hq2 : 2 ≤ q) (a : K) (ha : a ≠ 0) : ∃ x : K, x ≠ 0 ∧ x = a * x ^ q := by
  have hq1 : ((q - 1 : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_sub (by omega), hq0]; simp
  obtain ⟨x, hx⟩ := hsc (X ^ (q - 1) - C a⁻¹) (by rw [natDegree_X_pow_sub_C]; omega)
    (separable_X_pow_sub_C _ hq1 (inv_ne_zero ha))
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), zero_sub, neg_eq_zero] at hx
    exact inv_ne_zero ha hx
  refine ⟨x, hx0, ?_⟩
  have e : x ^ q = x ^ (q - 1) * x := by rw [← pow_succ]; congr 1; omega
  rw [e, sub_eq_zero.1 hx]
  field_simp

end X306196

namespace X306196
open Polynomial

section Tri
variable {K : Type} [Field K] {n : ℕ}

theorem column (φ : K →+* K) (hA : ∀ a : K, a ≠ 0 → ∀ c : K, ∃ x : K, x = a * φ x + c)
    (A : Matrix (Fin n) (Fin n) K) (hut : IsUpperTriangular A) (hd : ∀ i, A i i ≠ 0)
    (j : Fin n) (d : K) (hdj : d = A j j * φ d) :
    ∃ v : Fin n → K, (∀ i, j < i → v i = 0) ∧ v j = d ∧ ∀ i, v i = ∑ k, A i k * φ (v k) := by
  have key : ∀ t, t ≤ j.val → ∃ v : Fin n → K, (∀ i, j < i → v i = 0) ∧ v j = d ∧
      ∀ i : Fin n, i < j → j.val - t ≤ i.val → v i = ∑ k, A i k * φ (v k) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun i => if i = j then d else 0, fun i hi => if_neg (ne_of_gt hi), if_pos rfl, ?_⟩
      intro i hi h2
      exfalso; rw [Fin.lt_def] at hi; omega
    | succ t ih =>
      intro ht
      obtain ⟨v, h1, h2, h3⟩ := ih (by omega)
      let i0 : Fin n := ⟨j.val - t - 1, by omega⟩
      have hi0 : i0 < j := by rw [Fin.lt_def]; show j.val - t - 1 < j.val; omega
      obtain ⟨x, hx⟩ := hA (A i0 i0) (hd i0) (∑ k ∈ Finset.univ.erase i0, A i0 k * φ (v k))
      refine ⟨Function.update v i0 x, ?_, ?_, ?_⟩
      · intro i hi
        rw [Function.update_of_ne (by intro e; subst e; exact absurd (hi.trans hi0) (lt_irrefl _))]
        exact h1 i hi
      · rw [Function.update_of_ne (ne_of_gt hi0)]; exact h2
      · intro i hi hti
        by_cases e : i = i0
        · subst e
          rw [Function.update_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
            Function.update_self]
          conv_lhs => rw [hx]
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        · have hgt : i0 < i := by
            rw [Fin.lt_def]; rw [Fin.ext_iff] at e; show j.val - t - 1 < i.val
            simp only [i0] at e; omega
          rw [Function.update_of_ne e, h3 i hi (by rw [Fin.lt_def] at hgt; simp only [i0] at hgt; omega)]
          apply Finset.sum_congr rfl
          intro k _
          by_cases ek : k = i0
          · subst ek; rw [hut _ _ hgt, zero_mul, zero_mul]
          · rw [Function.update_of_ne ek]
  obtain ⟨v, h1, h2, h3⟩ := key j.val le_rfl
  refine ⟨v, h1, h2, fun i => ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h3 i hij (by omega)
  · rw [Finset.sum_eq_single i, h2]
    · exact hdj
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hut _ _ h, zero_mul]
      · rw [h1 k h, map_zero, mul_zero]
    · simp
  · rw [h1 i hij]
    symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : k < i
    · rw [hut _ _ h, zero_mul]
    · rw [h1 k (lt_of_lt_of_le hij (not_lt.1 h)), map_zero, mul_zero]

theorem tri_solve (φ : K →+* K) (hA : ∀ a : K, a ≠ 0 → ∀ c : K, ∃ x : K, x = a * φ x + c)
    (A : Matrix (Fin n) (Fin n) K) (hut : IsUpperTriangular A) (hd : ∀ i, A i i ≠ 0)
    (dd : Fin n → K) (hdj : ∀ j, dd j = A j j * φ (dd j)) :
    ∃ B : Matrix (Fin n) (Fin n) K, IsUpperTriangular B ∧ (∀ i, B i i = dd i) ∧
      B = A * B.map φ := by
  choose v hv1 hv2 hv3 using fun j => column φ hA A hut hd j (dd j) (hdj j)
  refine ⟨Matrix.of fun i j => v j i, fun i j hij => hv1 j i hij, fun i => hv2 i, ?_⟩
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
  exact hv3 j i

theorem ut_det (B : Matrix (Fin n) (Fin n) K) (h : IsUpperTriangular B) :
    B.det = ∏ i, B i i := Matrix.det_of_isUpperTriangular (fun i j hij => h i j hij)

theorem ut_mul (M N : Matrix (Fin n) (Fin n) K) (hM : IsUpperTriangular M)
    (hN : IsUpperTriangular N) : IsUpperTriangular (M * N) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k < i
  · rw [hM _ _ h, zero_mul]
  · rw [hN _ _ (lt_of_lt_of_le hij (not_lt.1 h)), mul_zero]

theorem ut_mul_diag (M N : Matrix (Fin n) (Fin n) K) (hM : IsUpperTriangular M)
    (hN : IsUpperTriangular N) (i : Fin n) : (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hM _ _ h, zero_mul]
    · rw [hN _ _ h, mul_zero]
  · simp

theorem ut_inv (g : Matrix.GeneralLinearGroup (Fin n) K) (h : IsUpperTriangular g.val) :
    IsUpperTriangular (g⁻¹).val := by
  letI := g.invertible
  rw [Matrix.coe_units_inv]
  have h' : Matrix.BlockTriangular g.val id := fun i j hij => h i j hij
  exact fun i j hij => Matrix.blockTriangular_inv_of_blockTriangular h' hij

end Tri

end X306196

namespace X306196

section SG
variable (K : Type) [Field K] (n : ℕ)

def borelSG : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) where
  carrier := {g | IsUpperTriangular g.val}
  mul_mem' := fun {a b} ha hb => by
    show IsUpperTriangular (a * b).val
    rw [Units.val_mul]; exact ut_mul _ _ ha hb
  one_mem' := fun i j h => by
    show (1 : Matrix (Fin n) (Fin n) K) i j = 0
    exact Matrix.one_apply_ne (ne_of_gt h)
  inv_mem' := fun {g} hg => ut_inv g hg

def uniSG : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) where
  carrier := {g | IsUnitriangular g.val}
  mul_mem' := fun {a b} ha hb => by
    show IsUnitriangular (a * b).val
    rw [Units.val_mul]
    exact ⟨ut_mul _ _ ha.1 hb.1, fun i => by rw [ut_mul_diag _ _ ha.1 hb.1, ha.2, hb.2, one_mul]⟩
  one_mem' := ⟨fun i j h => by
    show (1 : Matrix (Fin n) (Fin n) K) i j = 0
    exact Matrix.one_apply_ne (ne_of_gt h), fun i => Matrix.one_apply_eq i⟩
  inv_mem' := fun {g} hg => by
    refine ⟨ut_inv g hg.1, fun i => ?_⟩
    have e := ut_mul_diag _ _ (ut_inv g hg.1) hg.1 i
    rw [← Units.val_mul, inv_mul_cancel, hg.2, mul_one] at e
    rw [← e]; simp

end SG

variable {K : Type} [Field K]

theorem map_val {n : ℕ} (φ : K →+* K) (g : Matrix.GeneralLinearGroup (Fin n) K) :
    (Matrix.GeneralLinearGroup.map φ g).val = g.val.map φ := rfl

theorem borel_part (φ : K →+* K) (hA : ∀ a : K, a ≠ 0 → ∀ c : K, ∃ x : K, x = a * φ x + c)
    (hM : ∀ a : K, a ≠ 0 → ∃ x : K, x ≠ 0 ∧ x = a * φ x) (n : ℕ) :
        (∃ (U : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
          (hU : ∀ g ∈ U, Matrix.GeneralLinearGroup.map φ g ∈ U),
          (∀ g, g ∈ U ↔ IsUnitriangular g.val) ∧
          HasTrivialMonoidH1 U (restrictEndo (Matrix.GeneralLinearGroup.map φ) U hU)) ∧
        (∃ (B : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
          (hB : ∀ g ∈ B, Matrix.GeneralLinearGroup.map φ g ∈ B),
          (∀ g, g ∈ B ↔ IsUpperTriangular g.val) ∧
          HasTrivialMonoidH1 B (restrictEndo (Matrix.GeneralLinearGroup.map φ) B hB)) := by
  have diagnz : ∀ g : Matrix.GeneralLinearGroup (Fin n) K, IsUpperTriangular g.val →
      ∀ i, g.val i i ≠ 0 := by
    intro g hg i h0
    have := g.isUnit.map Matrix.detMonoidHom
    simp only [Matrix.coe_detMonoidHom] at this
    rw [ut_det _ hg] at this
    have h2 : (∏ k, (g.val : Matrix (Fin n) (Fin n) K) k k) = 0 :=
      Finset.prod_eq_zero (i := i) (Finset.mem_univ i) h0
    rw [h2] at this
    exact not_isUnit_zero this
  refine ⟨⟨uniSG K n, fun g hg => ⟨fun i j h => ?_, fun i => ?_⟩, fun g => Iff.rfl, ?_⟩,
    ⟨borelSG K n, fun g hg => fun i j h => ?_, fun g => Iff.rfl, ?_⟩⟩
  · rw [map_val, Matrix.map_apply, hg.1 i j h, map_zero]
  · rw [map_val, Matrix.map_apply, hg.2 i, map_one]
  · rw [h1_iff]
    intro A
    obtain ⟨Bm, hB1, hB2, hB3⟩ := tri_solve φ hA A.val.val A.2.1
      (fun i => by rw [A.2.2 i]; exact one_ne_zero) (fun _ => 1)
      (fun j => by rw [A.2.2 j, map_one, one_mul])
    have hdet : Bm.det ≠ 0 := by
      rw [ut_det _ hB1]; simp [hB2]
    refine ⟨⟨Matrix.GeneralLinearGroup.mkOfDetNeZero Bm hdet, hB1, hB2⟩, ?_⟩
    apply Subtype.ext; apply Units.ext
    exact hB3
  · rw [map_val, Matrix.map_apply, hg i j h, map_zero]
  · rw [h1_iff]
    intro A
    choose dd hdd1 hdd2 using fun i => hM (A.val.val i i) (diagnz A.val A.2 i)
    obtain ⟨Bm, hB1, hB2, hB3⟩ := tri_solve φ hA A.val.val A.2 (diagnz A.val A.2) dd hdd2
    have hdet : Bm.det ≠ 0 := by
      rw [ut_det _ hB1, Finset.prod_ne_zero_iff]; intro i _; rw [hB2]; exact hdd1 i
    refine ⟨⟨Matrix.GeneralLinearGroup.mkOfDetNeZero Bm hdet, hB1⟩, ?_⟩
    apply Subtype.ext; apply Units.ext
    exact hB3

theorem tori_part (φ : K →+* K) (hA : ∀ a : K, a ≠ 0 → ∀ c : K, ∃ x : K, x = a * φ x + c)
    (hM : ∀ a : K, a ≠ 0 → ∃ x : K, x ≠ 0 ∧ x = a * φ x) :
      HasTrivialMonoidH1 (Multiplicative K) (AddMonoidHom.toMultiplicative φ.toAddMonoidHom) ∧
      HasTrivialMonoidH1 Kˣ (Units.map φ.toMonoidHom) ∧
      (∀ d : ℕ, HasTrivialMonoidH1 (Fin d → Kˣ) (torusEndo d φ)) := by
  have gm : LP Kˣ (Units.map φ.toMonoidHom) := by
    intro A
    obtain ⟨x, hx0, hx⟩ := hM A.val A.ne_zero
    exact ⟨Units.mk0 x hx0, Units.ext hx⟩
  refine ⟨?_, (h1_iff _ _).2 gm, fun d => (h1_iff _ _).2 fun A => ?_⟩
  · rw [h1_iff]
    intro A
    obtain ⟨x, hx⟩ := hA 1 one_ne_zero (Multiplicative.toAdd A)
    refine ⟨Multiplicative.ofAdd x, ?_⟩
    show x = Multiplicative.toAdd A + φ x
    linear_combination hx
  · choose B hB using fun i => gm (A i)
    exact ⟨B, funext hB⟩

end X306196

namespace X306196

variable {K : Type} [Field K]

theorem gl_col_iff (φ : K →+* K) (n : ℕ) :
    HasTrivialMonoidH1 (Matrix.GeneralLinearGroup (Fin n) K) (Matrix.GeneralLinearGroup.map φ) ↔
      ∀ A : Matrix.GeneralLinearGroup (Fin n) K,
        ∃ B : Matrix.GeneralLinearGroup (Fin n) K,
          ∀ j : Fin n, A.val.mulVec (fun i => φ (B.val i j)) = fun i => B.val i j := by
  rw [h1_iff]
  apply forall_congr'; intro A
  apply exists_congr; intro B
  rw [Units.ext_iff, Units.val_mul, map_val, Matrix.ext_iff.symm]
  constructor
  · intro h j; funext i
    rw [h i j]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · intro h i j
    have := congrFun (h j) i
    rw [← this]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem gl_to_sl (φ : K →+* K) (n : ℕ) (hn : 1 ≤ n)
    (h : HasTrivialMonoidH1 (Matrix.GeneralLinearGroup (Fin n) K) (Matrix.GeneralLinearGroup.map φ)) :
    HasTrivialMonoidH1 (Matrix.SpecialLinearGroup (Fin n) K) (Matrix.SpecialLinearGroup.map φ) := by
  rw [h1_iff] at h ⊢
  intro A
  obtain ⟨B, hB⟩ := h (Matrix.GeneralLinearGroup.mkOfDetNeZero A.val (by rw [A.2]; exact one_ne_zero))
  rw [Units.ext_iff, Units.val_mul, map_val] at hB
  change B.val = A.val * B.val.map φ at hB
  set δ := B.val.det with hδ
  have hδ0 : δ ≠ 0 := by
    have := B.isUnit.map Matrix.detMonoidHom
    simp only [Matrix.coe_detMonoidHom] at this
    exact this.ne_zero
  have hφδ : φ δ = δ := by
    have e := congrArg Matrix.det hB
    rw [Matrix.det_mul, A.2, one_mul] at e
    rw [hδ, RingHom.map_det, RingHom.mapMatrix_apply]; exact e.symm
  let i0 : Fin n := ⟨0, hn⟩
  let D : Matrix (Fin n) (Fin n) K := Matrix.diagonal (Function.update 1 i0 δ⁻¹)
  have hD : D.map φ = D := by
    rw [Matrix.diagonal_map (map_zero φ)]
    congr 1
    funext k
    by_cases e : k = i0
    · subst e; simp [map_inv₀, hφδ]
    · simp [Function.update_of_ne e]
  have hdetD : (B.val * D).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp [← hδ, hδ0]
  refine ⟨⟨B.val * D, hdetD⟩, ?_⟩
  apply Subtype.ext
  show B.val * D = A.val * (B.val * D).map φ
  rw [Matrix.map_mul, hD, ← Matrix.mul_assoc, ← hB]

theorem pgl_part (φ : K →+* K) (n : ℕ)
    (h : HasTrivialMonoidH1 (Matrix.GeneralLinearGroup (Fin n) K) (Matrix.GeneralLinearGroup.map φ)) :
    ∃ (φP : (Matrix.GeneralLinearGroup (Fin n) K ⧸
              Subgroup.center (Matrix.GeneralLinearGroup (Fin n) K)) →*
              (Matrix.GeneralLinearGroup (Fin n) K ⧸
              Subgroup.center (Matrix.GeneralLinearGroup (Fin n) K))),
            (∀ g, φP (QuotientGroup.mk g) =
              QuotientGroup.mk (Matrix.GeneralLinearGroup.map φ g)) ∧
            HasTrivialMonoidH1 (Matrix.GeneralLinearGroup (Fin n) K ⧸
              Subgroup.center (Matrix.GeneralLinearGroup (Fin n) K)) φP := by
  refine ⟨QuotientGroup.map _ _ (Matrix.GeneralLinearGroup.map φ)
    (Matrix.GeneralLinearGroup.map_center_le φ), fun g => rfl, ?_⟩
  exact part_quot _ _ _ _ (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _) (fun g => rfl) h

def orthSG (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) K) where
  carrier := {g | IsOrthogonal g.val}
  mul_mem' := fun {a b} ha hb => by
    show (a * b).val.transpose * (a * b).val = 1
    rw [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ a.val,
      show a.val.transpose * a.val = 1 from ha, Matrix.one_mul]
    exact hb
  one_mem' := by
    show (1 : Matrix (Fin n) (Fin n) K).transpose * 1 = 1
    simp
  inv_mem' := fun {g} hg => by
    have hg' : g.val.transpose * g.val = 1 := hg
    have e : (g⁻¹).val = g.val.transpose := by
      rw [Matrix.coe_units_inv]; exact Matrix.inv_eq_left_inv hg'
    show (g⁻¹).val.transpose * (g⁻¹).val = 1
    rw [e, Matrix.transpose_transpose]
    exact mul_eq_one_comm.1 hg'

theorem orth_part (p r : ℕ) [ExpChar K p] (hp : p.Prime) (hp2 : p ≠ 2) (_hr : 1 ≤ r) (n : ℕ)
    (hn : 1 ≤ n) :
    ∃ (O : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
          (hO : ∀ g ∈ O, Matrix.GeneralLinearGroup.map (iterateFrobenius K p r) g ∈ O),
          (∀ g, g ∈ O ↔ IsOrthogonal g.val) ∧
          ¬ HasTrivialMonoidH1 O (restrictEndo (Matrix.GeneralLinearGroup.map
            (iterateFrobenius K p r)) O hO) := by
  haveI := charP_of K p hp
  set φ := iterateFrobenius K p r with hφ
  have hO : ∀ g ∈ orthSG (K := K) n, Matrix.GeneralLinearGroup.map φ g ∈ orthSG n := by
    intro g hg
    have hg' : g.val.transpose * g.val = 1 := hg
    show (g.val.map φ).transpose * g.val.map φ = 1
    rw [← Matrix.transpose_map, ← Matrix.map_mul, hg', Matrix.map_one _ (map_zero φ) (map_one φ)]
  refine ⟨orthSG n, hO, fun g => Iff.rfl, ?_⟩
  rw [h1_iff]
  intro h
  let i0 : Fin n := ⟨0, hn⟩
  let Dm : Matrix (Fin n) (Fin n) K := Matrix.diagonal (Function.update 1 i0 (-1))
  have hDD : Dm * Dm = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext k
    by_cases e : k = i0
    · subst e; simp
    · simp [Function.update_of_ne e]
  have hdetD : Dm.det = -1 := by
    rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]; simp
  have hDt : Dm.transpose = Dm := Matrix.diagonal_transpose _
  let Dg : Matrix.GeneralLinearGroup (Fin n) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Dm (by rw [hdetD]; exact neg_ne_zero.2 one_ne_zero)
  have hDO : Dg ∈ orthSG n := by
    show Dm.transpose * Dm = 1
    rw [hDt, hDD]
  obtain ⟨B, hB⟩ := h ⟨Dg, hDO⟩
  have hB' : B.val.val = Dm * B.val.val.map φ := congrArg (fun x => x.val.val) hB
  have hBo : B.val.val.transpose * B.val.val = 1 := B.2
  set δ := B.val.val.det with hδ
  have hδ2 : δ * δ = 1 := by
    have := congrArg Matrix.det hBo
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have hφδ : φ δ = δ := by
    have hodd : Odd (p ^ r) := Odd.pow (hp.odd_of_ne_two hp2)
    obtain ⟨k, hk⟩ := hodd
    show δ ^ (p ^ r) = δ
    rw [hk, pow_succ, pow_mul, sq, hδ2, one_pow, one_mul]
  have e := congrArg Matrix.det hB'
  rw [Matrix.det_mul, hdetD, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← hδ, hφδ] at e
  have h2 : (2 : K) * δ = 0 := by linear_combination e
  have h2' : (2 : K) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : K) = 0 := by exact_mod_cast h0
    rw [CharP.cast_eq_zero_iff K p] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  have : δ = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h h2'
    · exact h
  rw [this, zero_mul] at hδ2
  exact zero_ne_one hδ2

end X306196

namespace X306196
open Polynomial

variable {K : Type} [Field K]

theorem ut_diag_ne {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) K) (hg : IsUpperTriangular g.val)
    (i : Fin n) : g.val i i ≠ 0 := by
  intro h0
  have := g.isUnit.map Matrix.detMonoidHom
  simp only [Matrix.coe_detMonoidHom] at this
  rw [ut_det _ hg] at this
  have h2 : (∏ k, (g.val : Matrix (Fin n) (Fin n) K) k k) = 0 :=
    Finset.prod_eq_zero (i := i) (Finset.mem_univ i) h0
  rw [h2] at this
  exact not_isUnit_zero this

theorem borel_LP (φ : K →+* K) (hA : ∀ a : K, a ≠ 0 → ∀ c : K, ∃ x : K, x = a * φ x + c)
    (hM : ∀ a : K, a ≠ 0 → ∃ x : K, x ≠ 0 ∧ x = a * φ x) {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) K) (hut : IsUpperTriangular A.val) :
    ∃ B : Matrix.GeneralLinearGroup (Fin n) K, B = A * Matrix.GeneralLinearGroup.map φ B := by
  choose dd hdd1 hdd2 using fun i => hM (A.val i i) (ut_diag_ne A hut i)
  obtain ⟨Bm, hB1, hB2, hB3⟩ := tri_solve φ hA A.val hut (ut_diag_ne A hut) dd hdd2
  have hdet : Bm.det ≠ 0 := by
    rw [ut_det _ hB1, Finset.prod_ne_zero_iff]; intro i _; rw [hB2]; exact hdd1 i
  exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero Bm hdet, Units.ext hB3⟩

theorem fixed_vec (hsc : IsSeparablyClosedField K) (q : ℕ) (hq0 : (q : K) = 0) (hq2 : 2 ≤ q)
    (φ : K →+* K) (hφ : ∀ x, φ x = x ^ q)
    (hM : ∀ a : K, a ≠ 0 → ∃ x : K, x ≠ 0 ∧ x = a * φ x)
    (A : Matrix.GeneralLinearGroup (Fin 2) K) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ i, v i = ∑ k, A.val i k * φ (v k) := by
  have hdet : A.val.det ≠ 0 := by
    have := A.isUnit.map Matrix.detMonoidHom
    simp only [Matrix.coe_detMonoidHom] at this
    exact this.ne_zero
  rw [Matrix.det_fin_two] at hdet
  set a := A.val 0 0
  set b := A.val 0 1
  set c := A.val 1 0
  set d := A.val 1 1
  by_cases hb : b = 0
  · have hd : d ≠ 0 := by intro h; apply hdet; rw [hb, h]; ring
    obtain ⟨y, hy0, hy⟩ := hM d hd
    refine ⟨![0, y], fun h => hy0 (by simpa using congrFun h 1), fun i => ?_⟩
    fin_cases i
    · simp [Fin.sum_univ_two]; exact Or.inl hb
    · simp [Fin.sum_univ_two]; exact hy
  · obtain ⟨β, hβ⟩ : ∃ β, β * b = d := ⟨d / b, by field_simp⟩
    obtain ⟨α, hαdef⟩ : ∃ α, α = c - β * a := ⟨_, rfl⟩
    have hα : α ≠ 0 := by
      intro h; apply hdet
      have : α * b = c * b - d * a := by rw [hαdef, ← hβ]; ring
      rw [h, zero_mul] at this
      linear_combination this
    set A2 := b * φ α
    set A1 := a + b * φ β
    have hA2 : A2 ≠ 0 := mul_ne_zero hb (by rw [hφ]; exact pow_ne_zero _ hα)
    let g : K[X] := C A2 * X ^ (q * q - 1) + C A1 * X ^ (q - 1) - 1
    have h4 : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq2
    have hqq : q - 1 < q * q - 1 := by omega
    have hfg : X * g = C A2 * X ^ (q * q) + C A1 * X ^ q - X := by
      have e1 : X ^ (q * q) = (X : K[X]) * X ^ (q * q - 1) := by
        rw [← pow_succ']; congr 1; omega
      have e2 : X ^ q = (X : K[X]) * X ^ (q - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e1, e2]; ring
    have hsep : g.Separable := by
      apply Polynomial.Separable.of_mul_right (f := X)
      rw [hfg, Polynomial.Separable]
      have : derivative (C A2 * X ^ (q * q) + C A1 * X ^ q - X) = -1 := by
        simp [derivative_X_pow, hq0]
      rw [this]
      exact ⟨0, -1, by ring⟩
    have hcoeff : g.coeff (q * q - 1) = A2 := by
      simp only [g, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_one]
      rw [if_neg (by omega : ¬ q * q - 1 = q - 1), if_neg (by omega : ¬ q * q - 1 = 0)]
      simp
    obtain ⟨x, hx⟩ := hsc g (le_trans (by omega) (le_natDegree_of_ne_zero (hcoeff ▸ hA2))) hsep
    have hx' : A2 * x ^ (q * q - 1) + A1 * x ^ (q - 1) - 1 = 0 := by
      simpa [g] using hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega), zero_pow (by omega)] at hx'
      simp at hx'
    have hxe : A2 * x ^ (q * q) + A1 * x ^ q - x = 0 := by
      have e1 : x ^ (q * q) = x * x ^ (q * q - 1) := by
        rw [← pow_succ']; congr 1; omega
      have e2 : x ^ q = x * x ^ (q - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e1, e2]; linear_combination x * hx'
    set y := α * x ^ q + β * x with hydef
    have hφx : φ x = x ^ q := hφ x
    have hφy : φ y = φ α * x ^ (q * q) + φ β * x ^ q := by
      rw [hydef, map_add, map_mul, map_mul, map_pow, hφx, ← pow_mul]
    have h0 : x = a * φ x + b * φ y := by
      rw [hφy, hφx]; linear_combination -hxe
    refine ⟨![x, y], fun h => hx0 (by simpa using congrFun h 0), fun i => ?_⟩
    fin_cases i
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta]
      exact h0
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
      show y = c * φ x + d * φ y
      rw [← hβ]
      rw [hφx] at h0 ⊢
      linear_combination β * h0 + hydef + x ^ q * hαdef

theorem gl2_LP (hsc : IsSeparablyClosedField K) (q : ℕ) (hq0 : (q : K) = 0) (hq2 : 2 ≤ q)
    (φ : K →+* K) (hφ : ∀ x, φ x = x ^ q)
    (hA : ∀ a : K, a ≠ 0 → ∀ c : K, ∃ x : K, x = a * φ x + c)
    (hM : ∀ a : K, a ≠ 0 → ∃ x : K, x ≠ 0 ∧ x = a * φ x) :
    LP (Matrix.GeneralLinearGroup (Fin 2) K) (Matrix.GeneralLinearGroup.map φ) := by
  intro A
  obtain ⟨v, hv0, hv⟩ := fixed_vec hsc q hq0 hq2 φ hφ hM A
  have hT : ∃ T : Matrix.GeneralLinearGroup (Fin 2) K, ∀ i, T.val i 0 = v i := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1; apply hv0; funext i; fin_cases i
        · exact h0
        · exact h1
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![v 0, 1; v 1, 0] (by
        rw [Matrix.det_fin_two_of]; simpa using h1), fun i => ?_⟩
      fin_cases i <;> rfl
    · refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![v 0, 0; v 1, 1] (by
        rw [Matrix.det_fin_two_of]; simpa using h0), fun i => ?_⟩
      fin_cases i <;> rfl
  obtain ⟨T, hT⟩ := hT
  set A' := T⁻¹ * A * Matrix.GeneralLinearGroup.map φ T with hA'
  have hcol : ∀ k, (A.val * T.val.map φ) k 0 = T.val k 0 := by
    intro k
    rw [Matrix.mul_apply, hT k, hv k]
    apply Finset.sum_congr rfl
    intro l _
    rw [Matrix.map_apply, hT l]
  have hut : IsUpperTriangular A'.val := by
    intro i j hij
    have hij' : i.val = 1 ∧ j.val = 0 := by
      have := i.isLt; have := j.isLt; rw [Fin.lt_def] at hij; omega
    have hi : i = 1 := Fin.ext hij'.1
    have hj : j = 0 := Fin.ext hij'.2
    subst hi hj
    rw [hA', Units.val_mul, Units.val_mul, map_val, Matrix.mul_assoc, Matrix.mul_apply]
    have : ∑ k, (T⁻¹).val 1 k * (A.val * T.val.map φ) k 0 = ((T⁻¹).val * T.val) 1 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [hcol k]
    rw [this, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_ne (by decide)]
  obtain ⟨B', hB'⟩ := borel_LP φ hA hM A' hut
  refine ⟨T * B', ?_⟩
  rw [map_mul]
  conv_lhs => rw [hB', hA']
  group

end X306196

namespace X306196

theorem frob_facts (K : Type) [Field K] (p r : ℕ) [ExpChar K p] (hp : p.Prime) (hr : 1 ≤ r)
    (hsc : IsSeparablyClosedField K) :
    (∀ a : K, a ≠ 0 → ∀ c : K, ∃ x : K, x = a * iterateFrobenius K p r x + c) ∧
    (∀ a : K, a ≠ 0 → ∃ x : K, x ≠ 0 ∧ x = a * iterateFrobenius K p r x) := by
  have hq0 := q_zero K p r hp hr
  have hq2 := q_two p r hp hr
  refine ⟨fun a ha c => ?_, fun a ha => ?_⟩
  · obtain ⟨x, hx⟩ := solveA hsc _ hq0 hq2 a ha c
    exact ⟨x, by rw [iterateFrobenius_def]; exact hx⟩
  · obtain ⟨x, hx0, hx⟩ := solveM hsc _ hq0 hq2 a ha
    exact ⟨x, hx0, by rw [iterateFrobenius_def]; exact hx⟩

end X306196

theorem OMA.solution : type_of% @OMA.S_mo_306196.main := by
  refine ⟨fun G _ φ => X306196.h1_iff G φ, X306196.part_ext, X306196.part_quot,
    X306196.part_prod, ?_, ?_, ?_, X306196.part_const, ?_⟩
  · intro K _ p r _ hp hr hsc
    obtain ⟨hA, hM⟩ := X306196.frob_facts K p r hp hr hsc
    exact X306196.tori_part _ hA hM
  · intro K _ p r _ hp hr hsc φ n
    obtain ⟨hA, hM⟩ := X306196.frob_facts K p r hp hr hsc
    exact X306196.borel_part _ hA hM n
  · intro K _ p r _ hp hr hsc φ
    obtain ⟨hA, hM⟩ := X306196.frob_facts K p r hp hr hsc
    have gl2 := (X306196.h1_iff _ _).2 (X306196.gl2_LP hsc (p ^ r) (X306196.q_zero K p r hp hr)
      (X306196.q_two p r hp hr) (iterateFrobenius K p r) (fun x => rfl) hA hM)
    refine ⟨gl2, X306196.gl_to_sl _ 2 (by norm_num) gl2, fun n hn => ⟨fun h =>
      ⟨X306196.gl_to_sl _ n hn h, X306196.pgl_part _ n h⟩, X306196.gl_col_iff _ n⟩⟩
  · intro K _ p r _ hp hp2 hr φ n hn
    exact X306196.orth_part p r hp hp2 hr n hn
