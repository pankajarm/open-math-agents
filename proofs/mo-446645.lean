import OMAStatements.S_mo_446645
import Mathlib

namespace W244B
open OMA.S_mo_446645.TriangleRigidity

noncomputable def F (ψ : ℝ →ₗ[ℚ] ℚ) (e : Edge) : ℚ :=
  ψ (atPoint e.line e.first).1 * ψ (atPoint e.line e.last).2 -
    ψ (atPoint e.line e.last).1 * ψ (atPoint e.line e.first).2

lemma F_split (ψ : ℝ →ₗ[ℚ] ℚ) (l : Line) (a b c : ℝ) :
    F ψ ⟨l, a, b⟩ + F ψ ⟨l, b, c⟩ = F ψ ⟨l, a, c⟩ := by
  rcases l with ⟨d, c0⟩
  cases d <;> simp only [F, atPoint, map_sub, map_neg] <;> ring

lemma F_sub (ψ : ℝ →ₗ[ℚ] ℚ) {e : Edge} {s : Multiset Edge} (h : Subdivides e s) :
    (s.map (F ψ)).sum = F ψ e := by
  induction h with
  | keep e => simp
  | split l a b c _ _ ih1 ih2 =>
    rw [Multiset.map_add, Multiset.sum_add, ih1, ih2, F_split]

lemma F_rev (ψ : ℝ →ₗ[ℚ] ℚ) (e : Edge) : F ψ e.reverse = - F ψ e := by
  simp only [F, Edge.reverse]; ring

lemma tile_F (ψ : ℝ →ₗ[ℚ] ℚ) (t : Tile) :
    ∑ j, F ψ (t.side j) = (if t.kind.tilted then 2 else 1) * (ψ t.kind.scale)^2 := by
  have hk : ∀ (k : ℤ) (x : ℝ), ψ ((k : ℝ) * x) = (k : ℚ) * ψ x := by
    intro k x
    have : ((k : ℝ) * x) = (k : ℚ) • x := by simp [Rat.smul_def]
    rw [this, map_smul, smul_eq_mul]
  rcases t with ⟨⟨x, y⟩, k⟩
  generalize hs : k.scale = s
  cases k <;>
  simp only [Fin.sum_univ_three, Tile.side, Tile.advance, Edge.finish, edgeAt, through, param,
    atPoint, Kind.code, F, hs, Kind.tilted, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, if_true, if_false,
    map_add, map_sub, map_neg, hk, reduceCtorEq] <;> push_cast <;> ring


lemma exists_psi : ∃ ψ : ℝ →ₗ[ℚ] ℚ, ψ 1 = 0 ∧ ψ (Real.sqrt 2 / 2) ≠ 0 := by
  let P := Submodule.span ℚ ({(1:ℝ)} : Set ℝ)
  have hn : P.mkQ (Real.sqrt 2 / 2) ≠ 0 := by
    rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    rintro ⟨q, hq⟩
    apply irrational_sqrt_two
    refine ⟨2*q, ?_⟩
    rw [Rat.smul_def, mul_one] at hq
    push_cast; linarith
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ (ℝ ⧸ P), φ (P.mkQ (Real.sqrt 2 / 2)) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hn ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  refine ⟨φ.comp P.mkQ, ?_, hφ⟩
  have : P.mkQ 1 = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton_self _
  simp [this]

lemma rigid : ∀ (I : Type) [Fintype I] (t : I → Tile) (m n : ℕ)
      (pieces : I → Fin 3 → Multiset Edge) (boundary : Fin 4 → Multiset Edge),
      (∀ i j, Subdivides ((t i).side j) (pieces i j)) →
      (∀ j, Subdivides (rectEdge m n j) (boundary j)) →
      (∃ inside : Multiset Edge, (∑ i, ∑ j, pieces i j) =
        (∑ j, boundary j) + inside + inside.map Edge.reverse) →
      ∀ i, (t i).kind.tilted=false := by
  intro I _ t m n pieces boundary hp hb ⟨inside, heq⟩ i0
  obtain ⟨ψ, h1, h2⟩ := exists_psi
  let G : Multiset Edge →+ ℚ :=
    Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (F ψ))
  have hG : ∀ s, G s = (s.map (F ψ)).sum := fun s => rfl
  have hint : ∀ k : ℕ, ψ (k:ℝ) = 0 := by
    intro k
    rw [show ((k:ℝ)) = (k:ℚ) • (1:ℝ) by simp [Rat.smul_def], map_smul, h1, smul_zero]
  have hrect : ∀ j, F ψ (rectEdge m n j) = 0 := by
    intro j
    fin_cases j <;> simp [rectEdge, rectCode, edgeAt, through, param, atPoint, F, hint]
  have hL := congrArg G heq
  simp only [map_sum, map_add] at hL
  simp only [hG, Multiset.map_map] at hL
  have hrev : (F ψ ∘ Edge.reverse) = fun e => - F ψ e := funext (F_rev ψ)
  rw [hrev, Multiset.sum_map_neg] at hL
  simp only [fun i j => F_sub ψ (hp i j), fun j => F_sub ψ (hb j), hrect, tile_F] at hL
  simp only [Finset.sum_const_zero, zero_add, add_neg_cancel] at hL
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ (if (t i).kind.tilted then (2:ℚ) else 1) * (ψ (t i).kind.scale)^2 := by
    intro i _
    apply mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hL i0 (Finset.mem_univ _)
  by_contra hc
  have ht : (t i0).kind.tilted = true := by simpa using hc
  rw [ht, if_pos rfl] at this
  have hs : (t i0).kind.scale = Real.sqrt 2 / 2 := by simp [Kind.scale, ht]
  rw [hs] at this
  apply h2
  nlinarith [sq_nonneg (ψ (Real.sqrt 2 / 2))]

end W244B

namespace W244C
open OMA.S_mo_446645 TriangleGrid TriangleTransfer TriangleWeighted Finset
open scoped Matrix

lemma card_legal : ∀ q : Mask, Fintype.card {e : Mask // legal q e = true} = factor q := by
  decide

lemma card_eq (m N : ℕ) : Fintype.card (Tiling m N) =
    ∑ d : Pattern m N, ∏ j : Fin (N+1), interface (beforeRow d j) (afterRow d j) := by
  have : Fintype.card (Tiling m N) = Fintype.card (Σ d : Pattern m N,
      {e : Vertex m N → Mask // ∀ v, legal (boardMask d v) (e v) = true}) := rfl
  rw [this, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (β := fun _ : Vertex m N => Mask)
    (p := fun v e => legal (boardMask d v) e = true)), Fintype.card_pi]
  simp only [Fintype.prod_prod_type, interface, boardMask]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun x _ => ?_
  exact (Fintype.card_congr (Equiv.refl _)).trans (card_legal _)

noncomputable def R (m n : ℕ) (e : Fin (n+1) → Row m) : ℕ :=
  ∏ j : Fin (n+1), interface (some (e j)) (afterRow e j.succ)

lemma Q_eq (m n : ℕ) (d : Fin (n+1) → Row m) :
    ∏ j : Fin (n+2), interface (beforeRow d j) (afterRow d j) = bottom m (d 0) * R m n d := by
  rw [Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ => ?_)
  · simp [beforeRow, afterRow, bottom]
  · simp [beforeRow]

lemma R_succ (m n : ℕ) (r : Row m) (d : Fin (n+1) → Row m) :
    R m (n+1) (Fin.cons r d) = interface (some r) (some (d 0)) * R m n d := by
  unfold R
  rw [Fin.prod_univ_succ]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ => ?_)
  · simp [afterRow]
  · rw [Fin.cons_succ]
    congr 1
    simp only [afterRow, Fin.val_succ]
    split_ifs <;> first | rfl | omega

lemma R_sum (m n : ℕ) (r : Row m) :
    ∑ d : Fin n → Row m, R m n (Fin.cons r d) = ((matrix m)^n *ᵥ top m) r := by
  induction n generalizing r with
  | zero =>
    simp [R, afterRow, top]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [R_succ]
    rw [← (Fin.consEquiv (fun _ => Row m)).sum_comp, Fintype.sum_prod_type]
    have hc : ∀ x : Row m × (Fin n → Row m), (Fin.consEquiv (fun _ => Row m)) x = Fin.cons x.1 x.2 := fun _ => rfl
    simp only [hc, Fin.cons_zero]
    conv_rhs => rw [show (matrix m ^ n *ᵥ top m) = fun r' => ∑ d, R m n (Fin.cons r' d) from
      funext fun r' => (ih r').symm]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, matrix, Matrix.of_apply]

lemma card_transfer (m n : ℕ) : Fintype.card (Tiling m (n+1)) =
    (bottom m) ⬝ᵥ ((matrix m)^n *ᵥ top m) := by
  rw [card_eq]
  simp only [Q_eq]
  rw [← (Fin.consEquiv (fun _ => Row m)).sum_comp, Fintype.sum_prod_type]
  have hc : ∀ x : Row m × (Fin n → Row m), (Fin.consEquiv (fun _ => Row m)) x = Fin.cons x.1 x.2 := fun _ => rfl
  simp only [dotProduct, hc, Fin.cons_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, R_sum]


lemma weighted (m n t : ℕ) (d : Pattern m n) :
    (∑ e ∈ Fintype.piFinset (fun v : Vertex m n => univ.filter (fun e => legal (boardMask d v) e)),
        t^(∑ v, joins (e v))) = ∏ v, factorAt t (boardMask d v) := by
  have loc : ∀ q : Mask, ∑ e ∈ univ.filter (fun e => legal q e), t^(joins e) = factorAt t q := by
    rintro ⟨a, b, c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [Finset.sum_filter, Fintype.sum_prod_type, legal, joins, factorAt] <;> ring
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  refine (Finset.prod_univ_sum (fun v : Vertex m n => univ.filter (fun e => legal (boardMask d v) e))
    (fun _ e => t^(joins e))).symm.trans ?_
  exact Finset.prod_congr rfl fun v _ => loc _

lemma part0 (m n : ℕ) : partitionSum m n 0 = 2^(m*n) := by
  simp [partitionSum, factorAt, pow_mul]

lemma m1_eig : matrix 1 *ᵥ top 1 = 3 • top 1 := by decide

lemma m1_pow (n : ℕ) : (matrix 1)^n *ᵥ top 1 = 3^n • top 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, m1_eig, smul_smul,
      pow_succ]

lemma m1_card (n : ℕ) : Fintype.card (Tiling 1 (n+1)) = 2*3^n := by
  rw [card_transfer, m1_pow, dotProduct_smul, smul_eq_mul]
  have : bottom 1 ⬝ᵥ top 1 = 2 := by decide
  rw [this, mul_comm]

lemma m2_vals : Fintype.card (Tiling 2 1)=6 ∧ Fintype.card (Tiling 2 2)=69 ∧
    Fintype.card (Tiling 2 3)=764 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_transfer]; decide
  · rw [card_transfer]; decide
  · rw [card_transfer]; decide


lemma m2_rec (n : ℕ) : Fintype.card (Tiling 2 (n+4))+40*Fintype.card (Tiling 2 (n+1)) =
      9*Fintype.card (Tiling 2 (n+3))+28*Fintype.card (Tiling 2 (n+2)) := by
  have key : (matrix 2)^3 *ᵥ top 2 + 40 • top 2 =
      9 • ((matrix 2)^2 *ᵥ top 2) + 28 • (matrix 2 *ᵥ top 2) := by decide
  have h := congrArg (fun w => bottom 2 ⬝ᵥ ((matrix 2)^n *ᵥ w)) key
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
    Matrix.mulVec_mulVec, ← pow_add, ← pow_succ, smul_eq_mul] at h
  rw [show n + 4 = (n+3)+1 by ring, show n + 3 = (n+2)+1 by ring, show n + 2 = (n+1)+1 by ring,
    card_transfer, card_transfer, card_transfer, card_transfer]
  rw [show n + 2 + 1 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring] at *
  omega

end W244C

open OMA.S_mo_446645 TriangleGrid TriangleTransfer TriangleWeighted TriangleRigidity Finset in
theorem OMA.solution : type_of% @OMA.S_mo_446645.main :=
  ⟨W244C.card_transfer, W244C.weighted, W244C.part0, W244C.m1_card, W244C.m2_vals,
    W244C.m2_rec, W244B.rigid⟩
