import OMAStatements.S_mo_454037
import Mathlib

namespace W200
open Matrix ComplexConjugate

def Q (a b : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![a, -conj b, 0, 0; b, conj a, 0, 0; 0, 0, a, -conj b; 0, 0, b, conj a]

lemma Q_mul (a b c d : ℂ) : Q a b * Q c d = Q (a*c - conj b * d) (b*c + conj a * d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma Q_add (a b c d : ℂ) : Q a b + Q c d = Q (a+c) (b+d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q] <;> ring

lemma Q_sub (a b c d : ℂ) : Q a b - Q c d = Q (a-c) (b-d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q] <;> ring

lemma Q_smul (r : ℝ) (a b : ℂ) : r • Q a b = Q (r*a) (r*b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Complex.real_smul]

lemma Q_conjT (a b : ℂ) : (Q a b)ᴴ = Q (conj a) (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.conjTranspose_apply]

lemma Q_one : (1 : Matrix (Fin 4) (Fin 4) ℂ) = Q 1 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q]

lemma Q_zero : (0 : Matrix (Fin 4) (Fin 4) ℂ) = Q 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q]

lemma Q_inj {a b c d : ℂ} (h : Q a b = Q c d) : a = c ∧ b = d := by
  constructor
  · simpa [Q] using congrFun (congrFun h 0) 0
  · simpa [Q] using congrFun (congrFun h 1) 0

lemma Q_neg' (a b : ℂ) : -Q a b = Q (-a) (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q]

def D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![1, 1, -1, -1]

lemma D_Q (a b : ℂ) : D * Q a b = Q a b * D := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q, D, Matrix.mul_apply, Fin.sum_univ_four]

lemma D_D : D * D = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [D]

lemma D_conjT : Dᴴ = D := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.conjTranspose_apply]

lemma trace_DQ (a b : ℂ) : (D * Q a b).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_four, Q, D]

lemma Q_br (a b c d : ℂ) : Q a b * Q c d - Q c d * Q a b =
    Q (conj d * b - conj b * d) (b * (c - conj c) + d * (conj a - a)) := by
  rw [Q_mul, Q_mul, Q_sub]; congr 1 <;> ring

end W200
namespace W200
open Matrix ComplexConjugate

def S : Subalgebra ℝ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {M | ∃ a b, M = Q a b}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨_, _, Q_mul a b c d⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨_, _, Q_add a b c d⟩
  algebraMap_mem' r := ⟨r, 0, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Algebra.algebraMap_eq_smul_one]⟩

lemma Q_mem (a b : ℂ) : Q a b ∈ S := ⟨a, b, rfl⟩

lemma S_closed : IsClosed (S : Set (Matrix (Fin 4) (Fin 4) ℂ)) :=
  (Subalgebra.toSubmodule S).closed_of_finiteDimensional

lemma S_conjT {X : Matrix (Fin 4) (Fin 4) ℂ} (h : X ∈ S) : Xᴴ ∈ S := by
  obtain ⟨a, b, rfl⟩ := h
  rw [Q_conjT]; exact Q_mem _ _

lemma D_comm {X : Matrix (Fin 4) (Fin 4) ℂ} (h : X ∈ S) : D * X = X * D := by
  obtain ⟨a, b, rfl⟩ := h
  exact D_Q a b

def g : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {X | X ∈ S ∧ Xᴴ = -X}
  add_mem' {X Y} hX hY := ⟨S.add_mem hX.1 hY.1, by
    rw [Matrix.conjTranspose_add, hX.2, hY.2, neg_add]⟩
  zero_mem' := ⟨S.zero_mem, by simp⟩
  smul_mem' c {X} hX := ⟨S.smul_mem hX.1 c, by
    rw [Matrix.conjTranspose_smul, hX.2, smul_neg]; simp⟩

lemma conj_eq_neg_iff (a : ℂ) : conj a = -a ↔ a = (a.im : ℂ) * Complex.I := by
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    simp at h1
    apply Complex.ext <;> simp <;> linarith
  · intro h
    rw [h]; simp

lemma mem_g {X : Matrix (Fin 4) (Fin 4) ℂ} : X ∈ g ↔ ∃ x : ℝ, ∃ b, X = Q (x * Complex.I) b := by
  constructor
  · rintro ⟨⟨a, b, rfl⟩, h⟩
    rw [Q_conjT] at h
    have h2 := (Q_inj (h.trans (Q_neg' a b))).1
    exact ⟨a.im, b, by rw [← (conj_eq_neg_iff a).1 h2]⟩
  · rintro ⟨x, b, rfl⟩
    refine ⟨Q_mem _ _, ?_⟩
    rw [Q_conjT, Q_neg']; congr 1 <;> simp

def G : Subgroup (Matrix.unitaryGroup (Fin 4) ℂ) where
  carrier := {U | U.1 ∈ S}
  mul_mem' {U V} hU hV := S.mul_mem hU hV
  one_mem' := S.one_mem
  inv_mem' {U} hU := by
    change (star U).1 ∈ S
    rw [Unitary.coe_star]; exact S_conjT hU

lemma exp_mem_G {X : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ g) :
    NormedSpace.exp X ∈ (Subtype.val '' (G : Set (Matrix.unitaryGroup (Fin 4) ℂ))) := by
  have hu : NormedSpace.exp X ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, NormedSpace.star_exp]
    change NormedSpace.exp X * NormedSpace.exp Xᴴ = 1
    rw [hX.2, ← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl X)), add_neg_cancel,
      NormedSpace.exp_zero]
  exact ⟨⟨_, hu⟩, NormedSpace.exp_mem S_closed hX.1, rfl⟩

open scoped Norms.Operator in
lemma mem_of_exp {X : Matrix (Fin 4) (Fin 4) ℂ} (h : ∀ t : ℝ, NormedSpace.exp (t • X) ∈ S) :
    X ∈ S := by
  have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd
  have ht := hd.tendsto_slope_zero
  apply S_closed.mem_of_tendsto ht
  filter_upwards with t
  simp only [zero_add, zero_smul, NormedSpace.exp_zero]
  exact S.smul_mem (S.sub_mem (h t) S.one_mem) _

end W200
namespace W200
open Matrix ComplexConjugate

lemma Q_unit {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1) :
    Q a b ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change Q a b * (Q a b)ᴴ = 1
  rw [Q_conjT, Q_mul, Q_one]
  have h' : ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) = 1 := by rw [h]; simp
  push_cast at h'
  congr 1
  · linear_combination (Complex.mul_conj a) + (Complex.mul_conj b) + h'
  · ring

lemma Q_cont : Continuous (fun p : ℂ × ℂ => Q p.1 p.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [Q] <;> fun_prop

lemma normsq_E (v : EuclideanSpace ℂ (Fin 2)) :
    ‖v‖ ^ 2 = Complex.normSq (v 0) + Complex.normSq (v 1) := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Complex.normSq_eq_norm_sq]

lemma rank_E : 1 < Module.rank ℝ (EuclideanSpace ℂ (Fin 2)) := by
  have h : Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 4 := by
    rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (Fin 2 → ℂ))]
    simp [Module.finrank_pi_fintype]
  rw [← Module.finrank_eq_rank, h]; norm_num

noncomputable def fS (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Matrix.unitaryGroup (Fin 4) ℂ :=
  ⟨Q (v.1 0) (v.1 1), Q_unit (by
    have h1 := v.2
    rw [mem_sphere_zero_iff_norm] at h1
    rw [← normsq_E, h1]; norm_num)⟩

lemma fS_cont : Continuous fS :=
  (Q_cont.comp (by fun_prop :
    Continuous fun v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 => (v.1 0, v.1 1))).subtype_mk _

lemma G_eq : (G : Set (Matrix.unitaryGroup (Fin 4) ℂ)) = Set.range fS := by
  ext U; constructor
  · intro hU
    obtain ⟨a, b, hab⟩ := (hU : U.1 ∈ S)
    have hu := U.2
    rw [Matrix.mem_unitaryGroup_iff] at hu
    change U.1 * (U.1)ᴴ = 1 at hu
    rw [hab, Q_conjT, Q_mul, Q_one] at hu
    have h1 := (Q_inj hu).1
    have h2 : ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) = 1 := by
      rw [← h1]; push_cast; rw [← Complex.mul_conj, ← Complex.mul_conj]; ring
    have h3 : Complex.normSq a + Complex.normSq b = 1 := by exact_mod_cast h2
    refine ⟨⟨WithLp.toLp 2 ![a, b], ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      have h4 := normsq_E (WithLp.toLp 2 ![a, b])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h4
      rw [h3] at h4
      have h0 := norm_nonneg (WithLp.toLp 2 ![a, b] : EuclideanSpace ℂ (Fin 2))
      nlinarith
    · apply Subtype.ext
      simp [fS, hab]
  · rintro ⟨v, rfl⟩; exact Q_mem _ _

lemma G_conn : IsConnected (G : Set (Matrix.unitaryGroup (Fin 4) ℂ)) := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere rank_E 0 zero_le_one)
  rw [G_eq]; exact isConnected_range fS_cont

lemma G_cpt : IsCompact (G : Set (Matrix.unitaryGroup (Fin 4) ℂ)) := by
  rw [G_eq]; exact isCompact_range fS_cont

lemma mkG {u v : ℂ} (h : Complex.normSq u + Complex.normSq v = 1) :
    ∃ U ∈ G, U.1 = Q u v := ⟨⟨Q u v, Q_unit h⟩, Q_mem _ _, rfl⟩

lemma g_br {X Y : Matrix (Fin 4) (Fin 4) ℂ} (hX : X ∈ g) (hY : Y ∈ g) : X * Y - Y * X ∈ g := by
  refine ⟨S.sub_mem (S.mul_mem hX.1 hY.1) (S.mul_mem hY.1 hX.1), ?_⟩
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX.2, hY.2]
  noncomm_ring

lemma g_inv {U : Matrix (Fin 4) (Fin 4) ℂ} (hU : U ∈ S) {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : X ∈ g) : U * X * Uᴴ ∈ g := by
  refine ⟨S.mul_mem (S.mul_mem hU hX.1) (S_conjT hU), ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX.2]
  noncomm_ring

end W200
namespace W200
open Matrix ComplexConjugate

noncomputable def E (x y z : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  D * Q (x * Complex.I) (y + z * Complex.I)

lemma E_add (x y z x' y' z' : ℝ) : E x y z + E x' y' z' = E (x + x') (y + y') (z + z') := by
  unfold E; rw [← mul_add, Q_add]; congr 2 <;> push_cast <;> ring

lemma E_smul (r x y z : ℝ) : r • E x y z = E (r * x) (r * y) (r * z) := by
  unfold E; rw [← Matrix.mul_smul, Q_smul]; congr 2 <;> push_cast <;> ring

lemma conj_gen (u v a b : ℂ) : Q u v * (D * Q a b) * (Q u v)ᴴ =
    D * Q ((u * a - conj v * b) * conj u - conj (v * a + conj u * b) * -v)
      ((v * a + conj u * b) * conj u + conj (u * a - conj v * b) * -v) := by
  rw [← mul_assoc, ← D_Q, mul_assoc D, Q_mul, Q_conjT, mul_assoc, Q_mul]

lemma conj1 (x y z : ℝ) : Q Complex.I 0 * E x y z * (Q Complex.I 0)ᴴ = E x (-y) (-z) := by
  unfold E; rw [conj_gen]; congr 2 <;> apply Complex.ext <;> simp

lemma conj2 (x y z : ℝ) : Q 0 1 * E x y z * (Q 0 1)ᴴ = E (-x) y (-z) := by
  unfold E; rw [conj_gen]; congr 2 <;> apply Complex.ext <;> simp

lemma conj3 (x y z : ℝ) :
    Q (⟨1/2, 1/2⟩ : ℂ) (⟨1/2, 1/2⟩ : ℂ) * E x y z *
      (Q (⟨1/2, 1/2⟩ : ℂ) (⟨1/2, 1/2⟩ : ℂ))ᴴ = E y z x := by
  unfold E; rw [conj_gen]; congr 2 <;> apply Complex.ext <;> simp <;> ring

lemma irr (P : ℝ → ℝ → ℝ → Prop)
    (hadd : ∀ x y z x' y' z', P x y z → P x' y' z' → P (x + x') (y + y') (z + z'))
    (hsm : ∀ r x y z, P x y z → P (r * x) (r * y) (r * z))
    (h1 : ∀ x y z, P x y z → P x (-y) (-z))
    (h2 : ∀ x y z, P x y z → P (-x) y (-z))
    (hc : ∀ x y z, P x y z → P y z x)
    (x y z : ℝ) (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) (hP : P x y z) : ∀ a b c, P a b c := by
  have cv : ∀ {a b c a' b' c'}, P a b c → a = a' → b = b' → c = c' → P a' b' c' := by
    rintro a b c _ _ _ h rfl rfl rfl; exact h
  have px : P x 0 0 := cv (hsm (1/2) _ _ _ (hadd _ _ _ _ _ _ hP (h1 _ _ _ hP))) (by ring)
    (by ring) (by ring)
  have py : P 0 y 0 := cv (hsm (1/2) _ _ _ (hadd _ _ _ _ _ _ hP (h2 _ _ _ hP))) (by ring)
    (by ring) (by ring)
  have pz : P 0 0 z := cv (hsm (1/2) _ _ _ (hadd _ _ _ _ _ _ hP (h1 _ _ _ (h2 _ _ _ hP))))
    (by ring) (by ring) (by ring)
  have basis : ∀ t : ℝ, t ≠ 0 → P t 0 0 → ∀ a b c, P a b c := by
    intro t ht h a b c
    have e1 : P 1 0 0 := cv (hsm t⁻¹ _ _ _ h) (by field_simp) (by ring) (by ring)
    have e3 : P 0 0 1 := hc _ _ _ e1
    have e2 : P 0 1 0 := hc _ _ _ (hc _ _ _ e1)
    exact cv (hadd _ _ _ _ _ _ (hadd _ _ _ _ _ _ (hsm a _ _ _ e1) (hsm b _ _ _ e2)) (hsm c _ _ _ e3))
      (by ring) (by ring) (by ring)
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · have hz : z ≠ 0 := fun hz => hne ⟨hx, hy, hz⟩
      exact basis z hz (hc _ _ _ (hc _ _ _ pz))
    · exact basis y hy (hc _ _ _ py)
  · exact basis x hx px

lemma injD : Function.Injective (LinearMap.mulLeft ℝ D) := by
  intro X Y h
  have h' : D * (D * X) = D * (D * Y) := by
    change D * X = D * Y at h; rw [h]
  rwa [← mul_assoc, ← mul_assoc, D_D, one_mul, one_mul] at h'

lemma norm_half : Complex.normSq (⟨1/2, 1/2⟩ : ℂ) + Complex.normSq (⟨1/2, 1/2⟩ : ℂ) = 1 := by
  simp [Complex.normSq_apply]; norm_num

end W200

open OMA.S_mo_454037 W200 ComplexConjugate Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_454037.main := by
  have hW : ∀ X ∈ g, D * X ∈ g.map (LinearMap.mulLeft ℝ D) := fun X hX => ⟨X, hX, rfl⟩
  refine ⟨4, G, g, fun X hX => hX.2, fun X hX Y hY => g_br hX hY, G_conn, G_cpt, ?_, g,
    g.map (LinearMap.mulLeft ℝ D), ⟨⟨le_rfl, fun X hX Y hY => g_br hX hY⟩,
      ⟨Q Complex.I 0, mem_g.2 ⟨1, 0, by simp⟩, Q 0 1, mem_g.2 ⟨0, 1, by simp⟩, ?_⟩, ?_⟩,
    fun U hU X hX => g_inv hU hX, ?_, ?_, ?_, ?_,
    Submodule.equivMapOfInjective (LinearMap.mulLeft ℝ D) injD g, ?_⟩
  · intro X
    constructor
    · intro hX
      exact ⟨hX.2, fun t => exp_mem_G (g.smul_mem t hX)⟩
    · rintro ⟨hu, h⟩
      refine ⟨mem_of_exp fun t => ?_, hu⟩
      obtain ⟨U, hU, he⟩ := h t
      rw [← he]; exact hU
  · rw [Q_mul, Q_mul, Q_sub]
    intro h
    have := (Q_inj (h.trans Q_zero)).2
    simp at this
    have h2 := congrArg Complex.im this
    norm_num at h2
  · intro J ⟨hJg, hJ⟩
    by_cases hb : J = ⊥
    · exact Or.inl hb
    right
    apply le_antisymm hJg
    have cv : ∀ {a b a' b' : ℂ}, Q a b ∈ J → a = a' → b = b' → Q a' b' ∈ J := by
      rintro a b _ _ h rfl rfl; exact h
    have br : ∀ {a b c d : ℂ}, Q a b ∈ g → Q c d ∈ J →
        Q (conj d * b - conj b * d) (b * (c - conj c) + d * (conj a - a)) ∈ J := by
      intro a b c d ha hc; rw [← Q_br]; exact hJ _ ha _ hc
    have e1g : Q Complex.I 0 ∈ g := mem_g.2 ⟨1, 0, by simp⟩
    have e2g : Q 0 1 ∈ g := mem_g.2 ⟨0, 1, by simp⟩
    have e3g : Q 0 Complex.I ∈ g := mem_g.2 ⟨0, Complex.I, by simp⟩
    have sm : ∀ (r : ℝ) {a b : ℂ}, Q a b ∈ J → Q (r * a) (r * b) ∈ J := by
      intro r a b h; rw [← Q_smul]; exact J.smul_mem r h
    -- from e1 ∈ J everything
    have from1 : Q Complex.I 0 ∈ J → g ≤ J := by
      intro h1
      have h3 : Q 0 Complex.I ∈ J := by
        have := sm (1/2) (br e2g h1)
        exact cv this (by simp) (by push_cast; apply Complex.ext <;> simp <;> norm_num)
      have h2 : Q 0 1 ∈ J := by
        have := sm (1/2) (br e1g h3)
        exact cv this (by simp) (by push_cast; apply Complex.ext <;> simp <;> norm_num)
      intro X hX
      obtain ⟨x, b, rfl⟩ := mem_g.1 hX
      have := J.add_mem (J.add_mem (sm x h1) (sm b.re h2)) (sm b.im h3)
      rw [Q_add, Q_add] at this
      exact cv this (by simp) (by rw [← Complex.re_add_im b]; simp)
    obtain ⟨Y, hYJ, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    obtain ⟨x, b, rfl⟩ := mem_g.1 (hJg hYJ)
    -- Q 0 b ∈ J
    have hb' : Q 0 b ∈ J := by
      have h1 := br e1g hYJ
      have h2 := sm (-1/4) (br e1g h1)
      exact cv h2 (by simp) (by push_cast; ring_nf; simp; linear_combination (-b/2) * Complex.I_sq)
    have ha' : Q (x * Complex.I) 0 ∈ J := by
      have := J.sub_mem hYJ hb'
      rw [Q_sub] at this
      exact cv this (by ring) (by ring)
    by_cases hx : x = 0
    · subst hx
      have hb0 : b ≠ 0 := by
        rintro rfl; apply hY0; rw [Q_zero]; simp
      apply from1
      by_cases hbi : b.im = 0
      · have hbr : b.re ≠ 0 := fun h => hb0 (Complex.ext h hbi)
        have := sm (1 / (2 * b.re)) (br e3g hb')
        refine cv this ?_ (by simp)
        have hcb : conj b * Complex.I - conj Complex.I * b = ((2 * b.re : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp <;> ring
        rw [hcb, ← mul_assoc, ← Complex.ofReal_mul]
        rw [show 1 / (2 * b.re) * (2 * b.re) = 1 by field_simp]; simp
      · have := sm (-1 / (2 * b.im)) (br e2g hb')
        refine cv this ?_ (by simp)
        have hcb : conj b * 1 - conj 1 * b = ((-2 * b.im : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp <;> ring
        rw [hcb, ← mul_assoc, ← Complex.ofReal_mul]
        rw [show -1 / (2 * b.im) * (-2 * b.im) = 1 by field_simp]; simp
    · apply from1
      exact cv (sm x⁻¹ ha') (by push_cast; rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hx), one_mul]) (by simp)
  · rintro _ ⟨X, hX, rfl⟩
    change D * X ∈ orthoComplement g
    refine ⟨?_, fun Y hY => ?_⟩
    · change (D * X)ᴴ = -(D * X)
      rw [Matrix.conjTranspose_mul, hX.2, D_conjT, neg_mul, ← D_comm hX.1]
    · have h1 : Yᴴ * (D * X) = D * (Yᴴ * X) := by
        rw [← mul_assoc, ← D_comm (S_conjT hY.1), mul_assoc]
      obtain ⟨p, q, hpq⟩ := S.mul_mem (S_conjT hY.1) hX.1
      rw [h1, hpq, trace_DQ]; simp
  · rintro U hU _ ⟨X, hX, rfl⟩
    refine ⟨U.1 * X * U.1ᴴ, g_inv hU hX, ?_⟩
    change D * (U.1 * X * U.1ᴴ) = U.1 * (D * X) * U.1ᴴ
    rw [← mul_assoc, ← mul_assoc, D_comm hU, mul_assoc U.1]
  · intro h
    have hm := hW _ (mem_g.2 ⟨1, 0, rfl⟩)
    rw [h, Submodule.mem_bot] at hm
    have := congrFun (congrFun hm 0) 0
    simp [D, Q, Matrix.mul_apply, Fin.sum_univ_four] at this
  · intro V hVW hV
    by_cases hb : V = ⊥
    · exact Or.inl hb
    right
    apply le_antisymm hVW
    obtain ⟨w, hwV, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    obtain ⟨X, hX, rfl⟩ := hVW hwV
    obtain ⟨x, b, rfl⟩ := mem_g.1 hX
    have hE : ∀ x y z, (E x y z ∈ V) → ∀ u v : ℂ, Complex.normSq u + Complex.normSq v = 1 →
        Q u v * E x y z * (Q u v)ᴴ ∈ V := by
      intro x y z h u v huv
      obtain ⟨U, hU, hUv⟩ := mkG huv
      have := hV U hU _ h
      rwa [hUv] at this
    have key := irr (fun x y z => E x y z ∈ V)
      (fun x y z x' y' z' h h' => by
        rw [← E_add]; exact V.add_mem h h')
      (fun r x y z h => by rw [← E_smul]; exact V.smul_mem r h)
      (fun x y z h => by
        rw [← conj1]; exact hE _ _ _ h _ _ (by simp))
      (fun x y z h => by
        rw [← conj2]; exact hE _ _ _ h _ _ (by simp))
      (fun x y z h => by
        rw [← conj3]; exact hE _ _ _ h _ _ norm_half)
      x b.re b.im ?_ ?_
    · rintro _ ⟨Y, hY, rfl⟩
      obtain ⟨x', b', rfl⟩ := mem_g.1 hY
      have := key x' b'.re b'.im
      unfold E at this
      rwa [Complex.re_add_im] at this
    · rintro ⟨h1, h2, h3⟩
      apply hw0
      change D * Q (x * Complex.I) b = 0
      rw [← Complex.re_add_im b, h1, h2, h3]; simp [← Q_zero]
    · unfold E; rw [Complex.re_add_im]; exact hwV
  · intro U hU X Y hY
    change D * Y.1 = U.1 * (D * X.1) * U.1ᴴ
    rw [hY, ← mul_assoc, ← mul_assoc, D_comm hU, mul_assoc U.1]
