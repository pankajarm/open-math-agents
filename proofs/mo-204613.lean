import OMAStatements.S_mo_204613
import Mathlib

namespace OMA.S_mo_204613.Pf

open Finset

variable {r : ℕ} {μ : YoungDiagram}

lemma cell_mem (T : Fin r ≃ μ.cells) (i : Fin r) :
    ((T i : ℕ × ℕ).1, (T i : ℕ × ℕ).2) ∈ μ := by
  have := (T i).2
  rw [YoungDiagram.mem_cells] at this
  exact this

lemma col_lt (T : Fin r ≃ μ.cells) (i : Fin r) : (T i : ℕ × ℕ).2 < μ.rowLen 0 := by
  rw [← YoungDiagram.mem_iff_lt_rowLen]
  exact μ.up_left_mem (Nat.zero_le _) le_rfl (cell_mem T i)

lemma T_eq (T : Fin r ≃ μ.cells) {i j : Fin r} (h1 : (T i : ℕ × ℕ).1 = (T j : ℕ × ℕ).1)
    (h2 : (T i : ℕ × ℕ).2 = (T j : ℕ × ℕ).2) : i = j :=
  T.injective (Subtype.ext (Prod.ext h1 h2))

/-- entries of rows below `k` sent by `h` to column `c` -/
def Mset (T : Fin r ≃ μ.cells) (h : Equiv.Perm (Fin r)) (k c : ℕ) : Finset (Fin r) :=
  univ.filter fun i => (T i : ℕ × ℕ).1 < k ∧ (T (h i) : ℕ × ℕ).2 = c

lemma fiber (T : Fin r ≃ μ.cells) (h : Equiv.Perm (Fin r)) (k : ℕ) :
    ∑ c ∈ range (μ.rowLen 0), (Mset T h k c).card =
      (univ.filter fun i : Fin r => (T i : ℕ × ℕ).1 < k).card := by
  rw [card_eq_sum_card_fiberwise (f := fun i => (T (h i) : ℕ × ℕ).2) (t := range (μ.rowLen 0))]
  · apply sum_congr rfl
    intro c _
    unfold Mset
    rw [filter_filter]
  · intro i _
    simp only [coe_range, Set.mem_Iio]
    exact col_lt T (h i)

lemma bound1 (T : Fin r ≃ μ.cells) (h : Equiv.Perm (Fin r))
    (H : ∀ i j, (T i : ℕ × ℕ).1 = (T j : ℕ × ℕ).1 →
      (T (h i) : ℕ × ℕ).2 = (T (h j) : ℕ × ℕ).2 → i = j) (k c : ℕ) :
    (Mset T h k c).card ≤ k := by
  have := card_le_card_of_injOn (s := Mset T h k c) (t := range k)
    (fun i => (T i : ℕ × ℕ).1) ?_ ?_
  · simpa using this
  · intro i hi
    simp only [Mset, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
    simp only [coe_range, Set.mem_Iio]
    exact hi.1
  · intro i hi j hj hij
    simp only [Mset, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    exact H i j hij (hi.2.trans hj.2.symm)

lemma bound2 (T : Fin r ≃ μ.cells) (h : Equiv.Perm (Fin r)) (k c : ℕ) :
    (Mset T h k c).card ≤ μ.colLen c := by
  have := card_le_card_of_injOn (s := Mset T h k c) (t := range (μ.colLen c))
    (fun i => (T (h i) : ℕ × ℕ).1) ?_ ?_
  · simpa using this
  · intro i hi
    simp only [Mset, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
    simp only [coe_range, Set.mem_Iio]
    have := cell_mem T (h i)
    rw [YoungDiagram.mem_iff_lt_colLen, hi.2] at this
    exact this
  · intro i hi j hj hij
    simp only [Mset, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    exact h.injective (T_eq T hij (hi.2.trans hj.2.symm))

lemma idcount (T : Fin r ≃ μ.cells) (k c : ℕ) :
    (Mset T 1 k c).card = min k (μ.colLen c) := by
  apply le_antisymm
  · exact le_min (bound1 T 1 (fun i j h1 h2 => T_eq T h1 h2) k c) (bound2 T 1 k c)
  · have := card_le_card_of_surjOn (s := Mset T 1 k c) (t := range (min k (μ.colLen c)))
      (fun i => (T i : ℕ × ℕ).1) ?_
    · simpa using this
    · intro a ha
      simp only [coe_range, Set.mem_Iio, lt_min_iff] at ha
      have hmem : (a, c) ∈ μ.cells := by
        rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]
        exact ha.2
      refine ⟨T.symm ⟨(a, c), hmem⟩, ?_, ?_⟩
      · rw [mem_coe, Mset, mem_filter]
        simp [ha.1]
      · simp

lemma KC (T : Fin r ≃ μ.cells) (h : Equiv.Perm (Fin r))
    (H : ∀ i j, (T i : ℕ × ℕ).1 = (T j : ℕ × ℕ).1 →
      (T (h i) : ℕ × ℕ).2 = (T (h j) : ℕ × ℕ).2 → i = j) (i : Fin r) :
    ((T i : ℕ × ℕ).1, (T (h i) : ℕ × ℕ).2) ∈ μ := by
  have heq : ∀ k, ∀ c ∈ range (μ.rowLen 0), (Mset T h k c).card = min k (μ.colLen c) := by
    intro k
    rw [← sum_eq_sum_iff_of_le (fun c _ => le_min (bound1 T h H k c) (bound2 T h k c))]
    rw [fiber T h k, ← fiber T 1 k]
    apply sum_congr rfl
    intro c _
    rw [idcount]
  set k := (T i : ℕ × ℕ).1
  set c := (T (h i) : ℕ × ℕ).2
  have hc : c ∈ range (μ.rowLen 0) := mem_range.2 (col_lt T (h i))
  have hlt : (Mset T h k c).card < (Mset T h (k + 1) c).card := by
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · refine ⟨i, ?_, ?_⟩
      · simp [Mset, k, c]
      · simp [Mset, k]
    · intro j hj
      simp only [Mset, mem_filter, mem_univ, true_and] at hj ⊢
      exact ⟨by omega, hj.2⟩
  rw [heq k c hc, heq (k + 1) c hc] at hlt
  rw [YoungDiagram.mem_iff_lt_colLen]
  omega

end OMA.S_mo_204613.Pf

namespace OMA.S_mo_204613.Pf

open Finset

variable {r : ℕ} {μ : YoungDiagram}

lemma mem_P (T : Fin r ≃ μ.cells) (σ : Equiv.Perm (Fin r)) :
    σ ∈ rowPerms T ↔ ∀ i, (T (σ i) : ℕ × ℕ).1 = (T i : ℕ × ℕ).1 := by
  simp [rowPerms]

lemma mem_Q (T : Fin r ≃ μ.cells) (σ : Equiv.Perm (Fin r)) :
    σ ∈ colPerms T ↔ ∀ i, (T (σ i) : ℕ × ℕ).2 = (T i : ℕ × ℕ).2 := by
  simp [colPerms]

lemma gen_mul (f : Fin r → ℕ) {σ τ : Equiv.Perm (Fin r)} (hσ : ∀ i, f (σ i) = f i)
    (hτ : ∀ i, f (τ i) = f i) : ∀ i, f ((σ * τ) i) = f i := fun i => by
  rw [Equiv.Perm.mul_apply, hσ, hτ]

lemma gen_inv (f : Fin r → ℕ) {σ : Equiv.Perm (Fin r)} (hσ : ∀ i, f (σ i) = f i) :
    ∀ i, f (σ⁻¹ i) = f i := fun i => by
  have := hσ (σ⁻¹ i)
  rw [show σ (σ⁻¹ i) = i from by simp] at this
  exact this.symm

lemma P_mul (T : Fin r ≃ μ.cells) {σ τ : Equiv.Perm (Fin r)} (hσ : σ ∈ rowPerms T)
    (hτ : τ ∈ rowPerms T) : σ * τ ∈ rowPerms T := by
  rw [mem_P] at *
  exact gen_mul (fun i => (T i : ℕ × ℕ).1) hσ hτ

lemma P_inv (T : Fin r ≃ μ.cells) {σ : Equiv.Perm (Fin r)} (hσ : σ ∈ rowPerms T) :
    σ⁻¹ ∈ rowPerms T := by
  rw [mem_P] at *
  exact gen_inv (fun i => (T i : ℕ × ℕ).1) hσ

lemma Q_mul (T : Fin r ≃ μ.cells) {σ τ : Equiv.Perm (Fin r)} (hσ : σ ∈ colPerms T)
    (hτ : τ ∈ colPerms T) : σ * τ ∈ colPerms T := by
  rw [mem_Q] at *
  exact gen_mul (fun i => (T i : ℕ × ℕ).2) hσ hτ

lemma Q_inv (T : Fin r ≃ μ.cells) {σ : Equiv.Perm (Fin r)} (hσ : σ ∈ colPerms T) :
    σ⁻¹ ∈ colPerms T := by
  rw [mem_Q] at *
  exact gen_inv (fun i => (T i : ℕ × ℕ).2) hσ

lemma PQ_one (T : Fin r ≃ μ.cells) {σ : Equiv.Perm (Fin r)} (h1 : σ ∈ rowPerms T)
    (h2 : σ ∈ colPerms T) : σ = 1 := by
  ext i
  rw [mem_P] at h1
  rw [mem_Q] at h2
  have := T_eq T (h1 i) (h2 i)
  simp [this]

lemma uniq (T : Fin r ≃ μ.cells) {p p' q q' : Equiv.Perm (Fin r)} (hp : p ∈ rowPerms T)
    (hp' : p' ∈ rowPerms T) (hq : q ∈ colPerms T) (hq' : q' ∈ colPerms T)
    (h : p * q = p' * q') : p = p' ∧ q = q' := by
  have e : p'⁻¹ * p = q' * q⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, ← mul_assoc, inv_mul_cancel, one_mul]
  have h1 : p'⁻¹ * p = 1 :=
    PQ_one T (P_mul T (P_inv T hp') hp) (e ▸ Q_mul T hq' (Q_inv T hq))
  have h2 : p = p' := by
    rw [inv_mul_eq_one] at h1
    exact h1.symm
  subst h2
  exact ⟨rfl, mul_left_cancel h⟩

lemma MC (T : Fin r ≃ μ.cells) (h : Equiv.Perm (Fin r))
    (H : ∀ i j, (T i : ℕ × ℕ).1 = (T j : ℕ × ℕ).1 →
      (T (h i) : ℕ × ℕ).2 = (T (h j) : ℕ × ℕ).2 → i = j) :
    ∃ p ∈ rowPerms T, ∃ q ∈ colPerms T, h = q * p := by
  have K : ∀ i, ((T i : ℕ × ℕ).1, (T (h i) : ℕ × ℕ).2) ∈ μ.cells := fun i => by
    rw [YoungDiagram.mem_cells]
    exact KC T h H i
  let f : Fin r → Fin r := fun i => T.symm ⟨_, K i⟩
  have hfT : ∀ i, (T (f i) : ℕ × ℕ) = ((T i : ℕ × ℕ).1, (T (h i) : ℕ × ℕ).2) := by
    intro i
    simp [f]
  have inj : Function.Injective f := by
    intro i j hij
    have e := congrArg (fun x => (T x : ℕ × ℕ)) hij
    simp only [hfT, Prod.mk.injEq] at e
    exact H i j e.1 e.2
  let p : Equiv.Perm (Fin r) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have hp : ∀ i, p i = f i := fun i => rfl
  have hpP : p ∈ rowPerms T := by
    rw [mem_P]
    intro i
    rw [hp, hfT]
  refine ⟨p, hpP, h * p⁻¹, ?_, by simp⟩
  rw [mem_Q]
  intro e
  obtain ⟨i, rfl⟩ := p.surjective e
  rw [Equiv.Perm.mul_apply, show p⁻¹ (p i) = i from by simp, hp, hfT]

/-- the sign as a complex number -/
noncomputable def sg (q : Equiv.Perm (Fin r)) : ℂ := ((Equiv.Perm.sign q : ℤ) : ℂ)

lemma sg_mul (a b : Equiv.Perm (Fin r)) : sg (a * b) = sg a * sg b := by
  simp [sg, map_mul]

lemma sg_inv (a : Equiv.Perm (Fin r)) : sg a⁻¹ = sg a := by
  simp [sg]

lemma sg_sq (a : Equiv.Perm (Fin r)) : sg a * sg a = 1 := by
  unfold sg
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

lemma CL (T : Fin r ≃ μ.cells) (g : Equiv.Perm (Fin r))
    (hg : ∀ p ∈ rowPerms T, ∀ q ∈ colPerms T, g ≠ p * q) :
    ∃ t ∈ rowPerms T, ∃ s ∈ colPerms T, sg s = -1 ∧ g * s⁻¹ = t⁻¹ * g := by
  by_contra hcon
  have H : ∀ i j, (T i : ℕ × ℕ).1 = (T j : ℕ × ℕ).1 →
      (T (g⁻¹ i) : ℕ × ℕ).2 = (T (g⁻¹ j) : ℕ × ℕ).2 → i = j := by
    intro i j h1 h2
    by_contra hij
    apply hcon
    have hij' : g⁻¹ i ≠ g⁻¹ j := fun e => hij (g⁻¹.injective e)
    refine ⟨Equiv.swap i j, ?_, Equiv.swap (g⁻¹ i) (g⁻¹ j), ?_, ?_, ?_⟩
    · rw [mem_P]
      intro x
      rw [Equiv.swap_apply_def]
      split_ifs with hx1 hx2
      · rw [hx1]; exact h1.symm
      · rw [hx2]; exact h1
      · rfl
    · rw [mem_Q]
      intro x
      rw [Equiv.swap_apply_def]
      split_ifs with hx1 hx2
      · rw [hx1]; exact h2.symm
      · rw [hx2]; exact h2
      · rfl
    · simp [sg, hij, hij']
    · rw [Equiv.swap_inv, Equiv.swap_inv, Equiv.mul_swap_eq_swap_mul]
      simp
  obtain ⟨p, hp, q, hq, e⟩ := MC T g⁻¹ H
  apply hg p⁻¹ (P_inv T hp) q⁻¹ (Q_inv T hq)
  rw [← mul_inv_rev, ← e, inv_inv]

end OMA.S_mo_204613.Pf

namespace OMA.S_mo_204613.Pf

open Finset MonoidAlgebra

variable {r : ℕ} {μ : YoungDiagram}

lemma coeff_c (T : Fin r ≃ μ.cells) (g : Equiv.Perm (Fin r)) :
    (youngSym T).coeff g =
      ∑ p ∈ rowPerms T, ∑ q ∈ colPerms T, if p * q = g then sg q else 0 := by
  classical
  simp [youngSym, coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply, sg]

lemma part1 (T : Fin r ≃ μ.cells) {p q : Equiv.Perm (Fin r)} (hp : p ∈ rowPerms T)
    (hq : q ∈ colPerms T) : (youngSym T).coeff (p * q) = sg q := by
  rw [coeff_c, sum_eq_single p, sum_eq_single q, if_pos rfl]
  · intro b _ hbq
    rw [if_neg]
    intro e
    exact hbq (mul_left_cancel e)
  · intro h
    exact absurd hq h
  · intro b hb hbp
    apply sum_eq_zero
    intro q' hq'
    rw [if_neg]
    intro e
    exact hbp (uniq T hb hp hq' hq e).1
  · intro h
    exact absurd hp h

lemma part2 (T : Fin r ≃ μ.cells) {g : Equiv.Perm (Fin r)}
    (H : ∀ p ∈ rowPerms T, ∀ q ∈ colPerms T, g ≠ p * q) : (youngSym T).coeff g = 0 := by
  rw [coeff_c]
  apply sum_eq_zero
  intro p hp
  apply sum_eq_zero
  intro q hq
  rw [if_neg]
  intro e
  exact H p hp q hq e.symm

lemma left_P (T : Fin r ≃ μ.cells) {p : Equiv.Perm (Fin r)} (hp : p ∈ rowPerms T) :
    single p (1 : ℂ) * youngSym T = youngSym T := by
  ext g
  rw [coeff_single_mul_apply, one_mul]
  by_cases hg : ∃ p' ∈ rowPerms T, ∃ q ∈ colPerms T, g = p' * q
  · obtain ⟨p', hp', q, hq, rfl⟩ := hg
    rw [show p⁻¹ * (p' * q) = (p⁻¹ * p') * q by group, part1 T (P_mul T (P_inv T hp) hp') hq,
      part1 T hp' hq]
  · push Not at hg
    rw [part2 T hg, part2 T]
    intro p' hp' q hq h
    apply hg (p * p') (P_mul T hp hp') q hq
    rw [mul_assoc, ← h, ← mul_assoc, mul_inv_cancel, one_mul]

lemma right_Q (T : Fin r ≃ μ.cells) {q : Equiv.Perm (Fin r)} (hq : q ∈ colPerms T) :
    youngSym T * single q (1 : ℂ) = sg q • youngSym T := by
  ext g
  rw [coeff_mul_single_apply, mul_one, coeff_smul_apply, smul_eq_mul]
  by_cases hg : ∃ p ∈ rowPerms T, ∃ q' ∈ colPerms T, g = p * q'
  · obtain ⟨p, hp, q', hq', rfl⟩ := hg
    rw [mul_assoc, part1 T hp (Q_mul T hq' (Q_inv T hq)), part1 T hp hq', sg_mul, sg_inv,
      mul_comm]
  · push Not at hg
    rw [part2 T hg, mul_zero, part2 T]
    intro p hp q' hq' h
    apply hg p hp (q' * q) (Q_mul T hq' hq)
    rw [← mul_assoc, ← h, inv_mul_cancel_right]

lemma KL (T : Fin r ≃ μ.cells) (y : MonoidAlgebra ℂ (Equiv.Perm (Fin r)))
    (h1 : ∀ p ∈ rowPerms T, single p (1 : ℂ) * y = y)
    (h2 : ∀ q ∈ colPerms T, y * single q (1 : ℂ) = sg q • y) :
    y = y.coeff 1 • youngSym T := by
  ext g
  rw [coeff_smul_apply, smul_eq_mul]
  by_cases hg : ∃ p ∈ rowPerms T, ∃ q ∈ colPerms T, g = p * q
  · obtain ⟨p, hp, q, hq, rfl⟩ := hg
    rw [part1 T hp hq]
    have e1 := congrArg (fun z => z.coeff (p * q)) (h1 p hp)
    simp only [coeff_single_mul_apply, one_mul, inv_mul_cancel_left] at e1
    have e2 := congrArg (fun z => z.coeff q) (h2 q hq)
    simp only [coeff_mul_single_apply, mul_one, mul_inv_cancel, coeff_smul_apply,
      smul_eq_mul] at e2
    rw [← e1]
    calc y.coeff q = sg q * sg q * y.coeff q := by rw [sg_sq, one_mul]
      _ = y.coeff 1 * sg q := by rw [e2]; ring
  · push Not at hg
    rw [part2 T hg, mul_zero]
    obtain ⟨t, ht, s, hs, hsg, e⟩ := CL T g hg
    have e1 := congrArg (fun z => z.coeff g) (h1 t ht)
    simp only [coeff_single_mul_apply, one_mul] at e1
    have e2 := congrArg (fun z => z.coeff g) (h2 s hs)
    simp only [coeff_mul_single_apply, mul_one, coeff_smul_apply, smul_eq_mul, hsg] at e2
    rw [e, e1] at e2
    linear_combination e2 / 2

lemma cc (T : Fin r ≃ μ.cells) :
    youngSym T * youngSym T = (youngSym T * youngSym T).coeff 1 • youngSym T :=
  KL T _ (fun p hp => by rw [← mul_assoc, left_P T hp])
    (fun q hq => by rw [mul_assoc, right_Q T hq, mul_smul_comm])

lemma cgc (T : Fin r ≃ μ.cells) (g : Equiv.Perm (Fin r)) :
    youngSym T * single g (1 : ℂ) * youngSym T =
      ((youngSym T * youngSym T).coeff 1 * (youngSym T).coeff g⁻¹) • youngSym T := by
  have hcc := cc T
  by_cases hg : ∃ p ∈ rowPerms T, ∃ q ∈ colPerms T, g⁻¹ = p * q
  · obtain ⟨p, hp, q, hq, e⟩ := hg
    have hg' : g = q⁻¹ * p⁻¹ := by rw [← inv_inv g, e, mul_inv_rev]
    have hs : single (q⁻¹ * p⁻¹) (1 : ℂ) = single q⁻¹ 1 * single p⁻¹ 1 := by
      rw [single_mul_single, one_mul]
    rw [e, part1 T hp hq, hg', hs]
    calc youngSym T * (single q⁻¹ 1 * single p⁻¹ 1) * youngSym T
        = (youngSym T * single q⁻¹ (1 : ℂ)) * (single p⁻¹ (1 : ℂ) * youngSym T) := by
          simp only [mul_assoc]
      _ = (sg q⁻¹ • youngSym T) * youngSym T := by
          rw [right_Q T (Q_inv T hq), left_P T (P_inv T hp)]
      _ = sg q • (youngSym T * youngSym T) := by rw [smul_mul_assoc, sg_inv]
      _ = sg q • ((youngSym T * youngSym T).coeff 1 • youngSym T) := by rw [← hcc]
      _ = ((youngSym T * youngSym T).coeff 1 * sg q) • youngSym T := by
          rw [smul_smul, mul_comm]
  · push Not at hg
    rw [part2 T hg, mul_zero, zero_smul]
    obtain ⟨t, ht, s, hs, hsg, e⟩ := CL T g⁻¹ hg
    have e' : s * g = g * t := by
      have := congrArg (fun z => z⁻¹) e
      simpa [mul_inv_rev] using this
    have X1 : youngSym T * single s (1 : ℂ) * single g 1 * youngSym T =
        -(youngSym T * single g 1 * youngSym T) := by
      rw [right_Q T hs, smul_mul_assoc, smul_mul_assoc, hsg, neg_one_smul]
    have X2 : youngSym T * single s (1 : ℂ) * single g 1 * youngSym T =
        youngSym T * single g 1 * youngSym T := by
      have hst : single (g * t) (1 : ℂ) = single g 1 * single t 1 := by
        rw [single_mul_single, one_mul]
      rw [mul_assoc (youngSym T) (single s 1), single_mul_single, one_mul, e', hst,
        ← mul_assoc, mul_assoc _ (single t 1), left_P T ht]
    have X3 := X1.symm.trans X2
    have X4 : (2 : ℂ) • (youngSym T * single g 1 * youngSym T) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← X3]
      exact neg_add_cancel _
    rcases smul_eq_zero.mp X4 with h | h
    · norm_num at h
    · exact h

end OMA.S_mo_204613.Pf

open OMA.S_mo_204613 OMA.S_mo_204613.Pf Finset MonoidAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_204613.main := by
  intro r μ T
  refine ⟨fun p hp q hq => part1 T hp hq, fun g hg => part2 T hg, fun x => ?_⟩
  have hx : x = ∑ g, single g (x.coeff g) := by
    classical
    ext h
    simp [coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hterm : ∀ g, youngSym T * single g (x.coeff g) * youngSym T =
      x.coeff g • (youngSym T * single g (1 : ℂ) * youngSym T) := by
    intro g
    have hsg : single g (x.coeff g) = x.coeff g • single g (1 : ℂ) := by
      rw [smul_single, smul_eq_mul, mul_one]
    rw [hsg, mul_smul_comm, smul_mul_assoc]
  conv_lhs => rw [hx]
  rw [mul_sum, sum_mul, mul_sum, sum_smul]
  apply sum_congr rfl
  intro g _
  rw [hterm, cgc, smul_smul]
  ring_nf
