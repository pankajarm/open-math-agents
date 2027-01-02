import OMAStatements.S_mo_141377_c2
import Mathlib

namespace P141377
open OMA.S_mo_141377_c2 Finset

def S {L : ℕ} (u : Fin L → Bool) : Finset (Fin L) := univ.filter fun c => u c = true

theorem dist_eq {L : ℕ} (u v : Fin L → Bool) :
    hammingDist u v + 2 * (S u ∩ S v).card = weight u + weight v := by
  simp only [hammingDist, S, weight, ← filter_and, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  cases u c <;> cases v c <;> simp

theorem far_iff {L W : ℕ} (u v : Fin L → Bool) (hu : weight u = W) (hv : weight v = W) :
    2 * W ≤ hammingDist u v ↔ Disjoint (S u) (S v) := by
  rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
  have := dist_eq u v
  omega

/-- cyclic interval -/
def B (w i x : ℕ) : Prop := (i ≤ x ∧ x < i + w ∧ x < 2 * w - 1) ∨ (x + (2 * w - 1) < i + w)

instance (w i x : ℕ) : Decidable (B w i x) := by unfold B; infer_instance

theorem B_card (p w i : ℕ) (hw : 2 ≤ w) (hp : 2 * w - 1 ≤ p) (hi : i < 2 * w - 1) :
    (univ.filter fun x : Fin p => B w i x).card = w := by
  have : (univ.filter fun x : Fin p => B w i x).card = (range w).card := by
    refine (card_nbij' (fun x : Fin p => if i ≤ x.1 then x.1 - i else x.1 + (2 * w - 1) - i)
      (fun t => if h : i + t < 2 * w - 1 then ⟨i + t, by omega⟩ else ⟨(i + t - (2 * w - 1)) % p, Nat.mod_lt _ (by omega)⟩)
      ?_ ?_ ?_ ?_)
    · intro x hx
      replace hx : B w i x := (mem_filter.1 (mem_coe.1 hx)).2
      unfold B at hx
      simp only [coe_range, Set.mem_Iio]
      split_ifs <;> omega
    · intro t ht
      simp only [coe_range, Set.mem_Iio] at ht
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      unfold B
      beta_reduce
      split_ifs with h
      · simp only; omega
      · simp only
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    · intro x hx
      replace hx : B w i x := (mem_filter.1 (mem_coe.1 hx)).2
      unfold B at hx
      have := x.2
      apply Fin.ext
      by_cases h : i ≤ x.1
      · simp only [if_pos h]
        rw [dif_pos (by omega)]; simp only; omega
      · simp only [if_neg h]
        rw [dif_neg (by omega)]; simp only
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    · intro t ht
      simp only [coe_range, Set.mem_Iio] at ht
      by_cases h : i + t < 2 * w - 1
      · simp only [dif_pos h]
        rw [if_pos (by omega)]; omega
      · simp only [dif_neg h]
        rw [Nat.mod_eq_of_lt (by omega), if_neg (by omega)]; omega
  simpa using this

theorem B_meet (w i j : ℕ) (hw : 2 ≤ w) (hi : i < 2 * w - 1) (hj : j < 2 * w - 1) :
    B w i j ∨ B w j i := by unfold B; omega

theorem B_common (w i j : ℕ) (hw : 2 ≤ w) (hi : i < 2 * w - 1) (hj : j < 2 * w - 1) :
    ∃ x, x < 2 * w - 1 ∧ B w i x ∧ B w j x := by
  rcases B_meet w i j hw hi hj with h | h
  · exact ⟨j, hj, h, by unfold B; omega⟩
  · exact ⟨i, hi, by unfold B; omega, h⟩

theorem B_inj (w i j : ℕ) (hw : 2 ≤ w) (hi : i < 2 * w - 1) (hj : j < 2 * w - 1)
    (h1 : B w i j) (h2 : B w j i) : i = j := by unfold B at h1 h2; omega

theorem bounds {N L W D : ℕ} (hW : 0 < W) (v : Fin N → Fin L → Bool) (h : Admissible W D v) :
    (∃ A, Separated W v A ∧ N ≤ A.card * (D + 1)) ∧
      ∀ A, Separated W v A → A.card * W ≤ L ∧ A.card * (D + W) ≤ W * N := by
  classical
  obtain ⟨hinj, hwt, hdeg⟩ := h
  constructor
  · obtain ⟨A, hA, hmax⟩ := exists_max_image
      ((univ : Finset (Finset (Fin N))).filter fun A => Separated W v A) card
      ⟨∅, mem_filter.2 ⟨mem_univ _, fun i hi => absurd hi (notMem_empty i)⟩⟩
    simp only [mem_filter, mem_univ, true_and] at hA hmax
    refine ⟨A, hA, ?_⟩
    have hcov : (univ : Finset (Fin N)) ⊆ A.biUnion fun i =>
        insert i (univ.filter fun j => j ≠ i ∧ hammingDist (v i) (v j) < 2 * W) := by
      intro j _
      by_contra hj
      simp only [mem_biUnion, mem_insert, mem_filter, mem_univ, true_and, not_exists, not_and, not_or] at hj
      have hjA : j ∉ A := fun hh => (hj j hh).1 rfl
      have hs : Separated W v (insert j A) := by
        intro a ha b hb hab
        rcases mem_insert.1 ha with ha' | ha' <;> rcases mem_insert.1 hb with hb' | hb'
        · exact absurd (ha'.trans hb'.symm) hab
        · subst ha'; rw [hammingDist_comm]; exact not_lt.1 ((hj b hb').2 hab)
        · subst hb'; exact not_lt.1 ((hj a ha').2 hab.symm)
        · exact hA a ha' b hb' hab
      have := hmax _ hs
      rw [card_insert_of_notMem hjA] at this
      omega
    calc N = (univ : Finset (Fin N)).card := by simp
      _ ≤ _ := card_le_card hcov
      _ ≤ _ := card_biUnion_le_card_mul _ _ _ fun i _ => (card_insert_le _ _).trans (by rw [hdeg i])
  · intro A hA
    have hdis : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (S (v i)) (S (v j)) := fun i hi j hj hij =>
      (far_iff _ _ (hwt i) (hwt j)).1 (hA i hi j hj hij)
    constructor
    · have := card_biUnion hdis
      have h2 : ∑ i ∈ A, (S (v i)).card = A.card * W := by
        exact sum_const_nat fun i _ => hwt i
      rw [← h2, ← this]
      simpa using card_le_univ (A.biUnion fun i => S (v i))
    · have key : ∑ i ∈ A, (univ.filter fun j => j ≠ i ∧ hammingDist (v i) (v j) < 2 * W).card
          ≤ (univ \ A).card * W := by
        simp only [card_filter]
        rw [sum_comm, ← sum_sdiff (subset_univ A)]
        have h0 : ∑ j ∈ A, ∑ i ∈ A, (if j ≠ i ∧ hammingDist (v i) (v j) < 2 * W then 1 else 0) = 0 := by
          refine sum_eq_zero fun j hj => sum_eq_zero fun i hi => if_neg ?_
          rintro ⟨h1, h2⟩
          exact absurd (hA i hi j hj h1.symm) (not_le.2 h2)
        rw [h0, add_zero, ← smul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun j _ => ?_
        rw [← card_filter]
        refine le_trans ?_ (hwt j).le
        have hne : ∀ i ∈ A.filter (fun i => j ≠ i ∧ hammingDist (v i) (v j) < 2 * W),
            1 ≤ (S (v j) ∩ S (v i)).card := by
          intro i hi
          have hi2 := (mem_filter.1 hi).2.2
          have := dist_eq (v i) (v j)
          rw [hwt, hwt, inter_comm] at this
          omega
        calc _ ≤ ∑ i ∈ A.filter (fun i => j ≠ i ∧ hammingDist (v i) (v j) < 2 * W),
              (S (v j) ∩ S (v i)).card := by
                rw [card_eq_sum_ones]; exact sum_le_sum hne
          _ = ((A.filter (fun i => j ≠ i ∧ hammingDist (v i) (v j) < 2 * W)).biUnion
                fun i => S (v j) ∩ S (v i)).card := by
                rw [card_biUnion]
                intro a ha b hb hab
                exact (hdis a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 hab).mono
                  inter_subset_right inter_subset_right
          _ ≤ (S (v j)).card := card_le_card (biUnion_subset.2 fun i _ => inter_subset_left)
      rw [sum_const_nat fun i _ => hdeg i, card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin] at key
      have hle : A.card ≤ N := by simpa using card_le_univ A
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hle
      have hc2 : N - A.card = c := by omega
      rw [hc2] at key
      have : W * N = W * A.card + W * c := by
        calc W * N = W * (A.card + c) := congrArg _ hc
          _ = _ := by ring
      rw [this]; nlinarith

end P141377

namespace P141377
open OMA.S_mo_141377_c2 Finset

theorem sharp (p k w : ℕ) (hw : 2 ≤ w) (hp : 2 * w - 1 ≤ p) :
    ∃ v : Fin ((2 * w - 1) ^ k) → Fin (p ^ k) → Bool,
      Admissible (w ^ k) ((2 * w - 1) ^ k - 1) v ∧ ∀ A, Separated (w ^ k) v A → A.card ≤ 1 := by
  classical
  let e := (finFunctionFinEquiv (m := 2 * w - 1) (n := k)).symm
  let f := (finFunctionFinEquiv (m := p) (n := k)).symm
  let v : Fin ((2 * w - 1) ^ k) → Fin (p ^ k) → Bool := fun i c => decide (∀ t, B w (e i t) (f c t))
  have hwt : ∀ i, weight (v i) = w ^ k := by
    intro i
    have h1 : weight (v i) = (Fintype.piFinset fun t : Fin k => univ.filter fun x : Fin p => B w (e i t) x).card := by
      refine card_equiv f fun c => ?_
      simp [v]
    rw [h1, Fintype.card_piFinset, prod_congr rfl fun t _ => B_card p w (e i t) hw hp (e i t).2]
    simp
  have hnear : ∀ i j, hammingDist (v i) (v j) < 2 * w ^ k := by
    intro i j
    by_contra h
    have hd := (far_iff _ _ (hwt i) (hwt j)).1 (not_lt.1 h)
    choose x hx h1 h2 using fun t => B_common w (e i t) (e j t) hw (e i t).2 (e j t).2
    have hd' := disjoint_left.1 hd
    refine @hd' (f.symm (fun t => ⟨x t, (hx t).trans_le hp⟩)) ?_ ?_ <;>
      simp [S, v, h1, h2]
  refine ⟨v, ⟨?_, hwt, ?_⟩, ?_⟩
  · intro i j hij
    apply e.injective
    funext t
    apply Fin.ext
    have hself : ∀ i : Fin (2 * w - 1), B w i i := fun i => by unfold B; omega
    have g1 : ∀ i, v i (f.symm fun t => ⟨e i t, (e i t).2.trans_le hp⟩) = true := by
      intro i; simp only [v, Equiv.apply_symm_apply, decide_eq_true_eq]; exact fun t => hself _
    have a1 := g1 i
    have a2 := g1 j
    rw [hij] at a1
    rw [← hij] at a2
    simp only [v, Equiv.apply_symm_apply, decide_eq_true_eq] at a1 a2
    exact B_inj w _ _ hw (e i t).2 (e j t).2 (a2 t) (a1 t)
  · intro i
    have : (univ.filter fun j => j ≠ i ∧ hammingDist (v i) (v j) < 2 * w ^ k) = univ.erase i := by
      ext j; simp [hnear]
    rw [this, card_erase_of_mem (mem_univ _)]; simp
  · intro A hA
    refine card_le_one.2 fun a ha b hb => ?_
    by_contra hab
    exact absurd (hA a ha b hb hab) (not_le.2 (hnear a b))

end P141377

theorem OMA.solution : type_of% @OMA.S_mo_141377_c2.main := by
  intro p k w _ hw
  refine ⟨fun N v hv => ?_, P141377.sharp p k w hw⟩
  have h1 : 0 < (2 * w - 1) ^ k := Nat.pow_pos (by omega)
  have := P141377.bounds (Nat.pow_pos (by omega)) v hv
  rwa [Nat.sub_add_cancel h1] at this
