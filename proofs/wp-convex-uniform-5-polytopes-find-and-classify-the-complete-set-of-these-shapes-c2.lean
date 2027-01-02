import OMAStatements.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes_c2
import Mathlib

namespace OMAProof.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes_c2

open OMA.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes_c2

variable {N : ℕ}

/-- `w < v` are neighbours in `V`. -/
def Nb (V : Set ℝ) (v w : ℝ) : Prop := v ∈ V ∧ w ∈ V ∧ w < v ∧ ∀ u ∈ V, ¬ (w < u ∧ u < v)

theorem ap (d : ℝ) (hd : 0 < d) (V : Finset ℝ) : V.Nonempty → (∀ v w, Nb (V : Set ℝ) v w → v - w = d) →
    ∃ (a : ℝ) (m : ℕ), a ∈ V ∧ (∀ v ∈ V, a ≤ v) ∧ ∀ u, u ∈ V ↔ ∃ i ≤ m, u = a + (i : ℝ) * d := by
  induction V using Finset.induction_on_max with
  | empty => intro h; simp at h
  | insert M V hM ih =>
    intro _ h
    rcases V.eq_empty_or_nonempty with rfl | hne
    · refine ⟨M, 0, by simp, by simp, fun u => ?_⟩
      simp
    · obtain ⟨a, m, ha, hmin, hV⟩ := ih hne fun v w hvw => h v w ⟨by simp [Finset.mem_coe.1 hvw.1],
        by simp [Finset.mem_coe.1 hvw.2.1], hvw.2.2.1, fun u hu => by
          rcases Finset.mem_insert.1 (Finset.mem_coe.1 hu) with rfl | hu
          · intro q
            have := hM v (Finset.mem_coe.1 hvw.1); linarith [q.2]
          · exact hvw.2.2.2 u hu⟩
      have htop : a + (m : ℝ) * d ∈ V := (hV _).2 ⟨m, le_rfl, rfl⟩
      have hMd : M - (a + m * d) = d := by
        refine h _ _ ⟨by simp, by simp [htop], hM _ htop, fun u hu q => ?_⟩
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hu) with rfl | hu
        · exact lt_irrefl _ q.2
        · obtain ⟨i, hi, rfl⟩ := (hV u).1 hu
          have : (i : ℝ) ≤ m := by exact_mod_cast hi
          have := mul_le_mul_of_nonneg_right this hd.le
          linarith [q.1]
      refine ⟨a, m + 1, by simp [ha], ?_, fun u => ?_⟩
      · intro v hv
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact (hM a ha).le
        · exact hmin v hv
      · rw [Finset.mem_insert, hV]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨m + 1, le_rfl, by push_cast; linarith⟩
          · exact ⟨i, by omega, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          rcases Nat.lt_or_ge m i with q | q
          · have : i = m + 1 := by omega
            subst this
            left; push_cast; linarith
          · exact Or.inr ⟨i, q, rfl⟩

theorem gap_ap {a g : ℝ} {m : ℕ} (hg : 0 < g) {v w : ℝ} (h : Nb {v | ∃ i ≤ m, v = a + (i : ℕ) * g} v w) : v - w = g := by
  obtain ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, hlt, hb⟩ := h
  have hji : j < i := by
    by_contra q
    have : (i : ℝ) ≤ j := by exact_mod_cast not_lt.1 q
    have := mul_le_mul_of_nonneg_right this hg.le
    linarith
  rcases Nat.lt_or_ge (j + 1) i with q | q
  · exfalso
    refine hb (a + ((j + 1 : ℕ) : ℝ) * g) ⟨j + 1, by omega, rfl⟩ ⟨?_, ?_⟩
    · push_cast; linarith
    · have : ((j + 1 : ℕ) : ℝ) < i := by exact_mod_cast q
      have := mul_lt_mul_of_pos_right this hg
      linarith
  · have : i = j + 1 := by omega
    subst this
    push_cast; ring

/-- Sum of a family that is supported at two places. -/
theorem sum_two {f : Fin N → ℝ} {i j : Fin N} (hij : i ≠ j) (h : ∀ k, k ≠ i → k ≠ j → f k = 0) :
    ∑ k, f k = f i + f j := by
  rw [← Finset.sum_subset (Finset.subset_univ {i, j}), Finset.sum_pair hij]
  intro k _ hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact h k hk.1 hk.2

theorem dot_swap (c p : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    ∑ k, c k * p (Equiv.swap i j k) = ∑ k, c k * p k - (c i - c j) * (p i - p j) := by
  have h : ∑ k, (c k * p (Equiv.swap i j k) - c k * p k) = - ((c i - c j) * (p i - p j)) := by
    rw [sum_two hij]
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
    · intro k h1 h2; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; ring
  rw [Finset.sum_sub_distrib] at h
  linarith

theorem len_swap (p : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    ∑ k, (p k - p (Equiv.swap i j k)) ^ 2 = 2 * (p i - p j) ^ 2 := by
  rw [sum_two hij]
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  · intro k h1 h2; rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; ring

/-- Change of the sign at the place `i`. -/
def flip (i : Fin N) (p : Fin N → ℝ) : Fin N → ℝ := Function.update p i (-p i)

theorem flip_self (i : Fin N) (p : Fin N → ℝ) : flip i p i = -p i := by simp [flip]

theorem flip_ne {i k : Fin N} (h : k ≠ i) (p : Fin N → ℝ) : flip i p k = p k := by simp [flip, h]

theorem sum_one {f : Fin N → ℝ} (i : Fin N) (h : ∀ k, k ≠ i → f k = 0) : ∑ k, f k = f i :=
  Finset.sum_eq_single i (fun k _ hk => h k hk) (by simp)

theorem dot_flip (c p : Fin N → ℝ) (i : Fin N) : ∑ k, c k * flip i p k = ∑ k, c k * p k - 2 * (c i * p i) := by
  have h : ∑ k, (c k * flip i p k - c k * p k) = - (2 * (c i * p i)) := by
    rw [sum_one i, flip_self]
    · ring
    · intro k h1; rw [flip_ne h1]; ring
  rw [Finset.sum_sub_distrib] at h
  linarith

theorem len_flip (p : Fin N → ℝ) (i : Fin N) : ∑ k, (p k - flip i p k) ^ 2 = 4 * p i ^ 2 := by
  rw [sum_one i, flip_self]
  · ring
  · intro k h1; rw [flip_ne h1]; ring

theorem swapA {x p : Fin N → ℝ} (h : p ∈ orbitA x) (i j : Fin N) : (fun k => p (Equiv.swap i j k)) ∈ orbitA x := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨(Equiv.swap i j).trans σ, fun k => by simp [hσ]⟩

theorem swapB {x p : Fin N → ℝ} (h : p ∈ orbitB x) (i j : Fin N) : (fun k => p (Equiv.swap i j k)) ∈ orbitB x := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨(Equiv.swap i j).trans σ, fun k => by simp [hσ]⟩

theorem flipB {x p : Fin N → ℝ} (h : p ∈ orbitB x) (i : Fin N) : flip i p ∈ orbitB x := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, fun k => ?_⟩
  by_cases hk : k = i
  · subst hk; rw [flip_self, abs_neg, hσ]
  · rw [flip_ne hk, hσ]

theorem normA {x p : Fin N → ℝ} (h : p ∈ orbitA x) : ∑ k, p k ^ 2 = ∑ k, x k ^ 2 := by
  obtain ⟨σ, hσ⟩ := h
  simp only [hσ]
  exact Equiv.sum_comp σ fun k => x k ^ 2

theorem normB {x p : Fin N → ℝ} (h : p ∈ orbitB x) : ∑ k, p k ^ 2 = ∑ k, x k ^ 2 := by
  obtain ⟨σ, hσ⟩ := h
  have : ∀ k, p k ^ 2 = x (σ k) ^ 2 := fun k => by rw [← sq_abs, hσ, sq_abs]
  simp only [this]
  exact Equiv.sum_comp σ fun k => x k ^ 2

theorem sumA {x p : Fin N → ℝ} (h : p ∈ orbitA x) : ∑ k, p k = ∑ k, x k := by
  obtain ⟨σ, hσ⟩ := h
  simp only [hσ]
  exact Equiv.sum_comp σ x

theorem rangeA {x p : Fin N → ℝ} (h : p ∈ orbitA x) : Set.range p = Set.range x := by
  obtain ⟨σ, hσ⟩ := h
  have : p = x ∘ σ := funext hσ
  rw [this, σ.surjective.range_comp]

theorem rangeB {x p : Fin N → ℝ} (h : p ∈ orbitB x) : (Set.range fun k => |p k|) = Set.range fun k => |x k| := by
  obtain ⟨σ, hσ⟩ := h
  have : (fun k => |p k|) = (fun k => |x k|) ∘ σ := funext hσ
  rw [this, σ.surjective.range_comp]

/-- The form for the exchange of two neighbours. -/
noncomputable def cs (x : Fin N → ℝ) (i j : Fin N) : Fin N → ℝ :=
  fun k => x k + if k = i then -((x i - x j) / 2) else if k = j then (x i - x j) / 2 else 0

theorem cs_dot (x p : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) (hn : ∑ k, p k ^ 2 = ∑ k, x k ^ 2) :
    2 * (∑ k, cs x i j k * x k - ∑ k, cs x i j k * p k) =
      ∑ k, (if k = i then (p k - x k) * (p k - x j) else if k = j then (p k - x k) * (p k - x i) else (p k - x k) ^ 2) := by
  have e : ∑ k, p k ^ 2 - ∑ k, x k ^ 2 = 0 := by rw [hn]; ring
  have key : ∑ k, ((2 * (cs x i j k * x k - cs x i j k * p k) + (p k ^ 2 - x k ^ 2)) -
      (if k = i then (p k - x k) * (p k - x j) else if k = j then (p k - x k) * (p k - x i) else (p k - x k) ^ 2)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold cs
    by_cases h1 : k = i
    · subst h1; simp only [if_true]; ring
    · by_cases h2 : k = j
      · subst h2; simp only [if_neg h1, if_true]; ring
      · simp only [if_neg h1, if_neg h2]; ring
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, e] at key
  linarith

theorem edge_swap {S : Set (Fin N → ℝ)} {x : Fin N → ℝ} {i j : Fin N} (hx : x ∈ S) (hs : (fun k => x (Equiv.swap i j k)) ∈ S)
    (hlt : x j < x i) (hn : ∀ p ∈ S, ∑ k, p k ^ 2 = ∑ k, x k ^ 2) (hv : ∀ p ∈ S, ∀ k, ¬ (x j < p k ∧ p k < x i))
    (hsum : ∀ p ∈ S, (∀ k, k ≠ i → k ≠ j → p k = x k) → (p i = x i ∨ p i = x j) → (p j = x i ∨ p j = x j) →
      (p i = x i ∧ p j = x j) ∨ (p i = x j ∧ p j = x i)) :
    IsEdge S x (fun k => x (Equiv.swap i j k)) := by
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
  refine ⟨hx, hs, ?_, cs x i j, ?_, ?_⟩
  · intro q
    have := congrFun q i
    simp only [Equiv.swap_apply_left] at this
    linarith
  · rw [dot_swap _ _ hij]
    have : cs x i j i - cs x i j j = 0 := by simp [cs, hij.symm]; ring
    rw [this]; ring
  · intro p hp h1 h2
    have hd := cs_dot x p hij (hn p hp)
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ (if k = i then (p k - x k) * (p k - x j) else
        if k = j then (p k - x k) * (p k - x i) else (p k - x k) ^ 2) := by
      intro k _
      have := hv p hp k
      split_ifs with q1 q2
      · subst q1
        rcases le_or_gt (p k) (x j) with q | q
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · have : x k ≤ p k := by by_contra h; exact this ⟨q, by linarith⟩
          exact mul_nonneg (by linarith) (by linarith)
      · subst q2
        rcases le_or_gt (p k) (x k) with q | q
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · have : x i ≤ p k := by by_contra h; exact this ⟨q, by linarith⟩
          exact mul_nonneg (by linarith) (by linarith)
      · positivity
    by_contra hge
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm (by linarith) (Finset.sum_nonneg hnn))
    have ho : ∀ k, k ≠ i → k ≠ j → p k = x k := by
      intro k k1 k2
      have := hz k (Finset.mem_univ _)
      rw [if_neg k1, if_neg k2] at this
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      linarith
    have hi : p i = x i ∨ p i = x j := by
      have := hz i (Finset.mem_univ _)
      rw [if_pos rfl] at this
      rcases mul_eq_zero.1 this with q | q
      · left; linarith
      · right; linarith
    have hj : p j = x i ∨ p j = x j := by
      have := hz j (Finset.mem_univ _)
      rw [if_neg hij.symm, if_pos rfl] at this
      rcases mul_eq_zero.1 this with q | q
      · right; linarith
      · left; linarith
    rcases hsum p hp ho hi hj with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · apply h1
      funext k
      by_cases k1 : k = i
      · rw [k1, e1]
      by_cases k2 : k = j
      · rw [k2, e2]
      exact ho k k1 k2
    · apply h2
      funext k
      by_cases k1 : k = i
      · rw [k1, e1, Equiv.swap_apply_left]
      by_cases k2 : k = j
      · rw [k2, e2, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne k1 k2]; exact ho k k1 k2

theorem exA {x : Fin N → ℝ} {v w : ℝ} (h : Nb (Set.range x) v w) :
    ∃ p q, IsEdge (orbitA x) p q ∧ ∑ k, (p k - q k) ^ 2 = 2 * (v - w) ^ 2 := by
  obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hlt, hb⟩ := h
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
  have hx : x ∈ orbitA x := ⟨Equiv.refl _, fun _ => rfl⟩
  refine ⟨_, _, edge_swap hx (swapA hx i j) hlt (fun p hp => normA hp) ?_ ?_, len_swap x hij⟩
  · intro p hp k
    exact hb (p k) (by rw [← rangeA hp]; exact ⟨k, rfl⟩)
  · intro p hp ho h1 h2
    have h3 : ∑ k, (p k - x k) = 0 := by rw [Finset.sum_sub_distrib, sumA hp]; ring
    rw [sum_two hij (fun k k1 k2 => by rw [ho k k1 k2]; ring)] at h3
    rcases h1 with h1 | h1
    · left; exact ⟨h1, by linarith⟩
    · right; exact ⟨h1, by linarith⟩

theorem abs_mem {x : Fin N → ℝ} : (fun k => |x k|) ∈ orbitB x := ⟨Equiv.refl _, fun k => by simp⟩

theorem exB {x : Fin N → ℝ} {v w : ℝ} (h : Nb (Set.range fun k => |x k|) v w) :
    ∃ p q, IsEdge (orbitB x) p q ∧ ∑ k, (p k - q k) ^ 2 = 2 * (v - w) ^ 2 := by
  obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hlt, hb⟩ := h
  simp only at hlt hb ⊢
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
  have hy : (fun k => |x k|) ∈ orbitB x := abs_mem
  have hj0 := abs_nonneg (x j)
  refine ⟨_, _, edge_swap hy (swapB hy i j) hlt (fun p hp => (normB hp).trans (normB hy).symm) ?_ ?_, len_swap _ hij⟩
  · rintro p hp k ⟨h1, h2⟩
    have h0 : |p k| = p k := abs_of_nonneg (by linarith)
    refine hb (p k) ?_ ⟨h1, h2⟩
    rw [← rangeB hp]; exact ⟨k, h0⟩
  · intro p hp ho h1 h2
    have h3 : ∑ k, (p k ^ 2 - |x k| ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, normB hp, ← normB hy]; ring
    rw [sum_two hij (fun k k1 k2 => by rw [ho k k1 k2]; ring)] at h3
    have hne : |x j| ^ 2 < |x i| ^ 2 := by gcongr
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2] at h3; linarith
    · left; exact ⟨h1, h2⟩
    · right; exact ⟨h1, h2⟩
    · rw [h1, h2] at h3; linarith

theorem exB' {x : Fin N → ℝ} {i : Fin N} (hpos : 0 < |x i|) (hmin : ∀ k, |x i| ≤ |x k|) :
    ∃ p q, IsEdge (orbitB x) p q ∧ ∑ k, (p k - q k) ^ 2 = 4 * |x i| ^ 2 := by
  have hy : (fun k => |x k|) ∈ orbitB x := abs_mem
  set y : Fin N → ℝ := fun k => |x k| with hydef
  have hyi : 0 < y i := hpos
  refine ⟨y, flip i y, ⟨hy, flipB hy i, ?_, Function.update y i 0, ?_, ?_⟩, len_flip y i⟩
  · intro q
    have := congrFun q i
    rw [flip_self] at this
    linarith
  · rw [dot_flip]; simp
  · intro p hp h1 h2
    have hn : ∑ k, (p k ^ 2 - y k ^ 2) = 0 := by rw [Finset.sum_sub_distrib, normB hp, ← normB hy]; ring
    have hd : 2 * (∑ k, Function.update y i 0 k * y k - ∑ k, Function.update y i 0 k * p k) =
        ∑ k, (if k = i then p k ^ 2 - y k ^ 2 else (p k - y k) ^ 2) := by
      have key : ∑ k, ((2 * (Function.update y i 0 k * y k - Function.update y i 0 k * p k) + (p k ^ 2 - y k ^ 2)) -
          (if k = i then p k ^ 2 - y k ^ 2 else (p k - y k) ^ 2)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases h1 : k = i
        · subst h1; simp
        · rw [Function.update_of_ne h1, if_neg h1]; ring
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hn] at key
      linarith
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ (if k = i then p k ^ 2 - y k ^ 2 else (p k - y k) ^ 2) := by
      intro k _
      split_ifs with q
      · subst q
        obtain ⟨σ, hσ⟩ := hp
        have h3 : y k ≤ |p k| := by rw [hσ]; exact hmin _
        have h4 : y k ^ 2 ≤ p k ^ 2 := by
          rw [← sq_abs (p k)]; exact pow_le_pow_left₀ hyi.le h3 2
        linarith
      · positivity
    by_contra hge
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm (by linarith) (Finset.sum_nonneg hnn))
    have ho : ∀ k, k ≠ i → p k = y k := by
      intro k k1
      have := hz k (Finset.mem_univ _)
      rw [if_neg k1] at this
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      linarith
    have hi := hz i (Finset.mem_univ _)
    rw [if_pos rfl] at hi
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : p i ^ 2 = y i ^ 2) with q | q
    · apply h1; funext k
      by_cases k1 : k = i
      · rw [k1, q]
      · exact ho k k1
    · apply h2; funext k
      by_cases k1 : k = i
      · rw [k1, q, flip_self]
      · rw [flip_ne k1]; exact ho k k1

/-- A vertex whose order agrees with the form stays in order after a small change of the form. -/
theorem perturb {c p : Fin N → ℝ} (hm : ∀ i j, c i < c j → p i ≤ p j) (ht : ∀ i j, c i = c j → p i = p j) :
    ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), Monovary p (fun k => c k - e * p k) := by
  have h : ∀ i j, ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), c j < c i → c j - e * p j < c i - e * p i := by
    intro i j
    by_cases hc : c j < c i
    · have h1 : Filter.Tendsto (fun e : ℝ => (c i - e * p i) - (c j - e * p j)) (nhds 0) (nhds ((c i - 0 * p i) - (c j - 0 * p j))) := by
        apply Continuous.tendsto; fun_prop
      have h2 : (0 : ℝ) < (c i - 0 * p i) - (c j - 0 * p j) := by linarith
      have h3 := h1.eventually_const_lt h2
      exact (h3.filter_mono nhdsWithin_le_nhds).mono fun e he _ => by linarith
    · exact Filter.Eventually.of_forall fun e q => absurd q hc
  have h' := Filter.eventually_all.2 fun i => Filter.eventually_all.2 (h i)
  refine h'.mono fun e he i j hij => ?_
  by_contra hp
  rw [not_le] at hp
  simp only at hij
  rcases lt_trichotomy (c i) (c j) with q | q | q
  · linarith [hm i j q]
  · linarith [ht i j q]
  · linarith [he i j q]

theorem no_max {c p q : Fin N → ℝ} (hn : ∑ k, q k ^ 2 = ∑ k, p k ^ 2) (hne : p ≠ q)
    (heq : ∑ k, c k * q k = ∑ k, c k * p k) {e : ℝ} (he : 0 < e)
    (h : ∑ k, q k * (c k - e * p k) ≤ ∑ k, p k * (c k - e * p k)) : False := by
  have h1 : 0 < ∑ k, (p k - q k) ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    refine Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i, Finset.mem_univ _, ?_⟩
    have : p i - q i ≠ 0 := sub_ne_zero.2 hi
    positivity
  have h2 : ∑ k, (q k * (c k - e * p k) - p k * (c k - e * p k)) =
      (∑ k, c k * q k - ∑ k, c k * p k) + e / 2 * (∑ k, (p k - q k) ^ 2 + (∑ k, p k ^ 2 - ∑ k, q k ^ 2)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_sub_distrib, heq, hn] at h2
  have : 0 < e / 2 * ∑ k, (p k - q k) ^ 2 := by positivity
  linarith

/-- A tie of the form at two places with different entries makes the edge an exchange of neighbours. -/
theorem tie {S : Set (Fin N → ℝ)} {c p q : Fin N → ℝ} (hs : ∀ i j, (fun k => p (Equiv.swap i j k)) ∈ S)
    (hmax : ∀ r ∈ S, r ≠ p → r ≠ q → ∑ k, c k * r k < ∑ k, c k * p k)
    (hm : ∀ i j, c i < c j → p i ≤ p j) {i j : Fin N} (hc : c i = c j) (hlt : p j < p i) :
    ∑ k, (p k - q k) ^ 2 = 2 * (p i - p j) ^ 2 ∧ ∀ k, ¬ (p j < p k ∧ p k < p i) := by
  have key : ∀ i j, c i = c j → p i ≠ p j → (fun k => p (Equiv.swap i j k)) = q := by
    intro i j hc hne
    have hij : i ≠ j := by rintro rfl; exact hne rfl
    by_contra h
    have h1 : (fun k => p (Equiv.swap i j k)) ≠ p := by
      intro q; have := congrFun q i; simp only [Equiv.swap_apply_left] at this; exact hne this.symm
    have := hmax _ (hs i j) h1 h
    rw [dot_swap _ _ hij, hc] at this
    linarith
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hlt
  have hq := key i j hc hlt.ne'
  refine ⟨by rw [← hq]; exact len_swap p hij, ?_⟩
  rintro k ⟨h1, h2⟩
  have hck : c i = c k := by
    rcases lt_trichotomy (c i) (c k) with q | q | q
    · linarith [hm _ _ q]
    · exact q
    · rw [hc] at q; linarith [hm _ _ q]
  have hq' := key i k hck h2.ne'
  have e := congrFun (hq.trans hq'.symm) i
  simp only [Equiv.swap_apply_left] at e
  linarith

theorem mono_of_max {S : Set (Fin N → ℝ)} {c p q : Fin N → ℝ} (hs : ∀ i j, (fun k => p (Equiv.swap i j k)) ∈ S)
    (heq : ∑ k, c k * q k = ∑ k, c k * p k) (hmax : ∀ r ∈ S, r ≠ p → r ≠ q → ∑ k, c k * r k < ∑ k, c k * p k) :
    ∀ i j, c i < c j → p i ≤ p j := by
  intro i j hc
  by_contra h
  rw [not_le] at h
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hc
  have h1 : ∑ k, c k * p (Equiv.swap i j k) ≤ ∑ k, c k * p k := by
    by_cases h1 : (fun k => p (Equiv.swap i j k)) = p
    · exact le_of_eq (Finset.sum_congr rfl fun k _ => by rw [congrFun h1 k])
    by_cases h2 : (fun k => p (Equiv.swap i j k)) = q
    · rw [← heq]; exact le_of_eq (Finset.sum_congr rfl fun k _ => by rw [← congrFun h2 k])
    exact (hmax _ (hs i j) h1 h2).le
  rw [dot_swap _ _ hij] at h1
  nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 h)]

theorem edgeA {x p q : Fin N → ℝ} (h : IsEdge (orbitA x) p q) :
    ∃ v w, Nb (Set.range x) v w ∧ ∑ k, (p k - q k) ^ 2 = 2 * (v - w) ^ 2 := by
  obtain ⟨hp, hq, hne, c, heq, hmax⟩ := h
  have hm := mono_of_max (swapA hp) heq hmax
  by_cases ht : ∀ i j, c i = c j → p i = p j
  · exfalso
    obtain ⟨e, hM, he⟩ := ((perturb hm ht).and self_mem_nhdsWithin).exists
    refine no_max ((normA hq).trans (normA hp).symm) hne heq he ?_
    obtain ⟨σ, hσ⟩ := hp
    obtain ⟨τ, hτ⟩ := hq
    have : ∀ k, q k = p ((τ.trans σ.symm) k) := fun k => by simp [hσ, hτ]
    simp only [this]
    exact hM.sum_comp_perm_mul_le_sum_mul
  · simp only [not_forall] at ht
    obtain ⟨i, j, hc, hpij⟩ := ht
    wlog hlt : p j < p i generalizing i j
    · exact this j i hc.symm (Ne.symm hpij) (lt_of_le_of_ne (not_lt.1 hlt) hpij)
    obtain ⟨h1, h2⟩ := tie (swapA hp) hmax hm hc hlt
    rw [← rangeA hp]
    refine ⟨p i, p j, ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hlt, ?_⟩, h1⟩
    rintro _ ⟨k, rfl⟩
    exact h2 k

theorem edgeB0 {x p q c : Fin N → ℝ} (hp : p ∈ orbitB x) (hq : q ∈ orbitB x) (hne : p ≠ q)
    (heq : ∑ k, c k * q k = ∑ k, c k * p k) (hmax : ∀ r ∈ orbitB x, r ≠ p → r ≠ q → ∑ k, c k * r k < ∑ k, c k * p k)
    (hc0 : ∀ k, 0 ≤ c k) (hp0 : ∀ k, 0 ≤ p k) :
    (∃ v w, Nb (Set.range fun k => |x k|) v w ∧ ∑ k, (p k - q k) ^ 2 = 2 * (v - w) ^ 2) ∨
      ∃ i, 0 < |x i| ∧ (∀ k, |x i| ≤ |x k|) ∧ ∑ k, (p k - q k) ^ 2 = 4 * |x i| ^ 2 := by
  have hm := mono_of_max (swapB hp) heq hmax
  have habs : ∀ k, |p k| = p k := fun k => abs_of_nonneg (hp0 k)
  have hr : (Set.range fun k => |x k|) = Set.range p := by rw [← rangeB hp]; simp only [habs]
  by_cases ht : ∀ i j, c i = c j → p i = p j
  · right
    by_cases hz : ∀ i, c i = 0 → p i = 0
    · exfalso
      have hpos : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ k, 0 ≤ c k - e * p k := by
        refine Filter.eventually_all.2 fun k => ?_
        rcases (hc0 k).eq_or_lt with h | h
        · rw [hz k h.symm, ← h]; simp
        · have h1 : Filter.Tendsto (fun e : ℝ => c k - e * p k) (nhds 0) (nhds (c k - 0 * p k)) := by
            apply Continuous.tendsto; fun_prop
          have h3 := h1.eventually_const_lt (show (0 : ℝ) < c k - 0 * p k by linarith)
          exact (h3.filter_mono nhdsWithin_le_nhds).mono fun e he => he.le
      obtain ⟨e, ⟨hM, hP⟩, he⟩ := (((perturb hm ht).and hpos).and self_mem_nhdsWithin).exists
      refine no_max ((normB hq).trans (normB hp).symm) hne heq he ?_
      obtain ⟨σ, hσ⟩ := hp
      obtain ⟨τ, hτ⟩ := hq
      have h1 : ∀ k, |q k| = p ((τ.trans σ.symm) k) := fun k => by rw [hτ, ← habs, hσ]; simp
      refine le_trans (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (le_abs_self (q k)) (hP k)) ?_
      simp only [h1]
      exact hM.sum_comp_perm_mul_le_sum_mul
    · simp only [not_forall] at hz
      obtain ⟨i, hci, hpi⟩ := hz
      have hpi' : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hpi)
      have hmin : ∀ k, p i ≤ p k := by
        intro k
        rcases (hc0 k).eq_or_lt with h | h
        · rw [ht i k (by rw [hci, ← h])]
        · exact hm i k (by rw [hci]; exact h)
      have hq' : flip i p = q := by
        by_contra h
        have h1 : flip i p ≠ p := by
          intro q; have := congrFun q i; rw [flip_self] at this; linarith
        have := hmax _ (flipB hp i) h1 h
        rw [dot_flip, hci] at this
        linarith
      obtain ⟨σ, hσ⟩ := hp
      refine ⟨σ i, by rw [← hσ, habs]; exact hpi', fun k => ?_, ?_⟩
      · rw [← hσ, habs]
        have h1 := hσ (σ.symm k)
        rw [habs, Equiv.apply_symm_apply] at h1
        rw [← h1]; exact hmin _
      · rw [← hσ, habs, ← hq']; exact len_flip p i
  · left
    simp only [not_forall] at ht
    obtain ⟨i, j, hc, hpij⟩ := ht
    wlog hlt : p j < p i generalizing i j
    · exact this j i hc.symm (Ne.symm hpij) (lt_of_le_of_ne (not_lt.1 hlt) hpij)
    obtain ⟨h1, h2⟩ := tie (swapB hp) hmax hm hc hlt
    rw [hr]
    refine ⟨p i, p j, ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hlt, ?_⟩, h1⟩
    rintro _ ⟨k, rfl⟩
    exact h2 k

theorem edgeB {x p q : Fin N → ℝ} (h : IsEdge (orbitB x) p q) :
    (∃ v w, Nb (Set.range fun k => |x k|) v w ∧ ∑ k, (p k - q k) ^ 2 = 2 * (v - w) ^ 2) ∨
      ∃ i, 0 < |x i| ∧ (∀ k, |x i| ≤ |x k|) ∧ ∑ k, (p k - q k) ^ 2 = 4 * |x i| ^ 2 := by
  obtain ⟨hp, hq, hne, c, heq, hmax⟩ := h
  have hpc : ∀ i, 0 ≤ c i * p i := by
    intro i
    by_contra h
    rw [not_le] at h
    have h1 : ∑ k, c k * flip i p k ≤ ∑ k, c k * p k := by
      by_cases h1 : flip i p = p
      · rw [h1]
      by_cases h2 : flip i p = q
      · rw [h2, heq]
      exact (hmax _ (flipB hp i) h1 h2).le
    rw [dot_flip] at h1
    linarith
  have hs : ∀ k, ∃ s : ℝ, s * s = 1 ∧ 0 ≤ s * c k ∧ 0 ≤ s * p k := by
    intro k
    have := hpc k
    rcases lt_trichotomy (c k) 0 with h | h | h
    · refine ⟨-1, by norm_num, by linarith, ?_⟩
      by_contra q
      nlinarith
    · rcases le_total 0 (p k) with h' | h'
      · exact ⟨1, by norm_num, by rw [h]; simp, by linarith⟩
      · exact ⟨-1, by norm_num, by rw [h]; simp, by linarith⟩
    · refine ⟨1, by norm_num, by linarith, ?_⟩
      by_contra q
      nlinarith
  choose s hs1 hs2 hs3 using hs
  have hsa : ∀ k, |s k| = 1 := fun k => by
    have : |s k| * |s k| = 1 := by rw [← abs_mul, hs1]; simp
    nlinarith [abs_nonneg (s k)]
  have hmem : ∀ r ∈ orbitB x, (fun k => s k * r k) ∈ orbitB x := by
    rintro r ⟨σ, hσ⟩
    exact ⟨σ, fun k => by rw [abs_mul, hsa, one_mul, hσ]⟩
  have hdot : ∀ r : Fin N → ℝ, ∑ k, (s k * c k) * (s k * r k) = ∑ k, c k * r k := fun r =>
    Finset.sum_congr rfl fun k _ => by rw [mul_mul_mul_comm, hs1, one_mul]
  have hinv : ∀ r : Fin N → ℝ, (fun k => s k * (s k * r k)) = r := fun r => by
    funext k; rw [← mul_assoc, hs1, one_mul]
  have hlen : ∑ k, (s k * p k - s k * q k) ^ 2 = ∑ k, (p k - q k) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by
      rw [← mul_sub, mul_pow, pow_two (s k), hs1, one_mul]
  rw [← hlen]
  refine edgeB0 (c := fun k => s k * c k) (hmem p hp) (hmem q hq) ?_ ?_ ?_ hs2 hs3
  · intro h
    apply hne
    rw [← hinv p, ← hinv q]
    funext k
    rw [congrFun h k]
  · rw [hdot, hdot, heq]
  · intro r hr h1 h2
    have := hmax _ (hmem r hr) (fun q => h1 (by rw [← q, hinv])) (fun q => h2 (by rw [← q, hinv]))
    rw [hdot]
    refine lt_of_eq_of_lt ?_ this
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

theorem finish {n : ℕ} (f : Fin (n + 1) → ℝ) {d : ℝ} (hd : 0 < d) (h : ∀ v w, Nb (Set.range f) v w → v - w = d) :
    ∃ (a : ℝ) (m : ℕ), a ∈ Set.range f ∧ (∀ v ∈ Set.range f, a ≤ v) ∧
      Set.range f = {v | ∃ i ≤ m, v = a + (i : ℕ) * d} := by
  have e : ((Finset.univ.image f : Finset ℝ) : Set ℝ) = Set.range f := by simp
  obtain ⟨a, m, h1, h2, h3⟩ := ap d hd (Finset.univ.image f) (by simp) (by rw [e]; exact h)
  refine ⟨a, m, by rw [← e]; exact h1, fun v hv => h2 v (by rw [← e] at hv; exact hv), ?_⟩
  ext v
  rw [← e]; exact h3 v

theorem gaps {V : Set ℝ} {l : ℝ} (h : ∀ v w, Nb V v w → 2 * (v - w) ^ 2 = l) :
    ∃ d, 0 < d ∧ ∀ v w, Nb V v w → v - w = d := by
  by_cases hx : ∃ v w, Nb V v w
  · obtain ⟨v, w, hv⟩ := hx
    refine ⟨v - w, sub_pos.2 hv.2.2.1, fun v' w' hv' => ?_⟩
    have h1 := h v w hv
    have h2 := h v' w' hv'
    have h3 := sub_pos.2 hv.2.2.1
    have h4 := sub_pos.2 hv'.2.2.1
    exact (pow_left_inj₀ h4.le h3.le two_ne_zero).1 (by linarith)
  · exact ⟨1, one_pos, fun v w hv => absurd ⟨v, w, hv⟩ hx⟩

theorem partA (n : ℕ) (x : Fin (n + 1) → ℝ) : EqualEdges (orbitA x) ↔
    ∃ (a g : ℝ) (m : ℕ), 0 < g ∧ Set.range x = {v | ∃ i ≤ m, v = a + i * g} := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨d, hd, h⟩ := gaps (V := Set.range x) (l := l) fun v w hv => by
      obtain ⟨p, q, he, hlen⟩ := exA hv
      rw [← hlen]; exact hl p q he
    obtain ⟨a, m, -, -, hV⟩ := finish x hd h
    exact ⟨a, d, m, hd, hV⟩
  · rintro ⟨a, g, m, hg, hV⟩
    refine ⟨2 * g ^ 2, fun p q he => ?_⟩
    obtain ⟨v, w, hv, hlen⟩ := edgeA he
    rw [hV] at hv
    rw [hlen, gap_ap hg hv]

theorem partB (n : ℕ) (x : Fin (n + 1) → ℝ) : EqualEdges (orbitB x) ↔
    ∃ (g : ℝ) (m : ℕ), 0 < g ∧ ((Set.range fun k => |x k|) = {v | ∃ i ≤ m, v = i * g} ∨
      (Set.range fun k => |x k|) = {v | ∃ i ≤ m, v = g / √2 + i * g}) := by
  have s2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s0 : 0 < √(2 : ℝ) := by positivity
  constructor
  · rintro ⟨l, hl⟩
    have hgap : ∀ v w, Nb (Set.range fun k => |x k|) v w → 2 * (v - w) ^ 2 = l := fun v w hv => by
      obtain ⟨p, q, he, hlen⟩ := exB hv
      rw [← hlen]; exact hl p q he
    obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun k => |x k|) ⟨0, Finset.mem_univ _⟩
    replace hi : ∀ k, |x i| ≤ |x k| := fun k => hi k (Finset.mem_univ _)
    rcases (abs_nonneg (x i)).eq_or_lt with h0 | h0
    · obtain ⟨d, hd, h⟩ := gaps hgap
      obtain ⟨a, m, ha, hmin, hV⟩ := finish _ hd h
      have : a = 0 := by
        refine le_antisymm ((hmin _ ⟨i, rfl⟩).trans h0.symm.le) ?_
        obtain ⟨k, rfl⟩ := ha
        exact abs_nonneg _
      subst this
      refine ⟨d, m, hd, Or.inl ?_⟩
      rw [hV]; simp
    · obtain ⟨p, q, he, hlen⟩ := exB' h0 hi
      rw [hl p q he] at hlen
      have hd : 0 < √2 * |x i| := by positivity
      obtain ⟨a, m, ha, hmin, hV⟩ := finish (fun k => |x k|) hd fun v w hv => by
        have h1 := hgap v w hv
        refine (pow_left_inj₀ (sub_pos.2 hv.2.2.1).le hd.le two_ne_zero).1 ?_
        rw [mul_pow, s2]; linarith
      have : a = |x i| := by
        refine le_antisymm (hmin _ ⟨i, rfl⟩) ?_
        obtain ⟨k, rfl⟩ := ha
        exact hi k
      subst this
      refine ⟨_, m, hd, Or.inr ?_⟩
      rw [mul_div_cancel_left₀ _ s0.ne']
      exact hV
  · rintro ⟨g, m, hg, hV | hV⟩
    · refine ⟨2 * g ^ 2, fun p q he => ?_⟩
      have h0 : (0 : ℝ) ∈ Set.range fun k => |x k| := by rw [hV]; exact ⟨0, by omega, by simp⟩
      rcases edgeB he with ⟨v, w, hv, hlen⟩ | ⟨i, h1, h2, -⟩
      · rw [hV] at hv
        rw [hlen, gap_ap (a := 0) (m := m) hg (by simpa using hv)]
      · obtain ⟨k, hk⟩ := h0
        have := h2 k
        simp only at hk
        linarith
    · refine ⟨2 * g ^ 2, fun p q he => ?_⟩
      have h0 : g / √2 ∈ Set.range fun k => |x k| := by rw [hV]; exact ⟨0, by omega, by simp⟩
      rcases edgeB he with ⟨v, w, hv, hlen⟩ | ⟨i, h1, h2, hlen⟩
      · rw [hV] at hv
        rw [hlen, gap_ap hg hv]
      · obtain ⟨k, hk⟩ := h0
        have h3 := h2 k
        simp only at hk
        have h4 : |x i| ∈ Set.range fun k => |x k| := ⟨i, rfl⟩
        rw [hV] at h4
        obtain ⟨j, -, hj⟩ := h4
        have h5 : (0 : ℝ) ≤ j * g := by positivity
        have h6 : |x i| = g / √2 := by linarith
        rw [hlen, h6, div_pow, s2]; ring

end OMAProof.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes_c2

theorem OMA.solution : type_of% @OMA.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes_c2.main :=
  ⟨OMAProof.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes_c2.partA, OMAProof.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes_c2.partB⟩
