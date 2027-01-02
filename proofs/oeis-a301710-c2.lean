import OMAStatements.S_oeis_a301710_c2
import Mathlib

-- Part (i) is the proof on upstream main, proofs/oeis-a301710.lean, copied with its
-- namespaces renamed. Part (ii) is new.

namespace A301710C2.Parent

open PowerSeries OMA.S_oeis_a301710_c2

/-- The former edition's statement, with the proof on upstream main. -/
theorem parent_main : ∀ n : ℕ, 0 < n →
    ((a n : ℚ) : ℂ) = ((-Complex.I) ^ (1 + n) + Complex.I ^ (1 + n) + 22 * (n : ℂ)) / 4 := by
  obtain ⟨A, hA, hAQ⟩ : ∃ A : PowerSeries ℚ, (∀ n, a n = coeff n A) ∧
      A * (X ^ 4 - X ^ 3 * C 2 + X ^ 2 * C 2 - X ^ 1 * C 2 + 1) =
        X ^ 4 + C 3 * X ^ 3 + C 3 * X ^ 2 + C 3 * X ^ 1 + 1 := by
    refine ⟨_, fun n => rfl, ?_⟩
    rw [show (X ^ 4 - X ^ 3 * C 2 + X ^ 2 * C 2 - X ^ 1 * C 2 + 1 : PowerSeries ℚ) =
      (X ^ 2 + 1) * (X - 1) ^ 2 by simp [map_ofNat]; ring, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp),
      mul_one]
    simp [map_ofNat]
  have r k := congrArg (coeff k) hAQ
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, coeff_mul_C, coeff_mul_X_pow', map_add, map_sub,
    coeff_X_pow, coeff_one, ← hA] at r
  have r0 := r 0; have r1 := r 1; have r2 := r 2; have r3 := r 3
  simp at r0 r1 r2 r3
  have c n (hn : 1 ≤ n) : 4 * a n = 22 * n + if n % 4 = 1 then -2 else if n % 4 = 3 then 2 else 0 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases h : n ≤ 3
      · interval_cases n <;> norm_num <;> linarith
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have := r (m + 4)
        have := ih m; have := ih (m + 1); have := ih (m + 2); have := ih (m + 3)
        rcases m with _ | m
        · norm_num at *; linarith
        · simp [show m + 1 + 4 - 4 = m + 1 by omega] at *
          rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h <;>
            simp [Nat.add_mod, h] at * <;> linarith
  intro n hn
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r := ⟨n / 4, n % 4, by omega, by omega⟩
  have := c _ hn
  rw [show 1 + (4 * k + r) = 1 + r + 4 * k by ring]
  simp only [pow_add, pow_mul, Complex.I_pow_four, Even.neg_pow (by decide : Even 4), one_pow, mul_one]
  rw [show (a (4 * k + r) : ℂ) = ((4 * a (4 * k + r) : ℚ) : ℂ) / 4 by push_cast; ring, this]
  interval_cases r <;> simp [pow_succ] <;> ring_nf

end A301710C2.Parent

namespace A301710C2.Krc

open OMA.S_oeis_a301710_c2

def tau (j : ℤ) : ℤ := if 0 ≤ j then j - j / 4 else -j - (-j + 3) / 4

def Cl (v : ℤ × ℤ) : Prop := (v.1 - tau v.2) % 2 = 0

def D (v : ℤ × ℤ) : ℤ := max v.2 (-v.2) + max 0 ((max v.1 (-v.1) - tau v.2) / 2)

theorem tau_step (r : ℤ) :
    (r % 4 = 3 → tau (r + 1) = tau r) ∧
    (r % 4 ≠ 3 → 0 ≤ r → tau (r + 1) = tau r + 1) ∧
    (r % 4 ≠ 3 → r < 0 → tau (r + 1) = tau r - 1) := by
  unfold tau
  refine ⟨fun h => ?_, fun h h0 => ?_, fun h h0 => ?_⟩ <;> split_ifs <;> omega

theorem tau_le (j : ℤ) : 0 ≤ tau j ∧ tau j ≤ max j (-j) := by unfold tau; split_ifs <;> omega

theorem step_ok (v w : ℤ × ℤ) (h : krcStep v w) :
    (Cl v ↔ Cl w) ∧ D w ≤ D v + 1 ∧ D v ≤ D w + 1 := by
  obtain ⟨X, j⟩ := v
  obtain ⟨Y, k⟩ := w
  unfold krcStep at h
  simp only at h
  unfold Cl D
  simp only
  have t1 := tau_step j
  have t2 := tau_le j
  have t3 := tau_le (j + 1)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h⟩
  · omega
  · rcases h with ⟨h3, rfl⟩ | ⟨h3, h⟩
    · have := t1.1 h3; rw [this]; omega
    · rcases le_or_gt 0 j with hj | hj
      · have := t1.2.1 h3 hj; rw [this]; omega
      · have := t1.2.2 h3 hj; rw [this]; omega

theorem adj_ok (v w : ℤ × ℤ) (h : krc.Adj v w) :
    (Cl v ↔ Cl w) ∧ D w ≤ D v + 1 := by
  rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_, h | h⟩
  · exact ⟨(step_ok v w h).1, (step_ok v w h).2.1⟩
  · exact ⟨(step_ok w v h).1.symm, (step_ok w v h).2.2⟩

theorem walk_ok : ∀ {u v : ℤ × ℤ} (p : krc.Walk u v), (Cl u → Cl v) ∧ D v ≤ D u + p.length
  | _, _, .nil => ⟨id, by simp⟩
  | _, _, .cons h p => by
    have := adj_ok _ _ h
    have ih := walk_ok p
    refine ⟨fun hu => ih.1 (this.1.mp hu), ?_⟩
    rw [SimpleGraph.Walk.length_cons]; push_cast; linarith [ih.2, this.2]

theorem adj_of_step {v w : ℤ × ℤ} (h : krcStep v w ∨ krcStep w v) (hne : v ≠ w) : krc.Adj v w :=
  (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, h⟩

theorem descent (v : ℤ × ℤ) (hv : Cl v) (h0 : v ≠ (0, 0)) :
    ∃ w, krc.Adj w v ∧ Cl w ∧ D w + 1 = D v := by
  obtain ⟨X, j⟩ := v
  unfold Cl at hv
  simp only at hv
  have t1 := tau_step j
  have t1' := tau_step (j - 1)
  have t2 := tau_le j
  have t3 := tau_le (j - 1)
  have t4 := tau_le (j + 1)
  have e1 : j - 1 + 1 = j := by ring
  rw [e1] at t1'
  by_cases hX : max X (-X) > tau j
  · -- horizontal step toward the axis
    by_cases hXp : 0 < X
    · refine ⟨(X - 2, j), adj_of_step (Or.inl (Or.inl ⟨rfl, by simp⟩)) (by simp), ?_, ?_⟩
      · unfold Cl; simp only; omega
      · unfold D; simp only; omega
    · refine ⟨(X + 2, j), adj_of_step (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by simp), ?_, ?_⟩
      · unfold Cl; simp only; omega
      · unfold D; simp only; omega
  · have hj0 : j ≠ 0 := by
      rintro rfl
      simp [tau] at hX
      apply h0; ext <;> simp <;> omega
    rcases lt_or_gt_of_ne hj0 with hj | hj
    · -- j < 0: step up from line j to line j+1 is the reverse: w below? w = (Y, j+1), step w ← v
      by_cases h3 : j % 4 = 3
      · have := t1.1 h3
        refine ⟨(X, j + 1), adj_of_step (Or.inr (Or.inr ⟨rfl, Or.inl ⟨h3, rfl⟩⟩)) (by simp), ?_, ?_⟩
        · unfold Cl; simp only; omega
        · unfold D; simp only; omega
      · have := t1.2.2 h3 hj
        by_cases hXp : 0 < X
        · refine ⟨(X - 1, j + 1), adj_of_step (Or.inr (Or.inr ⟨rfl, Or.inr ⟨h3, Or.inr rfl⟩⟩))
            (by simp), ?_, ?_⟩
          · unfold Cl; simp only; omega
          · unfold D; simp only; omega
        · refine ⟨(X + 1, j + 1), adj_of_step (Or.inr (Or.inr ⟨rfl, Or.inr ⟨h3, Or.inl rfl⟩⟩))
            (by simp), ?_, ?_⟩
          · unfold Cl; simp only; omega
          · unfold D; simp only; omega
    · by_cases h3 : (j - 1) % 4 = 3
      · have := t1'.1 h3
        refine ⟨(X, j - 1), adj_of_step (Or.inl (Or.inr ⟨by ring, Or.inl ⟨h3, rfl⟩⟩)) (by simp), ?_, ?_⟩
        · unfold Cl; simp only; omega
        · unfold D; simp only; omega
      · have := t1'.2.1 h3 (by omega)
        by_cases hXp : 0 < X
        · refine ⟨(X - 1, j - 1), adj_of_step (Or.inl (Or.inr ⟨by ring, Or.inr ⟨h3, Or.inl (by ring)⟩⟩))
            (by simp), ?_, ?_⟩
          · unfold Cl; simp only; omega
          · unfold D; simp only; omega
        · refine ⟨(X + 1, j - 1), adj_of_step (Or.inl (Or.inr ⟨by ring, Or.inr ⟨h3, Or.inr (by ring)⟩⟩))
            (by simp), ?_, ?_⟩
          · unfold Cl; simp only; omega
          · unfold D; simp only; omega

theorem D_nonneg (v : ℤ × ℤ) : 0 ≤ D v := by unfold D; omega

theorem D_zero (v : ℤ × ℤ) (hv : Cl v) (h : D v = 0) : v = (0, 0) := by
  obtain ⟨X, j⟩ := v
  unfold D at h
  unfold Cl at hv
  simp only at h hv
  have hj : j = 0 := by omega
  subst hj
  simp [tau] at h hv
  ext <;> simp <;> omega

theorem reach (k : ℕ) : ∀ v, Cl v → D v = k → ∃ p : krc.Walk (0, 0) v, p.length = k := by
  induction k with
  | zero =>
    intro v hv h
    obtain rfl := D_zero v hv (by exact_mod_cast h)
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    intro v hv h
    have hne : v ≠ (0, 0) := by
      rintro rfl; simp [D, tau] at h; omega
    obtain ⟨w, hw, hwc, hwd⟩ := descent v hv hne
    obtain ⟨p, hp⟩ := ih w hwc (by push_cast at h; linarith)
    exact ⟨p.concat hw, by rw [SimpleGraph.Walk.length_concat, hp]⟩

theorem Cl_zero : Cl (0, 0) := by simp [Cl, tau]

theorem D_zero' : D (0, 0) = 0 := by simp [D, tau]

theorem edist_eq (v : ℤ × ℤ) (hv : Cl v) :
    krc.edist (0, 0) v = ((D v).toNat : ℕ∞) := by
  · apply le_antisymm
    · obtain ⟨p, hp⟩ := reach (D v).toNat v hv (by have := D_nonneg v; omega)
      rw [← hp]; exact SimpleGraph.edist_le p
    · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
        (show krc.edist (0, 0) v ≠ ⊤ from fun h => by
          obtain ⟨p, hp⟩ := reach (D v).toNat v hv (by have := D_nonneg v; omega)
          have := SimpleGraph.edist_le p
          rw [h] at this; simp at this)
      rw [← hp]
      have := (walk_ok p).2
      rw [D_zero'] at this
      exact_mod_cast (show (D v).toNat ≤ p.length by omega)

theorem edist_top (v : ℤ × ℤ) (hv : ¬ Cl v) : krc.edist (0, 0) v = ⊤ := by
  · apply SimpleGraph.edist_eq_top_of_not_reachable
    rintro ⟨p⟩
    exact hv ((walk_ok p).1 Cl_zero)

/-- The vertices at distance n, inside a box. -/
noncomputable def sph (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(3 * (n : ℤ) + 3)) (3 * n + 3)) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    (fun v => (v.1 - tau v.2) % 2 = 0 ∧ D v = n)

theorem sph_eq (n : ℕ) : {v : ℤ × ℤ | krc.edist (0, 0) v = n} = ↑(sph n) := by
  ext ⟨X, j⟩
  simp only [Set.mem_ofPred_eq, sph, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc]
  by_cases hv : Cl (X, j)
  · rw [edist_eq _ hv]
    have t := tau_le j
    have hd := D_nonneg (X, j)
    unfold Cl at hv
    unfold D at hd ⊢
    simp only at hv hd ⊢
    constructor
    · intro h
      have h' : (max j (-j) + max 0 ((max X (-X) - tau j) / 2)).toNat = n := by exact_mod_cast h
      omega
    · intro h
      have : (max j (-j) + max 0 ((max X (-X) - tau j) / 2)).toNat = n := by omega
      rw [this]
  · rw [edist_top _ hv]
    unfold Cl at hv
    simp only at hv
    constructor
    · intro h; exact absurd h (by simp)
    · intro h; exact absurd h.2.1 hv

theorem card_filter_prod (s t : Finset ℤ) (p : ℤ × ℤ → Prop) [DecidablePred p] :
    ((s ×ˢ t).filter p).card = ∑ y ∈ t, (s.filter (fun x => p (x, y))).card := by
  rw [Finset.card_filter, Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.card_filter]

theorem row_mid (n : ℕ) (j : ℤ) (hj : max j (-j) < n) :
    ((Finset.Icc (-(3 * (n : ℤ) + 3)) (3 * n + 3)).filter
      (fun X => (X - tau j) % 2 = 0 ∧ D (X, j) = n)).card = 2 := by
  have t := tau_le j
  set c := tau j + 2 * (n - max j (-j)) with hc
  have : (Finset.Icc (-(3 * (n : ℤ) + 3)) (3 * n + 3)).filter
      (fun X => (X - tau j) % 2 = 0 ∧ D (X, j) = n) = {c, -c} := by
    ext X
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    unfold D
    simp only
    omega
  rw [this, Finset.card_pair (by omega)]

theorem row_end (n : ℕ) (j : ℤ) (hj : max j (-j) = n) :
    ((Finset.Icc (-(3 * (n : ℤ) + 3)) (3 * n + 3)).filter
      (fun X => (X - tau j) % 2 = 0 ∧ D (X, j) = n)).card = (tau j).toNat + 1 := by
  have t := tau_le j
  have : (Finset.Icc (-(3 * (n : ℤ) + 3)) (3 * n + 3)).filter
      (fun X => (X - tau j) % 2 = 0 ∧ D (X, j) = n) =
      (Finset.range ((tau j).toNat + 1)).image (fun i : ℕ => -tau j + 2 * (i : ℤ)) := by
    ext X
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    unfold D
    simp only [Finset.mem_range]
    constructor
    · intro h
      exact ⟨((X + tau j) / 2).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [this, Finset.card_image_of_injective _ (fun a b h => by simp at h; omega), Finset.card_range]

theorem card_sph (n : ℕ) : (sph n).card = if n = 0 then 1 else 6 * n - n / 4 - (n + 3) / 4 := by
  unfold sph
  rw [card_filter_prod]
  have hrow : ∀ j ∈ Finset.Icc (-(n : ℤ)) n,
      ((Finset.Icc (-(3 * (n : ℤ) + 3)) (3 * n + 3)).filter
        (fun X => (X - tau j) % 2 = 0 ∧ D (X, j) = n)).card =
      if max j (-j) = n then (tau j).toNat + 1 else 2 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    split_ifs with h
    · exact row_end n j h
    · exact row_mid n j (by omega)
  rw [Finset.sum_congr rfl hrow]
  split_ifs with hn
  · subst hn
    simp [tau]
  · rw [Finset.Icc_eq_cons_Ico (by omega), Finset.sum_cons, Finset.Ico_eq_cons_Ioo (by omega),
      Finset.sum_cons]
    rw [Finset.sum_congr rfl (g := fun _ => 2) (fun j hj => by
      rw [Finset.mem_Ioo] at hj; rw [if_neg (by omega)])]
    rw [Finset.sum_const, Int.card_Ioo, smul_eq_mul, if_pos (by omega), if_pos (by omega)]
    unfold tau
    rw [if_pos (by omega), if_neg (by omega)]
    omega

theorem coordSeq_eq (n : ℕ) : coordSeq n = if n = 0 then 1 else 6 * n - n / 4 - (n + 3) / 4 := by
  unfold coordSeq
  rw [sph_eq, Set.ncard_coe_finset, card_sph]

end A301710C2.Krc

namespace A301710C2.Closed

open PowerSeries OMA.S_oeis_a301710_c2

theorem a_zero : a 0 = 1 := by
  unfold a
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv]
  simp

theorem F_closed (n : ℕ) (hn : 0 < n) : (((6 * n - n / 4 - (n + 3) / 4 : ℕ) : ℚ) : ℂ) =
    ((-Complex.I) ^ (1 + n) + Complex.I ^ (1 + n) + 22 * (n : ℂ)) / 4 := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r := ⟨n / 4, n % 4, by omega, by omega⟩
  rw [show 1 + (4 * k + r) = 1 + r + 4 * k by ring]
  simp only [pow_add, pow_mul, Complex.I_pow_four, Even.neg_pow (by decide : Even 4), one_pow, mul_one]
  interval_cases r
  · rw [show 6 * (4 * k + 0) - (4 * k + 0) / 4 - (4 * k + 0 + 3) / 4 = 22 * k by omega]
    push_cast; simp [pow_succ]; ring_nf
  · rw [show 6 * (4 * k + 1) - (4 * k + 1) / 4 - (4 * k + 1 + 3) / 4 = 22 * k + 5 by omega]
    push_cast; simp [pow_succ]; ring_nf
  · rw [show 6 * (4 * k + 2) - (4 * k + 2) / 4 - (4 * k + 2 + 3) / 4 = 22 * k + 11 by omega]
    push_cast; simp [pow_succ]; ring_nf
  · rw [show 6 * (4 * k + 3) - (4 * k + 3) / 4 - (4 * k + 3 + 3) / 4 = 22 * k + 17 by omega]
    push_cast; simp [pow_succ]; ring_nf

end A301710C2.Closed

open OMA.S_oeis_a301710_c2 A301710C2.Krc A301710C2.Closed A301710C2.Parent in
theorem OMA.solution : type_of% @OMA.S_oeis_a301710_c2.main := by
  have hc : ∀ n : ℕ, (coordSeq n : ℚ) = a n := by
    intro n
    rw [coordSeq_eq]
    split_ifs with hn
    · subst hn; rw [a_zero]; norm_num
    · have h1 := F_closed n (by omega)
      have h2 := parent_main n (by omega)
      rw [← h2] at h1
      exact_mod_cast h1
  refine ⟨parent_main, hc, fun n hn => ?_⟩
  rw [hc]
  exact parent_main n hn
