import OMAStatements.S_mo_292055

namespace OMA_mo_292055

open OMA.S_mo_292055

-- Helper lemmas for sumFin

private lemma sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg _
  | negSucc n =>
    change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int)
    exact Int.natCast_nonneg _

private lemma sumFin_nonneg : ∀ (n : Nat) (f : Fin n → Int), (∀ i, 0 ≤ f i) → 0 ≤ sumFin n f
  | 0, _, _ => Int.le_refl 0
  | n + 1, f, hf => Int.add_nonneg (sumFin_nonneg n _ (fun i => hf i.castSucc)) (hf (Fin.last n))

private lemma sumFin_eq_zero_of_nonneg : ∀ (n : Nat) (f : Fin n → Int),
    (∀ i, 0 ≤ f i) → sumFin n f = 0 → ∀ i, f i = 0
  | 0, _, _, _, i => Fin.elim0 i
  | n + 1, f, hf, h0, i => by
    simp only [sumFin] at h0
    have hsum : 0 ≤ sumFin n (fun j => f j.castSucc) := sumFin_nonneg n _ (fun j => hf j.castSucc)
    have hlast : 0 ≤ f (Fin.last n) := hf (Fin.last n)
    have hsum0 : sumFin n (fun j => f j.castSucc) = 0 := by omega
    have hlast0 : f (Fin.last n) = 0 := by omega
    by_cases hi : i = Fin.last n
    · exact hi ▸ hlast0
    · have hlt : i.val < n := by have := i.is_lt; have : i.val ≠ n := fun h => hi (Fin.ext h); omega
      have hsub := sumFin_eq_zero_of_nonneg n (fun j => f j.castSucc) (fun j => hf j.castSucc) hsum0 ⟨i.val, hlt⟩
      exact hsub

private lemma sumFin_add : ∀ (n : Nat) (f g : Fin n → Int),
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumFin, sumFin_add n]
    omega

private lemma sumFin_sub : ∀ (n : Nat) (f g : Fin n → Int),
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumFin, sumFin_sub n]
    omega

private lemma sumFin_mul_left (c : Int) : ∀ (n : Nat) (f : Fin n → Int),
    sumFin n (fun i => c * f i) = c * sumFin n f
  | 0, _ => by simp [sumFin]
  | n + 1, f => by
    simp only [sumFin, sumFin_mul_left c n, Int.mul_add]

private lemma sumFin_mul_right (c : Int) : ∀ (n : Nat) (f : Fin n → Int),
    sumFin n (fun i => f i * c) = sumFin n f * c
  | 0, _ => by simp [sumFin]
  | n + 1, f => by
    simp only [sumFin, sumFin_mul_right c n, Int.add_mul]

private lemma sumFin_zero_const : ∀ (n : Nat), sumFin n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by simp [sumFin, sumFin_zero_const n]

private lemma sumFin_comm : ∀ (n m : Nat) (f : Fin n → Fin m → Int),
    sumFin n (fun i => sumFin m (fun j => f i j)) =
    sumFin m (fun j => sumFin n (fun i => f i j))
  | 0, m, f => by
    simp only [sumFin]
    exact (sumFin_zero_const m).symm
  | n + 1, m, f => by
    simp only [sumFin, sumFin_comm n m, sumFin_add]

private lemma sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  have : f = g := funext h
  rw [this]

private lemma cauchy_schwarz : ∀ (n : Nat) (u v : Fin n → Int),
    sumFin n (fun i => u i * v i) * sumFin n (fun i => u i * v i) ≤
    sumFin n (fun i => u i * u i) * sumFin n (fun i => v i * v i)
  | 0, _, _ => by simp [sumFin]
  | n + 1, u, v => by
    let S := sumFin n (fun i => u i.castSucc * v i.castSucc)
    let U := sumFin n (fun i => u i.castSucc * u i.castSucc)
    let V := sumFin n (fun i => v i.castSucc * v i.castSucc)
    let a := u (Fin.last n)
    let b := v (Fin.last n)
    have ih : S * S ≤ U * V := cauchy_schwarz n (fun i => u i.castSucc) (fun i => v i.castSucc)
    have hnonneg : 0 ≤ sumFin n (fun i => (u i.castSucc * b - v i.castSucc * a) * (u i.castSucc * b - v i.castSucc * a)) :=
      sumFin_nonneg n _ (fun i => sq_nonneg _)
    have hexpand : sumFin n (fun i => (u i.castSucc * b - v i.castSucc * a) * (u i.castSucc * b - v i.castSucc * a)) =
        U * (b * b) - 2 * S * a * b + V * (a * a) := by
      have h1 : ∀ i : Fin n, (u i.castSucc * b - v i.castSucc * a) * (u i.castSucc * b - v i.castSucc * a) =
          u i.castSucc * u i.castSucc * (b * b) - (2 * a * b) * (u i.castSucc * v i.castSucc) +
          v i.castSucc * v i.castSucc * (a * a) := fun i => by grind
      rw [sumFin_congr h1, sumFin_add, sumFin_sub, sumFin_mul_right, sumFin_mul_left, sumFin_mul_right]
      grind
    simp only [sumFin]
    change (S + a * b) * (S + a * b) ≤ (U + a * a) * (V + b * b)
    grind

-- Part 1: Algebraic Hodge Index Theorem on ℤ^{1, m}

private lemma hodge_perp {m : Nat} (H D : NSVec m) (hH : selfInter H > 0) (hHD : inter H D = 0) :
    selfInter D ≤ 0 ∧ (selfInter D = 0 ↔ ∀ j, D j = 0) := by
  let U := sumFin m (fun i => H i.succ * H i.succ)
  let V := sumFin m (fun i => D i.succ * D i.succ)
  let S := sumFin m (fun i => H i.succ * D i.succ)
  have hU_nn : 0 ≤ U := sumFin_nonneg m _ (fun i => sq_nonneg _)
  have hV_nn : 0 ≤ V := sumFin_nonneg m _ (fun i => sq_nonneg _)
  have hH' : H 0 * H 0 - U > 0 := hH
  have hHD' : H 0 * D 0 = S := by unfold inter at hHD; omega
  have hCS : S * S ≤ U * V := cauchy_schwarz m (fun i => H i.succ) (fun i => D i.succ)
  have hH0_pos : 0 < H 0 * H 0 := by omega
  have h1 : (H 0 * H 0) * (D 0 * D 0) ≤ U * V := by
    have : (H 0 * H 0) * (D 0 * D 0) = S * S := by rw [← hHD']; grind
    omega
  have h2 : U * V ≤ (H 0 * H 0) * V := by
    have : 0 ≤ (H 0 * H 0 - U) * V := Int.mul_nonneg (by omega) hV_nn
    grind
  have hD_le : D 0 * D 0 ≤ V := by
    by_cases hgt : V < D 0 * D 0
    · have : 0 < (H 0 * H 0) * (D 0 * D 0 - V) := Int.mul_pos hH0_pos (by omega)
      grind
    · omega
  refine ⟨by unfold selfInter inter; omega, ?_⟩
  constructor
  · intro hD0
    have hD0' : D 0 * D 0 = V := by unfold selfInter inter at hD0; omega
    have hV0 : V = 0 := by
      by_cases hVp : 0 < V
      · have : 0 < (H 0 * H 0 - U) * V := Int.mul_pos (by omega) hVp
        grind
      · omega
    have hDsucc : ∀ i : Fin m, D i.succ = 0 := fun i => by
      have hsq : D i.succ * D i.succ = 0 :=
        sumFin_eq_zero_of_nonneg m (fun j => D j.succ * D j.succ) (fun j => sq_nonneg _) hV0 i
      exact (Int.mul_eq_zero.mp hsq).elim id id
    have hD00 : D 0 = 0 := (Int.mul_eq_zero.mp (hD0'.trans hV0)).elim id id
    intro j
    refine Fin.cases hD00 hDsucc j
  · intro hall
    unfold selfInter inter
    have hV0 : sumFin m (fun i => D i.succ * D i.succ) = 0 := by
      rw [sumFin_congr (fun i => show D i.succ * D i.succ = 0 by rw [hall i.succ]; rfl), sumFin_zero_const]
    rw [hall 0, hV0]; rfl

private lemma part1 (m : Nat) (H D : NSVec m) (hH : selfInter H > 0) :
    inter H D * inter H D ≥ selfInter H * selfInter D ∧
    (inter H D = 0 → selfInter D ≤ 0 ∧ (selfInter D = 0 ↔ ∀ j, D j = 0)) := by
  refine ⟨?_, hodge_perp H D hH⟩
  let X : NSVec m := fun j => inter H D * H j - selfInter H * D j
  have hHX : inter H X = 0 := by
    let hd := inter H D
    let hh := selfInter H
    have hhd : hd = H 0 * D 0 - sumFin m (fun i => H i.succ * D i.succ) := rfl
    have hhh : hh = H 0 * H 0 - sumFin m (fun i => H i.succ * H i.succ) := rfl
    have h1 : sumFin m (fun i => H i.succ * (hd * H i.succ - hh * D i.succ)) =
        hd * sumFin m (fun i => H i.succ * H i.succ) -
        hh * sumFin m (fun i => H i.succ * D i.succ) := by
      rw [sumFin_congr (fun i => show H i.succ * (hd * H i.succ - hh * D i.succ) =
            hd * (H i.succ * H i.succ) - hh * (H i.succ * D i.succ) by grind),
          sumFin_sub, sumFin_mul_left, sumFin_mul_left]
    change H 0 * (hd * H 0 - hh * D 0) - sumFin m (fun i => H i.succ * (hd * H i.succ - hh * D i.succ)) = 0
    rw [h1, hhd, hhh]
    grind
  have hX_le : selfInter X ≤ 0 := (hodge_perp H X hH hHX).1
  have hX_eq : selfInter X = selfInter H * (selfInter H * selfInter D - inter H D * inter H D) := by
    let hd := inter H D
    let hh := selfInter H
    have hhd : hd = H 0 * D 0 - sumFin m (fun i => H i.succ * D i.succ) := rfl
    have hhh : hh = H 0 * H 0 - sumFin m (fun i => H i.succ * H i.succ) := rfl
    have h1 : sumFin m (fun i => (hd * H i.succ - hh * D i.succ) * (hd * H i.succ - hh * D i.succ)) =
        (hd * hd) * sumFin m (fun i => H i.succ * H i.succ) -
        (2 * hd * hh) * sumFin m (fun i => H i.succ * D i.succ) +
        (hh * hh) * sumFin m (fun i => D i.succ * D i.succ) := by
      rw [sumFin_congr (fun i => show (hd * H i.succ - hh * D i.succ) * (hd * H i.succ - hh * D i.succ) =
            (hd * hd) * (H i.succ * H i.succ) - (2 * hd * hh) * (H i.succ * D i.succ) +
            (hh * hh) * (D i.succ * D i.succ) by grind),
          sumFin_add, sumFin_sub, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
    change (hd * H 0 - hh * D 0) * (hd * H 0 - hh * D 0) -
        sumFin m (fun i => (hd * H i.succ - hh * D i.succ) * (hd * H i.succ - hh * D i.succ)) =
        hh * (hh * (D 0 * D 0 - sumFin m (fun i => D i.succ * D i.succ)) - hd * hd)
    rw [h1, hhd, hhh]
    grind
  rw [hX_eq] at hX_le
  by_cases hgt : inter H D * inter H D < selfInter H * selfInter D
  · have : 0 < selfInter H * (selfInter H * selfInter D - inter H D * inter H D) :=
      Int.mul_pos hH (by omega)
    omega
  · omega

-- Part 2: Adjunction and minimal value k = 0

private lemma part2a (m : Nat) (S : GenTypeSurface m) (C : NSVec m)
    (hC : IsSmoothRatCurve S C) :
    selfInter C < -1 ∧ (selfInter C = -2 ↔ inter S.K C = 0) := by
  obtain ⟨hadj, hnef, _⟩ := hC
  omega

private lemma part2b :
    Nonempty (GenTypeSurface 0) ∧
    ∀ (S : GenTypeSurface 0) (C : NSVec 0), ¬ IsSmoothRatCurve S C ∧ selfInter C ≥ 0 := by
  constructor
  · refine ⟨{
      m_le_eight := by omega
      K := fun _ => 3
      H := fun _ => 1
      K_sq := rfl
      K_char := fun v => by
        unfold selfInter inter sumFin
        refine ⟨(v 0 * (v 0 - 3)) / 2, ?_⟩
        have heven : (v 0 * (v 0 - 3)) % 2 = 0 := by
          have h0 : v 0 % 2 = 0 ∨ v 0 % 2 = 1 := by omega
          have hm := Int.mul_emod (v 0) (v 0 - 3) 2
          rw [hm]; rcases h0 with h0 | h0
          · rw [h0]; simp
          · have h1 : (v 0 - 3) % 2 = 0 := by omega
            rw [h0, h1]; simp
        have hdiv := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero heven)
        grind
      H_sq_pos := by decide
      HK_pos := by decide
    }⟩
  · intro S C
    have hnn : selfInter C ≥ 0 := by
      unfold selfInter inter sumFin
      have := sq_nonneg (C 0)
      omega
    exact ⟨fun h => by have := (part2a 0 S C h).1; omega, hnn⟩

-- Part 3: Linear independence and sharp bound r ≤ m for (-2)-curves

private lemma inter_linComb_right {m r : Nat} (u : NSVec m) (a : Fin r → Int) (C : Fin r → NSVec m) :
    inter u (linComb a C) = sumFin r (fun i => a i * inter u (C i)) := by
  unfold inter linComb
  rw [sumFin_congr (fun j => show u j.succ * sumFin r (fun i => a i * C i j.succ) =
        sumFin r (fun i => a i * (u j.succ * C i j.succ)) by
      rw [← sumFin_mul_left]; apply sumFin_congr; intro i; grind),
      sumFin_comm,
      ← sumFin_mul_left (u 0),
      ← sumFin_sub]
  apply sumFin_congr
  intro i
  rw [sumFin_mul_left (a i)]
  grind

private lemma inter_symm {m : Nat} (u v : NSVec m) : inter u v = inter v u := by
  unfold inter
  rw [Int.mul_comm (u 0) (v 0), sumFin_congr (fun i => Int.mul_comm (u i.succ) (v i.succ))]

private lemma inter_linComb_left {m r : Nat} (a : Fin r → Int) (C : Fin r → NSVec m) (u : NSVec m) :
    inter (linComb a C) u = sumFin r (fun i => a i * inter (C i) u) := by
  rw [inter_symm, inter_linComb_right]
  exact sumFin_congr (fun i => by rw [inter_symm])

private lemma z_lin_indep_le : ∀ (d r : Nat) (V : Fin r → Fin d → Int),
    (∀ a : Fin r → Int, (∀ j, sumFin r (fun i => a i * V i j) = 0) → ∀ i, a i = 0) → r ≤ d
  | 0, 0, _, _ => Nat.le_refl 0
  | 0, r + 1, _, hind => by
    have h0 := hind (fun _ => 1) (fun j => Fin.elim0 j) ⟨0, Nat.succ_pos r⟩
    omega
  | d + 1, 0, _, _ => Nat.zero_le _
  | d + 1, r + 1, V, hind => by
    by_cases hall0 : ∀ i : Fin (r + 1), V i (Fin.last d) = 0
    · -- All vectors have 0 in last coordinate, so restrict to Fin d!
      have hind' : ∀ a : Fin (r + 1) → Int,
          (∀ j : Fin d, sumFin (r + 1) (fun i => a i * V i j.castSucc) = 0) → ∀ i, a i = 0 := by
        intro a ha
        apply hind a
        intro j
        by_cases hj : j = Fin.last d
        · subst hj
          rw [sumFin_congr (fun i => by rw [hall0 i, Int.mul_zero])]
          clear a ha; induction (r + 1) with
          | zero => rfl
          | succ k ih => simp [sumFin, ih]
        · have hlt : j.val < d := by have := j.is_lt; have : j.val ≠ d := fun h => hj (Fin.ext h); omega
          exact ha ⟨j.val, hlt⟩
      have hle := z_lin_indep_le d (r + 1) (fun i j => V i j.castSucc) hind'
      omega
    · -- Some pivot p has V p (Fin.last d) ≠ 0
      have hex : ∃ p : Fin (r + 1), V p (Fin.last d) ≠ 0 := by
        by_cases h : ∃ p : Fin (r + 1), V p (Fin.last d) ≠ 0
        · exact h
        · exfalso; apply hall0; intro i
          by_cases hi : V i (Fin.last d) = 0
          · exact hi
          · exact False.elim (h ⟨i, hi⟩)
      obtain ⟨p, hp⟩ := hex
      -- Define r vectors in Fin d by eliminating the last coordinate against pivot p
      let idx (k : Fin r) : Fin (r + 1) := if k.val < p.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
      have hidx_ne : ∀ k : Fin r, idx k ≠ p := fun k h => by
        have hv := congrArg Fin.val h
        dsimp [idx] at hv
        split at hv <;> (simp at hv; omega)
      have hidx_inj : ∀ k1 k2 : Fin r, idx k1 = idx k2 → k1 = k2 := fun k1 k2 h => by
        have hv := congrArg Fin.val h
        dsimp [idx] at hv
        split at hv <;> split at hv <;> (simp at hv; exact Fin.ext (by omega))
      let W : Fin r → Fin d → Int := fun k j =>
        V p (Fin.last d) * V (idx k) j.castSucc - V (idx k) (Fin.last d) * V p j.castSucc
      have hindW : ∀ b : Fin r → Int, (∀ j : Fin d, sumFin r (fun k => b k * W k j) = 0) → ∀ k, b k = 0 := by
        intro b hb
        -- Build a : Fin (r + 1) → Int from b
        let a : Fin (r + 1) → Int := fun i =>
          if hi : i = p then - sumFin r (fun k => b k * V (idx k) (Fin.last d))
          else
            if hlt : i.val < p.val then V p (Fin.last d) * b ⟨i.val, by omega⟩
            else V p (Fin.last d) * b ⟨i.val - 1, by omega⟩
        have ha_idx : ∀ k : Fin r, a (idx k) = V p (Fin.last d) * b k := fun k => by
          have hne := hidx_ne k
          dsimp [a, idx]
          by_cases hk : k.val < p.val
          · simp only [hk, ↓reduceIte]
            have hne' : (⟨k.val, by omega⟩ : Fin (r + 1)) ≠ p := by
              intro h; exact hne (by simp [idx, hk, h])
            simp [hne']
          · simp only [hk, ↓reduceIte]
            have hne' : (⟨k.val + 1, by omega⟩ : Fin (r + 1)) ≠ p := by
              intro h; exact hne (by simp [idx, hk, h])
            have hnotlt : ¬ (k.val + 1 < p.val) := by omega
            simp [hne', hnotlt]
        have ha_p : a p = - sumFin r (fun k => b k * V (idx k) (Fin.last d)) := by simp [a]
        -- Helper: sumFin (r+1) f = f p + sumFin r (fun k => f (idx k))
        have hsplit : ∀ (f : Fin (r + 1) → Int),
            sumFin (r + 1) f = f p + sumFin r (fun k => f (idx k)) := by
          intro f
          -- Prove by induction on r generalizing p f
          have hgen : ∀ (n : Nat) (q : Fin (n + 1)) (g : Fin (n + 1) → Int),
              sumFin (n + 1) g = g q + sumFin n (fun k : Fin n =>
                g (if k.val < q.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩)) := by
            intro n
            induction n with
            | zero =>
              intro q g
              have hq0 : q = Fin.last 0 := Fin.ext (by omega)
              subst hq0; simp [sumFin]
            | succ n ih =>
              intro q g
              change sumFin (n + 1) (fun k => g k.castSucc) + g (Fin.last (n + 1)) =
                g q + (sumFin n (fun k => g (if k.castSucc.val < q.val then ⟨k.castSucc.val, by omega⟩ else ⟨k.castSucc.val + 1, by omega⟩)) +
                  g (if (Fin.last n).val < q.val then ⟨(Fin.last n).val, by omega⟩ else ⟨(Fin.last n).val + 1, by omega⟩))
              by_cases hql : q = Fin.last (n + 1)
              · subst hql
                have hcongr : sumFin n (fun k : Fin n =>
                    g (if k.castSucc.val < (Fin.last (n + 1)).val then ⟨k.castSucc.val, by omega⟩ else ⟨k.castSucc.val + 1, by omega⟩)) =
                    sumFin n (fun k : Fin n => g k.castSucc.castSucc) := by
                  apply sumFin_congr; intro k
                  rw [if_pos (show k.castSucc.val < (Fin.last (n + 1)).val by simp; omega)]
                  rfl
                have hlast : (if (Fin.last n).val < (Fin.last (n + 1)).val then
                    (⟨(Fin.last n).val, by omega⟩ : Fin (n + 2)) else ⟨(Fin.last n).val + 1, by omega⟩) =
                    (Fin.last n).castSucc := by
                  rw [if_pos (show (Fin.last n).val < (Fin.last (n + 1)).val by simp)]
                  rfl
                rw [hcongr, hlast]
                change (sumFin n (fun k => g k.castSucc.castSucc) + g (Fin.last n).castSucc) + g (Fin.last (n + 1)) = _
                omega
              · have hqlt : q.val < n + 1 := by
                  have := q.is_lt; have : q.val ≠ n + 1 := fun h => hql (Fin.ext h); omega
                let q' : Fin (n + 1) := ⟨q.val, hqlt⟩
                have hih := ih q' (fun k => g k.castSucc)
                have hlast : (if (Fin.last n).val < q.val then (⟨(Fin.last n).val, by omega⟩ : Fin (n + 2))
                    else ⟨(Fin.last n).val + 1, by omega⟩) = Fin.last (n + 1) := by
                  rw [if_neg (show ¬ ((Fin.last n).val < q.val) by simp; omega)]
                  exact Fin.ext rfl
                have hcongr : sumFin n (fun k : Fin n =>
                    g (if k.castSucc.val < q.val then ⟨k.castSucc.val, by omega⟩ else ⟨k.castSucc.val + 1, by omega⟩)) =
                    sumFin n (fun k : Fin n =>
                      g (if k.val < q'.val then (⟨k.val, by omega⟩ : Fin (n + 1)) else ⟨k.val + 1, by omega⟩).castSucc) := by
                  apply sumFin_congr; intro k
                  by_cases hk : k.val < q.val
                  · rw [if_pos (show k.castSucc.val < q.val from hk), if_pos (show k.val < q'.val from hk)]; rfl
                  · rw [if_neg (show ¬ (k.castSucc.val < q.val) from hk), if_neg (show ¬ (k.val < q'.val) from hk)]; rfl
                rw [hih, hlast, hcongr]
                have hqq : q'.castSucc = q := Fin.ext rfl
                rw [hqq]; omega
          exact hgen r p f
        have ha0 : ∀ j : Fin (d + 1), sumFin (r + 1) (fun i => a i * V i j) = 0 := by
          intro j
          rw [hsplit, ha_p]
          by_cases hj : j = Fin.last d
          · subst hj
            rw [sumFin_congr (fun k => show a (idx k) * V (idx k) (Fin.last d) =
                  V p (Fin.last d) * (b k * V (idx k) (Fin.last d)) by rw [ha_idx]; grind),
                sumFin_mul_left]
            grind
          · have hlt : j.val < d := by have := j.is_lt; have : j.val ≠ d := fun h => hj (Fin.ext h); omega
            let j' : Fin d := ⟨j.val, hlt⟩
            have hj' : j'.castSucc = j := Fin.ext rfl
            rw [← hj']
            have hbj := hb j'
            rw [sumFin_congr (fun k => show b k * W k j' =
                  V p (Fin.last d) * b k * V (idx k) j'.castSucc -
                  b k * V (idx k) (Fin.last d) * V p j'.castSucc by dsimp [W]; grind),
                sumFin_sub, sumFin_mul_right] at hbj
            have ha_sum : sumFin r (fun k => a (idx k) * V (idx k) j'.castSucc) =
                sumFin r (fun k => V p (Fin.last d) * b k * V (idx k) j'.castSucc) :=
              sumFin_congr (fun k => by rw [ha_idx])
            rw [ha_sum]
            grind
        have hall_a0 := hind a ha0
        intro k
        have h1 := hall_a0 (idx k)
        rw [ha_idx] at h1
        exact (Int.mul_eq_zero.mp h1).elim (fun h => False.elim (hp h)) id
      have hle := z_lin_indep_le d r W hindW
      omega

private lemma part3 (m r : Nat) (S : GenTypeSurface m) (C : Fin r → NSVec m)
    (hC : IsNegTwoConfig S C) :
    IsZLinIndep C ∧ r ≤ m := by
  have hK_pos : selfInter S.K > 0 := by have := S.K_sq; have := S.m_le_eight; omega
  have hKC0 : ∀ i, inter S.K (C i) = 0 := fun i =>
    (part2a m S (C i) (hC.1 i).1).2.mp (hC.1 i).2
  have hind : IsZLinIndep C := by
    intro a ha
    let ap : Fin r → Int := fun i => if 0 ≤ a i then a i else 0
    let am : Fin r → Int := fun i => if 0 ≤ a i then 0 else -a i
    have hap_nn : ∀ i, 0 ≤ ap i := fun i => by dsimp [ap]; split <;> omega
    have ham_nn : ∀ i, 0 ≤ am i := fun i => by dsimp [am]; split <;> omega
    have hapm : ∀ i, ap i - am i = a i := fun i => by dsimp [ap, am]; split <;> omega
    have hdisj : ∀ i, ap i * am i = 0 := fun i => by dsimp [ap, am]; split <;> simp
    let P := linComb ap C
    let N := linComb am C
    have hPN : P = N := by
      funext j
      have h0 : linComb a C j = 0 := ha j
      have hdiff : P j - N j = linComb a C j := by
        unfold P N linComb
        rw [← sumFin_sub]
        exact sumFin_congr (fun i => by rw [← hapm i]; grind)
      omega
    have hKP : inter S.K P = 0 := by
      unfold P; rw [inter_linComb_right, sumFin_congr (fun i => by rw [hKC0 i, Int.mul_zero]), sumFin_zero_const]
    have hP_nn : 0 ≤ selfInter P := by
      have hPN_nn : 0 ≤ inter P N := by
        unfold P N
        rw [inter_linComb_left]
        apply sumFin_nonneg
        intro i
        rw [inter_linComb_right, ← sumFin_mul_left]
        apply sumFin_nonneg
        intro j
        by_cases hij : i = j
        · subst hij
          have : ap i * (am i * inter (C i) (C i)) = (ap i * am i) * inter (C i) (C i) := by grind
          rw [this, hdisj i, Int.zero_mul]; exact Int.le_refl 0
        · exact Int.mul_nonneg (hap_nn i) (Int.mul_nonneg (ham_nn j) (hC.2 i j hij))
      rw [← hPN] at hPN_nn
      exact hPN_nn
    have hP_le := (hodge_perp S.K P hK_pos hKP).1
    have hP0 : ∀ j, P j = 0 := (hodge_perp S.K P hK_pos hKP).2.mp (by omega)
    have hN0 : ∀ j, N j = 0 := fun j => by rw [← hPN]; exact hP0 j
    have hHP : inter S.H P = 0 := by
      unfold inter
      rw [hP0 0, Int.mul_zero, sumFin_congr (fun j => by rw [hP0 j.succ, Int.mul_zero]), sumFin_zero_const]; rfl
    have hHN : inter S.H N = 0 := by rw [← hPN]; exact hHP
    rw [inter_linComb_right] at hHP hHN
    have hap0 : ∀ i, ap i = 0 := fun i => by
      have hterm := sumFin_eq_zero_of_nonneg r (fun k => ap k * inter S.H (C k))
        (fun k => Int.mul_nonneg (hap_nn k) (by have := (hC.1 k).1.2.2; omega)) hHP i
      have hHpos := (hC.1 i).1.2.2
      exact (Int.mul_eq_zero.mp hterm).elim id (fun h => by omega)
    have ham0 : ∀ i, am i = 0 := fun i => by
      have hterm := sumFin_eq_zero_of_nonneg r (fun k => am k * inter S.H (C k))
        (fun k => Int.mul_nonneg (ham_nn k) (by have := (hC.1 k).1.2.2; omega)) hHN i
      have hHpos := (hC.1 i).1.2.2
      exact (Int.mul_eq_zero.mp hterm).elim id (fun h => by omega)
    intro i
    have := hapm i
    have := hap0 i
    have := ham0 i
    omega
  refine ⟨hind, ?_⟩
  -- Extend C with S.K to r + 1 linearly independent vectors in Fin (m + 1) → Int
  let V : Fin (r + 1) → NSVec m := Fin.cases S.K C
  have hindV : ∀ b : Fin (r + 1) → Int, (∀ j, sumFin (r + 1) (fun i => b i * V i j) = 0) → ∀ i, b i = 0 := by
    intro b hb
    have hV_split : ∀ (j : Fin (m + 1)),
        sumFin (r + 1) (fun i => b i * V i j) = b 0 * S.K j + linComb (fun i => b i.succ) C j := by
      intro j
      have hgen : ∀ (n : Nat) (f : Fin (n + 1) → Int),
          sumFin (n + 1) f = f 0 + sumFin n (fun i => f i.succ) := by
        intro n
        induction n with
        | zero => intro f; simp [sumFin]
        | succ n ih =>
          intro f
          change sumFin (n + 1) (fun i => f i.castSucc) + f (Fin.last (n + 1)) =
            f 0 + (sumFin n (fun i => f i.castSucc.succ) + f (Fin.last n).succ)
          rw [ih (fun i => f i.castSucc)]
          have h0 : (0 : Fin (n + 1)).castSucc = 0 := rfl
          have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
          have hcs : ∀ i : Fin n, i.succ.castSucc = i.castSucc.succ := fun _ => rfl
          rw [h0, hlast, sumFin_congr (fun i => by rw [hcs i])]; omega
      exact hgen r (fun i => b i * V i j)
    have hK_pair : b 0 * selfInter S.K = 0 := by
      have h0 : inter S.K (fun j => sumFin (r + 1) (fun i => b i * V i j)) = 0 := by
        unfold inter; dsimp only
        rw [hb 0, Int.mul_zero, sumFin_congr (fun j => by rw [hb j.succ, Int.mul_zero]), sumFin_zero_const]; rfl
      have h1 : inter S.K (fun j => b 0 * S.K j + linComb (fun i => b i.succ) C j) =
          b 0 * selfInter S.K := by
        unfold inter selfInter; dsimp only
        rw [sumFin_congr (fun j => show S.K j.succ * (b 0 * S.K j.succ + linComb (fun i => b i.succ) C j.succ) =
              b 0 * (S.K j.succ * S.K j.succ) + S.K j.succ * linComb (fun i => b i.succ) C j.succ by grind),
            sumFin_add, sumFin_mul_left]
        have hKC_lin : inter S.K (linComb (fun i => b i.succ) C) = 0 := by
          rw [inter_linComb_right, sumFin_congr (fun i => by rw [hKC0 i, Int.mul_zero]), sumFin_zero_const]
        unfold inter at hKC_lin ⊢
        have hmul : S.K 0 * (b 0 * S.K 0 + linComb (fun i => b i.succ) C 0) =
            b 0 * (S.K 0 * S.K 0) + S.K 0 * linComb (fun i => b i.succ) C 0 := by grind
        have hmul2 : b 0 * (S.K 0 * S.K 0 - sumFin m (fun j => S.K j.succ * S.K j.succ)) =
            b 0 * (S.K 0 * S.K 0) - b 0 * sumFin m (fun j => S.K j.succ * S.K j.succ) := by grind
        rw [hmul, hmul2]; omega
      rw [show (fun j => sumFin (r + 1) (fun i => b i * V i j)) =
            (fun j => b 0 * S.K j + linComb (fun i => b i.succ) C j) from funext hV_split] at h0
      rw [h1] at h0
      exact h0
    have hb0 : b 0 = 0 := (Int.mul_eq_zero.mp hK_pair).elim id (fun h => by omega)
    have hbrest : ∀ i : Fin r, b i.succ = 0 := hind (fun i => b i.succ) (fun j => by
      have := hb j; rw [hV_split j, hb0, Int.zero_mul, Int.zero_add] at this; exact this)
    intro i
    exact Fin.cases hb0 hbrest i
  have hle := z_lin_indep_le (m + 1) (r + 1) V hindV
  omega

-- Part 4: Explicit realizations for every k ∈ {0, ..., 8} via E_8 on m = 8

private def e8K : NSVec 8 :=
  fun i => if i.val = 0 then 3 else 1

private def e8H : NSVec 8 :=
  fun i => if i.val = 0 then 100 else (i.val : Int)

private def e8Root (k : Fin 8) : NSVec 8 :=
  if k.val < 7 then
    fun i => if i.val = k.val + 1 then 1 else if i.val = k.val + 2 then -1 else 0
  else
    fun i => if i.val = 0 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 then 1 else 0

private lemma part4 (k : Nat) (hk : k ≤ 8) :
    ∃ (m : Nat) (S : GenTypeSurface m) (C : Fin k → NSVec m), IsNegTwoConfig S C := by
  let S8 : GenTypeSurface 8 :=
    { m_le_eight := Nat.le_refl 8
      K := e8K
      H := e8H
      K_sq := by decide
      K_char := fun v => by
        have heven : ∀ x : Int, ∃ t : Int, x * x - x = 2 * t := fun x =>
          ⟨(x * (x - 1)) / 2, by
            have h0 : x % 2 = 0 ∨ x % 2 = 1 := by omega
            have hm := Int.mul_emod x (x - 1) 2
            have hev : (x * (x - 1)) % 2 = 0 := by
              rw [hm]; rcases h0 with h0 | h0
              · rw [h0]; simp
              · have h1 : (x - 1) % 2 = 0 := by omega
                rw [h0, h1]; simp
            have hd := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hev)
            grind⟩
        have h0 : ∃ t : Int, v 0 * v 0 - 3 * v 0 = 2 * t := by
          obtain ⟨t, ht⟩ := heven (v 0)
          exact ⟨t - v 0, by omega⟩
        have hsum : ∀ (n : Nat) (f : Fin n → Int), ∃ t : Int, sumFin n (fun i => f i * f i - f i) = 2 * t := by
          intro n f
          induction n with
          | zero => exact ⟨0, rfl⟩
          | succ n ih =>
            obtain ⟨t1, ht1⟩ := ih (fun i => f i.castSucc)
            obtain ⟨t2, ht2⟩ := heven (f (Fin.last n))
            exact ⟨t1 + t2, by simp only [sumFin]; omega⟩
        obtain ⟨t0, ht0⟩ := h0
        obtain ⟨ts, hts⟩ := hsum 8 (fun i => v i.succ)
        refine ⟨t0 - ts, ?_⟩
        unfold selfInter inter
        have hK0 : e8K 0 = 3 := rfl
        have hKs : sumFin 8 (fun i => e8K i.succ * v i.succ) = sumFin 8 (fun i => v i.succ) :=
          sumFin_congr (fun i => by simp [e8K])
        rw [hK0, hKs]
        rw [sumFin_sub] at hts
        omega
      H_sq_pos := by decide
      HK_pos := by decide }
  have hC8_curve : ∀ i : Fin 8, IsSmoothRatCurve S8 (e8Root i) ∧ selfInter (e8Root i) = -2 := by
    unfold IsSmoothRatCurve; dsimp only [S8]; decide
  have hC8_inter : ∀ i j : Fin 8, i ≠ j → inter (e8Root i) (e8Root j) ≥ 0 := by
    decide
  refine ⟨8, S8, fun i => e8Root ⟨i.val, by omega⟩, ?_, ?_⟩
  · intro i; exact hC8_curve ⟨i.val, by omega⟩
  · intro i j hij
    exact hC8_inter ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (fun h => hij (Fin.ext (by have hv := congrArg Fin.val h; exact hv)))

-- Part 5: Contrast for K_X² = 8 (m = 1): infinitely many C² ≤ -3 adjunction classes

private lemma part5 :
    ∃ (S : GenTypeSurface 1) (C : Nat → NSVec 1),
      ∀ t : Nat, IsSmoothRatCurve S (C t) ∧ selfInter (C t) = -4 * (t : Int) - 4 := by
  let K1 : NSVec 1 := fun i => if i.val = 0 then 3 else -1
  let S1 : GenTypeSurface 1 :=
    { m_le_eight := by omega
      K := K1
      H := K1
      K_sq := by decide
      K_char := fun v => by
        simp only [selfInter, inter, sumFin, K1]
        have h0 : (v 0 * v 0 - 3 * v 0) % 2 = 0 := by
          have hm := Int.mul_emod (v 0) (v 0 - 3) 2
          have h1 : v 0 % 2 = 0 ∨ v 0 % 2 = 1 := by omega
          have heq : v 0 * v 0 - 3 * v 0 = v 0 * (v 0 - 3) := by grind
          rw [heq, hm]; rcases h1 with h1 | h1
          · rw [h1]; simp
          · have h2 : (v 0 - 3) % 2 = 0 := by omega
            rw [h1, h2]; simp
        have h1 : (v 1 * v 1 + v 1) % 2 = 0 := by
          have hm := Int.mul_emod (v 1) (v 1 + 1) 2
          have h2 : v 1 % 2 = 0 ∨ v 1 % 2 = 1 := by omega
          have heq : v 1 * v 1 + v 1 = v 1 * (v 1 + 1) := by grind
          rw [heq, hm]; rcases h2 with h2 | h2
          · rw [h2]; simp
          · have h3 : (v 1 + 1) % 2 = 0 := by omega
            rw [h2, h3]; simp
        have hdiff : ((v 0 * v 0 - (0 + v (Fin.last 0).succ * v (Fin.last 0).succ)) -
            ((if (0 : Fin 2).val = 0 then 3 else -1) * v 0 -
              (0 + (if (Fin.last 0).succ.val = 0 then 3 else -1) * v (Fin.last 0).succ))) % 2 = 0 := by
          have hlast : (Fin.last 0).succ = (1 : Fin 2) := rfl
          have h0v : ((0 : Fin 2).val = 0) = True := by decide
          have h1v : ((1 : Fin 2).val = 0) = False := by decide
          rw [hlast]; simp only [h0v, h1v, ite_true, ite_false]; omega
        exact ⟨_, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiff)).symm⟩
      H_sq_pos := by decide
      HK_pos := by decide }
  let C : Nat → NSVec 1 := fun t i => if i.val = 0 then (t : Int) else (t : Int) + 2
  refine ⟨S1, C, fun t => ?_⟩
  have hKC : inter S1.K (C t) = 4 * (t : Int) + 2 := by
    simp only [inter, sumFin, S1, K1, C]
    have h0v : ((0 : Fin 2).val = 0) = True := by decide
    have h1v : ((Fin.last 0).succ.val = 0) = False := by decide
    simp only [h0v, h1v, ite_true, ite_false]; omega
  have hCC : selfInter (C t) = -4 * (t : Int) - 4 := by
    simp only [selfInter, inter, sumFin, C]
    have h0v : ((0 : Fin 2).val = 0) = True := by decide
    have h1v : ((Fin.last 0).succ.val = 0) = False := by decide
    simp only [h0v, h1v, ite_true, ite_false]; grind
  exact ⟨⟨by omega, by omega, by change inter S1.K (C t) > 0; omega⟩, hCC⟩

end OMA_mo_292055

theorem OMA.solution : type_of% @OMA.S_mo_292055.main :=
  ⟨OMA_mo_292055.part1, OMA_mo_292055.part2a, OMA_mo_292055.part2b,
   OMA_mo_292055.part3, OMA_mo_292055.part4, OMA_mo_292055.part5⟩
