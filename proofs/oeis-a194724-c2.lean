import OMAStatements.S_oeis_a194724_c2
import Mathlib

namespace OMA.A194724W

open PowerSeries OMA.S_oeis_a194724_c2

/-- One step of the stack reduction: a letter equal to the top is cancelled, any other is pushed. -/
def st (s : List (Fin 4)) (c : Fin 4) : List (Fin 4) := if s.head? = some c then s.tail else c :: s

/-- A stack with no two equal adjacent letters. -/
def Rd : List (Fin 4) → Prop
  | a :: b :: t => a ≠ b ∧ Rd (b :: t)
  | _ => True

theorem rd_st (s : List (Fin 4)) (c : Fin 4) (h : Rd s) : Rd (st s c) := by
  unfold st
  split_ifs with hc
  · match s, h with
    | [], _ => trivial
    | [_], _ => trivial
    | _ :: _ :: _, h => exact h.2
  · match s, h, hc with
    | [], _, _ => trivial
    | b :: t, h, hc =>
      refine ⟨?_, h⟩
      intro e; exact hc (by simp [e])

theorem st_st (s : List (Fin 4)) (c : Fin 4) (h : Rd s) : st (st s c) c = s := by
  match s, h with
  | [], _ => simp [st]
  | [b], _ =>
    by_cases hb : b = c
    · subst hb; simp [st]
    · simp [st, hb]
  | b :: b' :: t, h =>
    by_cases hb : b = c
    · subst hb
      have : b' ≠ b := fun e => h.1 e.symm
      simp [st, this]
    · simp [st, hb]

theorem rd_foldl (u s : List (Fin 4)) (h : Rd s) : Rd (u.foldl st s) := by
  induction u generalizing s with
  | nil => exact h
  | cons c u ih => exact ih _ (rd_st s c h)

theorem foldl_ins (u v s : List (Fin 4)) (c : Fin 4) (h : Rd s) :
    (u ++ c :: c :: v).foldl st s = (u ++ v).foldl st s := by
  rw [List.foldl_append, List.foldl_append]
  simp only [List.foldl_cons]
  rw [st_st _ _ (rd_foldl u s h)]

theorem built_length (n : ℕ) (w : List (Fin 4)) (h : Built n w) : w.length = 2 * n := by
  induction h with
  | nil => rfl
  | ins n u v c _ ih => simp at ih ⊢; omega

theorem built_red (n : ℕ) (w : List (Fin 4)) (h : Built n w) : w.foldl st [] = [] := by
  induction h with
  | nil => rfl
  | ins n u v c _ ih => rw [foldl_ins u v [] c trivial]; exact ih

theorem doublet (w s : List (Fin 4)) (h : Rd s) :
    (w.foldl st s).length = s.length + w.length ∨ (∃ u c v, w = u ++ c :: c :: v) ∨
      (∃ c w', w = c :: w' ∧ s.head? = some c) := by
  induction w generalizing s with
  | nil => left; simp
  | cons c w ih =>
    by_cases hc : s.head? = some c
    · right; right; exact ⟨c, w, rfl, hc⟩
    · have e : st s c = c :: s := by simp [st, hc]
      rcases ih (c :: s) (e ▸ rd_st s c h) with h1 | ⟨u, c', v, hu⟩ | ⟨c', w', hw, hh⟩
      · left; simp only [List.foldl_cons, e]; rw [h1]; simp; omega
      · right; left; exact ⟨c :: u, c', v, by simp [hu]⟩
      · right; left
        simp at hh; subst hh
        exact ⟨[], c, w', by simp [hw]⟩

theorem red_built (n : ℕ) : ∀ w : List (Fin 4), w.length = 2 * n → w.foldl st [] = [] → Built n w := by
  induction n with
  | zero =>
    intro w hl _
    obtain rfl : w = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    exact Built.nil
  | succ n ih =>
    intro w hl hr
    rcases doublet w [] trivial with h1 | ⟨u, c, v, rfl⟩ | ⟨c, w', _, hh⟩
    · rw [hr] at h1; simp at h1; omega
    · refine Built.ins n u v c (ih _ ?_ ?_)
      · simp at hl ⊢; omega
      · rw [← foldl_ins u v [] c trivial]; exact hr
    · simp at hh

theorem built_iff (n : ℕ) (w : List (Fin 4)) :
    Built n w ↔ w.length = 2 * n ∧ w.foldl st [] = [] :=
  ⟨fun h => ⟨built_length n w h, built_red n w h⟩, fun h => red_built n w h.1 h.2⟩

/-- All words of length m. -/
def L : ℕ → Finset (List (Fin 4))
  | 0 => {[]}
  | m + 1 => Finset.univ.biUnion (fun c => (L m).map ⟨List.cons c, List.cons_injective⟩)

theorem mem_L (m : ℕ) (w : List (Fin 4)) : w ∈ L m ↔ w.length = m := by
  induction m generalizing w with
  | zero => simp [L]
  | succ m ih =>
    cases w with
    | nil => simp [L]
    | cons c w => simp [L, ih]

/-- Weighted walk counts: from level d, back to level 0 in m steps. -/
def H : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | m + 1, 0 => 4 * H m 1
  | m + 1, d + 1 => H m d + 3 * H m (d + 2)

theorem H_lt (m : ℕ) : ∀ d, m < d → H m d = 0 := by
  induction m with
  | zero => intro d hd; simp [H]; omega
  | succ m ih =>
    intro d hd
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp only [H, ih d (by omega), ih (d + 2) (by omega)]

theorem card_L (m : ℕ) : ∀ s : List (Fin 4), Rd s →
    ((L m).filter (fun w => w.foldl st s = [])).card = H m s.length := by
  induction m with
  | zero =>
    intro s _
    cases s <;> simp [L, H, Finset.filter_singleton]
  | succ m ih =>
    intro s hs
    rw [L, Finset.filter_biUnion, Finset.card_biUnion]
    · have e : ∀ c : Fin 4, (((L m).map ⟨List.cons c, List.cons_injective⟩).filter
          (fun w => w.foldl st s = [])).card = H m (st s c).length := by
        intro c
        rw [Finset.filter_map, Finset.card_map, ← ih _ (rd_st s c hs)]
        rfl
      simp only [e]
      cases s with
      | nil => simp [st, H]
      | cons t r =>
        rw [Fin.sum_univ_four]
        fin_cases t <;> simp [st, H] <;> ring
    · intro c _ c' _ hcc
      rw [Function.onFun, Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      obtain ⟨⟨x, _, rfl⟩, _⟩ := h1
      obtain ⟨⟨y, _, hy⟩, _⟩ := h2
      exact hcc (List.cons.inj hy).1.symm

end OMA.A194724W

namespace OMA.A194724W

open PowerSeries OMA.S_oeis_a194724_c2

theorem hasSubst_R : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])

/-- S squares to R; this step follows the proof on main of the parent. -/
theorem S_sq : S ^ 2 = R := by
  rw [S, ← coe_substAlgHom hasSubst_R, ← map_pow, sq, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

theorem S_const : constantCoeff S = 1 := by
  have e : S - 1 = (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1) := by
    rw [S, ← coe_substAlgHom hasSubst_R, map_sub, map_one]
  have hc : constantCoeff (R - 1) = 0 := by simp [R]
  have h0 := constantCoeff_subst_eq_zero hc
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) (by simp)
  have h1 : constantCoeff (S - 1) = 0 := by rw [e]; exact h0
  rw [map_sub, map_one, sub_eq_zero] at h1
  exact h1

theorem exists_B : ∃ B : ℚ⟦X⟧, S = 1 - 6 * X * B ∧ B = 1 + 3 * X * B ^ 2 := by
  obtain ⟨Y, hY⟩ : X ∣ S - 1 := by
    rw [X_dvd_iff]; simp [S_const]
  have hS : S = 1 + X * Y := by rw [← hY]; ring
  have hk : 6 * C (1 / 6 : ℚ) = 1 := by
    rw [← map_ofNat C 6, ← map_mul]; norm_num
  refine ⟨-C (1 / 6 : ℚ) * Y, ?_, ?_⟩
  · linear_combination hS + (-X * Y) * hk
  · have h := S_sq
    rw [hS, R] at h
    have h2 : X * (2 * Y + X * Y ^ 2 + 12) = 0 := by linear_combination h
    have h3 : 2 * Y + X * Y ^ 2 + 12 = 0 := (mul_eq_zero.mp h2).resolve_left X_ne_zero
    linear_combination (-3 * C (1 / 6 : ℚ) ^ 2) * h3 +
      (C (1 / 6 : ℚ) * Y + 6 * C (1 / 6 : ℚ) + 1) * hk

noncomputable abbrev D := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

/-- The parent conjunct. The proof below is the proof on main of the parent, filed by
@mikkolaaks0 in PR 292477, with only its theorem line changed. -/
theorem parentPart : ∀ n : ℕ, 3 ≤ n →
    (n : ℚ) * a n + (-28 * (n : ℚ) + 18) * a (n - 1) + (192 * (n : ℚ) - 288) * a (n - 2) = 0:= by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have q : C 4 * D A - C 112 * D A * X + C 768 * D A * X ^ 2 - C 40 * A + C 384 * A * X =
      -C 36 + C 288 * X := by
    have h := ode S (1) (A * (2 - 32 * X) - (1 - 24 * X)) (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 2)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

theorem cnum4 (n : ℕ) (F : ℚ⟦X⟧) : coeff n (4 * F) = 4 * coeff n F := by
  rw [← map_ofNat C 4, coeff_C_mul]

theorem cnum3 (n : ℕ) (F : ℚ⟦X⟧) : coeff n (3 * F) = 3 * coeff n F := by
  rw [← map_ofNat C 3, coeff_C_mul]

theorem coeff_BW (B W : ℚ⟦X⟧) (hB : B = 1 + 3 * X * B ^ 2) (hW : W = 1 + X * (4 * (B * W))) :
    ∀ n d : ℕ, coeff n (B ^ d * W) = (H (2 * n + d) d : ℚ) := by
  have e : ∀ d : ℕ, B ^ (d + 1) * W = B ^ d * W + X * (3 * (B ^ (d + 2) * W)) := by
    intro d; linear_combination (B ^ d * W) * hB
  intro n
  induction n with
  | zero =>
    intro d
    induction d with
    | zero =>
      rw [pow_zero, one_mul, hW]; simp [H]
    | succ d ih =>
      rw [e, map_add, coeff_zero_X_mul, add_zero, ih]
      rw [show 2 * 0 + (d + 1) = d + 1 by ring, show 2 * 0 + d = d by ring, H,
        H_lt d (d + 2) (by omega)]
      simp
  | succ n ihn =>
    intro d
    induction d with
    | zero =>
      rw [pow_zero, one_mul, hW, map_add, coeff_succ_X_mul]
      have h1 := ihn 1
      rw [pow_one] at h1
      rw [show 2 * (n + 1) + 0 = (2 * n + 1) + 1 by ring, H]
      rw [cnum4, h1, coeff_one, if_neg (by omega)]; push_cast; ring
    | succ d ihd =>
      rw [e, map_add, coeff_succ_X_mul, ihd]
      have h2 := ihn (d + 2)
      rw [show 2 * n + (d + 2) = 2 * (n + 1) + d by ring] at h2
      rw [show 2 * (n + 1) + (d + 1) = (2 * (n + 1) + d) + 1 by ring, H]
      rw [cnum3, h2]; push_cast; ring

end OMA.A194724W

open PowerSeries OMA.S_oeis_a194724_c2 OMA.A194724W in
theorem OMA.solution : type_of% @OMA.S_oeis_a194724_c2.main := by
  obtain ⟨B, hSB, hB⟩ := exists_B
  set W := (1 - 4 * X * B)⁻¹ with hWdef
  have hW1 : (1 - 4 * X * B) * W = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have hW : W = 1 + X * (4 * (B * W)) := by linear_combination hW1
  have hG : (1 - 24 * X + S) * (2 - 32 * X : ℚ⟦X⟧)⁻¹ = 1 + X * (B * W) := by
    have h2 : (2 - 32 * X : ℚ⟦X⟧) * (2 - 32 * X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _
      (by rw [map_sub, map_ofNat, map_mul, constantCoeff_X]; norm_num)
    have key : (1 + X * (B * W)) * (2 - 32 * X) = 1 - 24 * X + S := by
      rw [hSB]
      linear_combination (8 * X * W) * hB -
        (-8 * X + 6 * X * B) * hW1
    rw [← key, mul_assoc, h2, mul_one]
  refine ⟨?_, parentPart⟩
  intro n
  cases n with
  | zero =>
    have hw : words 0 = {[]} := by
      ext w
      simp only [words, built_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hl, _⟩, _⟩; exact List.length_eq_zero_iff.mp hl
      · rintro rfl; simp
    rw [hw, Set.ncard_singleton, a, hG]
    simp
  | succ n =>
    have hw : words (n + 1) = List.cons 0 '' ↑((L (2 * n + 1)).filter (fun w => w.foldl st [0] = [])) := by
      ext w
      cases w with
      | nil => simp [words, built_iff]
      | cons c w =>
        simp only [words, built_iff, Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, mem_L,
          List.foldl_cons, List.length_cons, List.head?_cons, Option.some.injEq, List.cons.injEq,
          reduceCtorEq, false_or]
        constructor
        · rintro ⟨⟨hl, hr⟩, rfl⟩
          exact ⟨w, ⟨by omega, by simpa [st] using hr⟩, rfl, rfl⟩
        · rintro ⟨x, ⟨hl, hr⟩, rfl, rfl⟩
          exact ⟨⟨by omega, by simpa [st] using hr⟩, rfl⟩
    rw [hw, Set.ncard_image_of_injective _ List.cons_injective, Set.ncard_coe_finset,
      card_L (2 * n + 1) [0] trivial, a, hG]
    have h := coeff_BW B W hB hW n 1
    rw [pow_one] at h
    simp [coeff_succ_X_mul, h]
