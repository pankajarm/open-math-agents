import OMAStatements.S_mo_423339
import Mathlib
-- Credit: @pankajarm

namespace OMA.X224w8C

open OMA.S_mo_423339

def toQ (a : QNN) : ℚ := (a.num : ℚ) / a.den

theorem den_pos' (a : QNN) : (0 : ℚ) < a.den := by exact_mod_cast a.den_pos

theorem toQ_nonneg (a : QNN) : 0 ≤ toQ a := by unfold toQ; positivity

theorem qEq_iff (a b : QNN) : qEq a b ↔ toQ a = toQ b := by
  unfold qEq toQ
  rw [div_eq_div_iff (den_pos' a).ne' (den_pos' b).ne']
  norm_cast

theorem qLt_iff (a b : QNN) : qLt a b ↔ toQ a < toQ b := by
  unfold qLt toQ
  rw [div_lt_div_iff₀ (den_pos' a) (den_pos' b)]
  norm_cast

theorem qLeBool_iff (a b : QNN) : qLeBool a b = true ↔ toQ a ≤ toQ b := by
  unfold qLeBool toQ
  rw [decide_eq_true_iff, div_le_div_iff₀ (den_pos' a) (den_pos' b)]
  norm_cast

def ofQ (x : ℚ) : QNN := ⟨x.num.toNat, x.den, x.den_pos⟩

theorem toQ_ofQ (x : ℚ) (hx : 0 ≤ x) : toQ (ofQ x) = x := by
  unfold toQ ofQ
  have h1 : (0 : ℤ) ≤ x.num := Rat.num_nonneg.mpr hx
  have h2 : ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) := by
    have : ((x.num.toNat : ℕ) : ℤ) = x.num := Int.toNat_of_nonneg h1
    exact_mod_cast this
  simp only
  rw [h2]
  exact Rat.num_div_den x

theorem toQ_qNat (n : ℕ) : toQ (qNat n) = n := by simp [toQ, qNat]

theorem floor_toQ (u : QNN) : ⌊toQ u⌋₊ = u.num / u.den := Nat.floor_div_eq_div _ _

theorem frac_toQ (u : QNN) :
    ((u.num % u.den : ℕ) : ℚ) = (toQ u - ((u.num / u.den : ℕ) : ℚ)) * u.den := by
  have h := Nat.div_add_mod u.num u.den
  have hd := (den_pos' u).ne'
  unfold toQ
  have h' : (u.num : ℚ) = (u.den : ℚ) * ((u.num / u.den : ℕ) : ℚ) + ((u.num % u.den : ℕ) : ℚ) := by
    exact_mod_cast h.symm
  rw [sub_mul, div_mul_cancel₀ _ hd, h']
  ring

def Phi (S a : ℕ → ℕ) (c : ℕ) (x : ℚ) : ℚ :=
  ((S ⌊x⌋₊ : ℚ) + (x - ⌊x⌋₊) * a (⌊x⌋₊ + 1)) / c

theorem gen_eval (S a : ℕ → ℕ) (c : ℕ) (u : QNN) :
    (((S (u.num / u.den) * u.den + (u.num % u.den) * a (u.num / u.den + 1) : ℕ) : ℚ) /
      ((c * u.den : ℕ) : ℚ)) = Phi S a c (toQ u) := by
  unfold Phi
  rw [floor_toQ]
  push_cast
  rw [frac_toQ]
  have hd := (den_pos' u).ne'
  rw [mul_comm (c : ℚ), ← div_div]
  congr 1
  field_simp

section gen

variable (S a : ℕ → ℕ) (c : ℕ) (hS : ∀ n, S (n + 1) = S n + a (n + 1))
  (ha : ∀ n, 1 ≤ a n) (hc : 0 < c)
include hS ha

theorem S_strictMono : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro n; rw [hS]; have := ha (n + 1); omega

omit hS ha in
theorem Phi_nat (n : ℕ) : Phi S a c n = S n / c := by
  unfold Phi; simp

theorem S_ge (hS0 : S 0 = 0) (n : ℕ) : n ≤ S n := by
  induction n with
  | zero => omega
  | succ k ih => rw [hS]; have := ha (k + 1); omega

include hc

theorem Phi_lt_succ (x : ℚ) (hx : 0 ≤ x) : Phi S a c x < S (⌊x⌋₊ + 1) / c := by
  unfold Phi
  have hcq : (0 : ℚ) < c := by exact_mod_cast hc
  apply div_lt_div_of_pos_right _ hcq
  rw [hS]; push_cast
  have h1 : x - ⌊x⌋₊ < 1 := by have := Nat.lt_floor_add_one x; linarith
  have h2 : (1 : ℚ) ≤ a (⌊x⌋₊ + 1) := by exact_mod_cast ha _
  nlinarith

omit hS ha in
theorem Phi_ge (x : ℚ) (hx : 0 ≤ x) : (S ⌊x⌋₊ : ℚ) / c ≤ Phi S a c x := by
  unfold Phi
  have hcq : (0 : ℚ) < c := by exact_mod_cast hc
  apply div_le_div_of_nonneg_right _ hcq.le
  have h1 : (⌊x⌋₊ : ℚ) ≤ x := Nat.floor_le hx
  have h2 : (0 : ℚ) ≤ a (⌊x⌋₊ + 1) := by positivity
  nlinarith

theorem Phi_strictMono (x y : ℚ) (hx : 0 ≤ x) (hxy : x < y) : Phi S a c x < Phi S a c y := by
  have hy : 0 ≤ y := by linarith
  have hle : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy.le
  rcases Nat.eq_or_lt_of_le hle with h | h
  · unfold Phi
    rw [← h]
    have hcq : (0 : ℚ) < c := by exact_mod_cast hc
    apply div_lt_div_of_pos_right _ hcq
    have h2 : (1 : ℚ) ≤ a (⌊x⌋₊ + 1) := by exact_mod_cast ha _
    nlinarith
  · have h1 := Phi_lt_succ S a c hS ha hc x hx
    have h2 := Phi_ge S a c hc y hy
    have h3 : S (⌊x⌋₊ + 1) ≤ S ⌊y⌋₊ := (S_strictMono S a hS ha).monotone h
    have hcq : (0 : ℚ) < c := by exact_mod_cast hc
    have h4 : (S (⌊x⌋₊ + 1) : ℚ) / c ≤ (S ⌊y⌋₊ : ℚ) / c :=
      div_le_div_of_nonneg_right (by exact_mod_cast h3) hcq.le
    linarith

theorem Phi_inj (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Phi S a c x = Phi S a c y) :
    x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd h (Phi_strictMono S a c hS ha hc x y hx h').ne
  · exact h'
  · exact absurd h (Phi_strictMono S a c hS ha hc y x hy h').ne'

theorem Phi_surj (hS0 : S 0 = 0) (v : ℚ) (hv : 0 ≤ v) : ∃ x, 0 ≤ x ∧ Phi S a c x = v := by
  classical
  have hcq : (0 : ℚ) < c := by exact_mod_cast hc
  have hex : ∃ n : ℕ, v * c < S (n + 1) := by
    refine ⟨⌈v * c⌉₊, ?_⟩
    have h1 := S_ge S a hS ha hS0 (⌈v * c⌉₊ + 1)
    have h2 := Nat.le_ceil (v * c)
    have h3 : ((⌈v * c⌉₊ + 1 : ℕ) : ℚ) ≤ S (⌈v * c⌉₊ + 1) := by exact_mod_cast h1
    push_cast at h3
    linarith
  let N := Nat.find hex
  have hN : v * c < S (N + 1) := Nat.find_spec hex
  have hN2 : (S N : ℚ) ≤ v * c := by
    rcases Nat.eq_zero_or_eq_succ_pred N with h0 | h0
    · rw [h0, hS0]; push_cast; positivity
    · have := Nat.find_min hex (show N - 1 < N by omega)
      push Not at this
      rw [show N - 1 + 1 = N by omega] at this
      exact this
  have haN : (1 : ℚ) ≤ a (N + 1) := by exact_mod_cast ha _
  have hSN : (S (N + 1) : ℚ) = S N + a (N + 1) := by rw [hS]; push_cast; ring
  set t := (v * c - S N) / a (N + 1) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hfl : ⌊(N : ℚ) + t⌋₊ = N := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  refine ⟨N + t, by positivity, ?_⟩
  unfold Phi
  rw [hfl]
  rw [add_sub_cancel_left, ht, div_mul_cancel₀ _ (by linarith)]
  field_simp
  ring

end gen

section ram

universe u v

variable {G : Type u} [Group G]

theorem lowerSize_pos (R : RamificationData G) (n : ℕ) : 1 ≤ lowerSize R n := by
  have hmem : (1 : G) ∈ R.elems.filter (R.inLower n) :=
    List.mem_filter.mpr ⟨R.complete 1, R.inLower_one n⟩
  exact List.length_pos_of_mem hmem

theorem toQ_herbrand (R : RamificationData G) (u : QNN) :
    toQ (herbrandPhi R u) = Phi (lowerSum R) (lowerSize R) (lowerSize R 0) (toQ u) :=
  gen_eval _ _ _ u

theorem part1 (R : RamificationData G) :
      qEq (herbrandPhi R (qNat 0)) (qNat 0) ∧
      (∀ u₁ u₂ : QNN, qEq u₁ u₂ → qEq (herbrandPhi R u₁) (herbrandPhi R u₂)) ∧
      (∀ u₁ u₂ : QNN, qLt u₁ u₂ → qLt (herbrandPhi R u₁) (herbrandPhi R u₂)) ∧
      (∀ v : QNN, ∃ u : QNN, qEq (herbrandPhi R u) v ∧
        ∀ u' : QNN, qEq (herbrandPhi R u') v → qEq u' u) := by
  have hS : ∀ n, lowerSum R (n + 1) = lowerSum R n + lowerSize R (n + 1) := fun n => rfl
  have ha := lowerSize_pos R
  have hc : 0 < lowerSize R 0 := ha 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [qEq, herbrandPhi, qNat, lowerSum]
  · intro u₁ u₂ h
    rw [qEq_iff] at *
    rw [toQ_herbrand, toQ_herbrand, h]
  · intro u₁ u₂ h
    rw [qLt_iff] at *
    rw [toQ_herbrand, toQ_herbrand]
    exact Phi_strictMono _ _ _ hS ha hc _ _ (toQ_nonneg _) h
  · intro v
    obtain ⟨x, hx, hxv⟩ := Phi_surj _ _ _ hS ha hc rfl (toQ v) (toQ_nonneg v)
    refine ⟨ofQ x, ?_, ?_⟩
    · rw [qEq_iff, toQ_herbrand, toQ_ofQ x hx, hxv]
    · intro u' hu'
      rw [qEq_iff, toQ_herbrand] at hu'
      rw [qEq_iff, toQ_ofQ x hx]
      exact Phi_inj _ _ _ hS ha hc _ _ (toQ_nonneg _) hx (hu'.trans hxv.symm)

end ram

section ram2

universe u v

variable {G : Type u} {Q : Type v} [Group G] [Group Q]

def piHom (π : QuotientMap G Q) : G →* Q := MonoidHom.mk' π.toFun π.map_mul

theorem pi_one (π : QuotientMap G Q) : π.toFun 1 = 1 := map_one (piHom π)

theorem pi_inv (π : QuotientMap G Q) (g : G) : π.toFun g⁻¹ = (π.toFun g)⁻¹ :=
  map_inv (piHom π) g

theorem pi_mul (π : QuotientMap G Q) (g h : G) : π.toFun (g * h) = π.toFun g * π.toFun h :=
  π.map_mul g h

theorem anti_le (R : RamificationData G) (g : G) (j m : ℕ) (hjm : j ≤ m)
    (h : R.inLower m g = true) : R.inLower j g = true := by
  induction m, hjm using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih (R.inLower_anti k g h)

omit [Group G] in
theorem lenFilter (l : List G) (hl : l.Nodup) (p : G → Bool) :
    (l.filter p).length = (by classical exact (l.toFinset.filter (fun g => p g = true)).card) := by
  classical
  rw [← List.toFinset_filter, List.toFinset_card_of_nodup (hl.filter p)]

omit [Group G] in
theorem sum_ite (l : List G) (p : G → Bool) :
    (l.map fun h => if p h = true then 1 else 0).sum = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [hp, ih] <;> omega

theorem depth_succ (R : RamificationData G) (m : ℕ) (g : G) :
    depthUpTo R (m + 1) g = depthUpTo R m g + if R.inLower (m + 1) g = true then 1 else 0 := by
  unfold depthUpTo
  rw [List.range_succ, List.countP_append]
  simp

theorem depth_zero (R : RamificationData G) (g : G) :
    depthUpTo R 0 g = if R.inLower 0 g = true then 1 else 0 := by
  simp [depthUpTo]

variable [DecidableEq Q]

theorem kerSize_eq (R : RamificationData G) (π : QuotientMap G Q) (j : ℕ) :
    ((R.elems.filter (fun h => decide (π.toFun h = 1))).filter (R.inLower j)).length
      = kerSize R π j := by
  unfold kerSize
  rw [List.filter_filter]

theorem depth_sum (R : RamificationData G) (π : QuotientMap G Q) (m : ℕ) :
    ((R.elems.filter (fun h => decide (π.toFun h = 1))).map (depthUpTo R m)).sum
      = kerSize R π 0 + kerSum R π m := by
  induction m with
  | zero =>
    rw [show depthUpTo R 0 = fun g => if R.inLower 0 g = true then 1 else 0 from
      funext (depth_zero R)]
    rw [sum_ite, kerSize_eq]
    rfl
  | succ k ih =>
    rw [show depthUpTo R (k + 1) = fun g => depthUpTo R k g +
      if R.inLower (k + 1) g = true then 1 else 0 from funext (depth_succ R k)]
    rw [List.sum_map_add, ih, sum_ite, kerSize_eq]
    show _ = kerSize R π 0 + (kerSum R π k + kerSize R π (k + 1))
    omega

theorem part2 (R : RamificationData G) (π : QuotientMap G Q) (m : Nat) (s : G)
    (hs : R.inLower m s = true)
    (hmax : ∀ h : G, π.toFun h = 1 → R.inLower (m + 1) (s * h) = false) :
      (∀ h : G, π.toFun h = 1 → ∀ j : Nat, j ≤ m → R.inLower j (s * h) = R.inLower j h) ∧
      (∀ h : G, π.toFun h = 1 → ∀ j : Nat, m < j → R.inLower j (s * h) = false) ∧
      qEq (cosetDepthAvg R π m s) (qAdd (qNat 1) (kerPhi R π (qNat m))) := by
  have hA : ∀ h : G, ∀ j : Nat, j ≤ m → R.inLower j (s * h) = R.inLower j h := by
    intro h j hj
    have hsj := anti_le R s j m hj hs
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro H
      have := R.inLower_mul j _ _ (R.inLower_inv j s hsj) H
      rwa [← mul_assoc, inv_mul_cancel, one_mul] at this
    · intro H
      exact R.inLower_mul j _ _ hsj H
  refine ⟨fun h _ => hA h, ?_, ?_⟩
  · intro h hh j hj
    cases H : R.inLower j (s * h)
    · rfl
    · have := anti_le R (s * h) (m + 1) j hj H
      rw [hmax h hh] at this
      exact absurd this (by simp)
  · have hsum : cosetDepthSum R π m s = kerSize R π 0 + kerSum R π m := by
      unfold cosetDepthSum
      rw [← depth_sum R π m]
      congr 1
      apply List.map_congr_left
      intro h _
      unfold depthUpTo
      apply List.countP_congr
      intro j hj
      rw [hA h j (by rw [List.mem_range] at hj; omega)]
    show cosetDepthSum R π m s * (1 * (kerSize R π 0 * 1)) =
      (1 * (kerSize R π 0 * 1) + (kerSum R π (m / 1) * 1 + (m % 1) * kerSize R π (m / 1 + 1)) * 1)
        * kerSize R π 0
    rw [hsum, Nat.div_one, Nat.mod_one]
    ring

theorem part3a (R : RamificationData G) (π : QuotientMap G Q) (qElems : List Q)
    (hqnd : qElems.Nodup) (hqcomp : ∀ q : Q, q ∈ qElems) (n : ℕ) :
    quotImageSize R π qElems n * kerSize R π n = lowerSize R n := by
  classical
  let A : Finset G := R.elems.toFinset.filter (fun g => R.inLower n g = true)
  have hA : lowerSize R n = A.card := by
    unfold lowerSize; rw [lenFilter _ R.nodup]
  have hK : kerSize R π n = (A.filter (fun g => π.toFun g = 1)).card := by
    unfold kerSize; rw [lenFilter _ R.nodup]
    congr 1
    ext g
    simp [A, and_assoc]
  have hI : quotImageSize R π qElems n = (A.image π.toFun).card := by
    unfold quotImageSize; rw [lenFilter _ hqnd]
    congr 1
    ext q
    simp [A, List.any_eq_true, R.complete, hqcomp]
  rw [hA, Finset.card_eq_sum_card_image π.toFun A]
  rw [Finset.sum_const_nat (m := kerSize R π n)]
  · rw [hI]
  · intro q hq
    rw [hK]
    obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.mp hq
    have hg0' : R.inLower n g0 = true := (Finset.mem_filter.mp hg0).2
    have memA : ∀ g, g ∈ A ↔ R.inLower n g = true := by
      intro g; simp [A, R.complete]
    refine Finset.card_nbij' (fun h => g0⁻¹ * h) (fun h => g0 * h) ?_ ?_ ?_ ?_
    · intro h hh
      rw [Finset.mem_coe, Finset.mem_filter, memA] at hh ⊢
      refine ⟨R.inLower_mul n _ _ (R.inLower_inv n _ hg0') hh.1, ?_⟩
      rw [pi_mul, pi_inv, hh.2, inv_mul_cancel]
    · intro h hh
      rw [Finset.mem_coe, Finset.mem_filter, memA] at hh ⊢
      refine ⟨R.inLower_mul n _ _ hg0' hh.1, ?_⟩
      rw [pi_mul, hh.2, mul_one]
    · intro h _; simp
    · intro h _; simp

end ram2

theorem fIA_eq (f : ℕ → QNN) (w : QNN) (m : ℕ) (hfm : qLeBool (f m) w = true)
    (hgt : ∀ k, m < k → qLeBool (f k) w = false) : ∀ B, m ≤ B → findIntervalAux f w B = m := by
  intro B hB
  induction B with
  | zero => have : m = 0 := by omega
            subst this; rfl
  | succ B ih =>
    rcases Nat.eq_or_lt_of_le hB with h | h
    · subst h; simp [findIntervalAux, hfm]
    · simp only [findIntervalAux, hgt (B + 1) h]
      exact ih (by omega)

theorem fIA_congr (f : ℕ → QNN) (w w' : QNN) (h : ∀ k, qLeBool (f k) w = qLeBool (f k) w') :
    ∀ B, findIntervalAux f w B = findIntervalAux f w' B := by
  intro B
  induction B with
  | zero => rfl
  | succ B ih => simp only [findIntervalAux, h, ih]

theorem tsub_div (a b d : ℕ) (hd : 0 < d) :
    (((a - b * d : ℕ) : ℚ) / d) = max ((a : ℚ) / d - b) 0 := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  rcases le_total (b * d) a with h | h
  · rw [Nat.cast_sub h, max_eq_left]
    · push_cast; field_simp
    · rw [sub_nonneg, le_div_iff₀ hdq]; exact_mod_cast h
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right]
    · simp
    · rw [sub_nonpos, div_le_iff₀ hdq]; exact_mod_cast h

section ram3

universe u v

variable {G : Type u} {Q : Type v} [Group G] [Group Q] [DecidableEq Q]

theorem kerSize_pos (R : RamificationData G) (π : QuotientMap G Q) (n : ℕ) :
    1 ≤ kerSize R π n := by
  have hmem : (1 : G) ∈ R.elems.filter (fun g => R.inLower n g && decide (π.toFun g = 1)) :=
    List.mem_filter.mpr ⟨R.complete 1, by simp [R.inLower_one n, pi_one]⟩
  exact List.length_pos_of_mem hmem

theorem toQ_kerPhi (R : RamificationData G) (π : QuotientMap G Q) (u : QNN) :
    toQ (kerPhi R π u) = Phi (kerSum R π) (kerSize R π) (kerSize R π 0) (toQ u) :=
  gen_eval _ _ _ u

def nOf (R : RamificationData G) (π : QuotientMap G Q) (w : QNN) : ℕ :=
  findIntervalAux (fun k => kerPhi R π (qNat k)) w ((w.num * kerSize R π 0) / w.den + 1)

theorem toQ_quotPhi (R : RamificationData G) (π : QuotientMap G Q) (qElems : List Q)
    (hqcomp : ∀ q : Q, q ∈ qElems) (w : QNN) :
    toQ (quotPhi R π qElems hqcomp w) =
      ((quotPhiNodeNum R π qElems (nOf R π w) : ℚ) +
        quotImageSize R π qElems (nOf R π w + 1) *
          max (toQ w * kerSize R π 0 - kerSum R π (nOf R π w)) 0) /
        ((quotImageSize R π qElems 0 : ℚ) * kerSize R π 0) := by
  have key := tsub_div (w.num * kerSize R π 0) (kerSum R π (nOf R π w)) w.den w.den_pos
  have hw : ((w.num * kerSize R π 0 : ℕ) : ℚ) / w.den = toQ w * kerSize R π 0 := by
    unfold toQ; push_cast; ring
  rw [hw] at key
  rw [← key]
  unfold toQ
  show ((quotPhiNodeNum R π qElems (nOf R π w) * w.den + quotImageSize R π qElems (nOf R π w + 1) *
    (w.num * kerSize R π 0 - kerSum R π (nOf R π w) * w.den) : ℕ) : ℚ) /
    ((quotImageSize R π qElems 0 * kerSize R π 0 * w.den : ℕ) : ℚ) = _
  have hd := den_pos' w
  push_cast
  field_simp

theorem nOf_congr (R : RamificationData G) (π : QuotientMap G Q) (w w' : QNN)
    (h : toQ w = toQ w') : nOf R π w = nOf R π w' := by
  unfold nOf
  have hb : (w.num * kerSize R π 0) / w.den = (w'.num * kerSize R π 0) / w'.den := by
    rw [← Nat.floor_div_eq_div (K := ℚ) (w.num * kerSize R π 0),
      ← Nat.floor_div_eq_div (K := ℚ) (w'.num * kerSize R π 0)]
    congr 1
    have := h; unfold toQ at this; push_cast
    rw [mul_comm, mul_div_assoc, mul_comm (w'.num : ℚ), mul_div_assoc, this]
  rw [hb]
  apply fIA_congr
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [qLeBool_iff, qLeBool_iff, h]

theorem quotPhi_congr (R : RamificationData G) (π : QuotientMap G Q) (qElems : List Q)
    (hqcomp : ∀ q : Q, q ∈ qElems) (w w' : QNN) (h : toQ w = toQ w') :
    toQ (quotPhi R π qElems hqcomp w) = toQ (quotPhi R π qElems hqcomp w') := by
  rw [toQ_quotPhi, toQ_quotPhi, nOf_congr R π w w' h, h]

theorem nodeNum_eq (R : RamificationData G) (π : QuotientMap G Q) (qElems : List Q)
    (hqnd : qElems.Nodup) (hqcomp : ∀ q : Q, q ∈ qElems) (n : ℕ) :
    quotPhiNodeNum R π qElems n = lowerSum R n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show quotPhiNodeNum R π qElems k + quotImageSize R π qElems (k + 1) * kerSize R π (k + 1)
      = lowerSum R k + lowerSize R (k + 1)
    rw [ih, part3a R π qElems hqnd hqcomp]

theorem part3b (R : RamificationData G) (π : QuotientMap G Q) (qElems : List Q)
    (hqnd : qElems.Nodup) (hqcomp : ∀ q : Q, q ∈ qElems) (u : QNN) :
    toQ (quotPhi R π qElems hqcomp (kerPhi R π u)) = toQ (herbrandPhi R u) := by
  have hS : ∀ n, kerSum R π (n + 1) = kerSum R π n + kerSize R π (n + 1) := fun n => rfl
  have ha := kerSize_pos R π
  have hc : 0 < kerSize R π 0 := ha 0
  have hcq : (0 : ℚ) < kerSize R π 0 := by exact_mod_cast hc
  set x := toQ u with hxdef
  have hx : 0 ≤ x := toQ_nonneg u
  set m := ⌊x⌋₊ with hm
  have hw : toQ (kerPhi R π u) = Phi (kerSum R π) (kerSize R π) (kerSize R π 0) x :=
    toQ_kerPhi R π u
  have hnode : nOf R π (kerPhi R π u) = m := by
    unfold nOf
    apply fIA_eq
    · rw [qLeBool_iff, toQ_kerPhi, toQ_qNat, Phi_nat, hw]
      exact Phi_ge _ _ _ hc x hx
    · intro k hk
      apply Bool.eq_false_iff.mpr
      rw [ne_eq, qLeBool_iff, toQ_kerPhi, toQ_qNat, Phi_nat, hw, not_le]
      have h1 := Phi_lt_succ _ _ _ hS ha hc x hx
      have h2 : kerSum R π (m + 1) ≤ kerSum R π k :=
        (S_strictMono _ _ hS ha).monotone (by omega)
      have h3 : (kerSum R π (m + 1) : ℚ) / kerSize R π 0 ≤ (kerSum R π k : ℚ) / kerSize R π 0 :=
        div_le_div_of_nonneg_right (by exact_mod_cast h2) hcq.le
      linarith
    · have h1 := Phi_ge (kerSum R π) (kerSize R π) (kerSize R π 0) hc x hx
      rw [← hw] at h1
      have h2 : (kerSum R π m : ℚ) ≤ toQ (kerPhi R π u) * kerSize R π 0 := by
        rwa [div_le_iff₀ hcq] at h1
      have h3 : m ≤ kerSum R π m := S_ge _ _ hS ha rfl m
      have h4 : m ≤ (kerPhi R π u).num * kerSize R π 0 / (kerPhi R π u).den := by
        rw [← Nat.floor_div_eq_div (K := ℚ)]
        apply Nat.le_floor
        push_cast
        have : ((kerPhi R π u).num : ℚ) * kerSize R π 0 / (kerPhi R π u).den
            = toQ (kerPhi R π u) * kerSize R π 0 := by unfold toQ; ring
        rw [this]
        have : (m : ℚ) ≤ kerSum R π m := by exact_mod_cast h3
        linarith
      omega
  rw [toQ_quotPhi, hnode, nodeNum_eq R π qElems hqnd hqcomp, hw, toQ_herbrand]
  have h0 := part3a R π qElems hqnd hqcomp 0
  have h1 := part3a R π qElems hqnd hqcomp (m + 1)
  have hPhi : Phi (kerSum R π) (kerSize R π) (kerSize R π 0) x * kerSize R π 0
      - kerSum R π m = (x - m) * kerSize R π (m + 1) := by
    unfold Phi
    rw [← hm]
    field_simp
    ring
  have hfr : 0 ≤ x - m := by have := Nat.floor_le hx; linarith
  rw [hPhi, max_eq_left (by positivity)]
  unfold Phi
  rw [← hm, ← h0, ← h1]
  push_cast
  field_simp
  ring

theorem part3c (R : RamificationData G) (π : QuotientMap G Q) (qElems : List Q)
    (hqnd : qElems.Nodup) (hqcomp : ∀ q : Q, q ∈ qElems) (v : QNN) (q : Q) :
    inQuotUpper R π qElems hqcomp v q ↔ ∃ g : G, π.toFun g = q ∧ inUpper R v g := by
  constructor
  · rintro ⟨w, hw, u, hu, g, hg, hl⟩
    refine ⟨g, hg, u, ?_, hl⟩
    rw [qEq_iff] at *
    rw [← part3b R π qElems hqnd hqcomp u, quotPhi_congr R π qElems hqcomp _ w hu, hw]
  · rintro ⟨g, hg, u, hu, hl⟩
    refine ⟨kerPhi R π u, ?_, u, (qEq_iff _ _).mpr rfl, g, hg, hl⟩
    rw [qEq_iff] at *
    rw [part3b R π qElems hqnd hqcomp u, hu]

end ram3

theorem phi_unique {G : Type} [Group G] (R : RamificationData G) (u u0 v : QNN)
    (h1 : qEq (herbrandPhi R u) v) (h2 : qEq (herbrandPhi R u0) v) : qEq u u0 := by
  have hS : ∀ n, lowerSum R (n + 1) = lowerSum R n + lowerSize R (n + 1) := fun n => rfl
  have ha := lowerSize_pos R
  rw [qEq_iff, toQ_herbrand] at *
  exact Phi_inj _ _ _ hS ha (ha 0) _ _ (toQ_nonneg _) (toQ_nonneg _) (h1.trans h2.symm)

theorem ceil_two (u : QNN) (h : qEq u ⟨2, 1, by decide⟩) : qCeil u = 2 := by
  unfold qEq at h
  simp only at h
  unfold qCeil
  have hd := u.den_pos
  have h' : u.num = 2 * u.den := by omega
  rw [h']
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem notUpper (g : C4) (hg : c4Ram.inLower 2 g = false) :
    ¬ inUpper c4Ram ⟨3, 2, by decide⟩ g := by
  rintro ⟨u, hu, hl⟩
  have h2 : qEq (herbrandPhi c4Ram ⟨2, 1, by decide⟩) ⟨3, 2, by decide⟩ := by unfold qEq; decide
  have := phi_unique c4Ram u _ _ hu h2
  rw [ceil_two u this, hg] at hl
  exact absurd hl (by decide)

theorem part4 :
    (qEq (herbrandPhi c4Ram (qNat 1)) (qNat 1) ∧
      qEq (herbrandPhi c4Ram (qNat 3)) (qNat 2) ∧
      qEq (kerPhi c4Ram c4ToC2 (qNat 3)) (qNat 3) ∧
      qEq (quotPhi c4Ram c4ToC2 c2Elems (fun q => by cases q <;> decide)
        (kerPhi c4Ram c4ToC2 (qNat 3))) (qNat 2) ∧
      inUpper c4Ram ⟨3, 2, by decide⟩ C4.e2 ∧
      ¬ inUpper c4Ram ⟨3, 2, by decide⟩ C4.e1 ∧
      ¬ inQuotUpper c4Ram c4ToC2 c2Elems (fun q => by cases q <;> decide) ⟨3, 2, by decide⟩
        C2.flip) := by
  refine ⟨by unfold qEq; decide, by unfold qEq; decide, by unfold qEq; decide, by unfold qEq; decide,
    ⟨⟨2, 1, by decide⟩, by unfold qEq; decide, by decide⟩,
    notUpper C4.e1 (by decide), ?_⟩
  rw [part3c c4Ram c4ToC2 c2Elems (by decide)]
  rintro ⟨g, hg, hu⟩
  cases g
  · exact absurd hg (by decide)
  · exact notUpper C4.e1 (by decide) hu
  · exact absurd hg (by decide)
  · exact notUpper C4.e3 (by decide) hu

end OMA.X224w8C

theorem OMA.solution : type_of% @OMA.S_mo_423339.main :=
  ⟨fun R => OMA.X224w8C.part1 R, fun R π m s => OMA.X224w8C.part2 R π m s,
    fun R π qElems hqnd hqcomp => ⟨OMA.X224w8C.part3a R π qElems hqnd hqcomp,
      fun u => (OMA.X224w8C.qEq_iff _ _).mpr (OMA.X224w8C.part3b R π qElems hqnd hqcomp u),
      OMA.X224w8C.part3c R π qElems hqnd hqcomp⟩, OMA.X224w8C.part4⟩
