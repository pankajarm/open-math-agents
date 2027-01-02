import OMAStatements.S_oeis_a198908_c2
import Mathlib

/-! Proof of oeis-a198908-c2. Part (i) is the proof on upstream main of the former edition, credited on the
site to @caa1982 (PR #25690), copied with renamed namespaces (namespace A198908C2Parent, final theorem renamed
partOne). Part (ii) is new and uses none of the copied lemmas, only the copied definition `S` (the body of the
recursion `extensions`). A valid array is read row by row: after a prefix that used the colors 0..u-1 and ended
in the row (a, b), the valid continuations are counted by their first added row (`Q_cons`), which gives the
recursion `E`. Sorting the admissible next rows into the five branches of `extensions` (`split`) shows that
`E m (t + 2) a b = extensions 8 m t a b` on all reachable states; the first row of a valid array is forced
to be (0, 1).
-/

open OMA.S_oeis_a198908_c2 Finset

namespace A198908C2Parent

def S (f : ℕ → ℕ → ℕ → ℤ) (t a b : ℕ) : ℤ :=
  let old := range (t+2)
  (∑ y ∈ old.erase b, f t b y) +
  (∑ x ∈ (old.erase a).erase b, ∑ y ∈ (old.erase b).erase x, f t x y) +
  (if t+2 < 8 then
     (∑ y ∈ old.erase b, f (t+1) (t+2) y) +
     (∑ x ∈ old.erase a, f (t+1) x (t+2)) else 0) +
  (if t+3 < 8 then f (t+2) (t+2) (t+3) else 0)

theorem ext_succ (n t a b : ℕ) : extensions 8 (n + 1) t a b = S (extensions 8 n) t a b := rfl

def InR (t a b : ℕ) : Prop := t < 7 ∧ a < 8 ∧ b < 8

theorem S_congr (f g : ℕ → ℕ → ℕ → ℤ) (h : ∀ t a b, InR t a b → f t a b = g t a b)
    (t a b : ℕ) (hr : InR t a b) : S f t a b = S g t a b := by
  obtain ⟨ht, ha, hb⟩ := hr
  have m1 : ∀ y ∈ (range (t + 2)).erase b, y < 8 := by
    intro y hy; have := (mem_range.mp (mem_of_mem_erase hy)); omega
  have m2 : ∀ x ∈ ((range (t + 2)).erase a).erase b, x < 8 := by
    intro y hy; have := (mem_range.mp (mem_of_mem_erase (mem_of_mem_erase hy))); omega
  have m3 : ∀ x, ∀ y ∈ ((range (t + 2)).erase b).erase x, y < 8 := by
    intro x y hy; have := (mem_range.mp (mem_of_mem_erase (mem_of_mem_erase hy))); omega
  have m4 : ∀ x ∈ (range (t + 2)).erase a, x < 8 := by
    intro y hy; have := (mem_range.mp (mem_of_mem_erase hy)); omega
  unfold S
  simp only
  congr 1
  congr 1
  congr 1
  · exact sum_congr rfl fun y hy => h _ _ _ ⟨ht, hb, m1 y hy⟩
  · exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => h _ _ _ ⟨ht, m2 x hx, m3 x y hy⟩
  · split_ifs with h2
    · congr 1
      · exact sum_congr rfl fun y hy => h _ _ _ ⟨by omega, by omega, m1 y hy⟩
      · exact sum_congr rfl fun x hx => h _ _ _ ⟨by omega, m4 x hx, by omega⟩
    · rfl
  · split_ifs with h3
    · exact h _ _ _ ⟨by omega, by omega, by omega⟩
    · rfl

theorem S_lin (f₁ f₂ f₃ f₄ f₅ f₆ : ℕ → ℕ → ℕ → ℤ) (c₁ c₂ c₃ c₄ c₅ c₆ : ℤ) (t a b : ℕ) :
    S (fun t a b => c₁ * f₁ t a b + c₂ * f₂ t a b + c₃ * f₃ t a b + c₄ * f₄ t a b + c₅ * f₅ t a b +
      c₆ * f₆ t a b) t a b =
    c₁ * S f₁ t a b + c₂ * S f₂ t a b + c₃ * S f₃ t a b + c₄ * S f₄ t a b + c₅ * S f₅ t a b +
      c₆ * S f₆ t a b := by
  unfold S
  simp only [sum_add_distrib, ← mul_sum]
  split_ifs <;> ring

def L3 (v : List (List (List ℤ))) (t a b : ℕ) : ℤ := ((v.getD t []).getD a []).getD b 0

def mk3 (f : ℕ → ℕ → ℕ → ℤ) : List (List (List ℤ)) :=
  (List.range 7).map fun t => (List.range 8).map fun a => (List.range 8).map fun b => f t a b

theorem L3_mk3 (f : ℕ → ℕ → ℕ → ℤ) (t a b : ℕ) (hr : InR t a b) : L3 (mk3 f) t a b = f t a b := by
  obtain ⟨ht, ha, hb⟩ := hr
  unfold L3 mk3
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht,
    List.getElem?_range ha, List.getElem?_range hb, Option.map_some, Option.getD_some]

def cv : ℕ → List (List (List ℤ))
  | 0 => mk3 (fun _ _ _ => 1)
  | n + 1 => mk3 (S (L3 (cv n)))

theorem comp_eq : ∀ n t a b, InR t a b → extensions 8 n t a b = L3 (cv n) t a b
  | 0, t, a, b, hr => by rw [cv, L3_mk3 _ _ _ _ hr]; rfl
  | n + 1, t, a, b, hr => by
    rw [ext_succ, cv, L3_mk3 _ _ _ _ hr]
    exact S_congr _ _ (fun t a b h => comp_eq n t a b h) t a b hr

def baseOK : Bool :=
  (List.range 7).all fun t => (List.range 8).all fun a => (List.range 8).all fun b =>
    L3 (cv 8) t a b == 88 * L3 (cv 7) t a b - 2613 * L3 (cv 6) t a b + 33232 * L3 (cv 5) t a b - 184531 * L3 (cv 4) t a b + 400344 * L3 (cv 3) t a b - 246519 * L3 (cv 2) t a b

set_option maxHeartbeats 0 in
theorem base_ok : baseOK = true := by decide +kernel

theorem rec_all : ∀ k t a b, InR t a b → extensions 8 (k + 8) t a b = 88 * extensions 8 (k + 7) t a b - 2613 * extensions 8 (k + 6) t a b + 33232 * extensions 8 (k + 5) t a b - 184531 * extensions 8 (k + 4) t a b + 400344 * extensions 8 (k + 3) t a b - 246519 * extensions 8 (k + 2) t a b := by
  intro k
  induction k with
  | zero =>
    intro t a b hr
    obtain ⟨ht, ha, hb⟩ := hr
    have h := List.all_eq_true.mp base_ok t (by simpa using ht)
    have h2 := List.all_eq_true.mp h a (by simpa using ha)
    have h3 := List.all_eq_true.mp h2 b (by simpa using hb)
    simp only [comp_eq 2 t a b ⟨ht, ha, hb⟩, comp_eq 3 t a b ⟨ht, ha, hb⟩, comp_eq 4 t a b ⟨ht, ha, hb⟩, comp_eq 5 t a b ⟨ht, ha, hb⟩, comp_eq 6 t a b ⟨ht, ha, hb⟩, comp_eq 7 t a b ⟨ht, ha, hb⟩, comp_eq 8 t a b ⟨ht, ha, hb⟩, Nat.zero_add]
    simpa using h3
  | succ k ih =>
    intro t a b hr
    simp (disch := omega) only [ext_succ, if_pos, if_neg]
    rw [S_congr _ _ ih t a b hr]
    have := S_lin (extensions 8 (k + 7)) (extensions 8 (k + 6)) (extensions 8 (k + 5))
      (extensions 8 (k + 4)) (extensions 8 (k + 3)) (extensions 8 (k + 2))
      88 (-2613) 33232 (-184531) 400344 (-246519) t a b
    rw [show (fun t a b => 88 * extensions 8 (k + 7) t a b - 2613 * extensions 8 (k + 6) t a b + 33232 * extensions 8 (k + 5) t a b - 184531 * extensions 8 (k + 4) t a b + 400344 * extensions 8 (k + 3) t a b - 246519 * extensions 8 (k + 2) t a b) =
      (fun t a b => 88 * extensions 8 (k + 7) t a b + (-2613) * extensions 8 (k + 6) t a b +
        33232 * extensions 8 (k + 5) t a b + (-184531) * extensions 8 (k + 4) t a b +
        400344 * extensions 8 (k + 3) t a b + (-246519) * extensions 8 (k + 2) t a b) from by
      funext t a b; ring]
    rw [this]; ring

theorem sv (m : ℕ) : OMA.S_oeis_a198908_c2.sequence (m + 1) = L3 (cv m) 0 0 1 := comp_eq m 0 0 1 ⟨by norm_num, by norm_num, by norm_num⟩

def F (j : ℕ) : ℤ := 1036945 + 344344*3^j + 75465*7^j + 12040*13^j + 2795*21^j + 91*43^j

end A198908C2Parent

open A198908C2Parent in
set_option maxHeartbeats 0 in
theorem A198908C2Parent.partOne :
    (∀ m : ℕ, 2817360 * OMA.S_oeis_a198908_c2.sequence (m+1) = 1036945 + 344344*3^(m+1) + 75465*7^(m+1) + 12040*13^(m+1) + 2795*21^(m+1) + 91*43^(m+1)) ∧
    (∀ n : ℕ, OMA.S_oeis_a198908_c2.delayed 0 n - 88*OMA.S_oeis_a198908_c2.delayed 1 n + 2613*OMA.S_oeis_a198908_c2.delayed 2 n - 33232*OMA.S_oeis_a198908_c2.delayed 3 n + 184531*OMA.S_oeis_a198908_c2.delayed 4 n - 400344*OMA.S_oeis_a198908_c2.delayed 5 n + 246519*OMA.S_oeis_a198908_c2.delayed 6 n = OMA.S_oeis_a198908_c2.numerator n) := by
  have key : ∀ m, 2817360 * OMA.S_oeis_a198908_c2.sequence (m + 1) = F (m + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.lt_or_ge m 8 with h | h
      · rw [sv]; unfold F; interval_cases m <;> decide +kernel
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
        have r := rec_all k 0 0 1 ⟨by norm_num, by norm_num, by norm_num⟩
        have e : ∀ j, OMA.S_oeis_a198908_c2.sequence (j + 1) = extensions 8 j 0 0 1 := fun j => rfl
        rw [e, r]
        have i7 := ih (k + 7) (by omega); have i6 := ih (k + 6) (by omega)
        have i5 := ih (k + 5) (by omega); have i4 := ih (k + 4) (by omega)
        have i3 := ih (k + 3) (by omega); have i2 := ih (k + 2) (by omega)
        rw [e] at i7 i6 i5 i4 i3 i2
        unfold F at *
        simp only [pow_succ, pow_add] at *
        linear_combination 88 * i7 - 2613 * i6 + 33232 * i5 - 184531 * i4 + 400344 * i3 - 246519 * i2
  refine ⟨fun m => by rw [key]; rfl, ?_⟩
  intro n
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n <;> simp only [delayed, numerator] <;> simp (disch := omega) only [if_pos, if_neg, Nat.sub_zero] <;>
      simp only [OMA.S_oeis_a198908_c2.sequence, sv] <;> decide +kernel
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 9 := ⟨n - 9, by omega⟩
    have r := rec_all k 0 0 1 ⟨by norm_num, by norm_num, by norm_num⟩
    have hz : numerator (k + 9) = 0 := by
      unfold numerator
      simp (disch := omega) only [if_pos, if_neg]
    rw [hz]
    simp (disch := omega) only [delayed, show k + 9 - 0 = (k + 8) + 1 by omega, show k + 9 - 1 = (k + 7) + 1 by omega, show k + 9 - 2 = (k + 6) + 1 by omega, show k + 9 - 3 = (k + 5) + 1 by omega, show k + 9 - 4 = (k + 4) + 1 by omega, show k + 9 - 5 = (k + 3) + 1 by omega, show k + 9 - 6 = (k + 2) + 1 by omega, if_pos, if_neg]
    have e : ∀ j, OMA.S_oeis_a198908_c2.sequence (j + 1) = extensions 8 j 0 0 1 := fun j => rfl
    simp only [e]
    linarith

namespace A198908C2Count

open OMA.S_oeis_a198908_c2 Finset

/-- A next row (x, y) after the last row (a, b) when the colors 0..u-1 have been used. -/
def stepOK (u a b x y : ℕ) : Prop := x ≠ a ∧ y ≠ b ∧ x ≠ y ∧ x ≤ u ∧ y ≤ max u (x + 1)

instance (u a b x y : ℕ) : Decidable (stepOK u a b x y) := by unfold stepOK; infer_instance

/-- The number of colors used after the row (x, y). -/
def nu (u x y : ℕ) : ℕ := max u (max (x + 1) (y + 1))

/-- Continuations by m rows, counted by the first added row. -/
def E : ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _ => 1
  | m + 1, u, a, b => ∑ x ∈ range 8, ∑ y ∈ range 8,
      if stepOK u a b x y then E m (nu u x y) x y else 0

theorem inner_lt (G : ℕ → ℕ → ℕ → ℤ) (t a b x : ℕ) (hu : t + 2 ≤ 8) (hx : x < t + 2)
    (hxa : x ≠ a) (hb : b < t + 2) :
    ∑ y ∈ range 8, (if stepOK (t + 2) a b x y then G (nu (t + 2) x y) x y else 0) =
      (∑ y ∈ ((range (t + 2)).erase b).erase x, G (t + 2) x y) +
        (if t + 2 < 8 then G (t + 3) x (t + 2) else 0) := by
  rw [← Finset.sum_range_add_sum_Ico _ hu]
  congr 1
  · rw [show ((range (t + 2)).erase b).erase x = (range (t + 2)).filter (fun y => y ≠ b ∧ x ≠ y) by
      ext y; simp only [mem_erase, mem_filter, mem_range]; constructor <;> intro h <;> omega,
      Finset.sum_filter]
    apply sum_congr rfl
    intro y hy
    rw [mem_range] at hy
    have h1 : nu (t + 2) x y = t + 2 := by unfold nu; omega
    rw [h1]
    apply if_congr _ rfl rfl
    unfold stepOK; constructor <;> intro h <;> omega
  · split_ifs with h8
    · rw [Finset.sum_eq_single (t + 2)]
      · rw [if_pos (by unfold stepOK; omega)]
        congr 1
        unfold nu; omega
      · intro y hy hne
        rw [mem_Ico] at hy
        rw [if_neg]
        unfold stepOK; omega
      · intro h
        exact absurd (mem_Ico.mpr ⟨le_refl _, h8⟩) h
    · apply sum_eq_zero
      intro y hy
      rw [mem_Ico] at hy
      omega

theorem inner_eq (G : ℕ → ℕ → ℕ → ℤ) (t a b : ℕ) (hu : t + 2 < 8) (ha : a < t + 2)
    (hb : b < t + 2) :
    ∑ y ∈ range 8, (if stepOK (t + 2) a b (t + 2) y then G (nu (t + 2) (t + 2) y) (t + 2) y else 0) =
      (∑ y ∈ (range (t + 2)).erase b, G (t + 3) (t + 2) y) +
        (if t + 3 < 8 then G (t + 4) (t + 2) (t + 3) else 0) := by
  rw [← Finset.sum_range_add_sum_Ico _ hu.le]
  congr 1
  · rw [show (range (t + 2)).erase b = (range (t + 2)).filter (fun y => y ≠ b) by
      ext y; simp only [mem_erase, mem_filter, mem_range]; constructor <;> intro h <;> omega,
      Finset.sum_filter]
    apply sum_congr rfl
    intro y hy
    rw [mem_range] at hy
    have h1 : nu (t + 2) (t + 2) y = t + 3 := by unfold nu; omega
    rw [h1]
    apply if_congr _ rfl rfl
    unfold stepOK; constructor <;> intro h <;> omega
  · by_cases h9 : t + 3 < 8
    · rw [if_pos h9, Finset.sum_eq_single (t + 3)]
      · rw [if_pos (by unfold stepOK; omega)]
        congr 1
        unfold nu; omega
      · intro y hy hne
        rw [mem_Ico] at hy
        rw [if_neg]
        unfold stepOK; omega
      · intro h
        exact absurd (mem_Ico.mpr ⟨by omega, h9⟩) h
    · rw [if_neg h9]
      apply sum_eq_zero
      intro y hy
      rw [mem_Ico] at hy
      rw [if_neg]
      unfold stepOK; omega

theorem inner_gt (G : ℕ → ℕ → ℕ → ℤ) (u a b x : ℕ) (hx : u < x) :
    ∑ y ∈ range 8, (if stepOK u a b x y then G (nu u x y) x y else 0) = 0 := by
  apply sum_eq_zero
  intro y _
  rw [if_neg]
  unfold stepOK; omega

theorem split (G : ℕ → ℕ → ℕ → ℤ) (t a b : ℕ) (hu : t + 2 ≤ 8) (ha : a < t + 2)
    (hb : b < t + 2) (hab : a ≠ b) :
    ∑ x ∈ range 8, ∑ y ∈ range 8,
        (if stepOK (t + 2) a b x y then G (nu (t + 2) x y) x y else 0) =
      A198908C2Parent.S (fun t' x y => G (t' + 2) x y) t a b := by
  rw [← Finset.sum_range_add_sum_Ico _ hu]
  have h1 : ∑ x ∈ range (t + 2), ∑ y ∈ range 8,
        (if stepOK (t + 2) a b x y then G (nu (t + 2) x y) x y else 0) =
      ∑ x ∈ (range (t + 2)).erase a, ((∑ y ∈ ((range (t + 2)).erase b).erase x, G (t + 2) x y) +
        (if t + 2 < 8 then G (t + 3) x (t + 2) else 0)) := by
    rw [← add_sum_erase _ _ (mem_range.mpr ha)]
    rw [sum_eq_zero (s := range 8) (fun y _ => if_neg (by unfold stepOK; omega)), zero_add]
    apply sum_congr rfl
    intro x hx
    rw [mem_erase, mem_range] at hx
    exact inner_lt G t a b x hu hx.2 hx.1 hb
  have h2 : ∑ x ∈ Ico (t + 2) 8, ∑ y ∈ range 8,
        (if stepOK (t + 2) a b x y then G (nu (t + 2) x y) x y else 0) =
      if t + 2 < 8 then (∑ y ∈ (range (t + 2)).erase b, G (t + 3) (t + 2) y) +
        (if t + 3 < 8 then G (t + 4) (t + 2) (t + 3) else 0) else 0 := by
    by_cases h8 : t + 2 < 8
    · rw [if_pos h8, sum_eq_single (t + 2)]
      · exact inner_eq G t a b h8 ha hb
      · intro x hx hne
        rw [mem_Ico] at hx
        exact inner_gt G (t + 2) a b x (by omega)
      · intro h
        exact absurd (mem_Ico.mpr ⟨le_refl _, h8⟩) h
    · rw [if_neg h8]
      apply sum_eq_zero
      intro x hx
      rw [mem_Ico] at hx
      omega
  have hbm : b ∈ (range (t + 2)).erase a := mem_erase.mpr ⟨Ne.symm hab, mem_range.mpr hb⟩
  rw [h1, h2, sum_add_distrib, ← add_sum_erase _ _ hbm, erase_idem]
  unfold A198908C2Parent.S
  simp only [show t + 1 + 2 = t + 3 from rfl, show t + 2 + 2 = t + 4 from rfl]
  by_cases h8 : t + 2 < 8
  · by_cases h9 : t + 3 < 8
    · simp only [h8, h9, if_true]
      try ring
    · simp only [h8, h9, if_true, if_false]
      try ring
  · have h9 : ¬ t + 3 < 8 := by omega
    simp only [h8, h9, if_false, sum_const_zero]
    try ring

/-- States reached by a valid array: t + 2 colors used, last row (a, b) proper. -/
def Good (t a b : ℕ) : Prop := t < 7 ∧ a < t + 2 ∧ b < t + 2 ∧ a ≠ b

theorem S_congr' (f g : ℕ → ℕ → ℕ → ℤ) (h : ∀ t a b, Good t a b → f t a b = g t a b)
    (t a b : ℕ) (hg : Good t a b) :
    A198908C2Parent.S f t a b = A198908C2Parent.S g t a b := by
  obtain ⟨ht, ha, hb, hab⟩ := hg
  unfold A198908C2Parent.S
  simp only
  have e1 : ∑ y ∈ (range (t + 2)).erase b, f t b y = ∑ y ∈ (range (t + 2)).erase b, g t b y :=
    sum_congr rfl fun y hy => h _ _ _ (by
      rw [mem_erase, mem_range] at hy; exact ⟨ht, hb, hy.2, Ne.symm hy.1⟩)
  have e2 : ∑ x ∈ ((range (t + 2)).erase a).erase b, ∑ y ∈ ((range (t + 2)).erase b).erase x,
        f t x y = ∑ x ∈ ((range (t + 2)).erase a).erase b,
          ∑ y ∈ ((range (t + 2)).erase b).erase x, g t x y :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => h _ _ _ (by
      simp only [mem_erase, mem_range] at hx hy; exact ⟨ht, hx.2.2, hy.2.2, Ne.symm hy.1⟩)
  rw [e1, e2]
  by_cases h8 : t + 2 < 8
  · have e3 : ∑ y ∈ (range (t + 2)).erase b, f (t + 1) (t + 2) y =
        ∑ y ∈ (range (t + 2)).erase b, g (t + 1) (t + 2) y :=
      sum_congr rfl fun y hy => h _ _ _ (by
        rw [mem_erase, mem_range] at hy; exact ⟨by omega, by omega, by omega, by omega⟩)
    have e4 : ∑ x ∈ (range (t + 2)).erase a, f (t + 1) x (t + 2) =
        ∑ x ∈ (range (t + 2)).erase a, g (t + 1) x (t + 2) :=
      sum_congr rfl fun x hx => h _ _ _ (by
        rw [mem_erase, mem_range] at hx; exact ⟨by omega, by omega, by omega, by omega⟩)
    rw [if_pos h8, if_pos h8, e3, e4]
    by_cases h9 : t + 3 < 8
    · rw [if_pos h9, if_pos h9, h _ _ _ ⟨by omega, by omega, by omega, by omega⟩]
    · rw [if_neg h9, if_neg h9]
  · have h9 : ¬ t + 3 < 8 := by omega
    rw [if_neg h8, if_neg h8, if_neg h9, if_neg h9]

theorem E_eq : ∀ m t a b, Good t a b → E m (t + 2) a b = extensions 8 m t a b
  | 0, _, _, _, _ => rfl
  | m + 1, t, a, b, hg => by
    obtain ⟨ht, ha, hb, hab⟩ := hg
    show (∑ x ∈ range 8, ∑ y ∈ range 8,
      if stepOK (t + 2) a b x y then E m (nu (t + 2) x y) x y else 0) = _
    have hG : ∀ x y, E m (nu (t + 2) x y) x y = (fun u x y => E m u x y) (nu (t + 2) x y) x y :=
      fun _ _ => rfl
    rw [split (fun u x y => E m u x y) t a b (by omega) ha hb hab]
    rw [S_congr' _ (extensions 8 m) (fun t' a' b' hg' => E_eq m t' a' b' hg') t a b
      ⟨ht, ha, hb, hab⟩]
    rfl

end A198908C2Count

namespace A198908C2Count

open OMA.S_oeis_a198908_c2 Finset

/-- Valid continuation rows z after a prefix that used the colors 0..u-1 and ended in (a, b). -/
def Q (u a b : ℕ) {m : ℕ} (z : Fin m → Fin 2 → Fin 8) : Prop :=
  (∀ i : Fin m, z i 0 ≠ z i 1) ∧
  (∀ i i' : Fin m, i'.val = i.val + 1 → ∀ j : Fin 2, z i j ≠ z i' j) ∧
  (∀ i : Fin m, i.val = 0 → ((z i 0 : ℕ) ≠ a ∧ (z i 1 : ℕ) ≠ b)) ∧
  (∀ (i : Fin m) (j : Fin 2) (v : Fin 8), v < z i j →
    (v : ℕ) < u ∨ ∃ (i' : Fin m) (j' : Fin 2), 2 * i'.val + j'.val < 2 * i.val + j.val ∧ z i' j' = v)

theorem Q_cons {m : ℕ} (u a b : ℕ) (r : Fin 2 → Fin 8) (z : Fin m → Fin 2 → Fin 8) :
    Q u a b (Fin.cons r z : Fin (m + 1) → Fin 2 → Fin 8) ↔
      stepOK u a b (r 0) (r 1) ∧ Q (nu u (r 0) (r 1)) (r 0) (r 1) z := by
  have r0 := (r 0).isLt
  have r1 := (r 1).isLt
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hra := (h3 0 rfl).1
    have hrb := (h3 0 rfl).2
    have hne : r 0 ≠ r 1 := h1 0
    have hx : (r 0 : ℕ) ≤ u := by
      by_contra hc
      obtain h | ⟨i', j', hlt, _⟩ :=
        h4 0 0 ⟨u, by omega⟩ (Fin.lt_def.mpr (by show u < ((r 0 : Fin 8) : ℕ); omega))
      · simp at h
      · simp at hlt
    have hy : (r 1 : ℕ) ≤ max u ((r 0 : ℕ) + 1) := by
      by_contra hc
      obtain h | ⟨i', j', hlt, hv⟩ := h4 0 1 ⟨max u ((r 0 : ℕ) + 1), by omega⟩
        (Fin.lt_def.mpr (by show _ < ((r 1 : Fin 8) : ℕ); simp only; omega))
      · simp only at h; omega
      · simp only [Fin.val_zero, Fin.val_one] at hlt
        have hi' : i' = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        have hj' : j' = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        subst hi' hj'
        have := congrArg Fin.val hv
        simp only [Fin.cons_zero] at this
        omega
    refine ⟨⟨hra, hrb, fun h => hne (Fin.ext h), hx, hy⟩, ?_, ?_, ?_, ?_⟩
    · intro i; exact h1 i.succ
    · intro i i' hii' j
      exact h2 i.succ i'.succ (by simp only [Fin.val_succ]; omega) j
    · intro i hi
      have e : (Fin.succ i).val = (0 : Fin (m + 1)).val + 1 := by simp only [Fin.val_succ, Fin.val_zero]; omega
      exact ⟨fun h => h2 0 i.succ e 0 (Fin.ext h.symm), fun h => h2 0 i.succ e 1 (Fin.ext h.symm)⟩
    · intro i j v hv
      obtain h | ⟨i', j', hlt, hv'⟩ := h4 i.succ j v hv
      · left; unfold nu; omega
      · cases i' using Fin.cases with
        | zero =>
          left
          have hv3 : r j' = v := hv'
          unfold nu
          fin_cases j'
          · have hv2 := congrArg Fin.val hv3
            simp only [Fin.zero_eta] at hv2
            omega
          · have hv2 := congrArg Fin.val hv3
            simp only [Fin.mk_one] at hv2
            omega
        | succ k =>
          right
          refine ⟨k, j', ?_, hv'⟩
          simp only [Fin.val_succ] at hlt
          omega
  · rintro ⟨⟨ha, hb, hxy, hx, hy⟩, h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact fun h => hxy (congrArg Fin.val h)
      | succ k => exact h1 k
    · intro i i' hii' j
      cases i' using Fin.cases with
      | zero => simp at hii'
      | succ k' =>
        cases i using Fin.cases with
        | zero =>
          have hk : k'.val = 0 := by simp only [Fin.val_succ, Fin.val_zero] at hii'; omega
          have := h3 k' hk
          fin_cases j
          · exact fun h => this.1 (congrArg Fin.val h).symm
          · exact fun h => this.2 (congrArg Fin.val h).symm
        | succ k => exact h2 k k' (by simp only [Fin.val_succ] at hii'; omega) j
    · intro i hi
      have : i = 0 := Fin.ext hi
      subst this
      exact ⟨ha, hb⟩
    · intro i j v hv
      have hvl := Fin.lt_def.mp hv
      cases i using Fin.cases with
      | zero =>
        have hv3 : (v : ℕ) < ((r j : Fin 8) : ℕ) := Fin.lt_def.mp hv
        fin_cases j
        · left
          simp only [Fin.zero_eta] at hv3
          omega
        · simp only [Fin.mk_one] at hv3
          by_cases hvu : (v : ℕ) < u
          · left; exact hvu
          · right
            refine ⟨0, 0, by simp, Fin.ext ?_⟩
            show ((r 0 : Fin 8) : ℕ) = v
            omega
      | succ k =>
        obtain h | ⟨i', j', hlt, hv'⟩ := h4 k j v hv
        · unfold nu at h
          by_cases hvu : (v : ℕ) < u
          · left; exact hvu
          · right
            by_cases hv0 : (v : ℕ) = r 0
            · exact ⟨0, 0, by simp only [Fin.val_zero, Fin.val_succ]; omega, Fin.ext hv0.symm⟩
            · exact ⟨0, 1, by simp only [Fin.val_zero, Fin.val_succ, Fin.val_one]; omega,
                Fin.ext (by show ((r 1 : Fin 8) : ℕ) = v; omega)⟩
        · right
          exact ⟨i'.succ, j', by simp only [Fin.val_succ]; omega, hv'⟩

end A198908C2Count

namespace A198908C2Count

open OMA.S_oeis_a198908_c2 Finset

open Classical in
theorem count_eq : ∀ (m u a b : ℕ),
    (∑ z : Fin m → Fin 2 → Fin 8, if Q u a b z then (1 : ℤ) else 0) = E m u a b
  | 0, u, a, b => by
    rw [Fintype.sum_eq_single (fun i => (Fin.elim0 i : Fin 2 → Fin 8))]
    · rw [if_pos]
      · rfl
      · exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i⟩
    · intro z hz
      exact absurd (funext fun i => Fin.elim0 i) hz
  | m + 1, u, a, b => by
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 2 → Fin 8)).sum_comp, Fintype.sum_prod_type]
    have e : ∀ r : Fin 2 → Fin 8,
        (∑ z : Fin m → Fin 2 → Fin 8,
          if Q u a b (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 2 → Fin 8) (r, z)) then (1 : ℤ)
            else 0) =
        if stepOK u a b (r 0) (r 1) then E m (nu u (r 0) (r 1)) (r 0) (r 1) else 0 := by
      intro r
      rw [← count_eq m (nu u (r 0) (r 1)) (r 0) (r 1)]
      split_ifs with hs
      · apply sum_congr rfl
        intro z _
        apply if_congr _ rfl rfl
        exact (Q_cons u a b r z).trans (and_iff_right hs)
      · apply sum_eq_zero
        intro z _
        rw [if_neg]
        intro h
        exact hs ((Q_cons u a b r z).mp h).1
    rw [sum_congr rfl (fun r _ => e r)]
    rw [← (finTwoArrowEquiv (Fin 8)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    show _ = ∑ x ∈ range 8, ∑ y ∈ range 8, _
    rw [Finset.sum_range]
    apply sum_congr rfl
    intro x _
    rw [Finset.sum_range]

theorem first_row (m : ℕ) : E (m + 1) 0 8 8 = E m 2 0 1 := by
  show (∑ x ∈ range 8, ∑ y ∈ range 8,
      if stepOK 0 8 8 x y then E m (nu 0 x y) x y else 0) = _
  rw [sum_eq_single 0, sum_eq_single 1]
  · rw [if_pos (by unfold stepOK; omega)]
    rfl
  · intro y _ hy
    rw [if_neg]
    unfold stepOK; omega
  · intro h; exact absurd (mem_range.mpr (by norm_num)) h
  · intro x _ hx
    apply sum_eq_zero
    intro y _
    rw [if_neg]
    unfold stepOK; omega
  · intro h; exact absurd (mem_range.mpr (by norm_num)) h

theorem partTwo : ∀ n : ℕ, 1 ≤ n →
    (Nat.card {x : Fin n → Fin 2 → Fin 8 // NoEqualNeighbor x ∧ IntroducedInOrder x} : ℤ) =
      sequence n := by
  classical
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hiff : ∀ x : Fin (m + 1) → Fin 2 → Fin 8,
      (NoEqualNeighbor x ∧ IntroducedInOrder x) ↔ Q 0 8 8 x := by
    intro x
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, fun i _ => ⟨by have := (x i 0).isLt; omega, by have := (x i 1).isLt; omega⟩,
        fun i j v hv => Or.inr (h3 i j v hv)⟩
    · rintro ⟨h1, h2, _, h4⟩
      refine ⟨⟨h1, h2⟩, fun i j v hv => ?_⟩
      rcases h4 i j v hv with h | h
      · simp at h
      · exact h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rw [show (∑ x : Fin (m + 1) → Fin 2 → Fin 8,
      if NoEqualNeighbor x ∧ IntroducedInOrder x then (1 : ℤ) else 0) =
      ∑ x : Fin (m + 1) → Fin 2 → Fin 8, if Q 0 8 8 x then (1 : ℤ) else 0 from
    sum_congr rfl fun x _ => if_congr (hiff x) rfl rfl]
  rw [count_eq, first_row, E_eq m 0 0 1 ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩]
  rfl

end A198908C2Count

theorem OMA.solution : type_of% @OMA.S_oeis_a198908_c2.main :=
  ⟨A198908C2Parent.partOne, A198908C2Count.partTwo⟩
