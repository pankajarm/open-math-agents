import OMAStatements.S_arxiv_2607_20765_c2
import Mathlib

open OMA.S_arxiv_2607_20765_c2

namespace L3KE.LP333

/-- The subgroup `⟨9⟩ ≤ (ℤ/37ℤ)ˣ` and two of its cosets. -/
def H37 : Finset (ZMod 37) := {1, 7, 9, 10, 12, 16, 26, 33, 34}
def C2 : Finset (ZMod 37) := {2, 14, 15, 18, 20, 24, 29, 31, 32}
def C3 : Finset (ZMod 37) := {3, 4, 11, 21, 25, 27, 28, 30, 36}

/-- Orbit representative under multiplication by `9`. -/
def rep37 (y : ZMod 37) : ZMod 37 :=
  if y = 0 then 0 else if y ∈ H37 then 1 else if y ∈ C2 then 2 else if y ∈ C3 then 3 else 5

theorem rep_spec : ∀ y : ZMod 37, ∃ k : Fin 9, y = 9 ^ (k : ℕ) * rep37 y := by decide

theorem pow_inv (f : ZMod 37 → ℤ) (hf : ∀ y, f (9 * y) = f y) (k : ℕ) (r : ZMod 37) :
    f (9 ^ k * r) = f r := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, hf, ih]

theorem img_rep : (Finset.univ : Finset (ZMod 37)).image rep37 = {0, 1, 2, 3, 5} := by decide

theorem col_sum (f : ZMod 37 → ℤ) (hf : ∀ y, f (9 * y) = f y) :
    ∑ y, f y = f 0 + 9 * (f 1 + f 2 + f 3 + f 5) := by
  have h1 : ∀ y, f y = f (rep37 y) := by
    intro y
    obtain ⟨k, hk⟩ := rep_spec y
    conv_lhs => rw [hk]
    exact pow_inv f hf k _
  rw [Finset.sum_congr rfl (fun y _ => h1 y), Finset.sum_comp, img_rep]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have c0 : (Finset.univ.filter (fun a : ZMod 37 => rep37 a = 0)).card = 1 := by decide
  have c1 : (Finset.univ.filter (fun a : ZMod 37 => rep37 a = 1)).card = 9 := by decide
  have c2 : (Finset.univ.filter (fun a : ZMod 37 => rep37 a = 2)).card = 9 := by decide
  have c3 : (Finset.univ.filter (fun a : ZMod 37 => rep37 a = 3)).card = 9 := by decide
  have c5 : (Finset.univ.filter (fun a : ZMod 37 => rep37 a = 5)).card = 9 := by decide
  rw [c0, c1, c2, c3, c5]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one]
  ring


/-- The Chinese remainder isomorphism `ℤ/333 ≅ ℤ/9 × ℤ/37`. -/
def e : ZMod 333 ≃+* ZMod 9 × ZMod 37 :=
  (ZMod.ringEquivCongr (by norm_num : 333 = 9 * 37)).trans
    (ZMod.chineseRemainder (by norm_num : Nat.Coprime 9 37))

theorem e46 : e 46 = (1, 9) := by
  rw [map_ofNat]
  rfl

/-- A sequence seen on `ℤ/9 × ℤ/37`. -/
def lift (a : ZMod 333 → ℤ) (z : ZMod 9 × ZMod 37) : ℤ := a (e.symm z)

theorem lift_inv (a : ZMod 333 → ℤ) (ha : ∀ j, a (46 * j) = a j) (x : ZMod 9) (y : ZMod 37) :
    lift a (x, 9 * y) = lift a (x, y) := by
  unfold lift
  have : ((x, 9 * y) : ZMod 9 × ZMod 37) = e 46 * (x, y) := by
    rw [e46]
    ext <;> simp
  rw [this, map_mul, RingEquiv.symm_apply_apply, ha]

theorem paf_lift (a : ZMod 333 → ℤ) (s : ZMod 333) :
    autocorrelation a s = ∑ z, lift a z * lift a (z + e s) := by
  unfold autocorrelation lift
  rw [← e.symm.toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  simp [map_add]


/-- The 9-compression (column sums). -/
def comp (a : ZMod 333 → ℤ) (x : ZMod 9) : ℤ := ∑ y : ZMod 37, lift a (x, y)

/-- Periodic autocorrelation of a length-9 sequence. -/
def paf9 (c : ZMod 9 → ℤ) (s : ZMod 9) : ℤ := ∑ x : ZMod 9, c x * c (x + s)

theorem comp_paf (a : ZMod 333 → ℤ) (s : ZMod 9) :
    paf9 (comp a) s = ∑ y' : ZMod 37, autocorrelation a (e.symm (s, y')) := by
  simp only [paf_lift, RingEquiv.apply_symm_apply]
  unfold paf9 comp
  have step : ∀ x : ZMod 9, (∑ y : ZMod 37, lift a (x, y)) * (∑ y1 : ZMod 37, lift a (x + s, y1)) =
      ∑ y : ZMod 37, ∑ y' : ZMod 37, lift a (x, y) * lift a (x + s, y + y') := by
    intro x
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    exact (Equiv.sum_comp (Equiv.addLeft y) (fun y1 => lift a (x, y) * lift a (x + s, y1))).symm
  rw [Finset.sum_congr rfl (fun x _ => step x)]
  have rhs : ∀ y' : ZMod 37, (∑ z : ZMod 9 × ZMod 37, lift a z * lift a (z + (s, y'))) =
      ∑ x : ZMod 9, ∑ y : ZMod 37, lift a (x, y) * lift a (x + s, y + y') := by
    intro y'
    rw [Fintype.sum_prod_type]
    rfl
  rw [Finset.sum_congr rfl (fun y' _ => rhs y')]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_comm


theorem paf_zero (a : ZMod 333 → ℤ) (ha : ∀ j, a j = 1 ∨ a j = -1) : autocorrelation a 0 = 333 := by
  unfold autocorrelation
  have : ∀ j : ZMod 333, a j * a (j + 0) = 1 := by
    intro j
    rw [add_zero]
    rcases ha j with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl (fun j _ => this j)]
  simp

theorem sys_neq (a b : ZMod 333 → ℤ)
    (hp : ∀ s : ZMod 333, s ≠ 0 → autocorrelation a s + autocorrelation b s = -2)
    (s : ZMod 9) (hs : s ≠ 0) : paf9 (comp a) s + paf9 (comp b) s = -74 := by
  rw [comp_paf, comp_paf, ← Finset.sum_add_distrib]
  have : ∀ y' : ZMod 37, autocorrelation a (e.symm (s, y')) + autocorrelation b (e.symm (s, y')) = -2 := by
    intro y'
    apply hp
    intro h
    have h2 := congrArg e h
    rw [RingEquiv.apply_symm_apply, map_zero] at h2
    exact hs (congrArg Prod.fst h2)
  rw [Finset.sum_congr rfl (fun y' _ => this y')]
  simp [ZMod.card]

theorem sys_zero (a b : ZMod 333 → ℤ) (hab : ∀ j, (a j = 1 ∨ a j = -1) ∧ (b j = 1 ∨ b j = -1))
    (hp : ∀ s : ZMod 333, s ≠ 0 → autocorrelation a s + autocorrelation b s = -2) :
    paf9 (comp a) 0 + paf9 (comp b) 0 = 594 := by
  rw [comp_paf, comp_paf, ← Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 37))]
  have h0 : e.symm ((0 : ZMod 9), (0 : ZMod 37)) = 0 := by
    rw [show ((0 : ZMod 9), (0 : ZMod 37)) = (0 : ZMod 9 × ZMod 37) from rfl, map_zero]
  rw [h0, paf_zero a (fun j => (hab j).1), paf_zero b (fun j => (hab j).2)]
  have : ∀ y' ∈ (Finset.univ : Finset (ZMod 37)).erase 0,
      autocorrelation a (e.symm (0, y')) + autocorrelation b (e.symm (0, y')) = -2 := by
    intro y' hy'
    apply hp
    intro h
    have h2 := congrArg e h
    rw [RingEquiv.apply_symm_apply, map_zero] at h2
    exact (Finset.ne_of_mem_erase hy') (congrArg Prod.snd h2)
  rw [Finset.sum_congr rfl this]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [ZMod.card]

theorem sum_paf9 (c : ZMod 9 → ℤ) : ∑ s, paf9 c s = (∑ x, c x) ^ 2 := by
  unfold paf9
  rw [Finset.sum_comm, sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft x) c

theorem row_eq (a b : ZMod 333 → ℤ) (hab : ∀ j, (a j = 1 ∨ a j = -1) ∧ (b j = 1 ∨ b j = -1))
    (hp : ∀ s : ZMod 333, s ≠ 0 → autocorrelation a s + autocorrelation b s = -2) :
    (∑ x, comp a x) ^ 2 + (∑ x, comp b x) ^ 2 = 2 := by
  rw [← sum_paf9, ← sum_paf9, ← Finset.sum_add_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 9)), sys_zero a b hab hp]
  have : ∀ s ∈ (Finset.univ : Finset (ZMod 9)).erase 0,
      paf9 (comp a) s + paf9 (comp b) s = -74 :=
    fun s hs => sys_neq a b hp s (Finset.ne_of_mem_erase hs)
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [ZMod.card]

theorem sq_eq (a b : ZMod 333 → ℤ) (hab : ∀ j, (a j = 1 ∨ a j = -1) ∧ (b j = 1 ∨ b j = -1))
    (hp : ∀ s : ZMod 333, s ≠ 0 → autocorrelation a s + autocorrelation b s = -2) :
    ∑ x, comp a x ^ 2 + ∑ x, comp b x ^ 2 = 594 := by
  have h := sys_zero a b hab hp
  unfold paf9 at h
  simp only [add_zero] at h
  simpa [sq] using h

theorem entry (a : ZMod 333 → ℤ) (ha : ∀ j, a j = 1 ∨ a j = -1) (hi : ∀ j, a (46 * j) = a j)
    (x : ZMod 9) : ∃ e0 e1 e2 e3 e4 : ℤ, (e0 = 1 ∨ e0 = -1) ∧ (e1 = 1 ∨ e1 = -1) ∧
      (e2 = 1 ∨ e2 = -1) ∧ (e3 = 1 ∨ e3 = -1) ∧ (e4 = 1 ∨ e4 = -1) ∧
      comp a x = e0 + 9 * (e1 + e2 + e3 + e4) := by
  have h := col_sum (fun y => lift a (x, y)) (fun y => lift_inv a hi x y)
  refine ⟨lift a (x, 0), lift a (x, 1), lift a (x, 2), lift a (x, 3), lift a (x, 5),
    ha _, ha _, ha _, ha _, ha _, ?_⟩
  exact h


theorem val_set (v : ℤ) (h : ∃ e0 e1 e2 e3 e4 : ℤ, (e0 = 1 ∨ e0 = -1) ∧ (e1 = 1 ∨ e1 = -1) ∧
      (e2 = 1 ∨ e2 = -1) ∧ (e3 = 1 ∨ e3 = -1) ∧ (e4 = 1 ∨ e4 = -1) ∧
      v = e0 + 9 * (e1 + e2 + e3 + e4)) :
    v ^ 2 = 1 ∨ v ^ 2 = 289 ∨ v ^ 2 = 361 ∨ 1225 ≤ v ^ 2 := by
  obtain ⟨e0, e1, e2, e3, e4, h0, h1, h2, h3, h4, hv⟩ := h
  subst hv
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> norm_num

theorem sq_one (v : ℤ) (h : v ^ 2 = 1) : v = 1 ∨ v = -1 := by
  have : (v - 1) * (v + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linarith
  · right; linarith

theorem sq_289 (v : ℤ) (h : v ^ 2 = 289) : v = 17 ∨ v = -17 := by
  have : (v - 17) * (v + 17) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linarith
  · right; linarith

/-- Counting the large entries: from squared norm `594` over `18` entries. -/
theorem count (c d : ZMod 9 → ℤ) (hc : ∀ x, c x ^ 2 = 1 ∨ c x ^ 2 = 289 ∨ c x ^ 2 = 361 ∨ 1225 ≤ c x ^ 2)
    (hd : ∀ x, d x ^ 2 = 1 ∨ d x ^ 2 = 289 ∨ d x ^ 2 = 361 ∨ 1225 ≤ d x ^ 2)
    (hsq : ∑ x, c x ^ 2 + ∑ x, d x ^ 2 = 594) :
    (∀ x, c x ^ 2 = 1 ∨ c x ^ 2 = 289) ∧ (∀ x, d x ^ 2 = 1 ∨ d x ^ 2 = 289) ∧
      (Finset.univ.filter (fun x => c x ^ 2 = 289)).card +
        (Finset.univ.filter (fun x => d x ^ 2 = 289)).card = 2 := by
  classical
  have decomp : ∀ f : ZMod 9 → ℤ, (∀ x, f x ^ 2 = 1 ∨ f x ^ 2 = 289 ∨ f x ^ 2 = 361 ∨ 1225 ≤ f x ^ 2) →
      ∑ x, f x ^ 2 = 9 + 288 * ((Finset.univ.filter (fun x => f x ^ 2 = 289)).card : ℤ) +
        360 * ((Finset.univ.filter (fun x => f x ^ 2 = 361)).card : ℤ) +
        ∑ x, (if 1225 ≤ f x ^ 2 then f x ^ 2 - 1 else 0) := by
    intro f hf
    have pt : ∀ x, f x ^ 2 = 1 + 288 * (if f x ^ 2 = 289 then 1 else 0) +
        360 * (if f x ^ 2 = 361 then 1 else 0) + (if 1225 ≤ f x ^ 2 then f x ^ 2 - 1 else 0) := by
      intro x
      rcases hf x with h | h | h | h
      · rw [h]; norm_num
      · rw [h]; norm_num
      · rw [h]; norm_num
      · have h1 : f x ^ 2 ≠ 289 := by omega
        have h2 : f x ^ 2 ≠ 361 := by omega
        rw [if_neg h1, if_neg h2, if_pos h]; ring
    rw [Finset.sum_congr rfl (fun x _ => pt x)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, ZMod.card]
    norm_num
  have ec := decomp c hc
  have ed := decomp d hd
  have tnn : ∀ f : ZMod 9 → ℤ, 0 ≤ ∑ x, (if 1225 ≤ f x ^ 2 then f x ^ 2 - 1 else 0) := by
    intro f
    apply Finset.sum_nonneg
    intro x _
    split_ifs with h <;> omega
  have tbig : ∀ f : ZMod 9 → ℤ, ∀ x0, 1225 ≤ f x0 ^ 2 →
      1224 ≤ ∑ x, (if 1225 ≤ f x ^ 2 then f x ^ 2 - 1 else 0) := by
    intro f x0 hx0
    have := Finset.single_le_sum (f := fun x => if 1225 ≤ f x ^ 2 then f x ^ 2 - 1 else 0)
      (fun x _ => by split_ifs with h <;> omega) (Finset.mem_univ x0)
    simp only [if_pos hx0] at this
    omega
  have t1 := tnn c
  have t2 := tnn d
  have nb_c : ∀ x, ¬ 1225 ≤ c x ^ 2 := by
    intro x hx
    have := tbig c x hx
    omega
  have nb_d : ∀ x, ¬ 1225 ≤ d x ^ 2 := by
    intro x hx
    have := tbig d x hx
    omega
  have z : ∀ f : ZMod 9 → ℤ, (∀ x, ¬ 1225 ≤ f x ^ 2) →
      ∑ x, (if 1225 ≤ f x ^ 2 then f x ^ 2 - 1 else 0) = 0 := by
    intro f hf
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (hf x)]
  rw [z c nb_c] at ec
  rw [z d nb_d] at ed
  have hq : (Finset.univ.filter (fun x => c x ^ 2 = 361)).card = 0 ∧
      (Finset.univ.filter (fun x => d x ^ 2 = 361)).card = 0 ∧
      (Finset.univ.filter (fun x => c x ^ 2 = 289)).card +
        (Finset.univ.filter (fun x => d x ^ 2 = 289)).card = 2 := by
    omega
  obtain ⟨hq1, hq2, hq3⟩ := hq
  refine ⟨?_, ?_, hq3⟩
  · intro x
    rcases hc x with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hq1
      exact hq1 (Finset.mem_univ x) h
    · exact absurd h (nb_c x)
  · intro x
    rcases hd x with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hq2
      exact hq2 (Finset.mem_univ x) h
    · exact absurd h (nb_d x)


theorem row_sq (X Y : ℤ) (h : X ^ 2 + Y ^ 2 = 2) : X ^ 2 = 1 ∧ Y ^ 2 = 1 := by
  have hX : X ^ 2 ≤ 2 := by nlinarith [sq_nonneg Y]
  have hY : Y ^ 2 ≤ 2 := by nlinarith [sq_nonneg X]
  have h1 : -1 ≤ X ∧ X ≤ 1 := by constructor <;> nlinarith
  have h2 : -1 ≤ Y ∧ Y ≤ 1 := by constructor <;> nlinarith
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  interval_cases X <;> interval_cases Y <;> simp_all

theorem row_sq_abs {X : ℤ} (h : X ^ 2 = 1) : |X| ≤ 1 := by
  rcases sq_one X h with h1 | h1 <;> rw [h1] <;> norm_num

theorem abs_rest (c : ZMod 9 → ℤ) (S : Finset (ZMod 9)) (h : ∀ x ∈ S, c x ^ 2 = 1) :
    |∑ x ∈ S, c x| ≤ S.card := by
  calc |∑ x ∈ S, c x| ≤ ∑ x ∈ S, |c x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ S, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro x hx
        rcases sq_one _ (h x hx) with h1 | h1 <;> rw [h1] <;> norm_num
    _ = S.card := by simp

/-- One large entry in a sequence makes its row sum too large. -/
theorem one_big (c : ZMod 9 → ℤ) (hv : ∀ x, c x ^ 2 = 1 ∨ c x ^ 2 = 289)
    (hP : (Finset.univ.filter (fun x => c x ^ 2 = 289)).card = 1) (hrow : (∑ x, c x) ^ 2 = 1) :
    False := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hP
  have hpp : c p ^ 2 = 289 := by
    have : p ∈ Finset.univ.filter (fun x => c x ^ 2 = 289) := by rw [hp]; exact Finset.mem_singleton_self p
    exact (Finset.mem_filter.mp this).2
  have hrest : ∀ x ∈ (Finset.univ : Finset (ZMod 9)).erase p, c x ^ 2 = 1 := by
    intro x hx
    rcases hv x with h | h
    · exact h
    · exfalso
      have : x ∈ Finset.univ.filter (fun x => c x ^ 2 = 289) := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
      rw [hp, Finset.mem_singleton] at this
      exact Finset.ne_of_mem_erase hx this
  have hb := abs_rest c _ hrest
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hb
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at hrow
  have hX := row_sq_abs hrow
  rcases sq_289 _ hpp with h | h <;> rw [h] at hX <;> rw [abs_le] at hb <;> push_cast at hb <;>
    rw [abs_le] at hX <;> omega


theorem z9a : ∀ p q : ZMod 9, q + (q - p) = p → q = p := by decide
theorem z9b : ∀ p q : ZMod 9, q + (q - p) = q → q = p := by decide

theorem prod_le (u v : ℤ) (hu : u ^ 2 = 1 ∨ u ^ 2 = 289) (hv : v ^ 2 = 1 ∨ v ^ 2 = 289)
    (hnb : ¬ (u ^ 2 = 289 ∧ v ^ 2 = 289)) : u * v ≤ 17 := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · rcases sq_one u hu with rfl | rfl <;> rcases sq_one v hv with rfl | rfl <;> norm_num
  · rcases sq_one u hu with rfl | rfl <;> rcases sq_289 v hv with rfl | rfl <;> norm_num
  · rcases sq_289 u hu with rfl | rfl <;> rcases sq_one v hv with rfl | rfl <;> norm_num
  · exact absurd ⟨hu, hv⟩ hnb

/-- Two large entries: they must be `+17` and `-17` in one sequence, and the autocorrelation at
their displacement is too negative. -/
theorem two_big (c d : ZMod 9 → ℤ) (hv : ∀ x, c x ^ 2 = 1 ∨ c x ^ 2 = 289) (hd : ∀ x, d x ^ 2 = 1)
    (hP : (Finset.univ.filter (fun x => c x ^ 2 = 289)).card = 2) (hrow : (∑ x, c x) ^ 2 = 1)
    (hpaf : ∀ s : ZMod 9, s ≠ 0 → paf9 c s + paf9 d s = -74) : False := by
  obtain ⟨p, q, hpq, hPeq⟩ := Finset.card_eq_two.mp hP
  have memP : ∀ x, c x ^ 2 = 289 ↔ x = p ∨ x = q := by
    intro x
    have : x ∈ Finset.univ.filter (fun x => c x ^ 2 = 289) ↔ x ∈ ({p, q} : Finset (ZMod 9)) := by
      rw [hPeq]
    simpa using this
  have hp2 : c p ^ 2 = 289 := (memP p).mpr (Or.inl rfl)
  have hq2 : c q ^ 2 = 289 := (memP q).mpr (Or.inr rfl)
  -- the two large entries have opposite signs
  have hopp : c q = - c p := by
    by_contra hne
    have hsame : c q = c p := by
      rcases sq_289 _ hp2 with h1 | h1 <;> rcases sq_289 _ hq2 with h2 | h2 <;> omega
    have hrest : ∀ x ∈ ((Finset.univ : Finset (ZMod 9)).erase p).erase q, c x ^ 2 = 1 := by
      intro x hx
      rcases hv x with h | h
      · exact h
      · exfalso
        rcases (memP x).mp h with h1 | h1
        · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx) h1
        · exact Finset.ne_of_mem_erase hx h1
    have hb := abs_rest c _ hrest
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hb
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ q⟩)] at hrow
    have hX := row_sq_abs hrow
    rw [hsame] at hX
    rw [abs_le] at hb hX
    push_cast at hb
    rcases sq_289 _ hp2 with h | h <;> rw [h] at hX <;> omega
  -- the autocorrelation at the displacement
  set s := q - p with hs
  have hs0 : s ≠ 0 := by
    intro h
    exact hpq (by rw [hs] at h; exact (sub_eq_zero.mp h).symm)
  have hpafc : paf9 c s ≤ -289 + 8 * 17 := by
    unfold paf9
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    have hterm : c p * c (p + s) = -289 := by
      have : p + s = q := by rw [hs]; ring
      rw [this, hopp]
      nlinarith [hp2]
    have hrest : ∀ j ∈ (Finset.univ : Finset (ZMod 9)).erase p, c j * c (j + s) ≤ 17 := by
      intro j hj
      apply prod_le _ _ (hv j) (hv (j + s))
      rintro ⟨h1, h2⟩
      rcases (memP j).mp h1 with h3 | h3
      · exact Finset.ne_of_mem_erase hj h3
      · rcases (memP (j + s)).mp h2 with h4 | h4
        · rw [h3, hs] at h4
          exact hpq (z9a p q h4).symm
        · rw [h3, hs] at h4
          exact hpq (z9b p q h4).symm
    have hsum := Finset.sum_le_sum hrest
    have hcard : ∑ _j ∈ (Finset.univ : Finset (ZMod 9)).erase p, (17 : ℤ) = 8 * 17 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ZMod.card]
      norm_num
    rw [hterm]
    linarith
  have hpafd : paf9 d s ≤ 9 := by
    unfold paf9
    have : ∀ j ∈ (Finset.univ : Finset (ZMod 9)), d j * d (j + s) ≤ 1 := by
      intro j _
      rcases sq_one _ (hd j) with h1 | h1 <;> rcases sq_one _ (hd (j + s)) with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    have h := Finset.sum_le_sum this
    rw [Finset.sum_const, Finset.card_univ, ZMod.card] at h
    simpa using h
  have := hpaf s hs0
  linarith

theorem final (c d : ZMod 9 → ℤ)
    (hc : ∀ x, c x ^ 2 = 1 ∨ c x ^ 2 = 289 ∨ c x ^ 2 = 361 ∨ 1225 ≤ c x ^ 2)
    (hd : ∀ x, d x ^ 2 = 1 ∨ d x ^ 2 = 289 ∨ d x ^ 2 = 361 ∨ 1225 ≤ d x ^ 2)
    (hsq : ∑ x, c x ^ 2 + ∑ x, d x ^ 2 = 594) (hrow : (∑ x, c x) ^ 2 + (∑ x, d x) ^ 2 = 2)
    (hpaf : ∀ s : ZMod 9, s ≠ 0 → paf9 c s + paf9 d s = -74) : False := by
  classical
  obtain ⟨hvc, hvd, hcard⟩ := count c d hc hd hsq
  obtain ⟨rc, rd⟩ := row_sq _ _ hrow
  have allsmall : ∀ f : ZMod 9 → ℤ, (∀ x, f x ^ 2 = 1 ∨ f x ^ 2 = 289) →
      (Finset.univ.filter (fun x => f x ^ 2 = 289)).card = 0 → ∀ x, f x ^ 2 = 1 := by
    intro f hf h0 x
    rcases hf x with h | h
    · exact h
    · exfalso
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 (Finset.mem_univ x) h
  rcases Nat.lt_or_ge (Finset.univ.filter (fun x => c x ^ 2 = 289)).card 3 with hlt | hge
  · interval_cases hcc : (Finset.univ.filter (fun x => c x ^ 2 = 289)).card
    · -- both large entries in `d`
      have hd2 : (Finset.univ.filter (fun x => d x ^ 2 = 289)).card = 2 := by omega
      exact two_big d c hvd (allsmall c hvc hcc) hd2 rd
        (fun s hs => by rw [add_comm]; exact hpaf s hs)
    · exact one_big c hvc hcc rc
    · have hd0 : (Finset.univ.filter (fun x => d x ^ 2 = 289)).card = 0 := by omega
      exact two_big c d hvc (allsmall d hvd hd0) hcc rc hpaf
  · omega

end L3KE.LP333

open L3KE.LP333 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_20765_c2.main := by
  intro a b hab hp hinv
  have ha : ∀ j, a j = 1 ∨ a j = -1 := fun j => (hab j).1
  have hb : ∀ j, b j = 1 ∨ b j = -1 := fun j => (hab j).2
  have hia : ∀ j, a (46 * j) = a j := fun j => (hinv j).2.1
  have hib : ∀ j, b (46 * j) = b j := fun j => (hinv j).2.2.2
  exact final (comp a) (comp b) (fun x => val_set _ (entry a ha hia x))
    (fun x => val_set _ (entry b hb hib x)) (sq_eq a b hab hp) (row_eq a b hab hp)
    (fun s hs => sys_neq a b hp s hs)
