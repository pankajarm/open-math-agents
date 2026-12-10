import OMAStatements.S_mo_265370
import Mathlib

namespace OMA.W238
open OMA.S_mo_265370

theorem xx1 (a b c : ℕ) : (a ^^^ b) ^^^ (a ^^^ c) = b ^^^ c := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

theorem xx2 (a b c : ℕ) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

theorem xx3 (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem xor_pow (k y : ℕ) (hy : y < 2 ^ k) : 2 ^ k ^^^ y = 2 ^ k + y := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases lt_trichotomy j k with h | h | h
  · rw [Nat.testBit_two_pow_add_gt h]; simp [show k ≠ j by omega]
  · subst h; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hy]; simp
  · have h1 : y < 2 ^ j := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) h.le)
    have h2 : 2 ^ k + y < 2 ^ j := by
      have : 2 ^ (k+1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ] at this; omega
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]; simp [show k ≠ j by omega]

theorem xv_zero (L : List ℕ) : xorValue L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih => rw [xorValue, if_pos (Nat.two_pow_pos _), ih]

theorem xv_lo (a : ℕ) (t : List ℕ) (x : ℕ) (hx : x < 2 ^ t.length) :
    xorValue (a :: t) x = xorValue t x := by
  rw [xorValue, if_pos hx]

theorem xv_hi (a : ℕ) (t : List ℕ) (x : ℕ) :
    xorValue (a :: t) (2 ^ t.length + x) = a ^^^ xorValue t x := by
  rw [xorValue, if_neg (by omega), Nat.add_sub_cancel_left]

theorem xv_xor (L : List ℕ) : ∀ x y, x < 2 ^ L.length → y < 2 ^ L.length →
    xorValue L (x ^^^ y) = xorValue L x ^^^ xorValue L y := by
  induction L with
  | nil =>
    intro x y hx hy
    simp only [List.length_nil, pow_zero] at hx hy
    have : x = 0 := by omega
    have : y = 0 := by omega
    subst x; subst y; rfl
  | cons a t ih =>
    intro x y hx hy
    simp only [List.length_cons, pow_succ] at hx hy
    have split : ∀ z, z < 2 ^ t.length * 2 →
        z < 2 ^ t.length ∨ ∃ z', z' < 2 ^ t.length ∧ z = 2 ^ t.length + z' := fun z hz => by
      by_cases h : z < 2 ^ t.length
      · exact Or.inl h
      · exact Or.inr ⟨z - 2 ^ t.length, by omega, by omega⟩
    rcases split x hx with hx' | ⟨x', hx', rfl⟩ <;> rcases split y hy with hy' | ⟨y', hy', rfl⟩
    · rw [xv_lo _ _ _ hx', xv_lo _ _ _ hy', xv_lo _ _ _ (Nat.xor_lt_two_pow hx' hy'),
        ih x y hx' hy']
    · have e : x ^^^ (2 ^ t.length + y') = 2 ^ t.length + (x ^^^ y') := by
        rw [← xor_pow _ _ hy', ← xor_pow _ _ (Nat.xor_lt_two_pow hx' hy'), xx2]
      rw [e, xv_hi, xv_hi, xv_lo _ _ _ hx', ih x y' hx' hy', xx2]
    · have e : (2 ^ t.length + x') ^^^ y = 2 ^ t.length + (x' ^^^ y) := by
        rw [← xor_pow _ _ hx', ← xor_pow _ _ (Nat.xor_lt_two_pow hx' hy'), Nat.xor_assoc]
      rw [e, xv_hi, xv_hi, xv_lo _ _ _ hy', ih x' y hx' hy', Nat.xor_assoc]
    · have e : (2 ^ t.length + x') ^^^ (2 ^ t.length + y') = x' ^^^ y' := by
        rw [← xor_pow _ _ hx', ← xor_pow _ _ hy', xx1]
      rw [e, xv_hi, xv_hi, xv_lo _ _ _ (Nat.xor_lt_two_pow hx' hy'), ih x' y' hx' hy']
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
      cases a.testBit i <;> cases (xorValue t x').testBit i <;>
        cases (xorValue t y').testBit i <;> rfl

noncomputable def lab (n r k : ℕ) : ℕ :=
  mex (((Finset.range (2 ^ k)).filter (fun y => allowed n r (2 ^ k ^^^ y))).image
    (xorValue (labels n r k)))

theorem labels_succ (n r k : ℕ) : labels n r (k + 1) = lab n r k :: labels n r k := rfl

theorem labels_length (n r k : ℕ) : (labels n r k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [labels_succ, List.length_cons, ih]

theorem C1 (n r k : ℕ) : ∀ m, ∀ y < 2 ^ k,
    xorValue (labels n r (k + m)) y = xorValue (labels n r k) y := by
  intro m
  induction m with
  | zero => intro y _; rfl
  | succ m ih =>
    intro y hy
    rw [← Nat.add_assoc, labels_succ, xv_lo, ih y hy]
    rw [labels_length]
    exact lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem C2 (n r k K : ℕ) (hk : k < K) (y : ℕ) (hy : y < 2 ^ k) :
    xorValue (labels n r K) (2 ^ k + y) = lab n r k ^^^ xorValue (labels n r k) y := by
  obtain ⟨m, rfl⟩ : ∃ m, K = (k + 1) + m := ⟨K - (k + 1), by omega⟩
  rw [C1 n r (k + 1) m _ (by rw [pow_succ]; omega), labels_succ]
  have := xv_hi (lab n r k) (labels n r k) y
  rw [labels_length] at this
  exact this

theorem mex_not_mem (s : Finset ℕ) : mex s ∉ s := Nat.find_spec (Infinite.exists_notMem_finset s)

theorem mem_of_lt_mex (s : Finset ℕ) (u : ℕ) (h : u < mex s) : u ∈ s := by
  by_contra hc; exact Nat.find_min (Infinite.exists_notMem_finset s) h hc

theorem allowed_iff (n r m : ℕ) : allowed n r m = true ↔ (board n m).rank ≤ r := by
  unfold allowed
  rw [decide_eq_true_iff]
  classical
  have hcard : (Finset.univ.image (board n m).mulVec).card = 2 ^ (board n m).rank := by
    rw [Matrix.rank]
    have h1 : (Finset.univ.image (board n m).mulVec) =
        Finset.univ.filter (fun v => v ∈ LinearMap.range (board n m).mulVecLin) := by
      ext v; simp
    rw [h1, ← Fintype.card_subtype]
    have h2 := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.range (board n m).mulVecLin)
    rw [ZMod.card] at h2
    rw [← h2]
  rw [hcard]
  exact Nat.pow_le_pow_iff_right (by norm_num)

end OMA.W238

open OMA.S_mo_265370 OMA.W238 in
theorem OMA.solution : type_of% @OMA.S_mo_265370.main := by
  intro n r _
  have hlin : ∀ x y, x < 2 ^ (n * n) → y < 2 ^ (n * n) →
      xorValue (labels n r (n * n)) (x ^^^ y) =
        xorValue (labels n r (n * n)) x ^^^ xorValue (labels n r (n * n)) y := by
    intro x y hx hy
    apply xv_xor <;> rw [labels_length] <;> assumption
  have hlow : ∀ k < n * n, ∀ z < 2 ^ k,
      xorValue (labels n r (n * n)) z = xorValue (labels n r k) z := by
    intro k hk z hz
    obtain ⟨m, hm⟩ : ∃ m, n * n = k + m := ⟨n * n - k, by omega⟩
    rw [hm]; exact C1 n r k m z hz
  have htop : ∀ z, z ≠ 0 → z < 2 ^ (n * n) →
      ∃ k z', k < n * n ∧ z' < 2 ^ k ∧ z = 2 ^ k + z' := by
    intro z hz0 hz
    have h1 := Nat.pow_log_le_self 2 hz0
    refine ⟨Nat.log 2 z, z - 2 ^ Nat.log 2 z, ?_, ?_, ?_⟩
    · by_contra hc
      have : 2 ^ (n * n) ≤ 2 ^ Nat.log 2 z := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) z
      rw [pow_succ] at h2; omega
    · omega
  have P2 : ∀ x, x < 2 ^ (n * n) → ∀ v < xorValue (labels n r (n * n)) x,
      ∃ y < x, (board n (x ^^^ y)).rank ≤ r ∧ xorValue (labels n r (n * n)) y = v := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
    intro hx v hv
    have hx0 : x ≠ 0 := by rintro rfl; rw [xv_zero] at hv; omega
    obtain ⟨k, x0, hk, hx0', hxe⟩ := htop x hx0 hx
    have hpk : 2 ^ k < 2 ^ (n * n) := Nat.pow_lt_pow_right (by norm_num) hk
    have hpos := Nat.two_pow_pos k
    have hgx : xorValue (labels n r (n * n)) x =
        lab n r k ^^^ xorValue (labels n r (n * n)) x0 := by
      rw [hxe, C2 n r k _ hk x0 hx0', hlow k hk x0 hx0']
    rw [hgx] at hv
    rcases Nat.lt_xor_cases hv with h | h
    · have hm := mem_of_lt_mex (((Finset.range (2 ^ k)).filter
        (fun y => allowed n r (2 ^ k ^^^ y))).image (xorValue (labels n r k))) _ h
      obtain ⟨z', hz'f, hz'v⟩ := Finset.mem_image.mp hm
      obtain ⟨hz'r, hall⟩ := Finset.mem_filter.mp hz'f
      have hz' : z' < 2 ^ k := Finset.mem_range.mp hz'r
      refine ⟨x0 ^^^ z', ?_, ?_, ?_⟩
      · have := Nat.xor_lt_two_pow hx0' hz'; omega
      · have e : x ^^^ (x0 ^^^ z') = 2 ^ k ^^^ z' := by
          rw [hxe, ← xor_pow _ _ hx0', Nat.xor_assoc, xx3]
        rw [e]; exact (allowed_iff _ _ _).mp hall
      · rw [hlin _ _ (by omega) (by omega), hlow k hk z' hz', hz'v, Nat.xor_comm v, xx3]
    · obtain ⟨y0, hy0, hrank, hgy0⟩ := ih x0 (by omega) (by omega) _ h
      have hy0' : y0 < 2 ^ k := lt_trans hy0 hx0'
      refine ⟨2 ^ k + y0, by omega, ?_, ?_⟩
      · have e : x ^^^ (2 ^ k + y0) = x0 ^^^ y0 := by
          rw [hxe, ← xor_pow _ _ hx0', ← xor_pow _ _ hy0', xx1]
        rw [e]; exact hrank
      · rw [C2 n r k _ hk y0 hy0', ← hlow k hk y0 hy0', hgy0, Nat.xor_comm v, xx3]
  intro x hx
  refine ⟨?_, P2 x hx⟩
  intro y hyx hrank heq
  have hy : y < 2 ^ (n * n) := lt_trans hyx hx
  have hz0 : x ^^^ y ≠ 0 := by
    intro h
    have := xx3 x y
    rw [h, Nat.xor_zero] at this
    omega
  obtain ⟨k, z', hk, hz', hze⟩ := htop _ hz0 (Nat.xor_lt_two_pow hx hy)
  have hall : allowed n r (2 ^ k ^^^ z') = true := by
    rw [xor_pow _ _ hz', ← hze]; exact (allowed_iff _ _ _).mpr hrank
  have hmem : xorValue (labels n r k) z' ∈ ((Finset.range (2 ^ k)).filter
      (fun y => allowed n r (2 ^ k ^^^ y))).image (xorValue (labels n r k)) :=
    Finset.mem_image.mpr ⟨z', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz', hall⟩, rfl⟩
  have hg : xorValue (labels n r (n * n)) (x ^^^ y) =
      lab n r k ^^^ xorValue (labels n r k) z' := by
    rw [hze]; exact C2 n r k _ hk z' hz'
  rw [hlin x y hx hy, heq, Nat.xor_self] at hg
  have hl : lab n r k = xorValue (labels n r k) z' := by
    have := xx3 (lab n r k) (xorValue (labels n r k) z')
    rw [← hg, Nat.xor_zero] at this
    exact this
  rw [← hl] at hmem
  exact mex_not_mem _ hmem
