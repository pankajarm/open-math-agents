import OMAStatements.S_arxiv_2005_09877_c2
import Mathlib

/-! The involution: for the partial sums `P` of `ν - μ` (extended periodically) and the window minimum
`W i = min (P i, ..., P (i+n-1))`, the new partial sums are `P i - W i - W (i+1)`. -/

namespace KA2005
open OMA.S_arxiv_2005_09877_c2

section seq
variable {n : ℕ} [NeZero n]

/-- window minimum -/
def W (n : ℕ) [NeZero n] (P : ℤ → ℤ) (i : ℤ) : ℤ :=
  (Finset.range n).inf' ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne n))⟩
    (fun k => P (i + k))

lemma W_le (P : ℤ → ℤ) {i t : ℤ} (h1 : i ≤ t) (h2 : t < i + n) : W n P i ≤ P t := by
  have h := Finset.inf'_le (s := Finset.range n) (fun k : ℕ => P (i + k))
    (b := (t - i).toNat) (Finset.mem_range.mpr (by omega))
  have e : i + ((t - i).toNat : ℤ) = t := by omega
  simp only [e] at h
  exact h

lemma W_mem (n : ℕ) [NeZero n] (P : ℤ → ℤ) (i : ℤ) : ∃ t, i ≤ t ∧ t < i + n ∧ W n P i = P t := by
  obtain ⟨k, hk, h⟩ := Finset.exists_mem_eq_inf' (s := Finset.range n)
    ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne n))⟩ (fun k : ℕ => P (i + k))
  have := Finset.mem_range.mp hk
  exact ⟨i + k, by omega, by omega, h⟩

lemma npos : (0 : ℤ) < n := by
  have := Nat.pos_of_ne_zero (NeZero.ne n); omega

variable {P : ℤ → ℤ} {D : ℤ}

lemma star (hP : ∀ i, P (i + n) = P i + D) (i : ℤ) :
    min (W n P (i + 1)) (W n P (i - 1) + (P i - P (i - 1))) =
      min 0 (P i - P (i - 1)) + W n P i := by
  have hn := npos (n := n)
  have e1 := hP i
  have e2 := hP (i - 1)
  obtain ⟨t, t1, t2, ht⟩ := W_mem n P i
  obtain ⟨s, s1, s2, hs⟩ := W_mem n P (i + 1)
  obtain ⟨r, r1, r2, hr⟩ := W_mem n P (i - 1)
  have a1 := W_le (n := n) P (i := i - 1) (t := i - 1) le_rfl (by omega)
  have a2 := W_le (n := n) P (i := i + 1) (t := i + n) (by omega) (by omega)
  have a3 := W_le (n := n) P (i := i) (t := i) le_rfl (by omega)
  have a4 := W_le (n := n) P (i := i) (t := i - 1 + n) (by omega) (by omega)
  apply le_antisymm
  · have b1 : i < t → W n P (i + 1) ≤ P t := fun h => W_le P (by omega) (by omega)
    have b2 : t < i - 1 + n → W n P (i - 1) ≤ P t := fun h => W_le P (by omega) h
    have b3 : t = i → P t = P i := fun h => by rw [h]
    have b4 : t = i - 1 + n → P t = P (i - 1 + n) := fun h => by rw [h]
    omega
  · have b1 : s < i + n → W n P i ≤ P s := fun h => W_le P (by omega) h
    have b2 : i ≤ r → W n P i ≤ P r := fun h => W_le P h (by omega)
    have b3 : s = i + n → P s = P (i + n) := fun h => by rw [h]
    have b4 : r = i - 1 → P r = P (i - 1) := fun h => by rw [h]
    omega

lemma W_shift (hP : ∀ i, P (i + n) = P i + D) (i : ℤ) : W n P (i + n) = W n P i + D := by
  obtain ⟨t, t1, t2, ht⟩ := W_mem n P i
  obtain ⟨s, s1, s2, hs⟩ := W_mem n P (i + n)
  have a1 := W_le (n := n) P (i := i + n) (t := t + n) (by omega) (by omega)
  have a2 := W_le (n := n) P (i := i) (t := s - n) (by omega) (by omega)
  have a3 := hP t
  have a4 := hP (s - n)
  rw [sub_add_cancel] at a4
  omega

lemma step_fact (hP : ∀ i, P (i + n) = P i + D) (i : ℤ) (h : W n P (i + 1) ≠ W n P i) :
    (0 < D → P i = W n P i) ∧ (D < 0 → W n P (i + 1) = P i + D) := by
  have hn := npos (n := n)
  have e1 := hP i
  obtain ⟨t, t1, t2, ht⟩ := W_mem n P i
  obtain ⟨s, s1, s2, hs⟩ := W_mem n P (i + 1)
  have a2 := W_le (n := n) P (i := i + 1) (t := i + n) (by omega) (by omega)
  have a3 := W_le (n := n) P (i := i) (t := i) le_rfl (by omega)
  have b1 : i < t → W n P (i + 1) ≤ P t := fun h => W_le P (by omega) (by omega)
  have b2 : s < i + n → W n P i ≤ P s := fun h => W_le P (by omega) h
  have b3 : t = i → P t = P i := fun h => by rw [h]
  have b4 : s = i + n → P s = P (i + n) := fun h => by rw [h]
  omega

/-- new partial sums -/
def P' (n : ℕ) [NeZero n] (P : ℤ → ℤ) (i : ℤ) : ℤ := P i - W n P i - W n P (i + 1)

lemma W_new (hP : ∀ i, P (i + n) = P i + D) (j : ℤ) : W n (P' n P) j = - W n P j - D := by
  have hn := npos (n := n)
  apply le_antisymm
  · -- the bound is attained
    suffices h : ∃ l, j ≤ l ∧ l < j + n ∧ P' n P l = - W n P j - D by
      obtain ⟨l, h1, h2, h3⟩ := h
      rw [← h3]; exact W_le _ h1 h2
    have hsh := W_shift hP j
    rcases lt_trichotomy D 0 with hD | hD | hD
    · have hex : ∃ k : ℕ, W n P (j + k) ≠ W n P j := ⟨n, by omega⟩
      classical
      have h1 := Nat.find_spec hex
      have h2 := fun m => Nat.find_min hex (m := m)
      have h3 : Nat.find hex ≤ n := Nat.find_min' hex (by omega)
      set k := Nat.find hex
      have hk : k ≠ 0 := by intro h; rw [h] at h1; simp at h1
      have h4 := h2 (k - 1) (by omega)
      push Not at h4
      have e : j + ((k - 1 : ℕ) : ℤ) + 1 = j + k := by omega
      have h5 := (step_fact hP (j + ((k - 1 : ℕ) : ℤ)) (by rw [e, h4]; exact h1)).2 hD
      refine ⟨j + ((k - 1 : ℕ) : ℤ), by omega, by omega, ?_⟩
      unfold P'; omega
    · obtain ⟨t, t1, t2, ht⟩ := W_mem n P j
      have key : ∀ i, j ≤ i → i ≤ j + n → W n P i = W n P j := by
        intro i hi1 hi2
        obtain ⟨r, r1, r2, hr⟩ := W_mem n P i
        have c1 : r < j + n → W n P j ≤ P r := fun h => W_le P (by omega) h
        have c2 : j + n ≤ r → W n P j ≤ P (r - n) := fun h => W_le P (by omega) (by omega)
        have c3 := hP (r - n)
        rw [sub_add_cancel] at c3
        have c4 : i ≤ t → W n P i ≤ P t := fun h => W_le P h (by omega)
        have c5 : t < i → W n P i ≤ P (t + n) := fun h => W_le P (by omega) (by omega)
        have c6 := hP t
        omega
      refine ⟨t, t1, t2, ?_⟩
      have k1 := key t t1 (by omega)
      have k2 := key (t + 1) (by omega) (by omega)
      unfold P'; omega
    · have hex : ∃ k : ℕ, W n P (j + k) = W n P (j + n) := ⟨n, rfl⟩
      classical
      have h1 := Nat.find_spec hex
      have h2 := fun m => Nat.find_min hex (m := m)
      have h3 : Nat.find hex ≤ n := Nat.find_min' hex rfl
      set k := Nat.find hex
      have hk : k ≠ 0 := by intro h; rw [h] at h1; simp at h1; omega
      have h4 := h2 (k - 1) (by omega)
      have e : j + ((k - 1 : ℕ) : ℤ) + 1 = j + k := by omega
      have h5 := (step_fact hP (j + ((k - 1 : ℕ) : ℤ)) (by rw [e, h1]; exact fun h => h4 h.symm)).1 hD
      refine ⟨j + ((k - 1 : ℕ) : ℤ), by omega, by omega, ?_⟩
      unfold P'; rw [e]; omega
  · obtain ⟨l, l1, l2, hl⟩ := W_mem n (P' n P) j
    rw [hl]
    obtain ⟨t, t1, t2, ht⟩ := W_mem n P j
    have a1 := W_le (n := n) P (i := l) (t := l) le_rfl (by omega)
    have a2 := W_le (n := n) P (i := l + 1) (t := l + n) (by omega) (by omega)
    have b1 : t < l → W n P (l + 1) ≤ P (t + n) := fun h => W_le P (by omega) (by omega)
    have b2 : l < t → W n P l ≤ P t := fun h => W_le P (by omega) (by omega)
    have b3 : t = l → P t = P l := fun h => by rw [h]
    have e1 := hP t
    have e2 := hP l
    unfold P'; omega

/-- new differences -/
def Dn (n : ℕ) [NeZero n] (P : ℤ → ℤ) (i : ℤ) : ℤ := W n P (i - 1) - W n P (i + 1) + (P i - P (i - 1))

lemma Dn_eq (i : ℤ) : Dn n P i = P' n P i - P' n P (i - 1) := by
  unfold Dn P'; rw [sub_add_cancel]; ring

lemma F1 (hP : ∀ i, P (i + n) = P i + D) (i : ℤ) :
    min 0 (Dn n P i) = min 0 (P i - P (i - 1)) + W n P i - W n P (i + 1) := by
  have := star hP i
  unfold Dn; omega

lemma F2 (hP : ∀ i, P (i + n) = P i + D) (i : ℤ) :
    max 0 (Dn n P (i + 1)) = max 0 (P (i + 1) - P i) + W n P i - W n P (i + 1) := by
  have := star hP (i + 1)
  simp only [add_sub_cancel_right] at this
  unfold Dn; simp only [add_sub_cancel_right]; omega

lemma const_of_step {g : ℤ → ℤ} (h : ∀ i, g i = g (i - 1)) (i : ℤ) : g i = g 0 := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [h, add_sub_cancel_right, ih]
  | pred k ih => rw [← ih]; exact (h _).symm

/-- applying the construction twice gives the first differences back -/
lemma twice (hP : ∀ i, P (i + n) = P i + D) {R : ℤ → ℤ}
    (hR : ∀ i, R i - R (i - 1) = Dn n P i) (i : ℤ) : Dn n R i = P i - P (i - 1) := by
  have hc : ∀ i, R i = P' n P i + (R 0 - P' n P 0) := by
    intro i
    have := const_of_step (g := fun i => R i - P' n P i) (fun i => by
      have h1 := hR i
      rw [Dn_eq] at h1
      omega) i
    omega
  have hW : ∀ i, W n R i = W n (P' n P) i + (R 0 - P' n P 0) := by
    intro i
    obtain ⟨t, t1, t2, ht⟩ := W_mem n R i
    obtain ⟨s, s1, s2, hs⟩ := W_mem n (P' n P) i
    have a1 := W_le (n := n) R s1 s2
    have a2 := W_le (n := n) (P' n P) t1 t2
    have := hc t
    have := hc s
    omega
  unfold Dn
  rw [hW, hW, hR, W_new hP, W_new hP]
  unfold Dn; ring

/-- partial sums of a two-sided sequence -/
def PS (f : ℤ → ℤ) (i : ℤ) : ℤ :=
  if 0 ≤ i then ∑ t ∈ Finset.range i.toNat, f (t + 1) else
    -∑ t ∈ Finset.range (-i).toNat, f (-(t : ℤ))

lemma PS_step (f : ℤ → ℤ) (i : ℤ) : PS f i - PS f (i - 1) = f i := by
  unfold PS
  rcases lt_trichotomy i 0 with h | h | h
  · rw [if_neg (by omega), if_neg (by omega)]
    have e : (-(i - 1)).toNat = (-i).toNat + 1 := by omega
    rw [e, Finset.sum_range_succ, show -(((-i).toNat : ℕ) : ℤ) = i by omega]; ring
  · subst h; simp
  · rw [if_pos (by omega), if_pos (by omega)]
    have e : i.toNat = (i - 1).toNat + 1 := by omega
    rw [e, Finset.sum_range_succ, show (((i - 1).toNat : ℕ) : ℤ) + 1 = i by omega]; ring

/-- periodic extension, `ext δ (k+1) = δ k` for `0 ≤ k < n` -/
def ext (δ : Fin n → ℤ) (i : ℤ) : ℤ :=
  δ ⟨((i - 1) % n).toNat, by
    have := npos (n := n)
    have h1 := Int.emod_lt_of_pos (i - 1) this
    have h2 := Int.emod_nonneg (i - 1) this.ne'
    omega⟩

lemma ext_fin (δ : Fin n → ℤ) (k : Fin n) : ext δ ((k : ℕ) + 1) = δ k := by
  unfold ext
  congr 1
  ext
  simp only [add_sub_cancel_right]
  rw [Int.emod_eq_of_lt (by omega) (by have := k.2; omega)]
  simp

lemma ext_per (δ : Fin n → ℤ) (i : ℤ) : ext δ (i + n) = ext δ i := by
  unfold ext
  congr 1
  ext
  simp only
  rw [show i + (n : ℤ) - 1 = (i - 1) + n by ring, Int.add_emod_right]

lemma PS_per (δ : Fin n → ℤ) (i : ℤ) : PS (ext δ) (i + n) = PS (ext δ) i + ∑ k, δ k := by
  have h := const_of_step (g := fun i => PS (ext δ) (i + n) - PS (ext δ) i) (fun i => by
    have h1 := PS_step (ext δ) i
    have h2 := PS_step (ext δ) (i + n)
    rw [ext_per] at h2
    rw [show i + (n : ℤ) - 1 = i - 1 + n by ring] at h2
    omega) i
  have h0 : PS (ext δ) (0 + n) - PS (ext δ) 0 = ∑ k, δ k := by
    have : (0 : ℤ) ≤ 0 + n := by omega
    unfold PS
    rw [if_pos this, if_pos le_rfl]
    simp only [zero_add, Int.toNat_natCast, Int.toNat_zero, Finset.range_zero, Finset.sum_empty,
      sub_zero]
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun k _ => ext_fin δ k
  omega

/-- the involution on differences -/
def Phi (δ : Fin n → ℤ) : Fin n → ℤ := fun k => Dn n (PS (ext δ)) ((k : ℕ) + 1)

lemma ext_Phi (δ : Fin n → ℤ) (i : ℤ) : ext (Phi δ) i = Dn n (PS (ext δ)) i := by
  have hn := npos (n := n)
  have hper : Function.Periodic (Dn n (PS (ext δ))) (n : ℤ) := by
    intro i
    have h1 := W_shift (PS_per δ) (i - 1)
    have h2 := W_shift (PS_per δ) (i + 1)
    have h3 := PS_per δ i
    have h4 := PS_per δ (i - 1)
    unfold Dn
    rw [show i + (n : ℤ) - 1 = i - 1 + n by ring, show i + (n : ℤ) + 1 = i + 1 + n by ring]
    omega
  have h2 := Int.emod_nonneg (i - 1) hn.ne'
  have h3 := Int.emod_add_mul_ediv (i - 1) n
  unfold ext Phi
  simp only
  rw [Int.toNat_of_nonneg h2]
  have h4 := hper.int_mul ((i - 1) / n) ((i - 1) % n + 1)
  rw [← h4]
  congr 1
  push_cast
  linarith

lemma Phi_Phi (δ : Fin n → ℤ) : Phi (Phi δ) = δ := by
  funext k
  have h := twice (n := n) (PS_per δ) (R := PS (ext (Phi δ)))
    (fun i => by rw [PS_step, ext_Phi]) ((k : ℕ) + 1)
  rw [PS_step, ext_fin] at h
  exact h

lemma tele (f : ℤ → ℤ) : ∑ k : Fin n, (f ((k : ℕ) + 1) - f ((k : ℕ) + 1 + 1)) = f 1 - f (1 + n) := by
  have := Finset.sum_range (fun k : ℕ => f ((k : ℤ) + 1) - f ((k : ℤ) + 1 + 1)) (n := n)
  rw [← this]
  have h := Finset.sum_range_sub' (fun k : ℕ => f ((k : ℤ) + 1)) n
  push_cast at h
  rw [h]; simp [add_comm]

/-- the shift of `κ` -/
def w (δ : Fin n → ℤ) (k : Fin n) : ℤ :=
  W n (PS (ext δ)) ((k : ℕ) + 1) - W n (PS (ext δ)) ((k : ℕ) + 1 + 1)

lemma w_sum (δ : Fin n → ℤ) : ∑ k, w δ k = -∑ k, δ k := by
  unfold w
  rw [tele (W n (PS (ext δ))), W_shift (PS_per δ)]; ring

lemma Phi_min (δ : Fin n → ℤ) (k : Fin n) : min 0 (Phi δ k) = min 0 (δ k) + w δ k := by
  have h := F1 (PS_per δ) ((k : ℕ) + 1)
  rw [PS_step, ext_fin] at h
  unfold Phi w; rw [h]; ring

lemma Phi_max (δ : Fin n → ℤ) (k l : Fin n) (hkl : (k : ℕ) + 1 = l) :
    max 0 (Phi δ l) = max 0 (δ l) + w δ k := by
  have h := F2 (PS_per δ) ((k : ℕ) + 1)
  have h2 := PS_step (ext δ) ((k : ℕ) + 1 + 1)
  have e : ((k : ℕ) : ℤ) + 1 = (l : ℕ) := by omega
  rw [add_sub_cancel_right] at h2
  rw [h2] at h
  unfold Phi w
  rw [e] at h ⊢
  rw [ext_fin] at h
  rw [h]; ring

lemma Phi_sum (δ : Fin n → ℤ) : ∑ k, Phi δ k = -∑ k, δ k := by
  -- `x = min 0 x + max 0 x`, and the sums are read off from the partial sums
  have h : ∀ k : Fin n, Phi δ k = δ k + w δ k + (W n (PS (ext δ)) ((k : ℕ) + 1 - 1) -
      W n (PS (ext δ)) ((k : ℕ) + 1 + 1 - 1)) := by
    intro k
    have h2 := PS_step (ext δ) ((k : ℕ) + 1)
    rw [ext_fin] at h2
    unfold Phi w Dn
    rw [h2, add_sub_cancel_right ((k : ℕ) + 1 : ℤ) 1]; ring
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, Finset.sum_add_distrib, w_sum,
    tele (fun i => W n (PS (ext δ)) (i - 1))]
  · have := W_shift (PS_per δ) 0
    simp only [add_sub_cancel_left, sub_self]
    rw [zero_add] at this
    rw [this]; ring

/-- the bijection of weights -/
def psi (μ : Fin n → ℤ) : (Fin n → ℤ) ≃ (Fin n → ℤ) where
  toFun ν := μ + Phi (ν - μ)
  invFun ν := μ + Phi (ν - μ)
  left_inv ν := by simp [Phi_Phi]
  right_inv ν := by simp [Phi_Phi]

lemma pieri_zero {a b : ℤ} {μ ν : Fin n → ℤ} (h : ∑ i, ν i - ∑ i, μ i ≠ a - b) :
    pieri a b μ ν = 0 := by
  unfold pieri
  have : IsEmpty {κ : Fin n → ℤ // HStrip μ κ b ∧ HStrip ν κ a} :=
    ⟨fun κ => h (by have h1 := κ.2.1.2.2; have h2 := κ.2.2.2.2; omega)⟩
  simp

lemma strips {a b : ℤ} {μ δ κ : Fin n → ℤ} (hs : ∑ i, δ i = a - b) :
    (HStrip μ κ b ∧ HStrip (μ + δ) κ a) ↔
      (HStrip μ (κ + w δ) a ∧ HStrip (μ + Phi δ) (κ + w δ) b) := by
  have s1 := w_sum δ
  have s2 := Phi_sum δ
  simp only [HStrip, Pi.add_apply, Finset.sum_add_distrib]
  constructor
  · rintro ⟨⟨u1, l1, e1⟩, u2, l2, e2⟩
    refine ⟨⟨fun i => ?_, fun i j h => ?_, by omega⟩, fun i => ?_, fun i j h => ?_, by omega⟩
    · have := Phi_min δ i; have := u1 i; have := u2 i; omega
    · have := Phi_max δ i j h; have := l1 i j h; have := l2 i j h; omega
    · have := Phi_min δ i; have := u1 i; have := u2 i; omega
    · have := Phi_max δ i j h; have := l1 i j h; have := l2 i j h; omega
  · rintro ⟨⟨u1, l1, e1⟩, u2, l2, e2⟩
    refine ⟨⟨fun i => ?_, fun i j h => ?_, by omega⟩, fun i => ?_, fun i j h => ?_, by omega⟩
    · have := Phi_min δ i; have := u1 i; have := u2 i; omega
    · have := Phi_max δ i j h; have := l1 i j h; have := l2 i j h; omega
    · have := Phi_min δ i; have := u1 i; have := u2 i; omega
    · have := Phi_max δ i j h; have := l1 i j h; have := l2 i j h; omega

lemma pieri_psi (a b : ℤ) (μ ν : Fin n → ℤ) : pieri a b μ ν = pieri b a μ (psi μ ν) := by
  have e : ∑ i, (ν - μ) i = ∑ i, ν i - ∑ i, μ i := by simp
  have s2 := Phi_sum (ν - μ)
  have e2 : ∑ i, psi μ ν i = ∑ i, μ i + ∑ i, Phi (ν - μ) i := by
    simp [psi, Finset.sum_add_distrib]
  by_cases h : ∑ i, ν i - ∑ i, μ i = a - b
  · unfold pieri
    congr 1
    have hν : μ + (ν - μ) = ν := by simp
    refine Nat.card_congr ((Equiv.addRight (w (ν - μ))).subtypeEquiv fun κ => ?_)
    have := strips (μ := μ) (δ := ν - μ) (κ := κ) (a := a) (b := b) (by rw [e, h])
    rw [hν] at this
    exact this
  · rw [pieri_zero h, pieri_zero (by omega)]

lemma pieri_dom {a b : ℤ} {μ ν : Fin n → ℤ} (h : pieri a b μ ν ≠ 0) : Antitone ν := by
  unfold pieri at h
  have h' : Nat.card {κ : Fin n → ℤ // HStrip μ κ b ∧ HStrip ν κ a} ≠ 0 := by exact_mod_cast h
  obtain ⟨⟨κ, hκ⟩⟩ := (Nat.card_ne_zero.mp h').1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  exact (hκ.2.2.1 i.castSucc i.succ (by simp)).trans (hκ.2.1 _)

lemma lr_dom {l₁ l₂ l₃ : ℤ} {μ ν : Fin n → ℤ} (h : lr l₁ l₂ l₃ μ ν ≠ 0) : Antitone ν := by
  have h1 : Antitone (fun i => ν i - l₂) := by
    unfold lr at h
    by_cases h2 : pieri (l₁ - l₂) (l₂ - l₃) μ (fun i => ν i - l₂) = 0
    · exact pieri_dom (fun h3 => h (by rw [h2, h3]; ring))
    · exact pieri_dom h2
  intro i j hij
  have := h1 hij
  simp only at this
  omega
end seq

end KA2005

open KA2005 OMA.S_arxiv_2005_09877_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2005_09877_c2.main := by
  intro n l₁ l₂ l₃ μ hn _ _ _
  have : NeZero n := ⟨by omega⟩
  let sh : ℤ → (Fin n → ℤ) ≃ (Fin n → ℤ) := fun c => Equiv.subRight (fun _ => c)
  let φ : (Fin n → ℤ) ≃ (Fin n → ℤ) := (sh l₂).trans ((psi μ).trans (sh l₂))
  have hφ : ∀ ν, lr l₁ l₂ l₃ μ ν = lr (-l₃) (-l₂) (-l₁) μ (φ ν) := by
    intro ν
    have e : (fun i => φ ν i - -l₂) = psi μ (fun i => ν i - l₂) := by
      funext i
      simp [φ, sh, Equiv.subRight]
      rfl
    unfold lr
    rw [e, pieri_psi, pieri_psi (l₁ - l₂ - 1)]
    congr 2 <;> ring
  refine ⟨⟨φ, hφ⟩, fun ν h => lr_dom h, fun ν h => lr_dom h, fun c hc => ?_⟩
  have : {ν : Fin n → ℤ | Antitone ν ∧ lr (-l₃) (-l₂) (-l₁) μ ν = c} =
      φ '' {ν : Fin n → ℤ | Antitone ν ∧ lr l₁ l₂ l₃ μ ν = c} := by
    ext ν
    constructor
    · rintro ⟨-, h⟩
      have h1 : lr l₁ l₂ l₃ μ (φ.symm ν) = c := by rw [hφ]; simpa using h
      exact ⟨φ.symm ν, ⟨lr_dom (by rw [h1]; exact hc), h1⟩, by simp⟩
    · rintro ⟨ν', ⟨-, h⟩, rfl⟩
      have h1 : lr (-l₃) (-l₂) (-l₁) μ (φ ν') = c := by rw [← hφ]; exact h
      exact ⟨lr_dom (by rw [h1]; exact hc), h1⟩
  rw [this, Set.ncard_image_of_injective _ φ.injective]
