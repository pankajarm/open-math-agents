import OMAStatements.S_arxiv_2511_17811_c2
import Mathlib

namespace MorseOrb

open OMA.S_arxiv_2511_17811_c2

/-- The differential of the interval with a weight `w j` on the minimum `m_j`. -/
def gen (k : ℕ) (w : Fin (k + 1) → ℤ) : (Fin k → ℤ) →ₗ[ℤ] (Fin (k + 1) → ℤ) :=
  ∑ i : Fin k, (LinearMap.proj (R := ℤ) (φ := fun _ : Fin k => ℤ) i).smulRight
    (w i.succ • Pi.single i.succ 1 - w i.castSucc • Pi.single i.castSucc 1)

lemma coinv_eq (k : ℕ) : coinvInterval k = gen k (fun _ => 1) := by
  simp [coinvInterval, gen]

lemma inv_eq (k : ℕ) : invInterval k = gen k (stabOrder k) := rfl

lemma gen_apply (k : ℕ) (w : Fin (k + 1) → ℤ) (F : ℕ → ℤ) (h0 : F 0 = 0) (h1 : F (k + 1) = 0)
    (j : Fin (k + 1)) :
    gen k w (fun i => F (i.val + 1)) j = w j * (F j - F (j.val + 1)) := by
  have e1 := Fin.sum_univ_succ (fun j' : Fin (k + 1) => if j' = j then F j' * w j' else 0)
  have e2 := Fin.sum_univ_castSucc
    (fun j' : Fin (k + 1) => if j' = j then F (j'.val + 1) * w j' else 0)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.val_zero, h0, zero_mul, ite_self,
    zero_add, Fin.val_succ] at e1
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.val_last, h1, zero_mul, ite_self,
    add_zero, Fin.val_castSucc] at e2
  have : gen k w (fun i => F (i.val + 1)) j =
      (∑ i : Fin k, if i.succ = j then F (i.val + 1) * w i.succ else 0) -
        ∑ i : Fin k, if i.castSucc = j then F (i.val + 1) * w i.castSucc else 0 := by
    rw [← Finset.sum_sub_distrib]
    simp only [gen, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, mul_sub]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eq_comm (a := j)]
  rw [this, ← e1, ← e2]; ring

lemma exists_F (k : ℕ) (c : Fin k → ℤ) :
    ∃ F : ℕ → ℤ, F 0 = 0 ∧ F (k + 1) = 0 ∧ c = fun i => F (i.val + 1) := by
  refine ⟨fun n => if h : 0 < n ∧ n - 1 < k then c ⟨n - 1, h.2⟩ else 0, by simp, by simp, ?_⟩
  funext i
  simp

lemma gen_ker (k : ℕ) (w : Fin (k + 1) → ℤ) (hw : ∀ j, w j ≠ 0) :
    LinearMap.ker (gen k w) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro c hc
  obtain ⟨F, h0, h1, rfl⟩ := exists_F k c
  have hF : ∀ n, n ≤ k → F n = 0 := by
    intro n
    induction n with
    | zero => intro _; exact h0
    | succ n ih =>
      intro hn
      have h2 := congrFun hc ⟨n, by omega⟩
      rw [gen_apply k w F h0 h1] at h2
      have h3 := (mul_eq_zero.mp h2).resolve_left (hw _)
      simp only [ih (by omega)] at h3
      linarith
  funext i
  exact hF _ i.isLt

/-- Negative partial sums. -/
def part {m : ℕ} (y : Fin m → ℤ) (n : ℕ) : ℤ := -∑ j : Fin m, if j.val < n then y j else 0

lemma part_zero {m : ℕ} (y : Fin m → ℤ) : part y 0 = 0 := by simp [part]

lemma part_top {m : ℕ} (y : Fin m → ℤ) (hy : ∑ j, y j = 0) : part y m = 0 := by simp [part, hy]

lemma part_step {m : ℕ} (y : Fin m → ℤ) (j : Fin m) : part y j - part y (j.val + 1) = y j := by
  have : y j = ∑ i : Fin m, if i = j then y i else 0 := by simp
  rw [this, part, part, neg_sub_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (i = j) ↔ i.val = j.val := Fin.ext_iff
  rcases lt_trichotomy i.val j.val with h1 | h1 | h1
  · rw [if_pos (by omega), if_pos h1, if_neg (by rw [h]; omega)]; ring
  · rw [if_pos (by omega), if_neg (by omega), if_pos (h.mpr h1)]; ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by rw [h]; omega)]; ring

lemma gen_range (k : ℕ) (w y : Fin (k + 1) → ℤ) (hy : ∑ j, y j = 0) :
    (fun j => w j * y j) ∈ LinearMap.range (gen k w) := by
  refine ⟨fun i => part y (i.val + 1), ?_⟩
  funext j
  rw [gen_apply k w (part y) (part_zero y) (part_top y hy), part_step]

lemma telescope (k : ℕ) (F : ℕ → ℤ) (h0 : F 0 = 0) (h1 : F (k + 1) = 0) :
    ∑ j : Fin (k + 1), (F j - F (j.val + 1)) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun n => F n - F (n + 1)), Finset.sum_range_sub', h0, h1, sub_zero]

def total (m : ℕ) : (Fin m → ℤ) →ₗ[ℤ] ℤ := ∑ j, LinearMap.proj j

lemma total_apply (m : ℕ) (x : Fin m → ℤ) : total m x = ∑ j, x j := by
  simp [total, LinearMap.sum_apply]

lemma total_surj (m : ℕ) [NeZero m] : Function.Surjective (total m) := fun a =>
  ⟨Pi.single 0 a, by rw [total_apply]; simp⟩

lemma interval_range (k : ℕ) : LinearMap.range (coinvInterval k) = LinearMap.ker (total (k + 1)) := by
  rw [coinv_eq]
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    obtain ⟨F, h0, h1, rfl⟩ := exists_F k c
    rw [LinearMap.mem_ker, total_apply]
    simp only [gen_apply k _ F h0 h1, one_mul]
    exact telescope k F h0 h1
  · intro x hx
    rw [LinearMap.mem_ker, total_apply] at hx
    simpa using gen_range k (fun _ => 1) x hx

/-! ### The invariant complex -/

def dual (k : ℕ) (j : Fin (k + 1)) : ℤ := if j = 0 ∨ j = Fin.last k then 1 else 2

lemma dual_stab (k : ℕ) (j : Fin (k + 1)) : dual k j * stabOrder k j = 2 := by
  unfold dual stabOrder; split_ifs <;> norm_num

def invMap (k : ℕ) : (Fin (k + 1) → ℤ) →ₗ[ℤ] (ℤ × ZMod 2) :=
  (∑ j, dual k j • LinearMap.proj j).prod
    ((Int.castAddHom (ZMod 2)).toIntLinearMap.comp (LinearMap.proj (Fin.last k)))

lemma invMap_apply (k : ℕ) (x : Fin (k + 1) → ℤ) :
    invMap k x = (∑ j, dual k j * x j, ((x (Fin.last k) : ℤ) : ZMod 2)) := by
  simp [invMap]

lemma stab_last (k : ℕ) : stabOrder k (Fin.last k) = 2 := by simp [stabOrder]

lemma stab_zero (k : ℕ) : stabOrder k 0 = 2 := by simp [stabOrder]

lemma inv_surj (k : ℕ) [NeZero k] : Function.Surjective (invMap k) := by
  rintro ⟨a, b⟩
  have h0 : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro h; have := congrArg Fin.val h; simp at this; exact NeZero.ne k this.symm
  refine ⟨Pi.single 0 (a - b.val) + Pi.single (Fin.last k) (b.val : ℤ), ?_⟩
  rw [invMap_apply]
  ext
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [dual]
  · simp [h0.symm]

lemma inv_range (k : ℕ) [NeZero k] :
    LinearMap.range (invInterval k) = LinearMap.ker (invMap k) := by
  rw [inv_eq]
  have h0 : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro h; have := congrArg Fin.val h; simp at this; exact NeZero.ne k this.symm
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    obtain ⟨F, h0, h1, rfl⟩ := exists_F k c
    rw [LinearMap.mem_ker, invMap_apply]
    ext
    · simp only [gen_apply k _ F h0 h1, ← mul_assoc, dual_stab, ← Finset.mul_sum]
      rw [telescope k F h0 h1]; simp
    · simp only [gen_apply k _ F h0 h1, stab_last]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]; rfl
  · intro x hx
    rw [LinearMap.mem_ker, invMap_apply, Prod.mk_eq_zero] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hl : (2 : ℤ) ∣ x (Fin.last k) := by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hx2
    have hz : (2 : ℤ) ∣ x 0 := by
      have e : x 0 = (∑ j, dual k j * x j) - x (Fin.last k) -
          ∑ j ∈ (Finset.univ.erase 0).erase (Fin.last k), dual k j * x j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1))),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0.symm, Finset.mem_univ _⟩)]
        simp [dual]
        ring
      rw [e, hx1]
      refine dvd_sub (dvd_sub (dvd_zero _) hl) (Finset.dvd_sum fun j hj => ?_)
      have h1 := Finset.ne_of_mem_erase hj
      have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      have : dual k j = 2 := by simp [dual, h1, h2]
      rw [this]; exact dvd_mul_right _ _
    have hd : ∀ j, stabOrder k j ∣ x j := by
      intro j
      by_cases h1 : j = 0
      · rw [h1, stab_zero]; exact hz
      by_cases h2 : j = Fin.last k
      · rw [h2, stab_last]; exact hl
      · have : stabOrder k j = 1 := by simp [stabOrder, h1, h2]
        rw [this]; exact one_dvd _
    choose y hy using hd
    have hs : ∑ j, y j = 0 := by
      have : ∑ j, dual k j * x j = 2 * ∑ j, y j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hy j, ← mul_assoc, dual_stab]
      rw [this] at hx1; omega
    have := gen_range k (stabOrder k) y hs
    rwa [show (fun j => stabOrder k j * y j) = x from funext fun j => (hy j).symm] at this

/-! ### The circle -/

lemma circle_apply (k : ℕ) [NeZero k] (c : Fin k → ℤ) (j : Fin k) :
    coinvCircle k c (j + 1) = c j - c (j + 1) := by
  simp only [coinvCircle, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, mul_sub, add_left_inj, Finset.sum_sub_distrib]
  simp

lemma shift_ext (k : ℕ) [NeZero k] (x y : Fin k → ℤ) (h : ∀ j, x (j + 1) = y (j + 1)) : x = y := by
  funext j
  have := h (j - 1)
  rwa [sub_add_cancel] at this

lemma circle_range (k : ℕ) [NeZero k] :
    LinearMap.range (coinvCircle k) = LinearMap.ker (total k) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker, total_apply, ← Equiv.sum_comp (Equiv.addRight (1 : Fin k))]
    simp only [Equiv.coe_addRight, circle_apply, Finset.sum_sub_distrib]
    rw [show ∑ j, c (j + 1) = ∑ j, c j from Equiv.sum_comp (Equiv.addRight (1 : Fin k)) c, sub_self]
  · intro x hx
    rw [LinearMap.mem_ker, total_apply] at hx
    refine ⟨fun i => part x (i.val + 1), shift_ext k _ _ fun j => ?_⟩
    rw [circle_apply, ← part_step x (j + 1)]
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := NeZero.pos k; omega⟩
    rw [Fin.val_add_one]
    split_ifs with h
    · subst h; rw [part_zero, Fin.val_last, part_top x hx]
    · rfl

lemma circle_const (k : ℕ) [NeZero k] (c : Fin k → ℤ) (hc : coinvCircle k c = 0) (j : Fin k) :
    c j = c 0 := by
  have h : ∀ n : ℕ, c (Fin.ofNat k n) = c 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h1 := congrFun hc (Fin.ofNat k n + 1)
      rw [circle_apply] at h1
      have h2 : Fin.ofNat k (n + 1) = Fin.ofNat k n + 1 := by
        ext; simp [Fin.val_add]
      rw [h2, ← ih]
      simp only [Pi.zero_apply] at h1
      linarith
  have := h j.val
  rwa [show Fin.ofNat k j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)] at this

end MorseOrb

open MorseOrb OMA.S_arxiv_2511_17811_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_17811_c2.main := by
  intro k _
  refine ⟨⟨⟨?_⟩, ?_⟩, ⟨⟨?_⟩, ⟨?_⟩⟩, ⟨⟨?_⟩, ?_⟩⟩
  · exact (Submodule.quotEquivOfEq _ _ (interval_range k)).trans
      ((total (k + 1)).quotKerEquivOfSurjective (total_surj (k + 1)))
  · rw [coinv_eq]; exact gen_ker k _ fun _ => one_ne_zero
  · exact (Submodule.quotEquivOfEq _ _ (circle_range k)).trans
      ((total k).quotKerEquivOfSurjective (total_surj k))
  · refine LinearEquiv.ofBijective
      ((LinearMap.proj (R := ℤ) (φ := fun _ : Fin k => ℤ) 0).comp
        (LinearMap.ker (coinvCircle k)).subtype) ⟨?_, fun a => ?_⟩
    · intro c d h
      have h' : c.1 0 = d.1 0 := h
      apply Subtype.ext
      funext j
      rw [circle_const k c.1 c.2, circle_const k d.1 d.2, h']
    · refine ⟨⟨fun _ => a, ?_⟩, rfl⟩
      rw [LinearMap.mem_ker]
      refine shift_ext k _ _ fun j => ?_
      rw [circle_apply]; simp
  · exact (Submodule.quotEquivOfEq _ _ (inv_range k)).trans
      ((invMap k).quotKerEquivOfSurjective (inv_surj k))
  · rw [inv_eq]
    refine gen_ker k _ fun j => ?_
    unfold stabOrder; split_ifs <;> norm_num
