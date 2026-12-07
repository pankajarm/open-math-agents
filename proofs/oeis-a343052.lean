import OMAStatements.S_oeis_a343052
import Mathlib

namespace OMA.W258
open OMA.S_oeis_a343052

def P (t : ℕ) (x : ℤ) : Prop :=
  -(t:ℤ) ≤ x ∧ x ≤ t ∧ ((t % 2 = 0 ∧ (x - t) % 4 = 0) ∨ (t % 2 = 1 ∧ (x - t - 1) % 4 ≠ 0))

instance (t : ℕ) (x : ℤ) : Decidable (P t x) := by unfold P; infer_instance

theorem gen_eq (t : ℕ) : ∀ x : ℤ, gen t x = decide (P t x) := by
  induction t with
  | zero => intro x; simp only [gen, P]; by_cases h : x = 0 <;> simp [h] <;> omega
  | succ t ih =>
    intro x
    simp only [gen, ih]
    by_cases hA : P t (x - 1) <;> by_cases hB : P t (x + 1) <;> by_cases hC : P t x <;>
      by_cases hD : P (t+1) x <;> simp only [hA, hB, hC, hD, decide_true, decide_false,
        Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, Bool.xor_true, Bool.xor_false,
        Bool.not_true, Bool.not_false] <;> simp only [P] at hA hB hC hD <;> push_cast at hA hB hC hD ⊢ <;> omega

def c (t : ℕ) : ℕ := if t % 2 = 0 then t / 2 + 1 else 3 * ((t + 1) / 2)

theorem gen_iff (t : ℕ) (x : ℤ) : gen t x = true ↔ P t x := by
  rw [gen_eq]; exact decide_eq_true_iff

theorem card_gen (t : ℕ) :
    ((Finset.Icc (-(t : ℤ)) t).filter fun x => gen t x = true).card = c t := by
  have hf : (Finset.Icc (-(t : ℤ)) t).filter (fun x => gen t x = true)
      = (Finset.range (c t)).image (fun j : ℕ =>
          if t % 2 = 0 then -(t:ℤ) + 4 * j else -(t:ℤ) + j + (j / 3 : ℕ)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, gen_iff, Finset.mem_image,
      Finset.mem_range, P, c]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (n:ℤ) = x + t := ⟨(x+t).toNat, Int.toNat_of_nonneg (by omega)⟩
      rcases Nat.mod_two_eq_zero_or_one t with ht | ht
      · refine ⟨n / 4, ?_, ?_⟩ <;> split_ifs <;> push_cast <;> omega
      · refine ⟨n - n / 4, ?_, ?_⟩ <;> split_ifs <;> push_cast <;> omega
    · rintro ⟨j, hj, rfl⟩
      split_ifs at hj ⊢ <;> push_cast <;> omega
  rw [hf, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    simp only at hij
    split_ifs at hij <;> push_cast at hij <;> omega

theorem A_eq (m : ℕ) : A265225 m = (m + 1) * ((m + 3) / 2) := by
  unfold A265225
  simp only [card_gen]
  induction m with
  | zero => simp [c]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' m
    · have e1 : (2 * a + 3) / 2 = a + 1 := by omega
      have e2 : (2 * a + 1 + 3) / 2 = a + 2 := by omega
      have e3 : c (2 * a + 1) = 3 * (a + 1) := by simp only [c]; split_ifs <;> omega
      rw [e1, e2, e3]; ring
    · have e1 : (2 * a + 1 + 3) / 2 = a + 2 := by omega
      have e2 : (2 * a + 1 + 1 + 3) / 2 = a + 2 := by omega
      have e3 : c (2 * a + 1 + 1) = a + 2 := by simp only [c]; split_ifs <;> omega
      rw [e1, e2, e3]; ring

end OMA.W258
namespace OMA.W258
open OMA.S_oeis_a343052

theorem sumIcc (n : ℕ) : (∑ x ∈ Finset.Icc 1 n, x) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]; ring

theorem rot_val {k : ℕ} (i : Fin k) :
    ((finRotate k i : Fin k) : ℕ) = if (i : ℕ) + 1 = k then 0 else (i : ℕ) + 1 := by
  cases k with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    have := i.isLt
    by_cases h : i = Fin.last n
    · subst h; simp
    · have h2 : (i : ℕ) ≠ n := fun h' => h (Fin.ext (by simpa using h'))
      rw [if_neg h, if_neg (by omega)]

theorem magic_sum (k S : ℕ) (v m : Fin k → ℕ) (h : IsMagic k v m)
    (hS : ∀ i, v i + m i + v (finRotate k i) = S) : ∑ i, v i + k * (2 * k + 1) = k * S := by
  have himg : Finset.univ.image (Sum.elim v m) = Finset.Icc 1 (2 * k) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      exact h.2.1 x
    · rw [Finset.card_image_of_injective _ h.1]
      simp only [Nat.card_Icc, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
      omega
  have h1 : ∑ x : Fin k ⊕ Fin k, Sum.elim v m x = ∑ y ∈ Finset.Icc 1 (2 * k), y := by
    rw [← himg, Finset.sum_image (fun a _ b _ hab => h.1 hab)]
  rw [Fintype.sum_sum_type] at h1
  simp only [Sum.elim_inl, Sum.elim_inr] at h1
  have h2 : ∑ i, (v i + m i + v (finRotate k i)) = k * S := by
    simp only [hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp] at h2
  have h3 := sumIcc (2 * k)
  nlinarith

theorem finset_bound (s : Finset ℕ) (h : ∀ x ∈ s, 1 ≤ x) :
    s.card * (s.card + 1) ≤ 2 * ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h' => lt_irrefl a (ha a h')
    rw [Finset.card_insert_of_notMem has, Finset.sum_insert has]
    have ha1 : 1 ≤ a := h a (Finset.mem_insert_self a s)
    have hc : s.card ≤ a - 1 := by
      have : s ⊆ Finset.Ico 1 a := fun x hx =>
        Finset.mem_Ico.mpr ⟨h x (Finset.mem_insert_of_mem hx), ha x hx⟩
      simpa using Finset.card_le_card this
    have := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    have hc' : s.card + 1 ≤ a := by omega
    nlinarith

theorem lower (k : ℕ) (hk : 0 < k) (v m : Fin k → ℕ) (h : IsMagic k v m) :
    k * ((k + 2) / 2) ≤ ∑ i, v i := by
  obtain ⟨S, hS⟩ := h.2.2
  have hsum := magic_sum k S v m h hS
  have hvinj : Function.Injective v := fun a b hab => Sum.inl_injective (h.1 hab)
  have hb := finset_bound (Finset.univ.image v) (by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    have := h.2.1 (Sum.inl y)
    simp only [Sum.elim_inl, Finset.mem_Icc] at this
    exact this.1)
  rw [Finset.card_image_of_injective _ hvinj, Finset.sum_image (fun a _ b _ hab => hvinj hab),
    Finset.card_univ, Fintype.card_fin] at hb
  -- k divides the sum
  have hdvd : k ∣ ∑ i, v i := by
    have : k ∣ ∑ i, v i + k * (2 * k + 1) := by rw [hsum]; exact dvd_mul_right _ _
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp this
  obtain ⟨q, hq⟩ := hdvd
  rw [hq] at hb ⊢
  have : k * (k + 1) ≤ k * (2 * q) := by nlinarith
  have := Nat.le_of_mul_le_mul_left this hk
  exact Nat.mul_le_mul_left _ (by omega)

end OMA.W258
namespace OMA.W258
open OMA.S_oeis_a343052

theorem mk (k S : ℕ) (V M : ℕ → ℕ)
    (hV : ∀ i j, i < k → j < k → V i = V j → i = j)
    (hM : ∀ i j, i < k → j < k → M i = M j → i = j)
    (hVM : ∀ i j, i < k → j < k → V i ≠ M j)
    (hVr : ∀ i, i < k → 1 ≤ V i ∧ V i ≤ 2 * k)
    (hMr : ∀ i, i < k → 1 ≤ M i ∧ M i ≤ 2 * k)
    (hS : ∀ i, i < k → V i + M i + V (if i + 1 = k then 0 else i + 1) = S) :
    ∃ v m : Fin k → ℕ, IsMagic k v m ∧ ∑ i, v i + k * (2 * k + 1) = k * S := by
  have hmag : IsMagic k (fun i => V i) (fun i => M i) := by
    refine ⟨?_, ?_, S, ?_⟩
    · rintro (a | a) (b | b) hab <;> simp only [Sum.elim_inl, Sum.elim_inr] at hab
      · exact congrArg Sum.inl (Fin.ext (hV _ _ a.isLt b.isLt hab))
      · exact absurd hab (hVM _ _ a.isLt b.isLt)
      · exact absurd hab.symm (hVM _ _ b.isLt a.isLt)
      · exact congrArg Sum.inr (Fin.ext (hM _ _ a.isLt b.isLt hab))
    · rintro (a | a) <;> simp only [Sum.elim_inl, Sum.elim_inr, Finset.mem_Icc]
      · exact hVr _ a.isLt
      · exact hMr _ a.isLt
    · intro i
      simp only [rot_val]
      exact hS _ i.isLt
  refine ⟨_, _, hmag, ?_⟩
  obtain ⟨S', hS'⟩ := hmag.2.2
  apply magic_sum k S _ _ hmag
  intro i
  simp only [rot_val]
  exact hS _ i.isLt

def Vo (u i : ℕ) : ℕ := if i % 2 = 0 then i / 2 + 1 else i / 2 + u + 2
def Mo (u i : ℕ) : ℕ := if i = 2 * u then 4 * u + 2 else 4 * u + 1 - i

theorem cons_odd (u : ℕ) (hu : 1 ≤ u) :
    ∃ v m : Fin (2 * u + 1) → ℕ, IsMagic (2 * u + 1) v m ∧
      ∑ i, v i = (2 * u + 1) * ((2 * u + 1 + 2) / 2) := by
  obtain ⟨v, m, h1, h2⟩ := mk (2 * u + 1) (5 * u + 4) (Vo u) (Mo u)
    (by intro i j hi hj h; unfold Vo at h; split_ifs at h <;> omega)
    (by intro i j hi hj h; unfold Mo at h; split_ifs at h <;> omega)
    (by intro i j hi hj h; unfold Vo Mo at h; split_ifs at h <;> omega)
    (by intro i hi; unfold Vo; split_ifs <;> omega)
    (by intro i hi; unfold Mo; split_ifs <;> omega)
    (by intro i hi; unfold Vo Mo; split_ifs <;> omega)
  refine ⟨v, m, h1, ?_⟩
  have : (2 * u + 1 + 2) / 2 = u + 1 := by omega
  rw [this]; nlinarith

def Ve0 (w i : ℕ) : ℕ :=
  if i = 1 then 6 * w else if i % 2 = 1 then (if i / 2 ≤ w - 1 then 2 * w + i / 2 - 1 else 2 * w + i / 2)
  else (if i / 2 ≤ w then i / 2 + 1 else if i / 2 = w + 1 then 3 * w - 1 else i / 2)
def Me0 (w i : ℕ) : ℕ :=
  if i = 0 then 4 * w + 1 else if i = 1 then 4 * w else if i + 1 = 4 * w then 6 * w + 2
  else if i ≤ 2 * w - 1 then 8 * w + 2 - i else if i = 2 * w then 6 * w + 1
  else if i = 2 * w + 1 then 4 * w + 3 else if i = 2 * w + 2 then 4 * w + 2 else 8 * w + 2 - i

set_option maxHeartbeats 4000000 in
theorem e0_a (w : ℕ) (hw : 1 ≤ w) : ∀ i j, i < 4 * w → j < 4 * w → Ve0 w i = Ve0 w j → i = j := by
  intro i j hi hj h; simp only [Ve0] at h; split_ifs at h <;> first | omega | contradiction
set_option maxHeartbeats 4000000 in
theorem e0_b (w : ℕ) (hw : 1 ≤ w) : ∀ i j, i < 4 * w → j < 4 * w → Me0 w i = Me0 w j → i = j := by
  intro i j hi hj h; simp only [Me0] at h; split_ifs at h <;> first | omega | contradiction
set_option maxHeartbeats 4000000 in
theorem e0_c (w : ℕ) (hw : 1 ≤ w) : ∀ i j, i < 4 * w → j < 4 * w → Ve0 w i ≠ Me0 w j := by
  intro i j hi hj h; simp only [Me0, Ve0] at h; split_ifs at h <;> first | omega | contradiction
set_option maxHeartbeats 4000000 in
theorem e0_d (w : ℕ) (hw : 1 ≤ w) : ∀ i, i < 4 * w → 1 ≤ Ve0 w i ∧ Ve0 w i ≤ 2 * (4 * w) := by
  intro i hi; simp only [Ve0]; split_ifs <;> first | omega | contradiction
set_option maxHeartbeats 4000000 in
theorem e0_e (w : ℕ) (hw : 1 ≤ w) : ∀ i, i < 4 * w → 1 ≤ Me0 w i ∧ Me0 w i ≤ 2 * (4 * w) := by
  intro i hi; simp only [Me0]; split_ifs <;> first | omega | contradiction
set_option maxHeartbeats 4000000 in
theorem e0_f (w : ℕ) (hw : 1 ≤ w) : ∀ i, i < 4 * w → Ve0 w i + Me0 w i + Ve0 w (if i + 1 = 4 * w then 0 else i + 1) = 10 * w + 2 := by
  intro i hi; simp only [Me0, Ve0]; split_ifs <;> first | omega | contradiction

theorem cons_e0 (w : ℕ) (hw : 1 ≤ w) :
    ∃ v m : Fin (4 * w) → ℕ, IsMagic (4 * w) v m ∧
      ∑ i, v i = (4 * w) * ((4 * w + 2) / 2) := by
  obtain ⟨v, m, h1, h2⟩ := mk (4 * w) (10 * w + 2) (Ve0 w) (Me0 w)
    (e0_a w hw) (e0_b w hw) (e0_c w hw) (e0_d w hw) (e0_e w hw) (e0_f w hw)
  refine ⟨v, m, h1, ?_⟩
  have : (4 * w + 2) / 2 = 2 * w + 1 := by omega
  rw [this]; nlinarith

def Ve1 (w i : ℕ) : ℕ :=
  if i = 1 then 6 * w + 3 else if i % 2 = 1 then (if i / 2 ≤ w + 1 then 2 * w + i / 2 else 2 * w + 1 + i / 2)
  else (if i / 2 ≤ w then i / 2 + 1 else if i / 2 = w + 1 then 3 * w + 2 else i / 2)
def Me1 (w i : ℕ) : ℕ :=
  if i = 0 then 4 * w + 3 else if i = 1 then 4 * w + 2 else if i + 1 = 4 * w + 2 then 6 * w + 5
  else if i ≤ 2 * w then 8 * w + 6 - i else if i = 2 * w + 1 then 4 * w + 5
  else if i = 2 * w + 2 then 4 * w + 4 else if i = 2 * w + 3 then 6 * w + 4 else 8 * w + 6 - i

set_option maxHeartbeats 4000000 in
theorem e1_a (w : ℕ) (hw : 2 ≤ w) : ∀ i j, i < 4 * w + 2 → j < 4 * w + 2 → Ve1 w i = Ve1 w j → i = j := by
  intro i j hi hj h; simp only [Ve1] at h; split_ifs at h <;> first | omega | contradiction
set_option maxHeartbeats 4000000 in
theorem e1_b (w : ℕ) (hw : 2 ≤ w) : ∀ i j, i < 4 * w + 2 → j < 4 * w + 2 → Me1 w i = Me1 w j → i = j := by
  intro i j hi hj h; simp only [Me1] at h; split_ifs at h <;> first | omega | contradiction
set_option maxHeartbeats 4000000 in
theorem e1_c (w : ℕ) (hw : 2 ≤ w) : ∀ i j, i < 4 * w + 2 → j < 4 * w + 2 → Ve1 w i ≠ Me1 w j := by
  intro i j hi hj h; simp only [Me1, Ve1] at h; split_ifs at h <;> first | omega | contradiction
set_option maxHeartbeats 4000000 in
theorem e1_d (w : ℕ) (hw : 2 ≤ w) : ∀ i, i < 4 * w + 2 → 1 ≤ Ve1 w i ∧ Ve1 w i ≤ 2 * (4 * w + 2) := by
  intro i hi; simp only [Ve1]; split_ifs <;> first | omega | contradiction
set_option maxHeartbeats 4000000 in
theorem e1_e (w : ℕ) (hw : 2 ≤ w) : ∀ i, i < 4 * w + 2 → 1 ≤ Me1 w i ∧ Me1 w i ≤ 2 * (4 * w + 2) := by
  intro i hi; simp only [Me1]; split_ifs <;> first | omega | contradiction
set_option maxHeartbeats 4000000 in
theorem e1_f (w : ℕ) (hw : 2 ≤ w) : ∀ i, i < 4 * w + 2 → Ve1 w i + Me1 w i + Ve1 w (if i + 1 = 4 * w + 2 then 0 else i + 1) = 10 * w + 7 := by
  intro i hi; simp only [Me1, Ve1]; split_ifs <;> first | omega | contradiction

theorem cons_e1 (w : ℕ) (hw : 2 ≤ w) :
    ∃ v m : Fin (4 * w + 2) → ℕ, IsMagic (4 * w + 2) v m ∧
      ∑ i, v i = (4 * w + 2) * ((4 * w + 2 + 2) / 2) := by
  obtain ⟨v, m, h1, h2⟩ := mk (4 * w + 2) (10 * w + 7) (Ve1 w) (Me1 w)
    (e1_a w hw) (e1_b w hw) (e1_c w hw) (e1_d w hw) (e1_e w hw) (e1_f w hw)
  refine ⟨v, m, h1, ?_⟩
  have : (4 * w + 2 + 2) / 2 = 2 * w + 2 := by omega
  rw [this]; nlinarith

def V6 (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 9 else i
def M6 (i : ℕ) : ℕ :=
  if i = 0 then 7 else if i = 1 then 6 else if i = 2 then 12 else if i = 3 then 10
  else if i = 4 then 8 else 11

set_option maxHeartbeats 4000000 in
theorem c6_a  : ∀ i j, i < 6 → j < 6 → V6 i = V6 j → i = j := by
  intro i j hi hj h; simp only [V6] at h; split_ifs at h <;> first | omega | contradiction
set_option maxHeartbeats 4000000 in
theorem c6_b  : ∀ i j, i < 6 → j < 6 → M6 i = M6 j → i = j := by
  intro i j hi hj h; simp only [M6] at h; split_ifs at h <;> first | omega | contradiction
set_option maxHeartbeats 4000000 in
theorem c6_c  : ∀ i j, i < 6 → j < 6 → V6 i ≠ M6 j := by
  intro i j hi hj h; simp only [M6, V6] at h; split_ifs at h <;> first | omega | contradiction
set_option maxHeartbeats 4000000 in
theorem c6_d  : ∀ i, i < 6 → 1 ≤ V6 i ∧ V6 i ≤ 2 * (6) := by
  intro i hi; simp only [V6]; split_ifs <;> first | omega | contradiction
set_option maxHeartbeats 4000000 in
theorem c6_e  : ∀ i, i < 6 → 1 ≤ M6 i ∧ M6 i ≤ 2 * (6) := by
  intro i hi; simp only [M6]; split_ifs <;> first | omega | contradiction
set_option maxHeartbeats 4000000 in
theorem c6_f  : ∀ i, i < 6 → V6 i + M6 i + V6 (if i + 1 = 6 then 0 else i + 1) = 17 := by
  intro i hi; simp only [M6, V6]; split_ifs <;> first | omega | contradiction

theorem cons_6 : ∃ v m : Fin 6 → ℕ, IsMagic 6 v m ∧ ∑ i, v i = 6 * ((6 + 2) / 2) := by
  obtain ⟨v, m, h1, h2⟩ := mk 6 17 V6 M6
    (c6_a) (c6_b) (c6_c) (c6_d) (c6_e) (c6_f)
  exact ⟨v, m, h1, by omega⟩

theorem cons (k : ℕ) (hk : 3 ≤ k) :
    ∃ v m : Fin k → ℕ, IsMagic k v m ∧ ∑ i, v i = k * ((k + 2) / 2) := by
  rcases Nat.even_or_odd' k with ⟨u, rfl | rfl⟩
  · rcases Nat.even_or_odd' u with ⟨w, rfl | rfl⟩
    · have := cons_e0 w (by omega)
      rwa [show 2 * (2 * w) = 4 * w by ring]
    · by_cases hw : w = 1
      · subst hw; exact cons_6
      · have := cons_e1 w (by omega)
        rwa [show 2 * (2 * w + 1) = 4 * w + 2 by ring]
  · exact cons_odd u (by omega)

theorem final : ∀ k : ℕ, 3 ≤ k → T3 k = A265225 (k - 1) := by
  intro k hk
  rw [A_eq, show k - 1 + 1 = k by omega, show k - 1 + 3 = k + 2 by omega]
  obtain ⟨v, m, h1, h2⟩ := cons k hk
  have hmem : k * ((k + 2) / 2) ∈ {s : ℕ | ∃ v m : Fin k → ℕ, IsMagic k v m ∧ ∑ i, v i = s} :=
    ⟨v, m, h1, h2⟩
  apply le_antisymm (Nat.sInf_le hmem)
  obtain ⟨v', m', h1', h2'⟩ := Nat.sInf_mem ⟨_, hmem⟩
  show k * ((k + 2) / 2) ≤ sInf _
  rw [← h2']
  exact lower k (by omega) v' m' h1'

end OMA.W258

theorem OMA.solution : type_of% @OMA.S_oeis_a343052.main := OMA.W258.final
