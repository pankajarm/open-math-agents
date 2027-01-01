import OMAStatements.S_mo_201564_c2
import Mathlib

namespace X2_201564
open OMA.S_mo_201564_c2

lemma aux {x a b R R' : ℕ} (hx : 2 ≤ x) (hc : Nat.Coprime x R') (h : x ^ a * R = x ^ b * R') : a ≤ b := by
  have h1 : x ^ a ∣ x ^ b * R' := h ▸ dvd_mul_right _ _
  have h2 : x ^ a ∣ x ^ b := (Nat.Coprime.pow_left a hc).dvd_of_dvd_mul_right h1
  exact (Nat.pow_dvd_pow_iff_le_right (by omega)).1 h2

lemma inj {ι : Type} (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (hc : Pairwise (fun i j => Nat.Coprime (q i) (q j)))
    (a b : ι →₀ ℕ) (h : (a.prod fun i k => q i ^ k) = b.prod fun i k => q i ^ k) : a = b := by
  classical
  ext i
  set s := a.support ∪ b.support
  have ea := Finsupp.prod_of_support_subset a (s := s) Finset.subset_union_left (fun i k => q i ^ k)
    (fun _ _ => pow_zero _)
  have eb := Finsupp.prod_of_support_subset b (s := s) Finset.subset_union_right (fun i k => q i ^ k)
    (fun _ _ => pow_zero _)
  by_cases hi : i ∈ s
  · rw [ea, eb, ← Finset.mul_prod_erase s _ hi, ← Finset.mul_prod_erase s _ hi] at h
    have cop : ∀ c : ι →₀ ℕ, Nat.Coprime (q i) (∏ x ∈ s.erase i, q x ^ c x) := by
      intro c
      apply Nat.Coprime.prod_right
      intro j hj
      exact Nat.Coprime.pow_right _ (hc (Finset.ne_of_mem_erase hj).symm)
    exact le_antisymm (aux (hq i) (cop b) h) (aux (hq i) (cop a) h.symm)
  · have : i ∉ a.support ∧ i ∉ b.support := by
      simpa [s, not_or] using hi
    rw [Finsupp.notMem_support_iff.1 this.1, Finsupp.notMem_support_iff.1 this.2]

lemma card_le (g : ℝ) (hg : 0 < g) (t : Finset ℝ) (h1 : ∀ y ∈ t, 1 ≤ y)
    (hsep : ∀ y ∈ t, ∀ z ∈ t, y ≠ z → g ≤ |y - z|) :
    ∀ X : ℝ, 1 ≤ X → (∀ y ∈ t, y ≤ X) → (t.card : ℝ) ≤ (X - 1) / g + 1 := by
  induction t using Finset.induction_on_max with
  | empty =>
    intro X hX _
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ (X - 1) / g := div_nonneg (by linarith) hg.le
    linarith
  | insert a t hlt ih =>
    intro X hX hle
    have ha : a ∉ t := fun h => lt_irrefl a (hlt a h)
    rw [Finset.card_insert_of_notMem ha]
    push_cast
    have haX : a ≤ X := hle a (Finset.mem_insert_self a t)
    have ha1 : 1 ≤ a := h1 a (Finset.mem_insert_self a t)
    have hmono : (a - 1) / g ≤ (X - 1) / g := div_le_div_of_nonneg_right (by linarith) hg.le
    rcases t.eq_empty_or_nonempty with ht | ht
    · subst ht
      simp only [Finset.card_empty, Nat.cast_zero, zero_add]
      have : 0 ≤ (X - 1) / g := div_nonneg (by linarith) hg.le
      linarith
    · have hy : ∀ y ∈ t, y ≤ a - g := by
        intro y hy
        have hya := hlt y hy
        have := hsep a (Finset.mem_insert_self a t) y (Finset.mem_insert_of_mem hy) (ne_of_gt hya)
        rw [abs_of_pos (by linarith)] at this
        linarith
      obtain ⟨y0, hy0⟩ := ht
      have h1' : ∀ y ∈ t, 1 ≤ y := fun y hy => h1 y (Finset.mem_insert_of_mem hy)
      have hag : 1 ≤ a - g := (h1' y0 hy0).trans (hy y0 hy0)
      have := ih h1' (fun y hy z hz hyz => hsep y (Finset.mem_insert_of_mem hy) z
        (Finset.mem_insert_of_mem hz) hyz) (a - g) hag hy
      have e : (a - g - 1) / g + 1 = (a - 1) / g := by field_simp; ring
      linarith

end X2_201564

open OMA.S_mo_201564_c2 X2_201564 in
theorem OMA.solution : type_of% @OMA.S_mo_201564_c2.main := by
  classical
  refine ⟨fun ι q hq hc a b hab => ?_, fun ι p g X hp hg hgap hX s hs => ?_⟩
  · have hne := fun h => hab (inj q hq hc a b h)
    have ea : val (fun i => (q i : ℝ)) a = ((a.prod fun i k => q i ^ k : ℕ) : ℝ) := by
      simp [val]
    have eb : val (fun i => (q i : ℝ)) b = ((b.prod fun i k => q i ^ k : ℕ) : ℝ) := by
      simp [val]
    rw [ea, eb]
    set m := a.prod fun i k => q i ^ k
    set n := b.prod fun i k => q i ^ k
    rcases lt_or_gt_of_ne hne with h | h
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  · have hinj : Set.InjOn (val p) s := by
      intro a _ b _ h
      by_contra hne
      have := hgap a b hne
      rw [h, sub_self, abs_zero] at this
      linarith
    have hv1 : ∀ a : ι →₀ ℕ, 1 ≤ val p a := by
      intro a
      unfold val Finsupp.prod
      exact Finset.one_le_prod fun i _ => one_le_pow₀ (hp i)
    rw [← Finset.card_image_of_injOn hinj]
    refine card_le g hg _ ?_ ?_ X hX ?_
    · intro y hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hy
      exact hv1 a
    · intro y hy z hz hyz
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hz
      exact hgap a b fun h => hyz (h ▸ rfl)
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      exact hs a ha
