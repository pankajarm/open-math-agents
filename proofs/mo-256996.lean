import OMAStatements.S_mo_256996
import Mathlib

namespace OMA.S_mo_256996.Aux

open OMA.S_mo_256996

theorem scan_succ' (e : Nat -> Int) (d k : Nat) :
    scan e d (k+1) = ((scan e d k).1 + e k * e (k+d),
      min (scan e d k).2.1 ((scan e d k).1 + e k * e (k+d)),
      max (scan e d k).2.2 ((scan e d k).1 + e k * e (k+d))) := by
  simp only [scan]

theorem scan_inv (e : Nat -> Int) (d : Nat) : ∀ k : Nat,
    (scan e d k).1 = (Finset.range k).sum (fun i => e i * e (i+d)) ∧
    (∀ i ≤ k, (scan e d k).2.1 ≤ (Finset.range i).sum (fun i => e i * e (i+d)) ∧
      (Finset.range i).sum (fun i => e i * e (i+d)) ≤ (scan e d k).2.2) ∧
    (∃ a ≤ k, (scan e d k).2.1 = (Finset.range a).sum (fun i => e i * e (i+d))) ∧
    (∃ b ≤ k, (scan e d k).2.2 = (Finset.range b).sum (fun i => e i * e (i+d))) := by
  intro k
  induction k with
  | zero =>
    refine ⟨rfl, ?_, ⟨0, le_refl _, rfl⟩, ⟨0, le_refl _, rfl⟩⟩
    intro i hi
    have : i = 0 := by omega
    subst this
    exact ⟨le_refl _, le_refl _⟩
  | succ k ih =>
    obtain ⟨h1, h2, ⟨a, ha, hla⟩, ⟨b, hb, hhb⟩⟩ := ih
    rw [scan_succ']
    simp only
    have hP : (Finset.range (k+1)).sum (fun i => e i * e (i+d)) =
        (scan e d k).1 + e k * e (k+d) := by
      rw [Finset.sum_range_succ, h1]
    refine ⟨hP.symm, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_or_ge i (k+1) with hik | hik
      · obtain ⟨l, r⟩ := h2 i (by omega)
        exact ⟨le_trans (min_le_left _ _) l, le_trans r (le_max_left _ _)⟩
      · have : i = k + 1 := by omega
        subst this
        rw [hP]
        exact ⟨min_le_right _ _, le_max_right _ _⟩
    · rcases le_total (scan e d k).2.1 ((scan e d k).1 + e k * e (k+d)) with hc | hc
      · exact ⟨a, by omega, by rw [min_eq_left hc, hla]⟩
      · exact ⟨k+1, le_refl _, by rw [min_eq_right hc, hP]⟩
    · rcases le_total (scan e d k).2.2 ((scan e d k).1 + e k * e (k+d)) with hc | hc
      · exact ⟨k+1, le_refl _, by rw [max_eq_right hc, hP]⟩
      · exact ⟨b, by omega, by rw [max_eq_left hc, hhb]⟩

theorem fast_eq (N : Nat) (e : Nat -> Int) : fast N e =
    (Finset.range N).sup (fun j => ((scan e (j+1) (N-(j+1))).2.2 -
      (scan e (j+1) (N-(j+1))).2.1).toNat) := by
  unfold fast
  apply Finset.sup_congr rfl
  intro j _
  simp only

theorem shift_sum (e : Nat -> Int) (d1 d2 m : Nat) (h : d1 < d2) :
    (Finset.range m).sum (fun i => e (i+d1) * e (i+d2)) =
      (Finset.range (d1+m)).sum (fun i => e i * e (i+(d2-d1))) -
      (Finset.range d1).sum (fun i => e i * e (i+(d2-d1))) := by
  rw [Finset.sum_range_add, add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro i _
  congr 2 <;> omega

end OMA.S_mo_256996.Aux

open OMA.S_mo_256996.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_256996.main := by
  intro N e
  rw [fast_eq]
  unfold OMA.S_mo_256996.brute
  apply le_antisymm
  · apply Finset.sup_le
    intro d2 hd2
    apply Finset.sup_le
    intro d1 hd1
    apply Finset.sup_le
    intro m hm
    rw [Finset.mem_range] at hd2 hd1 hm
    have hj : d2 - d1 - 1 ∈ Finset.range N := by rw [Finset.mem_range]; omega
    refine le_trans ?_ (Finset.le_sup (f := fun j => ((OMA.S_mo_256996.scan e (j+1) (N-(j+1))).2.2 -
      (OMA.S_mo_256996.scan e (j+1) (N-(j+1))).2.1).toNat) hj)
    have hd : d2 - d1 - 1 + 1 = d2 - d1 := by omega
    simp only [hd]
    rw [shift_sum e d1 d2 m hd1]
    obtain ⟨-, h2, -, -⟩ := scan_inv e (d2 - d1) (N - (d2 - d1))
    obtain ⟨la, ra⟩ := h2 d1 (by omega)
    obtain ⟨lb, rb⟩ := h2 (d1+m) (by omega)
    omega
  · apply Finset.sup_le
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨-, -, ⟨a, ha, hla⟩, ⟨b, hb, hhb⟩⟩ := scan_inv e (j+1) (N - (j+1))
    rw [hla, hhb]
    rcases lt_trichotomy a b with hab | hab | hab
    · have h2 : a + (j+1) ∈ Finset.range N := by rw [Finset.mem_range]; omega
      have h1 : a ∈ Finset.range (a + (j+1)) := by rw [Finset.mem_range]; omega
      have h3 : b - a ∈ Finset.range (N - (a + (j+1)) + 1) := by rw [Finset.mem_range]; omega
      refine le_trans ?_ (Finset.le_sup h2)
      refine le_trans ?_ (Finset.le_sup h1)
      refine le_trans ?_ (Finset.le_sup h3)
      rw [shift_sum e a (a + (j+1)) (b - a) (by omega)]
      have e1 : a + (j + 1) - a = j + 1 := by omega
      have e2 : a + (b - a) = b := by omega
      rw [e1, e2]
      omega
    · subst hab
      simp
    · have h2 : b + (j+1) ∈ Finset.range N := by rw [Finset.mem_range]; omega
      have h1 : b ∈ Finset.range (b + (j+1)) := by rw [Finset.mem_range]; omega
      have h3 : a - b ∈ Finset.range (N - (b + (j+1)) + 1) := by rw [Finset.mem_range]; omega
      refine le_trans ?_ (Finset.le_sup h2)
      refine le_trans ?_ (Finset.le_sup h1)
      refine le_trans ?_ (Finset.le_sup h3)
      rw [shift_sum e b (b + (j+1)) (a - b) (by omega)]
      have e1 : b + (j + 1) - b = j + 1 := by omega
      have e2 : b + (a - b) = a := by omega
      rw [e1, e2]
      omega
