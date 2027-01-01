import OMAStatements.S_arxiv_2510_08947_c2
import Mathlib

namespace WH03le
open OMA.S_arxiv_2510_08947_c2

lemma propagate {d : ℕ} (P : (Fin d → ℤ) → Prop) (x0 : Fin d → ℤ) (h0 : P x0)
    (hstep : ∀ x i, P x → P (x + Pi.single i 1) ∧ P (x - Pi.single i 1)) : ∀ y, P y := by
  suffices H : ∀ n : ℕ, ∀ y : Fin d → ℤ, ∑ j, (y j - x0 j).natAbs = n → P y by
    intro y; exact H _ y rfl
  intro n
  induction n with
  | zero =>
    intro y hy
    have : y = x0 := by
      funext j
      have := (Finset.sum_eq_zero_iff.mp hy) j (Finset.mem_univ j)
      omega
    rw [this]; exact h0
  | succ n ih =>
    intro y hy
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x0 i := by
      by_contra hc
      push Not at hc
      simp [hc] at hy
    have key : ∀ y' : Fin d → ℤ, (∀ j, j ≠ i → y' j = y j) →
        (y' i - x0 i).natAbs + 1 = (y i - x0 i).natAbs →
        ∑ j, (y' j - x0 j).natAbs = n := by
      intro y' hy' hi'
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hy ⊢
      have : ∑ j ∈ Finset.univ.erase i, (y' j - x0 j).natAbs =
          ∑ j ∈ Finset.univ.erase i, (y j - x0 j).natAbs :=
        Finset.sum_congr rfl (fun j hj => by rw [hy' j (Finset.ne_of_mem_erase hj)])
      omega
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hP := ih (y + Pi.single i 1) (key _ (fun j hj => by simp [hj])
        (by simp; omega))
      have := (hstep _ i hP).2
      simpa using this
    · have hP := ih (y - Pi.single i 1) (key _ (fun j hj => by simp [hj])
        (by simp; omega))
      have := (hstep _ i hP).1
      simpa using this

lemma min_step {d : ℕ} (u κ : (Fin d → ℤ) → ℝ) (hκ : ∀ x, 0 ≤ κ x)
    (hs : ∀ x, 0 ≤ -lap u x + κ x * u x) (c : ℝ) (hc : c ≤ 0) (hmin : ∀ x, c ≤ u x) :
    ∀ x i, u x = c → u (x + Pi.single i 1) = c ∧ u (x - Pi.single i 1) = c := by
  intro x i hx
  have hlap : lap u x ≤ 0 := by
    have := hs x
    have : κ x * u x ≤ 0 := by rw [hx]; exact mul_nonpos_of_nonneg_of_nonpos (hκ x) hc
    linarith
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ (u (x + Pi.single j 1) - u x) + (u (x - Pi.single j 1) - u x) := by
    intro j _
    have := hmin (x + Pi.single j 1); have := hmin (x - Pi.single j 1)
    linarith
  have hz : lap u x = 0 := le_antisymm hlap (Finset.sum_nonneg hnn)
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz i (Finset.mem_univ i)
  have := hmin (x + Pi.single i 1); have := hmin (x - Pi.single i 1)
  constructor <;> linarith

lemma part1 (d : ℕ) (u κ : (Fin d → ℤ) → ℝ) (hd : 1 ≤ d) (hκ : ∀ x, 0 ≤ κ x)
    (hs : ∀ x, 0 ≤ -lap u x + κ x * u x)
    (hinf : ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ x : Fin d → ℤ, (∃ i, (R : ℤ) < |x i|) → -ε < u x) :
    (∀ x, 0 ≤ u x) ∧ ((∀ x, u x = 0) ∨ ∀ x, 0 < u x) := by
  have hnonneg : ∀ x, 0 ≤ u x := by
    by_contra hc
    push Not at hc
    obtain ⟨x0, hx0⟩ := hc
    obtain ⟨R, hR⟩ := hinf (-u x0 / 2) (by linarith)
    let S : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-(R : ℤ)) R)
    have hfar : ∀ x, x ∉ S → u x0 / 2 < u x := by
      intro x hx
      have : ∃ i, (R : ℤ) < |x i| := by
        by_contra hc
        push Not at hc
        apply hx
        simp only [S, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i; have := hc i; constructor <;> [linarith [neg_abs_le (x i)]; linarith [le_abs_self (x i)]]
      have := hR x this
      linarith
    have hx0S : x0 ∈ S := by
      by_contra hc
      have := hfar x0 hc
      linarith
    obtain ⟨m, hmS, hm⟩ := S.exists_min_image u ⟨x0, hx0S⟩
    have hglob : ∀ x, u m ≤ u x := by
      intro x
      by_cases hx : x ∈ S
      · exact hm x hx
      · have := hfar x hx; have := hm x0 hx0S; linarith
    have hm0 : u m ≤ u x0 := hm x0 hx0S
    have hall := propagate (fun x => u x = u m) m rfl
      (min_step u κ hκ hs (u m) (by linarith) hglob)
    let far : Fin d → ℤ := Pi.single ⟨0, hd⟩ ((R : ℤ) + 1)
    have hfarS : far ∉ S := by
      intro h
      simp only [S, far, Fintype.mem_piFinset, Finset.mem_Icc] at h
      have := (h ⟨0, hd⟩).2
      simp at this
    have := hfar far hfarS
    rw [hall far] at this
    linarith
  refine ⟨hnonneg, ?_⟩
  by_cases hpos : ∀ x, 0 < u x
  · exact Or.inr hpos
  · left
    push Not at hpos
    obtain ⟨x1, hx1⟩ := hpos
    have h1 : u x1 = 0 := le_antisymm hx1 (hnonneg x1)
    exact propagate (fun x => u x = 0) x1 h1 (min_step u κ hκ hs 0 le_rfl hnonneg)

lemma part2 (d : ℕ) (Q u : (Fin d → ℤ) → ℝ) (p : ℝ) (hQ : ∀ x, 0 ≤ Q x) (hu : ∀ x, 0 ≤ u x)
    (he : ∀ x, -lap u x = Q x * |u x| ^ (p - 2) * u x) :
    (∀ x, u x = 0) ∨ ∀ x, 0 < u x := by
  have hs : ∀ x, 0 ≤ -lap u x + (fun _ => (0 : ℝ)) x * u x := by
    intro x
    simp only [zero_mul, add_zero, he x]
    exact mul_nonneg (mul_nonneg (hQ x) (Real.rpow_nonneg (abs_nonneg _) _)) (hu x)
  by_cases hpos : ∀ x, 0 < u x
  · exact Or.inr hpos
  · left
    push Not at hpos
    obtain ⟨x1, hx1⟩ := hpos
    have h1 : u x1 = 0 := le_antisymm hx1 (hu x1)
    exact propagate (fun x => u x = 0) x1 h1
      (min_step u (fun _ => 0) (fun _ => le_rfl) hs 0 le_rfl hu)

end WH03le

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_08947_c2.main :=
  ⟨WH03le.part1, WH03le.part2⟩
