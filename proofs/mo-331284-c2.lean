import OMAStatements.S_mo_331284_c2
import Mathlib

namespace P4C
open OMA.S_mo_331284_c2

theorem memA (a b : ℤ) (ha : a ≠ 0) : a.natAbs ∈ {m : ℕ | 0 < m ∧ ∃ u v : ℤ, F a b u v = m} := by
  refine ⟨Int.natAbs_pos.2 ha, ?_⟩
  rw [Int.natCast_natAbs]
  rcases le_or_gt 0 a with h | h
  · exact ⟨1, 0, by rw [abs_of_nonneg h]; simp [F]⟩
  · exact ⟨0, 1, by rw [abs_of_neg h]; simp [F]⟩

theorem memB (b : ℤ) (hb : b ≠ 0) : (2 * b.natAbs) ∈ {m : ℕ | 0 < m ∧ ∃ u v : ℤ, F 0 b u v = m} := by
  refine ⟨by have := Int.natAbs_pos.2 hb; omega, ?_⟩
  push_cast
  rcases le_or_gt 0 b with h | h
  · exact ⟨1, 1, by rw [abs_of_nonneg h]; simp [F]; ring⟩
  · exact ⟨-1, -1, by rw [abs_of_neg h]; simp [F]; ring⟩

theorem ne (a b : ℤ) (h : (a, b) ≠ (0, 0)) : {m : ℕ | 0 < m ∧ ∃ u v : ℤ, F a b u v = m}.Nonempty := by
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := by rintro rfl; exact h rfl
    exact ⟨_, memB b hb⟩
  · exact ⟨_, memA a b ha⟩

theorem mem (a b : ℤ) (h : (a, b) ≠ (0, 0)) : 0 < g a b ∧ ∃ u v : ℤ, F a b u v = g a b :=
  Nat.sInf_mem (ne a b h)

theorem gcd_dvd (a b : ℤ) (h : (a, b) ≠ (0, 0)) : Int.gcd a b ∣ g a b := by
  obtain ⟨_, u, v, huv⟩ := mem a b h
  have h1 : ((Int.gcd a b : ℕ) : ℤ) ∣ F a b u v := by
    have ha := Int.gcd_dvd_left (a := a) (b := b)
    have hb := Int.gcd_dvd_right (a := a) (b := b)
    have e : F a b u v = a * (u ^ 3) + b * (u ^ 2 * v) + (b - 3 * a) * (u * v ^ 2) - a * v ^ 3 := by
      unfold F; ring
    rw [e]
    refine Dvd.dvd.sub (Dvd.dvd.add (Dvd.dvd.add ?_ ?_) ?_) ?_
    · exact Dvd.dvd.mul_right ha _
    · exact Dvd.dvd.mul_right hb _
    · exact Dvd.dvd.mul_right (Dvd.dvd.sub hb (Dvd.dvd.mul_left ha _)) _
    · exact Dvd.dvd.mul_right ha _
  rw [huv] at h1
  exact_mod_cast h1

theorem leA (a b : ℤ) (ha : a ≠ 0) : g a b ≤ a.natAbs := Nat.sInf_le (memA a b ha)

theorem g0 (b : ℤ) (hb : b ≠ 0) : g 0 b = 2 * b.natAbs := by
  refine le_antisymm (Nat.sInf_le (memB b hb)) ?_
  have hm := mem 0 b (by simp [hb])
  obtain ⟨hpos, u, v, huv⟩ := hm
  have hF : F 0 b u v = b * (u * v * (u + v)) := by simp [F]; ring
  rw [hF] at huv
  have hev : Even (u * v * (u + v)) := by
    rcases Int.even_or_odd u with hu | hu <;> rcases Int.even_or_odd v with hv | hv
    · exact (hu.mul_right v).mul_right _
    · exact (hu.mul_right v).mul_right _
    · exact (hv.mul_left u).mul_right _
    · exact (hu.add_odd hv).mul_left _
  have hk : (u * v * (u + v)) ≠ 0 := by
    rintro h0; rw [h0] at huv; simp at huv; omega
  obtain ⟨r, hr⟩ := hev
  have h2 : 2 ≤ (u * v * (u + v)).natAbs := by rw [hr] at hk ⊢; omega
  have : (g 0 b : ℤ).natAbs = b.natAbs * (u * v * (u + v)).natAbs := by rw [← huv, Int.natAbs_mul]
  simp only [Int.natAbs_natCast] at this
  rw [this, mul_comm 2]
  exact Nat.mul_le_mul_left _ h2

theorem pt (a b : ℤ) : g a b ≤ a.natAbs + (if a = 0 then 2 * b.natAbs else 0) := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      have : g 0 0 = 0 := by
        rw [g, Nat.sInf_eq_zero]; right
        ext m; simp [F]; omega
      simp [this]
    · simp [g0 b hb]
  · simp [ha, leA a b ha]

theorem sumabs (X : ℕ) : ∑ a ∈ Finset.Icc (-(X : ℤ)) X, a.natAbs = X * (X + 1) := by
  induction X with
  | zero => simp
  | succ n ih =>
    have e : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n : ℤ) + 1)) (insert ((n : ℤ) + 1) (Finset.Icc (-(n : ℤ)) n)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih]
    have h1 : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    have h2 : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    rw [h1, h2]; ring

theorem upper (X : ℕ) :
    ∑ a ∈ Finset.Icc (-(X : ℤ)) X, ∑ b ∈ Finset.Icc (-(X : ℤ)) X, g a b ≤ X * (X + 1) * (2 * X + 3) := by
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => pt a b).trans (le_of_eq ?_)
  have hc : (Finset.Icc (-(X : ℤ)) X).card = 2 * X + 1 := by simp; omega
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(X : ℤ)) X := by simp
  have e2 : ∑ a ∈ Finset.Icc (-(X : ℤ)) X, ∑ b ∈ Finset.Icc (-(X : ℤ)) X,
      (if a = 0 then 2 * b.natAbs else 0) = ∑ b ∈ Finset.Icc (-(X : ℤ)) X, 2 * b.natAbs := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_ite_eq' _ _ (fun _ => 2 * b.natAbs)]
    simp [h0]
  simp only [Finset.sum_add_distrib]
  rw [e2, ← Finset.mul_sum, sumabs]
  simp only [Finset.sum_const, smul_eq_mul, hc]
  rw [← Finset.mul_sum, sumabs]
  ring

theorem lower (X : ℕ) :
    ∑ a ∈ Finset.Icc (-(X : ℤ)) X, ∑ b ∈ Finset.Icc (-(X : ℤ)) X, Int.gcd a b ≤
      ∑ a ∈ Finset.Icc (-(X : ℤ)) X, ∑ b ∈ Finset.Icc (-(X : ℤ)) X, g a b := by
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  by_cases h : (a, b) = (0, 0)
  · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
  · exact Nat.le_of_dvd (mem a b h).1 (gcd_dvd a b h)

end P4C

theorem OMA.solution : type_of% @OMA.S_mo_331284_c2.main :=
  ⟨fun a b h => ⟨P4C.mem a b h, P4C.gcd_dvd a b h, P4C.leA a b⟩, P4C.g0, fun X => ⟨P4C.upper X, P4C.lower X⟩⟩
