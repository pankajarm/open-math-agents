import OMAStatements.S_arxiv_2609_20422_c2
import Mathlib

namespace C2FPP20422

open OMA.S_arxiv_2609_20422_c2

private lemma dist1_triangle {d : ℕ} (x y z : Fin d → ℤ) :
    dist1 x z ≤ dist1 x y + dist1 y z := by
  unfold dist1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hxz : x i - z i = (x i - y i) + (y i - z i) := by ring
  rw [hxz]
  exact Int.natAbs_add_le _ _

private lemma chain_le {d : ℕ} : ∀ (k : ℕ) (p : Fin (k + 1) → (Fin d → ℤ)),
    dist1 (p 0) (p (Fin.last k)) ≤ ∑ i : Fin k, dist1 (p i.castSucc) (p i.succ) := by
  intro k
  induction k with
  | zero => intro p; simp [dist1]
  | succ k ih =>
    intro p
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => p i.castSucc)
    simp only [Fin.castSucc_zero] at h1
    have h2 : dist1 (p 0) (p (Fin.last (k + 1))) ≤
        dist1 (p 0) (p (Fin.last k).castSucc) +
          dist1 (p (Fin.last k).castSucc) (p (Fin.last (k + 1))) := dist1_triangle _ _ _
    have h3 : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
    rw [h3]
    simp only [Fin.succ_castSucc]
    omega

end C2FPP20422

open C2FPP20422 in
open OMA.S_arxiv_2609_20422_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20422_c2.main := by
  intro d α hα
  constructor
  · intro c hc t ht y k p hp0 hpk
    have step : ∀ i : Fin k,
        c * (dist1 (p i.castSucc) (p i.succ) : ℝ) ≤ t (p i.castSucc) (p i.succ) := by
      intro i
      refine le_trans ?_ (ht _ _)
      have h1 : (dist1 (p i.castSucc) (p i.succ)) ≤ (dist1 (p i.castSucc) (p i.succ)) ^ α :=
        Nat.le_self_pow (by omega) _
      have h2 : ((dist1 (p i.castSucc) (p i.succ) : ℝ)) ≤
          (dist1 (p i.castSucc) (p i.succ) : ℝ) ^ α := by exact_mod_cast h1
      exact mul_le_mul_of_nonneg_left h2 hc
    have hch := chain_le k p
    rw [hp0, hpk] at hch
    have hchR : (dist1 (0 : Fin d → ℤ) y : ℝ) ≤
        ∑ i : Fin k, (dist1 (p i.castSucc) (p i.succ) : ℝ) := by exact_mod_cast hch
    calc c * (dist1 (0 : Fin d → ℤ) y : ℝ)
        ≤ c * (∑ i : Fin k, (dist1 (p i.castSucc) (p i.succ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hchR hc
      _ = ∑ i : Fin k, c * (dist1 (p i.castSucc) (p i.succ) : ℝ) := by rw [Finset.mul_sum]
      _ ≤ pathTime t p := Finset.sum_le_sum fun i _ => step i
  · intro C t ht e n
    refine ⟨fun i j => if j = e then ((i : ℕ) : ℤ) else 0, ?_, ?_, ?_⟩
    · funext j; simp
    · funext j; simp
    · have hd : ∀ i : Fin n, dist1 (fun j => if j = e then ((i.castSucc : ℕ) : ℤ) else 0)
          (fun j => if j = e then ((i.succ : ℕ) : ℤ) else 0) = 1 := by
        intro i
        unfold dist1
        rw [Finset.sum_eq_single e]
        · simp [Fin.val_succ]
        · intro b _ hb; simp [hb]
        · simp
      have hsum : pathTime t (fun (i : Fin (n+1)) j => if j = e then ((i : ℕ) : ℤ) else 0) ≤
          ∑ _i : Fin n, C := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := ht (fun j => if j = e then ((i.castSucc : ℕ) : ℤ) else 0)
          (fun j => if j = e then ((i.succ : ℕ) : ℤ) else 0)
        rw [hd i] at h
        simpa using h
      simpa [mul_comm] using hsum
