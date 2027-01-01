import OMAStatements.S_arxiv_2506_23498_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2506_23498_c2

private lemma strictTail {T Q M : ℝ} {w : ℕ → ℝ}
    (hm : 0 < M) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ M) (hi : infiniteCuts w)
    (ht : sums w T) (hq : sums (fun i => (w i)^2) Q) : Q < M*T := by
  obtain ⟨i, hp, hlt⟩ := hi M hm
  let gap := fun n => M * partSum w n - partSum (fun j => (w j)^2) n
  have mono (n : ℕ) : gap n ≤ gap (n+1) := by
    simp only [gap,partSum]
    linarith [mul_nonneg (hw n).1 (sub_nonneg.mpr (hw n).2)]
  have monotone (n k : ℕ) (h : n ≤ k) : gap n ≤ gap k := by
    induction h with
    | refl => exact le_rfl
    | step h ih => exact ih.trans (mono _)
  have hpos : 0 < gap (i+1) := by
    have h₀ : 0 ≤ gap i := by simpa [gap,partSum] using monotone 0 i (Nat.zero_le _)
    unfold gap at *
    simp only [partSum]
    linarith [mul_pos hp (sub_pos.mpr hlt)]
  let ε := gap (i+1) / 4
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨m,hmt⟩ := ht (ε/M) (div_pos he hm)
  obtain ⟨n,hnq⟩ := hq ε he
  let k := m + n + i + 1
  have hk := monotone (i+1) k (by unfold k; omega)
  have hT := (le_div_iff₀ hm).mp (abs_le.mp (hmt k (by unfold k; omega))).2
  have hQ := (abs_le.mp (hnq k (by unfold k; omega))).1
  unfold ε at hT hQ
  unfold gap at hT hQ hk hpos
  linarith

private lemma necessary {P V a : ℝ} (hp : 0 ≤ P) (hv : 0 < V)
    (ha : 1 ≤ a) (he : (a+1)^2*V = a*P^2) :
    4*V ≤ P^2 ∧ ∀ d, 0 < d → d^2 ≤ V → V ≤ d^2*a → d^2 + V ≤ d*P := by
  have ha' : 0 < a := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ ha'
    linarith only [mul_nonneg (sq_nonneg (a-1)) hv.le, he]
  intro d hd hdv hda
  have wan : V ≤ a * V := by linarith [mul_le_mul_of_nonneg_right ha hv.le]
  have bound : (d^2 + V)^2 ≤ (d*P)^2 := by
    apply le_of_mul_le_mul_left _ ha'
    linarith only [mul_nonneg (sub_nonneg.mpr hda) (sub_nonneg.mpr (hdv.trans wan)),
      congrArg (fun t => d^2*t) he]
  nlinarith [mul_nonneg hd.le hp]

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_23498_c2.main := by
  intro b A B T Q M w hm hw hi ht hq V P L hv hp a ha
  obtain ⟨h₀,h₁⟩ := necessary hp hv ha.1 ha.2
  have hl : L < V := by
    unfold L V
    linarith [strictTail hm hw hi ht hq]
  exact ⟨by linarith, fun d hd hdv hda => by linarith [h₁ d hd hdv hda]⟩
