import OMAStatements.S_mo_321855_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Lattice.Fold

open OMA.S_mo_321855_c2

theorem OMA.solution : type_of% @OMA.S_mo_321855_c2.main := by
  intro F G I _ n _ _ π q X g h μ test N d T O hT hd dual scale Γ Δ hΓ hΔ
  have shift (k : ℕ) (f : Mat F n → ℂ) :
      O (k + 1) f = O k (dilate π f) := by
    unfold O orbital dilate
    congr 1
    funext s
    congr 1
    funext i j
    simp only [act, ray, pow_succ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have each (i : I) : ∃ B : ℕ, ∀ k ≥ B, Γ i k = O k (T i) ∧
      Γ i k = Δ i k ∧ Γ i (k+1) = (q:ℂ)^d i * Γ i k := by
    obtain ⟨b,hb⟩ := hΓ (T i) (hT i)
    obtain ⟨c,hc⟩ := hΔ (T i) (hT i)
    obtain ⟨e,he⟩ := hΓ (dilate π (T i)) (hd _ (hT i))
    have eq (k : ℕ) (hk : k ≥ b) : O k (T i) = Γ i k := by
      simpa [dual] using hb k hk
    refine ⟨b+c+e, ?_⟩
    intro k hk
    have eq' : O k (T i) = Δ i k := by
      simpa [dual] using hc k (by omega)
    have step : O k (dilate π (T i)) = Γ i k * (q:ℂ)^d i := by
      simpa [scale _ (hT i), dual] using he k (by omega)
    have e1 := (eq k (by omega)).symm
    refine ⟨e1,e1.trans eq',?_⟩
    rw [← eq (k+1) (by omega), shift, step, mul_comm]
  obtain ⟨B,hB⟩ := Classical.axiomOfChoice each
  refine ⟨Finset.univ.sup B, ?_⟩
  intro k hk i
  have hi : B i ≤ k := le_trans (Finset.le_sup (f := B) (Finset.mem_univ i)) hk
  refine ⟨(hB i k hi).1, (hB i k hi).2.1, ?_⟩
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, (hB i (k+r) (by omega)).2.2, ih, Nat.succ_mul, pow_add]
    ring
