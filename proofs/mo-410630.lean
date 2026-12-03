import OMAStatements.S_mo_410630
import Mathlib

namespace OMA.W257

/-- multiplication-by-constant grading on the integers -/
def gr (c : ℕ → ℤ) : ℕ → ℤ →+ ℤ := fun r => AddMonoidHom.mulLeft (c r)

def c1 : ℕ → ℤ := fun r => if r = 0 then 2 else if r = 1 then -1 else 0
def c2 : ℕ → ℤ := fun r => if r = 1 then 1 else 0

lemma sum_c1 (N : ℕ) (h : 2 ≤ N) : ∑ r ∈ Finset.range N, c1 r = 1 := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h' | h'
    · interval_cases n <;> first | omega | simp [Finset.sum_range_succ, c1]
    · rw [Finset.sum_range_succ, ih h']
      simp [c1]; omega

lemma sum_c2 (N : ℕ) (h : 2 ≤ N) : ∑ r ∈ Finset.range N, c2 r = 1 := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h' | h'
    · interval_cases n <;> first | omega | simp [Finset.sum_range_succ, c2]
    · rw [Finset.sum_range_succ, ih h']
      simp [c2]; omega

lemma A6_c1 : OMA.S_mo_410630.A6 ℤ (gr c1) := by
  refine ⟨fun A => ⟨2, fun r hr => ?_⟩, fun A N hN => ?_, fun lam hl A r => ?_⟩
  · simp [gr, c1]; omega
  · rcases Nat.lt_or_ge N 2 with h | h
    · have h1 := hN 1 (by omega)
      simp [gr, c1] at h1
      subst h1
      simp [gr]
    · simp only [gr, AddMonoidHom.coe_mulLeft]
      rw [← Finset.sum_mul, sum_c1 N h, one_mul]
  · have : lam = 0 := by simp [gr, c1] at hl; omega
    subst this; simp [gr]

lemma A6_c2 : OMA.S_mo_410630.A6 ℤ (gr c2) := by
  refine ⟨fun A => ⟨2, fun r hr => ?_⟩, fun A N hN => ?_, fun lam hl A r => ?_⟩
  · simp [gr, c2]; omega
  · rcases Nat.lt_or_ge N 2 with h | h
    · have h1 := hN 1 (by omega)
      simp [gr, c2] at h1
      subst h1
      simp [gr]
    · simp only [gr, AddMonoidHom.coe_mulLeft]
      rw [← Finset.sum_mul, sum_c2 N h, one_mul]
  · have : lam = 0 := by simpa [gr, c2] using hl.symm
    subst this; simp [gr]

lemma unique_c2 : OMA.S_mo_410630.Unique ℤ (gr c2) := by
  intro A N B hB hA r hr
  have hB' : ∀ r, r ≠ 1 → B r = 0 := by
    intro r h1
    obtain ⟨y, hy⟩ := hB r
    rw [← hy]; simp [gr, c2, h1]
  rcases Nat.lt_or_ge N 2 with hN | hN
  · have hr0 : r = 0 := by omega
    subst hr0
    rw [hB' 0 (by norm_num)]; simp [gr, c2]
  have hsum : ∑ r ∈ Finset.range N, B r = B 1 := by
    rw [Finset.sum_eq_single 1]
    · intro b _ hb; exact hB' b hb
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hsum] at hA
  by_cases h1 : r = 1
  · subst h1; simp [gr, c2]; exact hA.symm
  · rw [hB' r h1]; simp [gr, c2, h1]

theorem neg : ¬ ((∀ (G : Type) [Ring G] (g : ℕ → G →+ G), OMA.S_mo_410630.A6 G g →
      OMA.S_mo_410630.Unique G g) ∨
    (∀ (G : Type) [Ring G] (g : ℕ → G →+ G), OMA.S_mo_410630.A6 G g →
      OMA.S_mo_410630.Unique G g → (1 : G) ∈ OMA.S_mo_410630.Grade G g 0) ∨
    (∀ (G : Type) [Ring G] (g : ℕ → G →+ G), OMA.S_mo_410630.A6 G g →
      OMA.S_mo_410630.Unique G g → OMA.S_mo_410630.Q3 G g)) := by
  rintro (h | h | h)
  · have := h ℤ (gr c1) A6_c1 0 2 (fun r => if r = 0 then 2 else if r = 1 then -2 else 0)
      (fun r => by
        by_cases h0 : r = 0
        · subst h0; exact ⟨1, by simp [gr, c1]⟩
        · by_cases h1 : r = 1
          · subst h1; exact ⟨2, by simp [gr, c1]⟩
          · exact ⟨0, by simp [gr, c1, h0, h1]⟩)
      (by simp [Finset.sum_range_succ]) 0 (by norm_num)
    simp [gr] at this
  · obtain ⟨y, hy⟩ := h ℤ (gr c2) A6_c2 unique_c2
    simp [gr, c2] at hy
  · have := h ℤ (gr c2) A6_c2 unique_c2 1 one_ne_zero 1 ⟨1, by simp [gr, c2]⟩
      (fun A s => by simp)
    simp at this

end OMA.W257

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410630.main) := OMA.W257.neg
