import OMAStatements.S_mo_480138
import Mathlib

namespace OMA.W200

open MvPolynomial

abbrev P2 := MvPolynomial (Fin 2) ℂ

def pa : Fin 2 → ℂ := ![1, 0]
def pb : Fin 2 → ℂ := ![-1, 0]

noncomputable def D (p : P2) : Fin 4 → ℂ :=
  ![eval pa (pderiv 0 p), eval pa (pderiv 1 p), eval pb (pderiv 0 p), eval pb (pderiv 1 p)]

noncomputable def ff : Fin 4 → P2 := ![X 0 ^ 2 - 1, X 0 ^ 3 - X 0, X 1, X 0 * X 1]

theorem D_add (p q : P2) : D (p + q) = D p + D q := by
  ext k
  fin_cases k <;> simp [D]

theorem D_C (r : ℂ) : D (C r) = 0 := by
  ext k
  fin_cases k <;> simp [D]

theorem D_mul (p q : P2) (hp : eval pa p = eval pb p) (hq : eval pa q = eval pb q) :
    D (p * q) = eval pa p • D q + eval pa q • D p := by
  ext k
  fin_cases k <;> simp [D, ← hp, ← hq]

theorem jet (S : Set P2) (hS : ∀ s ∈ S, eval pa s = eval pb s) (p : P2)
    (hp : p ∈ Algebra.adjoin ℂ S) :
    eval pa p = eval pb p ∧ D p ∈ Submodule.span ℂ (D '' S) := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx => exact ⟨hS x hx, Submodule.subset_span ⟨x, hx, rfl⟩⟩
  | algebraMap r =>
    refine ⟨by simp, ?_⟩
    have : (algebraMap ℂ P2) r = C r := rfl
    rw [this, D_C]
    exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    refine ⟨by rw [map_add, map_add, ihx.1, ihy.1], ?_⟩
    rw [D_add]
    exact Submodule.add_mem _ ihx.2 ihy.2
  | mul x y hx hy ihx ihy =>
    refine ⟨by rw [map_mul, map_mul, ihx.1, ihy.1], ?_⟩
    rw [D_mul x y ihx.1 ihy.1]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ihy.2) (Submodule.smul_mem _ _ ihx.2)

theorem Dff : D ∘ ff = ![![2, 0, -2, 0], ![2, 0, 2, 0], ![0, 1, 0, 1], ![0, 1, 0, -1]] := by
  funext j
  fin_cases j <;> ext k <;> fin_cases k <;> simp [D, ff, pa, pb] <;> norm_num

theorem linInd : LinearIndependent ℂ (D ∘ ff) := by
  rw [Dff, Fintype.linearIndependent_iff]
  intro c hc
  have e0 := congrFun hc 0
  have e1 := congrFun hc 1
  have e2 := congrFun hc 2
  have e3 := congrFun hc 3
  simp [Fin.sum_univ_four] at e0 e1 e2 e3
  intro i
  fin_cases i
  · show c 0 = 0
    linear_combination (1 / 4 : ℂ) * e0 - (1 / 4 : ℂ) * e2
  · show c 1 = 0
    linear_combination (1 / 4 : ℂ) * e0 + (1 / 4 : ℂ) * e2
  · show c 2 = 0
    linear_combination (1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * e3
  · show c 3 = 0
    linear_combination (1 / 2 : ℂ) * e1 - (1 / 2 : ℂ) * e3

theorem ff_eq (j : Fin 4) : eval pa (ff j) = eval pb (ff j) := by
  fin_cases j <;> norm_num [ff, pa, pb]

noncomputable abbrev AA : Subalgebra ℂ P2 := Algebra.adjoin ℂ (Set.range ff)

theorem h0 : (X 0 ^ 2 - 1 : P2) ∈ AA := Algebra.subset_adjoin ⟨0, rfl⟩
theorem h1 : (X 0 ^ 3 - X 0 : P2) ∈ AA := Algebra.subset_adjoin ⟨1, rfl⟩
theorem h2 : (X 1 : P2) ∈ AA := Algebra.subset_adjoin ⟨2, rfl⟩
theorem h3 : (X 0 * X 1 : P2) ∈ AA := Algebra.subset_adjoin ⟨3, rfl⟩

theorem xmul (p : P2) (hp : p ∈ Algebra.adjoin ℂ (Set.range ff)) :
    ∃ c : ℂ, X 0 * p - C c * X 0 ∈ AA := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨0, ?_⟩
    fin_cases j
    · have : (X 0 * ff 0 - C 0 * X 0 : P2) = X 0 ^ 3 - X 0 := by simp [ff]; ring
      rw [show ((⟨0, by decide⟩ : Fin 4)) = 0 from rfl, this]
      exact h1
    · have : (X 0 * ff 1 - C 0 * X 0 : P2) = (X 0 ^ 2 - 1) * (X 0 ^ 2 - 1) + (X 0 ^ 2 - 1) := by
        simp [ff]; ring
      rw [show ((⟨1, by decide⟩ : Fin 4)) = 1 from rfl, this]
      exact AA.add_mem (AA.mul_mem h0 h0) h0
    · have : (X 0 * ff 2 - C 0 * X 0 : P2) = X 0 * X 1 := by simp [ff]
      rw [show ((⟨2, by decide⟩ : Fin 4)) = 2 from rfl, this]
      exact h3
    · have : (X 0 * ff 3 - C 0 * X 0 : P2) = (X 0 ^ 2 - 1) * X 1 + X 1 := by simp [ff]; ring
      rw [show ((⟨3, by decide⟩ : Fin 4)) = 3 from rfl, this]
      exact AA.add_mem (AA.mul_mem h0 h2) h2
  | algebraMap r =>
    refine ⟨r, ?_⟩
    have : (X 0 * (algebraMap ℂ P2) r - C r * X 0 : P2) = 0 := by
      rw [show (algebraMap ℂ P2) r = C r from rfl]; ring
    rw [this]
    exact AA.zero_mem
  | add x y hx hy ihx ihy =>
    obtain ⟨c, hc⟩ := ihx
    obtain ⟨d, hd⟩ := ihy
    refine ⟨c + d, ?_⟩
    have : (X 0 * (x + y) - C (c + d) * X 0 : P2) = (X 0 * x - C c * X 0) + (X 0 * y - C d * X 0) := by
      rw [C_add]; ring
    rw [this]
    exact AA.add_mem hc hd
  | mul x y hx hy ihx ihy =>
    obtain ⟨c, hc⟩ := ihx
    obtain ⟨d, hd⟩ := ihy
    refine ⟨c * d, ?_⟩
    have : (X 0 * (x * y) - C (c * d) * X 0 : P2)
        = (X 0 * x - C c * X 0) * y + C c * (X 0 * y - C d * X 0) := by
      rw [C_mul]; ring
    rw [this]
    exact AA.add_mem (AA.mul_mem hc hy) (AA.mul_mem (AA.algebraMap_mem c) hd)

theorem all (p : P2) : ∃ c : ℂ, p - C c * X 0 ∈ AA := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨0, by simpa using AA.algebraMap_mem r⟩
  | add x y ihx ihy =>
    obtain ⟨c, hc⟩ := ihx
    obtain ⟨d, hd⟩ := ihy
    refine ⟨c + d, ?_⟩
    have : (x + y - C (c + d) * X 0 : P2) = (x - C c * X 0) + (y - C d * X 0) := by
      rw [C_add]; ring
    rw [this]
    exact AA.add_mem hc hd
  | mul_X x i ih =>
    obtain ⟨c, hc⟩ := ih
    fin_cases i
    · obtain ⟨d, hd⟩ := xmul _ hc
      refine ⟨d, ?_⟩
      have : (x * X 0 - C d * X 0 : P2)
          = (X 0 * (x - C c * X 0) - C d * X 0) + C c * (X 0 ^ 2 - 1) + C c := by
        ring
      rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, this]
      exact AA.add_mem (AA.add_mem hd (AA.mul_mem (AA.algebraMap_mem c) h0)) (AA.algebraMap_mem c)
    · refine ⟨0, ?_⟩
      have : (x * X 1 - C 0 * X 0 : P2) = (x - C c * X 0) * X 1 + C c * (X 0 * X 1) := by
        simp; ring
      rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, this]
      exact AA.add_mem (AA.mul_mem hc h2) (AA.mul_mem (AA.algebraMap_mem c) h3)

theorem AA_eq (p : P2) (hp : p ∈ AA) : eval pa p = eval pb p :=
  (jet (Set.range ff) (by rintro _ ⟨j, rfl⟩; exact ff_eq j) p hp).1

theorem neg : ¬ (∀ (f : Fin 4 → P2),
      (∀ j : Fin 4, f j ∉ Algebra.adjoin ℂ (f '' {k | k ≠ j})) →
      Algebra.adjoin ℂ (Set.range f) ≠ ⊤ →
      ∃ g : Fin 3 → P2,
        Algebra.adjoin ℂ (Set.range f) ≤ Algebra.adjoin ℂ (Set.range g) ∧
        Algebra.adjoin ℂ (Set.range g) ≠ ⊤) := by
  intro h
  have hA : ∀ j : Fin 4, ff j ∉ Algebra.adjoin ℂ (ff '' {k | k ≠ j}) := by
    intro j hj
    have := (jet (ff '' {k | k ≠ j}) (by rintro _ ⟨k, -, rfl⟩; exact ff_eq k) (ff j) hj).2
    rw [← Set.image_comp] at this
    exact linInd.notMem_span_image (s := {k | k ≠ j}) (by simp) this
  have hB : Algebra.adjoin ℂ (Set.range ff) ≠ ⊤ := by
    intro htop
    have hx : (X 0 : P2) ∈ AA := by
      show (X 0 : P2) ∈ Algebra.adjoin ℂ (Set.range ff)
      rw [htop]
      exact Algebra.mem_top
    have := AA_eq _ hx
    simp [pa, pb] at this
    norm_num at this
  obtain ⟨g, hg1, hg2⟩ := h ff hA hB
  · by_cases hcase : ∀ i, eval pa (g i) = eval pb (g i)
    · have hsub : Submodule.span ℂ (Set.range (D ∘ ff)) ≤ Submodule.span ℂ (Set.range (D ∘ g)) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have := (jet (Set.range g) (by rintro _ ⟨i, rfl⟩; exact hcase i) (ff j)
          (hg1 (Algebra.subset_adjoin ⟨j, rfl⟩))).2
        rw [← Set.range_comp] at this
        exact this
      have e1 := Submodule.finrank_mono hsub
      have e2 : Module.finrank ℂ (Submodule.span ℂ (Set.range (D ∘ ff))) = 4 := by
        rw [finrank_span_eq_card linInd]; rfl
      have e3 : Module.finrank ℂ (Submodule.span ℂ (Set.range (D ∘ g))) ≤ 3 := by
        have := finrank_range_le_card (R := ℂ) (D ∘ g)
        simpa [Set.finrank] using this
      omega
    · push Not at hcase
      obtain ⟨i, hi⟩ := hcase
      apply hg2
      obtain ⟨c, hc⟩ := all (g i)
      have hc0 : c ≠ 0 := by
        rintro rfl
        apply hi
        have := AA_eq _ hc
        simpa using this
      have hgi : g i ∈ Algebra.adjoin ℂ (Set.range g) := Algebra.subset_adjoin ⟨i, rfl⟩
      have hcx : (C c * X 0 : P2) ∈ Algebra.adjoin ℂ (Set.range g) := by
        have : (C c * X 0 : P2) = g i - (g i - C c * X 0) := by ring
        rw [this]
        exact Subalgebra.sub_mem _ hgi (hg1 hc)
      have hx : (X 0 : P2) ∈ Algebra.adjoin ℂ (Set.range g) := by
        have : (X 0 : P2) = C c⁻¹ * (C c * X 0) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
        rw [this]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hcx
      rw [eq_top_iff, ← MvPolynomial.adjoin_range_X]
      apply Algebra.adjoin_le
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact hx
      · exact hg1 h2

end OMA.W200

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480138.main) := by
  intro h
  exact OMA.W200.neg (h 2 le_rfl)
