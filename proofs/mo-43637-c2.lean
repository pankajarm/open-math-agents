import OMAStatements.S_mo_43637_c2
import Mathlib

namespace W043637
open OMA.S_mo_43637_c2

theorem abc_weak (h : ABC) : WeakABC := by
  intro ε hε n
  obtain ⟨κ, hκ, H⟩ := h ε hε
  exact ⟨κ, hκ, fun a b c ha hb hc hco _ => H a b c ha hb hc hco⟩

theorem baker_weak (h : BakerABC) : WeakABC := by
  intro ε hε n
  obtain ⟨κ, hκ, H⟩ := h ε hε
  have hX : 0 < (ε⁻¹ ^ n) ^ (1 + ε) := Real.rpow_pos_of_pos (pow_pos (inv_pos.mpr hε) n) _
  refine ⟨κ / (ε⁻¹ ^ n) ^ (1 + ε), div_pos hκ hX, fun a b c ha hb hc hco hn => ?_⟩
  have := H a b c ha hb hc hco
  rw [hn, Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hε.le) n) (Nat.cast_nonneg _)] at this
  rw [div_mul_eq_mul_div, div_lt_iff₀ hX]
  linarith [mul_comm ((ε⁻¹ ^ n) ^ (1 + ε)) ((rad (a * b * c) : ℝ) ^ (1 + ε))]

theorem rad_le (m : ℕ) (S : Finset ℕ) (hS : m.primeFactors ⊆ S) (hp : ∀ q ∈ S, 0 < q) :
    rad m ≤ S.prod id := by
  unfold rad
  apply Finset.prod_le_prod_of_subset_of_one_le' hS
  intro i hi _
  exact hp i hi

theorem weak_sunit (h : WeakABC) (S : Finset ℕ) :
    {q : ℕ × ℕ | 0 < q.1 ∧ 0 < q.2 ∧ Nat.Coprime q.1 q.2 ∧
        (q.1 * q.2 * (q.1 + q.2)).primeFactors ⊆ S}.Finite := by
  classical
  set T := S.filter Nat.Prime with hT
  -- constants for each n ≤ card T
  have hk : ∀ n : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c →
      Nat.Coprime a b → (a * b * c).primeFactors.card = n →
        κ * (c : ℝ) < (rad (a * b * c) : ℝ) ^ (1 + (1:ℝ)) := fun n => h 1 one_pos n
  choose κ hκ H using hk
  -- a uniform positive lower bound on κ n for n ≤ card T
  set K : ℝ := ((Finset.range (T.card + 1)).image κ).min' (by simp) with hK
  have hKpos : 0 < K := by
    obtain ⟨x, hx, hxK⟩ := Finset.exists_min_image (Finset.range (T.card + 1)) κ (by simp)
    have : K = κ x := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem κ hx)
      · apply Finset.le_min'
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        exact hxK z hz
    rw [this]; exact hκ x
  set B : ℝ := ((T.prod id : ℕ) : ℝ) ^ (1 + (1:ℝ)) / K with hB
  apply Set.Finite.subset (Set.finite_Iic ((⌈B⌉₊, ⌈B⌉₊) : ℕ × ℕ))
  rintro ⟨a, b⟩ ⟨ha, hb, hco, hsub⟩
  simp only at ha hb hco hsub
  have hsubT : (a * b * (a + b)).primeFactors ⊆ T := by
    intro q hq
    rw [hT, Finset.mem_filter]
    exact ⟨hsub hq, Nat.prime_of_mem_primeFactors hq⟩
  have hn : (a * b * (a + b)).primeFactors.card ≤ T.card := Finset.card_le_card hsubT
  set n := (a * b * (a + b)).primeFactors.card with hn'
  have h1 := H n a b (a + b) ha hb rfl hco rfl
  have hKle : K ≤ κ n := Finset.min'_le _ _ (Finset.mem_image_of_mem κ (by
    rw [Finset.mem_range]; omega))
  have hrad : (rad (a * b * (a + b)) : ℝ) ≤ ((T.prod id : ℕ) : ℝ) := by
    exact_mod_cast rad_le _ T hsubT (fun q hq => (Finset.mem_filter.mp hq).2.pos)
  have hrp : (rad (a * b * (a + b)) : ℝ) ^ (1 + (1:ℝ)) ≤ ((T.prod id : ℕ) : ℝ) ^ (1 + (1:ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hrad (by norm_num)
  have hab : ((a + b : ℕ) : ℝ) < B := by
    rw [hB, lt_div_iff₀ hKpos]
    have : K * ((a + b : ℕ) : ℝ) ≤ κ n * ((a + b : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hKle (Nat.cast_nonneg _)
    linarith
  have hc : ((a + b : ℕ) : ℝ) ≤ (⌈B⌉₊ : ℝ) := le_trans hab.le (Nat.le_ceil B)
  have hc' : a + b ≤ ⌈B⌉₊ := by exact_mod_cast hc
  show (a, b) ≤ (⌈B⌉₊, ⌈B⌉₊)
  exact Prod.mk_le_mk.mpr ⟨by omega, by omega⟩

end W043637

theorem OMA.solution : type_of% @OMA.S_mo_43637_c2.main :=
  ⟨W043637.abc_weak, W043637.baker_weak, W043637.weak_sunit⟩
