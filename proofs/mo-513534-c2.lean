import OMAStatements.S_mo_513534_c2
import Mathlib

namespace W2

theorem inv_closure (α : ℝ) (f : ℝ → ℝ) (h1 : ∀ x, f (x + 1) = f x) (ha : ∀ x, f (x + α) = f x) :
    ∀ x, ∀ p ∈ AddSubgroup.closure ({1, α} : Set ℝ), f (x + p) = f x := by
  intro x p hp
  induction hp using AddSubgroup.closure_induction generalizing x with
  | mem y hy =>
    rcases hy with h | h
    · rw [h]; exact h1 x
    · rw [Set.mem_singleton_iff] at h; rw [h]; exact ha x
  | zero => simp
  | add a b _ _ iha ihb => rw [← add_assoc, ihb, iha]
  | neg a _ ih =>
    have := ih (x + -a)
    rw [add_assoc, neg_add_cancel, add_zero] at this
    exact this.symm

theorem const_of (α : ℝ) (hα : Irrational α) (f : ℝ → ℝ) (hf : Continuous f)
    (h1 : ∀ x, f (x + 1) = f x) (ha : ∀ x, f (x + α) = f x) : ∀ x, f x = f 0 := by
  have hd : Dense (AddSubgroup.closure ({1, α} : Set ℝ) : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff]
    have : (1 : ℝ) / α = α⁻¹ := one_div α
    rw [this]; exact hα.inv
  have key : Set.EqOn f (fun _ => f 0) (AddSubgroup.closure ({1, α} : Set ℝ) : Set ℝ) := by
    intro p hp
    have := inv_closure α f h1 ha 0 p hp
    simpa using this
  intro x
  have := Continuous.ext_on hd hf continuous_const key
  exact congrFun this x

theorem part1 : ∀ α : ℝ, Irrational α → ∀ φ : ℝ → ℝ → ℝ, OMA.S_mo_513534_c2.IsTorusField α φ →
      (∀ t x : ℝ, φ t x = φ t 0) ∧ (∀ t x : ℝ, deriv (φ t) x = 0) := by
  intro α hα
  · intro φ hφ
    obtain ⟨hs, h1, ha⟩ := hφ
    have hc : Continuous (Function.uncurry φ) := (hs 0).continuous
    have hct : ∀ t, Continuous (φ t) := fun t =>
      hc.comp (Continuous.prodMk continuous_const continuous_id)
    have hconst : ∀ t x, φ t x = φ t 0 := fun t =>
      const_of α hα (φ t) (hct t) (h1 t) (ha t)
    refine ⟨hconst, ?_⟩
    intro t x
    have : φ t = fun _ => φ t 0 := funext (hconst t)
    rw [this]; simp
theorem part2 : ∀ α : ℝ, ∀ g : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n g) → OMA.S_mo_513534_c2.IsTorusField α (fun t _ => g t) := by
  intro α
  · intro g hg
    refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl⟩
    intro n
    have : Function.uncurry (fun (t : ℝ) (_ : ℝ) => g t) = g ∘ Prod.fst := by
      funext p; rfl
    rw [this]
    exact (hg n).comp contDiff_fst


theorem part3 : ∀ q : ℚ, ∃ φ : ℝ → ℝ → ℝ, OMA.S_mo_513534_c2.IsTorusField (q : ℝ) φ ∧ ∃ x : ℝ, φ 0 x ≠ φ 0 0 := by
  intro q
  set d : ℝ := (q.den : ℝ) with hd
  have hdpos : (0 : ℝ) < d := by rw [hd]; exact_mod_cast q.den_pos
  refine ⟨fun _ x => Real.cos (2 * Real.pi * d * x), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro n
    have : Function.uncurry (fun (_ : ℝ) (x : ℝ) => Real.cos (2 * Real.pi * d * x))
        = (fun x => Real.cos (2 * Real.pi * d * x)) ∘ Prod.snd := by funext p; rfl
    rw [this]
    refine ContDiff.comp ?_ contDiff_snd
    exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · intro t x
    have : 2 * Real.pi * d * (x + 1) = 2 * Real.pi * d * x + (q.den : ℤ) * (2 * Real.pi) := by
      rw [hd]; push_cast; ring
    simp only
    rw [this, Real.cos_add_int_mul_two_pi]
  · intro t x
    have hq : (q : ℝ) * d = (q.num : ℝ) := by
      rw [hd]; exact_mod_cast Rat.mul_den_eq_num q
    have : 2 * Real.pi * d * (x + (q : ℝ)) = 2 * Real.pi * d * x + (q.num : ℤ) * (2 * Real.pi) := by
      have : 2 * Real.pi * d * (x + (q : ℝ)) = 2 * Real.pi * d * x + ((q : ℝ) * d) * (2 * Real.pi) := by ring
      rw [this, hq]
    simp only
    rw [this, Real.cos_add_int_mul_two_pi]
  · refine ⟨1 / (2 * d), ?_⟩
    simp only
    have : 2 * Real.pi * d * (1 / (2 * d)) = Real.pi := by field_simp
    rw [this, Real.cos_pi]; simp; norm_num

end W2

theorem OMA.solution : type_of% @OMA.S_mo_513534_c2.main :=
  ⟨W2.part1, W2.part2, W2.part3⟩

