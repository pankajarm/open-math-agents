import OMAStatements.S_mo_322225_c2
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

open OMA.S_mo_322225_c2

private theorem noZero {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {g : X → ℝ} (hg : Continuous g) (hn : ∀ x, g x ≠ 0) (x y : X)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * g x + t * g y ≠ 0 := by
  have aux (u v : X) (hle : g u ≤ 0) (hge : 0 ≤ g v) : False := by
    obtain ⟨z,hz⟩ := intermediate_value_univ u v hg (show 0 ∈ Set.Icc (g u) (g v) from ⟨hle,hge⟩)
    exact hn z hz
  have h₀ := ht.1
  have h₁ := sub_nonneg.mpr ht.2
  rcases (hn x).lt_or_gt with hx|hx
  · have hy : g y < 0 := lt_of_not_ge (aux x y hx.le)
    by_cases h : t = 0
    · simpa [h] using hn x
    exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos h₁ hx.le)
      (mul_neg_of_pos_of_neg (lt_of_le_of_ne h₀ (Ne.symm h)) hy)).ne
  · have hy : 0 < g y := lt_of_not_ge (fun h => aux y x h hx.le)
    by_cases h : t = 0
    · simpa [h] using hn x
    exact (add_pos_of_nonneg_of_pos (mul_nonneg h₁ hx.le)
      (mul_pos (lt_of_le_of_ne h₀ (Ne.symm h)) hy)).ne'

theorem OMA.solution : type_of% @OMA.S_mo_322225_c2.main := by
  classical
  intro V _ _ I J L F R hR h0 hL hF X _ _ _ x₀ f hf hav
  have lifts (j : J) : ∃ g : X → ℂ, Continuous g ∧ ∀ x, Complex.exp (g x) = F j (f x) := by
    let φ : C(X, ℂ) := ⟨fun x => F j (f x), (F j).continuous.comp hf⟩
    have hn (x : X) : φ x ≠ 0 := (hav x).2 j
    obtain ⟨g,⟨_,hg⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      φ (a₀ := x₀) (Complex.exp_log (hn x₀)) (fun x => hn x)
    exact ⟨g,g.continuous,fun x => congrFun hg x⟩
  choose g hgc hg using lifts
  let A : ℝ × X → V := fun p => (1 - p.1) • f p.2 + p.1 • f x₀
  let B : ℝ × X → J → ℂ := fun p j =>
    Complex.exp ((1 - p.1) • g j p.2 + p.1 • g j x₀) - F j (A p)
  have hA : Continuous A := by unfold A; fun_prop
  have hB : Continuous B := by
    apply continuous_pi
    intro j
    unfold B
    fun_prop
  refine ⟨fun p => A p + R (B p), hA.add (hR.comp hB), ?_, ?_, ?_, ?_⟩
  · intro x
    have hb : B (0,x) = 0 := by funext j; simp [B,A,hg]
    simp [hb,h0,A]
  · intro x
    have hb : B (1,x) = 0 := by funext j; simp [B,A,hg]
    simp [hb,h0,A]
  · intro t
    have ha : A (t,x₀) = f x₀ := by simp [A,← add_smul]
    have hb : B (t,x₀) = 0 := by funext j; simp only [B,ha,← add_smul,sub_add_cancel,one_smul,hg,sub_self,Pi.zero_apply]
    simp [ha,hb,h0]
  · intro t ht x
    constructor
    · intro i
      rw [map_add, hL, add_zero]
      simp only [A,map_add,map_smul,smul_eq_mul]
      exact noZero ((L i).continuous.comp hf) (fun y => (hav y).1 i) x x₀ ht
    · intro j
      rw [map_add, hF]
      unfold B
      rw [add_comm, sub_add_cancel]
      exact Complex.exp_ne_zero _
