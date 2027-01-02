import OMAStatements.S_arxiv_1803_00379_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_arxiv_1803_00379_c2

private theorem along {F : ℝ → ℝ} (g : ℝ → ℝ) (x d a : ℝ)
    (hf : derivAt F (g x) d) (hg : ∀ h, g (x+h) = g x + a*h) :
    derivAt (fun s => F (g s)) x (d*a) := by
  intro ε hε
  have ha : 0 < |a|+1 := by positivity
  obtain ⟨δ,hδ,hd⟩ := hf (ε / (|a|+1)) (div_pos hε ha)
  refine ⟨δ / (|a|+1), div_pos hδ ha, ?_⟩
  intro h hh
  have e : |a*h| < δ := by
    rw [abs_mul]
    linarith [(lt_div_iff₀ ha).mp hh, abs_nonneg h]
  have k : ε/(|a|+1) * |a| ≤ ε := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ ha).mpr (by linarith)
  dsimp only
  rw [hg,mul_assoc]
  apply le_trans (hd _ e)
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right k (abs_nonneg _)

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00379_c2.main := by
  intro I F F' M hM hF hdiff hI
  let f := fun t x p : ℝ => F ((1+t)*p + -x)
  have mass : ∀ t : ℝ, 0 ≤ t → ∀ x, I (f t x) = M/(1+t) := by
    intro t ht x
    exact hI (1+t) (-x) (by linarith)
  refine ⟨f,?_,fun _ _ _ => hF _,?_,?_⟩
  · intro x p
    simp [f,sub_eq_add_neg]
  · intro t ht x
    rw [mass t ht]
    exact ⟨rfl,div_pos hM (by linarith)⟩
  · intro t ht x p
    let d := F' ((1+t)*p + -x)
    refine ⟨d*p,d*(-1),d*(1+t),0,?_,?_,?_,?_,?_⟩
    · exact along (fun s => (1+s)*p + -x) t d p (hdiff _) (by intro h; ring)
    · exact along (fun y => (1+t)*p + -y) x d (-1) (hdiff _) (by intro h; ring)
    · exact along (fun u => (1+t)*u + -x) p d (1+t) (hdiff _) (by intro h; ring)
    · intro ε hε
      refine ⟨1,one_pos,?_⟩
      intro h _
      dsimp only
      rw [mass _ ht.le,mass _ ht.le,sub_self,zero_mul,sub_zero,abs_zero]
      exact mul_nonneg hε.le (abs_nonneg _)
    · ring
