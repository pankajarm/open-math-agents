import OMAStatements.S_arxiv_1906_09863_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_1906_09863_c2

private theorem dominate {Y : Type} (cap : Set Y → ℝ) (law : ℝ → ℝ)
    (u v : Y → ℝ) (mono : Monotone cap)
    (dec : ∀ s t, 0 < s → s < t → law t < law s)
    (pos : ∀ x, 0 < v x)
    (norm : ∀ t, 0 < t → cap {x | t ≤ u x} = law t ∧ cap {x | t ≤ v x} = law t)
    (test : levelTest u v) (x : Y) : u x ≤ v x := by
  by_contra! bad
  obtain ⟨inside,outside,osc⟩ := test
  let ε := (u x - v x) / (3 * v x)
  have he : 0 < ε := div_pos (sub_pos.mpr bad) (by linarith [pos x])
  have he' : ε * (3*v x) = u x - v x :=
    div_mul_cancel₀ _ (by linarith [pos x])
  obtain ⟨t,ht,small⟩ := osc ε (v x) he
  have hp := lt_trans (pos x) ht
  have hb : t < (1+ε)*t := by linarith [mul_pos he hp]
  have low : ¬ ∀ y, v y = t → (1+ε)*t ≤ u y := by
    intro h
    have sub : {w | t ≤ v w} ⊆ {w | (1+ε)*t ≤ u w} :=
      fun w hw => inside t _ hp (hp.trans hb) h w hw
    have hc := mono sub
    rw [(norm t hp).2, (norm _ (hp.trans hb)).1] at hc
    exact (dec _ _ hp hb).not_ge hc
  obtain ⟨z,hz0⟩ := not_forall.mp low
  obtain ⟨hz,hz1⟩ := Classical.not_imp.mp hz0
  have hz' := lt_of_not_ge hz1
  have top : ∀ y, v y = t → u y ≤ (1+2*ε)*t := by
    intro y hy
    linarith [small y z hy hz]
  have h := outside t _ hp (by linarith : 0 < 1+2*ε) top x ht
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_09863_c2.main := by
  intro Y cap law u v mono dec pos norm uv vu
  funext x
  exact le_antisymm
    (dominate cap law u v mono dec (fun z => (pos z).2) norm uv x)
    (dominate cap law v u mono dec (fun z => (pos z).1)
      (fun t h => (norm t h).symm) vu x)
