import OMAStatements.S_arxiv_2010_10766_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_2010_10766_c2

private theorem positivePair {spec : ℝ → ℝ → ℝ → ℝ → Prop}
    {f : ℝ → ℝ} {m : ℕ} (h : channel spec f m)
    {k : ℝ} (hk : 0 < k) (hf : 0 < f k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, 0 < a → a < δ →
      ∃ x y, spec k a x y ∧ 0 < x ∧ a^(2*m)*f k/2 < x^2 := by
  obtain ⟨R,C,hr,hc,hpair⟩ := h k hk
  refine ⟨min R (f k / (2*C)), lt_min hr (div_pos hf (by linarith)), ?_⟩
  intro a ha hd
  obtain ⟨ar, ac⟩ := lt_min_iff.mp hd
  obtain ⟨x,y,w,hx,hn,est⟩ := hpair a ha ar
  have scale : 0 < a^(2*m) := pow_pos ha _
  have small : a*C < f k / 2 := by
    have e := (lt_div_iff₀ (by linarith : (0:ℝ) < 2*C)).mp ac
    linarith
  have gain := mul_lt_mul_of_pos_left small scale
  have strong : a^(2*m)*f k/2 < x^2 := by
    linarith [(abs_le.mp est).1, sq_nonneg y]
  have pos : 0 < x^2 := lt_trans (half_pos (mul_pos scale hf)) strong
  rcases lt_trichotomy 0 x with hp | hz | hm
  · exact ⟨x,w+y,hx,hp,strong⟩
  · rw [← hz] at pos
    norm_num at pos
  · exact ⟨-x,w-y,hn,neg_pos.mpr hm, by simpa using strong⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_10766_c2.main := by
  intro spec I J k₁ k₂ h hI hJ first second k hk
  by_cases hlt : k₁ < k
  · obtain ⟨δ, hd, good⟩ := positivePair first hk (hI k hlt)
    refine ⟨δ, hd, ?_⟩
    intro a ha hs
    obtain ⟨x,y,hxy,hp,hb⟩ := good a ha hs
    exact ⟨x,y,hxy,hp,Or.inl ⟨hb,hI k hlt⟩⟩
  · have hj := hJ k hk (by linarith)
    obtain ⟨δ, hd, good⟩ := positivePair second hk hj
    refine ⟨δ, hd, ?_⟩
    intro a ha hs
    obtain ⟨x,y,hxy,hp,hb⟩ := good a ha hs
    exact ⟨x,y,hxy,hp,Or.inr ⟨hb,hj⟩⟩
