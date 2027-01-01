import OMAStatements.S_arxiv_2509_03045_c2

open OMA.S_arxiv_2509_03045_c2

private noncomputable def correction (b : ℝ) : ℝ := b*(1+4*b)/(1+2*b)

private lemma weight_pos {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (hu : 3*b < 1) :
    0 < 1 + b*(s-3) := by
  nlinarith [mul_nonneg hs hb]

private lemma centeredFormula {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (hu : 3*b < 1) :
    radialFisher b s - correction b * (s^2 - 5*s) =
      s + (4*s*(s-5)^2) * (b^2 * (b/(1+2*b)) * (b/(1+b*(s-3)))) := by
  have hd := weight_pos hs hb hu
  have hn : 0 < 1 + 2*b := by linarith
  unfold radialFisher correction
  field_simp
  ring

private noncomputable def centered (b s : ℝ) : ℝ :=
  radialFisher b s - correction b * (s^2-5*s)

private noncomputable def factor (a b : ℝ) := (b^2-a^2)*(b/(1+2*b))*b/25

private lemma tilt {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (hu : 3*b < 1) :
    (19-s)/100 ≤ 1/(1+b*(s-3)) := by
  have hp : 0 < 1+s := by linarith
  have hd := weight_pos hs hb hu
  have l : (19-s)/100 ≤ 1/(1+s) := by
    rw [div_le_div_iff₀ (by linarith : (0:ℝ) < 100) hp]
    linarith [sq_nonneg (s-9)]
  refine l.trans ?_
  rw [div_le_div_iff₀ hp hd]
  linarith [mul_nonneg hs (show 0 ≤ 1-b by linarith)]

private lemma pointwise {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hab : a < b)
    (hu : 3*b < 1) (hsq : 0 < b^2-a^2) :
    factor a b * fourth s ≤ centered b s - centered a s := by
  have hb := ha.trans_lt hab
  have hu' : 3*a < 1 := by linarith
  have ha₁ : 0 < 1 + 2*a := by linarith
  have hb₁ : 0 < 1 + 2*b := by linarith
  have ha₂ := weight_pos hs ha hu'
  have hb₂ := weight_pos hs hb.le hu
  have first : a/(1+2*a) ≤ b/(1+2*b) := by
    rw [div_le_div_iff₀ ha₁ hb₁]
    linarith
  have second' : a/(1+a*(s-3)) ≤ b/(1+b*(s-3)) := by
    rw [div_le_div_iff₀ ha₂ hb₂]
    linarith
  have pos := div_pos hb hb₁
  have m := mul_le_mul (mul_le_mul_of_nonneg_left first (sq_nonneg a)) second'
    (div_nonneg ha ha₂.le) (mul_nonneg (sq_nonneg a) pos.le)
  have n := mul_le_mul_of_nonneg_left (tilt hs hb.le hu)
    (mul_nonneg (mul_nonneg hsq.le pos.le) hb.le)
  have p : 0 ≤ 4*s*(s-5)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  unfold centered factor fourth
  rw [centeredFormula hs hb.le hu, centeredFormula hs ha hu']
  apply le_sub_iff_add_le.mpr
  have step := add_le_add (mul_le_mul_of_nonneg_left n p)
    (add_le_add_right (mul_le_mul_of_nonneg_left m p) s)
  refine le_trans ?_ (le_trans step ?_) <;> exact le_of_eq (by ring)

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03045_c2.main := by
  intro μ hs es ht et a b ha hab hu fa fb
  have hb := ha.trans_lt hab
  have hsq : 0 < b^2-a^2 := by
    linarith [mul_pos (sub_pos.mpr hab) (add_pos_of_pos_of_nonneg hb ha)]
  have hn : 0 < 1+2*b := by linarith
  have eq (c : ℝ) (fc : μ.finite (radialFisher c)) :
      μ.finite (centered c) ∧ μ.E (centered c) = μ.E (radialFisher c) := by
    obtain ⟨hc,h⟩ := μ.scale (correction c) second hs
    obtain ⟨hf,he⟩ := μ.sub _ _ fc hc
    rw [h,es,mul_zero,sub_zero] at he
    exact ⟨hf,he⟩
  refine ⟨div_pos (mul_pos (mul_pos (by linarith) hsq) (pow_pos hb 2)) hn, ?_⟩
  obtain ⟨iq,eq₁⟩ := μ.scale (factor a b) fourth ht
  obtain ⟨idiff,eq₂⟩ := μ.sub _ _ (eq b fb).1 (eq a fa).1
  have h := μ.mono _ _ iq idiff (fun _ hx => pointwise hx ha hab hu hsq)
  rw [eq₁, et, eq₂, (eq b fb).2, (eq a fa).2] at h
  refine le_trans (le_of_eq ?_) h
  unfold factor
  ring
