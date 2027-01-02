import OMAStatements.S_arxiv_2507_10144_c2

open OMA.S_arxiv_2507_10144_c2

private lemma scaleGap (p q : ℝ) (hp : 0 < |p|) (hq : 0 < |q|) :
    ∃ t : ℝ, |t| ≤ 1 ∧ ∀ a b ε : ℝ, ε ≤ |a - t*b| → ε ≤ |b - t*a| →
      max |p| |q| * ε ≤ |p*a - q*b| := by
  rcases le_total |q| |p| with h | h
  · refine ⟨q/p, ?_, ?_⟩
    · rw [abs_div]
      exact (div_le_one₀ hp).mpr h
    intro a b ε ha _
    have he : p*a-q*b = p*(a-q/p*b) := by
      rw [mul_sub, ← mul_assoc p, mul_div_cancel₀ _ (abs_pos.mp hp)]
    rw [he, abs_mul, max_eq_left h]
    exact mul_le_mul_of_nonneg_left ha hp.le
  · refine ⟨p/q, ?_, ?_⟩
    · rw [abs_div]
      exact (div_le_one₀ hq).mpr h
    intro a b ε _ hb
    have he : q*b-p*a = q*(b-p/q*a) := by
      rw [mul_sub, ← mul_assoc q, mul_div_cancel₀ _ (abs_pos.mp hq)]
    rw [abs_sub_comm, he, abs_mul, max_eq_right h]
    exact mul_le_mul_of_nonneg_left hb hq.le

private lemma entryBound {g r s a m ε K Δ : ℝ} (hg : 0 < g) (he : 0 < ε)
    (hk : 0 ≤ K) (hs : g ≤ |s|) (hm : |r*s| ≤ m)
    (hd : m*ε ≤ |Δ|) (ha : |a| ≤ K) :
    g*ε*|r*a| ≤ K*|Δ| := by
  have hb : g*|r| ≤ m := by
    rw [abs_mul, mul_comm] at hm
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans hm
  rw [abs_mul]
  calc
    _ = |a| *(g*|r| *ε) := by ac_rfl
    _ ≤ K*|Δ| := mul_le_mul ha ((mul_le_mul_of_nonneg_right hb he.le).trans hd)
      (mul_nonneg (mul_nonneg hg.le (abs_nonneg _)) he.le) hk

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_10144_c2.main := by
  intro Ω P A K ε p mono he hk tail x y u v g hg ha hb hc hd
  let r := (x-u)*(y-v)
  let s := (x-v)*(y-u)
  have hr : 0 < |r| := by
    unfold r
    rw [abs_mul]
    exact mul_pos (hg.trans_le ha) (hg.trans_le hd)
  have hs : 0 < |s| := by
    unfold s
    rw [abs_mul]
    exact mul_pos (hg.trans_le hb) (hg.trans_le hc)
  obtain ⟨t, ht, low⟩ := scaleGap r s hr hs
  refine le_trans (mono _ _ ?_) (tail t ht)
  intro w hbad hw
  apply hbad
  obtain ⟨⟨ha',hb',hc',hd'⟩,h₁,h₂⟩ := hw
  have h := low _ _ _ h₁ h₂
  have hl : |r| ≤ max |r| |s| := le_max_left _ _
  have hu : |s| ≤ max |r| |s| := le_max_right _ _
  have hl' : |(y-v)*(x-u)| ≤ max |r| |s| := by rw [mul_comm]; exact hl
  have hu' : |(y-u)*(x-v)| ≤ max |r| |s| := by rw [mul_comm]; exact hu
  have delta :
      (x-u)*(A w).a*((y-v)*(A w).d) - (x-v)*(A w).b*((y-u)*(A w).c) =
      r*((A w).a*(A w).d) - s*((A w).b*(A w).c) := by
    unfold r s
    congr 1 <;> ac_rfl
  dsimp only [controlled, difference]
  rw [delta]
  refine ⟨abs_pos.mp ((mul_pos (hr.trans_le hl) he).trans_le h), ?_⟩
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact entryBound hg he hk ha hl' h hd'
  · rw [abs_neg]
    exact entryBound hg he hk hc hu h hb'
  · rw [abs_neg]
    exact entryBound hg he hk hb hu' h hc'
  · exact entryBound hg he hk hd hl h ha'
