import OMAStatements.S_arxiv_1912_07733_c2
import Mathlib

namespace Wd01A

open OMA.S_arxiv_1912_07733_c2

def splice (p q : ℤ → ℤ) (t : ℤ) : ℤ → ℤ := fun s => if s < t then p s else q s

lemma splice_path (a b c t x : ℤ) (p q : ℤ → ℤ) (hp : IsPath a b x (p b) p)
    (hq : IsPath c b (q c) (q b) q) (hat : a ≤ t) (hct : c ≤ t) (htb : t ≤ b)
    (hpt : p t = q t) (hb : p b = q b) : IsPath a b x (p b) (splice p q t) := by
  obtain ⟨hpa, -, hps⟩ := hp
  obtain ⟨-, -, hqs⟩ := hq
  refine ⟨?_, ?_, ?_⟩
  · unfold splice
    split_ifs with h
    · exact hpa
    · have : a = t := by omega
      subst this; rw [← hpt, hpa]
  · unfold splice
    rw [if_neg (by omega), hb]
  · intro s hs
    obtain ⟨hs1, hs2⟩ := hs
    unfold splice
    by_cases h1 : s + 1 < t
    · rw [if_pos h1, if_pos (by omega)]
      exact hps s ⟨hs1, hs2⟩
    · by_cases h2 : s < t
      · have : s + 1 = t := by omega
        rw [if_neg h1, if_pos h2]
        have h3 := hps s ⟨hs1, hs2⟩
        rw [this] at h3 ⊢
        rw [← hpt]; exact h3
      · rw [if_neg h1, if_neg h2]
        exact hqs s ⟨by omega, hs2⟩

lemma ico_split (f : ℤ → ℝ) (a b t : ℤ) (hat : a ≤ t) (htb : t ≤ b) :
    ∑ s ∈ Finset.Ico a b, f s = (∑ s ∈ Finset.Ico a t, f s) + ∑ s ∈ Finset.Ico t b, f s := by
  rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a t b),
    Finset.Ico_union_Ico_eq_Ico hat htb]

lemma splice_score (w : ℤ × ℤ → ℝ) (a b t : ℤ) (p q : ℤ → ℤ) (hat : a ≤ t) (htb : t ≤ b) :
    score w a b (splice p q t) =
      (∑ s ∈ Finset.Ico a t, w (vertex p s)) + ∑ s ∈ Finset.Ico t b, w (vertex q s) := by
  unfold score
  rw [ico_split _ a b t hat htb]
  congr 1
  · apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_Ico] at hs
    simp [vertex, splice, hs.2]
  · apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_Ico] at hs
    simp [vertex, splice, not_lt.mpr hs.1]

lemma score_split (w : ℤ × ℤ → ℝ) (a b t : ℤ) (p : ℤ → ℤ) (hat : a ≤ t) (htb : t ≤ b) :
    score w a b p =
      (∑ s ∈ Finset.Ico a t, w (vertex p s)) + ∑ s ∈ Finset.Ico t b, w (vertex p s) := by
  unfold score
  exact ico_split _ a b t hat htb

end Wd01A

open OMA.S_arxiv_1912_07733_c2 Wd01A in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_07733_c2.main := by
  intro w a c b t p q hat hct htb hp hq hb ht
  have hr : IsPath a b (p a) (p b) (splice p q t) :=
    splice_path a b c t (p a) p q hp.1 hq.1 hat hct htb ht hb
  have hr' : IsPath c b (q c) (q b) (splice q p t) :=
    splice_path c b a t (q c) q p hq.1 hp.1 hct hat htb ht.symm hb.symm
  obtain ⟨h1, h1eq⟩ := hp.2 _ hr
  obtain ⟨h2, -⟩ := hq.2 _ hr'
  rw [splice_score w a b t p q hat htb, score_split w a b t p hat htb] at h1
  rw [splice_score w c b t q p hct htb, score_split w c b t q hct htb] at h2
  have heq : score w a b (splice p q t) = score w a b p := by
    rw [splice_score w a b t p q hat htb, score_split w a b t p hat htb]
    linarith
  have hE := h1eq heq
  intro s hs
  have := hE ⟨le_trans hat hs.1, hs.2⟩
  obtain ⟨hs1, -⟩ := hs
  by_cases h : s < t
  · omega
  · simp only [splice, if_neg h] at this
    exact this.symm
