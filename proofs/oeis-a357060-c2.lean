import OMAStatements.S_oeis_a357060_c2

/-! Proof of oeis-a357060-c2. Part (i) is the former edition's proof on upstream main
(proofs/oeis-a357060.lean, by 7fff-zip), copied with the statement namespace renamed.
Part (ii) is new: orientation signs of the division points against each drawn segment decide,
for every pair of segments, whether they are disjoint, touch at one corner or division point,
or cross at one interior point; the crossing pairs are exactly the former edition's
`crossPairs`, and the count follows. -/

namespace OMA.P_oeis_a357060_c2
open Finset OMA.S_oeis_a357060_c2

def orient (a b p : ℚ × ℚ) : ℚ := (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

lemma mem_seg {c d p : ℚ × ℚ} :
    p ∈ segment ℚ c d ↔ ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ p = c + t • (d - c) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨t, h0, h1, rfl⟩
  · rintro ⟨t, h0, h1, rfl⟩
    exact ⟨t, ⟨h0, h1⟩, rfl⟩

lemma orient_comb (a b c d : ℚ × ℚ) (t : ℚ) :
    orient a b (c + t • (d - c)) = (1 - t) * orient a b c + t * orient a b d := by
  simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

lemma orient_on {a b p : ℚ × ℚ} (h : p ∈ segment ℚ a b) : orient a b p = 0 := by
  obtain ⟨t, -, -, rfl⟩ := mem_seg.1 h
  rw [orient_comb]
  simp only [orient]
  ring

lemma seg_disj {a b c d p : ℚ × ℚ}
    (h : (0 < orient a b c ∧ 0 < orient a b d) ∨ (orient a b c < 0 ∧ orient a b d < 0))
    (h1 : p ∈ segment ℚ a b) (h2 : p ∈ segment ℚ c d) : False := by
  have h0 := orient_on h1
  obtain ⟨t, ht0, ht1, rfl⟩ := mem_seg.1 h2
  rw [orient_comb] at h0
  rcases h with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · nlinarith [mul_nonneg ht0 hd.le, mul_nonneg (sub_nonneg.2 ht1) hc.le]
  · nlinarith [mul_nonneg ht0 (neg_nonneg.2 hd.le), mul_nonneg (sub_nonneg.2 ht1) (neg_nonneg.2 hc.le)]

lemma seg_touch {a b c d p : ℚ × ℚ} (hc : orient a b c = 0) (hd : orient a b d ≠ 0)
    (h1 : p ∈ segment ℚ a b) (h2 : p ∈ segment ℚ c d) : p = c := by
  have h0 := orient_on h1
  obtain ⟨t, -, -, rfl⟩ := mem_seg.1 h2
  rw [orient_comb, hc] at h0
  have : t = 0 := by
    rcases mul_eq_zero.1 (by linarith : t * orient a b d = 0) with h | h
    · exact h
    · exact absurd h hd
  simp [this]

lemma seg_touch' {a b c d p : ℚ × ℚ} (hd : orient a b d = 0) (hc : orient a b c ≠ 0)
    (h1 : p ∈ segment ℚ a b) (h2 : p ∈ segment ℚ c d) : p = d :=
  seg_touch hd hc h1 (segment_symm ℚ c d ▸ h2)

def meet (a b c d : ℚ × ℚ) : ℚ × ℚ :=
  a + (orient c d a / (orient c d a - orient c d b)) • (b - a)

lemma frac_mem {x y : ℚ} (h : x * y < 0) : 0 ≤ x / (x - y) ∧ x / (x - y) ≤ 1 := by
  rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; simp at h) with hx | hx
  · have hy : 0 < y := by nlinarith
    have hxy : x - y < 0 := by linarith
    constructor
    · exact div_nonneg_of_nonpos hx.le hxy.le
    · rw [div_le_one_of_neg hxy]; linarith
  · have hy : y < 0 := by nlinarith
    have hxy : 0 < x - y := by linarith
    constructor
    · exact div_nonneg hx.le hxy.le
    · rw [div_le_one hxy]; linarith

lemma seg_meet {a b c d : ℚ × ℚ} (h1 : orient c d a * orient c d b < 0)
    (h2 : orient a b c * orient a b d < 0) :
    meet a b c d ∈ segment ℚ a b ∧ meet a b c d ∈ segment ℚ c d := by
  obtain ⟨s0, s1⟩ := frac_mem h1
  obtain ⟨r0, r1⟩ := frac_mem h2
  refine ⟨mem_seg.2 ⟨_, s0, s1, rfl⟩, mem_seg.2 ⟨_, r0, r1, ?_⟩⟩
  have e1 : orient c d a - orient c d b ≠ 0 := by
    intro h; have : orient c d a = orient c d b := by linarith
    rw [this] at h1; nlinarith
  have e2 : orient a b c - orient a b d ≠ 0 := by
    intro h; have : orient a b c = orient a b d := by linarith
    rw [this] at h2; nlinarith
  simp only [meet] at *
  simp only [orient] at e1 e2 ⊢
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    field_simp
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    field_simp
    ring

lemma seg_unique {a b c d p q : ℚ × ℚ} (h : orient a b c * orient a b d < 0)
    (hp : p ∈ segment ℚ c d) (hq : q ∈ segment ℚ c d)
    (hp0 : orient a b p = 0) (hq0 : orient a b q = 0) : p = q := by
  obtain ⟨t, -, -, rfl⟩ := mem_seg.1 hp
  obtain ⟨s, -, -, rfl⟩ := mem_seg.1 hq
  rw [orient_comb] at hp0 hq0
  have e : orient a b d - orient a b c ≠ 0 := by
    intro h'; have : orient a b c = orient a b d := by linarith
    rw [this] at h; nlinarith
  have : (t - s) * (orient a b d - orient a b c) = 0 := by linarith
  rcases mul_eq_zero.1 this with h' | h'
  · rw [show t = s by linarith]
  · exact absurd h' e

lemma seg_cross {a b c d p : ℚ × ℚ} (h1 : orient c d a * orient c d b < 0)
    (h2 : orient a b c * orient a b d < 0)
    (hp1 : p ∈ segment ℚ a b) (hp2 : p ∈ segment ℚ c d) : p = meet a b c d := by
  obtain ⟨m1, m2⟩ := seg_meet h1 h2
  exact seg_unique h2 hp2 m2 (orient_on hp1) (orient_on m1)


variable {n : ℕ}

def av (k : Fin n) : ℚ := ((k : ℕ) : ℚ) + 1

lemma len_pos (n : ℕ) : 0 < len n := by unfold len; positivity

lemma av_ge (k : Fin n) : 1 ≤ av k := by
  unfold av; have : (0 : ℚ) ≤ ((k : ℕ) : ℚ) := Nat.cast_nonneg _; linarith

lemma av_lt (k : Fin n) : av k < len n := by
  unfold av len
  have : ((k : ℕ) : ℚ) < (n : ℚ) := by exact_mod_cast k.isLt
  linarith

lemma av_lt_av {k l : Fin n} (h : k < l) : av k < av l := by
  unfold av
  have : ((k : ℕ) : ℚ) < ((l : ℕ) : ℚ) := by exact_mod_cast h
  linarith

lemma av_inj {k l : Fin n} (h : av k = av l) : k = l := by
  unfold av at h
  exact Fin.ext (by exact_mod_cast (by linarith : ((k : ℕ) : ℚ) = ((l : ℕ) : ℚ)))

def F (n : ℕ) (d : Fin 4) (k l : Fin n) : ℚ :=
  ![av k * (av k - av l), (len n - av k) * (av l - av k),
    (len n - av k) ^ 2 + av k * av l, (len n - av k) * (len n - av l) + av k ^ 2] d

def G (n : ℕ) (d : Fin 4) (l : Fin n) : ℚ :=
  ![0, len n * av l, len n ^ 2, len n * (len n - av l)] d

def H (n : ℕ) (d : Fin 4) : ℚ := ![0, 0, len n ^ 2, len n ^ 2] d

lemma orient_dd (i d : Fin 4) (k l : Fin n) :
    orient (divPt n i k) (divPt n (i+1) k) (divPt n (i+d) l) = F n d k l := by
  fin_cases i <;> fin_cases d <;> simp [orient, divPt, F, av] <;> ring

lemma orient_sd (j d : Fin 4) (l : Fin n) :
    orient (sqCorner n j) (sqCorner n (j+1)) (divPt n (j+d) l) = G n d l := by
  fin_cases j <;> fin_cases d <;> simp [orient, divPt, sqCorner, G, av] <;> ring

lemma orient_sc (j d : Fin 4) :
    orient (sqCorner n j) (sqCorner n (j+1)) (sqCorner n (j+d)) = H n d := by
  fin_cases j <;> fin_cases d <;> simp [orient, sqCorner, H] <;> ring

lemma four (d : Fin 4) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by fin_cases d <;> simp

lemma side_side (i j : Fin 4) (hij : i ≠ j) (p : ℚ × ℚ)
    (h1 : p ∈ segment ℚ (sqCorner n i) (sqCorner n (i+1)))
    (h2 : p ∈ segment ℚ (sqCorner n j) (sqCorner n (j+1))) : ∃ m, p = sqCorner n m := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by abel⟩
  have e1 := orient_sc (n := n) i d
  have e2 := orient_sc (n := n) i (d+1)
  rw [← add_assoc] at e2
  have hN := len_pos n
  rcases four d with rfl | rfl | rfl | rfl
  · simp at hij
  · have v1 : H n 1 = 0 := rfl
    have v2 : H n (1+1) = len n ^ 2 := rfl
    rw [v1] at e1; rw [v2] at e2
    exact ⟨_, seg_touch e1 (by rw [e2]; positivity) h1 h2⟩
  · have v1 : H n 2 = len n ^ 2 := rfl
    have v2 : H n (2+1) = len n ^ 2 := rfl
    rw [v1] at e1; rw [v2] at e2
    exact (seg_disj (Or.inl ⟨by rw [e1]; positivity, by rw [e2]; positivity⟩) h1 h2).elim
  · have v1 : H n 3 = len n ^ 2 := rfl
    have v2 : H n (3+1) = 0 := rfl
    rw [v1] at e1; rw [v2] at e2
    exact ⟨_, seg_touch' e2 (by rw [e1]; positivity) h1 h2⟩


lemma side_chord (j i : Fin 4) (k : Fin n) (p : ℚ × ℚ)
    (h1 : p ∈ segment ℚ (sqCorner n j) (sqCorner n (j+1)))
    (h2 : p ∈ segment ℚ (divPt n i k) (divPt n (i+1) k)) :
    p = divPt n i k ∨ p = divPt n (i+1) k := by
  obtain ⟨d, rfl⟩ : ∃ d, i = j + d := ⟨i - j, by abel⟩
  have e1 := orient_sd (n := n) j d k
  have e2 := orient_sd (n := n) j (d+1) k
  rw [← add_assoc] at e2
  have hN := len_pos n
  have hb := av_ge k
  have hbN := av_lt k
  rcases four d with rfl | rfl | rfl | rfl
  · have v1 : G n 0 k = 0 := rfl
    have v2 : G n (0+1) k = len n * av k := rfl
    rw [v1] at e1; rw [v2] at e2
    exact Or.inl (seg_touch e1 (by rw [e2]; positivity) h1 h2)
  · have v1 : G n 1 k = len n * av k := rfl
    have v2 : G n (1+1) k = len n ^ 2 := rfl
    rw [v1] at e1; rw [v2] at e2
    exact (seg_disj (Or.inl ⟨by rw [e1]; positivity, by rw [e2]; positivity⟩) h1 h2).elim
  · have v1 : G n 2 k = len n ^ 2 := rfl
    have v2 : G n (2+1) k = len n * (len n - av k) := rfl
    rw [v1] at e1; rw [v2] at e2
    exact (seg_disj (Or.inl ⟨by rw [e1]; positivity,
      by rw [e2]; exact mul_pos hN (by linarith)⟩) h1 h2).elim
  · have v1 : G n 3 k = len n * (len n - av k) := rfl
    have v2 : G n (3+1) k = 0 := rfl
    rw [v1] at e1; rw [v2] at e2
    exact Or.inr (seg_touch' e2 (by rw [e1]; exact (mul_pos hN (by linarith)).ne') h1 h2)

lemma cc_eq (i j : Fin 4) (k : Fin n) (hij : i ≠ j) (p : ℚ × ℚ)
    (h1 : p ∈ segment ℚ (divPt n i k) (divPt n (i+1) k))
    (h2 : p ∈ segment ℚ (divPt n j k) (divPt n (j+1) k)) : ∃ m, p = divPt n m k := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by abel⟩
  have e1 := orient_dd (n := n) i d k k
  have e2 := orient_dd (n := n) i (d+1) k k
  rw [← add_assoc] at e2
  have hN := len_pos n
  have ha := av_ge k
  have haN := av_lt k
  have hNa : 0 < len n - av k := by linarith
  rcases four d with rfl | rfl | rfl | rfl
  · simp at hij
  · have v1 : F n 1 k k = (len n - av k) * (av k - av k) := rfl
    have v2 : F n (1+1) k k = (len n - av k) ^ 2 + av k * av k := rfl
    rw [v1, sub_self, mul_zero] at e1; rw [v2] at e2
    exact ⟨_, seg_touch e1 (by rw [e2]; positivity) h1 h2⟩
  · have v1 : F n 2 k k = (len n - av k) ^ 2 + av k * av k := rfl
    have v2 : F n (2+1) k k = (len n - av k) * (len n - av k) + av k ^ 2 := rfl
    rw [v1] at e1; rw [v2] at e2
    exact (seg_disj (Or.inl ⟨by rw [e1]; positivity, by rw [e2]; positivity⟩) h1 h2).elim
  · have v1 : F n 3 k k = (len n - av k) * (len n - av k) + av k ^ 2 := rfl
    have v2 : F n (3+1) k k = av k * (av k - av k) := rfl
    rw [v1] at e1; rw [v2, sub_self, mul_zero] at e2
    exact ⟨_, seg_touch' e2 (by rw [e1]; positivity) h1 h2⟩

lemma cc_signs (i d : Fin 4) (hd : d = 0 ∨ d = 3) (k l : Fin n) (hkl : k < l) :
    orient (divPt n (i+d) l) (divPt n (i+d+1) l) (divPt n i k) *
      orient (divPt n (i+d) l) (divPt n (i+d+1) l) (divPt n (i+1) k) < 0 ∧
    orient (divPt n i k) (divPt n (i+1) k) (divPt n (i+d) l) *
      orient (divPt n i k) (divPt n (i+1) k) (divPt n (i+d+1) l) < 0 := by
  have e1 := orient_dd (n := n) i d k l
  have e2 := orient_dd (n := n) i (d+1) k l
  rw [← add_assoc] at e2
  have r1 := orient_dd (n := n) (i+d) (-d) l k
  rw [add_neg_cancel_right] at r1
  have r2 := orient_dd (n := n) (i+d) (-d+1) l k
  rw [show i + d + (-d + 1) = i + 1 by abel] at r2
  rw [e1, e2, r1, r2]
  have ha := av_ge k
  have hb := av_ge l
  have haN := av_lt k
  have hbN := av_lt l
  have hab := av_lt_av hkl
  have hNa : 0 < len n - av k := by linarith
  have hNb : 0 < len n - av l := by linarith
  have ha0 : 0 < av k := by linarith
  have hb0 : 0 < av l := by linarith
  rcases hd with rfl | rfl
  · show av l * (av l - av k) * ((len n - av l) * (av k - av l)) < 0 ∧
      av k * (av k - av l) * ((len n - av k) * (av l - av k)) < 0
    exact ⟨mul_neg_of_pos_of_neg (mul_pos hb0 (sub_pos.2 hab))
        (mul_neg_of_pos_of_neg hNb (sub_neg.2 hab)),
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha0 (sub_neg.2 hab))
        (mul_pos hNa (sub_pos.2 hab))⟩
  · show (len n - av l) * (av k - av l) * ((len n - av l) ^ 2 + av l * av k) < 0 ∧
      ((len n - av k) * (len n - av l) + av k ^ 2) * (av k * (av k - av l)) < 0
    exact ⟨mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hNb (sub_neg.2 hab)) (by positivity),
      mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg ha0 (sub_neg.2 hab))⟩

lemma cc_lt (i j : Fin 4) (k l : Fin n) (hkl : k < l) (p : ℚ × ℚ)
    (h1 : p ∈ segment ℚ (divPt n i k) (divPt n (i+1) k))
    (h2 : p ∈ segment ℚ (divPt n j l) (divPt n (j+1) l)) :
    (i = j ∨ i = j + 1) ∧
      p = meet (divPt n i k) (divPt n (i+1) k) (divPt n j l) (divPt n (j+1) l) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by abel⟩
  have hN := len_pos n
  have ha := av_ge k
  have hb := av_ge l
  have hbN := av_lt l
  have haN := av_lt k
  have hab := av_lt_av hkl
  rcases four d with rfl | rfl | rfl | rfl
  · obtain ⟨s1, s2⟩ := cc_signs i 0 (Or.inl rfl) k l hkl
    exact ⟨Or.inl (add_zero i).symm, seg_cross s1 s2 h1 h2⟩
  · have e1 := orient_dd (n := n) i 1 k l
    have e2 := orient_dd (n := n) i (1+1) k l
    rw [← add_assoc] at e2
    have v1 : F n 1 k l = (len n - av k) * (av l - av k) := rfl
    have v2 : F n (1+1) k l = (len n - av k) ^ 2 + av k * av l := rfl
    rw [v1] at e1; rw [v2] at e2
    exact (seg_disj (Or.inl ⟨by rw [e1]; exact mul_pos (by linarith) (by linarith),
      by rw [e2]; nlinarith⟩) h1 h2).elim
  · have e1 := orient_dd (n := n) i 2 k l
    have e2 := orient_dd (n := n) i (2+1) k l
    rw [← add_assoc] at e2
    have v1 : F n 2 k l = (len n - av k) ^ 2 + av k * av l := rfl
    have v2 : F n (2+1) k l = (len n - av k) * (len n - av l) + av k ^ 2 := rfl
    rw [v1] at e1; rw [v2] at e2
    exact (seg_disj (Or.inl ⟨by rw [e1]; nlinarith,
      by rw [e2]; nlinarith⟩) h1 h2).elim
  · obtain ⟨s1, s2⟩ := cc_signs i 3 (Or.inr rfl) k l hkl
    refine ⟨Or.inr ?_, seg_cross s1 s2 h1 h2⟩
    rw [add_assoc]
    have : (3 : Fin 4) + 1 = 0 := rfl
    rw [this, add_zero]


lemma alternating_iff (n : ℕ) (i j : Fin 4) (k l : Fin n) (h : k < l) :
    alternating (i,k) (i+1,k) (j,l) (j+1,l) ↔ i=j ∨ i=j+1 := by
  fin_cases i <;> fin_cases j <;>
    simp [alternating, between, before, h, not_lt_of_ge (le_of_lt h)]

lemma crossPairs_card (n : ℕ) : (crossPairs n).card = 8 * n.choose 2 := by
  have he : crossPairs n =
      ((univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1=p.2 ∨ p.1=p.2+1) ×ˢ
      ((univ : Finset (Fin n)) ×ˢ univ).filter (fun p => p.1<p.2) := by
    ext c
    simp only [crossPairs, mem_filter, mem_univ, true_and, mem_product]
    by_cases h : c.2.1 < c.2.2
    · simp [h, alternating_iff n c.1.1 c.1.2 c.2.1 c.2.2 h, and_comm]
    · simp [h]
  rw [he, card_product, card_product_filter_lt, card_univ, Fintype.card_fin]
  congr 1

lemma divPt_inj {i j : Fin 4} {k l : Fin n} (h : divPt n i k = divPt n j l) :
    i = j ∧ k = l := by
  have ha := av_ge k
  have hb := av_ge l
  have haN := av_lt k
  have hbN := av_lt l
  unfold av at ha hb haN hbN
  fin_cases i <;> fin_cases j <;> simp [divPt, Prod.ext_iff] at h ⊢ <;>
    first
    | exact Fin.ext h
    | exact av_inj (by unfold av; linarith [h.1, h.2])
    | exact av_inj (by unfold av; linarith [h])
    | linarith [h.1, h.2]

lemma corner_ne_divPt (m i : Fin 4) (k : Fin n) : sqCorner n m ≠ divPt n i k := by
  intro h
  have ha := av_ge k
  have haN := av_lt k
  have hN := len_pos n
  unfold av at ha haN
  fin_cases m <;> fin_cases i <;> simp [divPt, sqCorner, Prod.ext_iff] at h <;>
    first
    | linarith [h.1, h.2]
    | linarith [h]

lemma corner_inj {m m' : Fin 4} (h : sqCorner n m = sqCorner n m') : m = m' := by
  have hN := len_pos n
  fin_cases m <;> fin_cases m' <;> simp [sqCorner, Prod.ext_iff] at h ⊢ <;>
    first
    | linarith [h.1, h.2]
    | linarith [h]

def bnd (n : ℕ) : Fin 4 ⊕ Label n → ℚ × ℚ :=
  Sum.elim (sqCorner n) (fun q => divPt n q.1 q.2)

lemma bnd_inj (n : ℕ) : Function.Injective (bnd n) := by
  rintro (m | ⟨i, k⟩) (m' | ⟨j, l⟩) h <;> simp only [bnd, Sum.elim_inl, Sum.elim_inr] at h
  · rw [corner_inj h]
  · exact (corner_ne_divPt _ _ _ h).elim
  · exact (corner_ne_divPt _ _ _ h.symm).elim
  · obtain ⟨rfl, rfl⟩ := divPt_inj h
    rfl

def gx (n : ℕ) (c : PairIndex n) : ℚ × ℚ :=
  meet (divPt n c.1.1 c.2.1) (divPt n (c.1.1+1) c.2.1) (divPt n c.1.2 c.2.2) (divPt n (c.1.2+1) c.2.2)

lemma mem_cross {n : ℕ} {i j : Fin 4} {k l : Fin n} :
    ((i, j), (k, l)) ∈ crossPairs n ↔ k < l ∧ (i = j ∨ i = j + 1) := by
  simp only [crossPairs, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, (alternating_iff n i j k l h).1 h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, (alternating_iff n i j k l h).2 h'⟩

lemma gx_mem {i j : Fin 4} {k l : Fin n} (hc : ((i, j), (k, l)) ∈ crossPairs n) :
    gx n ((i, j), (k, l)) ∈ segment ℚ (divPt n i k) (divPt n (i+1) k) ∧
    gx n ((i, j), (k, l)) ∈ segment ℚ (divPt n j l) (divPt n (j+1) l) := by
  obtain ⟨hkl, hij⟩ := mem_cross.1 hc
  obtain ⟨d, hd, rfl⟩ : ∃ d : Fin 4, (d = 0 ∨ d = 3) ∧ j = i + d := by
    rcases hij with rfl | rfl
    · exact ⟨0, Or.inl rfl, (add_zero _).symm⟩
    · refine ⟨3, Or.inr rfl, ?_⟩
      rw [add_assoc]
      have : (1 : Fin 4) + 3 = 0 := rfl
      rw [this, add_zero]
  obtain ⟨s1, s2⟩ := cc_signs i d hd k l hkl
  exact seg_meet s1 s2

lemma divPt_mem_side (i : Fin 4) (k : Fin n) :
    divPt n i k ∈ segment ℚ (sqCorner n i) (sqCorner n (i+1)) := by
  have hN := len_pos n
  have ha := av_ge k
  have haN := av_lt k
  refine mem_seg.2 ⟨av k / len n, div_nonneg (by linarith) hN.le,
    (div_le_one hN).2 haN.le, ?_⟩
  unfold av at *
  fin_cases i <;> ext <;> simp [divPt, sqCorner] <;> field_simp <;> ring

lemma gx_not_bnd {c : PairIndex n} (hc : c ∈ crossPairs n) (q : Fin 4 ⊕ Label n) :
    gx n c ≠ bnd n q := by
  obtain ⟨⟨i, j⟩, ⟨k, l⟩⟩ := c
  obtain ⟨hkl, -⟩ := mem_cross.1 hc
  obtain ⟨m1, m2⟩ := gx_mem hc
  intro h
  rcases q with m | ⟨m, q⟩ <;> simp only [bnd, Sum.elim_inl, Sum.elim_inr] at h <;> rw [h] at m1 m2
  · rcases side_chord m i k _ (left_mem_segment ℚ _ _) m1 with h' | h' <;>
      exact corner_ne_divPt _ _ _ h'
  · have e1 : q = k := by
      rcases side_chord m i k _ (divPt_mem_side m q) m1 with h' | h' <;> exact (divPt_inj h').2
    have e2 : q = l := by
      rcases side_chord m j l _ (divPt_mem_side m q) m2 with h' | h' <;> exact (divPt_inj h').2
    rw [← e1, ← e2] at hkl
    exact lt_irrefl _ hkl

lemma vertex_eq (n : ℕ) :
    vertexSet n = ↑((univ : Finset (Fin 4 ⊕ Label n)).image (bnd n) ∪
      (crossPairs n).image (gx n)) := by
  ext p
  simp only [coe_union, coe_image, coe_univ, Set.image_univ, Set.mem_union, Set.mem_range,
    Set.mem_image, mem_coe]
  constructor
  · rintro ⟨e, f, hef, he, hf⟩
    rcases e with i | ⟨i, k⟩ <;> rcases f with j | ⟨j, l⟩
    · have hij : i ≠ j := fun h => hef (h ▸ rfl)
      obtain ⟨m, rfl⟩ := side_side i j hij p he hf
      exact Or.inl ⟨Sum.inl m, rfl⟩
    · rcases side_chord i j l p he hf with rfl | rfl
      · exact Or.inl ⟨Sum.inr (j, l), rfl⟩
      · exact Or.inl ⟨Sum.inr (j+1, l), rfl⟩
    · rcases side_chord j i k p hf he with rfl | rfl
      · exact Or.inl ⟨Sum.inr (i, k), rfl⟩
      · exact Or.inl ⟨Sum.inr (i+1, k), rfl⟩
    · rcases lt_trichotomy k l with hkl | rfl | hkl
      · obtain ⟨hij, rfl⟩ := cc_lt i j k l hkl p he hf
        exact Or.inr ⟨((i, j), (k, l)), mem_cross.2 ⟨hkl, hij⟩, rfl⟩
      · have hij : i ≠ j := fun h => hef (h ▸ rfl)
        obtain ⟨m, rfl⟩ := cc_eq i j k hij p he hf
        exact Or.inl ⟨Sum.inr (m, k), rfl⟩
      · obtain ⟨hij, rfl⟩ := cc_lt j i l k hkl p hf he
        exact Or.inr ⟨((j, i), (l, k)), mem_cross.2 ⟨hkl, hij⟩, rfl⟩
  · rintro (⟨q, rfl⟩ | ⟨⟨⟨i, j⟩, ⟨k, l⟩⟩, hc, rfl⟩)
    · rcases q with m | ⟨i, k⟩
      · refine ⟨Sum.inl m, Sum.inl (m + 3), ?_, left_mem_segment ℚ _ _, ?_⟩
        · intro h
          have h' : m = m + 3 := Sum.inl_injective h
          fin_cases m <;> simp at h'
        · show sqCorner n m ∈ segment ℚ (sqCorner n (m + 3)) (sqCorner n (m + 3 + 1))
          rw [add_assoc, show (3 : Fin 4) + 1 = 0 from rfl, add_zero]
          exact right_mem_segment ℚ _ _
      · exact ⟨Sum.inl i, Sum.inr (i, k), Sum.inl_ne_inr, divPt_mem_side i k,
          left_mem_segment ℚ _ _⟩
    · obtain ⟨hkl, -⟩ := mem_cross.1 hc
      obtain ⟨m1, m2⟩ := gx_mem hc
      refine ⟨Sum.inr (i, k), Sum.inr (j, l), ?_, m1, m2⟩
      intro h
      have : k = l := congrArg Prod.snd (Sum.inr_injective h)
      exact (ne_of_lt hkl) this

lemma gx_injOn (hs : simpleFigure n) : Set.InjOn (gx n) (crossPairs n) := by
  rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ hc ⟨⟨i', j'⟩, ⟨k', l'⟩⟩ hc' heq
  obtain ⟨hkl, -⟩ := mem_cross.1 hc
  obtain ⟨hkl', -⟩ := mem_cross.1 hc'
  obtain ⟨m1, m2⟩ := gx_mem hc
  obtain ⟨m3, m4⟩ := gx_mem hc'
  rw [← heq] at m3 m4
  have n12 : ((i, k) : Fin 4 × Fin n) ≠ (j, l) := fun h => (ne_of_lt hkl) (congrArg Prod.snd h)
  by_cases h3 : (i', k') = (i, k) ∨ (i', k') = (j, l)
  · by_cases h4 : (j', l') = (i, k) ∨ (j', l') = (j, l)
    · simp only [Prod.mk.injEq] at h3 h4
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (lt_irrefl _ hkl').elim
      · rfl
      · exact (lt_asymm hkl hkl').elim
      · exact (lt_irrefl _ hkl').elim
    · push Not at h4
      exact (hs _ (i, k) (j, l) (j', l') n12 h4.1.symm h4.2.symm m1 m2 m4).elim
  · push Not at h3
    exact (hs _ (i, k) (j, l) (i', k') n12 h3.1.symm h3.2.symm m1 m2 m3).elim

lemma count (n : ℕ) (hs : simpleFigure n) : (vertexSet n).ncard = 4*n^2 + 4 := by
  rw [vertex_eq, Set.ncard_coe_finset, card_union_of_disjoint, card_image_of_injective _ (bnd_inj n),
    card_image_of_injOn (gx_injOn hs), crossPairs_card, card_univ]
  · have := Nat.cast_choose_two ℚ n
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast (by nlinarith : (4 + 4*n + 8*n.choose 2 : ℚ) = 4*(n:ℚ)^2+4)
  · rw [disjoint_left]
    intro p hp hp'
    obtain ⟨q, -, rfl⟩ := mem_image.1 hp
    obtain ⟨c, hc, hcq⟩ := mem_image.1 hp'
    exact gx_not_bnd hc q hcq

lemma not_simple (n : ℕ) (hn : Odd n) (h5 : 5 ≤ n) : ¬ simpleFigure n := by
  obtain ⟨k, rfl⟩ := hn
  intro hs
  have hk : 2 ≤ k := by omega
  have hkq : (2 : ℚ) ≤ k := by exact_mod_cast hk
  let u : Fin (2*k+1) := ⟨k+1, by omega⟩
  let v : Fin (2*k+1) := ⟨2*k, by omega⟩
  let w : Fin (2*k+1) := ⟨k, by omega⟩
  let p : ℚ × ℚ := ((4*k^2 + 7*k + 4) / (2*k + 2), (k + 2) * (2*k + 1) / (2*k + 2))
  have hd : (2 * (k:ℚ) + 2) ≠ 0 := by positivity
  have hd' : ((k:ℚ) + 1) ≠ 0 := by positivity
  have e1 : p ∈ edgeSet (2*k+1) (Sum.inr (0, u)) := by
    refine mem_seg.2 ⟨(2*k+1) / (2*k+2), by positivity, (div_le_one (by positivity)).2 (by linarith), ?_⟩
    ext <;> simp [p, u, divPt, len] <;> field_simp <;> ring
  have e2 : p ∈ edgeSet (2*k+1) (Sum.inr (0, v)) := by
    refine mem_seg.2 ⟨(k+2) / (2*k+2), by positivity, (div_le_one (by positivity)).2 (by linarith), ?_⟩
    ext <;> simp [p, v, divPt, len] <;> field_simp <;> ring
  have e3 : p ∈ edgeSet (2*k+1) (Sum.inr (1, w)) := by
    refine mem_seg.2 ⟨k / (2*(k+1)^2), by positivity, (div_le_one (by positivity)).2 (by nlinarith), ?_⟩
    ext <;> simp [p, w, divPt, len] <;> field_simp <;> ring
  refine hs p (0, u) (0, v) (1, w) ?_ ?_ ?_ e1 e2 e3
  · intro h
    have : (u : ℕ) = v := congrArg (fun x : Fin 4 × Fin (2*k+1) => (x.2 : ℕ)) h
    simp [u, v] at this
    omega
  · intro h
    have := congrArg Prod.fst h
    simp at this
  · intro h
    have := congrArg Prod.fst h
    simp at this

end OMA.P_oeis_a357060_c2

open OMA.P_oeis_a357060_c2 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a357060_c2.main := by
  refine ⟨⟨fun n h => ?_, ?_⟩, fun n => ?_, count, not_simple⟩
  · have := Nat.cast_choose_two ℚ n
    rw [OMA.S_oeis_a357060_c2.a, card_image_iff.mpr h, crossPairs_card]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact_mod_cast (by nlinarith : (4 + 4*n + 8*n.choose 2 : ℚ) = 4*(n:ℚ)^2+4)
  · rintro n ⟨k, rfl⟩ hn h
    let l : Fin (2*k+1) := ⟨k, by omega⟩
    let u : Fin (2*k+1) := ⟨k+1, by omega⟩
    let v : Fin (2*k+1) := ⟨2*k, by omega⟩
    let c : OMA.S_oeis_a357060_c2.PairIndex (2*k+1) := ((0,0),(u,v))
    let d : OMA.S_oeis_a357060_c2.PairIndex (2*k+1) := ((1,0),(l,u))
    have huv : u < v := by change k+1 < 2*k; omega
    have hlu : l < u := by change k < k+1; omega
    have hc : c ∈ OMA.S_oeis_a357060_c2.crossPairs (2*k+1) :=
      mem_filter.2 ⟨mem_univ _, huv, (alternating_iff _ 0 0 u v huv).2 (Or.inl rfl)⟩
    have hd : d ∈ OMA.S_oeis_a357060_c2.crossPairs (2*k+1) :=
      mem_filter.2 ⟨mem_univ _, hlu, (alternating_iff _ 1 0 l u hlu).2 (Or.inr rfl)⟩
    have hloc : OMA.S_oeis_a357060_c2.intersection (2*k+1) c =
        OMA.S_oeis_a357060_c2.intersection (2*k+1) d := by
      have hq : (2:ℚ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      have h01 : (0:Fin 4)+1=1 := rfl
      have h11 : (1:Fin 4)+1=2 := rfl
      have h21 : (2:Fin 4)+1=3 := rfl
      have h0 : OMA.S_oeis_a357060_c2.corner 0 = (1,0) := rfl
      have h1 : OMA.S_oeis_a357060_c2.corner 1 = (0,1) := rfl
      have h2 : OMA.S_oeis_a357060_c2.corner 2 = (-1,0) := rfl
      have h3 : OMA.S_oeis_a357060_c2.corner 3 = (0,-1) := rfl
      ext <;>
        norm_num [OMA.S_oeis_a357060_c2.intersection, OMA.S_oeis_a357060_c2.position,
          OMA.S_oeis_a357060_c2.det, c,d,l,u,v, h01,h11,h21,h0,h1,h2,h3] <;>
        (have hd1 : (-4 + 4*(k:ℚ)^2) ≠ 0 := by nlinarith
         have hd2 : (-4 - 8*(k:ℚ) - 4*(k:ℚ)^2) ≠ 0 := by nlinarith
         have hd3 : (-1 + (k:ℚ)^2) ≠ 0 := by nlinarith
         ring_nf at hd1 hd2 ⊢
         field_simp [hd1, hd2, hd3]
         ring)
    exact zero_ne_one (congrArg (fun x : OMA.S_oeis_a357060_c2.PairIndex _ => x.1.1) (h hc hd hloc))
  · rw [vertex_eq]
    exact Finset.finite_toSet _
