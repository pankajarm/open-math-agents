import OMAStatements.S_mo_312857
import Mathlib
-- Credit: @pankajarm

namespace OMA.R312857

open OMA.S_mo_312857

lemma valid {n : ℕ} (I : Interval n) : left I ≤ right I := Nat.lt_succ_iff.mp I.2.isLt

lemma homA (k : Type*) [Field k] {n : ℕ} (I J : Interval n)
    (h : left J ≤ left I ∧ left I ≤ right J ∧ right J ≤ right I) (f : ℕ → k) :
    IsMap k I J f ↔ Line k (canonical k I J) f := by
  have hI := valid I
  have hJ := valid J
  constructor
  · rintro ⟨hs, hn⟩
    refine ⟨f (left I), funext fun t => ?_⟩
    unfold canonical
    split_ifs with ht
    · have := hn (left I) t ht.1.1
      simp only [Contains] at ht
      simp only [transition] at this
      rw [if_pos (show Contains J (left I) ∧ Contains J t from ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩),
        if_pos (show Contains I (left I) ∧ Contains I t from ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)] at this
      simpa using this.symm
    · simpa using hs t ht
  · rintro ⟨c, rfl⟩
    refine ⟨fun t ht => ?_, fun s t hst => ?_⟩
    · simp [canonical, ht]
    · simp only [transition, canonical]
      by_cases a1 : Contains I s <;> by_cases a2 : Contains J s <;>
        by_cases a3 : Contains I t <;> by_cases a4 : Contains J t <;>
        simp [a1, a2, a3, a4] <;> (simp only [Contains] at *; omega)

lemma homB (k : Type*) [Field k] {n : ℕ} (I J : Interval n)
    (h : ¬ (left J ≤ left I ∧ left I ≤ right J ∧ right J ≤ right I)) (f : ℕ → k) :
    IsMap k I J f ↔ f = 0 := by
  have hI := valid I
  have hJ := valid J
  constructor
  · rintro ⟨hs, hn⟩
    funext t
    by_cases ht : Contains I t ∧ Contains J t
    · simp only [Contains] at ht
      by_cases h1 : right J ≤ right I
      · have h2 : left I < left J := by omega
        have := hn (left I) t (by omega)
        simp only [transition] at this
        rw [if_neg (show ¬ (Contains J (left I) ∧ Contains J t) by simp only [Contains]; omega),
          if_pos (show Contains I (left I) ∧ Contains I t from ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)] at this
        simpa using this.symm
      · have := hn t (right J) (by omega)
        simp only [transition] at this
        rw [if_pos (show Contains J t ∧ Contains J (right J) from ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩),
          if_neg (show ¬ (Contains I t ∧ Contains I (right J)) by simp only [Contains]; omega)] at this
        simpa using this
    · simpa using hs t ht
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun _ _ _ => by simp⟩

lemma canon_ne (k : Type*) [Field k] {n : ℕ} (I J : Interval n)
    (h : left J ≤ left I ∧ left I ≤ right J ∧ right J ≤ right I) :
    canonical k I J ≠ 0 := by
  have hI := valid I
  intro h0
  have := congrFun h0 (left I)
  simp only [canonical] at this
  rw [if_pos (show Contains I (left I) ∧ Contains J (left I) from ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)] at this
  exact one_ne_zero this

lemma oneArrow_iff (k : Type*) [Field k] {n : ℕ} (I J : Interval n) :
    OneArrowEnd k I J ↔ (left J ≤ left I ∧ left I ≤ right J ∧ right J ≤ right I) ∧
      ¬ (left I ≤ left J ∧ left J ≤ right I ∧ right I ≤ right J) := by
  have hI := valid I
  have hJ := valid J
  have hII : left I ≤ left I ∧ left I ≤ right I ∧ right I ≤ right I := ⟨le_rfl, hI, le_rfl⟩
  have hJJ : left J ≤ left J ∧ left J ≤ right J ∧ right J ≤ right J := ⟨le_rfl, hJ, le_rfl⟩
  constructor
  · rintro ⟨-, -, ⟨g, hg, h3⟩, h4⟩
    constructor
    · by_contra hc
      have := (h3 g).mpr ⟨1, by simp⟩
      exact hg ((homB k I J hc g).mp this)
    · intro hc
      have := (h4 (canonical k J I)).mp ((homA k J I hc _).mpr ⟨1, by simp⟩)
      exact canon_ne k J I hc this
  · rintro ⟨h1, h2⟩
    refine ⟨homA k I I hII, homA k J J hJJ, ⟨canonical k I J, canon_ne k I J h1, homA k I J h1⟩,
      homB k J I h2⟩

end OMA.R312857

namespace OMA.R312857

lemma Fq (x : ℚ) (n : ℕ) : ∑ a ∈ Finset.range n, ((x - a) * (a + 1) - 1) =
    x * n * (n + 1) / 2 - ((n : ℚ) - 1) * n * (n + 1) / 3 - n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma Gq (m : ℕ) : ∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (b + 1),
    (((b : ℚ) + 1 - a) * (a + 1) - 1) = (m : ℚ) * (m + 1) * (m + 2) * (m + 7) / 24 := by
  have : ∀ b : ℕ, ∑ a ∈ Finset.range (b + 1), (((b : ℚ) + 1 - a) * (a + 1) - 1) =
      ((b : ℚ) + 1) * ((b + 1 : ℕ) : ℚ) * ((b + 1 : ℕ) + 1) / 2 -
        (((b + 1 : ℕ) : ℚ) - 1) * ((b + 1 : ℕ) : ℚ) * (((b + 1 : ℕ) : ℚ) + 1) / 3 -
          ((b + 1 : ℕ) : ℚ) := fun b => Fq _ _
  simp only [this]
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma innerSum (a b m : ℕ) (hab : a ≤ b) (hbm : b ≤ m) :
    ∑ d ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (d + 1),
      (if ¬ (b = d ∧ a = c) ∧ ((c ≤ a ∧ a ≤ d ∧ d ≤ b) ∧ ¬ (a ≤ c ∧ c ≤ b ∧ b ≤ d))
        then 1 else 0) = (b + 1 - a) * (a + 1) - 1 := by
  have hpt : ∀ d c : ℕ, (if ¬ (b = d ∧ a = c) ∧ ((c ≤ a ∧ a ≤ d ∧ d ≤ b) ∧
      ¬ (a ≤ c ∧ c ≤ b ∧ b ≤ d)) then 1 else 0) + (if d = b then (if c = a then 1 else 0) else 0)
      = (if a ≤ d ∧ d ≤ b then (if c ≤ a then 1 else 0) else 0) := by
    intro d c
    split_ifs <;> omega
  have hfull : ∑ d ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (d + 1),
      (if a ≤ d ∧ d ≤ b then (if c ≤ a then 1 else 0) else 0) = (b + 1 - a) * (a + 1) := by
    have h1 : ∀ d ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (d + 1),
        (if a ≤ d ∧ d ≤ b then (if c ≤ a then 1 else 0) else 0) =
          if a ≤ d ∧ d ≤ b then a + 1 else 0 := by
      intro d _
      split_ifs with hd
      · rw [Finset.sum_boole]
        have : (Finset.range (d + 1)).filter (fun c => c ≤ a) = Finset.range (a + 1) := by
          ext c; simp; omega
        simp [this]
      · simp
    rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul]
    have : (Finset.range (m + 1)).filter (fun d => a ≤ d ∧ d ≤ b) = Finset.Icc a b := by
      ext d; simp; omega
    rw [this, Nat.card_Icc]
  have hdiag : ∑ d ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (d + 1),
      (if d = b then (if c = a then 1 else 0) else 0) = 1 := by
    have h1 : ∀ d ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (d + 1),
        (if d = b then (if c = a then 1 else 0) else 0) = if d = b then 1 else 0 := by
      intro d _
      split_ifs with hd
      · subst hd
        rw [Finset.sum_ite_eq']
        simp; omega
      · simp
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    simp; omega
  have hsum := congrArg id (Finset.sum_congr rfl fun d (_ : d ∈ Finset.range (m + 1)) =>
    Finset.sum_congr rfl fun c (_ : c ∈ Finset.range (d + 1)) => hpt d c)
  simp only [id, Finset.sum_add_distrib, hfull, hdiag] at hsum
  omega

end OMA.R312857

namespace OMA.R312857

open OMA.S_mo_312857

lemma interval_eq_iff {n : ℕ} (I J : Interval n) : I = J ↔ right I = right J ∧ left I = left J := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · obtain ⟨b, a⟩ := I
    obtain ⟨d, c⟩ := J
    rintro ⟨h1, h2⟩
    have hb : b = d := Fin.ext h1
    subst hb
    have ha : a = c := Fin.ext h2
    subst ha
    rfl

lemma card_eq (k : Type) [Field k] (m : ℕ) :
    Nat.card {p : Interval (m+1) × Interval (m+1) // p.1 ≠ p.2 ∧ OneArrowEnd k p.1 p.2} =
      ∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (b + 1),
        ∑ d ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (d + 1),
          (if ¬ (b = d ∧ a = c) ∧ ((c ≤ a ∧ a ≤ d ∧ d ≤ b) ∧ ¬ (a ≤ c ∧ c ≤ b ∧ b ≤ d))
            then 1 else 0) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type, Fintype.sum_sigma]
  simp only [Fintype.sum_sigma, ne_eq, oneArrow_iff, interval_eq_iff]
  dsimp only [left, right]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]

theorem count (k : Type) [Field k] (m : ℕ) :
    24 * Nat.card {p : Interval (m+1) × Interval (m+1) //
        p.1 ≠ p.2 ∧ OneArrowEnd k p.1 p.2} =
      m * (m+1) * (m+2) * (m+7) := by
  rw [card_eq]
  have h1 : ∀ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (b + 1),
        ∑ d ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (d + 1),
          (if ¬ (b = d ∧ a = c) ∧ ((c ≤ a ∧ a ≤ d ∧ d ≤ b) ∧ ¬ (a ≤ c ∧ c ≤ b ∧ b ≤ d))
            then 1 else 0) = ∑ a ∈ Finset.range (b + 1), ((b + 1 - a) * (a + 1) - 1) := by
    intro b hb
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_range] at ha hb
    exact innerSum a b m (by omega) (by omega)
  rw [Finset.sum_congr rfl h1]
  have h2 := Gq m
  have h3 : ((∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (b + 1),
      ((b + 1 - a) * (a + 1) - 1) : ℕ) : ℚ) = ∑ b ∈ Finset.range (m + 1),
        ∑ a ∈ Finset.range (b + 1), (((b : ℚ) + 1 - a) * (a + 1) - 1) := by
    push_cast
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_range] at ha
    rw [Nat.cast_sub (Nat.mul_pos (by omega) (by omega)), Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  rw [h2] at h3
  have h4 : ((24 * ∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (b + 1),
      ((b + 1 - a) * (a + 1) - 1) : ℕ) : ℚ) = ((m * (m+1) * (m+2) * (m+7) : ℕ) : ℚ) := by
    push_cast [h3] at h3 ⊢
    rw [h3]; ring
  exact_mod_cast h4

end OMA.R312857

theorem OMA.solution : type_of% @OMA.S_mo_312857.main := fun k _ m => OMA.R312857.count k m
