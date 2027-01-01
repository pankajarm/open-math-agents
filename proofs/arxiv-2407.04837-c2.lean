import OMAStatements.S_arxiv_2407_04837_c2
import Mathlib

namespace P2407
open OMA.S_arxiv_2407_04837_c2 Real Finset

/-! ### Base 4 estimates -/

lemma rev_add (d : ℕ → Fin 4) : ofDigits d + ofDigits (fun n => Fin.rev (d n)) = 1 := by
  have h := ofDigits_const_last_eq_one 3
  rw [← h]
  simp only [ofDigits]
  rw [← Summable.tsum_add summable_ofDigitsTerm summable_ofDigitsTerm]
  refine tsum_congr fun n => ?_
  simp only [ofDigitsTerm, ← add_mul]
  congr 1
  have h1 : ((d n : ℕ) + (Fin.rev (d n) : ℕ)) = 3 := by rw [Fin.val_rev]; omega
  have h2 : ((Fin.last 3 : Fin 4) : ℕ) = 3 := rfl
  rw [h2]; exact_mod_cast h1

lemma term_le (d : ℕ → Fin 4) (r : ℕ) : ofDigitsTerm d r ≤ ofDigits d :=
  summable_ofDigitsTerm.le_tsum r fun _ _ => ofDigitsTerm_nonneg

/-- No run of `3` of length `L` at the start: the number is at most `1 - 4^(-L)`. -/
lemma tail_le {L : ℕ} (d : ℕ → Fin 4) (h : ∃ r < L, d r ≠ 3) :
    ofDigits d ≤ 1 - ((4 : ℝ) ^ L)⁻¹ := by
  obtain ⟨r, hr, hd⟩ := h
  have h1 := rev_add d
  have h2 := term_le (fun n => Fin.rev (d n)) r
  have h3 : ((4 : ℝ) ^ L)⁻¹ ≤ ofDigitsTerm (fun n => Fin.rev (d n)) r := by
    have h4 : 1 ≤ (Fin.rev (d r) : ℕ) := by
      rw [Fin.val_rev]
      have : (d r : ℕ) ≠ 3 := fun h => hd (Fin.ext h)
      omega
    have h5 : (1 : ℝ) ≤ (Fin.rev (d r) : ℕ) := by exact_mod_cast h4
    simp only [ofDigitsTerm]
    have h6 : ((4 : ℝ) ^ L)⁻¹ ≤ ((4 : ℝ) ^ (r + 1))⁻¹ := by
      gcongr
      · norm_num
      · omega
    have h7 : (0 : ℝ) ≤ ((4 : ℝ) ^ (r + 1))⁻¹ := by positivity
    push_cast
    nlinarith
  linarith

lemma gap {L i : ℕ} (c c' : ℕ → Fin 4) (hi : ∀ j < i, c j = c' j) (hlt : c i < c' i)
    (hrun : ∃ r < L, c (r + (i + 1)) ≠ 3) :
    ((4 : ℝ) ^ (i + 1 + L))⁻¹ ≤ ofDigits c' - ofDigits c := by
  rw [ofDigits_eq_sum_add_ofDigits c (i + 1), ofDigits_eq_sum_add_ofDigits c' (i + 1),
    Finset.sum_range_succ, Finset.sum_range_succ]
  have h1 : ∑ j ∈ range i, ofDigitsTerm c j = ∑ j ∈ range i, ofDigitsTerm c' j :=
    Finset.sum_congr rfl fun j hj => by simp [ofDigitsTerm, hi j (Finset.mem_range.mp hj)]
  have h2 := tail_le (fun n => c (n + (i + 1))) hrun
  have h3 := ofDigits_nonneg (fun n => c' (n + (i + 1)))
  have h4 : ((c i : ℕ) : ℝ) + 1 ≤ (c' i : ℕ) := by exact_mod_cast hlt
  have h5 : (0 : ℝ) < ((4 : ℝ) ^ (i + 1))⁻¹ := by positivity
  rw [h1, pow_add, mul_inv]
  simp only [ofDigitsTerm]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 h5.le, mul_nonneg h5.le h3,
    mul_le_mul_of_nonneg_left h4 h5.le]

/-! ### The points -/

def dx (c : ℕ → Fin 4) : ℕ → Fin 4 := fun n => if (c n : ℕ) % 2 = 0 then 0 else 3
def dy (c : ℕ → Fin 4) : ℕ → Fin 4 := fun n => if (c n : ℕ) < 2 then 0 else 3

noncomputable def pt (c : ℕ → Fin 4) : Plane := !₂[ofDigits (dx c), ofDigits (dy c)]

lemma pt_mem (c : ℕ → Fin 4) : pt c ∈ fourCorner := by
  intro i
  fin_cases i
  · exact ⟨dx c, fun n => by unfold dx; split_ifs <;> simp, rfl⟩
  · exact ⟨dy c, fun n => by unfold dy; split_ifs <;> simp, rfl⟩

lemma proj_eq (c : ℕ → Fin 4) : ofDigits (dx c) + 2 * ofDigits (dy c) = 3 * ofDigits c := by
  simp only [ofDigits]
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add summable_ofDigitsTerm (summable_ofDigitsTerm.mul_left 2)]
  refine tsum_congr fun n => ?_
  simp only [ofDigitsTerm, dx, dy]
  generalize ((((4 : ℕ) : ℝ) ^ (n + 1))⁻¹) = y
  generalize c n = a
  fin_cases a <;> norm_num <;> ring

/-- `1/√5`. -/
noncomputable def w : ℝ := (√5)⁻¹
lemma w_pos : 0 < w := by unfold w; positivity
lemma w_sq : w * w = 1 / 5 := by
  unfold w; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

noncomputable def uu : Plane := !₂[w, 2 * w]
noncomputable def vv : Plane := !₂[-(2 * w), w]

lemma norm_uu : ‖uu‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [uu, Fin.sum_univ_two]
  nlinarith [w_sq]

lemma norm_vv : ‖vv‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [vv, Fin.sum_univ_two]
  nlinarith [w_sq]

lemma inner_uv : inner ℝ uu vv = 0 := by
  simp [uu, vv, PiLp.inner_apply, Fin.sum_univ_two]
  ring

noncomputable def T (c : ℕ → Fin 4) : ℝ := w * (3 * ofDigits c)
noncomputable def W (c : ℕ → Fin 4) : ℝ := w * (ofDigits (dy c) - 2 * ofDigits (dx c))

lemma pt_eq (c : ℕ → Fin 4) : pt c = T c • uu + W c • vv := by
  have h := proj_eq c
  have h2 := w_sq
  ext i
  fin_cases i
  · simp only [pt, T, W, uu, vv, ← h]
    simp
    linear_combination (-5 * ofDigits (dx c)) * h2
  · simp only [pt, T, W, uu, vv, ← h]
    simp
    linear_combination (-5 * ofDigits (dy c)) * h2

lemma T_le_dist (c c' : ℕ → Fin 4) : |T c - T c'| ≤ dist (pt c) (pt c') := by
  have h1 : T c - T c' = inner ℝ uu (pt c - pt c') := by
    rw [pt_eq, pt_eq]
    simp only [inner_sub_right, inner_add_right, inner_smul_right, inner_uv,
      real_inner_self_eq_norm_sq, norm_uu]
    ring
  rw [h1, dist_eq_norm]
  have := abs_real_inner_le_norm uu (pt c - pt c')
  rwa [norm_uu, one_mul] at this

/-- Sequences with no run of `3` of length `L`. -/
def NoRun (L : ℕ) (c : ℕ → Fin 4) : Prop := ∀ p, ∃ r < L, c (r + p) ≠ 3

lemma T_gap {L i : ℕ} {c c' : ℕ → Fin 4} (hc : NoRun L c) (hc' : NoRun L c')
    (hi : ∀ j < i, c j = c' j) (hne : c i ≠ c' i) :
    w * (3 * ((4 : ℝ) ^ (i + 1 + L))⁻¹) ≤ |T c - T c'| := by
  have hw := w_pos
  unfold T
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos hw, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  gcongr
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm]
    exact (gap c c' hi h (hc _)).trans (le_abs_self _)
  · exact (gap c' c (fun j hj => (hi j hj).symm) h (hc' _)).trans (le_abs_self _)

lemma W_le {i : ℕ} {c c' : ℕ → Fin 4} (hi : ∀ j < i, c j = c' j) :
    |W c - W c'| ≤ w * (3 * ((4 : ℝ) ^ i)⁻¹) := by
  have hw := w_pos
  have h1 := abs_ofDigits_sub_ofDigits_le (x := dx c) (y := dx c') (n := i)
    fun j hj => by simp [dx, hi j hj]
  have h2 := abs_ofDigits_sub_ofDigits_le (x := dy c) (y := dy c') (n := i)
    fun j hj => by simp [dy, hi j hj]
  push_cast at h1 h2
  unfold W
  rw [← mul_sub, abs_mul, abs_of_pos hw]
  gcongr
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma WT {L : ℕ} {c c' : ℕ → Fin 4} (hc : NoRun L c) (hc' : NoRun L c') :
    |W c - W c'| ≤ 4 ^ (L + 1) * |T c - T c'| := by
  classical
  by_cases h : c = c'
  · subst h; simp
  have hex : ∃ i, c i ≠ c' i := Function.ne_iff.mp h
  have h1 : ∀ j < Nat.find hex, c j = c' j := fun j hj => by
    simpa using Nat.find_min hex hj
  have h2 := T_gap hc hc' h1 (Nat.find_spec hex)
  refine (W_le h1).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (by positivity)))
  have : ((4 : ℝ) ^ (Nat.find hex + 1 + L)) = 4 ^ (Nat.find hex) * 4 ^ (L + 1) := by ring
  rw [this]
  field_simp

/-- A set of sequences without long runs lies on a Lipschitz graph. -/
lemma graph {L : ℕ} (S : Set (ℕ → Fin 4)) (hS : ∀ c ∈ S, NoRun L c) :
    ∃ f : ℝ → ℝ, LipschitzWith (4 ^ (L + 1)) f ∧ pt '' S ⊆ graphOver uu vv f := by
  classical
  let f0 : ℝ → ℝ := fun t => if h : ∃ c ∈ S, T c = t then W h.choose else 0
  have hf0 : ∀ c ∈ S, f0 (T c) = W c := by
    intro c hc
    have h : ∃ c' ∈ S, T c' = T c := ⟨c, hc, rfl⟩
    have h1 : f0 (T c) = W h.choose := dif_pos h
    have h2 := WT (hS _ h.choose_spec.1) (hS c hc)
    rw [h.choose_spec.2, sub_self, abs_zero, mul_zero] at h2
    rw [h1]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h2)
  have hl : LipschitzOnWith (4 ^ (L + 1)) f0 (T '' S) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
    rw [hf0 c hc, hf0 c' hc', Real.dist_eq, Real.dist_eq]
    have := WT (hS c hc) (hS c' hc')
    simpa using this
  obtain ⟨f, hf, he⟩ := hl.extend_real
  refine ⟨f, hf, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨T c, ?_⟩
  simp only
  rw [← he ⟨c, hc, rfl⟩, hf0 c hc, ← pt_eq]

/-! ### Dimension of sets built from blocks -/

/-- Concatenate the words `wd (u 0), wd (u 1), ...`. -/
def cat {B b : ℕ} (hB : 0 < B) (wd : Fin b → Fin B → Fin 4) (u : ℕ → Fin b) : ℕ → Fin 4 :=
  fun n => wd (u (n / B)) ⟨n % B, Nat.mod_lt _ hB⟩

lemma cat_block {B b : ℕ} (hB : 0 < B) (wd : Fin b → Fin B → Fin 4) (u : ℕ → Fin b) (j : ℕ)
    (k : Fin B) : cat hB wd u (j * B + k) = wd (u j) k := by
  have h1 : (j * B + k) / B = j := by
    rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt k.2, add_zero]
  have h2 : (j * B + k) % B = k := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
  unfold cat
  congr 2

lemma dim_ge {L B e : ℕ} (hB : 0 < B) (he : 0 < e) (wd : Fin (4 ^ e) → Fin B → Fin 4)
    (hinj : Function.Injective wd) (hrun : ∀ u, NoRun L (cat hB wd u)) :
    ENNReal.ofReal ((e : ℝ) / B) ≤ dimH (pt '' Set.range (cat hB wd)) := by
  classical
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  set s : ℝ := (e : ℝ) / B with hs
  have hs0 : 0 < s := by positivity
  set M : ℝ := 4 ^ (B + L) with hM
  have hM0 : 0 < M := by positivity
  -- the key inequality
  have key : ∀ u u' : ℕ → Fin (4 ^ e), |ofDigits u - ofDigits u'|
      ≤ M ^ s * dist (pt (cat hB wd u)) (pt (cat hB wd u')) ^ s := by
    intro u u'
    by_cases h : u = u'
    · subst h; simp; positivity
    have hex : ∃ i, u i ≠ u' i := Function.ne_iff.mp h
    set j := Nat.find hex with hj
    have h1 : ∀ i < j, u i = u' i := fun i hi => by simpa using Nat.find_min hex hi
    have h2 := abs_ofDigits_sub_ofDigits_le h1
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (fun h => Nat.find_spec hex (hinj h))
    have hcex : ∃ i, cat hB wd u i ≠ cat hB wd u' i :=
      ⟨j * B + k, by rw [cat_block, cat_block]; exact hk⟩
    have h3 : Nat.find hcex ≤ j * B + k :=
      Nat.find_min' hcex (by rw [cat_block, cat_block]; exact hk)
    have h4 := T_gap (hrun u) (hrun u') (fun i hi => by simpa using Nat.find_min hcex hi)
      (Nat.find_spec hcex)
    have h5 := h4.trans (T_le_dist _ _)
    have h6 : (1 : ℝ) ≤ w * 3 := by
      by_contra hc
      nlinarith [w_sq, w_pos]
    have h7 : ((4 : ℝ) ^ (j * B + (B + L)))⁻¹ ≤ dist (pt (cat hB wd u)) (pt (cat hB wd u')) := by
      have h8 : ((4 : ℝ) ^ (j * B + (B + L)))⁻¹ ≤ ((4 : ℝ) ^ (Nat.find hcex + 1 + L))⁻¹ := by
        have := k.2
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      have h9 : (0 : ℝ) < ((4 : ℝ) ^ (Nat.find hcex + 1 + L))⁻¹ := by positivity
      nlinarith
    have h10 : ((4 : ℝ) ^ (j * B))⁻¹ ≤ M * dist (pt (cat hB wd u)) (pt (cat hB wd u')) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h7 hM0.le)
      rw [hM, pow_add 4 (j * B)]; field_simp
    rw [← Real.mul_rpow hM0.le dist_nonneg]
    refine h2.trans (le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) h10 hs0.le))
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast 4 (j * B), ← Real.rpow_mul (by norm_num)]
    push_cast
    rw [← pow_mul, ← Real.rpow_natCast]
    congr 2
    rw [hs]; push_cast; field_simp
  -- the Hölder map
  have hinv : ∀ u u' : ℕ → Fin (4 ^ e), pt (cat hB wd u) = pt (cat hB wd u') →
      ofDigits u = ofDigits u' := by
    intro u u' h
    have := key u u'
    rw [h, dist_self, Real.zero_rpow hs0.ne', mul_zero] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  let g : Plane → ℝ := fun z => if h : ∃ u, pt (cat hB wd u) = z then ofDigits h.choose else 0
  have hg : ∀ u, g (pt (cat hB wd u)) = ofDigits u := by
    intro u
    have h : ∃ u', pt (cat hB wd u') = pt (cat hB wd u) := ⟨u, rfl⟩
    have h1 : g (pt (cat hB wd u)) = ofDigits h.choose := dif_pos h
    rw [h1]; exact hinv _ _ h.choose_spec
  have hH : HolderOnWith (M ^ s).toNNReal s.toNNReal g (pt '' Set.range (cat hB wd)) := by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩ _ ⟨_, ⟨u', rfl⟩, rfl⟩
    rw [hg, hg, edist_dist, edist_dist, Real.coe_toNNReal _ hs0.le,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hs0.le]
    change _ ≤ ENNReal.ofReal (M ^ s) * _
    rw [← ENNReal.ofReal_mul (by positivity), Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (key u u')
  have hd := hH.dimH_image_le (by simpa using hs0)
  have hb : 1 < 4 ^ e := Nat.one_lt_pow he.ne' (by norm_num)
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ g '' (pt '' Set.range (cat hB wd)) := by
    intro y hy
    obtain ⟨u, -, rfl⟩ := ofDigits_SurjOn hb hy
    exact ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, hg u⟩
  have hI : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
    have := Real.dimH_of_mem_nhds (E := ℝ) (x := (1 / 2 : ℝ)) (s := Set.Icc 0 1)
      (Icc_mem_nhds (by norm_num) (by norm_num))
    simpa using this
  have h1 : (1 : ENNReal) ≤ dimH (pt '' Set.range (cat hB wd)) / (s.toNNReal : ENNReal) := by
    rw [← hI]; exact (dimH_mono hsub).trans hd
  have hs1 : (s.toNNReal : ENNReal) ≠ 0 := by
    simpa using hs0
  rw [ENNReal.le_div_iff_mul_le (Or.inl hs1) (Or.inl ENNReal.coe_ne_top), one_mul] at h1
  exact h1

/-! ### Counting words without long runs -/

/-- Words starting with `1` and without a run of `3` of length `L`. -/
def Good (L B : ℕ) (x : Fin B → Fin 4) : Prop :=
  (∀ h : 0 < B, x ⟨0, h⟩ = 1) ∧ ∀ a, ∀ h : a + L ≤ B, ∃ r, ∃ hr : r < L, x ⟨r + a, by omega⟩ ≠ 3

lemma good_noRun {L B b : ℕ} (hB : 0 < B) (hL : 0 < L) (wd : Fin b → Fin B → Fin 4)
    (h : ∀ i, Good L B (wd i)) (u : ℕ → Fin b) : NoRun L (cat hB wd u) := by
  intro p
  have hp : p = (p / B) * B + p % B := by rw [mul_comm]; exact (Nat.div_add_mod p B).symm
  have hm : p % B < B := Nat.mod_lt _ hB
  by_cases h1 : p % B + L ≤ B
  · obtain ⟨r, hr, h2⟩ := (h (u (p / B))).2 (p % B) h1
    refine ⟨r, hr, ?_⟩
    have h3 : r + p = (p / B) * B + ((⟨r + p % B, by omega⟩ : Fin B) : ℕ) := by
      simp only; omega
    rw [h3, cat_block]; exact h2
  · refine ⟨B - p % B, by omega, ?_⟩
    have h3 : B - p % B + p = (p / B + 1) * B + ((⟨0, hB⟩ : Fin B) : ℕ) := by
      simp only; rw [add_mul, one_mul]; omega
    rw [h3, cat_block, (h _).1 hB]; decide

lemma card_fix {B : ℕ} (S : Finset (Fin B)) (d : Fin B → Fin 4) :
    (univ.filter fun x : Fin B → Fin 4 => ∀ i ∈ S, x i = d i).card = 4 ^ (B - S.card) := by
  classical
  have h : (univ.filter fun x : Fin B → Fin 4 => ∀ i ∈ S, x i = d i)
      = Fintype.piFinset fun i => if i ∈ S then {d i} else univ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ S <;> simp [hi]
  rw [h, Fintype.card_piFinset]
  have h2 : ∀ i, (if i ∈ S then ({d i} : Finset (Fin 4)) else univ).card
      = if i ∈ Sᶜ then 4 else 1 := by
    intro i; by_cases hi : i ∈ S <;> simp [hi]
  rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const, Finset.card_compl, Fintype.card_fin]

/-- The words starting with `1` with a run of `3` at position `a`. -/
lemma card_bad {L B : ℕ} (hL : 0 < L) (a : ℕ) (ha : a + L ≤ B) :
    (univ.filter fun x : Fin B → Fin 4 => x ⟨0, by omega⟩ = 1 ∧
      ∀ r, ∀ hr : r < L, x ⟨r + a, by omega⟩ = 3).card ≤ 4 ^ (B - 1 - L) := by
  classical
  by_cases h0 : a = 0
  · subst h0
    rw [Finset.card_eq_zero.mpr]
    · positivity
    · rw [Finset.filter_eq_empty_iff]
      rintro x - ⟨h1, h2⟩
      have := h2 0 hL
      simp only [add_zero] at this
      rw [this] at h1
      exact absurd h1 (by decide)
  · let S : Finset (Fin B) := insert ⟨0, by omega⟩
      ((univ : Finset (Fin L)).map
        (⟨fun r : Fin L => ⟨(r : ℕ) + a, by have := r.2; omega⟩, fun r s h => by
          simpa [Fin.ext_iff] using h⟩ : Fin L ↪ Fin B))
    have hS : S.card = L + 1 := by
      rw [Finset.card_insert_of_notMem]
      · simp
      · simp only [mem_map, mem_univ, true_and, not_exists]
        intro r h
        have h5 : (r : ℕ) + a = 0 := congrArg Fin.val h
        omega
    have h1 := card_fix S fun i => if (i : ℕ) = 0 then 1 else 3
    rw [hS] at h1
    rw [show B - 1 - L = B - (L + 1) by omega, ← h1]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨-, h2, h3⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa using h2
    · obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hi
      have := h3 r r.2
      change x ⟨(r : ℕ) + a, _⟩ = if (r : ℕ) + a = 0 then 1 else 3
      rw [this, if_neg (by omega)]

open Classical in
lemma card_good {L B : ℕ} (hL : 2 ≤ L) (hB : B = 4 ^ (L - 1)) :
    4 ^ (B - 2) ≤ (univ.filter fun x : Fin B → Fin 4 => Good L B x).card := by
  have hB2 : L < B := by
    rw [hB]
    obtain ⟨l, rfl⟩ : ∃ l, L = l + 2 := ⟨L - 2, by omega⟩
    have := Nat.lt_pow_self (n := l) (by norm_num : 1 < 4)
    rw [show l + 2 - 1 = l + 1 by omega, pow_succ]; omega
  have h0 : 0 < B := by omega
  have h1 := card_fix ({⟨0, h0⟩} : Finset (Fin B)) fun _ => 1
  have hsub : (univ.filter fun x : Fin B → Fin 4 => ∀ i ∈ ({⟨0, h0⟩} : Finset (Fin B)), x i = 1)
      ⊆ (univ.filter fun x : Fin B → Fin 4 => Good L B x) ∪
        (range B).biUnion fun a => if ha : a + L ≤ B then
          (univ.filter fun x : Fin B → Fin 4 => x ⟨0, by omega⟩ = 1 ∧
            ∀ r, ∀ hr : r < L, x ⟨r + a, by omega⟩ = 3) else ∅ := by
    intro x hx
    have hx1 : x ⟨0, h0⟩ = 1 := by simpa using hx
    by_cases hg : Good L B x
    · exact Finset.mem_union_left _ (by simpa using hg)
    · refine Finset.mem_union_right _ ?_
      have h2 : ¬ ∀ a, ∀ h : a + L ≤ B, ∃ r, ∃ hr : r < L, x ⟨r + a, by omega⟩ ≠ 3 :=
        fun h => hg ⟨fun _ => hx1, h⟩
      push Not at h2
      obtain ⟨a, ha, h3⟩ := h2
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega), ?_⟩
      rw [dif_pos ha]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, h3⟩
  have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h3 : ((range B).biUnion fun a => if ha : a + L ≤ B then
          (univ.filter fun x : Fin B → Fin 4 => x ⟨0, by omega⟩ = 1 ∧
            ∀ r, ∀ hr : r < L, x ⟨r + a, by omega⟩ = 3) else ∅).card ≤ B * 4 ^ (B - 1 - L) := by
    refine (Finset.card_biUnion_le_card_mul _ _ (4 ^ (B - 1 - L)) fun a _ => ?_).trans (by simp)
    split_ifs with ha
    · exact card_bad (by omega) a ha
    · simp
  rw [h1, Finset.card_singleton] at h2
  have h4 : B * 4 ^ (B - 1 - L) = 4 ^ (B - 2) := by
    nth_rewrite 1 [hB]
    rw [← pow_add]; congr 1; omega
  have h5 : 4 ^ (B - 1) = 4 * 4 ^ (B - 2) := by
    rw [← pow_succ']; congr 1; omega
  have h6 : 0 < 4 ^ (B - 2) := by positivity
  omega

lemma exists_words {L B : ℕ} (hL : 2 ≤ L) (hB : B = 4 ^ (L - 1)) :
    ∃ wd : Fin (4 ^ (B - 2)) → Fin B → Fin 4, Function.Injective wd ∧ ∀ i, Good L B (wd i) := by
  classical
  obtain ⟨S, hS1, hS2⟩ := Finset.exists_subset_card_eq (card_good hL hB)
  have e : Fin (4 ^ (B - 2)) ≃ S := (S.equivFinOfCardEq hS2).symm
  exact ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h),
    fun i => (Finset.mem_filter.mp (hS1 (e i).2)).2⟩

end P2407

open P2407 OMA.S_arxiv_2407_04837_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_04837_c2.main := by
  classical
  intro ε h0 h1
  have hex : ∃ L : ℕ, 8 / ε ≤ 4 ^ L := by
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (8 / ε) (by norm_num : (1 : ℝ) < 4)
    exact ⟨L, hL.le⟩
  set L := Nat.find hex with hLdef
  have hL := Nat.find_spec hex
  rw [← hLdef] at hL
  have h8 : 8 < 8 / ε := by rw [lt_div_iff₀ h0]; linarith
  have hL2 : 2 ≤ L := by
    by_contra h
    have : L = 0 ∨ L = 1 := by omega
    rcases this with h | h <;> rw [h] at hL <;> norm_num at hL <;> linarith
  have hmin : (4 : ℝ) ^ (L - 1) < 8 / ε := not_le.mp (Nat.find_min hex (by omega))
  set B := 4 ^ (L - 1) with hB
  have hB4 : 4 ≤ B := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow : (4 : ℝ) ^ L = 4 * 4 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have hBR : (B : ℝ) = 4 ^ (L - 1) := by rw [hB]; push_cast; rfl
  obtain ⟨wd, hinj, hgood⟩ := exists_words hL2 hB
  have hB0 : 0 < B := by omega
  have hrun := good_noRun hB0 (by omega : 0 < L) wd hgood
  obtain ⟨f, hf, hsub⟩ := graph (L := L) (Set.range (cat hB0 wd)) (by rintro _ ⟨u, rfl⟩; exact hrun u)
  refine ⟨uu, vv, 4 ^ (L + 1), f, norm_uu, norm_vv, inner_uv, ?_, hf, ?_⟩
  · push_cast
    rw [pow_succ, hpow]
    have : (128 : ℝ) / ε = 16 * (8 / ε) := by ring
    rw [this]; linarith
  · have hd := dim_ge hB0 (by omega : 0 < B - 2) wd hinj hrun
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hd.trans (dimH_mono ?_))
    · have hB' : (0 : ℝ) < B := by exact_mod_cast hB0
      rw [Nat.cast_sub (by omega), le_div_iff₀ hB']
      have : 8 ≤ ε * (4 * B) := by
        rw [hBR, ← hpow]; rw [div_le_iff₀ h0] at hL; linarith
      push_cast
      linarith
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨pt_mem c, hsub ⟨c, hc, rfl⟩⟩
