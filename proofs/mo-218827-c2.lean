import OMAStatements.S_mo_218827_c2
import Mathlib

namespace P218827
open OMA.S_mo_218827_c2

lemma pair_le (a b : ℤ × ℤ) : ({a, b} : Set (ℤ × ℤ)).ncard ≤ 2 :=
  (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])

lemma adj_iff (v w : ℤ × ℤ) : Adj v w ↔
    (w = (v.1+1, v.2) ∨ w = (v.1-1, v.2) ∨ w = (v.1, v.2+1) ∨ w = (v.1, v.2-1)) := by
  obtain ⟨a, b⟩ := v; obtain ⟨c, d⟩ := w
  simp only [Adj, Prod.mk.injEq]
  constructor
  · intro h
    rcases abs_cases (a - c) with h1 | h1 <;> rcases abs_cases (b - d) with h2 | h2 <;> omega
  · rintro (h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := h <;> simp

lemma bound {n : ℕ} {ω : ZMod n → ℤ × ℤ} (h : ω ∈ A n) (m : ℕ) :
    |(ω (m : ZMod n)).1| ≤ m ∧ |(ω (m : ZMod n)).2| ≤ m := by
  induction m with
  | zero => simp [h.1]
  | succ m ih =>
    have := (adj_iff _ _).1 (h.2.2 m)
    obtain ⟨h1, h2⟩ := ih
    rw [abs_le] at *
    push_cast
    rcases this with h | h | h | h <;> rw [h] <;> constructor <;> (try constructor) <;>
      simp only [abs_le] at * <;> (try constructor) <;> omega

lemma finA (n : ℕ) [NeZero n] : (A n).Finite := by
  have : (Set.pi Set.univ (fun _ : ZMod n => (Set.Icc (-(n:ℤ)) n) ×ˢ (Set.Icc (-(n:ℤ)) n))).Finite :=
    Set.Finite.pi' (fun _ => (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)) |>.subset (by
      intro f hf i; exact hf i (Set.mem_univ _))
  refine this.subset ?_
  intro ω h i _
  obtain ⟨h1, h2⟩ := bound h i.val
  have hi := ZMod.val_lt i
  rw [ZMod.natCast_zmod_val] at h1 h2
  rw [abs_le] at h1 h2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-- rectangle with sides a, b -/
def rect (a b : ℕ) (t : ℕ) : ℤ × ℤ :=
  if t ≤ a then (t, 0) else if t ≤ a + b then (a, t - a)
  else if t ≤ 2 * a + b then (2 * a + b - t, b) else (0, 2 * a + 2 * b - t)

lemma val_succ {n : ℕ} [NeZero n] (hn : 1 < n) (i : ZMod n) :
    (i.val + 1 < n ∧ (i+1).val = i.val + 1) ∨ (i.val + 1 = n ∧ (i+1).val = 0) := by
  have h := ZMod.val_lt i
  have : Fact (1 < n) := ⟨hn⟩
  rw [ZMod.val_add, ZMod.val_one]
  rcases Nat.lt_or_ge (i.val+1) n with h1 | h1
  · left; exact ⟨h1, Nat.mod_eq_of_lt h1⟩
  · right
    have : i.val + 1 = n := by omega
    exact ⟨this, by rw [this]; simp⟩

lemma rect_mem {n a b : ℕ} [NeZero n] (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : n = 2 * a + 2 * b) :
    (fun i : ZMod n => rect a b i.val) ∈ A n := by
  refine ⟨?_, ?_, ?_⟩
  · simp [rect]
  · intro i j hij
    have h1 := ZMod.val_lt i
    have h2 := ZMod.val_lt j
    apply ZMod.val_injective
    simp only [rect] at hij
    split_ifs at hij <;> simp only [Prod.mk.injEq] at hij <;> omega
  · intro i
    have h1 := ZMod.val_lt i
    rw [adj_iff]
    simp only [rect]
    rcases val_succ (by omega) i with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h3] <;>
      split_ifs <;> simp only [Prod.mk.injEq] <;> push_cast <;>
      (try simp only [and_true, true_and, and_false, false_and, or_false, false_or, or_true, true_or]) <;> omega

lemma tie_zero {n a b : ℕ} [NeZero n] (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : n = 2 * a + 2 * b) :
    tie (fun i : ZMod n => rect a b i.val) = 0 := by
  rw [tie, Set.ncard_eq_zero (Set.Finite.subset (Set.finite_range _) (fun _ h => h.1))]
  rw [Set.eq_empty_iff_forall_notMem]
  rintro v ⟨⟨i, rfl⟩, h⟩
  have hsub : {w ∈ Set.range (fun i : ZMod n => rect a b i.val) | Adj (rect a b i.val) w} ⊆
      {rect a b (i+1).val, rect a b (i-1).val} := by
    rintro w ⟨⟨j, rfl⟩, hw⟩
    have h1 := ZMod.val_lt i
    have h2 := ZMod.val_lt j
    have h4 := val_succ (by omega) (i-1)
    rw [sub_add_cancel] at h4
    have h5 := ZMod.val_lt (i-1)
    have key : j.val = (i+1).val ∨ j.val = (i-1).val := by
      rw [adj_iff] at hw
      simp only [rect] at hw
      rcases val_succ (by omega) i with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h3] <;>
      split_ifs at hw <;> simp only [Prod.mk.injEq] at hw <;> omega
    rcases key with h | h
    · left; simp only [h]
    · right; simp only [h]; rfl
  have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (pair_le _ _)
  simp only at h
  omega

lemma tie_ladder {n a : ℕ} [NeZero n] (ha : 2 ≤ a) (hn : n = 2 * a + 2 * 1) :
    n - 4 ≤ tie (fun i : ZMod n => rect a 1 i.val) := by
  set ω := (fun i : ZMod n => rect a 1 i.val) with hω
  have hA : ω ∈ A n := rect_mem (by omega) le_rfl hn
  have hsub : Set.range ω \ {(0,0), ((a:ℤ),0), ((a:ℤ),1), (0,1)} ⊆
      {v ∈ Set.range ω | 3 ≤ {w ∈ Set.range ω | Adj v w}.ncard} := by
    rintro v ⟨⟨i, rfl⟩, hv⟩
    refine ⟨⟨i, rfl⟩, ?_⟩
    have mem : ∀ t : ℕ, t < n → rect a 1 t ∈ Set.range ω := fun t ht =>
      ⟨(t : ZMod n), by simp only [hω]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht]⟩
    have h1 := ZMod.val_lt i
    have e1 : ω i = rect a 1 i.val := rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, e1] at hv
    have hv' : i.val ≠ 0 ∧ i.val ≠ a ∧ i.val ≠ a + 1 ∧ i.val ≠ 2 * a + 1 := by
      simp only [rect] at hv
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> apply hv <;> rw [h] <;> split_ifs <;> simp only [Prod.mk.injEq] <;> push_cast <;>
      (try simp only [and_true, true_and, and_false, false_and, or_false, false_or, or_true, true_or]) <;> omega
    have h3 : ({rect a 1 (i.val+1), rect a 1 (i.val-1), rect a 1 (2*a+1-i.val)} : Set (ℤ×ℤ)) ⊆
        {w ∈ Set.range ω | Adj (ω i) w} := by
      have ad : ∀ t, (t = i.val + 1 ∨ t = i.val - 1 ∨ t = 2*a+1-i.val) → Adj (ω i) (rect a 1 t) := by
        intro t ht
        rw [adj_iff, e1]
        simp only [rect]
        split_ifs <;> simp only [Prod.mk.injEq] <;> push_cast <;>
      (try simp only [and_true, true_and, and_false, false_and, or_false, false_or, or_true, true_or]) <;> omega
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨mem _ (by omega), ad _ (by simp)⟩
      · exact ⟨mem _ (by omega), ad _ (by simp)⟩
      · exact ⟨mem _ (by omega), ad _ (by simp)⟩
    refine le_trans ?_ (Set.ncard_le_ncard h3 ((Set.finite_range ω).subset (fun _ h => h.1)))
    have inj : ∀ s t : ℕ, s < n → t < n → s ≠ t → rect a 1 s ≠ rect a 1 t := by
      intro s t hs ht hst h
      simp only [rect] at h
      split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
    rw [Set.ncard_eq_three.2 ⟨_, _, _, inj _ _ ?_ ?_ ?_, inj _ _ ?_ ?_ ?_, inj _ _ ?_ ?_ ?_, rfl⟩] <;> omega
  have hr : (Set.range ω).ncard = n := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hA.2.1, Set.ncard_univ, Nat.card_zmod]
  have h4 : ({(0,0), ((a:ℤ),0), ((a:ℤ),1), (0,1)} : Set (ℤ×ℤ)).ncard ≤ 4 := by
    refine (Set.ncard_insert_le _ _).trans ?_
    refine Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans ?_)
    exact Nat.succ_le_succ (pair_le _ _)
  have h5 := Set.le_ncard_sdiff ({(0,0), ((a:ℤ),0), ((a:ℤ),1), (0,1)} : Set (ℤ×ℤ)) (Set.range ω) (Set.toFinite _)
  have h6 := Set.ncard_le_ncard hsub ((Set.finite_range ω).subset (fun _ h => h.1))
  unfold tie
  omega

/-- a nonempty finite set of lattice points: extremal point for a pair of lexicographic signs -/
lemma extremal (S : Set (ℤ × ℤ)) (hf : S.Finite) (hne : S.Nonempty) (N : ℤ)
    (hN : ∀ v ∈ S, |v.1| ≤ N ∧ |v.2| ≤ N) (σ τ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    ∃ v ∈ S, (∀ w ∈ S, σ * w.1 ≤ σ * v.1) ∧ (∀ w ∈ S, w.1 = v.1 → τ * w.2 ≤ τ * v.2) := by
  obtain ⟨v, hv, h⟩ := Set.exists_max_image S (fun v => (2*N+1) * (σ * v.1) + τ * v.2) hf hne
  have hv' := hN v hv
  refine ⟨v, hv, ?_, ?_⟩
  · intro w hw
    have h1 := h w hw
    have hw' := hN w hw
    simp only [abs_le] at hv' hw'
    by_contra hc
    push Not at hc
    have : (2*N+1) * (σ * v.1 + 1) ≤ (2*N+1) * (σ * w.1) := by
      apply mul_le_mul_of_nonneg_left <;> omega
    rcases hτ with rfl | rfl <;> nlinarith
  · intro w hw he
    have h1 := h w hw
    simp only [he] at h1
    linarith

lemma corner_sub (S : Set (ℤ × ℤ)) (σ τ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (v : ℤ × ℤ)
    (h1 : ∀ w ∈ S, σ * w.1 ≤ σ * v.1) (h2 : ∀ w ∈ S, w.1 = v.1 → τ * w.2 ≤ τ * v.2) (w : ℤ × ℤ)
    (hw : w ∈ S) (ha : Adj v w) : w = (v.1 - σ, v.2) ∨ w = (v.1, v.2 - τ) := by
  have h3 := h1 w hw
  have h4 := h2 w hw
  rw [adj_iff] at ha
  obtain ⟨a, b⟩ := w
  obtain ⟨c, d⟩ := v
  simp only [Prod.mk.injEq] at *
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> omega

lemma corner_few (S : Set (ℤ × ℤ)) (σ τ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (v : ℤ × ℤ)
    (h1 : ∀ w ∈ S, σ * w.1 ≤ σ * v.1) (h2 : ∀ w ∈ S, w.1 = v.1 → τ * w.2 ≤ τ * v.2) :
    {w ∈ S | Adj v w}.ncard ≤ 2 := by
  have : {w ∈ S | Adj v w} ⊆ {(v.1 - σ, v.2), (v.1, v.2 - τ)} := by
    rintro w ⟨hw, ha⟩
    exact corner_sub S σ τ hσ hτ v h1 h2 w hw ha
  exact (Set.ncard_le_ncard this (Set.toFinite _)).trans (pair_le _ _)

lemma tie_le {n : ℕ} [NeZero n] (hn : 4 ≤ n) {ω : ZMod n → ℤ × ℤ} (h : ω ∈ A n) : tie ω ≤ n - 4 := by
  have hr : (Set.range ω).ncard = n := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ h.2.1, Set.ncard_univ, Nat.card_zmod]
  have hf := Set.finite_range ω
  have hb : ∀ v ∈ Set.range ω, |v.1| ≤ (n:ℤ) ∧ |v.2| ≤ (n:ℤ) := by
    rintro _ ⟨i, rfl⟩
    have := bound h i.val
    have hi := ZMod.val_lt i
    rw [ZMod.natCast_zmod_val] at this
    constructor <;> omega
  have ex := extremal (Set.range ω) hf ⟨_, Set.mem_range_self 0⟩ n hb
  have deg : ∀ v ∈ Set.range ω, ∃ w ∈ Set.range ω, ∃ u ∈ Set.range ω, w ≠ u ∧ Adj v w ∧ Adj v u := by
    rintro _ ⟨i, rfl⟩
    refine ⟨_, ⟨i+1, rfl⟩, _, ⟨i-1, rfl⟩, ?_, h.2.2 i, ?_⟩
    · intro he
      have := h.2.1 he
      have h2 : ((2:ℕ) : ZMod n) = 0 := by push_cast; linear_combination this
      rw [ZMod.natCast_eq_zero_iff] at h2
      exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
    · have := h.2.2 (i-1)
      rw [sub_add_cancel] at this
      unfold Adj at *
      rw [abs_sub_comm, abs_sub_comm (ω i).2]; exact this
  obtain ⟨v1, m1, a1, b1⟩ := ex 1 1 (by simp) (by simp)
  obtain ⟨v2, m2, a2, b2⟩ := ex 1 (-1) (by simp) (by simp)
  obtain ⟨v3, m3, a3, b3⟩ := ex (-1) 1 (by simp) (by simp)
  obtain ⟨v4, m4, a4, b4⟩ := ex (-1) (-1) (by simp) (by simp)
  have f1 := corner_few _ 1 1 (by simp) (by simp) v1 a1 b1
  have f2 := corner_few _ 1 (-1) (by simp) (by simp) v2 a2 b2
  have f3 := corner_few _ (-1) 1 (by simp) (by simp) v3 a3 b3
  have f4 := corner_few _ (-1) (-1) (by simp) (by simp) v4 a4 b4
  -- each extremal point has a horizontal and a vertical neighbour
  have hv : ∀ v ∈ Set.range ω, ∀ σ τ : ℤ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) →
      (∀ w ∈ Set.range ω, σ * w.1 ≤ σ * v.1) → (∀ w ∈ Set.range ω, w.1 = v.1 → τ * w.2 ≤ τ * v.2) →
      (v.1 - σ, v.2) ∈ Set.range ω ∧ (v.1, v.2 - τ) ∈ Set.range ω := by
    intro v hv σ τ hσ hτ h1 h2
    obtain ⟨w, hw, u, hu, hne, ha, hb⟩ := deg v hv
    rcases corner_sub _ σ τ hσ hτ v h1 h2 w hw ha with e1 | e1 <;>
      rcases corner_sub _ σ τ hσ hτ v h1 h2 u hu hb with e2 | e2
    · exact absurd (e1.trans e2.symm) hne
    · exact ⟨e1 ▸ hw, e2 ▸ hu⟩
    · exact ⟨e2 ▸ hu, e1 ▸ hw⟩
    · exact absurd (e1.trans e2.symm) hne
  have g1 := hv v1 m1 1 1 (by simp) (by simp) a1 b1
  have g2 := hv v2 m2 1 (-1) (by simp) (by simp) a2 b2
  have g3 := hv v3 m3 (-1) 1 (by simp) (by simp) a3 b3
  have g4 := hv v4 m4 (-1) (-1) (by simp) (by simp) a4 b4
  have d12 : v1 ≠ v2 := by
    rintro rfl; have := b1 _ g2.2 rfl; simp only at this; omega
  have d34 : v3 ≠ v4 := by
    rintro rfl; have := b3 _ g4.2 rfl; simp only at this; omega
  have e : ∀ v w : ℤ × ℤ, (v.1 - 1, v.2) ∈ Set.range ω → (∀ u ∈ Set.range ω, -1 * u.1 ≤ -1 * w.1) → v ≠ w := by
    rintro v w hg hw rfl
    have := hw _ hg; simp only at this; omega
  have hc : ({v1, v2, v3, v4} : Set (ℤ × ℤ)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair d34]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨e _ _ g2.1 a3, e _ _ g2.1 a4⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨d12, e _ _ g1.1 a3, e _ _ g1.1 a4⟩
  have hs : {v ∈ Set.range ω | 3 ≤ {w ∈ Set.range ω | Adj v w}.ncard} ⊆ Set.range ω \ {v1, v2, v3, v4} := by
    rintro v ⟨hv, h3⟩
    refine ⟨hv, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl) <;> omega
  have hs2 : ({v1, v2, v3, v4} : Set (ℤ × ℤ)) ⊆ Set.range ω := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have := Set.ncard_le_ncard hs (hf.subset Set.diff_subset)
  rw [Set.ncard_diff hs2, hr, hc] at this
  exact this

end P218827

open P218827 OMA.S_mo_218827_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_218827_c2.main := by
  intro n k hn he
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, hm⟩ := he
  have hf := finA n
  have hsub : B n k ⊆ A n := fun _ h => h.1
  have hBne : (B n k).Nonempty :=
    ⟨_, rect_mem (a := m - 2) (b := 2) (by omega) (by omega) (by omega), by
      rw [tie_zero (by omega) (by omega) (by omega)]; exact Nat.zero_le _⟩
  have hB : 0 < (B n k).ncard := (Set.ncard_pos (hf.subset hsub)).2 hBne
  have hAp : 0 < (A n).ncard := (Set.ncard_pos hf).2 (hBne.mono hsub)
  have hA' : (0:ℝ) < (A n).ncard := by exact_mod_cast hAp
  refine ⟨hf, div_pos (by exact_mod_cast hB) hA', ?_⟩
  rw [div_eq_one_iff_eq hA'.ne', Nat.cast_inj]
  constructor
  · intro h
    have heq := Set.eq_of_subset_of_ncard_le hsub h.ge hf
    have hl := rect_mem (n := n) (a := m - 1) (b := 1) (by omega) le_rfl (by omega)
    rw [← heq] at hl
    exact (tie_ladder (by omega) (by omega)).trans hl.2
  · intro h
    congr 1
    exact Set.Subset.antisymm hsub (fun ω hω => ⟨hω, (tie_le (by omega) hω).trans h⟩)
