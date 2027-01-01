import OMAStatements.S_oeis_a144686_c2

namespace OMA.P_oeis_a144686_c2

open OMA.S_oeis_a144686_c2


def cnt (v : ℕ → Bool) (t : ℕ) : ℕ := ((Finset.range t).filter fun s => v s = true).card

lemma cnt_zero (v : ℕ → Bool) : cnt v 0 = 0 := by simp [cnt]

lemma cnt_succ (v : ℕ → Bool) (t : ℕ) :
    cnt v (t + 1) = cnt v t + (if v t then 1 else 0) := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : v t = true
  · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
    simp [h]
  · rw [if_neg h]
    simp [h]

lemma cnt_mono (v : ℕ → Bool) {a b : ℕ} (h : a ≤ b) : cnt v a ≤ cnt v b :=
  Finset.card_le_card (Finset.filter_subset_filter _ (by intro x hx; simp at hx ⊢; omega))

lemma cnt_le_self (v : ℕ → Bool) (t : ℕ) : cnt v t ≤ t := by
  have := Finset.card_le_card (Finset.filter_subset (fun s => v s = true) (Finset.range t))
  simpa [cnt] using this

lemma falses_add (v : ℕ → Bool) (a d : ℕ) : a - cnt v a ≤ (a + d) - cnt v (a + d) := by
  induction d with
  | zero => simp
  | succ k ih =>
      have h1 := cnt_succ v (a + k)
      have h2 := cnt_le_self v (a + k)
      have h4 : (if v (a + k) then 1 else 0) ≤ 1 := by split <;> omega
      have h3 : a + (k + 1) = (a + k) + 1 := by omega
      rw [h3]
      omega

lemma falses_mono (v : ℕ → Bool) {a b : ℕ} (h : a ≤ b) : a - cnt v a ≤ b - cnt v b := by
  have := falses_add v a (b - a)
  have hb : a + (b - a) = b := by omega
  rwa [hb] at this

def gfv (m : ℕ) (v : ℕ → Bool) (t : ℕ) : ℕ :=
  if t = 0 then cnt v m
  else if v (t - 1) then cnt v m - cnt v t
  else cnt v m + (t - cnt v t)

lemma gfv_le_top (m : ℕ) (v : ℕ → Bool) {t : ℕ} (ht : t ≤ m) : gfv m v t ≤ m := by
  unfold gfv
  have h2 := cnt_le_self v m
  split
  · exact h2
  · split
    · omega
    · have h1 : t - cnt v t ≤ m - cnt v m := falses_mono v ht
      omega

lemma gfv_lb (m : ℕ) (v : ℕ → Bool) (t : ℕ) : cnt v m - cnt v t ≤ gfv m v t := by
  unfold gfv
  split
  · have := cnt_le_self v 0; simp [cnt_zero]
  · split
    · omega
    · omega

lemma gfv_ub (m : ℕ) (v : ℕ → Bool) (t : ℕ) : gfv m v t ≤ cnt v m + (t - cnt v t) := by
  unfold gfv
  split <;> rename_i h
  · subst h; simp [cnt_zero]
  · split
    · omega
    · omega

lemma gfv_lt_of_true (m : ℕ) (v : ℕ → Bool) {u s : ℕ} (hus : u < s) (hs : s ≤ m)
    (h : v (s - 1) = true) : gfv m v s < gfv m v u := by
  have hs1 : s - 1 + 1 = s := by omega
  have hstep : cnt v s = cnt v (s - 1) + 1 := by
    have := cnt_succ v (s - 1); rw [hs1] at this; simp [h] at this; omega
  have hmono : cnt v u ≤ cnt v (s - 1) := cnt_mono v (by omega)
  have hpm : cnt v s ≤ cnt v m := cnt_mono v hs
  have hlb := gfv_lb m v u
  have hval : gfv m v s = cnt v m - cnt v s := by
    unfold gfv; rw [if_neg (by omega), if_pos h]
  omega

lemma gfv_lt_of_false (m : ℕ) (v : ℕ → Bool) {u s : ℕ} (hus : u < s) (hs : s ≤ m)
    (h : v (s - 1) = false) : gfv m v u < gfv m v s := by
  have hs1 : s - 1 + 1 = s := by omega
  have hstep : cnt v s = cnt v (s - 1) := by
    have := cnt_succ v (s - 1); rw [hs1] at this; simp [h] at this; omega
  have hmono : u - cnt v u ≤ (s - 1) - cnt v (s - 1) := falses_mono v (by omega)
  have hself : cnt v (s - 1) ≤ s - 1 := cnt_le_self v (s - 1)
  have hub := gfv_ub m v u
  have hval : gfv m v s = cnt v m + (s - cnt v s) := by
    unfold gfv; rw [if_neg (by omega), if_neg (by simp [h])]
  omega

lemma gfv_inj_on (m : ℕ) (v : ℕ → Bool) {a b : ℕ} (hab : gfv m v a = gfv m v b) (ha : a ≤ m)
    (hb : b ≤ m) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · rcases Bool.eq_false_or_eq_true (v (b - 1)) with hv | hv
    · have := gfv_lt_of_true m v h hb hv; omega
    · have := gfv_lt_of_false m v h hb hv; omega
  · exact h
  · rcases Bool.eq_false_or_eq_true (v (a - 1)) with hv | hv
    · have := gfv_lt_of_true m v h ha hv; omega
    · have := gfv_lt_of_false m v h ha hv; omega

def toF (m : ℕ) (v : ℕ → Bool) (i : Fin (m + 1)) : Fin (m + 1) :=
  ⟨gfv m v i.1, by have := gfv_le_top m v (Nat.lt_succ_iff.mp i.2); omega⟩

lemma toF_inj (m : ℕ) (v : ℕ → Bool) : Function.Injective (toF m v) := by
  intro i j hij
  have h : gfv m v i.1 = gfv m v j.1 := congrArg Fin.val hij
  exact Fin.ext (gfv_inj_on m v h (Nat.lt_succ_iff.mp i.2) (Nat.lt_succ_iff.mp j.2))

noncomputable def vote (m : ℕ) (v : ℕ → Bool) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (toF m v) (Finite.injective_iff_bijective.mp (toF_inj m v))

lemma vote_apply (m : ℕ) (v : ℕ → Bool) (i : Fin (m + 1)) :
    (vote m v) i = ⟨gfv m v i.1, by have := gfv_le_top m v (Nat.lt_succ_iff.mp i.2); omega⟩ := rfl


lemma swap_cmp {n : ℕ} {i j : Fin n} (hij : (j : ℕ) = (i : ℕ) + 1) {u v : Fin n}
    (h : ¬ ((u < v) = ((Equiv.swap i j u) < (Equiv.swap i j v)))) :
    (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
  by_contra hcon
  push_neg at hcon
  apply h
  apply propext
  rcases eq_or_ne u i with hu | hu
  · subst hu
    rcases eq_or_ne v u with hv0 | hv0
    · subst hv0; simp
    · rcases eq_or_ne v j with hv | hv
      · exact absurd hv (hcon.1 rfl)
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv0 hv]
        have h1 : (v : ℕ) ≠ (j : ℕ) := fun hh => hv (Fin.ext hh)
        simp only [Fin.lt_def]
        omega
  · rcases eq_or_ne u j with hu2 | hu2
    · subst hu2
      rcases eq_or_ne v u with hv0 | hv0
      · subst hv0; simp
      · rcases eq_or_ne v i with hv | hv
        · exact absurd hv (hcon.2 rfl)
        · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hv hv0]
          have h1 : (v : ℕ) ≠ (u : ℕ) := fun hh => hv0 (Fin.ext hh)
          simp only [Fin.lt_def]
          omega
    · rw [Equiv.swap_apply_of_ne_of_ne hu hu2]
      rcases eq_or_ne v i with hv | hv
      · subst hv
        rw [Equiv.swap_apply_left]
        have h1 : (u : ℕ) ≠ (v : ℕ) := fun hh => hu (Fin.ext hh)
        simp only [Fin.lt_def]
        omega
      · rcases eq_or_ne v j with hv2 | hv2
        · subst hv2
          rw [Equiv.swap_apply_right]
          have h1 : (u : ℕ) ≠ (i : ℕ) := fun hh => hu (Fin.ext hh)
          simp only [Fin.lt_def]
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hv hv2]

lemma ktDist_swap_adj {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : (j : ℕ) = (i : ℕ) + 1) : ktDist π (π * Equiv.swap i j) = 1 := by
  have hne : i ≠ j := by
    intro hh; rw [hh] at hij; omega
  have hij_lt : i < j := by rw [Fin.lt_def]; omega
  have hji_nlt : ¬ (j < i) := by rw [Fin.lt_def]; omega
  have hinv : ∀ x : Fin n, (π * Equiv.swap i j)⁻¹ x = Equiv.swap i j (π⁻¹ x) := by
    intro x
    simp [mul_inv_rev]
  have hai : π⁻¹ (π i) = i := by simp
  have hbj : π⁻¹ (π j) = j := by simp
  have hab : π i ≠ π j := fun hh => hne (π.injective hh)
  apply Finset.card_eq_one.mpr
  refine ⟨(min (π i) (π j), max (π i) (π j)), ?_⟩
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨-, hlt, hflip⟩
    rw [hinv p.1, hinv p.2] at hflip
    rcases swap_cmp hij hflip with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 : p.1 = π i := by
        rw [← h1]; simp
      have e2 : p.2 = π j := by
        rw [← h2]; simp
      have hlt2 : π i < π j := by rw [← e1, ← e2]; exact hlt
      rw [min_eq_left hlt2.le, max_eq_right hlt2.le]
      exact Prod.ext e1 e2
    · have e1 : p.1 = π j := by
        rw [← h1]; simp
      have e2 : p.2 = π i := by
        rw [← h2]; simp
      have hlt2 : π j < π i := by rw [← e1, ← e2]; exact hlt
      rw [min_eq_right hlt2.le, max_eq_left hlt2.le]
      exact Prod.ext e1 e2
  · rintro rfl
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      refine ⟨by simp, hlt, ?_⟩
      rw [hinv, hinv, hai, hbj, Equiv.swap_apply_left, Equiv.swap_apply_right]
      intro heq
      exact hji_nlt (heq ▸ hij_lt)
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      refine ⟨by simp, hlt, ?_⟩
      rw [hinv, hinv, hai, hbj, Equiv.swap_apply_left, Equiv.swap_apply_right]
      intro heq
      exact hji_nlt (heq ▸ hij_lt)

lemma cnt_succ_true (v : ℕ → Bool) {t : ℕ} (h : v t = true) : cnt v (t + 1) = cnt v t + 1 := by
  have h2 := cnt_succ v t
  rw [h] at h2
  simpa using h2

lemma cnt_succ_false (v : ℕ → Bool) {t : ℕ} (h : v t = false) : cnt v (t + 1) = cnt v t := by
  have h2 := cnt_succ v t
  rw [h] at h2
  simpa using h2

lemma gfv_zero_eq (m : ℕ) (v : ℕ → Bool) : gfv m v 0 = cnt v m := by simp [gfv]

lemma gfv_true_eq (m : ℕ) (v : ℕ → Bool) {t : ℕ} (ht : 0 < t) (h : v (t - 1) = true) :
    gfv m v t = cnt v m - cnt v t := by
  unfold gfv
  rw [if_neg (by omega), if_pos h]

lemma gfv_false_eq (m : ℕ) (v : ℕ → Bool) {t : ℕ} (ht : 0 < t) (h : v (t - 1) = false) :
    gfv m v t = cnt v m + (t - cnt v t) := by
  unfold gfv
  rw [if_neg (by omega), if_neg (by simp [h])]

lemma cnt_congr {v1 v2 : ℕ → Bool} {t : ℕ} (h : ∀ s < t, v1 s = v2 s) : cnt v1 t = cnt v2 t := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro s hs
  simp only [Finset.mem_range] at hs
  rw [h s hs]

lemma cnt_diff_const (v1 v2 : ℕ → Bool) {a t : ℕ} (hat : a ≤ t)
    (h : ∀ s, a ≤ s → s < t → v1 s = v2 s) :
    cnt v1 t + cnt v2 a = cnt v2 t + cnt v1 a := by
  induction t with
  | zero =>
      have : a = 0 := by omega
      subst this; rfl
  | succ k ih =>
      rcases Nat.lt_or_ge k a with hk | hk
      · have : a = k + 1 := by omega
        subst this; omega
      · have hstep := ih hk (fun s hs1 hs2 => h s hs1 (by omega))
        have e1 := cnt_succ v1 k
        have e2 := cnt_succ v2 k
        have e3 : v1 k = v2 k := h k hk (by omega)
        rw [e3] at e1
        omega

lemma gfv_congr {m : ℕ} {v1 v2 : ℕ → Bool} (h : ∀ s < m, v1 s = v2 s) {t : ℕ} (ht : t ≤ m) :
    gfv m v1 t = gfv m v2 t := by
  have hm : cnt v1 m = cnt v2 m := cnt_congr h
  have hts : cnt v1 t = cnt v2 t := cnt_congr (fun s hs => h s (by omega))
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0; simp [gfv, hm]
  · have hv : v1 (t - 1) = v2 (t - 1) := h (t - 1) (by omega)
    have ht0 : ¬ (t = 0) := by omega
    unfold gfv
    rw [if_neg ht0, if_neg ht0, hv, hm, hts]

lemma vote_congr {m : ℕ} {v1 v2 : ℕ → Bool} (h : ∀ s < m, v1 s = v2 s) :
    vote m v1 = vote m v2 := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  simpa [vote_apply] using gfv_congr h (Nat.lt_succ_iff.mp i.2)

lemma letter_iff (m : ℕ) (v : ℕ → Bool) {t : ℕ} (ht : t < m) :
    v t = true ↔ gfv m v (t + 1) < gfv m v 0 := by
  have h0 : gfv m v 0 = cnt v m := by unfold gfv; simp
  have hle : cnt v (t + 1) ≤ cnt v m := cnt_mono v (by omega)
  have hstep := cnt_succ v t
  have hself := cnt_le_self v t
  constructor
  · intro hv
    have hval : gfv m v (t + 1) = cnt v m - cnt v (t + 1) := by
      unfold gfv; rw [if_neg (by omega)]; simp [hv]
    simp [hv] at hstep
    omega
  · intro hlt
    by_contra hv
    have hv' : v t = false := by
      cases hvt : v t with
      | false => rfl
      | true => exact absurd hvt hv
    have hval : gfv m v (t + 1) = cnt v m + ((t + 1) - cnt v (t + 1)) := by
      unfold gfv; rw [if_neg (by omega)]; simp [hv']
    simp [hv'] at hstep
    omega

lemma gfv_false (m : ℕ) {t : ℕ} : gfv m (fun _ => false) t = t := by
  have hc : ∀ k, cnt (fun _ => false) k = 0 := by
    intro k; simp [cnt]
  unfold gfv
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0; simp [hc]
  · rw [if_neg (by omega)]; simp [hc]

lemma gfv_true (m : ℕ) {t : ℕ} (ht : t ≤ m) : gfv m (fun _ => true) t = m - t := by
  have hc : ∀ k, cnt (fun _ => true) k = k := by
    intro k; simp [cnt]
  unfold gfv
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0; simp [hc]
  · rw [if_neg (by omega)]; simp [hc]

lemma never_bottom (m : ℕ) (v : ℕ → Bool) {x y z : Fin (m + 1)} (hxy : x < y) (hyz : y < z) :
    ¬ ((vote m v)⁻¹ x < (vote m v)⁻¹ y ∧ (vote m v)⁻¹ z < (vote m v)⁻¹ y) := by
  rintro ⟨h1, h2⟩
  have key : ∀ q : Fin (m + 1), gfv m v ((vote m v)⁻¹ q).1 = q.1 := by
    intro q
    have : (vote m v) ((vote m v)⁻¹ q) = q := by simp
    rw [vote_apply] at this
    exact congrArg Fin.val this
  have hs : (((vote m v)⁻¹ y) : ℕ) ≤ m := Nat.lt_succ_iff.mp ((vote m v)⁻¹ y).2
  have hx := key x
  have hy := key y
  have hz := key z
  have hxv : (x : ℕ) < (y : ℕ) := hxy
  have hyv : (y : ℕ) < (z : ℕ) := hyz
  have h1v : (((vote m v)⁻¹ x) : ℕ) < (((vote m v)⁻¹ y) : ℕ) := h1
  have h2v : (((vote m v)⁻¹ z) : ℕ) < (((vote m v)⁻¹ y) : ℕ) := h2
  rcases Bool.eq_false_or_eq_true (v ((((vote m v)⁻¹ y) : ℕ) - 1)) with hv | hv
  · have := gfv_lt_of_true m v h1v hs hv
    omega
  · have := gfv_lt_of_false m v h2v hs hv
    omega

lemma ktDist_le_choose {n : ℕ} (π π' : Equiv.Perm (Fin n)) : ktDist π π' ≤ n.choose 2 := by
  have hsub : ((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ (π⁻¹ p.1 < π⁻¹ p.2) ≠ (π'⁻¹ p.1 < π'⁻¹ p.2)) ⊆
      ((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n => p.1 < p.2) := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have := Finset.card_le_card hsub
  have h2 : ((Finset.univ.product Finset.univ).filter
      fun p : Fin n × Fin n => p.1 < p.2).card = n.choose 2 := by
    have := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n)))
    simpa using this
  rw [h2] at this
  exact this

lemma ktDist_symm {n : ℕ} (π π' : Equiv.Perm (Fin n)) : ktDist π π' = ktDist π' π := by
  unfold ktDist
  congr 1
  apply Finset.filter_congr
  intro p _
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun hh => h2 hh.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun hh => h2 hh.symm⟩


lemma vote_swap_of_gfv (m : ℕ) (v1 v2 : ℕ → Bool) (i j : Fin (m + 1))
    (h1 : gfv m v2 i.1 = gfv m v1 j.1) (h2 : gfv m v2 j.1 = gfv m v1 i.1)
    (h3 : ∀ t, t ≤ m → t ≠ i.1 → t ≠ j.1 → gfv m v2 t = gfv m v1 t) :
    vote m v2 = vote m v1 * Equiv.swap i j := by
  apply Equiv.ext
  intro x
  apply Fin.ext
  have hr : ((vote m v1 * Equiv.swap i j) x).1 = gfv m v1 ((Equiv.swap i j x)).1 := by
    simp [vote_apply]
  have hl : ((vote m v2) x).1 = gfv m v2 x.1 := by simp [vote_apply]
  rw [hl, hr]
  rcases eq_or_ne x i with hx | hx
  · subst hx; rw [Equiv.swap_apply_left]; exact h1
  · rcases eq_or_ne x j with hx2 | hx2
    · subst hx2; rw [Equiv.swap_apply_right]; exact h2
    · rw [Equiv.swap_apply_of_ne_of_ne hx hx2]
      refine h3 x.1 (Nat.lt_succ_iff.mp x.2) ?_ ?_
      · intro hh; exact hx (Fin.ext hh)
      · intro hh; exact hx2 (Fin.ext hh)

lemma move_flip (m : ℕ) (v : ℕ → Bool) (hm : 0 < m) (hv : v 0 = true) :
    ktDist (vote m v) (vote m (fun s => if s = 0 then false else v s)) = 1 := by
  set v2 : ℕ → Bool := fun s => if s = 0 then false else v s with hv2def
  have h00 : v2 0 = false := by simp [hv2def]
  have hc1 : cnt v 1 = 1 := by
    have h := cnt_succ_true v hv
    rw [cnt_zero] at h
    simpa using h
  have hc2 : cnt v2 1 = 0 := by
    have h := cnt_succ_false v2 h00
    rw [cnt_zero] at h
    simpa using h
  have hshift : ∀ t, 1 ≤ t → cnt v2 t + 1 = cnt v t := by
    intro t ht
    have hd := cnt_diff_const v2 v (a := 1) (t := t) ht
      (fun k hk1 _ => by simp only [hv2def]; rw [if_neg (by omega)])
    omega
  have hp : cnt v2 m + 1 = cnt v m := hshift m hm
  have key : vote m v2 = vote m v * Equiv.swap (⟨0, by omega⟩ : Fin (m + 1)) ⟨1, by omega⟩ := by
    refine vote_swap_of_gfv m v v2 ⟨0, by omega⟩ ⟨1, by omega⟩ ?_ ?_ ?_
    · show gfv m v2 0 = gfv m v 1
      rw [gfv_zero_eq, gfv_true_eq m v (by omega) (by simpa using hv)]
      omega
    · show gfv m v2 1 = gfv m v 0
      rw [gfv_false_eq m v2 (by omega) (by simpa using h00), gfv_zero_eq]
      omega
    · intro t ht ht1 ht2
      have ht1' : t ≠ 0 := ht1
      have ht2' : t ≠ 1 := ht2
      have hvt : v2 (t - 1) = v (t - 1) := by
        simp only [hv2def]
        rw [if_neg (by omega)]
      have hct : cnt v2 t + 1 = cnt v t := hshift t (by omega)
      have hcself : cnt v t ≤ t := cnt_le_self v t
      have hcmono : cnt v t ≤ cnt v m := cnt_mono v ht
      have hc1t : 1 ≤ cnt v t := by
        have := cnt_mono v (show 1 ≤ t by omega); omega
      rcases Bool.eq_false_or_eq_true (v (t - 1)) with hb | hb
      · rw [gfv_true_eq m v2 (by omega) (by rw [hvt]; exact hb),
          gfv_true_eq m v (by omega) hb]
        omega
      · rw [gfv_false_eq m v2 (by omega) (by rw [hvt]; exact hb),
          gfv_false_eq m v (by omega) hb]
        omega
  rw [key]
  exact ktDist_swap_adj _ (by simp)

lemma move_shift (m : ℕ) (v : ℕ → Bool) (s : ℕ) (hs : s + 1 < m) (hv0 : v s = false)
    (hv1 : v (s + 1) = true) :
    ktDist (vote m v)
      (vote m (fun k => if k = s then true else if k = s + 1 then false else v k)) = 1 := by
  set v2 : ℕ → Bool :=
    (fun k => if k = s then true else if k = s + 1 then false else v k) with hv2def
  have hA : v2 s = true := by simp [hv2def]
  have hB : v2 (s + 1) = false := by simp [hv2def]
  have hlow : ∀ t, t ≤ s → cnt v2 t = cnt v t := by
    intro t ht
    refine cnt_congr (fun k hk => ?_)
    simp only [hv2def]
    rw [if_neg (by omega), if_neg (by omega)]
  have hcs : cnt v (s + 1) = cnt v s := cnt_succ_false v hv0
  have hcs2 : cnt v (s + 2) = cnt v s + 1 := by
    have h := cnt_succ_true v hv1
    rw [show s + 1 + 1 = s + 2 from by omega] at h
    omega
  have hc2s1 : cnt v2 (s + 1) = cnt v s + 1 := by
    have h := cnt_succ_true v2 hA
    rw [hlow s (by omega)] at h
    exact h
  have hc2s2 : cnt v2 (s + 2) = cnt v s + 1 := by
    have h := cnt_succ_false v2 hB
    rw [show s + 1 + 1 = s + 2 from by omega] at h
    omega
  have hhigh : ∀ t, s + 2 ≤ t → cnt v2 t = cnt v t := by
    intro t ht
    have hd := cnt_diff_const v2 v (a := s + 2) (t := t) ht
      (fun k hk1 _ => by simp only [hv2def]; rw [if_neg (by omega), if_neg (by omega)])
    omega
  have hp : cnt v2 m = cnt v m := hhigh m (by omega)
  have hcsm : cnt v s + 1 ≤ cnt v m := by
    have := cnt_mono v (show s + 2 ≤ m by omega); omega
  have hcss : cnt v s ≤ s := cnt_le_self v s
  have key : vote m v2 =
      vote m v * Equiv.swap (⟨s + 1, by omega⟩ : Fin (m + 1)) ⟨s + 2, by omega⟩ := by
    refine vote_swap_of_gfv m v v2 ⟨s + 1, by omega⟩ ⟨s + 2, by omega⟩ ?_ ?_ ?_
    · show gfv m v2 (s + 1) = gfv m v (s + 2)
      rw [gfv_true_eq m v2 (by omega) (by simpa using hA),
        gfv_true_eq m v (by omega) (by simpa using hv1), hp, hc2s1, hcs2]
    · show gfv m v2 (s + 2) = gfv m v (s + 1)
      rw [gfv_false_eq m v2 (by omega) (by simpa using hB),
        gfv_false_eq m v (by omega) (by simpa using hv0), hp, hc2s2, hcs]
      omega
    · intro t ht ht1 ht2
      have ht1' : t ≠ s + 1 := ht1
      have ht2' : t ≠ s + 2 := ht2
      have hct : cnt v2 t = cnt v t := by
        rcases Nat.lt_or_ge t (s + 2) with h | h
        · exact hlow t (by omega)
        · exact hhigh t h
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; rw [gfv_zero_eq, gfv_zero_eq, hp]
      · have hvt : v2 (t - 1) = v (t - 1) := by
          simp only [hv2def]
          rw [if_neg (by omega), if_neg (by omega)]
        rcases Bool.eq_false_or_eq_true (v (t - 1)) with hb | hb
        · rw [gfv_true_eq m v2 h0 (by rw [hvt]; exact hb),
            gfv_true_eq m v h0 hb, hct, hp]
        · rw [gfv_false_eq m v2 h0 (by rw [hvt]; exact hb),
            gfv_false_eq m v h0 hb, hct, hp]
  rw [key]
  exact ktDist_swap_adj _ (by simp)

def wext (m : ℕ) (w : Fin m → Bool) (s : ℕ) : Bool := if h : s < m then w ⟨s, h⟩ else false

noncomputable def Dset (m : ℕ) : Finset (Equiv.Perm (Fin (m + 1))) :=
  Finset.image (fun w : Fin m → Bool => vote m (wext m w)) Finset.univ

lemma mem_Dset (m : ℕ) (v : ℕ → Bool) (hsupp : ∀ s, m ≤ s → v s = false) :
    vote m v ∈ Dset m := by
  refine Finset.mem_image.mpr ⟨fun i => v i.1, Finset.mem_univ _, ?_⟩
  refine vote_congr (fun s hs => ?_)
  simp [wext, hs]

lemma vote_wext_inj (m : ℕ) :
    Function.Injective (fun w : Fin m → Bool => vote m (wext m w)) := by
  intro w1 w2 hw
  funext i
  have hi : (i : ℕ) < m := i.2
  have hg : ∀ t : ℕ, t ≤ m → gfv m (wext m w1) t = gfv m (wext m w2) t := by
    intro t ht
    have hw' : vote m (wext m w1) = vote m (wext m w2) := hw
    have h2 : (vote m (wext m w1)) ⟨t, by omega⟩ = (vote m (wext m w2)) ⟨t, by omega⟩ := by
      rw [hw']
    simpa [vote_apply] using congrArg Fin.val h2
  have iff1 : wext m w1 (i : ℕ) = true ↔ wext m w2 (i : ℕ) = true := by
    rw [letter_iff m (wext m w1) hi, letter_iff m (wext m w2) hi, hg ((i : ℕ) + 1) (by omega),
      hg 0 (by omega)]
  have key : wext m w1 (i : ℕ) = wext m w2 (i : ℕ) := by
    cases hb1 : wext m w1 (i : ℕ) <;> cases hb2 : wext m w2 (i : ℕ)
    · rfl
    · exact absurd (iff1.mpr hb2) (by simp [hb1])
    · exact absurd (iff1.mp hb1) (by simp [hb2])
    · rfl
  simpa [wext, hi] using key

lemma Dset_card (m : ℕ) : (Dset m).card = 2 ^ m := by
  rw [Dset, Finset.card_image_of_injective _ (vote_wext_inj m), Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

def mu (m : ℕ) (v : ℕ → Bool) : ℕ := ∑ t ∈ Finset.range m, (if v t then t + 1 else 0)

lemma mu_zero_of_false (m : ℕ) (v : ℕ → Bool) (h : ∀ t, t < m → v t = false) : mu m v = 0 := by
  unfold mu
  refine Finset.sum_eq_zero (fun t ht => ?_)
  rw [h t (Finset.mem_range.mp ht)]
  simp

lemma exists_true_of_mu (m : ℕ) (v : ℕ → Bool) (h : mu m v ≠ 0) : ∃ t, v t = true ∧ t < m := by
  by_contra hc
  push_neg at hc
  refine h (mu_zero_of_false m v (fun t ht => ?_))
  cases hb : v t with
  | false => rfl
  | true => exact absurd ht (by simpa using hc t hb)

lemma mu_flip_eq (m : ℕ) (v : ℕ → Bool) (hm : 0 < m) (hv : v 0 = true) :
    mu m (fun t => if t = 0 then false else v t) + 1 = mu m v := by
  set v2 : ℕ → Bool := fun t => if t = 0 then false else v t with hv2def
  have hmem : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
  have e1 : mu m v = (if v 0 then 0 + 1 else 0)
      + ∑ t ∈ (Finset.range m).erase 0, (if v t then t + 1 else 0) :=
    (Finset.add_sum_erase _ _ hmem).symm
  have e2 : mu m v2 = (if v2 0 then 0 + 1 else 0)
      + ∑ t ∈ (Finset.range m).erase 0, (if v2 t then t + 1 else 0) :=
    (Finset.add_sum_erase _ _ hmem).symm
  have e3 : ∑ t ∈ (Finset.range m).erase 0, (if v2 t then t + 1 else 0)
      = ∑ t ∈ (Finset.range m).erase 0, (if v t then t + 1 else 0) := by
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    simp [hv2def, ht0]
  have h0 : v2 0 = false := by simp [hv2def]
  rw [e1, e2, e3, h0, hv]
  simp
  all_goals omega

lemma mu_shift_eq (m : ℕ) (v : ℕ → Bool) (r : ℕ) (hr : r + 1 < m) (hv0 : v r = false)
    (hv1 : v (r + 1) = true) :
    mu m (fun k => if k = r then true else if k = r + 1 then false else v k) + 1 = mu m v := by
  set v2 : ℕ → Bool := (fun k => if k = r then true else if k = r + 1 then false else v k)
    with hv2def
  have hmemr : r ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hmemr1 : r + 1 ∈ (Finset.range m).erase r :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hr⟩
  have split : ∀ u : ℕ → Bool, mu m u = (if u r then r + 1 else 0)
      + ((if u (r + 1) then r + 1 + 1 else 0)
        + ∑ t ∈ ((Finset.range m).erase r).erase (r + 1), (if u t then t + 1 else 0)) := by
    intro u
    have a1 : mu m u = (if u r then r + 1 else 0)
        + ∑ t ∈ (Finset.range m).erase r, (if u t then t + 1 else 0) :=
      (Finset.add_sum_erase _ _ hmemr).symm
    have a2 : ∑ t ∈ (Finset.range m).erase r, (if u t then t + 1 else 0)
        = (if u (r + 1) then r + 1 + 1 else 0)
          + ∑ t ∈ ((Finset.range m).erase r).erase (r + 1), (if u t then t + 1 else 0) :=
      (Finset.add_sum_erase _ _ hmemr1).symm
    rw [a1, a2]
  have htail : ∑ t ∈ ((Finset.range m).erase r).erase (r + 1), (if v2 t then t + 1 else 0)
      = ∑ t ∈ ((Finset.range m).erase r).erase (r + 1), (if v t then t + 1 else 0) := by
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have h1 : t ≠ r + 1 := (Finset.mem_erase.mp ht).1
    have h2 : t ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    simp [hv2def, h1, h2]
  have hA : v2 r = true := by simp [hv2def]
  have hB : v2 (r + 1) = false := by simp [hv2def]
  rw [split v, split v2, htail, hA, hB, hv0, hv1]
  simp
  all_goals omega

lemma false_of_mu_zero (m : ℕ) (v : ℕ → Bool) (h : mu m v = 0) {t : ℕ} (ht : t < m) :
    v t = false := by
  cases hb : v t with
  | false => rfl
  | true =>
      exfalso
      have hle : (if v t then t + 1 else 0) ≤ mu m v :=
        Finset.single_le_sum (f := fun k => if v k then k + 1 else 0)
          (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
      rw [hb] at hle
      simp at hle
      omega

lemma rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hbc hcd ih =>
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hr _ _ hcd)) ih

lemma connect_down (m : ℕ) : ∀ (N : ℕ) (v : ℕ → Bool), mu m v ≤ N →
    (∀ s, m ≤ s → v s = false) →
    Relation.ReflTransGen
      (fun σ τ : Equiv.Perm (Fin (m + 1)) => σ ∈ Dset m ∧ τ ∈ Dset m ∧ ktDist σ τ = 1)
      (vote m v) (vote m (fun _ => false)) := by
  intro N
  induction N with
  | zero =>
      intro v hmu hsupp
      have heq : vote m v = vote m (fun _ => false) :=
        vote_congr (fun q hq => by rw [false_of_mu_zero m v (by omega) hq])
      rw [heq]
  | succ k ih =>
      intro v hmu hsupp
      rcases Nat.eq_zero_or_pos (mu m v) with h0 | h0
      · have heq : vote m v = vote m (fun _ => false) :=
          vote_congr (fun q hq => by rw [false_of_mu_zero m v h0 hq])
        rw [heq]
      · have hex : ∃ t, v t = true ∧ t < m := exists_true_of_mu m v (by omega)
        obtain ⟨hvs, hsm⟩ := Nat.find_spec hex
        have hmin : ∀ q, q < Nat.find hex → v q = false := by
          intro q hq
          have hnot := Nat.find_min hex hq
          cases hb : v q with
          | false => rfl
          | true => exact absurd ⟨hb, by omega⟩ hnot
        rcases Nat.eq_zero_or_pos (Nat.find hex) with hs0 | hs0
        · have hv0 : v 0 = true := by rw [← hs0]; exact hvs
          have hm : 0 < m := by omega
          have hsupp2 : ∀ q, m ≤ q → (fun t => if t = 0 then false else v t) q = false := by
            intro q hq
            have hq0 : q ≠ 0 := by omega
            simp only [hq0, if_false]
            exact hsupp q hq
          have hmu2 := mu_flip_eq m v hm hv0
          refine Relation.ReflTransGen.head
            ⟨mem_Dset m v hsupp, mem_Dset m _ hsupp2, move_flip m v hm hv0⟩ ?_
          exact ih _ (by omega) hsupp2
        · have hrs : Nat.find hex - 1 + 1 = Nat.find hex := by omega
          have hv0 : v (Nat.find hex - 1) = false := hmin _ (by omega)
          have hv1 : v (Nat.find hex - 1 + 1) = true := by rw [hrs]; exact hvs
          have hr : Nat.find hex - 1 + 1 < m := by rw [hrs]; exact hsm
          have hsupp2 : ∀ q, m ≤ q →
              (fun t => if t = Nat.find hex - 1 then true
                else if t = Nat.find hex - 1 + 1 then false else v t) q = false := by
            intro q hq
            have h1 : q ≠ Nat.find hex - 1 := by omega
            have h2 : q ≠ Nat.find hex - 1 + 1 := by omega
            simp only [h1, h2, if_false]
            exact hsupp q hq
          have hmu2 := mu_shift_eq m v (Nat.find hex - 1) hr hv0 hv1
          refine Relation.ReflTransGen.head
            ⟨mem_Dset m v hsupp, mem_Dset m _ hsupp2,
              move_shift m v (Nat.find hex - 1) hr hv0 hv1⟩ ?_
          exact ih _ (by omega) hsupp2

lemma wext_supp (m : ℕ) (w : Fin m → Bool) : ∀ s, m ≤ s → wext m w s = false := by
  intro s hs
  simp only [wext]
  rw [dif_neg (by omega)]

lemma Dset_connected (m : ℕ) : ∀ π ∈ Dset m, ∀ π' ∈ Dset m,
    Relation.ReflTransGen
      (fun σ τ : Equiv.Perm (Fin (m + 1)) => σ ∈ Dset m ∧ τ ∈ Dset m ∧ ktDist σ τ = 1) π π' := by
  intro π hπ π' hπ'
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hπ
  obtain ⟨w', -, rfl⟩ := Finset.mem_image.mp hπ'
  refine Relation.ReflTransGen.trans (connect_down m _ _ le_rfl (wext_supp m w)) ?_
  refine rtg_symm (fun x y hxy => ⟨hxy.2.1, hxy.1, ?_⟩)
    (connect_down m _ _ le_rfl (wext_supp m w'))
  rw [ktDist_symm]
  exact hxy.2.2

lemma Dset_acyclic (m : ℕ) : ∀ a b c : Fin (m + 1), a ≠ b → b ≠ c → a ≠ c →
    ¬ ∃ π₁ ∈ Dset m, ∃ π₂ ∈ Dset m, ∃ π₃ ∈ Dset m,
      ((π₁⁻¹ a < π₁⁻¹ b ∧ π₁⁻¹ b < π₁⁻¹ c) ∧ (π₂⁻¹ b < π₂⁻¹ c ∧ π₂⁻¹ c < π₂⁻¹ a) ∧
        (π₃⁻¹ c < π₃⁻¹ a ∧ π₃⁻¹ a < π₃⁻¹ b)) := by
  rintro a b c hab hbc hac ⟨π₁, h1, π₂, h2, π₃, h3, ⟨p11, p12⟩, ⟨p21, p22⟩, ⟨p31, p32⟩⟩
  obtain ⟨w1, -, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨w2, -, rfl⟩ := Finset.mem_image.mp h2
  obtain ⟨w3, -, rfl⟩ := Finset.mem_image.mp h3
  rcases lt_or_gt_of_ne hab with hab1 | hab1
  · rcases lt_or_gt_of_ne hbc with hbc1 | hbc1
    · exact never_bottom m (wext m w3) hab1 hbc1 ⟨p32, p31.trans p32⟩
    · rcases lt_or_gt_of_ne hac with hac1 | hac1
      · exact never_bottom m (wext m w1) hac1 hbc1 ⟨p11.trans p12, p12⟩
      · exact never_bottom m (wext m w2) hac1 hab1 ⟨p22, p21.trans p22⟩
  · rcases lt_or_gt_of_ne hbc with hbc1 | hbc1
    · rcases lt_or_gt_of_ne hac with hac1 | hac1
      · exact never_bottom m (wext m w2) hab1 hac1 ⟨p21.trans p22, p22⟩
      · exact never_bottom m (wext m w1) hbc1 hac1 ⟨p12, p11.trans p12⟩
    · exact never_bottom m (wext m w3) hbc1 hab1 ⟨p31.trans p32, p32⟩

lemma mem_Dset_any (m : ℕ) (v : ℕ → Bool) : vote m v ∈ Dset m := by
  refine Finset.mem_image.mpr ⟨fun i => v i.1, Finset.mem_univ _, ?_⟩
  refine vote_congr (fun q hq => ?_)
  simp [wext, hq]

lemma ktDist_self {n : ℕ} (π : Equiv.Perm (Fin n)) : ktDist π π = 0 := by
  unfold ktDist
  have hemp : ((Finset.univ.product Finset.univ).filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ (π⁻¹ p.1 < π⁻¹ p.2) ≠ (π⁻¹ p.1 < π⁻¹ p.2)) = ∅ := by
    refine Finset.filter_false_of_mem (fun p _ => ?_)
    rintro ⟨-, h⟩
    exact h rfl
  rw [hemp, Finset.card_empty]

lemma ktDist_ends (m : ℕ) :
    ktDist (vote m (fun _ => false)) (vote m (fun _ => true)) = (m + 1).choose 2 := by
  have hF : vote m (fun _ => false) = 1 := by
    apply Equiv.ext
    intro x
    apply Fin.ext
    rw [vote_apply]
    simpa using gfv_false m (t := x.1)
  have hTval : ∀ x : Fin (m + 1), ((vote m (fun _ => true)) x).1 = m - x.1 := by
    intro x
    rw [vote_apply]
    exact gfv_true m (Nat.lt_succ_iff.mp x.2)
  have hTsq : (vote m (fun _ => true)) * (vote m (fun _ => true)) = 1 := by
    apply Equiv.ext
    intro x
    apply Fin.ext
    have h1 := hTval x
    have h2 := hTval ((vote m (fun _ => true)) x)
    have hx : (x : ℕ) ≤ m := Nat.lt_succ_iff.mp x.2
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    rw [h2, h1]
    omega
  have hTinv : (vote m (fun _ => true))⁻¹ = vote m (fun _ => true) :=
    inv_eq_of_mul_eq_one_right hTsq
  unfold ktDist
  rw [hF, hTinv]
  have hset : ((Finset.univ.product Finset.univ).filter fun p : Fin (m + 1) × Fin (m + 1) =>
      p.1 < p.2 ∧ ((1 : Equiv.Perm (Fin (m + 1)))⁻¹ p.1 < (1 : Equiv.Perm (Fin (m + 1)))⁻¹ p.2) ≠
        ((vote m (fun _ => true)) p.1 < (vote m (fun _ => true)) p.2))
      = ((Finset.univ.product Finset.univ).filter
        fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2) := by
    refine Finset.filter_congr (fun p _ => ?_)
    constructor
    · rintro ⟨h1, -⟩
      exact h1
    · intro h1
      refine ⟨h1, ?_⟩
      have hp1 : (p.1 : ℕ) < (p.2 : ℕ) := h1
      have hv1 := hTval p.1
      have hv2 := hTval p.2
      have hb2 : (p.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp p.2.2
      have hnot : ¬ ((vote m (fun _ => true)) p.1 < (vote m (fun _ => true)) p.2) := by
        rw [Fin.lt_def, hv1, hv2]
        omega
      have hyes : ((1 : Equiv.Perm (Fin (m + 1)))⁻¹ p.1 <
          (1 : Equiv.Perm (Fin (m + 1)))⁻¹ p.2) := by simpa using h1
      intro heq
      exact hnot (heq ▸ hyes)
  rw [hset]
  simpa using Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin (m + 1))))

lemma Dset_diam (m : ℕ) :
    ((Dset m).product (Dset m)).sup (fun p => ktDist p.1 p.2) = (m + 1) * m / 2 := by
  refine le_antisymm (Finset.sup_le (fun p _ => ?_)) ?_
  · have h := ktDist_le_choose p.1 p.2
    rw [Nat.choose_two_right] at h
    simpa using h
  · have hmem : ((vote m (fun _ => false)), (vote m (fun _ => true)))
        ∈ (Dset m).product (Dset m) :=
      Finset.mem_product.mpr ⟨mem_Dset_any m _, mem_Dset_any m _⟩
    have h := Finset.le_sup (f := fun p : Equiv.Perm (Fin (m + 1)) × Equiv.Perm (Fin (m + 1)) =>
      ktDist p.1 p.2) hmem
    rw [ktDist_ends, Nat.choose_two_right] at h
    simpa using h

lemma Dset_nonempty (m : ℕ) : (Dset m).Nonempty :=
  ⟨vote m (wext m (fun _ => false)), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩


end OMA.P_oeis_a144686_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a144686_c2.main := by
  intro n
  match n with
  | 0 =>
      refine ⟨{1}, ⟨⟨1, Finset.mem_singleton_self _⟩, ?_, ?_, ?_⟩, by simp⟩
      · intro a
        exact a.elim0
      · intro π hπ π' hπ'
        rw [Finset.mem_singleton] at hπ hπ'
        rw [hπ, hπ']
      · have hprod : ({(1 : OMA.S_oeis_a144686_c2.Vote 0)}
              : Finset (OMA.S_oeis_a144686_c2.Vote 0)).product {1}
            = {((1 : OMA.S_oeis_a144686_c2.Vote 0), (1 : OMA.S_oeis_a144686_c2.Vote 0))} := by
          simp
        simp only [OMA.S_oeis_a144686_c2.domainDiam]
        rw [hprod, Finset.sup_singleton, OMA.P_oeis_a144686_c2.ktDist_self]
  | (m + 1) =>
      refine ⟨OMA.P_oeis_a144686_c2.Dset m,
        ⟨OMA.P_oeis_a144686_c2.Dset_nonempty m, ?_, ?_, ?_⟩, ?_⟩
      · exact OMA.P_oeis_a144686_c2.Dset_acyclic m
      · exact OMA.P_oeis_a144686_c2.Dset_connected m
      · simp only [OMA.S_oeis_a144686_c2.domainDiam]
        simpa using OMA.P_oeis_a144686_c2.Dset_diam m
      · simpa using OMA.P_oeis_a144686_c2.Dset_card m
