import OMAStatements.S_mo_273536
import Mathlib

namespace OMA.W267_273536
open OMA.S_mo_273536 Finset

def restr {n : ℕ} (s : Finset (Fin n)) (x : Col n) : Col n := fun i => if i ∈ s then x i else 0

theorem bf_restr {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (x y : Col n) :
    blockForm G s t x y = blockForm G univ univ (restr s x) (restr t y) := by
  unfold blockForm restr
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => i ∈ s)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := Finset.filter _ _) (fun i hi => by
    simp only [Finset.mem_filter] at hi
    simp [hi.2])]
  rw [add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => j ∈ t)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := Finset.filter _ _) (fun j hj => by
    simp only [Finset.mem_filter] at hj
    simp [hj.2])]
  rw [add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  simp [hi, hj]

theorem bf_zero_left {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (y : Col n) :
    blockForm G s t 0 y = 0 := by simp [blockForm]

theorem bf_zero_right {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (x : Col n) :
    blockForm G s t x 0 = 0 := by simp [blockForm]

theorem bf_smul {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (x y : Col n) (k m : ℝ) :
    blockForm G s t (fun i => k * x i) (fun j => m * y j) = k * m * blockForm G s t x y := by
  unfold blockForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  ring

theorem bf_congr {n : ℕ} (G : Gram n) (s t : Finset (Fin n)) (x y x' y' : Col n)
    (hx : ∀ i ∈ s, x i = x' i) (hy : ∀ j ∈ t, y j = y' j) :
    blockForm G s t x y = blockForm G s t x' y' := by
  unfold blockForm
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  rw [hx i hi, hy j hj]

theorem part1 : ∀ {n : ℕ} (G : Gram n) (r : ℝ), (∃ s, reaches G s r) ↔
      ∃ x y : Col n, (∀ i, x i * y i = 0) ∧
        0 < blockForm G univ univ x x ∧ 0 < blockForm G univ univ y y ∧
        r * (blockForm G univ univ x x * blockForm G univ univ y y) ≤ (blockForm G univ univ x y)^2 := by
  intro n G r
  constructor
  · rintro ⟨s, x, y, h1, h2, h3⟩
    refine ⟨restr s x, restr sᶜ y, ?_, ?_, ?_, ?_⟩
    · intro i; unfold restr; by_cases hi : i ∈ s <;> simp [hi]
    · rwa [← bf_restr]
    · rwa [← bf_restr]
    · rwa [← bf_restr, ← bf_restr, ← bf_restr]
  · rintro ⟨x, y, h0, h1, h2, h3⟩
    refine ⟨univ.filter (fun i => x i ≠ 0), x, y, ?_⟩
    have ex : restr (univ.filter (fun i => x i ≠ 0)) x = x := by
      funext i; unfold restr; by_cases hi : x i = 0 <;> simp [hi]
    have ey : restr (univ.filter (fun i => x i ≠ 0))ᶜ y = y := by
      funext i; unfold restr
      by_cases hi : x i = 0
      · simp [hi]
      · have : y i = 0 := by
          rcases mul_eq_zero.mp (h0 i) with h | h
          · exact absurd h hi
          · exact h
        simp [hi, this]
    rw [bf_restr, bf_restr G _ _ y, bf_restr G _ _ x y, ex, ey]
    exact ⟨h1, h2, h3⟩

theorem part2 : ∀ {n : ℕ} (G : Gram n), (∀ z : Col n, z ≠ 0 → 0 < blockForm G univ univ z z) →
      ∀ (s : Finset (Fin n)) (t : ℝ), 0 < t →
        (reaches G s (t^2) ↔ ∃ z : Col n, z ≠ 0 ∧ pencil G s t z ≤ 0) := by
  intro n G hpd s t ht
  constructor
  · rintro ⟨x, y, ha, hc, hB⟩
    set a := blockForm G s s x x
    set c := blockForm G sᶜ sᶜ y y
    set B := blockForm G s sᶜ x y
    let z : Col n := fun i => if i ∈ s then (t*c) * x i else (-B) * y i
    have zs : ∀ i ∈ s, z i = (fun i => (t*c) * x i) i := by intro i hi; simp [z, hi]
    have zc : ∀ i ∈ sᶜ, z i = (fun i => (-B) * y i) i := by
      intro i hi; simp only [Finset.mem_compl] at hi; simp [z, hi]
    have e1 : blockForm G s s z z = (t*c)*(t*c)*a := by
      rw [bf_congr G s s z z _ _ zs zs, bf_smul]
    have e2 : blockForm G sᶜ sᶜ z z = (-B)*(-B)*c := by
      rw [bf_congr G sᶜ sᶜ z z _ _ zc zc, bf_smul]
    have e3 : blockForm G s sᶜ z z = (t*c)*(-B)*B := by
      rw [bf_congr G s sᶜ z z _ _ zs zc, bf_smul]
    refine ⟨z, ?_, ?_⟩
    · intro hz
      have : blockForm G s s z z = 0 := by rw [hz]; exact bf_zero_left _ _ _ _
      rw [e1] at this
      have : 0 < (t*c)*(t*c)*a := by positivity
      linarith
    · unfold pencil
      rw [e1, e2, e3]
      have : t * c * (t^2 * (a * c) - B^2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      nlinarith [this]
  · rintro ⟨z, hz, hp⟩
    unfold pencil at hp
    have hnn : ∀ u : Finset (Fin n), 0 ≤ blockForm G u u z z := by
      intro u
      rw [bf_restr]
      by_cases h : restr u z = 0
      · rw [h, bf_zero_left]
      · exact (hpd _ h).le
    have hsplit : ∀ i, z i = restr s z i + restr sᶜ z i := by
      intro i; unfold restr; by_cases hi : i ∈ s <;> simp [hi]
    have hs : restr s z ≠ 0 := by
      intro h
      have hc : restr sᶜ z ≠ 0 := by
        intro h'; apply hz; funext i; rw [hsplit i, h, h']; simp
      have h1 : blockForm G s s z z = 0 := by rw [bf_restr, h, bf_zero_left]
      have h2 : blockForm G s sᶜ z z = 0 := by rw [bf_restr, h, bf_zero_left]
      have h3 := hpd _ hc
      rw [← bf_restr] at h3
      rw [h1, h2] at hp
      nlinarith
    have hc : restr sᶜ z ≠ 0 := by
      intro h
      have h1 : blockForm G sᶜ sᶜ z z = 0 := by rw [bf_restr, h, bf_zero_left]
      have h2 : blockForm G s sᶜ z z = 0 := by rw [bf_restr, h, bf_zero_right]
      have h3 := hpd _ hs
      rw [← bf_restr] at h3
      rw [h1, h2] at hp
      nlinarith
    have ha := hpd _ hs
    have hc' := hpd _ hc
    rw [← bf_restr] at ha hc'
    refine ⟨z, z, ha, hc', ?_⟩
    set a := blockForm G s s z z
    set c := blockForm G sᶜ sᶜ z z
    set B := blockForm G s sᶜ z z
    have hB : t * (a + c) ≤ -2 * B := by linarith
    have h0 : 0 ≤ t * (a + c) := by positivity
    have hsq : (t * (a + c))^2 ≤ (2 * B)^2 := by nlinarith
    nlinarith [sq_nonneg (a - c), sq_nonneg t]

theorem sumTable_iff {n : ℕ} (w : Fin n → ℕ) (a : ℕ) : ∀ l : List (Fin n), l.Nodup →
    (a ∈ sumTable w l ↔ ∃ s : Finset (Fin n), s ⊆ l.toFinset ∧ mass w s = a) := by
  intro l
  induction l generalizing a with
  | nil =>
    intro _
    simp only [sumTable, Finset.mem_singleton, List.toFinset_nil, Finset.subset_empty]
    constructor
    · rintro rfl; exact ⟨∅, rfl, by simp [mass]⟩
    · rintro ⟨s, rfl, h⟩; rw [← h]; simp [mass]
  | cons i is ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    simp only [sumTable, Finset.mem_union, Finset.mem_image, List.toFinset_cons]
    constructor
    · rintro (h | ⟨b, hb, rfl⟩)
      · obtain ⟨s, hs, hm⟩ := (ih a hnd.2).mp h
        exact ⟨s, hs.trans (Finset.subset_insert _ _), hm⟩
      · obtain ⟨s, hs, hm⟩ := (ih b hnd.2).mp hb
        have hi : i ∉ s := fun h => hnd.1 (List.mem_toFinset.mp (hs h))
        refine ⟨insert i s, Finset.insert_subset_insert _ hs, ?_⟩
        unfold mass at hm ⊢
        rw [Finset.sum_insert hi, hm]
    · rintro ⟨s, hs, rfl⟩
      by_cases hi : i ∈ s
      · right
        refine ⟨mass w (s.erase i), (ih _ hnd.2).mpr ⟨s.erase i, ?_, rfl⟩, ?_⟩
        · intro j hj
          have := hs (Finset.mem_of_mem_erase hj)
          rcases Finset.mem_insert.mp this with h | h
          · exact absurd h (Finset.ne_of_mem_erase hj)
          · exact h
        · unfold mass; rw [Finset.add_sum_erase _ _ hi]
      · left
        refine (ih _ hnd.2).mpr ⟨s, ?_, rfl⟩
        intro j hj
        rcases Finset.mem_insert.mp (hs hj) with h | h
        · subst h; exact absurd hj hi
        · exact h

theorem part4 : ∀ {n : ℕ} (w : Fin n → ℕ) (a : ℕ), a ∈ totals w ↔ ∃ s : Finset (Fin n), mass w s = a := by
  intro n w a
  unfold totals
  rw [sumTable_iff w a _ (List.nodup_finRange n)]
  constructor
  · rintro ⟨s, -, h⟩; exact ⟨s, h⟩
  · rintro ⟨s, h⟩; exact ⟨s, by intro i _; simp, h⟩

end OMA.W267_273536

namespace OMA.W267_273536
open OMA.S_mo_273536 Finset

theorem sd_sum : ∀ (L w : ℕ), w < 4^L →
    ∑ k : Fin L, ∑ r : Fin 3, (squareDigit L w k r)^2 = w := by
  intro L
  induction L with
  | zero => intro w hw; simp at hw; simp [hw]
  | succ L ih =>
    intro w hw
    rw [Fin.sum_univ_succ]
    simp only [squareDigit, Fin.cases_zero, Fin.cases_succ]
    have h2 : ∑ k : Fin L, ∑ r : Fin 3, (2 * squareDigit L (w/4) k r)^2
        = 4 * ∑ k : Fin L, ∑ r : Fin 3, (squareDigit L (w/4) k r)^2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
      ring
    rw [h2, ih (w/4) (by rw [pow_succ] at hw; omega)]
    have hm : w % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rw [Fin.sum_univ_three]
    have key : ∀ m : ℕ, m < 4 →
        ((if (0:Fin 3).val < m then 1 else 0)^2 + (if (1:Fin 3).val < m then 1 else 0)^2
          + (if (2:Fin 3).val < m then 1 else 0)^2 : ℕ) = m := by
      intro m hm
      interval_cases m <;> simp
    rw [key _ hm]
    omega

theorem gram_eq {n L : ℕ} (w : Fin n → ℕ) (hw : ∀ i, w i < 4^L) (i j : Fin n) :
    inputGram (design w L) i j = 2 * ((if i = j then (w i:ℝ) else 0) + (w i:ℝ) * w j) := by
  unfold inputGram design integerEntry
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false, Int.cast_neg, neg_mul_neg]
  rw [← two_mul]
  congr 1
  rw [Fintype.sum_option]
  simp only [unsignedEntry, Int.cast_natCast]
  rw [add_comm]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [Int.cast_ite, Int.cast_natCast, Int.cast_zero, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    rw [Finset.sum_eq_single i]
    · simp only [if_true]
      have := sd_sum L (w i) (hw i)
      have h' : ((w i : ℕ) : ℝ) = ((∑ k : Fin L, ∑ r : Fin 3, (squareDigit L (w i) k r)^2 : ℕ) : ℝ) := by
        rw [this]
      rw [h']
      push_cast
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro r _
      ring
    · intro b _ hb; simp [hb]
    · simp
  · simp only [hij, if_false]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b = i
    · subst hb; simp [hij]
    · simp [hb]

end OMA.W267_273536

namespace OMA.W267_273536
open OMA.S_mo_273536 Finset

theorem bf_gram {n L : ℕ} (w : Fin n → ℕ) (hw : ∀ i, w i < 4^L) (s t : Finset (Fin n)) (x y : Col n) :
    blockForm (inputGram (design w L)) s t x y =
      2 * (∑ i ∈ s, if i ∈ t then (w i:ℝ) * x i * y i else 0)
        + 2 * ((∑ i ∈ s, (w i:ℝ) * x i) * (∑ j ∈ t, (w j:ℝ) * y j)) := by
  unfold blockForm
  simp only [gram_eq w hw]
  have h : ∀ i j, x i * (2 * ((if i = j then (w i:ℝ) else 0) + (w i:ℝ) * w j)) * y j
      = 2 * (if i = j then (w i:ℝ) * x i * y j else 0) + 2 * (((w i:ℝ) * x i) * ((w j:ℝ) * y j)) := by
    intro i j; split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_mul]

theorem cs {n : ℕ} (w : Fin n → ℕ) (u : Finset (Fin n)) (x : Col n) :
    (∑ i ∈ u, (w i:ℝ) * x i)^2 ≤ (∑ i ∈ u, (w i:ℝ)) * (∑ i ∈ u, (w i:ℝ) * x i^2) :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul u (fun i _ => by positivity)
    (fun i _ => by positivity) (fun i _ => by ring_nf; rfl)

theorem Q_eq {n L : ℕ} (w : Fin n → ℕ) (hw : ∀ i, w i < 4^L) (s : Finset (Fin n)) (x : Col n) :
    blockForm (inputGram (design w L)) s s x x =
      2 * (∑ i ∈ s, (w i:ℝ) * x i^2) + 2 * (∑ i ∈ s, (w i:ℝ) * x i)^2 := by
  rw [bf_gram w hw]
  congr 2
  · apply Finset.sum_congr rfl; intro i hi; simp [hi]; ring
  · ring

theorem B_eq {n L : ℕ} (w : Fin n → ℕ) (hw : ∀ i, w i < 4^L) (s : Finset (Fin n)) (x y : Col n) :
    blockForm (inputGram (design w L)) s sᶜ x y =
      2 * ((∑ i ∈ s, (w i:ℝ) * x i) * (∑ j ∈ sᶜ, (w j:ℝ) * y j)) := by
  rw [bf_gram w hw]
  have : (∑ i ∈ s, if i ∈ sᶜ then (w i:ℝ) * x i * y i else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i hi; simp [hi]
  rw [this]; ring

theorem mass_cast {n : ℕ} (w : Fin n → ℕ) (s : Finset (Fin n)) :
    ((mass w s : ℕ) : ℝ) = ∑ i ∈ s, (w i:ℝ) := by
  unfold mass; push_cast; rfl

theorem mass_pos {n : ℕ} (w : Fin n → ℕ) (hpos : ∀ i, 0 < w i) (s : Finset (Fin n))
    (hs : s.Nonempty) : (0:ℝ) < ∑ i ∈ s, (w i:ℝ) := by
  apply Finset.sum_pos _ hs
  intro i _; exact_mod_cast hpos i

theorem ratio_le (S P a : ℝ) (hP : 0 < P + S^2) (ha : 0 ≤ a) (hcs : S^2 ≤ a * P) :
    S^2 / (P + S^2) ≤ a / (1 + a) := by
  rw [div_le_div_iff₀ hP (by linarith)]
  nlinarith

theorem reach_iff {n L : ℕ} (w : Fin n → ℕ) (hw : ∀ i, w i < 4^L) (hpos : ∀ i, 0 < w i)
    (s : Finset (Fin n)) (hs : s.Nonempty) (hc : sᶜ.Nonempty) (r : ℝ) :
    reaches (inputGram (design w L)) s r ↔ r ≤ splitScore (mass w s) (mass w sᶜ) := by
  unfold reaches splitScore
  rw [mass_cast, mass_cast]
  have ha := mass_pos w hpos s hs
  have hb := mass_pos w hpos sᶜ hc
  set a := ∑ i ∈ s, (w i:ℝ)
  set b := ∑ i ∈ sᶜ, (w i:ℝ)
  constructor
  · rintro ⟨x, y, h1, h2, h3⟩
    rw [Q_eq w hw] at h1 h3
    rw [Q_eq w hw] at h2 h3
    rw [B_eq w hw] at h3
    set S := ∑ i ∈ s, (w i:ℝ) * x i
    set P := ∑ i ∈ s, (w i:ℝ) * x i^2
    set S' := ∑ j ∈ sᶜ, (w j:ℝ) * y j
    set P' := ∑ i ∈ sᶜ, (w i:ℝ) * y i^2
    have c1 : S^2 ≤ a * P := cs w s x
    have c2 : S'^2 ≤ b * P' := cs w sᶜ y
    have hP : 0 < P + S^2 := by linarith
    have hP' : 0 < P' + S'^2 := by linarith
    have e1 : r ≤ (S^2 / (P + S^2)) * (S'^2 / (P' + S'^2)) := by
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      nlinarith
    have e2 := ratio_le S P a hP ha.le c1
    have e3 := ratio_le S' P' b hP' hb.le c2
    calc r ≤ (S^2 / (P + S^2)) * (S'^2 / (P' + S'^2)) := e1
      _ ≤ (a / (1 + a)) * (b / (1 + b)) :=
          mul_le_mul e2 e3 (by positivity) (by positivity)
      _ = a * b / ((1 + a) * (1 + b)) := by rw [div_mul_div_comm]
  · intro hr
    refine ⟨fun _ => 1, fun _ => 1, ?_, ?_, ?_⟩
    · rw [Q_eq w hw]; simp only [one_pow, mul_one]; positivity
    · rw [Q_eq w hw]; simp only [one_pow, mul_one]; positivity
    · rw [Q_eq w hw, Q_eq w hw, B_eq w hw]
      simp only [one_pow, mul_one]
      change r * ((2 * a + 2 * a ^ 2) * (2 * b + 2 * b ^ 2)) ≤ (2 * (a * b)) ^ 2
      rw [le_div_iff₀ (by positivity)] at hr
      have h4 : 0 ≤ 4 * a * b := by positivity
      have := mul_le_mul_of_nonneg_left hr h4
      calc r * ((2 * a + 2 * a ^ 2) * (2 * b + 2 * b ^ 2))
          = 4 * a * b * (r * ((1 + a) * (1 + b))) := by ring
        _ ≤ 4 * a * b * (a * b) := this
        _ = (2 * (a * b)) ^ 2 := by ring

theorem not_reach_empty {n : ℕ} (G : Gram n) (r : ℝ) : ¬ reaches G ∅ r := by
  rintro ⟨x, y, h1, -, -⟩; simp [blockForm] at h1

theorem not_reach_univ {n : ℕ} (G : Gram n) (r : ℝ) : ¬ reaches G univ r := by
  rintro ⟨x, y, -, h2, -⟩; simp [blockForm] at h2

theorem mass_split {n : ℕ} (w : Fin n → ℕ) (s : Finset (Fin n)) :
    mass w s + mass w sᶜ = mass w univ := by
  unfold mass; exact Finset.sum_add_sum_compl s w

theorem thresh_iff {n L : ℕ} (w : Fin n → ℕ) (hw : ∀ i, w i < 4^L) (hpos : ∀ i, 0 < w i)
    (s : Finset (Fin n)) :
    reaches (inputGram (design w L)) s (partitionThreshold w) ↔
        s.Nonempty ∧ sᶜ.Nonempty ∧ mass w s = mass w sᶜ := by
  by_cases hs : s.Nonempty
  · by_cases hc : sᶜ.Nonempty
    · rw [reach_iff w hw hpos s hs hc]
      unfold partitionThreshold splitScore
      rw [← mass_split w s]
      push_cast
      have ha := mass_pos w hpos s hs
      have hb := mass_pos w hpos sᶜ hc
      rw [← mass_cast] at ha hb
      set a : ℝ := (mass w s : ℝ)
      set b : ℝ := (mass w sᶜ : ℝ)
      simp only [hs, hc, true_and]
      constructor
      · intro h
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at h
        have : (a - b)^2 * (1 + a + b) ≤ 0 := by nlinarith
        have h2 : (a - b)^2 = 0 := by
          by_contra hne
          have : 0 < (a - b)^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
          nlinarith
        have : a = b := by nlinarith
        exact Nat.cast_injective (R := ℝ) this
      · intro h
        have : a = b := by simp only [a, b]; exact_mod_cast h
        rw [← this]
        apply le_of_eq
        field_simp
        ring
    · have : sᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hc
      have : s = univ := by simpa using this
      subst this
      simp only [hc, false_and, and_false, iff_false]
      exact not_reach_univ _ _
  · have : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst this
    simp only [hs, false_and, iff_false]
    exact not_reach_empty _ _

theorem part3 : ∀ {n L : ℕ} (w : Fin n → ℕ), (∀ i, 0 < w i) → (∀ i, w i < 4^L) →
      centered (design w L) ∧ nonsingularData (design w L) ∧
      Fintype.card (Row n L) = 2*(1+n*(L*3)) ∧
      (∀ s : Finset (Fin n), s.Nonempty → sᶜ.Nonempty → ∀ r : ℝ,
        reaches (inputGram (design w L)) s r ↔ r ≤ splitScore (mass w s) (mass w sᶜ)) ∧
      (∀ s : Finset (Fin n), reaches (inputGram (design w L)) s (partitionThreshold w) ↔
        s.Nonempty ∧ sᶜ.Nonempty ∧ mass w s = mass w sᶜ) ∧
      (0 < mass w univ → ((∃ s, reaches (inputGram (design w L)) s (partitionThreshold w)) ↔
        mass w univ % 2 = 0 ∧ mass w univ / 2 ∈ totals w)) := by
  intro n L w hpos hw
  refine ⟨?_, ?_, ?_, fun s hs hc r => reach_iff w hw hpos s hs hc r, thresh_iff w hw hpos, ?_⟩
  · intro i
    unfold design integerEntry
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp
  · intro x hx
    rw [Q_eq w hw]
    have : ∃ i, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    obtain ⟨i, hi⟩ := this
    have h1 : 0 < ∑ j ∈ univ, (w j:ℝ) * x j^2 := by
      apply Finset.sum_pos' (fun j _ => by positivity)
      refine ⟨i, Finset.mem_univ _, ?_⟩
      have : (0:ℝ) < w i := by exact_mod_cast hpos i
      positivity
    positivity
  · simp [Fintype.card_prod, Fintype.card_option]; ring
  · intro hM
    simp only [thresh_iff w hw hpos, part4]
    constructor
    · rintro ⟨s, hs, hc, he⟩
      have := mass_split w s
      exact ⟨by omega, s, by omega⟩
    · rintro ⟨h2, s, hs⟩
      have := mass_split w s
      refine ⟨s, ?_, ?_, by omega⟩
      · rw [Finset.nonempty_iff_ne_empty]; rintro rfl
        have h0 : mass w ∅ = 0 := by simp [mass]
        omega
      · rw [Finset.nonempty_iff_ne_empty]; intro h; rw [h] at this
        have h0 : mass w ∅ = 0 := by simp [mass]
        omega

theorem sol : type_of% @OMA.S_mo_273536.main :=
  ⟨part1, part2, part3, part4⟩

end OMA.W267_273536

theorem OMA.solution : type_of% @OMA.S_mo_273536.main := OMA.W267_273536.sol
