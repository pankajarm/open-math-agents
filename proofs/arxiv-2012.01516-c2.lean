import OMAStatements.S_arxiv_2012_01516_c2
import Mathlib

namespace MbfW
open OMA.S_arxiv_2012_01516_c2

lemma dep {n : ℕ} {S : Finset (Fin n)} {L : (Fin n → ℝ) → ℝ} (h : Expr S L) :
    ∀ z w : Fin n → ℝ, (∀ i ∈ S, z i = w i) → L z = L w := by
  induction h with
  | var i => intro z w h; exact h i (by simp)
  | add S T L M _ _ _ h1 h2 =>
    intro z w h
    simp only
    rw [h1 z w fun i hi => h i (by simp [hi]), h2 z w fun i hi => h i (by simp [hi])]
  | mul S T L M _ _ _ h1 h2 =>
    intro z w h
    simp only
    rw [h1 z w fun i hi => h i (by simp [hi]), h2 z w fun i hi => h i (by simp [hi])]

lemma nn {n : ℕ} {S : Finset (Fin n)} {L : (Fin n → ℝ) → ℝ} (h : Expr S L) :
    ∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i) → 0 ≤ L z := by
  induction h with
  | var i => intro z h; exact h i
  | add S T L M _ _ _ h1 h2 => intro z h; exact add_nonneg (h1 z h) (h2 z h)
  | mul S T L M _ _ _ h1 h2 => intro z h; exact mul_nonneg (h1 z h) (h2 z h)

lemma ne {n : ℕ} {S : Finset (Fin n)} {L : (Fin n → ℝ) → ℝ} (h : Expr S L) : S.Nonempty := by
  induction h with
  | var i => simp
  | add S T L M _ _ _ h1 h2 => exact h1.mono Finset.subset_union_left
  | mul S T L M _ _ _ h1 h2 => exact h1.mono Finset.subset_union_left

lemma single {n : ℕ} {S : Finset (Fin n)} {L : (Fin n → ℝ) → ℝ} (h : Expr S L) :
    S.card ≤ 1 → ∃ i, S = {i} ∧ ∀ z, L z = z i := by
  have aux : ∀ S T : Finset (Fin n), Disjoint S T → S.Nonempty → T.Nonempty → ¬ (S ∪ T).card ≤ 1 := by
    intro S T h a b
    rw [Finset.card_union_of_disjoint h]
    have := a.card_pos; have := b.card_pos; omega
  cases h with
  | var i => intro _; exact ⟨i, rfl, fun _ => rfl⟩
  | add S T L M h a b => intro h'; exact absurd h' (aux S T h (ne a) (ne b))
  | mul S T L M h a b => intro h'; exact absurd h' (aux S T h (ne a) (ne b))

/-- `L` prefers `j` to `i`. -/
def Pref {n : ℕ} (lo hi : Fin n → ℝ) (L : (Fin n → ℝ) → ℝ) (i j : Fin n) : Prop :=
  ∀ x : Fin n → Bool, x i = false → x j = false →
    L (enc lo hi (Function.update x i true)) ≤ L (enc lo hi (Function.update x j true))

lemma same {n : ℕ} (lo hi : Fin n → ℝ) {T : Finset (Fin n)} {M : (Fin n → ℝ) → ℝ} (h : Expr T M) (i j : Fin n)
    (hi' : i ∉ T) (hj : j ∉ T) (x : Fin n → Bool) :
    M (enc lo hi (Function.update x i true)) = M (enc lo hi (Function.update x j true)) := by
  apply dep h
  intro k hk
  have h1 : k ≠ i := by rintro rfl; exact hi' hk
  have h2 : k ≠ j := by rintro rfl; exact hj hk
  simp [enc, Function.update_of_ne h1, Function.update_of_ne h2]

lemma encnn {n : ℕ} {lo hi : Fin n → ℝ} (h : ∀ i, 0 ≤ lo i ∧ lo i < hi i) (x : Fin n → Bool) (i : Fin n) :
    0 ≤ enc lo hi x i := by
  unfold enc; split_ifs
  · exact (h i).1.trans (h i).2.le
  · exact (h i).1

lemma encT {n : ℕ} {lo hi : Fin n → ℝ} (x : Fin n → Bool) (i : Fin n) :
    enc lo hi (Function.update x i true) i = hi i := by simp [enc]

lemma encF {n : ℕ} {lo hi : Fin n → ℝ} (x : Fin n → Bool) {i j : Fin n} (h : i ≠ j) (hx : x i = false) :
    enc lo hi (Function.update x j true) i = lo i := by simp [enc, Function.update_of_ne h, hx]

lemma key {n : ℕ} (lo hi : Fin n → ℝ) (hl : ∀ i, 0 ≤ lo i ∧ lo i < hi i) {S : Finset (Fin n)} {L : (Fin n → ℝ) → ℝ}
    (h : Expr S L) : 2 ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ Pref lo hi L i j := by
  induction h with
  | var i => intro h; simp at h
  | add S T L M hd a b h1 h2 =>
    intro _
    rw [Finset.disjoint_left] at hd
    by_cases c1 : 2 ≤ S.card
    · obtain ⟨i, hi', j, hj, hij, hp⟩ := h1 c1
      refine ⟨i, by simp [hi'], j, by simp [hj], hij, fun x x1 x2 => ?_⟩
      have := same lo hi b i j (hd hi') (hd hj) x
      have := hp x x1 x2
      simp only; linarith
    by_cases c2 : 2 ≤ T.card
    · obtain ⟨i, hi', j, hj, hij, hp⟩ := h2 c2
      refine ⟨i, by simp [hi'], j, by simp [hj], hij, fun x x1 x2 => ?_⟩
      have := same lo hi a i j (fun h => hd h hi') (fun h => hd h hj) x
      have := hp x x1 x2
      simp only; linarith
    obtain ⟨i, rfl, hL⟩ := single a (by omega)
    obtain ⟨j, rfl, hM⟩ := single b (by omega)
    have hij : i ≠ j := by rintro rfl; exact hd (by simp) (by simp : i ∈ ({i} : Finset _))
    rcases le_total (hi i + lo j) (lo i + hi j) with c | c
    · refine ⟨i, by simp, j, by simp, hij, fun x x1 x2 => ?_⟩
      simp only [hL, hM, encT, encF x hij x1, encF x hij.symm x2]; exact c
    · refine ⟨j, by simp, i, by simp, hij.symm, fun x x1 x2 => ?_⟩
      simp only [hL, hM, encT, encF x hij x2, encF x hij.symm x1]; exact c
  | mul S T L M hd a b h1 h2 =>
    intro _
    rw [Finset.disjoint_left] at hd
    by_cases c1 : 2 ≤ S.card
    · obtain ⟨i, hi', j, hj, hij, hp⟩ := h1 c1
      refine ⟨i, by simp [hi'], j, by simp [hj], hij, fun x x1 x2 => ?_⟩
      simp only
      rw [same lo hi b i j (hd hi') (hd hj) x]
      exact mul_le_mul_of_nonneg_right (hp x x1 x2) (nn b _ (encnn hl _))
    by_cases c2 : 2 ≤ T.card
    · obtain ⟨i, hi', j, hj, hij, hp⟩ := h2 c2
      refine ⟨i, by simp [hi'], j, by simp [hj], hij, fun x x1 x2 => ?_⟩
      simp only
      rw [same lo hi a i j (fun h => hd h hi') (fun h => hd h hj) x]
      exact mul_le_mul_of_nonneg_left (hp x x1 x2) (nn a _ (encnn hl _))
    obtain ⟨i, rfl, hL⟩ := single a (by omega)
    obtain ⟨j, rfl, hM⟩ := single b (by omega)
    have hij : i ≠ j := by rintro rfl; exact hd (by simp) (by simp : i ∈ ({i} : Finset _))
    rcases le_total (hi i * lo j) (lo i * hi j) with c | c
    · refine ⟨i, by simp, j, by simp, hij, fun x x1 x2 => ?_⟩
      simp only [hL, hM, encT, encF x hij x1, encF x hij.symm x2]; exact c
    · refine ⟨j, by simp, i, by simp, hij.symm, fun x x1 x2 => ?_⟩
      simp only [hL, hM, encT, encF x hij x2, encF x hij.symm x1]; exact c

lemma nec (n k : ℕ) (f : Fin k → (Fin n → Bool) → Bool) (hn : 2 ≤ n) (h : AlgRealizable f) :
      ∃ i j, i ≠ j ∧ ∀ l x, x i = false → x j = false →
        f l (Function.update x i true) = true → f l (Function.update x j true) = true := by
  obtain ⟨lo, hi, hl, S, L, hE, t, ht⟩ := h
  have : ∃ i j, i ≠ j ∧ Pref lo hi L i j := by
    by_cases c : 2 ≤ S.card
    · obtain ⟨i, _, j, _, hij, hp⟩ := key lo hi hl hE c
      exact ⟨i, j, hij, hp⟩
    · obtain ⟨j, rfl, hL⟩ := single hE (by omega)
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      obtain ⟨i, hij⟩ := exists_ne j
      refine ⟨i, j, hij, fun x x1 x2 => ?_⟩
      rw [hL, hL, encT, encF x hij.symm x2]; exact (hl j).2.le
  obtain ⟨i, j, hij, hp⟩ := this
  refine ⟨i, j, hij, fun l x x1 x2 h => ?_⟩
  rw [ht] at h ⊢
  exact h.trans_le (hp x x1 x2)

lemma monoW (c : ℕ) (w : Fin 7 → ℕ) : Monotone fun x : Fin 7 → Bool => decide (c ≤ ∑ i, if x i then w i else 0) := by
  intro x y h
  have : (∑ i, if x i then w i else 0) ≤ ∑ i, if y i then w i else 0 := by
    apply Finset.sum_le_sum
    intro i _
    have := Bool.le_iff_imp.1 (h i)
    cases hx : x i <;> cases hy : y i <;> simp_all
  by_cases c1 : c ≤ ∑ i, if x i then w i else 0
  · simp [c1, c1.trans this]
  · simp [c1]

lemma imp : ∀ x : Fin 7 → Bool, fEx x = true → gEx x = true := by
  decide +kernel

lemma sumR (c : ℕ) (w : Fin 7 → ℕ) (hw : ∀ i, 0 < w i) :
    SumRealizable ![fun x : Fin 7 → Bool => decide (c + 1 ≤ ∑ i, if x i then w i else 0)] := by
  refine ⟨fun _ => 0, fun i => w i, fun i => ⟨le_rfl, Nat.cast_pos.2 (hw i)⟩, fun _ => c, fun l x => ?_⟩
  have : ∑ i, enc (fun _ => 0) (fun i => (w i : ℝ)) x i = ((∑ i, if x i then w i else 0 : ℕ) : ℝ) := by
    push_cast [enc]; rfl
  simp only [this, Matrix.cons_val_fin_one, decide_eq_true_eq, Nat.cast_lt]
  omega

lemma fx : ∀ i j : Fin 7, i < j → ∃ m : Fin 128, Nat.testBit m i = false ∧ Nat.testBit m j = false ∧
    fEx (Function.update (fun k => Nat.testBit m k) i true) = true ∧
    fEx (Function.update (fun k => Nat.testBit m k) j true) = false := by decide +kernel

lemma gx : ∀ i j : Fin 7, j < i → ∃ m : Fin 128, Nat.testBit m i = false ∧ Nat.testBit m j = false ∧
    gEx (Function.update (fun k => Nat.testBit m k) i true) = true ∧
    gEx (Function.update (fun k => Nat.testBit m k) j true) = false := by decide +kernel

lemma kr : KRealizable ![fEx, gEx] := by
  refine ⟨fun x => 1 + (if fEx x then 1 else 0) + (if gEx x then 1 else 0), ?_, ?_, ![2, 1], ?_⟩
  · intro x y h
    have h1 := monoW 28 (fun i => 10 - (i : ℕ)) h
    have h2 := monoW 21 (fun i => 4 + (i : ℕ)) h
    have h1 : fEx x = true → fEx y = true := Bool.le_iff_imp.1 h1
    have h2 : gEx x = true → gEx y = true := Bool.le_iff_imp.1 h2
    dsimp only
    cases hx : fEx x <;> cases hy : fEx y <;> cases hx' : gEx x <;> cases hy' : gEx y <;> simp_all <;> norm_num
  · intro x
    dsimp only
    split_ifs <;> norm_num
  · intro l x
    have := imp x
    fin_cases l
    · cases hx : fEx x <;> cases hx' : gEx x <;> simp_all <;> norm_num
    · cases hx : fEx x <;> cases hx' : gEx x <;> simp_all <;> norm_num

end MbfW

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_01516_c2.main := by
  refine ⟨MbfW.nec, MbfW.monoW 28 _, MbfW.monoW 21 _, MbfW.imp, MbfW.kr,
    MbfW.sumR 27 (fun i => 10 - (i : ℕ)) (fun i => by have := i.2; omega),
    MbfW.sumR 20 (fun i => 4 + (i : ℕ)) (fun i => by omega), fun h => ?_⟩
  obtain ⟨i, j, hij, hp⟩ := MbfW.nec 7 2 _ (by norm_num) h
  rcases lt_or_gt_of_ne hij with c | c
  · obtain ⟨m, a, b, h1, h2⟩ := MbfW.fx i j c
    have := hp 0 _ a b h1
    exact absurd (this.symm.trans h2) (by simp)
  · obtain ⟨m, a, b, h1, h2⟩ := MbfW.gx i j c
    have := hp 1 _ a b h1
    exact absurd (this.symm.trans h2) (by simp)
