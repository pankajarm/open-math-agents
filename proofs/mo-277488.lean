import OMAStatements.S_mo_277488
import Mathlib

namespace W231b

open OMA.S_mo_277488

def phi {N : ℕ} (E : Finset (Fin N × Fin N)) (g : Equiv.Perm (Fin N)) : ℕ :=
  (E.filter (fun p => g⁻¹ p.2 < g⁻¹ p.1)).card

def allLT (N : ℕ) : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => p.1 < p.2)

lemma swap_lt {n : ℕ} (k : Fin n) (p q : Fin (n + 1)) (h : ¬ (p = k.castSucc ∧ q = k.succ))
    (hlt : Equiv.swap k.castSucc k.succ q < Equiv.swap k.castSucc k.succ p) : q < p := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at hlt
  have hk1 : (k.castSucc : Fin (n + 1)).val = k.val := Fin.val_castSucc k
  have hk2 : (k.succ : Fin (n + 1)).val = k.val + 1 := Fin.val_succ k
  simp only [Fin.ext_iff, Fin.lt_def, hk1, hk2] at h hlt ⊢
  split_ifs at hlt <;> simp only [hk1, hk2] at * <;> omega

lemma filt_sub {n : ℕ} (E : Finset (Fin (n + 1) × Fin (n + 1))) (g : Permutation n) (k : Fin n) :
    E.filter (fun p => (g * adjacentSwap k)⁻¹ p.2 < (g * adjacentSwap k)⁻¹ p.1) ⊆
      insert (g k.castSucc, g k.succ) (E.filter (fun p => g⁻¹ p.2 < g⁻¹ p.1)) := by
  intro x hx
  simp only [Finset.mem_filter] at hx
  rw [Finset.mem_insert, Finset.mem_filter]
  by_cases h : g⁻¹ x.1 = k.castSucc ∧ g⁻¹ x.2 = k.succ
  · left
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext ?_ ?_
    · rw [← h1]; simp
    · rw [← h2]; simp
  · right
    refine ⟨hx.1, swap_lt k _ _ h ?_⟩
    have := hx.2
    simpa [adjacentSwap, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.swap_inv] using this

lemma phi_step {n : ℕ} (E : Finset (Fin (n + 1) × Fin (n + 1))) (g : Permutation n) (k : Fin n) :
    phi E (g * adjacentSwap k) ≤ phi E g + 1 :=
  (Finset.card_le_card (filt_sub E g k)).trans (Finset.card_insert_le _ _)

lemma phi_adj {n : ℕ} (E : Finset (Fin (n + 1) × Fin (n + 1))) {p q : Permutation n}
    (h : (graph n).Adj p q) : phi E q ≤ phi E p + 1 := by
  obtain ⟨-, i, h | h⟩ := h
  · rw [h]; exact phi_step E p i
  · have : q = p * adjacentSwap i := by
      rw [h, mul_assoc]; simp [adjacentSwap]
    rw [this]; exact phi_step E p i

lemma phi_path {n : ℕ} (E : Finset (Fin (n + 1) × Fin (n + 1))) (f : ℕ → Permutation n) (L : ℕ)
    (hf : ∀ j < L, (graph n).Adj (f j) (f (j + 1))) :
    ∀ j i, i ≤ j → j ≤ L → phi E (f j) ≤ phi E (f i) + (j - i) := by
  intro j
  induction j with
  | zero => intro i hi _; have : i = 0 := by omega
            subst this; simp
  | succ j ih =>
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with h | h
    · subst h; simp
    · have h1 := ih i (by omega) (by omega)
      have h2 := phi_adj E (hf j (by omega))
      omega

lemma phi_walk {n : ℕ} (E : Finset (Fin (n + 1) × Fin (n + 1))) {p q : Permutation n}
    (w : (graph n).Walk p q) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ w.length) :
    phi E (w.getVert j) ≤ phi E (w.getVert i) + (j - i) :=
  phi_path E w.getVert w.length (fun _ hj => w.adj_getVert_succ hj) j i hij hj

lemma descent {n : ℕ} (g : Permutation n) (hg : g ≠ 1) : ∃ k : Fin n, g k.succ < g k.castSucc := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have hm : StrictMono g := by
    rw [Fin.strictMono_iff_lt_succ]
    intro k
    refine lt_of_le_of_ne (hcon k) (fun h => ?_)
    have := g.injective h
    have := congrArg Fin.val this
    simp at this
  apply hg
  ext x
  have h1 := Subsingleton.elim (StrictMono.orderIsoOfSurjective g hm g.surjective) (OrderIso.refl _)
  have h2 := congrArg (fun e => e x) h1
  have h3 : g x = x := by simpa using h2
  simp [h3]

lemma inv_lt {n : ℕ} (g : Permutation n) (k : Fin n) (hk : g k.succ < g k.castSucc) :
    phi (allLT (n + 1)) (g * adjacentSwap k) < phi (allLT (n + 1)) g := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(g k.succ, g k.castSucc), ?_, ?_⟩
    · simp [allLT, hk]
    · simp [allLT, adjacentSwap, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact fun _ => le_of_lt Fin.castSucc_lt_succ
  · intro x hx
    have := filt_sub (allLT (n + 1)) g k hx
    rw [Finset.mem_insert] at this
    rcases this with h | h
    · exfalso
      simp only [Finset.mem_filter, allLT, Finset.mem_univ, true_and] at hx
      rw [h] at hx
      exact absurd hx.1 (not_lt.2 hk.le)
    · exact h

lemma upper {n : ℕ} : ∀ c : ℕ, ∀ g : Permutation n, phi (allLT (n + 1)) g ≤ c →
    ∀ p : Permutation n, ∃ w : (graph n).Walk p (p * g), w.length ≤ phi (allLT (n + 1)) g := by
  intro c
  induction c with
  | zero =>
    intro g hg p
    by_cases h1 : g = 1
    · subst h1
      exact ⟨SimpleGraph.Walk.nil.copy rfl (mul_one p).symm, by simp⟩
    · obtain ⟨k, hk⟩ := descent g h1
      have := inv_lt g k hk
      omega
  | succ c ih =>
    intro g hg p
    by_cases h1 : g = 1
    · subst h1
      exact ⟨SimpleGraph.Walk.nil.copy rfl (mul_one p).symm, by simp⟩
    · obtain ⟨k, hk⟩ := descent g h1
      have hlt := inv_lt g k hk
      obtain ⟨w, hw⟩ := ih (g * adjacentSwap k) (by omega) p
      have hne : p * (g * adjacentSwap k) ≠ p * (g * adjacentSwap k) * adjacentSwap k := by
        intro h
        have h2 := congrArg (fun e => e k.castSucc) (mul_left_cancel (a := p * (g * adjacentSwap k))
          (h.symm.trans (mul_one _).symm))
        simp [adjacentSwap, Equiv.swap_apply_left] at h2
        exact absurd (congrArg Fin.val h2) (by simp)
      have hadj : (graph n).Adj (p * (g * adjacentSwap k)) (p * (g * adjacentSwap k) * adjacentSwap k) :=
        ⟨hne, k, Or.inl rfl⟩
      have heq : p * (g * adjacentSwap k) * adjacentSwap k = p * g := by
        simp [mul_assoc, adjacentSwap]
      refine ⟨(w.concat hadj).copy rfl heq, ?_⟩
      simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_concat]
      omega

lemma walk_exists {n : ℕ} (p q : Permutation n) :
    ∃ w : (graph n).Walk p q, w.length ≤ phi (allLT (n + 1)) (p⁻¹ * q) := by
  obtain ⟨w, hw⟩ := upper _ (p⁻¹ * q) le_rfl p
  exact ⟨w.copy rfl (by simp), by simpa using hw⟩

lemma phi_dist {n : ℕ} (E : Finset (Fin (n + 1) × Fin (n + 1))) (p q : Permutation n) :
    phi E q ≤ phi E p + (graph n).dist p q := by
  obtain ⟨w, -⟩ := walk_exists p q
  obtain ⟨w', hw'⟩ := (SimpleGraph.Walk.reachable w).exists_walk_length_eq_dist
  have := phi_walk E w' 0 w'.length (Nat.zero_le _) le_rfl
  simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] at this
  omega

lemma phi_eq_card {N : ℕ} (E : Finset (Fin N × Fin N)) (g : Equiv.Perm (Fin N))
    (h : ∀ p ∈ E, g⁻¹ p.2 < g⁻¹ p.1) : phi E g = E.card := by
  unfold phi; rw [Finset.filter_true_of_mem h]

lemma phi_eq_zero {N : ℕ} (E : Finset (Fin N × Fin N)) (g : Equiv.Perm (Fin N))
    (h : ∀ p ∈ E, ¬ g⁻¹ p.2 < g⁻¹ p.1) : phi E g = 0 := by
  unfold phi; rw [Finset.filter_false_of_mem h]; rfl

lemma inv_le {N : ℕ} (E : Finset (Fin N × Fin N)) (g : Equiv.Perm (Fin N))
    (h : ∀ p ∈ allLT N, g⁻¹ p.2 < g⁻¹ p.1 → p ∈ E) : phi (allLT N) g ≤ E.card := by
  apply Finset.card_le_card
  intro p hp
  rw [Finset.mem_filter] at hp
  exact h p hp.1 hp.2

lemma phi_union {N : ℕ} (E F : Finset (Fin N × Fin N)) (hd : Disjoint E F) (g : Equiv.Perm (Fin N)) :
    phi (E ∪ F) g = phi E g + phi F g := by
  unfold phi
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]

def pairsLT {N : ℕ} (S : Finset (Fin N)) : Finset (Fin N × Fin N) := (S ×ˢ S).filter (fun p => p.1 < p.2)
def pairsGT {N : ℕ} (S : Finset (Fin N)) : Finset (Fin N × Fin N) := (S ×ˢ S).filter (fun p => p.2 < p.1)

lemma card_GT {N : ℕ} (S : Finset (Fin N)) : (pairsGT S).card = (pairsLT S).card := by
  apply Finset.card_nbij' Prod.swap Prod.swap
  · intro p hp; simp only [pairsGT, pairsLT, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hp ⊢
    simp only [Prod.fst_swap, Prod.snd_swap]; tauto
  · intro p hp; simp only [pairsGT, pairsLT, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hp ⊢
    simp only [Prod.fst_swap, Prod.snd_swap]; tauto
  · intro p _; simp
  · intro p _; simp

lemma card_LT {N : ℕ} (S : Finset (Fin N)) : (pairsLT S).card = Nat.choose S.card 2 := by
  have h1 : S.offDiag = pairsLT S ∪ pairsGT S := by
    ext p
    simp only [Finset.mem_offDiag, pairsLT, pairsGT, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases lt_or_gt_of_ne h3 with h | h
      · exact Or.inl ⟨⟨h1, h2⟩, h⟩
      · exact Or.inr ⟨⟨h1, h2⟩, h⟩
    · rintro (⟨⟨h1, h2⟩, h⟩ | ⟨⟨h1, h2⟩, h⟩)
      · exact ⟨h1, h2, ne_of_lt h⟩
      · exact ⟨h1, h2, ne_of_gt h⟩
  have h2 : Disjoint (pairsLT S) (pairsGT S) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [pairsLT, pairsGT, Finset.mem_filter] at hp hq
    exact absurd hp.2 (not_lt.2 hq.2.le)
  have h3 := Finset.offDiag_card S
  rw [h1, Finset.card_union_of_disjoint h2, card_GT] at h3
  rw [Nat.choose_two_right, Nat.mul_sub_one]
  omega

def rf (N lo m : ℕ) (x : Fin N) : Fin N :=
  ⟨if lo ≤ x.val ∧ x.val < lo + m ∧ lo + m ≤ N then 2 * lo + m - 1 - x.val else x.val, by
    split_ifs <;> omega⟩

lemma rf_val (N lo m : ℕ) (x : Fin N) : (rf N lo m x).val =
    if lo ≤ x.val ∧ x.val < lo + m ∧ lo + m ≤ N then 2 * lo + m - 1 - x.val else x.val := rfl

lemma rf_invol (N lo m : ℕ) : Function.Involutive (rf N lo m) := by
  intro x
  apply Fin.ext
  simp only [rf_val]
  split_ifs <;> omega

def rv (N lo m : ℕ) : Equiv.Perm (Fin N) := Function.Involutive.toPerm _ (rf_invol N lo m)

lemma rv_val (N lo m : ℕ) (x : Fin N) : (rv N lo m x).val =
    if lo ≤ x.val ∧ x.val < lo + m ∧ lo + m ≤ N then 2 * lo + m - 1 - x.val else x.val := rfl

lemma rv_inv (N lo m : ℕ) : (rv N lo m)⁻¹ = rv N lo m := Function.Involutive.toPerm_symm _

def blk (N lo m : ℕ) : Finset (Fin N) := Finset.univ.filter (fun x => lo ≤ x.val ∧ x.val < lo + m)

lemma card_blk (N lo m : ℕ) (h : lo + m ≤ N) : (blk N lo m).card = m := by
  have : (blk N lo m).image Fin.val = Finset.Ico lo (lo + m) := by
    ext y
    simp only [blk, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨⟨y, by omega⟩, hy, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, this]
  simp

lemma mem_LT {N : ℕ} {lo m : ℕ} (p : Fin N × Fin N) : p ∈ pairsLT (blk N lo m) ↔
    (lo ≤ p.1.val ∧ p.1.val < lo + m) ∧ (lo ≤ p.2.val ∧ p.2.val < lo + m) ∧ p.1.val < p.2.val := by
  simp only [pairsLT, blk, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Fin.lt_def]
  tauto

lemma mem_GT {N : ℕ} {lo m : ℕ} (p : Fin N × Fin N) : p ∈ pairsGT (blk N lo m) ↔
    (lo ≤ p.1.val ∧ p.1.val < lo + m) ∧ (lo ≤ p.2.val ∧ p.2.val < lo + m) ∧ p.2.val < p.1.val := by
  simp only [pairsGT, blk, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Fin.lt_def]
  tauto

lemma mem_all {N : ℕ} (p : Fin N × Fin N) : p ∈ allLT N ↔ p.1.val < p.2.val := by
  simp only [allLT, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]

end W231b

open W231b OMA.S_mo_277488 in
theorem OMA.solution : type_of% @OMA.S_mo_277488.main := by
  intro n hn
  set m := (n + 1) / 2 with hmdef
  have hm : m + m ≤ n + 1 := by omega
  set u := rv (n + 1) 0 m with hu
  set v := rv (n + 1) m m with hv
  set EA := pairsLT (blk (n + 1) 0 m) with hEA
  set EA' := pairsGT (blk (n + 1) 0 m) with hEA'
  set EB := pairsLT (blk (n + 1) m m) with hEB
  have cA : EA.card = Nat.choose m 2 := by rw [hEA, card_LT, card_blk _ _ _ (by omega)]
  have cA' : EA'.card = Nat.choose m 2 := by rw [hEA', card_GT, card_LT, card_blk _ _ _ (by omega)]
  have cB : EB.card = Nat.choose m 2 := by rw [hEB, card_LT, card_blk _ _ _ (by omega)]
  have dAB : Disjoint EA EB := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [hEA, mem_LT] at h1; rw [hEB, mem_LT] at h2; omega
  have dA'B : Disjoint EA' EB := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [hEA', mem_GT] at h1; rw [hEB, mem_LT] at h2; omega
  have hcomm : u * v = v * u := by
    apply Equiv.ext; intro x; apply Fin.ext
    simp only [Equiv.Perm.mul_apply, hu, hv, rv_val]
    split_ifs <;> omega
  have huv_inv : (u * v)⁻¹ = v * u := by
    rw [mul_inv_rev, hu, hv, rv_inv, rv_inv]
  -- phi facts
  have f1A : phi EA 1 = 0 := phi_eq_zero _ _ (fun p hp => by
    rw [hEA, mem_LT] at hp; simp only [inv_one, Equiv.Perm.coe_one, id, Fin.lt_def]; omega)
  have f1B : phi EB 1 = 0 := phi_eq_zero _ _ (fun p hp => by
    rw [hEB, mem_LT] at hp; simp only [inv_one, Equiv.Perm.coe_one, id, Fin.lt_def]; omega)
  have fAu : phi EA u = EA.card := phi_eq_card _ _ (fun p hp => by
    rw [hEA, mem_LT] at hp; rw [hu, rv_inv, Fin.lt_def, rv_val, rv_val]; split_ifs <;> omega)
  have fBu : phi EB u = 0 := phi_eq_zero _ _ (fun p hp => by
    rw [hEB, mem_LT] at hp; rw [hu, rv_inv, Fin.lt_def, rv_val, rv_val]; split_ifs <;> omega)
  have fA'u : phi EA' u = 0 := phi_eq_zero _ _ (fun p hp => by
    rw [hEA', mem_GT] at hp; rw [hu, rv_inv, Fin.lt_def, rv_val, rv_val]; split_ifs <;> omega)
  have fBv : phi EB v = EB.card := phi_eq_card _ _ (fun p hp => by
    rw [hEB, mem_LT] at hp; rw [hv, rv_inv, Fin.lt_def, rv_val, rv_val]; split_ifs <;> omega)
  have fA'v : phi EA' v = EA'.card := phi_eq_card _ _ (fun p hp => by
    rw [hEA', mem_GT] at hp; rw [hv, rv_inv, Fin.lt_def, rv_val, rv_val]; split_ifs <;> omega)
  have fAuv : phi EA (u * v) = EA.card := phi_eq_card _ _ (fun p hp => by
    rw [hEA, mem_LT] at hp
    rw [huv_inv, Fin.lt_def, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hu, hv]
    simp only [rv_val]; split_ifs <;> omega)
  have fBuv : phi EB (u * v) = EB.card := phi_eq_card _ _ (fun p hp => by
    rw [hEB, mem_LT] at hp
    rw [huv_inv, Fin.lt_def, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hu, hv]
    simp only [rv_val]; split_ifs <;> omega)
  have iu : phi (allLT (n + 1)) u ≤ EA.card := inv_le _ _ (fun p hp hi => by
    rw [mem_all] at hp; rw [hEA, mem_LT]
    rw [hu, rv_inv, Fin.lt_def, rv_val, rv_val] at hi; split_ifs at hi <;> omega)
  have iv : phi (allLT (n + 1)) v ≤ EB.card := inv_le _ _ (fun p hp hi => by
    rw [mem_all] at hp; rw [hEB, mem_LT]
    rw [hv, rv_inv, Fin.lt_def, rv_val, rv_val] at hi; split_ifs at hi <;> omega)
  -- walks
  obtain ⟨wP, hwP⟩ := walk_exists (1 : Permutation n) u
  obtain ⟨wQ, hwQ⟩ := walk_exists u (u * v)
  obtain ⟨wR1, hwR1⟩ := walk_exists (1 : Permutation n) v
  obtain ⟨wR2, hwR2⟩ := walk_exists v (u * v)
  simp only [inv_one, one_mul] at hwP hwR1
  rw [← mul_assoc, inv_mul_cancel, one_mul] at hwQ
  have hvu : v⁻¹ * (u * v) = u := by rw [hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [hvu] at hwR2
  set wR := wR1.append wR2 with hwR
  have hlR : wR.length = wR1.length + wR2.length := SimpleGraph.Walk.length_append _ _
  -- distance lower bounds
  have dP := phi_dist EA 1 u
  have dQ := phi_dist EB u (u * v)
  have dR := phi_dist (EA ∪ EB) 1 (u * v)
  rw [phi_union _ _ dAB, phi_union _ _ dAB] at dR
  have lP := SimpleGraph.dist_le wP
  have lQ := SimpleGraph.dist_le wQ
  have lR := SimpleGraph.dist_le wR
  refine ⟨wP.length, wQ.length, wR.length, fun i => wP.getVert i, fun j => wQ.getVert j,
    fun j => wR.getVert j, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_,
    ⟨wR1.length, by omega⟩, ?_, ?_⟩
  · intro i; simpa using wP.adj_getVert_succ i.isLt
  · simp only [Fin.val_zero, Fin.val_last, SimpleGraph.Walk.getVert_zero,
      SimpleGraph.Walk.getVert_length]
    omega
  · intro i; simpa using wQ.adj_getVert_succ i.isLt
  · simp only [Fin.val_zero, Fin.val_last, SimpleGraph.Walk.getVert_zero,
      SimpleGraph.Walk.getVert_length]
    omega
  · intro i; simpa using wR.adj_getVert_succ i.isLt
  · simp only [Fin.val_zero, Fin.val_last, SimpleGraph.Walk.getVert_zero,
      SimpleGraph.Walk.getVert_length]
    omega
  · simp
  · simp
  · simp
  · intro i
    have hk : wR.getVert wR1.length = v := by
      rw [hwR, SimpleGraph.Walk.getVert_append]; simp
    simp only [hk]
    have e1 := phi_walk (EA ∪ EB) wP 0 i.val (Nat.zero_le _) (by omega)
    have e2 := phi_walk EA wP i.val wP.length (by omega) le_rfl
    simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] at e1 e2
    rw [phi_union _ _ dAB, phi_union _ _ dAB] at e1
    have e3 := phi_dist EB (wP.getVert i.val) v
    rw [SimpleGraph.dist_comm] at e3
    have := i.isLt
    omega
  · intro j
    have hk : wR.getVert wR1.length = v := by
      rw [hwR, SimpleGraph.Walk.getVert_append]; simp
    simp only [hk]
    have e1 := phi_walk (EA' ∪ EB) wQ 0 j.val (Nat.zero_le _) (by omega)
    have e2 := phi_walk EB wQ j.val wQ.length (by omega) le_rfl
    simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] at e1 e2
    rw [phi_union _ _ dA'B, phi_union _ _ dA'B] at e1
    have e3 := phi_dist EA' (wQ.getVert j.val) v
    rw [SimpleGraph.dist_comm] at e3
    have := j.isLt
    omega

