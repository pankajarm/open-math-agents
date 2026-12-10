import OMAStatements.S_mo_459276
import Mathlib

namespace W238
open Finset

variable {k : ℕ}

def Vs (x : Fin k → ℕ) : Finset ℕ := univ.image x
def lam (x : Fin k → ℕ) (i : Fin k) : ℕ := ((Vs x).filter (· < x i)).card
def Ln (x : Fin k → ℕ) : ℕ := (Vs x).card
def cnt (l : Fin k → ℕ) (t : ℕ) : ℕ := ∑ i, if t ≤ l i then 1 else 0
def cc (l : Fin k → ℕ) (t : ℕ) : ℕ := k.factorial / cnt l t
def vv (x : Fin k → ℕ) (t : ℕ) : ℕ := univ.sup (fun i => if lam x i = t then x i else 0)
def ee (x : Fin k → ℕ) (t : ℕ) : ℕ := if t = 0 then vv x 0 else vv x t - vv x (t-1) - 1
def rr (x : Fin k → ℕ) (t : Fin k) : ℕ := ee x t % cc (lam x) t
def qq (x : Fin k → ℕ) (t : ℕ) : ℕ := ee x t / cc (lam x) t
def key (x : Fin k → ℕ) : (Fin k → ℕ) × (Fin k → ℕ) := (lam x, rr x)
def Rext (r : Fin k → ℕ) (j : ℕ) : ℕ := if h : j < k then r ⟨j, h⟩ else 0
def W (κ : (Fin k → ℕ) × (Fin k → ℕ)) (Q : ℕ → ℕ) (t : ℕ) : ℕ :=
  t + ∑ j ∈ range (t+1), (Rext κ.2 j + cc κ.1 j * Q j)

lemma mem_Vs (x : Fin k → ℕ) (a : ℕ) : a ∈ Vs x ↔ ∃ i, x i = a := by
  simp [Vs]

lemma lam_lt (x : Fin k → ℕ) (i : Fin k) : lam x i < Ln x := by
  unfold lam Ln
  apply card_lt_card
  refine ⟨filter_subset _ _, fun h => ?_⟩
  have : x i ∈ (Vs x).filter (· < x i) := h ((mem_Vs x _).2 ⟨i, rfl⟩)
  simp at this

lemma lam_strict (x : Fin k → ℕ) {i i' : Fin k} (h : x i < x i') : lam x i < lam x i' := by
  unfold lam
  apply card_lt_card
  refine ⟨fun a ha => ?_, fun hs => ?_⟩
  · simp only [mem_filter] at ha ⊢; exact ⟨ha.1, lt_trans ha.2 h⟩
  · have h1 : x i ∈ (Vs x).filter (· < x i') := mem_filter.2 ⟨(mem_Vs x _).2 ⟨i, rfl⟩, h⟩
    have := hs h1; simp at this

lemma lam_eq_iff (x : Fin k → ℕ) (i i' : Fin k) : lam x i = lam x i' ↔ x i = x i' := by
  constructor
  · intro h; by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · have := lam_strict x h1; omega
    · have := lam_strict x h1; omega
  · intro h; unfold lam; rw [h]

lemma lam_mono (x : Fin k → ℕ) {i i' : Fin k} (h : lam x i < lam x i') : x i < x i' := by
  by_contra h'; push Not at h'
  rcases h'.lt_or_eq with h2 | h2
  · have := lam_strict x h2; omega
  · have := (lam_eq_iff x i' i).2 h2; omega

lemma lam_surj (x : Fin k → ℕ) (t : ℕ) (ht : t < Ln x) : ∃ i, lam x i = t := by
  have hs := Finset.surjOn_of_injOn_of_card_le (s := Vs x) (t := range (Ln x))
    (fun a => ((Vs x).filter (· < a)).card) ?_ ?_ ?_
  · have := hs (by simpa using ht : t ∈ ((range (Ln x) : Finset ℕ) : Set ℕ))
    obtain ⟨a, ha, hat⟩ := this
    obtain ⟨i, rfl⟩ := (mem_Vs x a).1 ha
    exact ⟨i, hat⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := (mem_Vs x a).1 ha
    exact mem_coe.2 (mem_range.2 (lam_lt x i))
  · intro a ha b hb hab
    obtain ⟨i, rfl⟩ := (mem_Vs x a).1 ha
    obtain ⟨i', rfl⟩ := (mem_Vs x b).1 hb
    exact (lam_eq_iff x i i').1 hab
  · simp [Ln]

lemma Ln_le (x : Fin k → ℕ) : Ln x ≤ k := by
  unfold Ln Vs; exact (card_image_le).trans (by simp)

lemma Ln_pos (x : Fin k → ℕ) (t : Fin k) : 0 < Ln x :=
  card_pos.2 ⟨x t, (mem_Vs x _).2 ⟨t, rfl⟩⟩

lemma vv_lam (x : Fin k → ℕ) (i : Fin k) : vv x (lam x i) = x i := by
  unfold vv
  apply le_antisymm
  · apply Finset.sup_le; intro i' _
    split_ifs with h
    · exact ((lam_eq_iff x i' i).1 h).le
    · exact Nat.zero_le _
  · have := Finset.le_sup (f := fun i' => if lam x i' = lam x i then x i' else 0) (mem_univ i)
    simpa using this

lemma vv_big (x : Fin k → ℕ) (t : ℕ) (ht : Ln x ≤ t) : vv x t = 0 := by
  unfold vv
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le; intro i _
  have := lam_lt x i
  rw [if_neg (by omega)]

lemma ee_big (x : Fin k → ℕ) (t : ℕ) (ht : Ln x ≤ t) (h0 : t ≠ 0) : ee x t = 0 := by
  simp [ee, h0, vv_big x t ht]

lemma vv_strict (x : Fin k → ℕ) (t : ℕ) (ht : t + 1 < Ln x) : vv x t < vv x (t+1) := by
  obtain ⟨i, hi⟩ := lam_surj x t (by omega)
  obtain ⟨i', hi'⟩ := lam_surj x (t+1) ht
  rw [← hi', ← hi, vv_lam, vv_lam]
  exact lam_mono x (by omega)

lemma cnt_pos (x : Fin k → ℕ) (t : ℕ) (ht : t < Ln x) : 0 < cnt (lam x) t := by
  obtain ⟨i, hi⟩ := lam_surj x t ht
  unfold cnt
  have h1 : (if t ≤ lam x i then 1 else 0) = 1 := by simp [hi]
  have := Finset.single_le_sum (f := fun i => if t ≤ lam x i then 1 else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  simp only [h1] at this
  omega

lemma cnt_le (l : Fin k → ℕ) (t : ℕ) : cnt l t ≤ k := by
  unfold cnt
  calc _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
    _ = k := by simp

lemma cnt_mul (x : Fin k → ℕ) (t : ℕ) (ht : t < Ln x) :
    cnt (lam x) t * cc (lam x) t = k.factorial := by
  unfold cc
  exact Nat.mul_div_cancel' (Nat.dvd_factorial (cnt_pos x t ht) (cnt_le _ t))

lemma cc_pos (x : Fin k → ℕ) (t : ℕ) (ht : t < Ln x) : 0 < cc (lam x) t := by
  have h := cnt_mul x t ht
  apply Nat.pos_of_ne_zero; intro h0; rw [h0, mul_zero] at h
  exact (Nat.factorial_pos k).ne' h.symm

lemma cc_le (l : Fin k → ℕ) (t : ℕ) : cc l t ≤ k.factorial := Nat.div_le_self _ _

lemma W_eq_vv (x : Fin k → ℕ) : ∀ t, t < Ln x → W (key x) (qq x) t = vv x t := by
  have hR : ∀ j, j < Ln x → Rext (rr x) j + cc (lam x) j * qq x j = ee x j := by
    intro j hj
    have hjk : j < k := lt_of_lt_of_le hj (Ln_le x)
    simp only [Rext, hjk, dif_pos, rr, qq]
    exact Nat.mod_add_div _ _
  intro t
  induction t with
  | zero =>
    intro h; simp only [W, key, zero_add, sum_range_one]; rw [hR 0 h]; simp [ee]
  | succ t ih =>
    intro h
    have h2 := ih (by omega)
    unfold W at h2 ⊢
    rw [sum_range_succ]; simp only [key] at h2 ⊢
    rw [hR (t+1) h]
    have hs := vv_strict x t h
    simp only [ee, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    omega

lemma cover (x : Fin k → ℕ) (i : Fin k) : W (key x) (qq x) (lam x i) = x i := by
  rw [W_eq_vv x _ (lam_lt x i), vv_lam]

lemma Vs_comp (x : Fin k → ℕ) (g : Equiv.Perm (Fin k)) : Vs (x ∘ g) = Vs x := by
  ext a; rw [mem_Vs, mem_Vs]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨g i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨g.symm i, by simp⟩

lemma lam_comp (x : Fin k → ℕ) (g : Equiv.Perm (Fin k)) : lam (x ∘ g) = lam x ∘ g := by
  funext i; simp only [lam, Vs_comp, Function.comp_apply]

lemma cnt_comp (l : Fin k → ℕ) (g : Equiv.Perm (Fin k)) (t : ℕ) : cnt (l ∘ g) t = cnt l t := by
  unfold cnt; exact Equiv.sum_comp g (fun i => if t ≤ l i then 1 else 0)

lemma cc_comp (l : Fin k → ℕ) (g : Equiv.Perm (Fin k)) : cc (l ∘ g) = cc l := by
  funext t; simp only [cc, cnt_comp]

lemma vv_comp (x : Fin k → ℕ) (g : Equiv.Perm (Fin k)) (t : ℕ) : vv (x ∘ g) t = vv x t := by
  unfold vv; rw [lam_comp]
  apply le_antisymm
  · apply Finset.sup_le; intro i _
    exact Finset.le_sup (f := fun i => if lam x i = t then x i else 0) (mem_univ (g i))
  · apply Finset.sup_le; intro i _
    have := Finset.le_sup (f := fun i => if (lam x ∘ g) i = t then (x ∘ g) i else 0)
      (mem_univ (g.symm i))
    simpa using this

lemma ee_comp (x : Fin k → ℕ) (g : Equiv.Perm (Fin k)) : ee (x ∘ g) = ee x := by
  funext t; simp only [ee, vv_comp]

lemma rr_comp (x : Fin k → ℕ) (g : Equiv.Perm (Fin k)) : rr (x ∘ g) = rr x := by
  funext t; simp only [rr, ee_comp, lam_comp, cc_comp]

lemma qq_comp (x : Fin k → ℕ) (g : Equiv.Perm (Fin k)) : qq (x ∘ g) = qq x := by
  funext t; simp only [qq, ee_comp, lam_comp, cc_comp]

lemma key_comp (x : Fin k → ℕ) (g : Equiv.Perm (Fin k)) : key (x ∘ g) = (lam x ∘ g, rr x) := by
  simp only [key, lam_comp, rr_comp]

lemma W_comp (l r : Fin k → ℕ) (g : Equiv.Perm (Fin k)) : W (l ∘ g, r) = W (l, r) := by
  funext Q t; simp only [W, cc_comp]

lemma W_strict (κ : (Fin k → ℕ) × (Fin k → ℕ)) (Q : ℕ → ℕ) : StrictMono (W κ Q) :=
  strictMono_nat_of_lt_succ (fun t => by unfold W; rw [sum_range_succ (n := t+1)]; omega)

lemma image_lam (y : Fin k → ℕ) : univ.image (lam y) = range (Ln y) := by
  ext t; simp only [mem_image, mem_univ, true_and, mem_range]
  constructor
  · rintro ⟨i, rfl⟩; exact lam_lt y i
  · intro h; exact lam_surj y t h

def dec (κ : (Fin k → ℕ) × (Fin k → ℕ)) (Q : ℕ → ℕ) (i : Fin k) : ℕ := W κ Q (κ.1 i)

lemma recover (y : Fin k → ℕ) (Q : ℕ → ℕ) :
    key (dec (key y) Q) = key y ∧ ∀ t, t < Ln y → qq (dec (key y) Q) t = Q t := by
  set w := W (key y) Q with hw_def
  have hw : StrictMono w := W_strict _ _
  set x := dec (key y) Q with hx
  have hxi : ∀ i, x i = w (lam y i) := fun i => rfl
  have hV : Vs x = (range (Ln y)).image w := by
    ext a; rw [mem_Vs]; simp only [mem_image, mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨lam y i, lam_lt y i, (hxi i).symm⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨i, hi⟩ := lam_surj y t ht
      exact ⟨i, by rw [hxi, hi]⟩
  have hlam : lam x = lam y := by
    funext i; show ((Vs x).filter (· < x i)).card = lam y i; rw [hV, hxi]
    have : ((range (Ln y)).image w).filter (· < w (lam y i)) = (range (lam y i)).image w := by
      ext a; simp only [mem_filter, mem_image, mem_range]; constructor
      · rintro ⟨⟨t, _, rfl⟩, hlt⟩; exact ⟨t, hw.lt_iff_lt.1 hlt, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, by have := lam_lt y i; omega, rfl⟩, hw ht⟩
    rw [this, card_image_of_injective _ hw.injective, card_range]
  have hLn : Ln x = Ln y := by
    rw [Ln, hV, card_image_of_injective _ hw.injective, card_range]
  have hvv : ∀ t, t < Ln y → vv x t = w t := by
    intro t ht
    obtain ⟨i, hi⟩ := lam_surj y t ht
    rw [← hi, ← hlam, vv_lam, hxi, hlam]
  have hee : ∀ t, t < Ln y → ee x t = Rext (rr y) t + cc (lam y) t * Q t := by
    intro t ht
    rcases t with _ | s
    · simp only [ee, if_true, hvv 0 ht, hw_def, W, key, zero_add, sum_range_one]
    · have h1 := hvv (s+1) ht
      have h2 := hvv s (by omega)
      simp only [ee, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, h1, h2, hw_def, W, key]
      rw [sum_range_succ (n := s+1)]
      omega
  refine ⟨?_, ?_⟩
  · simp only [key, hlam, Prod.mk.injEq, true_and]
    funext t
    by_cases ht : (t : ℕ) < Ln y
    · simp only [rr, hlam, hee t ht]
      have hc := cc_pos y t ht
      have : Rext (rr y) t = rr y t := by simp [Rext, t.2]
      rw [this, Nat.add_mul_mod_self_left]
      apply Nat.mod_eq_of_lt
      simp only [rr]; exact Nat.mod_lt _ hc
    · have h0 : (t : ℕ) ≠ 0 := by have := Ln_pos y t; omega
      simp only [rr, ee_big x t (by omega) h0, ee_big y t (by omega) h0, Nat.zero_mod]
  · intro t ht
    simp only [qq, hlam, hee t ht]
    have hc := cc_pos y t ht
    rw [Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt, zero_add]
    have ht' : t < k := lt_of_lt_of_le ht (Ln_le y)
    simp only [Rext, ht', dif_pos, rr]
    exact Nat.mod_lt _ hc

lemma card_aux (d b N m : ℕ) (hN : 0 < N) :
    Nat.card {q : Fin d → ℕ // b + N * ∑ j, q j = m} =
      if b ≤ m ∧ N ∣ m - b then d.multichoose ((m-b)/N) else 0 := by
  split_ifs with h
  · obtain ⟨h1, c, hc⟩ := h
    have hcd : (m - b)/N = c := by rw [hc, Nat.mul_div_cancel_left _ hN]
    rw [hcd, show d.multichoose c = Nat.card (Sym (Fin d) c) by
      rw [Sym.natCard_sym_eq_multichoose, Nat.card_fin]]
    apply Nat.card_congr
    refine (Equiv.subtypeEquivRight (fun q => ?_)).trans (Sym.equivNatSumOfFintype (Fin d) c).symm
    constructor
    · intro hq
      apply Nat.eq_of_mul_eq_mul_left hN
      rw [← hc]; omega
    · intro hq; rw [hq]; omega
  · rw [Nat.card_eq_zero]; left; constructor; rintro ⟨q, hq⟩
    exact h ⟨by omega, ∑ j, q j, by omega⟩

def blk (κ : (Fin k → ℕ) × (Fin k → ℕ)) : OMA.S_mo_459276.OrbitBlock k where
  dim := (univ.image κ.1).card
  base := fun i => W κ (fun _ => 0) (κ.1 i)
  direction := fun j i => if (j : ℕ) ≤ κ.1 i then cc κ.1 j else 0

lemma blk_dim (κ : (Fin k → ℕ) × (Fin k → ℕ)) (z : Fin k → ℕ) (hz : κ = key z) :
    (blk κ).dim = Ln z := by
  subst hz; show (univ.image (lam z)).card = Ln z
  rw [image_lam, card_range]

lemma sum_aux (d s : ℕ) (q : Fin d → ℕ) (Q c : ℕ → ℕ) (hQ : ∀ j, q j = Q j) (hs : s < d) :
    ∑ j : Fin d, q j * (if (j : ℕ) ≤ s then c j else 0) = ∑ j ∈ range (s+1), c j * Q j := by
  rw [Finset.sum_congr rfl (fun j _ => by rw [hQ j])]
  rw [Fin.sum_univ_eq_sum_range (fun j => Q j * (if j ≤ s then c j else 0)) d]
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have : (range d).filter (· ≤ s) = range (s+1) := by
    ext j; simp only [mem_filter, mem_range]; omega
  rw [this]; exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

lemma W_split (κ : (Fin k → ℕ) × (Fin k → ℕ)) (Q : ℕ → ℕ) (t : ℕ) :
    W κ Q t = W κ (fun _ => 0) t + ∑ j ∈ range (t+1), cc κ.1 j * Q j := by
  simp only [W, mul_zero, add_zero, sum_add_distrib]; ring

lemma decode_eq (κ : (Fin k → ℕ) × (Fin k → ℕ)) (z : Fin k → ℕ) (hz : κ = key z)
    (q : Fin (blk κ).dim → ℕ) (Q : ℕ → ℕ) (hQ : ∀ j, q j = Q j) (i : Fin k) :
    (blk κ).decode q i = W (key z) Q (lam z i) := by
  have hs : lam z i < (blk κ).dim := by rw [blk_dim κ z hz]; exact lam_lt z i
  subst hz
  unfold OMA.S_mo_459276.OrbitBlock.decode
  show W (key z) (fun _ => 0) (lam z i) +
    ∑ j, q j * (if (j : ℕ) ≤ lam z i then cc (lam z) j else 0) = _
  rw [W_split (key z) Q, sum_aux _ _ q Q (cc (lam z)) hQ hs]; rfl

lemma dir_sum (κ : (Fin k → ℕ) × (Fin k → ℕ)) (z : Fin k → ℕ) (hz : κ = key z)
    (j : Fin (blk κ).dim) : ∑ t, (blk κ).direction j t = k.factorial := by
  have hj : (j : ℕ) < Ln z := by have := j.2; have := blk_dim κ z hz; omega
  subst hz
  show ∑ t, (if (j : ℕ) ≤ lam z t then cc (lam z) j else 0) = _
  rw [← cnt_mul z j hj, cnt, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun t _ => by split_ifs <;> simp)

lemma card_blk (κ : (Fin k → ℕ) × (Fin k → ℕ)) (z : Fin k → ℕ) (hz : κ = key z) (m : ℕ) :
    Nat.card {q : Fin (blk κ).dim → ℕ // ∑ t, (blk κ).decode q t = m} = (blk κ).sizeAt m := by
  have hsum : ∀ q : Fin (blk κ).dim → ℕ, ∑ t, (blk κ).decode q t =
      (∑ t, (blk κ).base t) + k.factorial * ∑ j, q j := by
    intro q; unfold OMA.S_mo_459276.OrbitBlock.decode
    rw [sum_add_distrib, Finset.sum_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.mul_sum, dir_sum κ z hz j, mul_comm]
  have e1 : Nat.card {q : Fin (blk κ).dim → ℕ // ∑ t, (blk κ).decode q t = m} =
      Nat.card {q : Fin (blk κ).dim → ℕ // (∑ t, (blk κ).base t) + k.factorial * ∑ j, q j = m} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun q => by rw [hsum q]))
  rw [e1, card_aux _ _ _ _ (Nat.factorial_pos k)]
  unfold OMA.S_mo_459276.OrbitBlock.sizeAt; rfl

end W238

open W238 in
theorem OMA.solution : type_of% @OMA.S_mo_459276.main := by
  intro k G
  classical
  let rel : ((Fin k → ℕ) × (Fin k → ℕ)) → ((Fin k → ℕ) × (Fin k → ℕ)) → Prop :=
    fun κ κ' => ∃ g ∈ G, κ'.1 = κ.1 ∘ ⇑g ∧ κ'.2 = κ.2
  have rrefl : ∀ κ, rel κ κ := fun κ => ⟨1, G.one_mem, by simp, rfl⟩
  have rsymm : ∀ κ κ', rel κ κ' → rel κ' κ := by
    rintro κ κ' ⟨g, hg, h1, h2⟩
    refine ⟨g⁻¹, G.inv_mem hg, ?_, h2.symm⟩
    funext i; simp [h1]
  have rtrans : ∀ a b c, rel a b → rel b c → rel a c := by
    rintro a b c ⟨g, hg, h1, h2⟩ ⟨h, hh, h3, h4⟩
    refine ⟨g * h, G.mul_mem hg hh, ?_, h4.trans h2⟩
    rw [h3, h1]; funext i; simp
  let rep : ((Fin k → ℕ) × (Fin k → ℕ)) → ((Fin k → ℕ) × (Fin k → ℕ)) :=
    fun κ => Classical.epsilon (rel κ)
  have rep_spec : ∀ κ, rel κ (rep κ) := fun κ => Classical.epsilon_spec ⟨κ, rrefl κ⟩
  have rep_eq : ∀ κ κ', rel κ κ' → rep κ = rep κ' := by
    intro κ κ' h
    have : rel κ = rel κ' := by
      funext z
      exact propext ⟨fun h' => rtrans _ _ _ (rsymm _ _ h) h', fun h' => rtrans _ _ _ h h'⟩
    show Classical.epsilon (rel κ) = Classical.epsilon (rel κ')
    rw [this]
  have rep_key : ∀ x, ∃ g ∈ G, rep (key x) = key (x ∘ ⇑g) := by
    intro x; obtain ⟨g, hg, h1, h2⟩ := rep_spec (key x)
    exact ⟨g, hg, by rw [key_comp]; exact Prod.ext h1 h2⟩
  let S : Set ((Fin k → ℕ) × (Fin k → ℕ)) := Set.range (fun x => rep (key x))
  have hfin : S.Finite := by
    apply Set.Finite.subset ((Set.Finite.pi (fun _ => Set.finite_Iio k)).prod
      (Set.Finite.pi (fun _ => Set.finite_Iio (k.factorial + 1))))
    rintro _ ⟨x, rfl⟩
    obtain ⟨g, _, hgx⟩ := rep_key x
    simp only [hgx]
    rw [Set.mem_prod, Set.mem_univ_pi, Set.mem_univ_pi]
    refine ⟨fun i => Set.mem_Iio.2 ?_, fun t => Set.mem_Iio.2 ?_⟩
    · exact lt_of_lt_of_le (lam_lt _ i) (Ln_le _)
    · show rr (x ∘ ⇑g) t < _
      by_cases ht : (t : ℕ) < Ln (x ∘ ⇑g)
      · have := Nat.mod_lt (ee (x ∘ ⇑g) t) (cc_pos _ t ht)
        have := cc_le (lam (x ∘ ⇑g)) t
        unfold rr; omega
      · have h0 : (t : ℕ) ≠ 0 := by have := Ln_pos (x ∘ ⇑g) t; omega
        simp only [rr, ee_big (x ∘ ⇑g) t (by omega) h0, Nat.zero_mod]; omega
  let F := hfin.toFinset
  let e := F.equivFin
  have hmemF : ∀ x, rep (key x) ∈ F := fun x => hfin.mem_toFinset.2 ⟨x, rfl⟩
  have hrow : ∀ i : Fin F.card, ∃ z, (e.symm i).1 = key z ∧ ∃ w, (e.symm i).1 = rep (key w) := by
    intro i
    obtain ⟨x, hx⟩ := hfin.mem_toFinset.1 (e.symm i).2
    obtain ⟨g, _, hg⟩ := rep_key x
    exact ⟨x ∘ ⇑g, hx.symm.trans hg, x, hx.symm⟩
  refine ⟨F.card, fun i => blk (e.symm i).1, ?_, ?_, ?_, ?_⟩
  · intro i; obtain ⟨z, hz, _⟩ := hrow i
    show (blk (e.symm i).1).dim ≤ k
    rw [blk_dim _ z hz]; exact Ln_le z
  · intro i j; obtain ⟨z, hz, _⟩ := hrow i
    exact dir_sum _ z hz j
  · intro x
    obtain ⟨g, hg, hgx⟩ := rep_key x
    let i0 := e ⟨rep (key x), hmemF x⟩
    have hi0 : (e.symm i0).1 = rep (key x) := by simp [i0]
    have hchar : ∀ c : (Σ i : Fin F.card, Fin (blk (e.symm i).1).dim → ℕ),
        OMA.S_mo_459276.orbitEq G x ((blk (e.symm c.1).1).decode c.2) →
          c.1 = i0 ∧ ∀ j, c.2 j = qq x j := by
      rintro ⟨i, q⟩ ⟨g', hg', hdec⟩
      simp only at hdec ⊢
      obtain ⟨z, hz, w, hw⟩ := hrow i
      let Q : ℕ → ℕ := fun t => if h : t < (blk (e.symm i).1).dim then q ⟨t, h⟩ else 0
      have hQ : ∀ j, q j = Q j := fun j => by simp [Q, j.2]
      have hxz : dec (key z) Q = x ∘ ⇑g' := by
        funext t
        show W (key z) Q (lam z t) = x (g' t)
        rw [← decode_eq _ z hz q Q hQ t]
        exact hdec t
      obtain ⟨hk, hqq⟩ := recover z Q
      rw [hxz, key_comp] at hk
      have hrel : rel (key x) (rep (key w)) := by
        rw [← hw, hz, ← hk]; exact ⟨g', hg', rfl, rfl⟩
      have hrep : (e.symm i).1 = rep (key x) := by
        rw [hw]
        exact rep_eq _ _ (rtrans _ _ _ (rep_spec (key w)) (rsymm _ _ hrel))
      have hi : i = i0 := by
        apply e.symm.injective; apply Subtype.ext; rw [hrep, hi0]
      refine ⟨hi, fun j => ?_⟩
      have hj : (j : ℕ) < Ln z := by have := j.2; have := blk_dim _ z hz; omega
      show q j = qq x j
      rw [hQ j, ← hqq j hj, hxz, qq_comp]
    let q0 : Fin (blk (e.symm i0).1).dim → ℕ := fun j => qq x j
    have hex : OMA.S_mo_459276.orbitEq G x ((blk (e.symm i0).1).decode q0) := by
      refine ⟨g, hg, fun t => ?_⟩
      rw [decode_eq _ (x ∘ ⇑g) (hi0.trans hgx) q0 (qq x) (fun j => rfl) t]
      rw [key_comp, lam_comp, W_comp]
      exact cover x (g t)
    refine ⟨⟨i0, q0⟩, hex, fun c hc => ?_⟩
    rcases c with ⟨i, q⟩
    obtain ⟨h1, h2⟩ := hchar ⟨i, q⟩ hc
    simp only at h1 h2
    subst h1
    exact Sigma.ext rfl (heq_of_eq (funext h2))
  · intro i m; obtain ⟨z, hz, _⟩ := hrow i
    exact card_blk _ z hz m

