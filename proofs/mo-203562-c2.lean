import OMAStatements.S_mo_203562_c2
import Mathlib.Tactic

namespace WD203562

open OMA.S_mo_203562_c2

theorem filtLen {E : Type} (P : E → Prop) [DecidablePred P] (a : E) (l : List E) :
    ((a :: l).filter (fun e => decide (P e))).length =
      (if P a then 1 else 0) + (l.filter (fun e => decide (P e))).length := by
  by_cases h : P a <;> simp [h, Nat.add_comm]

theorem chainCount {V E : Type} [DecidableEq V] (src tgt : E → V) (x : V) :
    ∀ (l : List E) (a : E), List.IsChain (Follows src tgt) (a :: l) →
      ((a :: l).filter (fun e => decide (tgt e = x))).length + (if src a = x then 1 else 0) =
        ((a :: l).filter (fun e => decide (src e = x))).length +
          (if tgt ((a :: l).getLast (List.cons_ne_nil a l)) = x then 1 else 0) := by
  intro l
  induction l with
  | nil =>
    intro a _
    rw [filtLen (fun e => tgt e = x), filtLen (fun e => src e = x)]
    by_cases h1 : src a = x <;> by_cases h2 : tgt a = x <;> simp [h1, h2]
  | cons c l ih =>
    intro a h
    rw [List.isChain_cons_cons] at h
    have h1 : tgt a = src c := h.1
    have h2 := ih c h.2
    rw [filtLen (fun e => src e = x)] at h2
    rw [filtLen (fun e => tgt e = x), filtLen (fun e => src e = x),
      List.getLast_cons (List.cons_ne_nil c l), filtLen (fun e => src e = x), h1]
    omega

theorem cardFilt {E : Type} (p : List E) (hn : p.Nodup) (hm : ∀ a, a ∈ p) (P : E → Prop)
    [DecidablePred P] : Nat.card {e // P e} = (p.filter (fun e => decide (P e))).length := by
  classical
  rw [Nat.subtype_card (p.filter (fun e => decide (P e))).toFinset (by intro e; simp [hm e]),
    List.toFinset_card_of_nodup (hn.filter _)]

theorem part1 (V E : Type) (src tgt : E → V) (hb : Balanced src tgt) (p : List E)
    (hp : IsHamPath (Follows src tgt) p) : IsHamCycle (Follows src tgt) p := by
  classical
  obtain ⟨hn, hm, hc⟩ := hp
  refine ⟨hn, hm, ?_⟩
  cases p with
  | nil => exact Cycle.Chain.nil _
  | cons a l =>
    rw [Cycle.chain_coe_cons, ← List.cons_append, List.isChain_append]
    refine ⟨hc, List.isChain_singleton a, ?_⟩
    have h1 := chainCount src tgt (src a) l a hc
    have h2 := hb (src a)
    rw [cardFilt (a :: l) hn hm (fun e => src e = src a),
      cardFilt (a :: l) hn hm (fun e => tgt e = src a)] at h2
    rw [h2] at h1
    have h3 : tgt ((a :: l).getLast (List.cons_ne_nil a l)) = src a := by
      by_contra hne
      rw [if_pos rfl, if_neg hne] at h1
      omega
    intro b hb' y hy
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a l)] at hb'
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb' hy
    subst hb' hy
    exact h3

/-- rank of position `i` in the sequence `g` -/
def rk {n : ℕ} (g : Fin n → Fin (n + 1)) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => g j < g i)).card

theorem rk_lt {n : ℕ} (g : Fin n → Fin (n + 1)) (i : Fin n) : rk g i < n := by
  have h : (Finset.univ.filter (fun j => g j < g i)) ⊂ Finset.univ :=
    Finset.filter_ssubset.2 ⟨i, Finset.mem_univ i, lt_irrefl _⟩
  have h2 := Finset.card_lt_card h
  rwa [Finset.card_univ, Fintype.card_fin] at h2

theorem rk_mono {n : ℕ} (g : Fin n → Fin (n + 1)) (i j : Fin n) (h : g i < g j) :
    rk g i < rk g j := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simp [h], by simp⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans h

theorem rk_le {n : ℕ} (g : Fin n → Fin (n + 1)) (i j : Fin n) (h : g i ≤ g j) :
    rk g i ≤ rk g j := by
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_lt_of_le hk h

theorem rk_iff {n : ℕ} (g : Fin n → Fin (n + 1)) (i j : Fin n) :
    rk g i < rk g j ↔ g i < g j := by
  constructor
  · intro h
    by_contra hc
    have := rk_le g j i (not_lt.1 hc)
    omega
  · exact rk_mono g i j

theorem rk_inj {n : ℕ} (g : Fin n → Fin (n + 1)) (hg : Function.Injective g) :
    Function.Injective (fun i : Fin n => (⟨rk g i, rk_lt g i⟩ : Fin n)) := by
  intro i j h
  have h' : rk g i = rk g j := congrArg Fin.val h
  apply hg
  apply le_antisymm
  · by_contra hc
    have := rk_mono g j i (not_le.1 hc)
    omega
  · by_contra hc
    have := rk_mono g i j (not_le.1 hc)
    omega

noncomputable def permOf {n : ℕ} (g : Fin n → Fin (n + 1)) (hg : Function.Injective g) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (rk_inj g hg))

theorem permOf_val {n : ℕ} (g : Fin n → Fin (n + 1)) (hg : Function.Injective g) (i : Fin n) :
    ((permOf g hg i : Fin n) : ℕ) = rk g i := rfl

theorem permOf_eq {n : ℕ} (g g' : Fin n → Fin (n + 1)) (hg : Function.Injective g)
    (hg' : Function.Injective g') : permOf g hg = permOf g' hg' ↔ ∀ i, rk g i = rk g' i := by
  constructor
  · intro h i
    rw [← permOf_val g hg, ← permOf_val g' hg', h]
  · intro h
    ext i
    rw [permOf_val, permOf_val, h]

noncomputable def srcP {n : ℕ} (v : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  permOf (fun i => v i.castSucc) (v.injective.comp (Fin.castSucc_injective n))

noncomputable def tgtP {n : ℕ} (v : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  permOf (fun i => v i.succ) (v.injective.comp (Fin.succ_injective n))

theorem arrow_iff {n : ℕ} (v w : Equiv.Perm (Fin (n + 1))) :
    Arrow v w ↔ Follows srcP tgtP v w := by
  unfold Follows srcP tgtP
  rw [permOf_eq]
  constructor
  · intro h i
    unfold rk
    congr 1
    apply Finset.filter_congr
    intro j _
    exact h j i
  · intro h i j
    rw [← rk_iff (fun i => v i.succ), ← rk_iff (fun i => w i.castSucc), h i, h j]

theorem rot_apply {n : ℕ} (i : Fin n) : (finRotate (n + 1)).symm i.succ = i.castSucc := by
  rw [Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]

theorem balanced (n : ℕ) : Balanced (@srcP n) (@tgtP n) := by
  intro x
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.mulRight (finRotate (n + 1)).symm) ?_
  intro v
  have h : tgtP (v * (finRotate (n + 1)).symm) = srcP v := by
    unfold srcP tgtP
    rw [permOf_eq]
    intro i
    simp only [Equiv.Perm.mul_apply, rot_apply]
  rw [Equiv.coe_mulRight, h]

end WD203562

theorem OMA.solution : type_of% @OMA.S_mo_203562_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V E _ src tgt hb p hp
    exact WD203562.part1 V E src tgt hb p hp
  · intro n
    exact ⟨WD203562.srcP, WD203562.tgtP, WD203562.balanced n, WD203562.arrow_iff⟩
  · intro n p hp
    have h : @OMA.S_mo_203562_c2.Arrow n =
        OMA.S_mo_203562_c2.Follows WD203562.srcP WD203562.tgtP := by
      funext v w
      exact propext (WD203562.arrow_iff v w)
    rw [h] at hp ⊢
    exact WD203562.part1 _ _ _ _ (WD203562.balanced n) p hp
