import OMAStatements.S_mo_281582
import Mathlib
-- Credit: @pankajarm

namespace OMA.X245w3A
open OMA.S_mo_281582

def ntop {d k : Nat} (a : Grid d k) : Nat :=
  (Finset.univ.filter (fun i => a i = top k)).card

theorem ntop_reset_lt {d k : Nat} (hk : 0 < k) (a : Grid d k) (i : Fin d)
    (hi : a i = top k) : ntop (reset a i) < ntop a := by
  unfold ntop
  have hsub : (Finset.univ.filter (fun j => reset a i j = top k)) ⊆
      (Finset.univ.filter (fun j => a j = top k)).erase i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold reset at hj
    by_cases hji : j = i
    · subst hji
      simp only [if_true] at hj
      exfalso
      have := congrArg Fin.val hj
      simp [top] at this
      omega
    · simp only [hji, if_false] at hj
      exact ⟨hji, hj⟩
  calc _ ≤ ((Finset.univ.filter (fun j => a j = top k)).erase i).card := Finset.card_le_card hsub
    _ < _ := Finset.card_erase_lt_of_mem (by simp [hi])

theorem reset_comm {d k : Nat} (a : Grid d k) (i j : Fin d) :
    reset (reset a i) j = reset (reset a j) i := by
  funext l
  unfold reset
  by_cases h1 : l = i <;> by_cases h2 : l = j <;> simp [h1, h2]

theorem reset_apply_ne {d k : Nat} (a : Grid d k) (i j : Fin d) (h : j ≠ i) :
    reset a i j = a j := by
  unfold reset; simp [h]

def pick {d k : Nat} (a : Grid d k) (hex : ∃ i, a i = top k) : Fin d :=
  (Finset.univ.filter (fun i => a i = top k)).min' (by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, by simp [hi]⟩)

theorem pick_spec {d k : Nat} (a : Grid d k) (hex : ∃ i, a i = top k) :
    a (pick a hex) = top k := by
  unfold pick
  have := Finset.min'_mem (Finset.univ.filter (fun i => a i = top k)) (by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, by simp [hi]⟩)
  simpa using this

def F {d k : Nat} (hk : 0 < k) {V : Type} (T : Fin d → Grid d k → V → V)
    (h : {a : Grid d k // ∀ i, a i ≠ top k} → V) (a : Grid d k) : V :=
  if hex : ∃ i, a i = top k then
    T (pick a hex) a (F hk T h (reset a (pick a hex)))
  else h ⟨a, fun i hi => hex ⟨i, hi⟩⟩
termination_by ntop a
decreasing_by exact ntop_reset_lt hk a _ (pick_spec a hex)

theorem F_eq {d k : Nat} (hk : 0 < k) {V : Type} (T : Fin d → Grid d k → V → V)
    (h : {a : Grid d k // ∀ i, a i ≠ top k} → V) (a : Grid d k) :
    F hk T h a = if hex : ∃ i, a i = top k then
      T (pick a hex) a (F hk T h (reset a (pick a hex)))
    else h ⟨a, fun i hi => hex ⟨i, hi⟩⟩ := by
  rw [F]

theorem F_rec {d k : Nat} (hk : 0 < k) {V : Type} (T : Fin d → Grid d k → V → V)
    (hT : ∀ i j a, i ≠ j → a i = top k → a j = top k → ∀ v,
      T i a (T j (reset a i) v) = T j a (T i (reset a j) v))
    (h : {a : Grid d k // ∀ i, a i ≠ top k} → V) :
    ∀ n, ∀ a : Grid d k, ntop a = n → ∀ i, a i = top k →
      F hk T h a = T i a (F hk T h (reset a i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn i hi
    have hex : ∃ i, a i = top k := ⟨i, hi⟩
    rw [F_eq hk T h a, dif_pos hex]
    set p := pick a hex with hp
    have hpt : a p = top k := pick_spec a hex
    by_cases hip : i = p
    · rw [hip]
    · have h1 : reset a p i = top k := by rw [reset_apply_ne a p i hip]; exact hi
      have h2 : reset a i p = top k := by
        rw [reset_apply_ne a i p (Ne.symm hip)]; exact hpt
      rw [ih _ (hn ▸ ntop_reset_lt hk a p hpt) (reset a p) rfl i h1]
      rw [ih _ (hn ▸ ntop_reset_lt hk a i hi) (reset a i) rfl p h2]
      rw [reset_comm a p i]
      exact hT p i a (Ne.symm hip) hpt hi _

theorem F_base {d k : Nat} (hk : 0 < k) {V : Type} (T : Fin d → Grid d k → V → V)
    (h : {a : Grid d k // ∀ i, a i ≠ top k} → V) (a : Grid d k)
    (ha : ∀ i, a i ≠ top k) : F hk T h a = h ⟨a, ha⟩ := by
  have hex : ¬ ∃ i, a i = top k := fun ⟨i, hi⟩ => ha i hi
  rw [F_eq hk T h a, dif_neg hex]

theorem uniq {d k : Nat} (hk : 0 < k) {V : Type} (T : Fin d → Grid d k → V → V)
    (h : {a : Grid d k // ∀ i, a i ≠ top k} → V) (f g : Grid d k → V)
    (hf1 : ∀ i a, a i = top k → f a = T i a (f (reset a i)))
    (hf2 : ∀ a ha, f a = h ⟨a,ha⟩)
    (hg1 : ∀ i a, a i = top k → g a = T i a (g (reset a i)))
    (hg2 : ∀ a ha, g a = h ⟨a,ha⟩) : g = f := by
  have key : ∀ n, ∀ a : Grid d k, ntop a = n → g a = f a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a hn
      by_cases hex : ∃ i, a i = top k
      · obtain ⟨i, hi⟩ := hex
        rw [hg1 i a hi, hf1 i a hi, ih _ (hn ▸ ntop_reset_lt hk a i hi) _ rfl]
      · have ha : ∀ i, a i ≠ top k := fun i hi => hex ⟨i, hi⟩
        rw [hg2 a ha, hf2 a ha]
  funext a
  exact key _ a rfl

theorem solve : type_of% @OMA.S_mo_281582.main := by
  intro d k hk V _ T hT nodes _ h
  refine ⟨F hk T h, fun i a hi => F_rec hk T hT h _ a rfl i hi,
    fun a ha => F_base hk T h a ha, fun g hg1 hg2 => ?_⟩
  exact uniq hk T h (F hk T h) g (fun i a hi => F_rec hk T hT h _ a rfl i hi)
    (fun a ha => F_base hk T h a ha) hg1 hg2

end OMA.X245w3A

theorem OMA.solution : type_of% @OMA.S_mo_281582.main := OMA.X245w3A.solve
