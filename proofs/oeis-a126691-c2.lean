import OMAStatements.S_oeis_a126691_c2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a126691_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a126691_c2.main := by
  constructor
  · intro m
    let us := (terms m).filter fun p => ¬ p < m
    let top := us.filter fun p => m < p
    let mid := us.filter fun p => ¬ m < p
    have split : (low m).card + us.card = (terms m).card :=
      Finset.card_filter_add_card_filter_not (s := terms m) (fun p => p < m)
    have split' : top.card + mid.card = us.card :=
      Finset.card_filter_add_card_filter_not (s := us) (fun p => m < p)
    have bij : (low m).card = top.card := by
      apply Finset.card_bij (fun p _ => 2*m-p)
      · intro p hp
        simp only [low, terms, Finset.mem_filter, Finset.mem_range] at hp
        simp only [top, us, terms, Finset.mem_filter, Finset.mem_range]
        rw [show 2*m-(2*m-p)=p by omega]
        exact ⟨⟨⟨by omega, hp.1.2.2, hp.1.2.1⟩, by omega⟩, by omega⟩
      · intro p hp q hq e
        simp only [low, Finset.mem_filter] at hp hq
        omega
      · intro q hq
        simp only [top, us, terms, Finset.mem_filter, Finset.mem_range] at hq
        have eq : 2*m-(2*m-q)=q := by omega
        refine ⟨2*m-q, ?_, eq⟩
        simp only [low, terms, Finset.mem_filter, Finset.mem_range, eq]
        exact ⟨⟨by omega, hq.1.1.2.2, hq.1.1.2.1⟩, by omega⟩
    have diag : mid = if m.Prime then {m} else ∅ := by
      ext p
      simp only [mid, us, terms, Finset.mem_filter, Finset.mem_range]
      by_cases h : p = m
      · subst p
        have h1 : m < 2*m+1 := by omega
        split <;> simp_all only [show 2*m-m=m by omega, Finset.mem_singleton,
          Finset.notMem_empty, not_lt, le_refl, and_self, and_true, true_and, false_and]
      · have h1 : ¬(¬p < m ∧ ¬m < p) := by omega
        split <;> simp [h] <;> omega
    rw [diag] at split'
    split <;> rename_i h <;> simp [h] at split' <;> omega
  · ext p
    by_cases hp : p < 50
    · have tab : ∀ i : Fin 50, (i.val.Prime ∧ (100-i.val).Prime) ↔
          i.val ∈ ({3,11,17,29,41,47} : Finset Nat) := by decide +kernel
      have hb : p < 2*50+1 := by omega
      simpa only [low, terms, Finset.mem_filter, Finset.mem_range, hb, hp,
        and_true, true_and] using tab ⟨p,hp⟩
    · simp [low, hp] <;> omega
