import OMAStatements.S_mo_476597_c2
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Choose

open OMA.S_mo_476597_c2

private def place (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => d 0
  | n+1 => place d n + 1 + d (n+1)

private theorem pass (run : Run) (r : Table) (n : ℕ) :
    check run r n = true ↔ ∀ i ≤ n, ∃ j ≤ i, trial run r j ≠ r i j := by
  simp [check,Nat.lt_succ_iff]

theorem OMA.solution : type_of% @OMA.S_mo_476597_c2.main := by
  classical
  intro run
  constructor
  · intro r i he
    by_cases h : check run r i = true
    · obtain ⟨j,hj,hd⟩ := (pass run r i).mp h i le_rfl
      have hjp := (pass run r j).mpr (fun k hk => (pass run r i).mp h k (hk.trans hj))
      apply hd
      simpa [diagon,hjp] using congrFun he j
    · have c := congrFun he i
      simp [diagon,h] at c
  · intro L b e hb hm he ht
    choose num hnum using hb
    choose budget hbudget using ht
    have diff (i : ℕ) : ∃ j, b j ≠ L i j := by
      apply Classical.byContradiction
      intro hn
      apply hm i
      funext j
      exact Eq.symm (Classical.byContradiction (fun h => hn ⟨j,h⟩))
    choose d hd using diff
    have inc : StrictMono (place d) := by
      apply strictMono_nat_of_lt_succ
      intro n
      change place d n < place d n + 1 + d (n+1)
      omega
    have bound (i : ℕ) : d i ≤ place d i := by
      cases i with
      | zero => exact le_rfl
      | succ i => change d (i+1) ≤ place d i + 1 + d (i+1); omega
    let odd := fun k => if h : ∃ i, place d i = k then Classical.choose h else num e
    let index := fun n : ℕ =>
      if n = 0 then num e
      else if n % 2 = 0 then num (budget (n / 2 - 1) + b 0 + 1)
      else odd (n / 2)
    let r := fun n => L (index n)
    have evenVal (j : ℕ) : r (2*j+2) 0 = budget j + b 0 + 1 := by
      simp only [r,index,show 2*j+2 ≠ 0 by omega,↓reduceIte,
        show (2*j+2)%2 = 0 by omega,show (2*j+2)/2-1 = j by omega,hnum]
    have start : r 0 0 = e := by simp [r,index,hnum]
    have hit (j : ℕ) : trial run r j = b j := by
      unfold trial
      rw [start,evenVal,hbudget j _ (by omega)]
      rfl

    have split (i : ℕ) : ∃ j ≤ i, b j ≠ r i j := by
      by_cases h : i = 0
      · exact ⟨0,Nat.zero_le _,by rw [h,start]; exact Ne.symm he⟩
      by_cases q : i%2 = 0
      · refine ⟨0,Nat.zero_le _,?_⟩
        have hx := evenVal (i/2 - 1)
        rw [show 2*(i/2-1)+2 = i by omega] at hx
        omega
      have hi : index i = odd (i/2) := by simp [index,h,q]
      by_cases has : ∃ k, place d k = i/2
      · have hw := Classical.choose_spec has
        have hle := bound (Classical.choose has)
        refine ⟨d (Classical.choose has),by omega,?_⟩
        unfold r
        rw [hi,show odd (i/2) = Classical.choose has by simp [odd,has]]
        exact hd _
      · refine ⟨0,Nat.zero_le _,?_⟩
        unfold r
        rw [hi,show odd (i/2) = num e by simp [odd,has],hnum]
        exact Ne.symm he
    refine ⟨r,?_,?_⟩
    · intro v
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨index i,hi⟩
      · rintro ⟨i,rfl⟩
        have has : ∃ j, place d j = place d i := ⟨i,rfl⟩
        have who : odd (place d i) = i := by
          unfold odd
          rw [dif_pos has]
          exact inc.injective (Classical.choose_spec has)
        let n := 2 * place d i + 1
        refine ⟨n,?_⟩
        simp [r,index,show n ≠ 0 by unfold n; omega,
          show n%2 ≠ 0 by unfold n; omega,show n/2 = place d i by unfold n; omega,who]
    · funext n
      have hp : check run r n = true := by
        apply (pass run r n).mpr
        intro i _
        obtain ⟨j,hj,hne⟩ := split i
        exact ⟨j,hj,by rw [hit]; exact hne⟩
      simp [diagon,hp,hit]
