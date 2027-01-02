import OMAStatements.S_arxiv_2005_01534_c2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2005_01534_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_01534_c2.main := by
  intro n C _ R inj bnd nz cov
  have uniq (x : Fin n → ℤ) (hx : cube x) (ne : x ≠ 0) : ∃! c, R c = x := by
    obtain ⟨l,i,eq,hi,same⟩ := cov x hx ne
    have total (w : List C) (h : ∀ c ∈ w, R c i = x i) :
        raySum R w i = w.length * x i := by
      induction w with
      | nil => simp [raySum]
      | cons c v ih =>
        have e := ih (fun a ha => h a (List.mem_cons_of_mem c ha))
        have hc := h c (by simp)
        unfold raySum at *
        simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add, Int.natCast_one, hc, e]
        ring
    have len : (l.length:ℤ) = 1 :=
      mul_right_cancel₀ hi (((total l same).symm.trans (congrFun eq i).symm).trans (one_mul _).symm)
    have hl : l.length = 1 := by omega
    obtain ⟨c,hc⟩ := List.length_eq_one_iff.mp hl
    subst l
    have ee : R c = x := by
      funext j
      simpa [raySum] using (congrFun eq j).symm
    exact ⟨c,ee,fun a ha => inj (ha.trans ee.symm)⟩
  let V : Option C → Fin n → ℤ := fun c => c.elim 0 R
  have bv (c : Option C) : cube (V c) := by
    cases c with
    | none => intro i; change -1 ≤ (0:ℤ) ∧ (0:ℤ) ≤ 1; decide
    | some c => exact bnd c
  have iv : Function.Injective V := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact ((nz _) h.symm).elim
    · exact ((nz _) h).elim
    · exact congrArg some (inj h)
  let P (c : Option C) (i : Fin n) : Fin 3 :=
    ⟨(V c i+1).toNat, by have := bv c i; omega⟩
  have ip : Function.Injective P := by
    intro c d h
    apply iv
    funext i
    have a := bv c i
    have b := bv d i
    have z := congrArg Fin.val (congrFun h i)
    change (V c i + 1).toNat = (V d i + 1).toNat at z
    omega
  have sp : Function.Surjective P := by
    intro y
    let x : Fin n → ℤ := fun i => ((y i).val : ℤ) - 1
    have hx : cube x := by intro i; unfold x; omega
    have ex : ∃ c, V c = x := by
      by_cases h : x = 0
      · exact ⟨none,h.symm⟩
      · obtain ⟨a,ha,_⟩ := uniq x hx h
        exact ⟨some a,ha⟩
    obtain ⟨c,hc⟩ := ex
    refine ⟨c,?_⟩
    funext i
    apply Fin.ext
    change (V c i+1).toNat = (y i).val
    rw [hc]
    unfold x
    omega
  have card := Fintype.card_congr (Equiv.ofBijective P ⟨ip,sp⟩)
  rw [Fintype.card_option] at card
  refine ⟨uniq,card,?_⟩
  simp only [Fintype.card_fun,Fintype.card_fin] at card
  omega
