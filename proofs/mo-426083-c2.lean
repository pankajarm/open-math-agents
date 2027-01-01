import OMAStatements.S_mo_426083_c2
import Mathlib.Data.Fintype.BigOperators

open OMA.S_mo_426083_c2

theorem OMA.solution : type_of% @OMA.S_mo_426083_c2.main := by
  classical
  have count (m t : ℕ) (h : t < m) :
      Fintype.card {x : Fin (4*m) // hit m t x} = 2*t+1 := by
    let e : Fin (2*t+1) ≃ {x : Fin (4*m) // hit m t x} :=
      { toFun := fun i => ⟨⟨i.val + m - t, by omega⟩, by simp only [hit]; omega⟩
        invFun := fun x => ⟨x.val.val + t - m, by
          have hx := x.property
          unfold hit at hx
          omega⟩
        left_inv := by intro i; apply Fin.ext; dsimp; omega
        right_inv := by intro x; have hx := x.property; unfold hit at hx; apply Subtype.ext; apply Fin.ext; dsimp; omega }
    rw [← Fintype.card_congr e, Fintype.card_fin]
  refine ⟨count 1000000 (1000000-998446) (by omega), ?_⟩
  intro m t n h
  let miss := fun x : Fin (4*m) => ¬ hit m t x
  let allMiss := fun x : Fin n → Fin (4*m) => ∀ i, miss (x i)
  have cm : Fintype.card {x // miss x} = 4*m - (2*t+1) := by
    unfold miss
    rw [Fintype.card_subtype_compl, Fintype.card_fin, count m t h]
  let e : {x // allMiss x} ≃ (Fin n → {x // miss x}) :=
    { toFun := fun x i => ⟨x.val i, x.property i⟩
      invFun := fun x => ⟨fun i => (x i).val, fun i => (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hg := Fintype.card_subtype_compl allMiss
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun, cm,
      Fintype.card_fin, Fintype.card_fin] at hg
  simpa only [allMiss, miss, not_forall, not_not] using hg
