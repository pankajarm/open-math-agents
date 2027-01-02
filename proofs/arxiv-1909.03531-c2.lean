import OMAStatements.S_arxiv_1909_03531_c2
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open OMA.S_arxiv_1909_03531_c2

private theorem fullCol (p : Poly) : Gen col p := by
  rcases p with ⟨u,v,x,y⟩
  have hu := Gen.partialD false true (Gen.seed (d:=col))
  have hv := Gen.partialD false false (Gen.seed (d:=col))
  have hy := Gen.polarization false true 1 (by decide) (Gen.seed (d:=col))
  have h := Gen.linear 1 1 (Gen.linear u (-v) hu hv)
    (Gen.linear x y (Gen.seed (d:=col)) hy)
  simpa [mix, diff, polar, coeff, col] using h

private theorem rowKer (p : Poly) : Gen row p ↔ proj p = (0,0,0) := by
  constructor
  · intro H
    induction H with
    | seed => simp [proj,row]
    | @linear p r a b _ _ hp hr =>
      simp [proj] at hp hr
      simp [proj,mix,hp.2.1,hp.2.2,hr.2.1,hr.2.2]
      linear_combination a * hp.1 + b * hr.1
    | @partialD p i j _ hp =>
      simp [proj] at hp
      cases j <;> simp [proj,diff,coeff,hp.2.1,hp.2.2]
    | @polarization p i k r _ _ hp =>
      simp [proj] at hp
      by_cases h : r = 1 <;> cases k <;> simp [proj,polar,h,coeff,hp.2.1,hp.2.2]
  · rcases p with ⟨u,v,x,y⟩
    simp [proj]
    intro huv hx hy
    have he : v = -u := by linarith
    subst v
    subst x
    subst y
    have hh := Gen.linear u 0 (Gen.seed (d:=row)) (Gen.seed (d:=row))
    simpa [mix, row] using hh

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_03531_c2.main := by
  refine ⟨?_,fun p => ⟨fullCol p,rowKer p⟩,?_,?_,?_⟩
  · intro a b x₁ x₂ y₁ y₂
    simp [value,row,col]
    ring
  · rintro ⟨a,b,c⟩
    exact ⟨⟨a,0,b,c⟩,fullCol _,by simp [proj]⟩
  · intro q t s p
    constructor
    · cases s <;> simp [proj,act,onCol,add_comm]
    · rw [rowKer,rowKer]
      intro h
      simp [proj] at h
      have hv : p.v = -p.u := by linarith [h.1]
      cases s <;> simp [act,proj,onRow,h.2.1,h.2.2,hv]
  · intro q t hq h1 h2
    have hd : q - t ≠ 0 := sub_ne_zero.mpr hq
    simp [nabla,frob,trCol,onCol,onRow]
    all_goals repeat' constructor
    all_goals field_simp
    all_goals ring
