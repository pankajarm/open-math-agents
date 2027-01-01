import OMAStatements.S_arxiv_2411_16307_c2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

open OMA.S_arxiv_2411_16307_c2

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_16307_c2.main := by
  classical
  rintro A I _ _ o L b ⟨ho,hc,hi⟩ bo bc bi onto
  have flip : ∀ f (x : A), lift L b f (o,true) (x,false) = (x,true) := by
    intro f x
    simp [lift,ho,bo]
  have inj : Function.Injective (lift L b) := by
    intro f g h
    funext i
    obtain ⟨x,y,hxy⟩ := onto i
    have e := congrArg (fun u => (u (x,false) (y,false)).2) h
    simpa [lift,hxy] using e
  refine ⟨?_,inj,?_⟩
  · intro f
    refine ⟨⟨?_,?_,?_⟩,by simp,?_⟩
    · rintro ⟨x,i⟩
      simp [lift,ho,bo]
    · rintro ⟨x,i⟩ ⟨y,j⟩
      simp only [lift,hc x y,bc x y]
      rw [Bool.xor_comm i j]
    · rintro ⟨x,i⟩ ⟨y,j⟩
      simp only [lift,hi,bi]
      cases i <;> cases j <;> cases (b x y).elim false f <;> rfl
    · rintro ⟨x,i⟩ ⟨y,j⟩
      simp only [lift,ho,bo]
      cases i <;> cases j <;> rfl
  · intro J _ R h
    choose j p hp using h
    let code := fun f => ((j f,p f (o,true)),fun x => p f (x,false))
    have unique : Function.Injective code := by
      intro f g hfg
      obtain ⟨h0,h1⟩ := Prod.mk.inj hfg
      obtain ⟨hj,hv⟩ := Prod.mk.inj h0
      have pe : p f = p g := by
        apply Equiv.ext
        rintro ⟨x,i⟩
        have e : p f (x,false) = p g (x,false) := congrFun h1 x
        cases i
        · exact e
        · have ef := hp f (o,true) (x,false)
          have eg := hp g (o,true) (x,false)
          rw [flip,hj,hv,e] at ef
          rw [flip] at eg
          exact ef.trans eg.symm
      apply inj
      funext x y
      apply (p g).injective
      have ef := hp f x y
      rw [pe,hj] at ef
      exact ef.trans (hp g x y).symm
    have bound := Fintype.card_le_of_injective code unique
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool] at bound
    simpa only [Nat.mul_comm (Fintype.card A) 2] using bound
