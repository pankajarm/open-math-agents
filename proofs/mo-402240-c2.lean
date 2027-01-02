import OMAStatements.S_mo_402240_c2
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open OMA.S_mo_402240_c2

private theorem signEq {n : ℕ} (u : Dir n) (z : Sphere n) :
    reflS u z = reflS (opp u) z := by
  cases z with
  | none => rfl
  | some x =>
    apply congrArg some
    funext i
    simp [opp,neg_mul,Finset.sum_neg_distrib]

theorem OMA.solution : type_of% @OMA.S_mo_402240_c2.main := by
  intro n I Y _ _ _ _ e o t p σ shrink ref cs a b c sur ch x y z
  have nz (u : Dir n) (w : Vec n) : reflS u (some w) ≠ none := by
    simp [reflS]
  refine ⟨⟨some 0,nz e _,nz e _⟩,?_⟩
  let f := fun d : Dir n × I × Y => reflS d.1 (σ d.2)
  let g := fun d : Dir n × I × Y => reflS e (σ d.2)
  let h := fun d : I × I × Y => reflS e (σ (shrink (d.1,d.2.1),d.2.2))
  let w : Raw n I Y → Sphere n := Sum.elim (Sum.elim f h) (Sum.elim g h)
  have cf : Continuous f := ref.comp (continuous_fst.prodMk (cs.comp continuous_snd))
  have cg : Continuous g := ref.comp (continuous_const.prodMk (cs.comp continuous_snd))
  have hh : Continuous h := by
    have ck : Continuous (fun d : I × I × Y => shrink (d.1,d.2.1)) :=
      ch.comp (continuous_fst.prodMk continuous_snd.fst)
    exact ref.comp (continuous_const.prodMk (cs.comp (ck.prodMk continuous_snd.snd)))
  have cw : Continuous w := (cf.sumElim hh).sumElim (cg.sumElim hh)
  have eq : ∀ i j, Glue e o t p i j → w i = w j := by
    intro i j rel
    cases rel with
    | sign d u r q => cases d; exact signEq _ _; rfl
    | mid u q => change reflS u (σ (t,q)) = reflS e (σ (t,q)); rw [b]; rfl
    | turn => rfl
    | attach d r q =>
      cases d <;> change reflS e (σ (r,q)) = reflS e (σ (shrink (o,r),q)) <;> rw [x]
    | pole d u q => cases d <;> simp [w,f,g,face,a,reflS]
    | seam d u r => cases d <;> simp [w,f,g,face,c,reflS]
    | endpole d s q => cases d <;> simp [w,f,h,strip,face,z,a,reflS]
    | endseam d s r => cases d <;> simp [w,f,h,strip,face,c,reflS]
    | tip d r q => cases d <;> simp [w,f,h,strip,face,y,a,reflS]
  refine ⟨Quot.lift w eq,continuous_quot_lift eq cw,?_,fun _ _ _ => rfl,
    fun _ _ _ => rfl,?_,?_⟩
  · change reflS e (σ (o,p)) = none
    rw [a]; rfl
  · intro d s r q
    cases d <;> rfl
  obtain ⟨⟨r,q⟩,k⟩ := sur (some 0)
  refine ⟨r,q,?_⟩
  change reflS e (σ (r,q)) ≠ none
  rw [k]
  exact nz _ _
