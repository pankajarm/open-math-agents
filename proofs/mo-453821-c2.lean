import OMAStatements.S_mo_453821_c2
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Function

open OMA.S_mo_453821_c2

theorem OMA.solution : type_of% @OMA.S_mo_453821_c2.main := by
  intro R _ N A B na ab p hp pp k u v full
  let lift (y : R) := ∑ i, (u i : R) * y * (v i : R)
  have detect (x y : R) (h : ∀ b ∈ N, x * (b * p) = y * (b * p)) : x = y := by
    calc
      x = x * ∑ i, (u i : R) * p * (v i : R) := by rw [full,mul_one]
      _ = y * ∑ i, (u i : R) * p * (v i : R) := by
        rw [Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_assoc, h _ (u i).property, mul_assoc]
      _ = y := by rw [full,mul_one]
  have bij (D : Subring R) (nd : N ≤ D) :
      Set.BijOn (fun x => x * p) (rel N D) (corner N D p) := by
    constructor
    · intro x hx
      have com := Subring.mem_centralizer_iff.mp hx.2
      refine ⟨D.mul_mem hx.1 (nd hp),?_,?_,?_⟩
      · rw [← mul_assoc,com p hp,mul_assoc,pp]
      · rw [mul_assoc,pp]
      · intro a ha
        have e := com (p*a*p) (N.mul_mem (N.mul_mem hp ha) hp)
        change p * a * p * (x * p) = x * p * (p * a * p)
        rw [← mul_assoc, e]
        simp only [mul_assoc,pp]
        rw [← mul_assoc p p,pp]
    constructor
    · intro x hx y hy h
      apply detect
      intro b hb
      change x * p = y * p at h
      rw [← mul_assoc,← Subring.mem_centralizer_iff.mp hx.2 b hb,mul_assoc,h,
        ← mul_assoc,Subring.mem_centralizer_iff.mp hy.2 b hb,mul_assoc]
    · intro y hy
      obtain ⟨mem,py,yp,comm⟩ := hy
      have law (b : R) (hb : b ∈ N) : lift y * (b * p) = b * y := by
        have swap (a : R) (ha : a ∈ N) : y * a * p = p * a * y := by
          have e := comm a ha
          rw [mul_assoc (p*a),py,← mul_assoc y,← mul_assoc y,yp] at e
          exact e.symm
        calc
          lift y * (b * p) = (∑ i, (u i : R) * p * (v i : R)) * (b * y) := by
            unfold lift
            rw [Finset.sum_mul,Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            have e := congrArg (fun z => (u i : R) * z)
              (swap _ (N.mul_mem (v i).property hb))
            simpa only [mul_assoc] using e
          _ = b * y := by rw [full,one_mul]
      refine ⟨lift y,⟨?_,Subring.mem_centralizer_iff.mpr ?_⟩,?_⟩
      · exact D.sum_mem fun i _ => D.mul_mem (D.mul_mem (nd (u i).property) mem)
          (nd (v i).property)
      · intro a ha
        apply detect
        intro b hb
        rw [mul_assoc,law b hb,mul_assoc,← mul_assoc a b p,law _ (N.mul_mem ha hb),mul_assoc]
      · simpa using law 1 N.one_mem
  have ca := bij A na
  have cb := bij B (na.trans ab)
  refine ⟨ca,?_⟩
  intro e he
  have mulcut {x y : R} (hy : y ∈ rel N A) :
      x * p * (e * p) * (y * p) = x * e * y * p := by
    have a := Subring.mem_centralizer_iff.mp he.2 p hp
    have b := Subring.mem_centralizer_iff.mp hy.2 p hp
    rw [← mul_assoc (x*p),mul_assoc x p e,a,← mul_assoc x e,
      mul_assoc (x*e),pp,← mul_assoc, mul_assoc (x*e) p y,b]
    simp only [mul_assoc,pp]
  constructor
  · intro h z hz
    obtain ⟨w,hw,rfl⟩ := cb.2.2 hz
    obtain ⟨n,x,y,hxy,rfl⟩ := h w hw
    refine ⟨n,fun i => x i * p,fun i => y i * p,
      fun i => ⟨ca.1 (hxy i).1,ca.1 (hxy i).2⟩,?_⟩
    dsimp only
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mulcut (hxy i).2
  · intro h z hz
    obtain ⟨n,x,y,hxy,hz'⟩ := h _ (cb.1 hz)
    choose a ha ea using fun i => ca.2.2 (hxy i).1
    choose b hb eb using fun i => ca.2.2 (hxy i).2
    refine ⟨n,a,b,fun i => ⟨ha i,hb i⟩,cb.2.1 ?_ hz ?_⟩
    · have inc : rel N A ≤ rel N B := fun t ht => ⟨ab ht.1,ht.2⟩
      exact (rel N B).sum_mem fun i _ =>
        (rel N B).mul_mem ((rel N B).mul_mem (inc (ha i)) he) (inc (hb i))
    · refine Eq.trans ?_ hz'
      dsimp only
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [← ea i,← eb i]
      exact (mulcut (hb i)).symm
