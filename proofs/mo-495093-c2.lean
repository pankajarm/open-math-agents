import OMAStatements.S_mo_495093_c2
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

open OMA.S_mo_495093_c2 Topology

theorem OMA.solution : type_of% @OMA.S_mo_495093_c2.main := by
  classical
  intro G _ _ _ n
  let x₀ : Delta n := ⟨_, single_mem_stdSimplex ℝ (0 : Fin (n+1))⟩
  constructor
  · intro E _ p r cov surj cont base mul torsor
    have cv := convex_stdSimplex ℝ (Fin (n+1))
    let _ : ContractibleSpace (Delta n) := cv.contractibleSpace ⟨x₀.val,x₀.property⟩
    let _ : LocallyPathConnectedSpace (Delta n) := cv.locallyPathConnectedSpace
    obtain ⟨e₀,he⟩ := surj x₀
    obtain ⟨s,⟨_,hs⟩,_⟩ := cov.existsUnique_continuousMap_lifts
      (ContinuousMap.id (Delta n)) x₀ e₀ he
    have section_eq (x : Delta n) : p (s x) = x := congrFun hs x
    let t (z : Delta n × G) := r (s z.1) z.2
    have ht (x : Delta n) (g : G) : p (t (x,g)) = x :=
      (base _ _).trans (section_eq x)
    have ct : Continuous t :=
      cont.comp ((s.continuous.comp continuous_fst).prodMk continuous_snd)
    have bt : Function.Bijective t := by
      constructor
      · rintro ⟨x,g⟩ ⟨y,h⟩ eq
        have xy : x = y := (ht x g).symm.trans ((congrArg p eq).trans (ht y h))
        subst y
        have u := torsor (s x) (t (x,h)) ((section_eq x).trans (ht x h).symm)
        exact Prod.ext rfl (u.unique eq rfl)
      · intro e
        obtain ⟨g,hg,_⟩ := torsor (s (p e)) e (section_eq _)
        exact ⟨(p e,g),hg⟩
    have ot : IsOpenMap t := by
      intro U hu
      have pieces : t '' U = ⋃ g : G, (fun x => t (x,g)) ''
          ((fun x => (x,g)) ⁻¹' U) := by
        ext e
        constructor
        · rintro ⟨⟨x,g⟩,hx,rfl⟩
          exact Set.mem_iUnion.mpr ⟨g,x,hx,rfl⟩
        · intro hh
          obtain ⟨g,x,hx,heq⟩ := Set.mem_iUnion.mp hh
          exact ⟨(x,g),hx,heq⟩
      rw [pieces]
      apply isOpen_iUnion
      intro g
      have o : IsOpenEmbedding (p ∘ fun x => t (x,g)) := by
        have eq : (p ∘ fun x => t (x,g)) = id := funext fun x => ht x g
        rw [eq]
        exact IsOpenEmbedding.id
      exact (cov.isLocalHomeomorph.isOpenEmbedding_of_comp o
        (ct.comp (Continuous.prodMk_left g))).isOpenMap _
          (hu.preimage (Continuous.prodMk_left g))
    refine ⟨(Equiv.ofBijective t bt).toHomeomorphOfContinuousOpen ct ot, ?_⟩
    intro x g
    exact ⟨ht x g, fun h => (mul (s x) g h).symm⟩
  · intro f
    constructor
    · rintro ⟨cf,over,eqv⟩
      let a := (f (x₀,1)).2
      have same (x : Delta n) : (f (x,1)).2 = a :=
        (inferInstance : PreconnectedSpace (Delta n)).constant
          ((cf.comp (Continuous.prodMk_left 1)).snd) (x := x) (y := x₀)
      refine ⟨a, ?_, ?_⟩
      · intro x g
        apply Prod.ext (over x g)
        have h := eqv x 1 g
        rw [one_mul, same] at h
        exact h
      · intro b hb
        have h := congrArg Prod.snd (hb x₀ 1)
        simpa [a] using h.symm
    · rintro ⟨a,ha,_⟩
      refine ⟨?_, fun x g => by rw [ha], fun x g h => by simp [ha,mul_assoc]⟩
      have eq : f = fun z => (z.1,a*z.2) := by
        funext z
        exact ha _ _
      rw [eq]
      have c : Continuous (fun g : G => a*g) := continuous_of_discreteTopology
      exact continuous_fst.prodMk (c.comp continuous_snd)
