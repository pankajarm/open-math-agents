import OMAStatements.S_mo_69806_c2
open OMA.S_mo_69806_c2 Module Projectivization

variable {K X I V : Type} [Field K] [TopologicalSpace X]
  [AddCommGroup V] [Module K V] {r : ℕ} {C : Curve K X I}

private lemma closedInc (E : Bundle C V r) (l : Dual K V) :
    IsClosed (incidence E l) := by
  let f (i : I) (s : V) : X → K := fun x =>
    l (E.frame i (E.coord i x (E.ev x s))) - l s
  have op (i : I) (s : V) : IsOpen {x | x ∈ C.U i ∧ f i s x ≠ 0} := by
    apply C.nonzero i
    exact (C.reg (C.U i)).sub_mem (E.regular i s (l.comp (E.frame i)))
      ((C.reg (C.U i)).algebraMap_mem (l s))
  have eq : (incidence E l)ᶜ = ⋃ i, ⋃ s, {x | x ∈ C.U i ∧ f i s x ≠ 0} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hn
      obtain ⟨i,hi⟩ := C.cover x
      by_contra H
      apply hn
      refine ⟨(l.comp (E.frame i)).comp (E.coord i x).toLinearMap, fun s => ?_⟩
      exact sub_eq_zero.mp (show f i s x = 0 from
        Classical.byContradiction fun h => H ⟨i,s,hi,h⟩)
    · rintro ⟨i,s,hi,hs⟩ ⟨q,hq⟩
      apply hs
      unfold f
      rw [← hq, E.reconstruct i x hi, hq, sub_self]
  rw [← isOpen_compl_iff,eq]
  exact isOpen_iUnion fun i => isOpen_iUnion (op i)

private lemma fiberInc (E : Bundle C V r) (y : Projectivization K (Dual K V)) :
    Prod.fst '' {z | taut E z = y} = incidence E y.rep := by
  ext x
  constructor
  · rintro ⟨⟨x',q⟩,hq,hxx⟩
    change x' = x at hxx
    subst x
    change Projectivization.map (E.ev x').dualMap
      (LinearMap.dualMap_injective_of_surjective (E.gen x')) q = y at hq
    rw [← q.mk_rep, Projectivization.map_mk, ← y.mk_rep] at hq
    obtain ⟨t,ht⟩ := (mk_eq_mk_iff' K _ _ _ _).mp hq.symm
    refine ⟨t • q.rep,fun s => ?_⟩
    exact DFunLike.congr_fun ht s
  · rintro ⟨q,hq⟩
    have hn : q ≠ 0 := by
      intro hz
      apply y.rep_nonzero
      ext s
      rw [← hq,hz]
      rfl
    refine ⟨(x, mk K q hn),?_,rfl⟩
    change Projectivization.map (E.ev x).dualMap
      (LinearMap.dualMap_injective_of_surjective (E.gen x)) (mk K q hn) = y
    rw [Projectivization.map_mk, ← y.mk_rep, mk_eq_mk_iff']
    exact ⟨1,by rw [one_smul]; exact (LinearMap.ext hq).symm⟩

private lemma fiberInj (E : Bundle C V r) (y : Projectivization K (Dual K V)) :
    Set.InjOn Prod.fst {z | taut E z = y} := by
  rintro ⟨x,q⟩ h ⟨x',q'⟩ h' he
  change x = x' at he
  subst x'
  have eq : taut E (x,q) = taut E (x,q') := Eq.trans h (Eq.symm h')
  exact Prod.ext rfl (Projectivization.map_injective (E.ev x).dualMap
    (LinearMap.dualMap_injective_of_surjective (E.gen x)) eq)

private lemma trivialQuot (E : Bundle C V r) (l : Dual K V)
    (hl : l ≠ 0) (hi : incidence E l = Set.univ) : SplitLine E := by
  have he (x : X) : ∃ q : Dual K (Fin r → K), ∀ s, q (E.ev x s) = l s :=
    show x ∈ incidence E l from hi.symm ▸ (Set.mem_univ x)
  choose q hq using he
  obtain ⟨v,hv⟩ : ∃ v, l v ≠ 0 := by
    by_contra! h
    exact hl (LinearMap.ext h)
  refine ⟨q,(l v)⁻¹ • v,fun x => ?_, fun i t => ?_⟩
  · rw [hq, map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  · simp only [hq]
    exact (C.reg (C.U i)).algebraMap_mem (l t)

private lemma sameLinear (E : Bundle C V r) (q : X → Dual K (Fin r → K))
    (h : ∀ i t, (fun x => q x (E.ev x t)) ∈ C.reg (C.U i)) (x₀ x : X) (v : V) :
    q x (E.ev x v) = q x₀ (E.ev x₀ v) := by
  obtain ⟨_,e⟩ := C.proper _ (fun i => h i v)
  exact (e x).trans (e x₀).symm

private lemma criterion [Infinite X] (E : Bundle C V r) :
    (∀ y, Set.Finite {z | taut E z = y}) ↔ ¬ SplitLine E := by
  constructor
  · rintro h ⟨q,s,hs,hq⟩
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    let l := (q x₀).comp (E.ev x₀)
    have hn : l ≠ 0 := by
      intro hz
      have h1 : l s = 1 := hs x₀
      rw [hz] at h1
      exact zero_ne_one h1
    have hz : ∀ x, taut E (x, mk K (q x) (by
        intro e
        have := hs x
        rw [e] at this
        exact zero_ne_one this)) = mk K l hn := by
      intro x
      unfold taut
      rw [Projectivization.map_mk, mk_eq_mk_iff']
      refine ⟨1, ?_⟩
      rw [one_smul]
      exact (LinearMap.ext (sameLinear E q hq x₀ x)).symm
    apply Set.infinite_univ (α := X)
    apply ((h (mk K l hn)).image Prod.fst).subset
    intro x _
    exact ⟨_,hz x,rfl⟩
  · intro he y
    have hne : incidence E y.rep ≠ Set.univ :=
      fun eq => he (trivialQuot E y.rep y.rep_nonzero eq)
    have hf := C.dimOne _ (closedInc E y.rep) hne
    rw [← fiberInc E y] at hf
    exact Set.Finite.of_injOn (Set.mapsTo_image _ _) (fiberInj E y) hf

private lemma obstruction [Infinite X] (E : Bundle C V r) (hg : PositiveGenus C)
    (hz : H1Zero E) : ¬ SplitLine E := by
  rintro ⟨q,s,hs,hq⟩
  obtain ⟨c,hc,hadd,hno⟩ := hg
  let u (i j : I) (x : X) := c i j x • E.ev x s
  have hu (i j : I) : LocalSection E i (C.U i ∩ C.U j) (u i j) := by
    intro l
    have hl := C.restrict _ _ (Set.inter_subset_left (t := C.U j)) _ (E.regular i s l)
    simp only [u, map_smul, smul_eq_mul]
    exact (C.reg (C.U i ∩ C.U j)).mul_mem (hc i j) hl
  have he (i j k : I) (x : X) (hx : x ∈ C.U i ∩ C.U j ∩ C.U k) :
      u i j x + u j k x = u i k x := by
    unfold u
    rw [← add_smul,hadd i j k x hx]
  obtain ⟨b,hb,db⟩ := hz u hu he
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let l := (q x₀).comp (E.ev x₀)
  apply hno
  refine ⟨fun i x => q x (b i x), ?_, ?_⟩
  · intro i
    apply C.localEq (C.U i) _ _ _ (hb i (l.comp (E.frame i)))
    intro x hx
    change q x₀ (E.ev x₀ (E.frame i (E.coord i x (b i x)))) = q x (b i x)
    rw [← sameLinear E q hq x₀ x, E.reconstruct i x hx]
  · intro i j x hx
    change c i j x = q x (b j x) - q x (b i x)
    rw [← map_sub, ← db i j x hx]
    unfold u
    rw [map_smul, hs, smul_eq_mul, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_69806_c2.main := by
  intro K X I V _ _ _ _ _ r C E
  exact ⟨fun y => ⟨closedInc E y.rep, fiberInc E y, fiberInj E y⟩,
    criterion E, fun hg hz => (criterion E).mpr (obstruction E hg hz)⟩
