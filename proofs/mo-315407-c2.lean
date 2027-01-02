import OMAStatements.S_mo_315407_c2
open CategoryTheory OMA.S_mo_315407_c2
open scoped DirectSum

namespace SequenceTests
variable {k : Type} [Field k] {I : Type} (X : I → Seq k) (n : ℕ) (j : ℤ)

private lemma value {Y : Seq k} {r : ℕ} {z : ℤ} (f : Entry Y r z) (a : R k r) :
    f a = a • f 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

private lemma finite (f : Entry (sumSeq X) n j) :
    ∃ S : Finset I, ∀ i ∉ S, proj X n j i f = 0 := by
  classical
  let y : ⨁ i, (X i n).X j := f 1
  refine ⟨y.support, fun i hi => ?_⟩
  have h : proj X n j i f 1 = 0 := by
    change y i = 0
    exact not_ne_iff.mp (fun h => hi (DFinsupp.mem_support_iff.mpr h))
  apply LinearMap.ext
  intro a
  rw [value, h, smul_zero]
  rfl

private lemma glue (S : Finset I) (f : ∀ i, Entry (X i) n j) :
    ∃ u : Entry (sumSeq X) n j, (∀ i ∈ S, proj X n j i u = f i) ∧
      ∀ i ∉ S, proj X n j i u = 0 := by
  classical
  let y : ⨁ i, (X i n).X j := DFinsupp.mk S (fun i => f i 1)
  let u : Entry (sumSeq X) n j := LinearMap.toSpanSingleton _ _ y
  have he (i : I) : proj X n j i u 1 = y i := by
    change (DirectSum.component (R k n) I (fun a => (X a n).X j) i) ((1 : R k n) • y) = _
    rw [one_smul]
    rfl
  refine ⟨u,fun i hi => ?_,fun i hi => ?_⟩
  · apply LinearMap.ext
    intro a
    rw [value,value (f i),he]
    exact congrArg (fun z : (X i n).X j => a • z) (DFinsupp.mk_of_mem hi)
  · apply LinearMap.ext
    intro a
    rw [value,he,show y i = 0 from DFinsupp.mk_of_notMem hi,smul_zero]
    rfl

private lemma isCycle (f : Entry (sumSeq X) n j) :
    Cycle (sumSeq X) n j f ↔ ∀ i, Cycle (X i) n j (proj X n j i f) := by
  constructor
  · intro h i a
    exact congrArg (DirectSum.component (R k n) I (fun a => (X a n).X (j+1)) i) (h a)
  · intro h a
    apply DFinsupp.ext
    intro i
    exact h i a

private lemma homotopy (f g : Entry (sumSeq X) n j) :
    Homotopic (sumSeq X) n j f g ↔
    ∀ i, Homotopic (X i) n j (proj X n j i f) (proj X n j i g) := by
  classical
  constructor
  · rintro ⟨h,he⟩ i
    refine ⟨proj X n (j-1) i h,fun a => ?_⟩
    exact congrArg (DirectSum.component (R k n) I (fun i => (X i n).X j) i) (he a)
  intro hh
  choose h he using hh
  obtain ⟨S,hS⟩ := finite X n j f
  obtain ⟨T,hT⟩ := finite X n j g
  obtain ⟨u,hu,hz⟩ := glue X n (j-1) (S ∪ T) h
  refine ⟨u,fun a => ?_⟩
  apply DFinsupp.ext
  intro i
  change ((X i n).d (j-1) j).hom (proj X n (j-1) i u a) =
    proj X n j i f a - proj X n j i g a
  by_cases hi : i ∈ S ∪ T
  · rw [hu i hi]
    exact he i a
  · rw [hz i hi,hS i (fun h => hi (Finset.mem_union_left T h)),
        hT i (fun h => hi (Finset.mem_union_right S h))]
    simp

private lemma criterion (Y : Seq k) :
    (Y n).ExactAt j ↔ Function.Exact ((Y n).d (j-1) j).hom ((Y n).d j (j+1)).hom := by
  rw [(Y n).exactAt_iff' (j-1) j (j+1) (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  rfl

private lemma detect (U : Set (ℕ × ℤ)) : Detects k U ↔ U = Set.univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    rintro ⟨r,z⟩
    by_contra hnot
    let Y : Seq k := fun m =>
      { X := fun t => if (m,t) = (r,z) then ModuleCat.of (R k m) (R k m)
                      else ModuleCat.of (R k m) PUnit
        d := fun _ _ => 0
        shape := fun _ _ _ => rfl
        d_comp_d' := fun _ _ _ _ _ => CategoryTheory.Limits.zero_comp }
    have h0 (m : ℕ) (t : ℤ) (ht : (m,t) ∈ U) :
        Subsingleton ((Y m).X t) := by
      have hn : (m,t) ≠ (r,z) := fun e => hnot (e ▸ ht)
      dsimp [Y]
      rw [if_neg hn]
      exact inferInstanceAs (Subsingleton PUnit)
    have he := h Y (fun m t ht f _ => ⟨0,fun _ => @Subsingleton.elim _ (h0 m t ht) _ _⟩) r z
    have e := (criterion r z Y).mp he
    have hn : Nontrivial ((Y r).X z) := by
      dsimp [Y]
      rw [if_pos rfl]
      exact inferInstanceAs (Nontrivial (R k r))
    obtain ⟨x,hx⟩ := exists_ne (0 : (Y r).X z)
    obtain ⟨y,hy⟩ := (e x).mp rfl
    exact hx hy.symm
  · rintro rfl Y ht r z
    rw [criterion]
    intro x
    constructor
    · intro hx
      let f : Entry Y r z := LinearMap.toSpanSingleton _ _ x
      have hf : Cycle Y r z f := by
        intro a
        change ((Y r).d z (z+1)).hom (a • x) = 0
        rw [map_smul,hx,smul_zero]
      obtain ⟨h,he⟩ := ht r z (Set.mem_univ _) f hf
      refine ⟨h 1,?_⟩
      simpa [f] using he 1
    · rintro ⟨y,rfl⟩
      change ((Y r).d (z-1) z ≫ (Y r).d z (z+1)).hom y = 0
      rw [HomologicalComplex.d_comp_d,ModuleCat.hom_zero]
      rfl

end SequenceTests

open SequenceTests

theorem OMA.solution : type_of% @OMA.S_mo_315407_c2.main := by
  intro k _
  refine ⟨fun U => detect U, fun I X n j => ?_⟩
  refine ⟨fun f hf => ⟨(isCycle X n j f).mp hf,finite X n j f⟩,?_,homotopy X n j⟩
  rintro f hf ⟨S,hS⟩
  obtain ⟨u,hu,hz⟩ := glue X n j S f
  have e (i : I) : proj X n j i u = f i := by
    by_cases hi : i ∈ S
    · exact hu i hi
    · exact (hz i hi).trans (hS i hi).symm
  refine ⟨u,(isCycle X n j u).mpr (fun i => ?_),e⟩
  rw [e]
  exact hf i

