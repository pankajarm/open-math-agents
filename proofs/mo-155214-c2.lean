import OMAStatements.S_mo_155214_c2

open OMA.S_mo_155214_c2

namespace EnriquesDescent

private theorem localProof {A : Type} [CommRing A] (a : A) : localTorsor a := by
  refine ⟨⟨QuadraticAlgebra.basis a 0⟩, ?_⟩
  intro R _ _ f z
  constructor
  · constructor
    · intro hz
      let φ : QuadraticAlgebra A a 0 →+* R := {
        toFun := fun u => f u.re + f u.im * z
        map_zero' := by simp
        map_one' := by change f 1 + f 0 * z = 1; simp
        map_add' := by intros; simp; ring
        map_mul' := by
          intro x y
          simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_add,map_mul,
            zero_mul,add_zero,← hz]
          ring }
      refine ⟨φ, ⟨fun u => by simp [φ], by simp [φ]⟩, ?_⟩
      rintro ψ ⟨he,ht⟩
      apply RingHom.ext
      intro x
      have repr : x = (⟨x.re,0⟩ : QuadraticAlgebra A a 0) + ⟨x.im,0⟩ * ⟨0,1⟩ := by
        ext <;> simp
      change ψ x = f x.re + f x.im * z
      conv_lhs => rw [repr,map_add,map_mul,he,he,ht]
    · rintro ⟨φ,⟨he,ht⟩,_⟩
      have ht2 : (⟨0,1⟩ : QuadraticAlgebra A a 0) ^ 2 = ⟨a,0⟩ := by
        ext <;> simp [sq]
      rw [← ht,← map_pow,ht2,he]
  · intro hz
    have act : ∀ t : R, (z + t) ^ 2 = f a ↔ t ^ 2 = 0 := by
      intro t
      rw [CharTwo.add_sq,hz,add_eq_left]
    refine ⟨act, ?_⟩
    intro w hw
    refine ⟨w-z,⟨(act _).mp (by rw [add_sub_cancel,hw]), add_sub_cancel _ _⟩, ?_⟩
    intro t h
    rw [← h.2,add_sub_cancel_left]

variable {I K : Type} [Field K]

private theorem overlapProof (X : Charts I K) (a : I → K) (g : I → I → K)
    (ha : regular X a) (hg : cocycle X g) (h : ∀ i j, g i j ^ 2 = a j - a i) :
    glue X a g := by
  intro i j
  let u : X.overlap i j := ⟨a i,X.left i j (ha i)⟩
  let v : X.overlap i j := ⟨a j,X.right i j (ha j)⟩
  let t : X.overlap i j := ⟨g i j,hg.1 i j⟩
  refine ⟨u,v,t,rfl,rfl,rfl,?_⟩
  intro R _ _ f z
  have ht : t ^ 2 = v-u := Subtype.ext (h i j)
  rw [CharTwo.add_sq,← map_pow,ht,map_sub]
  refine ⟨?_,fun s => by ring,by ring⟩
  constructor
  · intro hz
    calc
      _ = z ^ 2 + (f v-f u) - (f v-f u) := by ring
      _ = _ := by rw [hz]; ring
  · intro hz
    rw [hz]
    ring

private theorem splitAS [CharP K 2] (X : Charts I K)
    (hroot : ∀ c : K, (∀ i, c ∈ X.O i) → ∃ w : K, (∀ i, w ∈ X.O i) ∧ w ^ 2 - w = c)
    (kill : ∀ g, cocycle X g → ∃ a, regular X a ∧ ∀ i j, g i j ^ 2 = a j - a i)
    (a : I → K) (g : I → I → K) (h : descent X 1 a g) : hasSection X 1 a g := by
  obtain ⟨ha,hg,htrans⟩ := h
  obtain ⟨b,hb,hF⟩ := kill g hg
  let d : I → K := fun i => b i - a i
  have hd : regular X d := fun i => (X.O i).sub_mem (hb i) (ha i)
  have changeChart : ∀ i j, d j - d i = g i j := by
    intro i j
    calc
      _ = (b j - b i) - (a j - a i) := by unfold d; ring
      _ = _ := by rw [← hF,← htrans]; ring
  let c : K := a X.base - (d X.base ^ 2 - d X.base)
  have same : ∀ i, c = a i - (d i ^ 2 - d i) := by
    intro i
    have ha' := htrans X.base i
    rw [← changeChart,one_mul] at ha'
    have hs : (d i - d X.base) ^ 2 = d i ^ 2 - d X.base ^ 2 := by
      rw [CharTwo.sub_eq_add,CharTwo.add_sq,CharTwo.sub_eq_add]
    rw [hs] at ha'
    calc
      _ = a i - (a i - a X.base) - (d X.base ^ 2 - d X.base) := by unfold c; ring
      _ = _ := by rw [← ha']; ring
  have hc : ∀ i, c ∈ X.O i := by
    intro i
    rw [same i]
    exact (X.O i).sub_mem (ha i) ((X.O i).sub_mem ((X.O i).pow_mem (hd i) 2) (hd i))
  obtain ⟨w,hw,hwe⟩ := hroot c hc
  refine ⟨fun i => d i + w,fun i => (X.O i).add_mem (hd i) (hw i), ?_, ?_⟩
  · intro i
    calc
      _ = (d i ^ 2 - d i) + (w ^ 2 - w) := by rw [CharTwo.add_sq]; ring
      _ = _ := by rw [hwe,same i]; ring
  · intro i j
    rw [add_sub_add_right_eq_sub,changeChart]

end EnriquesDescent

open EnriquesDescent in
theorem OMA.solution : type_of% @OMA.S_mo_155214_c2.main := by
  intro I K k _ _ _ _ X ev perfect roots hn kill
  have h := splitAS X roots kill
  refine ⟨h,?_,?_⟩
  · intro d q pg hd he hp cover
    have h2 : d ≠ 2 := by
      intro htwo
      obtain ⟨a,g,hg,hns⟩ := cover htwo
      exact hns (h a g hg)
    omega
  · obtain ⟨g,hg,hne⟩ := hn
    obtain ⟨a,ha,hF⟩ := kill g hg
    refine ⟨a,g,⟨ha,hg,by simpa using hF⟩,overlapProof X a g ha hg hF,?_,?_,?_⟩
    · intro i
      exact ⟨⟨a i,ha i⟩,rfl,localProof _⟩
    · let u : X.O X.base := ⟨a X.base,ha X.base⟩
      obtain ⟨z,hz⟩ := perfect (ev u)
      exact ⟨u,rfl,z,hz,fun y hy => CharTwo.sq_injective (hy.trans hz.symm)⟩
    · rintro ⟨v,hv,_,hv'⟩
      exact hne ⟨v,hv,hv'⟩
