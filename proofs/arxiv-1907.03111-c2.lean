import OMAStatements.S_arxiv_1907_03111_c2
import Mathlib.Order.Basic

open OMA.S_arxiv_1907_03111_c2

private theorem reflC {K : Type} [LinearOrder K] (k : K) (x : Branch K) :
    cyl k x x := fun _ _ => rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_03111_c2.main := by
  intro K I _ φ hinj image cont
  have pull : ∀ i A, meager A → meager (fun x => A (φ i x)) := by
    rintro i A ⟨B,hb,cover⟩
    refine ⟨fun m x => B m (φ i x),?_,fun x hx => cover _ hx⟩
    intro m k x
    obtain ⟨l,y,im⟩ := image i k x
    obtain ⟨r,z,hz⟩ := hb m l y
    obtain ⟨w,_,he⟩ := (im z).mp (hz z (reflC r z)).1
    subst z
    obtain ⟨u,hu⟩ := cont i r w
    refine ⟨u,w,?_⟩
    intro v hv
    obtain ⟨h₁,h₂⟩ := hz _ (hu v hv)
    obtain ⟨t,ht,e⟩ := (im _).mp h₁
    exact ⟨(hinj _ _ _ _ e).2 ▸ ht,h₂⟩
  have glue : ∀ A : I → Branch K → Prop, (∀ i, meager (A i)) →
      meager (fun x => ∃ i y, A i y ∧ φ i y = x) := by
    intro A hA
    let B := fun i => Classical.choose (hA i)
    have hb : ∀ i, (∀ m, nowhere (B i m)) ∧ ∀ x, A i x → ∃ m, B i m x :=
      fun i => Classical.choose_spec (hA i)
    refine ⟨fun m x => ∃ i y, B i m y ∧ φ i y = x,?_,?_⟩
    · intro m k x
      by_cases h : ∃ i y, cyl k x (φ i y)
      · obtain ⟨i,y,hy⟩ := h
        obtain ⟨u,hu⟩ := cont i k y
        obtain ⟨r,z,hz⟩ := (hb i).1 m u y
        obtain ⟨l,w,im⟩ := image i r z
        refine ⟨l,w,?_⟩
        intro v hv
        obtain ⟨a,ha,rfl⟩ := (im v).mp hv
        obtain ⟨ha₁,ha₂⟩ := hz a ha
        refine ⟨fun j hj => (hy j hj).trans (hu a ha₁ j hj),?_⟩
        rintro ⟨j,b,hb',e⟩
        obtain ⟨rfl,rfl⟩ := hinj _ _ _ _ e
        exact ha₂ hb'
      · refine ⟨k,x,fun z hz => ⟨hz,?_⟩⟩
        rintro ⟨i,y,_,rfl⟩
        exact h ⟨i,y,hz⟩
    · rintro x ⟨i,y,hy,rfl⟩
      obtain ⟨m,hm⟩ := (hb i).2 y hy
      exact ⟨m,i,y,hm,rfl⟩
  refine ⟨pull,glue,?_⟩
  intro J hj F hf
  have miss : ∀ i, ∃ A, meager A ∧ ∀ j : J i, ∃ x, A x ∧ ¬F ⟨i,j⟩ (φ i x) :=
    fun i => hj i (fun j x => F ⟨i,j⟩ (φ i x)) (fun j => pull i _ (hf _))
  let A := fun i => Classical.choose (miss i)
  refine ⟨_,glue A (fun i => (Classical.choose_spec (miss i)).1),?_⟩
  rintro ⟨i,j⟩
  obtain ⟨x,hx,h⟩ := (Classical.choose_spec (miss i)).2 j
  exact ⟨φ i x,⟨i,x,hx,rfl⟩,h⟩
