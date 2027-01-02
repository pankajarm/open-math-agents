import OMAStatements.S_mo_193721_c2

open OMA.S_mo_193721_c2
open scoped Topology Topology.Homotopy unitInterval

private lemma exhaust (A : Type) [Group A] [Countable A] :
    ∃ G : ℕ → Subgroup A, Monotone G ∧ (∀ n, (G n).FG) ∧
      (∀ a : A, ∃ n, a ∈ G n) ∧ colimitProperty G := by
  classical
  obtain ⟨f,hf⟩ := exists_surjective_nat A
  let s := fun n => (Finset.range n).image f
  let G := fun n => Subgroup.closure (s n : Set A)
  have mono : Monotone G := by
    intro n m h
    apply Subgroup.closure_mono
    exact Finset.coe_subset.mpr (Finset.image_mono f (Finset.range_mono h))
  have all : ∀ a : A, ∃ n, a ∈ G n := by
    intro a
    obtain ⟨n,rfl⟩ := hf a
    exact ⟨n+1,Subgroup.subset_closure (Finset.mem_image.mpr
      ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self n),rfl⟩)⟩
  refine ⟨G,mono,fun n => ⟨s n,rfl⟩,all,?_⟩
  intro B _ u hc
  choose t ht using all
  let v := fun a => u (t a) ⟨a, ht a⟩
  have hv (a : A) (n : ℕ) (h : a ∈ G n) : v a = u n ⟨a,h⟩ := by
    rcases le_total (t a) n with hn|hn
    · exact hc _ _ hn a _ _
    · exact (hc _ _ hn a _ _).symm
  have hm (a b : A) : v (a*b) = v a * v b := by
    let n := max (t a) (t b)
    have ha : a ∈ G n := mono (le_max_left _ _) (ht a)
    have hb : b ∈ G n := mono (le_max_right _ _) (ht b)
    rw [hv (a*b) n ((G n).mul_mem ha hb), hv a n ha, hv b n hb]
    exact map_mul (u n) ⟨a,ha⟩ ⟨b,hb⟩
  have ho : v 1 = 1 := (hv 1 0 (G 0).one_mem).trans (map_one (u 0))
  refine ⟨⟨⟨v,ho⟩,hm⟩,fun n a => hv _ n a.property,?_⟩
  intro w hw
  ext a
  exact hw (t a) ⟨a,ht a⟩

private lemma connectedLoops {X N : Type} [TopologicalSpace X] (x : X)
    (h : Subsingleton (HomotopyGroup N X x)) : PathConnectedSpace (Ω^ N X x) := by
  refine ⟨⟨GenLoop.const⟩,?_⟩
  intro p q
  have he : (⟦p⟧ : HomotopyGroup N X x) = ⟦q⟧ := h.elim _ _
  obtain ⟨F⟩ : GenLoop.Homotopic p q := Quotient.exact he
  have bd (t : I) : F.toContinuousMap.curry t ∈ GenLoop N X x := by
    intro y hy
    exact (F.eq_fst t hy).trans (p.property y hy)
  refine ⟨{ toFun := fun t => ⟨F.toContinuousMap.curry t, bd t⟩
            continuous_toFun := F.toContinuousMap.curry.continuous.subtype_mk bd
            source' := ?_
            target' := ?_ }⟩
  · apply GenLoop.ext
    exact fun y => F.apply_zero y
  · apply GenLoop.ext
    exact fun y => F.apply_one y

private lemma vanish {X N : Type} [TopologicalSpace X] (x : X)
    [PathConnectedSpace (Ω^ N X x)] : Subsingleton (HomotopyGroup N X x) := by
  constructor
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro p q
  obtain ⟨γ⟩ := PathConnectedSpace.joined p q
  apply Quotient.sound
  change GenLoop.Homotopic p q
  refine ⟨⟨⟨⟨fun t => γ t.1 t.2, by fun_prop⟩, ?_, ?_⟩, ?_⟩⟩
  · intro t
    simp
  · intro t
    simp
  · intro t y hy
    exact (GenLoop.boundary (γ t) y hy).trans (GenLoop.boundary p y hy).symm

theorem OMA.solution : type_of% @OMA.S_mo_193721_c2.main := by
  rintro i _ X _ _ x ⟨a,b,h⟩ hc hi hs
  constructor
  · intro Y _ y
    exact ⟨fun e => h (e.injective (by rw [map_mul, map_mul, mul_comm]))⟩
  intro L o A
  let e : π_ (i+1) X x ≃ A := homotopyGroupEquivFundamentalGroup (0 : Fin (i+1))
  have : Countable A := e.surjective.countable
  have ax : Fin i ≃ Axes i := finSuccAboveEquiv 0
  have := connectedLoops x (hs i le_rfl (by omega))
  let u := GenLoop.congr x ax
  refine ⟨u.surjective.pathConnectedSpace u.continuous,?_,e.infinite_iff.mp hi,exhaust A⟩
  intro k hk
  have := connectedLoops x (hs (k+i) (by omega) (by omega))
  let d : Fin (k+i) ≃ Fin k ⊕ Axes i :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) ax)
  let v : Ω^ (Fin (k+i)) X x ≃ₜ Ω^ (Fin k) L o :=
    (GenLoop.congr x d).trans (GenLoop.genLoopGenLoopEquiv x).symm
  have := v.surjective.pathConnectedSpace v.continuous
  exact vanish o
