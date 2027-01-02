import OMAStatements.S_mo_279339_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_279339_c2

variable {X : Type} [TopologicalSpace X]

private theorem lattice (e : Energy X) (u v : Vec X) (hu : e.dom u) (hv : e.dom v) :
    e.a (v + pos (u-v)) (v + pos (u-v)) + e.a (u - pos (u-v)) (u - pos (u-v)) =
    e.a u u + e.a v v := by
  let p := pos (u-v)
  let m := pos (v-u)
  let w := u-p
  have hp : e.dom p := e.plus _ (e.sub _ _ hu hv)
  have hm : e.dom m := e.plus _ (e.sub _ _ hv hu)
  have hw : e.dom w := e.sub _ _ hu hp
  have hup : w + p = u := sub_add_cancel u p
  have hvm : w + m = v := by
    funext x
    simp only [w,p,m,pos,Pi.add_apply,Pi.sub_apply]
    rcases le_total (u x) (v x) with h|h
    · rw [max_eq_right (by linarith : u x - v x ≤ 0),
        max_eq_left (by linarith : 0 ≤ v x - u x)]
      linarith
    · rw [max_eq_left (by linarith : 0 ≤ u x - v x),
        max_eq_right (by linarith : v x - u x ≤ 0)]
      linarith
  have hz : e.a p m = 0 := by
    simpa only [p,m,neg_sub] using e.disjoint _ (e.sub _ _ hu hv)
  have hy : e.a m p = 0 := by
    simpa only [p,m,neg_sub] using e.disjoint _ (e.sub _ _ hv hu)
  have hsplit (x y) (hx : e.dom x) (hy' : e.dom y) :
      e.a (x+y) (x+y) = e.a x x + e.a x y + (e.a y x + e.a y y) := by
    rw [e.addL x y _ hx hy' (e.add _ _ hx hy'),e.addR x y _ hx hy' hx,
      e.addR x y _ hx hy' hy']
  change e.a (v+p) (v+p) + e.a w w = e.a u u + e.a v v
  have hpv := e.addL w m p hw hm hp
  have hpv' := e.addR w m p hw hm hp
  rw [hvm] at hpv hpv'
  have hup' := hsplit w p hw hp
  rw [hup] at hup'
  rw [hsplit _ _ hv hp]
  linarith

private theorem pairTests (N : Set X → Prop) (e : Energy X)
    (hn : ∀ Z W, N Z → N W → N (Z ∪ W)) {A B : Set X} {a b : ℝ}
    (ha : a ∈ costs N e A) (hb : b ∈ costs N e B) :
    ∃ s ∈ costs N e (A ∪ B), ∃ t ∈ costs N e (A ∩ B), s+t = a+b := by
  rcases ha with ⟨u,⟨hu,U,Z,hU,hAU,hZ,htu⟩,rfl⟩
  rcases hb with ⟨v,⟨hv,V,W,hV,hBV,hW,htv⟩,rfl⟩
  have hp := e.plus _ (e.sub _ _ hu hv)
  refine ⟨_, ⟨v + pos (u-v), ⟨e.add _ _ hv hp,U ∪ V,Z ∪ W,hU.union hV,
    Set.union_subset_union hAU hBV,hn Z W hZ hW,?_⟩, rfl⟩,
    _, ⟨u - pos (u-v), ⟨e.sub _ _ hu hp,U ∩ V,Z ∪ W,hU.inter hV,
    Set.inter_subset_inter hAU hBV,hn Z W hZ hW,?_⟩,rfl⟩, lattice e u v hu hv⟩
  · intro x hx hz
    change 1 ≤ v x + max (u x - v x) 0
    rcases hx with hx|hx
    · linarith [htu x hx (fun h => hz (.inl h)),le_max_left (u x - v x) 0]
    · linarith [htv x hx (fun h => hz (.inr h)),le_max_right (u x - v x) 0]
  · intro x hx hz
    change 1 ≤ u x - max (u x - v x) 0
    rw [le_sub_comm]
    exact max_le (by linarith [htv x hx.2 (fun h => hz (.inr h))])
      (by linarith [htu x hx.1 (fun h => hz (.inl h))])

theorem OMA.solution : type_of% @OMA.S_mo_279339_c2.main := by
  intro X _ N e hn A B hA hB
  have lower (S : Set X) : ∀ a ∈ costs N e S, 0 ≤ a := by
    rintro _ ⟨u,hu,rfl⟩
    exact e.nonneg u hu.1
  have capLe (S : Set X) {a} (ha : a ∈ costs N e S) : cap N e S ≤ a :=
    csInf_le ⟨0,fun _ h => lower S _ h⟩ ha
  obtain ⟨s,hs,t,ht,_⟩ := pairTests N e hn hA.choose_spec hB.choose_spec
  refine ⟨le_csInf hA (lower A), ?_, ⟨s,hs⟩, ⟨t,ht⟩, ?_⟩
  · intro hsub
    apply le_csInf hB
    rintro _ ⟨u,⟨hu,U,Z,hU,hBU,hZ,htu⟩,rfl⟩
    exact capLe A ⟨u,⟨hu,U,Z,hU,Set.Subset.trans hsub hBU,hZ,htu⟩,rfl⟩
  · apply sub_le_iff_le_add.mp
    apply le_csInf hA
    intro a ha
    rw [sub_le_comm]
    apply le_csInf hB
    intro b hb
    obtain ⟨c,hc,d,hd,hcd⟩ := pairTests N e hn ha hb
    linarith [capLe _ hc,capLe _ hd]
