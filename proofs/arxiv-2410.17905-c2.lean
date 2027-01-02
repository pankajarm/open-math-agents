import OMAStatements.S_arxiv_2410_17905_c2
import Mathlib.Topology.Neighborhoods
import Mathlib.Algebra.Group.Prod

open OMA.S_arxiv_2410_17905_c2

variable {H K : Type} [Group H] [Group K] {k : TopologicalSpace K}
  {t u : TopologicalSpace (H × K)}

private theorem opened {G : Type} {T : TopologicalSpace G} {W : Set G}
    (h : ∀ x ∈ W, ∃ U, T.IsOpen U ∧ x ∈ U ∧ U ⊆ W) : T.IsOpen W := by
  let _ := T
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨U,hu,e,s⟩ := h x hx
  exact mem_nhds_iff.mpr ⟨U,s,hu,e⟩

private theorem conjOpen (ht : admissible k t) (z : K) (W : Set (H × K))
    (hw : t.IsOpen W) : t.IsOpen {x : H × K | ((1:H),x.2*z*x.2⁻¹) ∈ W} := by
  apply opened
  intro x hx
  have e : ∀ y : H × K, y*(1,z)*y⁻¹ = ((1:H),y.2*z*y.2⁻¹) := by
    intro y
    apply Prod.ext <;> simp
  obtain ⟨U,V,hu,hv,hU,hV,d⟩ := ht.div (x*(1,z)) x W hw (by change x*(1,z)*x⁻¹ ∈ W; rw [e]; exact hx)
  obtain ⟨A,B,ha,_,hA,hB,m⟩ := ht.mul x (1,z) U hu hU
  refine ⟨A ∩ V,t.isOpen_inter _ _ ha hv,⟨hA,hV⟩,?_⟩
  rintro y ⟨ya,yv⟩
  change ((1:H),y.2*z*y.2⁻¹) ∈ W
  rw [← e]
  exact d _ (m _ ya _ hB) _ yv

private theorem reconstruct (ht : admissible k t) (hu : admissible k u)
    (proj : ∀ W, k.IsOpen W → t.IsOpen {x : H × K | x.2 ∈ W})
    (same : ∀ X, traceH u X → traceH t X) :
    ∀ W, u.IsOpen W → t.IsOpen W := by
  intro W hw
  apply opened
  intro x hx
  obtain ⟨A,B,ha,hb,hA,hB,m⟩ :=
    hu.mul (x.1,1) (1,x.2) W hw (by simpa using hx)
  obtain ⟨C,hc,eq⟩ := same {h | (h,1) ∈ A} ⟨A,ha,fun _ => Iff.rfl⟩
  have e : ∀ y : H × K, y * (1,y.2)⁻¹ = (y.1,1) := by
    intro y
    apply Prod.ext <;> simp
  obtain ⟨D,E,hd,he,hD,hE,p⟩ := ht.div x (1,x.2) C hc
    (by change x*(1,x.2)⁻¹ ∈ C; rw [e]; exact (eq _).mpr hA)
  let F := {z : K | ((1:H),z) ∈ E} ∩ {z : K | ((1:H),z) ∈ B}
  have hf := k.isOpen_inter _ _ (ht.incl _ he) (hu.incl _ hb)
  refine ⟨D ∩ {y | y.2 ∈ F}, t.isOpen_inter _ _ hd (proj _ hf),
    ⟨hD,hE,hB⟩,?_⟩
  rintro y ⟨yd,ye,yb⟩
  have h : y*(1,y.2)⁻¹ ∈ C := p _ yd (1,y.2) ye
  rw [e] at h
  have hy := m (y.1,1) ((eq _).mp h) (1,y.2) yb
  simpa using hy

set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17905_c2.main := by
  classical
  intro H K _ _ k compact center
  have quotient : ∀ t : TopologicalSpace (H × K), admissible k t →
      ∀ W : Set K, t.IsOpen {x | x.2 ∈ W} ↔ k.IsOpen W := by
    intro t ht W
    constructor
    · exact fun e => ht.incl _ e
    intro hw
    apply opened
    intro x hx
    have pieces : ∀ z : K, ∃ U V, t.IsOpen U ∧ k.IsOpen V ∧ x ∈ U ∧ z ∈ V ∧
        ∀ y ∈ U, y.2 ∈ V → y.2 ∈ W := by
      intro z
      by_cases hz : z ∈ W
      · exact ⟨Set.univ,W,t.isOpen_univ,hw,Set.mem_univ _,hz,fun _ _ h => h⟩
      obtain ⟨a,ha⟩ := center x.2 z (fun e => hz (e ▸ (show x.2 ∈ W from hx)))
      obtain ⟨A,B,ao,bo,xa,zb,dis⟩ :=
        ht.sep (1,x.2*a*x.2⁻¹) (1,z*a*z⁻¹) (fun e => ha (congrArg Prod.snd e))
      refine ⟨_,_,conjOpen ht a A ao,ht.incl _ (conjOpen ht a B bo),xa,zb,?_⟩
      intro y ey byy
      exact False.elim (dis (1,y.2*a*y.2⁻¹) ey byy)
    choose U V E using pieces
    obtain ⟨s,cover⟩ := compact V (fun z => ⟨(E z).2.1,(E z).2.2.2.1⟩)
    let _ := t
    refine ⟨⋂ z ∈ s, U z,isOpen_biInter_finset (fun z _ => (E z).1),
      Set.mem_iInter₂.mpr (fun z _ => (E z).2.2.1),?_⟩
    intro y hy
    obtain ⟨z,hz,yz⟩ := cover y.2
    exact (E z).2.2.2.2 y (Set.mem_iInter₂.mp hy z hz) yz
  refine ⟨quotient,?_⟩
  intro t u ht hu same
  apply TopologicalSpace.ext_iff.mpr
  intro W
  exact ⟨reconstruct hu ht (fun w => (quotient u hu w).mpr) (fun X => (same X).mp) W,
    reconstruct ht hu (fun w => (quotient t ht w).mpr) (fun X => (same X).mpr) W⟩
