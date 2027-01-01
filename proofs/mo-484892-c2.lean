import OMAStatements.S_mo_484892_c2
import Mathlib.GroupTheory.Index
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.Topology.MetricSpace.Basic

open OMA.S_mo_484892_c2 CategoryTheory CategoryTheory.Limits

private lemma assembleVC {G : Type} [Group G] (g : G)
    (h : (Subgroup.zpowers g).FiniteIndex) : Assembly G := by
  let t : Orb G := ⟨⊤, g, Subgroup.mem_top g, Subgroup.isFiniteRelIndex_top_iff.mpr h⟩
  have ss : Subsingleton (G ⧸ t.K) := by
    change Subsingleton (G ⧸ (⊤ : Subgroup G))
    simp
  let point (P : Orb G) : P ⟶ t :=
    (⟨fun _ => QuotientGroup.mk (1 : G), fun _ _ => ss.elim _ _⟩ : Equivariant P t)
  have uniq (P : Orb G) (a : P ⟶ t) : a = point P := by
    change Equivariant P t at a
    obtain ⟨f,hf⟩ := a
    have h : f = (fun _ => (QuotientGroup.mk (1 : G) : G ⧸ t.K)) := funext fun _ => ss.elim _ _
    subst f
    rfl
  let ht := IsTerminal.ofUniqueHom point uniq
  refine ⟨t,rfl,ht,?_⟩
  intro D _ F _
  rw [colimit.desc]
  exact (colimit.isColimit F).nonempty_isColimit_iff_isIso_desc.mp
    ⟨colimitOfDiagramTerminal ht F⟩

theorem OMA.solution : type_of% @OMA.S_mo_484892_c2.main := by
  intro G H _ _ _ g f R hg left fin dense
  let B := {y : H | dist 1 y ≤ R}
  have bf : Finite B := fin
  let p : B × (G ⧸ Subgroup.zpowers g) → H ⧸ Subgroup.zpowers (f g) :=
    fun z => QuotientGroup.mk (z.1.val * f z.2.out)
  have sur : Function.Surjective p := by
    intro a
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨x,hx⟩ := dense y⁻¹
    let q := (QuotientGroup.mk x⁻¹ : G ⧸ Subgroup.zpowers g)
    have hy : y * f x ∈ B := by
      change dist 1 (y * f x) ≤ R
      simpa only [mul_inv_cancel] using (left y y⁻¹ (f x)).le.trans hx
    have hq : (QuotientGroup.mk x⁻¹ : G ⧸ Subgroup.zpowers g) = QuotientGroup.mk q.out :=
      (QuotientGroup.out_eq' q).symm
    have hm : x * q.out ∈ Subgroup.zpowers g := by
      simpa only [inv_inv] using QuotientGroup.eq.mp hq
    have hf : f (x * q.out) ∈ Subgroup.zpowers (f g) := by
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hm
      rw [← hn, map_zpow]
      exact Subgroup.zpow_mem_zpowers _ _
    refine ⟨(⟨y * f x, hy⟩, q), ?_⟩
    change (QuotientGroup.mk (y * f x * f q.out) : H ⧸ Subgroup.zpowers (f g)) = _
    rw [mul_assoc, ← map_mul]
    exact QuotientGroup.mk_mul_of_mem y hf
  have hi := Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective p sur)
  exact ⟨hi, assembleVC g hg, assembleVC (f g) hi⟩
