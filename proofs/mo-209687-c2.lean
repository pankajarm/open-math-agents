import OMAStatements.S_mo_209687_c2
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Logic.Equiv.Fintype
import Mathlib.GroupTheory.Perm.Finite

open OMA.S_mo_209687_c2

variable {ι X : Type} [MulAction (FreeGroup ι) X]

private def agrees (T : Finset X) (ρ : FreeGroup ι →* Equiv.Perm T) : Prop :=
  ∀ (i : ι) (x : T), FreeGroup.of i • x.val ∈ T →
    (ρ (FreeGroup.of i) x).val = FreeGroup.of i • x.val

private lemma extend (T : Finset X) :
    ∃ ρ : FreeGroup ι →* Equiv.Perm T, agrees T ρ := by
  classical
  have step (i : ι) : ∃ p : Equiv.Perm T, ∀ x : T, FreeGroup.of i • x.val ∈ T →
      (p x).val = FreeGroup.of i • x.val := by
    let D := {x : T // FreeGroup.of i • x.val ∈ T}
    let f : D → T := fun x => x.val
    let g : D → T := fun x => ⟨FreeGroup.of i • x.val.val, x.property⟩
    have hi : Function.Injective g := by
      intro u v h
      exact Subtype.ext (Subtype.ext (MulAction.injective (FreeGroup.of i) (congrArg Subtype.val h)))
    obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f g Subtype.val_injective hi
    exact ⟨p,fun x hx => congrArg Subtype.val (hp ⟨x,hx⟩)⟩
  choose p hp using step
  refine ⟨FreeGroup.lift p,fun i x hx => ?_⟩
  simpa using hp i x hx

private lemma path (g : FreeGroup ι) : ∀ x : X, ∃ S : Finset X, x ∈ S ∧
    ∀ T : Finset X, S ⊆ T → ∀ ρ : FreeGroup ι →* Equiv.Perm T, agrees T ρ →
      ∀ y : T, y.val = x → (ρ g y).val = g • x := by
  classical
  induction g using FreeGroup.induction_on with
  | C1 =>
    intro x
    exact ⟨{x},by simp,fun T _ ρ _ y hy => by simp [hy]⟩
  | of i =>
    intro x
    refine ⟨{x, FreeGroup.of i • x},by simp,?_⟩
    intro T h ρ hρ y hy
    subst x
    exact hρ i y (h (by simp))
  | inv_of i ih =>
    intro x
    obtain ⟨S,hx,hS⟩ := ih ((FreeGroup.of i)⁻¹ • x)
    refine ⟨insert x S,by simp,?_⟩
    intro T h ρ hρ y hy
    have hST : S ⊆ T := fun z hz => h (Finset.mem_insert_of_mem hz)
    let z : T := ⟨_,hST hx⟩
    have e : ρ (FreeGroup.of i) z = y := by
      apply Subtype.ext
      rw [hS T hST ρ hρ z rfl, smul_inv_smul, hy]
    rw [map_inv,← e]
    simp [z]
  | mul g h ig ih =>
    intro x
    obtain ⟨S,hs,hS⟩ := ih x
    obtain ⟨U,_,hU⟩ := ig (h • x)
    refine ⟨S ∪ U, Finset.mem_union_left _ hs,?_⟩
    intro T hT ρ hρ y hy
    rw [map_mul,Equiv.Perm.mul_apply,mul_smul]
    exact hU T (Finset.union_subset_iff.mp hT).2 ρ hρ _
      (hS T (Finset.union_subset_iff.mp hT).1 ρ hρ y hy)

private lemma separate (H : Subgroup (FreeGroup ι)) (hf : H.FG) (g : FreeGroup ι)
    (hg : g ∉ H) :
    ∃ N : Subgroup (FreeGroup ι), N.Normal ∧ Finite (FreeGroup ι ⧸ N) ∧ g ∉ H ⊔ N := by
  classical
  obtain ⟨s,hs⟩ := hf
  let b : FreeGroup ι ⧸ H := QuotientGroup.mk 1
  have fixed (u : FreeGroup ι) : u • b = b ↔ u ∈ H := by
    rw [eq_comm]
    change QuotientGroup.mk (s := H) 1 = QuotientGroup.mk (u * 1) ↔ _
    simp [QuotientGroup.eq]
  choose S hx hS using fun u : FreeGroup ι => path u b
  let T := (insert g s).biUnion S
  have sub (u) (hu : u ∈ insert g s) : S u ⊆ T := Finset.subset_biUnion_of_mem S hu
  let y : T := ⟨b, sub g (by simp) (hx g)⟩
  obtain ⟨ρ,hρ⟩ := extend (ι := ι) T
  have acts (u) (hu : u ∈ insert g s) : ρ u y = y ↔ u ∈ H := by
    rw [← fixed,← hS u T (sub u hu) ρ hρ y rfl]
    exact Subtype.ext_iff
  have hfix : H ≤ (MulAction.stabilizer (Equiv.Perm T) y).comap ρ := by
    refine hs.ge.trans ?_
    rw [Subgroup.closure_le]
    intro u hu
    have hm : u ∈ H := hs.le (Subgroup.mem_closure_of_mem hu)
    exact (acts u (Finset.mem_insert_of_mem hu)).mpr hm
  refine ⟨ρ.ker,inferInstance,Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).symm.toEquiv,?_⟩
  intro h
  rw [← Subgroup.comap_map_eq] at h
  obtain ⟨u,hu,he⟩ := h
  apply hg
  apply (acts g (by simp)).mp
  rw [← he]
  exact hfix hu

theorem OMA.solution : type_of% @OMA.S_mo_209687_c2.main := by
  intro n H hf
  refine ⟨separate H hf,fun hd => ?_⟩
  have he : H = ⊤ := by
    apply top_unique
    intro g _
    by_contra hn
    obtain ⟨N,hN,fin,hg⟩ := separate H hf g hn
    apply hg
    rw [hd N fin]
    exact Subgroup.mem_top g
  exact ⟨he,H,le_rfl,by rw [he]; exact ⟨Subgroup.topEquiv⟩,hd⟩
