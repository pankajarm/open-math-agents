import OMAStatements.S_mo_343811_c2
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

open OMA.S_mo_343811_c2

theorem OMA.solution : type_of% @OMA.S_mo_343811_c2.main := by
  intro G _
  have gen (g x : G) : act x g ∈ Subgroup.normalClosure ({g} : Set G) :=
    Subgroup.conjugatesOfSet_subset_normalClosure
      (Group.mem_conjugatesOfSet_iff.mpr ⟨g, rfl, isConj_iff.mpr ⟨x, rfl⟩⟩)
  constructor
  · intro h g x y z
    exact h g _ (gen g x) _ (gen g y) _ (gen g z)
  intro h g
  let N := Subgroup.normalClosure ({g} : Set G)
  have extend (P : G → Prop) (base : ∀ x, P (act x g)) (unit : P 1)
      (prod : ∀ x y : G, x ∈ N → y ∈ N → P x → P y → P (x*y))
      (inverse : ∀ x : G, x ∈ N → P x → P x⁻¹) : ∀ a ∈ N, P a := by
    intro a ha
    refine Subgroup.closure_induction (p := fun x _ => P x) ?_ unit prod inverse ha
    intro z hz
    obtain ⟨u, hu, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    have : u = g := hu
    subst u
    obtain ⟨x, rfl⟩ := isConj_iff.mp hc
    exact base x
  have comp (a b c : G) : act (a*b) c = act a (act b c) := by
    unfold act
    group
  have hom (a b c : G) : act a (b*c) = act a b * act a c := by
    unfold act
    group
  have inverse (a b : G) : act a b⁻¹ = (act a b)⁻¹ := by
    unfold act
    group
  have cancel (a c : G) : act a (act a⁻¹ c) = c := by
    unfold act
    group
  let ok := fun a b : G => ∀ c ∈ N, law a b c
  have start (x y : G) : ok (act x g) (act y g) := by
    apply extend (law (act x g) (act y g)) (h g x y)
    · simp [law, act]
    · intro u v _ _ hu hv
      unfold law at *
      rw [hom, hom, hom, hom, hu, hv]
    · intro u _ hu
      unfold law at *
      rw [inverse, inverse, inverse, inverse, hu]
  have step (a : G) (base : ∀ x, ok a (act x g)) : ∀ b ∈ N, ok a b := by
    apply extend (ok a) base
    · intro c _
      simp [law, act]
    · intro u v _ hv hu' hv' c hc
      have hvn : act v c ∈ N := N.mul_mem (N.mul_mem hv hc) (N.inv_mem hv)
      have h1 := hu' _ hvn
      have h2 := hv' c hc
      unfold law at h1 h2 ⊢
      rw [comp, comp, h1, h2]
    · intro u hu hu' c hc
      have hi := N.inv_mem hu
      have hn : act u⁻¹ c ∈ N := N.mul_mem (N.mul_mem hi hc) (N.inv_mem hi)
      have eq := hu' _ hn
      unfold law at eq ⊢
      rw [cancel] at eq
      rw [eq, ← comp u⁻¹ u, inv_mul_cancel]
      simp [act]
  intro a ha b hb c hc
  exact step a (fun x z hz => (step (act x g) (start x) a ha z hz).symm) b hb c hc
