import OMAStatements.S_mo_241776
import Mathlib

namespace W228

open OMA.S_mo_241776

theorem ms_inj {α β γ : Type} [Inhabited β] (f : α → γ) (g : β → γ) (s : Finset α) :
    ∀ (t : Finset β), s.val.map f = t.val.map g →
    ∃ σ : α → β, Set.InjOn σ s ∧ ∀ x ∈ s, σ x ∈ t ∧ g (σ x) = f x := by
  classical
  induction s using Finset.induction_on with
  | empty => intro t _; exact ⟨fun _ => default, by simp, by simp⟩
  | @insert a s ha ih =>
    intro t h
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons] at h
    have hmem : f a ∈ t.val.map g := h ▸ Multiset.mem_cons_self _ _
    obtain ⟨b, hb, hgb⟩ := Multiset.mem_map.mp hmem
    have ht : t.val = b ::ₘ (t.erase b).val := by
      rw [Finset.erase_val, Multiset.cons_erase hb]
    rw [ht, Multiset.map_cons, hgb, Multiset.cons_inj_right] at h
    obtain ⟨σ, hinj, hσ⟩ := ih (t.erase b) h
    refine ⟨Function.update σ a b, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · have hya : y ≠ x := fun e => ha (e ▸ hy)
        rw [Function.update_self, Function.update_of_ne hya] at hxy
        exact absurd (hxy ▸ (hσ y hy).1) (by simp)
      · have hxa : x ≠ y := fun e => ha (e ▸ hx)
        rw [Function.update_self, Function.update_of_ne hxa] at hxy
        exact absurd (hxy ▸ (hσ x hx).1) (by simp)
      · have hxa : x ≠ a := fun e => ha (e ▸ hx)
        have hya : y ≠ a := fun e => ha (e ▸ hy)
        rw [Function.update_of_ne hxa, Function.update_of_ne hya] at hxy
        exact hinj hx hy hxy
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [Function.update_self]; exact ⟨hb, hgb⟩
      · have hxa : x ≠ a := fun e => ha (e ▸ hx)
        rw [Function.update_of_ne hxa]
        exact ⟨Finset.mem_of_mem_erase (hσ x hx).1, (hσ x hx).2⟩

variable {G X I : Type}

variable [Group G]

def orb (ρ : G →* Equiv.Perm X) (x : X) : Set X := Set.range fun g => ρ g x

theorem orb_eq (ρ : G →* Equiv.Perm X) {x y : X} (h : y ∈ orb ρ x) : orb ρ y = orb ρ x := by
  obtain ⟨k, rfl⟩ := h
  ext z; constructor
  · rintro ⟨g, rfl⟩; exact ⟨g * k, by simp [map_mul, Equiv.Perm.mul_apply]⟩
  · rintro ⟨g, rfl⟩; exact ⟨g * k⁻¹, by simp [map_mul, map_inv, Equiv.Perm.mul_apply]⟩

theorem self_mem_orb (ρ : G →* Equiv.Perm X) (x : X) : x ∈ orb ρ x := ⟨1, by simp⟩

theorem apply_eq_iff (ρ : G →* Equiv.Perm X) (x : X) (g h : G) :
    ρ g x = ρ h x ↔ ρ (h⁻¹ * g) x = x := by
  rw [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, eq_comm]

theorem transfer (a b : G →* Equiv.Perm X) {x x' : X}
    (hS : ({g | b g x' = x'} : Set G) = {g | a g x = x}) (g h : G) :
    b g x' = b h x' ↔ a g x = a h x := by
  rw [apply_eq_iff, apply_eq_iff]
  have := Set.ext_iff.mp hS (h⁻¹ * g)
  simpa using this

theorem mem_parts [Fintype X] (ρ : G →* Equiv.Perm X) (O : Set X) :
    O ∈ parts (⇑ρ : Table G X) ↔ ∃ x, orb ρ x = O := by
  classical
  unfold parts
  simp [orb]

theorem same_of_profile [Fintype X] (c : X → I) (a b : G →* Equiv.Perm X)
    (h : profile c (⇑a : Table G X) = profile c (⇑b : Table G X)) :
    same c (⇑a : Table G X) (⇑b : Table G X) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨Equiv.refl X, fun x => isEmptyElim x, fun g x => isEmptyElim x⟩
  obtain ⟨σ, hσinj, hσ⟩ := ms_inj (partName c (⇑a : Table G X)) (partName c (⇑b : Table G X))
    (parts (⇑a : Table G X)) (parts (⇑b : Table G X)) h
  obtain ⟨r, hr⟩ : ∃ r : Set X → X, ∀ y, r (orb a y) ∈ orb a y :=
    ⟨fun O => Classical.epsilon (· ∈ O), fun y => Classical.epsilon_spec ⟨y, self_mem_orb a y⟩⟩
  have hex : ∀ O ∈ parts (⇑a : Table G X), ∃ x', x' ∈ σ O ∧
      ({g | b g x' = x'} : Set G) = {g | a g (r O) = r O} ∧
      (fun g => c (b g x')) = fun g => c (a g (r O)) := by
    intro O hO
    obtain ⟨y, rfl⟩ := (mem_parts a O).mp hO
    have h1 : (({g | a g (r (orb a y)) = r (orb a y)} : Set G),
        fun g => c (a g (r (orb a y)))) ∈ partName c (⇑a : Table G X) (orb a y) :=
      ⟨r (orb a y), hr y, rfl⟩
    rw [← (hσ _ hO).2] at h1
    obtain ⟨x', hx', he⟩ := h1
    exact ⟨x', hx', (Prod.ext_iff.mp he).1, (Prod.ext_iff.mp he).2⟩
  choose! r' hr'σ hr'S hr'C using hex
  have hOp : ∀ y, orb a y ∈ parts (⇑a : Table G X) := fun y => (mem_parts a _).mpr ⟨y, rfl⟩
  have hg : ∀ y, ∃ g, a g (r (orb a y)) = y := by
    intro y
    have := orb_eq a (hr y)
    have hy : y ∈ orb a (r (orb a y)) := by rw [this]; exact self_mem_orb a y
    exact hy
  choose gy hgy using hg
  let π0 : X → X := fun y => b (gy y) (r' (orb a y))
  have hσorb : ∀ y, σ (orb a y) = orb b (r' (orb a y)) := by
    intro y
    obtain ⟨z, hz⟩ := (mem_parts b _).mp (hσ _ (hOp y)).1
    have hm := hr'σ _ (hOp y)
    rw [← hz] at hm ⊢
    exact (orb_eq b hm).symm
  have hinj : Function.Injective π0 := by
    intro y1 y2 hy
    simp only [π0] at hy
    have e1 : orb b (b (gy y1) (r' (orb a y1))) = orb b (r' (orb a y1)) := orb_eq b ⟨_, rfl⟩
    have e2 : orb b (b (gy y2) (r' (orb a y2))) = orb b (r' (orb a y2)) := orb_eq b ⟨_, rfl⟩
    rw [hy] at e1
    have hO : orb a y1 = orb a y2 := by
      apply hσinj (hOp y1) (hOp y2)
      rw [hσorb, hσorb, ← e1, e2]
    rw [hO] at hy
    have := (transfer a b (hr'S _ (hOp y2)) _ _).mp hy
    rw [← hgy y1, ← hgy y2, hO, this]
  have hbij : Function.Bijective π0 := Finite.injective_iff_bijective.mp hinj
  refine ⟨Equiv.ofBijective π0 hbij, ?_, ?_⟩
  · intro y
    simp only [Equiv.ofBijective_apply, π0]
    have := congrFun (hr'C _ (hOp y)) (gy y)
    rw [this, hgy y]
  · intro k y
    simp only [Equiv.ofBijective_apply, π0]
    have hO : orb a (a k y) = orb a y := orb_eq a ⟨k, rfl⟩
    have s1 := hgy (a k y)
    rw [hO] at s1 ⊢
    have s2 : a (gy (a k y)) (r (orb a y)) = a (k * gy y) (r (orb a y)) := by
      rw [s1, map_mul, Equiv.Perm.mul_apply, hgy y]
    rw [← (transfer a b (hr'S _ (hOp y)) _ _)] at s2
    rw [s2, map_mul, Equiv.Perm.mul_apply]


theorem select_sub (R : Table G X → Table G X → Prop) [DecidableRel R] :
    ∀ (l : List (Table G X)), ∀ t ∈ select R l, t ∈ l
  | [] => by simp [select]
  | u :: us => by
    intro t ht
    dsimp only [select] at ht
    split_ifs at ht with hany
    · exact List.mem_cons_of_mem _ (select_sub R us t ht)
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (select_sub R us t ht)

theorem select_cover (R : Table G X → Table G X → Prop) [DecidableRel R]
    (hrefl : ∀ a, R a a) :
    ∀ (l : List (Table G X)), ∀ t ∈ l, ∃ u ∈ select R l, R t u
  | [] => by simp
  | u :: us => by
    intro t ht
    dsimp only [select]
    split_ifs with hany
    · rcases List.mem_cons.mp ht with rfl | ht
      · obtain ⟨v, hv, hr⟩ := List.any_eq_true.mp hany
        exact ⟨v, hv, of_decide_eq_true hr⟩
      · exact select_cover R hrefl us t ht
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨t, List.mem_cons_self, hrefl t⟩
      · obtain ⟨v, hv, hr⟩ := select_cover R hrefl us t ht
        exact ⟨v, List.mem_cons_of_mem _ hv, hr⟩

theorem select_pairwise (R : Table G X → Table G X → Prop) [DecidableRel R] :
    ∀ (l : List (Table G X)), (select R l).Pairwise (fun a b => ¬ R a b)
  | [] => by simp [select]
  | u :: us => by
    dsimp only [select]
    split_ifs with hany
    · exact select_pairwise R us
    · refine List.pairwise_cons.mpr ⟨fun v hv hr => hany ?_, select_pairwise R us⟩
      exact List.any_eq_true.mpr ⟨v, hv, decide_eq_true hr⟩

theorem wordValue_cons {A J : Type} [Monoid A] (s : J → A) (j : J) (w : List J) :
    wordValue s (j :: w) = s j * wordValue s w := by
  simp [wordValue]

theorem key_word {J : Type} (gens : J → G) (t : Table G X) (he : edgeTest gens t) :
    ∀ (w : List J) (g : G), t (g * wordValue gens w) = t g * wordValue (fun j => t (gens j)) w
  | [], g => by simp [wordValue]
  | j :: w, g => by
    rw [wordValue_cons, wordValue_cons, ← mul_assoc, key_word gens t he w, he.2, mul_assoc]

theorem hom_of_edge {J : Type} (gens : J → G) (words : G → List J)
    (hw : ∀ g, wordValue gens (words g) = g) (t : Table G X) (he : edgeTest gens t) :
    ∃ ρ : G →* Equiv.Perm X, (⇑ρ : Table G X) = t := by
  refine ⟨{ toFun := t, map_one' := he.1, map_mul' := ?_ }, rfl⟩
  intro g h
  have h1 := key_word gens t he (words h) g
  have h2 := key_word gens t he (words h) 1
  rw [hw, one_mul, he.1, one_mul] at h2
  rw [hw] at h1
  rw [h1, h2]

theorem profile_of_same [Fintype X] (c : X → I) (t u : Table G X) (hs : same c t u) :
    profile c t = profile c u := by
  classical
  obtain ⟨π, hc, hπ⟩ := hs
  have hrange : ∀ x, (Set.range fun g => u g (π x)) = π '' Set.range fun g => t g x := by
    intro x
    rw [← Set.range_comp]
    congr 1
    funext g
    simp [hπ]
  have hparts : parts u = (parts t).map ⟨Set.image π, Set.image_injective.mpr π.injective⟩ := by
    ext O
    simp only [parts, Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨_, ⟨π.symm y, rfl⟩, ?_⟩
      rw [← hrange, Equiv.apply_symm_apply]
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨π x, hrange x⟩
  have hname : ∀ O, partName c u (π '' O) = partName c t O := by
    intro O
    ext z
    simp only [partName, Set.mem_ofPred_eq, Set.mem_image, exists_exists_and_eq_and]
    have hx : ∀ x, ((({g | u g (π x) = π x} : Set G), fun g => c (u g (π x))) : Set G × (G → I))
        = (({g | t g x = x} : Set G), fun g => c (t g x)) := by
      intro x
      ext1
      · ext g; simp [← hπ]
      · funext g; simp [← hπ, hc]
    simp only [hx]
  unfold profile
  rw [hparts, Finset.map_val, Multiset.map_map]
  congr 1
  funext O
  exact (hname O).symm

end W228

open scoped Classical in
open OMA.S_mo_241776 in
theorem OMA.solution : type_of% @OMA.S_mo_241776.main := by
  intro G X I J _ _ _ _ _ _ gens words hw color allowed out
  have hhom : ∀ t ∈ out, (∃ ρ : G →* Equiv.Perm X, (⇑ρ : Table G X) = t) ∧
      permitted color allowed t := by
    intro t ht
    have := W228.select_sub _ _ t ht
    rw [List.mem_filter] at this
    have h2 := of_decide_eq_true this.2
    exact ⟨W228.hom_of_edge gens words hw t h2.1, h2.2⟩
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨⟨ρ, hρ⟩, hp⟩ := hhom t ht
    exact ⟨ρ, hρ, hp⟩
  · exact (W228.select_pairwise _ _).imp fun hn hs => hn (W228.profile_of_same color _ _ hs)
  · intro ρ hρ
    have hb : build words (fun j => ρ (gens j)) = (⇑ρ : Table G X) := by
      funext g
      conv_rhs => rw [← hw g]
      simp only [build, wordValue, map_list_prod, List.map_map]
      rfl
    have hmem : (⇑ρ : Table G X) ∈ ((Finset.univ : Finset (J → Equiv.Perm X)).toList.map
        (build words)).filter fun t => decide (edgeTest gens t ∧ permitted color allowed t) := by
      rw [List.mem_filter]
      refine ⟨List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (Finset.mem_univ _), hb⟩, ?_⟩
      exact decide_eq_true ⟨⟨map_one ρ, fun g j => map_mul ρ g (gens j)⟩, hρ⟩
    obtain ⟨u, hu, hr⟩ := W228.select_cover (fun a b => profile color a = profile color b) (fun a => rfl) _ _ hmem
    obtain ⟨⟨ρ', hρ'⟩, -⟩ := hhom u hu
    subst hρ'
    exact ⟨_, hu, W228.same_of_profile color ρ ρ' hr⟩
