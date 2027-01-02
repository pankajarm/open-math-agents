import OMAStatements.S_arxiv_2512_16500_c2
import Mathlib

namespace P16500

open OMA.S_arxiv_2512_16500_c2

lemma face_unique {E : Type} [Fintype E] {A : Finset (Finset E)}
    (hA : (A : Set (Finset E)).PairwiseDisjoint id) {F G : Finset E} (hF : F ∈ A) (hG : G ∈ A)
    {x : stdSimplex ℝ E} (h1 : x ∈ face F) (h2 : x ∈ face G) : F = G := by
  by_contra hne
  have hd : Disjoint F G := hA hF hG hne
  have h0 : ∀ e, x.1 e = 0 := fun e => by
    by_cases he : e ∈ F
    · exact h2 e (Finset.disjoint_left.1 hd he)
    · exact h1 e he
  have := x.2.2
  simp [h0] at this

/-- Gluing functions given on the disjoint faces. -/
noncomputable def glue {E V : Type} [Fintype E] (A : Finset (Finset E)) (p : ∀ F : A, face F.1 → V) :
    faces A → V := fun x => p ⟨x.2.choose, x.2.choose_spec.1⟩ ⟨x.1, x.2.choose_spec.2⟩

lemma glue_res {E V : Type} [Fintype E] {A : Finset (Finset E)}
    (hA : (A : Set (Finset E)).PairwiseDisjoint id) (p : ∀ F : A, face F.1 → V) (F : A) :
    (fun x : face F.1 => glue A p ⟨x.1, F.1, F.2, x.2⟩) = p F := by
  funext x
  have hx : (⟨x.1, F.1, F.2, x.2⟩ : faces A).2.choose = F.1 :=
    face_unique hA (Exists.choose_spec (⟨x.1, F.1, F.2, x.2⟩ : faces A).2).1 F.2
      (Exists.choose_spec (⟨x.1, F.1, F.2, x.2⟩ : faces A).2).2 x.2
  have key : ∀ (G : Finset E) (hG : G ∈ A) (hxG : x.1 ∈ face G), G = F.1 →
      p ⟨G, hG⟩ ⟨x.1, hxG⟩ = p F x := by
    rintro G hG hxG rfl; rfl
  exact key _ _ _ hx

lemma mapDomain_apply_sum {α β : Type} [DecidableEq β] (f : α → β) (S : α →₀ ℤ) (y : β) :
    S.mapDomain f y = ∑ x ∈ S.support.filter (fun x => f x = y), S x := by
  rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by rw [Finsupp.single_apply]

/-- Lemma 4.1. -/
lemma fissile_push {E V V' : Type} [Fintype E] [TopologicalSpace V] [TopologicalSpace V'] (g : C(V, V'))
    {S : C(stdSimplex ℝ E, V) →₀ ℤ} (hS : Fissile S) :
    Fissile (S.mapDomain fun w => g.comp w) := by
  classical
  intro A hne hA w'
  have h1 := hS A hne hA
  rw [← Finsupp.mapDomain_comp]
  have e1 : (fun (v : C(stdSimplex ℝ E, V')) (x : faces A) => v x.1) ∘ (fun w => g.comp w) =
      (fun (v : faces A → V) => g ∘ v) ∘ fun (v : C(stdSimplex ℝ E, V)) (x : faces A) => v x.1 := rfl
  rw [e1, Finsupp.mapDomain_comp, mapDomain_apply_sum]
  have e2 : ∀ F : A, (S.mapDomain fun w => g.comp w).mapDomain
      (fun (v : C(stdSimplex ℝ E, V')) (x : face F.1) => v x.1) (fun x => w' ⟨x.1, F.1, F.2, x.2⟩) =
      ∑ v ∈ (S.mapDomain fun (v : C(stdSimplex ℝ E, V)) (x : face F.1) => v x.1).support.filter
        (fun v => g ∘ v = fun x => w' ⟨x.1, F.1, F.2, x.2⟩),
        (S.mapDomain fun (v : C(stdSimplex ℝ E, V)) (x : face F.1) => v x.1) v := fun F => by
    rw [← mapDomain_apply_sum (fun v : face F.1 → V => g ∘ v), ← Finsupp.mapDomain_comp,
      ← Finsupp.mapDomain_comp]
    rfl
  rw [Finset.prod_congr rfl fun F _ => e2 F, Finset.prod_univ_sum]
  refine Finset.sum_bij' (fun w _ F x => w ⟨x.1, F.1, F.2, x.2⟩) (fun p _ => glue A p) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter, Finsupp.mem_support_iff, h1, Finset.prod_ne_zero_iff] at hw
    rw [Fintype.mem_piFinset]
    intro F
    rw [Finset.mem_filter, Finsupp.mem_support_iff]
    exact ⟨hw.1 F (Finset.mem_univ _), by rw [← hw.2]; rfl⟩
  · intro p hp
    rw [Fintype.mem_piFinset] at hp
    rw [Finset.mem_filter, Finsupp.mem_support_iff, h1, Finset.prod_ne_zero_iff]
    constructor
    · intro F _
      rw [glue_res hA]
      exact Finsupp.mem_support_iff.1 (Finset.mem_filter.1 (hp F)).1
    · funext x
      obtain ⟨x, F, hF, hx⟩ := x
      have h2 := congrFun (Finset.mem_filter.1 (hp ⟨F, hF⟩)).2 ⟨x, hx⟩
      have h3 := congrFun (glue_res hA p ⟨F, hF⟩) ⟨x, hx⟩
      simp only [Function.comp_apply] at h2 h3 ⊢
      rw [h3, h2]
  · intro w _
    funext x
    rfl
  · intro p _
    funext F
    exact glue_res hA p F
  · intro w _
    exact h1 w

section
variable {X X' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  [TopologicalSpace Y'] {x₀ : X} {x₀' : X'} {y₀ : Y} {y₀' : Y'}

/-- Lemma 4.2. -/
lemma filt_push {U : Type} [TopologicalSpace U] (g : C(Map x₀ y₀, Map x₀' y₀')) (hg : Primitive g) (s : ℕ)
    (S : C(U, Map x₀ y₀) →₀ ℤ) (hS : Filt s S) : Filt s (S.mapDomain fun w => g.comp w) := by
  intro n hn z
  choose k h hk using hg
  rw [← Finsupp.mapDomain_comp]
  have e : (fun (w : C(U, Map x₀' y₀')) (i : Fin n) => (w (z i).1).1 (z i).2) ∘ (fun w => g.comp w) =
      (fun (v : Fin n → Y) (i : Fin n) => h (z i).2 (v i)) ∘
        fun (w : C(U, Map x₀ y₀)) (i : Fin n) => (w (z i).1).1 (k (z i).2) := by
    funext w i
    exact hk _ _
  rw [e, Finsupp.mapDomain_comp, hS n hn fun i => ((z i).1, k (z i).2), Finsupp.mapDomain_zero]

/-- Lemma 4.3. -/
lemma strong_push (g : Map x₀ y₀ → Map x₀' y₀') (hc : Continuous g) (hg : Primitive g) {r : ℕ}
    {a b : Map x₀ y₀} (h : StrongSim r a b) : StrongSim r (g a) (g b) := by
  classical
  intro E _ _
  obtain ⟨S, h1, h2, h3⟩ := h E
  refine ⟨S.mapDomain fun w => (⟨g, hc⟩ : C(_, _)).comp w, ?_, fissile_push _ h2, ?_⟩
  · intro w hw u
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
    exact (h1 v hv u).map hc
  · have := filt_push (⟨g, hc⟩ : C(_, _)) hg _ _ h3
    rw [sub_eq_add_neg, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ← neg_one_smul ℤ S,
      Finsupp.mapDomain_smul, neg_one_smul, ← sub_eq_add_neg] at this
    exact this

/-- One map is a fissile ensemble. -/
lemma fissile_single {E V : Type} [Fintype E] [TopologicalSpace V] (v : C(stdSimplex ℝ E, V)) :
    Fissile (Finsupp.single v 1) := by
  classical
  intro A _ _ w
  simp only [Finsupp.mapDomain_single, Finsupp.single_apply]
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const_one]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro rfl F _
    rfl
  · intro h
    funext ⟨x, F, hF, hx⟩
    exact congrFun (h ⟨F, hF⟩ (Finset.mem_univ _)) ⟨x, hx⟩

lemma strong_refl (r : ℕ) (a : Map x₀ y₀) : StrongSim r a a := by
  classical
  intro E _ _
  refine ⟨Finsupp.single (ContinuousMap.const _ a) 1, ?_, fissile_single _, ?_⟩
  · intro w hw u
    have := Finsupp.support_single_subset hw
    rw [Finset.mem_singleton] at this
    subst this
    exact Joined.refl a
  · intro n _ z
    rw [sub_self, Finsupp.mapDomain_zero]

lemma strong_sim {r : ℕ} {a b : Map x₀ y₀} (h : StrongSim r a b) : Sim r a b := by
  classical
  obtain ⟨S, h1, -, h3⟩ := h Unit
  let u : stdSimplex ℝ Unit := ⟨fun _ => 1, by constructor <;> simp⟩
  refine ⟨S.mapDomain fun w => w u, ?_, ?_⟩
  · intro d hd
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hd)
    exact h1 v hv u
  · intro n hn z
    have := h3 n hn fun i => (u, z i)
    rw [sub_eq_add_neg, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ← neg_one_smul ℤ S,
      Finsupp.mapDomain_smul] at this
    rw [sub_eq_add_neg, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ← neg_one_smul ℤ,
      Finsupp.mapDomain_smul, ← Finsupp.mapDomain_comp]
    exact this

end

end P16500

open OMA.S_arxiv_2512_16500_c2 P16500 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_16500_c2.main := by
  intro X X' Y Y' _ _ _ _ x₀ x₀' y₀ y₀' r a b
  refine ⟨strong_refl r a, strong_sim, ?_, fun g hc hg h => strong_push g hc hg h, ?_⟩
  · intro a' ha h E _ _
    obtain ⟨S, h1, h2, h3⟩ := h E
    exact ⟨S, fun w hw u => ha.symm.trans (h1 w hw u), h2, h3⟩
  · intro h k hab
    refine strong_push (fun d => comp3 h d k) ?_ ?_ hab
    · refine Continuous.subtype_mk ?_ _
      exact (ContinuousMap.continuous_precomp k.1).comp
        ((ContinuousMap.continuous_postcomp h.1).comp continuous_subtype_val)
    · exact fun p => ⟨k.1 p, h.1, fun d => rfl⟩
