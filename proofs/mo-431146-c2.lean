import OMAStatements.S_mo_431146_c2
import Mathlib

namespace CM431146
open OMA.S_mo_431146_c2

structure St where
  X : Type
  top : TopologicalSpace X
  cpt : CompactSpace X
  t2 : T2Space X
  ed : ExtremallyDisconnected X
  R : Set (X × X)
  cl : IsClosed R

instance (s : St) : TopologicalSpace s.X := s.top
instance (s : St) : CompactSpace s.X := s.cpt
instance (s : St) : T2Space s.X := s.t2

lemma ed_ultra (A : Type) : ExtremallyDisconnected (Ultrafilter A) := by
  refine CompactT2.Projective.extremallyDisconnected ?_
  intro Y Z _ _ _ _ _ _ f g hf hg hs
  choose t ht using fun a : A => hs (f (pure a))
  refine ⟨Ultrafilter.extend t, continuous_ultrafilter_extend t, ?_⟩
  refine denseRange_pure.equalizer (hg.comp (continuous_ultrafilter_extend t)) hf ?_
  funext a
  have := congrFun (ultrafilter_extend_extends t) a
  simp only [Function.comp] at this ⊢
  rw [this, ht]

/-- the map from ultrafilters on a compact Hausdorff space to the space -/
noncomputable def lim (A : Type) [TopologicalSpace A] [CompactSpace A] [T2Space A] :
    Ultrafilter A → A := Ultrafilter.extend (id : A → A)

lemma lim_cont (A : Type) [TopologicalSpace A] [CompactSpace A] [T2Space A] :
    Continuous (lim A) := continuous_ultrafilter_extend _

lemma lim_surj (A : Type) [TopologicalSpace A] [CompactSpace A] [T2Space A] :
    Function.Surjective (lim A) := fun a => ⟨pure a,
  congrFun (ultrafilter_extend_extends (id : A → A)) a⟩

instance (s : St) : CompactSpace s.R := isCompact_iff_compactSpace.1 s.cl.isCompact

noncomputable def nx (s : St) : Ultrafilter s.R → s.X × s.X := fun u => (lim s.R u).1

lemma nx_cont (s : St) : Continuous (nx s) := continuous_subtype_val.comp (lim_cont _)

lemma nx_range (s : St) : Set.range (nx s) = s.R := by
  ext q
  constructor
  · rintro ⟨u, rfl⟩; exact (lim s.R u).2
  · intro hq
    obtain ⟨u, hu⟩ := lim_surj s.R ⟨q, hq⟩
    exact ⟨u, by simp [nx, hu]⟩

noncomputable def next (s : St) : St where
  X := Ultrafilter s.R
  top := inferInstance
  cpt := inferInstance
  t2 := inferInstance
  ed := ed_ultra _
  R := {q | (nx s q.1).1 = (nx s q.2).1 ∧ (nx s q.1).2 = (nx s q.2).2}
  cl := by
    have h := nx_cont s
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))

noncomputable def start (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] : St where
  X := Ultrafilter S
  top := inferInstance
  cpt := inferInstance
  t2 := inferInstance
  ed := ed_ultra _
  R := {q | lim S q.1 = lim S q.2}
  cl := by
    have h := lim_cont S
    exact isClosed_eq (by fun_prop) (by fun_prop)

noncomputable def sq (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] : ℕ → St
  | 0 => start S
  | n + 1 => next (sq S n)

/-! ### Sizes -/

lemma ultra_emb {A B : Type} (e : A ↪ B) : Nonempty (Ultrafilter A ↪ Set (Set B)) :=
  ⟨⟨fun u => Set.image (Set.image e) {s | s ∈ u}, fun u v h => by
    have h1 := Set.image_injective.2 (Set.image_injective.2 e.injective) h
    ext s
    exact Set.ext_iff.1 h1 s⟩⟩

lemma inf_pow (S : Type) : ∀ k, Infinite (iterPow k (S ⊕ ℕ))
  | 0 => inferInstanceAs (Infinite (S ⊕ ℕ))
  | k + 1 => by
    have := inf_pow S k
    exact inferInstanceAs (Infinite (Set (iterPow k (S ⊕ ℕ))))

lemma sq_emb {P : Type} [Infinite P] : Nonempty (P × P ↪ P) := by
  have h : Cardinal.mk (P × P) ≤ Cardinal.mk P := by
    rw [Cardinal.mk_prod]
    simp only [Cardinal.lift_id]
    rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_mk P)]
  exact h

lemma size (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] :
    ∀ n, Nonempty ((sq S n).X ↪ iterPow (2 * n + 2) (S ⊕ ℕ))
  | 0 => ultra_emb (A := S) (B := S ⊕ ℕ) ⟨Sum.inl, Sum.inl_injective⟩
  | n + 1 => by
    obtain ⟨e⟩ := size S n
    have := inf_pow S (2 * n + 2)
    obtain ⟨g⟩ := sq_emb (P := iterPow (2 * n + 2) (S ⊕ ℕ))
    exact ultra_emb (A := (sq S n).R) (B := iterPow (2 * n + 2) (S ⊕ ℕ))
      (((Function.Embedding.subtype _).trans (e.prodMap e)).trans g)

theorem all (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] :
    ∃ (X : ℕ → Type) (_ : ∀ n, TopologicalSpace (X n)) (p : X 0 → S)
      (d₀ d₁ : ∀ n, X (n + 1) → X n),
      (∀ n, CompactSpace (X n) ∧ T2Space (X n) ∧ ExtremallyDisconnected (X n)) ∧
      (Continuous p ∧ Function.Surjective p) ∧
      (∀ n, Continuous (d₀ n) ∧ Continuous (d₁ n)) ∧
      Set.range (fun z => (d₀ 0 z, d₁ 0 z)) = {q | p q.1 = p q.2} ∧
      (∀ n, Set.range (fun z => (d₀ (n + 1) z, d₁ (n + 1) z)) =
        {q | d₀ n q.1 = d₀ n q.2 ∧ d₁ n q.1 = d₁ n q.2}) ∧
      (∀ n, Nonempty (X n ↪ iterPow (2 * n + 2) (S ⊕ ℕ))) ∧
      ∀ (T : Type) [TopologicalSpace T] (f : X 0 → T), Continuous f →
        (∀ z, f (d₀ 0 z) = f (d₁ 0 z)) → ∃! g : S → T, Continuous g ∧ g ∘ p = f := by
  refine ⟨fun n => (sq S n).X, fun n => (sq S n).top, lim S, fun n z => (nx (sq S n) z).1,
    fun n z => (nx (sq S n) z).2, fun n => ⟨(sq S n).cpt, (sq S n).t2, (sq S n).ed⟩,
    ⟨lim_cont S, lim_surj S⟩, fun n => ⟨(nx_cont _).fst, (nx_cont _).snd⟩, nx_range (sq S 0),
    fun n => nx_range (sq S (n + 1)), size S, ?_⟩
  intro T _ f hf h
  have hq : Topology.IsQuotientMap (lim S) :=
    (lim_cont S).isClosedMap.isQuotientMap (lim_cont S) (lim_surj S)
  have key : ∀ a b, lim S a = lim S b → f a = f b := by
    intro a b hab
    have : (a, b) ∈ Set.range (nx (sq S 0)) := by rw [nx_range]; exact hab
    obtain ⟨z, hz⟩ := this
    have h1 := h z
    have e1 : (nx (sq S 0) z).1 = a := congrArg Prod.fst hz
    have e2 : (nx (sq S 0) z).2 = b := congrArg Prod.snd hz
    rw [← e1, ← e2]
    exact h1
  have hg : (f ∘ Function.surjInv (lim_surj S)) ∘ lim S = f := by
    funext a
    exact key _ _ (Function.surjInv_eq (lim_surj S) _)
  refine ⟨f ∘ Function.surjInv (lim_surj S), ⟨hq.continuous_iff.2 (by rw [hg]; exact hf), hg⟩, ?_⟩
  rintro g ⟨-, hg2⟩
  funext s
  obtain ⟨a, rfl⟩ := lim_surj S s
  exact (congrFun hg2 a).trans (congrFun hg a).symm

end CM431146

theorem OMA.solution : type_of% @OMA.S_mo_431146_c2.main := CM431146.all
