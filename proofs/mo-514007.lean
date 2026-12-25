import OMAStatements.S_mo_514007
import Mathlib

namespace OMA_H_O
open OMA.S_mo_514007

lemma child_wf {T : Set (List ℕ)} (h : IsWfTree T) {a : ℕ} (ha : [a] ∈ T) :
    IsWfTree (child T a) := by
  refine ⟨ha, fun σ b hb => h.2.1 (a :: σ) b hb, ?_⟩
  rintro ⟨f, hf⟩
  apply h.2.2
  refine ⟨fun n => Nat.casesOn n a f, fun n => ?_⟩
  cases n with
  | zero => simpa using h.1
  | succ n =>
    have := hf n
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    exact this

lemma ind (P : Set (List ℕ) → Prop)
    (step : ∀ T, IsWfTree T → (∀ a, [a] ∈ T → P (child T a)) → P T) :
    ∀ T, IsWfTree T → P T := by
  intro T hT
  by_contra hP
  have hs : ∀ X : {T // IsWfTree T ∧ ¬ P T}, ∃ a, [a] ∈ X.1 ∧ ¬ P (child X.1 a) := by
    rintro ⟨X, hX, hXP⟩
    by_contra hcon
    push_neg at hcon
    exact hXP (step X hX hcon)
  choose g hg1 hg2 using hs
  let s : ℕ → {T // IsWfTree T ∧ ¬ P T} := fun n =>
    Nat.rec ⟨T, hT, hP⟩ (fun _ X => ⟨child X.1 (g X), child_wf X.2.1 (hg1 X), hg2 X⟩) n
  have key : ∀ n σ, σ ∈ (s n).1 ↔ (List.range n).map (fun i => g (s i)) ++ σ ∈ T := by
    intro n
    induction n with
    | zero => intro σ; simp [s]
    | succ n ih =>
      intro σ
      have h1 : σ ∈ (s (n+1)).1 ↔ g (s n) :: σ ∈ (s n).1 := Iff.rfl
      rw [h1, ih, List.range_succ]
      simp
  apply hT.2.2
  refine ⟨fun i => g (s i), fun n => ?_⟩
  have := (key n []).1 (s n).2.1.1
  simpa using this

def rel (S T : Set (List ℕ)) : Prop := IsWfTree T ∧ ∃ a, [a] ∈ T ∧ child T a = S

lemma rel_wf : WellFounded rel := by
  constructor
  intro T
  by_cases hT : IsWfTree T
  · refine ind (Acc rel) ?_ T hT
    intro T _ ih
    constructor
    rintro S ⟨_, a, ha, rfl⟩
    exact ih a ha
  · constructor
    rintro S ⟨h, _⟩
    exact absurd h hT

lemma ex_coding : ∃ v, IsCoding v := by
  let F : ∀ T : Set (List ℕ), (∀ S, rel S T → ZFSet.{0}) → ZFSet.{0} := fun T ih =>
    ZFSet.range (fun s : {a : ℕ // IsWfTree T ∧ [a] ∈ T} =>
      ih (child T s.1) ⟨s.2.1, s.1, s.2.2, rfl⟩)
  refine ⟨rel_wf.fix F, ?_⟩
  intro T hT y
  rw [WellFounded.fix_eq]
  simp only [F, ZFSet.mem_range, Set.mem_range]
  constructor
  · rintro ⟨⟨a, h1, h2⟩, h⟩
    exact ⟨a, h2, h⟩
  · rintro ⟨a, h2, h⟩
    exact ⟨⟨a, hT, h2⟩, h⟩

lemma uniq (v w) (hv : IsCoding v) (hw : IsCoding w) : ∀ T, IsWfTree T → v T = w T := by
  apply ind
  intro T hT ih
  ext y
  rw [hv T hT, hw T hT]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, by rw [← ih a ha]; exact h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, by rw [ih a ha]; exact h⟩

def sub (T : Set (List ℕ)) (σ : List ℕ) : Set (List ℕ) := {ρ | σ ++ ρ ∈ T}

lemma child_sub (T σ a) : child (sub T σ) a = sub T (σ ++ [a]) := by
  ext ρ; simp [child, sub]

lemma sub_wf {T} (hT : IsWfTree T) : ∀ σ, σ ∈ T → IsWfTree (sub T σ) := by
  intro σ
  induction σ using List.reverseRecOn with
  | nil => intro _; simpa [sub] using hT
  | append_singleton σ a ih =>
    intro h
    rw [← child_sub]
    exact child_wf (ih (hT.2.1 _ _ h)) h

lemma bis (v) (hv : IsCoding v) : ∀ T, IsWfTree T → ∀ S, IsWfTree S → Bisimilar T S →
    v T = v S := by
  apply ind (fun T => ∀ S, IsWfTree S → Bisimilar T S → v T = v S)
  rintro T hT ih S hS ⟨R, h0, hR⟩
  have hc : ∀ a b, R [a] [b] → Bisimilar (child T a) (child S b) := by
    intro a b hab
    exact ⟨fun σ τ => R (a :: σ) (b :: τ), hab, fun σ τ h => hR (a :: σ) (b :: τ) h⟩
  ext y
  rw [hv T hT, hv S hS]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨b, hb, hab⟩ := (hR _ _ h0).1 a ha
    exact ⟨b, hb, by rw [← ih a ha _ (child_wf hS hb) (hc a b hab)]; exact h⟩
  · rintro ⟨b, hb, h⟩
    obtain ⟨a, ha, hab⟩ := (hR _ _ h0).2 b hb
    exact ⟨a, ha, by rw [ih a ha _ (child_wf hS hb) (hc a b hab)]; exact h⟩

lemma bis' (v) (hv : IsCoding v) (T S) (hT : IsWfTree T) (hS : IsWfTree S) (h : v T = v S) :
    Bisimilar T S := by
  refine ⟨fun σ τ => σ ∈ T ∧ τ ∈ S ∧ v (sub T σ) = v (sub S τ), ⟨hT.1, hS.1, h⟩, ?_⟩
  rintro σ τ ⟨h1, h2, h3⟩
  constructor
  · intro a ha
    have : v (child (sub T σ) a) ∈ v (sub S τ) := by
      rw [← h3]; exact (hv _ (sub_wf hT σ h1) _).2 ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hh⟩ := (hv _ (sub_wf hS τ h2) _).1 this
    rw [child_sub, child_sub] at hh
    exact ⟨b, hb, ha, hb, hh.symm⟩
  · intro b hb
    have : v (child (sub S τ) b) ∈ v (sub T σ) := by
      rw [h3]; exact (hv _ (sub_wf hS τ h2) _).2 ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hh⟩ := (hv _ (sub_wf hT σ h1) _).1 this
    rw [child_sub, child_sub] at hh
    exact ⟨a, ha, ha, hb, hh⟩

lemma hc1 (v) (hv : IsCoding v) (T) (hT : IsWfTree T) : HereditarilyCountable (v T) := by
  intro y hy
  have : ∃ S, IsWfTree S ∧ v S = y := by
    induction hy using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨T, hT, rfl⟩
    | head h _ ih =>
      obtain ⟨S, hS, rfl⟩ := ih
      obtain ⟨a, ha, h'⟩ := (hv S hS _).1 h
      exact ⟨_, child_wf hS ha, h'⟩
  obtain ⟨S, hS, rfl⟩ := this
  refine (Set.countable_range (fun a => v (child S a))).mono ?_
  intro z hz
  obtain ⟨a, _, h⟩ := (hv S hS z).1 hz
  exact ⟨a, h⟩

lemma hc2 (v) (hv : IsCoding v) (x : ZFSet.{0}) :
    HereditarilyCountable x → ∃ T, IsWfTree T ∧ v T = x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
  intro hx
  have h1 : ∀ z : {z : ZFSet.{0} | z ∈ x}, ∃ T, IsWfTree T ∧ v T = z.1 := fun z =>
    ih z.1 z.2 (fun y hy => hx y (hy.tail z.2))
  choose t ht1 ht2 using h1
  have : Countable {z : ZFSet.{0} | z ∈ x} := (hx x Relation.ReflTransGen.refl).to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat {z : ZFSet.{0} | z ∈ x}
  let T : Set (List ℕ) := {σ | σ = [] ∨ ∃ z, ∃ ρ ∈ t z, σ = e z :: ρ}
  have hch : ∀ z, child T (e z) = t z := by
    intro z
    ext ρ
    constructor
    · rintro (h | ⟨z', ρ', h', h⟩)
      · cases h
      · obtain ⟨h3, h4⟩ := List.cons.inj h
        rw [he h3, h4]; exact h'
    · intro h
      exact Or.inr ⟨z, ρ, h, rfl⟩
  have hroot : ∀ z, [e z] ∈ T := fun z => Or.inr ⟨z, [], (ht1 z).1, rfl⟩
  have hroot' : ∀ a, [a] ∈ T → ∃ z, a = e z := by
    rintro a (h | ⟨z, ρ, _, h⟩)
    · cases h
    · exact ⟨z, (List.cons.inj h).1⟩
  have hT : IsWfTree T := by
    refine ⟨Or.inl rfl, ?_, ?_⟩
    · intro σ a h
      cases σ with
      | nil => exact Or.inl rfl
      | cons b σ =>
        rcases h with h | ⟨z, ρ, h', h⟩
        · cases h
        · obtain ⟨h3, h4⟩ := List.cons.inj h
          refine Or.inr ⟨z, σ, (ht1 z).2.1 σ a ?_, by rw [h3]⟩
          have h5 : σ ++ [a] = ρ := h4
          rw [h5]; exact h'
    · rintro ⟨f, hf⟩
      obtain ⟨z, hz⟩ := hroot' (f 0) (by simpa using hf 1)
      apply (ht1 z).2.2
      refine ⟨fun n => f (n+1), fun n => ?_⟩
      rw [← hch z, ← hz]
      have := hf (n+1)
      rw [List.range_succ_eq_map, List.map_cons, List.map_map] at this
      exact this
  refine ⟨T, hT, ?_⟩
  ext y
  rw [hv T hT]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨z, rfl⟩ := hroot' a ha
    rw [hch, ht2] at h
    rw [← h]; exact z.2
  · intro hy
    exact ⟨e ⟨y, hy⟩, hroot _, by rw [hch, ht2]⟩

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_514007.main := by
  refine ⟨?_, OMA_H_O.ex_coding, OMA_H_O.uniq, fun v hv => ⟨fun x => ⟨OMA_H_O.hc2 v hv x, ?_⟩,
    fun T S hT hS => ⟨OMA_H_O.bis' v hv T S hT hS, OMA_H_O.bis v hv T hT S hS⟩, ?_⟩⟩
  · rintro ⟨v, hv⟩
    have h := hv ∅ (by rintro ⟨f, hf⟩; exact hf 0)
    have h2 : v ∅ ∈ ZFSet.range (fun a : ℕ => v (OMA.S_mo_514007.child ∅ a)) := by
      rw [ZFSet.mem_range]
      exact ⟨0, rfl⟩
    rw [← h] at h2
    exact ZFSet.mem_irrefl _ h2
  · rintro ⟨T, hT, rfl⟩
    exact OMA_H_O.hc1 v hv T hT
  · rintro A hA hcl x ⟨T, hT, rfl⟩ y hy
    obtain ⟨a, ha, h⟩ := (hv T (hA T hT) y).1 hy
    exact ⟨_, hcl T hT a ha, h⟩
