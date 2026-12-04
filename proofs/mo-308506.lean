import OMAStatements.S_mo_308506
import Mathlib

namespace OMA.S_mo_308506.Pf
open OMA.S_mo_308506

theorem pathOK_iff (adj : ℕ → ℕ → Bool) (a : ℕ) (l : List ℕ) :
    pathOK adj a l ↔ (a :: (l ++ [0])).IsChain (fun x y => adj x y = true) := by
  induction l generalizing a with
  | nil => simp [pathOK]
  | cons y ys ih => simp [pathOK, ih, List.isChain_cons_cons]

theorem orders_count (adj : ℕ → ℕ → Bool) : ∀ k (s : Finset ℕ) (last : ℕ), s.card = k →
    Finite (Orders adj s last) ∧ Nat.card (Orders adj s last) = walkRec adj k s last
  | 0, s, last, hs => by
    have hs' : s = ∅ := Finset.card_eq_zero.mp hs
    subst hs'
    have key : ∀ o : Orders adj ∅ last, o.val = [] := fun o => by
      have := o.2.2.1; simpa using this
    cases h : adj last 0
    · have : IsEmpty (Orders adj ∅ last) := ⟨fun o => by
        have h1 := o.2.2.2; rw [key o] at h1; simp [pathOK, h] at h1⟩
      refine ⟨inferInstance, ?_⟩
      simp [walkRec, h]
    · have : Unique (Orders adj ∅ last) :=
        { default := ⟨[], by simp, by simp, by simp [pathOK, h]⟩,
          uniq := fun o => Subtype.ext (key o) }
      refine ⟨inferInstance, ?_⟩
      simp [walkRec, h]
  | k+1, s, last, hs => by
    have hfin : ∀ y : (s.filter (fun y => adj last y = true)),
        Finite (Orders adj (s.erase y.1) y.1) ∧
        Nat.card (Orders adj (s.erase y.1) y.1) = walkRec adj k (s.erase y.1) y.1 := by
      intro y
      have hy : y.1 ∈ s := (Finset.mem_filter.mp y.2).1
      exact orders_count adj k _ _ (by rw [Finset.card_erase_of_mem hy, hs]; rfl)
    have : ∀ y : (s.filter (fun y => adj last y = true)),
        Finite (Orders adj (s.erase y.1) y.1) := fun y => (hfin y).1
    let g : (Σ y : (s.filter (fun y => adj last y = true)), Orders adj (s.erase y.1) y.1) →
        Orders adj s last := fun p =>
      ⟨p.1.1 :: p.2.1, by
        have hy : p.1.1 ∈ s := (Finset.mem_filter.mp p.1.2).1
        have hn : p.1.1 ∉ p.2.1 := by
          intro hm
          have : p.1.1 ∈ p.2.1.toFinset := List.mem_toFinset.mpr hm
          rw [p.2.2.2.1] at this
          simp at this
        refine ⟨List.nodup_cons.mpr ⟨hn, p.2.2.1⟩, ?_, ?_⟩
        · rw [List.toFinset_cons, p.2.2.2.1, Finset.insert_erase hy]
        · exact ⟨(Finset.mem_filter.mp p.1.2).2, p.2.2.2.2⟩⟩
    have ginj : Function.Injective g := by
      rintro ⟨⟨y, hy⟩, o⟩ ⟨⟨y', hy'⟩, o'⟩ h
      simp only [g, Subtype.mk.injEq, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1
      have : o = o' := Subtype.ext h2
      subst this
      rfl
    have gsurj : Function.Surjective g := by
      rintro ⟨l, hnd, hset, hp⟩
      cases l with
      | nil =>
        exfalso
        have : s = ∅ := by rw [← hset]; rfl
        rw [this] at hs; simp at hs
      | cons y ys =>
        have hy : y ∈ s := by rw [← hset]; simp
        have hys : ys.toFinset = s.erase y := by
          rw [← hset, List.toFinset_cons, Finset.erase_insert]
          exact fun h => (List.nodup_cons.mp hnd).1 (List.mem_toFinset.mp h)
        refine ⟨⟨⟨y, Finset.mem_filter.mpr ⟨hy, hp.1⟩⟩,
          ⟨ys, (List.nodup_cons.mp hnd).2, hys, hp.2⟩⟩, rfl⟩
    have e := Equiv.ofBijective g ⟨ginj, gsurj⟩
    refine ⟨Finite.of_equiv _ e, ?_⟩
    rw [← Nat.card_congr e, Nat.card_sigma]
    simp only [walkRec]
    rw [← Finset.sum_filter]
    rw [Finset.sum_coe_sort (s.filter (fun y => adj last y = true))
      (fun y => Nat.card (Orders adj (s.erase y) y))]
    apply Finset.sum_congr rfl
    intro y hy
    have hy' : y ∈ s := (Finset.mem_filter.mp hy).1
    exact (orders_count adj k _ _ (by rw [Finset.card_erase_of_mem hy', hs]; rfl)).2

theorem adj_symm (t : Tree) (x y : ℕ) : adjacent t x y = adjacent t y x := by
  unfold adjacent
  rw [decide_eq_decide]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨Ne.symm h1, h2.symm⟩

def revOrd (t : Tree) (s : Finset ℕ) (o : Orders (adjacent t) s 0) : Orders (adjacent t) s 0 :=
  ⟨o.1.reverse, List.nodup_reverse.mpr o.2.1, by rw [List.toFinset_reverse]; exact o.2.2.1, by
    have h := (pathOK_iff _ 0 _).mp o.2.2.2
    rw [pathOK_iff]
    have h2 := List.isChain_reverse.mpr h
    have e : (0 :: (o.1 ++ [0])).reverse = 0 :: (o.1.reverse ++ [0]) := by simp
    rw [e] at h2
    have hs : (fun a b : ℕ => adjacent t b a = true) = (fun a b => adjacent t a b = true) := by
      funext a b; rw [adj_symm]
    rw [hs] at h2
    exact h2⟩

theorem revOrd_invol (t : Tree) (s : Finset ℕ) : Function.Involutive (revOrd t s) := by
  intro o; apply Subtype.ext; simp [revOrd]

theorem forward_rev (l : List ℕ) (hnd : l.Nodup) (hl : 2 ≤ l.length) :
    forward l ↔ ¬ forward l.reverse := by
  unfold forward
  rw [List.head?_reverse, List.getLast?_reverse]
  cases l with
  | nil => simp at hl
  | cons a l' =>
    cases l' with
    | nil => simp at hl
    | cons b l'' =>
      have hne : (a :: b :: l'').getLast (by simp) ≠ a := by
        intro h
        rw [List.getLast_cons (by simp)] at h
        have hm := List.getLast_mem (l := b :: l'') (by simp)
        rw [h] at hm
        exact (List.nodup_cons.mp hnd).1 hm
      rw [List.getLast?_eq_some_getLast (by simp)]
      simp only [List.head?_cons, Option.getD_some]
      omega

theorem card_HC (t : Tree) (h2 : 2 ≤ t.size) : Nat.card (HamiltonCycles t) = graphDP t := by
  classical
  have hcard : (otherVertices t).card = t.size := by
    unfold otherVertices
    rw [Finset.card_image_of_injective _ Nat.succ_injective, Finset.card_range]
  obtain ⟨hfin, hc⟩ := orders_count (adjacent t) _ (otherVertices t) 0 rfl
  have hlen : ∀ o : Orders (adjacent t) (otherVertices t) 0, 2 ≤ o.1.length := by
    intro o
    rw [← List.toFinset_card_of_nodup o.2.1, o.2.2.1, hcard]; exact h2
  let e : {o : Orders (adjacent t) (otherVertices t) 0 // forward o.1} ≃
      {o : Orders (adjacent t) (otherVertices t) 0 // ¬ forward o.1} :=
    Equiv.subtypeEquiv (revOrd_invol t _).toPerm (fun o => forward_rev o.1 o.2.1 (hlen o))
  have hsplit := Nat.card_congr (Equiv.sumCompl (fun o : Orders (adjacent t) (otherVertices t) 0 => forward o.1))
  rw [Nat.card_sum, ← Nat.card_congr e] at hsplit
  unfold graphDP walkDP
  rw [← hc, ← hsplit]
  show Nat.card {o : Orders (adjacent t) (otherVertices t) 0 // forward o.1} = _
  omega

end OMA.S_mo_308506.Pf
namespace OMA.S_mo_308506.Pf
open OMA.S_mo_308506

theorem bucket_eq : ∀ N j, shapeBucket (shapeCache N) j =
    if 1 ≤ j ∧ j ≤ N then nextShapes (shapeCache (j-1)) (j-1) else ([],[])
  | 0, j => by rw [if_neg (by omega)]; simp [shapeBucket, shapeCache]
  | N+1, j => by
    have ih := bucket_eq N j
    unfold shapeBucket at ih ⊢
    rw [shapeCache, List.lookup_cons]
    by_cases h : j = N+1
    · subst h; simp
    · have : (j == N+1) = false := by simpa using h
      rw [this]
      simp only
      rw [ih]
      by_cases h2 : 1 ≤ j ∧ j ≤ N
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

theorem bucket_stable (N j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ N) :
    shapeBucket (shapeCache N) j = shapeBucket (shapeCache j) j := by
  rw [bucket_eq, bucket_eq, if_pos ⟨h1, h2⟩, if_pos ⟨h1, le_refl _⟩]

theorem mem_bucket1 {N j : ℕ} {x : Tree} (h : x ∈ (shapeBucket (shapeCache N) j).1) :
    1 ≤ j ∧ j ≤ N ∧ x ∈ (shapeBucket (shapeCache j) j).1 := by
  by_cases hj : 1 ≤ j ∧ j ≤ N
  · rw [bucket_stable N j hj.1 hj.2] at h; exact ⟨hj.1, hj.2, h⟩
  · rw [bucket_eq, if_neg hj] at h; simp at h

theorem mem_bucket2 {N j : ℕ} {x : Forest} (h : x ∈ (shapeBucket (shapeCache N) j).2) :
    1 ≤ j ∧ j ≤ N ∧ x ∈ (shapeBucket (shapeCache j) j).2 := by
  by_cases hj : 1 ≤ j ∧ j ≤ N
  · rw [bucket_stable N j hj.1 hj.2] at h; exact ⟨hj.1, hj.2, h⟩
  · rw [bucket_eq, if_neg hj] at h; simp at h

theorem bucket_succ (m : ℕ) : shapeBucket (shapeCache (m+1)) (m+1) = nextShapes (shapeCache m) m := by
  rw [bucket_eq, if_pos ⟨by omega, le_refl _⟩]; rfl

theorem tree_pos (t : Tree) : 1 ≤ t.size := by
  cases t <;> simp [Tree.size]

theorem forest_pos (f : Forest) : 1 ≤ f.size := by
  cases f with
  | single t => simp [Forest.size]; exact tree_pos t
  | snoc f t => simp [Forest.size]; have := tree_pos t; omega

theorem sizes : ∀ n, (∀ t ∈ (shapeBucket (shapeCache n) n).1, t.size = n) ∧
    (∀ f ∈ (shapeBucket (shapeCache n) n).2, f.size = n)
  | 0 => by simp [shapeBucket, shapeCache]
  | m+1 => by
    rw [bucket_succ]
    have ht : ∀ t ∈ (nextShapes (shapeCache m) m).1, t.size = m+1 := by
      intro t ht
      simp only [nextShapes, joinShapes, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range] at ht
      rcases ht with ht | ⟨i, hi, f, hf, t', ht', rfl⟩
      · split_ifs at ht with h0
        · simp at ht; subst ht; subst h0; simp [Tree.size]
        · simp at ht
      · obtain ⟨a1, a2, a3⟩ := mem_bucket2 hf
        obtain ⟨b1, b2, b3⟩ := mem_bucket1 ht'
        have e1 := (sizes i).2 f a3
        have e2 := (sizes (m-i)).1 t' b3
        simp only [Tree.size]; omega
    refine ⟨ht, ?_⟩
    intro f hf
    rw [show (nextShapes (shapeCache m) m).2 = (nextShapes (shapeCache m) m).1.map Forest.single ++
      joinShapes (fun j => (shapeBucket (shapeCache m) j).2) (fun j => (shapeBucket (shapeCache m) j).1)
        Forest.snoc (m+1) from rfl] at hf
    simp only [List.mem_append, List.mem_map, joinShapes, List.mem_flatMap, List.mem_range] at hf
    rcases hf with ⟨t, htm, rfl⟩ | ⟨i, hi, f, hf, t', ht', rfl⟩
    · simp only [Forest.size]; exact ht t htm
    · obtain ⟨a1, a2, a3⟩ := mem_bucket2 hf
      obtain ⟨b1, b2, b3⟩ := mem_bucket1 ht'
      have e1 := (sizes i).2 f a3
      have e2 := (sizes (m+1-i)).1 t' b3
      simp only [Forest.size]; omega
termination_by n => n
decreasing_by all_goals omega

theorem complete : ∀ n, (∀ t : Tree, t.size = n → t ∈ (shapeBucket (shapeCache n) n).1) ∧
    (∀ f : Forest, f.size = n → f ∈ (shapeBucket (shapeCache n) n).2)
  | 0 => by
    refine ⟨fun t ht => ?_, fun f hf => ?_⟩
    · have := tree_pos t; omega
    · have := forest_pos f; omega
  | m+1 => by
    have IH : ∀ k, k < m+1 → (∀ t : Tree, t.size = k → t ∈ (shapeBucket (shapeCache k) k).1) ∧
        (∀ f : Forest, f.size = k → f ∈ (shapeBucket (shapeCache k) k).2) :=
      fun k hk => complete k
    rw [bucket_succ]
    have ht : ∀ t : Tree, t.size = m+1 → t ∈ (nextShapes (shapeCache m) m).1 := by
      intro t hts
      simp only [nextShapes, joinShapes, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range]
      cases t with
      | leaf =>
        simp [Tree.size] at hts; subst hts; left; simp
      | node f t' =>
        right
        simp only [Tree.size] at hts
        have p1 := forest_pos f
        have p2 := tree_pos t'
        refine ⟨f.size, by omega, f, ?_, t', ?_, rfl⟩
        · show f ∈ (shapeBucket (shapeCache m) f.size).2
          rw [bucket_stable m f.size p1 (by omega)]
          exact (IH f.size (by omega)).2 f rfl
        · show t' ∈ (shapeBucket (shapeCache m) (m - f.size)).1
          have e : m - f.size = t'.size := by omega
          rw [e, bucket_stable m t'.size p2 (by omega)]
          exact (IH t'.size (by omega)).1 t' rfl
    refine ⟨ht, ?_⟩
    intro f hfs
    rw [show (nextShapes (shapeCache m) m).2 = (nextShapes (shapeCache m) m).1.map Forest.single ++
      joinShapes (fun j => (shapeBucket (shapeCache m) j).2) (fun j => (shapeBucket (shapeCache m) j).1)
        Forest.snoc (m+1) from rfl]
    simp only [List.mem_append, List.mem_map, joinShapes, List.mem_flatMap, List.mem_range]
    cases f with
    | single t =>
      left; exact ⟨t, ht t (by simpa [Forest.size] using hfs), rfl⟩
    | snoc f t' =>
      right
      simp only [Forest.size] at hfs
      have p1 := forest_pos f
      have p2 := tree_pos t'
      refine ⟨f.size, by omega, f, ?_, t', ?_, rfl⟩
      · show f ∈ (shapeBucket (shapeCache m) f.size).2
        rw [bucket_stable m f.size p1 (by omega)]
        exact (IH f.size (by omega)).2 f rfl
      · show t' ∈ (shapeBucket (shapeCache m) (m + 1 - f.size)).1
        have e : m + 1 - f.size = t'.size := by omega
        rw [e, bucket_stable m t'.size p2 (by omega)]
        exact (IH t'.size (by omega)).1 t' rfl
termination_by n => n
decreasing_by all_goals omega

theorem best_spec (v : Tree → ℕ) (seed : Tree) : ∀ l : List Tree,
    (bestShape v seed l = seed ∨ bestShape v seed l ∈ l) ∧
    v seed ≤ v (bestShape v seed l) ∧ ∀ t ∈ l, v t ≤ v (bestShape v seed l)
  | [] => by simp [bestShape]
  | t :: ts => by
    obtain ⟨h1, h2, h3⟩ := best_spec v seed ts
    simp only [bestShape]
    split_ifs with h
    · refine ⟨Or.inr (by simp), by omega, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_refl _
      · have := h3 x hx; omega
    · refine ⟨?_, h2, ?_⟩
      · rcases h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact h3 x hx

theorem leafForest_size : ∀ k, (leafForest k).size = k + 1
  | 0 => by simp [leafForest, Forest.size, Tree.size]
  | k+1 => by simp [leafForest, Forest.size, Tree.size, leafForest_size k]

end OMA.S_mo_308506.Pf

theorem OMA.solution : type_of% @OMA.S_mo_308506.main := by
  intro n hn
  have hsz : (OMA.S_mo_308506.extremizer n).size = n - 1 := by
    unfold OMA.S_mo_308506.extremizer
    rcases (OMA.S_mo_308506.Pf.best_spec OMA.S_mo_308506.graphDP (OMA.S_mo_308506.wheel n)
      (OMA.S_mo_308506.fastCandidates (n-1))).1 with h | h
    · rw [h]
      simp only [OMA.S_mo_308506.wheel, OMA.S_mo_308506.Tree.size,
        OMA.S_mo_308506.Pf.leafForest_size]
      omega
    · exact (OMA.S_mo_308506.Pf.sizes (n-1)).1 _ h
  refine ⟨by omega, OMA.S_mo_308506.Pf.card_HC _ (by omega), ?_⟩
  intro t ht
  rw [OMA.S_mo_308506.Pf.card_HC t (by omega)]
  exact (OMA.S_mo_308506.Pf.best_spec OMA.S_mo_308506.graphDP (OMA.S_mo_308506.wheel n)
      (OMA.S_mo_308506.fastCandidates (n-1))).2.2 t
    ((OMA.S_mo_308506.Pf.complete (n-1)).1 t (by omega))
