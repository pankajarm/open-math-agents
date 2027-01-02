import OMAStatements.S_arxiv_2605_24933_c2
import Mathlib.Init

open OMA.S_arxiv_2605_24933_c2

variable {V : Type} [DecidableEq V]

private def omitSet (D S : List V) := D.filter fun x => decide (x ∉ S)

private theorem memOmit {x : V} {D S : List V} :
    x ∈ omitSet D S ↔ x ∈ D ∧ x ∉ S := by simp [omitSet]

private theorem lowerOmit (D S : List V) (hd : D.Nodup) :
    D.length ≤ (omitSet D S).length + S.length := by
  let T (E : List V) := E.filter fun x => decide (x ∈ S)
  have split (E : List V) : E.length = (omitSet E S).length + (T E).length := by
    induction E with
    | nil => rfl
    | cons x E ih =>
      by_cases h : x ∈ S <;> simp [omitSet, T, h] at * <;> omega
  have ht : (T D).Nodup := hd.sublist List.filter_sublist
  have b : (T D).length ≤ S.length := ht.length_le_of_subset (by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2)
  have := split D
  omega

private theorem upperOmit (U S : List V) (hu : U.Nodup) (all : ∀ x, x ∈ U)
    (hs : S.Nodup) : (omitSet U S).length + S.length ≤ U.length := by
  have h : (omitSet U S ++ S).Nodup := by
    apply List.pairwise_append.mpr
    exact ⟨hu.sublist List.filter_sublist, hs,
      fun x hx y hy e => (memOmit.mp hx).2 (e.symm ▸ hy)⟩
  simpa using h.length_le_of_subset (l₂ := U) (fun {x} _ => all x)

private theorem gap {U : List V} (hu : U.Nodup) (all : ∀ x, x ∈ U)
    {adj : V → V → Prop} {p q : Nat} (hp : PathCount adj U p)
    (hq : CutScore adj q) : q ≤ p := by
  obtain ⟨D, f, r, hd, hf, edges, rfl⟩ := hp
  obtain ⟨S, Y, g, hs, hy, rep, same, rfl⟩ := hq
  let T := (omitSet D S).map f
  have ht : T.Nodup := hf.sublist (List.filter_sublist.map f)
  have descend (x : V) (hx : x ∉ S) : g x ∈ (omitSet U T).map g := by
    induction h : r x using Nat.strongRecOn generalizing x with
    | ind k ih =>
      by_cases hxt : x ∈ T
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hxt
        obtain ⟨wd, ws⟩ := memOmit.mp hw
        obtain ⟨a, lt⟩ := edges w wd
        rw [← same w _ ws hx a]
        exact ih (r w) (by omega) w ws rfl
      · exact List.mem_map.mpr ⟨x, memOmit.mpr ⟨all x, hxt⟩, rfl⟩
  have sub : Y ⊆ (omitSet U T).map g := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (rep z).mp hz
    exact descend x hx
  have a := hy.length_le_of_subset sub
  have b := upperOmit U T hu all ht
  have c := lowerOmit D S hd
  have d : T.length = (omitSet D S).length := List.length_map f
  rw [List.length_map] at a
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_24933_c2.main := by
  intro V inst adj U C L R I sym _ hu all hc cover inv hr partners sep k
  have cut : CutScore adj k := by
    refine ⟨C, omitSet U C, id, hc, hu.sublist List.filter_sublist, ?_, ?_, ?_⟩
    · intro z
      simp [memOmit, all]
    · intro x y hx hy h
      exact ((cover x y h).elim hx hy).elim
    · have a := lowerOmit U C hu
      have b := upperOmit U C hu all hc
      unfold k
      omega
  let D := C ++ C.map L
  let f : V → V := fun x => if x ∈ C then R x else I x
  let r : V → Nat := fun x => if x ∈ C then 1 else if x ∈ C.map L then 0 else 2
  have fC (x) (hx : x ∈ C) : f x = R x := if_pos hx
  have fL (x) (hx : x ∈ C) : f (L x) = x := by
    simp [f, (partners x hx).2.2.1, inv x hx]
  have hL : (C.map L).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hc
    intro x y hx hy h e
    exact h ((inv x hx).symm.trans ((congrArg I e).trans (inv y hy)))
  have path : PathCount adj U k := by
    refine ⟨D, f, r, ?_, ?_, ?_, ?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨hc, hL, ?_⟩
      intro x hx y hy h
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact (partners z hz).2.2.1 (h ▸ hx)
    · have a : C.map (f ∘ L) = C.map id := List.map_congr_left fL
      unfold D
      rw [List.map_append, List.map_map, a, List.map_id, List.map_congr_left fC]
      apply List.pairwise_append.mpr
      refine ⟨hr, hc, ?_⟩
      intro x hx y hy h
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      exact (partners z hz).2.2.2 (h.symm ▸ hy)
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · rw [fC x h]
        have hn : R x ∉ C.map L := by
          intro t
          obtain ⟨a, ha, eq⟩ := List.mem_map.mp t
          exact sep a ha x h eq
        exact ⟨(partners x h).2.1, by simp only [r, if_pos h, if_neg hn, if_neg (partners x h).2.2.2]; decide⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
        rw [fL a ha]
        have hL' : L a ∈ C.map L := List.mem_map.mpr ⟨a, ha, rfl⟩
        exact ⟨sym _ _ (partners a ha).1, by
          simp only [r, if_pos ha, if_neg (partners a ha).2.2.1, if_pos hL']; decide⟩
    · simp [k, D, Nat.two_mul]
  exact ⟨path, fun _ hp => gap hu all hp cut, cut, fun _ hq => gap hu all path hq⟩
