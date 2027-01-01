import OMAStatements.S_mo_364094_c2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

open OMA.S_mo_364094_c2

open Finset
variable {V : Type} [DecidableEq V] {E : List (V × V)}
  {x y : V}

private theorem extend (h : Reach E x y) (e : V × V) : Reach (e::E) x y := by
  induction h with
  | refl x => exact .refl x
  | edge h => exact .edge (List.mem_cons_of_mem _ h)
  | symm _ ih => exact .symm ih
  | trans _ _ i j => exact .trans i j

private theorem constantOn {f : V → V}
    (hf : ∀ u v, (u,v) ∈ E → f u = f v) (h : Reach E x y) : f x = f y := by
  induction h with
  | refl => rfl
  | edge h => exact hf _ _ h
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

private def merge (p : V → V) (a b u : V) :=
  if p u = p a then p b else p u

private theorem merged {p : V → V} (h : ∀ u v, p u = p v ↔ Reach E u v)
    (a b : V) : ∀ u v, merge p a b u = merge p a b v ↔ Reach ((a,b)::E) u v := by
  intro u v
  have bridge : Reach ((a,b)::E) a b := .edge (by simp)
  have lift : ∀ s t, p s = p t → Reach ((a,b)::E) s t :=
    fun s t eq => extend ((h s t).mp eq) _
  constructor
  · unfold merge
    split <;> rename_i hu
    · split <;> rename_i hv
      · intro _
        exact (lift _ _ hu).trans (lift _ _ hv).symm
      · intro he
        exact ((lift _ _ hu).trans bridge).trans (lift _ _ he)
    · split <;> rename_i hv
      · intro he
        exact ((lift _ _ he).trans bridge.symm).trans (lift _ _ hv).symm
      · exact lift _ _
  · apply constantOn
    intro s t he
    rcases List.mem_cons.mp he with he | he
    · rcases Prod.mk.inj he with ⟨rfl,rfl⟩
      simp [merge]
    · have eq := (h s t).mpr (.edge he)
      simp only [merge,eq]

private theorem dropClass [Fintype V] (p : V → V) (a b : V) (h : p a ≠ p b) :
    univ.image (merge p a b) = (univ.image p).erase (p a) := by
  ext z
  rw [mem_erase, mem_image, mem_image]
  constructor
  · rintro ⟨u,_,rfl⟩
    by_cases hu : p u = p a
    · rw [merge, if_pos hu]
      exact ⟨h.symm,b,mem_univ _,rfl⟩
    · rw [merge, if_neg hu]
      exact ⟨hu,u,mem_univ _,rfl⟩
  · rintro ⟨hz,u,hu,rfl⟩
    exact ⟨u,hu,if_neg hz⟩

private theorem count {n : ℕ} (L : List (Fin n × Fin n)) :
    ∃ p : Fin n → Fin n, (∀ u v, p u = p v ↔ Reach L u v) ∧
      n ≤ L.length + (univ.image p).card ∧
      (cycle L ↔ n < L.length + (univ.image p).card) := by
  induction L with
  | nil =>
    refine ⟨id, ?_, ?_⟩
    · intro u v
      constructor
      · intro h
        change u = v at h
        subst v
        exact .refl _
      · exact constantOn (fun s t h => by simp at h)
    · simp [cycle]
  | cons e L ih =>
    rcases e with ⟨a,b⟩
    obtain ⟨p,hp,hn,hc⟩ := ih
    refine ⟨merge p a b,merged hp a b,?_⟩
    rw [cycle, ← hp, hc, List.length_cons]
    by_cases h : p a = p b
    · have hm : merge p a b = p := by
        funext x
        by_cases he : p x = p a
        · rw [merge, if_pos he, he, h]
        · exact if_neg he
      rw [hm]
      exact ⟨by omega, iff_of_true (Or.inl h) (by omega)⟩
    · rw [dropClass p a b h, or_iff_right h]
      have hm := card_erase_add_one (show p a ∈ univ.image p from
        mem_image.mpr ⟨a,mem_univ _,rfl⟩)
      omega

private theorem cost (k : ℕ) (L : List (V × V)) (t : ℕ) :
    (scan k L t).2 ≤ t+k ∧ ((scan k L t).1 = true ↔ k ≤ L.length) := by
  induction k generalizing L t with
  | zero => simp [scan]
  | succ k ih =>
    cases L with
    | nil => simp [scan]
    | cons e L =>
      rw [scan,List.length_cons]
      obtain ⟨h,g⟩ := ih L (t+1)
      exact ⟨by omega, g.trans (by omega)⟩

theorem OMA.solution : type_of% @OMA.S_mo_364094_c2.main := by
  intro n L
  obtain ⟨p,hp,_,hc⟩ := count L
  refine ⟨⟨p,hp⟩, ?_, ?_⟩
  · intro c h
    have hcard := h p hp
    have bound : (univ.image p).card ≤ n := by
      simpa using (card_image_le (f := p) (s := univ))
    obtain ⟨ht,hv⟩ := cost (n-c+1) L 0
    exact ⟨by omega,by omega,hv.trans ((by omega : n-c+1 ≤ L.length ↔
      n < L.length + (univ.image p).card).trans hc.symm)⟩
  · intro r hr
    have im : univ.image p = {p r} := by
      ext z
      rw [mem_image, mem_singleton]
      constructor
      · rintro ⟨u,_,rfl⟩
        exact ((hp r u).mpr (hr u)).symm
      · rintro rfl
        exact ⟨r,mem_univ _,rfl⟩
    rw [im,card_singleton] at hc
    obtain ⟨ht,hv⟩ := cost n L 0
    exact ⟨by omega,hv.trans ((by omega : n ≤ L.length ↔ n < L.length + 1).trans hc.symm)⟩
