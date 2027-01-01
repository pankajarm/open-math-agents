import OMAStatements.S_mo_204254_c2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

open OMA.S_mo_204254_c2

private theorem extend {c : Color} {b : Bool} {r : Nat} {V W : Finset Nat}
    (h : found c b r W) (hw : W ⊆ V) : found c b r V := by
  obtain ⟨S,hS,hc,hm⟩ := h
  exact ⟨S,Finset.Subset.trans hS hw,hc,hm⟩

private theorem augment {c : Color} {b : Bool} {r a : Nat} {V W : Finset Nat}
    (h : found c b r W) (ha : a ∈ V) (hw : W ⊆ V.erase a)
    (he : ∀ v ∈ W, edge c a v = b) : found c b (r+1) V := by
  obtain ⟨S,hS,hc,hm⟩ := h
  have hs : S ⊆ V := Finset.Subset.trans hS (Finset.Subset.trans hw (Finset.erase_subset _ _))
  have hn : a ∉ S := fun hx => (Finset.notMem_erase _ _) (hw (hS hx))
  refine ⟨insert a S,Finset.insert_subset ha hs,?_,?_⟩
  · rw [Finset.card_insert_of_notMem hn]
    omega
  · intro i hi j hj hne
    rcases Finset.mem_insert.mp hi with rfl|hsi <;>
      rcases Finset.mem_insert.mp hj with rfl|hsj
    · exact False.elim (hne rfl)
    · exact he j (hS hsj)
    · rw [show edge c i j = edge c j i by unfold edge; rw [min_comm,max_comm]]
      exact he i (hS hsi)
    · exact hm i hsi j hsj hne

private theorem large (c : Color) (k : Nat) : ∀ (r s : Nat) (V : Finset Nat),
    r+s ≤ k → 2^k ≤ V.card → found c true r V ∨ found c false s V := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro r s V hsum hsize
    cases r with
    | zero => exact Or.inl ⟨∅,by simp,by simp,by simp⟩
    | succ r =>
      cases s with
      | zero => exact Or.inr ⟨∅,by simp,by simp,by simp⟩
      | succ s =>
        cases k with
        | zero => omega
        | succ k =>
          have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
          rw [Nat.pow_succ] at hsize
          obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
          let W := V.erase a
          let P := fun i => edge c a i = true
          have part := Finset.card_filter_add_card_filter_not (s := W) P
          have hw : W.card = V.card-1 := Finset.card_erase_of_mem ha
          by_cases hb : 2^k ≤ (W.filter P).card
          · have hsub : W.filter P ⊆ V.erase a := Finset.filter_subset _ _
            rcases ih k (by omega) r (s+1) _ (by omega) hb with h|h
            · exact Or.inl (augment h ha hsub (fun i hi => (Finset.mem_filter.mp hi).2))
            · exact Or.inr (extend h (Finset.Subset.trans hsub (Finset.erase_subset _ _)))
          · have hc : 2^k ≤ (W.filter (fun i => ¬P i)).card := by omega
            have hsub : W.filter (fun i => ¬P i) ⊆ V.erase a := Finset.filter_subset _ _
            rcases ih k (by omega) (r+1) s _ (by omega) hc with h|h
            · exact Or.inl (extend h (Finset.Subset.trans hsub (Finset.erase_subset _ _)))
            · apply Or.inr
              apply augment h ha hsub
              intro i hi
              exact Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2

private theorem monotone {r s n m : Nat} (h : arrows r s n) (he : n ≤ m) :
    arrows r s m := by
  intro c
  exact (h c).imp (fun hs => extend hs (Finset.range_mono he))
    (fun hs => extend hs (Finset.range_mono he))

private theorem binary {r s : Nat} (D : Nat → Bool) (hd : ∀ n, D n = true ↔ arrows r s n)
    (k lo : Nat) (hl : ∀ n, n < lo → ¬arrows r s n) (hu : arrows r s (lo+2^k-1)) :
    arrows r s (search D k lo) ∧ ∀ n, n < search D k lo → ¬arrows r s n := by
  induction k generalizing lo with
  | zero => simpa [search] using And.intro hu hl
  | succ k ih =>
    rw [search]
    split
    next h => exact ih lo hl ((hd _).mp h)
    next h =>
      apply ih
      · intro n hn he
        exact h ((hd _).mpr (monotone he (by omega)))
      · rw [Nat.pow_succ] at hu
        rwa [show lo+2^k+2^k-1 = lo+2^k*2-1 by omega]

theorem OMA.solution : type_of% @OMA.S_mo_204254_c2.main := by
  intro r s _ _ D hd
  apply binary D hd (r+s+1) 0 (by intro n h; omega)
  intro c
  apply large c (r+s) r s _ (by omega)
  rw [Finset.card_range,Nat.pow_succ]
  have h : 0 < (2:Nat)^(r+s) := Nat.pow_pos (by decide)
  omega
