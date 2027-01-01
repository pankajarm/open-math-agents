import OMAStatements.S_arxiv_2101_08619_c2
import Mathlib

namespace SG2101
open OMA.S_arxiv_2101_08619_c2

/-- The one-vertex extension property with `t` earlier neighbours and `t + 1` indices. -/
def Ext (t : ℕ) : Prop :=
  ∀ (same p : Fin t → Bool) (g : Fin t → Fin (t + 1)),
    (∀ i j, same i = same j → g i = g j → p i = p j) →
    ∃ (c : Fin (t + 1)) (σ : Bool), ∀ i,
      if same i = true then c ≠ g i else (xor σ (p i) = true ↔ c = g i)

lemma ext2 : Ext 2 := by unfold Ext; decide +kernel
lemma ext3 : Ext 3 := by unfold Ext; decide +kernel

lemma enum {V : Type} [Finite V] (N : Set V) (t : ℕ) (hN : N.ncard ≤ t) (hne : N.Nonempty) :
    ∃ e : Fin t → V, Set.range e = N := by
  classical
  haveI : Fintype N := Fintype.ofFinite _
  haveI : Nonempty N := hne.to_subtype
  have hc : Fintype.card N ≤ Fintype.card (Fin t) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hN
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun i => (Function.invFun φ i : N), ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩; exact (Function.invFun φ i).2
  · intro hx
    obtain ⟨i, hi⟩ := Function.invFun_surjective φ.injective ⟨x, hx⟩
    exact ⟨i, by simp [hi]⟩

lemma build {V : Type} [Finite V] (G H : SimpleGraph V) (hGH : G ≤ H) (neg : V → V → Bool)
    (hneg : ∀ u v, neg u v = neg v u) (b : V → Bool) (hb : ∀ u v, G.Adj u v → b u ≠ b v)
    (r : V → ℕ) (hr : Function.Injective r) (t : ℕ) (hE : Ext t)
    (hH : ∀ v, H.IsClique {u | H.Adj v u ∧ r u < r v} ∧ {u | H.Adj v u ∧ r u < r v}.ncard ≤ t)
    (n : ℕ) :
    ∃ (g : V → Fin (t + 1)) (s : V → Bool), ∀ u v, r u < n → r v < n →
      (H.Adj u v → b u = b v → g u ≠ g v) ∧
      (G.Adj u v → (xor (xor (s u) (neg u v)) (s v) = true ↔ g u = g v)) := by
  classical
  induction n with
  | zero => exact ⟨fun _ => 0, fun _ => false, fun u v h => absurd h (by omega)⟩
  | succ n ih =>
    obtain ⟨g, s, hgs⟩ := ih
    by_cases hv : ∃ v, r v = n
    · obtain ⟨v, hv⟩ := hv
      obtain ⟨c, σ, hc⟩ : ∃ (c : Fin (t + 1)) (σ : Bool), ∀ u, H.Adj v u → r u < n →
          (b v = b u → c ≠ g u) ∧
          (G.Adj v u → (xor (xor σ (neg v u)) (s u) = true ↔ c = g u)) := by
        rcases Set.eq_empty_or_nonempty {u | H.Adj v u ∧ r u < r v} with he | hne
        · refine ⟨0, false, fun u h1 h2 => ?_⟩
          have : u ∈ {u | H.Adj v u ∧ r u < r v} := ⟨h1, by omega⟩
          rw [he] at this; exact this.elim
        · obtain ⟨e, he⟩ := enum _ t (hH v).2 hne
          have hmem : ∀ i, H.Adj v (e i) ∧ r (e i) < r v := by
            intro i
            have : e i ∈ {u | H.Adj v u ∧ r u < r v} := by rw [← he]; exact ⟨i, rfl⟩
            exact this
          obtain ⟨c, σ, hc⟩ := hE (fun i => b v == b (e i)) (fun i => xor (neg v (e i)) (s (e i)))
            (fun i => g (e i)) (by
              intro i j hs hg
              by_cases hij : e i = e j
              · simp only [hij]
              · exfalso
                have h1 := (hH v).1 (hmem i) (hmem j) hij
                have h2 : b (e i) = b (e j) := by
                  revert hs; cases b v <;> cases b (e i) <;> cases b (e j) <;> simp
                have h3 := (hmem i).2
                have h4 := (hmem j).2
                exact (hgs (e i) (e j) (by omega) (by omega)).1 h1 h2 hg)
          refine ⟨c, σ, fun u h1 h2 => ?_⟩
          have hu : u ∈ Set.range e := by rw [he]; exact ⟨h1, by omega⟩
          obtain ⟨i, rfl⟩ := hu
          have := hc i
          constructor
          · intro h
            simpa [h] using this
          · intro h
            have h5 := hb _ _ h
            rw [if_neg (by simpa using h5)] at this
            rw [Bool.xor_assoc]; exact this
      refine ⟨Function.update g v c, Function.update s v σ, fun u w hu hw => ?_⟩
      have hlt : ∀ x, x ≠ v → r x < n + 1 → r x < n := by
        intro x hx h
        have : r x ≠ n := fun h' => hx (hr (h'.trans hv.symm))
        omega
      by_cases h1 : u = v
      · by_cases h2 : w = v
        · subst h1; subst h2
          exact ⟨fun h => absurd h H.irrefl, fun h => absurd h G.irrefl⟩
        · subst h1
          rw [Function.update_self, Function.update_self, Function.update_of_ne h2,
            Function.update_of_ne h2]
          exact ⟨fun h => (hc w h (hlt w h2 hw)).1, fun h => (hc w (hGH h) (hlt w h2 hw)).2 h⟩
      · by_cases h2 : w = v
        · subst h2
          rw [Function.update_self, Function.update_self, Function.update_of_ne h1,
            Function.update_of_ne h1]
          refine ⟨fun h hb' => ((hc u h.symm (hlt u h1 hu)).1 hb'.symm).symm, fun h => ?_⟩
          have := (hc u (hGH h).symm (hlt u h1 hu)).2 h.symm
          rw [hneg u w, eq_comm (a := g u), ← this]
          cases s u <;> cases neg w u <;> cases σ <;> simp
        · rw [Function.update_of_ne h1, Function.update_of_ne h1, Function.update_of_ne h2,
            Function.update_of_ne h2]
          exact hgs u w (hlt u h1 hu) (hlt w h2 hw)
    · push Not at hv
      refine ⟨g, s, fun u w hu hw => hgs u w ?_ ?_⟩
      · have := hv u; omega
      · have := hv w; omega

lemma finish {V : Type} [Finite V] (G : SimpleGraph V) (neg : V → V → Bool)
    (hneg : ∀ u v, neg u v = neg v u) (hbip : G.IsBipartite) (t : ℕ) (hE : Ext t)
    (h : IsPartialKTree G t) : MapsToBipartite G neg (t + 1) := by
  obtain ⟨H, hGH, r, hr, hH⟩ := h
  obtain ⟨col⟩ := hbip
  have hb : ∀ u v, G.Adj u v → decide (col u = 0) ≠ decide (col v = 0) := by
    intro u v huv
    have := col.valid huv
    revert this
    generalize col u = x
    generalize col v = y
    revert x y
    decide
  obtain ⟨N, hN⟩ : ∃ N, ∀ v, r v < N := by
    obtain ⟨N, hN⟩ := (Set.finite_range r).bddAbove
    exact ⟨N + 1, fun v => Nat.lt_succ_of_le (hN ⟨v, rfl⟩)⟩
  obtain ⟨g, s, hgs⟩ := build G H hGH neg hneg _ hb r hr t hE hH N
  exact ⟨fun v => (decide (col v = 0), g v), s,
    fun u v huv => ⟨hb u v huv, (hgs u v (hN u) (hN v)).2 huv⟩⟩

end SG2101

open SG2101 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08619_c2.main := by
  intro V _ G neg hneg hbip
  exact ⟨finish G neg hneg hbip 2 ext2, finish G neg hneg hbip 3 ext3⟩
