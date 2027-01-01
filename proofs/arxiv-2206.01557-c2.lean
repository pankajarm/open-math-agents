import OMAStatements.S_arxiv_2206_01557_c2
import Mathlib

open OMA.S_arxiv_2206_01557_c2

namespace TwoConst

lemma wqo_bool : IsWqo (fun x y : Bool × Bool => x ≤ y) := by
  intro f
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact ⟨i, j, h', h.le⟩
  · exact ⟨j, i, h', h.ge⟩

lemma labels_of_constants (C : GraphClass) (h : FailsWithTwoConstants C) :
    ¬ IsWqo (Labelled.le : Labelled C (Bool × Bool) → Labelled C (Bool × Bool) → Prop) := by
  intro hL
  apply h
  intro f
  obtain ⟨i, j, hij, e, he⟩ := hL fun k =>
    { n := (f k).n, G := (f k).G, mem := (f k).mem,
      lab := fun v => (decide (v = (f k).a), decide (v = (f k).b)) }
  refine ⟨i, j, hij, e, ?_, ?_⟩
  · have := (he (f i).a).1
    simpa [Bool.le_iff_imp] using this
  · have := (he (f i).b).2
    simpa [Bool.le_iff_imp] using this

lemma path_rigid {m n : ℕ} (e : SimpleGraph.pathGraph (m + 2) ↪g SimpleGraph.pathGraph (n + 2))
    (h0 : e 0 = 0) : ∀ (k : ℕ) (hk : k < m + 2), (e ⟨k, hk⟩).val = k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | k
    · have : (⟨0, hk⟩ : Fin (m + 2)) = 0 := rfl
      rw [this, h0]; rfl
    · have hk' : k < m + 2 := by omega
      have h1 := ih k (by omega) hk'
      have hadj : (SimpleGraph.pathGraph (m + 2)).Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := by
        rw [SimpleGraph.pathGraph_adj]; left; rfl
      have h2 := e.map_rel_iff.2 hadj
      have h2' : (SimpleGraph.pathGraph (n + 2)).Adj (e ⟨k, hk'⟩) (e ⟨k + 1, hk⟩) := h2
      rw [SimpleGraph.pathGraph_adj, h1] at h2'
      rcases h2' with h | h
      · exact h.symm
      · exfalso
        rcases k with _ | k
        · omega
        · have h3 := ih k (by omega) (by omega)
          have h4 : e ⟨k, by omega⟩ = e ⟨k + 1 + 1, hk⟩ := Fin.ext (by omega)
          have h5 := congrArg Fin.val (e.injective h4)
          simp at h5; omega

lemma no_path_emb {m n : ℕ} (hmn : m < n)
    (e : SimpleGraph.pathGraph (m + 2) ↪g SimpleGraph.pathGraph (n + 2))
    (h0 : e 0 = 0) (h1 : e (Fin.last _) = Fin.last _) : False := by
  have h := path_rigid e h0 (m + 1) (by omega)
  have h2 : e ⟨m + 1, by omega⟩ = Fin.last _ := h1
  rw [h2] at h
  simp at h
  omega

def pathEmb {m n : ℕ} (h : m ≤ n) : SimpleGraph.pathGraph m ↪g SimpleGraph.pathGraph n where
  toFun := Fin.castLE h
  inj' := Fin.castLE_injective h
  map_rel_iff' := by
    intro a b
    simp [SimpleGraph.pathGraph_adj]

def complEmb {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ↪g H) : Gᶜ ↪g Hᶜ where
  toFun := e
  inj' := e.injective
  map_rel_iff' := by
    intro a b
    simp [SimpleGraph.compl_adj]

lemma fails (C : GraphClass) (hC : Hereditary C) (hP : HasLongPaths C) :
    FailsWithTwoConstants C := by
  intro hw
  rcases hP with hP | hP
  · have hall : ∀ n, C n (SimpleGraph.pathGraph n) := by
      intro n
      obtain ⟨k, hk, hCk⟩ := hP n
      exact hC _ _ _ _ ⟨pathEmb hk⟩ hCk
    obtain ⟨i, j, hij, e, ha, hb⟩ := hw fun k =>
      { n := k + 2, G := SimpleGraph.pathGraph (k + 2), mem := hall _, a := 0, b := Fin.last _ }
    exact no_path_emb hij e ha hb
  · have hall : ∀ n, C n (SimpleGraph.pathGraph n)ᶜ := by
      intro n
      obtain ⟨k, hk, hCk⟩ := hP n
      exact hC _ _ _ _ ⟨complEmb (pathEmb hk)⟩ hCk
    obtain ⟨i, j, hij, e, ha, hb⟩ := hw fun k =>
      { n := k + 2, G := (SimpleGraph.pathGraph (k + 2))ᶜ, mem := hall _, a := 0,
        b := Fin.last _ }
    have e' : ∃ e' : SimpleGraph.pathGraph (i + 2) ↪g SimpleGraph.pathGraph (j + 2),
        ∀ v, e' v = e v := by
      refine ⟨{ toFun := e, inj' := e.injective, map_rel_iff' := ?_ }, fun _ => rfl⟩
      intro a b
      have h := (complEmb e).map_rel_iff (a := a) (b := b)
      have h' : ((SimpleGraph.pathGraph (j + 2))ᶜᶜ).Adj (e a) (e b) ↔
        ((SimpleGraph.pathGraph (i + 2))ᶜᶜ).Adj a b := h
      rw [compl_compl, compl_compl] at h'
      exact h'
    obtain ⟨e', he'⟩ := e'
    exact no_path_emb hij e' ((he' _).trans ha) ((he' _).trans hb)

end TwoConst

open TwoConst in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_01557_c2.main := by
  refine ⟨fun C h => ⟨wqo_bool, labels_of_constants C h⟩, fails, fun C hC hP => ⟨fun _ =>
    fails C hC hP, fun h => ⟨Bool × Bool, inferInstance, wqo_bool, labels_of_constants C h⟩⟩⟩
