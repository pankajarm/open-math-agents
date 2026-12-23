import OMAStatements.S_arxiv_2303_05723
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_arxiv_2303_05723

open SimpleGraph

open Classical in
noncomputable def parOf {V : Type} (G : SimpleGraph V) (K : Set V) (c : V) (x : V) : V :=
  if h : ∃ y ∈ K, G.Adj x y then h.choose else c

def relOf {V : Type} (K : Set V) (c : V) (par : V → V) (x y : V) : Prop :=
  (x = c ∧ y ∈ K) ∨ (x ∉ K ∧ y = par x)

theorem parOf_spec {V : Type} (G : SimpleGraph V) (K : Set V) (c : V) (hc : c ∈ K)
    (hG : G.Connected) (hI : ∀ x ∈ Kᶜ, ∀ y ∈ Kᶜ, ¬ G.Adj x y) (x : V) (hx : x ∉ K) :
    parOf G K c x ∈ K ∧ G.Adj x (parOf G K c x) := by
  have hex : ∃ y ∈ K, G.Adj x y := by
    have hxc : x ≠ c := fun h => hx (h ▸ hc)
    obtain ⟨p⟩ := hG.preconnected x c
    cases p with
    | nil => exact absurd rfl hxc
    | cons h q =>
      rename_i y
      by_cases hy : y ∈ K
      · exact ⟨y, hy, h⟩
      · exact absurd h (hI x hx y hy)
  unfold parOf
  rw [dif_pos hex]
  exact hex.choose_spec

theorem tree_adj_par {V : Type} (K : Set V) (c : V) (hc : c ∈ K) (par : V → V)
    (hpar : ∀ x ∉ K, par x ∈ K) (T : SimpleGraph V) (hT : T ≤ fromRel (relOf K c par))
    (hTc : T.Connected) (u : V) (hu : u ∉ K) : T.Adj u (par u) := by
  have huc : u ≠ c := fun h => hu (h ▸ hc)
  obtain ⟨p⟩ := hTc.preconnected u c
  cases p with
  | nil => exact absurd rfl huc
  | cons h q =>
    rename_i y
    have hH := hT h
    rw [fromRel_adj] at hH
    rcases hH with ⟨_, (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨_, h3⟩ | ⟨h4, h5⟩)⟩
    · exact absurd h1 huc
    · exact h2 ▸ h
    · exact absurd h3 hu
    · exact absurd (h5 ▸ hpar y h4) hu

theorem tree_adj_c {V : Type} (K : Set V) (c : V) (hc : c ∈ K) (par : V → V)
    (hpar : ∀ x ∉ K, par x ∈ K) (T : SimpleGraph V) (hT : T ≤ fromRel (relOf K c par))
    (hTc : T.Connected) (k : V) (hk : k ∈ K) (hkc : k ≠ c) : T.Adj k c := by
  obtain ⟨p, hp⟩ := (hTc.preconnected k c).exists_isPath
  cases p with
  | nil => exact absurd rfl hkc
  | cons h q =>
    rename_i y
    by_cases hyc : y = c
    · exact hyc ▸ h
    exfalso
    have hH := hT h
    rw [fromRel_adj] at hH
    have hyK : y ∉ K ∧ k = par y := by
      rcases hH with ⟨_, (⟨h1, _⟩ | ⟨h2, _⟩) | (⟨h3, _⟩ | ⟨h4, h5⟩)⟩
      · exact absurd h1 hkc
      · exact absurd hk h2
      · exact absurd h3 hyc
      · exact ⟨h4, h5⟩
    rw [Walk.cons_isPath_iff] at hp
    cases q with
    | nil => exact hyc rfl
    | cons h' q' =>
      rename_i z
      have hz : z = k := by
        have hH' := hT h'
        rw [fromRel_adj] at hH'
        rcases hH' with ⟨_, (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨_, h3⟩ | ⟨h4, h5⟩)⟩
        · exact absurd h1 hyc
        · rw [h2, ← hyK.2]
        · exact absurd h3 hyK.1
        · exact absurd (h5 ▸ hpar z h4) hyK.1
      subst hz
      exact hp.2 (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ (Walk.start_mem_support q'))

theorem dist_le_one_c {V : Type} (T : SimpleGraph V) (c x : V) (h : x = c ∨ T.Adj x c) :
    T.dist x c ≤ 1 := by
  rcases h with rfl | h
  · simp
  · exact (dist_eq_one_iff_adj.2 h).le

end OMA.S_arxiv_2303_05723

open OMA.S_arxiv_2303_05723 SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_05723.main := by
  intro V _ G hG ⟨K, hK, hI⟩
  by_cases hKe : ∃ c, c ∈ K
  · obtain ⟨c, hc⟩ := hKe
    set par := parOf G K c with hpardef
    have hspec := parOf_spec G K c hc hG hI
    have hpar : ∀ x ∉ K, par x ∈ K := fun x hx => (hspec x hx).1
    set H := fromRel (relOf K c par) with hH
    have hHG : H ≤ G := by
      intro x y hxy
      rw [hH, fromRel_adj] at hxy
      rcases hxy with ⟨hne, (⟨rfl, hy⟩ | ⟨hx, rfl⟩) | (⟨rfl, hx⟩ | ⟨hy, rfl⟩)⟩
      · exact hK hc hy hne
      · exact (hspec x hx).2
      · exact hK hx hc hne
      · exact ((hspec y hy).2).symm
    have hreach : ∀ x, H.Reachable x c := by
      have hk : ∀ k ∈ K, H.Reachable k c := by
        intro k hk
        by_cases hkc : k = c
        · rw [hkc]
        · exact (show H.Adj k c from by
            rw [hH, fromRel_adj]; exact ⟨hkc, Or.inr (Or.inl ⟨rfl, hk⟩)⟩).reachable
      intro x
      by_cases hx : x ∈ K
      · exact hk x hx
      · have hadj : H.Adj x (par x) := by
          rw [hH, fromRel_adj]
          exact ⟨fun h => hx (h ▸ hpar x hx), Or.inl (Or.inr ⟨hx, rfl⟩)⟩
        exact hadj.reachable.trans (hk _ (hpar x hx))
    have hHc : H.Connected := by
      have : Nonempty V := ⟨c⟩
      exact Connected.mk (fun x y => (hreach x).trans (hreach y).symm)
    obtain ⟨T, hTH, hTt⟩ := hHc.exists_isTree_le
    have hTc := hTt.connected
    have hKc : ∀ k ∈ K, T.dist k c ≤ 1 := by
      intro k hk
      apply dist_le_one_c
      by_cases hkc : k = c
      · exact Or.inl hkc
      · exact Or.inr (tree_adj_c K c hc par hpar T hTH hTc k hk hkc)
    have hIc : ∀ u ∉ K, T.dist u c ≤ 2 := by
      intro u hu
      have h1 : T.dist u (par u) ≤ 1 :=
        (dist_eq_one_iff_adj.2 (tree_adj_par K c hc par hpar T hTH hTc u hu)).le
      have := hTc.dist_triangle (u := u) (v := par u) (w := c)
      have := hKc _ (hpar u hu)
      omega
    refine ⟨T, hTH.trans hHG, hTt, fun x y hxy => ?_⟩
    have htri := hTc.dist_triangle (u := x) (v := c) (w := y)
    have hsym : T.dist c y = T.dist y c := dist_comm
    by_cases hx : x ∈ K
    · by_cases hy : y ∈ K
      · have := hKc x hx; have := hKc y hy; omega
      · have := hKc x hx; have := hIc y hy
        -- x ∈ K, y ∉ K: route y - par y - c - x would be 3; use symmetric bound
        have h1 : T.dist y (par y) ≤ 1 :=
          (dist_eq_one_iff_adj.2 (tree_adj_par K c hc par hpar T hTH hTc y hy)).le
        have h2 := hTc.dist_triangle (u := x) (v := par y) (w := y)
        have h3 := hTc.dist_triangle (u := x) (v := c) (w := par y)
        have h4 : T.dist c (par y) = T.dist (par y) c := dist_comm
        have h5 := hKc _ (hpar y hy)
        have h6 : T.dist (par y) y = T.dist y (par y) := dist_comm
        omega
    · by_cases hy : y ∈ K
      · have h1 : T.dist x (par x) ≤ 1 :=
          (dist_eq_one_iff_adj.2 (tree_adj_par K c hc par hpar T hTH hTc x hx)).le
        have h2 := hTc.dist_triangle (u := x) (v := par x) (w := y)
        have h3 := hTc.dist_triangle (u := par x) (v := c) (w := y)
        have h5 := hKc _ (hpar x hx)
        have := hKc y hy
        omega
      · exact absurd hxy (hI x hx y hy)
  · push Not at hKe
    obtain ⟨T, hTG, hTt⟩ := hG.exists_isTree_le
    refine ⟨T, hTG, hTt, fun x y hxy => ?_⟩
    exact absurd hxy (hI x (hKe x) y (hKe y))
