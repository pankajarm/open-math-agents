import OMAStatements.S_arxiv_2309_12248
import Mathlib

namespace OMA.W242
open OMA.S_arxiv_2309_12248

def Q (G : Graph 9) (b : Fin 9 → Bool) : Prop :=
  (∀ i, b i = true → i ∈ G.vertices) → 2 ≤ (Finset.univ.filter (fun i => b i = true)).card →
    (∃ i ∈ G.vertices, b i = false) →
    (G.edges.filter (fun e => b e.1 = true ∧ b e.2 = true)).card ≤
      2 * (Finset.univ.filter (fun i => b i = true)).card - 3

instance (G : Graph 9) (b : Fin 9 → Bool) : Decidable (Q G b) := by
  unfold Q; infer_instance

theorem vecEq (b : Fin 9 → Bool) : b = ![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8] := by
  funext i; fin_cases i <;> rfl

theorem circuit_of (G : Graph 9) (h1 : 4 ≤ G.vertices.card)
    (h2 : ∀ e ∈ G.edges, e.1 < e.2 ∧ endpoints e ⊆ G.vertices)
    (h3 : G.edges.card = 2 * G.vertices.card - 2)
    (hq : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool, Q G ![b0, b1, b2, b3, b4, b5, b6, b7, b8]) : Circuit G := by
  refine ⟨h1, h2, h3, ?_⟩
  intro S hS h2S hne
  have hSV : S ⊆ G.vertices := Finset.mem_powerset.1 hS
  let b : Fin 9 → Bool := fun i => decide (i ∈ S)
  have := hq (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8)
  rw [← vecEq b] at this
  have hf : Finset.univ.filter (fun i => b i = true) = S := by
    ext i; simp [b]
  unfold Q at this
  rw [hf] at this
  have hind : inducedEdges G S = G.edges.filter (fun e => b e.1 = true ∧ b e.2 = true) := by
    unfold inducedEdges
    apply Finset.filter_congr
    intro e _
    simp [b, endpoints, Finset.insert_subset_iff]
  rw [hind]
  apply this
  · intro i hi
    simp only [b, decide_eq_true_eq] at hi
    exact hSV hi
  · exact h2S
  · obtain ⟨i, hiV, hiS⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne hSV hne)
    exact ⟨i, hiV, by simp [b, hiS]⟩

def gG : Graph 9 := ⟨⟨(([0, 1, 2, 3, 4, 5, 6, 7, 8] : List (Fin 9)) : Multiset (Fin 9)), by decide⟩, ⟨(([(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (2, 3), (3, 4), (4, 5), (1, 5), (1, 6), (2, 6), (6, 7), (6, 8), (0, 7), (0, 8), (7, 8)] : List (Edge 9)) : Multiset (Edge 9)), by decide⟩⟩

theorem c_gG : Circuit gG :=
  circuit_of gG (by unfold gG; decide +kernel) (by unfold gG endpoints; decide +kernel)
    (by unfold gG; decide +kernel) (by unfold Q gG; decide +kernel)

def gW6 : Graph 9 := ⟨⟨(([0, 1, 2, 3, 4, 5, 6] : List (Fin 9)) : Multiset (Fin 9)), by decide⟩, ⟨(([(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 6), (2, 6), (2, 3), (3, 4), (4, 5), (1, 5)] : List (Edge 9)) : Multiset (Edge 9)), by decide⟩⟩

theorem c_gW6 : Circuit gW6 :=
  circuit_of gW6 (by unfold gW6; decide +kernel) (by unfold gW6 endpoints; decide +kernel)
    (by unfold gW6; decide +kernel) (by unfold Q gW6; decide +kernel)

def gW5 : Graph 9 := ⟨⟨(([0, 1, 2, 3, 4, 5] : List (Fin 9)) : Multiset (Fin 9)), by decide⟩, ⟨(([(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (3, 4), (4, 5), (1, 5)] : List (Edge 9)) : Multiset (Edge 9)), by decide⟩⟩

theorem c_gW5 : Circuit gW5 :=
  circuit_of gW5 (by unfold gW5; decide +kernel) (by unfold gW5 endpoints; decide +kernel)
    (by unfold gW5; decide +kernel) (by unfold Q gW5; decide +kernel)

def gW4 : Graph 9 := ⟨⟨(([0, 1, 2, 3, 4] : List (Fin 9)) : Multiset (Fin 9)), by decide⟩, ⟨(([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4), (1, 4)] : List (Edge 9)) : Multiset (Edge 9)), by decide⟩⟩

theorem c_gW4 : Circuit gW4 :=
  circuit_of gW4 (by unfold gW4; decide +kernel) (by unfold gW4 endpoints; decide +kernel)
    (by unfold gW4; decide +kernel) (by unfold Q gW4; decide +kernel)

def gR : Graph 9 := ⟨⟨(([0, 1, 2, 6, 7, 8] : List (Fin 9)) : Multiset (Fin 9)), by decide⟩, ⟨(([(0, 1), (0, 2), (1, 2), (1, 6), (2, 6), (6, 7), (6, 8), (0, 7), (0, 8), (7, 8)] : List (Edge 9)) : Multiset (Edge 9)), by decide⟩⟩

theorem c_gR : Circuit gR :=
  circuit_of gR (by unfold gR; decide +kernel) (by unfold gR endpoints; decide +kernel)
    (by unfold gR; decide +kernel) (by unfold Q gR; decide +kernel)

def kA : Graph 9 := ⟨⟨(([0, 1, 2, 3] : List (Fin 9)) : Multiset (Fin 9)), by decide⟩, ⟨(([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] : List (Edge 9)) : Multiset (Edge 9)), by decide⟩⟩

theorem c_kA : Circuit kA :=
  circuit_of kA (by unfold kA; decide +kernel) (by unfold kA endpoints; decide +kernel)
    (by unfold kA; decide +kernel) (by unfold Q kA; decide +kernel)

def kB : Graph 9 := ⟨⟨(([0, 1, 3, 4] : List (Fin 9)) : Multiset (Fin 9)), by decide⟩, ⟨(([(0, 1), (0, 3), (0, 4), (1, 3), (1, 4), (3, 4)] : List (Edge 9)) : Multiset (Edge 9)), by decide⟩⟩

theorem c_kB : Circuit kB :=
  circuit_of kB (by unfold kB; decide +kernel) (by unfold kB endpoints; decide +kernel)
    (by unfold kB; decide +kernel) (by unfold Q kB; decide +kernel)

def kC : Graph 9 := ⟨⟨(([0, 1, 4, 5] : List (Fin 9)) : Multiset (Fin 9)), by decide⟩, ⟨(([(0, 1), (0, 4), (0, 5), (1, 4), (1, 5), (4, 5)] : List (Edge 9)) : Multiset (Edge 9)), by decide⟩⟩

theorem c_kC : Circuit kC :=
  circuit_of kC (by unfold kC; decide +kernel) (by unfold kC endpoints; decide +kernel)
    (by unfold kC; decide +kernel) (by unfold Q kC; decide +kernel)

def kD : Graph 9 := ⟨⟨(([0, 1, 2, 6] : List (Fin 9)) : Multiset (Fin 9)), by decide⟩, ⟨(([(0, 1), (0, 2), (0, 6), (1, 2), (1, 6), (2, 6)] : List (Edge 9)) : Multiset (Edge 9)), by decide⟩⟩

theorem c_kD : Circuit kD :=
  circuit_of kD (by unfold kD; decide +kernel) (by unfold kD endpoints; decide +kernel)
    (by unfold kD; decide +kernel) (by unfold Q kD; decide +kernel)

def kE : Graph 9 := ⟨⟨(([0, 6, 7, 8] : List (Fin 9)) : Multiset (Fin 9)), by decide⟩, ⟨(([(0, 6), (0, 7), (0, 8), (6, 7), (6, 8), (7, 8)] : List (Edge 9)) : Multiset (Edge 9)), by decide⟩⟩

theorem c_kE : Circuit kE :=
  circuit_of kE (by unfold kE; decide +kernel) (by unfold kE endpoints; decide +kernel)
    (by unfold kE; decide +kernel) (by unfold Q kE; decide +kernel)


def nb (S : Finset (Fin 9)) : Finset (Fin 9) :=
  Finset.univ.filter (fun v => v ∉ S ∧ ∃ w ∈ S, (v, w) ∈ gG.edges ∨ (w, v) ∈ gG.edges)

theorem sepB : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
    3 ≤ (Finset.univ.filter (fun i => ![b0, b1, b2, b3, b4, b5, b6, b7, b8] i = true)).card →
    (nb (Finset.univ.filter (fun i => ![b0, b1, b2, b3, b4, b5, b6, b7, b8] i = true))).card ≤ 2 →
    7 ≤ (Finset.univ.filter (fun i => ![b0, b1, b2, b3, b4, b5, b6, b7, b8] i = true)).card +
      (nb (Finset.univ.filter (fun i => ![b0, b1, b2, b3, b4, b5, b6, b7, b8] i = true))).card := by
  unfold nb gG
  decide +kernel

theorem sepLemma : ∀ S : Finset (Fin 9), 3 ≤ S.card → (nb S).card ≤ 2 →
    7 ≤ S.card + (nb S).card := by
  intro S
  let b : Fin 9 → Bool := fun i => decide (i ∈ S)
  have := sepB (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8)
  rw [← vecEq b] at this
  have hf : Finset.univ.filter (fun i => b i = true) = S := by
    ext i; simp [b]
  rw [hf] at this
  exact this


theorem t_kA : HasCRTree kA := .leaf c_kA (by decide +kernel)
theorem t_kB : HasCRTree kB := .leaf c_kB (by decide +kernel)
theorem t_kC : HasCRTree kC := .leaf c_kC (by decide +kernel)
theorem t_kD : HasCRTree kD := .leaf c_kD (by decide +kernel)
theorem t_kE : HasCRTree kE := .leaf c_kE (by decide +kernel)

def dW4 : Decomposition gW4 where
  left := kA
  right := kB
  eliminated := (1, 3)
  left_circuit := c_kA
  right_circuit := c_kB
  left_smaller := by decide +kernel
  right_smaller := by decide +kernel
  shared := by decide +kernel
  union_vertices := by decide +kernel
  resultant := by decide +kernel

theorem t_W4 : HasCRTree gW4 := .split c_gW4 dW4 t_kA t_kB

def dW5 : Decomposition gW5 where
  left := gW4
  right := kC
  eliminated := (1, 4)
  left_circuit := c_gW4
  right_circuit := c_kC
  left_smaller := by decide +kernel
  right_smaller := by decide +kernel
  shared := by decide +kernel
  union_vertices := by decide +kernel
  resultant := by decide +kernel

theorem t_W5 : HasCRTree gW5 := .split c_gW5 dW5 t_W4 t_kC

def dW6 : Decomposition gW6 where
  left := gW5
  right := kD
  eliminated := (1, 2)
  left_circuit := c_gW5
  right_circuit := c_kD
  left_smaller := by decide +kernel
  right_smaller := by decide +kernel
  shared := by decide +kernel
  union_vertices := by decide +kernel
  resultant := by decide +kernel

theorem t_W6 : HasCRTree gW6 := .split c_gW6 dW6 t_W5 t_kD

def dR : Decomposition gR where
  left := kD
  right := kE
  eliminated := (0, 6)
  left_circuit := c_kD
  right_circuit := c_kE
  left_smaller := by decide +kernel
  right_smaller := by decide +kernel
  shared := by decide +kernel
  union_vertices := by decide +kernel
  resultant := by decide +kernel

theorem t_R : HasCRTree gR := .split c_gR dR t_kD t_kE

def D0 : Decomposition gG where
  left := gW6
  right := kE
  eliminated := (0, 6)
  left_circuit := c_gW6
  right_circuit := c_kE
  left_smaller := by decide +kernel
  right_smaller := by decide +kernel
  shared := by decide +kernel
  union_vertices := by decide +kernel
  resultant := by decide +kernel

theorem D0split : IsTwoSplit D0 := by
  unfold IsTwoSplit D0 endpoints
  decide +kernel

def dE : Decomposition gG where
  left := gW5
  right := gR
  eliminated := (1, 2)
  left_circuit := c_gW5
  right_circuit := c_gR
  left_smaller := by decide +kernel
  right_smaller := by decide +kernel
  shared := by decide +kernel
  union_vertices := by decide +kernel
  resultant := by decide +kernel

theorem peakE : PeakVariables dE = 10 := by
  unfold PeakVariables dE
  decide +kernel

theorem peak_ge (D : Decomposition gG) (hs : IsTwoSplit D) : 12 ≤ PeakVariables D := by
  have hl := D.left_circuit.2.2.1
  have hr := D.right_circuit.2.2.1
  have hlv := D.left_circuit.2.1
  have hrv := D.right_circuit.2.1
  suffices h7 : 7 ≤ D.left.vertices.card ∨ 7 ≤ D.right.vertices.card by
    unfold PeakVariables
    rcases h7 with h7 | h7
    · exact le_max_of_le_left (by omega)
    · exact le_max_of_le_right (by omega)
  by_cases hr7 : 7 ≤ D.right.vertices.card
  · exact Or.inr hr7
  left
  have hGv : gG.vertices = Finset.univ := by decide +kernel
  have hunion : D.left.vertices ∪ D.right.vertices = Finset.univ := by
    rw [D.union_vertices, hGv]
  have hedge : ∀ e ∈ gG.edges, e ∈ D.left.edges ∨ e ∈ D.right.edges := by
    intro e he
    rw [← D.resultant] at he
    exact Finset.mem_union.1 (Finset.mem_of_mem_erase he)
  set S := Finset.univ \ D.right.vertices with hSdef
  have hScard : S.card = 9 - D.right.vertices.card := by
    rw [hSdef, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
  have hS3 : 3 ≤ S.card := by omega
  have hSl : S ⊆ D.left.vertices := by
    intro v hv
    have hv' : v ∉ D.right.vertices := (Finset.mem_sdiff.1 hv).2
    have : v ∈ D.left.vertices ∪ D.right.vertices := by rw [hunion]; exact Finset.mem_univ v
    rcases Finset.mem_union.1 this with h | h
    · exact h
    · exact absurd h hv'
  have hsub : nb S ⊆ endpoints D.eliminated := by
    intro v hv
    simp only [nb, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hvS, w, hwS, hvw⟩ := hv
    have hvR : v ∈ D.right.vertices := by
      by_contra hc
      exact hvS (Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hc⟩)
    have hwR : w ∉ D.right.vertices := (Finset.mem_sdiff.1 hwS).2
    obtain ⟨e, he, hve, hwe⟩ : ∃ e ∈ gG.edges, v ∈ endpoints e ∧ w ∈ endpoints e := by
      rcases hvw with h | h
      · exact ⟨(v, w), h, by simp [endpoints], by simp [endpoints]⟩
      · exact ⟨(w, v), h, by simp [endpoints], by simp [endpoints]⟩
    rcases hedge e he with h | h
    · have hvL : v ∈ D.left.vertices := (hlv e h).2 hve
      rw [← hs]
      exact Finset.mem_inter.2 ⟨hvL, hvR⟩
    · exact absurd ((hrv e h).2 hwe) hwR
  have hend : (endpoints D.eliminated).card ≤ 2 := by
    unfold endpoints
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hnb2 : (nb S).card ≤ 2 := (Finset.card_le_card hsub).trans hend
  have key := sepLemma S hS3 hnb2
  have hnbl : nb S ⊆ D.left.vertices := by
    intro v hv
    have := hsub hv
    rw [← hs] at this
    exact (Finset.mem_inter.1 this).1
  have hdisj : Disjoint S (nb S) := by
    rw [Finset.disjoint_left]
    intro v hv hv2
    simp only [nb, Finset.mem_filter] at hv2
    exact hv2.2.1 hv
  have := Finset.card_le_card (Finset.union_subset hSl hnbl)
  rw [Finset.card_union_of_disjoint hdisj] at this
  omega

end OMA.W242

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_12248.main) := by
  intro h
  obtain ⟨D, hD2, -, hmin⟩ := h 9 OMA.W242.gG OMA.W242.c_gG
    ⟨OMA.W242.D0, OMA.W242.D0split, OMA.W242.t_W6, OMA.W242.t_kE⟩
  have hE := hmin OMA.W242.dE ⟨OMA.W242.t_W5, OMA.W242.t_R⟩
  have h1 := OMA.W242.peakE
  have h2 := OMA.W242.peak_ge D hD2
  omega
