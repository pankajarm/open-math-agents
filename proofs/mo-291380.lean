import OMAStatements.S_mo_291380
import Mathlib

def adj291380 (m : ℕ) : Fin m ⊕ Fin m → Fin m ⊕ Fin m → Prop
  | .inl i, .inl j => i ≠ j
  | .inl _, .inr j => j.val = 0
  | .inr i, .inl _ => i.val = 0
  | .inr i, .inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val

def G291380 (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) where
  Adj := adj291380 m
  symm := by
    constructor
    intro u v h
    cases u <;> cases v <;> simp only [adj291380] at h ⊢ <;> first | exact h.symm | exact h | omega
  loopless := by
    constructor
    intro u h
    cases u <;> simp [adj291380] at h

lemma adjG291380 (m : ℕ) (u v : Fin m ⊕ Fin m) :
    (G291380 m).Adj u v ↔ adj291380 m u v := Iff.rfl

def f291380 (m : ℕ) : Fin m ⊕ Fin m → ℕ
  | .inl _ => 0
  | .inr j => j.val + 1

lemma adj_f291380 (m : ℕ) (u v : Fin m ⊕ Fin m) (h : (G291380 m).Adj u v) :
    f291380 m v ≤ f291380 m u + 1 := by
  cases u <;> cases v <;> simp only [G291380, adj291380] at h <;> simp only [f291380] <;> omega

lemma walk_f291380 (m : ℕ) {u v : Fin m ⊕ Fin m} (p : (G291380 m).Walk u v) :
    f291380 m v ≤ f291380 m u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := adj_f291380 m _ _ h
    rw [SimpleGraph.Walk.length_cons]
    omega

lemma conn291380 (m : ℕ) (hm : 0 < m) : (G291380 m).Connected := by
  have r : ∀ w, (G291380 m).Reachable (.inl ⟨0, hm⟩) w := by
    intro w
    cases w with
    | inl i =>
      by_cases hi : (⟨0, hm⟩ : Fin m) = i
      · rw [hi]
      · exact SimpleGraph.Adj.reachable ((adjG291380 m _ _).2 hi)
    | inr j =>
      obtain ⟨k, hk⟩ := j
      induction k with
      | zero => exact SimpleGraph.Adj.reachable ((adjG291380 m _ _).2 rfl)
      | succ k ih =>
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        rw [adjG291380]
        simp [adj291380]
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (r u).symm.trans (r v), ⟨.inl ⟨0, hm⟩⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_291380.main := by
  intro m hm
  refine ⟨G291380 m, conn291380 m hm, fun i j hij => hij, ?_⟩
  have key : ∀ i j : Fin m, (j : ℕ) + 1 ≤ (G291380 m).dist (.inl i) (.inr j) := by
    intro i j
    obtain ⟨p, hp⟩ := (conn291380 m hm).exists_walk_length_eq_dist (.inl i) (.inr j)
    have := walk_f291380 m p
    simp only [f291380] at this
    omega
  have h1 : ∑ i : Fin m, ∑ j : Fin m, ((j : ℕ) + 1) ≤
      ∑ u : Fin m ⊕ Fin m, ∑ v : Fin m ⊕ Fin m, (G291380 m).dist u v := by
    simp only [Fintype.sum_sum_type]
    have : ∑ i : Fin m, ∑ j : Fin m, ((j : ℕ) + 1) ≤
        ∑ i : Fin m, ∑ j : Fin m, (G291380 m).dist (.inl i) (.inr j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    have h2 : ∑ i : Fin m, ∑ j : Fin m, (G291380 m).dist (.inl i) (.inr j) ≤
        ∑ i : Fin m, (∑ j : Fin m, (G291380 m).dist (.inl i) (.inl j) +
          ∑ j : Fin m, (G291380 m).dist (.inl i) (.inr j)) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left _ _
    omega
  have h3 : ∑ i : Fin m, ∑ j : Fin m, ((j : ℕ) + 1) = m * (∑ j ∈ Finset.range m, j + m) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Fin.sum_univ_eq_sum_range (fun j => j + 1) m, Finset.sum_add_distrib]
    simp
  have h4 := Finset.sum_range_id_mul_two m
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [h3] at h1
  simp only [Nat.add_sub_cancel] at h4
  nlinarith
