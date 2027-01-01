import OMAStatements.S_mo_464445_c2
import Mathlib

namespace MO464445C2

open OMA.S_mo_464445_c2

lemma handshake {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (hF : F ⊆ G.edgeFinset) :
    ∑ v, deg F v = 2 * F.card := by
  unfold deg
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ e ∈ F, (∑ v : V, if v ∈ e then 1 else 0) = 2 := by
    intro e he
    have hnd : ¬ e.IsDiag := by
      have := hF he
      rw [SimpleGraph.mem_edgeFinset] at this
      exact G.not_isDiag_of_mem_edgeSet this
    rw [← Finset.card_filter]
    have : (Finset.univ.filter (fun v : V => v ∈ e)) = e.toFinset := by
      ext v; simp [Sym2.mem_toFinset]
    rw [this, Sym2.card_toFinset_of_not_isDiag e hnd]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]

lemma odd_even_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (O : Finset (Sym2 V)) (hO : IsOddSub G O) : Even (Fintype.card V) := by
  have h := handshake G O hO.1
  have hmod : (∑ v, deg O v) % 2 = Fintype.card V % 2 := by
    rw [Finset.sum_nat_mod]
    have : ∀ v ∈ (Finset.univ : Finset V), deg O v % 2 = 1 := fun v _ =>
      Nat.odd_iff.1 (hO.2 v)
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ]
  rw [h] at hmod
  rw [Nat.even_iff]
  omega

lemma dimer {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → V) (hpp : ∀ v, p (p v) = v) (hadj : ∀ v, G.Adj v (p v)) :
    IsOddSub G (Finset.univ.image (fun v => s(v, p v))) := by
  refine ⟨?_, ?_⟩
  · intro e he
    rw [Finset.mem_image] at he
    obtain ⟨w, _, rfl⟩ := he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hadj w
  · intro v
    unfold deg
    have : (Finset.univ.image (fun v => s(v, p v))).filter (fun e => v ∈ e) = {s(v, p v)} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨w, rfl⟩, hv⟩
        rcases Sym2.mem_iff.1 hv with h | h
        · rw [h]
        · rw [h, hpp, Sym2.eq_swap]
      · rintro rfl
        exact ⟨⟨v, rfl⟩, Sym2.mem_mk_left _ _⟩
    rw [this, Finset.card_singleton]
    exact odd_one

lemma grid_adj (m n : ℕ) (x y : Fin m × Fin n) : (grid m n).Adj x y ↔
    ((x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val) ∧ x.2 = y.2 ∨
      (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) ∧ x.1 = y.1) := by
  simp [grid, SimpleGraph.pathGraph_adj]

/-- Flip the parity partner of `i` in `Fin k`, for even `k`. -/
def flip {k : ℕ} (hk : k % 2 = 0) (i : Fin k) : Fin k :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by
    have := i.isLt; split_ifs <;> omega⟩

lemma flip_val {k : ℕ} (hk : k % 2 = 0) (i : Fin k) :
    (flip hk i).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1 := rfl

lemma flip_flip {k : ℕ} (hk : k % 2 = 0) (i : Fin k) : flip hk (flip hk i) = i := by
  apply Fin.ext
  rw [flip_val, flip_val]
  split_ifs <;> omega

lemma flip_adj {k : ℕ} (hk : k % 2 = 0) (i : Fin k) :
    i.val + 1 = (flip hk i).val ∨ (flip hk i).val + 1 = i.val := by
  rw [flip_val]; split_ifs <;> omega

lemma exists_odd (m n : ℕ) (h : Even (m * n)) : ∃ O, IsOddSub (grid m n) O := by
  rcases Nat.even_mul.1 h with hm | hn
  · have hm' : m % 2 = 0 := Nat.even_iff.1 hm
    refine ⟨_, dimer (grid m n) (fun x => (flip hm' x.1, x.2)) ?_ ?_⟩
    · intro x; simp [flip_flip]
    · intro x
      rw [grid_adj]
      exact Or.inl ⟨flip_adj hm' x.1, rfl⟩
  · have hn' : n % 2 = 0 := Nat.even_iff.1 hn
    refine ⟨_, dimer (grid m n) (fun x => (x.1, flip hn' x.2)) ?_ ?_⟩
    · intro x; simp [flip_flip]
    · intro x
      rw [grid_adj]
      exact Or.inr ⟨flip_adj hn' x.2, rfl⟩

end MO464445C2

theorem OMA.solution : type_of% @OMA.S_mo_464445_c2.main := by
  refine ⟨fun V _ _ G _ O hO => MO464445C2.odd_even_card G O hO, ?_⟩
  intro m n
  constructor
  · rintro ⟨O, hO⟩
    have := MO464445C2.odd_even_card _ O hO
    simpa [Fintype.card_prod, Fintype.card_fin] using this
  · exact MO464445C2.exists_odd m n
