import OMAStatements.S_mo_451749
import Mathlib.Tactic

namespace OMA.S_mo_451749

lemma w6_pl_adj_some (a b : ℤ) : pendantLine.Adj (some a) (some b) ↔ (a + 1 = b ∨ b + 1 = a) := by
  constructor
  · rintro (⟨x, y, hx, hy, h⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
    · obtain rfl : a = x := Option.some.inj hx
      obtain rfl : b = y := Option.some.inj hy
      exact h
    · cases h1
    · cases h2
  · intro h
    exact Or.inl ⟨a, b, rfl, rfl, h⟩

lemma w6_lg_adj (a b : ℤ) : lineGraph.Adj a b ↔ (a + 1 = b ∨ b + 1 = a) := Iff.rfl

lemma w6_walk_exists {V : Type*} (G : SimpleGraph V) (f : ℤ → V)
    (hf : ∀ a, G.Adj (f a) (f (a+1))) :
    ∀ n : ℕ, ∀ a b : ℤ, b = a + n → ∃ p : G.Walk (f a) (f b), p.length = n := by
  intro n
  induction n with
  | zero =>
    intro a b h
    simp only [Nat.cast_zero, add_zero] at h
    subst h
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    intro a b h
    obtain ⟨p, hp⟩ := ih (a+1) b (by push_cast at h ⊢; omega)
    exact ⟨.cons (hf a) p, by simp [hp]⟩

lemma w6_walk_exists' {V : Type*} (G : SimpleGraph V) (f : ℤ → V)
    (hf : ∀ a, G.Adj (f a) (f (a+1))) (a b : ℤ) :
    ∃ p : G.Walk (f a) (f b), p.length = (b - a).natAbs := by
  rcases le_total a b with h | h
  · exact w6_walk_exists G f hf _ a b (by omega)
  · obtain ⟨p, hp⟩ := w6_walk_exists G f hf (a - b).natAbs b a (by omega)
    exact ⟨p.reverse, by simp [hp]; omega⟩

def w6pos : Option ℤ → ℤ
  | none => -1
  | some m => m

lemma w6_pos_adj {u v : Option ℤ} (h : pendantLine.Adj u v) :
    w6pos u - w6pos v ≤ 1 ∧ w6pos v - w6pos u ≤ 1 := by
  rcases h with ⟨a, b, rfl, rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [w6pos] <;> omega

lemma w6_pos_walk {u v : Option ℤ} (p : pendantLine.Walk u v) :
    w6pos v - w6pos u ≤ p.length ∧ w6pos u - w6pos v ≤ p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := w6_pos_adj h
    simp only [SimpleGraph.Walk.length_cons]
    push_cast
    omega

lemma w6_lg_walk {u v : ℤ} (p : lineGraph.Walk u v) : v - u ≤ p.length ∧ u - v ≤ p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [w6_lg_adj] at h
    simp only [SimpleGraph.Walk.length_cons]
    push_cast
    omega

end OMA.S_mo_451749

open OMA.S_mo_451749 in
theorem OMA.solution : type_of% @OMA.S_mo_451749.main := by
  have hfs : ∀ a : ℤ, pendantLine.Adj (some a) (some (a+1)) :=
    fun a => (w6_pl_adj_some a (a+1)).mpr (Or.inl rfl)
  have hfl : ∀ a : ℤ, lineGraph.Adj a (a+1) := fun a => (w6_lg_adj a (a+1)).mpr (Or.inl rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- connected
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨some 0, ?_⟩
    intro v
    cases v with
    | none => exact (SimpleGraph.Adj.reachable (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    | some m =>
      obtain ⟨p, _⟩ := w6_walk_exists' pendantLine some hfs 0 m
      exact ⟨p⟩
  · intro v
    cases v with
    | none =>
      apply Set.Finite.subset (Set.finite_singleton (some 0))
      intro w hw
      rw [SimpleGraph.mem_neighborSet] at hw
      rcases hw with ⟨a, b, h1, _, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · cases h1
      · simp [h2]
      · cases h1
    | some m =>
      apply Set.Finite.subset (s := ({none, some (m+1), some (m-1)} : Set (Option ℤ))) (Set.toFinite _)
      intro w hw
      rw [SimpleGraph.mem_neighborSet] at hw
      rcases hw with ⟨a, b, h1, h2, h3⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · obtain rfl : m = a := Option.some.inj h1
        subst h2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq, reduceCtorEq,
          false_or]
        omega
      · cases h1
      · simp [h2]
  · intro r
    refine ⟨some ((r:ℤ)+1), ?_⟩
    have hb1 : ∀ w ∈ ball pendantLine (some ((r:ℤ)+1)) r,
        ∃ m : ℤ, w = some m ∧ (m - (r+1)).natAbs ≤ r := by
      rintro w ⟨p, hp⟩
      have := w6_pos_walk p
      cases w with
      | none => simp [w6pos] at this; omega
      | some m => exact ⟨m, rfl, by simp [w6pos] at this; omega⟩
    have hfwd : ∀ w : ball pendantLine (some ((r:ℤ)+1)) r,
        w6pos w.1 - ((r:ℤ)+1) ∈ ball lineGraph 0 r := by
      intro w
      obtain ⟨m, hm, hmr⟩ := hb1 w.1 w.2
      rw [hm]
      obtain ⟨p, hp⟩ := w6_walk_exists' lineGraph (fun a => a) hfl 0 (w6pos (some m) - ((r:ℤ)+1))
      refine ⟨p, ?_⟩
      rw [hp]
      simp only [w6pos, sub_zero]
      omega
    have hbwd : ∀ m : ball lineGraph 0 r, some (m.1 + ((r:ℤ)+1)) ∈ ball pendantLine (some ((r:ℤ)+1)) r := by
      intro m
      obtain ⟨q, hq⟩ := m.2
      have := w6_lg_walk q
      obtain ⟨p, hp⟩ := w6_walk_exists' pendantLine some hfs ((r:ℤ)+1) (m.1 + ((r:ℤ)+1))
      refine ⟨p, ?_⟩
      rw [hp]
      omega
    refine ⟨{ toFun := fun w => ⟨w6pos w.1 - ((r:ℤ)+1), hfwd w⟩,
              invFun := fun m => ⟨some (m.1 + ((r:ℤ)+1)), hbwd m⟩,
              left_inv := ?_, right_inv := ?_ }, ?_, ?_⟩
    · intro w
      obtain ⟨m, hm, _⟩ := hb1 w.1 w.2
      apply Subtype.ext
      simp only [hm, w6pos, sub_add_cancel]
    · intro m
      apply Subtype.ext
      simp only [w6pos, add_sub_cancel_right]
    · simp only [Equiv.coe_fn_mk, w6pos, sub_self]
    · intro x y
      obtain ⟨a, ha, _⟩ := hb1 x.1 x.2
      obtain ⟨b, hb, _⟩ := hb1 y.1 y.2
      simp only [Equiv.coe_fn_mk, ha, hb, w6pos, w6_pl_adj_some, w6_lg_adj]
      omega
  · rintro v ⟨e, he0, hadj⟩
    have hA : pendantLine.Adj (some 0) none := Or.inr (Or.inr ⟨rfl, rfl⟩)
    have hB : pendantLine.Adj (some 0) (some 1) := (w6_pl_adj_some 0 1).mpr (Or.inl rfl)
    have hC : pendantLine.Adj (some 0) (some (-1)) := (w6_pl_adj_some 0 (-1)).mpr (Or.inr rfl)
    have mA : none ∈ ball pendantLine (some 0) 1 := ⟨.cons hA .nil, by simp⟩
    have mB : some 1 ∈ ball pendantLine (some 0) 1 := ⟨.cons hB .nil, by simp⟩
    have mC : some (-1) ∈ ball pendantLine (some 0) 1 := ⟨.cons hC .nil, by simp⟩
    have eA := (hadj ⟨some 0, ⟨.nil, Nat.zero_le 1⟩⟩ ⟨none, mA⟩).mp hA
    have eB := (hadj ⟨some 0, ⟨.nil, Nat.zero_le 1⟩⟩ ⟨some 1, mB⟩).mp hB
    have eC := (hadj ⟨some 0, ⟨.nil, Nat.zero_le 1⟩⟩ ⟨some (-1), mC⟩).mp hC
    rw [he0, w6_lg_adj] at eA eB eC
    have nAB : (e ⟨none, mA⟩).1 ≠ (e ⟨some 1, mB⟩).1 := by
      intro h
      have := e.injective (Subtype.ext h)
      simp at this
    have nAC : (e ⟨none, mA⟩).1 ≠ (e ⟨some (-1), mC⟩).1 := by
      intro h
      have := e.injective (Subtype.ext h)
      simp at this
    have nBC : (e ⟨some 1, mB⟩).1 ≠ (e ⟨some (-1), mC⟩).1 := by
      intro h
      have := e.injective (Subtype.ext h)
      simp at this
    omega
