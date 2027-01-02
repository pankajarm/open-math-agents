import OMAStatements.S_mo_164855_c2
import Mathlib

namespace Y1_164855
open OMA.S_mo_164855_c2 Finset

section count
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k M c : ℕ}

/-- Triangle-free, as a rule on adjacencies. -/
def TF : Prop := ∀ x y z, G.Adj x y → G.Adj x z → ¬ G.Adj y z

lemma cA (tf : TF G) (hk : ∀ x, #(G.neighborFinset x) = k)
    (hM : ∀ x y, x ≠ y → ¬ G.Adj x y → #(G.neighborFinset x ∩ G.neighborFinset y) = M)
    (hc : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → ¬ G.Adj x y → ¬ G.Adj y z → ¬ G.Adj x z → #(G.neighborFinset x ∩ G.neighborFinset y ∩ G.neighborFinset z) = c)
    (x a b : V) (hab : a ≠ b) (ha : G.Adj x a) (hb : G.Adj x b) : (k - 2) * (c - 1) = (M - 1) * (M - 2) := by
  have h1 : #(G.neighborFinset x \ {a, b}) = k - 2 := by
    rw [card_sdiff_of_subset, hk, card_pair hab]
    intro z hz; simp at hz; rcases hz with rfl | rfl <;> simpa
  have h2 : #((G.neighborFinset a ∩ G.neighborFinset b).erase x) = M - 1 := by
    rw [card_erase_of_mem (by simp [ha.symm, hb.symm]), hM a b hab (tf x a b ha hb)]
  rw [← h1, ← h2]
  refine card_mul_eq_card_mul (fun p y => G.Adj p y) ?_ ?_
  · intro p hp
    simp only [mem_sdiff, SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton, not_or] at hp
    obtain ⟨hp, pa, pb⟩ := hp
    have : bipartiteAbove (fun p y => G.Adj p y) ((G.neighborFinset a ∩ G.neighborFinset b).erase x) p = (G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset p).erase x := by
      ext z; simp [bipartiteAbove]; tauto
    rw [this, card_erase_of_mem (by simp [ha.symm, hb.symm, hp.symm]),
      hc a b p hab (Ne.symm pb) (Ne.symm pa) (tf x a b ha hb) (tf x b p hb hp) (tf x a p ha hp)]
  · intro y hy
    simp only [mem_erase, mem_inter, SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨yx, ya, yb⟩ := hy
    have : bipartiteBelow (fun p y => G.Adj p y) (G.neighborFinset x \ {a, b}) y = (G.neighborFinset x ∩ G.neighborFinset y) \ {a, b} := by
      ext z; simp [bipartiteBelow, G.adj_comm z y]; tauto
    rw [this, card_sdiff_of_subset, hM x y (Ne.symm yx) (tf a x y ha.symm ya), card_pair hab]
    intro z hz; simp at hz; rcases hz with rfl | rfl
    · simp [ha, ya.symm]
    · simp [hb, yb.symm]

lemma cB (tf : TF G) (hk : ∀ x, #(G.neighborFinset x) = k)
    (hM : ∀ x y, x ≠ y → ¬ G.Adj x y → #(G.neighborFinset x ∩ G.neighborFinset y) = M)
    (hc : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → ¬ G.Adj x y → ¬ G.Adj y z → ¬ G.Adj x z → #(G.neighborFinset x ∩ G.neighborFinset y ∩ G.neighborFinset z) = c)
    (x y : V) (hxy : x ≠ y) (h : ¬ G.Adj x y) :
    ∃ q, q + 2 + 2 * k = Fintype.card V + M ∧ M * (k - 2) = q * c := by
  set t : Finset V := univ.filter fun z => z ≠ x ∧ z ≠ y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z with ht
  refine ⟨#t, ?_, ?_⟩
  · have h1 := card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
    rw [hM x y hxy h, hk, hk] at h1
    have h2 : t = (({x, y} : Finset V) ∪ (G.neighborFinset x ∪ G.neighborFinset y))ᶜ := by
      ext z; simp [ht]
    have h3 : #(({x, y} : Finset V) ∪ (G.neighborFinset x ∪ G.neighborFinset y)) = 2 + #(G.neighborFinset x ∪ G.neighborFinset y) := by
      rw [card_union_of_disjoint, card_pair hxy]
      rw [disjoint_left]
      intro z hz; simp at hz; rcases hz with rfl | rfl
      · simp [G.adj_comm y z, h]
      · simp [h]
    have h4 := card_add_card_compl (({x, y} : Finset V) ∪ (G.neighborFinset x ∪ G.neighborFinset y))
    rw [← h2, h3] at h4
    omega
  · rw [← hM x y hxy h]
    refine card_mul_eq_card_mul (fun p z => G.Adj p z) ?_ ?_
    · intro p hp
      simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hp
      have : bipartiteAbove (fun p y => G.Adj p y) t p = G.neighborFinset p \ {x, y} := by
        ext z
        have a1 := tf p x z hp.1.symm
        have a2 := tf p y z hp.2.symm
        simp [bipartiteAbove, ht]; tauto
      rw [this, card_sdiff_of_subset, hk, card_pair hxy]
      intro z hz; simp at hz; rcases hz with rfl | rfl
      · simp [hp.1.symm]
      · simp [hp.2.symm]
    · intro z hz
      simp only [ht, mem_filter, mem_univ, true_and] at hz
      obtain ⟨z1, z2, z3, z4⟩ := hz
      have : bipartiteBelow (fun p y => G.Adj p y) (G.neighborFinset x ∩ G.neighborFinset y) z = G.neighborFinset x ∩ G.neighborFinset y ∩ G.neighborFinset z := by
        ext w; simp [bipartiteBelow, G.adj_comm w z, and_assoc]
      rw [this, hc x y z hxy (Ne.symm z2) (Ne.symm z1) h z4 z3]

lemma cC (tf : TF G) (hk : ∀ x, #(G.neighborFinset x) = k)
    (hM : ∀ x y, x ≠ y → ¬ G.Adj x y → #(G.neighborFinset x ∩ G.neighborFinset y) = M) (x : V) :
    ∃ q, q + 1 + k = Fintype.card V ∧ k * (k - 1) = q * M := by
  set t : Finset V := univ.filter fun z => z ≠ x ∧ ¬ G.Adj x z with ht
  refine ⟨#t, ?_, ?_⟩
  · have h2 : t = (insert x (G.neighborFinset x))ᶜ := by
      ext z; simp [ht]
    have h4 := card_add_card_compl (insert x (G.neighborFinset x))
    rw [← h2, card_insert_of_notMem (by simp), hk] at h4
    omega
  · rw [← hk x]
    refine card_mul_eq_card_mul (fun p z => G.Adj p z) ?_ ?_
    · intro p hp
      simp only [SimpleGraph.mem_neighborFinset] at hp
      have : bipartiteAbove (fun p y => G.Adj p y) t p = (G.neighborFinset p).erase x := by
        ext z
        have a1 := tf p x z hp.symm
        simp [bipartiteAbove, ht]; tauto
      rw [this, card_erase_of_mem (by simp [hp.symm]), hk, hk]
    · intro z hz
      simp only [ht, mem_filter, mem_univ, true_and] at hz
      have : bipartiteBelow (fun p y => G.Adj p y) (G.neighborFinset x) z = G.neighborFinset x ∩ G.neighborFinset z := by
        ext w; simp [bipartiteBelow, G.adj_comm w z]
      rw [this, hM x z (Ne.symm hz.1) hz.2]
end count

/-- The arithmetic of the three counting equations. -/
lemma arith (v k M c : ℕ) (hk : 3 ≤ k) (hM : 1 ≤ M) (hc : 1 ≤ c)
    (A : (k - 2) * (c - 1) = (M - 1) * (M - 2)) (B : ∃ q, q + 2 + 2 * k = v + M ∧ M * (k - 2) = q * c)
    (C : ∃ q, q + 1 + k = v ∧ k * (k - 1) = q * M) :
    M = k ∨ ∃ m, c = m + 1 ∧ M = (m + 1) * (m + 2) ∧ k = (m + 1) * (m ^ 2 + 5 * m + 5) ∧
      v = (m + 1) ^ 2 * (m + 4) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hM
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨q, B1, B2⟩ := B
  obtain ⟨r, C1, C2⟩ := C
  have A' : ((k : ℤ) + 1) * m = M * (M - 1) := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h
      have : (3 + k - 2) * (1 + m - 1) = 0 := by rw [A]
      have h2 : (k + 1) * m = 0 := by rw [← this]; congr 1 <;> omega
      have h3 : ((k : ℤ) + 1) * m = 0 := by exact_mod_cast h2
      rw [h3]; simp
    · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le h
      have h2 : (k + 1) * m = (1 + M) * M := by
        have e1 : 3 + k - 2 = k + 1 := by omega
        have e2 : 1 + m - 1 = m := by omega
        have e3 : 1 + (1 + M) - 1 = 1 + M := by omega
        have e4 : 1 + (1 + M) - 2 = M := by omega
        rwa [e1, e2, e3, e4] at A
      have h3 : ((k : ℤ) + 1) * m = (1 + M) * M := by exact_mod_cast h2
      rw [h3]; push_cast; ring
  have B' : ((M : ℤ) + 1) * (k + 1) = q * (m + 1) := by
    have e1 : 3 + k - 2 = k + 1 := by omega
    rw [e1] at B2
    have : ((1 + M : ℕ) : ℤ) * (k + 1 : ℕ) = q * (1 + m : ℕ) := by exact_mod_cast B2
    push_cast at this; linear_combination this
  have C' : ((k : ℤ) + 3) * (k + 2) = r * (M + 1) := by
    have e1 : 3 + k - 1 = k + 2 := by omega
    rw [e1] at C2
    have : ((3 + k : ℕ) : ℤ) * (k + 2 : ℕ) = r * (1 + M : ℕ) := by exact_mod_cast C2
    push_cast at this; linear_combination this
  have Q : (q : ℤ) = r - k - 3 + M := by
    have : ((q + 2 + 2 * (3 + k) : ℕ) : ℤ) = (v + (1 + M) : ℕ) := by exact_mod_cast B1
    have h2 : ((r + 1 + (3 + k) : ℕ) : ℤ) = v := by exact_mod_cast C1
    push_cast at this h2; linarith
  have E : ((M : ℤ) + 1) ^ 2 * (k + 1) = (m + 1) * ((k + 3) * (k + 2) + (M + 1) * (M - k - 3)) := by
    rw [Q] at B'
    linear_combination (M + 1 : ℤ) * B' - (m + 1 : ℤ) * C'
  have F : ((M : ℤ) * (M - 1)) * ((M - m) * (M + 1 - (m + 1) * (m + 2))) = 0 := by
    linear_combination (-(m : ℤ) ^ 2) * E +
      ((M + 1 : ℤ) ^ 2 * m - (m + 1) * ((k + 1) * m + M * (M - 1) + 3 * m - (M + 1) * m)) * A'
  have fin : ∀ j : ℕ, (M : ℤ) + 1 = (j + 1) * (j + 2) → (k : ℤ) + 3 = (j + 1) * (j ^ 2 + 5 * j + 5) →
      v = (j + 1) ^ 2 * (j + 4) ^ 2 := by
    intro j h1 h2
    have h3 : (r : ℤ) = (j ^ 2 + 5 * j + 5) * (j ^ 2 + 4 * j + 2) := by
      have : ((j : ℤ) + 1) * (j + 2) ≠ 0 := by positivity
      apply mul_right_cancel₀ this
      rw [← h1, ← C', show (k : ℤ) + 2 = (k + 3) - 1 by ring, h2, h1]; ring
    have h4 : ((r + 1 + (3 + k) : ℕ) : ℤ) = v := by exact_mod_cast C1
    have : (v : ℤ) = (j + 1) ^ 2 * (j + 4) ^ 2 := by
      rw [← h4]; push_cast; linear_combination h3 + h2
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have h0 : (M : ℤ) * (M - 1) = 0 := by rw [← A']; simp
    rcases mul_eq_zero.mp h0 with h | h
    · -- one common neighbour
      exfalso
      rw [h] at E
      simp at E
      nlinarith [Int.natCast_nonneg k]
    · have hM1 : (M : ℤ) = 1 := by linarith
      rw [hM1] at E
      simp at E
      have h5 : ((k : ℤ) + 1) * (k - 2) = 0 := by nlinarith
      have h6 : (k : ℤ) = 2 := by
        rcases mul_eq_zero.mp h5 with h | h
        · have := Int.natCast_nonneg k; omega
        · linarith
      have := fin 0 (by rw [hM1]; norm_num) (by rw [h6]; norm_num)
      right
      refine ⟨0, rfl, ?_, ?_, this⟩
      · have : M = 1 := by exact_mod_cast hM1
        omega
      · have : k = 2 := by exact_mod_cast h6
        omega
  · have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    have h0 : (M : ℤ) * (M - 1) ≠ 0 := by rw [← A']; positivity
    rcases mul_eq_zero.mp ((mul_eq_zero.mp F).resolve_left h0) with h | h
    · left
      have h1 : (M : ℤ) = m := by linarith
      have h2 : (m : ℤ) * (k + 1) = m * (m - 1) := by rw [← h1, ← A', ← h1]; ring
      have h3 := mul_left_cancel₀ hm'.ne' h2
      have : (M : ℤ) = k + 2 := by linarith
      have : M = k + 2 := by exact_mod_cast this
      omega
    · right
      have h1 : (M : ℤ) + 1 = (m + 1) * (m + 2) := by linarith
      have h2 : (m : ℤ) * (k + 1) = m * ((m ^ 2 + 3 * m + 1) * (m + 3)) := by
        rw [mul_comm, A', show (M : ℤ) = (m + 1) * (m + 2) - 1 by linarith]; ring
      have h3 := mul_left_cancel₀ hm'.ne' h2
      have h4 : (k : ℤ) + 3 = (m + 1) * (m ^ 2 + 5 * m + 5) := by linear_combination h3
      refine ⟨m, by omega, ?_, ?_, fin m h1 h4⟩
      · have : ((1 + M : ℕ) : ℤ) = ((m + 1) * (m + 2) : ℕ) := by push_cast; linarith
        exact_mod_cast this
      · have : ((3 + k : ℕ) : ℤ) = ((m + 1) * (m ^ 2 + 5 * m + 5) : ℕ) := by push_cast; linarith
        exact_mod_cast this

variable {V : Type} [Finite V] {G : SimpleGraph V}

lemma inv (φ : G ≃g G) (s : Set V) : common G (φ '' s) = common G s := by
  have : {z | ∀ x ∈ φ '' s, G.Adj x z} = φ '' {z | ∀ x ∈ s, G.Adj x z} := by
    ext z
    constructor
    · intro h
      refine ⟨φ.symm z, fun x hx => ?_, by simp⟩
      have := h _ ⟨x, hx, rfl⟩
      rw [← φ.map_adj_iff]; simpa using this
    · rintro ⟨w, hw, rfl⟩ _ ⟨x, hx, rfl⟩
      exact φ.map_adj_iff.mpr (hw x hx)
  rw [common, this, Set.ncard_image_of_injective _ φ.injective, common]

lemma const (h : TripleTransitive G) (a b : Fin 3 → V)
    (hab : ∀ i j, (a i = a j ↔ b i = b j) ∧ (G.Adj (a i) (a j) ↔ G.Adj (b i) (b j))) :
    common G (Set.range a) = common G (Set.range b) := by
  obtain ⟨φ, hφ⟩ := h a b hab
  rw [← inv φ, ← Set.range_comp]
  congr 2
  funext i; exact hφ i

lemma r1 (x : V) : Set.range ![x, x, x] = {x} := by
  ext; simp [Fin.exists_fin_succ, eq_comm]
lemma r2 (x y : V) : Set.range ![x, y, y] = {x, y} := by
  ext; simp [eq_comm]; tauto
lemma r3 (x y z : V) : Set.range ![x, y, z] = {x, y, z} := by
  ext; simp [eq_comm]; tauto

end Y1_164855

open Y1_164855 OMA.S_mo_164855_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_164855_c2.main := by
  intro V _ G tt cf nt dm
  classical
  haveI := Fintype.ofFinite V
  have tf : TF G := fun x y z hxy hxz hyz => cf {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
  have e1 : ∀ x, common G {x} = (G.neighborFinset x).card := fun x => by
    rw [common, ← Set.ncard_coe_finset]; congr 1; ext z; simp
  have e2 : ∀ x y, common G {x, y} = (G.neighborFinset x ∩ G.neighborFinset y).card := fun x y => by
    rw [common, ← Set.ncard_coe_finset]; congr 1; ext z; simp
  have e3 : ∀ x y z, common G {x, y, z} =
      (G.neighborFinset x ∩ G.neighborFinset y ∩ G.neighborFinset z).card := fun x y z => by
    rw [common, ← Set.ncard_coe_finset]; congr 1; ext w; simp [and_assoc]
  obtain ⟨x₀, y₀, hne, hna⟩ : ∃ x y, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra h
    push Not at h
    exact nt (by ext x y; exact ⟨fun h => h.ne, fun hh => h x y hh⟩)
  obtain ⟨z₀, hx₀, hy₀⟩ := dm x₀ y₀ hne hna
  have hk : ∀ x, (G.neighborFinset x).card = common G {x₀} := fun x => by
    rw [← e1, ← r1 x, ← r1 x₀]
    apply const tt
    intro i j; fin_cases i <;> fin_cases j <;> simp
  have hM : ∀ x y, x ≠ y → ¬ G.Adj x y →
      (G.neighborFinset x ∩ G.neighborFinset y).card = common G {x₀, y₀} := fun x y h1 h2 => by
    rw [← e2, ← r2 x, ← r2 x₀]
    apply const tt
    have h2' : ¬ G.Adj y x := fun h => h2 h.symm
    have hna' : ¬ G.Adj y₀ x₀ := fun h => hna h.symm
    intro i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, hne, hna, h1.symm, hne.symm, h2', hna']
  have hc : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → ¬ G.Adj a b → ¬ G.Adj b c → ¬ G.Adj a c →
      ∀ x y z, x ≠ y → y ≠ z → x ≠ z → ¬ G.Adj x y → ¬ G.Adj y z → ¬ G.Adj x z →
      (G.neighborFinset x ∩ G.neighborFinset y ∩ G.neighborFinset z).card = common G {a, b, c} := by
    intro a b c h1 h2 h3 h4 h5 h6 x y z g1 g2 g3 g4 g5 g6
    rw [← e3, ← r3 x, ← r3 a]
    apply const tt
    have h4' : ¬ G.Adj b a := fun h => h4 h.symm
    have h5' : ¬ G.Adj c b := fun h => h5 h.symm
    have h6' : ¬ G.Adj c a := fun h => h6 h.symm
    have g4' : ¬ G.Adj y x := fun h => g4 h.symm
    have g5' : ¬ G.Adj z y := fun h => g5 h.symm
    have g6' : ¬ G.Adj z x := fun h => g6 h.symm
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [h1, h2, h3, h4, h5, h6, g1, g2, g3, g4, g5, g6, h1.symm, h2.symm, h3.symm, g1.symm, g2.symm, g3.symm,
        h4', h5', h6', g4', g5', g6']
  have hM1 : 1 ≤ common G {x₀, y₀} := by
    rw [e2]; exact Finset.card_pos.mpr ⟨z₀, by simp [hx₀, hy₀]⟩
  have hk2 : 2 ≤ common G {x₀} := by
    rw [← hk z₀, ← Finset.card_pair hne]
    apply Finset.card_le_card
    intro w hw; simp at hw; rcases hw with rfl | rfl
    · simp [hx₀.symm]
    · simp [hy₀.symm]
  have bip : common G {x₀, y₀} = common G {x₀} →
      ∀ x y, x ≠ y → ¬ G.Adj x y → G.neighborSet x = G.neighborSet y := by
    intro h x y h1 h2
    have i1 : G.neighborFinset x ∩ G.neighborFinset y = G.neighborFinset x :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hM x y h1 h2, hk, h])
    have i2 : G.neighborFinset x ∩ G.neighborFinset y = G.neighborFinset y :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hM x y h1 h2, hk, h])
    have i3 := i1.symm.trans i2
    ext z
    have := Finset.ext_iff.mp i3 z
    simpa using this
  have C := cC G tf hk hM x₀
  rcases Nat.lt_or_ge 2 (common G {x₀}) with h3 | h3
  · obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp (h3.trans_eq (hk x₀).symm)
    simp only [SimpleGraph.mem_neighborFinset] at ha hb hc'
    have n1 := tf x₀ a b ha hb
    have n2 := tf x₀ b c hb hc'
    have n3 := tf x₀ a c ha hc'
    have hc := hc a b c hab hbc hac n1 n2 n3
    have hc1 : 1 ≤ common G {a, b, c} := by
      rw [e3]; exact Finset.card_pos.mpr ⟨x₀, by simp [ha.symm, hb.symm, hc'.symm]⟩
    rcases arith _ _ _ _ h3 hM1 hc1 (cA G tf hk hM hc x₀ a b hab ha hb) (cB G tf hk hM hc x₀ y₀ hne hna) C with
      h | ⟨m, m1, m2, m3, m4⟩
    · exact Or.inl (bip h)
    · refine Or.inr (Or.inr ⟨m, by rw [Nat.card_eq_fintype_card, m4], fun x => by rw [e1, hk, m3],
        fun x y h1 h2 => by rw [e2, hM x y h1 h2, m2],
        fun x y z h1 h2 h3 h4 h5 h6 => by rw [e3, hc x y z h1 h2 h3 h4 h5 h6, m1]⟩)
  · have h2 : common G {x₀} = 2 := le_antisymm h3 hk2
    have hM2 : common G {x₀, y₀} ≤ 2 := by
      rw [← h2, ← hk x₀, ← hM x₀ y₀ hne hna]; exact Finset.card_le_card Finset.inter_subset_left
    obtain ⟨q, q1, q2⟩ := C
    rw [h2] at q1 q2 bip
    rcases (show common G {x₀, y₀} = 1 ∨ common G {x₀, y₀} = 2 by omega) with h | h
    · rw [h] at q2
      refine Or.inr (Or.inl ⟨by rw [Nat.card_eq_fintype_card]; omega, fun x => by rw [e1, hk, h2]⟩)
    · exact Or.inl (bip h)
