import OMAStatements.S_erdos_584_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open OMA.S_erdos_584_c2
open scoped Classical

private theorem sumMono584 {A : Type} [Fintype A] (f g : A → Nat)
    (h : ∀ i, f i ≤ g i) : (∑ i, f i) ≤ ∑ i, g i := by
  classical
  suffices hs : ∀ s : Finset A, (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i from hs _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact Nat.add_le_add (h i) ih

private theorem cs584 {A : Type} [Fintype A] (f : A → Nat) :
    (∑ i, f i)^2 ≤ Fintype.card A * ∑ i, (f i)^2 := by
  have sq : ∀ x y : Nat, x ≤ y → x*y + x*y ≤ x^2 + y^2 := by
    intro x y h
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      _ ≤ x*(x+z) + x*(x+z) + z^2 := Nat.le_add_right _ _
      _ = _ := by ring
  have hs : (∑ i, ∑ j, (f i * f j + f i * f j)) ≤
      ∑ i, ∑ j, ((f i)^2 + (f j)^2) := by
    apply sumMono584
    intro i
    apply sumMono584
    intro j
    rcases Nat.le_total (f i) (f j) with h | h
    · exact sq _ _ h
    · rw [Nat.mul_comm (f i), Nat.add_comm ((f i)^2)]
      exact sq _ _ h
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum, ← Finset.sum_mul] at hs
  rw [pow_two]
  omega

private theorem avg584 {A : Type} [Fintype A] (f w : A → Nat) (k d : Nat)
    (h : (∑ i, w i) * k ≤ (∑ i, w i * f i) * d) (pos : 0 < ∑ i, w i) :
    ∃ i, 0 < w i ∧ k ≤ f i * d := by
  apply Classical.byContradiction
  intro hn
  have hs : (∑ i, (w i * f i * d + w i)) ≤ ∑ i, w i * k := by
    apply sumMono584
    intro i
    by_cases hi : w i = 0
    · simp [hi]
    have hk : f i * d < k := Nat.lt_of_not_ge fun hg =>
      hn ⟨i, Nat.pos_of_ne_zero hi, hg⟩
    rw [Nat.mul_assoc, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hk
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hs
  omega
private theorem rowCount584 {A B : Type} [Fintype A] [Fintype B]
    (G : A → B → Prop) :
    (∑ i, edges584 (fun x y => G x y ∧ G i y)) =
      ∑ y, (∑ x, bit584 (G x y)) ^ 2 := by
  unfold edges584
  calc
    _ = ∑ i, ∑ y, ∑ x, bit584 (G x y ∧ G i y) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : G i y <;> simp [bit584, h]

private theorem boxCount584 {A B : Type} [Fintype A] [Fintype B]
    (G : A → B → Prop) :
    (∑ i, ∑ j, bit584 (G i j) * edges584 (fun x y => G x y ∧ G i y ∧ G x j)) =
      ∑ i, ∑ x, (∑ y, bit584 (G x y ∧ G i y)) ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  unfold edges584
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : G i j <;> by_cases g : G x j <;> simp [bit584, h, g]

private theorem extract584 {A B : Type} [Fintype A] [Fintype B]
    (G : A → B → Prop) (pos : 0 < edges584 G) :
    let n := Fintype.card A + Fintype.card B
    let m := edges584 G
    (∃ i j, G i j ∧ m ^ 3 ≤ edges584 (fun x y => G x y ∧ G i y ∧ G x j) * n ^ 4) ∧
    (∃ i, m ^ 2 ≤ edges584 (fun x y => G x y ∧ G i y) * n ^ 2) := by
  intro n m
  let a := Fintype.card A
  let b := Fintype.card B
  let f := fun i => edges584 (fun x y => G x y ∧ G i y)
  let r := fun ij : A × B => bit584 (G ij.1 ij.2)
  let h := fun ij : A × B => edges584 (fun x y => G x y ∧ G ij.1 y ∧ G x ij.2)
  have msum : ∑ ij, r ij = m := by rw [Fintype.sum_prod_type]; rfl
  have second : m ^ 2 ≤ b * ∑ i, f i := by
    unfold f
    rw [rowCount584]
    have cs := cs584 (fun y => ∑ x, bit584 (G x y))
    rw [Finset.sum_comm] at cs
    exact cs
  have ab : a * b ≤ n ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (Nat.le_add_right a b) (Nat.le_add_left b a)
  constructor
  · let c := fun ix : A × A => ∑ y, bit584 (G ix.2 y ∧ G ix.1 y)
    have third : (∑ i, f i) ^ 2 ≤ (a * a) * ∑ ij, r ij * h ij := by
      have cs := cs584 c
      simp only [Fintype.sum_prod_type, Fintype.card_prod] at cs
      rw [Fintype.sum_prod_type (fun ij => r ij * h ij)]
      unfold r h
      rw [boxCount584]
      exact cs
    have fourth : (∑ ij, r ij) * m ^ 3 ≤ (∑ ij, r ij * h ij) * n ^ 4 := by
      rw [msum]
      calc
        _ = (m ^ 2) ^ 2 := by ring
        _ ≤ (b * ∑ i, f i) ^ 2 := Nat.pow_le_pow_left second 2
        _ = b ^ 2 * (∑ i, f i) ^ 2 := by ring
        _ ≤ b ^ 2 * ((a * a) * ∑ ij, r ij * h ij) := Nat.mul_le_mul_left _ third
        _ = (∑ ij, r ij * h ij) * (a * b) ^ 2 := by ring
        _ ≤ (∑ ij, r ij * h ij) * (n ^ 2) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ab 2)
        _ = _ := by ring
    obtain ⟨⟨i, j⟩, hp, hh⟩ := avg584 h r _ _ fourth (by rw [msum]; exact pos)
    exact ⟨i, j, by by_contra hn; simp [r, bit584, hn] at hp, hh⟩
  · have ha : 0 < a := by
      by_contra ht
      have zero : Fintype.card A = 0 := Nat.eq_zero_of_not_pos ht
      have : IsEmpty A := Fintype.card_eq_zero_iff.mp zero
      simp [edges584] at pos
    have total : (∑ _ : A, (1 : Nat)) * m ^ 2 ≤ (∑ i, 1 * f i) * n ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_one, Nat.one_mul]
      calc
        _ ≤ a * (b * ∑ i, f i) := Nat.mul_le_mul_left a second
        _ = (∑ i, f i) * (a * b) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ab
    obtain ⟨i, _, good⟩ := avg584 f (fun _ => 1) _ _ total (by simpa using ha)
    exact ⟨i, good⟩
private theorem incident584 {A B : Type} (G : A → B → Prop) (t : Twins G) :
    IncidentSquares G := by
  constructor
  · intro x y v h k _
    obtain ⟨z, hz, e⟩ := t.1 x
    exact ⟨z, hz, (e y).mp h, (e v).mp k⟩
  · intro y x u h k _
    obtain ⟨w, hw, e⟩ := t.2 y
    exact ⟨w, hw, (e x).mp h, (e u).mp k⟩

private theorem fresh584 {A B : Type} (G : A → B → Prop)
    (t : ∀ x, ∃ z, z ≠ x ∧ ∀ y, G x y ↔ G z y)
    (x u i : A) (y v : B) (a : G i y) (b : G i v) :
    (G x v ∧ G u y) ∨ ∃ z, z ≠ x ∧ z ≠ u ∧ G z y ∧ G z v := by
  obtain ⟨z, hz, e⟩ := t i
  have c := (e y).mp a
  have d := (e v).mp b
  by_cases h : i = x ∨ i = u
  · by_cases k : z = x ∨ z = u
    · left
      grind
    · exact .inr ⟨z, fun h' => k (.inl h'), fun h' => k (.inr h'), c, d⟩
  · exact .inr ⟨i, fun h' => h (.inl h'), fun h' => h (.inr h'), a, b⟩

private theorem connect584 {A B : Type} (G : A → B → Prop) (t : Twins G)
    (x : A) (y : B) (u : A) (v : B) (i : A) (j : B)
    (a : G i y) (b : G i v) (c : G x j) (d : G u j) : FourOrSix G x y u v := by
  rcases fresh584 G t.1 x u i y v a b with h | ⟨z, zx, zu, zy, zv⟩
  · exact .inl h
  rcases fresh584 (fun y x => G x y) t.2 y v j x u c d with h | ⟨w, wy, wv, xw, uw⟩
  · exact .inl h.symm
  exact .inr ⟨z, w, zx, zu, wy, wv, zy, zv, uw, xw⟩

private theorem six584 {A B : Type} (G : A → B → Prop)
    (t : Twins G) (i : A) (j : B) (h : G i j) :
    ShortSix (fun x y => G x y ∧ G i y ∧ G x j) := by
  let H := fun x y => G x y ∧ G i y ∧ G x j
  have s : Twins H := by
    constructor
    · intro x
      obtain ⟨z, hz, e⟩ := t.1 x
      exact ⟨z, hz, fun y => and_congr (e y) (and_congr Iff.rfl (e j))⟩
    · intro y
      obtain ⟨w, hw, e⟩ := t.2 y
      exact ⟨w, hw, fun x => and_congr (e x) (and_congr (e i) Iff.rfl)⟩
  refine ⟨incident584 H s, ?_⟩
  intro x y u v a b _ _
  exact connect584 H s x y u v i j ⟨a.2.1, a.2.1, h⟩ ⟨b.2.1, b.2.1, h⟩
    ⟨a.2.2, h, a.2.2⟩ ⟨b.2.2, h, b.2.2⟩

private theorem eight584 {A B : Type} (G : A → B → Prop) (t : Twins G) (i : A) :
    ShortEight (fun x y => G x y ∧ G i y) := by
  let H := fun x y => G x y ∧ G i y
  have s : Twins H := by
    constructor
    · intro x
      obtain ⟨z, hz, e⟩ := t.1 x
      exact ⟨z, hz, fun y => and_congr (e y) Iff.rfl⟩
    · intro y
      obtain ⟨w, hw, e⟩ := t.2 y
      exact ⟨w, hw, fun x => and_congr (e x) (e i)⟩
  refine ⟨incident584 H s, ?_⟩
  intro x y u v a b xu yv
  change H x y at a
  change H u v at b
  have iy : H i y := ⟨a.2, a.2⟩
  have iv : H i v := ⟨b.2, b.2⟩
  by_cases c : H x v
  · exact .inl (connect584 H s x y u v i v iy iv c b)
  by_cases d : H u y
  · exact .inl (connect584 H s x y u v i y iy iv a d)
  obtain ⟨z, hz, e⟩ := s.1 i
  obtain ⟨w, hw, f⟩ := s.2 v
  obtain ⟨p, hp, g⟩ := s.2 y
  have zy := (e y).mp iy
  have zv := (e v).mp iv
  have uw := (f u).mp b
  have xp := (g x).mp a
  have np : ¬ H u p := fun a' => d ((g u).mpr a')
  refine .inr ⟨i, w, z, p, ?_, ?_, iy, (f i).mp iv, uw, zv, (g z).mp zy, xp⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind


theorem OMA.solution : type_of% @OMA.S_erdos_584_c2.main := by
  intro A B _ _ G t pos
  obtain ⟨⟨i, j, hij, large⟩, ⟨k, big⟩⟩ := extract584 G pos
  exact ⟨⟨fun x y => G x y ∧ G i y ∧ G x j, fun _ _ h => h.1, large, six584 G t i j hij⟩,
    ⟨fun x y => G x y ∧ G k y, fun _ _ h => h.1, big, eight584 G t k⟩⟩
