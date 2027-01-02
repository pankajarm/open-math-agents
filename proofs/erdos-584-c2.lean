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
    let n := Fintype.card A * Fintype.card B
    let m := edges584 G
    (∃ i j, G i j ∧ m ^ 3 ≤ edges584 (fun x y => G x y ∧ G i y ∧ G x j) * n ^ 2) ∧
    (∃ i, m ^ 2 ≤ edges584 (fun x y => G x y ∧ G i y) * n) := by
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
  have ab : a * b ≤ n := Nat.le_refl _
  constructor
  · let c := fun ix : A × A => ∑ y, bit584 (G ix.2 y ∧ G ix.1 y)
    have third : (∑ i, f i) ^ 2 ≤ (a * a) * ∑ ij, r ij * h ij := by
      have cs := cs584 c
      simp only [Fintype.sum_prod_type, Fintype.card_prod] at cs
      rw [Fintype.sum_prod_type (fun ij => r ij * h ij)]
      unfold r h
      rw [boxCount584]
      exact cs
    have fourth : (∑ ij, r ij) * m ^ 3 ≤ (∑ ij, r ij * h ij) * n ^ 2 := by
      rw [msum]
      calc
        _ = (m ^ 2) ^ 2 := by ring
        _ ≤ (b * ∑ i, f i) ^ 2 := Nat.pow_le_pow_left second 2
        _ = b ^ 2 * (∑ i, f i) ^ 2 := by ring
        _ ≤ b ^ 2 * ((a * a) * ∑ ij, r ij * h ij) := Nat.mul_le_mul_left _ third
        _ = (∑ ij, r ij * h ij) * (a * b) ^ 2 := by ring
        _ ≤ (∑ ij, r ij * h ij) * n ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ab 2)
    obtain ⟨⟨i, j⟩, hp, hh⟩ := avg584 h r _ _ fourth (by rw [msum]; exact pos)
    exact ⟨i, j, by by_contra hn; simp [r, bit584, hn] at hp, hh⟩
  · have ha : 0 < a := by
      by_contra ht
      have zero : Fintype.card A = 0 := Nat.eq_zero_of_not_pos ht
      have : IsEmpty A := Fintype.card_eq_zero_iff.mp zero
      simp [edges584] at pos
    have total : (∑ _ : A, (1 : Nat)) * m ^ 2 ≤ (∑ i, 1 * f i) * n := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_one, Nat.one_mul]
      calc
        _ ≤ a * (b * ∑ i, f i) := Nat.mul_le_mul_left a second
        _ = (∑ i, f i) * (a * b) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ab
    obtain ⟨i, _, good⟩ := avg584 f (fun _ => 1) _ _ total (by simpa using ha)
    exact ⟨i, good⟩
private theorem defect584 {A B : Type} [Fintype A] [Fintype B] (G : A → B → Prop) :
    edges584 G ≤ edges584 (fun i j => G i j ∧ Clean G i ∧ Clean (fun y x => G x y) j) +
      cost584 G + cost584 (fun y x => G x y) := by
  classical
  unfold edges584 cost584
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := B)) (t := Finset.univ (α := A))]
  simp only [← Finset.sum_add_distrib]
  apply sumMono584
  intro i
  apply sumMono584
  intro j
  by_cases he : G i j
  · by_cases hi : Clean G i
    · by_cases hj : Clean (fun y x => G x y) j <;> simp [bit584, he, hi, hj]
    · simp [bit584, he, hi]
  · simp [bit584, he]

private theorem fresh584 {A B : Type} (G : A → B → Prop)
    (x u i z : A) (y v : B) (a : G i y) (b : G i v)
    (hz : z ≠ i) (c : G z y) (d : G z v) :
    (G x v ∧ G u y) ∨ ∃ w, w ≠ x ∧ w ≠ u ∧ G w y ∧ G w v := by
  by_cases h : i = x ∨ i = u
  · by_cases k : z = x ∨ z = u
    · left; grind
    · exact .inr ⟨z, fun h' => k (.inl h'), fun h' => k (.inr h'), c, d⟩
  · exact .inr ⟨i, fun h' => h (.inl h'), fun h' => h (.inr h'), a, b⟩

private theorem connect584 {A B : Type} (G : A → B → Prop) (t : IncidentSquares G)
    (x : A) (y : B) (u : A) (v : B) (i : A) (j : B) (xu : x ≠ u) (yv : y ≠ v)
    (a : G i y) (b : G i v) (c : G x j) (d : G u j) : FourOrSix G x y u v := by
  obtain ⟨z,hz,zy,zv⟩ := t.1 i y v a b yv
  obtain ⟨w,hw,xw,uw⟩ := t.2 j x u c d xu
  rcases fresh584 G x u i z y v a b hz zy zv with h | ⟨p,px,pu,py,pv⟩
  · exact .inl h
  rcases fresh584 (fun y x => G x y) y v j w x u c d hw xw uw with h | ⟨q,qy,qv,xq,uq⟩
  · exact .inl h.symm
  exact .inr ⟨p,q,px,pu,qy,qv,py,pv,uq,xq⟩

private theorem six584 {A B : Type} (G : A → B → Prop) (i : A) (j : B)
    (h : G i j) (s : SafeAt G i j) (t : SafeAt (fun y x => G x y) j i) :
    ShortSix (fun x y => G x y ∧ G i y ∧ G x j) := by
  let H := fun x y => G x y ∧ G i y ∧ G x j
  have a : IncidentSquares H := by
    constructor
    · intro x y v b c _
      by_cases e : i = x
      · subst x
        obtain ⟨z,hz,zj,zy,zv⟩ := t y v b.1 c.1
        exact ⟨z,hz,⟨zy,b.1,zj⟩,⟨zv,c.1,zj⟩⟩
      · exact ⟨i,e,⟨b.2.1,b.2.1,h⟩,⟨c.2.1,c.2.1,h⟩⟩
    · intro y x u b c _
      by_cases e : j = y
      · subst y
        obtain ⟨z,hz,iz,xz,uz⟩ := s x u b.1 c.1
        exact ⟨z,hz,⟨xz,iz,b.1⟩,⟨uz,iz,c.1⟩⟩
      · exact ⟨j,e,⟨b.2.2,h,b.2.2⟩,⟨c.2.2,h,c.2.2⟩⟩
  refine ⟨a, ?_⟩
  intro x y u v b c xu yv
  exact connect584 H a x y u v i j xu yv ⟨b.2.1,b.2.1,h⟩ ⟨c.2.1,c.2.1,h⟩
    ⟨b.2.2,h,b.2.2⟩ ⟨c.2.2,h,c.2.2⟩

private theorem eight584 {A B : Type} (G : A → B → Prop) (i : A) (s : Clean G i) :
    ShortEight (fun x y => G x y ∧ G i y) := by
  let H := fun x y => G x y ∧ G i y
  have t : IncidentSquares H := by
    constructor
    · intro x y v a b _
      by_cases h : i = x
      · subst x
        obtain ⟨u,hu,uy,uv⟩ := s.2 y v a.1 b.1
        exact ⟨u,hu,⟨uy,a.1⟩,⟨uv,b.1⟩⟩
      · exact ⟨i,h,⟨a.2,a.2⟩,⟨b.2,b.2⟩⟩
    · intro y x u a b _
      obtain ⟨v,hv,iv,xv,uv⟩ := s.1 x u y a.2 a.1 b.1
      exact ⟨v,hv,⟨xv,iv⟩,⟨uv,iv⟩⟩
  refine ⟨t, ?_⟩
  intro x y u v a b xu yv
  change H x y at a
  change H u v at b
  have iy : H i y := ⟨a.2,a.2⟩
  have iv : H i v := ⟨b.2,b.2⟩
  by_cases c : ∃ j, H x j ∧ H u j
  · obtain ⟨j,hx,hu⟩ := c
    exact .inl (connect584 H t x y u v i j xu yv iy iv hx hu)
  have d : ¬ H x v := fun h => c ⟨v,h,b⟩
  have e : ¬ H u y := fun h => c ⟨y,a,h⟩
  obtain ⟨z,hz,zy,zv⟩ := t.1 i y v iy iv yv
  have zi : z ≠ x := by grind
  obtain ⟨w,hw,uw,iw⟩ := t.2 v u i b iv (by grind)
  obtain ⟨p,hp,xp,zp⟩ := t.2 y x z a zy zi.symm
  have wp : w ≠ p := by
    intro eq
    exact c ⟨p,xp,eq ▸ uw⟩
  refine .inr ⟨i,w,z,p,?_,?_,iy,iw,uw,zv,zp,xp⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind

private theorem mono584 {A B : Type} [Fintype A] [Fintype B]
    (F G : A → B → Prop) (sub : ∀ i j, F i j → G i j) : edges584 F ≤ edges584 G := by
  apply sumMono584
  intro i
  apply sumMono584
  intro j
  by_cases h : F i j
  · simp [bit584,h,sub i j h]
  · simp [bit584,h]

private theorem charge584 {A B : Type} [Fintype A] [Fintype B] (G : A → B → Prop) :
    edges584 G ≤ edges584 (fun i j => G i j ∧ SafeAt G i j ∧ SafeAt (fun y x => G x y) j i) +
      charged G + charged (fun y x => G x y) := by
  unfold charged edges584
  rw [Finset.sum_comm (s := Finset.univ (α := B)) (t := Finset.univ (α := A))]
  simp only [← Finset.sum_add_distrib]
  apply sumMono584
  intro i
  apply sumMono584
  intro j
  by_cases he : G i j
  · by_cases hi : SafeAt G i j
    · by_cases hj : SafeAt (fun y x => G x y) j i <;> simp [bit584, he, hi, hj]
    · simp [bit584, he, hi]
  · simp [bit584, he]

private theorem prodBound584 (a b : Nat) : 4 * (a*b) ≤ (a+b)^2 := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      _ ≤ 4 * (a*(a+x)) + x^2 := Nat.le_add_right _ _
      _ = _ := by ring
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h
    calc
      _ ≤ 4 * ((b+x)*b) + x^2 := Nat.le_add_right _ _
      _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_erdos_584_c2.main := by
  intro A B _ _ G pos n m R
  let q := Fintype.card A * Fintype.card B
  have le : 4*q ≤ n^2 := prodBound584 _ _
  change 0 < m at pos
  constructor
  · intro budget
    let F := fun i j => G i j ∧ SafeAt G i j ∧ SafeAt R j i
    have loss : m ≤ edges584 F + charged G + charged R := charge584 G
    have half : m ≤ 2 * edges584 F := by omega
    obtain ⟨i,j,e,large⟩ := (extract584 F (by omega)).1
    let H := fun x y => G x y ∧ G i y ∧ G x j
    refine ⟨H,fun _ _ h => h.1,?_,six584 G i j e.1 e.2.1 e.2.2⟩
    have hsub := mono584 (fun x y => F x y ∧ F i y ∧ F x j) H
      (fun _ _ h => ⟨h.1.1,h.2.1.1,h.2.2.1⟩)
    have hb : edges584 F ^ 3 ≤ edges584 H * q ^ 2 :=
      Nat.le_trans large (Nat.mul_le_mul_right _ hsub)
    calc
      _ ≤ (2 * edges584 F)^3 := Nat.pow_le_pow_left half 3
      _ = 8 * edges584 F ^ 3 := by ring
      _ ≤ 8 * (edges584 H * q^2) := Nat.mul_le_mul_left _ hb
      _ ≤ 16 * (edges584 H * q^2) := Nat.mul_le_mul_right _ (by decide)
      _ = edges584 H * (4*q)^2 := by ring
      _ ≤ edges584 H * (n^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)
      _ = _ := by ring
  · intro budget
    let F := fun i j => G i j ∧ Clean G i ∧ Clean R j
    have loss : m ≤ edges584 F + cost584 G + cost584 R := defect584 G
    have half : m ≤ 2 * edges584 F := by omega
    have posF : 0 < edges584 F := by omega
    obtain ⟨i,large⟩ := (extract584 F posF).2
    have ci : Clean G i := by
      by_contra h
      have z : ∀ y, ¬ F i y := fun _ e => h e.2.1
      have zero : edges584 (fun x y => F x y ∧ F i y) = 0 := by
        simp [edges584, bit584, z]
      rw [zero, Nat.zero_mul] at large
      exact (Nat.not_le_of_lt (Nat.pow_pos posF)) large
    let H := fun x y => G x y ∧ G i y
    refine ⟨H,fun _ _ h => h.1,?_,eight584 G i ci⟩
    have hsub := mono584 (fun x y => F x y ∧ F i y) H (fun _ _ h => ⟨h.1.1,h.2.1⟩)
    have hb : edges584 F ^ 2 ≤ edges584 H * q :=
      Nat.le_trans large (Nat.mul_le_mul_right _ hsub)
    calc
      _ ≤ (2 * edges584 F)^2 := Nat.pow_le_pow_left half 2
      _ = 4 * edges584 F ^ 2 := by ring
      _ ≤ 4 * (edges584 H * q) := Nat.mul_le_mul_left _ hb
      _ = edges584 H * (4*q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ le
