import OMAStatements.S_mo_263852
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_263852_Proof

open OMA.S_mo_263852

private def addBijectionOfEquiv {I : Type} {n : Nat} {G : Type} [AddCommGroup G]
    (e : I ≃ Fin n) :
    AddBijection (I → G) (Fin n → G) (fun f g i => f i + g i) vecFunAdd where
  toFun f j := f (e.symm j)
  invFun u i := u (e i)
  left_inv f := by funext i; simp
  right_inv u := by funext j; simp
  map_add _ _ := rfl

private def addBijectionComp {A B C : Type} {addA : A → A → A} {addB : B → B → B}
    {addC : C → C → C}
    (f : AddBijection A B addA addB) (g : AddBijection B C addB addC) :
    AddBijection A C addA addC where
  toFun a := g.toFun (f.toFun a)
  invFun c := f.invFun (g.invFun c)
  left_inv a := by simp [g.left_inv, f.left_inv]
  right_inv c := by simp [f.right_inv, g.right_inv]
  map_add a1 a2 := by simp [f.map_add, g.map_add]

private lemma card_upper_le (m : Nat) :
    Fintype.card { p : Fin m × Fin m // p.1.1 ≤ p.2.1 } = m * (m + 1) / 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hcard : Fintype.card { p : Fin (m + 1) × Fin (m + 1) // p.1.1 ≤ p.2.1 } =
        Fintype.card ({ p : Fin m × Fin m // p.1.1 ≤ p.2.1 } ⊕ Fin (m + 1)) := by
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨⟨i, j⟩, h⟩ =>
            if hj : j.1 < m then
              Sum.inl ⟨⟨⟨i.1, by dsimp only at h; omega⟩, ⟨j.1, hj⟩⟩, h⟩
            else
              Sum.inr i
          invFun := fun
            | Sum.inl ⟨⟨i, j⟩, h⟩ => ⟨⟨i.castSucc, j.castSucc⟩, h⟩
            | Sum.inr i => ⟨⟨i, ⟨m, Nat.lt_succ_self m⟩⟩, by dsimp only; omega⟩
          left_inv := fun ⟨⟨i, j⟩, h⟩ => by
            by_cases hj : j.1 < m
            · simp [hj]
            · simp only [hj, ↓reduceDIte]
              apply Subtype.ext
              apply Prod.ext
              · rfl
              · apply Fin.ext; dsimp; omega
          right_inv := fun s => by
            cases s with
            | inl x =>
              rcases x with ⟨⟨i, j⟩, h⟩
              simp [j.2]
            | inr i =>
              simp }
    rw [hcard, Fintype.card_sum, ih, Fintype.card_fin]
    have hdiv : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have hdiv2 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
    nlinarith

private lemma card_upper_lt (m : Nat) :
    Fintype.card { p : Fin m × Fin m // p.1.1 < p.2.1 } = m * (m - 1) / 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hcard : Fintype.card { p : Fin (m + 1) × Fin (m + 1) // p.1.1 < p.2.1 } =
        Fintype.card ({ p : Fin m × Fin m // p.1.1 < p.2.1 } ⊕ Fin m) := by
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨⟨i, j⟩, h⟩ =>
            if hj : j.1 < m then
              Sum.inl ⟨⟨⟨i.1, by dsimp only at h; omega⟩, ⟨j.1, hj⟩⟩, h⟩
            else
              Sum.inr ⟨i.1, by dsimp only at h; omega⟩
          invFun := fun
            | Sum.inl ⟨⟨i, j⟩, h⟩ => ⟨⟨i.castSucc, j.castSucc⟩, h⟩
            | Sum.inr i => ⟨⟨i.castSucc, ⟨m, Nat.lt_succ_self m⟩⟩, i.2⟩
          left_inv := fun ⟨⟨i, j⟩, h⟩ => by
            by_cases hj : j.1 < m
            · simp [hj]
            · simp only [hj, ↓reduceDIte]
              apply Subtype.ext
              apply Prod.ext
              · apply Fin.ext; rfl
              · apply Fin.ext; dsimp; omega
          right_inv := fun s => by
            cases s with
            | inl x =>
              rcases x with ⟨⟨i, j⟩, h⟩
              simp [j.2]
            | inr i =>
              simp }
    rw [hcard, Fintype.card_sum, ih, Fintype.card_fin]
    cases m with
    | zero => decide
    | succ k =>
      have hdiv1 : 2 * ((k + 1) * k / 2) = (k + 1) * k :=
        Nat.mul_div_cancel' (by rw [Nat.mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd)
      have hdiv2 : 2 * ((k + 1 + 1) * (k + 1) / 2) = (k + 1 + 1) * (k + 1) :=
        Nat.mul_div_cancel' (by rw [Nat.mul_comm]; exact (Nat.even_mul_succ_self (k + 1)).two_dvd)
      simp only [Nat.add_sub_cancel]
      nlinarith

private lemma part1 (e0 m : Nat) (G : Type) [AddCommGroup G] :
    Nonempty (AddBijection (SymTuple e0 m G) (Fin (e0 * (m * (m + 1) / 2)) → G)
      symTupleAdd vecFunAdd) := by
  let I := Fin e0 × { p : Fin m × Fin m // p.1.1 ≤ p.2.1 }
  have hcard : Fintype.card I = e0 * (m * (m + 1) / 2) := by
    rw [Fintype.card_prod, Fintype.card_fin, card_upper_le]
  let f1 : AddBijection (SymTuple e0 m G) (I → G) symTupleAdd (fun u v x => u x + v x) :=
    { toFun := fun A ⟨ν, ⟨⟨i, j⟩, _⟩⟩ => A.1 ν i j
      invFun := fun u =>
        ⟨fun ν i j =>
          if h : i.1 ≤ j.1 then u ⟨ν, ⟨⟨i, j⟩, h⟩⟩
          else u ⟨ν, ⟨⟨j, i⟩, by dsimp only; omega⟩⟩,
         fun ν i j => by
          by_cases h1 : i.1 ≤ j.1
          · by_cases h2 : j.1 ≤ i.1
            · have hij : i = j := Fin.ext (by omega)
              subst hij; simp
            · simp [h1, h2]
          · have h2 : j.1 ≤ i.1 := by omega
            simp [h1, h2]⟩
      left_inv := fun A => by
        apply Subtype.ext
        funext ν i j
        by_cases h : i.1 ≤ j.1
        · simp [h]
        · simp only [h, ↓reduceDIte]
          exact (A.2 ν i j).symm
      right_inv := fun u => by
        funext ⟨ν, ⟨⟨i, j⟩, h⟩⟩
        simp [h]
      map_add := fun _ _ => rfl }
  exact ⟨addBijectionComp f1 (addBijectionOfEquiv (Fintype.equivFinOfCardEq hcard))⟩

private lemma part2 (e0 m : Nat) (G : Type) [AddCommGroup G] :
    Nonempty (AddBijection (SkewTuple e0 m G) (Fin (e0 * (m * (m - 1) / 2)) → G)
      skewTupleAdd vecFunAdd) := by
  let I := Fin e0 × { p : Fin m × Fin m // p.1.1 < p.2.1 }
  have hcard : Fintype.card I = e0 * (m * (m - 1) / 2) := by
    rw [Fintype.card_prod, Fintype.card_fin, card_upper_lt]
  let f1 : AddBijection (SkewTuple e0 m G) (I → G) skewTupleAdd (fun u v x => u x + v x) :=
    { toFun := fun A ⟨ν, ⟨⟨i, j⟩, _⟩⟩ => A.1 ν i j
      invFun := fun u =>
        ⟨fun ν i j =>
          if h1 : i.1 < j.1 then u ⟨ν, ⟨⟨i, j⟩, h1⟩⟩
          else if h2 : j.1 < i.1 then -u ⟨ν, ⟨⟨j, i⟩, h2⟩⟩
          else 0,
         ⟨fun ν i j => by
            by_cases h1 : i.1 < j.1
            · have h2 : ¬ j.1 < i.1 := by omega
              simp [h1, h2]
            · by_cases h2 : j.1 < i.1
              · simp [h1, h2]
              · simp [h1, h2]
          , fun ν i => by simp⟩⟩
      left_inv := fun A => by
        apply Subtype.ext
        funext ν i j
        by_cases h1 : i.1 < j.1
        · simp [h1]
        · by_cases h2 : j.1 < i.1
          · simp only [h1, h2, ↓reduceDIte]
            exact (A.2.1 ν i j).symm
          · have hij : i = j := Fin.ext (by omega)
            subst hij
            simp [A.2.2 ν i]
      right_inv := fun u => by
        funext ⟨ν, ⟨⟨i, j⟩, h⟩⟩
        simp [h]
      map_add := fun _ _ => rfl }
  exact ⟨addBijectionComp f1 (addBijectionOfEquiv (Fintype.equivFinOfCardEq hcard))⟩

private lemma sumFin_eq_finset_sum : ∀ (e0 : Nat) (f : Fin e0 → Nat),
    sumFin e0 f = ∑ ν : Fin e0, f ν
  | 0, _ => rfl
  | n + 1, f => by
    simp only [sumFin, Fin.sum_univ_castSucc, sumFin_eq_finset_sum n]
    rfl

private lemma part3 (e0 : Nat) (r s : Fin e0 → Nat) (G : Type) [AddCommGroup G] :
    Nonempty (AddBijection (RectTuple e0 r s G) (Fin (sumFin e0 (fun ν => r ν * s ν)) → G)
      rectTupleAdd vecFunAdd) := by
  let I := Σ ν : Fin e0, Fin (r ν) × Fin (s ν)
  have hcard : Fintype.card I = sumFin e0 (fun ν => r ν * s ν) := by
    rw [sumFin_eq_finset_sum]
    simp [I, Fintype.card_sigma, Fintype.card_prod]
  let f1 : AddBijection (RectTuple e0 r s G) (I → G) rectTupleAdd (fun u v x => u x + v x) :=
    { toFun := fun A ⟨ν, i, j⟩ => A ν i j
      invFun := fun u ν i j => u ⟨ν, i, j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add := fun _ _ => rfl }
  exact ⟨addBijectionComp f1 (addBijectionOfEquiv (Fintype.equivFinOfCardEq hcard))⟩

private lemma sumFin_le_const : ∀ (e0 c : Nat) (f : Fin e0 → Nat),
    (∀ ν, f ν ≤ c) → sumFin e0 f ≤ e0 * c
  | 0, _, _, _ => by simp [sumFin]
  | n + 1, c, f, hf => by
    simp only [sumFin]
    have ih := sumFin_le_const n c (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (fun i => hf ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    have hlast := hf ⟨n, Nat.lt_succ_self n⟩
    rw [Nat.succ_mul]
    omega

private lemma sumFin_const : ∀ (e0 c : Nat),
    sumFin e0 (fun _ => c) = e0 * c
  | 0, _ => by simp [sumFin]
  | n + 1, c => by
    simp only [sumFin, sumFin_const n c, Nat.succ_mul]

private lemma sumFin_eq_zero_iff : ∀ (e0 : Nat) (f : Fin e0 → Nat),
    sumFin e0 f = 0 ↔ ∀ ν, f ν = 0
  | 0, _ => by simp [sumFin]
  | n + 1, f => by
    simp only [sumFin, Nat.add_eq_zero_iff, sumFin_eq_zero_iff n]
    constructor
    · rintro ⟨h1, h2⟩ ⟨i, hi⟩
      by_cases hin : i = n
      · subst hin; exact h2
      · exact h1 ⟨i, by omega⟩
    · intro h
      exact ⟨fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩, h ⟨n, Nat.lt_succ_self n⟩⟩

private lemma mul_le_sq_div_four (a b k : Nat) (h : a + b = k) :
    a * b ≤ k * k / 4 := by
  have h4 : 4 * (a * b) ≤ k * k := by
    have : (a : Int) + b = k := by exact_mod_cast h
    have hsq : 0 ≤ ((a : Int) - b) ^ 2 := sq_nonneg _
    nlinarith
  omega

private lemma part4 (e0 d m : Nat) (_he0 : 1 ≤ e0) (_hd : 1 ≤ d) (_hm : 1 ≤ m) :
    let g := e0 * d * d * m
    (∀ (r s : Fin e0 → Nat), (∀ ν, r ν + s ν = m * d) →
      pelDim (.typeIV e0 d r s) g ≤ e0 * ((m * d) * (m * d) / 4)) ∧
    (∃ (r s : Fin e0 → Nat), (∀ ν, r ν + s ν = m * d) ∧
      pelDim (.typeIV e0 d r s) g = e0 * ((m * d) * (m * d) / 4)) := by
  refine ⟨fun r s hrs => ?_, ?_⟩
  · simp only [pelDim]
    exact sumFin_le_const e0 ((m * d) * (m * d) / 4) (fun ν => r ν * s ν)
      (fun ν => mul_le_sq_div_four (r ν) (s ν) (m * d) (hrs ν))
  · refine ⟨fun _ => (m * d) / 2, fun _ => m * d - (m * d) / 2,
      fun _ => by dsimp only; omega, ?_⟩
    simp only [pelDim, sumFin_const]
    congr 1
    have h1 : (m * d) / 2 * (m * d - (m * d) / 2) = (m * d) * (m * d) / 4 := by
      let k := m * d
      change k / 2 * (k - k / 2) = k * k / 4
      rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hk : k = 2 * q := by omega
        rw [hk]
        have h1' : 2 * q / 2 = q := by omega
        have h2' : 2 * q - q = q := by omega
        have h3' : 2 * q * (2 * q) = 4 * (q * q) := by ring
        rw [h1', h2', h3']
        omega
      · have hk : k = 2 * q + 1 := by omega
        rw [hk]
        have h1' : (2 * q + 1) / 2 = q := by omega
        have h2' : 2 * q + 1 - q = q + 1 := by omega
        have h3' : (2 * q + 1) * (2 * q + 1) = 4 * (q * (q + 1)) + 1 := by ring
        rw [h1', h2', h3']
        omega
    exact h1

private lemma part5 (P : AlbertDatum) (g : Nat) (hvalid : pelValid P g) :
    pelDim P g ≤ g * (g + 1) / 2 ∧
    (pelDim P g = g * (g + 1) / 2 ↔ P = .typeI 1) ∧
    (pelDim P g = 0 ↔ isRigidDatum P g) := by
  rcases hvalid with ⟨hg, hP⟩
  cases P with
  | typeI e0 =>
    rcases hP with ⟨he0, hdvd⟩
    rcases hdvd with ⟨m, rfl⟩
    have hm : 1 ≤ m := by nlinarith
    have hdiv : e0 * m / e0 = m := Nat.mul_div_cancel_left m (by omega)
    simp only [pelDim, hdiv, isRigidDatum]
    have hev1 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have hmul : 2 * (e0 * (m * (m + 1) / 2)) = e0 * (m * (m + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 e0, Nat.mul_assoc, hev1]
    have hev2 : 2 * (e0 * m * (e0 * m + 1) / 2) = e0 * m * (e0 * m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (e0 * m)).two_dvd
    refine ⟨?_, ?_, ?_⟩
    · have hle : e0 * (m * (m + 1)) ≤ e0 * m * (e0 * m + 1) := by
        have h1 : m + 1 ≤ e0 * m + 1 := by nlinarith
        calc e0 * (m * (m + 1)) = (e0 * m) * (m + 1) := by ring
          _ ≤ (e0 * m) * (e0 * m + 1) := Nat.mul_le_mul_left _ h1
      omega
    · constructor
      · intro heq
        have heq2 : (e0 * m) * (m + 1) = (e0 * m) * (e0 * m + 1) := by
          have : e0 * (m * (m + 1)) = e0 * m * (e0 * m + 1) := by omega
          linarith
        have h1 : m + 1 = e0 * m + 1 := Nat.eq_of_mul_eq_mul_left (by nlinarith) heq2
        have he01 : e0 = 1 := by nlinarith
        subst he01; rfl
      · intro h; cases h; simp
    · constructor
      · intro h0
        have hm1 : 1 ≤ m * (m + 1) / 2 := by nlinarith
        nlinarith
      · exact False.elim
  | typeII e0 =>
    rcases hP with ⟨he0, hdvd⟩
    rcases hdvd with ⟨m, rfl⟩
    have hm : 1 ≤ m := by nlinarith
    have hdiv : 2 * e0 * m / (2 * e0) = m := Nat.mul_div_cancel_left m (by omega)
    simp only [pelDim, hdiv, isRigidDatum]
    have hev1 : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have hmul : 2 * (e0 * (m * (m + 1) / 2)) = e0 * (m * (m + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 e0, Nat.mul_assoc, hev1]
    have hev2 : 2 * (2 * e0 * m * (2 * e0 * m + 1) / 2) = 2 * e0 * m * (2 * e0 * m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (2 * e0 * m)).two_dvd
    have hlt : e0 * (m * (m + 1)) < 2 * e0 * m * (2 * e0 * m + 1) := by
      have h1 : m + 1 < 2 * (2 * e0 * m + 1) := by nlinarith
      calc e0 * (m * (m + 1)) = (e0 * m) * (m + 1) := by ring
        _ < (e0 * m) * (2 * (2 * e0 * m + 1)) := Nat.mul_lt_mul_of_pos_left h1 (by nlinarith)
        _ = 2 * e0 * m * (2 * e0 * m + 1) := by ring
    refine ⟨by omega, ?_, ?_⟩
    · constructor
      · intro heq; omega
      · intro h; cases h
    · constructor
      · intro h0
        have hm1 : 1 ≤ m * (m + 1) / 2 := by nlinarith
        nlinarith
      · exact False.elim
  | typeIII e0 =>
    rcases hP with ⟨he0, hdvd⟩
    rcases hdvd with ⟨m, rfl⟩
    have hm : 1 ≤ m := by nlinarith
    have hdiv : 2 * e0 * m / (2 * e0) = m := Nat.mul_div_cancel_left m (by omega)
    simp only [pelDim, hdiv, isRigidDatum]
    have hev1 : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
      apply Nat.mul_div_cancel'
      cases m with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; rw [Nat.mul_comm]; exact (Nat.even_mul_succ_self k).two_dvd
    have hmul : 2 * (e0 * (m * (m - 1) / 2)) = e0 * (m * (m - 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 e0, Nat.mul_assoc, hev1]
    have hev2 : 2 * (2 * e0 * m * (2 * e0 * m + 1) / 2) = 2 * e0 * m * (2 * e0 * m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (2 * e0 * m)).two_dvd
    have hlt : e0 * (m * (m - 1)) < 2 * e0 * m * (2 * e0 * m + 1) := by
      have hsub : m - 1 ≤ m := Nat.sub_le m 1
      have h1 : m - 1 < 2 * (2 * e0 * m + 1) := by nlinarith
      calc e0 * (m * (m - 1)) = (e0 * m) * (m - 1) := by ring
        _ < (e0 * m) * (2 * (2 * e0 * m + 1)) := Nat.mul_lt_mul_of_pos_left h1 (by nlinarith)
        _ = 2 * e0 * m * (2 * e0 * m + 1) := by ring
    refine ⟨by omega, ?_, ?_⟩
    · constructor
      · intro heq; omega
      · intro h; cases h
    · constructor
      · intro h0
        have hm1 : m = 1 := by
          by_contra hne
          have hm2 : 2 ≤ m := by omega
          have hm_sub2 : 1 ≤ m - 1 := by omega
          have hpos : 1 ≤ m * (m - 1) / 2 := by nlinarith
          nlinarith
        subst hm1; simp
      · intro h
        have hm1 : m = 1 := by nlinarith
        subst hm1; simp
  | typeIV e0 d r s =>
    rcases hP with ⟨he0, hd, hdvd, hrs⟩
    rcases hdvd with ⟨m, rfl⟩
    have hm : 1 ≤ m := Nat.pos_of_mul_pos_left (by omega : 0 < e0 * d * d * m)
    have hdiv : e0 * d * d * m / (e0 * d * d) = m := Nat.mul_div_cancel_left m (by nlinarith)
    have hrs' : ∀ ν, r ν + s ν = m * d := fun ν => by rw [hrs ν, hdiv]
    have hbound : pelDim (.typeIV e0 d r s) (e0 * d * d * m) ≤ e0 * ((m * d) * (m * d) / 4) :=
      (part4 e0 d m he0 hd hm).1 r s hrs'
    have hstrict : e0 * ((m * d) * (m * d) / 4) < e0 * d * d * m * (e0 * d * d * m + 1) / 2 := by
      have hev : 2 ∣ e0 * d * d * m * (e0 * d * d * m + 1) :=
        (Nat.even_mul_succ_self _).two_dvd
      have h1 : 4 * (e0 * ((m * d) * (m * d) / 4)) ≤ e0 * (m * d) * (m * d) := by
        have hq : 4 * ((m * d) * (m * d) / 4) ≤ (m * d) * (m * d) := by omega
        nlinarith
      have h2 : e0 * (m * d) * (m * d) = e0 * d * d * m * m := by ring
      have h3 : e0 * d * d * m * m < 2 * (e0 * d * d * m * (e0 * d * d * m + 1)) := by
        have hge1 : 1 ≤ e0 * d * d := by nlinarith
        have hge : m ≤ e0 * d * d * m := by nlinarith
        nlinarith
      omega
    refine ⟨by omega, ⟨fun heq => by omega, fun h => by cases h⟩, ?_⟩
    simp only [pelDim, isRigidDatum, sumFin_eq_zero_iff, Nat.mul_eq_zero]

end OMA.S_mo_263852_Proof

theorem OMA.solution : type_of% @OMA.S_mo_263852.main :=
  ⟨OMA.S_mo_263852_Proof.part1,
   OMA.S_mo_263852_Proof.part2,
   OMA.S_mo_263852_Proof.part3,
   OMA.S_mo_263852_Proof.part4,
   OMA.S_mo_263852_Proof.part5⟩
