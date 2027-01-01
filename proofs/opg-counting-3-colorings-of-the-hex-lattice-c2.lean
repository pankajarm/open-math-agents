import OMAStatements.S_opg_counting_3_colorings_of_the_hex_lattice_c2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_opg_counting_3_colorings_of_the_hex_lattice_c2
open Finset

private def ways (p : Triple) := Fintype.card (Choice p)

private theorem single : ∑ p : Triple, ways p ^ 3 = 42 := by decide +kernel

private abbrev Bits := Bool × Bool × Bool

private def color : Bool → Fin 3
  | false => 0
  | true => 1

private def toggleBits (x y : Bool) (p : Bits) : Bits :=
  (x ^^ p.1, y ^^ p.2.1, p.2.2)

private def asTriple (p : Bits) : Triple := (color p.1, color p.2.1, color p.2.2)

private theorem fourWays : ∀ p : Bits,
    ways (asTriple p) * ways (asTriple (toggleBits true false p)) *
    ways (asTriple (toggleBits false true p)) * ways (asTriple (toggleBits true true p)) = 2 := by
  decide +kernel

private theorem am3 (a b c : ℕ) : 3 * (a*b*c) ≤ a^3 + b^3 + c^3 := by
  have sq (x y : ℕ) : 2*x*y ≤ x^2 + y^2 := by
    rcases Nat.le_total x y with h | h
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
  have t := Nat.mul_le_mul_left (a+b+c)
    (Nat.add_le_add (Nat.add_le_add (sq a b) (sq b c)) (sq c a))
  nlinarith only [t]

private theorem am4 (a b c d : ℕ) : 4^4 * (a*b*c*d) ≤ (a+b+c+d)^4 := by
  have sq (x y : ℕ) : 4*x*y ≤ (x+y)^2 := by
    rcases Nat.le_total x y with h | h
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
  calc
    _ = 16 * (4*a*b * (4*c*d)) := by ring
    _ ≤ 16 * ((a+b)^2 * (c+d)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (sq _ _) (sq _ _))
    _ = (4*(a+b)*(c+d))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (sq _ _) _
    _ = _ := by ring

variable {T : Type} [Fintype T] [DecidableEq T]

private def assemble (l : Layer T) : Equiv.Perm (T → Triple) where
  toFun a := neighbors l a
  invFun a := neighbors (l.1.symm, l.2.1.symm, l.2.2.symm) a
  left_inv := by intro a; funext x; simp [neighbors]
  right_inv := by intro a; funext x; simp [neighbors]

private def factorN (l : Layer T) (a : T → Triple) : ℕ :=
  ∏ x, ways (neighbors l a x)

private def term (l m r : Layer T) (a : T → Triple) :=
  factorN l a * (factorN m a * factorN r a)

private theorem totalN (l m r : Layer T) :
    Fintype.card (Coloring l m r) = ∑ a, term l m r a := by
  unfold Coloring
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_pi, term, factorN, ways]

private theorem cubes (l : Layer T) :
    (∑ a : T → Triple, factorN l a ^ 3) = 42 ^ (Fintype.card T) := by
  calc
    _ = ∑ a : T → Triple, ∏ x, ways (assemble l a x) ^ 3 := by
      simp only [prod_pow]; rfl
    _ = ∑ a : T → Triple, ∏ x, ways (a x) ^ 3 :=
      Equiv.sum_comp (assemble l) (fun a => ∏ x, ways (a x) ^ 3)
    _ = ∏ _x : T, ∑ p : Triple, ways p ^ 3 :=
      (Fintype.prod_sum (κ := fun _ : T => Triple) (fun _ p => ways p ^ 3)).symm
    _ = _ := by simp [single]

private theorem upperN (l m r : Layer T) :
    Fintype.card (Coloring l m r) ≤ 42 ^ (Fintype.card T) := by
  rw [totalN]
  apply Nat.le_of_mul_le_mul_left (c := 3) _ (by decide)
  calc
    _ = ∑ a, 3 * term l m r a := mul_sum ..
    _ ≤ ∑ a, (factorN l a ^ 3 + factorN m a ^ 3 + factorN r a ^ 3) :=
      sum_le_sum (fun a _ => by
        simpa only [term, mul_assoc] using am3 (factorN l a) (factorN m a) (factorN r a))
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, cubes, cubes, cubes]; omega

private def toggle (x y : Bool) : Equiv.Perm (T → Bits) where
  toFun a p := toggleBits x y (a p)
  invFun a p := toggleBits x y (a p)
  left_inv := by intro a; funext p; exact (show ∀ (b c : Bool) (v : Bits),
    toggleBits b c (toggleBits b c v) = v by decide +kernel) x y (a p)
  right_inv := by intro a; funext p; exact (show ∀ (b c : Bool) (v : Bits),
    toggleBits b c (toggleBits b c v) = v by decide +kernel) x y (a p)

private def promote (a : T → Bits) (p : T) := asTriple (a p)

private theorem injectPromo : Function.Injective (promote (T := T)) := by
  intro a b h
  funext p
  have hole : ∀ i j : Bits, asTriple i = asTriple j → i = j := by decide +kernel
  exact hole _ _ (congrFun h p)

private theorem layerFour (l : Layer T) (a : T → Bits) :
    factorN l (promote a) * factorN l (promote (toggle true false a)) *
    factorN l (promote (toggle false true a)) * factorN l (promote (toggle true true a)) =
      2 ^ (Fintype.card T) := by
  unfold factorN
  rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  calc
    _ = ∏ _x : T, (2 : ℕ) := by
      apply prod_congr rfl
      intro x _
      exact fourWays ((a (l.1 x)).1, (a (l.2.1 x)).2.1, (a (l.2.2 x)).2.2)
    _ = _ := by simp

private theorem lowerN (l m r : Layer T) :
    32768 ^ (Fintype.card T) ≤ Fintype.card (Coloring l m r) ^ 4 := by
  let F := fun a : T → Bits => term l m r (promote a)
  let H := fun a => F a + F (toggle true false a) +
    F (toggle false true a) + F (toggle true true a)
  have bound (a : T → Bits) : 4^4 * (8 ^ (Fintype.card T)) ≤ H a ^ 4 := by
    have prod4 : F a * F (toggle true false a) * F (toggle false true a) *
        F (toggle true true a) = 8 ^ (Fintype.card T) := by
      rw [show 8 = (2:ℕ)*2*2 by decide, Nat.mul_pow, Nat.mul_pow]
      refine Eq.trans ?_ (congrArg₂ (fun x y : ℕ => x*y)
        (congrArg₂ (fun x y : ℕ => x*y) (layerFour l a) (layerFour m a)) (layerFour r a))
      simp only [F, term]
      ring
    rw [← prod4]
    exact am4 _ _ _ _
  have low : (∑ a, F a) ≤ Fintype.card (Coloring l m r) := by
    rw [totalN]
    calc
      _ = ∑ a ∈ (univ.image (promote (T := T))), term l m r a :=
        (sum_image injectPromo.injOn).symm
      _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  obtain ⟨a,_,ma⟩ := exists_min_image univ H univ_nonempty
  have avg : (8 ^ Fintype.card T) * H a ≤ 4 * Fintype.card (Coloring l m r) := by
    calc
      _ = ∑ _b : T → Bits, H a := by
        rw [sum_const, card_univ, Nat.nsmul_eq_mul, Fintype.card_fun]
        have cc : Fintype.card Bits = 8 := by decide +kernel
        rw [cc]
      _ ≤ ∑ b, H b := sum_le_sum ma
      _ = 4 * ∑ b, F b := by
        simp only [H, sum_add_distrib, Equiv.sum_comp]
        omega
      _ ≤ _ := Nat.mul_le_mul_left _ low
  apply Nat.le_of_mul_le_mul_left (c := 4^4) _ (by decide)
  calc
    _ = (8 ^ Fintype.card T)^4 * (4^4 * 8 ^ Fintype.card T) := by
      rw [show (32768:ℕ) = 8^4 * 8 by decide, Nat.mul_pow]
      rw [← Nat.pow_mul, Nat.mul_comm 4 (Fintype.card T), Nat.pow_mul]
      ring
    _ ≤ (8 ^ Fintype.card T)^4 * H a ^ 4 := Nat.mul_le_mul_left _ (bound a)
    _ = ((8 ^ Fintype.card T) * H a)^4 := (Nat.mul_pow ..).symm
    _ ≤ _ := by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left avg _

theorem OMA.solution : type_of% @OMA.S_opg_counting_3_colorings_of_the_hex_lattice_c2.main := by
  intro n _
  simpa only [Cell, Fintype.card_prod, Fintype.card_fin, count] using
    And.intro (lowerN (layer0 n) (layer1 n) (layer2 n))
      (upperN (layer0 n) (layer1 n) (layer2 n))
