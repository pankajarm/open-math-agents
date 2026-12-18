import OMAStatements.S_mo_413617

namespace OMA.P_mo_413617

open OMA.S_mo_413617

/-- The finite field GF(25) = ZMod 5 [√2]. -/
structure F25 where
  a : ZMod 5
  b : ZMod 5
  deriving DecidableEq

instance : Zero F25 := ⟨⟨0, 0⟩⟩
instance : One F25 := ⟨⟨1, 0⟩⟩
instance : Add F25 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg F25 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub F25 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul F25 := ⟨fun x y => ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩
instance : Inv F25 := ⟨fun x =>
  let d := x.a * x.a - 2 * x.b * x.b
  ⟨x.a * (d * d * d), -x.b * (d * d * d)⟩⟩

instance : Fintype F25 :=
  Fintype.ofEquiv (ZMod 5 × ZMod 5)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.a, x.b)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

lemma card_F25 : Fintype.card F25 = 25 := by decide

lemma F25.ext {x y : F25} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; congr

instance : CommRing F25 where
  add := (· + ·)
  zero := 0
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  one := 1
  add_assoc x y z := F25.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := F25.ext (zero_add _) (zero_add _)
  add_zero x := F25.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := F25.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := F25.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_comm x y := F25.ext (add_comm _ _) (add_comm _ _)
  mul_assoc x y z := by
    apply F25.ext
    · change (x.a * y.a + 2 * x.b * y.b) * z.a + 2 * (x.a * y.b + x.b * y.a) * z.b =
        x.a * (y.a * z.a + 2 * y.b * z.b) + 2 * x.b * (y.a * z.b + y.b * z.a)
      ring
    · change (x.a * y.a + 2 * x.b * y.b) * z.b + (x.a * y.b + x.b * y.a) * z.a =
        x.a * (y.a * z.b + y.b * z.a) + x.b * (y.a * z.a + 2 * y.b * z.b)
      ring
  one_mul x := F25.ext (by change 1 * x.a + 2 * 0 * x.b = x.a; ring)
    (by change 1 * x.b + 0 * x.a = x.b; ring)
  mul_one x := F25.ext (by change x.a * 1 + 2 * x.b * 0 = x.a; ring)
    (by change x.a * 0 + x.b * 1 = x.b; ring)
  left_distrib x y z := by
    apply F25.ext
    · change x.a * (y.a + z.a) + 2 * x.b * (y.b + z.b) =
        (x.a * y.a + 2 * x.b * y.b) + (x.a * z.a + 2 * x.b * z.b)
      ring
    · change x.a * (y.b + z.b) + x.b * (y.a + z.a) =
        (x.a * y.b + x.b * y.a) + (x.a * z.b + x.b * z.a)
      ring
  right_distrib x y z := by
    apply F25.ext
    · change (x.a + y.a) * z.a + 2 * (x.b + y.b) * z.b =
        (x.a * z.a + 2 * x.b * z.b) + (y.a * z.a + 2 * y.b * z.b)
      ring
    · change (x.a + y.a) * z.b + (x.b + y.b) * z.a =
        (x.a * z.b + x.b * z.a) + (y.a * z.b + y.b * z.a)
      ring
  zero_mul x := F25.ext (by change 0 * x.a + 2 * 0 * x.b = 0; ring)
    (by change 0 * x.b + 0 * x.a = 0; ring)
  mul_zero x := F25.ext (by change x.a * 0 + 2 * x.b * 0 = 0; ring)
    (by change x.a * 0 + x.b * 0 = 0; ring)
  mul_comm x y := by
    apply F25.ext
    · change x.a * y.a + 2 * x.b * y.b = y.a * x.a + 2 * y.b * x.b; ring
    · change x.a * y.b + x.b * y.a = y.a * x.b + y.b * x.a; ring

instance : Field F25 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel x hx := by
    rcases x with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> revert hx <;> decide
  inv_zero := by decide
  nnqsmul := _
  qsmul := _

lemma reducedForms_75 :
    reducedForms 75 = {(1, 1, 19), (3, 3, 7), (5, 5, 5)} := by
  ext ⟨a, b, c⟩
  simp only [reducedForms, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, hba1, hba2, hac, hbdry, hdisc⟩
    have hdisc' : 4 * a * c - b ^ 2 = 75 := by exact_mod_cast hdisc
    have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith
    have hac4 : 4 * a ^ 2 ≤ 4 * a * c := by nlinarith
    have ha_le : a ≤ 5 := by nlinarith
    interval_cases a
    · interval_cases b <;> omega
    · interval_cases b <;> omega
    · interval_cases b <;> omega
    · interval_cases b <;> omega
    · interval_cases b <;> omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> omega

lemma hurwitz_75 : hurwitz 75 = 7 / 3 := by
  unfold hurwitz
  rw [reducedForms_75]
  norm_num [formWeight]

def sqCount (z : F25) : ℕ :=
  if z = 0 then 1
  else
    let n := z.a * z.a - 2 * z.b * z.b
    if n = 1 ∨ n = 4 then 2 else 0

def f25List : List F25 :=
  (List.finRange 5).flatMap fun a => (List.finRange 5).map fun b => ⟨a, b⟩

lemma f25List_nodup : f25List.Nodup := by decide

lemma mem_f25List (x : F25) : x ∈ f25List := by
  rcases x with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

lemma univ_eq_f25List : (Finset.univ : Finset F25) = f25List.toFinset := by
  ext x; simp [mem_f25List]

lemma sqCount_eq (z : F25) :
    (Finset.univ.filter fun y : F25 => y ^ 2 = z).card = sqCount z := by
  have h : (Finset.univ.filter fun y : F25 => y ^ 2 = z).card =
      f25List.countP (fun y => decide (y * y = z)) := by
    rw [univ_eq_f25List]
    have h1 : (f25List.toFinset.filter fun y : F25 => y ^ 2 = z) =
        (f25List.filter fun y => decide (y * y = z)).toFinset := by
      ext y; simp [sq]
    rw [h1, List.toFinset_card_of_nodup (f25List_nodup.filter _), List.countP_eq_length_filter]
  rw [h]
  have hall : ∀ z ∈ f25List, f25List.countP (fun y => decide (y * y = z)) = sqCount z := by
    decide +kernel
  exact hall z (mem_f25List z)

def fastPointCount (a b : F25) : ℕ :=
  1 + (f25List.map fun x => sqCount (x * x * x + a * x + b)).sum

lemma pointCount_eq_fast (a b : F25) : pointCount a b = fastPointCount a b := by
  unfold pointCount fastPointCount
  apply congrArg (1 + ·)
  have h1 : (Finset.univ.filter fun xy : F25 × F25 => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b) =
      Finset.univ.biUnion (fun x : F25 =>
        (Finset.univ.filter fun y : F25 => y ^ 2 = x ^ 3 + a * x + b).map
          ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h; exact ⟨x, y, h, rfl⟩
    · rintro ⟨x', y', h, hxy⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      exact h
  rw [h1, Finset.card_biUnion]
  · have hsum : ∑ x : F25, ((Finset.univ.filter fun y : F25 => y ^ 2 = x ^ 3 + a * x + b).map
        ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩).card =
        ∑ x ∈ f25List.toFinset, sqCount (x * x * x + a * x + b) := by
      rw [← univ_eq_f25List]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_map, sqCount_eq]
      have hx3 : x ^ 3 = x * x * x := by ring
      rw [hx3]
    rw [hsum, List.sum_toFinset _ f25List_nodup]
  · intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hp₁ hp₂
    rcases hp₁ with ⟨y₁, _, rfl⟩
    rcases hp₂ with ⟨y₂, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

def f25Pairs : List (F25 × F25) :=
  f25List.flatMap fun a => f25List.map fun b => (a, b)

lemma f25Pairs_nodup : f25Pairs.Nodup := by
  unfold f25Pairs
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => f25List_nodup.map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  exact f25List_nodup.imp fun {a₁ a₂} hne p hp₁ hp₂ => by
    simp only [List.mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨b₁, _, rfl⟩
    rcases hp₂ with ⟨b₂, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

lemma mem_f25Pairs (p : F25 × F25) : p ∈ f25Pairs := by
  simp only [f25Pairs, List.mem_flatMap, List.mem_map]
  exact ⟨p.1, mem_f25List p.1, p.2, mem_f25List p.2, rfl⟩

lemma equationCount_F25_21 : equationCount F25 21 = 8 := by
  have h : equationCount F25 21 =
      f25Pairs.countP (fun ab => decide (
        4 * (ab.1 * ab.1 * ab.1) + 27 * (ab.2 * ab.2) ≠ 0 ∧ fastPointCount ab.1 ab.2 = 21)) := by
    unfold equationCount
    have h1 : (Finset.univ.filter fun ab : F25 × F25 =>
        4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 ≠ 0 ∧ pointCount ab.1 ab.2 = 21) =
        (f25Pairs.filter fun ab => decide (
          4 * (ab.1 * ab.1 * ab.1) + 27 * (ab.2 * ab.2) ≠ 0 ∧ fastPointCount ab.1 ab.2 = 21)).toFinset := by
      ext ab
      have h3 : ab.1 ^ 3 = ab.1 * ab.1 * ab.1 := by ring
      have h2 : ab.2 ^ 2 = ab.2 * ab.2 := by ring
      simp [mem_f25Pairs, pointCount_eq_fast, h3, h2]
    rw [h1, List.toFinset_card_of_nodup (f25Pairs_nodup.filter _), List.countP_eq_length_filter]
  rw [h]
  decide +kernel

end OMA.P_mo_413617

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_413617.main) := by
  intro hmain
  have h2 : (2 : OMA.P_mo_413617.F25) ≠ 0 := by decide
  have h3 : (3 : OMA.P_mo_413617.F25) ≠ 0 := by decide
  have hdisc : (Fintype.card OMA.P_mo_413617.F25 + 1 - (21 : ℤ)) ^ 2 <
      4 * Fintype.card OMA.P_mo_413617.F25 := by
    rw [OMA.P_mo_413617.card_F25]
    norm_num
  have h := hmain OMA.P_mo_413617.F25 h2 h3 21 hdisc
  rw [OMA.P_mo_413617.card_F25, OMA.P_mo_413617.equationCount_F25_21] at h
  have h75 : (4 * ((25 : ℕ) : ℤ) - (((25 : ℕ) : ℤ) + 1 - ((21 : ℕ) : ℤ)) ^ 2).toNat = 75 := by decide
  rw [h75, OMA.P_mo_413617.hurwitz_75] at h
  norm_num at h
