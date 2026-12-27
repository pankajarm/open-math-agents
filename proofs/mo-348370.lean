import OMAStatements.S_mo_348370
import Mathlib

namespace OMA_H_Q
open OMA.S_mo_348370

abbrev D := QuaternionAlgebra ℚ (-1) 0 (-31)

lemma nsq (x : D) : normSq x = x.re ^ 2 + x.imI ^ 2 + 31 * x.imJ ^ 2 + 31 * x.imK ^ 2 := by
  unfold normSq; ring

lemma nsq_mul (x y : D) : normSq (x * y) = normSq x * normSq y := by
  rw [nsq, nsq, nsq]
  simp
  ring

lemma nsq_nonneg (x : D) : 0 ≤ normSq x := by
  rw [nsq]; positivity

def L (v : Fin 4 → D) : Submodule ℤ D := Submodule.span ℤ (Set.range v)

lemma span_mul (v : Fin 4 → D) (hm : ∀ i j, v i * v j ∈ L v) :
    ∀ x ∈ L v, ∀ y ∈ L v, x * y ∈ L v := by
  intro x hx y hy
  unfold L at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      exact hm i j
    | zero => rw [mul_zero]; exact (L v).zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact (L v).add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact (L v).smul_mem r ha
  | zero => rw [zero_mul]; exact (L v).zero_mem
  | add a b _ _ ha hb => rw [add_mul]; exact (L v).add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact (L v).smul_mem r ha

def mkO (v : Fin 4 → D) (h1 : (1 : D) ∈ L v) (hm : ∀ i j, v i * v j ∈ L v) : Subring D where
  carrier := (L v : Set D)
  mul_mem' := fun hx hy => span_mul v hm _ hx _ hy
  one_mem' := h1
  add_mem' := fun hx hy => (L v).add_mem hx hy
  zero_mem' := (L v).zero_mem
  neg_mem' := fun hx => (L v).neg_mem hx

lemma mem_L (v : Fin 4 → D) (x : D) :
    x ∈ L v ↔ ∃ c : Fin 4 → ℤ, c 0 • v 0 + c 1 • v 1 + c 2 • v 2 + c 3 • v 3 = x := by
  unfold L
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [Fin.sum_univ_four]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [Fin.sum_univ_four]⟩

/-! ### the two lattices -/

def vB : Fin 4 → D := ![1, ⟨0, 1/4, 0, -1/4⟩, ⟨0, 2, 0, 0⟩, ⟨-1/2, 0, -1/2, 0⟩]

def vC : Fin 4 → D :=
  ![1, ⟨-1/2, 9/8, 0, -1/8⟩, ⟨-1/2, -5/8, 0, -3/8⟩, ⟨0, -7/8, -1/2, -1/8⟩]

lemma memB (x : D) : x ∈ L vB ↔ ∃ c1 c2 c3 c4 : ℤ,
    x = ⟨c1 - c4/2, c2/4 + 2*c3, -c4/2, -c2/4⟩ := by
  rw [mem_L]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c 0, c 1, c 2, c 3, ?_⟩
    ext <;> simp [vB] <;> ring
  · rintro ⟨c1, c2, c3, c4, rfl⟩
    refine ⟨![c1, c2, c3, c4], ?_⟩
    ext <;> simp [vB] <;> ring

lemma memC (x : D) : x ∈ L vC ↔ ∃ c1 c2 c3 c4 : ℤ,
    x = ⟨c1 - c2/2 - c3/2, 9*c2/8 - 5*c3/8 - 7*c4/8, -c4/2, -c2/8 - 3*c3/8 - c4/8⟩ := by
  rw [mem_L]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c 0, c 1, c 2, c 3, ?_⟩
    ext <;> simp [vC] <;> ring
  · rintro ⟨c1, c2, c3, c4, rfl⟩
    refine ⟨![c1, c2, c3, c4], ?_⟩
    ext <;> simp [vC] <;> ring

def tabB : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]],
    ![![0,1,0,0], ![-2,0,0,0], ![0,0,0,1], ![0,0,-2,0]],
    ![![0,0,1,0], ![-1,0,0,-1], ![-4,0,0,0], ![0,4,-1,0]],
    ![![0,0,0,1], ![0,-1,2,0], ![0,-4,0,0], ![-8,0,0,-1]]]

def tabC : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]],
    ![![0,1,0,0], ![-2,-1,0,0], ![-1,-1,0,-1], ![1,-1,2,-1]],
    ![![0,0,1,0], ![-1,0,-1,1], ![-5,0,-1,0], ![-4,-5,1,-1]],
    ![![0,0,0,1], ![0,1,-2,0], ![0,5,-1,0], ![-9,0,0,0]]]

lemma mulB : ∀ i j, vB i * vB j ∈ L vB := by
  intro i j
  rw [memB]
  refine ⟨tabB i j 0, tabB i j 1, tabB i j 2, tabB i j 3, ?_⟩
  fin_cases i <;> fin_cases j <;> ext <;> simp [vB, tabB] <;> norm_num

lemma mulC : ∀ i j, vC i * vC j ∈ L vC := by
  intro i j
  rw [memC]
  refine ⟨tabC i j 0, tabC i j 1, tabC i j 2, tabC i j 3, ?_⟩
  fin_cases i <;> fin_cases j <;> ext <;> simp [vC, tabC] <;> norm_num

lemma oneB : (1 : D) ∈ L vB := Submodule.subset_span ⟨0, rfl⟩
lemma oneC : (1 : D) ∈ L vC := Submodule.subset_span ⟨0, rfl⟩

def OB : Subring D := mkO vB oneB mulB
def OC : Subring D := mkO vC oneC mulC

/-! ### integer forms -/

lemma z0 (z : ℤ) (h : z ^ 2 < 1) : z = 0 := by
  have h1 : -1 < z := by nlinarith
  have h2 : z < 1 := by nlinarith
  omega

lemma z1 (z : ℤ) (h : z ^ 2 < 4) : -1 ≤ z ∧ z ≤ 1 := by
  constructor <;> nlinarith

lemma qB1 (c1 c2 c3 c4 : ℤ)
    (h : c1^2 - c1*c4 + 2*c2^2 + c2*c3 + 4*c3^2 + 8*c4^2 = 1) :
    c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ (c1 = 1 ∨ c1 = -1) := by
  have h4 : c4 = 0 := z0 c4 (by
    nlinarith [sq_nonneg (2*c1-c4), sq_nonneg (4*c2+c3), sq_nonneg c3])
  have h3 : c3 = 0 := z0 c3 (by
    nlinarith [sq_nonneg (2*c1-c4), sq_nonneg (4*c2+c3), sq_nonneg c4])
  subst h4; subst h3
  have h2 : c2 = 0 := z0 c2 (by nlinarith [sq_nonneg c1])
  subst h2
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hb := z1 c1 (by nlinarith)
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases c1
  · right; rfl
  · norm_num at h
  · left; rfl

lemma qB3 (c1 c2 c3 c4 : ℤ)
    (h : c1^2 - c1*c4 + 2*c2^2 + c2*c3 + 4*c3^2 + 8*c4^2 = 3) :
    c3 = 0 ∧ c4 = 0 ∧ (-1 ≤ c1 ∧ c1 ≤ 1) ∧ (-1 ≤ c2 ∧ c2 ≤ 1) := by
  have h4 : c4 = 0 := z0 c4 (by
    nlinarith [sq_nonneg (2*c1-c4), sq_nonneg (4*c2+c3), sq_nonneg c3])
  have h3 : c3 = 0 := z0 c3 (by
    nlinarith [sq_nonneg (2*c1-c4), sq_nonneg (4*c2+c3), sq_nonneg c4])
  subst h4; subst h3
  exact ⟨rfl, rfl, z1 c1 (by nlinarith [sq_nonneg c2]), z1 c2 (by nlinarith [sq_nonneg c1])⟩

lemma qC1 (c1 c2 c3 c4 : ℤ)
    (h : c1^2 - c1*c2 - c1*c3 + 2*c2^2 + 2*c2*c3 - c2*c4 + 5*c3^2 + 4*c3*c4 + 9*c4^2 = 1) :
    c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ (c1 = 1 ∨ c1 = -1) := by
  have h4 : c4 = 0 := z0 c4 (by
    nlinarith [sq_nonneg (2*c1-c2-c3), sq_nonneg (7*c2+3*c3-2*c4), sq_nonneg (2*c3+c4)])
  subst h4
  have h3 : c3 = 0 := z0 c3 (by
    nlinarith [sq_nonneg (2*c1-c2-c3), sq_nonneg (7*c2+3*c3)])
  subst h3
  have h2 : c2 = 0 := z0 c2 (by nlinarith [sq_nonneg (2*c1-c2)])
  subst h2
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hb := z1 c1 (by nlinarith)
  obtain ⟨hb1, hb2⟩ := hb
  interval_cases c1
  · right; rfl
  · norm_num at h
  · left; rfl

lemma qC3 (c1 c2 c3 c4 : ℤ)
    (h : c1^2 - c1*c2 - c1*c3 + 2*c2^2 + 2*c2*c3 - c2*c4 + 5*c3^2 + 4*c3*c4 + 9*c4^2 = 3) :
    False := by
  have h4 : c4 = 0 := z0 c4 (by
    nlinarith [sq_nonneg (2*c1-c2-c3), sq_nonneg (7*c2+3*c3-2*c4), sq_nonneg (2*c3+c4)])
  subst h4
  have h3 : c3 = 0 := z0 c3 (by
    nlinarith [sq_nonneg (2*c1-c2-c3), sq_nonneg (7*c2+3*c3)])
  subst h3
  have hb := z1 c2 (by nlinarith [sq_nonneg (2*c1-c2)])
  obtain ⟨hb1, hb2⟩ := hb
  have hc1 : -2 ≤ c1 := by nlinarith
  have hc2 : c1 ≤ 2 := by nlinarith
  interval_cases c2 <;> interval_cases c1 <;> norm_num at h

/-! ### norms on the two orders -/

lemma normB (c1 c2 c3 c4 : ℤ) :
    normSq (⟨c1 - c4/2, c2/4 + 2*c3, -c4/2, -c2/4⟩ : D) =
      ((c1^2 - c1*c4 + 2*c2^2 + c2*c3 + 4*c3^2 + 8*c4^2 : ℤ) : ℚ) := by
  rw [nsq]; dsimp only; push_cast; ring

lemma normC (c1 c2 c3 c4 : ℤ) :
    normSq (⟨c1 - c2/2 - c3/2, 9*c2/8 - 5*c3/8 - 7*c4/8, -c4/2, -c2/8 - 3*c3/8 - c4/8⟩ : D) =
      ((c1^2 - c1*c2 - c1*c3 + 2*c2^2 + 2*c2*c3 - c2*c4 + 5*c3^2 + 4*c3*c4 + 9*c4^2 : ℤ) : ℚ) := by
  rw [nsq]; dsimp only; push_cast; ring

lemma intB (x : D) (hx : x ∈ OB) : ∃ z : ℤ, normSq x = z := by
  obtain ⟨c1, c2, c3, c4, rfl⟩ := (memB x).mp hx
  exact ⟨_, normB c1 c2 c3 c4⟩

lemma intC (x : D) (hx : x ∈ OC) : ∃ z : ℤ, normSq x = z := by
  obtain ⟨c1, c2, c3, c4, rfl⟩ := (memC x).mp hx
  exact ⟨_, normC c1 c2 c3 c4⟩

lemma unitB (x : D) (hx : x ∈ OB) (h : normSq x = 1) : x = 1 ∨ x = -1 := by
  obtain ⟨c1, c2, c3, c4, rfl⟩ := (memB x).mp hx
  rw [normB] at h
  have h' : c1^2 - c1*c4 + 2*c2^2 + c2*c3 + 4*c3^2 + 8*c4^2 = 1 := by exact_mod_cast h
  obtain ⟨rfl, rfl, rfl, h1 | h1⟩ := qB1 c1 c2 c3 c4 h'
  · left; subst h1; ext <;> simp
  · right; subst h1; ext <;> simp

lemma unitC (x : D) (hx : x ∈ OC) (h : normSq x = 1) : x = 1 ∨ x = -1 := by
  obtain ⟨c1, c2, c3, c4, rfl⟩ := (memC x).mp hx
  rw [normC] at h
  have h' : c1^2 - c1*c2 - c1*c3 + 2*c2^2 + 2*c2*c3 - c2*c4 + 5*c3^2 + 4*c3*c4 + 9*c4^2 = 1 := by
    exact_mod_cast h
  obtain ⟨rfl, rfl, rfl, h1 | h1⟩ := qC1 c1 c2 c3 c4 h'
  · left; subst h1; ext <;> simp
  · right; subst h1; ext <;> simp

lemma units_gen (O : Subring D) (hint : ∀ x ∈ O, ∃ z : ℤ, normSq x = z)
    (h1 : ∀ x ∈ O, normSq x = 1 → x = 1 ∨ x = -1) : unitCount O = 2 := by
  unfold unitCount
  have hset : {u : O | IsUnit u} = {1, -1} := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, rfl⟩
      have hmul : normSq ((w : O) : D) * normSq (((w⁻¹ : Oˣ) : O) : D) = 1 := by
        rw [← nsq_mul, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel]
        rw [nsq]; simp
      obtain ⟨a, ha⟩ := hint _ (w : O).2
      obtain ⟨b, hb⟩ := hint _ ((w⁻¹ : Oˣ) : O).2
      have hpos : 0 ≤ normSq ((w : O) : D) := nsq_nonneg _
      rw [ha, hb] at hmul
      rw [ha] at hpos
      have hab : a * b = 1 := by exact_mod_cast hmul
      have ha0 : 0 ≤ a := by exact_mod_cast hpos
      have ha1 : a = 1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with h | h
        · exact h
        · omega
      rw [ha1] at ha
      rcases h1 _ (w : O).2 (by rw [ha]; norm_num) with h | h
      · left; exact Subtype.ext h
      · right; exact Subtype.ext h
    · rintro (rfl | rfl)
      · exact isUnit_one
      · exact isUnit_one.neg
  rw [hset]
  apply Set.ncard_pair
  intro h
  have h2 := congrArg (fun u : O => (u : D).re) h
  simp at h2
  norm_num at h2

lemma unitsB : unitCount OB = 2 := units_gen OB intB unitB
lemma unitsC : unitCount OC = 2 := units_gen OC intC unitC

lemma repC : normRepCount OC 3 = 0 := by
  unfold normRepCount
  have : {x : D | x ∈ OC ∧ normSq x = ((3 : ℕ) : ℚ)} = ∅ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, hn⟩
    obtain ⟨c1, c2, c3, c4, rfl⟩ := (memC x).mp hx
    rw [normC] at hn
    exact qC3 c1 c2 c3 c4 (by exact_mod_cast hn)
  rw [this, Set.ncard_empty]

lemma repB : normRepCount OB 3 ≠ 0 := by
  unfold normRepCount
  have hfin : {x : D | x ∈ OB ∧ normSq x = ((3 : ℕ) : ℚ)}.Finite := by
    apply Set.Finite.subset
      (((Set.finite_Icc (-1 : ℤ) 1).prod (Set.finite_Icc (-1 : ℤ) 1)).image
        (fun p : ℤ × ℤ => (⟨p.1, p.2/4, 0, -p.2/4⟩ : D)))
    rintro x ⟨hx, hn⟩
    obtain ⟨c1, c2, c3, c4, rfl⟩ := (memB x).mp hx
    rw [normB] at hn
    obtain ⟨rfl, rfl, hc1, hc2⟩ := qB3 c1 c2 c3 c4 (by exact_mod_cast hn)
    refine ⟨(c1, c2), ⟨hc1, hc2⟩, ?_⟩
    ext <;> simp
  have hmem : (⟨1, 1/4, 0, -1/4⟩ : D) ∈ {x : D | x ∈ OB ∧ normSq x = ((3 : ℕ) : ℚ)} := by
    refine ⟨(memB _).mpr ⟨1, 1, 0, 0, by ext <;> simp⟩, ?_⟩
    rw [nsq]; norm_num
  exact Set.ncard_ne_zero_of_mem hmem hfin

/-! ### orders, maximality -/

lemma order_of_basis (v : Fin 4 → D) (hli : LinearIndependent ℚ v)
    (hsp : ⊤ ≤ Submodule.span ℚ (Set.range v)) (O : Subring D)
    (hO : (O : Set D) = (L v : Set D)) : IsOrder O :=
  ⟨Module.Basis.mk hli hsp, by rw [Module.Basis.coe_mk]; exact hO⟩

lemma ordB : IsOrder OB := by
  refine order_of_basis vB ?_ ?_ OB rfl
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_four] at hg
    have h1 := congrArg QuaternionAlgebra.re hg
    have h2 := congrArg QuaternionAlgebra.imI hg
    have h3 := congrArg QuaternionAlgebra.imJ hg
    have h4 := congrArg QuaternionAlgebra.imK hg
    simp [vB] at h1 h2 h3 h4
    intro i
    fin_cases i <;> (try simp) <;> linarith
  · intro x _
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![x.re - x.imJ, -4*x.imK, x.imI/2 + x.imK/2, -2*x.imJ], ?_⟩
    rw [Fin.sum_univ_four]
    ext <;> simp [vB] <;> ring

lemma ordC : IsOrder OC := by
  refine order_of_basis vC ?_ ?_ OC rfl
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_four] at hg
    have h1 := congrArg QuaternionAlgebra.re hg
    have h2 := congrArg QuaternionAlgebra.imI hg
    have h3 := congrArg QuaternionAlgebra.imJ hg
    have h4 := congrArg QuaternionAlgebra.imK hg
    simp [vC] at h1 h2 h3 h4
    intro i
    fin_cases i <;> (try simp) <;> linarith
  · intro x _
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![x.re + x.imI/4 - 7*x.imK/4, 3*x.imI/4 - x.imJ - 5*x.imK/4,
      -x.imI/4 + x.imJ - 9*x.imK/4, -2*x.imJ], ?_⟩
    rw [Fin.sum_univ_four]
    ext <;> simp [vC] <;> ring

lemma den_int (q : ℚ) (d : ℕ) (h : q.den ∣ d) : ∃ z : ℤ, (d : ℚ) * q = z := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨e * q.num, ?_⟩
  have h1 := Rat.mul_den_eq_num q
  push_cast
  linear_combination (e : ℚ) * h1

lemma comp_int (O' : Subring D) (h : IsOrder O') :
    ∃ d : ℕ, 0 < d ∧ ∀ x ∈ O', ∃ z : ℤ, ((d : ℚ)) ^ 2 * normSq x = z := by
  obtain ⟨B, hB⟩ := h
  let f : Fin 4 → ℕ := fun i => (B i).re.den * (B i).imI.den * (B i).imJ.den * (B i).imK.den
  have hfpos : ∀ i, 0 < f i := fun i =>
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.den_pos _))
      (Rat.den_pos _)
  obtain ⟨d, hdpos, hd⟩ : ∃ d : ℕ, 0 < d ∧ ∀ i, f i ∣ d :=
    ⟨∏ i, f i, Finset.prod_pos (fun i _ => hfpos i),
      fun i => Finset.dvd_prod_of_mem f (Finset.mem_univ i)⟩
  refine ⟨d, hdpos, ?_⟩
  have key : ∀ x ∈ Submodule.span ℤ (Set.range B),
      (∃ z : ℤ, (d : ℚ) * x.re = z) ∧ (∃ z : ℤ, (d : ℚ) * x.imI = z) ∧
      (∃ z : ℤ, (d : ℚ) * x.imJ = z) ∧ (∃ z : ℤ, (d : ℚ) * x.imK = z) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨den_int _ _ ((((dvd_mul_right _ _).mul_right _).mul_right _).trans (hd i)),
        den_int _ _ ((((dvd_mul_left _ _).mul_right _).mul_right _).trans (hd i)),
        den_int _ _ (((dvd_mul_left _ _).mul_right _).trans (hd i)),
        den_int _ _ ((dvd_mul_left _ _).trans (hd i))⟩
    | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
    | add a b _ _ ha hb =>
      obtain ⟨⟨a1, h1⟩, ⟨a2, h2⟩, ⟨a3, h3⟩, ⟨a4, h4⟩⟩ := ha
      obtain ⟨⟨b1, g1⟩, ⟨b2, g2⟩, ⟨b3, g3⟩, ⟨b4, g4⟩⟩ := hb
      refine ⟨⟨a1 + b1, ?_⟩, ⟨a2 + b2, ?_⟩, ⟨a3 + b3, ?_⟩, ⟨a4 + b4, ?_⟩⟩
      · rw [show (a + b).re = a.re + b.re by simp]; push_cast; linear_combination h1 + g1
      · rw [show (a + b).imI = a.imI + b.imI by simp]; push_cast; linear_combination h2 + g2
      · rw [show (a + b).imJ = a.imJ + b.imJ by simp]; push_cast; linear_combination h3 + g3
      · rw [show (a + b).imK = a.imK + b.imK by simp]; push_cast; linear_combination h4 + g4
    | smul r a _ ha =>
      obtain ⟨⟨a1, h1⟩, ⟨a2, h2⟩, ⟨a3, h3⟩, ⟨a4, h4⟩⟩ := ha
      refine ⟨⟨r * a1, ?_⟩, ⟨r * a2, ?_⟩, ⟨r * a3, ?_⟩, ⟨r * a4, ?_⟩⟩
      · rw [show (r • a).re = r * a.re by simp]; push_cast; linear_combination (r : ℚ) * h1
      · rw [show (r • a).imI = r * a.imI by simp]; push_cast; linear_combination (r : ℚ) * h2
      · rw [show (r • a).imJ = r * a.imJ by simp]; push_cast; linear_combination (r : ℚ) * h3
      · rw [show (r • a).imK = r * a.imK by simp]; push_cast; linear_combination (r : ℚ) * h4
  intro x hx
  have hx' : x ∈ (O' : Set D) := hx
  rw [hB] at hx'
  obtain ⟨⟨a1, h1⟩, ⟨a2, h2⟩, ⟨a3, h3⟩, ⟨a4, h4⟩⟩ := key x hx'
  refine ⟨a1^2 + a2^2 + 31*a3^2 + 31*a4^2, ?_⟩
  rw [nsq]; push_cast; rw [← h1, ← h2, ← h3, ← h4]; ring

lemma nsq_pow (x : D) (k : ℕ) : normSq (x ^ k) = normSq x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, nsq]; simp
  | succ n ih => rw [pow_succ, nsq_mul, ih, pow_succ]

lemma rat_int (r : ℚ) (M : ℕ) (hM : 0 < M) (h : ∀ k : ℕ, ∃ z : ℤ, (M : ℚ) * r ^ k = z) :
    ∃ z : ℤ, r = z := by
  have hden : r.den = 1 := by
    by_contra hd
    have hpos := r.den_pos
    have h2 : 2 ≤ r.den := by omega
    obtain ⟨z, hz⟩ := h M
    have e : (M : ℤ) * r.num ^ M = (r.den : ℤ) ^ M * z := by
      have hq : (r.den : ℚ) ≠ 0 := by positivity
      have hr : r = r.num / r.den := (Rat.num_div_den r).symm
      have hz2 : (M : ℚ) * ((r.num : ℚ) / r.den) ^ M = z := by rw [← hr]; exact hz
      rw [div_pow] at hz2
      field_simp at hz2
      exact_mod_cast hz2
    have hdvd : ((r.den : ℤ) ^ M) ∣ (M : ℤ) * r.num ^ M := ⟨z, e⟩
    have hcop : IsCoprime ((r.den : ℤ) ^ M) (r.num ^ M) := (Rat.isCoprime_num_den r).symm.pow
    have hdvd2 : ((r.den : ℤ) ^ M) ∣ (M : ℤ) := hcop.dvd_of_dvd_mul_right hdvd
    have hle : (r.den : ℤ) ^ M ≤ M := Int.le_of_dvd (by exact_mod_cast hM) hdvd2
    have h1 : (M : ℤ) < 2 ^ M := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℤ) ^ M ≤ (r.den : ℤ) ^ M :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h2) M
    linarith
  exact ⟨r.num, by simpa [hden] using (Rat.num_div_den r).symm⟩

lemma int_norm (O' : Subring D) (h : IsOrder O') (x : D) (hx : x ∈ O') :
    ∃ z : ℤ, normSq x = z := by
  obtain ⟨d, hd, hdx⟩ := comp_int O' h
  apply rat_int (normSq x) (d ^ 2) (by positivity)
  intro k
  obtain ⟨z, hz⟩ := hdx (x ^ k) (O'.pow_mem hx k)
  exact ⟨z, by rw [← hz, nsq_pow]; push_cast; ring⟩

lemma max_of (v : Fin 4 → D) (O : Subring D) (hO : (O : Set D) = (L v : Set D))
    (hord : IsOrder O)
    (core : ∀ x : D, (∃ z : ℤ, normSq x = z) → (∀ i, ∃ z : ℤ, normSq (x + v i) = z) → x ∈ L v) :
    IsMaximalOrder O := by
  refine ⟨hord, fun O' hO' hle => ?_⟩
  apply le_antisymm _ hle
  intro x hx
  have hv : ∀ i, v i ∈ O' := by
    intro i
    apply hle
    have : v i ∈ (O : Set D) := by
      rw [hO]; exact Submodule.subset_span ⟨i, rfl⟩
    exact this
  have h2 : x ∈ (O : Set D) := by
    rw [hO]
    exact core x (int_norm O' hO' x hx) (fun i => int_norm O' hO' _ (O'.add_mem hx (hv i)))
  exact h2

lemma anisoB (a b : ℤ) (h : (31 : ℤ) ∣ 8*a^2 + 4*b^2) : (31 : ℤ) ∣ a ∧ (31 : ℤ) ∣ b := by
  have key : ∀ x y : ZMod 31, 8*x^2 + 4*y^2 = 0 → x = 0 ∧ y = 0 := by decide +kernel
  have h' : ((8*a^2 + 4*b^2 : ℤ) : ZMod 31) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr h
  push_cast at h'
  obtain ⟨ha, hb⟩ := key _ _ h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 31).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 31).mp hb⟩

lemma anisoC (a b : ℤ) (h : (31 : ℤ) ∣ 18*a^2 + 9*a*b + 9*b^2) :
    (31 : ℤ) ∣ a ∧ (31 : ℤ) ∣ b := by
  have key : ∀ x y : ZMod 31, 18*x^2 + 9*x*y + 9*y^2 = 0 → x = 0 ∧ y = 0 := by decide +kernel
  have h' : ((18*a^2 + 9*a*b + 9*b^2 : ℤ) : ZMod 31) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 31).mpr h
  push_cast at h'
  obtain ⟨ha, hb⟩ := key _ _ h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 31).mp ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 31).mp hb⟩

lemma coreB (c1 c2 c3 c4 : ℚ) (m1 m2 m3 m4 k : ℤ)
    (h1 : 2*c1 - c4 = m1) (h2 : 4*c2 + c3 = m2) (h3 : c2 + 8*c3 = m3) (h4 : -c1 + 16*c4 = m4)
    (hk : c1^2 - c1*c4 + 2*c2^2 + c2*c3 + 4*c3^2 + 8*c4^2 = k) :
    ∃ z1 z2 z3 z4 : ℤ, c1 = z1 ∧ c2 = z2 ∧ c3 = z3 ∧ c4 = z4 := by
  have e1 : c1 = (16*m1 + m4)/31 := by linarith
  have e2 : c2 = (8*m2 - m3)/31 := by linarith
  have e3 : c3 = (-m2 + 4*m3)/31 := by linarith
  have e4 : c4 = (m1 + 2*m4)/31 := by linarith
  have hW : (8*m1^2 + m1*m4 + 4*m2^2 - m2*m3 + 2*m3^2 + m4^2 : ℚ) = 31 * k := by
    rw [← hk, e1, e2, e3, e4]; ring
  have hWz : 8*m1^2 + m1*m4 + 4*m2^2 - m2*m3 + 2*m3^2 + m4^2 = 31 * k := by exact_mod_cast hW
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := anisoB (m1 + 2*m4) (-m2 + 4*m3)
    ⟨k - (-m1*m4 - m4^2 + m2*m3 - 2*m3^2), by linear_combination hWz⟩
  have hAq : (m1 + 2*m4 : ℚ) = 31*A := by exact_mod_cast hA
  have hBq : (-m2 + 4*m3 : ℚ) = 31*B := by exact_mod_cast hB
  refine ⟨16*A - m4, m3 - 8*B, B, A, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith

lemma coreC (c1 c2 c3 c4 : ℚ) (m1 m2 m3 m4 k : ℤ)
    (h1 : 2*c1 - c2 - c3 = m1) (h2 : -c1 + 4*c2 + 2*c3 - c4 = m2)
    (h3 : -c1 + 2*c2 + 10*c3 + 4*c4 = m3) (h4 : -c2 + 4*c3 + 18*c4 = m4)
    (hk : c1^2 - c1*c2 - c1*c3 + 2*c2^2 + 2*c2*c3 - c2*c4 + 5*c3^2 + 4*c3*c4 + 9*c4^2 = k) :
    ∃ z1 z2 z3 z4 : ℤ, c1 = z1 ∧ c2 = z2 ∧ c3 = z3 ∧ c4 = z4 := by
  have e1 : c1 = (18*m1 + 4*m2 + m3)/31 := by linarith
  have e2 : c2 = (4*m1 + 10*m2 - 2*m3 + m4)/31 := by linarith
  have e3 : c3 = (m1 - 2*m2 + 4*m3 - m4)/31 := by linarith
  have e4 : c4 = (m2 - m3 + 2*m4)/31 := by linarith
  have hW : (9*m1^2 + 4*m1*m2 + m1*m3 + 5*m2^2 - 2*m2*m3 + m2*m4 + 2*m3^2 - m3*m4 + m4^2 : ℚ)
      = 31 * k := by
    rw [← hk, e1, e2, e3, e4]; ring
  have hWz : 9*m1^2 + 4*m1*m2 + m1*m3 + 5*m2^2 - 2*m2*m3 + m2*m4 + 2*m3^2 - m3*m4 + m4^2
      = 31 * k := by exact_mod_cast hW
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := anisoC (m2 - m3 + 2*m4) (m1 - 2*m2 + 4*m3 - m4)
    ⟨k - (m1*m2 - 2*m1*m3 - m2^2 + 4*m2*m3 - 2*m2*m4 - 4*m3^2 + 2*m3*m4 - 2*m4^2),
      by linear_combination hWz⟩
  have hAq : (m2 - m3 + 2*m4 : ℚ) = 31*A := by exact_mod_cast hA
  have hBq : (m1 - 2*m2 + 4*m3 - m4 : ℚ) = 31*B := by exact_mod_cast hB
  refine ⟨9*A + 18*B + m2 - 2*m3, 18*A + 4*B - m4, B, A, ?_, ?_, ?_, ?_⟩ <;>
    push_cast <;> linarith

lemma coreB' (x : D) (h0 : ∃ z : ℤ, normSq x = z)
    (h : ∀ i, ∃ z : ℤ, normSq (x + vB i) = z) : x ∈ L vB := by
  obtain ⟨k, hk⟩ := h0
  obtain ⟨n1, hn1⟩ := h 0
  obtain ⟨n2, hn2⟩ := h 1
  obtain ⟨n3, hn3⟩ := h 2
  obtain ⟨n4, hn4⟩ := h 3
  rw [nsq] at hk hn1 hn2 hn3 hn4
  simp [vB] at hn1 hn2 hn3 hn4
  obtain ⟨z1, z2, z3, z4, e1, e2, e3, e4⟩ :=
    coreB (x.re - x.imJ) (-4*x.imK) (x.imI/2 + x.imK/2) (-2*x.imJ)
      (n1 - k - 1) (n2 - k - 2) (n3 - k - 4) (n4 - k - 8) k
      (by push_cast; linear_combination hn1 - hk)
      (by push_cast; linear_combination hn2 - hk)
      (by push_cast; linear_combination hn3 - hk)
      (by push_cast; linear_combination hn4 - hk)
      (by linear_combination hk)
  rw [memB]
  refine ⟨z1, z2, z3, z4, ?_⟩
  ext <;> simp <;> linarith

lemma coreC' (x : D) (h0 : ∃ z : ℤ, normSq x = z)
    (h : ∀ i, ∃ z : ℤ, normSq (x + vC i) = z) : x ∈ L vC := by
  obtain ⟨k, hk⟩ := h0
  obtain ⟨n1, hn1⟩ := h 0
  obtain ⟨n2, hn2⟩ := h 1
  obtain ⟨n3, hn3⟩ := h 2
  obtain ⟨n4, hn4⟩ := h 3
  rw [nsq] at hk hn1 hn2 hn3 hn4
  simp [vC] at hn1 hn2 hn3 hn4
  obtain ⟨z1, z2, z3, z4, e1, e2, e3, e4⟩ :=
    coreC (x.re + x.imI/4 - 7*x.imK/4) (3*x.imI/4 - x.imJ - 5*x.imK/4)
      (-x.imI/4 + x.imJ - 9*x.imK/4) (-2*x.imJ)
      (n1 - k - 1) (n2 - k - 2) (n3 - k - 5) (n4 - k - 9) k
      (by push_cast; linear_combination hn1 - hk)
      (by push_cast; linear_combination hn2 - hk)
      (by push_cast; linear_combination hn3 - hk)
      (by push_cast; linear_combination hn4 - hk)
      (by linear_combination hk)
  rw [memC]
  refine ⟨z1, z2, z3, z4, ?_⟩
  ext <;> simp <;> linarith

lemma maxB : IsMaximalOrder OB := max_of vB OB rfl ordB coreB'
lemma maxC : IsMaximalOrder OC := max_of vC OC rfl ordC coreC'

/-! ### ramification -/

lemma ex_main (q : ℕ) [Fact q.Prime] (h2 : q ≠ 2) (a b : ℤ)
    (hd : (q : ℤ) ∣ a^2 + b^2 + 31) (ha : ¬ (q : ℤ) ∣ a) :
    ∃ α β : ℤ_[q], α^2 + β^2 + 31 = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ_[q], c = (b : ℤ_[q])^2 + 31 := ⟨_, rfl⟩
  have hn : ‖Polynomial.aeval (a : ℤ_[q])
      (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℤ_[q])‖ <
      ‖Polynomial.aeval (a : ℤ_[q]) (Polynomial.derivative
        (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℤ_[q]))‖ ^ 2 := by
    have ev : Polynomial.aeval (a : ℤ_[q])
        (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℤ_[q]) =
        ((a^2 + b^2 + 31 : ℤ) : ℤ_[q]) := by
      simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self,
        RingHom.id_apply]
      rw [hc]; push_cast; ring
    have dv : Polynomial.aeval (a : ℤ_[q]) (Polynomial.derivative
        (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℤ_[q])) =
        ((2 * a : ℤ) : ℤ_[q]) := by
      simp
      ring_nf
      simp
    rw [ev, dv]
    have h1 : ‖((a^2 + b^2 + 31 : ℤ) : ℤ_[q])‖ < 1 := (PadicInt.norm_int_lt_one_iff_dvd _).mpr hd
    have h3 : ‖((2 * a : ℤ) : ℤ_[q])‖ = 1 := by
      apply le_antisymm (PadicInt.norm_le_one _)
      by_contra hlt
      push_neg at hlt
      have hdv := (PadicInt.norm_int_lt_one_iff_dvd _).mp hlt
      have hp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
      rcases hp.dvd_or_dvd hdv with h | h
      · have h5 : q ∣ 2 := by exact_mod_cast h
        exact h2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h5)
      · exact ha h
    rw [h3]
    simpa using h1
  obtain ⟨z, hz, _⟩ := hensels_lemma hn
  refine ⟨z, b, ?_⟩
  simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply] at hz
  rw [hc] at hz
  linear_combination hz

lemma ex_two : ∃ α β : ℤ_[2], α^2 + β^2 + 31 = 0 := by
  have hn : ‖Polynomial.aeval (1 : ℤ_[2])
      (Polynomial.X ^ 2 + Polynomial.C (31 : ℤ_[2]) : Polynomial ℤ_[2])‖ <
      ‖Polynomial.aeval (1 : ℤ_[2]) (Polynomial.derivative
        (Polynomial.X ^ 2 + Polynomial.C (31 : ℤ_[2]) : Polynomial ℤ_[2]))‖ ^ 2 := by
    have ev : Polynomial.aeval (1 : ℤ_[2])
        (Polynomial.X ^ 2 + Polynomial.C (31 : ℤ_[2]) : Polynomial ℤ_[2]) =
        ((2 : ℕ) : ℤ_[2]) ^ 5 := by
      simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self,
        RingHom.id_apply]
      norm_num
    have dv : Polynomial.aeval (1 : ℤ_[2]) (Polynomial.derivative
        (Polynomial.X ^ 2 + Polynomial.C (31 : ℤ_[2]) : Polynomial ℤ_[2])) =
        ((2 : ℕ) : ℤ_[2]) := by
      simp
      ring
    rw [ev, dv, PadicInt.norm_p_pow, PadicInt.norm_p]
    norm_num
  obtain ⟨z, hz, _⟩ := hensels_lemma hn
  refine ⟨z, 0, ?_⟩
  simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self,
    RingHom.id_apply] at hz
  linear_combination hz

lemma ex_sq (q : ℕ) [Fact q.Prime] (hq : q ≠ 31) : ∃ α β : ℤ_[q], α^2 + β^2 + 31 = 0 := by
  by_cases h2 : q = 2
  · subst h2
    exact ex_two
  · haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
    obtain ⟨a, b, hab⟩ := CharP.sq_add_sq (ZMod q) q (-31)
    have hdvd : (q : ℤ) ∣ (a : ℤ)^2 + (b : ℤ)^2 + 31 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hab]
      push_cast
      ring
    have hnot : ¬ ((q : ℤ) ∣ (a : ℤ) ∧ (q : ℤ) ∣ (b : ℤ)) := by
      rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      have h3 : (q : ℤ) ∣ (a : ℤ)^2 + (b : ℤ)^2 := ⟨q*u^2 + q*v^2, by rw [hu, hv]; ring⟩
      have h4 : (q : ℤ) ∣ 31 := (Int.dvd_add_right h3).mp hdvd
      have h5 : q ∣ 31 := by exact_mod_cast h4
      exact hq ((Nat.prime_dvd_prime_iff_eq Fact.out (by norm_num)).mp h5)
    by_cases ha : (q : ℤ) ∣ (a : ℤ)
    · have hb : ¬ (q : ℤ) ∣ (b : ℤ) := fun hb => hnot ⟨ha, hb⟩
      obtain ⟨α, β, h⟩ := ex_main q h2 b a (by rw [add_comm ((b : ℤ)^2)]; exact hdvd) hb
      exact ⟨β, α, by rw [add_comm (β^2)]; exact h⟩
    · exact ex_main q h2 a b hdvd ha

lemma key31 : ∀ y : ZMod 31, 1 + y^2 ≠ 0 := by decide

lemma sumsq31 [Fact (Nat.Prime 31)] (a b : ℚ_[31]) (hab : ‖b‖ ≤ ‖a‖) :
    ‖a^2 + b^2‖ = ‖a‖^2 := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 0 := by simpa using hab
    subst hb
    simp
  · have hw : ‖b / a‖ ≤ 1 := by
      rw [norm_div]
      exact div_le_one_of_le₀ hab (norm_nonneg _)
    obtain ⟨W, hW⟩ : ∃ W : ℤ_[31], (W : ℚ_[31]) = b / a := ⟨⟨b / a, hw⟩, rfl⟩
    have h1 : ‖(1 + W^2 : ℤ_[31])‖ = 1 := by
      apply le_antisymm (PadicInt.norm_le_one _)
      by_contra hlt
      push_neg at hlt
      have hmem : (1 + W^2 : ℤ_[31]) ∈ RingHom.ker (PadicInt.toZMod (p := 31)) := by
        rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
        exact hlt
      rw [RingHom.mem_ker] at hmem
      simp only [map_add, map_one, map_pow] at hmem
      exact key31 _ hmem
    have h2 : a^2 + b^2 = a^2 * ((1 + W^2 : ℤ_[31]) : ℚ_[31]) := by
      push_cast
      rw [hW]
      field_simp
    rw [h2, norm_mul, norm_pow, ← PadicInt.norm_def, h1, mul_one]

lemma sumsq31' [Fact (Nat.Prime 31)] (a b : ℚ_[31]) :
    ∃ y : ℚ_[31], ‖a^2 + b^2‖ = ‖y‖^2 ∧ (y = 0 → a = 0 ∧ b = 0) := by
  rcases le_total ‖b‖ ‖a‖ with h | h
  · refine ⟨a, sumsq31 a b h, ?_⟩
    rintro rfl
    exact ⟨rfl, by simpa using h⟩
  · refine ⟨b, by rw [add_comm]; exact sumsq31 b a h, ?_⟩
    rintro rfl
    exact ⟨by simpa using h, rfl⟩

lemma aniso31 [Fact (Nat.Prime 31)]
    (x : QuaternionAlgebra ℚ_[31] ((-1 : ℚ) : ℚ_[31]) 0 ((-31 : ℚ) : ℚ_[31]))
    (hx : normSq x = 0) : x = 0 := by
  unfold normSq at hx
  push_cast at hx
  obtain ⟨y1, hy1, hz1⟩ := sumsq31' x.re x.imI
  obtain ⟨y2, hy2, hz2⟩ := sumsq31' x.imJ x.imK
  have hA : x.re^2 + x.imI^2 = -(((31 : ℕ) : ℚ_[31]) * (x.imJ^2 + x.imK^2)) := by
    push_cast
    linear_combination hx
  have hN : ‖y1‖^2 = (31 : ℝ)⁻¹ * ‖y2‖^2 := by
    rw [← hy1, ← hy2, hA, norm_neg, norm_mul, Padic.norm_p]
    norm_num
  by_cases h2 : y2 = 0
  · have h1 : y1 = 0 := by
      rw [h2] at hN
      simpa using hN
    obtain ⟨e1, e2⟩ := hz1 h1
    obtain ⟨e3, e4⟩ := hz2 h2
    exact QuaternionAlgebra.ext e1 e2 e3 e4
  · exfalso
    have h1 : y1 ≠ 0 := by
      rintro rfl
      have : ‖y2‖ ^ 2 = 0 := by
        have h0 : (0 : ℝ) = (31 : ℝ)⁻¹ * ‖y2‖^2 := by simpa using hN
        linarith
      exact h2 (by simpa using this)
    rw [Padic.norm_eq_zpow_neg_valuation h1, Padic.norm_eq_zpow_neg_valuation h2] at hN
    have h31 : ((31 : ℕ) : ℝ) = 31 := by norm_num
    rw [h31, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_neg_one,
      ← zpow_add₀ (by norm_num : (31 : ℝ) ≠ 0)] at hN
    have hinj := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 31) (by norm_num : (31 : ℝ) ≠ 1) hN
    push_cast at hinj
    omega

lemma ram : IsRamifiedAtPAndInfty 31 (-1) (-31) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro x hx
    unfold normSq at hx
    push_cast at hx
    have key : x.re^2 + x.imI^2 + 31*x.imJ^2 + 31*x.imK^2 = 0 := by linarith
    have h1 : x.re = 0 := by
      have h : x.re^2 ≤ 0 := by nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h (sq_nonneg _))
    have h2 : x.imI = 0 := by
      have h : x.imI^2 ≤ 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imJ, sq_nonneg x.imK]
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h (sq_nonneg _))
    have h3 : x.imJ = 0 := by
      have h : x.imJ^2 ≤ 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imK]
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h (sq_nonneg _))
    have h4 : x.imK = 0 := by
      have h : x.imK^2 ≤ 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ]
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h (sq_nonneg _))
    exact QuaternionAlgebra.ext h1 h2 h3 h4
  · intro q _
    constructor
    · rintro ⟨x, hx0, hx⟩ rfl
      exact hx0 (aniso31 x hx)
    · intro hq
      obtain ⟨α, β, h⟩ := ex_sq q hq
      refine ⟨⟨(α : ℚ_[q]), (β : ℚ_[q]), 1, 0⟩, ?_, ?_⟩
      · intro h0
        have h5 := congrArg QuaternionAlgebra.imJ h0
        simp at h5
      · have h6 := congrArg (fun z : ℤ_[q] => (z : ℚ_[q])) h
        push_cast at h6
        have h7 : ((31 : ℤ_[q]) : ℚ_[q]) = 31 := by
          first
          | norm_cast
          | simp
          | (rw [← Nat.cast_ofNat (R := ℤ_[q]), PadicInt.coe_natCast]; norm_num)
          | rfl
        rw [h7] at h6
        show (α : ℚ_[q])^2 - ((-1 : ℚ) : ℚ_[q]) * (β : ℚ_[q])^2 - ((-31 : ℚ) : ℚ_[q]) * (1 : ℚ_[q])^2
          + ((-1 : ℚ) : ℚ_[q]) * ((-31 : ℚ) : ℚ_[q]) * (0 : ℚ_[q])^2 = 0
        push_cast
        linear_combination h6

end OMA_H_Q

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348370.main) := by
  rintro ⟨f, hf⟩
  haveI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  have hB := hf 31 (-1) (-31) OMA_H_Q.ram OMA_H_Q.OB OMA_H_Q.maxB 3 (by norm_num)
  have hC := hf 31 (-1) (-31) OMA_H_Q.ram OMA_H_Q.OC OMA_H_Q.maxC 3 (by norm_num)
  rw [OMA_H_Q.unitsB] at hB
  rw [OMA_H_Q.unitsC] at hC
  have h : OMA.S_mo_348370.normRepCount OMA_H_Q.OB 3 = OMA.S_mo_348370.normRepCount OMA_H_Q.OC 3 := by
    rw [hB, hC]
  rw [OMA_H_Q.repC] at h
  exact OMA_H_Q.repB h
