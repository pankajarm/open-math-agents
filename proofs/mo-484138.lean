import OMAStatements.S_mo_484138
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_484138

namespace OMA.S_mo_484138.Proof

/-! ### Part 1: Intrinsic Formality of Tilting Endomorphism dg-Algebras -/

private lemma truncLe0_le_gr (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (n : ℤ) (x : A) (hx : x ∈ truncLe0 A gr d n) : x ∈ gr n := by
  unfold truncLe0 at hx
  split_ifs at hx with h1 h2
  · exact hx
  · subst h2; exact hx.1
  · rw [AddSubgroup.mem_bot] at hx; rw [hx]; exact zero_mem _

private lemma d_one_eq_zero (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (hDG : IsDGAlgebra A gr d) : d 1 = 0 := by
  have h := hDG.2.2.2.2 0 1 1 hDG.1
  simp only [mul_one, one_mul, Int.zero_emod, ↓reduceIte] at h
  have h2 : d 1 + 0 = d 1 + d 1 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

private lemma part1 (A : Type) [Ring A] (gr : ℤ → AddSubgroup A) (d : A →+ A)
    (hDG : IsDGAlgebra A gr d) (hAc : ∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A gr d n) :
    IsDGAlgebra A (truncLe0 A gr d) d ∧
    IsDGMorphism A A (truncLe0 A gr d) d gr d (RingHom.id A) ∧
    (∀ n : ℤ, IsCohomIsoAt A A (truncLe0 A gr d) d gr d (RingHom.id A) n) ∧
    ∃ (Z0 : Subring A) (H0 : Type) (_ : Ring H0) (π : Z0 →+* H0),
      (∀ x : A, x ∈ Z0 ↔ x ∈ truncLe0 A gr d 0) ∧
      (∀ x : Z0, ∀ y : A, y ∈ gr (-1) →
        ∃ dy : Z0, (dy : A) = d y ∧ π (x + dy) = π x) ∧
      (∀ x : Z0, π x = 0 → ∃ y : A, y ∈ gr (-1) ∧ d y = (x : A)) ∧
      (∀ h : H0, ∃ x : Z0, π x = h) ∧
      (∀ n : ℤ, n ≠ 0 → IsSubAcyclicAt A (truncLe0 A gr d) d n ∧
        IsSubAcyclicAt H0 (concDeg0 H0) 0 n) := by
  have hd1 : d 1 = 0 := d_one_eq_zero A gr d hDG
  have htrunc_DG : IsDGAlgebra A (truncLe0 A gr d) d := by
    refine ⟨?_, ?_, hDG.2.2.1, ?_, ?_⟩
    · unfold truncLe0
      simp only [lt_irrefl, ↓reduceIte]
      exact ⟨hDG.1, hd1⟩
    · intro m n a b ha hb
      by_cases hm : 0 < m
      · have ha0 : a = 0 := by
          unfold truncLe0 at ha
          have hm1 : ¬ m < 0 := not_lt.mpr hm.le
          have hm2 : m ≠ 0 := hm.ne'
          simp only [hm1, hm2, ↓reduceIte, AddSubgroup.mem_bot] at ha
          exact ha
        rw [ha0, zero_mul]; exact zero_mem _
      · by_cases hn : 0 < n
        · have hb0 : b = 0 := by
            unfold truncLe0 at hb
            have hn1 : ¬ n < 0 := not_lt.mpr hn.le
            have hn2 : n ≠ 0 := hn.ne'
            simp only [hn1, hn2, ↓reduceIte, AddSubgroup.mem_bot] at hb
            exact hb
          rw [hb0, mul_zero]; exact zero_mem _
        · have hmle : m ≤ 0 := not_lt.mp hm
          have hnle : n ≤ 0 := not_lt.mp hn
          by_cases hmn : m + n < 0
          · unfold truncLe0
            simp only [hmn, ↓reduceIte]
            exact hDG.2.1 m n a b (truncLe0_le_gr A gr d m a ha) (truncLe0_le_gr A gr d n b hb)
          · have hm0 : m = 0 := by omega
            have hn0 : n = 0 := by omega
            subst hm0; subst hn0
            unfold truncLe0 at ha hb ⊢
            simp only [add_zero, lt_irrefl, ↓reduceIte] at ha hb ⊢
            refine ⟨hDG.2.1 0 0 a b ha.1 hb.1, ?_⟩
            have hleib := hDG.2.2.2.2 0 a b ha.1
            simp only [Int.zero_emod, ↓reduceIte, ha.2, hb.2, zero_mul, mul_zero, add_zero] at hleib
            exact hleib
    · intro n x hx
      by_cases hn1 : n + 1 < 0
      · unfold truncLe0
        simp only [hn1, ↓reduceIte]
        exact hDG.2.2.2.1 n x (truncLe0_le_gr A gr d n x hx)
      · by_cases hn2 : n + 1 = 0
        · unfold truncLe0
          simp only [hn1, hn2, ↓reduceIte]
          have hgr : d x ∈ gr 0 := hn2 ▸ hDG.2.2.2.1 n x (truncLe0_le_gr A gr d n x hx)
          exact ⟨hgr, hDG.2.2.1 x⟩
        · have hn0 : 0 ≤ n := by omega
          have hdx : d x = 0 := by
            by_cases hneq : n = 0
            · subst hneq
              unfold truncLe0 at hx
              simp only [lt_irrefl, ↓reduceIte] at hx
              exact hx.2
            · unfold truncLe0 at hx
              have hnl : ¬ n < 0 := not_lt.mpr hn0
              simp only [hnl, hneq, ↓reduceIte, AddSubgroup.mem_bot] at hx
              rw [hx, map_zero]
          rw [hdx]; exact zero_mem _
    · intro m a b ha
      exact hDG.2.2.2.2 m a b (truncLe0_le_gr A gr d m a ha)
  have hmorph : IsDGMorphism A A (truncLe0 A gr d) d gr d (RingHom.id A) :=
    ⟨fun n x hx => truncLe0_le_gr A gr d n x hx, fun _ => rfl⟩
  have hqis : ∀ n : ℤ, IsCohomIsoAt A A (truncLe0 A gr d) d gr d (RingHom.id A) n := by
    intro n
    constructor
    · intro x hx hdx ⟨y', hy', hdy'⟩
      by_cases hn : n ≤ 0
      · refine ⟨y', ?_, hdy'⟩
        unfold truncLe0
        have hlt : n - 1 < 0 := by omega
        simp only [hlt, ↓reduceIte]
        exact hy'
      · have hx0 : x = 0 := by
          unfold truncLe0 at hx
          have h1 : ¬ n < 0 := by omega
          have h2 : n ≠ 0 := by omega
          simp only [h1, h2, ↓reduceIte, AddSubgroup.mem_bot] at hx
          exact hx
        exact ⟨0, zero_mem _, by rw [map_zero, hx0]⟩
    · intro x' hx' hdx'
      by_cases hn : n ≤ 0
      · refine ⟨x', ?_, hdx', 0, zero_mem _, by simp⟩
        unfold truncLe0
        by_cases hlt : n < 0
        · simp only [hlt, ↓reduceIte]; exact hx'
        · have hn0 : n = 0 := by omega
          subst hn0
          simp only [lt_irrefl, ↓reduceIte]
          exact ⟨hx', hdx'⟩
      · have hne : n ≠ 0 := by omega
        rcases hAc n hne x' hx' hdx' with ⟨y', hy', hdy'⟩
        exact ⟨0, zero_mem _, map_zero _, y', hy', by simp [hdy']⟩
  -- Construct Z0 and H0 = Z0 / B0 via RingCon
  let Z0 : Subring A :=
    { carrier := { x | x ∈ gr 0 ∧ d x = 0 }
      mul_mem' := fun {a b} ha hb => by
        refine ⟨hDG.2.1 0 0 a b ha.1 hb.1, ?_⟩
        have h := hDG.2.2.2.2 0 a b ha.1
        simp only [Int.zero_emod, ↓reduceIte, ha.2, hb.2, zero_mul, mul_zero, add_zero] at h
        exact h
      one_mem' := ⟨hDG.1, hd1⟩
      add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨zero_mem _, map_zero _⟩
      neg_mem' := fun ha => ⟨neg_mem ha.1, by rw [map_neg, ha.2, neg_zero]⟩ }
  let r : Z0 → Z0 → Prop := fun a b => ∃ y : A, y ∈ gr (-1) ∧ d y = (a : A) - (b : A)
  let c : RingCon Z0 :=
    { r := r
      iseqv :=
        { refl := fun a => ⟨0, zero_mem _, by simp⟩
          symm := fun {a b} ⟨y, hy, hdy⟩ => ⟨-y, neg_mem hy, by rw [map_neg, hdy]; abel⟩
          trans := fun {a b e} ⟨y1, hy1, hdy1⟩ ⟨y2, hy2, hdy2⟩ =>
            ⟨y1 + y2, add_mem hy1 hy2, by rw [map_add, hdy1, hdy2]; abel⟩ }
      add' := fun {a1 b1 a2 b2} ⟨y1, hy1, hdy1⟩ ⟨y2, hy2, hdy2⟩ =>
        ⟨y1 + y2, add_mem hy1 hy2, by
          show d (y1 + y2) = ((a1 : A) + (a2 : A)) - ((b1 : A) + (b2 : A))
          rw [map_add, hdy1, hdy2]; abel⟩
      mul' := fun {a1 b1 a2 b2} ⟨y1, hy1, hdy1⟩ ⟨y2, hy2, hdy2⟩ => by
        refine ⟨y1 * (a2 : A) + (b1 : A) * y2, ?_, ?_⟩
        · have h1 : y1 * (a2 : A) ∈ gr (-1) := by
            have := hDG.2.1 (-1) 0 y1 a2.1 hy1 a2.2.1
            simpa using this
          have h2 : (b1 : A) * y2 ∈ gr (-1) := by
            have := hDG.2.1 0 (-1) b1.1 y2 b1.2.1 hy2
            simpa using this
          exact add_mem h1 h2
        · have hL := hDG.2.2.2.2 (-1) y1 a2.1 hy1
          have hm1 : (-1 : ℤ) % 2 ≠ 0 := by decide
          simp only [hm1, ↓reduceIte, a2.2.2, mul_zero, neg_zero, add_zero] at hL
          have hR := hDG.2.2.2.2 0 b1.1 y2 b1.2.1
          simp only [Int.zero_emod, ↓reduceIte, b1.2.2, zero_mul, zero_add] at hR
          show d (y1 * a2.1 + b1.1 * y2) = a1.1 * a2.1 - b1.1 * b2.1
          rw [map_add, hL, hR, hdy1, hdy2, sub_mul, mul_sub]
          abel }
  refine ⟨htrunc_DG, hmorph, hqis, Z0, c.Quotient, inferInstance, c.mk', ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold truncLe0
    simp only [lt_irrefl, ↓reduceIte]
    rfl
  · intro x y hy
    have hdy_mem : d y ∈ Z0 := by
      have hgr : d y ∈ gr 0 := by
        have := hDG.2.2.2.1 (-1) y hy
        simpa using this
      exact ⟨hgr, hDG.2.2.1 y⟩
    refine ⟨⟨d y, hdy_mem⟩, rfl, ?_⟩
    apply c.eq.mpr
    exact ⟨y, hy, by show d y = (x.1 + d y) - x.1; abel⟩
  · intro x hx
    have hr : c x 0 := c.eq.mp (by simpa [map_zero] using hx)
    rcases hr with ⟨y, hy, hdy⟩
    exact ⟨y, hy, by simpa using hdy⟩
  · intro h
    rcases c.mk'_surjective h with ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · intro n hn
    constructor
    · intro x hx hdx
      by_cases hlt : n < 0
      · rcases hAc n hn x (truncLe0_le_gr A gr d n x hx) hdx with ⟨y, hy, hdy⟩
        refine ⟨y, ?_, hdy⟩
        unfold truncLe0
        have hlt1 : n - 1 < 0 := by omega
        simp only [hlt1, ↓reduceIte]
        exact hy
      · have hx0 : x = 0 := by
          unfold truncLe0 at hx
          simp only [hlt, hn, ↓reduceIte, AddSubgroup.mem_bot] at hx
          exact hx
        exact ⟨0, zero_mem _, by rw [map_zero, hx0]⟩
    · intro x hx _
      unfold concDeg0 at hx
      simp only [hn, ↓reduceIte, AddSubgroup.mem_bot] at hx
      exact ⟨0, zero_mem _, by simp [hx]⟩

/-! ### Part 2: Necessity of Tilting (Dual Numbers `ℤ[ε]/(ε²)`) -/

private structure DualZ where
  a : ℤ
  b : ℤ
  deriving DecidableEq

private instance : Ring DualZ where
  add x y := ⟨x.a + y.a, x.b + y.b⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.a, -x.b⟩
  mul x y := ⟨x.a * y.a, x.a * y.b + x.b * y.a⟩
  one := ⟨1, 0⟩
  add_assoc x y z := by
    cases x with | mk a1 b1 =>
    cases y with | mk a2 b2 =>
    cases z with | mk a3 b3 =>
    change DualZ.mk ((a1 + a2) + a3) ((b1 + b2) + b3) = DualZ.mk (a1 + (a2 + a3)) (b1 + (b2 + b3))
    congr 1 <;> ring
  zero_add x := by
    cases x with | mk a b =>
    change DualZ.mk (0 + a) (0 + b) = DualZ.mk a b
    simp
  add_zero x := by
    cases x with | mk a b =>
    change DualZ.mk (a + 0) (b + 0) = DualZ.mk a b
    simp
  add_comm x y := by
    cases x with | mk a1 b1 =>
    cases y with | mk a2 b2 =>
    change DualZ.mk (a1 + a2) (b1 + b2) = DualZ.mk (a2 + a1) (b2 + b1)
    congr 1 <;> ring
  neg_add_cancel x := by
    cases x with
    | mk a b =>
      change DualZ.mk (-a + a) (-b + b) = DualZ.mk 0 0
      simp
  mul_assoc x y z := by
    cases x with | mk a1 b1 =>
    cases y with | mk a2 b2 =>
    cases z with | mk a3 b3 =>
    change DualZ.mk ((a1 * a2) * a3) ((a1 * a2) * b3 + (a1 * b2 + b1 * a2) * a3) =
      DualZ.mk (a1 * (a2 * a3)) (a1 * (a2 * b3 + b2 * a3) + b1 * (a2 * a3))
    congr 1 <;> ring
  one_mul x := by
    cases x with | mk a b =>
    change DualZ.mk (1 * a) (1 * b + 0 * a) = DualZ.mk a b
    simp
  mul_one x := by
    cases x with | mk a b =>
    change DualZ.mk (a * 1) (a * 0 + b * 1) = DualZ.mk a b
    simp
  left_distrib x y z := by
    cases x with | mk a1 b1 =>
    cases y with | mk a2 b2 =>
    cases z with | mk a3 b3 =>
    change DualZ.mk (a1 * (a2 + a3)) (a1 * (b2 + b3) + b1 * (a2 + a3)) =
      DualZ.mk (a1 * a2 + a1 * a3) ((a1 * b2 + b1 * a2) + (a1 * b3 + b1 * a3))
    congr 1 <;> ring
  right_distrib x y z := by
    cases x with | mk a1 b1 =>
    cases y with | mk a2 b2 =>
    cases z with | mk a3 b3 =>
    change DualZ.mk ((a1 + a2) * a3) ((a1 + a2) * b3 + (b1 + b2) * a3) =
      DualZ.mk (a1 * a3 + a2 * a3) ((a1 * b3 + b1 * a3) + (a2 * b3 + b2 * a3))
    congr 1 <;> ring
  zero_mul x := by
    cases x with | mk a b =>
    change DualZ.mk (0 * a) (0 * b + 0 * a) = DualZ.mk 0 0
    simp
  mul_zero x := by
    cases x with | mk a b =>
    change DualZ.mk (a * 0) (a * 0 + b * 0) = DualZ.mk 0 0
    simp
  nsmul := fun n x => ⟨(n : ℤ) * x.a, (n : ℤ) * x.b⟩
  nsmul_zero x := by
    cases x with | mk a b =>
    change DualZ.mk ((0 : ℤ) * a) ((0 : ℤ) * b) = DualZ.mk 0 0
    simp
  nsmul_succ n x := by
    cases x with | mk a b =>
    change DualZ.mk (((n + 1 : ℕ) : ℤ) * a) (((n + 1 : ℕ) : ℤ) * b) =
      DualZ.mk ((n : ℤ) * a + a) ((n : ℤ) * b + b)
    congr 1 <;> push_cast <;> ring
  zsmul := fun n x => ⟨n * x.a, n * x.b⟩
  zsmul_zero' x := by
    cases x with | mk a b =>
    change DualZ.mk (0 * a) (0 * b) = DualZ.mk 0 0
    simp
  zsmul_succ' n x := by
    cases x with | mk a b =>
    change DualZ.mk ((Int.ofNat n.succ) * a) ((Int.ofNat n.succ) * b) =
      DualZ.mk ((Int.ofNat n) * a + a) ((Int.ofNat n) * b + b)
    congr 1 <;> simp only [Int.ofNat_eq_natCast, Nat.succ_eq_add_one] <;> push_cast <;> ring
  zsmul_neg' n x := by
    cases x with | mk a b =>
    change DualZ.mk ((Int.negSucc n) * a) ((Int.negSucc n) * b) =
      DualZ.mk (-((Int.ofNat n.succ) * a)) (-((Int.ofNat n.succ) * b))
    congr 1 <;> rw [Int.negSucc_eq] <;> simp only [Int.ofNat_eq_natCast, Nat.succ_eq_add_one] <;> push_cast <;> ring

private def dualGr (n : ℤ) : AddSubgroup DualZ :=
  if n = 0 then
    { carrier := { x | x.b = 0 }
      zero_mem' := rfl
      add_mem' := fun hx hy => by show _ + _ = 0; rw [hx, hy, add_zero]
      neg_mem' := fun hx => by show -_ = 0; rw [hx, neg_zero] }
  else if n = 1 then
    { carrier := { x | x.a = 0 }
      zero_mem' := rfl
      add_mem' := fun hx hy => by show _ + _ = 0; rw [hx, hy, add_zero]
      neg_mem' := fun hx => by show -_ = 0; rw [hx, neg_zero] }
  else ⊥

private lemma part2 :
    ∃ (A : Type) (_ : Ring A) (gr : ℤ → AddSubgroup A) (d : A →+ A),
      IsDGAlgebra A gr d ∧
      ¬ IsSubAcyclicAt A gr d 1 ∧
      ∀ (H0 : Type) [Ring H0] (φ : A →+* H0),
        IsDGMorphism A H0 gr d (concDeg0 H0) 0 φ →
        ¬ IsCohomIsoAt A H0 gr d (concDeg0 H0) 0 φ 1 := by
  refine ⟨DualZ, inferInstance, dualGr, 0, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, fun _ => rfl, fun _ _ _ => zero_mem _, fun _ _ _ _ => by simp⟩
    · unfold dualGr; simp only [↓reduceIte]; rfl
    · intro m n x y hx hy
      by_cases hm0 : m = 0
      · subst hm0
        unfold dualGr at hx
        simp only [↓reduceIte] at hx
        have hxb : x.b = 0 := hx
        by_cases hn0 : n = 0
        · subst hn0
          unfold dualGr at hy ⊢
          simp only [add_zero, ↓reduceIte] at hy ⊢
          show x.a * y.b + x.b * y.a = 0
          rw [hxb, hy]; simp
        · by_cases hn1 : n = 1
          · subst hn1
            unfold dualGr at hy ⊢
            simp only [zero_add, one_ne_zero, ↓reduceIte] at hy ⊢
            show x.a * y.a = 0
            rw [hy, mul_zero]
          · unfold dualGr at hy
            simp only [hn0, hn1, ↓reduceIte, AddSubgroup.mem_bot] at hy
            rw [hy, mul_zero]; exact zero_mem _
      · by_cases hm1 : m = 1
        · subst hm1
          unfold dualGr at hx
          simp only [one_ne_zero, ↓reduceIte] at hx
          have hxa : x.a = 0 := hx
          by_cases hn0 : n = 0
          · subst hn0
            unfold dualGr at hy ⊢
            simp only [add_zero, one_ne_zero, ↓reduceIte] at hy ⊢
            show x.a * y.a = 0
            rw [hxa, zero_mul]
          · by_cases hn1 : n = 1
            · subst hn1
              unfold dualGr at hy
              simp only [one_ne_zero, ↓reduceIte] at hy
              have hxy : x * y = 0 := by
                cases x with | mk xa xb =>
                cases y with | mk ya yb =>
                simp only at hxa hy
                subst hxa; subst hy
                change DualZ.mk (0 * 0) (0 * yb + xb * 0) = DualZ.mk 0 0
                simp
              rw [hxy]; exact zero_mem _
            · unfold dualGr at hy
              simp only [hn0, hn1, ↓reduceIte, AddSubgroup.mem_bot] at hy
              rw [hy, mul_zero]; exact zero_mem _
        · unfold dualGr at hx
          simp only [hm0, hm1, ↓reduceIte, AddSubgroup.mem_bot] at hx
          rw [hx, zero_mul]; exact zero_mem _
  · intro hAc
    have hε : (⟨0, 1⟩ : DualZ) ∈ dualGr 1 := by unfold dualGr; simp only [one_ne_zero, ↓reduceIte]; rfl
    rcases hAc ⟨0, 1⟩ hε rfl with ⟨y, _, hdy⟩
    have h0 : (0 : DualZ) = ⟨0, 1⟩ := hdy
    have : (0 : ℤ) = 1 := congrArg DualZ.b h0
    omega
  · intro H0 _ φ hmorph hqis
    have hε : (⟨0, 1⟩ : DualZ) ∈ dualGr 1 := by unfold dualGr; simp only [one_ne_zero, ↓reduceIte]; rfl
    have hφε : φ ⟨0, 1⟩ = 0 := by
      have h1 := hmorph.1 1 ⟨0, 1⟩ hε
      unfold concDeg0 at h1
      simp only [one_ne_zero, ↓reduceIte, AddSubgroup.mem_bot] at h1
      exact h1
    rcases hqis.1 ⟨0, 1⟩ hε rfl ⟨0, zero_mem _, by simp [hφε]⟩ with ⟨y, _, hdy⟩
    have h0 : (0 : DualZ) = ⟨0, 1⟩ := hdy
    have : (0 : ℤ) = 1 := congrArg DualZ.b h0
    omega

/-! ### Part 3: Frobenius Exactness of Cochain Complexes `Ch(R)` -/

private lemma part3 (R : Type) [CommRing R]
    (B C : ℤ → Type)
    [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (dB : ∀ n : ℤ, B n →ₗ[R] B (n + 1))
    (dC : ∀ n : ℤ, C n →ₗ[R] C (n + 1))
    (p : ∀ n : ℤ, B n →ₗ[R] C n)
    (σ : ∀ n : ℤ, C n →ₗ[R] B n)
    (hdB : ∀ n (x : B n), dB (n + 1) (dB n x) = 0)
    (hdC : ∀ n (x : C n), dC (n + 1) (dC n x) = 0)
    (hp : ∀ n (x : B n), p (n + 1) (dB n x) = dC n (p n x))
    (hσ : ∀ n (c : C n), p n (σ n c) = c)
    (hC : IsContractible R C dC) :
    (∀ n (c : C (n + 1)), dC (n + 1) c = 0 → ∃ u : C n, dC n u = c) ∧
    ∃ σ' : ∀ n : ℤ, C (n + 1) →ₗ[R] B (n + 1),
      (∀ n (c : C (n + 1)), p (n + 1) (σ' n c) = c) ∧
      (∀ n (c : C (n + 1)), dB (n + 1) (σ' n c) = σ' (n + 1) (dC (n + 1) c)) := by
  rcases hC with ⟨s, hs⟩
  refine ⟨fun n c hc => ⟨s n c, ?_⟩, ?_⟩
  · have h := hs n c
    rw [hc, map_zero, add_zero] at h
    exact h
  · let σ' : ∀ n : ℤ, C (n + 1) →ₗ[R] B (n + 1) := fun n =>
      ((dB n).comp ((σ n).comp (s n))) + ((σ (n + 1)).comp ((s (n + 1)).comp (dC (n + 1))))
    refine ⟨σ', fun n c => ?_, fun n c => ?_⟩
    · simp only [σ', LinearMap.add_apply, LinearMap.comp_apply, map_add, hp, hσ]
      exact hs n c
    · simp only [σ', LinearMap.add_apply, LinearMap.comp_apply, map_add, hdB, hdC, map_zero,
        zero_add, add_zero]

end OMA.S_mo_484138.Proof

theorem OMA.solution : type_of% @OMA.S_mo_484138.main :=
  ⟨OMA.S_mo_484138.Proof.part1,
   OMA.S_mo_484138.Proof.part2,
   OMA.S_mo_484138.Proof.part3⟩
