import OMAStatements.S_mo_103984
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

namespace OMA.S_mo_103984_Proof

open OMA.S_mo_103984

private lemma prodFin_eq_prod {A : Type} [CommGroup A] :
    ∀ (n : Nat) (f : Fin n → A), prodFin n f = ∏ i : Fin n, f i
  | 0, _ => rfl
  | n + 1, f => by
    simp only [prodFin, Fin.prod_univ_castSucc, prodFin_eq_prod n]

private lemma td_μ_one {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) : D.μ 1 = 1 := by
  have h := D.μ_mul D.one_mem D.one_mem
  rw [mul_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

private lemma td_μ_inv {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) {a : G} (ha : D.K a) : D.μ a⁻¹ = (D.μ a)⁻¹ := by
  have h := D.μ_mul ha (D.inv_mem ha)
  rw [mul_inv_cancel, td_μ_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private lemma td_act_eq {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) (g : G) (i j : Fin n)
    (h : D.K (D.T i * g * (D.T j)⁻¹)) : D.act g i = j := by
  apply D.coset_unique
  have h1 := D.act_spec g i
  have h2 := D.mul_mem (D.inv_mem h1) h
  have heq : (D.T i * g * (D.T (D.act g i))⁻¹)⁻¹ * (D.T i * g * (D.T j)⁻¹) =
      D.T (D.act g i) * (D.T j)⁻¹ := by
    simp [mul_assoc]
  rwa [heq] at h2

private lemma td_act_one {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) (i : Fin n) : D.act 1 i = i := by
  apply td_act_eq D 1 i i
  rw [mul_one, mul_inv_cancel]
  exact D.one_mem

private lemma td_act_mul {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) (g h : G) (i : Fin n) :
    D.act (g * h) i = D.act h (D.act g i) := by
  apply td_act_eq D (g * h) i (D.act h (D.act g i))
  have h1 := D.act_spec g i
  have h2 := D.act_spec h (D.act g i)
  have h3 := D.mul_mem h1 h2
  have heq : D.T i * g * (D.T (D.act g i))⁻¹ * (D.T (D.act g i) * h * (D.T (D.act h (D.act g i)))⁻¹) =
      D.T i * (g * h) * (D.T (D.act h (D.act g i)))⁻¹ := by
    simp [mul_assoc]
  rwa [heq] at h3

private lemma td_isMonomial {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) (g : G) : IsMonomialMat (inducedMonomial D g) := by
  refine ⟨fun i j hij => ?_, fun j => ⟨D.act g⁻¹ j, ?_⟩⟩
  · have h := congrArg (D.act g⁻¹) hij
    simp only [inducedMonomial] at h
    rw [← td_act_mul, ← td_act_mul, mul_inv_cancel, td_act_one, td_act_one] at h
    exact h
  · simp only [inducedMonomial]
    rw [← td_act_mul, inv_mul_cancel, td_act_one]

private lemma td_induced_one {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) : inducedMonomial D 1 = monomialOne := by
  simp only [inducedMonomial, monomialOne, MonomialMat.mk.injEq]
  refine ⟨funext (td_act_one D), funext fun i => ?_⟩
  simp only [cocycle, td_act_one, mul_one, mul_inv_cancel, td_μ_one]

private lemma td_induced_mul {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) (g h : G) :
    inducedMonomial D (g * h) = monomialMul (inducedMonomial D g) (inducedMonomial D h) := by
  simp only [inducedMonomial, monomialMul, MonomialMat.mk.injEq]
  refine ⟨funext (td_act_mul D g h), funext fun i => ?_⟩
  have heq : cocycle D i (g * h) = cocycle D i g * cocycle D (D.act g i) h := by
    simp only [cocycle, td_act_mul]
    simp [mul_assoc]
  rw [heq]
  exact D.μ_mul (D.act_spec g i) (D.act_spec h (D.act g i))

private lemma monomialDet_mul {A : Type} [CommGroup A] {n : Nat}
    (M N : MonomialMat A n) (hM : IsMonomialMat M) :
    monomialDet (monomialMul M N) = monomialDet M * monomialDet N := by
  simp only [monomialDet, monomialMul, prodFin_eq_prod, Finset.prod_mul_distrib]
  congr 1
  let e : Fin n ≃ Fin n := Equiv.ofBijective M.perm ⟨fun _ _ h => hM.1 _ _ h, hM.2⟩
  exact Fintype.prod_equiv e (fun i => N.diag (M.perm i)) N.diag (fun _ => rfl)

private lemma td_transfer_mul {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) (g h : G) :
    transfer D (g * h) = transfer D g * transfer D h := by
  change monomialDet (inducedMonomial D (g * h)) =
    monomialDet (inducedMonomial D g) * monomialDet (inducedMonomial D h)
  rw [td_induced_mul, monomialDet_mul _ _ (td_isMonomial D g)]

private lemma td_transfer_comm {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) (g h : G) :
    transfer D (g * h * g⁻¹ * h⁻¹) = 1 := by
  have hone : transfer D 1 = 1 := by
    change monomialDet (inducedMonomial D 1) = 1
    rw [td_induced_one]
    simp [monomialDet, monomialOne, prodFin_eq_prod]
  have hinv : ∀ x : G, transfer D x⁻¹ = (transfer D x)⁻¹ := fun x => by
    have := td_transfer_mul D x x⁻¹
    rw [mul_inv_cancel, hone] at this
    exact eq_inv_of_mul_eq_one_right this.symm
  rw [td_transfer_mul, td_transfer_mul, td_transfer_mul, hinv, hinv]
  rw [mul_comm (transfer D g) (transfer D h), mul_assoc (transfer D h) (transfer D g),
      mul_inv_cancel, mul_one, mul_inv_cancel]

private lemma conjugate_to_monomial {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D1 D2 : TransferData G A n) (x : G)
    (hK : ∀ k, D2.K k ↔ D1.K (x * k * x⁻¹))
    (hμ : ∀ k, D2.K k → D2.μ k = D1.μ (x * k * x⁻¹)) :
    ∃ M : MonomialMat A n, IsMonomialMat M ∧
      ∀ g, monomialMul M (inducedMonomial D1 g) = monomialMul (inducedMonomial D2 g) M := by
  have hp_ex : ∀ i : Fin n, ∃ j : Fin n, D1.K (x * D2.T i * (D1.T j)⁻¹) :=
    fun i => D1.coset_cover (x * D2.T i)
  choose p hp using hp_ex
  let M : MonomialMat A n :=
    { perm := p
      diag := fun i => D1.μ (x * D2.T i * (D1.T (p i))⁻¹) }
  have hM_bij : IsMonomialMat M := by
    refine ⟨fun i j hij => ?_, fun j => ?_⟩
    · apply D2.coset_unique
      rw [hK]
      have h1 := D1.mul_mem (hp i) (D1.inv_mem (hp j))
      have heq : x * D2.T i * (D1.T (p i))⁻¹ * (x * D2.T j * (D1.T (p j))⁻¹)⁻¹ =
          x * (D2.T i * (D2.T j)⁻¹) * x⁻¹ := by
        simp only [M] at hij
        rw [hij]
        simp [mul_assoc]
      rwa [heq] at h1
    · rcases D2.coset_cover (x⁻¹ * D1.T j) with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      symm
      apply D1.coset_unique
      have hi' : D1.K (x * (x⁻¹ * D1.T j * (D2.T i)⁻¹) * x⁻¹) := (hK _).1 hi
      have h1 := D1.mul_mem hi' (hp i)
      have heq : x * (x⁻¹ * D1.T j * (D2.T i)⁻¹) * x⁻¹ * (x * D2.T i * (D1.T (p i))⁻¹) =
          D1.T j * (D1.T (p i))⁻¹ := by
        simp [mul_assoc]
      rwa [heq] at h1
  refine ⟨M, hM_bij, fun g => ?_⟩
  have hperm : ∀ i : Fin n, D1.act g (p i) = p (D2.act g i) := by
    intro i
    apply td_act_eq D1 g (p i) (p (D2.act g i))
    have hc2 : D1.K (x * cocycle D2 i g * x⁻¹) := (hK _).1 (D2.act_spec g i)
    have h1 := D1.mul_mem (D1.inv_mem (hp i)) (D1.mul_mem hc2 (hp (D2.act g i)))
    have heq : (x * D2.T i * (D1.T (p i))⁻¹)⁻¹ *
          (x * cocycle D2 i g * x⁻¹ * (x * D2.T (D2.act g i) * (D1.T (p (D2.act g i)))⁻¹)) =
        D1.T (p i) * g * (D1.T (p (D2.act g i)))⁻¹ := by
      simp [cocycle, mul_assoc]
    rwa [heq] at h1
  simp only [monomialMul, inducedMonomial, M, MonomialMat.mk.injEq]
  refine ⟨funext hperm, funext fun i => ?_⟩
  simp only [cocycle]
  rw [hμ _ (D2.act_spec g i)]
  rw [← D1.μ_mul (hp i) (D1.act_spec g (p i)),
      ← D1.μ_mul ((hK _).1 (D2.act_spec g i)) (hp (D2.act g i))]
  congr 1
  rw [hperm i]
  simp [mul_assoc]

private lemma part1 (G A : Type) [Group G] [CommGroup A] (n : Nat) (D : TransferData G A n) :
    (∀ g, IsMonomialMat (inducedMonomial D g)) ∧
    inducedMonomial D 1 = monomialOne ∧
    (∀ g h, inducedMonomial D (g * h) = monomialMul (inducedMonomial D g) (inducedMonomial D h)) ∧
    (∀ M N : MonomialMat A n, IsMonomialMat M →
      monomialDet (monomialMul M N) = monomialDet M * monomialDet N) ∧
    (∀ g, monomialDet (inducedMonomial D g) = transfer D g) ∧
    (∀ g h, transfer D (g * h) = transfer D g * transfer D h) ∧
    (∀ g h, transfer D (g * h * g⁻¹ * h⁻¹) = 1) ∧
    (∀ D' : TransferData G A n,
      (∀ k, D.K k ↔ D'.K k) → (∀ k, D.K k → D.μ k = D'.μ k) →
      (∃ M : MonomialMat A n, IsMonomialMat M ∧
        ∀ g, monomialMul M (inducedMonomial D g) = monomialMul (inducedMonomial D' g) M) ∧
      (∀ g, transfer D g = transfer D' g)) := by
  refine ⟨td_isMonomial D, td_induced_one D, td_induced_mul D,
    fun M N hM => monomialDet_mul M N hM, fun _ => rfl, td_transfer_mul D, td_transfer_comm D,
    fun D' hK hμ => ?_⟩
  have hconj := conjugate_to_monomial D D' 1
    (fun k => by simp [hK k])
    (fun k hk => by simp [(hμ k ((hK k).2 hk)).symm])
  refine ⟨hconj, fun g => ?_⟩
  rcases hconj with ⟨M, hM, hMeq⟩
  have hdet := congrArg monomialDet (hMeq g)
  rw [monomialDet_mul M _ hM, monomialDet_mul _ M (td_isMonomial D' g)] at hdet
  rw [mul_comm (monomialDet (inducedMonomial D' g)) (monomialDet M)] at hdet
  exact mul_left_cancel hdet

private lemma core_iff {G A : Type} [Group G] [CommGroup A] {n : Nat}
    (D : TransferData G A n) (g : G) :
    inducedMonomial D g = monomialOne ↔ CoreGL D g := by
  constructor
  · intro h x
    rcases D.coset_cover x with ⟨i, hi⟩
    have hperm : D.act g i = i := congrFun (congrArg MonomialMat.perm h) i
    have hdiag : D.μ (cocycle D i g) = 1 := congrFun (congrArg MonomialMat.diag h) i
    have hcg : D.K (D.T i * g * (D.T i)⁻¹) := by
      have := D.act_spec g i; rwa [hperm] at this
    have hμg : D.μ (D.T i * g * (D.T i)⁻¹) = 1 := by
      simp only [cocycle, hperm] at hdiag; exact hdiag
    have heq : x * g * x⁻¹ = (x * (D.T i)⁻¹) * (D.T i * g * (D.T i)⁻¹) * (x * (D.T i)⁻¹)⁻¹ := by
      simp [mul_assoc]
    rw [heq]
    refine ⟨D.mul_mem (D.mul_mem hi hcg) (D.inv_mem hi), ?_⟩
    rw [D.μ_mul (D.mul_mem hi hcg) (D.inv_mem hi), D.μ_mul hi hcg, hμg, mul_one,
        td_μ_inv D hi, mul_inv_cancel]
  · intro hcore
    simp only [inducedMonomial, monomialOne, MonomialMat.mk.injEq]
    have hact : ∀ i : Fin n, D.act g i = i := fun i =>
      td_act_eq D g i i (hcore (D.T i)).1
    refine ⟨funext hact, funext fun i => ?_⟩
    simp only [cocycle, hact i]
    exact (hcore (D.T i)).2

private def z4TD : TransferData Z4 Z2 2 where
  K
    | .z0 => True
    | .z1 => False
    | .z2 => True
    | .z3 => False
  one_mem := trivial
  mul_mem := fun {a b} ha hb => by cases a <;> cases b <;> first | trivial | exact ha | exact hb
  inv_mem := fun {a} ha => by cases a <;> exact ha
  μ
    | .z0 => .e
    | .z1 => .e
    | .z2 => .t
    | .z3 => .e
  μ_mul := fun {a b} ha hb => by cases a <;> cases b <;> first | rfl | exact False.elim ha | exact False.elim hb
  T
    | ⟨0, _⟩ => .z0
    | ⟨1, _⟩ => .z1
  act g i :=
    match g, i with
    | .z0, i => i
    | .z2, i => i
    | .z1, ⟨0, _⟩ => ⟨1, by omega⟩
    | .z1, ⟨1, _⟩ => ⟨0, by omega⟩
    | .z3, ⟨0, _⟩ => ⟨1, by omega⟩
    | .z3, ⟨1, _⟩ => ⟨0, by omega⟩
  act_spec g i := by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => cases g <;> trivial
    | 1 => cases g <;> trivial
  coset_unique i j h := by
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => cases h
    | 1, 0 => cases h
    | 1, 1 => rfl
  coset_cover g := by
    cases g
    · exact ⟨⟨0, by omega⟩, trivial⟩
    · exact ⟨⟨1, by omega⟩, trivial⟩
    · exact ⟨⟨0, by omega⟩, trivial⟩
    · exact ⟨⟨1, by omega⟩, trivial⟩

private lemma part2 :
    (∀ (G A : Type) [Group G] [CommGroup A] (n : Nat) (D : TransferData G A n) (g : G),
      (inducedMonomial D g = monomialOne ↔ CoreGL D g) ∧
      (CoreGL D g → transfer D g = 1)) ∧
    (∃ (D : TransferData Z4 Z2 2) (g : Z4),
      transfer D g = 1 ∧ ¬ CoreGL D g) := by
  refine ⟨fun _ _ _ _ _ D g => ⟨core_iff D g, fun hc => ?_⟩, ⟨z4TD, .z2, rfl, ?_⟩⟩
  · change monomialDet (inducedMonomial D g) = 1
    rw [(core_iff D g).2 hc]
    simp [monomialDet, monomialOne, prodFin_eq_prod]
  · intro hc
    have h := (hc .z0).2
    cases h

private def v4TD1 : TransferData V4 Z2 2 where
  K
    | .e => True
    | .a => True
    | .b => False
    | .ab => False
  one_mem := trivial
  mul_mem := fun {x y} hx hy => by cases x <;> cases y <;> first | trivial | cases hx | cases hy
  inv_mem := fun {x} hx => by cases x <;> exact hx
  μ
    | .e => .e
    | .a => .t
    | .b => .e
    | .ab => .e
  μ_mul := fun {x y} hx hy => by cases x <;> cases y <;> first | rfl | exact False.elim hx | exact False.elim hy
  T
    | ⟨0, _⟩ => .e
    | ⟨1, _⟩ => .b
  act g i :=
    match g, i with
    | .e, i => i
    | .a, i => i
    | .b, ⟨0, _⟩ => ⟨1, by omega⟩
    | .b, ⟨1, _⟩ => ⟨0, by omega⟩
    | .ab, ⟨0, _⟩ => ⟨1, by omega⟩
    | .ab, ⟨1, _⟩ => ⟨0, by omega⟩
  act_spec g i := by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => cases g <;> trivial
    | 1 => cases g <;> trivial
  coset_unique i j h := by
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => cases h
    | 1, 0 => cases h
    | 1, 1 => rfl
  coset_cover g := by
    cases g
    · exact ⟨⟨0, by omega⟩, trivial⟩
    · exact ⟨⟨0, by omega⟩, trivial⟩
    · exact ⟨⟨1, by omega⟩, trivial⟩
    · exact ⟨⟨1, by omega⟩, trivial⟩

private def v4TD2 : TransferData V4 Z2 2 where
  K
    | .e => True
    | .a => False
    | .b => True
    | .ab => False
  one_mem := trivial
  mul_mem := fun {x y} hx hy => by cases x <;> cases y <;> first | trivial | cases hx | cases hy
  inv_mem := fun {x} hx => by cases x <;> exact hx
  μ
    | .e => .e
    | .a => .e
    | .b => .t
    | .ab => .e
  μ_mul := fun {x y} hx hy => by cases x <;> cases y <;> first | rfl | exact False.elim hx | exact False.elim hy
  T
    | ⟨0, _⟩ => .e
    | ⟨1, _⟩ => .a
  act g i :=
    match g, i with
    | .e, i => i
    | .b, i => i
    | .a, ⟨0, _⟩ => ⟨1, by omega⟩
    | .a, ⟨1, _⟩ => ⟨0, by omega⟩
    | .ab, ⟨0, _⟩ => ⟨1, by omega⟩
    | .ab, ⟨1, _⟩ => ⟨0, by omega⟩
  act_spec g i := by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => cases g <;> trivial
    | 1 => cases g <;> trivial
  coset_unique i j h := by
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => cases h
    | 1, 0 => cases h
    | 1, 1 => rfl
  coset_cover g := by
    cases g
    · exact ⟨⟨0, by omega⟩, trivial⟩
    · exact ⟨⟨1, by omega⟩, trivial⟩
    · exact ⟨⟨0, by omega⟩, trivial⟩
    · exact ⟨⟨1, by omega⟩, trivial⟩

private lemma f2z2Mul_comm (x y : Bool × Bool) : f2z2Mul x y = f2z2Mul y x := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

private lemma f2z2Mul_assoc (x y z : Bool × Bool) :
    f2z2Mul (f2z2Mul x y) z = f2z2Mul x (f2z2Mul y z) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl

private lemma f2z2Add_assoc (x y z : Bool × Bool) :
    f2z2Add (f2z2Add x y) z = f2z2Add x (f2z2Add y z) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl

private lemma f2z2Add_comm (x y : Bool × Bool) : f2z2Add x y = f2z2Add y x := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

private lemma f2z2Mul_add (x y z : Bool × Bool) :
    f2z2Mul x (f2z2Add y z) = f2z2Add (f2z2Mul x y) (f2z2Mul x z) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
  cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases z1 <;> cases z2 <;> rfl

private lemma f2z2Add_mul (x y z : Bool × Bool) :
    f2z2Mul (f2z2Add x y) z = f2z2Add (f2z2Mul x z) (f2z2Mul y z) := by
  rw [f2z2Mul_comm, f2z2Mul_add, f2z2Mul_comm z x, f2z2Mul_comm z y]

private lemma mat2Mul_assoc (A B C : Mat2) :
    mat2Mul (mat2Mul A B) C = mat2Mul A (mat2Mul B C) := by
  funext i j
  simp only [mat2Mul, f2z2Add_mul, f2z2Mul_add, f2z2Mul_assoc]
  rw [f2z2Add_assoc, f2z2Add_assoc]
  congr 1
  rw [← f2z2Add_assoc, f2z2Add_comm (f2z2Mul _ _), f2z2Add_assoc]

private lemma mat2Mul_one_right (A : Mat2) : mat2Mul A mat2One = A := by
  funext i j
  rcases j with ⟨j, hj⟩
  match j with
  | 0 =>
    simp only [mat2Mul, mat2One, f2z2One, f2z2Zero]
    rcases A i ⟨0, by omega⟩ with ⟨a1, a2⟩
    rcases A i ⟨1, by omega⟩ with ⟨b1, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  | 1 =>
    simp only [mat2Mul, mat2One, f2z2One, f2z2Zero]
    rcases A i ⟨0, by omega⟩ with ⟨a1, a2⟩
    rcases A i ⟨1, by omega⟩ with ⟨b1, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private lemma part3 :
    ∃ (D1 D2 : TransferData V4 Z2 2),
      (∀ g, transfer D1 g = transfer D2 g) ∧
      (¬ ∃ P Q : Mat2, mat2Mul P Q = mat2One ∧ mat2Mul Q P = mat2One ∧
        ∀ g, mat2Mul P (monomialToMat2 (inducedMonomial D1 g)) =
             mat2Mul (monomialToMat2 (inducedMonomial D2 g)) P) := by
  refine ⟨v4TD1, v4TD2, fun g => by cases g <;> rfl, ?_⟩
  rintro ⟨P, Q, hPQ, _, hconj⟩
  have ha := hconj .a
  have hm1a : monomialToMat2 (inducedMonomial v4TD1 .a) =
      fun i j => if i = j then (false, true) else f2z2Zero := by
    funext i j
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl
  have hcomm : mat2Mul P (monomialToMat2 (inducedMonomial v4TD1 .a)) =
      mat2Mul (monomialToMat2 (inducedMonomial v4TD1 .a)) P := by
    rw [hm1a]
    funext i j
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 =>
      simp only [mat2Mul, f2z2Zero]
      rcases P ⟨0, by omega⟩ ⟨0, by omega⟩ with ⟨a1, a2⟩
      rcases P ⟨0, by omega⟩ ⟨1, by omega⟩ with ⟨b1, b2⟩
      rcases P ⟨1, by omega⟩ ⟨0, by omega⟩ with ⟨c1, c2⟩
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    | 0, 1 =>
      simp only [mat2Mul, f2z2Zero]
      rcases P ⟨0, by omega⟩ ⟨0, by omega⟩ with ⟨a1, a2⟩
      rcases P ⟨0, by omega⟩ ⟨1, by omega⟩ with ⟨b1, b2⟩
      rcases P ⟨1, by omega⟩ ⟨1, by omega⟩ with ⟨c1, c2⟩
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    | 1, 0 =>
      simp only [mat2Mul, f2z2Zero]
      rcases P ⟨0, by omega⟩ ⟨0, by omega⟩ with ⟨a1, a2⟩
      rcases P ⟨1, by omega⟩ ⟨0, by omega⟩ with ⟨b1, b2⟩
      rcases P ⟨1, by omega⟩ ⟨1, by omega⟩ with ⟨c1, c2⟩
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
    | 1, 1 =>
      simp only [mat2Mul, f2z2Zero]
      rcases P ⟨0, by omega⟩ ⟨1, by omega⟩ with ⟨a1, a2⟩
      rcases P ⟨1, by omega⟩ ⟨0, by omega⟩ with ⟨b1, b2⟩
      rcases P ⟨1, by omega⟩ ⟨1, by omega⟩ with ⟨c1, c2⟩
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  rw [hcomm] at ha
  have heq := congrArg (fun M => mat2Mul M Q) ha
  rw [mat2Mul_assoc, mat2Mul_assoc, hPQ, mat2Mul_one_right, mat2Mul_one_right] at heq
  have h00 := congrFun (congrFun heq ⟨0, by omega⟩) ⟨0, by omega⟩
  cases h00

private lemma part4 (G A : Type) [Group G] [CommGroup A] (n : Nat)
    (D1 D2 : TransferData G A n) :
    (∃ M : MonomialMat A n, IsMonomialMat M ∧
      ∀ g, monomialMul M (inducedMonomial D1 g) = monomialMul (inducedMonomial D2 g) M) ↔
    (∃ x : G, (∀ k, D2.K k ↔ D1.K (x * k * x⁻¹)) ∧
      (∀ k, D2.K k → D2.μ k = D1.μ (x * k * x⁻¹))) := by
  constructor
  · rintro ⟨M, hM, hMeq⟩
    rcases D2.coset_cover 1 with ⟨i0, hi0⟩
    rw [one_mul] at hi0
    have hTi0 : D2.K (D2.T i0) := by
      have := D2.inv_mem hi0; rwa [inv_inv] at this
    refine ⟨D1.T (M.perm i0), ?_, ?_⟩
    · intro k
      have hperm_k : D1.act k (M.perm i0) = M.perm (D2.act k i0) :=
        congrFun (congrArg MonomialMat.perm (hMeq k)) i0
      have h2 : D2.K k ↔ D2.act k i0 = i0 := by
        constructor
        · intro hk
          apply td_act_eq D2 k i0 i0
          exact D2.mul_mem (D2.mul_mem hTi0 hk) hi0
        · intro hact
          have hspec := D2.act_spec k i0
          rw [hact] at hspec
          have h := D2.mul_mem (D2.mul_mem hi0 hspec) hTi0
          have heq : (D2.T i0)⁻¹ * (D2.T i0 * k * (D2.T i0)⁻¹) * D2.T i0 = k := by
            simp [mul_assoc]
          rwa [heq] at h
      have h1 : D1.K (D1.T (M.perm i0) * k * (D1.T (M.perm i0))⁻¹) ↔
          D1.act k (M.perm i0) = M.perm i0 := by
        constructor
        · intro hk; exact td_act_eq D1 k (M.perm i0) (M.perm i0) hk
        · intro hact; have := D1.act_spec k (M.perm i0); rwa [hact] at this
      rw [h2, h1, hperm_k]
      exact ⟨fun h => by rw [h], fun h => hM.1 _ _ h⟩
    · intro k hk
      have hact2 : D2.act k i0 = i0 :=
        td_act_eq D2 k i0 i0 (D2.mul_mem (D2.mul_mem hTi0 hk) hi0)
      have hact1 : D1.act k (M.perm i0) = M.perm i0 := by
        have := congrFun (congrArg MonomialMat.perm (hMeq k)) i0
        simp only [monomialMul, inducedMonomial] at this
        rwa [hact2] at this
      have hdiag := congrFun (congrArg MonomialMat.diag (hMeq k)) i0
      simp only [monomialMul, inducedMonomial, cocycle, hact1, hact2] at hdiag
      rw [mul_comm (D2.μ (D2.T i0 * k * (D2.T i0)⁻¹)) (M.diag i0)] at hdiag
      have hμeq := mul_left_cancel hdiag
      rw [D2.μ_mul (D2.mul_mem hTi0 hk) hi0, D2.μ_mul hTi0 hk, td_μ_inv D2 hTi0,
          mul_comm (D2.μ (D2.T i0)) (D2.μ k), mul_inv_cancel_right] at hμeq
      exact hμeq.symm
  · rintro ⟨x, hK, hμ⟩
    exact conjugate_to_monomial D1 D2 x hK hμ

end OMA.S_mo_103984_Proof

theorem OMA.solution : type_of% @OMA.S_mo_103984.main :=
  ⟨OMA.S_mo_103984_Proof.part1,
   OMA.S_mo_103984_Proof.part2,
   OMA.S_mo_103984_Proof.part3,
   OMA.S_mo_103984_Proof.part4⟩
