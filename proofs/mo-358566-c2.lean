import OMAStatements.S_mo_358566_c2
import Mathlib

noncomputable section


namespace KMPf
open OMA.S_mo_358566_c2 CartanMatrix

section inner
variable (K A : Type) [Field K] [Ring A] [Algebra K A]

lemma mem_der {D : Module.End K A} : D ∈ Der K A ↔ ∀ x y, D (x * y) = D x * y + x * D y := Iff.rfl

/-- The inner derivation `x ↦ a x - x a`. -/
def inn (a : A) : Der K A :=
  ⟨LinearMap.mulLeft K a - LinearMap.mulRight K a, fun x y => by
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]; noncomm_ring⟩

lemma inn_apply (a x : A) : (inn K A a).1 x = a * x - x * a := rfl

lemma der_ext {D E : Der K A} (h : ∀ x, D.1 x = E.1 x) : D = E := Subtype.ext (LinearMap.ext h)

/-- Inner derivations form an ideal. -/
def innIdeal : LieIdeal K (Der K A) where
  carrier := Set.range (inn K A)
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, der_ext K A fun x => by
      change _ = (inn K A a).1 x + (inn K A b).1 x
      simp only [inn_apply]; noncomm_ring⟩
  zero_mem' := ⟨0, der_ext K A fun x => by rw [inn_apply]; simp⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    exact ⟨c • a, der_ext K A fun x => by
      change _ = c • (inn K A a).1 x
      simp only [inn_apply, smul_sub, smul_mul_assoc, mul_smul_comm]⟩
  lie_mem := by
    rintro D _ ⟨a, rfl⟩
    refine ⟨D.1 a, der_ext K A fun x => ?_⟩
    change _ = D.1 ((inn K A a).1 x) - (inn K A a).1 (D.1 x)
    have hD : ∀ x y, D.1 (x * y) = D.1 x * y + x * D.1 y := D.2
    simp only [inn_apply, map_sub, hD]; noncomm_ring

lemma all_inner (hA : ∃ a b : A, a * b ≠ b * a) (hs : LieAlgebra.IsSimple K (Der K A))
    (D) (hD : D ∈ Der K A) : ∃ a : A, ∀ x, D x = a * x - x * a := by
  obtain ⟨a, b, hab⟩ := hA
  rcases hs.eq_bot_or_eq_top (innIdeal K A) with h | h
  · exfalso
    have h1 : inn K A a ∈ innIdeal K A := ⟨a, rfl⟩
    rw [h, LieSubmodule.mem_bot] at h1
    have h2 := congrArg (fun E : Der K A => E.1 b) h1
    exact hab (sub_eq_zero.mp h2)
  · have h1 : (⟨D, hD⟩ : Der K A) ∈ innIdeal K A := by rw [h]; trivial
    obtain ⟨a, ha⟩ := h1
    exact ⟨a, fun x => by rw [← inn_apply K A, ha]⟩

end inner

variable (K : Type) [Field K]

abbrev M2 := Matrix (Fin 2) (Fin 2) K
abbrev Fr := FreeLieAlgebra K (Generators (Fin 1))
abbrev I1 : LieIdeal K (Fr K) := Relations.toIdeal K (CartanMatrix.A 1)
abbrev L1 := Fr K ⧸ I1 K

/-- The quotient map as a Lie algebra homomorphism. -/
def qm : Fr K →ₗ⁅K⁆ L1 K :=
  { (LieSubmodule.Quotient.mk' (I1 K) : Fr K →ₗ[K] L1 K) with
    map_lie' := fun {x y} => rfl }

lemma qm_surj : Function.Surjective (qm K) := Quot.mk_surjective

lemma qm_zero {x : Fr K} : qm K x = 0 ↔ x ∈ I1 K := LieSubmodule.Quotient.mk_eq_zero'

def gH : Fr K := FreeLieAlgebra.of K (Generators.H 0)
def gE : Fr K := FreeLieAlgebra.of K (Generators.E 0)
def gF : Fr K := FreeLieAlgebra.of K (Generators.F 0)

lemma rel_mem {x : Fr K} (h : x ∈ Relations.toSet K (CartanMatrix.A 1)) : qm K x = 0 :=
  (qm_zero K).mpr (LieSubmodule.subset_lieSpan h)

lemma relEF : ⁅qm K (gE K), qm K (gF K)⁆ = qm K (gH K) := by
  have h := rel_mem K (x := ⁅gE K, gF K⁆ - gH K)
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(0, 0), by simp [Relations.EF, gE, gF, gH]⟩)))))
  rw [map_sub, LieHom.map_lie] at h
  exact sub_eq_zero.mp h

lemma relHE : ⁅qm K (gH K), qm K (gE K)⁆ = (2 : K) • qm K (gE K) := by
  have h := rel_mem K (x := ⁅gH K, gE K⁆ - (2 : K) • gE K)
    (Or.inl (Or.inl (Or.inl (Or.inr ⟨(0, 0), by
      simp [Relations.HE, gE, gH, CartanMatrix.A, ofNat_smul_eq_nsmul]⟩))))
  rw [map_sub, LieHom.map_lie, map_smul] at h
  exact sub_eq_zero.mp h

lemma relHF : ⁅qm K (gH K), qm K (gF K)⁆ = -((2 : K) • qm K (gF K)) := by
  have h := rel_mem K (x := ⁅gH K, gF K⁆ + (2 : K) • gF K)
    (Or.inl (Or.inl (Or.inr ⟨(0, 0), by
      simp [Relations.HF, gF, gH, CartanMatrix.A, ofNat_smul_eq_nsmul]⟩)))
  rw [map_add, LieHom.map_lie, map_smul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The span of the three generators is a Lie subalgebra. -/
def S3 : LieSubalgebra K (L1 K) where
  carrier := {x | ∃ a b c : K, x = a • qm K (gH K) + b • qm K (gE K) + c • qm K (gF K)}
  add_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    exact ⟨a + a', b + b', c + c', by module⟩
  zero_mem' := ⟨0, 0, 0, by simp⟩
  smul_mem' := by
    rintro t _ ⟨a, b, c, rfl⟩
    exact ⟨t * a, t * b, t * c, by module⟩
  lie_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    have h1 : ⁅qm K (gE K), qm K (gH K)⁆ = -((2 : K) • qm K (gE K)) := by rw [← relHE, lie_skew]
    have h2 : ⁅qm K (gF K), qm K (gH K)⁆ = (2 : K) • qm K (gF K) := by
      rw [← lie_skew, relHF, neg_neg]
    have h3 : ⁅qm K (gF K), qm K (gE K)⁆ = -qm K (gH K) := by rw [← relEF, lie_skew]
    refine ⟨b * c' - c * b', 2 * (a * b' - b * a'), 2 * (c * a' - a * c'), ?_⟩
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h1, h2, h3, relEF, relHE, relHF]
    module

lemma span3 (x : L1 K) : ∃ a b c : K, x = a • qm K (gH K) + b • qm K (gE K) + c • qm K (gF K) := by
  have hg : ∀ g : Generators (Fin 1), qm K (FreeLieAlgebra.of K g) ∈ S3 K := by
    rintro (i | i | i) <;> obtain rfl := Subsingleton.elim i 0
    · exact ⟨1, 0, 0, by simp [gH]⟩
    · exact ⟨0, 1, 0, by simp [gE]⟩
    · exact ⟨0, 0, 1, by simp [gF]⟩
  let f : Fr K →ₗ⁅K⁆ S3 K := FreeLieAlgebra.lift K fun g => ⟨_, hg g⟩
  have hf : (S3 K).incl.comp f = qm K := by
    apply FreeLieAlgebra.hom_ext
    intro g
    simp [f]
  obtain ⟨y, rfl⟩ := qm_surj K x
  have h : qm K y = (f y).1 := by rw [← hf]; rfl
  rw [h]
  exact (f y).2

/-- Inner derivations of the matrix algebra. -/
abbrev im (a : M2 K) : Der K (M2 K) := inn K (M2 K) a

/-- The images of the generators. -/
def img : Generators (Fin 1) → Der K (M2 K)
  | .H _ => im K !![1, 0; 0, -1]
  | .E _ => im K !![0, 1; 0, 0]
  | .F _ => im K !![0, 0; 1, 0]

lemma inn_lie (a b : M2 K) : ⁅im K a, im K b⁆ = im K (a * b - b * a) := by
  refine der_ext K _ fun x => ?_
  change (im K a).1 ((im K b).1 x) - (im K b).1 ((im K a).1 x) = _
  simp only [inn_apply]; noncomm_ring

lemma inn_lin (s t : K) (a b : M2 K) : s • im K a + t • im K b = im K (s • a + t • b) := by
  refine der_ext K _ fun x => ?_
  change s • (im K a).1 x + t • (im K b).1 x = _
  simp only [inn_apply, smul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; abel

def fm : Fr K →ₗ⁅K⁆ Der K (M2 K) := FreeLieAlgebra.lift K (img K)

lemma fm_of (g) : fm K (FreeLieAlgebra.of K g) = img K g := FreeLieAlgebra.lift_of_apply _ _

lemma fm_ker : I1 K ≤ (fm K).ker := by
  have hEF : ⁅im K !![0, 1; 0, 0], im K !![(0 : K), 0; 1, 0]⁆ = im K !![1, 0; 0, -1] := by
    rw [inn_lie]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hHE : ⁅im K !![1, 0; 0, -1], im K !![(0 : K), 1; 0, 0]⁆
      = (2 : K) • im K !![0, 1; 0, 0] := by
    have := inn_lin K 2 0 !![0, 1; 0, 0] 0
    rw [zero_smul, add_zero] at this
    rw [inn_lie, this]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hHF : ⁅im K !![1, 0; 0, -1], im K !![(0 : K), 0; 1, 0]⁆
      = (-2 : K) • im K !![0, 0; 1, 0] := by
    have := inn_lin K (-2) 0 !![0, 0; 1, 0] 0
    rw [zero_smul, add_zero] at this
    rw [inn_lie, this]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  refine LieSubmodule.lieSpan_le.mpr ?_
  rintro x ((((( ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) |
    ⟨⟨i, j⟩, rfl⟩) <;> obtain rfl := Subsingleton.elim i 0 <;> obtain rfl := Subsingleton.elim j 0 <;>
    rw [SetLike.mem_coe, LieHom.mem_ker]
  · simp [Relations.HH]
  · simp [Relations.EF, fm_of, img, hEF]
  · simp [Relations.HE, fm_of, img, hHE, CartanMatrix.A, ofNat_smul_eq_nsmul]
  · simp [Relations.HF, fm_of, img, hHF, CartanMatrix.A, ofNat_smul_eq_nsmul]
  · simp [Relations.adE, CartanMatrix.A]
  · simp [Relations.adF, CartanMatrix.A]

/-- The induced map from the Serre presentation. -/
def gm : L1 K →ₗ⁅K⁆ Der K (M2 K) :=
  { Submodule.liftQ (I1 K).toSubmodule (fm K : Fr K →ₗ[K] Der K (M2 K)) (fm_ker K) with
    map_lie' := by
      intro x y
      obtain ⟨x, rfl⟩ := qm_surj K x
      obtain ⟨y, rfl⟩ := qm_surj K y
      rw [← LieHom.map_lie]
      exact LieHom.map_lie (fm K) x y }

lemma gm_qm (x) : gm K (qm K x) = fm K x := rfl

lemma gm_comb (a b c : K) : gm K (a • qm K (gH K) + b • qm K (gE K) + c • qm K (gF K))
    = im K !![a, b; c, -a] := by
  simp only [map_add, map_smul, gm_qm, gH, gE, gF, fm_of, img]
  rw [inn_lin]
  have := inn_lin K 1 c (a • !![1, 0; 0, -1] + b • !![0, 1; 0, 0]) !![0, 0; 1, 0]
  rw [one_smul] at this
  rw [this]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

lemma gm_inj [CharZero K] : Function.Injective (gm K) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, b, c, rfl⟩ := span3 K x
  rw [gm_comb] at hx
  have h : ∀ y : M2 K, !![a, b; c, -a] * y - y * !![a, b; c, -a] = 0 := fun y =>
    congrArg (fun E : Der K (M2 K) => E.1 y) hx
  have h1 := congrFun₂ (h !![1, 0; 0, 0]) 0 1
  have h2 := congrFun₂ (h !![1, 0; 0, 0]) 1 0
  have h3 := congrFun₂ (h !![0, 1; 0, 0]) 0 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2 h3
  simp [h1, h2, h3]

lemma gm_surj [CharZero K] : Function.Surjective (gm K) := by
  intro D
  have hD : ∀ x y, D.1 (x * y) = D.1 x * y + x * D.1 y := D.2
  let a := D.1 !![0, 1; 0, 0] 0 1 / 2
  let b := - D.1 !![1, 0; 0, 0] 0 1
  let c := D.1 !![1, 0; 0, 0] 1 0
  refine ⟨a • qm K (gH K) + b • qm K (gE K) + c • qm K (gF K), ?_⟩
  rw [gm_comb]
  have e1 : (!![1, 0; 0, 0] : M2 K) * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e2 : (!![1, 0; 0, 0] : M2 K) * !![0, 1; 0, 0] = !![0, 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e3 : (!![0, 1; 0, 0] : M2 K) * !![1, 0; 0, 0] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e4 : (!![0, 1; 0, 0] : M2 K) * !![0, 0; 1, 0] = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e5 : (!![0, 0; 1, 0] : M2 K) * !![0, 1; 0, 0] = !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e6 : (!![0, 0; 1, 0] : M2 K) * !![1, 0; 0, 0] = !![0, 0; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e7 : (!![1, 0; 0, 0] : M2 K) * !![0, 0; 1, 0] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have f1 := hD !![1, 0; 0, 0] !![1, 0; 0, 0]
  have f2 := hD !![1, 0; 0, 0] !![0, 1; 0, 0]
  have f3 := hD !![0, 1; 0, 0] !![1, 0; 0, 0]
  have f4 := hD !![0, 1; 0, 0] !![0, 0; 1, 0]
  have f5 := hD !![0, 0; 1, 0] !![0, 1; 0, 0]
  have f6 := hD !![0, 0; 1, 0] !![1, 0; 0, 0]
  have f7 := hD !![1, 0; 0, 0] !![0, 0; 1, 0]
  rw [e1] at f1; rw [e2] at f2; rw [e3, map_zero] at f3; rw [e4] at f4
  rw [e5] at f5; rw [e6] at f6; rw [e7, map_zero] at f7
  refine der_ext K _ fun x => ?_
  have hx : x = x 0 0 • !![1, 0; 0, 0] + x 0 1 • !![0, 1; 0, 0] + x 1 0 • !![0, 0; 1, 0]
      + x 1 1 • !![0, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hx]
  simp only [map_add, map_smul]
  have two : (2 : K) ≠ 0 := two_ne_zero
  have key : ∀ y : M2 K, y = !![1, 0; 0, 0] ∨ y = !![0, 1; 0, 0] ∨ y = !![0, 0; 1, 0] ∨
      y = !![0, 0; 0, 1] → (im K !![a, b; c, -a]).1 y = D.1 y := by
    suffices hk : (im K !![a, b; c, -a]).1 !![1, 0; 0, 0] = D.1 !![1, 0; 0, 0] ∧
        (im K !![a, b; c, -a]).1 !![0, 1; 0, 0] = D.1 !![0, 1; 0, 0] ∧
        (im K !![a, b; c, -a]).1 !![0, 0; 1, 0] = D.1 !![0, 0; 1, 0] ∧
        (im K !![a, b; c, -a]).1 !![0, 0; 0, 1] = D.1 !![0, 0; 0, 1] by
      rintro y (rfl | rfl | rfl | rfl)
      exacts [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
    have ha : D.1 !![0, 1; 0, 0] 0 1 = 2 * a := by simp only [a]; field_simp
    have hb : D.1 !![1, 0; 0, 0] 0 1 = -b := by simp only [b]; ring
    have hc : D.1 !![1, 0; 0, 0] 1 0 = c := rfl
    clear_value a b c
    generalize D.1 !![1, 0; 0, 0] = D1 at *
    generalize D.1 !![0, 1; 0, 0] = D2 at *
    generalize D.1 !![0, 0; 1, 0] = D3 at *
    generalize D.1 !![0, 0; 0, 1] = D4 at *
    have g := fun i j => And.intro (congrFun₂ f1 i j) <|
      And.intro (congrFun₂ f2 i j) <| And.intro (congrFun₂ f3 i j) <| And.intro (congrFun₂ f4 i j) <|
      And.intro (congrFun₂ f5 i j) <| And.intro (congrFun₂ f6 i j) (congrFun₂ f7 i j)
    have g00 := g 0 0
    have g01 := g 0 1
    have g10 := g 1 0
    have g11 := g 1 1
    clear g f1 f2 f3 f4 f5 f6 f7 e1 e2 e3 e4 e5 e6 e7 hx hD
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at g00 g01 g10 g11
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [inn_apply] <;> ext i j <;>
      fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> grind
  rw [key _ (Or.inl rfl), key _ (Or.inr (Or.inl rfl)), key _ (Or.inr (Or.inr (Or.inl rfl))),
    key _ (Or.inr (Or.inr (Or.inr rfl)))]

end KMPf

end

open OMA.S_mo_358566_c2 KMPf in
theorem OMA.solution : type_of% @OMA.S_mo_358566_c2.main := by
  refine ⟨fun K _ _ => ?_, fun K A _ _ _ hA hs D hD => all_inner K A hA hs D hD⟩
  exact ⟨(LieEquiv.ofBijective (gm K) ⟨gm_inj K, gm_surj K⟩).symm⟩
