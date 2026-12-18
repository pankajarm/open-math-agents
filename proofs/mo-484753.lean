import OMAStatements.S_mo_484753
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_484753

open Module

section core

variable {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] {n : ℕ}

/-- the bilinear form as a map to the dual -/
noncomputable def formB (ι : W →ₗ[ℝ] (Fin n → ℝ)) : W →ₗ[ℝ] Module.Dual ℝ W :=
  LinearMap.mk₂ ℝ (fun x y => dotProduct (ι x) (ι y))
    (by intros; simp [add_dotProduct])
    (by intros; simp [smul_dotProduct])
    (by intros; simp [dotProduct_add])
    (by intros; simp [dotProduct_smul])

theorem formB_apply (ι : W →ₗ[ℝ] (Fin n → ℝ)) (x y : W) :
    formB ι x y = dotProduct (ι x) (ι y) := rfl

theorem formB_inj (ι : W →ₗ[ℝ] (Fin n → ℝ)) (hι : Function.Injective ι) :
    Function.Injective (formB ι) := by
  intro x y h
  have h1 : formB ι (x - y) = 0 := by rw [map_sub, h, sub_self]
  have h2 := LinearMap.congr_fun h1 (x - y)
  rw [formB_apply, LinearMap.zero_apply] at h2
  have h3 : ι (x - y) = 0 := dotProduct_self_eq_zero.mp h2
  have h4 : x - y = 0 := hι (by rw [h3, map_zero])
  exact sub_eq_zero.mp h4

theorem det_one_of_orth (ι : W →ₗ[ℝ] (Fin n → ℝ)) (hι : Function.Injective ι)
    (Q : W →ₗ[ℝ] W) (hQ : ∀ x y, dotProduct (ι (Q x)) (ι (Q y)) = dotProduct (ι x) (ι y))
    (hinj : Function.Injective (Q + 1 : W →ₗ[ℝ] W)) : LinearMap.det Q = 1 := by
  have hsurj : Function.Surjective (formB ι) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).mp (formB_inj ι hι)
  let βe : W ≃ₗ[ℝ] Module.Dual ℝ W :=
    LinearEquiv.ofBijective (formB ι) ⟨formB_inj ι hι, hsurj⟩
  have key : (Q + 1).dualMap ∘ₗ (βe : W →ₗ[ℝ] Module.Dual ℝ W) ∘ₗ Q =
      (βe : W →ₗ[ℝ] Module.Dual ℝ W) ∘ₗ (Q + 1) := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    show formB ι (Q x) ((Q + 1) y) = formB ι ((Q + 1) x) y
    simp only [formB_apply, LinearMap.add_apply, Module.End.one_apply, map_add, dotProduct_add,
      add_dotProduct, hQ]
    ring
  have key2 : (Q + 1).dualMap ∘ₗ ((βe : W →ₗ[ℝ] Module.Dual ℝ W) ∘ₗ Q ∘ₗ
      (βe.symm : Module.Dual ℝ W →ₗ[ℝ] W)) =
      (βe : W →ₗ[ℝ] Module.Dual ℝ W) ∘ₗ (Q + 1) ∘ₗ (βe.symm : Module.Dual ℝ W →ₗ[ℝ] W) := by
    have := congrArg (fun f => f ∘ₗ (βe.symm : Module.Dual ℝ W →ₗ[ℝ] W)) key
    simpa only [LinearMap.comp_assoc] using this
  have hd := congrArg LinearMap.det key2
  rw [LinearMap.det_comp, LinearMap.det_dualMap, LinearMap.det_conj, LinearMap.det_conj] at hd
  have hne : LinearMap.det (Q + 1) ≠ 0 := by
    have hu : IsUnit (Q + 1) := (LinearMap.isUnit_iff_ker_eq_bot _).mpr
      (LinearMap.ker_eq_bot.mpr hinj)
    exact (LinearMap.isUnit_det _ hu).ne_zero
  have := mul_left_cancel₀ hne (hd.trans (mul_one _).symm)
  exact this

theorem det_orth (ι : W →ₗ[ℝ] (Fin n → ℝ)) (hι : Function.Injective ι)
    (S : W →ₗ[ℝ] W) (hS : ∀ x y, dotProduct (ι (S x)) (ι (S y)) = dotProduct (ι x) (ι y)) :
    LinearMap.det S = (-1) ^ finrank ℝ (LinearMap.ker (S + 1)) := by
  set P := S + 1 with hP
  set R := LinearMap.range P with hR
  -- semisimplicity
  have hss : ∀ y ∈ R, P y = 0 → y = 0 := by
    rintro y ⟨x, rfl⟩ hy
    have hSy : S (P x) = -(P x) := by
      have : S (P x) + P x = 0 := hy
      exact eq_neg_of_add_eq_zero_left this
    have h1 : dotProduct (ι (P x)) (ι x) = - dotProduct (ι (P x)) (ι (S x)) := by
      rw [← hS (P x) x, hSy, map_neg, neg_dotProduct]
    have h2 : dotProduct (ι (P x)) (ι (P x)) = 0 := by
      have e : dotProduct (ι (P x)) (ι (P x)) =
          dotProduct (ι (P x)) (ι (S x)) + dotProduct (ι (P x)) (ι x) := by
        rw [← dotProduct_add, ← map_add]; rfl
      rw [e, h1]; ring
    have h3 : ι (P x) = 0 := dotProduct_self_eq_zero.mp h2
    exact hι (by rw [h3, map_zero])
  have he : R ≤ R.comap S := by
    rintro _ ⟨x, rfl⟩
    refine ⟨S x, ?_⟩
    simp [hP]
  rw [LinearMap.det_eq_det_mul_det R S he]
  -- the restriction to R
  have hQ1 : LinearMap.det (S.restrict (p := R) (q := R) he) = 1 := by
    apply det_one_of_orth (ι ∘ₗ R.subtype) (hι.comp Subtype.val_injective)
    · intro x y
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.coe_restrict_apply]
      exact hS x.1 y.1
    · intro x y hxy
      have h0 : (S.restrict (p := R) (q := R) he + 1) (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have h1 : P (x - y).1 = 0 := by
        have := congrArg Subtype.val h0
        simpa [hP] using this
      have := hss (x - y).1 (x - y).2 h1
      exact sub_eq_zero.mp (Subtype.ext (by simpa using this))
  -- the quotient
  have hneg : R.mapQ R S he = -LinearMap.id := by
    apply LinearMap.ext
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H x =>
      rw [Submodule.mapQ_apply, LinearMap.neg_apply, LinearMap.id_apply,
        ← Submodule.Quotient.mk_neg, Submodule.Quotient.eq, sub_neg_eq_add]
      exact ⟨x, rfl⟩
  have hq : LinearMap.det (R.mapQ R S he) = (-1) ^ finrank ℝ (W ⧸ R) := by
    rw [hneg, show (-LinearMap.id : (W ⧸ R) →ₗ[ℝ] (W ⧸ R)) = (-1 : ℝ) • LinearMap.id by
      exact LinearMap.ext fun z => by simp, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hdim : finrank ℝ (W ⧸ R) = finrank ℝ (LinearMap.ker P) := by
    have h1 := R.finrank_quotient_add_finrank
    have h2 : finrank ℝ R + finrank ℝ (LinearMap.ker P) = finrank ℝ W :=
      LinearMap.finrank_range_add_finrank_ker P
    omega
  rw [hQ1, hq, hdim, one_mul]

end core

section parts

variable {G : Type} [Group G]

theorem part1a {n : ℕ} (V : OrthogonalRep G n) (T : EquivOrthAut V) (g : G) (x : Fin n → ℝ)
    (hx : x ∈ negOneEigenspace V T) : V.ρ g x ∈ negOneEigenspace V T := by
  have hx' : T.toLinearMap x + x = 0 := hx
  show T.toLinearMap (V.ρ g x) + V.ρ g x = 0
  rw [T.comm, ← map_add, hx', map_zero]

theorem part1b {n : ℕ} (V : OrthogonalRep G n) (T : EquivOrthAut V) (H : Subgroup G) :
    LinearMap.det (fixedRestriction V T H) =
      (-1 : ℝ) ^ Module.finrank ℝ (negOneFixedSubspace V T H) := by
  set U := fixedSubspace V H
  rw [det_orth U.subtype Subtype.val_injective (fixedRestriction V T H)
    (fun x y => T.isOrth x.1 y.1)]
  congr 1
  have hmap : Submodule.map U.subtype (LinearMap.ker (fixedRestriction V T H + 1)) =
      negOneFixedSubspace V T H := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h1 := congrArg Subtype.val (show (fixedRestriction V T H + 1) y = 0 from hy)
      refine ⟨?_, y.2⟩
      show T.toLinearMap y.1 + y.1 = 0
      simpa [fixedRestriction] using h1
    · rintro ⟨hx1, hx2⟩
      refine ⟨⟨x, hx2⟩, ?_, rfl⟩
      show (fixedRestriction V T H + 1) ⟨x, hx2⟩ = 0
      apply Subtype.ext
      have : T.toLinearMap x + x = 0 := hx1
      simpa [fixedRestriction] using this
  rw [← Submodule.finrank_map_subtype_eq U, hmap]

theorem det_neg_id {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] :
    LinearMap.det (-LinearMap.id : W →ₗ[ℝ] W) = (-1) ^ Module.finrank ℝ W := by
  rw [show (-LinearMap.id : W →ₗ[ℝ] W) = (-1 : ℝ) • LinearMap.id from
    LinearMap.ext fun z => by simp, LinearMap.det_smul, LinearMap.det_id, mul_one]

theorem part2 {n : ℕ} (V : OrthogonalRep G n) (H : Subgroup G) :
    LinearMap.det (fixedRestriction V (negIdAut V) H) = ((tomDieckSign V H : ℤ) : ℝ) := by
  have : fixedRestriction V (negIdAut V) H = -LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (by simp [fixedRestriction, negIdAut])
  rw [this, det_neg_id, tomDieckSign]
  push_cast
  rfl

theorem ds_apply {n m : ℕ} (V : OrthogonalRep G n) (W : OrthogonalRep G m) (g : G)
    (x : Fin (n + m) → ℝ) (i : Fin (n + m)) :
    (directSumRep V W).ρ g x i =
      if h : i.1 < n then V.ρ g (fun j => x (Fin.castAdd m j)) ⟨i.1, h⟩
      else W.ρ g (fun j => x (Fin.natAdd n j)) ⟨i.1 - n, by omega⟩ := rfl

theorem fixL {n m : ℕ} (V : OrthogonalRep G n) (W : OrthogonalRep G m) (H : Subgroup G)
    (x : fixedSubspace (directSumRep V W) H) :
    (fun j => x.1 (Fin.castAdd m j)) ∈ fixedSubspace V H := by
  intro h hh
  funext j
  have := congrFun (x.2 h hh) (Fin.castAdd m j)
  rw [ds_apply] at this
  simpa only [Fin.val_castAdd, j.isLt, ↓reduceDIte, Fin.eta] using this

theorem fixR {n m : ℕ} (V : OrthogonalRep G n) (W : OrthogonalRep G m) (H : Subgroup G)
    (x : fixedSubspace (directSumRep V W) H) :
    (fun j => x.1 (Fin.natAdd n j)) ∈ fixedSubspace W H := by
  intro h hh
  funext j
  have := congrFun (x.2 h hh) (Fin.natAdd n j)
  rw [ds_apply] at this
  have hnot : ¬ (Fin.natAdd n j).1 < n := by simp [Fin.natAdd]
  simp only [hnot, ↓reduceDIte] at this
  have heq : (⟨(Fin.natAdd n j).1 - n, by omega⟩ : Fin m) = j := by
    ext; simp [Fin.natAdd]
  rw [heq] at this
  exact this

theorem fixA {n m : ℕ} (V : OrthogonalRep G n) (W : OrthogonalRep G m) (H : Subgroup G)
    (a : fixedSubspace V H) (b : fixedSubspace W H) :
    Fin.append a.1 b.1 ∈ fixedSubspace (directSumRep V W) H := by
  intro h hh
  funext i
  rw [ds_apply]
  by_cases hi : i.1 < n
  · rw [dif_pos hi]
    have e1 : (fun j => Fin.append a.1 b.1 (Fin.castAdd m j)) = a.1 :=
      funext (Fin.append_left a.1 b.1)
    rw [e1, a.2 h hh]
    have hi' : i = Fin.castAdd m ⟨i.1, hi⟩ := Fin.ext rfl
    conv_rhs => rw [hi', Fin.append_left]
  · rw [dif_neg hi]
    have e1 : (fun j => Fin.append a.1 b.1 (Fin.natAdd n j)) = b.1 :=
      funext (Fin.append_right a.1 b.1)
    rw [e1, b.2 h hh]
    have hi' : i = Fin.natAdd n ⟨i.1 - n, by omega⟩ := Fin.ext (by simp [Fin.natAdd]; omega)
    conv_rhs => rw [hi', Fin.append_right]

/-- splitting of fixed points of a direct sum -/
noncomputable def dsEquiv {n m : ℕ} (V : OrthogonalRep G n) (W : OrthogonalRep G m)
    (H : Subgroup G) :
    fixedSubspace (directSumRep V W) H ≃ₗ[ℝ] fixedSubspace V H × fixedSubspace W H where
  toFun x := (⟨_, fixL V W H x⟩, ⟨_, fixR V W H x⟩)
  map_add' x y := rfl
  map_smul' c x := rfl
  invFun p := ⟨_, fixA V W H p.1 p.2⟩
  left_inv x := Subtype.ext Fin.append_castAdd_natAdd
  right_inv p := Prod.ext (Subtype.ext (funext (Fin.append_left p.1.1 p.2.1)))
    (Subtype.ext (funext (Fin.append_right p.1.1 p.2.1)))

theorem part3 {n m : ℕ} (V : OrthogonalRep G n) (W : OrthogonalRep G m) (H : Subgroup G) :
    tomDieckSign (directSumRep V W) H = tomDieckSign V H * tomDieckSign W H := by
  unfold tomDieckSign
  rw [(dsEquiv V W H).finrank_eq, Module.finrank_prod, pow_add]

theorem part4 {n : ℕ} (V : OrthogonalRep G n) (H : Subgroup G) :
    tomDieckSign (directSumRep V V) H = 1 := by
  rw [part3]
  unfold tomDieckSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

theorem part5 {n : ℕ} (V : OrthogonalRep G n) (hJ : HasEquivComplexStructure V)
    (H : Subgroup G) : tomDieckSign V H = 1 := by
  obtain ⟨J, hJJ, hJc⟩ := hJ
  set U := fixedSubspace V H
  have hU : ∀ x ∈ U, J x ∈ U := by
    intro x hx h hh
    rw [← hJc, hx h hh]
  let JU : U →ₗ[ℝ] U := J.restrict (p := U) (q := U) hU
  have hsq : JU ∘ₗ JU = -LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have := LinearMap.congr_fun hJJ x.1
    simpa [JU] using this
  have hd := congrArg LinearMap.det hsq
  rw [LinearMap.det_comp, det_neg_id] at hd
  unfold tomDieckSign
  rcases Nat.even_or_odd (Module.finrank ℝ U) with he | ho
  · exact he.neg_one_pow
  · exfalso
    rw [ho.neg_one_pow] at hd
    nlinarith [sq_nonneg (LinearMap.det JU)]

end parts

/-! ## C2 -/

theorem c2_one : (1 : C2) = C2.one := rfl

theorem subgroup_c2 (H : Subgroup C2) :
    (C2.neg ∈ H → H = ⊤) ∧ (C2.neg ∉ H → H = ⊥) := by
  constructor
  · intro hn
    rw [eq_top_iff]
    intro g _
    cases g
    · exact H.one_mem
    · exact hn
  · intro hn
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    cases g
    · rfl
    · exact absurd hg hn

/-- trivial one-dimensional representation -/
def trivRep (k : ℕ) : OrthogonalRep C2 k where
  ρ := 1
  isOrth g x y := rfl

theorem triv_sign (k : ℕ) (H : Subgroup C2) : tomDieckSign (trivRep k) H = (-1) ^ k := by
  have : fixedSubspace (trivRep k) H = ⊤ := by
    rw [eq_top_iff]
    intro x _ h _
    rfl
  unfold tomDieckSign
  rw [this, finrank_top, Module.finrank_fin_fun]

/-- sign map -/
def signMap : C2 → ((Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
  | C2.one => 1
  | C2.neg => -1

/-- sign representation -/
def signRep : OrthogonalRep C2 1 where
  ρ :=
    { toFun := signMap
      map_one' := rfl
      map_mul' := by
        intro a b
        cases a <;> cases b
        · show (1 : Module.End ℝ (Fin 1 → ℝ)) = 1 * 1; simp
        · show (-1 : Module.End ℝ (Fin 1 → ℝ)) = 1 * -1; simp
        · show (-1 : Module.End ℝ (Fin 1 → ℝ)) = -1 * 1; simp
        · show (1 : Module.End ℝ (Fin 1 → ℝ)) = -1 * -1; exact LinearMap.ext fun z => by simp }
  isOrth g x y := by
    cases g
    · rfl
    · show dotProduct ((-1 : Module.End ℝ (Fin 1 → ℝ)) x) ((-1 : Module.End ℝ (Fin 1 → ℝ)) y) = _
      simp

open Classical in
theorem sign_sign (H : Subgroup C2) :
    tomDieckSign signRep H = if C2.neg ∈ H then 1 else -1 := by
  unfold tomDieckSign
  by_cases hn : C2.neg ∈ H
  · have : fixedSubspace signRep H = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have := hx C2.neg hn
      change (-1 : Module.End ℝ (Fin 1 → ℝ)) x = x at this
      simp only [LinearMap.neg_apply, Module.End.one_apply] at this
      rw [Submodule.mem_bot]
      have h2 : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 1 [← this]; simp
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [if_pos hn, this, finrank_bot, pow_zero]
  · have : fixedSubspace signRep H = ⊤ := by
      rw [eq_top_iff]
      intro x _ h hh
      cases h
      · rfl
      · exact absurd hh hn
    rw [if_neg hn, this, finrank_top, Module.finrank_fin_fun, pow_one]

open Classical in
theorem part6 (u : Subgroup C2 → ℤ) (hu : ∀ H, u H = 1 ∨ u H = -1) :
    ∃ (n : ℕ) (V : OrthogonalRep C2 n), ∀ H : Subgroup C2, tomDieckSign V H = u H := by
  have hcase : ∀ H : Subgroup C2, u H = if C2.neg ∈ H then u ⊤ else u ⊥ := by
    intro H
    by_cases hn : C2.neg ∈ H
    · rw [if_pos hn, (subgroup_c2 H).1 hn]
    · rw [if_neg hn, (subgroup_c2 H).2 hn]
  have hnegtop : C2.neg ∈ (⊤ : Subgroup C2) := Subgroup.mem_top _
  have hnegbot : C2.neg ∉ (⊥ : Subgroup C2) := by
    rw [Subgroup.mem_bot]; intro h; cases h
  rcases hu ⊥ with h0 | h0 <;> rcases hu ⊤ with h1 | h1
  · refine ⟨0, trivRep 0, fun H => ?_⟩
    rw [triv_sign, hcase H, h0, h1]; simp
  · refine ⟨1 + 1, directSumRep (trivRep 1) signRep, fun H => ?_⟩
    rw [part3, triv_sign, sign_sign, hcase H, h0, h1]
    split_ifs <;> norm_num
  · refine ⟨1, signRep, fun H => ?_⟩
    rw [sign_sign, hcase H, h0, h1]
  · refine ⟨1, trivRep 1, fun H => ?_⟩
    rw [triv_sign, hcase H, h0, h1]; simp

end OMA.S_mo_484753

theorem OMA.solution : type_of% @OMA.S_mo_484753.main :=
  ⟨fun _ _ _ V T => ⟨OMA.S_mo_484753.part1a V T, OMA.S_mo_484753.part1b V T⟩,
    fun _ _ _ V H => OMA.S_mo_484753.part2 V H,
    fun _ _ _ _ V W H => OMA.S_mo_484753.part3 V W H,
    fun _ _ _ V H => OMA.S_mo_484753.part4 V H,
    fun _ _ _ V hJ H => OMA.S_mo_484753.part5 V hJ H,
    OMA.S_mo_484753.part6⟩
