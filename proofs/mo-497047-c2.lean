import OMAStatements.S_mo_497047_c2
import Mathlib

namespace P497047
open scoped TensorProduct
open OMA.S_mo_497047_c2

variable {R : Type} [CommRing R]

/-- ε as an R-linear map -/
def E (M : EqSheaf R) : M.carrier →ₗ[R] M.carrier where
  toFun m := (DualNumber.eps : DualNumber R) • m
  map_add' := smul_add _
  map_smul' r m := by
    simp only [RingHom.id_apply]
    rw [← algebraMap_smul (DualNumber R) r m, ← algebraMap_smul (DualNumber R) r, smul_smul, smul_smul,
      mul_comm]

lemma E_def (M : EqSheaf R) (m : M.carrier) : (DualNumber.eps : DualNumber R) • m = E M m := rfl

lemma EE (M : EqSheaf R) (m : M.carrier) : E M (E M m) = 0 := by
  change (DualNumber.eps : DualNumber R) • (DualNumber.eps : DualNumber R) • m = 0
  rw [smul_smul, DualNumber.eps_mul_eps, zero_smul]

lemma dual_smul (M : EqSheaf R) (r : DualNumber R) (m : M.carrier) :
    r • m = r.fst • m + r.snd • E M m := by
  have h : r = algebraMap R (DualNumber R) r.fst + algebraMap R (DualNumber R) r.snd * DualNumber.eps := by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
  conv_lhs => rw [h]
  rw [add_smul, mul_smul, algebraMap_smul, algebraMap_smul]
  rfl

lemma map_E {M N : EqSheaf R} (f : M.carrier →ₗ[DualNumber R] N.carrier) (m : M.carrier) :
    f (E M m) = E N (f m) := f.map_smul _ _

lemma map_R {M N : EqSheaf R} (f : M.carrier →ₗ[DualNumber R] N.carrier) (r : R) (m : M.carrier) :
    f (r • m) = r • f m := by
  rw [← algebraMap_smul (DualNumber R) r m, f.map_smul, algebraMap_smul]

/-- the sum map of the grading, as an equivalence -/
noncomputable def dec (M : EqSheaf R) : (DirectSum ℤ fun i => M.deg i) ≃ₗ[R] M.carrier :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap M.deg) M.internal

/-- projection to the degree i part -/
noncomputable def pr (M : EqSheaf R) (i : ℤ) : M.carrier →ₗ[R] M.carrier :=
  (M.deg i).subtype ∘ₗ DirectSum.component R ℤ (fun i => M.deg i) i ∘ₗ
    (dec M).symm.toLinearMap

lemma pr_mem (M : EqSheaf R) (i : ℤ) (m) : pr M i m ∈ M.deg i := Submodule.coe_mem _

lemma symm_of (M : EqSheaf R) (i : ℤ) (m : M.carrier) (hm : m ∈ M.deg i) :
    (dec M).symm m =
      DirectSum.lof R ℤ (fun i => M.deg i) i ⟨m, hm⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  exact (DirectSum.coeLinearMap_lof M.deg i ⟨m, hm⟩).symm

lemma pr_same (M : EqSheaf R) (i : ℤ) (m : M.carrier) (hm : m ∈ M.deg i) : pr M i m = m := by
  simp [pr, symm_of M i m hm, DirectSum.component.lof_self]

lemma pr_ne (M : EqSheaf R) (i j : ℤ) (m : M.carrier) (hm : m ∈ M.deg i) (h : i ≠ j) :
    pr M j m = 0 := by
  simp [pr, symm_of M i m hm, DirectSum.component.of, h]

lemma ind (M : EqSheaf R) {p : M.carrier → Prop} (m : M.carrier)
    (h0 : p 0) (ha : ∀ x y, p x → p y → p (x + y)) (hd : ∀ i, ∀ x ∈ M.deg i, p x) : p m := by
  have : m ∈ ⨆ i, M.deg i := by rw [M.internal.submodule_iSup_eq_top]; trivial
  exact Submodule.iSup_induction _ (motive := p) this hd h0 ha

lemma pr_E (M : EqSheaf R) (i : ℤ) (m : M.carrier) : pr M i (E M m) = E M (pr M (i + 1) m) := by
  refine ind M (p := fun m => pr M i (E M m) = E M (pr M (i + 1) m)) m (by simp)
    (fun x y hx hy => by simp only [map_add, hx, hy]) ?_
  intro j x hx
  have h2 : E M x ∈ M.deg (j - 1) := M.eps_mem j x hx
  by_cases h : j = i + 1
  · subst h
    rw [pr_same M _ x hx]
    exact pr_same M _ _ (by simpa using h2)
  · rw [pr_ne M _ _ x hx h, pr_ne M _ _ _ h2 (by omega), map_zero]

/-- a linear homotopy can be replaced by its degree one part -/
lemma homog {M N : EqSheaf R} (f g : M.carrier →ₗ[DualNumber R] N.carrier)
    (hf : IsMorphism f) (hg : IsMorphism g) (h : M.carrier →ₗ[R] N.carrier)
    (hh : ∀ m, f m - g m = E N (h m) + h (E M m)) : Homotopic f g := by
  let H : M.carrier →ₗ[R] N.carrier :=
    DirectSum.toModule R ℤ N.carrier (fun i => pr N (i + 1) ∘ₗ h ∘ₗ (M.deg i).subtype) ∘ₗ
      (dec M).symm.toLinearMap
  have hH : ∀ i, ∀ m ∈ M.deg i, H m = pr N (i + 1) (h m) := by
    intro i m hm
    simp [H, symm_of M i m hm, DirectSum.toModule_lof]
  refine ⟨H, fun i m hm => by rw [hH i m hm]; exact pr_mem _ _ _, fun m => ?_⟩
  simp only [E_def]
  refine ind M (p := fun m => f m - g m = E N (H m) + H (E M m)) m (by simp) ?_ ?_
  · intro x y hx hy
    simp only [map_add]
    rw [add_sub_add_comm, hx, hy]; abel
  · intro i m hm
    have h1 : f m - g m ∈ N.deg i := Submodule.sub_mem _ (hf i m hm) (hg i m hm)
    rw [hH i m hm, hH (i - 1) (E M m) (M.eps_mem i m hm), ← pr_E, sub_add_cancel, ← map_add, ← hh,
      pr_same N i _ h1]

/-- pulled back objects have a linear contraction -/
lemma contr_of_pb (M : EqSheaf R) (hM : IsPulledBack M) :
    ∃ h : M.carrier →ₗ[R] M.carrier, ∀ m, m = E M (h m) + h (E M m) := by
  obtain ⟨W, -, hb⟩ := hM
  set V := ⨆ i, W i
  let e := (LinearEquiv.ofBijective _ hb).restrictScalars R
  have he : ∀ (r : DualNumber R) (v : V), e (r ⊗ₜ[R] v) = r • (v : M.carrier) := fun r v => by
    simp [e]
  let q : TensorProduct R (DualNumber R) V →ₗ[R] M.carrier :=
    TensorProduct.lift ((LinearMap.lsmul R M.carrier).compl₂ V.subtype ∘ₗ TrivSqZeroExt.sndHom R R)
  have hq : ∀ (r : DualNumber R) (v : V), q (r ⊗ₜ[R] v) = r.snd • (v : M.carrier) := fun r v => by
    simp [q]
  refine ⟨q ∘ₗ e.symm.toLinearMap, fun m => ?_⟩
  obtain ⟨t, rfl⟩ := e.surjective m
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    conv_lhs => rw [hx, hy]
    abel
  | tmul r v =>
    have h1 : E M (e (r ⊗ₜ[R] v)) = e ((DualNumber.eps * r) ⊗ₜ[R] v) := by
      rw [he, he, mul_smul]; rfl
    rw [h1]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    erw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rw [hq, hq, he, dual_smul M r, map_smul, add_comm]
    congr 2
    simp

lemma tens {V : Type} [AddCommGroup V] [Module R V] (t : TensorProduct R (DualNumber R) V) :
    ∃ a b : V, t = (1 : DualNumber R) ⊗ₜ[R] a + (DualNumber.eps : DualNumber R) ⊗ₜ[R] b := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by simp only [TensorProduct.tmul_add]; abel⟩
  | tmul r v =>
    refine ⟨r.fst • v, r.snd • v, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    ext <;> simp

/-- a graded contraction gives a pulled back object -/
lemma pb_of_contr (M : EqSheaf R) (h : M.carrier →ₗ[R] M.carrier)
    (hd : ∀ i, ∀ m ∈ M.deg i, h m ∈ M.deg (i + 1)) (hh : ∀ m, m = E M (h m) + h (E M m)) :
    IsPulledBack M := by
  let p : M.carrier →ₗ[R] M.carrier := h ∘ₗ E M
  have hEp : ∀ m, E M (h (E M m)) = E M m := fun m => by
    have := hh (E M m)
    rw [EE, map_zero, add_zero] at this
    exact this.symm
  have hV : (⨆ i, (M.deg i).map p) = LinearMap.range p := by
    rw [← Submodule.map_iSup, M.internal.submodule_iSup_eq_top, Submodule.map_top]
  have key : ∀ x ∈ LinearMap.range p, E M x = 0 → x = 0 := by
    rintro _ ⟨y, rfl⟩ hy
    change E M (h (E M y)) = 0 at hy
    rw [hEp] at hy
    change h (E M y) = 0
    rw [hy, map_zero]
  refine ⟨fun i => (M.deg i).map p, ?_, ?_⟩
  · rintro i _ ⟨m, hm, rfl⟩
    have := hd (i - 1) _ (M.eps_mem i m hm)
    rwa [sub_add_cancel] at this
  · have hmem : ∀ x : (⨆ i, (M.deg i).map p : Submodule R M.carrier), (x : M.carrier) ∈ LinearMap.range p :=
      fun x => by rw [← hV]; exact x.2
    have hmem' : ∀ x, p x ∈ (⨆ i, (M.deg i).map p : Submodule R M.carrier) :=
      fun x => by rw [hV]; exact ⟨x, rfl⟩
    constructor
    · rw [injective_iff_map_eq_zero]
      intro t ht
      obtain ⟨a, b, rfl⟩ := tens t
      simp only [map_add, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply, one_smul, E_def] at ht
      have h1 : E M (a : M.carrier) = 0 := by
        have := congrArg (E M) ht
        rwa [map_add, EE, add_zero, map_zero] at this
      have ha := key _ (hmem a) h1
      rw [ha, zero_add] at ht
      have hb := key _ (hmem b) ht
      rw [Submodule.coe_eq_zero] at ha hb
      simp [ha, hb]
    · intro m
      refine ⟨(1 : DualNumber R) ⊗ₜ[R] ⟨p m, hmem' m⟩ +
        (DualNumber.eps : DualNumber R) ⊗ₜ[R] ⟨p (h m), hmem' (h m)⟩, ?_⟩
      simp only [map_add, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply, one_smul, E_def]
      change h (E M m) + E M (h (E M (h m))) = m
      rw [hEp, add_comm]
      exact (hh m).symm

lemma id_mor (M : EqSheaf R) : IsMorphism (LinearMap.id : M.carrier →ₗ[DualNumber R] M.carrier) :=
  fun _ _ h => h

lemma zero_mor (M N : EqSheaf R) : IsMorphism (0 : M.carrier →ₗ[DualNumber R] N.carrier) :=
  fun _ _ _ => Submodule.zero_mem _

lemma pb_iff (M : EqSheaf R) :
    Homotopic (LinearMap.id : M.carrier →ₗ[DualNumber R] M.carrier) 0 ↔ IsPulledBack M := by
  constructor
  · rintro ⟨h, hd, hh⟩
    refine pb_of_contr M h hd (fun m => ?_)
    have := hh m
    rw [LinearMap.zero_apply, sub_zero] at this
    exact this
  · intro hM
    obtain ⟨h, hh⟩ := contr_of_pb M hM
    exact homog _ _ (id_mor M) (zero_mor M M) h (fun m => by simpa using hh m)

/-- carrier of the free object on a shifted copy of N -/
def Ind (N : EqSheaf R) : Type := N.carrier × N.carrier
instance (N : EqSheaf R) : AddCommGroup (Ind N) := inferInstanceAs (AddCommGroup (N.carrier × N.carrier))
instance (N : EqSheaf R) : Module R (Ind N) := inferInstanceAs (Module R (N.carrier × N.carrier))

lemma ind_ext (N : EqSheaf R) {x y : Ind N} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := Prod.ext h1 h2
lemma fst_add (N : EqSheaf R) (x y : Ind N) : (x + y).1 = x.1 + y.1 := rfl
lemma snd_add (N : EqSheaf R) (x y : Ind N) : (x + y).2 = x.2 + y.2 := rfl

instance (N : EqSheaf R) : Module (DualNumber R) (Ind N) where
  smul r x := (r.fst • x.1, r.fst • x.2 + r.snd • x.1)
  one_smul x := ind_ext N (by change (1:DualNumber R).fst • x.1 = _; simp)
    (by change (1:DualNumber R).fst • x.2 + (1:DualNumber R).snd • x.1 = _; simp)
  mul_smul r s x := ind_ext N
    (by change (r*s).fst • x.1 = r.fst • s.fst • x.1; simp [mul_smul])
    (by change (r*s).fst • x.2 + (r*s).snd • x.1 = r.fst • (s.fst • x.2 + s.snd • x.1) + r.snd • s.fst • x.1
        simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
          MulOpposite.unop_op]
        module)
  smul_zero r := ind_ext N (smul_zero _)
    (by change r.fst • (0:N.carrier) + r.snd • (0:N.carrier) = 0; simp)
  smul_add r x y := ind_ext N (smul_add _ _ _)
    (by change r.fst • (x.2 + y.2) + r.snd • (x.1 + y.1) = (r.fst • x.2 + r.snd • x.1) + (r.fst • y.2 + r.snd • y.1)
        module)
  add_smul r s x := ind_ext N (by change (r+s).fst • x.1 = r.fst • x.1 + s.fst • x.1; simp [add_smul])
    (by change (r+s).fst • x.2 + (r+s).snd • x.1 = (r.fst • x.2 + r.snd • x.1) + (s.fst • x.2 + s.snd • x.1)
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
        module)
  zero_smul x := ind_ext N (by change (0:DualNumber R).fst • x.1 = 0; simp)
    (by change (0:DualNumber R).fst • x.2 + (0:DualNumber R).snd • x.1 = 0; simp)

lemma ind_smul (N : EqSheaf R) (r : DualNumber R) (x : Ind N) :
    r • x = ((r.fst • x.1, r.fst • x.2 + r.snd • x.1) : N.carrier × N.carrier) := rfl

lemma ind_eps (N : EqSheaf R) (x : Ind N) :
    (DualNumber.eps : DualNumber R) • x = ((0, x.1) : N.carrier × N.carrier) := by
  rw [ind_smul]
  refine ind_ext N ?_ ?_ <;> simp

/-- a pair as an element of the free object -/
def mk (N : EqSheaf R) (a b : N.carrier) : Ind N := (a, b)

/-- grading of the free object -/
def iDeg (N : EqSheaf R) (i : ℤ) : Submodule R (Ind N) := (N.deg i).prod (N.deg (i + 1))

lemma iDeg_internal (N : EqSheaf R) : DirectSum.IsInternal (iDeg N) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have h1 : ∀ y ∈ ⨆ j, ⨆ (_ : j ≠ i), iDeg N j, pr N i y.1 = 0 ∧ pr N (i+1) y.2 = 0 := by
      intro y hy
      have hle : (⨆ j, ⨆ (_ : j ≠ i), iDeg N j) ≤
          (LinearMap.ker (pr N i)).prod (LinearMap.ker (pr N (i+1))) := by
        refine iSup₂_le fun j hj z hz => ?_
        exact ⟨pr_ne N j i _ hz.1 hj, pr_ne N (j+1) (i+1) _ hz.2 (by omega)⟩
      exact hle hy
    obtain ⟨h2, h3⟩ := h1 x hx'
    rw [pr_same N i _ hx.1] at h2
    rw [pr_same N _ _ hx.2] at h3
    exact ind_ext N h2 h3
  · rw [eq_top_iff]
    rintro ⟨a, b⟩ -
    have ha : mk N a 0 ∈ (⨆ i, iDeg N i : Submodule R (Ind N)) := by
      refine ind N (p := fun a => mk N a 0 ∈ (⨆ i, iDeg N i : Submodule R (Ind N)))
        a (Submodule.zero_mem _) (fun x y hx hy => ?_) (fun i x hx => ?_)
      · have := Submodule.add_mem _ hx hy
        convert this using 1
        exact ind_ext N rfl (add_zero (0:N.carrier)).symm
      · exact Submodule.mem_iSup_of_mem i ⟨hx, Submodule.zero_mem _⟩
    have hb : mk N 0 b ∈ (⨆ i, iDeg N i : Submodule R (Ind N)) := by
      refine ind N (p := fun a => mk N 0 a ∈ (⨆ i, iDeg N i : Submodule R (Ind N)))
        b (Submodule.zero_mem _) (fun x y hx hy => ?_) (fun i x hx => ?_)
      · have := Submodule.add_mem _ hx hy
        convert this using 1
        exact ind_ext N (add_zero (0:N.carrier)).symm rfl
      · exact Submodule.mem_iSup_of_mem (i - 1) ⟨Submodule.zero_mem _, by
          rw [sub_add_cancel]; exact hx⟩
    have := Submodule.add_mem _ ha hb
    have e : mk N a 0 + mk N 0 b = mk N a b := ind_ext N (add_zero a) (zero_add b)
    rw [e] at this
    exact this

/-- the free object -/
def free (N : EqSheaf R) : EqSheaf R where
  carrier := Ind N
  grp := inferInstance
  modR := inferInstance
  modD := inferInstance
  tower := ⟨fun r s x => ind_ext N
    (by change (r • s).fst • x.1 = r • s.fst • x.1; simp [mul_smul])
    (by change (r • s).fst • x.2 + (r • s).snd • x.1 = r • (s.fst • x.2 + s.snd • x.1); simp [mul_smul])⟩
  deg := iDeg N
  internal := iDeg_internal N
  eps_mem := by
    intro i m hm
    rw [ind_eps]
    exact ⟨Submodule.zero_mem _, by simpa using hm.1⟩

lemma free_pb (N : EqSheaf R) : IsPulledBack (free N) := by
  let h : (free N).carrier →ₗ[R] (free N).carrier :=
    { toFun := fun x => ((x.2, 0) : N.carrier × N.carrier)
      map_add' := fun x y => ind_ext N rfl (add_zero (0:N.carrier)).symm
      map_smul' := fun r x => ind_ext N rfl (smul_zero r).symm }
  refine pb_of_contr (free N) h (fun i m hm => ⟨hm.2, Submodule.zero_mem _⟩) (fun m => ?_)
  have h1 : ∀ x : Ind N, E (free N) x = ((0, x.1) : N.carrier × N.carrier) := ind_eps N
  erw [h1, h1]
  exact ind_ext N (zero_add _).symm (add_zero _).symm

lemma clause1 (M N : EqSheaf R) (f g : M.carrier →ₗ[DualNumber R] N.carrier)
    (hf : IsMorphism f) (hg : IsMorphism g) :
    Homotopic f g ↔
      ∃ (P : EqSheaf R) (a : M.carrier →ₗ[DualNumber R] P.carrier)
        (b : P.carrier →ₗ[DualNumber R] N.carrier),
        IsPulledBack P ∧ IsMorphism a ∧ IsMorphism b ∧ f - g = b ∘ₗ a := by
  constructor
  · rintro ⟨h, hd, hh⟩
    let a : M.carrier →ₗ[DualNumber R] (free N).carrier :=
      { toFun := fun m => ((h (E M m), h m) : N.carrier × N.carrier)
        map_add' := fun x y => ind_ext N (by change h (E M (x + y)) = h (E M x) + h (E M y); simp)
          (by change h (x + y) = h x + h y; simp)
        map_smul' := fun r x => by
          refine ind_ext N ?_ ?_
          · change h (E M (r • x)) = r.fst • h (E M x)
            rw [dual_smul, map_add, map_smul, map_smul, EE, smul_zero, add_zero, map_smul]
          · change h (r • x) = r.fst • h x + r.snd • h (E M x)
            rw [dual_smul, map_add, map_smul, map_smul] }
    let b : (free N).carrier →ₗ[DualNumber R] N.carrier :=
      { toFun := fun x => x.1 + E N x.2
        map_add' := fun x y => by
          change (x.1 + y.1) + E N (x.2 + y.2) = _
          rw [map_add]; abel
        map_smul' := fun r x => by
          change r.fst • x.1 + E N (r.fst • x.2 + r.snd • x.1) = r • (x.1 + E N x.2)
          rw [dual_smul, map_add, map_add, map_smul, map_smul, EE]
          module }
    refine ⟨free N, a, b, free_pb N, ?_, ?_, ?_⟩
    · intro i m hm
      refine ⟨?_, hd i m hm⟩
      have := hd _ _ (M.eps_mem i m hm)
      rwa [sub_add_cancel] at this
    · intro i x hx
      refine Submodule.add_mem _ hx.1 ?_
      have := N.eps_mem _ _ hx.2
      rwa [add_sub_cancel_right] at this
    · ext m
      change f m - g m = h (E M m) + E N (h m)
      rw [hh m, add_comm]; rfl
  · rintro ⟨P, a, b, hP, -, -, hab⟩
    obtain ⟨h, hh⟩ := contr_of_pb P hP
    let h' : M.carrier →ₗ[R] N.carrier :=
      { toFun := fun m => b (h (a m))
        map_add' := by simp
        map_smul' := fun r m => by simp }
    refine homog f g hf hg h' (fun m => ?_)
    change f m - g m = E N (b (h (a m))) + b (h (a (E M m)))
    rw [map_E, ← map_E b, ← map_add, ← hh]
    exact LinearMap.congr_fun hab m

lemma acyc (M : EqSheaf R) (hM : IsPulledBack M) : IsAcyclic M := by
  obtain ⟨h, hh⟩ := contr_of_pb M hM
  intro m hm
  refine ⟨h m, ?_⟩
  have := hh m
  rw [show E M m = 0 from hm, map_zero, add_zero] at this
  exact this

lemma field_pb (k : Type) [Field k] (M : EqSheaf k) (hM : IsAcyclic M) : IsPulledBack M := by
  obtain ⟨s0, hs0⟩ := (E M).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  obtain ⟨s, hs⟩ := s0.exists_extend
  have hsE : ∀ m, E M (s (E M m)) = E M m := by
    intro m
    have h1 := LinearMap.congr_fun hs ⟨E M m, ⟨m, rfl⟩⟩
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hs0 ⟨E M m, ⟨m, rfl⟩⟩)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
    rw [h1]
    exact h2
  have hs2 : ∀ m, E M (s (m - s (E M m))) = m - s (E M m) := by
    intro m
    obtain ⟨n, hn⟩ := hM (m - s (E M m)) (by
      change E M _ = 0
      rw [map_sub, hsE, sub_self])
    rw [hn]
    exact hsE n
  rw [← pb_iff]
  refine homog _ _ (id_mor M) (zero_mor M M) (s ∘ₗ (LinearMap.id - s ∘ₗ E M)) (fun m => ?_)
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply, sub_zero]
  rw [hs2, EE, map_zero, sub_zero, sub_add_cancel]

end P497047

theorem OMA.solution : type_of% @OMA.S_mo_497047_c2.main :=
  ⟨fun _ _ => ⟨fun M N f g hf hg => P497047.clause1 M N f g hf hg, P497047.pb_iff, P497047.acyc⟩,
    fun k _ M => ⟨P497047.field_pb k M, P497047.acyc M⟩⟩
