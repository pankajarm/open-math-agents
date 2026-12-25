import OMAStatements.S_mo_357431
import Mathlib

namespace OMA_H_S
open CategoryTheory Opposite TopologicalSpace OMA.S_mo_357431 Abelian

section LA
variable {k : Type} [Field k]
variable {H C : Type} [AddCommGroup H] [Module k H] [AddCommGroup C] [Module k C]

lemma split (g : H →ₗ[k] C) :
    ∃ E : H ≃ₗ[k] LinearMap.ker g × LinearMap.range g, ∀ x, ((E x).2 : C) = g x := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (LinearMap.ker g)
  let e1 := Submodule.prodEquivOfIsCompl _ _ hq
  let e2 := (Submodule.quotientEquivOfIsCompl _ _ hq).symm.trans g.quotKerEquivRange
  refine ⟨e1.symm.trans (LinearEquiv.prodCongr (LinearEquiv.refl k _) e2), fun x => ?_⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := e1.surjective x
  have h1 : e1.symm (e1 (a, b)) = (a, b) := e1.symm_apply_apply _
  have h2 : g (e1 (a, b)) = g b := by
    change g ((a : H) + (b : H)) = g b
    rw [map_add, LinearMap.mem_ker.1 a.2, zero_add]
  rw [LinearEquiv.trans_apply, h1, h2]
  rfl

lemma glue {H' C' B B' : Type} [AddCommGroup H'] [Module k H'] [AddCommGroup C'] [Module k C']
    [AddCommGroup B] [Module k B] [AddCommGroup B'] [Module k B']
    (β : B →ₗ[k] H) (γ : H →ₗ[k] C) (β' : B' →ₗ[k] H') (γ' : H' →ₗ[k] C')
    (h1 : LinearMap.range β = LinearMap.ker γ) (h1' : LinearMap.range β' = LinearMap.ker γ')
    (fB : B ≃ₗ[k] B') (fC : C ≃ₗ[k] C')
    (hB : (LinearMap.ker β).map (fB : B →ₗ[k] B') = LinearMap.ker β')
    (hC : (LinearMap.range γ).map (fC : C →ₗ[k] C') = LinearMap.range γ') :
    ∃ e : H ≃ₗ[k] H', ∀ x, γ' (e x) = fC (γ x) := by
  obtain ⟨E, hE⟩ := split γ
  obtain ⟨E', hE'⟩ := split γ'
  let t1 : LinearMap.ker γ ≃ₗ[k] LinearMap.ker γ' :=
    (LinearEquiv.ofEq _ _ h1.symm).trans <| β.quotKerEquivRange.symm.trans <|
      (Submodule.Quotient.equiv _ _ fB hB).trans <| β'.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ h1')
  let t2 : LinearMap.range γ ≃ₗ[k] LinearMap.range γ' :=
    (fC.submoduleMap _).trans (LinearEquiv.ofEq _ _ hC)
  refine ⟨E.trans ((LinearEquiv.prodCongr t1 t2).trans E'.symm), fun x => ?_⟩
  rw [← hE', ← hE]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl
end LA

variable {k : Type} [Field k] {X : TopCat.{0}} {F : Sh X} (r : k →+* End F)

lemma scal_eq (n : ℕ) (V : Opens X) (c : k) (x : H F n V) :
    scal r n V c x = Ext.comp (show Ext _ F n from x) (Ext.mk₀ (r c)) (add_zero n) := rfl

noncomputable def sh (n : ℕ) (V : Opens X) : k →+* AddMonoid.End (H F n V) where
  toFun c := (scal r n V c).hom
  map_one' := by
    ext x
    change scal r n V 1 x = x
    rw [scal_eq, map_one]
    exact Ext.comp_mk₀_id _
  map_mul' c d := by
    ext x
    change scal r n V (c * d) x = scal r n V c (scal r n V d x)
    rw [scal_eq, scal_eq, scal_eq, map_mul, End.mul_def, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_second_deg_zero]
    try rfl
  map_zero' := by
    ext x
    change scal r n V 0 x = 0
    rw [scal_eq, map_zero, Ext.mk₀_zero, Ext.comp_zero]
    try rfl
  map_add' c d := by
    ext x
    change scal r n V (c + d) x = scal r n V c x + scal r n V d x
    rw [scal_eq, scal_eq, scal_eq, map_add, Ext.mk₀_add, Ext.comp_add]
    try rfl

lemma res_scal (n : ℕ) {V W : Opens X} (h : V ≤ W) (c : k) (x : H F n W) :
    res F n h (scal r n W c x) = scal r n V c (res F n h x) := by
  have := (((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) n).map (r c)).naturality
    (homOfLE h).op)
  exact (ConcreteCategory.congr_hom this x).symm

end OMA_H_S

open CategoryTheory Opposite TopologicalSpace OMA.S_mo_357431 Abelian OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_357431.main := by
  intro k _ X X' S S' F F' r r' D n
  letI mX : ∀ n V, Module k (H F n V) := fun n V => Module.compHom _ (sh r n V)
  letI mX' : ∀ n V, Module k (H F' n V) := fun n V => Module.compHom _ (sh r' n V)
  have cov : ∀ (Y : TopCat.{0}) (T : TwoStrata Y), (⊤ : Opens Y) = T.U ⊔ T.N := by
    intro Y T
    refine le_antisymm (fun x _ => ?_) le_top
    by_cases h : x ∈ T.Z
    · exact Or.inr (T.subset h)
    · exact Or.inl h
  let sq : ∀ (Y : TopCat.{0}) (T : TwoStrata Y), (Opens.grothendieckTopology Y).MayerVietorisSquare :=
    fun Y T => Opens.mayerVietorisSquare'
      { X₁ := T.U ⊓ T.N, X₂ := T.U, X₃ := T.N, X₄ := ⊤
        f₁₂ := homOfLE inf_le_left, f₁₃ := homOfLE inf_le_right
        f₂₄ := homOfLE le_top, f₃₄ := homOfLE le_top
        fac := Subsingleton.elim _ _ } (cov Y T) rfl
  let resL : ∀ (n : ℕ) {V W : Opens X} (h : V ≤ W), H F n W →ₗ[k] H F n V := fun n V W h =>
    { toFun := res F n h, map_add' := map_add _, map_smul' := fun c x => res_scal r n h c x }
  let resL' : ∀ (n : ℕ) {V W : Opens X'} (h : V ≤ W), H F' n W →ₗ[k] H F' n V := fun n V W h =>
    { toFun := res F' n h, map_add' := map_add _, map_smul' := fun c x => res_scal r' n h c x }
  let γ : ∀ n, H F n ⊤ →ₗ[k] H F n S.U × H F n S.N := fun n =>
    (resL n le_top).prod (resL n le_top)
  let γ' : ∀ n, H F' n ⊤ →ₗ[k] H F' n S'.U × H F' n S'.N := fun n =>
    (resL' n le_top).prod (resL' n le_top)
  let α : ∀ n, H F n S.U × H F n S.N →ₗ[k] H F n (S.U ⊓ S.N) := fun n =>
    (resL n inf_le_left).comp (LinearMap.fst _ _ _) - (resL n inf_le_right).comp (LinearMap.snd _ _ _)
  let α' : ∀ n, H F' n S'.U × H F' n S'.N →ₗ[k] H F' n (S'.U ⊓ S'.N) := fun n =>
    (resL' n inf_le_left).comp (LinearMap.fst _ _ _) - (resL' n inf_le_right).comp (LinearMap.snd _ _ _)
  let fa : ∀ n, H F n S.U ≃ₗ[k] H F' n S'.U := fun n => { D.a n with map_smul' := D.a_scal n }
  let fb : ∀ n, H F n S.N ≃ₗ[k] H F' n S'.N := fun n => { D.b n with map_smul' := D.b_scal n }
  let fl : ∀ n, H F n (S.U ⊓ S.N) ≃ₗ[k] H F' n (S'.U ⊓ S'.N) := fun n =>
    { D.l n with map_smul' := D.l_scal n }
  let fC : ∀ n, (H F n S.U × H F n S.N) ≃ₗ[k] (H F' n S'.U × H F' n S'.N) := fun n =>
    LinearEquiv.prodCongr (fa n) (fb n)
  have comm : ∀ n z, α' n (fC n z) = fl n (α n z) := by
    intro n z
    change res F' n inf_le_left (D.a n z.1) - res F' n inf_le_right (D.b n z.2)
      = D.l n (res F n inf_le_left z.1 - res F n inf_le_right z.2)
    rw [map_sub, D.a_res, D.b_res]
  have hC : ∀ n, LinearMap.range (γ n) = LinearMap.ker (α n) →
      LinearMap.range (γ' n) = LinearMap.ker (α' n) →
      (LinearMap.range (γ n)).map (fC n : _ →ₗ[k] _) = LinearMap.range (γ' n) := by
    intro n h h'
    rw [h, h']
    ext z
    obtain ⟨w, rfl⟩ := (fC n).surjective z
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
      LinearMap.mem_ker, comm, LinearEquiv.map_eq_zero_iff]
  have ex0 : ∀ (Y : TopCat.{0}) (T : TwoStrata Y) (G : Sh Y) (n : ℕ) (z : H G n T.U × H G n T.N),
      res G n (inf_le_left : T.U ⊓ T.N ≤ T.U) z.1 - res G n (inf_le_right : T.U ⊓ T.N ≤ T.N) z.2 = 0 ↔
      ∃ x : H G n ⊤, (res G n (le_top : T.U ≤ ⊤) x, res G n (le_top : T.N ≤ ⊤) x) = z := by
    intro Y T G n z
    have E := (ShortComplex.ab_exact_iff_function_exact _).1
      (((sq Y T).sequence_exact G n (n+1) rfl).exact 0 (by omega))
    have E' := E ((AddCommGrpCat.biprodIsoProd _ _).inv z)
    have e1 := (sq Y T).fromBiprod_biprodIsoProd_inv_apply G z.1 z.2
    constructor
    · intro h
      obtain ⟨x, hx⟩ := E'.1 (e1.trans h)
      refine ⟨x, ?_⟩
      have hx' : (sq Y T).toBiprod G n x = (AddCommGrpCat.biprodIsoProd _ _).inv z := hx
      exact (AddCommGrpCat.biprodIsoProd _ _).symm.addCommGroupIsoToAddEquiv.injective
        (((sq Y T).toBiprod_apply G x).symm.trans hx')
    · rintro ⟨x, rfl⟩
      refine e1.symm.trans (E'.2 ⟨x, ?_⟩)
      exact (sq Y T).toBiprod_apply G x
  have exC : ∀ n, LinearMap.range (γ n) = LinearMap.ker (α n) := by
    intro n
    ext z
    exact (ex0 X S F n z).symm
  have exC' : ∀ n, LinearMap.range (γ' n) = LinearMap.ker (α' n) := by
    intro n
    ext z
    exact (ex0 X' S' F' n z).symm
  suffices h : ∃ e : H F n ⊤ ≃ₗ[k] H F' n ⊤, ∀ x, γ' n (e x) = fC n (γ n x) by
    obtain ⟨e, he⟩ := h
    refine ⟨e.toAddEquiv, fun c x => e.map_smul c x, fun x => ?_, fun x => ?_⟩
    · exact (congrArg Prod.fst (he x)).symm
    · exact (congrArg Prod.snd (he x)).symm
  cases n with
  | zero =>
    have inj : ∀ (Y : TopCat.{0}) (T : TwoStrata Y) (G : Sh Y) (x : H G 0 ⊤),
        res G 0 (le_top : T.U ≤ ⊤) x = 0 → res G 0 (le_top : T.N ≤ ⊤) x = 0 → x = 0 := by
      intro Y T G x h1 h2
      have h3 : (sq Y T).toBiprod G 0 x = 0 := by
        refine ((sq Y T).toBiprod_apply G x).trans ?_
        change (AddCommGrpCat.biprodIsoProd _ _).inv
          (res G 0 (le_top : T.U ≤ ⊤) x, res G 0 (le_top : T.N ≤ ⊤) x) = 0
        rw [h1, h2]
        exact map_zero _
      have h4 := (sq Y T).biprodAddEquiv_symm_biprodIsoProd_hom_toBiprod_apply G x
      erw [h3, map_zero, map_zero] at h4
      haveI := (sq Y T).shortComplex_shortExact.epi_g
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
      have h5 := (Ext.mk₀_eq_zero_iff _).1 ((Ext.mk₀_comp_mk₀ _ _).symm.trans h4.symm)
      have h6 : f = 0 := (cancel_epi (sq Y T).shortComplex.g).1 (h5.trans Limits.comp_zero.symm)
      rw [h6, Ext.mk₀_zero]
      try rfl
    refine glue (B := PUnit) (B' := PUnit) 0 (γ 0) 0 (γ' 0) ?_ ?_ (LinearEquiv.refl k _) (fC 0)
      ?_ (hC 0 (exC 0) (exC' 0))
    · rw [LinearMap.range_zero, eq_comm, LinearMap.ker_eq_bot']
      intro x hx
      exact inj X S F x (congrArg Prod.fst hx) (congrArg Prod.snd hx)
    · rw [LinearMap.range_zero, eq_comm, LinearMap.ker_eq_bot']
      intro x hx
      exact inj X' S' F' x (congrArg Prod.fst hx) (congrArg Prod.snd hx)
    · ext z
      simp
  | succ m =>
    have dl : ∀ (Y : TopCat.{0}) (T : TwoStrata Y) (G : Sh Y) (s : k →+* End G) (c : k)
        (x : H G m (T.U ⊓ T.N)),
        (sq Y T).δ G m (m+1) rfl (scal s m (T.U ⊓ T.N) c x)
          = scal s (m+1) ⊤ c ((sq Y T).δ G m (m+1) rfl x) := by
      intro Y T G s c x
      exact ((sq Y T).shortComplex_shortExact.extClass.comp_assoc_of_third_deg_zero
        (show Ext _ G m from x) (Ext.mk₀ (s c)) (by omega)).symm
    let β : H F m (S.U ⊓ S.N) →ₗ[k] H F (m+1) ⊤ :=
      { toFun := (sq X S).δ F m (m+1) rfl, map_add' := map_add _, map_smul' := dl X S F r }
    let β' : H F' m (S'.U ⊓ S'.N) →ₗ[k] H F' (m+1) ⊤ :=
      { toFun := (sq X' S').δ F' m (m+1) rfl, map_add' := map_add _, map_smul' := dl X' S' F' r' }
    have ex1 : ∀ (Y : TopCat.{0}) (T : TwoStrata Y) (G : Sh Y) (y : H G m (T.U ⊓ T.N)),
        (sq Y T).δ G m (m+1) rfl y = 0 ↔ ∃ z : H G m T.U × H G m T.N,
          res G m (inf_le_left : T.U ⊓ T.N ≤ T.U) z.1 - res G m (inf_le_right : T.U ⊓ T.N ≤ T.N) z.2 = y := by
      intro Y T G y
      have E := (ShortComplex.ab_exact_iff_function_exact _).1
        (((sq Y T).sequence_exact G m (m+1) rfl).exact 1 (by omega))
      refine (E y).trans ⟨?_, ?_⟩
      · rintro ⟨w, hw⟩
        obtain ⟨z, rfl⟩ : ∃ z, (AddCommGrpCat.biprodIsoProd _ _).inv z = w :=
          ⟨(AddCommGrpCat.biprodIsoProd _ _).hom w, Iso.hom_inv_id_apply _ _⟩
        exact ⟨z, ((sq Y T).fromBiprod_biprodIsoProd_inv_apply G z.1 z.2).symm.trans hw⟩
      · rintro ⟨z, hz⟩
        exact ⟨(AddCommGrpCat.biprodIsoProd _ _).inv z,
          ((sq Y T).fromBiprod_biprodIsoProd_inv_apply G z.1 z.2).trans hz⟩
    have ex2 : ∀ (Y : TopCat.{0}) (T : TwoStrata Y) (G : Sh Y) (x : H G (m+1) ⊤),
        (res G (m+1) (le_top : T.U ≤ ⊤) x = 0 ∧ res G (m+1) (le_top : T.N ≤ ⊤) x = 0) ↔
          ∃ y, (sq Y T).δ G m (m+1) rfl y = x := by
      intro Y T G x
      have E := (ShortComplex.ab_exact_iff_function_exact _).1
        (((sq Y T).sequence_exact G m (m+1) rfl).exact 2 (by omega))
      refine Iff.trans ?_ (E x)
      change _ ↔ (sq Y T).toBiprod G (m+1) x = 0
      refine Iff.trans ?_ (Iff.of_eq (congrArg (· = 0) ((sq Y T).toBiprod_apply G x))).symm
      constructor
      · rintro ⟨h1, h2⟩
        change (AddCommGrpCat.biprodIsoProd _ _).inv
          (res G (m+1) (le_top : T.U ≤ ⊤) x, res G (m+1) (le_top : T.N ≤ ⊤) x) = 0
        rw [h1, h2]
        exact map_zero _
      · intro h
        have : (res G (m+1) (le_top : T.U ≤ ⊤) x, res G (m+1) (le_top : T.N ≤ ⊤) x) = 0 :=
          (AddCommGrpCat.biprodIsoProd _ _).symm.addCommGroupIsoToAddEquiv.injective
            (h.trans (map_zero (AddCommGrpCat.biprodIsoProd _ _).symm.addCommGroupIsoToAddEquiv).symm)
        exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have kb : LinearMap.ker β = LinearMap.range (α m) := by
      ext y
      exact ex1 X S F y
    have kb' : LinearMap.ker β' = LinearMap.range (α' m) := by
      ext y
      exact ex1 X' S' F' y
    refine glue β (γ (m+1)) β' (γ' (m+1)) ?_ ?_ (fl m) (fC (m+1)) ?_ (hC _ (exC _) (exC' _))
    · ext x
      exact ((ex2 X S F x).symm.trans Prod.mk_eq_zero.symm)
    · ext x
      exact ((ex2 X' S' F' x).symm.trans Prod.mk_eq_zero.symm)
    · rw [kb, kb']
      ext z
      rw [Submodule.mem_map_equiv]
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨fC m w, by rw [comm, hw, LinearEquiv.apply_symm_apply]⟩
      · rintro ⟨w, hw⟩
        refine ⟨(fC m).symm w, (fl m).injective ?_⟩
        rw [← comm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hw]
