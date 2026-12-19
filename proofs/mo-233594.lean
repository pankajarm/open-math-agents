import OMAStatements.S_mo_233594
import Mathlib
-- Credit: @pankajarm

open CategoryTheory AlgebraicTopology AlgebraicTopology.DoldKan Opposite

namespace X271A
open OMA.S_mo_233594

universe u

section bridge
variable {R : Type u} [CommRing R] (C : SimplicialChainComplex R)

noncomputable def rowSO (p : ℕ) : SimplicialObject (ModuleCat.{u} R) where
  obj Δ := ModuleCat.of R (C.obj p Δ.unop.len)
  map f := ModuleCat.ofHom (C.map p f.unop.toOrderHom)
  map_id Δ := by
    ext x
    show C.map p (𝟙 Δ.unop : Δ.unop ⟶ Δ.unop).toOrderHom x = x
    rw [SimplexCategory.id_toOrderHom, C.map_id]; rfl
  map_comp f g := by
    ext x
    show C.map p (g.unop ≫ f.unop).toOrderHom x =
      C.map p g.unop.toOrderHom (C.map p f.unop.toOrderHom x)
    rw [SimplexCategory.comp_toOrderHom, C.map_comp]; rfl

theorem codegen_val (n : ℕ) (i : Fin (n + 1)) (k : Fin (n + 2)) :
    (codegen n i k).val = if k.val ≤ i.val then k.val else k.val - 1 := by
  change (if h : k.val ≤ i.val then (⟨k.val, _⟩ : Fin (n + 1)) else ⟨k.val - 1, _⟩).val = _
  split_ifs <;> rfl

theorem coface_val (q : ℕ) (i : Fin (q + 2)) (k : Fin (q + 1)) :
    (coface q i k).val = if k.val < i.val then k.val else k.val + 1 := by
  change (i.succAbove k).val = _
  unfold Fin.succAbove
  by_cases h : k.val < i.val
  · have hlt : k.castSucc < i := Fin.lt_def.mpr (by simpa using h)
    simp [hlt, h]
  · have hnlt : ¬ k.castSucc < i := fun hc => h (by simpa [Fin.lt_def] using hc)
    simp [hnlt, h]

theorem sigma_toOrderHom (n : ℕ) (i : Fin (n + 1)) :
    (SimplexCategory.σ i).toOrderHom = codegen n i := by
  ext k
  rw [codegen_val]
  show (i.predAbove k).val = _
  unfold Fin.predAbove
  split_ifs with h1 h2 h2
  · simp only [Fin.lt_def, Fin.val_castSucc] at h1; omega
  · simp [Fin.val_pred]
  · simp
  · simp only [Fin.lt_def, Fin.val_castSucc, not_lt] at h1; omega

theorem delta_toOrderHom (n : ℕ) (i : Fin (n + 2)) :
    (SimplexCategory.δ i).toOrderHom = coface n i := by
  ext k
  simp [SimplexCategory.δ, coface]

theorem rowSO_σ (p n : ℕ) (i : Fin (n + 1)) (y : C.obj p n) :
    ((rowSO C p).σ i).hom y = C.degen p n i y := by
  show C.map p (SimplexCategory.σ i).toOrderHom y = _
  rw [sigma_toOrderHom]; rfl

theorem rowSO_δ (p n : ℕ) (i : Fin (n + 2)) (y : C.obj p (n + 1)) :
    ((rowSO C p).δ i).hom y = C.face p n i y := by
  show C.map p (SimplexCategory.δ i).toOrderHom y = _
  rw [delta_toOrderHom]; rfl

theorem negpow_smul {M : Type*} [AddCommGroup M] [Module R M] (k : ℕ) (x : M) :
    ((-1 : ℤ) ^ k • x) = ((-1 : R) ^ k • x) := by
  rw [← Int.cast_smul_eq_zsmul R]; simp

theorem rowSO_d (p n : ℕ) (y : C.obj p (n + 1)) :
    (HomologicalComplex.d (AlternatingFaceMapComplex.obj (rowSO C p)) (n + 1) n).hom y = C.dh p n y := by
  rw [AlternatingFaceMapComplex.obj_d_eq]
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply, SimplicialChainComplex.dh]
  erw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [LinearMap.smul_apply, rowSO_δ]
  exact negpow_smul _ _

theorem rowSO_d' (p n : ℕ) (y : (AlternatingFaceMapComplex.obj (rowSO C p)).X (n + 1)) :
    (HomologicalComplex.d (AlternatingFaceMapComplex.obj (rowSO C p)) (n + 1) n).hom y =
      C.dh p n y := rowSO_d C p n y

end bridge

section rowexact
variable {R : Type u} [CommRing R] (C : SimplicialChainComplex R)

theorem P_degen_zero (p m k : ℕ) (hk : m + 1 ≤ k) (z : C.obj p (m + 1))
    (hz : z ∈ degenComponent C p (m + 1)) :
    ((P (X := rowSO C p) k).f (m + 1)).hom z = 0 := by
  change z ∈ ⨆ i : Fin (m + 1), LinearMap.range (C.degen p m i) at hz
  refine Submodule.iSup_induction (fun i => LinearMap.range (C.degen p m i))
    (motive := fun z => ((P (X := rowSO C p) k).f (m + 1)).hom z = 0) hz ?_ ?_ ?_
  · intro i x hx
    obtain ⟨y, rfl⟩ := hx
    rw [← rowSO_σ]
    have h := σ_comp_P_eq_zero (rowSO C p) (q := k) i (by omega)
    exact congrArg (fun f => ModuleCat.Hom.hom f y) h
  · exact map_zero _
  · intro x y hx hy
    exact ((((P (X := rowSO C p) k).f (m + 1)).hom).map_add x y).trans (by rw [hx, hy, add_zero])

theorem Q_degen (p m k : ℕ) (w : C.obj p (m + 2)) :
    ((Q (X := rowSO C p) k).f (m + 2)).hom w ∈ degenComponent C p (m + 2) := by
  rw [decomposition_Q]
  change _ ∈ ⨆ i : Fin (m + 2), LinearMap.range (C.degen p (m + 1) i)
  simp only [ModuleCat.hom_sum]
  erw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  refine Submodule.mem_iSup_of_mem (Fin.rev i) ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [rowSO_σ]
  exact ⟨_, rfl⟩

theorem row_exact (p m : ℕ) (z : C.obj p (m + 1)) (hz : z ∈ degenComponent C p (m + 1))
    (hd : C.dh p m z = 0) : ∃ w ∈ degenComponent C p (m + 2), C.dh p (m + 1) w = z := by
  have hP := P_degen_zero C p m (m + 1) le_rfl z hz
  have hc := (homotopyPToId (rowSO C p) (m + 1)).comm (m + 1)
  rw [dNext_eq _ (ComplexShape.down_mk (m + 1) m rfl),
    prevD_eq _ (ComplexShape.down_mk (m + 2) (m + 1) rfl)] at hc
  let z' : (AlternatingFaceMapComplex.obj (rowSO C p)).X (m + 1) := z
  have hc' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) z'
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
    LinearMap.comp_apply, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_coe, id_eq] at hc'
  rw [rowSO_d' C p m z', rowSO_d' C p (m + 1)] at hc'
  let hm : C.obj p m →ₗ[R] C.obj p (m + 1) := ((homotopyPToId (rowSO C p) (m + 1)).hom m (m + 1)).hom
  let hm2 : C.obj p (m + 1) →ₗ[R] C.obj p (m + 2) :=
    ((homotopyPToId (rowSO C p) (m + 1)).hom (m + 1) (m + 2)).hom
  let P1 : C.obj p (m + 1) →ₗ[R] C.obj p (m + 1) := ((P (X := rowSO C p) (m + 1)).f (m + 1)).hom
  let w0 : C.obj p (m + 2) := hm2 z
  have hc2 : P1 z = (hm (C.dh p m z) + C.dh p (m + 1) w0) + z := hc'
  have h0 : hm 0 = 0 := map_zero hm
  have hP1 : P1 z = 0 := hP
  rw [hP1, hd, h0, zero_add] at hc2
  have hdw0 : C.dh p (m + 1) w0 = -z := by
    rw [eq_neg_iff_add_eq_zero]; exact hc2.symm
  let Qm : C.obj p (m + 2) →ₗ[R] C.obj p (m + 2) := ((Q (X := rowSO C p) (m + 1)).f (m + 2)).hom
  let Pm : C.obj p (m + 2) →ₗ[R] C.obj p (m + 2) := ((P (X := rowSO C p) (m + 1)).f (m + 2)).hom
  refine ⟨Qm (-w0), Q_degen C p m (m + 1) (-w0), ?_⟩
  have hPQ : Pm (-w0) + Qm (-w0) = -w0 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (P_add_Q_f (X := rowSO C p) (m + 1) (m + 2))) (-w0 : C.obj p (m + 2))
  have hcomm : C.dh p (m + 1) (Pm (-w0)) = P1 (C.dh p (m + 1) (-w0)) := by
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((P (X := rowSO C p) (m + 1)).comm (m + 2) (m + 1))) (-w0 : C.obj p (m + 2))
    rw [← rowSO_d' C p (m + 1) (Pm (-w0)), ← rowSO_d' C p (m + 1) (-w0)]
    exact h
  have e1 : Qm (-w0) = -w0 - Pm (-w0) := by
    exact eq_sub_of_add_eq' hPQ
  rw [e1, map_sub, hcomm, map_neg, hdw0, neg_neg, hP1, sub_zero]

end rowexact

section casts
variable {R : Type u} [CommRing R] (C : SimplicialChainComplex R)

theorem objCast_trans (p : ℕ) {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : C.obj p a) :
    C.objCast p h2 (C.objCast p h1 x) = C.objCast p (h1.trans h2) x := by
  subst h1; subst h2; rfl

theorem objCast_self (p : ℕ) {a : ℕ} (h : a = a) (x : C.obj p a) : C.objCast p h x = x := rfl

theorem dv_objCast (p : ℕ) {a b : ℕ} (h : a = b) (x : C.obj (p + 1) a) :
    C.dv p b (C.objCast (p + 1) h x) = C.objCast p h (C.dv p a x) := by
  subst h; rfl

theorem dh_objCast (p : ℕ) {a b : ℕ} (h : a = b) (h' : a + 1 = b + 1) (x : C.obj p (a + 1)) :
    C.dh p b (C.objCast p h' x) = C.objCast p h (C.dh p a x) := by
  subst h; rfl

theorem objCast_degen (p : ℕ) {a b : ℕ} (h : a = b) {x : C.obj p a}
    (hx : x ∈ degenComponent C p a) : C.objCast p h x ∈ degenComponent C p b := by
  subst h; exact hx

theorem objCast_degen_iff (p : ℕ) {a b : ℕ} (h : a = b) (x : C.obj p a) :
    C.objCast p h x ∈ degenComponent C p b ↔ x ∈ degenComponent C p a := by
  subst h; rfl

theorem tot2Diff_get (n : ℕ) (x : Tot2Obj C (n + 1)) (p : Fin (n + 1)) (q : ℕ)
    (h : p.val + q = n) :
    C.objCast p.val (show n - p.val = q by omega) (tot2Diff C n x p) =
      C.dv p.val q (C.objCast (p.val + 1) (show n + 1 - p.succ.val = q by simp; omega) (x p.succ)) +
      (-1 : R) ^ p.val • C.dh p.val q
        (C.objCast p.val (show n + 1 - p.castSucc.val = q + 1 by simp; omega) (x p.castSucc)) := by
  show C.objCast p.val _ (C.dv p.val (n - p.val) (C.objCast (p.val + 1) _ (x p.succ)) +
      ((-1 : R) ^ p.val) • C.dh p.val (n - p.val) (C.objCast p.val _ (x p.castSucc))) = _
  rw [map_add, map_smul, ← dv_objCast, ← dh_objCast C p.val (show n - p.val = q by omega)
    (show n - p.val + 1 = q + 1 by omega), objCast_trans, objCast_trans]

end casts

section degacyc
variable {R : Type u} [CommRing R] (C : SimplicialChainComplex R)

theorem degen_zero (p : ℕ) (x : C.obj p 0) (hx : x ∈ degenComponent C p 0) : x = 0 :=
  (Submodule.mem_bot R).1 hx

theorem negOnePow_mul_self (j : ℕ) : ((-1 : R) ^ j) * ((-1 : R) ^ j) = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; simp

theorem single_mem (n j : ℕ) (hj : j < n + 1) (v : C.obj j (n - j))
    (hv : v ∈ degenComponent C j (n - j)) :
    (Pi.single (⟨j, hj⟩ : Fin (n + 1)) v : Tot2Obj C n) ∈ DegenSubmodule C n := by
  intro p
  by_cases h : p = ⟨j, hj⟩
  · subst h; rw [Pi.single_eq_same]; exact hv
  · rw [Pi.single_eq_of_ne h]; exact Submodule.zero_mem _

theorem tot2_dd (n : ℕ) (x : Tot2Obj C (n + 2)) : tot2Diff C n (tot2Diff C (n + 1) x) = 0 :=
  LinearMap.congr_fun ((Tot2Fat C).d_comp_d n) x

theorem tot2Diff_mem (n : ℕ) (x : Tot2Obj C (n + 1)) (hx : x ∈ DegenSubmodule C (n + 1)) :
    tot2Diff C n x ∈ DegenSubmodule C n :=
  (degenDiff C n ⟨x, hx⟩).2

theorem stair_step (N j : ℕ) (hjN : j ≤ N) (x : Tot2Obj C (N + 1))
    (hx : x ∈ DegenSubmodule C (N + 1)) (hc : tot2Diff C N x = 0)
    (hz : ∀ p : Fin (N + 2), j + 1 ≤ p.val → x p = 0) :
    ∃ W ∈ DegenSubmodule C (N + 2), ∀ p : Fin (N + 2), j ≤ p.val → tot2Diff C (N + 1) W p = x p := by
  let pj : Fin (N + 2) := ⟨j, by omega⟩
  have hq : N + 1 - j = (N - j) + 1 := by omega
  let z : C.obj j ((N - j) + 1) := C.objCast j hq (x pj)
  have hzm : z ∈ degenComponent C j ((N - j) + 1) := objCast_degen C j hq (hx pj)
  have hdz : C.dh j (N - j) z = 0 := by
    have h1 := tot2Diff_get C N x ⟨j, by omega⟩ (N - j) (by simp; omega)
    rw [hc] at h1
    have hs : x (Fin.succ ⟨j, by omega⟩) = 0 := hz _ (by simp)
    rw [hs, map_zero, map_zero, zero_add] at h1
    simp only [Pi.zero_apply, map_zero] at h1
    have h2 := congrArg (fun t => ((-1 : R) ^ j) • t) h1
    simp only [smul_zero, smul_smul, negOnePow_mul_self, one_smul] at h2
    exact h2.symm
  obtain ⟨w, hw, hdw⟩ := row_exact C j (N - j) z hzm hdz
  have hq2 : N - j + 2 = N + 2 - j := by omega
  let v : C.obj j (N + 2 - j) := C.objCast j hq2 (((-1 : R) ^ j) • w)
  have hv : v ∈ degenComponent C j (N + 2 - j) :=
    objCast_degen C j hq2 (Submodule.smul_mem _ _ hw)
  refine ⟨Pi.single (⟨j, by omega⟩ : Fin (N + 3)) v, single_mem C (N + 2) j (by omega) v hv, ?_⟩
  intro p hp
  have hsucc : (Pi.single (⟨j, by omega⟩ : Fin (N + 3)) v : Tot2Obj C (N + 2)) p.succ = 0 :=
    Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega) _
  show C.dv p.val (N + 1 - p.val) (C.objCast (p.val + 1) _ _) +
      ((-1 : R) ^ p.val) • C.dh p.val (N + 1 - p.val) (C.objCast p.val _ _) = _
  rw [hsucc, map_zero, map_zero, zero_add]
  rcases Nat.lt_or_ge j p.val with hlt | hge
  · have hcs : (Pi.single (⟨j, by omega⟩ : Fin (N + 3)) v : Tot2Obj C (N + 2)) p.castSucc = 0 :=
      Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega) _
    rw [hcs, map_zero, map_zero, smul_zero, hz p hlt]
  · obtain ⟨pv, hpv⟩ := p
    have hpj : pv = j := by simp at hp hge; omega
    subst hpj
    have hcs : (Pi.single (⟨pv, by omega⟩ : Fin (N + 3)) v : Tot2Obj C (N + 2))
        (Fin.castSucc ⟨pv, hpv⟩) = v := Pi.single_eq_same _ _
    rw [hcs]
    show ((-1 : R) ^ pv) • C.dh pv (N + 1 - pv) (C.objCast pv _ (C.objCast pv hq2 (((-1 : R) ^ pv) • w))) = _
    rw [objCast_trans, map_smul, map_smul, dh_objCast C pv (show N - pv + 1 = N + 1 - pv by omega), hdw,
      smul_smul, negOnePow_mul_self, one_smul, objCast_trans]
    rfl

theorem degen_acyclic_succ (N : ℕ) (x : Tot2Obj C (N + 1)) (hx : x ∈ DegenSubmodule C (N + 1))
    (hc : tot2Diff C N x = 0) : ∃ y ∈ DegenSubmodule C (N + 2), tot2Diff C (N + 1) y = x := by
  suffices H : ∀ j, ∀ x : Tot2Obj C (N + 1), x ∈ DegenSubmodule C (N + 1) → tot2Diff C N x = 0 →
      (∀ p : Fin (N + 2), j ≤ p.val → x p = 0) →
      ∃ y ∈ DegenSubmodule C (N + 2), tot2Diff C (N + 1) y = x from
    H (N + 2) x hx hc (fun p hp => absurd p.isLt (by omega))
  intro j
  induction j with
  | zero =>
    intro x _ _ hz
    have : x = 0 := funext fun p => hz p (Nat.zero_le _)
    exact ⟨0, Submodule.zero_mem _, by rw [this, map_zero]⟩
  | succ j ih =>
    intro x hx hc hz
    rcases Nat.lt_or_ge N j with hNj | hjN
    · refine ih x hx hc (fun p hp => ?_)
      have hp1 : p.val = N + 1 := by have := p.isLt; omega
      have := hx p
      have h0 : N + 1 - p.val = 0 := by omega
      exact (objCast_degen_iff C p.val h0 (x p)).1 (by
        rw [degen_zero C p.val (C.objCast p.val h0 (x p)) (objCast_degen C p.val h0 this)]
        exact Submodule.zero_mem _) |> fun hm => by
          have := degen_zero C p.val _ (objCast_degen C p.val h0 this)
          exact (LinearEquiv.map_eq_zero_iff _).1 this
    · obtain ⟨W, hW, hWx⟩ := stair_step C N j hjN x hx hc hz
      set V := tot2Diff C (N + 1) W
      have hV : V ∈ DegenSubmodule C (N + 1) := tot2Diff_mem C (N + 1) W hW
      obtain ⟨y', hy', hy'x⟩ := ih (x - V) (Submodule.sub_mem _ hx hV)
        (by rw [map_sub, hc, tot2_dd, sub_zero]) (fun p hp => by
          show x p - V p = 0
          rw [hWx p hp, sub_self])
      refine ⟨y' + W, Submodule.add_mem _ hy' hW, ?_⟩
      rw [map_add, hy'x, sub_add_cancel]

theorem degen_subsingleton (n : ℕ) : Subsingleton (Homology (DegenComplex C) n) := by
  have key : ∀ a : Homology (DegenComplex C) n, a = 0 := by
    intro a
    induction a using Submodule.Quotient.induction_on with
    | _ x =>
      show Submodule.Quotient.mk x = (0 : (DegenComplex C).cycles n ⧸ (DegenComplex C).boundaries n)
      rw [Submodule.Quotient.mk_eq_zero]
      cases n with
      | zero =>
        have hx0 : x = 0 := by
          apply Subtype.ext; apply Subtype.ext
          funext p
          have hp : p = 0 := Fin.ext (by have := p.isLt; simp only [Fin.val_zero]; omega)
          subst hp
          exact degen_zero C 0 _ (x.1.2 0)
        rw [hx0]; exact Submodule.zero_mem _
      | succ N =>
        obtain ⟨⟨x, hxD⟩, hxc⟩ := x
        have hc : tot2Diff C N x = 0 := by
          have h2 : degenDiff C N ⟨x, hxD⟩ = 0 := hxc
          exact congrArg Subtype.val h2
        obtain ⟨y, hy, hyx⟩ := degen_acyclic_succ C N x hxD hc
        exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  exact ⟨fun a b => by rw [key a, key b]⟩

end degacyc

section homgen
variable {R : Type u} [CommRing R]

theorem homologyMap_mk {X Y : ChainComplex R} (φ : ChainMap X Y) (n : ℕ) (x : X.cycles n) :
    φ.homologyMap n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨φ.f n x.1, (by
        cases n with
        | zero => trivial
        | succ m =>
          change Y.d m (φ.f (m + 1) x.1) = 0
          have h := LinearMap.congr_fun (φ.comm m) x.1
          change Y.d m (φ.f (m + 1) x.1) = φ.f m (X.d m x.1) at h
          rw [h]
          have hx : X.d m x.1 = 0 := x.2
          rw [hx, map_zero])⟩ := rfl

noncomputable def homIso {X Y : ChainComplex R} (e : ChainIso X Y) (n : ℕ) :
    Homology X n ≃ₗ[R] Homology Y n :=
  LinearEquiv.ofLinear (e.toFun.homologyMap n) (e.invFun.homologyMap n)
    (by
      refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
      show e.toFun.homologyMap n (e.invFun.homologyMap n (Submodule.Quotient.mk x)) =
        Submodule.Quotient.mk x
      rw [homologyMap_mk, homologyMap_mk]
      congr 1
      exact Subtype.ext (e.right_inv n x.1))
    (by
      refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
      show e.invFun.homologyMap n (e.toFun.homologyMap n (Submodule.Quotient.mk x)) =
        Submodule.Quotient.mk x
      rw [homologyMap_mk, homologyMap_mk]
      congr 1
      exact Subtype.ext (e.left_inv n x.1))

/-- a chain map with an inverse family of linear maps is a chain iso -/
def chainIsoOfInv {X Y : ChainComplex R} (φ : ChainMap X Y) (ψ : ∀ n, Y.obj n →ₗ[R] X.obj n)
    (h1 : ∀ n x, ψ n (φ.f n x) = x) (h2 : ∀ n y, φ.f n (ψ n y) = y) : ChainIso X Y where
  toFun := φ
  invFun := {
    f := ψ
    comm := fun n => by
      ext y
      simp only [LinearMap.comp_apply]
      have := LinearMap.congr_fun (φ.comm n) (ψ (n + 1) y)
      simp only [LinearMap.comp_apply] at this
      calc X.d n (ψ (n + 1) y) = ψ n (φ.f n (X.d n (ψ (n + 1) y))) := (h1 _ _).symm
        _ = ψ n (Y.d n (φ.f (n + 1) (ψ (n + 1) y))) := by rw [this]
        _ = ψ n (Y.d n y) := by rw [h2] }
  left_inv := h1
  right_inv := h2

def chainIsoSymm {X Y : ChainComplex R} (e : ChainIso X Y) : ChainIso Y X :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

end homgen

section quasi
variable {R : Type u} [CommRing R] (C : SimplicialChainComplex R)

theorem degen_exact (n : ℕ) (e : Tot2Obj C n) (he : e ∈ DegenSubmodule C n)
    (hc : e ∈ (Tot2Fat C).cycles n) : ∃ u ∈ DegenSubmodule C (n + 1), tot2Diff C n u = e := by
  cases n with
  | zero =>
    have : e = 0 := funext fun p => by
      have hp : p = 0 := Fin.ext (by have := p.isLt; simp only [Fin.val_zero]; omega)
      subst hp
      exact degen_zero C 0 _ (he 0)
    exact ⟨0, Submodule.zero_mem _, by rw [this, map_zero]⟩
  | succ N =>
    have hc' : tot2Diff C N e = 0 := hc
    exact degen_acyclic_succ C N e he hc'

theorem proj_bij (n : ℕ) : Function.Bijective ((tot2NormProj C).homologyMap n) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    induction a using Submodule.Quotient.induction_on with
    | _ x =>
      have ha2 : (tot2NormProj C).homologyMap n (Submodule.Quotient.mk x) = 0 := ha
      rw [homologyMap_mk] at ha2
      show Submodule.Quotient.mk x = (0 : (Tot2Fat C).cycles n ⧸ (Tot2Fat C).boundaries n)
      rw [Submodule.Quotient.mk_eq_zero]
      have ha' : (⟨(tot2NormProj C).f n x.1, _⟩ : (Tot2Norm C).cycles n) ∈ (Tot2Norm C).boundaries n :=
        (Submodule.Quotient.mk_eq_zero _).1 ha2
      obtain ⟨v, hv⟩ := ha'
      induction v using Submodule.Quotient.induction_on with
      | _ w =>
        let x1 : Tot2Obj C n := x.1
        have hv' : Submodule.Quotient.mk (p := DegenSubmodule C n) (tot2Diff C n w) =
            Submodule.Quotient.mk (p := DegenSubmodule C n) x1 := hv
        rw [Submodule.Quotient.eq] at hv'
        have hcyc : tot2Diff C n w - x1 ∈ (Tot2Fat C).cycles n := by
          cases n with
          | zero => trivial
          | succ N =>
            show tot2Diff C N (tot2Diff C (N + 1) w - x1) = 0
            have hx : tot2Diff C N x1 = 0 := x.2
            rw [map_sub, tot2_dd, hx, sub_zero]
        obtain ⟨u, _, hu⟩ := degen_exact C n _ hv' hcyc
        refine ⟨w - u, ?_⟩
        show tot2Diff C n (w - u) = x1
        rw [map_sub, hu]; abel
  · intro a
    induction a using Submodule.Quotient.induction_on with
    | _ u =>
      obtain ⟨u, hu⟩ := u
      induction u using Submodule.Quotient.induction_on with
      | _ y =>
        cases n with
        | zero =>
          exact ⟨Submodule.Quotient.mk ⟨y, trivial⟩, rfl⟩
        | succ N =>
          have hdy : tot2Diff C N y ∈ DegenSubmodule C N := by
            have h1 : Submodule.Quotient.mk (p := DegenSubmodule C N) (tot2Diff C N y) = 0 := hu
            exact (Submodule.Quotient.mk_eq_zero _).1 h1
          have hcyc : tot2Diff C N y ∈ (Tot2Fat C).cycles N := by
            cases N with
            | zero => trivial
            | succ M => show tot2Diff C M (tot2Diff C (M + 1) y) = 0; exact tot2_dd C M y
          obtain ⟨z, hz, hzy⟩ := degen_exact C N _ hdy hcyc
          have hyc : y - z ∈ (Tot2Fat C).cycles (N + 1) := by
            show tot2Diff C N (y - z) = 0
            rw [map_sub, hzy, sub_self]
          refine ⟨Submodule.Quotient.mk ⟨y - z, hyc⟩, ?_⟩
          rw [homologyMap_mk]
          congr 1
          apply Subtype.ext
          show Submodule.Quotient.mk (y - z) = Submodule.Quotient.mk y
          rw [Submodule.Quotient.eq]
          simpa using Submodule.neg_mem _ hz

end quasi

section tot1
variable {R : Type u} [CommRing R] (C : SimplicialChainComplex R)

def insL (n p q : ℕ) (h : p + q = n) : C.obj p q →ₗ[R] Tot2Obj C n :=
  (LinearMap.single R (fun p : Fin (n + 1) => C.obj p.val (n - p.val)) (⟨p, by omega⟩ : Fin (n + 1))).comp
    (C.objCast p (show q = n - p by omega)).toLinearMap

theorem insL_ne (n p q : ℕ) (h : p + q = n) (v : C.obj p q) (p' : Fin (n + 1)) (hne : p'.val ≠ p) :
    insL C n p q h v p' = 0 :=
  Pi.single_eq_of_ne (fun e => hne (by rw [e])) _

theorem insL_same (n p q : ℕ) (h : p + q = n) (v : C.obj p q) (hp : p < n + 1) :
    insL C n p q h v ⟨p, hp⟩ = C.objCast p (show q = n - p by omega) v :=
  Pi.single_eq_same _ _

theorem tot2Diff_ins_ss (n p0 q0 : ℕ) (h : (p0 + 1) + (q0 + 1) = n + 1) (v : C.obj (p0 + 1) (q0 + 1)) :
    tot2Diff C n (insL C (n + 1) (p0 + 1) (q0 + 1) h v) =
      insL C n p0 (q0 + 1) (by omega) (C.dv p0 (q0 + 1) v) +
      insL C n (p0 + 1) q0 (by omega) (((-1 : R) ^ (p0 + 1)) • C.dh (p0 + 1) q0 v) := by
  funext p'
  obtain ⟨pv, hpv⟩ := p'
  show C.dv pv (n - pv) (C.objCast (pv + 1) _ (insL C (n + 1) (p0 + 1) (q0 + 1) h v ⟨pv + 1, by omega⟩)) +
      ((-1 : R) ^ pv) • C.dh pv (n - pv) (C.objCast pv _ (insL C (n + 1) (p0 + 1) (q0 + 1) h v ⟨pv, by omega⟩)) =
    insL C n p0 (q0 + 1) _ (C.dv p0 (q0 + 1) v) ⟨pv, hpv⟩ +
      insL C n (p0 + 1) q0 _ (((-1 : R) ^ (p0 + 1)) • C.dh (p0 + 1) q0 v) ⟨pv, hpv⟩
  by_cases h1 : pv = p0
  · subst h1
    rw [insL_same, insL_ne C (n + 1) _ _ h v ⟨pv, _⟩ (by simp), insL_same,
      insL_ne C n _ _ _ _ ⟨pv, hpv⟩ (by simp), map_zero, map_zero, smul_zero, add_zero, add_zero,
      objCast_trans, dv_objCast]
  · by_cases h2 : pv = p0 + 1
    · subst h2
      rw [insL_ne C (n + 1) _ _ h v ⟨p0 + 1 + 1, _⟩ (by simp), insL_same,
        insL_ne C n _ _ _ _ ⟨p0 + 1, hpv⟩ (by simp), insL_same, map_zero, map_zero, zero_add,
        zero_add, objCast_trans, map_smul,
        dh_objCast C (p0 + 1) (show q0 = n - (p0 + 1) by omega)]
    · rw [insL_ne C (n + 1) _ _ h v ⟨pv + 1, _⟩ (by simp; omega),
        insL_ne C (n + 1) _ _ h v ⟨pv, _⟩ (by simp; omega),
        insL_ne C n _ _ _ _ ⟨pv, hpv⟩ (by simp; omega), insL_ne C n _ _ _ _ ⟨pv, hpv⟩ (by simp; omega)]
      simp

theorem tot2Diff_ins_s0 (n p0 : ℕ) (h : (p0 + 1) + 0 = n + 1) (v : C.obj (p0 + 1) 0) :
    tot2Diff C n (insL C (n + 1) (p0 + 1) 0 h v) = insL C n p0 0 (by omega) (C.dv p0 0 v) := by
  funext p'
  obtain ⟨pv, hpv⟩ := p'
  show C.dv pv (n - pv) (C.objCast (pv + 1) _ (insL C (n + 1) (p0 + 1) 0 h v ⟨pv + 1, by omega⟩)) +
      ((-1 : R) ^ pv) • C.dh pv (n - pv) (C.objCast pv _ (insL C (n + 1) (p0 + 1) 0 h v ⟨pv, by omega⟩)) =
    insL C n p0 0 _ (C.dv p0 0 v) ⟨pv, hpv⟩
  have hpn : p0 = n := by omega
  subst hpn
  have hpv' : pv ≤ p0 := by omega
  rw [insL_ne C (p0 + 1) _ _ h v ⟨pv, _⟩ (by simp; omega), map_zero, map_zero, smul_zero, add_zero]
  by_cases h1 : pv = p0
  · subst h1
    rw [insL_same, insL_same, objCast_trans, dv_objCast]
  · rw [insL_ne C (p0 + 1) _ _ h v ⟨pv + 1, _⟩ (by simp; omega), insL_ne C p0 _ _ _ _ ⟨pv, hpv⟩ (by simp; omega),
      map_zero, map_zero]

theorem tot2Diff_ins_0s (n q0 : ℕ) (h : 0 + (q0 + 1) = n + 1) (v : C.obj 0 (q0 + 1)) :
    tot2Diff C n (insL C (n + 1) 0 (q0 + 1) h v) = insL C n 0 q0 (by omega) (C.dh 0 q0 v) := by
  funext p'
  obtain ⟨pv, hpv⟩ := p'
  show C.dv pv (n - pv) (C.objCast (pv + 1) _ (insL C (n + 1) 0 (q0 + 1) h v ⟨pv + 1, by omega⟩)) +
      ((-1 : R) ^ pv) • C.dh pv (n - pv) (C.objCast pv _ (insL C (n + 1) 0 (q0 + 1) h v ⟨pv, by omega⟩)) =
    insL C n 0 q0 _ (C.dh 0 q0 v) ⟨pv, hpv⟩
  rw [insL_ne C (n + 1) _ _ h v ⟨pv + 1, _⟩ (by simp), map_zero, map_zero, zero_add]
  by_cases h1 : pv = 0
  · subst h1
    rw [insL_same, insL_same, objCast_trans, pow_zero, one_smul,
      dh_objCast C 0 (show q0 = n - 0 by omega)]
  · rw [insL_ne C (n + 1) _ _ h v ⟨pv, _⟩ (by simp; omega), insL_ne C n _ _ _ _ ⟨pv, hpv⟩ (by simp; omega),
      map_zero, map_zero, smul_zero]

def fromGen (n : ℕ) (idx : Tot1Index n) : C.obj idx.p idx.q →ₗ[R] Tot2Obj C n :=
  (insL C n idx.p idx.r idx.hpr).comp (C.map idx.p idx.σ.1)

noncomputable def fromPre (n : ℕ) : PreTot1Obj C n →ₗ[R] Tot2Obj C n :=
  DFinsupp.lsum R (fromGen C n)

theorem fromPre_pure (n q p r : ℕ) (h : p + r = n) (σ : SimplexBasis r q) (x : C.obj p q) :
    fromPre C n (pureTensor C q p r h σ x) = insL C n p r h (C.map p σ.1 x) := by
  simp [fromPre, pureTensor, fromGen]

theorem hdv0 {m q r : ℕ} (hpr : 0 + r = m + 1) (σ : SimplexBasis r q) (x : C.obj 0 q) :
    preTot1Dv C m (pureTensor C q 0 r hpr σ x) = 0 := by
  simp [preTot1Dv, pureTensor]

theorem hdvS {m q p r : ℕ} (hpr : (p + 1) + r = m + 1) (σ : SimplexBasis r q) (x : C.obj (p + 1) q) :
    preTot1Dv C m (pureTensor C q (p + 1) r hpr σ x) = pureTensor C q p r (by omega) σ (C.dv p q x) := by
  simp [preTot1Dv, pureTensor]

theorem hdh0 {m q p : ℕ} (hpr : p + 0 = m + 1) (σ : SimplexBasis 0 q) (x : C.obj p q) :
    preTot1Dh C m (pureTensor C q p 0 hpr σ x) = 0 := by
  simp [preTot1Dh, pureTensor]

theorem hdhS {m q p r : ℕ} (hpr : p + (r + 1) = m + 1) (σ : SimplexBasis (r + 1) q) (x : C.obj p q) :
    preTot1Dh C m (pureTensor C q p (r + 1) hpr σ x) =
      ((-1 : R) ^ p) • ∑ a : Fin (r + 2), ((-1 : R) ^ a.val) •
        pureTensor C q p r (by omega) ⟨σ.1.comp (coface r a), σ.2.comp a.strictMono_succAbove⟩ x := by
  simp [preTot1Dh, pureTensor]

theorem dh_map (p q r : ℕ) (σ : SimplexBasis (r + 1) q) (x : C.obj p q) :
    C.dh p r (C.map p σ.1 x) = ∑ a : Fin (r + 2), ((-1 : R) ^ a.val) • C.map p (σ.1.comp (coface r a)) x := by
  simp only [SimplicialChainComplex.dh, LinearMap.sum_apply, LinearMap.smul_apply,
    SimplicialChainComplex.face, C.map_comp, LinearMap.comp_apply]

theorem pre_comm (n : ℕ) (a : PreTot1Obj C (n + 1)) :
    tot2Diff C n (fromPre C (n + 1) a) = fromPre C n (preTot1Diff C n a) := by
  suffices H : (tot2Diff C n).comp (fromPre C (n + 1)) = (fromPre C n).comp (preTot1Diff C n) from
    LinearMap.congr_fun H a
  refine DFinsupp.lhom_ext' fun idx => LinearMap.ext fun x => ?_
  rcases idx with ⟨q, p, r, hpr, σ⟩
  change tot2Diff C n (fromPre C (n + 1) (pureTensor C q p r hpr σ x)) =
    fromPre C n (preTot1Diff C n (pureTensor C q p r hpr σ x))
  rw [fromPre_pure, preTot1Diff, LinearMap.add_apply, map_add]
  cases p with
  | zero =>
    cases r with
    | zero => omega
    | succ r0 =>
      rw [hdv0, map_zero, zero_add, hdhS, tot2Diff_ins_0s]
      simp only [map_smul, map_sum, fromPre_pure, dh_map, pow_zero, one_smul]
  | succ p0 =>
    cases r with
    | zero =>
      rw [hdh0, map_zero, add_zero, hdvS, tot2Diff_ins_s0, fromPre_pure]
      congr 1
      exact LinearMap.congr_fun (C.dv_map p0 σ.1) x
    | succ r0 =>
      rw [hdvS, hdhS, tot2Diff_ins_ss, fromPre_pure]
      have e : C.dv p0 (r0 + 1) (C.map (p0 + 1) σ.1 x) = C.map p0 σ.1 (C.dv p0 q x) :=
        LinearMap.congr_fun (C.dv_map p0 σ.1) x
      rw [e]
      simp only [map_smul, map_sum, fromPre_pure, dh_map]

end tot1

section fatiso
variable {R : Type u} [CommRing R] (C : SimplicialChainComplex R)

def idS (r : ℕ) : SimplexBasis r r := ⟨OrderHom.id, strictMono_id⟩

theorem fat_le (n : ℕ) : FatCoendRel C n ≤ LinearMap.ker (fromPre C n) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨q', q, p, r, hpr, α, hα, σ, x, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, fromPre_pure, fromPre_pure, sub_eq_zero]
  congr 1
  show C.map p σ.1 (C.map p α x) = C.map p (α.comp σ.1) x
  rw [C.map_comp]; rfl

noncomputable def Gfat (n : ℕ) : (Tot1Fat C).obj n →ₗ[R] Tot2Obj C n :=
  (FatCoendRel C n).liftQ (fromPre C n) (fat_le C n)

noncomputable def GfatMap : ChainMap (Tot1Fat C) (Tot2Fat C) where
  f n := Gfat C n
  comm n := Submodule.linearMap_qext _ (LinearMap.ext fun a => by
    show tot2Diff C n (fromPre C (n + 1) a) = fromPre C n (preTot1Diff C n a)
    exact pre_comm C n a)

noncomputable def psiPre (n : ℕ) : Tot2Obj C n →ₗ[R] PreTot1Obj C n :=
  ∑ p : Fin (n + 1), (pureTensor C (n - p.val) p.val (n - p.val) (by omega) (idS (n - p.val))).comp
    (LinearMap.proj (R := R) (φ := fun p : Fin (n + 1) => C.obj p.val (n - p.val)) p)

theorem pt_cast (n p r r' : ℕ) (e : r = r') (h : p + r = n) (h' : p + r' = n) (y : C.obj p r) :
    pureTensor C r' p r' h' (idS r') (C.objCast p e y) = pureTensor C r p r h (idS r) y := by
  subst e; rfl

theorem psiPre_ins (n p r : ℕ) (h : p + r = n) (y : C.obj p r) :
    psiPre C n (insL C n p r h y) = pureTensor C r p r h (idS r) y := by
  simp only [psiPre, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (n + 1))]
  · rw [insL_same]
    exact pt_cast C n p r (n - p) (by omega) h _ y
  · intro b _ hb
    rw [insL_ne C n p r h y b (fun e => hb (Fin.ext e)), map_zero]
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem fromPre_psiPre (n : ℕ) (y : Tot2Obj C n) : fromPre C n (psiPre C n y) = y := by
  simp only [psiPre, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, map_sum, fromPre_pure]
  conv_rhs => rw [← Finset.univ_sum_single y]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [idS, C.map_id]
  rfl

noncomputable def psiFat (n : ℕ) : Tot2Obj C n →ₗ[R] (Tot1Fat C).obj n :=
  (FatCoendRel C n).mkQ.comp (psiPre C n)

theorem fat_rel_mem (n q p r : ℕ) (h : p + r = n) (σ : SimplexBasis r q) (x : C.obj p q) :
    pureTensor C r p r h (idS r) (C.map p σ.1 x) - pureTensor C q p r h σ x ∈ FatCoendRel C n :=
  Submodule.subset_span ⟨r, q, p, r, h, σ.1, σ.2, idS r, x, rfl⟩

noncomputable def fatIso : ChainIso (Tot1Fat C) (Tot2Fat C) :=
  chainIsoOfInv (GfatMap C) (psiFat C)
    (fun n a => by
      have H : (psiFat C n).comp (Gfat C n) = LinearMap.id := by
        refine Submodule.linearMap_qext _ (DFinsupp.lhom_ext' fun idx => LinearMap.ext fun x => ?_)
        rcases idx with ⟨q, p, r, hpr, σ⟩
        change (FatCoendRel C n).mkQ (psiPre C n (fromPre C n (pureTensor C q p r hpr σ x))) =
          (FatCoendRel C n).mkQ (pureTensor C q p r hpr σ x)
        rw [fromPre_pure, psiPre_ins, Submodule.mkQ_apply, Submodule.mkQ_apply,
          Submodule.Quotient.eq]
        exact fat_rel_mem C n q p r hpr σ x
      exact LinearMap.congr_fun H a)
    (fun n y => fromPre_psiPre C n y)

end fatiso

section normiso
variable {R : Type u} [CommRing R] (C : SimplicialChainComplex R)

theorem not_sm_exists {r q : ℕ} (f : Fin (r + 2) →o Fin (q + 1)) (hf : ¬ StrictMono f) :
    ∃ j : Fin (r + 1), f j.castSucc = f j.succ := by
  by_contra h
  push Not at h
  apply hf
  intro a b hab
  have hstep : ∀ k : ℕ, (hk : k < r + 1) → f ⟨k, by omega⟩ < f ⟨k + 1, by omega⟩ := by
    intro k hk
    exact lt_of_le_of_ne (f.monotone (by simp [Fin.le_def])) (h ⟨k, hk⟩)
  have hind : ∀ d : ℕ, (hd : a.val + d + 1 < r + 2) → f a < f ⟨a.val + d + 1, hd⟩ := by
    intro d
    induction d with
    | zero => intro hd; exact hstep a.val (by omega)
    | succ d ih => intro hd; exact lt_trans (ih (by omega)) (hstep (a.val + d + 1) (by omega))
  have hb : b = ⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ := by ext; simp; omega
  rw [hb]
  exact hind (b.val - a.val - 1) (by omega)

theorem factor_codegen {r q : ℕ} (f : Fin (r + 2) →o Fin (q + 1)) (j : Fin (r + 1))
    (hj : f j.castSucc = f j.succ) : f = (f.comp (coface r j.succ)).comp (codegen r j) := by
  ext k
  show (f k).val = (f (coface r j.succ (codegen r j k))).val
  by_cases hk : k.val ≤ j.val
  · have : coface r j.succ (codegen r j k) = k := by
      ext; rw [coface_val, codegen_val]; simp only [Fin.val_succ]; split_ifs <;> omega
    rw [this]
  · by_cases hk2 : k.val = j.val + 1
    · have h1 : coface r j.succ (codegen r j k) = j.castSucc := by
        ext; rw [coface_val, codegen_val]; simp only [Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega
      have h2 : k = j.succ := Fin.ext (by simp; omega)
      rw [h1, hj, h2]
    · have : coface r j.succ (codegen r j k) = k := by
        ext; rw [coface_val, codegen_val]; simp only [Fin.val_succ]; split_ifs <;> omega
      rw [this]

theorem map_not_sm_degen (p r q : ℕ) (f : Fin (r + 1) →o Fin (q + 1)) (hf : ¬ StrictMono f)
    (x : C.obj p q) : C.map p f x ∈ degenComponent C p r := by
  cases r with
  | zero =>
    exact absurd (fun a b hab => absurd hab (by have := a.isLt; have := b.isLt; simp [Fin.lt_def])) hf
  | succ r0 =>
    obtain ⟨j, hj⟩ := not_sm_exists f hf
    rw [factor_codegen f j hj, C.map_comp]
    exact Submodule.mem_iSup_of_mem j ⟨_, rfl⟩

theorem full_le (n : ℕ) : FullCoendRel C n ≤
    LinearMap.ker ((DegenSubmodule C n).mkQ.comp (fromPre C n)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨q', q, p, r, hpr, α, σ, x, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
  classical
  unfold pushSimplex
  by_cases hs : StrictMono (α.comp σ.1)
  · simp only [hs, ↓reduceDIte, LinearMap.comp_apply, fromPre_pure]
    congr 2
    show C.map p σ.1 (C.map p α x) = C.map p (α.comp σ.1) x
    rw [C.map_comp]; rfl
  · simp only [hs, ↓reduceDIte, map_zero, LinearMap.comp_apply, fromPre_pure, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have hm : C.map p σ.1 (C.map p α x) ∈ degenComponent C p r := by
      have := map_not_sm_degen C p r q (α.comp σ.1) hs x
      rwa [C.map_comp] at this
    intro p'
    by_cases hp : p'.val = p
    · obtain ⟨pv, hpv⟩ := p'
      simp only at hp
      subst hp
      rw [insL_same]
      exact objCast_degen C pv _ hm
    · rw [insL_ne C n p r hpr _ p' hp]; exact Submodule.zero_mem _

noncomputable def Gnorm (n : ℕ) : (Tot1Norm C).obj n →ₗ[R] (Tot2Norm C).obj n :=
  (FullCoendRel C n).liftQ ((DegenSubmodule C n).mkQ.comp (fromPre C n)) (full_le C n)

noncomputable def GnormMap : ChainMap (Tot1Norm C) (Tot2Norm C) where
  f n := Gnorm C n
  comm n := Submodule.linearMap_qext _ (LinearMap.ext fun a => by
    show Submodule.Quotient.mk (tot2Diff C n (fromPre C (n + 1) a)) =
      Submodule.Quotient.mk (fromPre C n (preTot1Diff C n a))
    rw [pre_comm C n a])

theorem degen_pt_mem (n p r : ℕ) (h : p + r = n) (z : C.obj p r) (hz : z ∈ degenComponent C p r) :
    pureTensor C r p r h (idS r) z ∈ FullCoendRel C n := by
  cases r with
  | zero =>
    rw [degen_zero C p z hz, map_zero]; exact Submodule.zero_mem _
  | succ r0 =>
    change z ∈ ⨆ i : Fin (r0 + 1), LinearMap.range (C.degen p r0 i) at hz
    refine Submodule.iSup_induction (fun i => LinearMap.range (C.degen p r0 i))
      (motive := fun z => pureTensor C (r0 + 1) p (r0 + 1) h (idS (r0 + 1)) z ∈ FullCoendRel C n)
      hz ?_ ?_ ?_
    · intro i x hx
      obtain ⟨y, rfl⟩ := hx
      have hmem : pureTensor C (r0 + 1) p (r0 + 1) h (idS (r0 + 1)) (C.map p (codegen r0 i) y) -
          pushSimplex C (codegen r0 i) p (r0 + 1) h (idS (r0 + 1)) y ∈ FullCoendRel C n :=
        Submodule.subset_span ⟨r0 + 1, r0, p, r0 + 1, h, codegen r0 i, idS (r0 + 1), y, rfl⟩
      have hz : pushSimplex C (codegen r0 i) p (r0 + 1) h (idS (r0 + 1)) y = 0 := by
        classical
        unfold pushSimplex
        have hns : ¬ StrictMono ((codegen r0 i).comp (idS (r0 + 1)).1) := by
          intro hs
          have h1 := hs (show (i.castSucc : Fin (r0 + 2)) < i.succ from Fin.castSucc_lt_succ)
          have e1 : ((codegen r0 i).comp (idS (r0 + 1)).1) i.castSucc =
              ((codegen r0 i).comp (idS (r0 + 1)).1) i.succ := by
            ext
            show (codegen r0 i i.castSucc).val = (codegen r0 i i.succ).val
            rw [codegen_val, codegen_val]; simp
          exact absurd e1 (ne_of_lt h1)
        simp only [hns, ↓reduceDIte]
      rw [hz, sub_zero] at hmem
      exact hmem
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y hx hy
      rw [map_add]; exact Submodule.add_mem _ hx hy

theorem psi_degen_le (n : ℕ) : DegenSubmodule C n ≤
    LinearMap.ker ((FullCoendRel C n).mkQ.comp (psiPre C n)) := by
  intro y hy
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  simp only [psiPre, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  exact Submodule.sum_mem _ fun p _ => degen_pt_mem C n p.val (n - p.val) (by omega) (y p) (hy p)

noncomputable def psiNorm (n : ℕ) : (Tot2Norm C).obj n →ₗ[R] (Tot1Norm C).obj n :=
  (DegenSubmodule C n).liftQ ((FullCoendRel C n).mkQ.comp (psiPre C n)) (psi_degen_le C n)

theorem full_rel_mem (n q p r : ℕ) (h : p + r = n) (σ : SimplexBasis r q) (x : C.obj p q) :
    pureTensor C r p r h (idS r) (C.map p σ.1 x) - pureTensor C q p r h σ x ∈ FullCoendRel C n := by
  have hmem : pureTensor C r p r h (idS r) (C.map p σ.1 x) -
      pushSimplex C σ.1 p r h (idS r) x ∈ FullCoendRel C n :=
    Submodule.subset_span ⟨r, q, p, r, h, σ.1, idS r, x, rfl⟩
  have hps : pushSimplex C σ.1 p r h (idS r) x = pureTensor C q p r h σ x := by
    classical
    unfold pushSimplex
    have hs : StrictMono (σ.1.comp (idS r).1) := σ.2
    simp only [hs, ↓reduceDIte]
    rfl
  rwa [hps] at hmem

noncomputable def normIso : ChainIso (Tot1Norm C) (Tot2Norm C) :=
  chainIsoOfInv (GnormMap C) (psiNorm C)
    (fun n a => by
      have H : (psiNorm C n).comp (Gnorm C n) = LinearMap.id := by
        refine Submodule.linearMap_qext _ (DFinsupp.lhom_ext' fun idx => LinearMap.ext fun x => ?_)
        rcases idx with ⟨q, p, r, hpr, σ⟩
        change (FullCoendRel C n).mkQ (psiPre C n (fromPre C n (pureTensor C q p r hpr σ x))) =
          (FullCoendRel C n).mkQ (pureTensor C q p r hpr σ x)
        rw [fromPre_pure, psiPre_ins, Submodule.mkQ_apply, Submodule.mkQ_apply,
          Submodule.Quotient.eq]
        exact full_rel_mem C n q p r hpr σ x
      exact LinearMap.congr_fun H a)
    (fun n y => by
      induction y using Submodule.Quotient.induction_on with
      | _ y =>
        show Submodule.Quotient.mk (fromPre C n (psiPre C n y)) = Submodule.Quotient.mk y
        rw [fromPre_psiPre])

end normiso

section S1part

theorem hom_equiv_aux {R : Type u} [CommRing R] (X : ChainComplex R) (n : ℕ)
    (hin : X.d n = 0) : X.boundaries n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨y, hy⟩ := hx
  apply Subtype.ext
  change (x : X.obj n) = 0
  rw [← Submodule.subtype_apply, ← hy, hin, LinearMap.zero_apply]

noncomputable def homEquivObj {R : Type u} [CommRing R] (X : ChainComplex R) (n : ℕ)
    (hin : X.d n = 0) (hcyc : X.cycles n = ⊤) : Homology X n ≃ₗ[R] X.obj n :=
  (Submodule.quotEquivOfEqBot (X.boundaries n) (hom_equiv_aux X n hin)).trans
    (LinearEquiv.ofTop _ hcyc)

def vtx : S1Simplex 0 := Quotient.mk (s1Setoid 0) (OrderHom.const _ 0)
def edge : S1Simplex 1 := Quotient.mk (s1Setoid 1) (OrderHom.id : Fin 2 →o Fin 2)
def cst : S1Simplex 1 := Quotient.mk (s1Setoid 1) (OrderHom.const _ 0)

theorem s1_zero_unique (s : S1Simplex 0) : s = vtx := by
  refine Quotient.inductionOn s fun g => ?_
  apply Quotient.sound
  refine Or.inr ⟨fun i j => ?_, fun i j => rfl⟩
  have hi := i.isLt
  have hj := j.isLt
  rw [show i = j from Fin.ext (by omega)]

theorem s1_one_cases (s : S1Simplex 1) : s = cst ∨ s = edge := by
  refine Quotient.inductionOn s fun g => ?_
  by_cases h : g 0 = g 1
  · left
    apply Quotient.sound
    refine Or.inr ⟨fun i j => ?_, fun i j => rfl⟩
    fin_cases i <;> fin_cases j <;> simp [h]
  · right
    apply Quotient.sound
    left
    have h01 : g 0 ≤ g 1 := g.monotone (by decide)
    have hlt : g 0 < g 1 := lt_of_le_of_ne h01 h
    have a0 : g 0 = 0 := by
      have := (g 1).isLt; rw [Fin.lt_def] at hlt; ext; simp; omega
    have a1 : g 1 = 1 := by
      have := (g 1).isLt; rw [Fin.lt_def] at hlt; ext; simp; omega
    ext i
    fin_cases i
    · simp [a0]
    · simp [a1]

theorem cst_ne_edge : cst ≠ edge := by
  intro h
  rcases Quotient.exact h with h1 | ⟨_, h2⟩
  · have := congrArg (fun f : Fin 2 →o Fin 2 => f 1) h1
    simp at this
  · have := h2 0 1
    simp at this

theorem s1Map_codegen (i : Fin 1) (s : S1Simplex 0) : s1Map (codegen 0 i) s = cst := by
  rw [s1_zero_unique s]
  apply Quotient.sound
  exact Or.inr ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem S_dh_zero (q : ℕ) (hq : q = 0) (y : simplicialCircle.obj 0 (q + 1)) :
    simplicialCircle.dh 0 q y = 0 := by
  subst hq
  have e : s1Map (coface 0 0) = s1Map (coface 0 1) := by
    funext s
    exact (s1_zero_unique _).trans (s1_zero_unique _).symm
  have hf : simplicialCircle.face 0 0 0 = simplicialCircle.face 0 0 1 := by
    change Finsupp.lmapDomain ℚ ℚ (s1Map (coface 0 0)) = Finsupp.lmapDomain ℚ ℚ (s1Map (coface 0 1))
    rw [e]
  show (∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • simplicialCircle.face 0 0 i) y = 0
  rw [LinearMap.sum_apply, Fin.sum_univ_two, hf]
  simp

theorem S_tot2Diff_zero (x : Tot2Obj simplicialCircle 1) : tot2Diff simplicialCircle 0 x = 0 := by
  funext p
  obtain ⟨pv, hp⟩ := p
  obtain rfl : pv = 0 := by omega
  change (0 : _) + _ = (0 : simplicialCircle.obj 0 0)
  rw [zero_add]
  change ((-1 : ℚ) ^ 0) • simplicialCircle.dh 0 0 _ = 0
  rw [S_dh_zero 0 rfl, smul_zero]

theorem S_d0 : (Tot2Norm simplicialCircle).d 0 = 0 := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (DegenSubmodule simplicialCircle 1) y
  change Submodule.Quotient.mk (tot2Diff simplicialCircle 0 x) = (0 : (Tot2Norm simplicialCircle).obj 0)
  rw [S_tot2Diff_zero]
  rfl

theorem S_not_sm {n : ℕ} (g : Fin (n + 2 + 1) →o Fin (1 + 1)) : ¬ StrictMono g := by
  intro h
  have := Fintype.card_le_of_injective g h.injective
  simp at this

theorem S_degen_all (n : ℕ) (x : Tot2Obj simplicialCircle (n + 2)) :
    x ∈ DegenSubmodule simplicialCircle (n + 2) := by
  intro p
  obtain ⟨pv, hp⟩ := p
  cases pv with
  | zero =>
    show x ⟨0, hp⟩ ∈ degenComponent simplicialCircle 0 (n + 2)
    generalize x ⟨0, hp⟩ = y
    revert y
    show ∀ y : S1Simplex (n + 2) →₀ ℚ, y ∈ degenComponent simplicialCircle 0 (n + 2)
    intro y
    induction y using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add a b ha hb => exact Submodule.add_mem _ ha hb
    | single s c =>
      refine Quotient.inductionOn s fun g => ?_
      have := map_not_sm_degen simplicialCircle 0 (n + 2) 1 g (S_not_sm g)
        (Finsupp.single edge c : S1Simplex 1 →₀ ℚ)
      have e : simplicialCircle.map 0 g (Finsupp.single edge c : S1Simplex 1 →₀ ℚ) =
          (Finsupp.single (Quotient.mk (s1Setoid (n + 2)) g) c : S1Simplex (n + 2) →₀ ℚ) := by
        change Finsupp.mapDomain (s1Map g) (Finsupp.single edge c) = _
        rw [Finsupp.mapDomain_single]
        rfl
      rw [e] at this
      exact this
  | succ k =>
    have h0 : x ⟨k + 1, hp⟩ = 0 := rfl
    rw [h0]
    exact Submodule.zero_mem _

theorem S_norm_zero (n : ℕ) (y : (Tot2Norm simplicialCircle).obj (n + 2)) : y = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (DegenSubmodule simplicialCircle (n + 2)) y
  exact (Submodule.Quotient.mk_eq_zero _).2 (S_degen_all n x)

theorem S_d1 : (Tot2Norm simplicialCircle).d 1 = 0 :=
  LinearMap.ext fun y => by rw [S_norm_zero 0 y, map_zero]; rfl

theorem S_hom_zero (n : ℕ) (h : Homology (Tot2Norm simplicialCircle) (n + 2)) : h = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ h
  have : c = 0 := Subtype.ext (S_norm_zero n c.1)
  rw [this]
  exact map_zero _

def fz : Tot2Obj simplicialCircle 0 →ₗ[ℚ] ℚ where
  toFun x := (show S1Simplex 0 →₀ ℚ from x 0) vtx
  map_add' x y := Finsupp.add_apply _ _ _
  map_smul' c x := Finsupp.smul_apply _ _ _

def fo : Tot2Obj simplicialCircle 1 →ₗ[ℚ] ℚ where
  toFun x := (show S1Simplex 1 →₀ ℚ from x 0) edge
  map_add' x y := Finsupp.add_apply _ _ _
  map_smul' c x := Finsupp.smul_apply _ _ _

theorem fz_ker : LinearMap.ker fz = DegenSubmodule simplicialCircle 0 := by
  ext x
  rw [LinearMap.mem_ker]
  change _ ↔ ∀ p : Fin 1, _
  rw [Fin.forall_fin_one]
  change (show S1Simplex 0 →₀ ℚ from x 0) vtx = 0 ↔
    (show S1Simplex 0 →₀ ℚ from x 0) ∈ (⊥ : Submodule ℚ (S1Simplex 0 →₀ ℚ))
  rw [Submodule.mem_bot]
  constructor
  · intro h
    ext s
    rw [s1_zero_unique s, h]
    rfl
  · intro h
    rw [h]
    rfl

theorem fo_ker : LinearMap.ker fo = DegenSubmodule simplicialCircle 1 := by
  ext x
  rw [LinearMap.mem_ker]
  change _ ↔ ∀ p : Fin 2, _
  rw [Fin.forall_fin_two]
  have h1 : x 1 ∈ degenComponent simplicialCircle (1 : Fin 2).val (1 - (1 : Fin 2).val) := by
    have h0 : x 1 = 0 := rfl
    rw [h0]; exact Submodule.zero_mem _
  simp only [h1, and_true]
  change (show S1Simplex 1 →₀ ℚ from x 0) edge = 0 ↔
    (show S1Simplex 1 →₀ ℚ from x 0) ∈ degenComponent simplicialCircle 0 1
  generalize (show S1Simplex 1 →₀ ℚ from x 0) = y
  constructor
  · intro h
    have hy : y = Finsupp.single cst (y cst) := by
      ext s
      rcases s1_one_cases s with rfl | rfl
      · rw [Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne cst_ne_edge.symm, h]
    rw [hy]
    show _ ∈ ⨆ i : Fin (0 + 1), LinearMap.range (simplicialCircle.degen 0 0 i)
    refine Submodule.mem_iSup_of_mem (⟨0, Nat.zero_lt_one⟩ : Fin (0 + 1)) ⟨Finsupp.single vtx (y cst), ?_⟩
    change Finsupp.mapDomain (s1Map (codegen 0 0)) (Finsupp.single vtx (y cst)) = _
    rw [Finsupp.mapDomain_single, s1Map_codegen]
  · intro h
    refine Submodule.iSup_induction (fun i : Fin (0 + 1) => LinearMap.range (simplicialCircle.degen 0 0 i))
      (motive := fun w : simplicialCircle.obj 0 1 => (show S1Simplex 1 →₀ ℚ from w) edge = 0) h ?_ ?_ ?_
    · rintro i _ ⟨z, rfl⟩
      change Finsupp.mapDomain (s1Map (codegen 0 i)) z edge = 0
      apply Finsupp.mapDomain_notin_range
      rintro ⟨s, hs⟩
      rw [s1Map_codegen] at hs
      exact cst_ne_edge hs
    · rfl
    · intro a b ha hb
      show ((show S1Simplex 1 →₀ ℚ from a) + (show S1Simplex 1 →₀ ℚ from b)) edge = 0
      rw [Finsupp.add_apply, ha, hb, add_zero]

theorem fz_surj : Function.Surjective fz := fun c => by
  refine ⟨insL simplicialCircle 0 0 0 rfl (Finsupp.single vtx c : S1Simplex 0 →₀ ℚ), ?_⟩
  have h := insL_same simplicialCircle 0 0 0 rfl (Finsupp.single vtx c : S1Simplex 0 →₀ ℚ) (by omega)
  have h2 := congrArg (fun z : simplicialCircle.obj 0 (0 - 0) => (show S1Simplex 0 →₀ ℚ from z) vtx) h
  exact h2.trans (by exact Finsupp.single_eq_same)

theorem fo_surj : Function.Surjective fo := fun c => by
  refine ⟨insL simplicialCircle 1 0 1 rfl (Finsupp.single edge c : S1Simplex 1 →₀ ℚ), ?_⟩
  have h := insL_same simplicialCircle 1 0 1 rfl (Finsupp.single edge c : S1Simplex 1 →₀ ℚ) (by omega)
  have h2 := congrArg (fun z : simplicialCircle.obj 0 (1 - 0) => (show S1Simplex 1 →₀ ℚ from z) edge) h
  exact h2.trans (by exact Finsupp.single_eq_same)

noncomputable def normZ : (Tot2Norm simplicialCircle).obj 0 ≃ₗ[ℚ] ℚ :=
  (Submodule.quotEquivOfEq _ _ fz_ker.symm).trans (fz.quotKerEquivOfSurjective fz_surj)

noncomputable def normO : (Tot2Norm simplicialCircle).obj 1 ≃ₗ[ℚ] ℚ :=
  (Submodule.quotEquivOfEq _ _ fo_ker.symm).trans (fo.quotKerEquivOfSurjective fo_surj)

theorem S_part : (Nonempty (Homology (Tot1Norm simplicialCircle) 0 ≃ₗ[ℚ] ℚ) ∧
     Nonempty (Homology (Tot1Norm simplicialCircle) 1 ≃ₗ[ℚ] ℚ) ∧
     (∀ n, Subsingleton (Homology (Tot1Norm simplicialCircle) (n + 2))) ∧
     (∃ x : (DegenComplex simplicialCircle).obj 1, x ≠ 0)) := by
  refine ⟨⟨(homIso (normIso simplicialCircle) 0).trans
      ((homEquivObj _ 0 S_d0 rfl).trans normZ)⟩,
    ⟨(homIso (normIso simplicialCircle) 1).trans
      ((homEquivObj _ 1 S_d1 (by
        change LinearMap.ker ((Tot2Norm simplicialCircle).d 0) = ⊤
        rw [S_d0]; exact LinearMap.ker_zero)).trans normO)⟩, fun n => ?_, ?_⟩
  · have : Subsingleton (Homology (Tot2Norm simplicialCircle) (n + 2)) :=
      ⟨fun a b => (S_hom_zero n a).trans (S_hom_zero n b).symm⟩
    exact (homIso (normIso simplicialCircle) (n + 2)).injective.subsingleton
  · have h := insL_same simplicialCircle 1 0 1 rfl (Finsupp.single cst 1 : S1Simplex 1 →₀ ℚ) (by omega)
    have hm : insL simplicialCircle 1 0 1 rfl (Finsupp.single cst 1 : S1Simplex 1 →₀ ℚ) ∈
        DegenSubmodule simplicialCircle 1 := by
      rw [← fo_ker, LinearMap.mem_ker]
      have h2 := congrArg (fun z : simplicialCircle.obj 0 (1 - 0) => (show S1Simplex 1 →₀ ℚ from z) edge) h
      exact h2.trans (by exact Finsupp.single_eq_of_ne cst_ne_edge.symm)
    refine ⟨⟨_, hm⟩, fun h0 => ?_⟩
    have h3 := congrArg (fun z : (DegenComplex simplicialCircle).obj 1 =>
      (show S1Simplex 1 →₀ ℚ from z.1 ⟨0, by omega⟩) cst) h0
    have h2 := congrArg (fun z : simplicialCircle.obj 0 (1 - 0) => (show S1Simplex 1 →₀ ℚ from z) cst) h
    have h4 : (1 : ℚ) = 0 := by
      refine Eq.trans ?_ (h2.symm.trans h3)
      exact (Finsupp.single_eq_same).symm
    exact one_ne_zero h4

end S1part

theorem dupont_all {R : Type u} [CommRing R] (C : SimplicialChainComplex R) :
    Nonempty (ChainIso (Tot2Fat C) (Tot1Fat C)) ∧
      Nonempty (ChainIso (Tot2Norm C) (Tot1Norm C)) ∧
      (∀ n, Subsingleton (Homology (DegenComplex C) n)) ∧
      (∀ n, Function.Bijective ((tot2NormProj C).homologyMap n)) ∧
      (∀ n, Nonempty (Homology (Tot1Fat C) n ≃ₗ[R] Homology (Tot1Norm C) n)) :=
  ⟨⟨chainIsoSymm (fatIso C)⟩, ⟨chainIsoSymm (normIso C)⟩, degen_subsingleton C, proj_bij C,
    fun n => ⟨(homIso (fatIso C) n).trans ((LinearEquiv.ofBijective _ (proj_bij C n)).trans
      (homIso (chainIsoSymm (normIso C)) n))⟩⟩

end X271A

theorem OMA.solution : type_of% @OMA.S_mo_233594.main :=
  ⟨fun C => X271A.dupont_all C, X271A.S_part⟩
