import OMAStatements.S_mo_432216

namespace OMA.P_mo_432216

open OMA.S_mo_432216

private lemma delta_comm_d (S : Sections.{u}) (q : ℕ) (x : S.product.obj q) :
    S.delta (q + 1) (S.product.d q x) = S.product.d q (S.delta q x) := by
  funext n
  change (S.stage n).d q (x n) -
      (S.transition n).f (q + 1) ((S.stage (n + 1)).d q (x (n + 1))) =
    (S.stage n).d q (x n - (S.transition n).f q (x (n + 1)))
  rw [map_sub, (S.transition n).comm]

private lemma ker_delta (S : Sections.{u}) (q : ℕ) (x : S.product.obj q)
    (hx : S.delta q x = 0) :
    ∃ a : S.support.obj q, ∀ n, (S.toStage n).f q a = x n := by
  have hstep : ∀ n, (x (n + 1)).1 = (x n).1 := by
    intro n
    have hn : (S.delta q x) n = 0 := congrFun hx n
    have hn' : (x n).1 - (x (n + 1)).1 = 0 := congrArg Subtype.val hn
    exact (sub_eq_zero.mp hn').symm
  have hconst : ∀ n, (x n).1 = (x 0).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hstep n, ih]
  have hres0 : S.restrictU.f q (x 0).1 = 0 := by
    have huniq := S.glue q (fun _ => 0) (fun n => map_zero _)
    have h1 : ∀ n, (S.restrictStage n).f q (S.restrictU.f q (x 0).1) = 0 := by
      intro n
      rw [← hconst n]
      exact (x n).2
    have h2 : ∀ n, (S.restrictStage n).f q 0 = 0 := fun n => map_zero _
    have hu1 := huniq.unique h1 h2
    exact hu1
  refine ⟨⟨(x 0).1, hres0⟩, fun n => ?_⟩
  apply Subtype.ext
  exact (hconst n).symm

private lemma surjective_delta (S : Sections.{u}) (q : ℕ) :
    Function.Surjective (S.delta q) := by
  intro y
  let part : ℕ → S.X.obj q := fun n => ∑ k ∈ Finset.range n, (y k).1
  let z : ∀ n, (S.opens n).obj q := fun n => (S.restrictStage n).f q (S.restrictU.f q (part n))
  have hz : ∀ n, (S.step n).f q (z (n + 1)) = z n := by
    intro n
    dsimp [z, part]
    rw [S.step_res, Finset.sum_range_succ, map_add, map_add]
    have hyn : (S.restrictStage n).f q (S.restrictU.f q (y n).1) = 0 := (y n).2
    rw [hyn, add_zero]
  rcases (S.glue q z hz).exists with ⟨u, hu⟩
  rcases S.liftSection q u with ⟨a, ha⟩
  let x : S.product.obj q := fun n =>
    ⟨a - part n, by
      change (S.restrictStage n).f q (S.restrictU.f q (a - part n)) = 0
      rw [map_sub, map_sub, ha, hu n]
      exact sub_self _⟩
  refine ⟨x, ?_⟩
  funext n
  apply Subtype.ext
  change (a - part n) - (a - part (n + 1)) = (y n).1
  dsimp [part]
  rw [Finset.sum_range_succ]
  abel

private lemma bijective_Hmap_augmentation (S : Sections.{u}) (q : ℕ) :
    Function.Bijective (Hmap S.augmentation q) := by
  constructor
  · -- injective
    rw [injective_iff_map_eq_zero]
    intro c hc
    induction c using QuotientAddGroup.induction_on with
    | H a =>
      rw [Hmap, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff] at hc
      rw [QuotientAddGroup.eq_zero_iff]
      cases q with
      | zero =>
        rw [Boundaries, AddSubgroup.mem_bot] at hc ⊢
        have h0 : (cyclesMap S.augmentation 0 a).1 = 0 := congrArg Subtype.val hc
        have h1 : ((S.augmentation.f 0 a.1).1 0).1 = 0 :=
          congrArg (fun p : S.total.obj 0 => (p.1 0).1) h0
        exact Subtype.ext (Subtype.ext h1)
      | succ q' =>
        rcases hc with ⟨⟨x, y⟩, hxy⟩
        have h1 : S.product.d q' x = fun n => (S.toStage n).f (q' + 1) a.1 :=
          congrArg Prod.fst hxy
        have h2 : S.delta q' x - prevDiff S.product q' y = 0 :=
          congrArg Prod.snd hxy
        have h2' : S.delta q' x = prevDiff S.product q' y := sub_eq_zero.mp h2
        cases q' with
        | zero =>
          have hdx : S.delta 0 x = 0 := by
            rw [h2']
            rfl
          rcases ker_delta S 0 x hdx with ⟨b, hb⟩
          refine ⟨b, ?_⟩
          apply Subtype.ext
          have h0 : ((S.product.d 0 x) 0).1 = ((S.toStage 0).f 1 a.1).1 :=
            congrArg (fun f : S.product.obj 1 => (f 0).1) h1
          have hb0 : (x 0).1 = b.1 := (congrArg Subtype.val (hb 0)).symm
          change S.X.d 0 b.1 = a.1.1
          rw [← hb0]
          exact h0
        | succ q'' =>
          rcases surjective_delta S q'' y with ⟨z, hz⟩
          let x' : S.product.obj (q'' + 1) := x - S.product.d q'' z
          have hdx' : S.delta (q'' + 1) x' = 0 := by
            dsimp [x']
            rw [map_sub, h2', delta_comm_d, hz]
            exact sub_self _
          rcases ker_delta S (q'' + 1) x' hdx' with ⟨b, hb⟩
          refine ⟨b, ?_⟩
          apply Subtype.ext
          have hd' : S.product.d (q'' + 1) x' = fun n => (S.toStage n).f (q'' + 2) a.1 := by
            dsimp [x']
            rw [map_sub, S.product.square q'' z, sub_zero, h1]
          have h0 : ((S.product.d (q'' + 1) x') 0).1 = ((S.toStage 0).f (q'' + 2) a.1).1 :=
            congrArg (fun f : S.product.obj (q'' + 2) => (f 0).1) hd'
          have hb0 : (x' 0).1 = b.1 := (congrArg Subtype.val (hb 0)).symm
          change S.X.d (q'' + 1) b.1 = a.1.1
          rw [← hb0]
          exact h0
  · -- surjective
    intro c
    induction c using QuotientAddGroup.induction_on with
    | H w =>
      rcases w with ⟨⟨x, y⟩, hw⟩
      have h1 : S.product.d q x = 0 := congrArg Prod.fst hw
      have h2 : S.delta q x - prevDiff S.product q y = 0 := congrArg Prod.snd hw
      have h2' : S.delta q x = prevDiff S.product q y := sub_eq_zero.mp h2
      cases q with
      | zero =>
        have hdx : S.delta 0 x = 0 := by
          rw [h2']
          rfl
        rcases ker_delta S 0 x hdx with ⟨a, ha⟩
        have ha_cyc : S.support.d 0 a = 0 := by
          apply Subtype.ext
          have h0 : ((S.product.d 0 x) 0).1 = 0 :=
            congrArg (fun f : S.product.obj 1 => (f 0).1) h1
          have ha0 : (x 0).1 = a.1 := (congrArg Subtype.val (ha 0)).symm
          change S.X.d 0 a.1 = 0
          rw [← ha0]
          exact h0
        refine ⟨QuotientAddGroup.mk ⟨a, ha_cyc⟩, ?_⟩
        rw [Hmap, QuotientAddGroup.map_mk]
        apply congrArg QuotientAddGroup.mk
        apply Subtype.ext
        apply Prod.ext
        · funext n
          exact ha n
        · cases y; rfl
      | succ q' =>
        rcases surjective_delta S q' y with ⟨z, hz⟩
        let x' : S.product.obj (q' + 1) := x - S.product.d q' z
        have hdx' : S.delta (q' + 1) x' = 0 := by
          dsimp [x']
          rw [map_sub, h2', delta_comm_d, hz]
          exact sub_self _
        rcases ker_delta S (q' + 1) x' hdx' with ⟨a, ha⟩
        have ha_cyc : S.support.d (q' + 1) a = 0 := by
          apply Subtype.ext
          have hd' : S.product.d (q' + 1) x' = 0 := by
            dsimp [x']
            rw [map_sub, h1, S.product.square q' z, sub_zero]
          have h0 : ((S.product.d (q' + 1) x') 0).1 = 0 :=
            congrArg (fun f : S.product.obj (q' + 2) => (f 0).1) hd'
          have ha0 : (x' 0).1 = a.1 := (congrArg Subtype.val (ha 0)).symm
          change S.X.d (q' + 1) a.1 = 0
          rw [← ha0]
          exact h0
        refine ⟨QuotientAddGroup.mk ⟨a, ha_cyc⟩, ?_⟩
        rw [Hmap, QuotientAddGroup.map_mk, QuotientAddGroup.eq]
        refine ⟨(z, 0), ?_⟩
        apply Prod.ext
        · funext n
          change (S.stage n).d q' (z n) = -((S.toStage n).f (q' + 1) a) + x n
          rw [ha n]
          change (S.stage n).d q' (z n) = -(x n - (S.stage n).d q' (z n)) + x n
          abel
        · change S.delta q' z - prevDiff S.product q' 0 = -(0 : Previous S.product (q' + 1)) + y
          rw [map_zero, sub_zero, hz, neg_zero, zero_add]

private lemma edge_comp_augmentation_eval (S : Sections.{u}) (q n : ℕ) :
    (Pi.evalAddMonoidHom _ n).comp ((S.edge q).comp (Hmap S.augmentation q)) =
      Hmap (S.toStage n) q := by
  ext c
  rfl

private lemma edge_comp_augmentation_mem_ker (S : Sections.{u}) (q : ℕ) (c : H S.support q) :
    (S.edge q) (Hmap S.augmentation q c) ∈ (S.cohomologyDelta q).ker := by
  change S.cohomologyDelta q ((S.edge q) (Hmap S.augmentation q c)) = 0
  funext n
  induction c using QuotientAddGroup.induction_on with
  | H a =>
    change (QuotientAddGroup.mk (cyclesMap (S.toStage n) q a) : H (S.stage n) q) -
      QuotientAddGroup.mk (cyclesMap (S.transition n) q (cyclesMap (S.toStage (n + 1)) q a)) = 0
    have heq : cyclesMap (S.transition n) q (cyclesMap (S.toStage (n + 1)) q a) =
        cyclesMap (S.toStage n) q a := rfl
    rw [heq, sub_self]

private lemma surjective_edge_to_limit (S : Sections.{u}) (q : ℕ) (c : S.LimitH q) :
    ∃ w : H S.total q, S.edge q w = c.1 := by
  have hrep : ∀ n, ∃ x : Cycles (S.stage n) q, QuotientAddGroup.mk x = c.1 n :=
    fun n => QuotientAddGroup.mk_surjective (c.1 n)
  choose x hx using hrep
  let xprod : S.product.obj q := fun n => (x n).1
  have hdx : S.product.d q xprod = 0 := by
    funext n
    exact (x n).2
  have hcompat : ∀ n,
      (⟨(x n).1 - (S.transition n).f q (x (n + 1)).1, by
        change (S.stage n).d q ((x n).1 - (S.transition n).f q (x (n + 1)).1) = 0
        rw [map_sub, (x n).2, ← (S.transition n).comm, (x (n + 1)).2, map_zero, sub_self]⟩ :
          Cycles (S.stage n) q) ∈ Boundaries (S.stage n) q := by
    intro n
    have hc : (S.cohomologyDelta q c.1) n = 0 := congrFun c.2 n
    have hc' : c.1 n - Hmap (S.transition n) q (c.1 (n + 1)) = 0 := hc
    rw [← hx n, ← hx (n + 1), Hmap, QuotientAddGroup.map_mk,
      ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff] at hc'
    exact hc'
  cases q with
  | zero =>
    have hdelta : S.delta 0 xprod = 0 := by
      funext n
      have hn := hcompat n
      rw [Boundaries, AddSubgroup.mem_bot] at hn
      exact congrArg Subtype.val hn
    have hcyc : S.total.d 0 (xprod, (0 : Previous S.product 0)) = 0 := by
      apply Prod.ext
      · exact hdx
      · change S.delta 0 xprod - prevDiff S.product 0 0 = 0
        rw [hdelta, map_zero, sub_zero]
    refine ⟨QuotientAddGroup.mk ⟨(xprod, (0 : Previous S.product 0)), hcyc⟩, ?_⟩
    funext n
    exact hx n
  | succ q' =>
    have hy_ex : ∀ n, ∃ y : (S.stage n).obj q',
        (S.stage n).d q' y = (x n).1 - (S.transition n).f (q' + 1) (x (n + 1)).1 :=
      fun n => hcompat n
    choose y hy using hy_ex
    have hcyc : S.total.d (q' + 1) (xprod, y) = 0 := by
      apply Prod.ext
      · exact hdx
      · change S.delta (q' + 1) xprod - S.product.d q' y = 0
        funext n
        change ((x n).1 - (S.transition n).f (q' + 1) (x (n + 1)).1) - (S.stage n).d q' (y n) = 0
        rw [hy n, sub_self]
    refine ⟨QuotientAddGroup.mk ⟨(xprod, y), hcyc⟩, ?_⟩
    funext n
    exact hx n

end OMA.P_mo_432216

theorem OMA.solution : type_of% @OMA.S_mo_432216.main := by
  intro S q
  have hbij := OMA.P_mo_432216.bijective_Hmap_augmentation S q
  refine ⟨hbij, ?_⟩
  let g : OMA.S_mo_432216.H S.support q →+ S.LimitH q :=
    ((S.edge q).comp (OMA.S_mo_432216.Hmap S.augmentation q)).codRestrict
      (S.cohomologyDelta q).ker (OMA.P_mo_432216.edge_comp_augmentation_mem_ker S q)
  refine ⟨g, rfl, ?_, ?_⟩
  · intro c
    rcases OMA.P_mo_432216.surjective_edge_to_limit S q c with ⟨w, hw⟩
    rcases hbij.2 w with ⟨a, ha⟩
    refine ⟨a, Subtype.ext ?_⟩
    change (S.edge q) (OMA.S_mo_432216.Hmap S.augmentation q a) = c.1
    rw [ha, hw]
  · intro n
    exact OMA.P_mo_432216.edge_comp_augmentation_eval S q n
