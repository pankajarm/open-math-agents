import OMAStatements.S_mo_434309_c2
import Mathlib.Order.KonigLemma
open OMA.S_mo_434309_c2

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_434309_c2.main := by
  intro R _ b hb X Y _ _ _ _ _ H A q r d compat equiv kill defects
  let F : plus H →ₗ[R] plus A :=
    { toFun := fun x => ⟨fun n => q n (x.val n),
        fun i j h => by rw [← compat, x.property.1 i j h],
        fun i => by rw [← equiv, x.property.2 i]⟩
      map_add' := fun x y => Subtype.ext (funext fun n => (q n).map_add _ _)
      map_smul' := fun a x => Subtype.ext (funext fun n => (q n).map_smul a _) }
  have onto : Function.Surjective F := by
    intro y
    let L := fun i => {x : X i // q i x = y.val i ∧ H.c i x = x}
    haveI occ (i : ℕ) : Nonempty (L i) := by
      obtain ⟨j,h,lift,_⟩ := defects i
      obtain ⟨x,hx⟩ := lift (y.val j)
      rw [y.property.1 i j h] at hx
      refine ⟨⟨b • x + b • H.c i x, ?_, ?_⟩⟩
      · rw [map_add, map_smul, map_smul, equiv, hx, y.property.2, ← add_smul, hb, one_smul]
      · rw [map_add, map_smul, map_smul, H.invol, add_comm]
    let π : {i j : ℕ} → i ≤ j → L j → L i := fun {i j} h x =>
      ⟨H.proj h x.val, by rw [compat, x.property.1, y.property.1],
        by rw [← H.comm, x.property.2]⟩
    obtain ⟨s,hs⟩ := exists_seq_forall_proj_of_forall_finite (α := L) π
      (fun i x => Subtype.ext (H.refl i _))
      (fun i j k h g x => Subtype.ext (H.trans h g _)) (fun _ _ => Set.toFinite _)
    refine ⟨⟨fun i => (s i).val, fun i j h => congrArg Subtype.val (hs h),
      fun i => (s i).property.2⟩, ?_⟩
    exact Subtype.ext (funext fun i => (s i).property.1)
  refine ⟨F, fun _ _ => rfl, onto, ?_, ⟨F.quotKerEquivOfSurjective onto⟩⟩
  intro x
  constructor
  · intro hx
    let L := fun i => {u : Fin r → X i //
      x.val i = ∑ t, d t • u t ∧ ∀ t, H.c i (u t) = u t}
    haveI occ (i : ℕ) : Nonempty (L i) := by
      obtain ⟨j,h,_,desc⟩ := defects i
      have z : q j (x.val j) = 0 := congrArg (fun y : plus A => y.val j) hx
      obtain ⟨u,hu⟩ := desc _ z
      rw [x.property.1 i j h] at hu
      refine ⟨⟨fun t => b • u t + b • H.c i (u t), ?_, ?_⟩⟩
      · calc
          x.val i = (b+b) • x.val i := by rw [hb,one_smul]
          _ = b • x.val i + b • H.c i (x.val i) := by rw [add_smul,x.property.2]
          _ = _ := by
            rw [hu,map_sum,Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun t _ => by rw [smul_add,map_smul,
              smul_comm b (d t),smul_comm b (d t)]
      · intro t
        rw [map_add,map_smul,map_smul,H.invol,add_comm]
    let π : {i j : ℕ} → i ≤ j → L j → L i := fun {i j} h u =>
      ⟨fun t => H.proj h (u.val t), by
        refine (x.property.1 i j h).symm.trans ((congrArg (H.proj h) u.property.1).trans ?_)
        rw [map_sum]
        exact Finset.sum_congr rfl fun t _ => (H.proj h).map_smul _ _,
        fun t => by rw [← H.comm, u.property.2]⟩
    obtain ⟨s,hs⟩ := exists_seq_forall_proj_of_forall_finite (α := L) π
      (fun i u => Subtype.ext (funext fun t => H.refl i _))
      (fun i j k h g u => Subtype.ext (funext fun t => H.trans h g _)) (fun _ _ => Set.toFinite _)
    refine ⟨fun t => ⟨fun i => (s i).val t,
      fun i j h => congrArg (fun z : L i => z.val t) (hs h), fun i => (s i).property.2 t⟩, ?_⟩
    apply Subtype.ext
    funext i
    rw [Submodule.coe_sum, Finset.sum_apply]
    exact (s i).property.1
  · rintro ⟨u,rfl⟩
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro t _
    exact Subtype.ext (funext fun i => kill i t _)
