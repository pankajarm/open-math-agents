import OMAStatements.S_mo_118931_c2

open OMA.S_mo_118931_c2

set_option maxHeartbeats 1000000 in
private theorem contract {I A : Type} [NormedRing A] [CompleteSpace A]
    (X Y : Mat I A) (hx : FiniteMass X) (hy : FiniteMass Y) :
    FiniteMass (mm X Y) ∧ mass (mm X Y) ≤ mass X * mass Y ∧
    ∀ i j, Summable fun k => X (i,k) * Y (k,j) := by
  unfold FiniteMass at hx hy
  let f : (I × I) × I → (I × I) × I × I := fun z => ((z.1.1,z.2),(z.2,z.1.2))
  have hf : Function.Injective f := by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,g⟩ h
    simp [f] at h
    simp [h.1.1, h.1.2, h.2.2]
  let r := fun z : (I × I) × I => ‖X (z.1.1,z.2) * Y (z.2,z.1.2)‖
  have hr : Summable r := (Summable.mul_norm (f := X) (g := Y) hx hy).comp_injective (i := f) hf
  have hs := (summable_prod_of_nonneg (f := r) (fun _ => norm_nonneg _)).mp hr
  have bound (i : I × I) : ‖mm X Y i‖ ≤ ∑' k, r (i,k) :=
    norm_tsum_le_tsum_norm (f := fun k => X (i.1,k) * Y (k,i.2)) (hs.1 i)
  have hm := hs.2.of_nonneg_of_le (g := fun i => ‖mm X Y i‖) (fun _ => norm_nonneg _) bound
  refine ⟨hm, ?_, fun i j => Summable.of_norm (f := fun k => X (i,k) * Y (k,j)) (hs.1 (i,j))⟩
  have hp := hx.mul_of_nonneg hy (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  unfold mass
  rw [hx.tsum_mul_tsum hy hp]
  exact (hm.tsum_le_tsum bound hs.2).trans (hr.tsum_prod.ge.trans
    (hr.tsum_le_tsum_of_inj f hf (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun _ => norm_mul_le _ _) hp))

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_118931_c2.main := by
  intro A _ _
  constructor
  · intro I X Y Z hx hy hz
    obtain ⟨hm, hb, hxy⟩ := contract X Y hx hy
    have hyz := (contract Y Z hy hz).2.2
    refine ⟨hm, hb, ?_⟩
    funext ⟨i,j⟩
    let g := fun k l => X (i,k) * Y (k,l) * Z (l,j)
    let f : I × I → ((I × I) × I × I) × I × I :=
      fun z => (((i,z.1),z),(z.2,j))
    have hin : Function.Injective f := fun _ _ he => congrArg (fun z => z.1.2) he
    unfold FiniteMass at hx hy hz
    have hg : Summable (Function.uncurry g) :=
      (summable_mul_of_summable_norm (f := fun z : (I × I) × I × I => X z.1 * Y z.2) (g := Z) (Summable.mul_norm (f := X) (g := Y) hx hy) hz).comp_injective (i := f) hin
    change (∑' l, (∑' k, X (i,k) * Y (k,l)) * Z (l,j)) =
      ∑' k, X (i,k) * ∑' l, Y (k,l) * Z (l,j)
    calc
      _ = ∑' l, ∑' k, g k l := tsum_congr fun l => ((hxy i l).tsum_mul_right _).symm
      _ = ∑' k, ∑' l, g k l := hg.tsum_comm
      _ = _ := tsum_congr fun k => by simp only [g, mul_assoc, (hyz k j).tsum_mul_left]
  · let e := Nat.pairEquiv.prodCongr Nat.pairEquiv
    refine ⟨e.symm.arrowCongr (Equiv.refl A), ?_⟩
    intro X Y
    refine ⟨e.summable_iff (f := fun i => ‖X i‖), e.tsum_eq (fun i => ‖X i‖), rfl, ?_⟩
    funext ⟨i,j⟩
    exact (Nat.pairEquiv.tsum_eq (fun k => X (Nat.pairEquiv i,k) * Y (k,Nat.pairEquiv j))).symm
