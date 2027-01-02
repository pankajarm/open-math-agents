import OMAStatements.S_mo_384345_c2
open OMA.S_mo_384345_c2

private theorem deg_pt {Y : Type} [Fintype Y] [DecidableEq Y] (a : Y) :
    deg (pt a) = 1 := by
  change ∑ y, pt a y = 1
  simp [pt]

theorem OMA.solution : type_of% @OMA.S_mo_384345_c2.main := by
  intro I _ _ X F J _ _ _ _ ord aj base hdeg haj
  let M := ∏ i, Fintype.card (J i)
  have hpos : 0 < M := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr
    (fun i _ => Fintype.card_ne_zero))
  have step (p : ∀ i, X i) (i : I) (b : X i) :
      M • (pt p - pt (Function.update p i b)) ∈ rel ord := by
    have div : Fintype.card (J i) ∣ M :=
      Finset.dvd_prod_of_mem (fun j => Fintype.card (J j)) (Finset.mem_univ i)
    have kills : M • (aj i (p i) - aj i b) = 0 := by
      obtain ⟨m, hm⟩ := div
      rw [hm, mul_nsmul, card_nsmul_eq_zero, smul_zero]
    obtain ⟨f, hf⟩ := haj i (p i) b M kills
    apply AddSubgroup.subset_closure
    refine ⟨p, i, f, ?_⟩
    unfold push
    rw [hf]
    simp only [Pi.smul_apply, Pi.sub_apply, nsmul_sub, sub_smul, Finset.sum_sub_distrib]
    simp [pt,ite_smul]
  have path (s : Finset I) (p q : ∀ i, X i) (same : ∀ j, j ∉ s → p j = q j) :
      M • (pt p - pt q) ∈ rel ord := by
    induction s using Finset.induction_on generalizing p with
    | empty =>
      have pq : p = q := funext (fun j => same j (Finset.notMem_empty j))
      simp [pq]
    | @insert i s hi ih =>
      let r := Function.update p i (q i)
      have rest : M • (pt r - pt q) ∈ rel ord := by
        apply ih
        intro j hj
        by_cases he : j = i
        · subst j
          exact Function.update_self _ _ _
        · rw [show r j = p j from Function.update_of_ne he _ _]
          exact same j (by simp [he,hj])
      have e := (rel ord).add_mem (step p i (q i)) rest
      change M • (pt p - pt r) + M • (pt r - pt q) ∈ rel ord at e
      rwa [← smul_add, sub_add_sub_cancel] at e
  have reduce (z : (∀ i, X i) → ℤ) : M • (z - deg z • pt base) ∈ rel ord := by
    have express : z = ∑ p, z p • pt p := by
      funext q
      simp only [Finset.sum_apply, Pi.smul_apply]
      simp [pt]
    have expand : z - deg z • pt base = ∑ p, z p • (pt p - pt base) := by
      change z - (∑ p, z p) • pt base = _
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      exact congrArg (fun w => w - ∑ p, z p • pt base) express
    rw [expand, Finset.smul_sum]
    apply AddSubgroup.sum_mem
    intro p _
    rw [smul_comm]
    exact (rel ord).zsmul_mem (path Finset.univ p base (by simp)) _
  have zero (z : (∀ i, X i) → ℤ) (hz : deg z = 0) : M • z ∈ rel ord := by
    simpa [hz] using reduce z
  refine ⟨hpos, reduce, ?_, ?_⟩
  · intro z
    refine ⟨fun hz => ⟨M,hpos,zero z hz⟩, ?_⟩
    rintro ⟨n,hn,hz⟩
    have sub : rel ord ≤ deg.ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨p,i,f,rfl⟩
      rw [SetLike.mem_coe,AddMonoidHom.mem_ker]
      unfold push
      simp only [map_sum,map_zsmul,deg_pt]
      simp only [zsmul_eq_mul,Int.cast_id,mul_one]
      exact hdeg i f
    have e := AddMonoidHom.mem_ker.mp (sub hz)
    rw [map_nsmul,nsmul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (Int.ofNat_ne_zero.mpr hn.ne')
  · intro G _ tr htr z c d hd hzc hz
    have sub : rel ord ≤ tr.ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨p,i,f,rfl⟩
      exact AddMonoidHom.mem_ker.mpr (htr p i f)
    have e := AddMonoidHom.mem_ker.mp (sub (zero z hz))
    rw [map_nsmul,hzc] at e
    refine ⟨Nat.mul_pos hpos hd, ?_⟩
    rw [Nat.mul_comm,mul_nsmul]
    exact e
