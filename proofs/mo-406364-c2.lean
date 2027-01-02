import OMAStatements.S_mo_406364_c2
open OMA.S_mo_406364_c2
variable {K : Type} [Field K] {n : ℕ}

private lemma coord {x : Fin (n+1) → K} (hx : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra! h
  exact hx (funext h)

private lemma normalizeOrbit (x : Fin (n+1) → K) (hx : x ≠ 0) :
    ∃! a : K, a ≠ 0 ∧ normalized (fun i => a * x i) := by
  classical
  let s := Finset.univ.filter (fun i => x i ≠ 0)
  obtain ⟨k,hk⟩ := coord hx
  have hs : s.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk⟩⟩
  let i := s.min' hs
  have hi : x i ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hmin (j) (hj : x j ≠ 0) : i ≤ j :=
    s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)
  refine ⟨(x i)⁻¹, ⟨inv_ne_zero hi,i,inv_mul_cancel₀ hi,?_⟩,?_⟩
  · intro j hj
    change (x i)⁻¹ * x j = 0
    rw [show x j = 0 by exact of_not_not (fun h => hj.not_ge (hmin j h)),mul_zero]
  · rintro b ⟨hb,j,hj,hz⟩
    change b * x j = 1 at hj
    have hij : i ≤ j := hmin j fun e => by rw [e,mul_zero] at hj; exact zero_ne_one hj
    have hji : j ≤ i := le_of_not_gt fun e => mul_ne_zero hb hi (hz i e)
    rw [le_antisymm hji hij] at hj
    exact mul_right_cancel₀ hi (hj.trans (inv_mul_cancel₀ hi).symm)

private lemma fibre (x : Base K n) :
    Nonempty ({y // moment x.val y = 1} ≃ (Fin n → K)) := by
  obtain ⟨p,hp,_⟩ := x.property
  let rem (z : Fin n → K) := ∑ i, x.val (p.succAbove i) * z i
  let fill (z : Fin n → K) := p.insertNth (α := fun _ => K) (1 - rem z) z
  have eq (y : Fin (n+1) → K) :
      moment x.val y = y p + rem (y ∘ p.succAbove) := by
    unfold moment
    rw [Fin.sum_univ_succAbove _ p,hp,one_mul]
    rfl
  have ok (z) : moment x.val (fill z) = 1 := by
    rw [eq]
    simp only [fill,Fin.insertNth_apply_same,Fin.insertNth_comp_succAbove,sub_add_cancel]
  refine ⟨⟨fun y => y.val ∘ p.succAbove,fun z => ⟨fill z,ok z⟩,?_,?_⟩⟩
  · intro y
    apply Subtype.ext
    change fill (y.val ∘ p.succAbove) = y.val
    apply Fin.insertNth_eq_iff.mpr
    refine ⟨?_,rfl⟩
    exact (sub_eq_iff_eq_add.mpr ((eq y.val).symm.trans y.property).symm)
  · intro z
    exact Fin.insertNth_comp_succAbove p _ z

theorem OMA.solution : type_of% @OMA.S_mo_406364_c2.main := by
  intro K _ _ n
  refine ⟨?_,normalizeOrbit,?_,fibre,?_⟩
  · intro x
    constructor
    · intro h L _ ι a b e
      obtain ⟨i,hi⟩ := coord h
      have hn : ι (x i) ≠ 0 := by
        intro he
        have hm := congrArg ι (mul_inv_cancel₀ hi)
        rw [map_mul,he,zero_mul,map_one] at hm
        exact zero_ne_one hm
      exact mul_right_cancel₀ hn ((e i).trans (mul_comm _ _))
    · rintro h rfl
      exact zero_ne_one (h K (RingHom.id K) 0 1 (by simp))
  · intro x y h
    constructor
    · rintro rfl
      simp [moment] at h
    · intro a ha
      rw [←h]
      refine Finset.sum_congr rfl fun i _ => ?_
      change a * x i * (a⁻¹ * y i) = _
      rw [mul_mul_mul_comm,mul_inv_cancel₀ ha,one_mul]
  · let e : Doubled K n ≃ Base K n × (Fin n → K) :=
      Equiv.sigmaEquivProdOfEquiv fun x => Classical.choice (fibre x)
    rw [Nat.card_congr e,Nat.card_prod,Nat.card_fun,Nat.card_fin]
