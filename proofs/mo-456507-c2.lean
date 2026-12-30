import OMAStatements.S_mo_456507_c2

/- The arithmetic route follows Morley Davidson, hexagon:2612.10169v1,
   sections 2–6. We use the two congruences, the norm estimate for
   pentagonal summands and the differential at the cusp. -/

namespace OMA.S_mo_456507_c2
open Finset PowerSeries
noncomputable section

private def cubic (R : Type*) [CommRing R] : Polynomial R :=
  1 - 4*Polynomial.X^2 + 4*Polynomial.X^3

private def trace (p : ℕ) := (p : ℤ) - M p

private theorem oddTwo {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have h := (Fact.out : p.Prime).two_le
  exact fun h' => by
    have h'' : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h')
    have := Nat.le_of_dvd (by decide : 0 < 2) h''
    omega

private theorem scaleCount {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    M p = Nat.card {z : ZMod p × ZMod p // z.2 ^ 2 = (cubic (ZMod p)).eval z.1} := by
  have h2 := oddTwo hp
  have h4 : (4 : ZMod p) ≠ 0 := by rw [show (4:ZMod p) = 2*2 by ring]; exact mul_ne_zero h2 h2
  apply Nat.card_congr
  refine { toFun := fun z => ⟨(z.val.1/4,z.val.2/4),?_⟩
           invFun := fun z => ⟨(4*z.val.1,4*z.val.2),?_⟩
           left_inv := ?_
           right_inv := ?_ }
  · have h := z.property
    simp only [cubic,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
    field_simp
    linear_combination h
  · have h := z.property
    simp [cubic] at h
    linear_combination 16*h
  · intro z
    ext <;> simp [h4] <;> field_simp
  · intro z
    ext <;> simp [h4] <;> field_simp

private theorem countEq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    trace p = -∑ x : ZMod p, quadraticChar (ZMod p) ((cubic _).eval x) := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  rw [trace,scaleCount hp,Nat.card_eq_fintype_card,Fintype.card_subtype,
    ← Finset.sum_boole, Fintype.sum_prod_type]
  push_cast
  have hh : ∀ x : ZMod p, (∑ y : ZMod p, if y^2 = (cubic _).eval x then (1 : ℤ) else 0) =
      quadraticChar (ZMod p) ((cubic _).eval x) + 1 := by
    intro x
    rw [← quadraticChar_card_sqrts hc]
    simp [← sum_filter]
  simp_rw [hh]
  simp [sum_add_distrib,ZMod.card]

private theorem traceBound {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : |trace p| ≤ p := by
  rw [countEq hp,abs_neg]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : ZMod p, (1 : ℤ) := by
      apply sum_le_sum
      intro x _
      by_cases h : (cubic (ZMod p)).eval x = 0
      · simp [h]
      · rcases quadraticChar_dichotomy h with h'|h' <;> simp [h']
    _ = p := by simp [ZMod.card]

private theorem powerSum {p : ℕ} [Fact p.Prime] (i : ℕ) (hi : i < 2*(p-1)) :
    ∑ x : ZMod p, x^i = if i = p-1 then -1 else 0 := by
  have h := (Fact.out : p.Prime).two_le
  by_cases hz : i = 0
  · simp [hz,show 0 ≠ p-1 by omega,ZMod.card]
  let f : (ZMod p)ˣ ↪ ZMod p := ⟨fun x => x,Units.val_injective⟩
  have he : univ.map f = univ \ {0} := by
    ext x
    simpa only [mem_map,mem_univ,Function.Embedding.coeFn_mk,true_and,mem_sdiff,mem_singleton,f]
      using! isUnit_iff_ne_zero
  rw [← sum_sdiff (singleton_subset_iff.mpr (mem_univ 0)),sum_singleton,zero_pow hz,add_zero,
    ← he,sum_map]
  change ∑ x : (ZMod p)ˣ, ((x^i : (ZMod p)ˣ) : ZMod p) = _
  simp_rw [Units.val_pow_eq_pow_val]
  rw [FiniteField.sum_pow_units,ZMod.card]
  have hd : p-1 ∣ i ↔ i = p-1 := by
    refine ⟨?_, fun e => e ▸ dvd_refl _⟩
    rintro ⟨n,hn⟩
    rcases n with _|(_|k)
    · simp at hn; contradiction
    · simp [hn]
    · exfalso
      exact (not_le_of_gt hi) (by rw [hn,mul_comm]; exact Nat.mul_le_mul_left _ (by omega))
  simp [hd]

private theorem cubicCoeff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (trace p : ZMod p) = ((cubic (ZMod p))^(p/2)).coeff (p-1) := by
  have h := (Fact.out : p.Prime).two_le
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  let f := (cubic (ZMod p))^(p/2)
  have hd : f.natDegree < 2*(p-1) := by
    have h1 : (cubic (ZMod p)).natDegree ≤ 3 := by
      unfold cubic
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · apply (Polynomial.natDegree_sub_le _ _).trans
        apply max_le
        · simp
        · exact (Polynomial.natDegree_mul_le).trans (by simp)
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
    apply Polynomial.natDegree_pow_le.trans_lt
    apply (Nat.mul_le_mul_left (p/2) h1).trans_lt
    have hodd := (Fact.out : p.Prime).odd_of_ne_two hp
    obtain ⟨k,hk⟩ := hodd
    omega
  rw [countEq hp,Int.cast_neg,Int.cast_sum]
  simp_rw [quadraticChar_eq_pow_of_char_ne_two' hc,ZMod.card]
  simp_rw [← Polynomial.eval_pow]
  change -(∑ x, f.eval x) = f.coeff (p-1)
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single (p-1)]
  · rw [powerSum _ (by omega),if_pos rfl]
    ring
  · intro i hi hn
    rw [powerSum _ (by have := mem_range.mp hi; omega),if_neg hn,mul_zero]
  · intro h'
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at h'; omega),zero_mul]

private theorem cycles {α : Type*} [Fintype α] (f : α → α)
    (hf : ∀ x, f^[5] x = x) (hn : ∀ x, f x ≠ x) : 5 ∣ Fintype.card α := by
  classical
  let orb := fun x : α => (range 5).image (fun i => f^[i] x)
  have hper : ∀ x, Function.minimalPeriod f x = 5 := by
    intro x
    have hp : Function.IsPeriodicPt f 5 x := hf x
    have hd := hp.minimalPeriod_dvd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with h|h
    · exact False.elim (hn x (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h))
    · exact h
  have he : ∀ x y, y ∈ orb x ↔ orb y = orb x := by
    intro x y
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have ho : Function.IsPeriodicPt f 5 x := hf x
      ext z
      constructor
      · intro hz
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        exact mem_image.mpr ⟨(i+j)%5, mem_range.mpr (by omega),
          by rw [ho.iterate_mod_apply,Function.iterate_add_apply]⟩
      · intro hz
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        have hj' := mem_range.mp hj
        have hi' := mem_range.mp hi
        exact mem_image.mpr ⟨(i+5-j)%5,mem_range.mpr (by omega),by
          rw [← Function.iterate_add_apply,← ho.iterate_mod_apply, show ((i+5-j)%5+j)%5 = i by omega]⟩
    · intro h
      rw [← h]
      exact mem_image.mpr ⟨0,by decide,rfl⟩
  rw [← card_univ,card_eq_sum_card_fiberwise (t := univ.image orb)
    (f := orb) (fun x => mem_image_of_mem _)]
  apply dvd_sum
  intro s hs
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  have hh : univ.filter (fun y => orb y = orb x) = orb x := by ext y; simp [he]
  rw [hh]
  have hi : Set.InjOn (fun i => f^[i] x) (range 5 : Finset ℕ) := by
    intro i hi j hj
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (by rw [hper]; exact mem_range.mp hi) (by rw [hper]; exact mem_range.mp hj)).mp
  rw [show orb x = _ from rfl, card_image_iff.mpr hi,card_range]

private def gapEq {K : Type*} [Field K] (a b : K) :=
  (a-1)*(b-1)*(a+b-1)-a*b

private abbrev Pair (K : Type*) [Field K] :=
  {z : K × K // z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1 ≠ 1 ∧ z.2 ≠ 1 ∧ gapEq z.1 z.2 = 0}

private theorem pairSum {K : Type*} [Field K] (z : Pair K) : z.val.1 + z.val.2 - 1 ≠ 0 := by
  obtain ⟨ha,hb,_,_,he⟩ := z.property
  intro h
  rw [gapEq,h,mul_zero,zero_sub,neg_eq_zero] at he
  exact mul_ne_zero ha hb he

private def step {K : Type*} [Field K] (z : Pair K) : Pair K := by
  refine ⟨(z.val.2,(1-z.val.2)/z.val.1),?_⟩
  obtain ⟨ha,hb,ha1,hb1,he⟩ := z.property
  refine ⟨hb,div_ne_zero (sub_ne_zero.mpr hb1.symm) ha,hb1,?_,?_⟩
  · intro h
    have h' := (div_eq_iff ha).mp h
    exact pairSum z (by linear_combination -h')
  · dsimp
    unfold gapEq at *
    field_simp
    linear_combination (1-z.val.2)*he

private theorem step5 {K : Type*} [Field K] (z : Pair K) : step^[5] z = z := by
  obtain ⟨ha,hb,ha1,hb1,he⟩ := z.property
  have hp := pairSum z
  have h1 : 1-z.val.1 ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h2 : 1-z.val.2 ≠ 0 := sub_ne_zero.mpr hb1.symm
  let a := z.val.1
  let b := z.val.2
  let c := (1-b)/a
  let d := (a+b-1)/(a*b)
  let e := (1-a)/b
  change a ≠ 0 at ha
  change b ≠ 0 at hb
  change 1-a ≠ 0 at h1
  change 1-b ≠ 0 at h2
  change a+b-1 ≠ 0 at hp
  have hc : c ≠ 0 := div_ne_zero h2 ha
  have hd : d ≠ 0 := div_ne_zero hp (mul_ne_zero ha hb)
  have he : e ≠ 0 := div_ne_zero h1 hb
  have hd' : (1-c)/b = d := by unfold c d; field_simp; ring
  have he' : (1-d)/c = e := by unfold c d e; field_simp; ring
  have ha' : (1-e)/d = a := by unfold e d; field_simp; ring
  have hb' : (1-a)/e = b := by unfold e; field_simp
  have h : (step^[5] z).val =
      ((1-(1-(1-c)/b)/c)/((1-c)/b), (1-(1-(1-(1-c)/b)/c)/((1-c)/b))/((1-(1-c)/b)/c)) := rfl
  apply Subtype.ext
  rw [h,hd',he',ha',hb']

private theorem noFixed {p : ℕ} [Fact p.Prime] (hp : p ≠ 11) (z : Pair (ZMod p)) :
    step z ≠ z := by
  intro h
  have h1 : z.val.2 = z.val.1 := congrArg (fun q : Pair (ZMod p) => q.val.1) h
  have h2 : (1-z.val.2)/z.val.1 = z.val.2 := congrArg (fun q : Pair (ZMod p) => q.val.2) h
  obtain ⟨ha,hb,ha1,hb1,he⟩ := z.property
  rw [gapEq,h1] at he
  rw [h1,div_eq_iff ha] at h2
  have h3 : (5:ZMod p)*z.val.1 = 4 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    linear_combination he - (3*z.val.1 - 1)*h2
  have h4 : (11 : ZMod p) = 0 := by linear_combination -25*h2 - (5*z.val.1+9)*h3
  have h5 := (ZMod.natCast_eq_zero_iff 11 p).mp (by simpa using h4)
  exact hp ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp h5 |>.resolve_left (Fact.out : p.Prime).ne_one)

private abbrev Curve (K : Type*) [Field K] :=
  {z : K × K // z.2^2 = (cubic K).eval z.1}
private abbrev Rest (K : Type*) [Field K] :=
  {z : K × K // z.2^2 = (cubic K).eval z.1 ∧ z.1 ≠ 0 ∧ z.1 ≠ 1}

private theorem restEq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (x y : K) :
    y^2 = (cubic K).eval x ↔ (1-y)/2 * (1-(1-y)/2) = x^2 *(1-x) := by
  simp [cubic]
  field_simp
  constructor <;> intro h
  · linear_combination -h
  · linear_combination -h

private theorem gapIdentity {K : Type*} [Field K] (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    let x := 1-1/a
    let v := x^2 * (1-1/b)
    v*(1-v) - x^2*(1-x) = (a-1)^2/(a^4*b^2) * gapEq a b := by
  dsimp [gapEq]
  field_simp
  ring

private theorem toPair {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (z : Rest K) :
    let x := z.val.1
    let v := (1-z.val.2)/2
    let a := 1/(1-x)
    let b := x^2/(x^2-v)
    a ≠ 0 ∧ b ≠ 0 ∧ a ≠ 1 ∧ b ≠ 1 ∧ gapEq a b = 0 := by
  intro x v a b
  obtain ⟨h,hx,hx1⟩ := z.property
  have he : v*(1-v) = x^2*(1-x) := (restEq h2 _ _).mp h
  have hv : v ≠ 0 := by
    intro h
    rw [h,zero_mul] at he
    exact mul_ne_zero (pow_ne_zero _ hx) (sub_ne_zero.mpr hx1.symm) he.symm
  have hv' : x^2-v ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h] at he
    have h' : x^2 * (x*(1-x)) = 0 := by linear_combination he
    exact mul_ne_zero (pow_ne_zero _ hx) (mul_ne_zero hx (sub_ne_zero.mpr hx1.symm)) h'
  have hu : 1-x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have ha : a ≠ 0 := div_ne_zero one_ne_zero hu
  have hb : b ≠ 0 := div_ne_zero (pow_ne_zero _ hx) hv'
  have ha1 : a ≠ 1 := by
    intro h
    have he := (div_eq_iff hu).mp h
    exact hx (by linear_combination he)
  have hb1 : b ≠ 1 := by
    intro h
    have he := (div_eq_iff hv').mp h
    exact hv (by linear_combination he)
  refine ⟨ha,hb,ha1,hb1,?_⟩
  have h1 : 1-1/a = x := by unfold a; field_simp; ring
  have h2' : x^2 * (1-1/b) = v := by change x ≠ 0 at hx; unfold b; field_simp; ring
  have hg := gapIdentity a b ha hb
  dsimp only at hg
  rw [h1,h2',he,sub_self] at hg
  exact (mul_eq_zero.mp hg.symm).resolve_left
    (div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ha1)) (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)))

private theorem fromPair {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (z : Pair K) :
    let x := 1-1/z.val.1
    let v := x^2*(1-1/z.val.2)
    (1-2*v)^2 = (cubic K).eval x ∧ x ≠ 0 ∧ x ≠ 1 := by
  intro x v
  obtain ⟨ha,hb,ha1,hb1,he⟩ := z.property
  have h := gapIdentity _ _ ha hb
  rw [he,mul_zero] at h
  refine ⟨(restEq h2 _ _).mpr ?_,?_,?_⟩
  · rw [show (1-(1-2*v))/2 = v by field_simp; ring]
    exact sub_eq_zero.mp h
  · unfold x
    intro h
    apply ha1
    field_simp at h
    linear_combination h
  · unfold x
    intro h
    field_simp at h
    exact one_ne_zero (by linear_combination -h)

private def pointRel {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) : Rest K ≃ Pair K where
  toFun z := ⟨(1/(1-z.val.1), z.val.1^2/(z.val.1^2-(1-z.val.2)/2)),toPair h2 z⟩
  invFun z := ⟨(1-1/z.val.1,1-2*((1-1/z.val.1)^2*(1-1/z.val.2))),fromPair h2 z⟩
  left_inv z := by
    obtain ⟨h,hx,hx1⟩ := z.property
    have hu : 1-z.val.1 ≠ 0 := sub_ne_zero.mpr hx1.symm
    apply Subtype.ext
    apply Prod.ext
    · dsimp
      field_simp
      ring
    · dsimp
      field_simp
      ring
  right_inv z := by
    obtain ⟨ha,hb,ha1,hb1,he⟩ := z.property
    have hx : 1-1/z.val.1 ≠ 0 := (fromPair h2 z).2.1
    apply Subtype.ext
    apply Prod.ext
    · dsimp
      field_simp
      ring
    · dsimp
      rw [show (1-(1-2*((1-1/z.val.1)^2*(1-1/z.val.2))))/2 =
        (1-1/z.val.1)^2*(1-1/z.val.2) by field_simp; ring]
      rw [show (1-1/z.val.1)^2 - (1-1/z.val.1)^2*(1-1/z.val.2) =
        (1-1/z.val.1)^2 / z.val.2 by ring]
      field_simp

private theorem countRest {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    M p = Fintype.card (Rest (ZMod p)) + 4 := by
  let K := ZMod p
  have h2 := oddTwo hp
  let S := fun z : Curve K => z.val.1 = 0 ∨ z.val.1 = 1
  have h1 : Fintype.card {z : Curve K // S z} = 4 := by
    let f : {z : Curve K // S z} ≃ Bool × Bool := {
      toFun := fun z => (decide (z.val.val.1 = 1),decide (z.val.val.2 = 1))
      invFun := fun z =>
        ⟨⟨(if z.1 then 1 else 0, if z.2 then 1 else -1), by
          rcases z with ⟨a,b⟩
          cases a <;> cases b <;> simp [cubic]⟩,by simp [S]⟩
      left_inv := by
        intro z
        have h : z.val.val.2^2 = 1 := by
          obtain h|h := z.property
          · simpa [h,cubic] using z.val.property
          · simpa [h,cubic] using z.val.property
        have hh : z.val.val.2 = 1 ∨ z.val.val.2 = -1 := by
          simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm))
        have he : (-1 : K) ≠ 1 := by intro h; apply h2; linear_combination -h
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · rcases z.property with h|h <;> simp [h]
        · rcases hh with h|h <;> simp [h,he]
      right_inv := by
        rintro ⟨a,b⟩
        have he : (-1 : K) ≠ 1 := by intro h; apply h2; linear_combination -h
        cases a <;> cases b <;> simp [he] }
    rw [Fintype.card_congr f]
    simp
  have h3 : Fintype.card {z : Curve K // ¬ S z} = Fintype.card (Rest K) := by
    apply Fintype.card_congr
    exact { toFun := fun z => ⟨z.val.val,z.val.property,not_or.mp z.property⟩
            invFun := fun z => ⟨⟨z.val,z.property.1⟩,not_or.mpr z.property.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  rw [scaleCount hp,Nat.card_eq_fintype_card]
  change Fintype.card (Curve K) = Fintype.card (Rest K) + 4
  have he := Fintype.card_subtype_compl S
  have hc := Fintype.card_subtype_le S
  rw [h1] at hc
  rw [h1,h3] at he
  omega

private theorem traceFive {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hp' : p ≠ 11) :
    5 ∣ (trace p - (p+1 : ℤ)) := by
  have h := cycles step step5 (noFixed hp')
  rw [← Fintype.card_congr (pointRel (oddTwo hp))] at h
  rw [trace,countRest hp]
  push_cast
  have h' : (5:ℤ) ∣ (Fintype.card (Rest (ZMod p)) : ℤ) := by exact_mod_cast h
  rw [show (p : ℤ) - ((Fintype.card (Rest (ZMod p)) : ℤ)+4) - (p+1) = -((Fintype.card (Rest (ZMod p)) : ℤ)+5) by ring]
  exact dvd_neg.mpr (dvd_add h' (dvd_refl (5:ℤ)))

private def norm (a b : ℤ) := a^2+a*b+3*b^2
private def quad (a b c d : ℤ) := norm a b + norm c d

private theorem normNonneg (a b : ℤ) : 0 ≤ norm a b := by
  unfold norm
  nlinarith [sq_nonneg (2*a+b), sq_nonneg b]

private theorem smallNorm (a b : ℤ) (h : norm a b ≤ 4) : -2 ≤ a ∧ a ≤ 2 ∧ -1 ≤ b ∧ b ≤ 1 := by
  unfold norm at h
  have h1 : b^2 ≤ 1 := by nlinarith [sq_nonneg (2*a+b)]
  have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
  have h2 : (2*a+b)^2 ≤ 16 := by nlinarith [sq_nonneg b]
  have h3 : -4 ≤ 2*a+b ∧ 2*a+b ≤ 4 := by constructor <;> nlinarith
  omega

private theorem tiny (r s t u : ℤ) (h : quad r s t u = 4)
    (h1 : (r+s-t)%3 = 2) (h2 : (t+u+r)%3 = 2) :
    (r = 2 ∧ s = 0 ∧ t = 0 ∧ u = 0) ∨
    (r = 1 ∧ s = -1 ∧ t = 1 ∧ u = 0) ∨
    (r = 0 ∧ s = 1 ∧ t = -1 ∧ u = 0) := by
  have hr := smallNorm r s (by unfold quad at h; linarith [normNonneg t u])
  have ht := smallNorm t u (by unfold quad at h; linarith [normNonneg r s])
  obtain ⟨h3,h4,h5,h6⟩ := hr
  obtain ⟨h7,h8,h9,h10⟩ := ht
  interval_cases s <;> interval_cases u <;> interval_cases r <;> interval_cases t <;>
    norm_num [quad,norm] at h <;> norm_num at h1 <;> norm_num at h2 <;> norm_num

private structure Vec where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

private def value (A : Vec) := quad A.a A.b A.c A.d
private def allowed (p : ℕ) (A : Vec) :=
  value A = 2*p ∧ (A.a+A.b)%6 = 5 ∧ (A.c+A.d)%6 = 5

private def starProd (A B : Vec) : Vec :=
  ⟨(A.a+A.b)*B.a + 3*A.b*B.b + A.c*(B.c+B.d) + 3*A.d*B.d,
    A.a*B.b - A.b*B.a + A.d*B.c - A.c*B.d,
    (A.a+A.b)*B.c + 3*A.b*B.d - A.c*(B.a+B.b) - 3*A.d*B.b,
    A.a*B.d - A.b*B.c - A.d*B.a + A.c*B.b⟩

private def mulV (A B : Vec) : Vec :=
  ⟨A.a*B.a - 3*A.b*B.b - A.c*(B.c+B.d) - 3*A.d*B.d,
    A.a*B.b+A.b*B.a+A.b*B.b-A.d*B.c+A.c*B.d,
    A.a*B.c-3*A.b*B.d+A.c*(B.a+B.b)+3*A.d*B.b,
    A.a*B.d+A.b*B.c+A.b*B.d+A.d*B.a-A.c*B.b⟩

private def times (p : ℤ) (A : Vec) := Vec.mk (p*A.a) (p*A.b) (p*A.c) (p*A.d)

private theorem normProd (A B : Vec) : value (starProd A B) = value A * value B := by
  simp only [value,starProd,quad,norm]
  ring

private theorem mulBack (A B : Vec) : mulV A (starProd A B) = times (value A) B := by
  simp only [mulV,starProd,times,value,quad,norm]
  congr 1 <;> ring

private theorem flipBack (A B : Vec) : starProd B A =
    ⟨(starProd A B).a+(starProd A B).b,-(starProd A B).b,-(starProd A B).c,-(starProd A B).d⟩ := by
  simp only [starProd]
  congr 1 <;> ring

private theorem resTest (p : ℕ) (A B U : Vec) (ha : allowed p A) (hb : allowed p B)
    (hu : mulV A U = times 2 B) :
    (U.a+U.b-U.c)%3 = 2 ∧ (U.c+U.d+U.a)%3 = 2 := by
  obtain ⟨_,h1,h2⟩ := ha
  obtain ⟨_,h3,h4⟩ := hb
  have hA : (A.a+A.b : ℤ) % 3 = 2 := by omega
  have hB : (A.c+A.d : ℤ) % 3 = 2 := by omega
  have hC : (B.a+B.b : ℤ) % 3 = 2 := by omega
  have hD : (B.c+B.d : ℤ) % 3 = 2 := by omega
  have h1 : ((A.a+A.b : ℤ) : ZMod 3) = -1 := by rw [show (-1:ZMod 3) = ((-1:ℤ):ZMod 3) by norm_num,ZMod.intCast_eq_intCast_iff']; norm_num; omega
  have h2 : ((A.c+A.d : ℤ) : ZMod 3) = -1 := by rw [show (-1:ZMod 3) = ((-1:ℤ):ZMod 3) by norm_num,ZMod.intCast_eq_intCast_iff']; norm_num; omega
  have h3 : ((B.a+B.b : ℤ) : ZMod 3) = -1 := by rw [show (-1:ZMod 3) = ((-1:ℤ):ZMod 3) by norm_num,ZMod.intCast_eq_intCast_iff']; norm_num; omega
  have h4 : ((B.c+B.d : ℤ) : ZMod 3) = -1 := by rw [show (-1:ZMod 3) = ((-1:ℤ):ZMod 3) by norm_num,ZMod.intCast_eq_intCast_iff']; norm_num; omega
  have he : ((mulV A U).a + (mulV A U).b : ℤ) = 2*(B.a+B.b) := by rw [hu]; simp [times]; ring
  have hf : ((mulV A U).c + (mulV A U).d : ℤ) = 2*(B.c+B.d) := by rw [hu]; simp [times]; ring
  have hg : ((mulV A U).a + (mulV A U).b : ℤ) =
      (A.a+A.b)*(U.a+U.b) - (A.c+A.d)*U.c - 3*(A.b*U.b + A.d*U.d) := by simp [mulV]; ring
  have hi : ((mulV A U).c + (mulV A U).d : ℤ) =
      (A.a+A.b)*(U.c+U.d) + (A.c+A.d)*U.a + 3*(A.d*U.b - A.b*U.d) := by simp [mulV]; ring
  have he' := congrArg (fun x : ℤ => (x : ZMod 3)) (hg.symm.trans he)
  have hf' := congrArg (fun x : ℤ => (x : ZMod 3)) (hi.symm.trans hf)
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_ofNat, show (3:ZMod 3) = 0 by decide,
    zero_mul,sub_zero,add_zero] at he' hf'
  push_cast at h1 h2 h3 h4
  rw [h1,h2,h3] at he'
  rw [h1,h2,h4] at hf'
  have hzero : (3 : ZMod 3) = 0 := by decide
  have e : ((U.a+U.b-U.c : ℤ) : ZMod 3) = -1 := by push_cast; linear_combination -he' + hzero
  have f : ((U.c+U.d+U.a : ℤ) : ZMod 3) = -1 := by push_cast; linear_combination -hf' + hzero
  rw [show (-1:ZMod 3) = ((-1:ℤ):ZMod 3) by norm_num,ZMod.intCast_eq_intCast_iff'] at e f
  norm_num at e f
  omega

private theorem badUnit (p : ℕ) (hp : p % 2 = 1) (A B : Vec)
    (ha : allowed p A) (hb : allowed p B)
    (hu : mulV A ⟨1,-1,1,0⟩ = times 2 B) : False := by
  obtain ⟨h,h1,h2⟩ := ha
  obtain ⟨_,h3,h4⟩ := hb
  have ha' := congrArg Vec.a hu
  have hb' := congrArg Vec.b hu
  have hc' := congrArg Vec.c hu
  have hd := congrArg Vec.d hu
  simp [times,mulV] at ha' hb' hc' hd
  have ha0 : A.a % 2 = 0 := by omega
  have hb0 : A.b % 2 = 1 := by omega
  have hc0 : A.c % 2 = 1 := by omega
  have hd0 : A.d % 2 = 0 := by omega
  have hh : (A.a+A.d)%4 = 0 := by omega
  obtain ⟨a,ea⟩ : ∃ a : ℤ, A.a = 2*a := ⟨A.a/2,by omega⟩
  obtain ⟨b,eb⟩ : ∃ b : ℤ, A.b = 2*b+1 := ⟨A.b/2,by omega⟩
  obtain ⟨c,ec⟩ : ∃ c : ℤ, A.c = 2*c+1 := ⟨A.c/2,by omega⟩
  obtain ⟨d,ed⟩ : ∃ d : ℤ, A.d = 2*d := ⟨A.d/2,by omega⟩
  have h5 : 4 ∣ value A - (A.a+A.d) := by
    refine ⟨a^2+a*b+3*b^2+3*b+c^2+c+c*d+3*d^2+1, ?_⟩
    rw [value,quad,norm,norm,ea,eb,ec,ed]
    ring
  rw [h] at h5
  omega

private theorem collapse (p : ℕ) (hp : p % 2 = 1) (A B U : Vec)
    (ha : allowed p A) (hb : allowed p B)
    (hu : mulV A U = times 2 B) (hv : value U = 4)
    (hs : mulV B ⟨U.a+U.b,-U.b,-U.c,-U.d⟩ = times 2 A) : A = B := by
  obtain ⟨h1,h2⟩ := resTest p A B U ha hb hu
  rcases tiny U.a U.b U.c U.d hv h1 h2 with h|h|h
  · obtain ⟨a,b,c,d⟩ := h
    have hq : U = ⟨2,0,0,0⟩ := by cases U; simp_all
    rw [hq] at hu
    have h1 := congrArg Vec.a hu
    have h2 := congrArg Vec.b hu
    have h3 := congrArg Vec.c hu
    have h4 := congrArg Vec.d hu
    simp [mulV,times] at h1 h2 h3 h4
    cases A; cases B; simp_all
    <;> omega
  · obtain ⟨a,b,c,d⟩ := h
    have hq : U = ⟨1,-1,1,0⟩ := by cases U; simp_all
    rw [hq] at hu
    exact False.elim (badUnit p hp A B ha hb hu)
  · obtain ⟨a,b,c,d⟩ := h
    rw [a,b,c,d] at hs
    exact False.elim (badUnit p hp B A hb ha hs)

private theorem collapseDvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {A B : Vec} (ha : allowed p A) (hb : allowed p B)
    (hc : ∃ U, starProd A B = times (p : ℤ) U) : A = B := by
  obtain ⟨U,hU⟩ := hc
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply collapse p (by obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2; omega) A B U ha hb
  · have h := mulBack A B
    rw [hU,ha.1,show mulV A (times (p : ℤ) U) = times p (mulV A U) by
      simp only [mulV,times]; congr 1 <;> ring,
      show times (2*(p:ℤ)) B = times p (times 2 B) by simp only [times]; congr 1 <;> ring] at h
    have hi : Function.Injective (times (p : ℤ)) := by
      intro x y hh
      cases x; cases y
      simp [times,hp.ne_zero] at hh
      simpa only [Vec.mk.injEq] using hh
    exact hi h
  · have h := normProd A B
    rw [hU,ha.1,hb.1,show value (times (p : ℤ) U) = (p:ℤ)^2 * value U by
      simp only [times,value,quad,norm]; ring] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 hp')
    linear_combination h
  · let T : Vec := ⟨U.a+U.b,-U.b,-U.c,-U.d⟩
    have h := mulBack B A
    rw [flipBack,hU,hb.1,show Vec.mk ((times (p:ℤ) U).a+(times (p:ℤ) U).b)
        (-(times (p:ℤ) U).b) (-(times (p:ℤ) U).c) (-(times (p:ℤ) U).d) = times p T by
          simp only [times,T]; congr 1 <;> ring,
      show mulV B (times (p : ℤ) T) = times p (mulV B T) by
        simp only [mulV,times]; congr 1 <;> ring,
      show times (2*(p:ℤ)) A = times p (times 2 A) by simp only [times]; congr 1 <;> ring] at h
    have hi : Function.Injective (times (p : ℤ)) := by
      intro x y hh
      cases x; cases y
      simp [times,hp.ne_zero] at hh
      simpa only [Vec.mk.injEq] using hh
    exact hi h

private abbrev O (K : Type*) [CommRing K] := QuadraticAlgebra K (-3) 1

private theorem normNeg {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hp' : p ≠ 11) :
    ∃ h : O (ZMod p), h.norm = -1 := by
  let K := ZMod p
  have h2 := oddTwo hp
  have h11 : (11 : K) ≠ 0 := by
    intro h
    have h' := (ZMod.natCast_eq_zero_iff 11 p).mp (by simpa using h)
    exact hp' ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp h' |>.resolve_left (Fact.out : p.Prime).ne_one)
  let s := univ.image (fun x : K => x^2)
  let t := univ.image (fun x : K => -4-11*x^2)
  have hcard : ∀ f : K → K, (∀ a b, f a = f b → a = b ∨ a = -b) →
      p < 2 * (univ.image f).card := by
    intro f hf
    have h : ∀ a ∈ univ.image f, (univ.filter fun x => f x = a).card ≤ 2 := by
      intro a ha
      obtain ⟨b,_,rfl⟩ := mem_image.mp ha
      apply (card_le_card (t := {b,-b}) (fun i hi => by
        simpa using hf i b (mem_filter.mp hi).2)).trans
      exact card_le_two
    have h0 : (univ.filter fun x => f x = f 0).card = 1 := by
      rw [show (univ.filter fun x => f x = f 0) = {0} by
        ext x
        simp only [mem_filter,mem_univ,true_and,mem_singleton]
        exact ⟨fun h => by simpa using hf x 0 h, fun h => by rw [h]⟩]
      simp
    have hh : (∑ a ∈ univ.image f, (univ.filter fun x => f x = a).card) <
        ∑ _ ∈ univ.image f, 2 := sum_lt_sum h ⟨f 0,mem_image_of_mem _ (mem_univ 0),by rw [h0]; decide⟩
    rw [← card_eq_sum_card_fiberwise (fun a _ => mem_image_of_mem f (mem_univ a)),card_univ,ZMod.card,
      sum_const,nsmul_eq_mul,mul_comm] at hh
    exact hh
  have hs : p < 2*s.card := hcard _ (fun _ _ h => sq_eq_sq_iff_eq_or_eq_neg.mp h)
  have ht : p < 2*t.card := hcard _ (fun _ _ h => sq_eq_sq_iff_eq_or_eq_neg.mp
    (mul_left_cancel₀ h11 (sub_right_inj.mp h)))
  have he : (s ∩ t).Nonempty := by
    have hu := card_le_univ (s ∪ t)
    rw [ZMod.card] at hu
    have hv := card_union_add_card_inter s t
    exact card_pos.mp (by omega)
  obtain ⟨z,hz⟩ := he
  obtain ⟨hx,hy⟩ := mem_inter.mp hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  obtain ⟨y,_,h⟩ := mem_image.mp hy
  refine ⟨⟨(x-y)/2,y⟩,?_⟩
  rw [QuadraticAlgebra.norm_def]
  simp
  field_simp
  linear_combination -h

private def first {p : ℕ} (A : Vec) : O (ZMod p) := ⟨A.a,A.b⟩
private def second {p : ℕ} (A : Vec) : O (ZMod p) := ⟨A.c,A.d⟩

private theorem castNorm {p : ℕ} [Fact p.Prime] {A : Vec} (ha : allowed p A) :
    (first (p := p) A).norm + (second (p := p) A).norm = 0 := by
  have h := congrArg (fun x : ℤ => (x : ZMod p)) ha.1
  simp [first,second,QuadraticAlgebra.norm_def,value,quad,norm] at h ⊢
  linear_combination h

private theorem castBack {p : ℕ} [Fact p.Prime] (A B : Vec)
    (h1 : star (first (p := p) A) * first B + second A * star (second B) = 0)
    (h2 : star (first (p := p) A) * second B - second A * star (first B) = 0) :
    ∃ U, starProd A B = times (p : ℤ) U := by
  have ha := congrArg QuadraticAlgebra.re h1
  have hb := congrArg QuadraticAlgebra.im h1
  have hc := congrArg QuadraticAlgebra.re h2
  have hd := congrArg QuadraticAlgebra.im h2
  simp [first,second] at ha hb hc hd
  have h : ∀ i : ℤ, (i : ZMod p) = 0 → (p : ℤ) ∣ i :=
    fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd i p).mp
  obtain ⟨a,ha⟩ := h (starProd A B).a (by simp [starProd]; linear_combination ha)
  obtain ⟨b,hb⟩ := h (starProd A B).b (by simp [starProd]; linear_combination hb)
  obtain ⟨c,hc⟩ := h (starProd A B).c (by simp [starProd]; linear_combination hc)
  obtain ⟨d,hd⟩ := h (starProd A B).d (by simp [starProd]; linear_combination hd)
  exact ⟨⟨a,b,c,d⟩,by rw [times,← ha,← hb,← hc,← hd]⟩

private def line {K : Type*} [Field K] [DecidableEq K] (z : O K) : Option K :=
  if z.re = 0 then none else some (z.im / z.re)

private theorem sameLine {K : Type*} [Field K] [DecidableEq K] (z w : O K) (hz : z ≠ 0) (hw : w ≠ 0)
    (he : line z = line w) : ∃ r : K, w = algebraMap K (O K) r * z := by
  unfold line at he
  by_cases h : z.re = 0
  · have h' : w.re = 0 := by simpa [h] using he
    have hh : z.im ≠ 0 := by intro hh; apply hz; ext <;> simp [h,hh]
    exact ⟨w.im/z.im,by ext <;> simp [h,h',hh]⟩
  · have h' : w.re ≠ 0 := by intro h'; simp [h,h'] at he
    simp only [h,h',if_false,Option.some.injEq] at he
    refine ⟨w.re/z.re,?_⟩
    ext
    · simp [h]
    · simp
      rw [div_mul_eq_mul_div,eq_div_iff h]
      exact ((div_eq_div_iff h h').mp he).symm.trans (mul_comm _ _)

private def act {K : Type*} [Field K] (s t h z : O K) := s*z + t*h*star z
private def adj {K : Type*} [Field K] (s t h z : O K) := star s*z - t*h*star z

private theorem kill {K : Type*} [Field K] (s t h z : O K)
    (hh : h.norm = -1) (ha : s.norm + t.norm = 0) :
    adj s t h (act s t h z) = 0 := by
  have h1 := QuadraticAlgebra.algebraMap_norm_eq_mul_star s
  have h2 := QuadraticAlgebra.algebraMap_norm_eq_mul_star t
  have h3 := QuadraticAlgebra.algebraMap_norm_eq_mul_star h
  rw [hh,map_neg,map_one] at h3
  have h4 := congrArg (algebraMap K (O K)) ha
  rw [map_add,map_zero,h1,h2] at h4
  simp only [adj,act,star_add,star_mul,star_star]
  linear_combination z*h4 + t*star t*z*h3

private theorem unitDelta {p : ℕ} [Fact p.Prime] (hp : p ≠ 11) :
    IsUnit ((QuadraticAlgebra.omega : O (ZMod p)) - star QuadraticAlgebra.omega) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit,isUnit_iff_ne_zero,QuadraticAlgebra.norm_def]
  simp [QuadraticAlgebra.omega]
  intro h
  have h' := (ZMod.natCast_eq_zero_iff 11 p).mp (by push_cast; linear_combination h)
  exact hp ((Nat.dvd_prime (by decide : Nat.Prime 11)).mp h' |>.resolve_left (Fact.out : p.Prime).ne_one)

private theorem cutLine {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h : O K) (hh : h.norm = -1)
    (s t : O K) (ha : s.norm + t.norm = 0) (hz : IsUnit ((QuadraticAlgebra.omega : O K) -
      star QuadraticAlgebra.omega)) (hne : s ≠ 0 ∨ t ≠ 0) :
    ∃ z, act s t h z ≠ 0 ∧ ∀ y, ∃ r : K, act s t h y = algebraMap K (O K) r * act s t h z := by
  let w := (QuadraticAlgebra.omega : O K)
  have hu : IsUnit h := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by rw [hh]; simp)
  have he : act s t h 1 ≠ 0 ∨ act s t h w ≠ 0 := by
    by_contra! h0
    have h1 := h0.1
    have h2 := h0.2
    simp [act] at h1 h2
    have he : s = 0 := hz.mul_left_inj.mp (show s*(w-star w) = 0*(w-star w) by
      linear_combination h2 - star w * h1)
    rw [he,zero_add] at h1
    exact hne.elim (fun h => h he) (fun h => h (hu.mul_left_inj.mp (by rw [h1,zero_mul])))
  obtain ⟨z,hz0⟩ : ∃ z, act s t h z ≠ 0 := by
    rcases he with e|e
    · exact ⟨1,e⟩
    · exact ⟨w,e⟩
  refine ⟨z,hz0,fun y => ?_⟩
  let u := act s t h z
  let v := act s t h y
  have hd : u * star v = star u * v := by
    have h1 := QuadraticAlgebra.algebraMap_norm_eq_mul_star s
    have h2 := QuadraticAlgebra.algebraMap_norm_eq_mul_star t
    have h3 := QuadraticAlgebra.algebraMap_norm_eq_mul_star h
    rw [hh,map_neg,map_one] at h3
    have h4 := congrArg (algebraMap K (O K)) ha
    rw [map_add,map_zero,h1,h2] at h4
    simp only [u,v,act,star_add,star_mul,star_star]
    linear_combination (z*star y-star z*y)*h4 + t*star t*(z*star y-star z*y)*h3
  have hh' := congrArg QuadraticAlgebra.im hd
  simp at hh'
  by_cases h0 : u.re = 0
  · have h1 : u.im ≠ 0 := by intro hi; apply hz0; ext <;> simp [u] at * <;> assumption
    have h3 : v.re = 0 := by apply mul_left_cancel₀ (mul_ne_zero h2 h1); rw [h0] at hh'; linear_combination hh'
    exact ⟨v.im/u.im,by change v = _ * u; ext <;> simp [h0,h1,h3]⟩
  · exact ⟨v.re/u.re,by
      change v = _ * u
      ext
      · simp [h0]
      · simp
        field_simp
        apply mul_left_cancel₀ h2
        linear_combination -hh'⟩

private theorem sameImage {K : Type*} [Field K] (s t x y h : O K)
    (hh : h.norm = -1) (ha : s.norm+t.norm = 0)
    (hz : IsUnit ((QuadraticAlgebra.omega : O K)- star QuadraticAlgebra.omega))
    (hu : ∀ z, ∃ (r : K) (v : O K), act x y h z = algebraMap K (O K) r * act s t h v) :
    star s * x + t * star y = 0 ∧ star s * y - t * star x = 0 := by
  have hw : ∀ z, adj s t h (act x y h z) = 0 := by
    intro z
    obtain ⟨r,v,hr⟩ := hu z
    rw [hr]
    have he : star (algebraMap K (O K) r) = algebraMap K (O K) r := by ext <;> simp
    have hk := kill s t h v hh ha
    simp only [adj,star_mul,he]
    unfold adj at hk
    linear_combination (algebraMap K (O K) r) * hk
  have hn := QuadraticAlgebra.algebraMap_norm_eq_mul_star h
  rw [hh,map_neg,map_one] at hn
  have hs : ∀ z, (star s * x + t * star y)*z + (star s * y - t * star x)*h*star z = 0 := by
    intro z
    have h0 := hw z
    simp only [adj,act,star_add,star_mul,star_star] at h0
    linear_combination h0 - t * star y * z * hn
  let w := (QuadraticAlgebra.omega : O K)
  have h1 := hs 1
  have h2 := hs w
  simp only [mul_one,star_one] at h1
  have he : star s * x + t * star y = 0 := hz.mul_left_inj.mp
    (show (star s * x + t * star y)*(w-star w) = 0*(w-star w) by linear_combination h2 - star w*h1)
  rw [he,zero_add] at h1
  have hh' : IsUnit h := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by rw [hh]; simp)
  exact ⟨he,hh'.mul_left_inj.mp (by rw [h1,zero_mul])⟩

private theorem nonzeroVec {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {A : Vec} (ha : allowed p A) :
    first (p := p) A ≠ 0 ∨ second (p := p) A ≠ 0 := by
  by_contra! he
  have h1 := congrArg QuadraticAlgebra.re he.1
  have h2 := congrArg QuadraticAlgebra.im he.1
  have h3 := congrArg QuadraticAlgebra.re he.2
  have h4 := congrArg QuadraticAlgebra.im he.2
  simp [first,second,ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2 h3 h4
  obtain ⟨a,ea⟩ := h1
  obtain ⟨b,eb⟩ := h2
  obtain ⟨c,ec⟩ := h3
  obtain ⟨d,ed⟩ := h4
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hh := ha.1
  unfold value quad norm at hh
  rw [ea,eb,ec,ed] at hh
  have h : (p : ℤ) ∣ 2 := ⟨a^2+a*b+3*b^2+c^2+c*d+3*d^2,by
    apply mul_left_cancel₀ hp0
    linear_combination -hh⟩
  have hd : p ∣ 2 := by exact_mod_cast h
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  have := (Fact.out : p.Prime).two_le
  omega

private theorem lineBound {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hp' : p ≠ 11)
    {α : Type*} [Fintype α] (v : α → Vec) (hv : Function.Injective v)
    (ha : ∀ x, allowed p (v x)) : Fintype.card α ≤ p+1 := by
  obtain ⟨h,hh⟩ := normNeg hp hp'
  have hz := unitDelta hp'
  choose z h1 h2 using (fun a => cutLine (oddTwo hp) h hh _ _
    (castNorm (ha a)) hz (nonzeroVec hp (ha a)))
  let u := fun a => act (first (v a)) (second (v a)) h (z a)
  have hi : Function.Injective (fun a => line (u a)) := by
    intro a b he
    obtain ⟨r,hr⟩ := sameLine (u a) (u b) (h1 a) (h1 b) he
    apply hv
    apply collapseDvd Fact.out hp (ha a) (ha b)
    have hm := sameImage _ _ _ _ h hh (castNorm (ha a)) hz (by
      intro t
      obtain ⟨q,hq⟩ := h2 b t
      refine ⟨q*r,z a,?_⟩
      rw [hq, map_mul, mul_assoc]
      unfold u at hr
      rw [hr])
    exact castBack _ _ hm.1 hm.2
  simpa [Fintype.card_option,ZMod.card] using Fintype.card_le_of_injective _ hi

private def E := pentagonalSeries ℤ
private def E11 := PowerSeries.expand 11 (by decide) E
private def four (i : Fin 4) := if i.val < 2 then E else E11
private def F := (X : PowerSeries ℤ) * E^2 * E11^2

private theorem coeffE (n k : ℕ) (hk : k ≤ n) :
    coeff k (∏ j ∈ Icc 1 n, (1 - (X : PowerSeries ℤ)^j)) = coeff k E := by
  have h := (coeff_prod_one_sub_X_pow_eventually_eq ℤ k).and
    (Filter.eventually_ge_atTop (range n))
  obtain ⟨s,hs,hs'⟩ := h.exists
  let f := fun i : ℕ => (1 - (X : PowerSeries ℤ)^(i+1))
  have he : ∏ j ∈ Icc 1 n, (1 - (X : PowerSeries ℤ)^j) = ∏ j ∈ range n, f j := by
    refine prod_bij' (fun i _ => i-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_Icc] at hi; rw [mem_range]; omega
    · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
    · intro i hi; rw [mem_Icc] at hi; omega
    · intro i _; omega
    · intro i hi; rw [mem_Icc] at hi; simp [f,Nat.sub_add_cancel hi.1]
  rw [he,E,← hs,← prod_sdiff hs']
  have hzero : (X : PowerSeries ℤ)^(k+1) ∣ (∏ j ∈ s \ range n, f j) - 1 := by
    suffices ∀ t : Finset ℕ, (∀ i ∈ t, n ≤ i) → (X : PowerSeries ℤ)^(k+1) ∣ (∏ j ∈ t, f j) - 1 by
      apply this
      intro i hi
      exact Nat.le_of_not_gt (fun h => (mem_sdiff.mp hi).2 (mem_range.mpr h))
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      intro ht
      rw [prod_insert ha,show f a * (∏ i ∈ t, f i) - 1 =
        (f a - 1) * ∏ i ∈ t, f i + ((∏ i ∈ t, f i)-1) by ring]
      apply dvd_add _ (ih fun i hi => ht i (mem_insert_of_mem hi))
      apply dvd_mul_of_dvd_left
      rw [show f a - 1 = -(X : PowerSeries ℤ)^(a+1) by unfold f; ring,dvd_neg]
      exact pow_dvd_pow _ (by
        have hh := ht a (mem_insert_self _ _)
        omega)
  have h1 : (X : PowerSeries ℤ)^(k+1) ∣
      (∏ j ∈ s \ range n, f j) * (∏ j ∈ range n, f j) - (∏ j ∈ range n, f j) := by
    convert dvd_mul_of_dvd_left hzero (∏ j ∈ range n, f j) using 1
    ring
  have h2 := X_pow_dvd_iff.mp h1 k (by omega)
  rw [map_sub,sub_eq_zero] at h2
  exact h2.symm

private theorem coeffF (p : ℕ) : N p = coeff p F := by
  let a := ∏ j ∈ Icc 1 p, (1 - (X : PowerSeries ℤ)^j)
  let b := ∏ j ∈ Icc 1 p, (1 - (X : PowerSeries ℤ)^(11*j))
  have hb : b = PowerSeries.expand 11 (by decide) a := by
    simp [a,b,map_prod,expand_X, pow_mul]
  have ha : ∀ i ≤ p, coeff i a = coeff i E := fun i hi => coeffE p i hi
  have hc : ∀ i ≤ p, coeff i b = coeff i E11 := by
    intro i hi
    rw [hb,E11,coeff_expand,coeff_expand,ha _ (by omega)]
  have hm : ∀ i ≤ p, coeff i (a^2 * b^2) = coeff i (E^2 * E11^2) := by
    intro i hi
    have sq : ∀ (s t : PowerSeries ℤ), (∀ j ≤ p, coeff j s = coeff j t) →
        ∀ j ≤ p, coeff j (s^2) = coeff j (t^2) := by
      intro s t h j hj
      rw [sq,sq,coeff_mul,coeff_mul]
      apply sum_congr rfl
      intro z hz
      have hh := HasAntidiagonal.mem_antidiagonal.mp hz
      rw [h _ (by omega),h _ (by omega)]
    rw [coeff_mul,coeff_mul]
    apply sum_congr rfl
    intro z hz
    have hh := HasAntidiagonal.mem_antidiagonal.mp hz
    rw [sq a E ha _ (by omega),sq b E11 hc _ (by omega)]
  unfold N F
  rw [prod_mul_distrib,prod_pow,prod_pow,mul_assoc]
  cases p with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul,coeff_succ_X_mul]; exact hm n (by omega)

private def entry (i : Fin 4) (k : ℕ) : ℤ := coeff k (four i)

private theorem fourBound (i : Fin 4) (k : ℕ) (h : entry i k ≠ 0) :
    ∃ a : ℤ, k = (if i.val < 2 then 1 else 11)*pentagonal a ∧ |entry i k| = 1 := by
  have he : ∀ n : ℕ, coeff n E ≠ 0 → ∃ a : ℤ, n = pentagonal a ∧ |coeff n E| = 1 := by
    intro n hn
    obtain ⟨a,rfl⟩ := Set.mem_range.mp (not_not.mp (mt (coeff_pentagonalSeries_eq_zero_iff ℤ).mpr hn))
    exact ⟨a,rfl,by simp [E,coeff_pentagonalSeries_pentagonal,Int.coe_negOnePow]⟩
  unfold entry four at *
  by_cases hi : i.val < 2
  · simpa [hi] using he k (by simpa [hi] using h)
  · simp only [hi,if_false,E11,coeff_expand] at h ⊢
    by_cases hh : 11 ∣ k
    · rw [if_pos hh] at h ⊢
      obtain ⟨a,ha,he⟩ := he _ h
      exact ⟨a,by rw [← ha,Nat.mul_div_cancel' hh],he⟩
    · simp [hh] at h

private def encode (r s t u : ℤ) : Vec :=
  ⟨5*s+r-1,s-r,5*u+t-1,u-t⟩

private theorem encodeOK (p : ℕ) (r s t u : ℤ)
    (h : pentagonal r + pentagonal t + 11*pentagonal s + 11*pentagonal u = p-1)
    (hp : 0 < p) : allowed p (encode r s t u) := by
  simp only [allowed,encode,value,quad,norm]
  have he : (pentagonal r : ℤ) + pentagonal t + 11*pentagonal s + 11*pentagonal u = (p:ℤ)-1 := by
    have h1 : pentagonal r + pentagonal t + 11*pentagonal s + 11*pentagonal u + 1 = p := by omega
    have h2 := congrArg (fun n : ℕ => (n : ℤ)) h1
    push_cast at h2
    omega
  refine ⟨?_,by omega,by omega⟩
  linear_combination 2*he - two_mul_natCast_pentagonal r - two_mul_natCast_pentagonal t -
    11*two_mul_natCast_pentagonal s - 11*two_mul_natCast_pentagonal u

private theorem boundN {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hp' : p ≠ 11) :
    |N p| ≤ (p+1 : ℤ) := by
  have hp0 := (Fact.out : p.Prime).pos
  have he : F = X * ∏ i : Fin 4, four i := by simp [F,Fin.prod_univ_succ,four]; ring
  rw [coeffF,he,show p = p-1+1 by omega,coeff_succ_X_mul,coeff_prod]
  let s := finsuppAntidiag (univ : Finset (Fin 4)) (p-1)
  let f := fun k : Fin 4 →₀ ℕ => ∏ i, entry i (k i)
  let t := s.filter (fun k => f k ≠ 0)
  have h : ∀ k ∈ t, ∃ a : Fin 4 → ℤ, (∀ i, k i = (if i.val < 2 then 1 else 11) * pentagonal (a i)) ∧ |f k| = 1 := by
    intro k hk
    have hh := (mem_filter.mp hk).2
    have hh' : ∀ i, entry i (k i) ≠ 0 := by
      intro i hi
      exact hh (prod_eq_zero (mem_univ i) hi)
    choose a ha using fun i => fourBound i (k i) (hh' i)
    exact ⟨a,fun i => (ha i).1,by simp [f,abs_prod,fun i => (ha i).2]⟩
  choose a ha using fun k : t => h k.val k.property
  let v := fun k : t => encode (a k 0) (a k 2) (a k 1) (a k 3)
  have hv : Function.Injective v := by
    intro x y he
    have h1 := congrArg Vec.a he
    have h2 := congrArg Vec.b he
    have h3 := congrArg Vec.c he
    have h4 := congrArg Vec.d he
    simp only [v,encode] at h1 h2 h3 h4
    apply Subtype.ext
    ext i
    rw [(ha x).1 i,(ha y).1 i]
    congr 2
    have he1 : a x 0 = a y 0 := by omega
    have he2 : a x 1 = a y 1 := by omega
    have he3 : a x 2 = a y 2 := by omega
    have he4 : a x 3 = a y 3 := by omega
    fin_cases i
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  have hline := lineBound hp hp' v hv (by
    intro k
    apply encodeOK _ _ _ _ _ _ hp0
    have h1 : ∑ i, k.val i = p-1 := (mem_finsuppAntidiag.mp (mem_filter.mp k.property).1).1
    rw [Fin.sum_univ_four, (ha k).1,(ha k).1,(ha k).1,(ha k).1] at h1
    norm_num at h1
    omega)
  change |∑ k ∈ s, f k| ≤ _
  rw [← sum_filter_of_ne (p := fun k => f k ≠ 0) fun _ _ h => h]
  apply (abs_sum_le_sum_abs _ _).trans
  have ht : ∑ k ∈ t, |f k| = t.card := by
    rw [sum_congr rfl (g := fun _ => (1:ℤ)) (fun k hk => (h k hk).choose_spec.2)]
    simp
  change ∑ k ∈ t, |f k| ≤ _
  rw [ht]
  rw [Fintype.card_coe] at hline
  rw [Nat.sub_add_cancel hp0]
  exact_mod_cast hline

private theorem coeffDer {p : ℕ} [Fact p.Prime] (a : PowerSeries (ZMod p)) :
    coeff (p-1) (derivative (ZMod p) a) = 0 := by
  rw [coeff_derivative,show (↑(p-1):ZMod p)+1 = ↑p by
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (Fact.out : p.Prime).pos],ZMod.natCast_self,mul_zero]

private theorem coeffPowDer {p : ℕ} [Fact p.Prime] (a : PowerSeries (ZMod p))
    (ha : constantCoeff a = 0) (ha1 : coeff 1 a = 1)
    (k : ℕ) (hk : k < 2*(p-1)) :
    coeff (p-1) (a^k * derivative (ZMod p) a) = if k = p-1 then 1 else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  rcases lt_trichotomy k (p-1) with h|h|h
  · rw [if_neg h.ne]
    have he := coeffDer (a^(k+1))
    rw [derivative_pow, Nat.add_sub_cancel, mul_assoc,
      show (↑(k+1) : PowerSeries (ZMod p)) = C (↑(k+1) : ZMod p) from (map_natCast C _).symm, coeff_C_mul] at he
    have hn : (↑(k+1) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h' => by have := Nat.le_of_dvd (Nat.succ_pos _) h'; omega
    exact (mul_eq_zero.mp he).resolve_left hn
  · subst k
    rw [if_pos rfl]
    have h' : X ∣ a := by rw [← pow_one X, X_pow_dvd_iff]; simpa [coeff_zero_eq_constantCoeff] using ha
    obtain ⟨b,hb⟩ := h'
    rw [hb, mul_pow, mul_assoc, coeff_X_pow_mul',if_pos le_rfl, Nat.sub_self]
    have h1 : constantCoeff b = 1 := by rw [hb,coeff_succ_X_mul,coeff_zero_eq_constantCoeff] at ha1; exact ha1
    rw [coeff_zero_eq_constantCoeff,map_mul,map_pow,h1,one_pow,one_mul,← coeff_zero_eq_constantCoeff,coeff_derivative]
    simp [h1]
  · rw [if_neg h.ne']
    have h' : X ∣ a := by rw [← pow_one X, X_pow_dvd_iff]; simpa [coeff_zero_eq_constantCoeff] using ha
    exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h' k) _) _ h

private theorem coeffChange {p : ℕ} [Fact p.Prime] (a c g : PowerSeries (ZMod p))
    (ha : constantCoeff a = 0) (ha1 : coeff 1 a = 1) (hc : constantCoeff c = 1)
    (he : c^2 = 1 - 4*a^2 + 4*a^3) (hd : derivative (ZMod p) a = c*g)
    (hp : p ≠ 2) : coeff (p-1) g = (trace p : ZMod p) := by
  have hp0 := (Fact.out : p.Prime).two_le
  have hpow : ∀ i ≤ p-1, coeff i (c^p) = if i = 0 then 1 else 0 := by
    intro i hi
    cases i with
    | zero => simp [coeff_zero_eq_constantCoeff,hc]
    | succ i =>
      rw [if_neg (by omega)]
      have h : derivative (ZMod p) (c^p) = 0 := by
        rw [derivative_pow,show (p : PowerSeries (ZMod p)) = 0 by rw [← map_natCast C,ZMod.natCast_self,map_zero],zero_mul,zero_mul]
      have ho := congrArg (coeff i) h
      rw [coeff_derivative,map_zero,← Nat.cast_succ] at ho
      have hn : (↑(i+1) : ZMod p) ≠ 0 := by
        rw [Ne,ZMod.natCast_eq_zero_iff]
        exact fun h' => by have := Nat.le_of_dvd (Nat.succ_pos _) h'; omega
      exact (mul_eq_zero.mp ho).resolve_right hn
  have h1 : coeff (p-1) (c^p*g) = coeff (p-1) g := by
    rw [coeff_mul, sum_eq_single (0,p-1)]
    · simp [hpow 0 (by omega)]
    · intro z hz hn
      have h := HasAntidiagonal.mem_antidiagonal.mp hz
      rw [hpow _ (by omega),if_neg (by intro he; apply hn; ext <;> omega),zero_mul]
    · simp
  let P := (cubic (ZMod p))^(p/2)
  have h2 : P.natDegree < 2*(p-1) := by
    have hc : (cubic (ZMod p)).natDegree ≤ 3 := by
      unfold cubic
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · apply (Polynomial.natDegree_sub_le _ _).trans
        apply max_le
        · simp
        · exact (Polynomial.natDegree_mul_le).trans (by simp)
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
    apply Polynomial.natDegree_pow_le.trans_lt
    apply (Nat.mul_le_mul_left (p/2) hc).trans_lt
    obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
    omega
  let e := C (R := ZMod p)
  have h3 : P.eval₂ e a * derivative (ZMod p) a = c^p * g := by
    have h : p = 2*(p/2)+1 := by obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp; omega
    simp only [P,cubic,Polynomial.eval₂_pow,Polynomial.eval₂_add,Polynomial.eval₂_sub,
      Polynomial.eval₂_mul,Polynomial.eval₂_X,Polynomial.eval₂_one,Polynomial.eval₂_ofNat,← he,hd]
    rw [← pow_mul,← mul_assoc,← pow_succ,← h]
  rw [← h1,← h3,cubicCoeff hp]
  change _ = P.coeff (p-1)
  rw [Polynomial.eval₂_eq_sum_range, sum_mul,map_sum]
  simp only [mul_assoc,coeff_C_mul,e]
  rw [sum_eq_single (p-1)]
  · rw [coeffPowDer a ha ha1 _ (by omega),if_pos rfl,mul_one]
  · intro i hi hn
    rw [coeffPowDer a ha ha1 _ (by have := mem_range.mp hi; omega),if_neg hn,mul_zero]
  · intro h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at h; omega),zero_mul]

private abbrev ZS := PowerSeries ℤ
open PowerSeries.WithPiTopology

private def atom (e : ℕ) (a : ℤ) : ZS := C a * X ^ e
private def expansion {ι : Type*} (e : ι → ℕ) (w : ι → ℤ) : ZS :=
  ∑' r, atom (e r) (w r)

private def Local {ι : Type*} (e : ι → ℕ) : Prop :=
  ∀ n : ℕ, {r | e r ≤ n}.Finite

private theorem localProd {ι κ : Type*} {e : ι → ℕ} {f : κ → ℕ} (he : Local e) (hf : Local f) :
    Local (fun z : ι × κ => e z.1 + f z.2) := by
  intro n
  apply ((he n).prod (hf n)).subset
  intro x hx
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) hx, Nat.le_trans (Nat.le_add_left _ _) hx⟩

private theorem localWeight {ι : Type*} {e : ι → ℕ} (he : Local e) (w : ι → ℤ) :
    Summable fun a => atom (e a) (w a) := by
  rw [summable_iff_summable_coeff]
  intro n
  apply summable_of_hasFiniteSupport
  apply (he n).subset
  intro i hi
  simp only [atom,coeff_C_mul_X_pow,ne_eq] at hi
  rw [Set.mem_setOf_eq]
  by_contra! hh
  simp [ne_of_lt hh] at hi

private theorem expMul {ι κ : Type*} {e : ι → ℕ} {f : κ → ℕ} (he : Local e) (hf : Local f)
    (w : ι → ℤ) (v : κ → ℤ) :
    expansion e w * expansion f v =
      expansion (fun z : ι × κ => e z.1 + f z.2) (fun z => w z.1 * v z.2) := by
  rw [expansion,expansion,expansion,(localWeight he w).tsum_mul_tsum (localWeight hf v)]
  · apply tsum_congr
    intro z
    simp only [atom,map_mul,pow_add]
    ring
  · apply (localWeight (localProd he hf) (fun z => w z.1 * v z.2)).congr
    intro z
    simp only [atom,map_mul,pow_add]
    ring

private theorem expAdd {ι : Type*} {e : ι → ℕ} (he : Local e) (w v : ι → ℤ) :
    expansion e (fun i => w i + v i) = expansion e w + expansion e v := by
  simp only [expansion,atom,map_add,add_mul]
  exact (localWeight he w).tsum_add (localWeight he v)

private theorem expScale {ι : Type*} {e : ι → ℕ} (he : Local e) (w : ι → ℤ) (c : ℤ) :
    expansion e (fun i => c * w i) = c * expansion e w := by
  rw [expansion,expansion,← (localWeight he w).tsum_mul_left]
  apply tsum_congr
  intro i
  simp only [atom,map_mul,mul_assoc]
  rw [show C c = (c:ZS) from map_intCast C c]

private theorem expShift {ι : Type*} {e : ι → ℕ} (he : Local e) (w : ι → ℤ) (k : ℕ) :
    expansion (fun i => k+e i) w = X^k * expansion e w := by
  rw [expansion,expansion,← (localWeight he w).tsum_mul_left]
  exact tsum_congr fun i => by simp only [atom,pow_add]; ring

private theorem expReindex {ι κ : Type*} (s : ι ≃ κ)
    (e : ι → ℕ) (f : κ → ℕ) (w : ι → ℤ) (v : κ → ℤ)
    (he : ∀ i, e i = f (s i)) (hw : ∀ i, w i = v (s i)) :
    expansion e w = expansion f v := by
  rw [expansion,expansion,← s.tsum_eq]
  exact tsum_congr fun i => by rw [he,hw]

private def exponent (i : ℤ) (r : ℤ) : ℤ := 11 * (r*(r-1)/2) + i*r

private theorem exponentTwice (i r : ℤ) : 2 * exponent i r = 11*r*(r-1) + 2*i*r := by
  unfold exponent
  have h : r * (r-1) % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one r with h|h <;> simp [Int.mul_emod,h] <;> omega
  have h1 : 2 * (r*(r-1)/2) = r*(r-1) := by omega
  nlinarith

private theorem expPos (i r : ℤ) (h : 0 ≤ i) (hi : i ≤ 11) : 0 ≤ exponent i r := by
  have hr := exponentTwice i r
  rcases lt_trichotomy r 0 with h'|h'|h'
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show i-11 ≤ 0 by omega) h'.le]
  · simp [h',exponent]
  · nlinarith [mul_nonneg h h'.le, mul_nonneg h'.le (show r-1 ≥ 0 by omega)]

private def energy (i : ℤ) (r : ℤ) : ℕ := (exponent i r).toNat
private def sig (r : ℤ) : ℤ := Int.negOnePow r
private def G (i : ℤ) (k : ℕ) := expansion (energy i) (fun r => sig r * r^k)

private theorem energyLocal (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 11) : Local (energy i) := by
  intro n
  apply (Set.finite_Icc (-(n:ℤ)-1) ((n:ℤ)+1)).subset
  intro r hr
  have he : exponent i r ≤ n := by
    have : (exponent i r).toNat ≤ n := hr
    omega
  have h := exponentTwice i r
  constructor
  · by_contra! hh
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show i-11 ≤ 0 by omega) (show r ≤ 0 by omega),
      mul_nonneg_of_nonpos_of_nonpos (show r ≤ 0 by omega) (show r+1 ≤ 0 by omega)]
  · by_contra! hh
    nlinarith [mul_nonneg hi (show 0 ≤ r by omega),
      mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ r-1 by omega)]

private theorem sigAdd (r s : ℤ) : sig (r+s) = sig r * sig s := by
  simp [sig, Int.negOnePow_add]

private theorem sigNeg (r : ℤ) : sig (-r) = sig r := by simp [sig]

private theorem sigHalf (r : ℤ) : sig (1-r) = -sig r := by
  rw [sub_eq_add_neg,sigAdd,sigNeg]
  simp [sig]

private theorem reflect (i : ℤ) (k : ℕ) (hi : 0 ≤ i) (hi' : i ≤ 11) :
    G (11-i) k = (-1 : ZS)^k * G i k := by
  rw [G,G,show (-1 : ZS)^k = (((-1 : ℤ)^k : ℤ) : ZS) by push_cast; rfl,
    ← expScale (energyLocal i (by omega) (by omega))]
  apply expReindex (Equiv.neg ℤ)
  · intro r
    have h : exponent (11-i) r = exponent i (-r) := by
      nlinarith [exponentTwice (11-i) r, exponentTwice i (-r)]
    exact congrArg Int.toNat h
  · intro r
    simp only [Equiv.neg_apply,sigNeg]
    rw [show -r = (-1:ℤ)*r by ring,mul_pow]
    have h : (-1:ℤ)^k * (-1:ℤ)^k = 1 := by rw [← mul_pow]; norm_num
    linear_combination -sig r * r^k * h

private theorem twoZS : (2 : ZS) ≠ 0 := by
  intro h
  have h' := congrArg constantCoeff h
  rw [map_ofNat,map_zero] at h'
  norm_num at h'

private theorem Gzero : G 0 0 = 0 := by
  have h : G 0 0 = (-1:ℤ) * G 0 0 := by
    rw [G,← expScale (energyLocal 0 (by decide) (by decide))]
    apply expReindex (Equiv.subLeft (1:ℤ))
    · intro r
      have h : exponent 0 r = exponent 0 (1-r) := by
        nlinarith [exponentTwice 0 r,exponentTwice 0 (1-r)]
      exact congrArg Int.toNat h
    · intro r; simp [sigHalf]
  norm_num at h
  apply mul_left_cancel₀ twoZS
  linear_combination h

private theorem Gzero2 : G 0 2 = G 0 1 := by
  have h : G 0 2 = -G 0 0 + 2*G 0 1 - G 0 2 := by
    rw [G,G,G,sub_eq_add_neg,← neg_one_mul (expansion (energy 0) (fun r => sig r * r^0)),← neg_one_mul (expansion (energy 0) (fun r => sig r * r^2))]
    rw [show (2:ZS) = ((2 : ℤ) : ZS) by norm_num, show (-1:ZS) = ((-1:ℤ):ZS) by norm_num]
    have he := energyLocal 0 (by decide) (by decide)
    rw [← expScale he,← expScale he,← expScale he,← expAdd he,← expAdd he]
    apply expReindex (Equiv.subLeft (1:ℤ))
    · intro r
      have h : exponent 0 r = exponent 0 (1-r) := by
        nlinarith [exponentTwice 0 r,exponentTwice 0 (1-r)]
      exact congrArg Int.toNat h
    · intro r; simp [sigHalf]; ring
  rw [Gzero] at h
  apply mul_left_cancel₀ twoZS
  linear_combination h

private theorem expSeparate {d : ℕ} {ι κ : Type*} (e : Fin d → ι → ℕ)
    (f : Fin d → κ → ℕ) (he : ∀ b, Local (e b)) (hf : ∀ b, Local (f b))
    (w : Fin d → ι → ℤ) (v : Fin d → κ → ℤ) :
    expansion (fun z : Fin d × ι × κ => e z.1 z.2.1 + f z.1 z.2.2)
      (fun z => w z.1 z.2.1 * v z.1 z.2.2) =
    ∑ b, expansion (e b) (w b) * expansion (f b) (v b) := by
  have h : Local (fun z : Fin d × ι × κ => e z.1 z.2.1 + f z.1 z.2.2) := by
    intro n
    apply (Set.finite_iUnion (fun b => (Set.finite_singleton b).prod (localProd (he b) (hf b) n))).subset
    intro z hz
    exact Set.mem_iUnion.mpr ⟨z.1,rfl,hz⟩
  unfold expansion
  have hs := localWeight h (fun z => w z.1 z.2.1 * v z.1 z.2.2)
  rw [hs.tsum_prod,tsum_fintype]
  apply sum_congr rfl
  intro b _
  exact (expMul (he b) (hf b) (w b) (v b)).symm

private def pairEquiv : ℤ × ℤ ≃ Fin 2 × ℤ × ℤ where
  toFun z := (⟨((z.1-z.2)%2).toNat, by omega⟩,(z.1+z.2)/2,(z.1-z.2)/2)
  invFun z := (z.2.1+z.2.2+z.1.val,z.2.1-z.2.2)
  left_inv z := by ext <;> dsimp <;> omega
  right_inv z := by ext <;> dsimp <;> omega

private def pairE (i : ℤ) (b : Fin 2) (a : ℤ) := energy i a + energy i (a+b.val)
private def pairD (j : ℤ) (b : Fin 2) (n : ℤ) :=
  11*n*(n+b.val) + j*(2*n+b.val) + j

private theorem pairPos (j : ℤ) (h : 0 ≤ j) (h' : j ≤ 5) (b : Fin 2) (n : ℤ) :
    0 ≤ pairD j b n := by
  unfold pairD
  rcases show (b.val:ℤ) = 0 ∨ (b.val:ℤ) = 1 by omega with hb|hb <;> rw [hb]
  · by_cases hn : 0 ≤ n
    · nlinarith [mul_nonneg h hn]
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show j-5 ≤ 0 by omega) (show n ≤ 0 by omega),
        mul_nonneg_of_nonpos_of_nonpos (show n ≤ 0 by omega) (show n+1 ≤ 0 by omega)]
  · by_cases hn : 0 ≤ n
    · nlinarith [mul_nonneg h hn]
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show j-5 ≤ 0 by omega) (show n+1 ≤ 0 by omega),
        mul_nonneg_of_nonpos_of_nonpos (show n ≤ 0 by omega) (show n+1 ≤ 0 by omega)]


private theorem pairLocal (j : ℤ) (h : 0 ≤ j) (h' : j ≤ 5) (b : Fin 2) :
    Local (fun n => (pairD j b n).toNat) := by
  intro m
  apply (Set.finite_Icc (-(m:ℤ)-2) ((m:ℤ)+2)).subset
  intro n hn
  have he : pairD j b n ≤ m := by
    have : (pairD j b n).toNat ≤ m := hn
    omega
  unfold pairD at he
  have hb : 0 ≤ (b.val:ℤ) ∧ (b.val:ℤ) ≤ 1 := by omega
  constructor
  · by_contra! hh
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show j-5 ≤ 0 by omega) (show n ≤ 0 by omega),
      mul_nonneg_of_nonpos_of_nonpos (show n ≤ 0 by omega) (show n+2 ≤ 0 by omega),
      mul_nonneg_of_nonpos_of_nonpos (show n ≤ 0 by omega) (show (b.val:ℤ)-1 ≤ 0 by omega),
      mul_nonneg h hb.1]
  · by_contra! hh
    nlinarith [mul_nonneg h (show 0 ≤ n by omega),mul_nonneg h hb.1,
      mul_nonneg (show 0 ≤ n by omega) hb.1,mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-1 by omega)]

private def S (i j : ℤ) (k : ℕ) :=
  expansion (fun z : ℤ × ℤ =>
    (exponent i z.1 + exponent i z.2 + j*(z.1-z.2) + j).toNat)
    (fun z => sig z.1 * sig z.2 * (z.1-z.2)^k)

private def P (i : ℤ) (b : Fin 2) := expansion (pairE i b) (fun _ => sig b.val)
private def T (j : ℤ) (k : ℕ) (b : Fin 2) :=
  expansion (fun n => (pairD j b n).toNat) (fun n => (2*n+b.val)^k)

private theorem splitPair (i j : ℤ) (k : ℕ) (hi : 0 ≤ i) (hi' : i ≤ 11)
    (hj : 0 ≤ j) (hj' : j ≤ 5) :
    S i j k = P i 0 * T j k 0 + P i 1 * T j k 1 := by
  have he : ∀ b, Local (pairE i b) := by
    intro b m
    apply (energyLocal i hi hi' m).subset
    intro a ha
    exact Nat.le_trans (Nat.le_add_right _ _) ha
  rw [← Fin.sum_univ_two (fun b => P i b * T j k b)]
  unfold P T
  rw [← expSeparate _ _ he (pairLocal j hj hj')]
  unfold S
  apply expReindex pairEquiv
  · intro z
    obtain ⟨⟨b,a,n⟩,rfl⟩ := pairEquiv.symm.surjective z
    rw [Equiv.apply_symm_apply]
    change (exponent i (a+n+b.val) + exponent i (a-n) + j*(a+n+b.val-(a-n)) + j).toNat =
      (energy i a + energy i (a+b.val)) + (pairD j b n).toNat
    have h : exponent i (a+n+b.val) + exponent i (a-n) + j*(a+n+b.val-(a-n)) + j =
        exponent i a + exponent i (a+b.val) + pairD j b n := by
      unfold pairD
      nlinarith [exponentTwice i (a+n+b.val),exponentTwice i (a-n),
        exponentTwice i a,exponentTwice i (a+b.val)]
    rw [h,energy,energy]
    have := expPos i a hi hi'
    have := expPos i (a+b.val) hi hi'
    have := pairPos j hj hj' b n
    omega
  · intro z
    obtain ⟨⟨b,a,n⟩,rfl⟩ := pairEquiv.symm.surjective z
    rw [Equiv.apply_symm_apply]
    change sig (a+n+b.val) * sig (a-n) * (a+n+b.val-(a-n))^k = sig b.val * (2*n+b.val)^k
    rw [← sigAdd,show a+n+b.val+(a-n) = a+a+b.val by ring,sigAdd,sigAdd]
    have h : sig a * sig a = 1 := by rw [← sigAdd,← two_mul]; simp [sig, Int.negOnePow_two_mul]
    rw [h,one_mul,show a+n+b.val-(a-n) = 2*n+b.val by ring]


private theorem expSub {ι : Type*} {e : ι → ℕ} (he : Local e) (w v : ι → ℤ) :
    expansion e (fun i => w i - v i) = expansion e w - expansion e v := by
  simp only [expansion,atom,map_sub,sub_mul]
  exact (localWeight he w).tsum_sub (localWeight he v)

private theorem pairMoment (i j : ℤ) (k : ℕ) (hi : 0 ≤ i-j) (hi' : i+j ≤ 11)
    (hj : 0 ≤ j) :
    S i j k = X^j.toNat * expansion (fun z : ℤ × ℤ => energy (i+j) z.1 + energy (i-j) z.2)
      (fun z => sig z.1 * sig z.2 * (z.1-z.2)^k) := by
  have he := localProd (energyLocal (i+j) (by omega) hi') (energyLocal (i-j) hi (by omega))
  rw [← expShift he]
  unfold S
  apply expReindex (Equiv.refl _)
  · intro z
    have h : exponent i z.1 + exponent i z.2 + j*(z.1-z.2) + j =
        j + (exponent (i+j) z.1 + exponent (i-j) z.2) := by unfold exponent; ring
    rw [h]
    have h1 := expPos (i+j) z.1 (by omega) hi'
    have h2 := expPos (i-j) z.2 hi (by omega)
    simp only [energy,Equiv.refl_apply]
    omega
  · intro z; rfl

private theorem pairZero (i j : ℤ) (hi : 0 ≤ i-j) (hi' : i+j ≤ 11) (hj : 0 ≤ j) :
    S i j 0 = X^j.toNat * (G (i+j) 0 * G (i-j) 0) := by
  rw [pairMoment i j 0 hi hi' hj,G,G,expMul (energyLocal _ (by omega) hi') (energyLocal _ hi (by omega))]
  simp only [pow_zero,mul_one]

private theorem pairOne (i j : ℤ) (hi : 0 ≤ i-j) (hi' : i+j ≤ 11) (hj : 0 ≤ j) :
    S i j 1 = X^j.toNat * (G (i+j) 1 * G (i-j) 0 - G (i+j) 0 * G (i-j) 1) := by
  have he := energyLocal (i+j) (by omega) hi'
  have hf := energyLocal (i-j) hi (by omega)
  rw [pairMoment i j 1 hi hi' hj]
  simp only [G,expMul he hf,← expSub (localProd he hf)]
  congr 1
  apply expReindex (Equiv.refl _)
  · intro z; rfl
  · intro z; simp; ring


private theorem pairRev (i j : ℤ) (k : ℕ) (hi : 0 ≤ j-i) (hi' : i+j ≤ 11)
    (hj : 0 ≤ i) :
    S i j k = -(X^i.toNat * expansion (fun z : ℤ × ℤ => energy (i+j) z.1 + energy (j-i) z.2)
      (fun z => sig z.1 * sig z.2 * (z.1+z.2-1)^k)) := by
  have he := localProd (energyLocal (i+j) (by omega) hi') (energyLocal (j-i) hi (by omega))
  rw [← expShift he,← neg_one_mul,show (-1:ZS) = ((-1:ℤ):ZS) by norm_num,
    ← expScale (by
      intro m
      apply (he m).subset
      intro z hz
      exact Nat.le_trans (Nat.le_add_left _ _) hz)]
  unfold S
  apply expReindex ((Equiv.refl ℤ).prodCongr (Equiv.subLeft (1:ℤ)))
  · intro z
    have h : exponent i z.1 + exponent i z.2 + j*(z.1-z.2) + j =
        i + (exponent (i+j) z.1 + exponent (j-i) (1-z.2)) := by
      nlinarith [exponentTwice i z.1,exponentTwice i z.2,exponentTwice (i+j) z.1,
        exponentTwice (j-i) (1-z.2)]
    rw [h]
    have h1 := expPos (i+j) z.1 (by omega) hi'
    have h2 := expPos (j-i) (1-z.2) hi (by omega)
    change _ = i.toNat + ((exponent (i+j) z.1).toNat + (exponent (j-i) (1-z.2)).toNat)
    omega
  · intro z
    change _ = -1 * (sig z.1 * sig (1-z.2) * (z.1+(1-z.2)-1)^k)
    rw [sigHalf,show z.1+(1-z.2)-1 = z.1-z.2 by ring]
    ring

private theorem pairRevZero (j : ℤ) (hj : 0 ≤ j) (hj' : j ≤ 11) :
    S 0 j 0 = -G j 0 ^ 2 := by
  rw [pairRev 0 j 0 (by omega) (by omega) le_rfl,zero_add,sub_zero,pow_two,G,
    expMul (energyLocal j hj hj') (energyLocal j hj hj')]
  simp

private theorem pairRevOne (i j : ℤ) (hi : 0 ≤ j-i) (hi' : i+j ≤ 11)
    (hj : 0 ≤ i) :
    S i j 1 = X^i.toNat * (G (i+j) 0 * G (j-i) 0 -
      (G (i+j) 1 * G (j-i) 0 + G (i+j) 0 * G (j-i) 1)) := by
  have he := energyLocal (i+j) (by omega) hi'
  have hf := energyLocal (j-i) hi (by omega)
  rw [pairRev i j 1 hi hi' hj,← mul_neg]
  simp only [G,expMul he hf,← expAdd (localProd he hf),← expSub (localProd he hf)]
  congr 1
  rw [← neg_one_mul,show (-1:ZS) = ((-1:ℤ):ZS) by norm_num,← expScale (localProd he hf)]
  apply expReindex (Equiv.refl _)
  · intro z; rfl
  · intro z; simp; ring


private theorem pairTwo (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 11) :
    S i 0 2 = 2 * (G i 2 * G i 0 - G i 1 ^ 2) := by
  have he := energyLocal i hi hi'
  rw [pairMoment i 0 2 (by omega) (by omega) le_rfl,add_zero,sub_zero,pow_two]
  simp only [Int.toNat_zero,pow_zero,one_mul]
  have hs : G i 2 * G i 0 = G i 0 * G i 2 := mul_comm _ _
  rw [show (2:ZS) * (G i 2 * G i 0 - G i 1 * G i 1) =
      G i 2 * G i 0 + G i 0 * G i 2 - 2 * (G i 1 * G i 1) by rw [hs]; ring]
  rw [show (2:ZS) = ((2:ℤ):ZS) by norm_num]
  simp only [G,expMul he he,← expScale (localProd he he),← expAdd (localProd he he),
    ← expSub (localProd he he)]
  apply expReindex (Equiv.refl _)
  · intro z; rfl
  · intro z; simp; ring


private theorem twoColumns (p r s t u v a b c d e f : ZS)
    (h : u*a+v*b = 0) :
    ((p*c+r*d)*(s*a+t*b)-(s*c+t*d)*(p*a+r*b))*(u*e+v*f) =
      (u*c+v*d)*((p*e+r*f)*(s*a+t*b)-(s*e+t*f)*(p*a+r*b)) := by
  linear_combination (p*t-r*s)*(c*f-d*e)*h

private theorem pairDet (i j l : ℤ) (k : ℕ)
    (hi : 0 ≤ i) (hi' : i ≤ 11) (hj : 0 ≤ j) (hj' : j ≤ 5)
    (hl : 0 ≤ l) (hl' : l ≤ 5) :
    (S i l k * G j 0 ^ 2 - S j l k * G i 0 ^ 2) * S 0 j 0 =
      S 0 l k * (S i j 0 * G j 0 ^ 2 - S j j 0 * G i 0 ^ 2) := by
  have h0 (a : ℤ) (ha : 0 ≤ a) (ha' : a ≤ 11) : S a 0 0 = G a 0 ^ 2 := by
    rw [pairZero a 0 (by omega) (by omega) le_rfl,add_zero,sub_zero,pow_two]
    simp
  rw [← h0 i hi hi',← h0 j hj (by omega)]
  have h : S 0 0 0 = 0 := by rw [h0 0 le_rfl (by decide),Gzero]; simp
  rw [splitPair 0 0 0 le_rfl (by decide) le_rfl (by decide)] at h
  rw [splitPair i l k hi hi' hl hl',splitPair j l k hj (by omega) hl hl',
    splitPair i 0 0 hi hi' le_rfl (by decide),splitPair j 0 0 hj (by omega) le_rfl (by decide),
    splitPair 0 j 0 le_rfl (by decide) hj hj',splitPair 0 l k le_rfl (by decide) hl hl',
    splitPair i j 0 hi hi' hj hj',splitPair j j 0 hj (by omega) hj hj']
  exact twoColumns _ _ _ _ _ _ _ _ _ _ _ _ h

private theorem expCoeff {ι : Type*} {e : ι → ℕ} (he : Local e) (w : ι → ℤ) (n : ℕ) :
    coeff n (expansion e w) = ∑' i, coeff n (atom (e i) (w i)) := by
  exact ((localWeight he w).hasSum.map (coeff n) (continuous_coeff ℤ n)).tsum_eq.symm

private theorem gUnit (i : ℤ) (hi : 0 < i) (hi' : i < 11) : constantCoeff (G i 0) = 1 := by
  rw [← coeff_zero_eq_constantCoeff,G,expCoeff (energyLocal i hi.le hi'.le)]
  rw [tsum_eq_single (0:ℤ)]
  · simp [atom,energy,exponent,sig]
  · intro r hr
    have h : 0 < exponent i r := by
      rcases lt_or_gt_of_ne hr with h|h
      · nlinarith [exponentTwice i r,mul_pos_of_neg_of_neg (show i-11 < 0 by omega) h,
          mul_nonneg_of_nonpos_of_nonpos h.le (show r+1 ≤ 0 by omega)]
      · nlinarith [exponentTwice i r,mul_pos hi h,mul_nonneg h.le (show r-1 ≥ 0 by omega)]
    simp [atom,energy,ne_of_gt (show 0 < (exponent i r).toNat by omega)]


private abbrev K := FractionRing ZS
private abbrev liftS := algebraMap ZS K
local instance : CharZero K where
  cast_injective m n h := by
    have hz : liftS (m : ZS) = liftS (n : ZS) := by simpa using h
    have hk := congrArg constantCoeff ((IsFractionRing.injective ZS K) hz)
    simpa using hk

private def g (i : ℤ) := liftS (G i 0)
private def a (i : ℤ) := liftS (G i 1)
private def b (i : ℤ) := liftS (G i 2)
private def qK := liftS X
private def L (i : ℤ) := a i / g i
private def R (i : ℤ) := L i ^ 2 - b i / g i
private def Z (i : ℤ) := L i + i/11 - 1/2

private theorem gn (i : ℤ) (hi : 0 < i) (hi' : i < 11) : g i ≠ 0 := by
  intro h
  have hz := (IsFractionRing.injective ZS K) (h.trans (map_zero liftS).symm)
  have h' := congrArg constantCoeff hz
  rw [gUnit i hi hi',map_zero] at h'
  exact one_ne_zero h'

private theorem qn : qK ≠ 0 := by
  intro h
  have hz := (IsFractionRing.injective ZS K) (h.trans (map_zero liftS).symm)
  exact X_ne_zero hz

private theorem gReflect (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 11) :
    g (11-i) = g i ∧ a (11-i) = -a i ∧ b (11-i) = b i := by
  simp [g,a,b,reflect i _ hi hi']

private theorem ZReflect (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 11) :
    Z (11-i) = - Z i := by
  obtain ⟨hg,ha,_⟩ := gReflect i hi hi'
  rw [Z,Z,L,L,hg,ha]
  push_cast
  field_simp
  <;> ring

private theorem diffR (i j : ℤ) (hi : j < i) (hi' : i ≤ 5) (hj : 0 < j) :
    R j - R i = qK^j.toNat * g (i+j) * g (i-j) * a 0 ^ 2 / (g i^2 * g j^2) := by
  have h := pairDet i j 0 2 (by omega) (by omega) hj.le (by omega) le_rfl (by decide)
  rw [pairTwo i (by omega) (by omega),pairTwo j (by omega) (by omega),
    pairTwo 0 le_rfl (by decide),pairRevZero j hj.le (by omega),
    pairZero i j (by omega) (by omega) hj.le,pairZero j j (by omega) (by omega) hj.le,
    sub_self,Gzero] at h
  have hd := congrArg liftS h
  simp only [map_mul,map_sub,map_neg,map_pow,map_zero,map_ofNat,← g.eq_def,← a.eq_def,← b.eq_def,← qK.eq_def] at hd
  have hn := gn i (by omega) (by omega)
  have hn' := gn j hj (by omega)
  rw [R,R,L,L]
  field_simp
  apply mul_left_cancel₀ (show (2:K)*g j ^ 2 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ hn'))
  linear_combination -hd


private theorem pairZ (i j : ℤ) (hi : 0 < i) (hi' : i ≤ 5)
    (hj : 0 < j) (hj' : j ≤ 5) (hne : i ≠ j) :
    liftS (S i j 1) = liftS (S i j 0) * (Z (i+j) +
       (if j < i then -Z (i-j) else Z (j-i)) - 2*(j:K)/11) := by
  have hn := gn (i+j) (by omega) (by omega)
  split
  · next h =>
    have hm := gn (i-j) (by omega) (by omega)
    rw [pairOne i j (by omega) (by omega) hj.le,pairZero i j (by omega) (by omega) hj.le]
    simp only [map_mul,map_pow,map_sub,← qK.eq_def,← a.eq_def,← g.eq_def,Z,L]
    push_cast
    field_simp
    <;> ring
  · next h =>
    have hm := gn (j-i) (by omega) (by omega)
    rw [pairRevOne i j (by omega) (by omega) hi.le,pairRev i j 0 (by omega) (by omega) hi.le]
    simp only [pow_zero,mul_one,map_mul,map_pow,map_neg,map_sub,map_add,← qK.eq_def,← a.eq_def,← g.eq_def,Z,L]
    rw [← show G (i+j) 0 * G (j-i) 0 = expansion
      (fun z : ℤ × ℤ => energy (i+j) z.1 + energy (j-i) z.2)
      (fun z => sig z.1 * sig z.2) by
      rw [G,G,expMul (energyLocal _ (by omega) (by omega)) (energyLocal _ (by omega) (by omega))]
      simp]
    simp only [map_mul,← g.eq_def]
    push_cast
    field_simp
    <;> ring


private theorem pairDeriv (i j : ℤ) (hi : 0 < i) (hi' : i ≤ 5)
    (hj : 0 < j) (hj' : j ≤ 5) (hne : i ≠ j) :
    liftS (S i j 0) * (Z (i+j) + (if j < i then -Z (i-j) else Z (j-i)) - 2*Z j) =
      -(qK^j.toNat * g (j+j) * a 0) * g i^2 / g j^2 := by
  have h := congrArg liftS (pairDet i j j 1 hi.le (by omega) hj.le hj' hj.le hj')
  rw [pairRevZero j hj.le (by omega),pairRevOne 0 j (by omega) (by omega) le_rfl,
    pairOne j j (by omega) (by omega) hj.le,pairZero j j (by omega) (by omega) hj.le,
    sub_self,Gzero,zero_add,sub_zero] at h
  simp only [map_mul,map_sub,map_neg,map_pow,map_zero,map_add,← g.eq_def,← a.eq_def,← qK.eq_def,
    Int.toNat_zero,pow_zero,one_mul,mul_zero,zero_mul,sub_zero,zero_sub] at h
  rw [pairZ i j hi hi' hj hj' hne] at h
  have hn := gn j hj (by omega)
  rw [Z.eq_def j,L.eq_def j]
  field_simp at h ⊢
  linear_combination -h

private theorem zDiff (i j : ℤ) (hi : 0 < i) (hi' : i ≤ 5)
    (hj : 0 < j) (hj' : j ≤ 5) (hne : i ≠ j) :
    (R i - R j) * (Z (i+j) + (if j < i then -Z (i-j) else Z (j-i)) - 2*Z j) =
      qK^j.toNat * g (j+j) * a 0 ^ 3 / g j ^ 4 := by
  have h := pairDeriv i j hi hi' hj hj' hne
  have hn := gn i hi (by omega)
  have hm := gn j hj (by omega)
  have hr : R i - R j = -(liftS (S i j 0) * a 0 ^ 2 / (g i^2 * g j^2)) := by
    rcases lt_or_gt_of_ne hne with h1|h1
    · rw [diffR j i h1 hj' hi,pairRev i j 0 (by omega) (by omega) hi.le]
      simp only [pow_zero,mul_one,map_neg,map_mul,map_pow,← qK.eq_def]
      rw [← show G (i+j) 0 * G (j-i) 0 = expansion
      (fun z : ℤ × ℤ => energy (i+j) z.1 + energy (j-i) z.2)
      (fun z => sig z.1 * sig z.2) by
      rw [G,G,expMul (energyLocal _ (by omega) (by omega)) (energyLocal _ (by omega) (by omega))]
      simp]
      simp only [map_mul,← g.eq_def]
      rw [add_comm j i,mul_comm (g j ^ 2)]
      ring
    · rw [← neg_sub,diffR i j h1 hi' hj,pairZero i j (by omega) (by omega) hj.le]
      simp only [map_mul,map_pow,← g.eq_def,← qK.eq_def]
      ring
  rw [hr]
  field_simp at h ⊢
  linear_combination -a 0 ^ 2 * h


private def tripleEquiv : ℤ × ℤ × ℤ ≃ Fin 3 × (ℤ × ℤ) × ℤ where
  toFun z :=
    let m := z.1+z.2.1+z.2.2
    (⟨(m%3).toNat,by omega⟩, (z.1-m/3,z.2.1-m/3),m/3)
  invFun z := (z.2.1.1+z.2.2,z.2.1.2+z.2.2,z.1.val-z.2.1.1-z.2.1.2+z.2.2)
  left_inv z := by ext <;> dsimp <;> omega
  right_inv z := by ext <;> dsimp <;> omega

private def tripleE (i j k : ℤ) (l : Fin 3) (z : ℤ × ℤ) :=
  energy i z.1 + (energy j z.2 + energy k (l.val-z.1-z.2))
private def tripleD (l : Fin 3) (n : ℤ) := 11 * (n*(3*n-1)/2+n*l.val)

private theorem tripleTwice (l : Fin 3) (n : ℤ) :
    2 * tripleD l n = 11 * (n*(3*n-1)+2*n*l.val) := by
  have h : n*(3*n-1) % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one n with h|h <;>
      simp [Int.mul_emod,Int.sub_emod,h]
  have h1 : 2*(n*(3*n-1)/2) = n*(3*n-1) := by omega
  unfold tripleD
  nlinarith

private theorem triplePos (l : Fin 3) (n : ℤ) : 0 ≤ tripleD l n := by
  have h := tripleTwice l n
  rcases lt_trichotomy n 0 with hn|hn|hn
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show n ≤ 0 by omega) (show (l.val:ℤ)-2 ≤ 0 by omega),
      mul_nonneg_of_nonpos_of_nonpos (show n ≤ 0 by omega) (show n+1 ≤ 0 by omega)]
  · simp [hn,tripleD]
  · nlinarith [mul_nonneg hn.le (show 0 ≤ (l.val:ℤ) by omega),mul_nonneg hn.le (show 0 ≤ n-1 by omega)]

private theorem tripleLocal (l : Fin 3) : Local (fun n => (tripleD l n).toNat) := by
  intro m
  apply (Set.finite_Icc (-(m:ℤ)-2) ((m:ℤ)+2)).subset
  intro n hn
  have he : tripleD l n ≤ m := by
    have : (tripleD l n).toNat ≤ m := hn
    omega
  have h := tripleTwice l n
  constructor
  · by_contra! hh
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show n ≤ 0 by omega) (show (l.val:ℤ)-2 ≤ 0 by omega),
      mul_nonneg_of_nonpos_of_nonpos (show n ≤ 0 by omega) (show n+2 ≤ 0 by omega)]
  · by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ (l.val:ℤ) by omega),
      mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-1 by omega)]

private def Y (l : Fin 3) (d : ℕ) :=
  expansion (fun n => (tripleD l n).toNat) (fun n => sig n * (2*(3*n+l.val)-1)^d)

private theorem cancelY (d : ℕ) (hd : d = 0 ∨ d = 2) : Y 2 d = 0 := by
  have h : Y 2 d = (-1:ℤ) * Y 2 d := by
    rw [Y, ← expScale (tripleLocal 2)]
    apply expReindex (Equiv.subLeft (-1:ℤ))
    · intro n
      have h : tripleD 2 n = tripleD 2 (-1-n) := by
        have h1 := tripleTwice 2 n
        have h2 := tripleTwice 2 (-1-n)
        norm_num at h1 h2
        nlinarith
      exact congrArg Int.toNat h
    · intro n
      change _ = -1 * (sig (-1-n) * (2*(3*(-1-n)+2)-1)^d)
      rw [show -1-n = -(1+n) by ring,sigNeg,sigAdd]
      norm_num [show sig 1 = -1 by simp [sig]]
      rcases hd with rfl|rfl <;> ring_nf <;> simp
  norm_num at h
  apply mul_left_cancel₀ twoZS
  linear_combination h


private theorem Ysame (d : ℕ) (hd : d = 0 ∨ d = 2) : Y 1 d = Y 0 d := by
  unfold Y
  apply expReindex (Equiv.neg ℤ)
  · intro n
    have h1 := tripleTwice 1 n
    have h2 := tripleTwice 0 (-n)
    norm_num at h1 h2
    exact congrArg Int.toNat (show tripleD 1 n = tripleD 0 (-n) by nlinarith)
  · intro n
    change sig n * (2*(3*n+1)-1)^d = sig (-n) * (2*(3*(-n)+0)-1)^d
    rw [sigNeg]
    rcases hd with rfl|rfl <;> ring_nf <;> simp

private def tr (i j k : ℤ) (w : ℤ → ℤ → ℤ → ℤ) :=
  expansion (fun z : ℤ × ℤ × ℤ => energy i z.1 + (energy j z.2.1 + energy k z.2.2))
    (fun z => sig z.1 * (sig z.2.1 * sig z.2.2) * w z.1 z.2.1 z.2.2)

private def centered (w : ℤ → ℤ → ℤ → ℤ) (d : ℕ) (x y z : ℤ) :=
  w x y z * (2*(x+y+z)-1)^d

private def rest (i j k : ℤ) (w : ℤ → ℤ → ℤ → ℤ) (l : Fin 3) :=
  expansion (tripleE i j k l)
    (fun z => sig l.val * w z.1 z.2 (l.val-z.1-z.2))

private theorem trSplit (i j k : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (h : i+j+k = 11) (w : ℤ → ℤ → ℤ → ℤ)
    (hw : ∀ x y z n, w (x+n) (y+n) (z+n) = w x y z)
    (d : ℕ) (hd : d = 0 ∨ d = 2) :
    tr i j k (centered w d) = (rest i j k w 0 + rest i j k w 1) * Y 0 d := by
  have he : ∀ l, Local (tripleE i j k l) := by
    intro l m
    apply (localProd (energyLocal i hi (by omega)) (energyLocal j hj (by omega)) m).subset
    intro z hz
    change energy i z.1 + (energy j z.2 + _) ≤ m at hz
    change energy i z.1 + energy j z.2 ≤ m
    omega
  have hs : tr i j k (centered w d) = ∑ l, rest i j k w l * Y l d := by
    unfold rest Y
    rw [← expSeparate _ _ he tripleLocal]
    unfold tr
    apply expReindex tripleEquiv
    · intro z
      obtain ⟨⟨l,⟨x,y⟩,n⟩,rfl⟩ := tripleEquiv.symm.surjective z
      rw [Equiv.apply_symm_apply]
      let t := (l.val:ℤ)-x-y
      change energy i (x+n) + (energy j (y+n) + energy k (t+n)) =
        energy i x + (energy j y + energy k t) + (tripleD l n).toNat
      have h1 : exponent i (x+n) + exponent j (y+n) + exponent k (t+n) =
          exponent i x + exponent j y + exponent k t + tripleD l n := by
        have hh : x+y+t = l.val := by unfold t; ring
        nlinarith [exponentTwice i (x+n),exponentTwice j (y+n),exponentTwice k (t+n),
          exponentTwice i x,exponentTwice j y,exponentTwice k t,tripleTwice l n,
          congrArg (fun a => a*n) h,congrArg (fun a => a*n) hh]
      have h2 := expPos i x hi (by omega)
      have h3 := expPos j y hj (by omega)
      have h4 := expPos k t hk (by omega)
      have h5 := expPos i (x+n) hi (by omega)
      have h6 := expPos j (y+n) hj (by omega)
      have h7 := expPos k (t+n) hk (by omega)
      have h8 := triplePos l n
      unfold energy
      omega
    · intro z
      obtain ⟨⟨l,⟨x,y⟩,n⟩,rfl⟩ := tripleEquiv.symm.surjective z
      rw [Equiv.apply_symm_apply]
      let t := (l.val:ℤ)-x-y
      change sig (x+n) * (sig (y+n) * sig (t+n)) * centered w d (x+n) (y+n) (t+n) =
        sig l.val * w x y t * (sig n * (2*(3*n+l.val)-1)^d)
      unfold centered
      rw [hw,← sigAdd,← sigAdd,show x+n+(y+n+(t+n)) = l.val + (n+n) + n by unfold t; ring,
        sigAdd,sigAdd,← two_mul,show sig (2*n) = 1 by simp [sig,Int.negOnePow_two_mul],
        show x+n+(y+n)+(t+n) = 3*n+l.val by unfold t; ring]
      ring
  rw [hs,Fin.sum_univ_three,cancelY d hd,Ysame d hd]
  ring


private theorem trRatio (i j k : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (h : i+j+k = 11) (w : ℤ → ℤ → ℤ → ℤ)
    (hw : ∀ x y z n, w (x+n) (y+n) (z+n) = w x y z) :
    tr i j k (centered w 2) * Y 0 0 = tr i j k w * Y 0 2 := by
  have h0 := trSplit i j k hi hj hk h w hw 0 (Or.inl rfl)
  rw [show centered w 0 = w by funext x y z; simp [centered]] at h0
  rw [trSplit i j k hi hj hk h w hw 2 (Or.inr rfl),h0]
  ring

private theorem trMon (i j k : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (h : i+j+k = 11) (m n l : ℕ) :
    tr i j k (fun x y z => x^m * y^n * z^l) = G i m * (G j n * G k l) := by
  have hi' := energyLocal i hi (by omega)
  have hj' := energyLocal j hj (by omega)
  have hk' := energyLocal k hk (by omega)
  rw [G,G,G,expMul hj' hk',expMul hi' (localProd hj' hk')]
  exact expReindex (Equiv.refl _) _ _ _ _ (fun _ => rfl) (fun z => by simp; ring)

private theorem trAdd (i j k : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (h : i+j+k = 11) (w v : ℤ → ℤ → ℤ → ℤ) :
    tr i j k (fun x y z => w x y z + v x y z) = tr i j k w + tr i j k v := by
  have he := localProd (energyLocal i hi (by omega))
    (localProd (energyLocal j hj (by omega)) (energyLocal k hk (by omega)))
  unfold tr
  rw [← expAdd he]
  exact expReindex (Equiv.refl _) _ _ _ _ (fun _ => rfl) (fun z => by simp; ring)

private theorem trScale (i j k : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (h : i+j+k = 11) (w : ℤ → ℤ → ℤ → ℤ) (c : ℤ) :
    tr i j k (fun x y z => c * w x y z) = (c:ZS) * tr i j k w := by
  have he := localProd (energyLocal i hi (by omega))
    (localProd (energyLocal j hj (by omega)) (energyLocal k hk (by omega)))
  unfold tr
  rw [← expScale he]
  exact expReindex (Equiv.refl _) _ _ _ _ (fun _ => rfl) (fun z => by simp; ring)

private def mix (x y z : ℤ) := (x-y)^2*(x+y-2*z)

private theorem mixBase : tr 0 0 11 (mix) =
    -4 * G 0 1 ^ 3 := by
  rw [show (mix) = (fun x y z =>
    (-2:ℤ) * (x^0 * y^2 * z^1) +
    (1:ℤ) * (x^0 * y^3 * z^0) +
    (4:ℤ) * (x^1 * y^1 * z^1) +
    (-1:ℤ) * (x^1 * y^2 * z^0) +
    (-2:ℤ) * (x^2 * y^0 * z^1) +
    (-1:ℤ) * (x^2 * y^1 * z^0) +
    (1:ℤ) * (x^3 * y^0 * z^0)) by funext x y z; simp only [centered,mix]; ring]
  simp only [trAdd 0 0 11 (by decide) (by decide) (by decide) (by decide)]
  simp only [trScale 0 0 11 (by decide) (by decide) (by decide) (by decide)]
  simp only [trMon 0 0 11 (by decide) (by decide) (by decide) (by decide)]
  simp only [show ∀ k, G 11 k = (-1:ZS)^k * G 0 k from fun k => reflect 0 k le_rfl (by decide),Gzero,Gzero2]
  norm_num
  <;> ring_nf <;> simp

private theorem mixMoment : tr 0 0 11 (centered mix 2) =
    12 * G 0 1 ^ 3 - 16 * G 0 1 ^ 2 * G 0 3 := by
  rw [show (centered mix 2) = (fun x y z =>
    (-2:ℤ) * (x^0 * y^2 * z^1) +
    (8:ℤ) * (x^0 * y^2 * z^2) +
    (-8:ℤ) * (x^0 * y^2 * z^3) +
    (1:ℤ) * (x^0 * y^3 * z^0) +
    (4:ℤ) * (x^0 * y^3 * z^1) +
    (-12:ℤ) * (x^0 * y^3 * z^2) +
    (-4:ℤ) * (x^0 * y^4 * z^0) +
    (4:ℤ) * (x^0 * y^5 * z^0) +
    (4:ℤ) * (x^1 * y^1 * z^1) +
    (-16:ℤ) * (x^1 * y^1 * z^2) +
    (16:ℤ) * (x^1 * y^1 * z^3) +
    (-1:ℤ) * (x^1 * y^2 * z^0) +
    (-4:ℤ) * (x^1 * y^2 * z^1) +
    (12:ℤ) * (x^1 * y^2 * z^2) +
    (4:ℤ) * (x^1 * y^4 * z^0) +
    (-2:ℤ) * (x^2 * y^0 * z^1) +
    (8:ℤ) * (x^2 * y^0 * z^2) +
    (-8:ℤ) * (x^2 * y^0 * z^3) +
    (-1:ℤ) * (x^2 * y^1 * z^0) +
    (-4:ℤ) * (x^2 * y^1 * z^1) +
    (12:ℤ) * (x^2 * y^1 * z^2) +
    (8:ℤ) * (x^2 * y^2 * z^0) +
    (-8:ℤ) * (x^2 * y^3 * z^0) +
    (1:ℤ) * (x^3 * y^0 * z^0) +
    (4:ℤ) * (x^3 * y^0 * z^1) +
    (-12:ℤ) * (x^3 * y^0 * z^2) +
    (-8:ℤ) * (x^3 * y^2 * z^0) +
    (-4:ℤ) * (x^4 * y^0 * z^0) +
    (4:ℤ) * (x^4 * y^1 * z^0) +
    (4:ℤ) * (x^5 * y^0 * z^0)) by funext x y z; simp only [centered,mix]; ring]
  simp only [trAdd 0 0 11 (by decide) (by decide) (by decide) (by decide)]
  simp only [trScale 0 0 11 (by decide) (by decide) (by decide) (by decide)]
  simp only [trMon 0 0 11 (by decide) (by decide) (by decide) (by decide)]
  simp only [show ∀ k, G 11 k = (-1:ZS)^k * G 0 k from fun k => reflect 0 k le_rfl (by decide),Gzero,Gzero2]
  norm_num
  <;> ring

private theorem mainMoment : tr 1 2 8 (centered (fun _ _ _ => 1) 2) =
    4*(G 1 2 * G 2 0 * G 8 0 + G 1 0 * G 2 2 * G 8 0 + G 1 0 * G 2 0 * G 8 2) +
    8*(G 1 1 * G 2 1 * G 8 0 + G 1 1 * G 2 0 * G 8 1 + G 1 0 * G 2 1 * G 8 1) -
    4*(G 1 1 * G 2 0 * G 8 0 + G 1 0 * G 2 1 * G 8 0 + G 1 0 * G 2 0 * G 8 1) +
    G 1 0 * G 2 0 * G 8 0 := by
  rw [show (centered (fun _ _ _ => 1) 2) = (fun x y z =>
    (1:ℤ) * (x^0 * y^0 * z^0) +
    (-4:ℤ) * (x^0 * y^0 * z^1) +
    (4:ℤ) * (x^0 * y^0 * z^2) +
    (-4:ℤ) * (x^0 * y^1 * z^0) +
    (8:ℤ) * (x^0 * y^1 * z^1) +
    (4:ℤ) * (x^0 * y^2 * z^0) +
    (-4:ℤ) * (x^1 * y^0 * z^0) +
    (8:ℤ) * (x^1 * y^0 * z^1) +
    (8:ℤ) * (x^1 * y^1 * z^0) +
    (4:ℤ) * (x^2 * y^0 * z^0)) by funext x y z; simp only [centered,mix]; ring]
  simp only [trAdd 1 2 8 (by decide) (by decide) (by decide) (by decide)]
  simp only [trScale 1 2 8 (by decide) (by decide) (by decide) (by decide)]
  simp only [trMon 1 2 8 (by decide) (by decide) (by decide) (by decide)]
  norm_num
  <;> ring


private theorem yUnit : Y 0 0 ≠ 0 := by
  intro h
  have h0 := congrArg (coeff 0) h
  rw [Y,expCoeff (tripleLocal 0),map_zero,tsum_eq_single (0:ℤ)] at h0
  · simp [atom,tripleD,sig] at h0
  · intro n hn
    have h : 0 < tripleD 0 n := by
      have h1 := tripleTwice 0 n
      norm_num at h1
      rcases lt_or_gt_of_ne hn with h|h
      · nlinarith [mul_pos_of_neg_of_neg h (show 3*n-1 < 0 by omega)]
      · nlinarith [mul_pos h (show 0 < 3*n-1 by omega)]
    simp [atom,ne_of_gt (show 0 < (tripleD 0 n).toNat by omega)]

private theorem aUnit : constantCoeff (G 0 1) = -1 := by
  rw [← coeff_zero_eq_constantCoeff,G,expCoeff (energyLocal 0 le_rfl (by decide)),
    tsum_eq_single (1:ℤ)]
  · simp [atom,energy,exponent,sig]
  · intro r hr
    by_cases h : r = 0
    · simp [atom,h]
    have h1 : 0 < exponent 0 r := by
      rcases lt_or_gt_of_ne h with h|h
      · nlinarith [exponentTwice 0 r,mul_pos_of_neg_of_neg h (show r-1 < 0 by omega)]
      · nlinarith [exponentTwice 0 r,mul_pos h (show r-1 > 0 by omega)]
    simp [atom,energy,ne_of_gt (show 0 < (exponent 0 r).toNat by omega)]

private theorem an : a 0 ≠ 0 := by
  intro h
  have h0 := congrArg constantCoeff ((IsFractionRing.injective ZS K) (h.trans (map_zero liftS).symm))
  rw [aUnit,map_zero] at h0
  norm_num at h0

private def cK := (4 * liftS (G 0 3) / a 0 - 3) / 12

private theorem tripleRatio : liftS (Y 0 2) = 12 * cK * liftS (Y 0 0) := by
  have h := trRatio 0 0 11 le_rfl le_rfl (by decide) (by decide) mix
    (fun x y z n => by unfold mix; ring)
  rw [mixBase,mixMoment] at h
  have h1 := congrArg liftS h
  simp only [map_mul,map_pow,map_sub,map_neg,map_ofNat,← a.eq_def] at h1
  have ha := an
  rw [cK]
  field_simp
  apply mul_left_cancel₀ (show 4 * a 0 ^ 2 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
  linear_combination h1


private theorem tripleFormula :
    (Z 1 + Z 2 - Z 3)^2 = R 1 + R 2 + R 3 + 3*cK := by
  have h := trRatio 1 2 8 (by decide) (by decide) (by decide) (by decide)
    (fun _ _ _ => 1) (fun _ _ _ _ => rfl)
  have h0 : tr 1 2 8 (fun _ _ _ => 1) = G 1 0 * (G 2 0 * G 8 0) := by
    simpa only [pow_zero,one_mul,mul_one] using trMon 1 2 8 (by decide) (by decide)
      (by decide) (by decide) 0 0 0
  rw [mainMoment,h0] at h
  have h1 := congrArg liftS h
  simp only [map_mul,map_add,map_sub,map_ofNat,← g.eq_def,← a.eq_def,← b.eq_def,tripleRatio] at h1
  have h2 : liftS (Y 0 0) ≠ 0 := fun he => yUnit
    ((IsFractionRing.injective ZS K) (he.trans (map_zero liftS).symm))
  rw [← mul_assoc (g 1 * _)] at h1
  have h3 := mul_right_cancel₀ h2 h1
  obtain ⟨hg,ha,hb⟩ := gReflect 3 (by decide) (by decide)
  change g 8 = _ at hg
  change a 8 = _ at ha
  change b 8 = _ at hb
  rw [hg,ha,hb] at h3
  have h1 := gn 1 (by decide) (by decide)
  have h2 := gn 2 (by decide) (by decide)
  have h4 := gn 3 (by decide) (by decide)
  have he : Z 1 + Z 2 - Z 3 = L 1 + L 2 - L 3 - 1/2 := by
    simp only [Z]
    norm_num
    <;> ring
  rw [he,R,R,R,L,L,L]
  field_simp
  linear_combination g 1 * g 2 * g 3 * h3

private def factor (i n : ℕ) : ZS := 1 - X^(i+11*n)
private def block (i n : ℕ) := ∏ m ∈ range n, factor i m

private theorem blockSucc (i n : ℕ) : block i (n+1) = block i n * factor i n :=
  prod_range_succ _ _

private theorem blockUnit (i n : ℕ) (hi : 0 < i) : constantCoeff (block i n) = 1 := by
  induction n with
  | zero => simp [block]
  | succ n h =>
    rw [blockSucc,map_mul,h,factor,map_sub,map_one,map_pow,constantCoeff_X,zero_pow (by omega)]
    simp

private def den (n : ℕ) : ZSˣ :=
  (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (block 11 n)) by rw [blockUnit 11 n (by decide)]; exact isUnit_one)).unit

private theorem denVal (n : ℕ) : (den n : ZS) = block 11 n := IsUnit.unit_spec _

private theorem denSucc (n : ℕ) : (den (n+1) : ZS) = (den n : ZS) * (1-X^(11*(n+1))) := by
  rw [denVal,denVal,blockSucc,factor,show 11*(n+1) = 11+11*n by omega]

private def gauss (m n : ℕ) : ZS := ↑(den (m+n) / (den m * den n) : ZSˣ)

private theorem gaussLeft (n : ℕ) : gauss 0 n = 1 := by
  have h : den 0 = 1 := by ext; simp [denVal,block]
  simp [gauss,h]

private theorem gaussRight (n : ℕ) : gauss n 0 = 1 := by
  have h : den 0 = 1 := by ext; simp [denVal,block]
  simp [gauss,h]

private theorem gaussMul (m n : ℕ) :
    gauss m n * ((den m : ZS) * den n) = den (m+n) := by
  rw [gauss,← Units.val_mul,← Units.val_mul,div_mul_cancel]

private theorem gaussStep (m n : ℕ) :
    gauss (m+1) (n+1) = gauss (m+1) n + X^(11*(n+1)) * gauss m (n+1) := by
  apply mul_right_cancel₀ (mul_ne_zero (den (m+1)).ne_zero (den (n+1)).ne_zero)
  rw [gaussMul,add_mul,show (m+1)+(n+1) = m+1+n+1 by omega,denSucc (m+1+n),
    show (den (n+1) : ZS) = (den n : ZS) * (1-X^(11*(n+1))) from denSucc n]
  rw [show gauss (m+1) n * ((den (m+1):ZS) * ((den n:ZS) * (1-X^(11*(n+1))))) =
    (den (m+1+n):ZS) * (1-X^(11*(n+1))) by rw [← mul_assoc (den (m+1):ZS),← mul_assoc,gaussMul]]
  rw [← denSucc n, denSucc m]
  rw [show X^(11*(n+1)) * gauss m (n+1) * ((den m : ZS) * (1-X^(11*(m+1)))*(den (n+1):ZS)) =
    X^(11*(n+1)) * (den (m+1+n):ZS) * (1-X^(11*(m+1))) by
      rw [show m+1+n = m+(n+1) by omega,← gaussMul m (n+1)]; ring]
  rw [show 11*(m+1+n+1) = 11*(n+1)+11*(m+1) by omega,pow_add]
  ring


private theorem gaussComm (m n : ℕ) : gauss m n = gauss n m := by
  rw [gauss,gauss,add_comm m n,mul_comm (den m)]

private theorem gaussSum (N : ℕ) (f : ℕ → ℕ → ZS) :
    ∑ p ∈ antidiagonal (N+1), f p.1 p.2 * gauss p.1 p.2 =
    ∑ p ∈ antidiagonal N, (f p.1 (p.2+1) + X^(11*p.2)*f (p.1+1) p.2) * gauss p.1 p.2 := by
  cases N with
  | zero => simp [Nat.sum_antidiagonal_succ,gaussRight,gaussLeft,add_comm]
  | succ N =>
   rw [Nat.sum_antidiagonal_succ']
   simp only [add_mul,sum_add_distrib,gaussRight,mul_one]
   rw [← sub_eq_iff_eq_add',add_sub_assoc,← sum_sub_distrib]
   conv_lhs => rhs; rw [Nat.sum_antidiagonal_succ]
   conv_rhs => rw [Nat.sum_antidiagonal_succ']
   simp only [gaussLeft,gaussRight,mul_one,pow_zero,Nat.mul_zero,one_mul,sub_self,zero_add]
   congr 1
   apply sum_congr rfl
   intro p _
   rw [gaussStep]
   ring

private def ft (i : ℤ) (d : ℕ) (r : ℤ) := atom (energy i r) (sig r * r^d)
private def fs (i : ℤ) (a b d : ℕ) :=
  ∑ p ∈ antidiagonal (a+b), ft i d ((p.1:ℤ)-b) * gauss p.1 p.2

private theorem ftStep (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 11) (a n : ℕ) (r : ℤ)
    (h : r+n = a) :
    X^(11*n) * ft i 0 (r+1) =
      -(X^(i.toNat+11*a) * ft i 0 r) := by
  have he : exponent i (r+1) = exponent i r + i + 11*r := by
    nlinarith [exponentTwice i r,exponentTwice i (r+1)]
  have h1 := expPos i r hi hi'
  have h2 := expPos i (r+1) hi hi'
  simp only [ft,atom,sigAdd,show sig 1 = -1 by simp [sig],pow_zero,mul_one,map_mul,map_neg,map_one]
  have h3 : 11*n + energy i (r+1) = i.toNat+11*a + energy i r := by
    unfold energy
    omega
  rw [mul_left_comm,← pow_add,h3,pow_add]
  ring


private theorem ftOne (i r : ℤ) : ft i 1 r = (r:ZS) * ft i 0 r := by
  rw [ft,ft,atom,atom,pow_one,pow_zero,mul_one,map_mul]
  rw [show C r = (r:ZS) from map_intCast C r]
  ring

private theorem fsStep (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 11) (a b : ℕ) :
    fs i (a+1) b 0 = factor i.toNat a * fs i a b 0 ∧
    fs i (a+1) b 1 = factor i.toNat a * fs i a b 1 - X^(i.toNat+11*a) * fs i a b 0 := by
  have hs (d : ℕ) : fs i (a+1) b d =
      ∑ p ∈ antidiagonal (a+b),
        (ft i d ((p.1:ℤ)-b) + X^(11*p.2) * ft i d ((p.1:ℤ)-b+1)) * gauss p.1 p.2 := by
    unfold fs
    rw [show a+1+b = a+b+1 by omega]
    rw [gaussSum (a+b) (fun m _ => ft i d ((m:ℤ)-b))]
    apply sum_congr rfl
    intro p _
    simp only [Nat.cast_add,Nat.cast_one]
    rw [show (p.1:ℤ)+1-b = (p.1:ℤ)-b+1 by ring]
  constructor
  · rw [hs,fs,mul_sum]
    apply sum_congr rfl
    intro p hp
    have he := mem_antidiagonal.mp hp
    rw [ftStep i hi hi' a p.2 _ (by omega),factor]
    ring
  · rw [hs,fs,fs,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    have he := mem_antidiagonal.mp hp
    rw [ftOne,ftOne,factor]
    have h1 := ftStep i hi hi' a p.2 ((p.1:ℤ)-b) (by omega)
    push_cast
    linear_combination ((p.1:ZS)-b+1)*gauss p.1 p.2 * h1


private theorem fsReflect (i : ℤ) (a b : ℕ) :
    fs i a b 0 = fs (11-i) b a 0 := by
  unfold fs
  rw [add_comm b a,← Nat.sum_antidiagonal_swap]
  apply sum_congr rfl
  intro p hp
  have h := mem_antidiagonal.mp hp
  rw [Prod.fst_swap,Prod.snd_swap,gaussComm p.2 p.1,
    show (p.1:ℤ)-a = -((p.2:ℤ)-b) by omega]
  have he : exponent (11-i) (-((p.2:ℤ)-b)) = exponent i ((p.2:ℤ)-b) := by
    nlinarith [exponentTwice (11-i) (-((p.2:ℤ)-b)),exponentTwice i ((p.2:ℤ)-b)]
  simp only [ft,energy,he,sigNeg,pow_zero]

private theorem fsBase (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 11) (a : ℕ) :
    fs i a 0 0 = block i.toNat a := by
  induction a with
  | zero => simp [fs,ft,atom,energy,exponent,gaussLeft,block,sig]
  | succ a h => rw [(fsStep i hi hi' a 0).1,h,blockSucc,mul_comm]

private theorem fsProduct (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 11) (a b : ℕ) :
    fs i a b 0 = block i.toNat a * block (11-i).toNat b := by
  induction a with
  | zero => rw [fsReflect,fsBase _ (by omega) (by omega)]; simp [block]
  | succ a h => rw [(fsStep i hi hi' a b).1,h,blockSucc]; ring

private theorem fsDerivative (a b : ℕ) :
    fs 0 (a+1) b 1 = -(block 11 a * block 11 b) := by
  induction a with
  | zero =>
    rw [(fsStep 0 le_rfl (by decide) 0 b).2,fsProduct 0 le_rfl (by decide)]
    simp [factor,block]
  | succ a h =>
    rw [(fsStep 0 le_rfl (by decide) (a+1) b).2,h,fsProduct 0 le_rfl (by decide),
      show (0:ℤ).toNat = 0 by rfl, show block 0 (a+1) = 0 by
        rw [block,prod_eq_zero (mem_range.mpr (Nat.succ_pos a))]; simp [factor],
      blockSucc 11 a, factor,factor,show 0+11*(a+1) = 11+11*a by omega]
    ring


open Filter Topology

private def prodQ (i : ℕ) := ∏' n, factor i n

private theorem blockLimit (i : ℕ) (hi : 0 < i) :
    Tendsto (block i) atTop (𝓝 (prodQ i)) := by
  have h1 : Multipliable (factor i) := by
    have h : Tendsto (fun n => (-(X^(i+11*n) : ZS)).order) atTop (𝓝 ⊤) := by
      refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr (fun n => Filter.eventually_atTop.mpr ⟨n, ?_⟩)
      intro m hm
      rw [order_neg, order_X_pow]
      norm_cast
      omega
    rw [show factor i = (fun n => (1 : ZS) + (-X^(i+11*n))) by funext n; rw [factor,sub_eq_add_neg]]
    exact multipliable_one_add_of_tendsto_order_atTop_nhds_top ℤ h
  exact h1.hasProd.tendsto_prod_nat

private theorem prodUnit (i : ℕ) (hi : 0 < i) : constantCoeff (prodQ i) = 1 := by
  have h := (continuous_constantCoeff ℤ).continuousAt.tendsto.comp (blockLimit i hi)
  exact tendsto_nhds_unique h (by simpa [Function.comp_def,blockUnit i _ hi] using
    (tendsto_const_nhds (x := (1:ℤ)) (f := (atTop : Filter ℕ))))

private theorem prodNZ (i : ℕ) (hi : 0 < i) : prodQ i ≠ 0 := by
  intro h
  have hc := prodUnit i hi
  rw [h,map_zero] at hc
  exact zero_ne_one hc

private theorem denLimit : Tendsto (fun n => (den n : ZS)) atTop (𝓝 (prodQ 11)) := by
  simp_rw [denVal]
  exact blockLimit _ (by decide)

private theorem denInvLimit : Tendsto (fun n => ((den n)⁻¹ : ZSˣ).val) atTop
    (𝓝 ((isUnit_iff_constantCoeff.mpr
      (show IsUnit (constantCoeff (prodQ 11)) by rw [prodUnit _ (by decide)]; exact isUnit_one)).unit⁻¹).val) := by
  let e := (isUnit_iff_constantCoeff.mpr
      (show IsUnit (constantCoeff (prodQ 11)) by rw [prodUnit _ (by decide)]; exact isUnit_one)).unit
  have he : (e:ZS) = prodQ 11 := IsUnit.unit_spec _
  have h : Tendsto (fun n => (den n : ZS)) atTop (𝓝 (e:ZS)) := he ▸ denLimit
  rw [tendsto_iff_coeff_tendsto] at h ⊢
  intro m
  have hs : ∀ᶠ n in atTop, ∀ k ≤ m, coeff k (den n : ZS) = coeff k (e:ZS) := by
    change ∀ᶠ n in atTop, ∀ k ∈ Set.Iic m, coeff k (den n:ZS) = coeff k (e:ZS)
    refine (eventually_all_finite (Set.finite_Iic m)).mpr ?_
    intro k hk
    exact (h k).eventually (show ∀ᶠ t in 𝓝 (coeff k (e:ZS)), t = _ from mem_of_superset (IsOpen.mem_nhds (isOpen_discrete _) (Set.mem_singleton _)) (fun _ h => h))
  apply tendsto_const_nhds.congr'
  filter_upwards [hs] with n hn
  change coeff m ((e⁻¹:ZSˣ):ZS) = coeff m (((den n)⁻¹:ZSˣ):ZS)
  have hd : X^(m+1) ∣ (den n:ZS) - (e:ZS) := by
    rw [X_pow_dvd_iff]
    intro k hk
    rw [map_sub,hn k (by omega),sub_self]
  have hd' := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd (((den n)⁻¹:ZSˣ):ZS)) ((e⁻¹:ZSˣ):ZS)
  rw [show ((den n:ZS)-(e:ZS)) * (((den n)⁻¹:ZSˣ):ZS) * ((e⁻¹:ZSˣ):ZS) =
    ((e⁻¹:ZSˣ):ZS) - (((den n)⁻¹:ZSˣ):ZS) by
      rw [sub_mul,Units.mul_inv,sub_mul,one_mul,mul_right_comm (e:ZS),Units.mul_inv,one_mul]] at hd'
  exact sub_eq_zero.mp (by rw [← map_sub]; exact X_pow_dvd_iff.mp hd' m (by omega))


private def eta11 := prodQ 11

private theorem gaussLimit (f g : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (hg : Tendsto g atTop atTop) :
    Tendsto (fun n => eta11 * gauss (f n) (g n)) atTop (𝓝 1) := by
  let e := (isUnit_iff_constantCoeff.mpr
      (show IsUnit (constantCoeff (prodQ 11)) by rw [prodUnit _ (by decide)]; exact isUnit_one)).unit
  have he : (e:ZS) = eta11 := IsUnit.unit_spec _
  have h1 := denLimit.comp (hf.atTop_add_atTop hg)
  have h2 := denInvLimit.comp hf
  have h3 := denInvLimit.comp hg
  have ht := (tendsto_const_nhds (x := eta11)).mul (h1.mul (h2.mul h3))
  have hs : eta11 * (prodQ 11 * (((e⁻¹:ZSˣ):ZS) * ((e⁻¹:ZSˣ):ZS))) = 1 := by
    rw [show prodQ 11 = eta11 by rfl,← he,← mul_assoc (e:ZS) ((e⁻¹:ZSˣ):ZS),Units.mul_inv,
      one_mul,Units.mul_inv]
  rw [← hs]
  apply ht.congr'
  filter_upwards with n
  simp only [Function.comp_apply,gauss,div_eq_mul_inv,mul_inv_rev,Units.val_mul]
  ring

private theorem fsLimit (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 11) (d : ℕ) (a b : ℕ → ℕ)
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => eta11 * fs i (a n) (b n) d) atTop (𝓝 (G i d)) := by
  rw [tendsto_iff_coeff_tendsto]
  intro m
  let t := (energyLocal i hi hi' m).toFinset
  have ht (r : ℤ) : r ∈ t ↔ energy i r ≤ m := by simp [t]
  have he (r : ℤ) (hr : r ∉ t) (v : ZS) : coeff m (ft i d r * v) = 0 := by
    have h : m < energy i r := lt_of_not_ge (fun hh => hr ((ht r).mpr hh))
    rw [ft,atom,mul_assoc,coeff_C_mul,coeff_X_pow_mul',if_neg h.not_ge,mul_zero]
  have h0 : coeff m (G i d) = ∑ r ∈ t, coeff m (ft i d r) := by
    rw [G,expCoeff (energyLocal i hi hi'),tsum_eq_sum (s:=t)]
    · rfl
    · intro r hr
      simpa only [mul_one,ft] using he r hr 1
  let f (r : ℤ) (n : ℕ) := (r+b n).toNat
  let g (r : ℤ) (n : ℕ) := ((a n:ℤ)-r).toNat
  have hl (r : ℤ) : Tendsto (f r) atTop atTop := by
    rw [tendsto_atTop]
    intro k
    filter_upwards [hb.eventually (eventually_ge_atTop (k+(-r).toNat))] with n hn
    unfold f
    omega
  have hl' (r : ℤ) : Tendsto (g r) atTop atTop := by
    rw [tendsto_atTop]
    intro k
    filter_upwards [ha.eventually (eventually_ge_atTop (k+r.toNat))] with n hn
    unfold g
    omega
  have h1 (r : ℤ) : Tendsto (fun n => coeff m (ft i d r * (eta11 * gauss (f r n) (g r n))))
      atTop (𝓝 (coeff m (ft i d r))) := by
    simpa only [mul_one,Function.comp_def] using (continuous_coeff ℤ m).continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := ft i d r)).mul (gaussLimit _ _ (hl r) (hl' r)))
  rw [h0]
  apply (tendsto_finset_sum t (fun r _ => h1 r)).congr'
  have hs : ∀ᶠ n in atTop, ∀ r ∈ t, -(b n : ℤ) ≤ r ∧ r ≤ a n := by
    refine (eventually_all_finset t).mpr ?_
    intro r _
    filter_upwards [ha.eventually (eventually_ge_atTop r.toNat),
      hb.eventually (eventually_ge_atTop (-r).toNat)] with n hn hn'
    omega
  filter_upwards [hs] with n hn
  rw [fs,mul_sum,map_sum]
  apply sum_bij_ne_zero (fun r _ _ => (f r n,g r n))
  · intro r hr _
    obtain ⟨h1,h2⟩ := hn r hr
    rw [HasAntidiagonal.mem_antidiagonal]
    dsimp [f,g]
    omega
  · intro r hr _ s hs _ h
    obtain ⟨h1,h2⟩ := hn r hr
    obtain ⟨h3,h4⟩ := hn s hs
    have hh := congrArg Prod.fst h
    dsimp [f] at hh
    omega
  · intro p hp hp'
    have hh := HasAntidiagonal.mem_antidiagonal.mp hp
    refine ⟨(p.1:ℤ)-b n,?_,?_,?_⟩
    · by_contra hr
      apply hp'
      rw [mul_left_comm,he _ hr]
    · rw [show f ((p.1:ℤ)-b n) n = p.1 by unfold f; omega,
        show g ((p.1:ℤ)-b n) n = p.2 by unfold g; omega]
      rw [mul_left_comm] at hp'
      exact hp'
    · ext <;> dsimp [f,g] <;> omega
  · intro r hr _
    obtain ⟨h1,h2⟩ := hn r hr
    simp only [f,g]
    rw [show ((r+(b n:ℤ)).toNat:ℤ)-b n = r by omega,mul_left_comm]


private theorem thetaProduct (i : ℤ) (hi : 0 < i) (hi' : i < 11) :
    G i 0 = eta11 * (prodQ i.toNat * prodQ (11-i).toNat) := by
  have h := fsLimit i hi.le hi'.le 0 id id tendsto_id tendsto_id
  simp_rw [fsProduct i hi.le hi'.le] at h
  exact tendsto_nhds_unique h ((tendsto_const_nhds (x:=eta11)).mul
    ((blockLimit i.toNat (by omega)).mul (blockLimit (11-i).toNat (by omega))))

private theorem thetaDerivative : G 0 1 = -(eta11^3) := by
  have h := fsLimit 0 le_rfl (by decide) 1 (fun n => n+1) id
    (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id) tendsto_id
  simp_rw [fsDerivative] at h
  have h1 : Tendsto (block 11) atTop (𝓝 eta11) := blockLimit 11 (by decide)
  have h2 := tendsto_nhds_unique h ((tendsto_const_nhds (x:=eta11)).mul (h1.mul h1).neg)
  rw [h2]
  ring


private theorem blocksE (n : ℕ) : (∏ j ∈ Icc 1 n, (1 - (X : ZS)^j)) =
    ∏ j ∈ range n, (1 - (X : ZS)^(j+1)) := by
  refine prod_bij' (fun i _ => i-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_Icc] at hi; rw [mem_range]; omega
  · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
  · intro i hi; rw [mem_Icc] at hi; omega
  · intro i _; omega
  · intro i hi; rw [mem_Icc] at hi; rw [Nat.sub_add_cancel hi.1]

private theorem E11eq : E11 = eta11 := by
  have h := blockLimit 11 (by decide)
  ext m
  have hc := (tendsto_iff_coeff_tendsto _ _ _ _).mp h m
  obtain ⟨n,hn,hn'⟩ := ((hc.eventually (show ∀ᶠ t in 𝓝 (coeff m (prodQ 11)), t = _ from mem_of_superset (IsOpen.mem_nhds (isOpen_discrete _) (Set.mem_singleton _)) (fun _ h => h))).and
    (eventually_ge_atTop m)).exists
  rw [eta11,← hn,show block 11 n = PowerSeries.expand 11 (by decide)
    (∏ j ∈ Icc 1 n, (1 - (X : ZS)^j)) by
      rw [blocksE]
      simp only [block,factor,map_prod,map_sub,map_one,map_pow,expand_X,← pow_mul,Nat.mul_add,Nat.mul_one,add_comm]]
  rw [E11,coeff_expand,coeff_expand,coeffE n _ (by omega)]


private theorem eProduct :
    E = eta11 * (prodQ 1 * prodQ 10) * (prodQ 2 * prodQ 9) * (prodQ 3 * prodQ 8) *
      (prodQ 4 * prodQ 7) * (prodQ 5 * prodQ 6) := by
  have h (n : ℕ) : (∏ j ∈ range (11*n), (1-(X:ZS)^(j+1))) =
      block 11 n * (block 1 n * block 10 n) * (block 2 n * block 9 n) *
      (block 3 n * block 8 n) * (block 4 n * block 7 n) * (block 5 n * block 6 n) := by
    induction n with
    | zero => simp [block]
    | succ n hn =>
      rw [Nat.mul_succ,prod_range_add,hn]
      simp only [blockSucc,factor]
      norm_num [prod_range_succ,add_comm (11*n)]
      <;> ring
  have hl (i : ℕ) (hi : 0 < i) := blockLimit i hi
  have hs := (((((hl 11 (by decide)).mul ((hl 1 (by decide)).mul (hl 10 (by decide)))).mul
    ((hl 2 (by decide)).mul (hl 9 (by decide)))).mul ((hl 3 (by decide)).mul (hl 8 (by decide)))).mul
    ((hl 4 (by decide)).mul (hl 7 (by decide)))).mul ((hl 5 (by decide)).mul (hl 6 (by decide)))
  ext m
  have hc := (tendsto_iff_coeff_tendsto _ _ _ _).mp hs m
  have h1 : ∀ᶠ t in 𝓝 (coeff m (prodQ 11 * (prodQ 1 * prodQ 10) * (prodQ 2 * prodQ 9) *
      (prodQ 3 * prodQ 8) * (prodQ 4 * prodQ 7) * (prodQ 5 * prodQ 6))), t =
      coeff m (prodQ 11 * (prodQ 1 * prodQ 10) * (prodQ 2 * prodQ 9) *
      (prodQ 3 * prodQ 8) * (prodQ 4 * prodQ 7) * (prodQ 5 * prodQ 6)) :=
    mem_of_superset (IsOpen.mem_nhds (isOpen_discrete _) (Set.mem_singleton _)) (fun _ h => h)
  obtain ⟨n,hn,hn'⟩ := ((hc.eventually h1).and (eventually_ge_atTop m)).exists
  rw [eta11,← hn,← h,← blocksE,coeffE _ _ (by omega)]


private def etaK := liftS eta11
private theorem etaNZ : etaK ≠ 0 := by
  intro h
  exact prodNZ 11 (by decide) ((IsFractionRing.injective ZS K) (h.trans (map_zero liftS).symm))

private def pK (i : ℤ) := g i / etaK
private theorem pn (i : ℤ) (hi : 0 < i) (hi' : i < 11) : pK i ≠ 0 :=
  div_ne_zero (gn i hi hi') etaNZ

private theorem pReflect (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 11) :
    pK (11-i) = pK i := by rw [pK,pK,(gReflect i hi hi').1]

private theorem pkEq (i : ℤ) (hi : 0 < i) (hi' : i < 11) :
    pK i = liftS (prodQ i.toNat * prodQ (11-i).toNat) := by
  rw [pK,g,thetaProduct i hi hi',map_mul,← etaK.eq_def,mul_comm,mul_div_cancel_right₀ _ etaNZ]

private def xK := qK*pK 1*pK 2*pK 4/(pK 3^2*pK 5)
private def uK := pK 1*pK 4^2/(pK 2*pK 3^2)
private def vK := qK^2*pK 1^3*pK 4/(pK 3^3*pK 5)
private def wK := qK*pK 1^2*pK 4^3/(pK 2*pK 3^2*pK 5^2)
private def BK := qK*etaK^4*pK 3/(pK 1*pK 2^2)
private def JK := qK^2*etaK^6*pK 4/(pK 2^4*BK)
private def H (i : ℤ) := R i + cK

private theorem a0val : a 0 = -etaK^3 := by rw [a,thetaDerivative,map_neg,map_pow,etaK]

private theorem hDiff (i j : ℤ) (hi : j < i) (hi' : i ≤ 5) (hj : 0 < j) :
    H j - H i = qK^j.toNat * etaK^4 * pK (i+j) * pK (i-j) / (pK i^2 * pK j^2) := by
  rw [H,H,add_sub_add_right_eq_sub,diffR i j hi hi' hj,a0val]
  have hn := etaNZ
  have h1 := gn i (by omega) (by omega)
  have h2 := gn j hj (by omega)
  unfold pK
  field_simp
  <;> ring


private theorem coordsNZ : xK ≠ 0 ∧ uK ≠ 0 ∧ vK ≠ 0 ∧ wK ≠ 0 ∧ BK ≠ 0 ∧ JK ≠ 0 := by
  have h1 := pn 1 (by decide) (by decide)
  have h2 := pn 2 (by decide) (by decide)
  have h3 := pn 3 (by decide) (by decide)
  have h4 := pn 4 (by decide) (by decide)
  have h5 := pn 5 (by decide) (by decide)
  have hq := qn
  have he := etaNZ
  unfold xK uK vK wK JK BK
  simp [mul_eq_zero,div_eq_zero_iff,h1,h2,h3,h4,h5,hq,he]

private theorem diffTable :
    H 1 - H 2 = BK ∧
    H 1 - H 3 = BK * (xK^3*uK/(vK*wK)) ∧
    H 2 - H 3 = BK * (uK*vK/wK) ∧
    H 1 - H 4 = BK * (xK/wK) ∧
    H 2 - H 4 = BK * (vK/wK) ∧
    H 3 - H 4 = BK * (xK*vK/wK) ∧
    H 1 - H 5 = BK * (xK^2/vK) ∧
    H 2 - H 5 = BK * (wK/uK) := by
  have h1 := pn 1 (by decide) (by decide)
  have h2 := pn 2 (by decide) (by decide)
  have h3 := pn 3 (by decide) (by decide)
  have h4 := pn 4 (by decide) (by decide)
  have h5 := pn 5 (by decide) (by decide)
  have hq := qn
  have he := etaNZ
  rw [hDiff 2 1 (by decide) (by decide) (by decide),hDiff 3 1 (by decide) (by decide) (by decide),
    hDiff 3 2 (by decide) (by decide) (by decide),hDiff 4 1 (by decide) (by decide) (by decide),
    hDiff 4 2 (by decide) (by decide) (by decide),hDiff 4 3 (by decide) (by decide) (by decide),
    hDiff 5 1 (by decide) (by decide) (by decide),hDiff 5 2 (by decide) (by decide) (by decide)]
  norm_num [Int.toNat]
  rw [show pK 6 = pK 5 from pReflect 5 (by decide) (by decide),
    show pK 7 = pK 4 from pReflect 4 (by decide) (by decide)]
  unfold xK uK vK wK BK
  repeat' apply And.intro
  all_goals field_simp <;> ring


private theorem curve :
    uK = 1-xK ∧ wK = xK-vK ∧ vK*(1-vK) = xK^2*(1-xK) := by
  obtain ⟨_,hu,hv,hw,hB,_⟩ := coordsNZ
  obtain ⟨h12,_,h23,h14,h24,h34,h15,h25⟩ := diffTable
  have h1 : wK = xK-vK := by
    apply mul_left_cancel₀ hB
    field_simp at h14 h24
    linear_combination -wK*h12 + h14 - h24
  have h2 : uK = 1-xK := by
    apply mul_left_cancel₀ (mul_ne_zero hB hv)
    field_simp at h23 h24 h34
    linear_combination -h23 + h24 - h34
  refine ⟨h2,h1,?_⟩
  have h3 : xK^2*uK = vK*(uK+wK) := by
    apply mul_left_cancel₀ hB
    field_simp at h15 h25
    linear_combination uK*vK*h12 - uK*h15 + vK*h25
  rw [h1,h2] at h3
  linear_combination -h3

private theorem zRel (i j : ℤ) (hi : 0 < i) (hi' : i ≤ 5)
    (hj : 0 < j) (hj' : j ≤ 5) (hne : i ≠ j) :
    (H j - H i) * (Z (i+j) + (if j < i then -Z (i-j) else Z (j-i)) - 2*Z j) =
      qK^j.toNat * etaK^6 * pK (j+j) / pK j ^ 4 := by
  have h := zDiff i j hi hi' hj hj' hne
  rw [H,H,add_sub_add_right_eq_sub,← neg_sub,neg_mul,h,a0val]
  unfold pK
  have h1 := etaNZ
  have h2 := gn j hj (by omega)
  field_simp
  <;> ring


private def jp (i : ℤ) := qK^i.toNat * etaK^6 * pK (i+i) / pK i^4

private theorem jTable :
    jp 1 = BK * JK * (xK^4/(vK^2*wK)) ∧
    jp 2 = BK * JK ∧
    jp 3 = BK * JK * (xK^3*uK/wK^2) ∧
    jp 4 = BK * JK * (xK*vK/(uK^2*wK)) ∧
    jp 5 = BK * JK * (xK^2*wK/uK^3) ∧
    JK^2 / BK = uK*vK/xK := by
  have h1 := pn 1 (by decide) (by decide)
  have h2 := pn 2 (by decide) (by decide)
  have h3 := pn 3 (by decide) (by decide)
  have h4 := pn 4 (by decide) (by decide)
  have h5 := pn 5 (by decide) (by decide)
  have hq := qn
  have he := etaNZ
  unfold jp JK BK xK uK vK wK
  norm_num [Int.toNat]
  rw [show pK 6 = pK 5 from pReflect 5 (by decide) (by decide),
    show pK 8 = pK 3 from pReflect 3 (by decide) (by decide),
    show pK 10 = pK 1 from pReflect 1 (by decide) (by decide)]
  repeat' apply And.intro
  all_goals field_simp <;> ring

private theorem zSystem :
    Z 1 + Z 3 - 2*Z 2 = -JK ∧
    Z 2 + Z 4 - 2*Z 3 = -JK * vK/wK ∧
    Z 3 + Z 5 - 2*Z 4 = -JK * vK/uK^2 ∧
    Z 4 - 3*Z 5 = -JK * vK*wK/uK^3 ∧
    Z 3 - 3*Z 1 = JK*xK^4/(vK^2*wK) := by
  obtain ⟨hx,hu,hv,hw,hB,_⟩ := coordsNZ
  obtain ⟨h12,h13,_,h14,_,_,h15,_⟩ := diffTable
  obtain ⟨j1,j2,j3,j4,j5,_⟩ := jTable
  have z1 := zRel 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have z2 := zRel 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have z3 := zRel 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have z4 := zRel 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have z5 := zRel 1 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← jp.eq_def,j1,h12] at z1
  rw [← jp.eq_def,j2,← neg_sub,h12] at z2
  rw [← jp.eq_def,j3,← neg_sub,h13] at z3
  rw [← jp.eq_def,j4,← neg_sub,h14] at z4
  rw [← jp.eq_def,j5,← neg_sub,h15] at z5
  norm_num at z1 z2 z3 z4 z5
  rw [show Z 6 = -Z 5 from ZReflect 5 (by decide) (by decide)] at z5
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ hB
    linear_combination -z2
  · apply mul_left_cancel₀ (mul_ne_zero hB (pow_ne_zero 3 hx))
    field_simp at z3 ⊢
    linear_combination -z3
  · apply mul_left_cancel₀ (mul_ne_zero hB hx)
    field_simp at z4 ⊢
    linear_combination -z4
  · apply mul_left_cancel₀ (mul_ne_zero hB (pow_ne_zero 2 hx))
    field_simp at z5 ⊢
    linear_combination -z5
  · apply mul_left_cancel₀ hB
    field_simp at z1 ⊢
    linear_combination z1


private def kK := 22*xK*uK^2
private def W (i : ℤ) := kK * Z i / JK

private theorem wSystem :
    W 1 + W 3 - 2*W 2 = -22*xK*uK^2 ∧
    W 2 + W 4 - 2*W 3 = 22*xK*(vK+xK^2-xK) ∧
    W 3 + W 5 - 2*W 4 = -22*xK*vK ∧
    W 4 - 3*W 5 = 22*xK*(vK-xK^2) ∧
    W 3 - 3*W 1 = 22*(1+xK-xK^2-(xK+1)*vK) := by
  obtain ⟨hx,hu,hv,hw,hB,hJ⟩ := coordsNZ
  obtain ⟨hu',hw',hc⟩ := curve
  obtain ⟨z2,z3,z4,z5,z1⟩ := zSystem
  unfold W kK
  refine ⟨?_,?_,?_,?_,?_⟩
  · field_simp
    linear_combination z2
  · field_simp at z3 ⊢
    apply mul_left_cancel₀ hw
    rw [hw'] at z3
    rw [hu',hw']
    linear_combination (1-xK)^2*z3 - JK*hc
  · field_simp at z4 ⊢
    linear_combination z4
  · field_simp at z5 ⊢
    apply mul_left_cancel₀ hu
    rw [hu',hw'] at z5
    rw [hu']
    linear_combination z5 - JK*hc
  · field_simp at z1 ⊢
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hv) hw)
    rw [hw'] at z1
    rw [hu',hw']
    linear_combination xK*(1-xK)^2*z1 + JK*(vK^2-xK*vK+xK*vK^2-xK^3+xK^4)*hc


private theorem wSolution :
    W 1 = -9-4*xK+9*xK^2-3*xK^3+9*vK+3*xK*vK ∧
    W 2 = -7+14*xK-15*xK^2+5*xK^3+7*vK-5*xK*vK ∧
    W 3 = -5+10*xK+5*xK^2-9*xK^3+5*vK-13*xK*vK ∧
    W 4 = -3+6*xK+3*xK^2-xK^3+3*vK+xK*vK ∧
    W 5 = -1+2*xK+xK^2+7*xK^3+vK-7*xK*vK := by
  obtain ⟨e1,e2,e3,e4,e5⟩ := wSystem
  rw [curve.1] at e1
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination (-5*e1-10*e2-6*e3-2*e4-9*e5)/22
  · linear_combination (-21*e1-20*e2-12*e3-4*e4-7*e5)/22
  · linear_combination (-15*e1-30*e2-18*e3-6*e4-5*e5)/22
  · linear_combination (-9*e1-18*e2-24*e3-8*e4-3*e5)/22
  · linear_combination (-3*e1-6*e2-8*e3-10*e4-e5)/22


private def lam (i : ℤ) := 11/2 * (Z i ^ 2 - H i)
private def lamX := lam 1 + lam 2 - 2*lam 3 + lam 4 - lam 5
private def lamM := 3*lam 1 + 4*lam 2 + lam 3 + 2*lam 4 + 2*lam 5
private def numU := (3*xK-2)*vK-xK^3+5*xK^2-5*xK+1
private def numV := uK*((1-2*vK)*(3*vK-3*xK^2+10*xK-5) + xK*(2-3*xK)*(3*xK-2)) +
  2*(1-2*vK)*numU
private def brX := W 1^2 + W 2^2 - 2*W 3^2 + W 4^2 - W 5^2
private def brM := 3*W 1^2 + 4*W 2^2 + W 3^2 + 2*W 4^2 + 2*W 5^2 -
  4*(W 3-W 1-W 2)^2
private def lc3 := uK*(1-xK^2-vK)
private def lc4 := uK-vK
private def lc5 := uK*(1-vK)

private theorem hTable :
    uK^2*(H 1-H 3) = BK * lc3 ∧
    uK^2*(H 1-H 4) = BK * lc4 ∧
    uK^2*(H 1-H 5) = BK * lc5 := by
  obtain ⟨hx,hu,hv,hw,hB,hJ⟩ := coordsNZ
  obtain ⟨hu',hw',hc⟩ := curve
  obtain ⟨h12,h13,h23,h14,_,_,h15,_⟩ := diffTable
  unfold lc3 lc4 lc5
  rw [h13,h14,h15]
  refine ⟨?_,?_,?_⟩
  · field_simp
    rw [hu',hw']
    linear_combination (vK-xK+xK^2) * hc
  · field_simp
    rw [hu',hw']
    linear_combination hc
  · field_simp
    rw [hu']
    linear_combination -hc


private theorem reduceX :
    vK*brX + 484*xK^3*uK*(uK^2-2*lc3+lc4-lc5) =
      88*xK^2*uK*(1-2*vK)*numU := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := wSolution
  unfold brX lc3 lc4 lc5 numU
  rw [h1,h2,h3,h4,h5,curve.1]
  linear_combination (88-88*vK+44*xK-264*xK*vK+440*xK^2+352*xK^2*vK-1540*xK^3+968*xK^4)*curve.2.2

private theorem reduceM :
    vK*brM + 484*xK^3*uK*(4*uK^2+lc3+2*lc4+2*lc5-4*(uK^2+lc3)) =
      88*xK^3*numV := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := wSolution
  unfold brM lc3 lc4 lc5 numV numU
  rw [h1,h2,h3,h4,h5,curve.1]
  linear_combination (-748*xK+1232*xK*vK+308*xK^2+88*xK^2*vK-484*xK^3+660*xK^4)*curve.2.2

private theorem squareW (i : ℤ) : vK*W i^2 * BK = 484*xK^3*uK^3*Z i^2 := by
  obtain ⟨hx,hu,hv,hw,hB,hJ⟩ := coordsNZ
  obtain ⟨_,_,_,_,_,h⟩ := jTable
  field_simp at h
  unfold W kK
  field_simp
  linear_combination -484*Z i^2*h


private theorem squareTriple :
    vK*(W 3-W 1-W 2)^2 * BK = 484*xK^3*uK^3*(H 1+H 2+H 3) := by
  obtain ⟨hx,hu,hv,hw,hB,hJ⟩ := coordsNZ
  obtain ⟨_,_,_,_,_,h⟩ := jTable
  field_simp at h
  have ht : (Z 3-Z 1-Z 2)^2 = H 1+H 2+H 3 := by
    unfold H
    linear_combination tripleFormula
  rw [← ht,W,W,W,← sub_div,← sub_div,← mul_sub,← mul_sub]
  unfold kK
  field_simp
  linear_combination -484*(Z 3-Z 1-Z 2)^2*h

private theorem lamXEq : uK^2*xK*lamX = BK*(1-2*vK)*numU := by
  obtain ⟨hx,hu,hv,hw,hB,hJ⟩ := coordsNZ
  obtain ⟨h3,h4,h5⟩ := hTable
  have h2 := diffTable.1
  apply mul_left_cancel₀ (show 88*xK^2*uK ≠ 0 from
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx)) hu)
  unfold lamX lam
  have r := reduceX
  unfold brX at r
  linear_combination BK*r - squareW 1 - squareW 2 + 2*squareW 3 - squareW 4 + squareW 5 +
    484*xK^3*uK*(uK^2*h2 - 2*h3 + h4 - h5)

private theorem lamMEq : uK^3*lamM = BK*numV := by
  obtain ⟨hx,hu,hv,hw,hB,hJ⟩ := coordsNZ
  obtain ⟨h3,h4,h5⟩ := hTable
  have h2 := diffTable.1
  apply mul_left_cancel₀ (show 88*xK^3 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ hx))
  unfold lamM lam
  have r := reduceM
  unfold brM at r
  linear_combination BK*r - 3*squareW 1 - 4*squareW 2 - squareW 3 - 2*squareW 4 -
    2*squareW 5 + 4*squareTriple + 484*xK^3*uK*(-3*h3+2*h4+2*h5)


private def D (f : ZS) := X * derivative ℤ f

private theorem coeffD (f : ZS) (n : ℕ) : coeff n (D f) = coeff n f * n := by
  cases n with
  | zero => simp [D,coeff_zero_eq_constantCoeff]
  | succ n => rw [D,coeff_succ_X_mul,coeff_derivative,Nat.cast_succ]

private theorem Dmul (f g : ZS) : D (f*g) = D f * g + f * D g := by
  rw [D,D,D,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

private theorem Dpow (f : ZS) (n : ℕ) : D (f^n) = n * f^(n-1) * D f := by
  rw [D,D,derivative_pow]
  ring

private theorem heat (i : ℤ) (d : ℕ) (hi : 0 ≤ i) (hi' : i ≤ 11) :
    2 * D (G i d) = 11 * G i (d+2) + ((2*i-11 : ℤ):ZS) * G i (d+1) := by
  have he := energyLocal i hi hi'
  have h (w : ℤ → ℤ) (c : ℤ) : c * expansion (energy i) w =
      expansion (energy i) (fun r => c*w r) := (expScale he w c).symm
  rw [G,G,G,show (11:ZS) = ((11:ℤ):ZS) by norm_num,h,h,← expAdd he]
  ext m
  rw [show (2:ZS) = C (2:ℤ) by rw [map_ofNat],coeff_C_mul,coeffD,
    expCoeff he,expCoeff he]
  have hs : Summable (fun r => coeff m (atom (energy i r) (sig r * r^d))) :=
    ((localWeight he (fun r => sig r * r^d)).hasSum.map
    (coeff m) (continuous_coeff ℤ m)).summable
  rw [← hs.tsum_mul_right,← (hs.mul_right (m:ℤ)).tsum_mul_left]
  apply tsum_congr
  intro r
  simp only [atom,coeff_C_mul_X_pow]
  split
  · next h =>
    have h' : (m:ℤ) = exponent i r := by rw [h,energy,Int.toNat_of_nonneg (expPos i r hi hi')]
    rw [h']
    linear_combination sig r * r^d * exponentTwice i r
  · simp


private def logD (f : ZS) := liftS (D f) / liftS f
private theorem liftNZ (f : ZS) (hf : f ≠ 0) : liftS f ≠ 0 :=
  fun h => hf ((IsFractionRing.injective ZS K) (h.trans (map_zero liftS).symm))

private theorem logMul (f g : ZS) (hf : f ≠ 0) (hg : g ≠ 0) :
    logD (f*g) = logD f + logD g := by
  have h1 := liftNZ _ hf
  have h2 := liftNZ _ hg
  rw [logD,logD,logD,Dmul,map_add,map_mul,map_mul,map_mul]
  field_simp
  <;> ring

private theorem logPow (f : ZS) (hf : f ≠ 0) (n : ℕ) :
    logD (f^n) = n * logD f := by
  induction n with
  | zero => simp [logD,D,derivative_one]
  | succ n ih =>
    rw [pow_succ,logMul _ _ (pow_ne_zero _ hf) hf,ih,Nat.cast_succ]
    ring

private theorem logX : logD X = 1 := by
  rw [logD,D,derivative_X,mul_one,div_self (liftNZ _ X_ne_zero)]

private theorem logE11 : logD eta11 = 11/2*(cK-1/12) := by
  have h := heat 0 1 le_rfl (by decide)
  rw [Gzero2,thetaDerivative,D, map_neg,derivative_pow] at h
  have h' := congrArg liftS h
  norm_num [map_mul,map_neg,map_pow,← etaK.eq_def,← a0val] at h'
  simp only [map_ofNat,← qK.eq_def] at h'
  have h1 := etaNZ
  rw [logD,← etaK.eq_def,cK,a0val]
  simp only [D,map_mul,← qK.eq_def]
  field_simp
  linear_combination -4*h'


private def piS (i : ℤ) := prodQ i.toNat * prodQ (11-i).toNat
private theorem psUnit (i : ℤ) (hi : 0 < i) (hi' : i < 11) :
    constantCoeff (piS i) = 1 := by
  rw [piS,map_mul,prodUnit _ (by omega),prodUnit _ (by omega),one_mul]

private theorem psNZ (i : ℤ) (hi : 0 < i) (hi' : i < 11) : piS i ≠ 0 := by
  intro h
  have h1 := psUnit i hi hi'
  rw [h,map_zero] at h1
  exact zero_ne_one h1

private theorem logPi (i : ℤ) (hi : 0 < i) (hi' : i < 11) :
    logD (piS i) = lam i + 11/2*(1/12-((i:K)/11-1/2)^2) := by
  have h := congrArg liftS (heat i 0 hi.le hi'.le)
  simp only [map_mul,map_add,map_ofNat,map_intCast,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
    map_sub,Nat.zero_add,← a.eq_def,← b.eq_def] at h
  have hn := gn i hi hi'
  have he : G i 0 = eta11 * piS i := thetaProduct i hi hi'
  have hs : logD (G i 0) = logD eta11 + logD (piS i) := by
    rw [he,logMul eta11 _ (prodNZ 11 (by decide)) (psNZ i hi hi')]
  rw [logE11,logD,← g.eq_def] at hs
  rw [← sub_eq_of_eq_add' hs,lam,H,Z,R,L]
  field_simp
  linear_combination 528*g i*h


private def invS (f : ZS) (hf : constantCoeff f = 1) : ZS :=
  ↑((isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff f) by rw [hf]; exact isUnit_one)).unit⁻¹)

private theorem invS_mul (f : ZS) (hf : constantCoeff f = 1) : invS f hf * f = 1 := by
  let e := (isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff f) by rw [hf]; exact isUnit_one)).unit
  have he : (e:ZS) = f := IsUnit.unit_spec _
  change ((e⁻¹:ZSˣ):ZS) * f = 1
  rw [← he,Units.inv_mul]

private theorem invS_const (f : ZS) (hf : constantCoeff f = 1) : constantCoeff (invS f hf) = 1 := by
  have h := congrArg constantCoeff (invS_mul f hf)
  rw [map_mul,hf,mul_one,map_one] at h
  exact h

private theorem invS_nz (f : ZS) (hf : constantCoeff f = 1) : invS f hf ≠ 0 :=
  fun h => by have hc := invS_const f hf; rw [h,map_zero] at hc; exact zero_ne_one hc

private theorem logInv (f : ZS) (hf : constantCoeff f = 1) (h : f ≠ 0) :
    logD (invS f hf) = -logD f := by
  have he := logMul _ _ (invS_nz f hf) h
  rw [invS_mul] at he
  have h1 : logD 1 = 0 := by simp [logD,D,derivative_one]
  rw [h1] at he
  exact eq_neg_of_add_eq_zero_left he.symm

private theorem liftInv (f : ZS) (hf : constantCoeff f = 1) (h : f ≠ 0) :
    liftS (invS f hf) = (liftS f)⁻¹ := by
  apply mul_right_cancel₀ (liftNZ f h)
  rw [← map_mul,invS_mul,map_one,inv_mul_cancel₀ (liftNZ f h)]

private def invPi (i : ℤ) (hi : 0 < i) (hi' : i < 11) := invS (piS i) (psUnit i hi hi')

private def xS := X * piS 1 * piS 2 * piS 4 *
    invPi 3 (by decide) (by decide)^2 * invPi 5 (by decide) (by decide)
private def vS := X^2 * piS 1^3 * piS 4 *
    invPi 3 (by decide) (by decide)^3 * invPi 5 (by decide) (by decide)
private def mS := piS 1^3 * piS 2^4 * piS 3 * piS 4^2 * piS 5^2

private theorem piEq (i : ℤ) (hi : 0 < i) (hi' : i < 11) : liftS (piS i) = pK i :=
  (pkEq i hi hi').symm

private theorem liftX : liftS xS = xK := by
  unfold xS invPi xK
  simp only [map_mul,map_pow,← qK.eq_def,liftInv _ _ (psNZ 3 (by decide) (by decide)),liftInv _ _ (psNZ 5 (by decide) (by decide))]
  rw [piEq 1 (by decide) (by decide),piEq 2 (by decide) (by decide),
    piEq 3 (by decide) (by decide),piEq 4 (by decide) (by decide),piEq 5 (by decide) (by decide)]
  ring

private theorem liftV : liftS vS = vK := by
  unfold vS invPi vK
  simp only [map_mul,map_pow,← qK.eq_def,liftInv _ _ (psNZ 3 (by decide) (by decide)),liftInv _ _ (psNZ 5 (by decide) (by decide))]
  rw [piEq 1 (by decide) (by decide),piEq 3 (by decide) (by decide),
    piEq 4 (by decide) (by decide),piEq 5 (by decide) (by decide)]
  ring


private theorem liftM : liftS mS = pK 1^3 * pK 2^4 * pK 3 * pK 4^2 * pK 5^2 := by
  unfold mS
  simp only [map_mul,map_pow]
  rw [piEq 1 (by decide) (by decide),piEq 2 (by decide) (by decide),
    piEq 3 (by decide) (by decide),piEq 4 (by decide) (by decide),piEq 5 (by decide) (by decide)]

private theorem liftF : liftS F = BK * liftS mS := by
  have h1 := pn 1 (by decide) (by decide)
  have h2 := pn 2 (by decide) (by decide)
  rw [F,E11eq,eProduct,liftM]
  simp only [map_mul,map_pow,← qK.eq_def,← etaK.eq_def]
  have e1 := piEq 1 (by decide) (by decide)
  have e2 := piEq 2 (by decide) (by decide)
  have e3 := piEq 3 (by decide) (by decide)
  have e4 := piEq 4 (by decide) (by decide)
  have e5 := piEq 5 (by decide) (by decide)
  norm_num [piS,Int.toNat,map_mul] at e1 e2 e3 e4 e5
  rw [e1,e2,e3,e4,e5,BK]
  field_simp
  <;> ring

private theorem logForm (i : ℤ) (hi : 0 < i) (hi' : i < 11) :
    logD (invPi i hi hi') = -logD (piS i) :=
  logInv _ _ (psNZ i hi hi')

private theorem logXS : logD xS = lamX := by
  have h1 := psNZ 1 (by decide) (by decide)
  have h2 := psNZ 2 (by decide) (by decide)
  have h4 := psNZ 4 (by decide) (by decide)
  have h3 := invS_nz (piS 3) (psUnit _ (by decide) (by decide))
  have h5 := invS_nz (piS 5) (psUnit _ (by decide) (by decide))
  unfold xS invPi
  rw [logMul _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero X_ne_zero h1) h2) h4)
      (pow_ne_zero 2 h3)) h5,
    logMul _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero X_ne_zero h1) h2) h4) (pow_ne_zero 2 h3),
    logMul _ _ (mul_ne_zero (mul_ne_zero X_ne_zero h1) h2) h4,
    logMul _ _ (mul_ne_zero X_ne_zero h1) h2,logMul _ _ X_ne_zero h1,
    logPow _ h3,logX,logInv _ _ (psNZ 3 (by decide) (by decide)),logInv _ _ (psNZ 5 (by decide) (by decide))]
  rw [logPi 1 (by decide) (by decide),logPi 2 (by decide) (by decide), logPi 3 (by decide) (by decide),
    logPi 4 (by decide) (by decide),logPi 5 (by decide) (by decide),lamX]
  norm_num
  <;> ring

private theorem logMS : logD mS = lamM := by
  have h1 := psNZ 1 (by decide) (by decide)
  have h2 := psNZ 2 (by decide) (by decide)
  have h3 := psNZ 3 (by decide) (by decide)
  have h4 := psNZ 4 (by decide) (by decide)
  have h5 := psNZ 5 (by decide) (by decide)
  have h12 := mul_ne_zero (pow_ne_zero 3 h1) (pow_ne_zero 4 h2)
  unfold mS
  rw [logMul _ _ (mul_ne_zero (mul_ne_zero h12 h3) (pow_ne_zero 2 h4)) (pow_ne_zero 2 h5),
    logMul _ _ (mul_ne_zero h12 h3) (pow_ne_zero 2 h4),logMul _ _ h12 h3,
    logMul _ _ (pow_ne_zero 3 h1) (pow_ne_zero 4 h2),logPow _ h1,logPow _ h2,logPow _ h4,logPow _ h5]
  rw [logPi 1 (by decide) (by decide),logPi 2 (by decide) (by decide), logPi 3 (by decide) (by decide),
    logPi 4 (by decide) (by decide),logPi 5 (by decide) (by decide),lamM]
  norm_num
  <;> ring


private theorem xConst : constantCoeff xS = 0 := by
  simp [xS,constantCoeff_X]

private theorem vConst : constantCoeff vS = 0 := by
  simp [vS,constantCoeff_X]

private theorem xFirst : coeff 1 xS = 1 := by
  have h1 := psUnit 1 (by decide) (by decide)
  have h2 := psUnit 2 (by decide) (by decide)
  have h4 := psUnit 4 (by decide) (by decide)
  unfold xS invPi
  simp only [mul_assoc,coeff_succ_X_mul,coeff_zero_eq_constantCoeff,map_mul,map_pow,
    invS_const,h1,h2,h4,one_pow,mul_one]

private theorem mConst : constantCoeff mS = 1 := by
  unfold mS
  simp only [map_mul,map_pow,psUnit 1 (by decide) (by decide),psUnit 2 (by decide) (by decide),
    psUnit 3 (by decide) (by decide),psUnit 4 (by decide) (by decide),psUnit 5 (by decide) (by decide),
    one_pow,mul_one]

private theorem seriesCurve : vS * (1-vS) = xS^2 * (1-xS) := by
  apply IsFractionRing.injective ZS K
  rw [map_mul,map_sub,map_one,map_mul,map_pow,map_sub,map_one,liftX,liftV]
  exact curve.2.2

private def uS := 1-xS
private def numS := (3*xS-2)*vS-xS^3+5*xS^2-5*xS+1
private theorem uConst : constantCoeff uS = 1 := by rw [uS,map_sub,map_one,xConst,sub_zero]
private theorem numConst : constantCoeff numS = 1 := by
  simp only [numS,map_mul,map_sub,map_add,map_pow,map_ofNat,map_one,vConst,xConst]
  norm_num

private def U := numS * invS uS uConst ^ 2

private theorem Uconst : constantCoeff U = 1 := by
  rw [U,map_mul,numConst,map_pow,invS_const,one_pow,mul_one]

private theorem liftU : liftS U = numU / uK ^ 2 := by
  have h : uS ≠ 0 := fun he => by
    have h := uConst
    rw [he,map_zero] at h
    exact zero_ne_one h
  rw [U,map_mul,map_pow,liftInv _ _ h,uS,map_sub,map_one,liftX,← curve.1]
  simp only [numS,numU,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,liftX,liftV]
  ring

private theorem Dx : liftS (D xS) = BK * (1-2*vK) * liftS U := by
  have hn := coordsNZ.1
  have hu := coordsNZ.2.1
  have h := logXS
  rw [logD,liftX,div_eq_iff hn] at h
  rw [liftU,h]
  field_simp
  linear_combination lamXEq

private theorem Dv : liftS (D vS) = BK * xK * (2-3*xK) * liftS U := by
  have h := congrArg (fun s => liftS (D s)) seriesCurve
  have hv : 1-2*vK ≠ 0 := by
    intro he
    have h1 := (IsFractionRing.injective ZS K) (show liftS (1-2*vS) = liftS 0 by
      rw [map_sub,map_one,map_mul,map_ofNat,liftV,map_zero,he])
    have h2 := congrArg constantCoeff h1
    rw [map_sub,map_one,map_mul,vConst,mul_zero,sub_zero,map_zero] at h2
    exact one_ne_zero h2
  have hd : D (1-vS) = -D vS := by simp [D,derivative_one]
  have hx : D (1-xS) = -D xS := by simp [D,derivative_one]
  simp only [Dmul,Dpow,hd,hx,map_mul,map_pow,map_sub,map_one,map_neg,map_ofNat,liftX,liftV,Dx] at h
  norm_num at h
  rw [map_ofNat,liftV,liftX,Dx] at h
  apply mul_left_cancel₀ hv
  linear_combination h


private theorem Dnum : liftS (D numS) =
    BK * liftS U * ((1-2*vK)*(3*vK-3*xK^2+10*xK-5) + xK*(2-3*xK)*(3*xK-2)) := by
  have hd (n : ℕ) : D (n:ZS) = 0 := by simp [D]
  have h1 : D 1 = 0 := by simp [D]
  have h2 (f g : ZS) : D (f-g) = D f - D g := by simp [D,mul_sub]
  have h3 (f g : ZS) : D (f+g) = D f + D g := by simp [D,mul_add]
  unfold numS
  simp only [h2,h3,Dmul,Dpow,hd,h1,show D (3:ZS) = 0 from hd 3,
    show D (2:ZS) = 0 from hd 2,show D (5:ZS) = 0 from hd 5,
    map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,Nat.cast_ofNat,liftX,liftV,Dx,Dv]
  norm_num
  <;> ring

private theorem DU : liftS (D U) = lamM * liftS U := by
  have h : U*uS^2 = numS := by rw [U,mul_assoc,← mul_pow,invS_mul,one_pow,mul_one]
  have h1 := congrArg (fun f => liftS (D f)) h
  have h2 : D uS = -D xS := by simp [uS,D]
  have he : liftS uS = uK := by rw [uS,map_sub,map_one,liftX,curve.1]
  simp only [Dmul,Dpow,h2,map_add,map_mul,map_pow,map_neg,map_ofNat,he,Dx,Dnum] at h1
  have hh := lamMEq
  rw [numV,show numU = liftS U * uK^2 by rw [liftU,div_mul_cancel₀ _ (pow_ne_zero 2 coordsNZ.2.1)]] at hh
  apply mul_left_cancel₀ (pow_ne_zero 3 coordsNZ.2.1)
  norm_num at h1
  rw [map_ofNat] at h1
  linear_combination uK*h1 - liftS U*hh

private theorem UeqM : U = mS := by
  have hm : mS ≠ 0 := fun h => by
    have hc := mConst
    rw [h,map_zero] at hc
    exact zero_ne_one hc
  let r := U * invS mS mConst
  have hr : r * mS = U := by unfold r; rw [mul_assoc,invS_mul,mul_one]
  have hd : D r = 0 := by
    have hh := congrArg (fun f => liftS (D f)) hr
    have hq := logMS
    rw [logD,div_eq_iff (liftNZ _ hm)] at hq
    simp only [Dmul,map_add,map_mul,DU,hq] at hh
    have hh' := congrArg liftS hr
    rw [map_mul] at hh'
    apply IsFractionRing.injective ZS K
    rw [map_zero]
    apply mul_right_cancel₀ (liftNZ _ hm)
    linear_combination hh - lamM * hh'
  have he : r = 1 := by
    apply derivative.ext
    · rw [derivative_one]
      exact (mul_eq_zero.mp hd).resolve_left X_ne_zero
    · unfold r; rw [map_mul,Uconst,invS_const,mul_one,map_one]
  rw [← hr,he,one_mul]

private theorem differential : D xS = (1-2*vS) * F := by
  apply IsFractionRing.injective ZS K
  rw [Dx,UeqM,map_mul,map_sub,map_one,map_mul,map_ofNat,liftV,liftF]
  ring

private theorem dvIntegral : D vS = xS * (2-3*xS) * F := by
  apply IsFractionRing.injective ZS K
  rw [Dv,UeqM,map_mul,map_mul,map_sub,map_mul,map_ofNat,map_ofNat,liftX,liftF]
  ring


private def allP := piS 1 * piS 2 * piS 3 * piS 4 * piS 5
private def deltaP := piS 1 * invPi 3 (by decide) (by decide) * invPi 5 (by decide) (by decide)
private theorem allUnit : constantCoeff allP = 1 := by
  unfold allP
  simp only [map_mul,psUnit 1 (by decide) (by decide),psUnit 2 (by decide) (by decide),
    psUnit 3 (by decide) (by decide),psUnit 4 (by decide) (by decide),psUnit 5 (by decide) (by decide),one_mul]

private theorem deltaUnit : constantCoeff deltaP = 1 := by
  unfold deltaP invPi
  simp only [map_mul,psUnit 1 (by decide) (by decide),invS_const,one_mul]

private theorem liftAll : liftS allP = pK 1 * pK 2 * pK 3 * pK 4 * pK 5 := by
  unfold allP
  simp only [map_mul]
  rw [piEq 1 (by decide) (by decide),piEq 2 (by decide) (by decide),
    piEq 3 (by decide) (by decide),piEq 4 (by decide) (by decide),piEq 5 (by decide) (by decide)]

private theorem liftDelta : liftS deltaP = pK 1 / (pK 3 * pK 5) := by
  unfold deltaP invPi
  simp only [map_mul,liftInv _ _ (psNZ 3 (by decide) (by decide)),liftInv _ _ (psNZ 5 (by decide) (by decide))]
  rw [piEq 1 (by decide) (by decide),piEq 3 (by decide) (by decide),piEq 5 (by decide) (by decide)]
  ring

private theorem allEq : E = eta11*allP := by
  rw [eProduct,allP]
  norm_num [piS,Int.toNat]
  <;> ring

private theorem hEq :
    vS^2 * (xS-vS) = uS^2 * (X^5 * allP * deltaP^5) := by
  apply IsFractionRing.injective ZS K
  rw [map_mul,map_pow,map_sub,liftX,liftV,map_mul,map_pow,uS,map_sub,map_one,liftX,
    ← curve.1,← curve.2.1,map_mul,map_mul,map_pow,map_pow,← qK.eq_def,liftAll,liftDelta]
  unfold uK vK wK
  have h1 := pn 1 (by decide) (by decide)
  have h2 := pn 2 (by decide) (by decide)
  have h3 := pn 3 (by decide) (by decide)
  have h4 := pn 4 (by decide) (by decide)
  have h5 := pn 5 (by decide) (by decide)
  field_simp
  <;> ring

private theorem unitNZ (f : ZS) (h : constantCoeff f = 1) : f ≠ 0 :=
  fun e => by rw [e,map_zero] at h; exact zero_ne_one h

private theorem hLog :
    2*logD vS + logD (xS-vS) = 2*logD uS + (5 + logD allP + 5*logD deltaP) := by
  have hv : vS ≠ 0 := fun h => coordsNZ.2.2.1 (by rw [← liftV,h,map_zero])
  obtain ⟨_,_,_,hn,_,_⟩ := coordsNZ
  have hw : xS-vS ≠ 0 := fun h => hn (by rw [curve.2.1,← liftX,← liftV,← map_sub,h,map_zero])
  have hu := unitNZ _ uConst
  have ha := unitNZ _ allUnit
  have hd := unitNZ _ deltaUnit
  have h := congrArg logD hEq
  rw [logMul _ _ (pow_ne_zero 2 hv) hw,logPow _ hv,logMul _ _ (pow_ne_zero 2 hu)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 X_ne_zero) ha) (pow_ne_zero 5 hd)),
    logPow _ hu,logMul _ _ (mul_ne_zero (pow_ne_zero 5 X_ne_zero) ha) (pow_ne_zero 5 hd),
    logMul _ _ (pow_ne_zero 5 X_ne_zero) ha,logPow _ X_ne_zero,logX,logPow _ hd] at h
  norm_num at h
  exact h


private theorem logRelation :
    5*liftS F*(1-vK)/xK - liftS F = 5 + logD allP + 5*logD deltaP := by
  have h := hLog
  have hd : D (xS-vS) = D xS - D vS := by simp [D,mul_sub]
  have hu : D uS = -D xS := by simp [D,uS]
  have hu' : liftS uS = uK := by rw [uS,map_sub,map_one,liftX,curve.1]
  rw [logD.eq_def vS,logD.eq_def (xS-vS),logD.eq_def uS,hd,hu,differential,dvIntegral,map_sub,map_neg,
    map_sub,liftX,liftV,hu',← curve.2.1] at h
  simp only [map_mul,map_sub,map_one,map_ofNat,liftX,liftV] at h
  rw [eq_sub_of_add_eq' h.symm]
  obtain ⟨hx,hu,hv,hw,hB,hJ⟩ := coordsNZ
  field_simp
  rw [curve.1,curve.2.1]
  linear_combination liftS F*(-5*vK+4*xK+9*xK*vK-6*xK^2)*curve.2.2

private theorem xDiv : xS ∣ F := by
  let f := piS 1 * piS 2 * piS 4 * invPi 3 (by decide) (by decide)^2 *
    invPi 5 (by decide) (by decide)
  have hf : constantCoeff f = 1 := by
    unfold f invPi
    simp only [map_mul,map_pow,invS_const,psUnit 1 (by decide) (by decide),
      psUnit 2 (by decide) (by decide),psUnit 4 (by decide) (by decide),one_pow,mul_one]
  have h : xS = X*f := by unfold xS f; ring
  refine ⟨invS f hf * (E^2*E11^2),?_⟩
  rw [h,F, mul_assoc X f,← mul_assoc f, mul_comm f,invS_mul,one_mul,mul_assoc]


private def logS (f : ZS) (hf : constantCoeff f = 1) := D f * invS f hf

private theorem logLift (f : ZS) (hf : constantCoeff f = 1) :
    liftS (logS f hf) = logD f := by
  rw [logS,map_mul,liftInv _ _ (unitNZ f hf),logD,div_eq_mul_inv]

private theorem congrFive : ∃ a : ZS, F + logS allP allUnit = 5 * a := by
  obtain ⟨y,hy⟩ := xDiv
  have h := logRelation
  have hx := coordsNZ.1
  rw [hy,map_mul,liftX,show 5*(xK*liftS y)*(1-vK)/xK = 5*liftS y*(1-vK) by field_simp] at h
  refine ⟨y*(1-vS)-1-logS deltaP deltaUnit,?_⟩
  apply IsFractionRing.injective ZS K
  rw [hy,map_add,map_mul,map_mul,map_sub,map_sub,map_one,map_mul,map_sub,map_one,
    liftX,liftV,logLift,logLift,map_ofNat]
  linear_combination -h

private theorem logSAdd (f g : ZS) (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (h : constantCoeff (f*g) = 1) :
    logS (f*g) h = logS f hf + logS g hg := by
  apply IsFractionRing.injective ZS K
  rw [map_add,logLift,logLift,logLift,logMul _ _ (unitNZ _ hf) (unitNZ _ hg)]

private theorem Eunit : constantCoeff E = 1 := by
  rw [allEq,map_mul,eta11,prodUnit _ (by decide),allUnit,mul_one]

private theorem etaUnit : constantCoeff eta11 = 1 := prodUnit _ (by decide)

private theorem logAll : logS allP allUnit = logS E Eunit - logS eta11 etaUnit := by
  apply IsFractionRing.injective ZS K
  rw [map_sub,logLift,logLift,logLift,allEq,logMul _ _ (unitNZ _ etaUnit) (unitNZ _ allUnit)]
  ring

private def factS (k : ℕ) : ZS := 1-X^(k+1)

private theorem factUnit (k : ℕ) : constantCoeff (factS k) = 1 := by
  rw [factS,map_sub,map_one,map_pow,constantCoeff_X,zero_pow (by omega),sub_zero]

private theorem factCoeff (k n : ℕ) :
    coeff n (logS (factS k) (factUnit k)) =
      if n = 0 ∨ ¬ (k+1) ∣ n then 0 else -((k+1:ℕ):ℤ) := by
  let f := logS (factS k) (factUnit k)
  have h : f * (1-X^(k+1)) = -(C (↑(k+1:ℕ):ℤ) * X^(k+1)) := by
    unfold f; rw [logS,mul_assoc,← factS.eq_def,invS_mul,mul_one,D,factS,
      map_sub,derivative_one,derivative_pow,derivative_X,mul_one,zero_sub,mul_neg,
      show ((k+1:ℕ):ZS) = C (↑(k+1:ℕ):ℤ) from (map_natCast C _).symm,Nat.add_sub_cancel]
    rw [pow_succ]
    ring
  have h1 (m : ℕ) : coeff m f - (if k+1 ≤ m then coeff (m-(k+1)) f else 0) =
      -(if m = k+1 then (↑(k+1:ℕ):ℤ) else 0) := by
    have h' := congrArg (coeff m) h
    rw [mul_sub,mul_one,mul_comm f,map_sub,map_neg,coeff_C_mul_X_pow,coeff_X_pow_mul'] at h'
    exact h'
  change coeff n f = _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h2 := h1 n
    by_cases hn : k+1 ≤ n
    · rw [if_pos hn,ih (n-(k+1)) (by omega)] at h2
      by_cases he : n = k+1
      · subst n
        simp at h2
        simpa using h2
      · have h3 : (k+1) ∣ n-(k+1) ↔ (k+1) ∣ n := by
          constructor
          · intro hh
            exact (Nat.sub_add_cancel hn) ▸ dvd_add hh (dvd_refl _)
          · intro hh
            exact Nat.dvd_sub hh (dvd_refl _)
        simp only [if_neg he,h3] at h2
        simpa [show n-(k+1) ≠ 0 by omega,show n ≠ 0 by omega] using sub_eq_zero.mp h2
    · rw [if_neg hn,if_neg (by omega),sub_zero,neg_zero] at h2
      have hd : n = 0 ∨ ¬ (k+1) ∣ n := by
        by_cases h0 : n = 0
        · exact Or.inl h0
        exact Or.inr fun h => hn (Nat.le_of_dvd (by omega) h)
      rw [if_pos hd]
      exact h2


private theorem logSame (f g : ZS) (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (m : ℕ) (h : ∀ i ≤ m, coeff i f = coeff i g) :
    coeff m (logS f hf) = coeff m (logS g hg) := by
  have h1 : X^(m+1) ∣ f-g := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub,h _ (by omega),sub_self]
  have h2 : X^(m+1) ∣ D f - D g := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub,coeffD,coeffD,h _ (by omega),sub_self]
  have h3 : X^(m+1) ∣ logS f hf - logS g hg := by
    rw [show logS f hf - logS g hg = (D f-D g)*invS f hf +
      (g-f)*invS f hf * invS g hg * D g by
        unfold logS
        rw [show (g-f)*invS f hf * invS g hg = invS f hf - invS g hg by
          rw [sub_mul,sub_mul,mul_comm f,invS_mul,one_mul,mul_right_comm g, mul_comm g,invS_mul,one_mul]]
        ring]
    exact dvd_add (dvd_mul_of_dvd_left h2 _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by rw [← neg_sub]; exact dvd_neg.mpr h1) _) _) _)
  exact sub_eq_zero.mp (by rw [← map_sub]; exact X_pow_dvd_iff.mp h3 m (by omega))

private theorem logProd (f : ℕ → ZS) (hf : ∀ i, constantCoeff (f i) = 1)
    (m n : ℕ) (h : constantCoeff (∏ i ∈ range n, f i) = 1) :
    coeff m (logS (∏ i ∈ range n, f i) h) = ∑ i ∈ range n, coeff m (logS (f i) (hf i)) := by
  induction n with
  | zero => simp [logS,D,derivative_one]
  | succ n ih =>
    have h' : constantCoeff (∏ i ∈ range n, f i) = 1 := by simp [map_prod,hf]
    rw [sum_range_succ,← ih h']
    have he := logSAdd _ _ h' (hf n) (by rw [map_mul,h',hf,mul_one])
    have hf'' : logS (∏ i ∈ range (n+1), f i) h =
        logS (∏ i ∈ range n, f i) h' + logS (f n) (hf n) := by
      apply IsFractionRing.injective ZS K
      rw [map_add,logLift,logLift,logLift,prod_range_succ,logMul _ _ (unitNZ _ h') (unitNZ _ (hf n))]
    rw [hf'',map_add]


private theorem logCoeffE (p : ℕ) (hp : p.Prime) : coeff p (logS E Eunit) = -(p:ℤ)-1 := by
  let f := ∏ i ∈ range p, factS i
  have hf : constantCoeff f = 1 := by simp [f,map_prod,factUnit]
  have h : ∀ i ≤ p, coeff i E = coeff i f := by
    intro i hi
    rw [← coeffE p i hi,blocksE]
    rfl
  rw [logSame E f Eunit hf p h, logProd factS factUnit p p hf]
  have hn := hp.two_le
  rw [show range p = insert 0 (insert (p-1) (((range p).erase 0).erase (p-1))) by
    ext i
    simp only [mem_insert,mem_erase,mem_range]
    omega]
  rw [sum_insert (by simp; omega),sum_insert (by simp),factCoeff,factCoeff,
    show p-1+1 = p by omega]
  have hs : ∑ i ∈ ((range p).erase 0).erase (p-1), coeff p (logS (factS i) (factUnit i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp only [mem_erase,mem_range] at hi
    have hn' : ¬ (i+1) ∣ p := by
      intro h1
      rcases (Nat.dvd_prime hp).mp h1 with h|h <;> omega
    rw [factCoeff,if_pos (Or.inr hn')]
  rw [hs,if_neg (by simp [show p ≠ 0 by omega]),if_neg (by simp [show p ≠ 0 by omega])]
  norm_num
  <;> ring

private theorem logCoeff11 (p : ℕ) (hp : p.Prime) (h11 : p ≠ 11) :
    coeff p (logS eta11 etaUnit) = 0 := by
  let f := ∏ i ∈ range p, factor 11 i
  have hf : constantCoeff f = 1 := blockUnit _ _ (by decide)
  have h : ∀ i ≤ p, coeff i eta11 = coeff i f := by
    intro i hi
    rw [← E11eq,show f = PowerSeries.expand 11 (by decide)
      (∏ j ∈ Icc 1 p, (1-(X:ZS)^j)) by
        rw [blocksE]
        simp only [f,factor,map_prod,map_sub,map_one,map_pow,expand_X,← pow_mul,Nat.mul_add,Nat.mul_one,add_comm]]
    rw [E11,coeff_expand,coeff_expand,coeffE p _ (by omega)]
  have hf' (i : ℕ) : constantCoeff (factor 11 i) = 1 := by
    rw [factor,map_sub,map_one,map_pow,constantCoeff_X,zero_pow (by omega),sub_zero]
  rw [logSame eta11 f etaUnit hf p h,logProd (factor 11) hf' p p hf]
  apply sum_eq_zero
  intro i _
  have he : factor 11 i = factS (11+11*i-1) := by rw [factor,factS,Nat.sub_add_cancel (by omega)]
  have hf'' : logS (factor 11 i) (hf' i) = logS (factS (11+11*i-1)) (factUnit _) := by
    apply IsFractionRing.injective ZS K
    rw [logLift,logLift,he]
  have hd : ¬ 11 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  rw [hf'',factCoeff,if_pos (Or.inr (fun h => hd (dvd_trans
    (show 11 ∣ 11+11*i-1+1 by rw [Nat.sub_add_cancel (by omega)]; exact dvd_add (dvd_refl _) (dvd_mul_right _ _)) h)))]


private theorem modFive (p : ℕ) (hp : p.Prime) (h11 : p ≠ 11) :
    5 ∣ (N p - (p+1 : ℤ)) := by
  obtain ⟨y,hy⟩ := congrFive
  have h := congrArg (coeff p) hy
  rw [map_add,logAll,map_sub,logCoeffE p hp,logCoeff11 p hp h11,
    show (5:ZS) = C (5:ℤ) by rw [map_ofNat],coeff_C_mul] at h
  rw [coeffF]
  exact ⟨coeff p y,by linear_combination h⟩

private theorem modPrime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (p:ℤ) ∣ (N p - trace p) := by
  let f := Int.castRingHom (ZMod p)
  let g := E^2 * E11^2
  have h1 : (1-2*vS)^2 = 1-4*xS^2+4*xS^3 := by
    linear_combination -4*seriesCurve
  have h2 : derivative ℤ xS = (1-2*vS)*g := by
    apply mul_left_cancel₀ X_ne_zero
    rw [← D,differential,F]
    unfold g
    ring
  have hd : derivative (ZMod p) (PowerSeries.map f xS) = PowerSeries.map f (derivative ℤ xS) := by
    ext i
    rw [coeff_derivative,coeff_map,coeff_map,coeff_derivative,map_mul,map_add,map_one,map_natCast]
  have hh := coeffChange (PowerSeries.map f xS) (PowerSeries.map f (1-2*vS)) (PowerSeries.map f g)
    (by rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,xConst,map_zero])
    (by rw [coeff_map,xFirst,map_one])
    (by rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,map_sub,map_mul,
      vConst,mul_zero,map_one,sub_zero,map_one])
    (by rw [← map_pow,h1,map_add,map_sub,map_mul,map_pow,map_mul,map_pow,map_one,map_ofNat])
    (by rw [hd,h2,map_mul]) hp
  rw [coeff_map] at hh
  have hg : coeff p F = coeff (p-1) g := by
    rw [F,mul_assoc]
    conv_lhs => arg 1; rw [show p = p-1+1 by have := (Fact.out : p.Prime).pos; omega]
    rw [coeff_succ_X_mul]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,coeffF,hg]
  exact sub_eq_zero.mpr hh


private theorem ordinary {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (h5 : p ≠ 5) (h11 : p ≠ 11) :
    N p = trace p := by
  have h := (Fact.out : p.Prime)
  have h1 := modPrime hp
  have h2 := dvd_sub (modFive p h h11) (traceFive hp h11)
  rw [show N p - _ - (trace p - _) = N p - trace p by ring] at h2
  obtain ⟨z,hz⟩ := h2
  rw [hz,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul] at h1
  have h5' : ((5:ℤ):ZMod p) ≠ 0 := by
    intro he
    have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using he)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with h0|h0
    · exact h.ne_one h0
    · exact h5 h0
  have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp ((mul_eq_zero.mp h1).resolve_left h5')
  have hb := boundN hp h11
  have hb' := traceBound hp
  have hbound : |N p - trace p| ≤ 2*(p:ℤ)+1 := by
    linarith [abs_sub (N p) (trace p)]
  rw [hz,abs_mul,abs_of_pos (by decide : (0:ℤ)<5)] at hbound
  by_cases h0 : z = 0
  · rw [h0,mul_zero] at hz
    exact sub_eq_zero.mp hz
  have hz'' : (p:ℤ) ∣ |z| := by
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h]; exact hz'
    · rw [abs_of_nonpos h]; exact dvd_neg.mpr hz'
  have hl := Int.le_of_dvd (abs_pos.mpr h0) hz''
  have := h.two_le
  omega

private theorem smallPoints : M 2 = 2 ∧ M 5 = 4 ∧ M 11 = 10 := by
  unfold M
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  decide +kernel

private theorem smallEuler (n : ℕ) (hn : n ≤ 10) :
    coeff n E = if n = 0 ∨ n = 5 ∨ n = 7 then 1 else if n = 1 ∨ n = 2 then -1 else 0 := by
  have h0 (r : ℤ) (hr : n = pentagonal r) :
      coeff n E = (Int.negOnePow r : ℤ) := by
    rw [hr,E,coeff_pentagonalSeries_pentagonal]; simp only [Int.cast_id]
  by_cases he : n ∈ Set.range pentagonal
  · obtain ⟨r,hr⟩ := he
    have h := two_mul_natCast_pentagonal r
    rw [hr] at h
    have h1 : -2 ≤ r ∧ r ≤ 2 := by
      constructor
      · by_contra! hh
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (show r ≤ 0 by omega) (show r+3 ≤ 0 by omega)]
      · by_contra! hh
        nlinarith [mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ r-3 by omega)]
    rw [h0 r hr.symm,← hr]
    obtain ⟨h1,h2⟩ := h1
    interval_cases r <;> decide
  · rw [E,(coeff_pentagonalSeries_eq_zero_iff ℤ).mpr he]
    have h1 : n ≠ 0 ∧ n ≠ 5 ∧ n ≠ 7 ∧ n ≠ 1 ∧ n ≠ 2 := by
      refine ⟨?_,?_,?_,?_,?_⟩ <;> intro h <;> apply he <;> rw [h]
      · exact ⟨0,by decide⟩
      · exact ⟨2,by decide⟩
      · exact ⟨-2,by decide⟩
      · exact ⟨1,by decide⟩
      · exact ⟨-1,by decide⟩
    split <;> [omega; split <;> [omega; rfl]]


private theorem smallN (n : ℕ) (hn : n ≤ 10) :
    N (n+1) = ∑ k ∈ range (n+1), coeff k E * coeff (n-k) E := by
  have h (k : ℕ) (hk : k ≤ 10) : coeff k (E11^2) = if k = 0 then 1 else 0 := by
    rw [E11,← map_pow,coeff_expand]
    split
    · next he =>
      have h0 : k = 0 := by obtain ⟨m,hm⟩ := he; omega
      rw [h0,if_pos rfl,Nat.zero_div,coeff_zero_eq_constantCoeff,map_pow,Eunit,one_pow]
    · next he => rw [if_neg (show k ≠ 0 from fun e => he (e.symm ▸ dvd_zero _))]
  rw [coeffF,F,mul_assoc,coeff_succ_X_mul,coeff_mul,sum_eq_single (n,0)]
  · rw [h 0 (by decide),if_pos rfl,mul_one,pow_two,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  · intro k hk h'
    have hs := HasAntidiagonal.mem_antidiagonal.mp hk
    rw [h k.2 (by omega),if_neg (by intro he; apply h'; ext <;> omega),mul_zero]
  · simp

private theorem smallValues : N 2 = -2 ∧ N 5 = 1 ∧ N 11 = 1 := by
  rw [smallN 1 (by decide),smallN 4 (by decide),smallN 10 (by decide)]
  norm_num [sum_range_succ,smallEuler]
  <;> decide

end
end OMA.S_mo_456507_c2

open OMA.S_mo_456507_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_456507_c2.main := by
  refine ⟨?_,smallPoints.1,smallValues.1⟩
  intro p hp hp2
  by_cases hp5 : p = 5
  · subst p
    rw [smallPoints.2.1,smallValues.2.1]
    norm_num
  by_cases hp11 : p = 11
  · subst p
    rw [smallPoints.2.2,smallValues.2.2]
    norm_num
  letI : Fact p.Prime := ⟨hp⟩
  rw [ordinary hp2 hp5 hp11,trace]
  ring

